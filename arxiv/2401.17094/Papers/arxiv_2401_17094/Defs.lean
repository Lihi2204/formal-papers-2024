module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunwen Chi, Kangquan Li, Longjiang Qu,
   "Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions",
   arXiv:2401.17094, https://arxiv.org/abs/2401.17094. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_17094/README.md.
-/

public import PaperLib.FieldTheory.Finite.CharTwoCubic
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Shared Definitions and Preliminary Lemmas for Rotatable Cubic Permutations

This module formalizes the definitions, algebraic carriers, and preliminary lemmas from Sections 1
and 2 of Chi–Li–Qu (`arXiv:2401.17094v1`) under standard Lean axioms on canonical Mathlib and
PaperLib carriers:

1. **Multivariate $d$-homogeneous polynomials and rotatable maps**: evaluation homogeneity
   `isHomogeneous_eval_smul` and `IsEvalHomogeneous`, cyclic coordinate shifts `cyclicShift` and
   `cyclicShiftIter`, `IsRotatable`, the 3-dimensional specialization `rotatableTriple` over
   `K × K × K`, and the cubic 3-homogeneous template `cubicTemplate` / `cubicTemplatePoly`.
2. **Trace functions and root criteria over `GaloisField 2 m`**: relative trace properties
   (`trace_add`, `trace_smul`, `trace_pow_card`), the absolute binary trace `absTrace` on
   `GaloisField 2 m` (`algebraMap_absTrace_eq_sum_pow`, `absTrace_one_of_odd`,
   `sum_neg_one_pow_absTrace_mul`), and specializations of the characteristic-$2$ quadratic and
   Berlekamp–Rumsey–Solomon depressed cubic criteria (`not_exists_quad_root_iff_absTrace_ne_zero`,
   `existsUnique_cubic_root_iff_absTrace_ne_zero`) delegating to
   `PaperLib.FieldTheory.Finite.CharTwoCubic`.
3. **Sylvester matrix and resultant bridged to `Polynomial.sylvester` and `Polynomial.resultant`**:
   the descending-degree formal Sylvester matrix `sylvesterMatrix`, its explicit transpose-reindex
   equivalence `sylvesterMatrix_eq_transpose_reindex_sylvester` with Mathlib's
   `Polynomial.sylvester`, unit-sign and characteristic-$2$ bridges
   `sylvesterResultant_eq_sign_mul_resultant`, `sylvesterResultant_eq_zero_iff_resultant_eq_zero`,
   `sylvesterResultant_eq_resultant_of_charP_two`, and `resultantY_eq_sign_mul_resultant` to
   `Polynomial.resultant`, and ideal-membership and bivariate common-root elimination theorems
   derived directly from `Polynomial.exists_mul_add_mul_eq_C_resultant`.
4. **Permutability criteria and homogeneity obstruction**: composition with bijections
   (`bijective_comp_iff`, `bijective_comp_iff_prod`), finite-field triple permutation criteria
   (`bijective_iff_existsUnique`, `bijective_iff_no_shift_solution`), non-permutability when
   $\gcd(d, |K| - 1) \neq 1$ (`not_bijective_rotatableTriple_of_isEvalHomogeneous`,
   `not_bijective_rotatableTriple_of_not_coprime`, `not_bijective_rotatableTriple_even_m`), and the
   odd-degree cube equivalence `cubeEquiv` on `GaloisField 2 m`.

## Main declarations

- `IsEvalHomogeneous`, `isHomogeneous_eval_smul`, `isEvalHomogeneous_eval`
- `cyclicShift`, `cyclicShiftIter`, `IsRotatable`, `finThreeEquivProd`, `rotatableTriple`
- `cubicTemplate`, `cubicTemplatePoly`, `cubicTemplatePoly_isHomogeneous`, `eval_cubicTemplatePoly`,
  `cubicTemplate_smul`
- `absTrace`, `trace_add`, `trace_smul`, `trace_pow_card`, `algebraMap_absTrace_eq_sum_pow`,
  `absTrace_one_of_odd`, `sum_neg_one_pow_absTrace_mul`,
  `not_exists_quad_root_iff_absTrace_ne_zero`, `existsUnique_cubic_root_iff_absTrace_ne_zero`
- `sylvesterMatrix`, `sylvesterRowPerm`, `sylvesterMatrix_eq_transpose_reindex_sylvester`,
  `sylvesterResultant`, `sylvesterResultantSign`, `sylvesterResultant_eq_sign_mul_resultant`,
  `sylvesterResultant_eq_zero_iff_resultant_eq_zero`,
  `sylvesterResultant_eq_resultant_of_charP_two`, `resultantY`, `resultantY_eq_sign_mul_resultant`,
  `exists_mul_add_mul_eq_C_sylvesterResultant`, `C_sylvesterResultant_mem_ideal_span`,
  `sylvesterResultant_eq_zero_of_common_root`, `resultantY_mem_ideal_span`,
  `resultantY_eval_eq_zero_of_common_root`
- `bijective_comp_iff`, `bijective_comp_iff_prod`, `bijective_iff_existsUnique`,
  `bijective_iff_no_shift_solution`, `not_bijective_rotatableTriple_of_isEvalHomogeneous`,
  `not_bijective_rotatableTriple_of_not_coprime`, `not_bijective_rotatableTriple_even_m`,
  `cubeEquiv`

## Source correspondence

- `main.tex`, Section 1:
  `IsEvalHomogeneous`, `isHomogeneous_eval_smul`, `cyclicShift`, `cyclicShiftIter`, `IsRotatable`,
  `rotatableTriple`, `cubicTemplate`, `cubicTemplatePoly`.
- `main.tex`, Section 2:
  - `\label{lemma-1}`: `trace_add`, `trace_smul`, `trace_pow_card`, `absTrace`,
    `algebraMap_absTrace_eq_sum_pow`, `absTrace_one_of_odd`, `sum_neg_one_pow_absTrace_mul`.
  - `\label{lemma-4}`: `not_exists_quad_root_iff_absTrace_ne_zero` (and
    `FiniteField.exists_quad_root_iff_trace_eq_zero`,
    `FiniteField.not_exists_quad_root_iff_trace_ne_zero`).
  - `\label{lemma-3}`: `existsUnique_cubic_root_iff_absTrace_ne_zero` (and
    `FiniteField.existsUnique_cubic_root_iff_trace_ne_zero`).
  - `\label{def-1}` & elimination: `sylvesterMatrix`,
    `sylvesterMatrix_eq_transpose_reindex_sylvester`, `sylvesterResultant`,
    `sylvesterResultant_eq_sign_mul_resultant`, `resultantY`,
    `exists_mul_add_mul_eq_C_sylvesterResultant`, `C_sylvesterResultant_mem_ideal_span`,
    `sylvesterResultant_eq_zero_of_common_root`, `resultantY_eval_eq_zero_of_common_root`.
  - `\label{lemma-2}`: `bijective_comp_iff`, `bijective_comp_iff_prod`.
  - `\label{lemma-5}`: `bijective_iff_existsUnique`, `bijective_iff_no_shift_solution`.
  - Proposition (`\gcd(d, q - 1) \neq 1`) & Remark (even/odd $m$):
    `not_bijective_rotatableTriple_of_isEvalHomogeneous`,
    `not_bijective_rotatableTriple_of_not_coprime`, `not_bijective_rotatableTriple_even_m`,
    `cubeEquiv`.
  - Definition & Remark `\label{rem}` (QM equivalence): exported via
    `PaperLib.FieldTheory.Finite.CharTwoCubic` (`Polynomial.IsQMEquivalent`,
    `Polynomial.IsQMEquivalentMod`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_17094

open Finset Matrix Polynomial

/-! ### 1. Multivariate $d$-Homogeneous Functions and Cyclic Rotation -/

section HomogeneousAndRotation

/-- A function $f : (\sigma \to R) \to R$ is *evaluation $d$-homogeneous* if
$f(\lambda x) = \lambda^d f(x)$ for all $\lambda \in R$ and $x : \sigma \to R$. -/
def IsEvalHomogeneous {σ R : Type*} [CommSemiring R] (d : ℕ) (f : (σ → R) → R) : Prop :=
  ∀ (c : R) (x : σ → R), f (c • x) = c ^ d * f x

/-- Definitional unfolding of `IsEvalHomogeneous`. -/
theorem isEvalHomogeneous_def {σ R : Type*} [CommSemiring R] (d : ℕ) (f : (σ → R) → R) :
    IsEvalHomogeneous d f = ∀ (c : R) (x : σ → R), f (c • x) = c ^ d * f x := by
  rfl

/-- Equivalence characterization of `IsEvalHomogeneous`. -/
@[simp, grind =]
theorem isEvalHomogeneous_iff {σ R : Type*} [CommSemiring R] {d : ℕ} {f : (σ → R) → R} :
    IsEvalHomogeneous d f ↔ ∀ (c : R) (x : σ → R), f (c • x) = c ^ d * f x := by
  rfl

/-- Scaling the evaluation point of a $d$-homogeneous multivariate polynomial scales its value by
$\lambda^d$. -/
theorem isHomogeneous_eval_smul {σ R : Type*} [CommSemiring R] {d : ℕ}
    {φ : MvPolynomial σ R} (hφ : φ.IsHomogeneous d) (c : R) (x : σ → R) :
    MvPolynomial.eval (c • x) φ = c ^ d * MvPolynomial.eval x φ := by
  classical
  rw [MvPolynomial.as_sum (p := φ), map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : d = ∑ i ∈ s.support, s i := hφ.degree_eq_sum_deg_support hs
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (s.prod fun i e ↦ (c • x) i ^ e) =
      c ^ (∑ i ∈ s.support, s i) * s.prod fun i e ↦ x i ^ e := by
    simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← hdeg]
  ring

/-- Every $d$-homogeneous multivariate polynomial induces an evaluation $d$-homogeneous map. -/
theorem isEvalHomogeneous_eval {σ R : Type*} [CommSemiring R] {d : ℕ}
    {φ : MvPolynomial σ R} (hφ : φ.IsHomogeneous d) :
    IsEvalHomogeneous d (fun x : σ → R ↦ MvPolynomial.eval x φ) := by
  rw [isEvalHomogeneous_iff]
  exact fun c x ↦ isHomogeneous_eval_smul hφ c x

/-- The left cyclic shift $\sigma_1(x_0, x_1, \dots, x_{n-1}) = (x_1, \dots, x_{n-1}, x_0)$ on
$\alpha^n$. -/
def cyclicShift {α : Type*} (n : ℕ) (x : Fin n → α) : Fin n → α :=
  fun i ↦ x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {α : Type*} (n : ℕ) (x : Fin n → α) :
    cyclicShift n x = fun i ↦ x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Applying `cyclicShift` shifts index $i$ to $(i + 1) \bmod n$. -/
@[simp, grind =]
theorem cyclicShift_apply {α : Type*} (n : ℕ) (x : Fin n → α) (i : Fin n) :
    cyclicShift n x i = x ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- The $i$-fold iterate $\sigma_i = \sigma_1^i$ of the cyclic shift on $\alpha^n$. -/
def cyclicShiftIter {α : Type*} (n i : ℕ) (x : Fin n → α) : Fin n → α :=
  (cyclicShift n)^[i] x

/-- Definitional unfolding of `cyclicShiftIter`. -/
theorem cyclicShiftIter_def {α : Type*} (n i : ℕ) (x : Fin n → α) :
    cyclicShiftIter n i x = (cyclicShift n)^[i] x := by
  rfl

/-- The $0$-th cyclic shift iterate is the identity map. -/
@[simp, grind =]
theorem cyclicShiftIter_zero {α : Type*} (n : ℕ) (x : Fin n → α) :
    cyclicShiftIter n 0 x = x := by
  rfl

/-- Stepping the iterate index of `cyclicShiftIter`. -/
@[simp]
theorem cyclicShiftIter_succ {α : Type*} (n i : ℕ) (x : Fin n → α) :
    cyclicShiftIter n (i + 1) x = cyclicShift n (cyclicShiftIter n i x) :=
  Function.iterate_succ_apply' (cyclicShift n) i x

/-- Evaluating `cyclicShiftIter n i x` at index $j$ gives $x_{(j + i) \bmod n}$. -/
@[simp, grind =]
theorem cyclicShiftIter_apply {α : Type*} (n i : ℕ) (x : Fin n → α) (j : Fin n) :
    cyclicShiftIter n i x j = x ⟨(j.1 + i) % n, Nat.mod_lt _ j.pos⟩ := by
  induction i generalizing j with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ i ih =>
    rw [cyclicShiftIter_succ, cyclicShift_apply, ih]
    congr 1
    ext
    dsimp
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 i]

/-- Composition of cyclic shift iterates adds their shift counts. -/
theorem cyclicShiftIter_add {α : Type*} (n i k : ℕ) (x : Fin n → α) :
    cyclicShiftIter n i (cyclicShiftIter n k x) = cyclicShiftIter n (i + k) x := by
  ext j
  simp only [cyclicShiftIter_apply]
  congr 1
  ext
  dsimp
  rw [Nat.mod_add_mod, add_assoc]

/-- Shifting $n$ times returns every $n$-tuple to itself. -/
@[simp]
theorem cyclicShiftIter_self {α : Type*} (n : ℕ) (x : Fin n → α) :
    cyclicShiftIter n n x = x := by
  ext j
  simp [Nat.mod_eq_of_lt j.isLt]

/-- `cyclicShift n` is bijective on $\alpha^n$. -/
theorem cyclicShift_bijective {α : Type*} (n : ℕ) :
    Function.Bijective (cyclicShift (α := α) n) := by
  cases n with
  | zero =>
    refine ⟨fun x y _ ↦ funext fun i ↦ Fin.elim0 i, fun y ↦ ⟨y, funext fun i ↦ Fin.elim0 i⟩⟩
  | succ m =>
    refine Function.bijective_iff_has_inverse.mpr ⟨cyclicShiftIter (m + 1) m, ?_, ?_⟩
    · intro x
      change cyclicShiftIter (m + 1) m (cyclicShiftIter (m + 1) 1 x) = x
      rw [cyclicShiftIter_add, cyclicShiftIter_self]
    · intro x
      rw [← cyclicShiftIter_succ, cyclicShiftIter_self]

/-- A map $F : \alpha^n \to \alpha^n$ is *rotatable* if every coordinate $F(x)_i$ equals
$F(\sigma_i(x))_0$. -/
def IsRotatable {α : Type*} {n : ℕ} (F : (Fin n → α) → (Fin n → α)) : Prop :=
  ∀ (i : Fin n) (x : Fin n → α), F x i = F (cyclicShiftIter n i.1 x) ⟨0, i.pos⟩

/-- Definitional unfolding of `IsRotatable`. -/
theorem isRotatable_def {α : Type*} {n : ℕ} (F : (Fin n → α) → (Fin n → α)) :
    IsRotatable F =
      ∀ (i : Fin n) (x : Fin n → α), F x i = F (cyclicShiftIter n i.1 x) ⟨0, i.pos⟩ := by
  rfl

/-- Equivalence characterization of `IsRotatable`. -/
@[simp, grind =]
theorem isRotatable_iff {α : Type*} {n : ℕ} {F : (Fin n → α) → (Fin n → α)} :
    IsRotatable F ↔
      ∀ (i : Fin n) (x : Fin n → α), F x i = F (cyclicShiftIter n i.1 x) ⟨0, i.pos⟩ := by
  rfl

/-- Canonical equivalence between `Fin 3 → K` and triples `K × K × K`. -/
@[expose]
def finThreeEquivProd (K : Type*) : (Fin 3 → K) ≃ K × K × K where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Definitional unfolding of `finThreeEquivProd`. -/
theorem finThreeEquivProd_def (K : Type*) (x : Fin 3 → K) :
    finThreeEquivProd K x = (x 0, x 1, x 2) := by
  rfl

/-- Forward application of `finThreeEquivProd`. -/
@[simp, grind =]
theorem finThreeEquivProd_apply {K : Type*} (x : Fin 3 → K) :
    finThreeEquivProd K x = (x 0, x 1, x 2) := by
  rfl

/-- Inverse application of `finThreeEquivProd`. -/
@[simp, grind =]
theorem finThreeEquivProd_symm_apply {K : Type*} (p : K × K × K) :
    (finThreeEquivProd K).symm p = ![p.1, p.2.1, p.2.2] := by
  rfl

/-- The 3-dimensional rotatable map associated with a ternary function $f : K^3 \to K$, sending
$(x, y, z)$ to $(f(x, y, z), f(y, z, x), f(z, x, y))$. -/
@[expose]
def rotatableTriple {K : Type*} (f : K → K → K → K) : K × K × K → K × K × K :=
  fun (x, y, z) ↦ (f x y z, f y z x, f z x y)

/-- Definitional unfolding of `rotatableTriple`. -/
theorem rotatableTriple_def {K : Type*} (f : K → K → K → K) (p : K × K × K) :
    rotatableTriple f p = (f p.1 p.2.1 p.2.2, f p.2.1 p.2.2 p.1, f p.2.2 p.1 p.2.1) :=
  rfl

/-- Applying `rotatableTriple f` to `(x, y, z)` yields `(f x y z, f y z x, f z x y)`. -/
@[simp, grind =]
theorem rotatableTriple_apply {K : Type*} (f : K → K → K → K) (x y z : K) :
    rotatableTriple f (x, y, z) = (f x y z, f y z x, f z x y) :=
  rfl

/-- Under `finThreeEquivProd`, `rotatableTriple f` is rotatable on `Fin 3 → K`. -/
theorem isRotatable_rotatableTriple {K : Type*} (f : K → K → K → K) :
    IsRotatable ((finThreeEquivProd K).symm ∘ rotatableTriple f ∘ finThreeEquivProd K) := by
  rw [isRotatable_iff]
  intro i x
  fin_cases i <;> simp

/-- The general $3$-homogeneous cubic template
$f(x, y, z) = x^3 + a_1 y^3 + a_2 z^3 + a_3 x^2 y + a_4 x y^2 + a_5 x^2 z + a_6 x z^2 +
a_7 y z^2 + a_8 y^2 z$ with binary coefficients $a \in \mathbb{F}_2^8$. -/
def cubicTemplate {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2) (x y z : K) : K :=
  x ^ 3 + ((a 0).val : K) * y ^ 3 + ((a 1).val : K) * z ^ 3 +
    ((a 2).val : K) * (x ^ 2 * y) + ((a 3).val : K) * (x * y ^ 2) +
    ((a 4).val : K) * (x ^ 2 * z) + ((a 5).val : K) * (x * z ^ 2) +
    ((a 6).val : K) * (y * z ^ 2) + ((a 7).val : K) * (y ^ 2 * z)

/-- Definitional unfolding of `cubicTemplate`. -/
theorem cubicTemplate_def {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2) (x y z : K) :
    cubicTemplate a x y z =
      x ^ 3 + ((a 0).val : K) * y ^ 3 + ((a 1).val : K) * z ^ 3 +
        ((a 2).val : K) * (x ^ 2 * y) + ((a 3).val : K) * (x * y ^ 2) +
        ((a 4).val : K) * (x ^ 2 * z) + ((a 5).val : K) * (x * z ^ 2) +
        ((a 6).val : K) * (y * z ^ 2) + ((a 7).val : K) * (y ^ 2 * z) := by
  rfl

/-- Evaluation characterization of `cubicTemplate`. -/
@[simp, grind =]
theorem cubicTemplate_apply {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2) (x y z : K) :
    cubicTemplate a x y z =
      x ^ 3 + ((a 0).val : K) * y ^ 3 + ((a 1).val : K) * z ^ 3 +
        ((a 2).val : K) * (x ^ 2 * y) + ((a 3).val : K) * (x * y ^ 2) +
        ((a 4).val : K) * (x ^ 2 * z) + ((a 5).val : K) * (x * z ^ 2) +
        ((a 6).val : K) * (y * z ^ 2) + ((a 7).val : K) * (y ^ 2 * z) := by
  rfl

/-- The multivariate polynomial in $K[X_0, X_1, X_2]$ realizing `cubicTemplate`. -/
@[expose]
noncomputable def cubicTemplatePoly (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.C ((a 0).val : K) * MvPolynomial.X 1 ^ 3 +
    MvPolynomial.C ((a 1).val : K) * MvPolynomial.X 2 ^ 3 +
    MvPolynomial.C ((a 2).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
    MvPolynomial.C ((a 3).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
    MvPolynomial.C ((a 4).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) +
    MvPolynomial.C ((a 5).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) +
    MvPolynomial.C ((a 6).val : K) * (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) +
    MvPolynomial.C ((a 7).val : K) * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2)

/-- Definitional unfolding of `cubicTemplatePoly`. -/
theorem cubicTemplatePoly_def (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) :
    cubicTemplatePoly K a =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.C ((a 0).val : K) * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C ((a 1).val : K) * MvPolynomial.X 2 ^ 3 +
        MvPolynomial.C ((a 2).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
        MvPolynomial.C ((a 3).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.C ((a 4).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) +
        MvPolynomial.C ((a 5).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) +
        MvPolynomial.C ((a 6).val : K) * (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) +
        MvPolynomial.C ((a 7).val : K) * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) :=
  rfl

/-- `cubicTemplatePoly` is homogeneous of degree $3$. -/
theorem cubicTemplatePoly_isHomogeneous (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) :
    (cubicTemplatePoly K a).IsHomogeneous 3 := by
  have hx : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
    fun i ↦ MvPolynomial.isHomogeneous_X K i
  repeat' apply MvPolynomial.IsHomogeneous.add
  · exact (hx 0).pow 3
  · exact ((hx 1).pow 3).C_mul _
  · exact ((hx 2).pow 3).C_mul _
  · exact (((hx 0).pow 2).mul (hx 1)).C_mul _
  · exact ((hx 0).mul ((hx 1).pow 2)).C_mul _
  · exact (((hx 0).pow 2).mul (hx 2)).C_mul _
  · exact ((hx 0).mul ((hx 2).pow 2)).C_mul _
  · exact ((hx 1).mul ((hx 2).pow 2)).C_mul _
  · exact (((hx 1).pow 2).mul (hx 2)).C_mul _

/-- Evaluating `cubicTemplatePoly` at `![x, y, z]` recovers `cubicTemplate`. -/
@[simp, grind =]
theorem eval_cubicTemplatePoly {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2) (x y z : K) :
    MvPolynomial.eval ![x, y, z] (cubicTemplatePoly K a) = cubicTemplate a x y z := by
  simp [cubicTemplatePoly, cubicTemplate]

/-- `cubicTemplate` is evaluation $3$-homogeneous in `(x, y, z)`. -/
theorem cubicTemplate_smul {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2) (c x y z : K) :
    cubicTemplate a (c * x) (c * y) (c * z) = c ^ 3 * cubicTemplate a x y z := by
  have h1 : ![c * x, c * y, c * z] = c • ![x, y, z] := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [← eval_cubicTemplatePoly, h1, isHomogeneous_eval_smul (cubicTemplatePoly_isHomogeneous K a),
    eval_cubicTemplatePoly]

end HomogeneousAndRotation

/-! ### 2. Trace Functions and Root Criteria on `GaloisField 2 m` -/

section TraceAndRoots

/-- The absolute binary trace $\mathrm{Tr}_m : \mathbb{F}_{2^m} \to \mathbb{F}_2$ on
`GaloisField 2 m`. -/
noncomputable def absTrace (m : ℕ) : GaloisField 2 m →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (GaloisField 2 m)

/-- Definitional unfolding of `absTrace`. -/
theorem absTrace_def (m : ℕ) :
    absTrace m = Algebra.trace (ZMod 2) (GaloisField 2 m) := by
  rfl

/-- Applying `absTrace m` equals `Algebra.trace (ZMod 2) (GaloisField 2 m)`. -/
@[simp, grind =]
theorem absTrace_apply (m : ℕ) (x : GaloisField 2 m) :
    absTrace m x = Algebra.trace (ZMod 2) (GaloisField 2 m) x := by
  rfl

/-- Additivity of the relative trace $\mathrm{Tr}_{F/K}(\alpha + \beta)$. -/
theorem trace_add {K F : Type*} [Field K] [Field F] [Algebra K F] (α β : F) :
    Algebra.trace K F (α + β) = Algebra.trace K F α + Algebra.trace K F β :=
  map_add (Algebra.trace K F) α β

/-- $K$-linearity of the relative trace $\mathrm{Tr}_{F/K}(c \alpha)$. -/
theorem trace_smul {K F : Type*} [Field K] [Field F] [Algebra K F] (c : K) (α : F) :
    Algebra.trace K F (c • α) = c * Algebra.trace K F α := by
  simp [smul_eq_mul]

/-- Frobenius invariance of the relative trace: $\mathrm{Tr}_{F/K}(\alpha^{|K|}) =
\mathrm{Tr}_{F/K}(\alpha)$ for finite extensions of finite fields. -/
theorem trace_pow_card {K F : Type*} [Field K] [Field F] [Finite F] [Algebra K F] (α : F) :
    Algebra.trace K F (α ^ Nat.card K) = Algebra.trace K F α :=
  FiniteField.trace_pow_natCard α

/-- Explicit Frobenius-sum formula for the binary absolute trace on `GaloisField 2 m` ($m > 0$). -/
theorem algebraMap_absTrace_eq_sum_pow {m : ℕ} (hm : 0 < m) (x : GaloisField 2 m) :
    algebraMap (ZMod 2) (GaloisField 2 m) (absTrace m x) =
      ∑ i ∈ Finset.range m, x ^ (2 ^ i) := by
  rw [absTrace_apply, FiniteField.algebraMap_trace_eq_sum_pow,
    GaloisField.finrank 2 hm.ne', Nat.card_zmod]

/-- When $m$ is odd, $\mathrm{Tr}_m(1) = 1$ in `GaloisField 2 m`. -/
theorem absTrace_one_of_odd {m : ℕ} (hm : Odd m) :
    absTrace m 1 = 1 := by
  have hpos : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  rw [absTrace_apply]
  apply FiniteField.trace_one_eq_one_of_odd_finrank
  rwa [GaloisField.finrank 2 hpos]

/-- Specialization of the trace character sum to `GaloisField 2 m` ($m > 0$): the sum equals
$2^m$ for $\alpha = 0$ and $0$ for $\alpha \neq 0$. -/
theorem sum_neg_one_pow_absTrace_mul {m : ℕ} (hm : 0 < m) (α : GaloisField 2 m) :
    let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
    let _ : DecidableEq (GaloisField 2 m) := Classical.decEq _
    ∑ ω : GaloisField 2 m, (-1 : ℤ) ^ (absTrace m (α * ω)).val =
      if α = 0 then (2 ^ m : ℤ) else 0 := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  simp only [absTrace_apply]
  rw [show (2 ^ m : ℤ) = (Fintype.card (GaloisField 2 m) : ℤ) by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm.ne']; norm_cast]
  exact FiniteField.sum_neg_one_pow_trace_mul α

/-- Specialization of the quadratic root criterion to `GaloisField 2 n`: for $a \neq 0$,
$x^2 + a x + b = 0$ has no solution in `GaloisField 2 n` iff `absTrace n (a⁻¹ ^ 2 * b) ≠ 0`. -/
theorem not_exists_quad_root_iff_absTrace_ne_zero {n : ℕ} {a b : GaloisField 2 n} (ha : a ≠ 0) :
    (¬ ∃ x : GaloisField 2 n, x ^ 2 + a * x + b = 0) ↔ absTrace n (a⁻¹ ^ 2 * b) ≠ 0 := by
  rw [absTrace_apply]
  exact FiniteField.not_exists_quad_root_iff_trace_ne_zero ha

/-- Specialization of the Berlekamp–Rumsey–Solomon criterion to `GaloisField 2 n`: for $b \neq 0$,
$x^3 + a x + b = 0$ has a unique solution in `GaloisField 2 n` iff
`absTrace n (a ^ 3 / b ^ 2 + 1) ≠ 0`. -/
theorem existsUnique_cubic_root_iff_absTrace_ne_zero {n : ℕ} (a : GaloisField 2 n)
    {b : GaloisField 2 n} (hb : b ≠ 0) :
    (∃! x : GaloisField 2 n, x ^ 3 + a * x + b = 0) ↔ absTrace n (a ^ 3 / b ^ 2 + 1) ≠ 0 := by
  rw [absTrace_apply]
  exact FiniteField.existsUnique_cubic_root_iff_trace_ne_zero a hb

end TraceAndRoots

/-! ### 3. Sylvester Matrix and Resultant Connected to `Polynomial.sylvester` & `resultant` -/

section SylvesterAndResultant

/-- The $(m + n) \times (m + n)$ Sylvester matrix of two polynomials $f, g \in R[X]$ of formal
degrees $n$ and $m$ respectively, arranged with descending powers across columns: the first $m$
rows hold shifted coefficients of $f$ from $f_n$ down to $f_0$, and the last $n$ rows hold shifted
coefficients of $g$ from $g_m$ down to $g_0$. -/
def sylvesterMatrix {R : Type*} [Semiring R] (n m : ℕ) (f g : R[X]) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j ↦ i.addCases
    (fun i₀ ↦ if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + n then f.coeff (n + i₀.1 - j.1) else 0)
    (fun i₀ ↦ if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + m then g.coeff (m + i₀.1 - j.1) else 0)

/-- Definitional unfolding of `sylvesterMatrix`. -/
theorem sylvesterMatrix_def {R : Type*} [Semiring R] (n m : ℕ) (f g : R[X]) :
    sylvesterMatrix n m f g = Matrix.of fun i j ↦ i.addCases
      (fun i₀ ↦ if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + n then f.coeff (n + i₀.1 - j.1) else 0)
      (fun i₀ ↦ if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + m then g.coeff (m + i₀.1 - j.1) else 0) := by
  rfl

/-- Top $m$ rows of `sylvesterMatrix`. -/
@[simp, grind =]
theorem sylvesterMatrix_castAdd {R : Type*} [Semiring R] (n m : ℕ) (f g : R[X])
    (i₀ : Fin m) (j : Fin (m + n)) :
    sylvesterMatrix n m f g (Fin.castAdd n i₀) j =
      if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + n then f.coeff (n + i₀.1 - j.1) else 0 := by
  simp [sylvesterMatrix]

/-- Bottom $n$ rows of `sylvesterMatrix`. -/
@[simp, grind =]
theorem sylvesterMatrix_natAdd {R : Type*} [Semiring R] (n m : ℕ) (f g : R[X])
    (i₀ : Fin n) (j : Fin (m + n)) :
    sylvesterMatrix n m f g (Fin.natAdd m i₀) j =
      if i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + m then g.coeff (m + i₀.1 - j.1) else 0 := by
  simp [sylvesterMatrix]

/-- Row-reversal permutation on `Fin (m + n)` reversing the top `m` rows and the bottom `n` rows
separately, aligning descending-degree and ascending-degree Sylvester matrices. -/
def sylvesterRowPerm (n m : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans finSumFinEquiv)

private lemma sylvesterRowPerm_symm_castAdd (n m : ℕ) (i₀ : Fin m) :
    (sylvesterRowPerm n m).symm (Fin.castAdd n i₀) = Fin.castAdd n i₀.rev := by
  simp [sylvesterRowPerm]

private lemma sylvesterRowPerm_symm_natAdd (n m : ℕ) (i₀ : Fin n) :
    (sylvesterRowPerm n m).symm (Fin.natAdd m i₀) = Fin.natAdd m i₀.rev := by
  simp [sylvesterRowPerm]

/-- **Bridge to Mathlib's `Polynomial.sylvester`**: the descending-degree Sylvester matrix
`sylvesterMatrix n m f g` equals the transpose of `(Polynomial.sylvester g f m n)` reindexed along
`sylvesterRowPerm n m` on rows and `Fin.revPerm` on columns. -/
theorem sylvesterMatrix_eq_transpose_reindex_sylvester {R : Type*} [Semiring R] (n m : ℕ)
    (f g : R[X]) :
    sylvesterMatrix n m f g =
      (Polynomial.sylvester g f m n).transpose.reindex (sylvesterRowPerm n m) Fin.revPerm := by
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₀ ↦ ?_) i
  · rw [sylvesterMatrix_castAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
      sylvesterRowPerm_symm_castAdd, Fin.revPerm_symm, Matrix.transpose_apply]
    simp only [Fin.revPerm_apply, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
      Set.mem_Icc]
    have hi : i₀.1 < m := i₀.isLt
    have hj : j.1 < m + n := j.isLt
    have hirev : (i₀.rev : ℕ) = m - (i₀.1 + 1) := Fin.val_rev i₀
    have hjrev : (j.rev : ℕ) = m + n - (j.1 + 1) := Fin.val_rev j
    have hcond : ((i₀.rev : ℕ) ≤ (j.rev : ℕ) ∧ (j.rev : ℕ) ≤ (i₀.rev : ℕ) + n) ↔
        (i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + n) := by
      rw [hirev, hjrev]
      omega
    simp only [hcond]
    split_ifs with h1
    · congr 1
      rw [hirev, hjrev]
      omega
    · rfl
  · rw [sylvesterMatrix_natAdd, Matrix.reindex_apply, Matrix.submatrix_apply,
      sylvesterRowPerm_symm_natAdd, Fin.revPerm_symm, Matrix.transpose_apply]
    simp only [Fin.revPerm_apply, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
      Set.mem_Icc]
    have hi : i₀.1 < n := i₀.isLt
    have hj : j.1 < m + n := j.isLt
    have hirev : (i₀.rev : ℕ) = n - (i₀.1 + 1) := Fin.val_rev i₀
    have hjrev : (j.rev : ℕ) = m + n - (j.1 + 1) := Fin.val_rev j
    have hcond : ((i₀.rev : ℕ) ≤ (j.rev : ℕ) ∧ (j.rev : ℕ) ≤ (i₀.rev : ℕ) + m) ↔
        (i₀.1 ≤ j.1 ∧ j.1 ≤ i₀.1 + m) := by
      rw [hirev, hjrev]
      omega
    simp only [hcond]
    split_ifs with h1
    · congr 1
      rw [hirev, hjrev]
      omega
    · rfl

/-- The formal-degree resultant $R(f, g)$ of $f, g \in R[X]$ of formal degrees $n, m$, defined as
the determinant of `sylvesterMatrix n m f g`. -/
noncomputable def sylvesterResultant {R : Type*} [CommRing R] (n m : ℕ) (f g : R[X]) : R :=
  (sylvesterMatrix n m f g).det

/-- Definitional unfolding of `sylvesterResultant`. -/
theorem sylvesterResultant_def {R : Type*} [CommRing R] (n m : ℕ) (f g : R[X]) :
    sylvesterResultant n m f g = (sylvesterMatrix n m f g).det := by
  rfl

/-- Permutation sign relating `sylvesterResultant n m f g` and `Polynomial.resultant g f m n`. -/
def sylvesterResultantSign (n m : ℕ) : ℤˣ :=
  Equiv.Perm.sign ((Fin.revPerm : Equiv.Perm (Fin (m + n))).trans (sylvesterRowPerm n m).symm)

/-- **Bridge to Mathlib's `Polynomial.resultant`**: `sylvesterResultant n m f g` equals the unit
sign `sylvesterResultantSign n m` times `Polynomial.resultant g f m n`. -/
theorem sylvesterResultant_eq_sign_mul_resultant {R : Type*} [CommRing R] (n m : ℕ) (f g : R[X]) :
    sylvesterResultant n m f g =
      ((sylvesterResultantSign n m : ℤ) : R) * Polynomial.resultant g f m n := by
  rw [sylvesterResultant_def, sylvesterMatrix_eq_transpose_reindex_sylvester, Matrix.det_reindex,
    Matrix.det_transpose]
  rfl

private lemma int_unit_cast_mul_self {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- `sylvesterResultant n m f g` vanishes if and only if `Polynomial.resultant g f m n` vanishes. -/
theorem sylvesterResultant_eq_zero_iff_resultant_eq_zero {R : Type*} [CommRing R] (n m : ℕ)
    (f g : R[X]) :
    sylvesterResultant n m f g = 0 ↔ Polynomial.resultant g f m n = 0 := by
  rw [sylvesterResultant_eq_sign_mul_resultant]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]⟩
  have hmul := congrArg (((sylvesterResultantSign n m : ℤ) : R) * ·) h
  simpa [← mul_assoc, int_unit_cast_mul_self] using hmul

/-- Over any commutative ring $R$ of characteristic $2$, `-1 = 1`, so `sylvesterResultant n m f g`
is literally equal to `Polynomial.resultant f g n m`. -/
theorem sylvesterResultant_eq_resultant_of_charP_two {R : Type*} [CommRing R] [CharP R 2]
    (n m : ℕ) (f g : R[X]) :
    sylvesterResultant n m f g = Polynomial.resultant f g n m := by
  have hneg1 : (-1 : R) = 1 := by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc (-1 : R) = 1 - 2 := by ring
      _ = 1 := by rw [h2, sub_zero]
  have hunit (u : ℤˣ) : ((u : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [hneg1]
  rw [sylvesterResultant_eq_sign_mul_resultant, hunit, one_mul, Polynomial.resultant_comm, hneg1,
    one_pow, one_mul]

/-- The bivariate elimination resultant $R_y(F, G) \in R[X]$ with respect to the outer variable
$y$ of $F, G \in R[X][X]$ of formal $y$-degrees $n$ and $m$. -/
noncomputable def resultantY {R : Type*} [CommRing R] (n m : ℕ) (F G : R[X][X]) : R[X] :=
  sylvesterResultant n m F G

/-- Definitional unfolding of `resultantY`. -/
theorem resultantY_def {R : Type*} [CommRing R] (n m : ℕ) (F G : R[X][X]) :
    resultantY n m F G = sylvesterResultant n m F G := by
  rfl

/-- Bridge between `resultantY` and `Polynomial.resultant`. -/
theorem resultantY_eq_sign_mul_resultant {R : Type*} [CommRing R] (n m : ℕ) (F G : R[X][X]) :
    resultantY n m F G =
      ((sylvesterResultantSign n m : ℤ) : R[X]) * Polynomial.resultant G F m n := by
  rw [resultantY_def, sylvesterResultant_eq_sign_mul_resultant]

/-- **Ideal membership of the resultant**: for $0 < m + n$ and polynomials $f, g \in R[X]$ with
$\deg f \le n$ and $\deg g \le m$, $C(R(f, g))$ belongs to the ideal generated by $f$ and $g$, i.e.
there exist $u, v \in R[X]$ such that $u f + v g = C(R(f, g))$. -/
theorem exists_mul_add_mul_eq_C_sylvesterResultant {R : Type*} [CommRing R] {n m : ℕ}
    (hpos : 0 < m + n) {f g : R[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ m) :
    ∃ u v : R[X], u * f + v * g = C (sylvesterResultant n m f g) := by
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant g f hg hf (by omega : m ≠ 0 ∨ n ≠ 0)
  let ε : R := ((sylvesterResultantSign n m : ℤ) : R)
  refine ⟨C ε * q, C ε * p, ?_⟩
  calc (C ε * q) * f + (C ε * p) * g
      = C ε * (g * p + f * q) := by ring
    _ = C ε * C (Polynomial.resultant g f m n) := by rw [hpq]
    _ = C (sylvesterResultant n m f g) := by
        rw [← C_mul, sylvesterResultant_eq_sign_mul_resultant]

/-- `C (sylvesterResultant n m f g)` lies in `Ideal.span {f, g}` whenever $0 < m + n$,
$\deg f \le n$, and $\deg g \le m$. -/
theorem C_sylvesterResultant_mem_ideal_span {R : Type*} [CommRing R] {n m : ℕ}
    (hpos : 0 < m + n) {f g : R[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ m) :
    C (sylvesterResultant n m f g) ∈ Ideal.span ({f, g} : Set R[X]) := by
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_C_sylvesterResultant hpos hf hg
  rw [← huv]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ u (Ideal.subset_span (Set.mem_insert f {g})))
    (Ideal.mul_mem_left _ v (Ideal.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g))))

/-- **Common-root vanishing of the resultant**: if $0 < m + n$, $\deg f \le n$, $\deg g \le m$,
and $f(r) = 0 = g(r)$ for some $r \in R$, then $R(f, g) = 0$. -/
theorem sylvesterResultant_eq_zero_of_common_root {R : Type*} [CommRing R] {n m : ℕ}
    (hpos : 0 < m + n) {f g : R[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ m)
    {r : R} (hfr : f.eval r = 0) (hgr : g.eval r = 0) :
    sylvesterResultant n m f g = 0 := by
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_C_sylvesterResultant hpos hf hg
  have hev := congrArg (Polynomial.eval r) huv
  simp only [eval_add, eval_mul, hfr, hgr, mul_zero, add_zero, eval_C] at hev
  exact hev.symm

/-- `C (resultantY n m F G)` lies in `Ideal.span {F, G}` in $R[X][Y]$ whenever $0 < m + n$,
$\deg_y F \le n$, and $\deg_y G \le m$. -/
theorem resultantY_mem_ideal_span {R : Type*} [CommRing R] {n m : ℕ} (hpos : 0 < m + n)
    {F G : R[X][X]} (hF : F.natDegree ≤ n) (hG : G.natDegree ≤ m) :
    C (resultantY n m F G) ∈ Ideal.span ({F, G} : Set R[X][X]) := by
  rw [resultantY_def]
  exact C_sylvesterResultant_mem_ideal_span hpos hF hG

/-- **Bivariate elimination**: for $F, G \in R[x][y]$ of formal $y$-degrees $n, m$ ($0 < m + n$),
if $(a, b) \in R^2$ is a common root of $F$ and $G$, then $R_y(F, G)(a) = 0$. -/
theorem resultantY_eval_eq_zero_of_common_root {R : Type*} [CommRing R] {n m : ℕ} (hpos : 0 < m + n)
    {F G : R[X][X]} (hF : F.natDegree ≤ n) (hG : G.natDegree ≤ m) {a b : R}
    (hFa : (F.map (Polynomial.evalRingHom a)).eval b = 0)
    (hGa : (G.map (Polynomial.evalRingHom a)).eval b = 0) :
    (resultantY n m F G).eval a = 0 := by
  rw [resultantY_def]
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_C_sylvesterResultant hpos hF hG
  have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom a)) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.coe_evalRingHom] at hmap
  have hev := congrArg (Polynomial.eval b) hmap
  simp only [eval_add, eval_mul, hFa, hGa, mul_zero, add_zero, eval_C] at hev
  exact hev.symm

end SylvesterAndResultant

/-! ### 4. Permutability Criteria, Homogeneity Obstruction, and Odd-Degree Cube Equivalence -/

section PermutabilityAndHomogeneity

/-- Composing a map on the left and right with bijections preserves bijectivity. -/
theorem bijective_comp_iff {α β γ δ : Type*} {φ : α → β} {ψ : γ → δ} (F : β → γ)
    (hφ : Function.Bijective φ) (hψ : Function.Bijective ψ) :
    Function.Bijective (ψ ∘ F ∘ φ) ↔ Function.Bijective F := by
  refine ⟨fun h ↦ ?_, fun h ↦ hψ.comp (h.comp hφ)⟩
  have h1 : Function.Bijective (F ∘ φ) :=
    ⟨fun x y hxy ↦ h.1 (congrArg ψ hxy), fun z ↦ by
      obtain ⟨x, hx⟩ := h.2 (ψ z)
      exact ⟨x, hψ.1 hx⟩⟩
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := hφ.2 x
    obtain ⟨y', rfl⟩ := hφ.2 y
    exact congrArg φ (h1.1 hxy)
  · obtain ⟨x', hx'⟩ := h1.2 z
    exact ⟨φ x', hx'⟩

/-- Specialization of composition-invariance of bijectivity to maps on triples $K^3 \to K^3$. -/
theorem bijective_comp_iff_prod {K : Type*} {φ ψ : K × K × K → K × K × K}
    (F : K × K × K → K × K × K) (hφ : Function.Bijective φ) (hψ : Function.Bijective ψ) :
    Function.Bijective (ψ ∘ F ∘ φ) ↔ Function.Bijective F :=
  bijective_comp_iff F hφ hψ

/-- A map $F : K^3 \to K^3$ is bijective if and only if $F(x, y, z) = (a, b, c)$ has a unique
solution for every $(a, b, c) \in K^3$. -/
theorem bijective_iff_existsUnique {K : Type*} (F : K × K × K → K × K × K) :
    Function.Bijective F ↔ ∀ a b c : K, ∃! p : K × K × K, F p = (a, b, c) := by
  rw [Function.bijective_iff_existsUnique]
  exact ⟨fun h a b c ↦ h (a, b, c), fun h ⟨a, b, c⟩ ↦ h a b c⟩

/-- Over a finite additive group $K$, $F : K^3 \to K^3$ is a permutation if and only if
$F(x, y, z) = F(x + a, y + b, z + c)$ has no solution for any $(a, b, c) \neq (0, 0, 0)$. -/
theorem bijective_iff_no_shift_solution {K : Type*} [AddCommGroup K] [Finite K]
    (F : K × K × K → K × K × K) :
    Function.Bijective F ↔
      ∀ a b c : K, (a, b, c) ≠ (0, 0, 0) →
        ¬ ∃ x y z : K, F (x, y, z) = F (x + a, y + b, z + c) := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · rintro hinj a b c hne ⟨x, y, z, h⟩
    have heq : (x, y, z) = (x + a, y + b, z + c) := hinj h
    rcases Prod.ext_iff.mp heq with ⟨hx, hyz⟩
    rcases Prod.ext_iff.mp hyz with ⟨hy, hz⟩
    exact hne (by simp [left_eq_add.mp hx, left_eq_add.mp hy, left_eq_add.mp hz])
  · rintro h ⟨x, y, z⟩ ⟨x', y', z'⟩ hpq
    by_contra hne
    have hshift : (x' - x, y' - y, z' - z) ≠ (0, 0, 0) := fun h0 ↦ hne (by
      rcases Prod.ext_iff.mp h0 with ⟨h1, h23⟩
      rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
      simp [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3])
    exact h (x' - x) (y' - y) (z' - z) hshift ⟨x, y, z, by simpa [add_sub_cancel] using hpq⟩

private lemma exists_unit_ne_one_pow_eq_one {K : Type*} [Field K] [Finite K] {d : ℕ}
    (hd : 0 < d) (hgcd : ¬ Nat.Coprime d (Nat.card K - 1)) :
    ∃ u : K, u ≠ 1 ∧ u ^ d = 1 := by
  let _ : Fintype K := Fintype.ofFinite K
  let k := Nat.gcd d (Nat.card K - 1)
  have hk_gt : 1 < k := by
    have hk_ne : k ≠ 1 := hgcd
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ hd
    omega
  have hcard_gt : 1 < Nat.card K := Finite.one_lt_card
  have hq_pos : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt hcard_gt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  let m := (Nat.card K - 1) / k
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.gcd_dvd_right _ _)) (by omega)
  have hm_lt : m < orderOf g := by
    rw [hord]
    exact Nat.div_lt_self hq_pos hk_gt
  let u : Kˣ := g ^ m
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hu1
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hm_pos hdvd) hm_lt
  have hu_pow : u ^ d = 1 := by
    dsimp [u, m]
    rw [← pow_mul]
    have hmul : (Nat.card K - 1) / k * d = (Nat.card K - 1) * (d / k) := by
      have hk1 : k ∣ Nat.card K - 1 := Nat.gcd_dvd_right d (Nat.card K - 1)
      have hk2 : k ∣ d := Nat.gcd_dvd_left d (Nat.card K - 1)
      calc (Nat.card K - 1) / k * d
          = (Nat.card K - 1) / k * (k * (d / k)) := by rw [Nat.mul_div_cancel' hk2]
        _ = ((Nat.card K - 1) / k * k) * (d / k) := by ring
        _ = (Nat.card K - 1) * (d / k) := by rw [Nat.div_mul_cancel hk1]
    rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  refine ⟨(u : K), fun h ↦ hu_ne (Units.ext h), ?_⟩
  rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]

/-- **Homogeneity obstruction to permutability**: if $f : K^3 \to K$ is evaluation
$d$-homogeneous ($d > 0$) over a finite field $K$ with $\gcd(d, |K| - 1) \neq 1$, then the
rotatable map $(f(x, y, z), f(y, z, x), f(z, x, y))$ is not a permutation of $K^3$. -/
theorem not_bijective_rotatableTriple_of_isEvalHomogeneous {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 0 < d) {f : K → K → K → K}
    (hf : IsEvalHomogeneous d (fun x : Fin 3 → K ↦ f (x 0) (x 1) (x 2)))
    (hgcd : ¬ Nat.Coprime d (Nat.card K - 1)) :
    ¬ Function.Bijective (rotatableTriple f) := by
  rw [isEvalHomogeneous_iff] at hf
  obtain ⟨u, hu_ne, hu_pow⟩ := exists_unit_ne_one_pow_eq_one hd hgcd
  intro hbij
  have hscale : ∀ x y z : K, f (u * x) (u * y) (u * z) = f x y z := by
    intro x y z
    have h := hf u ![x, y, z]
    simpa [Pi.smul_def, smul_eq_mul, hu_pow] using h
  have h111 : f u u u = f 1 1 1 := by
    simpa only [mul_one] using hscale 1 1 1
  have heq : rotatableTriple f (u, u, u) = rotatableTriple f (1, 1, 1) := by
    simp only [rotatableTriple_apply, h111]
  have hp : (u, u, u) = (1, 1, 1) := hbij.1 heq
  exact hu_ne (Prod.ext_iff.mp hp).1

/-- **Homogeneity obstruction for multivariate polynomials**: if $\varphi \in K[X_0, X_1, X_2]$ is
$d$-homogeneous ($d > 0$) over a finite field $K$ with $\gcd(d, |K| - 1) \neq 1$, then the
rotatable map induced by $\varphi$ is not a permutation of $K^3$. -/
theorem not_bijective_rotatableTriple_of_not_coprime {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 0 < d) {φ : MvPolynomial (Fin 3) K} (hφ : φ.IsHomogeneous d)
    (hgcd : ¬ Nat.Coprime d (Nat.card K - 1)) :
    ¬ Function.Bijective (rotatableTriple (fun x y z ↦ MvPolynomial.eval ![x, y, z] φ)) := by
  refine not_bijective_rotatableTriple_of_isEvalHomogeneous hd ?_ hgcd
  rw [isEvalHomogeneous_iff]
  intro c x
  have hx : ![x 0, x 1, x 2] = x := by
    ext i
    fin_cases i <;> rfl
  have hcx : ![c * x 0, c * x 1, c * x 2] = c • x := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
  change MvPolynomial.eval ![c * x 0, c * x 1, c * x 2] φ =
    c ^ d * MvPolynomial.eval ![x 0, x 1, x 2] φ
  rw [hcx, hx]
  exact isHomogeneous_eval_smul hφ c x

/-- For even $m > 0$, no $3$-homogeneous polynomial over `GaloisField 2 m` yields a rotatable
permutation of `(GaloisField 2 m)³`. -/
theorem not_bijective_rotatableTriple_even_m {m : ℕ} (hm_pos : 0 < m) (hm : Even m)
    {φ : MvPolynomial (Fin 3) (GaloisField 2 m)} (hφ : φ.IsHomogeneous 3) :
    ¬ Function.Bijective (rotatableTriple (fun x y z ↦ MvPolynomial.eval ![x, y, z] φ)) := by
  refine not_bijective_rotatableTriple_of_not_coprime (by norm_num) hφ ?_
  rw [GaloisField.card 2 m hm_pos.ne', Nat.Coprime,
    FiniteField.gcd_three_two_pow_sub_one_of_even hm]
  decide

/-- On `GaloisField 2 m` with $m$ odd, $x \mapsto x^3$ is a permutation equivalence
`GaloisField 2 m ≃ GaloisField 2 m`. -/
noncomputable def cubeEquiv {m : ℕ} (hm : Odd m) : GaloisField 2 m ≃ GaloisField 2 m :=
  have hpos : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  (FiniteField.isPermutation_X_cube_of_odd_finrank (F := GaloisField 2 m)
    (by rwa [GaloisField.finrank 2 hpos])).toEquiv

/-- Evaluating `cubeEquiv hm x` gives `x ^ 3`. -/
@[simp, grind =]
theorem cubeEquiv_apply {m : ℕ} (hm : Odd m) (x : GaloisField 2 m) :
    cubeEquiv hm x = x ^ 3 := by
  simp [cubeEquiv]

end PermutabilityAndHomogeneity

end Papers.arxiv_2401_17094
