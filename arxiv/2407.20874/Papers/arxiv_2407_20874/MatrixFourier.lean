module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian, "On
   the MacWilliams Theorem over Codes and Lattices", arXiv:2407.20874,
   https://arxiv.org/abs/2407.20874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.InformationTheory.Coding.MacWilliams.Basic
import TauCeti.InformationTheory.Coding.MacWilliams.Normalized

/-!
# Finite Fourier Transform over the Matrix Ring and the $m$-Tuple MacWilliams Identity

Formalization of Section 1.1 and Section 2 of Zheng–Liu–Tian (`arXiv:2407.20874`),
"On the MacWilliams Theorem over Codes and Lattices".

## Main definitions

* `Papers.arxiv_2407_20874.univariateWeightEnumerator`: univariate Hamming weight enumerator
  $W_C(z) = \sum_{x \in C} z^{w(x)}$.
* `Papers.arxiv_2407_20874.effectiveLengthWeight`: effective length weight $ew(x)$ of a matrix
  $x \in F_q^{\kappa \times \iota}$ (the number of nonzero columns of $x$).
* `Papers.arxiv_2407_20874.blockCode`: product linear code $\underline{C} = \prod_i C_i$
  embedded as a submodule of $F_q^{\kappa \times \iota}$.
* `Papers.arxiv_2407_20874.effectiveWeightEnumerator`: $m$-tuple effective length weight
  enumerator $W_{\underline{C}}^{(m)}(z) = \sum_{x \in \underline{C}} z^{ew(x)}$.
* `Papers.arxiv_2407_20874.matrixPairing`: trace pairing
  $\langle x, y \rangle = \mathrm{Tr}(x^T y)$.
* `Papers.arxiv_2407_20874.matrixFourierTransform`: Definition 2.1, the finite Fourier transform
  $\mathrm{FT}f(x) = \sum_\xi f(\xi) \psi(\langle x, \xi \rangle)$ over $F_q^{\kappa \times \iota}$.

## Main results

* `Papers.arxiv_2407_20874.macWilliams_homogeneous` (Eq. 1.2) and
  `Papers.arxiv_2407_20874.macWilliams_univariate` (Eq. 1.1): classical MacWilliams identities
  recalled from `TauCeti.InformationTheory.Coding.MacWilliams.Normalized`.
* `Papers.arxiv_2407_20874.matrixFourierTransform_inversion` (`main.tex:169`): Fourier inversion
  on $F_q^{\kappa \times \iota}$.
* `Papers.arxiv_2407_20874.matrixFourierTransform_indicator_blockCode` (Lemma 2.1).
* `Papers.arxiv_2407_20874.poisson_summation_blockCode` (Lemma 2.2) and
  `Papers.arxiv_2407_20874.poisson_summation_linearCode` (Eq. 3.2).
* `Papers.arxiv_2407_20874.matrixFourierTransform_effectiveWeight` (Eq. 2.2 / 2.4).
* `Papers.arxiv_2407_20874.mTuple_macWilliams_identity` (Theorem 1 / Eq. 1.3) and
  `Papers.arxiv_2407_20874.mTuple_macWilliams_identity_hom` (homogeneous form, `main.tex:70`).
-/

public section

namespace Papers.arxiv_2407_20874

open Finset Matrix MvPolynomial TauCeti

/-! ### Classical MacWilliams Identities (Section 1.1, Eqs. 1.1–1.2) -/

section ClassicalMacWilliams

variable {ι F K : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]

/-- Univariate Hamming weight enumerator $W_C(z) = \sum_{x \in C} z^{w(x)}$ evaluated in a
commutative ring `R`. -/
noncomputable def univariateWeightEnumerator {R : Type*} [CommRing R]
    (C : TauCeti.LinearCode F ι) (z : R) : R :=
  ∑ x ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm x

/-- Expansion of `univariateWeightEnumerator C z` as a finite sum over `C`. -/
theorem univariateWeightEnumerator_eq_sum {R : Type*} [CommRing R]
    (C : TauCeti.LinearCode F ι) (z : R) :
    univariateWeightEnumerator C z =
      ∑ x ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm x := by
  rw [univariateWeightEnumerator]

/-- Connection between `univariateWeightEnumerator` and `TauCeti`'s `Set.weightPolynomial`. -/
theorem univariateWeightEnumerator_eq_aeval_weightPolynomial {R : Type*} [CommRing R]
    (C : TauCeti.LinearCode F ι) (z : R) :
    univariateWeightEnumerator C z =
      Polynomial.aeval z (C : Set (ι → F)).weightPolynomial := by
  rw [← Set.aeval_weightEnumerator, Set.weightEnumerator_eq_sum (C : Set (ι → F)).toFinite]
  simp [univariateWeightEnumerator, map_sum, map_mul, map_pow]

/-- Connection between `univariateWeightEnumerator` and `TauCeti`'s homogeneous
`Set.weightEnumerator` evaluated at `![1, z]`. -/
theorem univariateWeightEnumerator_eq_aeval_weightEnumerator {R : Type*} [CommRing R]
    (C : TauCeti.LinearCode F ι) (z : R) :
    univariateWeightEnumerator C z =
      MvPolynomial.aeval ![1, z] (C : Set (ι → F)).weightEnumerator := by
  rw [univariateWeightEnumerator, Set.weightEnumerator_eq_sum (C : Set (ι → F)).toFinite]
  simp [map_sum, map_mul, map_pow]

/-- Evaluation of `TauCeti`'s homogeneous weight enumerator `W_C(X, Y)`.
Note: Section 1.1 (`main.tex:42`) writes `(z₁, z₂)` in reversed argument order `(Y, X)`, whereas
Section 1.3 (`main.tex:134`) and Section 4 (`main.tex:421, 556`) use the standard `(X, Y)` order
matching `Set.weightEnumerator`. -/
theorem aeval_weightEnumerator_eq_sum {R : Type*} [CommRing R]
    (C : TauCeti.LinearCode F ι) (X Y : R) :
    MvPolynomial.aeval ![X, Y] (C : Set (ι → F)).weightEnumerator =
      ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset,
        X ^ (Fintype.card ι - hammingNorm c) * Y ^ hammingNorm c := by
  rw [Set.weightEnumerator_eq_sum (C : Set (ι → F)).toFinite]
  simp [map_sum, map_mul, map_pow]

/-- Eq. (1.2) (`main.tex:50`): homogeneous MacWilliams identity recalled directly from
`TauCeti.InformationTheory.Coding.MacWilliams.Normalized`. Using the `(z₂, z₁)` order of
`Set.weightEnumerator`, $W_{C^\perp}(z_2, z_1) = |C|^{-1} W_C(z_2 + (q-1)z_1, z_2 - z_1)$. -/
theorem macWilliams_homogeneous [CommRing K] [Algebra ℚ K]
    (C : TauCeti.LinearCode F ι) (z₁ z₂ : K) :
    MvPolynomial.aeval ![z₂, z₁] (C.euclideanDual : Set (ι → F)).weightEnumerator =
      (Nat.card C : ℚ)⁻¹ •
        MvPolynomial.aeval ![z₂ + (Nat.card F - 1 : K) * z₁, z₂ - z₁]
          (C : Set (ι → F)).weightEnumerator :=
  Submodule.aeval_weightEnumerator_euclideanDual C z₂ z₁

end ClassicalMacWilliams

section ClassicalMacWilliamsUnivariate

variable {ι F K : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]

/-- Eq. (1.1) (`main.tex:46`): univariate MacWilliams identity over any characteristic-zero field,
guarded against division by zero via `1 + (q - 1) * z ≠ 0`. -/
theorem macWilliams_univariate [Field K] [CharZero K]
    (C : TauCeti.LinearCode F ι) {z : K}
    (hz : 1 + ((Fintype.card F : K) - 1) * z ≠ 0) :
    univariateWeightEnumerator C.euclideanDual z =
      (Nat.card C : K)⁻¹ *
        ((1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
          univariateWeightEnumerator C
            ((1 - z) / (1 + ((Fintype.card F : K) - 1) * z))) := by
  have hhom := Submodule.aeval_weightEnumerator_euclideanDual (A := K) C 1 z
  rw [univariateWeightEnumerator_eq_aeval_weightEnumerator C.euclideanDual z, hhom,
    Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, Nat.card_eq_fintype_card (α := F),
    aeval_weightEnumerator_eq_sum C, univariateWeightEnumerator]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hpow :
      (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι =
        (1 + ((Fintype.card F : K) - 1) * z) ^ (Fintype.card ι - hammingNorm c) *
          (1 + ((Fintype.card F : K) - 1) * z) ^ hammingNorm c := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  rw [div_pow, hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

end ClassicalMacWilliamsUnivariate

/-! ### Matrix Pairing, Effective Length Weight, and Block Codes (Section 1.1 & Section 2) -/

section BlockCodeBasic

variable {κ ι F : Type*} [Field F]

/-- The block linear code
$\underline{C} = C_1 \times \dots \times C_m \subseteq F^{\kappa \times \iota}$ whose `i`-th row
belongs to `C i` for each `i : κ`. -/
def blockCode (C : κ → TauCeti.LinearCode F ι) : Submodule F (Matrix κ ι F) where
  carrier := {x | ∀ i : κ, x i ∈ C i}
  add_mem' hx hy i := (C i).add_mem (hx i) (hy i)
  zero_mem' i := (C i).zero_mem
  smul_mem' a _ hx i := (C i).smul_mem a (hx i)

/-- Membership in `blockCode C` is row-wise membership in each `C i`. -/
@[simp]
theorem mem_blockCode {C : κ → TauCeti.LinearCode F ι} {x : Matrix κ ι F} :
    x ∈ blockCode C ↔ ∀ i : κ, x i ∈ C i :=
  Iff.rfl

/-- The block dual code $\underline{C}^\perp = C_1^\perp \times \dots \times C_m^\perp$. -/
def blockCodeDual [Fintype ι] (C : κ → TauCeti.LinearCode F ι) :
    Submodule F (Matrix κ ι F) :=
  blockCode fun i ↦ (C i).euclideanDual

/-- Membership in `blockCodeDual C` is row-wise membership in each `(C i).euclideanDual`. -/
@[simp]
theorem mem_blockCodeDual [Fintype ι] {C : κ → TauCeti.LinearCode F ι} {x : Matrix κ ι F} :
    x ∈ blockCodeDual C ↔ ∀ i : κ, x i ∈ (C i).euclideanDual :=
  Iff.rfl

/-- Equivalence between `blockCode C` and the dependent product `∀ i, C i`. -/
def blockCodeEquivPi (C : κ → TauCeti.LinearCode F ι) :
    blockCode C ≃ ∀ i : κ, C i where
  toFun x i := ⟨x.1 i, x.2 i⟩
  invFun y := ⟨fun i j ↦ (y i).1 j, fun i ↦ (y i).2⟩
  left_inv x := by ext i j; rfl
  right_inv y := by ext i j; rfl

/-- Cardinality of the block code: $|\underline{C}| = \prod_i |C_i|$ (`main.tex:55`). -/
theorem natCard_blockCode [Fintype κ] (C : κ → TauCeti.LinearCode F ι) :
    Nat.card (blockCode C) = ∏ i : κ, Nat.card (C i) := by
  rw [Nat.card_congr (blockCodeEquivPi C), Nat.card_pi]

/-- A finite block code has positive cardinality (it contains `0`). -/
theorem natCard_blockCode_pos [Finite κ] [Finite ι] [Finite F]
    (C : κ → TauCeti.LinearCode F ι) :
    0 < Nat.card (blockCode C) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [natCard_blockCode]
  exact Finset.prod_pos fun i _ ↦ Nat.card_pos

end BlockCodeBasic

section MatrixCoding

variable {κ ι F : Type*} [Fintype κ] [Fintype ι] [Field F]

/-- Effective length weight $ew(x)$ of a matrix $x \in F^{\kappa \times \iota}$: the number of
nonzero columns of $x$, canonically expressed via Mathlib's `hammingNorm` on the transpose. -/
def effectiveLengthWeight [DecidableEq F] (x : Matrix κ ι F) : ℕ :=
  hammingNorm xᵀ

/-- The effective length weight equals the cardinality of the set of nonzero columns. -/
theorem effectiveLengthWeight_eq_card_filter [DecidableEq F] (x : Matrix κ ι F) :
    effectiveLengthWeight x = #{j : ι | ∃ i : κ, x i j ≠ 0} := by
  classical
  simp only [effectiveLengthWeight, hammingNorm]
  congr 1
  ext j
  simp [funext_iff]

/-- The effective length weight is bounded by the number of columns `Fintype.card ι`. -/
theorem effectiveLengthWeight_le_card [DecidableEq F] (x : Matrix κ ι F) :
    effectiveLengthWeight x ≤ Fintype.card ι :=
  hammingNorm_le_card_fintype

/-- The zero matrix has effective length weight `0`. -/
@[simp]
theorem effectiveLengthWeight_zero [DecidableEq F] :
    effectiveLengthWeight (0 : Matrix κ ι F) = 0 := by
  change hammingNorm (0 : ι → κ → F) = 0
  exact hammingNorm_zero

/-- Column indicator contribution `ew(x_j) ∈ {0, 1}` of column `j`: `1` if column `j` is nonzero,
`0` otherwise. -/
def colWeight [DecidableEq F] (col : κ → F) : ℕ :=
  if col = 0 then 0 else 1

/-- The effective length weight is the sum of the single-column weights (`main.tex:245-247`). -/
theorem effectiveLengthWeight_eq_sum_colWeight [DecidableEq F] (x : Matrix κ ι F) :
    effectiveLengthWeight x = ∑ j : ι, colWeight (fun i ↦ x i j) := by
  classical
  rw [effectiveLengthWeight_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (fun i ↦ x i j) = 0
  · have hno : ¬ ∃ i : κ, x i j ≠ 0 := by
      push Not; intro i; exact congrFun h i
    simp [colWeight, h, hno]
  · have hex : ∃ i : κ, x i j ≠ 0 := by
      by_contra hno; push Not at hno; exact h (funext hno)
    simp [colWeight, h, hex]

/-- Effective length weight enumerator
$W_{\underline{C}}^{(m)}(z) = \sum_{x \in \underline{C}} z^{ew(x)}$ (`main.tex:61`). -/
noncomputable def effectiveWeightEnumerator {R : Type*} [CommRing R] [Finite F] [DecidableEq F]
    (C : κ → TauCeti.LinearCode F ι) (z : R) : R :=
  ∑ x ∈ (blockCode C : Set (Matrix κ ι F)).toFinite.toFinset, z ^ effectiveLengthWeight x

/-- Homogeneous effective length weight enumerator
$W_{\underline{C}}^{(m)}(z_1, z_2) = \sum_{x \in \underline{C}} z_1^{ew(x)} z_2^{n - ew(x)}$
(`main.tex:70`). -/
noncomputable def effectiveWeightEnumeratorHom {R : Type*} [CommRing R] [Finite F] [DecidableEq F]
    (C : κ → TauCeti.LinearCode F ι) (z₁ z₂ : R) : R :=
  ∑ x ∈ (blockCode C : Set (Matrix κ ι F)).toFinite.toFinset,
    z₁ ^ effectiveLengthWeight x * z₂ ^ (Fintype.card ι - effectiveLengthWeight x)

/-- Trace pairing $\langle x, y \rangle = \mathrm{Tr}(x^T y)$ on $F^{\kappa \times \iota}$
(`main.tex:161`). -/
def matrixPairing (x y : Matrix κ ι F) : F :=
  Matrix.trace (xᵀ * y)

/-- Eq. (2.1) (`main.tex:189`): row-wise expansion
$\langle x, \xi \rangle = \sum_{i} \langle x_i, \xi_i \rangle$. -/
theorem matrixPairing_eq_sum_rows (x y : Matrix κ ι F) :
    matrixPairing x y = ∑ i : κ, x i ⬝ᵥ y i := by
  simp only [matrixPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct]
  rw [Finset.sum_comm]

/-- Eq. (2.3) (`main.tex:235`): column-wise expansion
$\langle x, \xi \rangle = \sum_{j} \langle \xi_j, x_j \rangle$. -/
theorem matrixPairing_eq_sum_cols (x y : Matrix κ ι F) :
    matrixPairing x y = ∑ j : ι, (fun i ↦ y i j) ⬝ᵥ (fun i ↦ x i j) := by
  simp only [matrixPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Symmetry of the trace pairing on matrices over a field. -/
theorem matrixPairing_comm (x y : Matrix κ ι F) :
    matrixPairing x y = matrixPairing y x := by
  simp only [matrixPairing_eq_sum_rows]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_comm (x i) (y i)

/-- Linearity of `matrixPairing` in the first argument (addition). -/
theorem matrixPairing_add_left (x₁ x₂ y : Matrix κ ι F) :
    matrixPairing (x₁ + x₂) y = matrixPairing x₁ y + matrixPairing x₂ y := by
  simp only [matrixPairing_eq_sum_rows, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (x₁ i + x₂ i) ⬝ᵥ y i = x₁ i ⬝ᵥ y i + x₂ i ⬝ᵥ y i
  exact add_dotProduct _ _ _

/-- Linearity of `matrixPairing` in the second argument (addition). -/
theorem matrixPairing_add_right (x y₁ y₂ : Matrix κ ι F) :
    matrixPairing x (y₁ + y₂) = matrixPairing x y₁ + matrixPairing x y₂ := by
  rw [matrixPairing_comm, matrixPairing_add_left, matrixPairing_comm y₁ x,
    matrixPairing_comm y₂ x]

/-- Negation in the second argument of `matrixPairing`. -/
theorem matrixPairing_neg_right (x y : Matrix κ ι F) :
    matrixPairing x (-y) = -matrixPairing x y := by
  simp only [matrixPairing_eq_sum_rows, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x i ⬝ᵥ (-y i) = -(x i ⬝ᵥ y i)
  exact dotProduct_neg _ _

/-- Negation in the first argument of `matrixPairing`. -/
theorem matrixPairing_neg_left (x y : Matrix κ ι F) :
    matrixPairing (-x) y = -matrixPairing x y := by
  rw [matrixPairing_comm, matrixPairing_neg_right, matrixPairing_comm]

/-! ### Definition 2.1: Finite Fourier Transform over $F_q^{\kappa \times \iota}$ -/

/-- Definition 2.1 (`main.tex:163-166`): finite Fourier transform of a function
$f : F^{\kappa \times \iota} \to S$ with respect to an additive character $\psi : F \to S$,
$$\mathrm{FT}f(x) = \sum_{\xi \in F^{\kappa \times \iota}} f(\xi) \psi(\langle x, \xi \rangle).$$ -/
noncomputable def matrixFourierTransform {S : Type*} [CommRing S] [Finite F]
    (ψ : AddChar F S) (f : Matrix κ ι F → S) (x : Matrix κ ι F) : S :=
  let _ : Fintype (Matrix κ ι F) := Fintype.ofFinite (Matrix κ ι F)
  ∑ ξ : Matrix κ ι F, f ξ * ψ (matrixPairing x ξ)

private theorem addChar_map_sum {α A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset α) (f : α → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Expansion of `matrixFourierTransform ψ f x` as a finite sum over `Matrix κ ι F`. -/
theorem matrixFourierTransform_eq_sum {S : Type*} [CommRing S] [Fintype F]
    [DecidableEq κ] [DecidableEq ι]
    (ψ : AddChar F S) (f : Matrix κ ι F → S) (x : Matrix κ ι F) :
    matrixFourierTransform ψ f x = ∑ ξ : Matrix κ ι F, f ξ * ψ (matrixPairing x ξ) := by
  rw [matrixFourierTransform]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Orthogonality of the trace pairing character sum over all matrices in
$F^{\kappa \times \iota}$. -/
theorem sum_addChar_matrixPairing {S : Type*} [CommRing S] [IsDomain S]
    [Fintype F] [DecidableEq F] [DecidableEq κ] [DecidableEq ι]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (x : Matrix κ ι F) :
    ∑ ξ : Matrix κ ι F, ψ (matrixPairing x ξ) =
      if x = 0 then (Fintype.card F : S) ^ (Fintype.card κ * Fintype.card ι) else 0 := by
  classical
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hrow :
      ∑ ξ : Matrix κ ι F, ψ (matrixPairing x ξ) =
        ∏ i : κ, ∑ ξi : ι → F, ψ (x i ⬝ᵥ ξi) := by
    have hsplit : ∀ ξ : Matrix κ ι F,
        ψ (matrixPairing x ξ) = ∏ i : κ, ψ (x i ⬝ᵥ ξ i) := by
      intro ξ
      rw [matrixPairing_eq_sum_rows, addChar_map_sum]
    simp_rw [hsplit]
    exact (Fintype.prod_sum (fun (i : κ) (ξi : ι → F) ↦ ψ (x i ⬝ᵥ ξi))).symm
  rw [hrow]
  simp_rw [AddChar.sum_apply_dotProduct hprim]
  by_cases hx : x = 0
  · subst hx
    have h0 : ∀ i : κ, (0 : Matrix κ ι F) i = 0 := fun _ ↦ rfl
    simp [h0, ← pow_mul, mul_comm]
  · rw [ite_eq_right hx]
    have hex : ∃ i : κ, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (Matrix.ext fun i j ↦ congrFun (hall i) j)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Fourier inversion formula on $F_q^{\kappa \times \iota}$ (`main.tex:169`):
$$f(x) = \frac{1}{q^{mn}} \sum_{\xi \in F_q^{\kappa \times \iota}}
  \mathrm{FT}f(\xi) \psi(-\langle x, \xi \rangle).$$ -/
theorem matrixFourierTransform_inversion {K : Type*} [Field K] [CharZero K]
    [Fintype F] [DecidableEq κ] [DecidableEq ι]
    {ψ : AddChar F K} (hψ : ψ ≠ 1) (f : Matrix κ ι F → K) (x : Matrix κ ι F) :
    f x = ((Fintype.card F : K) ^ (Fintype.card κ * Fintype.card ι))⁻¹ *
      ∑ ξ : Matrix κ ι F, matrixFourierTransform ψ f ξ * ψ (-matrixPairing x ξ) := by
  classical
  have hsum :
      ∑ ξ : Matrix κ ι F, matrixFourierTransform ψ f ξ * ψ (-matrixPairing x ξ) =
        ∑ η : Matrix κ ι F, f η * ∑ ξ : Matrix κ ι F, ψ (matrixPairing (η - x) ξ) := by
    simp_rw [matrixFourierTransform_eq_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, sub_eq_add_neg, matrixPairing_add_left,
      matrixPairing_neg_left, matrixPairing_comm ξ η, add_comm]
  rw [hsum]
  simp_rw [sum_addChar_matrixPairing hψ, sub_eq_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hq : ((Fintype.card F : K) ^ (Fintype.card κ * Fintype.card ι)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  field_simp [hq]

/-- Characteristic (indicator) function $\chi_{\underline{C}}$ of a block code. -/
noncomputable def blockCodeIndicator {S : Type*} [CommRing S]
    (C : κ → TauCeti.LinearCode F ι) (x : Matrix κ ι F) : S :=
  let _ := Classical.decPred (· ∈ blockCode C)
  if x ∈ blockCode C then 1 else 0

/-- Lemma 2.1 (`main.tex:173-177`, division-free form):
$\mathrm{FT}\chi_{\underline{C}}(x) = |\underline{C}| \cdot \chi_{\underline{C}^\perp}(x)$. -/
theorem matrixFourierTransform_indicator_blockCode_mul {S : Type*} [CommRing S] [IsDomain S]
    [Finite F] {ψ : AddChar F S} (hψ : ψ ≠ 1)
    (C : κ → TauCeti.LinearCode F ι) (x : Matrix κ ι F) :
    matrixFourierTransform ψ (blockCodeIndicator (S := S) C) x =
      (Nat.card (blockCode C) : S) *
        blockCodeIndicator (S := S) (fun i ↦ (C i).euclideanDual) x := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hft :
      matrixFourierTransform ψ (blockCodeIndicator (S := S) C) x =
        ∑ ξ : blockCode C, ψ (matrixPairing x ξ.1) := by
    rw [matrixFourierTransform_eq_sum]
    simp only [blockCodeIndicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ blockCode C))
      (fun a ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun a ↦ ψ (matrixPairing x a))
  rw [hft, ← (blockCodeEquivPi C).symm.sum_comp]
  have hprod :
      ∑ y : (i : κ) → C i, ψ (matrixPairing x ((blockCodeEquivPi C).symm y).1) =
        ∏ i : κ, ∑ ξi : C i, ψ ((ξi : ι → F) ⬝ᵥ x i) := by
    have hterm (y : (i : κ) → C i) :
        ψ (matrixPairing x ((blockCodeEquivPi C).symm y).1) =
          ∏ i : κ, ψ ((y i : ι → F) ⬝ᵥ x i) := by
      rw [matrixPairing_eq_sum_rows, addChar_map_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [dotProduct_comm]
      rfl
    simp_rw [hterm]
    exact (Fintype.prod_sum (fun (i : κ) (ξi : C i) ↦ ψ ((ξi : ι → F) ⬝ᵥ x i))).symm
  rw [hprod]
  simp_rw [Submodule.sum_addChar_dotProduct hprim]
  by_cases hx : x ∈ blockCodeDual C
  · have hmem : ∀ i : κ, x i ∈ (C i).euclideanDual := hx
    have h1 : blockCodeIndicator (S := S) (fun i ↦ (C i).euclideanDual) x = 1 := by
      simp [blockCodeIndicator, hmem]
    rw [h1, mul_one, natCard_blockCode, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [hmem i, Nat.card_eq_fintype_card]
  · have h0 : blockCodeIndicator (S := S) (fun i ↦ (C i).euclideanDual) x = 0 := by
      simp only [blockCodeIndicator, mem_blockCode]
      exact ite_eq_right hx
    rw [h0, mul_zero]
    have hnot : ¬ ∀ i : κ, x i ∈ (C i).euclideanDual := hx
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Lemma 2.1 (`main.tex:173-177`):
$$\chi_{\underline{C}^\perp}(x) = \frac{1}{|\underline{C}|} \mathrm{FT}\chi_{\underline{C}}(x).$$ -/
theorem matrixFourierTransform_indicator_blockCode {K : Type*} [Field K] [CharZero K]
    [Finite F] {ψ : AddChar F K} (hψ : ψ ≠ 1)
    (C : κ → TauCeti.LinearCode F ι) (x : Matrix κ ι F) :
    blockCodeIndicator (S := K) (fun i ↦ (C i).euclideanDual) x =
      (Nat.card (blockCode C) : K)⁻¹ *
        matrixFourierTransform ψ (blockCodeIndicator (S := K) C) x := by
  have hne : (Nat.card (blockCode C) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_blockCode_pos C).ne'
  rw [matrixFourierTransform_indicator_blockCode_mul hψ, inv_mul_cancel_left₀ hne]

/-- Lemma 2.2 (`main.tex:204-207`, division-free form): Poisson summation over block linear codes
in $F_q^{\kappa \times \iota}$. -/
theorem poisson_summation_blockCode_mul {S : Type*} [CommRing S] [IsDomain S]
    [Finite F] {ψ : AddChar F S} (hψ : ψ ≠ 1)
    (C : κ → TauCeti.LinearCode F ι) (f : Matrix κ ι F → S) :
    (Nat.card (blockCode C) : S) *
        ∑ x ∈ (blockCodeDual C : Set (Matrix κ ι F)).toFinite.toFinset, f x =
      ∑ ξ ∈ (blockCode C : Set (Matrix κ ι F)).toFinite.toFinset,
        matrixFourierTransform ψ f ξ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hlhs :
      (Nat.card (blockCode C) : S) *
          ∑ x ∈ (blockCodeDual C : Set (Matrix κ ι F)).toFinite.toFinset, f x =
        ∑ x : Matrix κ ι F,
          f x * ((Nat.card (blockCode C) : S) *
            blockCodeIndicator (S := S) (fun i ↦ (C i).euclideanDual) x) := by
    rw [Finset.mul_sum]
    simp only [blockCodeIndicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hset : Finset.univ.filter (fun x ↦ x ∈ blockCode (fun i ↦ (C i).euclideanDual)) =
        (blockCodeDual C : Set (Matrix κ ι F)).toFinite.toFinset := by
      ext x
      simp [blockCodeDual]
    rw [hset]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hswap :
      ∑ x : Matrix κ ι F,
          f x * ((Nat.card (blockCode C) : S) *
            blockCodeIndicator (S := S) (fun i ↦ (C i).euclideanDual) x) =
        ∑ ξ : Matrix κ ι F,
          ∑ x : Matrix κ ι F, f x * (blockCodeIndicator (S := S) C ξ * ψ (matrixPairing x ξ)) := by
    simp_rw [← matrixFourierTransform_indicator_blockCode_mul hψ C, matrixFourierTransform_eq_sum,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs :
      ∑ ξ : Matrix κ ι F,
          ∑ x : Matrix κ ι F, f x * (blockCodeIndicator (S := S) C ξ * ψ (matrixPairing x ξ)) =
        ∑ ξ : Matrix κ ι F,
          blockCodeIndicator (S := S) C ξ * matrixFourierTransform ψ f ξ := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [matrixFourierTransform_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [matrixPairing_comm x ξ]
    ring
  rw [hlhs, hswap, hrhs]
  simp only [blockCodeIndicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext ξ
  simp

/-- Lemma 2.2 (`main.tex:204-207`): Poisson summation formula over the matrix ring,
$$\sum_{x \in \underline{C}^\perp} f(x) = \frac{1}{|\underline{C}|}
  \sum_{x \in \underline{C}} \mathrm{FT}f(x).$$ -/
theorem poisson_summation_blockCode {K : Type*} [Field K] [CharZero K]
    [Finite F] {ψ : AddChar F K} (hψ : ψ ≠ 1)
    (C : κ → TauCeti.LinearCode F ι) (f : Matrix κ ι F → K) :
    ∑ x ∈ (blockCodeDual C : Set (Matrix κ ι F)).toFinite.toFinset, f x =
      (Nat.card (blockCode C) : K)⁻¹ *
        ∑ x ∈ (blockCode C : Set (Matrix κ ι F)).toFinite.toFinset,
          matrixFourierTransform ψ f x := by
  have hne : (Nat.card (blockCode C) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_blockCode_pos C).ne'
  rw [← poisson_summation_blockCode_mul hψ C f, inv_mul_cancel_left₀ hne]

/-- Vector finite Fourier transform (`main.tex:157`):
$\mathrm{FT}f(x) = \sum_{\xi \in F_q^\iota} f(\xi) \psi(\langle x, \xi \rangle)$. -/
noncomputable def vectorFourierTransform {S : Type*} [CommRing S] [Finite F]
    (ψ : AddChar F S) (f : (ι → F) → S) (x : ι → F) : S :=
  let _ : Fintype (ι → F) := Fintype.ofFinite (ι → F)
  ∑ ξ : ι → F, f ξ * ψ (x ⬝ᵥ ξ)

/-- Expansion of `vectorFourierTransform ψ f x` as a finite sum over `ι → F`. -/
theorem vectorFourierTransform_eq_sum {S : Type*} [CommRing S] [Fintype F] [DecidableEq ι]
    (ψ : AddChar F S) (f : (ι → F) → S) (x : ι → F) :
    vectorFourierTransform ψ f x = ∑ ξ : ι → F, f ξ * ψ (x ⬝ᵥ ξ) := by
  rw [vectorFourierTransform]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Eq. (3.2) (`main.tex:300`): Poisson summation over a single linear code $C \subseteq F_q^\iota$,
obtained as the `m = 1` specialization of Lemma 2.2. -/
theorem poisson_summation_linearCode {K : Type*} [Field K] [CharZero K]
    [Finite F] {ψ : AddChar F K} (hψ : ψ ≠ 1)
    (C : TauCeti.LinearCode F ι) (f : (ι → F) → K) :
    ∑ x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset, f x =
      (Nat.card C : K)⁻¹ *
        ∑ x ∈ (C : Set (ι → F)).toFinite.toFinset, vectorFourierTransform ψ f x := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have h := Submodule.sum_sum_addChar_dotProduct_smul (C := C) hprim f
  have hne : (Nat.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsub1 :
      ∑ x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset, f x =
        ∑ x : C.euclideanDual, f x.1 :=
    Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) f
  have hsub2 :
      ∑ x ∈ (C : Set (ι → F)).toFinite.toFinset, vectorFourierTransform ψ f x =
        ∑ c : C, ∑ y : ι → F, ψ ((c : ι → F) ⬝ᵥ y) • f y := by
    rw [Finset.sum_subtype _ (fun _ ↦ Set.Finite.mem_toFinset _) _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [vectorFourierTransform_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hsub1, hsub2, h, nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hne]

/-! ### Fourier Transform of the Effective Weight Function and Theorem 1 -/

/-- Auxiliary column character sum (`main.tex:256`):
$$\sum_{\xi \in F_q^\kappa \setminus \{0\}} \psi(\langle x, \xi \rangle) =
  \begin{cases} q^m - 1 & x = 0, \\ -1 & x \neq 0. \end{cases}$$ -/
theorem sum_nonzero_addChar_dotProduct {S : Type*} [CommRing S] [IsDomain S]
    [Fintype F] [DecidableEq F] [DecidableEq κ]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (x : κ → F) :
    ∑ ξ ∈ Finset.univ.erase (0 : κ → F), ψ (x ⬝ᵥ ξ) =
      if x = 0 then (Fintype.card F : S) ^ Fintype.card κ - 1 else -1 := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hfull := AddChar.sum_apply_dotProduct hprim x
  have herase :
      ∑ ξ ∈ Finset.univ.erase (0 : κ → F), ψ (x ⬝ᵥ ξ) + ψ (x ⬝ᵥ 0) =
        ∑ ξ : κ → F, ψ (x ⬝ᵥ ξ) :=
    Finset.sum_erase_add Finset.univ (fun ξ ↦ ψ (x ⬝ᵥ ξ)) (Finset.mem_univ 0)
  rw [dotProduct_zero, AddChar.map_zero_eq_one, hfull] at herase
  have hsub :
      ∑ ξ ∈ Finset.univ.erase (0 : κ → F), ψ (x ⬝ᵥ ξ) =
        (if x = 0 then (Fintype.card F : S) ^ Fintype.card κ else 0) - 1 :=
    eq_sub_of_add_eq herase
  rw [hsub]
  split_ifs <;> ring

/-- Homogeneous (division-free) Fourier transform of the effective weight function (`main.tex:263`):
$$\mathrm{FT}(z_1^{ew(\cdot)} z_2^{n - ew(\cdot)})(x) =
  (z_2 + (q^m - 1) z_1)^{n - ew(x)} (z_2 - z_1)^{ew(x)}.$$ -/
theorem matrixFourierTransform_effectiveWeight_hom {S : Type*} [CommRing S] [IsDomain S]
    [Fintype F] [DecidableEq F]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (z₁ z₂ : S) (x : Matrix κ ι F) :
    matrixFourierTransform ψ
        (fun ξ ↦ z₁ ^ effectiveLengthWeight ξ * z₂ ^ (Fintype.card ι - effectiveLengthWeight ξ))
        x =
      (z₂ + ((Fintype.card F : S) ^ Fintype.card κ - 1) * z₁) ^
          (Fintype.card ι - effectiveLengthWeight x) *
        (z₂ - z₁) ^ effectiveLengthWeight x := by
  classical
  -- Step 1: Factor the integrand over columns via `colWeight`.
  have hcol_term (col : κ → F) :
      ∑ ξcol : κ → F,
          (if colWeight ξcol = 0 then z₂ else z₁) * ψ (ξcol ⬝ᵥ col) =
        if col = 0 then z₂ + ((Fintype.card F : S) ^ Fintype.card κ - 1) * z₁
        else z₂ - z₁ := by
    have hsplit :
        ∑ ξcol : κ → F, (if colWeight ξcol = 0 then z₂ else z₁) * ψ (ξcol ⬝ᵥ col) =
          z₂ + z₁ * ∑ ξcol ∈ Finset.univ.erase (0 : κ → F), ψ (col ⬝ᵥ ξcol) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : κ → F))]
      simp only [colWeight, ↓reduceIte, zero_dotProduct, AddChar.map_zero_eq_one, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ξcol hξ ↦ ?_
      have hne : ξcol ≠ 0 := Finset.ne_of_mem_erase hξ
      simp [hne, dotProduct_comm]
    rw [hsplit, sum_nonzero_addChar_dotProduct hψ col]
    split_ifs <;> ring
  have hcard_ew (M : Matrix κ ι F) :
      #{j : ι | (fun i ↦ M i j) ≠ 0} = effectiveLengthWeight M := by
    simp only [effectiveLengthWeight, hammingNorm]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hcomp_ew (M : Matrix κ ι F) :
      #{j : ι | (fun i ↦ M i j) = 0} = Fintype.card ι - effectiveLengthWeight M := by
    rw [← hcard_ew M]
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun j : ι ↦ (fun i ↦ M i j) = 0)
    simp only [Finset.card_univ] at htot
    have heq : #{j : ι | ¬(fun i ↦ M i j) = 0} = #{j : ι | (fun i ↦ M i j) ≠ 0} := rfl
    omega
  have hprod_weight (ξ : Matrix κ ι F) :
      z₁ ^ effectiveLengthWeight ξ * z₂ ^ (Fintype.card ι - effectiveLengthWeight ξ) =
        ∏ j : ι, if colWeight (fun i ↦ ξ i j) = 0 then z₂ else z₁ := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : Finset.univ.filter (fun j : ι ↦ colWeight (fun i ↦ ξ i j) = 0) =
        Finset.univ.filter (fun j : ι ↦ (fun i ↦ ξ i j) = 0) := by
      ext j; simp [colWeight]
    have hf2 : Finset.univ.filter (fun j : ι ↦ ¬colWeight (fun i ↦ ξ i j) = 0) =
        Finset.univ.filter (fun j : ι ↦ (fun i ↦ ξ i j) ≠ 0) := by
      ext j; simp [colWeight]
    rw [hf1, hf2, hcomp_ew ξ, hcard_ew ξ, mul_comm]
  -- Step 2: Reindex `Matrix κ ι F` by columns `ι → κ → F` and factor the sum.
  have hreindex :
      matrixFourierTransform ψ
          (fun ξ ↦ z₁ ^ effectiveLengthWeight ξ * z₂ ^ (Fintype.card ι - effectiveLengthWeight ξ))
          x =
        ∏ j : ι, ∑ ξcol : κ → F,
          (if colWeight ξcol = 0 then z₂ else z₁) * ψ (ξcol ⬝ᵥ fun i ↦ x i j) := by
    rw [matrixFourierTransform_eq_sum]
    have heq :
        ∑ ξ : Matrix κ ι F,
            z₁ ^ effectiveLengthWeight ξ * z₂ ^ (Fintype.card ι - effectiveLengthWeight ξ) *
              ψ (matrixPairing x ξ) =
          ∑ c : ι → (κ → F),
            ∏ j : ι, (if colWeight (c j) = 0 then z₂ else z₁) *
              ψ (c j ⬝ᵥ fun i ↦ x i j) := by
      refine Fintype.sum_equiv (Equiv.ofBijective Matrix.transpose
        ⟨fun _ _ h ↦ Matrix.transpose_injective h, fun m ↦ ⟨mᵀ, Matrix.transpose_transpose m⟩⟩)
        _ _ fun ξ ↦ ?_
      rw [hprod_weight ξ, matrixPairing_eq_sum_cols, addChar_map_sum,
        ← Finset.prod_mul_distrib]
      rfl
    rw [heq, Fintype.prod_sum]
  rw [hreindex]
  simp_rw [hcol_term]
  -- Step 3: Collect column factors into powers of `(n - ew(x))` and `ew(x)`.
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcomp_ew x, hcard_ew x]

/-- Eq. (2.2) / (2.4) (`main.tex:230, 266`): finite Fourier transform of $z^{ew(x)}$,
$$\mathrm{FT}(z^{ew(\cdot)})(x) =
  (1 + (q^m - 1) z)^n \left(\frac{1 - z}{1 + (q^m - 1) z}\right)^{ew(x)},$$
guarded against division by zero by `1 + (q^m - 1) * z ≠ 0`. -/
theorem matrixFourierTransform_effectiveWeight {K : Type*} [Field K]
    [Fintype F] [DecidableEq F]
    {ψ : AddChar F K} (hψ : ψ ≠ 1) {z : K}
    (hz : 1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z ≠ 0)
    (x : Matrix κ ι F) :
    matrixFourierTransform ψ (fun ξ ↦ z ^ effectiveLengthWeight ξ) x =
      (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ Fintype.card ι *
        ((1 - z) / (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z)) ^
          effectiveLengthWeight x := by
  have hhom := matrixFourierTransform_effectiveWeight_hom hψ z 1 x
  simp only [one_pow, mul_one] at hhom
  rw [hhom]
  have hw : effectiveLengthWeight x ≤ Fintype.card ι := effectiveLengthWeight_le_card x
  have hpow :
      (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ Fintype.card ι =
        (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^
            (Fintype.card ι - effectiveLengthWeight x) *
          (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ effectiveLengthWeight x := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  rw [div_pow, hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

/-- Integral division-free homogeneous $m$-tuple MacWilliams identity in `ℤ[X, Y]`. -/
theorem mTuple_macWilliams_identity_int [Fintype F] [DecidableEq F]
    (C : κ → TauCeti.LinearCode F ι) :
    (Nat.card (blockCode C) : MvPolynomial (Fin 2) ℤ) *
        effectiveWeightEnumeratorHom (fun i ↦ (C i).euclideanDual) (X 0) (X 1) =
      effectiveWeightEnumeratorHom C (X 1 - X 0)
        (X 1 + ((Fintype.card F : MvPolynomial (Fin 2) ℤ) ^ Fintype.card κ - 1) * X 0) := by
  classical
  have hchar : ringChar ℚ ≠ ringChar F := by
    simpa [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
  let prim := AddChar.FiniteField.primitiveChar F ℚ hchar
  let ψ := prim.char
  have hψprim : ψ.IsPrimitive := prim.prim
  let φ : AddChar F (MvPolynomial (Fin 2) (CyclotomicField prim.n ℚ)) :=
    MvPolynomial.C.toMonoidHom.compAddChar ψ
  have hφ : φ ≠ 1 := by
    intro h1
    have hp := hψprim (one_ne_zero (α := F))
    apply hp
    ext a
    have ha := DFunLike.congr_fun h1 a
    simp only [φ, MonoidHom.compAddChar_apply, one_apply, RingHom.toMonoidHom_eq_coe,
      ← map_one MvPolynomial.C] at ha
    exact MvPolynomial.C_injective _ _ (by simpa [AddChar.mulShift_apply, one_mul] using ha)
  apply MvPolynomial.map_injective (Int.castRingHom (CyclotomicField prim.n ℚ)) Int.cast_injective
  have hpois := poisson_summation_blockCode_mul hφ C
    (fun ξ ↦ (X 0 : MvPolynomial (Fin 2) (CyclotomicField prim.n ℚ)) ^ effectiveLengthWeight ξ *
      X 1 ^ (Fintype.card ι - effectiveLengthWeight ξ))
  simp_rw [matrixFourierTransform_effectiveWeight_hom hφ (X 0) (X 1)] at hpois
  simpa only [effectiveWeightEnumeratorHom, blockCodeDual, map_mul, map_natCast, map_sum,
    map_pow, map_sub, map_add, map_one, MvPolynomial.map_X, mul_comm] using hpois

/-- Homogeneous form of Theorem 1 (`main.tex:70`, Kaplan Theorem 6):
$$W_{\underline{C}^\perp}^{(m)}(z_1, z_2) =
  \frac{1}{|\underline{C}|} W_{\underline{C}}^{(m)}(z_2 - z_1, z_2 + (q^m - 1) z_1)$$
in any field `K` of characteristic zero. -/
theorem mTuple_macWilliams_identity_hom {K : Type*} [Field K] [CharZero K]
    [Fintype F] [DecidableEq F]
    (C : κ → TauCeti.LinearCode F ι) (z₁ z₂ : K) :
    effectiveWeightEnumeratorHom (fun i ↦ (C i).euclideanDual) z₁ z₂ =
      (Nat.card (blockCode C) : K)⁻¹ *
        effectiveWeightEnumeratorHom C (z₂ - z₁)
          (z₂ + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z₁) := by
  have hint := congrArg (MvPolynomial.aeval ![z₁, z₂]) (mTuple_macWilliams_identity_int C)
  simp only [effectiveWeightEnumeratorHom, map_mul, map_natCast, map_sum, map_pow, map_sub,
    map_add, map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hint
  have hne : (Nat.card (blockCode C) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_blockCode_pos C).ne'
  rw [effectiveWeightEnumeratorHom, effectiveWeightEnumeratorHom, ← hint,
    inv_mul_cancel_left₀ hne]

/-- **Theorem 1** (`main.tex:65-68`, Eq. 1.3): the $m$-tuple MacWilliams identity for effective
length weight enumerators of $m$ linear codes $C_1, \dots, C_m \subseteq F_q^n$:
$$W_{\underline{C}^\perp}^{(m)}(z) =
  \frac{1}{|\underline{C}|} (1 + (q^m - 1) z)^n
  W_{\underline{C}}^{(m)}\left(\frac{1 - z}{1 + (q^m - 1) z}\right),$$
proved via Lemma 2.2 (Poisson summation over the matrix ring) and Eq. (2.4). -/
theorem mTuple_macWilliams_identity {K : Type*} [Field K] [CharZero K]
    [Fintype F] [DecidableEq F]
    (C : κ → TauCeti.LinearCode F ι) {z : K}
    (hz : 1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z ≠ 0) :
    effectiveWeightEnumerator (fun i ↦ (C i).euclideanDual) z =
      (Nat.card (blockCode C) : K)⁻¹ *
        ((1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ Fintype.card ι *
          effectiveWeightEnumerator C
            ((1 - z) / (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z))) := by
  have hhom := mTuple_macWilliams_identity_hom C z 1
  simp only [effectiveWeightEnumeratorHom, one_pow, mul_one] at hhom
  rw [effectiveWeightEnumerator, hhom]
  congr 1
  rw [effectiveWeightEnumerator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hw : effectiveLengthWeight x ≤ Fintype.card ι := effectiveLengthWeight_le_card x
  have hpow :
      (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ Fintype.card ι =
        (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^
            (Fintype.card ι - effectiveLengthWeight x) *
          (1 + ((Fintype.card F : K) ^ Fintype.card κ - 1) * z) ^ effectiveLengthWeight x := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  rw [div_pow, hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz), mul_comm]

end MatrixCoding

end Papers.arxiv_2407_20874
