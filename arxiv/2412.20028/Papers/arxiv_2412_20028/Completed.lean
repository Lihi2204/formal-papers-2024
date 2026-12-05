module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.CompletedTensor
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic $\mathbb{Z}$-Graded Commutative Algebras and Dual Completed Coalgebras

This module formalizes quadratic $\mathbb{Z}$-graded commutative algebras, induced completed
tensor pairings, and dual completed cocommutative coalgebras from Section 4
of Bo Hou and Zhanpeng Cui, *Quasi-triangular, triangular, factorizable anti-Leibniz bialgebras and
anti-Leibniz Yang-Baxter equation* (`arXiv:2412.20028`), under standard Lean axioms:

- Quadratic $\mathbb{Z}$-graded commutative algebras (`IsSymmetricForm`, `IsAssocInvariantForm`,
  `IsGradedBilinear`, `QuadraticZGradedCommAlgebra`) and their degree-zero specialization
  (`quadraticDegreeZeroCommAlgebra`).
- The quadratic $\mathbb{Z}$-graded Laurent polynomial algebra (`laurentForm`,
  `laurentQuadraticZGradedCommAlgebra`), together with counterexamples showing that the literal
  source formula $\varpi(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, j}$ (`laurentNaiveForm`) fails
  both associative invariance and gradedness.
- Induced left-nondegenerate pairings $\bar{\varpi}$ on $2$-fold, $3$-fold, and $n$-fold completed
  tensor products (`completedPair2`, `completedPair3`, `completedPairN`), the dual completed
  cocommutative coalgebra construction (`quadraticDualComul`,
  `isCompletedCocommCoalgebra_of_completedPair2`, `quadraticDualCompletedCoalgebra`), and the
  Laurent verification (`completedPair2_laurentComul`, `laurentComul_eq_quadraticDualComul`).

## Main declarations

- `IsSymmetricForm`, `IsAssocInvariantForm`, `IsGradedBilinear`, `IsQuadraticForm`,
  `QuadraticZGradedCommAlgebra`, `quadraticDegreeZeroCommAlgebra`.
- `laurentForm`, `laurentQuadraticZGradedCommAlgebra`, `laurentNaiveForm`,
  `not_isAssocInvariantForm_laurentNaiveForm`, `not_isGradedBilinear_laurentNaiveForm`.
- `completedPair2`, `eq_zero_of_completedPair2_eq_zero`, `completedPair3`,
  `eq_zero_of_completedPair3_eq_zero`, `iterTensorPair`, `completedPairN`, `iterTensorPair_elem`,
  `eq_zero_of_completedPairN_eq_zero`.
- `quadraticDualComul`, `completedPair2_quadraticDualComul`,
  `isDegreeFiniteComul_of_completedPair2`, `eq_quadraticDualComul_of_completedPair2`,
  `isCompletedCocommCoalgebra_of_completedPair2`, `quadraticDualCompletedCoalgebra`,
  `completedPair2_laurentComul`, `laurentComul_eq_quadraticDualComul`.

## Source correspondence

- `\label{def:quad}` (`antLeib.tex`, lines 2611–2626): `IsSymmetricForm`, `IsAssocInvariantForm`,
  `IsGradedBilinear`, `QuadraticZGradedCommAlgebra`, `quadraticDegreeZeroCommAlgebra`.
- `\label{ex:lau-quad}` (`antLeib.tex`, lines 2628–2636): `laurentForm`,
  `laurentQuadraticZGradedCommAlgebra` (with repaired Kronecker delta $\delta_{i, -j}$).
- `antLeib.tex`, lines 2638–2664: `completedPair2`, `completedPair3`, `completedPairN`,
  `iterTensorPair_elem`, and left-nondegeneracy theorems.
- `\label{lem:qdual}`, `\label{ex:lau-quad-co}` (`antLeib.tex`, lines 2666–2703):
  `quadraticDualComul`, `isCompletedCocommCoalgebra_of_completedPair2`,
  `quadraticDualCompletedCoalgebra`, `completedPair2_laurentComul`,
  `laurentComul_eq_quadraticDualComul`.

## Formalization Notes

- In `\label{ex:lau-quad}` (`antLeib.tex`, line 2631), the paper writes
  $\varpi(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, j}$. Under this formula,
  $\varpi(\mathbb{t}^1 \mathbb{t}^1, 1) = 0 \neq 1 = \varpi(\mathbb{t}^1, \mathbb{t}^1 \cdot 1)$
  (violating invariance) and $\varpi(\mathbb{t}^i, \mathbb{t}^i) = 1$ for all $i \in \mathbb{Z}$
  (violating gradedness); we formalize this failure in `not_isAssocInvariantForm_laurentNaiveForm`
  and `not_isGradedBilinear_laurentNaiveForm`. The intended pairing matching `\label{def:quad}`
  ($m = 0$) and `\label{ex:lau-quad-co}` is $\varpi(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, -j}$,
  formalized as `laurentForm`.
-/

public section

open scoped TensorProduct DirectSum

namespace Papers.arxiv_2412_20028

/-! ### Quadratic $\mathbb{Z}$-graded commutative algebras and the Laurent example -/

/-- Predicate that a bilinear form $B : C \to_k C \to_k k$ on a $\mathbb{Z}$-graded space is
graded of some shift $m \in \mathbb{Z}$, meaning $B(C_i, C_j) = 0$ whenever $i + j + m \neq 0$. -/
def IsGradedBilinear {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (GC : ZGradedSpace k C) (B : C →ₗ[k] C →ₗ[k] k) : Prop :=
  ∃ m : ℤ, ∀ ⦃i j : ℤ⦄ ⦃x y : C⦄, x ∈ GC.piece i → y ∈ GC.piece j → i + j + m ≠ 0 → B x y = 0

/-- Equational characterization of `IsGradedBilinear`. -/
@[simp, grind =] theorem isGradedBilinear_iff {k C : Type*} [Field k] [AddCommGroup C]
    [Module k C] (GC : ZGradedSpace k C) (B : C →ₗ[k] C →ₗ[k] k) :
    IsGradedBilinear GC B ↔
      ∃ m : ℤ, ∀ ⦃i j : ℤ⦄ ⦃x y : C⦄, x ∈ GC.piece i → y ∈ GC.piece j → i + j + m ≠ 0 →
        B x y = 0 := Iff.rfl

/-- Predicate that $(C, \varpi)$ is a quadratic $\mathbb{Z}$-graded commutative algebra. -/
def IsQuadraticForm {k C : Type*} [Field k] [NonUnitalCommRing C] [Module k C]
    (GC : ZGradedSpace k C) (B : C →ₗ[k] C →ₗ[k] k) : Prop :=
  IsSymmetricForm B ∧ IsAssocInvariantForm B ∧ IsNondegenerateForm B ∧ IsGradedBilinear GC B

/-- Equational characterization of `IsQuadraticForm`. -/
@[simp, grind =] theorem isQuadraticForm_iff {k C : Type*} [Field k] [NonUnitalCommRing C]
    [Module k C] (GC : ZGradedSpace k C) (B : C →ₗ[k] C →ₗ[k] k) :
    IsQuadraticForm GC B ↔
      IsSymmetricForm B ∧ IsAssocInvariantForm B ∧ IsNondegenerateForm B ∧
        IsGradedBilinear GC B := Iff.rfl

/-- A quadratic $\mathbb{Z}$-graded commutative associative algebra
$(C = \bigoplus_{i \in \mathbb{Z}} C_i, \varpi)$ over a field $k$. -/
structure QuadraticZGradedCommAlgebra (k C : Type*) [Field k] [NonUnitalCommRing C] [Module k C]
    [IsScalarTower k C C] [SMulCommClass k C C] extends ZGradedCommAlgebra k C where
  /-- Symmetric associative-invariant nondegenerate graded bilinear form $\varpi$. -/
  form : C →ₗ[k] C →ₗ[k] k
  /-- Degree shift $m \in \mathbb{Z}$ for gradedness of `form`. -/
  shift : ℤ
  /-- Symmetry $\varpi(x, y) = \varpi(y, x)$. -/
  form_symm : ∀ x y : C, form x y = form y x
  /-- Associative invariance $\varpi(c_1 c_2, c_3) = \varpi(c_1, c_2 c_3)$. -/
  form_inv : ∀ c₁ c₂ c₃ : C, form (c₁ * c₂) c₃ = form c₁ (c₂ * c₃)
  /-- Nondegeneracy of $\varpi$. -/
  form_nondeg : IsNondegenerateForm form
  /-- Gradedness $\varpi(C_i, C_j) = 0$ for $i + j + m \neq 0$. -/
  form_graded : ∀ ⦃i j : ℤ⦄ ⦃x y : C⦄, x ∈ piece i → y ∈ piece j → i + j + shift ≠ 0 →
    form x y = 0

private theorem degreeZeroGrading_form_graded {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [FiniteDimensional k C] (B : C →ₗ[k] C →ₗ[k] k) ⦃i j : ℤ⦄ ⦃x y : C⦄
    (hx : x ∈ (degreeZeroGrading k C).piece i) (hy : y ∈ (degreeZeroGrading k C).piece j)
    (hne : i + j + 0 ≠ 0) : B x y = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact absurd (by omega) hne
    · have hy0 : y = 0 := by
        have h0 := congrArg Subtype.val
          ((degreeZeroGrading k C).proj_coe_ne (j := 0) (fun h : j = 0 ↦ hj h) ⟨y, hy⟩)
        rwa [degreeZeroGrading_proj_zero_coe] at h0
      rw [hy0, map_zero]
  · have hx0 : x = 0 := by
      have h0 := congrArg Subtype.val
        ((degreeZeroGrading k C).proj_coe_ne (j := 0) (fun h : i = 0 ↦ hi h) ⟨x, hx⟩)
      rwa [degreeZeroGrading_proj_zero_coe] at h0
    rw [hx0, map_zero, LinearMap.zero_apply]

/-- Every bilinear form on a degree-zero graded finite-dimensional space is automatically graded
with shift $0$. -/
theorem isGradedBilinear_degreeZeroGrading {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [FiniteDimensional k C] (B : C →ₗ[k] C →ₗ[k] k) :
    IsGradedBilinear (degreeZeroGrading k C) B :=
  ⟨0, degreeZeroGrading_form_graded B⟩

/-- When $C = C_0$ is finite-dimensional, any symmetric invariant nondegenerate bilinear form
gives a `QuadraticZGradedCommAlgebra` concentrated in degree $0$. -/
noncomputable def quadraticDegreeZeroCommAlgebra {k C : Type*} [Field k] [NonUnitalCommRing C]
    [Module k C] [IsScalarTower k C C] [SMulCommClass k C C] [FiniteDimensional k C]
    (B : C →ₗ[k] C →ₗ[k] k) (hsym : IsSymmetricForm B) (hinv : IsAssocInvariantForm B)
    (hnd : IsNondegenerateForm B) : QuadraticZGradedCommAlgebra k C where
  toZGradedSpace := degreeZeroGrading k C
  mul_mem := isGradedMul_degreeZeroGrading k C
  form := B
  shift := 0
  form_symm := hsym
  form_inv := hinv
  form_nondeg := hnd
  form_graded := degreeZeroGrading_form_graded B

/-- Canonical quadratic bilinear form $\varpi(p, q) = (p \cdot q)_0$ on `LaurentPolynomial k`,
satisfying $\varpi(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, -j}$. -/
@[expose] noncomputable def laurentForm (k : Type*) [Field k] :
    LaurentPolynomial k →ₗ[k] LaurentPolynomial k →ₗ[k] k :=
  LinearMap.mk₂ k (fun p q ↦ (p * q).coeff 0)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp)

/-- Evaluation of `laurentForm`. -/
@[simp, grind =] theorem laurentForm_apply {k : Type*} [Field k] (p q : LaurentPolynomial k) :
    laurentForm k p q = (p * q).coeff 0 := rfl

/-- Evaluation of `laurentForm` on Laurent monomials:
$\varpi(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, -j}$. -/
theorem laurentForm_T {k : Type*} [Field k] (i j : ℤ) :
    laurentForm k (LaurentPolynomial.T i) (LaurentPolynomial.T j) =
      if i + j = 0 then (1 : k) else 0 := by
  rw [laurentForm_apply, ← LaurentPolynomial.T_add, LaurentPolynomial.T_apply]

/-- `laurentForm` is symmetric. -/
theorem isSymmetricForm_laurentForm (k : Type*) [Field k] :
    IsSymmetricForm (laurentForm k) := fun p q ↦ by
  simp [laurentForm_apply, mul_comm]

/-- `laurentForm` is associative-invariant. -/
theorem isAssocInvariantForm_laurentForm (k : Type*) [Field k] :
    IsAssocInvariantForm (laurentForm k) := fun c₁ c₂ c₃ ↦ by
  simp [laurentForm_apply, mul_assoc]

private theorem laurent_coeff_mul_T_neg {k : Type*} [Field k] (p : LaurentPolynomial k) (i : ℤ) :
    (p * LaurentPolynomial.T (-i)).coeff 0 = p.coeff i := by
  refine LaurentPolynomial.induction_on' p (fun f g hf hg ↦ ?_) fun j c ↦ ?_
  · rw [add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
      Finsupp.coe_add, Pi.add_apply, Pi.add_apply, hf, hg]
  · rw [← LaurentPolynomial.single_eq_C_mul_T,
      show (LaurentPolynomial.T (-i) : LaurentPolynomial k) = AddMonoidAlgebra.single (-i) 1
        from rfl,
      AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (by omega) h,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]

/-- `laurentForm` is nondegenerate. -/
theorem isNondegenerateForm_laurentForm (k : Type*) [Field k] :
    IsNondegenerateForm (laurentForm k) := fun p hp ↦ by
  ext i
  have h := hp (LaurentPolynomial.T (-i))
  rw [laurentForm_apply, laurent_coeff_mul_T_neg] at h
  simpa using h

/-- `laurentForm` is graded with shift $m = 0$. -/
theorem isGradedBilinear_laurentForm (k : Type*) [Field k] :
    IsGradedBilinear (laurentGrading k) (laurentForm k) :=
  ⟨0, fun _ _ _ _ hx hy hne ↦ by
    obtain ⟨a, rfl⟩ := mem_laurentPiece_iff.mp hx
    obtain ⟨b, rfl⟩ := mem_laurentPiece_iff.mp hy
    simp only [map_smul, LinearMap.smul_apply, laurentForm_T, smul_eq_mul]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne, mul_zero, mul_zero]⟩

/-- The quadratic $\mathbb{Z}$-graded commutative Laurent polynomial algebra
$(k[\mathbb{t}, \mathbb{t}^{-1}], \varpi)$. -/
@[expose] noncomputable def laurentQuadraticZGradedCommAlgebra (k : Type*) [Field k] :
    QuadraticZGradedCommAlgebra k (LaurentPolynomial k) where
  toZGradedCommAlgebra := laurentZGradedCommAlgebra k
  form := laurentForm k
  shift := 0
  form_symm := (isSymmetricForm_iff _).mp (isSymmetricForm_laurentForm k)
  form_inv := (isAssocInvariantForm_iff _).mp (isAssocInvariantForm_laurentForm k)
  form_nondeg := (isNondegenerateForm_iff _).mp (isNondegenerateForm_laurentForm k)
  form_graded := fun _ _ _ _ hx hy hne ↦ by
    obtain ⟨a, rfl⟩ := mem_laurentPiece_iff.mp hx
    obtain ⟨b, rfl⟩ := mem_laurentPiece_iff.mp hy
    simp only [map_smul, LinearMap.smul_apply, laurentForm_T, smul_eq_mul]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne, mul_zero, mul_zero]

/-- The naive Kronecker-delta pairing $\varpi_{\mathrm{naive}}(\mathbb{t}^i, \mathbb{t}^j) =
\delta_{i, j}$ on `LaurentPolynomial k`. -/
noncomputable def laurentNaiveForm (k : Type*) [Field k] :
    LaurentPolynomial k →ₗ[k] LaurentPolynomial k →ₗ[k] k :=
  (Finsupp.lsum k fun i : ℤ ↦
    LinearMap.toSpanSingleton k (LaurentPolynomial k →ₗ[k] k)
      ((Finsupp.lapply (R := k) i).comp
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- Evaluation of `laurentNaiveForm` on Laurent monomials:
$\varpi_{\mathrm{naive}}(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, j}$. -/
theorem laurentNaiveForm_T {k : Type*} [Field k] (i j : ℤ) :
    laurentNaiveForm k (LaurentPolynomial.T i) (LaurentPolynomial.T j) =
      if i = j then (1 : k) else 0 := by
  have hTi : (AddMonoidAlgebra.coeffLinearEquiv k) (LaurentPolynomial.T i : LaurentPolynomial k) =
      Finsupp.single i 1 := rfl
  simp only [laurentNaiveForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hTi,
    Finsupp.lsum_apply]
  rw [Finsupp.sum_single_index (by simp), LinearMap.toSpanSingleton_apply, one_smul]
  change (LaurentPolynomial.T j : LaurentPolynomial k).coeff i = if i = j then 1 else 0
  rw [LaurentPolynomial.T_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm h,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Counterexample showing that
$\varpi_{\mathrm{naive}}(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, j}$ fails associative invariance
on $\mathbb{t}^1, \mathbb{t}^1, 1$. -/
theorem not_isAssocInvariantForm_laurentNaiveForm (k : Type*) [Field k] :
    ¬ IsAssocInvariantForm (laurentNaiveForm k) := fun h ↦ by
  have h1 := h (LaurentPolynomial.T 1) (LaurentPolynomial.T 1) 1
  rw [mul_one, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero, laurentNaiveForm_T,
    laurentNaiveForm_T] at h1
  norm_num at h1

/-- Counterexample showing that
$\varpi_{\mathrm{naive}}(\mathbb{t}^i, \mathbb{t}^j) = \delta_{i, j}$ fails gradedness for every
candidate shift $m \in \mathbb{Z}$. -/
theorem not_isGradedBilinear_laurentNaiveForm (k : Type*) [Field k] :
    ¬ IsGradedBilinear (laurentGrading k) (laurentNaiveForm k) := fun ⟨m, hm⟩ ↦ by
  let i : ℤ := |m| + 1
  have h0 := hm (mem_laurentPiece_T k i) (mem_laurentPiece_T k i)
    (by have := abs_nonneg m; have := neg_abs_le m; omega)
  rw [laurentNaiveForm_T, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h0
  exact one_ne_zero h0

/-! ### Induced pairings $\bar{\varpi}$ and left nondegeneracy -/

section InducedPairings

private theorem exists_leftInverse_of_injective {k U W : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {f : U →ₗ[k] W} (hf : Function.Injective f) :
    ∃ g : W →ₗ[k] U, g.comp f = LinearMap.id := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e : U ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp ((LinearMap.range f).projectionOnto Q hQ),
    LinearMap.ext fun u ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [Submodule.projectionOnto_apply_of_mem_left hQ ⟨u, rfl⟩]
  exact e.symm_apply_apply u

private theorem tensorProduct_map_injective {k U₁ U₂ W₁ W₂ : Type*} [Field k]
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {f : U₁ →ₗ[k] W₁} {g : U₂ →ₗ[k] W₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := exists_leftInverse_of_injective hf
  obtain ⟨g', hg'⟩ := exists_leftInverse_of_injective hg
  refine Function.HasLeftInverse.injective ⟨TensorProduct.map f' g', fun t ↦ ?_⟩
  change (TensorProduct.map f' g').comp (TensorProduct.map f g) t = t
  rw [← TensorProduct.map_comp, hf', hg', TensorProduct.map_id, LinearMap.id_apply]

/-- Tensor product of two bilinear pairings $B_1 : U_1 \to_k V_1 \to_k k$ and
$B_2 : U_2 \to_k V_2 \to_k k$. -/
def dualPair2Form {k U₁ U₂ V₁ V₂ : Type*} [CommRing k] [AddCommGroup U₁] [Module k U₁]
    [AddCommGroup U₂] [Module k U₂] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
    [Module k V₂] (B₁ : U₁ →ₗ[k] V₁ →ₗ[k] k) (B₂ : U₂ →ₗ[k] V₂ →ₗ[k] k) :
    (U₁ ⊗[k] U₂) →ₗ[k] (V₁ ⊗[k] V₂) →ₗ[k] k :=
  TensorProduct.curry <|
    ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (TensorProduct.lift B₁)
      (TensorProduct.lift B₂))).comp
      (TensorProduct.tensorTensorTensorComm k U₁ U₂ V₁ V₂).toLinearMap

/-- Evaluation of `dualPair2Form` on pure tensors. -/
@[simp, grind =] theorem dualPair2Form_tmul {k U₁ U₂ V₁ V₂ : Type*} [CommRing k]
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (B₁ : U₁ →ₗ[k] V₁ →ₗ[k] k) (B₂ : U₂ →ₗ[k] V₂ →ₗ[k] k)
    (u₁ : U₁) (u₂ : U₂) (v₁ : V₁) (v₂ : V₂) :
    dualPair2Form B₁ B₂ (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) = B₁ u₁ v₁ * B₂ u₂ v₂ := by
  simp [dualPair2Form]

/-- Left nondegeneracy of `dualPair2Form` when both component pairings inject into the duals of
finite-dimensional vector spaces. -/
theorem dualPair2Form_injective {k U₁ U₂ V₁ V₂ : Type*} [Field k]
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {B₁ : U₁ →ₗ[k] V₁ →ₗ[k] k} {B₂ : U₂ →ₗ[k] V₂ →ₗ[k] k}
    (h₁ : Function.Injective B₁) (h₂ : Function.Injective B₂) :
    Function.Injective (dualPair2Form B₁ B₂) := by
  have heq : (dualPair2Form B₁ B₂ : (U₁ ⊗[k] U₂) →ₗ[k] Module.Dual k (V₁ ⊗[k] V₂)) =
      (TensorProduct.dualDistribEquiv k V₁ V₂).toLinearMap.comp (TensorProduct.map B₁ B₂) := by
    refine TensorProduct.ext' fun u₁ u₂ ↦ TensorProduct.ext' fun v₁ v₂ ↦ ?_
    simp [dualPair2Form_tmul]
  rw [heq]
  exact (TensorProduct.dualDistribEquiv k V₁ V₂).injective.comp (tensorProduct_map_injective h₁ h₂)

variable {k C : Type*} [Field k] [NonUnitalCommRing C] [Module k C]
  [IsScalarTower k C C] [SMulCommClass k C C]

/-- Restriction $C_i \to_k C_p \to_k k$ of the bilinear form of a quadratic $\mathbb{Z}$-graded
algebra to two homogeneous pieces. -/
@[expose] def pieceForm (Q : QuadraticZGradedCommAlgebra k C) (i p : ℤ) :
    Q.piece i →ₗ[k] Q.piece p →ₗ[k] k :=
  LinearMap.compl₁₂ Q.form (Q.piece i).subtype (Q.piece p).subtype

/-- Evaluation of `pieceForm`. -/
@[simp, grind =] theorem pieceForm_apply (Q : QuadraticZGradedCommAlgebra k C) (i p : ℤ)
    (x : Q.piece i) (y : Q.piece p) :
    pieceForm Q i p x y = Q.form x.1 y.1 := rfl

/-- Injectivity of `pieceForm Q i p` whenever $i + p + m = 0$. -/
theorem pieceForm_injective (Q : QuadraticZGradedCommAlgebra k C) {i p : ℤ}
    (hip : i + p + Q.shift = 0) : Function.Injective (pieceForm Q i p) :=
  LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ Subtype.ext <| Q.form_nondeg x.1 fun z ↦ by
    classical
    rw [← Q.sum_proj_eq z fun j hj ↦ (Q.finite_support_proj z).mem_toFinset.mpr hj, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = p
    · subst hj; exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Q.proj j z)
    · exact Q.form_graded x.2 (Q.proj j z).2 (by omega)

/-- Homogeneous piece pairing $C_i \to_k C_{-i - m} \to_k k$ induced by a quadratic form. -/
@[expose] def piecePair (Q : QuadraticZGradedCommAlgebra k C) (i : ℤ) :
    Q.piece i →ₗ[k] Q.piece (-i - Q.shift) →ₗ[k] k :=
  pieceForm Q i (-i - Q.shift)

/-- Evaluation of `piecePair`. -/
@[simp, grind =] theorem piecePair_apply (Q : QuadraticZGradedCommAlgebra k C) (i : ℤ)
    (x : Q.piece i) (y : Q.piece (-i - Q.shift)) :
    piecePair Q i x y = Q.form x.1 y.1 := rfl

/-- Injectivity of `piecePair Q i : Q.piece i →ₗ[k] Module.Dual k (Q.piece (-i - Q.shift))`. -/
theorem piecePair_injective (Q : QuadraticZGradedCommAlgebra k C) (i : ℤ) :
    Function.Injective (piecePair Q i) :=
  pieceForm_injective Q (by omega)

/-- Canonical linear equivalence $C_i \simeq_k C_{-i - m}^*$ induced by `piecePair Q i`. -/
@[expose] noncomputable def piecePairEquiv (Q : QuadraticZGradedCommAlgebra k C) (i : ℤ) :
    Q.piece i ≃ₗ[k] Module.Dual k (Q.piece (-i - Q.shift)) :=
  have h1 : Module.finrank k (Q.piece i) ≤ Module.finrank k (Q.piece (-i - Q.shift)) := by
    rw [← Subspace.dual_finrank_eq (K := k) (V := Q.piece (-i - Q.shift))]
    exact (piecePair Q i).finrank_le_finrank_of_injective (piecePair_injective Q i)
  have h2 : Module.finrank k (Q.piece (-i - Q.shift)) ≤ Module.finrank k (Q.piece i) := by
    rw [← Subspace.dual_finrank_eq (K := k) (V := Q.piece i)]
    exact (pieceForm Q (-i - Q.shift) i).finrank_le_finrank_of_injective
      (pieceForm_injective Q (by omega))
  LinearEquiv.ofInjectiveOfFinrankEq (piecePair Q i) (piecePair_injective Q i) <| by
    rw [Subspace.dual_finrank_eq]; exact le_antisymm h1 h2

/-- Evaluation of `piecePairEquiv`. -/
@[simp, grind =] theorem piecePairEquiv_apply (Q : QuadraticZGradedCommAlgebra k C) (i : ℤ)
    (x : Q.piece i) (y : Q.piece (-i - Q.shift)) :
    piecePairEquiv Q i x y = Q.form x.1 y.1 := rfl

private noncomputable def decomp2 (Q : QuadraticZGradedCommAlgebra k C) :
    C ⊗[k] C ≃ₗ[k] ⨁ pq : ℤ × ℤ, Q.piece pq.1 ⊗[k] Q.piece pq.2 :=
  (TensorProduct.congr Q.decomp Q.decomp).trans
    (TensorProduct.directSum k k (fun p ↦ Q.piece p) (fun q ↦ Q.piece q))

/-- Induced bilinear pairing $\bar{\varpi} : (C\,\hat{\otimes}\,C) \to_k (C \otimes_k C) \to_k k$
extending $\varpi$ to the $2$-fold completed tensor product. -/
noncomputable def completedPair2 (Q : QuadraticZGradedCommAlgebra k C) :
    CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace →ₗ[k] (C ⊗[k] C) →ₗ[k] k where
  toFun X :=
    (DirectSum.toModule k (ℤ × ℤ) k fun pq ↦
      dualPair2Form (pieceForm Q (-pq.1 - Q.shift) pq.1) (pieceForm Q (-pq.2 - Q.shift) pq.2)
        (X (-pq.1 - Q.shift) (-pq.2 - Q.shift))).comp (decomp2 Q).toLinearMap
  map_add' X Y := LinearMap.ext fun z ↦ by
    let F : ℤ × ℤ → Type _ := fun pq ↦ Q.piece pq.1 ⊗[k] Q.piece pq.2
    change DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q z) =
      DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q z) +
        DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q z)
    refine DirectSum.induction_on (decomp2 Q z) (by simp) (fun pq u ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k (ℤ × ℤ) k _ (DirectSum.lof k (ℤ × ℤ) F pq u) =
      DirectSum.toModule k (ℤ × ℤ) k _ (DirectSum.lof k (ℤ × ℤ) F pq u) +
        DirectSum.toModule k (ℤ × ℤ) k _ (DirectSum.lof k (ℤ × ℤ) F pq u)
    simp
  map_smul' r X := LinearMap.ext fun z ↦ by
    let F : ℤ × ℤ → Type _ := fun pq ↦ Q.piece pq.1 ⊗[k] Q.piece pq.2
    change DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q z) =
      r * DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q z)
    refine DirectSum.induction_on (decomp2 Q z) (by simp) (fun pq u ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k (ℤ × ℤ) k _ (DirectSum.lof k (ℤ × ℤ) F pq u) =
      r * DirectSum.toModule k (ℤ × ℤ) k _ (DirectSum.lof k (ℤ × ℤ) F pq u)
    simp

/-- Evaluation of `completedPair2` on homogeneous pure tensors. -/
theorem completedPair2_tmul_of_mem (Q : QuadraticZGradedCommAlgebra k C)
    (X : CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace) {p q : ℤ} {c₁ c₂ : C}
    (hc₁ : c₁ ∈ Q.piece p) (hc₂ : c₂ ∈ Q.piece q) :
    completedPair2 Q X (c₁ ⊗ₜ[k] c₂) =
      dualPair2Form (pieceForm Q (-p - Q.shift) p) (pieceForm Q (-q - Q.shift) q)
        (X (-p - Q.shift) (-q - Q.shift)) (⟨c₁, hc₁⟩ ⊗ₜ[k] ⟨c₂, hc₂⟩) := by
  change DirectSum.toModule k (ℤ × ℤ) k _ (decomp2 Q (c₁ ⊗ₜ[k] c₂)) = _
  rw [decomp2, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    Q.decomp_of_mem p ⟨c₁, hc₁⟩, Q.decomp_of_mem q ⟨c₂, hc₂⟩,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof]

private theorem completedPair2_tmul_of_mem' (Q : QuadraticZGradedCommAlgebra k C)
    (X : CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace) {i j p q : ℤ}
    (hi : -p - Q.shift = i) (hj : -q - Q.shift = j) {c₁ c₂ : C}
    (hc₁ : c₁ ∈ Q.piece p) (hc₂ : c₂ ∈ Q.piece q) :
    completedPair2 Q X (c₁ ⊗ₜ[k] c₂) =
      dualPair2Form (pieceForm Q i p) (pieceForm Q j q) (X i j) (⟨c₁, hc₁⟩ ⊗ₜ[k] ⟨c₂, hc₂⟩) := by
  subst hi; subst hj; exact completedPair2_tmul_of_mem Q X hc₁ hc₂

/-- Left nondegeneracy of `completedPair2`: if $\bar{\varpi}(X, c_1 \otimes c_2) = 0$ for all
$c_1, c_2 \in C$, then $X = 0$. -/
theorem eq_zero_of_completedPair2_eq_zero (Q : QuadraticZGradedCommAlgebra k C)
    {X : CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace}
    (h : ∀ c₁ c₂ : C, completedPair2 Q X (c₁ ⊗ₜ[k] c₂) = 0) : X = 0 := by
  funext i j
  let p : ℤ := -i - Q.shift
  let q : ℤ := -j - Q.shift
  refine dualPair2Form_injective (pieceForm_injective Q (i := i) (p := p) (by omega))
    (pieceForm_injective Q (i := j) (p := q) (by omega)) ?_
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  refine TensorProduct.ext' fun y₁ y₂ ↦ ?_
  rw [← completedPair2_tmul_of_mem' Q X (by omega) (by omega) y₁.2 y₂.2]
  exact h y₁.1 y₂.1

/-- Symmetry of `completedPair2` under $\hat{\tau}$ and $\tau$:
$\bar{\varpi}(\hat{\tau}(X), c_1 \otimes c_2) = \bar{\varpi}(X, c_2 \otimes c_1)$. -/
theorem completedPair2_completedSwap (Q : QuadraticZGradedCommAlgebra k C)
    (X : CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace) (c₁ c₂ : C) :
    completedPair2 Q (completedSwap Q.toZGradedSpace X) (c₁ ⊗ₜ[k] c₂) =
      completedPair2 Q X (c₂ ⊗ₜ[k] c₁) := by
  induction c₁ using Q.induction_on with
  | h0 => simp
  | hadd u v hu hv =>
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hu, hv]
  | hhom p x =>
    induction c₂ using Q.induction_on with
    | h0 => simp
    | hadd u v hu hv =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | hhom q y =>
      rw [completedPair2_tmul_of_mem Q (completedSwap Q.toZGradedSpace X) x.2 y.2,
        completedPair2_tmul_of_mem Q X y.2 x.2, completedSwap_apply]
      refine TensorProduct.inductionOn (X (-q - Q.shift) (-p - Q.shift))
        (fun u v ↦ by simp [mul_comm])
        fun u v hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]

private noncomputable def decomp3 (Q : QuadraticZGradedCommAlgebra k C) :
    (C ⊗[k] C) ⊗[k] C ≃ₗ[k]
      ⨁ pqr : (ℤ × ℤ) × ℤ, (Q.piece pqr.1.1 ⊗[k] Q.piece pqr.1.2) ⊗[k] Q.piece pqr.2 :=
  (TensorProduct.congr (decomp2 Q) Q.decomp).trans
    (TensorProduct.directSum k k
      (fun pq : ℤ × ℤ ↦ Q.piece pq.1 ⊗[k] Q.piece pq.2) (fun r : ℤ ↦ Q.piece r))

/-- Induced $3$-fold pairing $\bar{\varpi} : C^{\hat{\otimes} 3} \to_k ((C \otimes_k C) \otimes_k C)
\to_k k$. -/
noncomputable def completedPair3 (Q : QuadraticZGradedCommAlgebra k C) :
    CompletedTensor3 Q.toZGradedSpace →ₗ[k] ((C ⊗[k] C) ⊗[k] C) →ₗ[k] k where
  toFun Y :=
    (DirectSum.toModule k ((ℤ × ℤ) × ℤ) k fun pqr ↦
      dualPair2Form
        (dualPair2Form (pieceForm Q (-pqr.1.1 - Q.shift) pqr.1.1)
          (pieceForm Q (-pqr.1.2 - Q.shift) pqr.1.2))
        (pieceForm Q (-pqr.2 - Q.shift) pqr.2)
        (Y (-pqr.1.1 - Q.shift) (-pqr.1.2 - Q.shift) (-pqr.2 - Q.shift))).comp
      (decomp3 Q).toLinearMap
  map_add' Y₁ Y₂ := LinearMap.ext fun z ↦ by
    let F : (ℤ × ℤ) × ℤ → Type _ :=
      fun pqr ↦ (Q.piece pqr.1.1 ⊗[k] Q.piece pqr.1.2) ⊗[k] Q.piece pqr.2
    change DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q z) =
      DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q z) +
        DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q z)
    refine DirectSum.induction_on (decomp3 Q z) (by simp) (fun pqr u ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (DirectSum.lof k ((ℤ × ℤ) × ℤ) F pqr u) =
      DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (DirectSum.lof k ((ℤ × ℤ) × ℤ) F pqr u) +
        DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (DirectSum.lof k ((ℤ × ℤ) × ℤ) F pqr u)
    simp
  map_smul' r Y := LinearMap.ext fun z ↦ by
    let F : (ℤ × ℤ) × ℤ → Type _ :=
      fun pqr ↦ (Q.piece pqr.1.1 ⊗[k] Q.piece pqr.1.2) ⊗[k] Q.piece pqr.2
    change DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q z) =
      r * DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q z)
    refine DirectSum.induction_on (decomp3 Q z) (by simp) (fun pqr u ↦ ?_)
      fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (DirectSum.lof k ((ℤ × ℤ) × ℤ) F pqr u) =
      r * DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (DirectSum.lof k ((ℤ × ℤ) × ℤ) F pqr u)
    simp

/-- Evaluation of `completedPair3` on homogeneous pure tensors. -/
theorem completedPair3_tmul_of_mem (Q : QuadraticZGradedCommAlgebra k C)
    (Y : CompletedTensor3 Q.toZGradedSpace) {p q r : ℤ} {c₁ c₂ c₃ : C}
    (hc₁ : c₁ ∈ Q.piece p) (hc₂ : c₂ ∈ Q.piece q) (hc₃ : c₃ ∈ Q.piece r) :
    completedPair3 Q Y ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) =
      dualPair2Form
        (dualPair2Form (pieceForm Q (-p - Q.shift) p) (pieceForm Q (-q - Q.shift) q))
        (pieceForm Q (-r - Q.shift) r)
        (Y (-p - Q.shift) (-q - Q.shift) (-r - Q.shift))
        ((⟨c₁, hc₁⟩ ⊗ₜ[k] ⟨c₂, hc₂⟩) ⊗ₜ[k] ⟨c₃, hc₃⟩) := by
  change DirectSum.toModule k ((ℤ × ℤ) × ℤ) k _ (decomp3 Q ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃)) = _
  rw [decomp3, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    decomp2, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    Q.decomp_of_mem p ⟨c₁, hc₁⟩, Q.decomp_of_mem q ⟨c₂, hc₂⟩, Q.decomp_of_mem r ⟨c₃, hc₃⟩,
    TensorProduct.directSum_lof_tmul_lof, TensorProduct.directSum_lof_tmul_lof,
    DirectSum.toModule_lof]

private theorem completedPair3_tmul_of_mem' (Q : QuadraticZGradedCommAlgebra k C)
    (Y : CompletedTensor3 Q.toZGradedSpace) {i j l p q r : ℤ}
    (hi : -p - Q.shift = i) (hj : -q - Q.shift = j) (hl : -r - Q.shift = l) {c₁ c₂ c₃ : C}
    (hc₁ : c₁ ∈ Q.piece p) (hc₂ : c₂ ∈ Q.piece q) (hc₃ : c₃ ∈ Q.piece r) :
    completedPair3 Q Y ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) =
      dualPair2Form (dualPair2Form (pieceForm Q i p) (pieceForm Q j q)) (pieceForm Q l r)
        (Y i j l) ((⟨c₁, hc₁⟩ ⊗ₜ[k] ⟨c₂, hc₂⟩) ⊗ₜ[k] ⟨c₃, hc₃⟩) := by
  subst hi; subst hj; subst hl; exact completedPair3_tmul_of_mem Q Y hc₁ hc₂ hc₃

/-- Left nondegeneracy of `completedPair3`: if $\bar{\varpi}(Y, (c_1 \otimes c_2) \otimes c_3) = 0$
for all $c_1, c_2, c_3 \in C$, then $Y = 0$. -/
theorem eq_zero_of_completedPair3_eq_zero (Q : QuadraticZGradedCommAlgebra k C)
    {Y : CompletedTensor3 Q.toZGradedSpace}
    (h : ∀ c₁ c₂ c₃ : C, completedPair3 Q Y ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) = 0) : Y = 0 := by
  funext i j l
  let p : ℤ := -i - Q.shift
  let q : ℤ := -j - Q.shift
  let r : ℤ := -l - Q.shift
  refine dualPair2Form_injective
    (dualPair2Form_injective (pieceForm_injective Q (i := i) (p := p) (by omega))
      (pieceForm_injective Q (i := j) (p := q) (by omega)))
    (pieceForm_injective Q (i := l) (p := r) (by omega)) ?_
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero]
  refine TensorProduct.ext' fun y₁₂ y₃ ↦ TensorProduct.inductionOn y₁₂ (fun y₁ y₂ ↦ ?_)
    fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv]
  rw [← completedPair3_tmul_of_mem' Q Y (by omega) (by omega) (by omega) y₁.2 y₂.2 y₃.2]
  exact h y₁.1 y₂.1 y₃.1

end InducedPairings

section IterTensorPairings

private def iterTensorZeroEquiv {k ι : Type*} [Field k] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (idx : Fin 0 → ι) :
    IterTensor k M idx ≃ₗ[k] k where
  toFun x := ULift.down (α := k) x.val
  invFun c := ⟨ULift.up c⟩
  left_inv x := by cases x with | mk val => cases val; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def iterTensorOneEquiv {k ι : Type*} [Field k] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (idx : Fin 1 → ι) :
    IterTensor k M idx ≃ₗ[k] M (idx 0) where
  toFun x := ULift.down (α := M (idx 0)) x.val
  invFun m := ⟨ULift.up m⟩
  left_inv x := by cases x with | mk val => cases val; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def iterTensorSplit {k ι : Type*} [Field k] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {n : ℕ} (idx : Fin (n + 2) → ι) :
    IterTensor k M idx ≃ₗ[k]
      IterTensor k M (Fin.init idx) ⊗[k] M (idx (Fin.last (n + 1))) :=
  let prev := iterTensorBuild k M (n + 1) (Fin.init idx)
  let _ : AddCommGroup prev.carrier := prev.addCommGroup
  let _ : Module k prev.carrier := prev.module
  let T := prev.carrier ⊗[k] M (idx (Fin.last (n + 1)))
  let e₀ : IterTensor k M idx ≃ₗ[k] T :=
    { toFun x := x.val, invFun t := ⟨t⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let e₁ : prev.carrier ≃ₗ[k] IterTensor k M (Fin.init idx) :=
    { toFun u := ⟨u⟩, invFun u := u.val,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  e₀.trans (TensorProduct.congr e₁ (LinearEquiv.refl k _))

/-- Pure tensor $c_0 \otimes \cdots \otimes c_{n - 1} \in C^{\otimes n}$ inside `TensorPower`. -/
noncomputable def tensorPowerElem (k C : Type*) [Field k] [AddCommGroup C] [Module k C] :
    ∀ {n : ℕ} (_ : Fin n → C), TensorPower k C n
  | 0, _ => (iterTensorZeroEquiv (k := k) (M := fun _ : Unit ↦ C) (fun _ ↦ ())).symm 1
  | 1, f => (iterTensorOneEquiv (k := k) (M := fun _ : Unit ↦ C) (fun _ ↦ ())).symm (f 0)
  | n + 2, f =>
    (iterTensorSplit (k := k) (M := fun _ : Unit ↦ C) (fun _ : Fin (n + 2) ↦ ())).symm
      (tensorPowerElem k C (Fin.init f) ⊗ₜ[k] f (Fin.last (n + 1)))

/-- Homogeneous pure tensor $c_0 \otimes \cdots \otimes c_{n - 1} \in C_{j_0} \otimes_k \cdots
\otimes_k C_{j_{n - 1}}$ inside `IterTensor`. -/
noncomputable def iterTensorElem {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (Q : ZGradedSpace k C) :
    ∀ {n : ℕ} (idx : Fin n → ℤ) (_ : ∀ r, Q.piece (idx r)),
      IterTensor k (fun i ↦ Q.piece i) idx
  | 0, idx, _ => (iterTensorZeroEquiv (k := k) (M := fun i ↦ Q.piece i) idx).symm 1
  | 1, idx, f => (iterTensorOneEquiv (k := k) (M := fun i ↦ Q.piece i) idx).symm (f 0)
  | n + 2, idx, f =>
    (iterTensorSplit (k := k) (M := fun i ↦ Q.piece i) idx).symm
      (iterTensorElem Q (Fin.init idx) (fun r ↦ f (Fin.castSucc r)) ⊗ₜ[k] f (Fin.last (n + 1)))

private def iterTensorCast {k ι : Type*} [Field k] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] {n : ℕ} {idx₁ idx₂ : Fin n → ι} (h : idx₁ = idx₂) :
    IterTensor k M idx₁ ≃ₗ[k] IterTensor k M idx₂ := by
  subst h; exact LinearEquiv.refl k _

private def pieceCastAux {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {a b : ℤ} (h : a = b) :
    G.piece a ≃ₗ[k] G.piece b := by
  subst h; exact LinearEquiv.refl k _

private theorem pieceCastAux_coe {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {a b : ℤ} (h : a = b) (x : G.piece a) :
    (pieceCastAux G h x : C) = x.1 := by
  subst h; rfl

private theorem coe_cast_piece {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {a b : ℤ} (h : a = b) (x : G.piece a) :
    ((h ▸ x : G.piece b) : C) = x.1 := by
  subst h; rfl

private def pieceCast {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {n : ℕ} (idx' : Fin (n + 1) → ℤ) (j : ℤ) :
    G.piece j ≃ₗ[k] G.piece (Fin.snoc (α := fun _ ↦ ℤ) idx' j (Fin.last (n + 1))) :=
  pieceCastAux G (Fin.snoc_last (α := fun _ ↦ ℤ) j idx').symm

private noncomputable def iterTensorSnoc {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {n : ℕ} (idx' : Fin (n + 1) → ℤ) (j : ℤ) :
    IterTensor k (fun i ↦ G.piece i) idx' →ₗ[k]
      G.piece j →ₗ[k] IterTensor k (fun i ↦ G.piece i) (Fin.snoc (α := fun _ ↦ ℤ) idx' j) :=
  LinearMap.compl₁₂
    (TensorProduct.curry
      (iterTensorSplit (k := k) (M := fun i ↦ G.piece i)
        (Fin.snoc (α := fun _ ↦ ℤ) idx' j)).symm.toLinearMap)
    (iterTensorCast (Fin.init_snoc (α := fun _ ↦ ℤ) j idx').symm).toLinearMap
    (pieceCast G idx' j).toLinearMap

private theorem iterTensor_vanish_of_forall_elem {k C : Type*} [Field k] [AddCommGroup C]
    [Module k C] (G : ZGradedSpace k C) :
    ∀ (m : ℕ) (jdx : Fin m → ℤ)
      (w : IterTensor k (fun i ↦ G.piece i) jdx)
      (φ : IterTensor k (fun i ↦ G.piece i) jdx →ₗ[k] k),
      (∀ g : ∀ r, G.piece (jdx r), φ (iterTensorElem G jdx g) = 0) →
      φ w = 0
  | 0, jdx, w, φ, hφ => by
    have hw : w = (iterTensorZeroEquiv jdx w) • iterTensorElem G jdx (fun r ↦ Fin.elim0 r) := by
      apply (iterTensorZeroEquiv jdx).injective
      simp [iterTensorElem]
    rw [hw, map_smul, hφ (fun r ↦ Fin.elim0 r), smul_zero]
  | 1, jdx, w, φ, hφ => by
    let g : ∀ r : Fin 1, G.piece (jdx r) := fun r ↦ (Fin.eq_zero r) ▸ iterTensorOneEquiv jdx w
    have hw : w = iterTensorElem G jdx g := by
      apply (iterTensorOneEquiv jdx).injective
      simp [iterTensorElem, g]
    rw [hw]; exact hφ g
  | m + 2, jdx, w, φ, hφ => by
    rw [← (iterTensorSplit jdx).symm_apply_apply w]
    refine TensorProduct.inductionOn (iterTensorSplit jdx w) (fun a b ↦ ?_)
      fun x₁ x₂ hx₁ hx₂ ↦ by rw [map_add, map_add, hx₁, hx₂, add_zero]
    let ψ : IterTensor k (fun i ↦ G.piece i) (Fin.init jdx) →ₗ[k] k :=
      φ.comp ((iterTensorSplit jdx).symm.toLinearMap.comp ((TensorProduct.mk k _ _).flip b))
    refine iterTensor_vanish_of_forall_elem G (m + 1) (Fin.init jdx) a ψ fun g ↦ ?_
    let gExt : ∀ r : Fin (m + 2), G.piece (jdx r) :=
      Fin.lastCases (motive := fun r ↦ G.piece (jdx r)) b g
    have hg1 : (fun r : Fin (m + 1) ↦ gExt r.castSucc) = g :=
      funext fun r ↦ Fin.lastCases_castSucc (motive := fun r ↦ G.piece (jdx r)) r
    have hg2 : gExt (Fin.last (m + 1)) = b :=
      Fin.lastCases_last (motive := fun r ↦ G.piece (jdx r))
    have helem : iterTensorElem G jdx gExt =
        (iterTensorSplit jdx).symm (iterTensorElem G (Fin.init jdx) g ⊗ₜ[k] b) := by
      dsimp only [iterTensorElem]
      exact congrArg (iterTensorSplit jdx).symm (congrArg₂ (· ⊗ₜ[k] ·)
        (congrArg (iterTensorElem G (Fin.init jdx)) hg1) hg2)
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
      TensorProduct.mk_apply, ← helem]
    exact hφ gExt

private theorem iterTensorCast_elem {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {m : ℕ} {idx₁ idx₂ : Fin m → ℤ} (h : idx₁ = idx₂)
    (g : ∀ r, G.piece (idx₂ r)) :
    iterTensorCast h (iterTensorElem G idx₁ fun r ↦ (congrFun h r).symm ▸ g r) =
      iterTensorElem G idx₂ g := by
  subst h; rfl

private theorem lof_iterTensorSnoc_eq {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (G : ZGradedSpace k C) {n : ℕ} {idx' : Fin (n + 1) → ℤ} {j : ℤ}
    {idx : Fin (n + 2) → ℤ} (h : Fin.snoc (α := fun _ ↦ ℤ) idx' j = idx)
    (f : ∀ r, G.piece (idx r))
    (g' : ∀ r, G.piece (idx' r)) (hg' : ∀ r, (g' r).1 = (f r.castSucc).1)
    (v : G.piece j) (hv : v.1 = (f (Fin.last (n + 1))).1) :
    DirectSum.lof k (Fin (n + 2) → ℤ) (fun l ↦ IterTensor k (fun i ↦ G.piece i) l)
        (Fin.snoc (α := fun _ ↦ ℤ) idx' j) (iterTensorSnoc G idx' j (iterTensorElem G idx' g') v) =
      DirectSum.lof k (Fin (n + 2) → ℤ) (fun l ↦ IterTensor k (fun i ↦ G.piece i) l)
        idx (iterTensorElem G idx f) := by
  subst h
  congr 1
  dsimp only [iterTensorSnoc, iterTensorElem]
  rw [LinearMap.compl₁₂_apply, TensorProduct.curry_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  refine congrArg (iterTensorSplit (Fin.snoc (α := fun _ ↦ ℤ) idx' j)).symm
    (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
  · have hge : g' = fun r ↦
        (congrFun (Fin.init_snoc (α := fun _ ↦ ℤ) j idx').symm r).symm ▸ f r.castSucc :=
      funext fun r ↦ Subtype.ext ((hg' r).trans (coe_cast_piece G _ (f r.castSucc)).symm)
    rw [hge]
    exact iterTensorCast_elem G (Fin.init_snoc (α := fun _ ↦ ℤ) j idx').symm
      (fun r ↦ f r.castSucc)
  · exact Subtype.ext (by rw [pieceCast, pieceCastAux_coe, hv])

variable {k C : Type*} [Field k] [NonUnitalCommRing C] [Module k C]
  [IsScalarTower k C C] [SMulCommClass k C C]

/-- Multidegree-block bilinear pairing on $n$-fold homogeneous tensor products induced by a
quadratic $\mathbb{Z}$-graded commutative algebra. -/
noncomputable def iterTensorPair (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ {n : ℕ} (idx₁ idx₂ : Fin n → ℤ),
      IterTensor k (fun i ↦ Q.piece i) idx₁ →ₗ[k]
        IterTensor k (fun i ↦ Q.piece i) idx₂ →ₗ[k] k
  | 0, idx₁, idx₂ =>
    LinearMap.compl₁₂ (LinearMap.mul k k)
      (iterTensorZeroEquiv idx₁).toLinearMap (iterTensorZeroEquiv idx₂).toLinearMap
  | 1, idx₁, idx₂ =>
    LinearMap.compl₁₂ (pieceForm Q (idx₁ 0) (idx₂ 0))
      (iterTensorOneEquiv idx₁).toLinearMap (iterTensorOneEquiv idx₂).toLinearMap
  | n + 2, idx₁, idx₂ =>
    LinearMap.compl₁₂
      (dualPair2Form (iterTensorPair Q (Fin.init idx₁) (Fin.init idx₂))
        (pieceForm Q (idx₁ (Fin.last (n + 1))) (idx₂ (Fin.last (n + 1)))))
      (iterTensorSplit idx₁).toLinearMap (iterTensorSplit idx₂).toLinearMap

/-- Product formula $\prod_{r = 0}^{n - 1} \varpi(g_1(r), g_2(r))$ for `iterTensorPair` on
homogeneous pure tensors. -/
theorem iterTensorPair_elem (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ {n : ℕ} (idx₁ idx₂ : Fin n → ℤ) (g₁ : ∀ r, Q.piece (idx₁ r)) (g₂ : ∀ r, Q.piece (idx₂ r)),
      iterTensorPair Q idx₁ idx₂ (iterTensorElem Q.toZGradedSpace idx₁ g₁)
          (iterTensorElem Q.toZGradedSpace idx₂ g₂) =
        ∏ r : Fin n, Q.form (g₁ r).1 (g₂ r).1
  | 0, idx₁, idx₂, _, _ => by
    simp [iterTensorPair, iterTensorElem]
  | 1, idx₁, idx₂, g₁, g₂ => by
    simp [iterTensorPair, iterTensorElem]
  | n + 2, idx₁, idx₂, g₁, g₂ => by
    have ih := iterTensorPair_elem Q (Fin.init idx₁) (Fin.init idx₂)
      (fun r ↦ g₁ (Fin.castSucc r)) (fun r ↦ g₂ (Fin.castSucc r))
    dsimp only [iterTensorPair, iterTensorElem]
    rw [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, dualPair2Form_tmul, ih,
      pieceForm_apply]
    exact (Fin.prod_univ_castSucc fun r ↦ Q.form (g₁ r).1 (g₂ r).1).symm

private theorem finiteDimensional_iterTensor (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ (n : ℕ) (idx : Fin n → ℤ),
      FiniteDimensional k (IterTensor k (fun i ↦ Q.piece i) idx)
  | 0, idx => (iterTensorZeroEquiv (k := k) (M := fun i ↦ Q.piece i) idx).symm.finiteDimensional
  | 1, idx => (iterTensorOneEquiv (k := k) (M := fun i ↦ Q.piece i) idx).symm.finiteDimensional
  | n + 2, idx =>
    let _ := finiteDimensional_iterTensor Q (n + 1) (Fin.init idx)
    (iterTensorSplit (k := k) (M := fun i ↦ Q.piece i) idx).symm.finiteDimensional

private theorem iterTensorPair_injective (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ (n : ℕ) (idx₁ idx₂ : Fin n → ℤ),
      (∀ r : Fin n, idx₁ r + idx₂ r + Q.shift = 0) →
      Function.Injective (iterTensorPair Q idx₁ idx₂)
  | 0, idx₁, idx₂, _ => LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
    apply (iterTensorZeroEquiv idx₁).injective
    have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ((iterTensorZeroEquiv idx₂).symm 1)
    simpa [iterTensorPair] using h1
  | 1, idx₁, idx₂, hsum => by
    intro x₁ x₂ h
    apply (iterTensorOneEquiv idx₁).injective
    apply pieceForm_injective Q (hsum 0)
    refine LinearMap.ext fun y ↦ ?_
    simpa [iterTensorPair] using LinearMap.congr_fun h ((iterTensorOneEquiv idx₂).symm y)
  | n + 2, idx₁, idx₂, hsum => by
    have _ := finiteDimensional_iterTensor Q (n + 1) (Fin.init idx₂)
    have hdual := dualPair2Form_injective
      (iterTensorPair_injective Q (n + 1) (Fin.init idx₁) (Fin.init idx₂)
        fun r ↦ hsum (Fin.castSucc r))
      (pieceForm_injective Q (hsum (Fin.last (n + 1))))
    intro x₁ x₂ h
    apply (iterTensorSplit idx₁).injective
    apply hdual
    refine LinearMap.ext fun y ↦ ?_
    simpa [iterTensorPair] using LinearMap.congr_fun h ((iterTensorSplit idx₂).symm y)

private noncomputable def tensorPowerDecomp (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ (n : ℕ), TensorPower k C n →ₗ[k]
      ⨁ idx : Fin n → ℤ, IterTensor k (fun i ↦ Q.piece i) idx
  | 0 =>
    ((DirectSum.lof k (Fin 0 → ℤ) (fun idx ↦ IterTensor k (fun i ↦ Q.piece i) idx)
        (fun x ↦ Fin.elim0 x)).comp
      (iterTensorZeroEquiv (k := k) (M := fun i ↦ Q.piece i)
        (fun x ↦ Fin.elim0 x)).symm.toLinearMap).comp
      (iterTensorZeroEquiv (k := k) (M := fun _ : Unit ↦ C) (fun _ ↦ ())).toLinearMap
  | 1 =>
    (DirectSum.toModule k ℤ (⨁ idx : Fin 1 → ℤ, IterTensor k (fun i ↦ Q.piece i) idx) fun i ↦
      (DirectSum.lof k (Fin 1 → ℤ) (fun idx ↦ IterTensor k (fun i ↦ Q.piece i) idx)
        (fun _ ↦ i)).comp
        (iterTensorOneEquiv (k := k) (M := fun j ↦ Q.piece j) (fun _ ↦ i)).symm.toLinearMap).comp
      (Q.decomp.toLinearMap.comp
        (iterTensorOneEquiv (k := k) (M := fun _ : Unit ↦ C) (fun _ ↦ ())).toLinearMap)
  | n + 2 =>
    (DirectSum.toModule k ((Fin (n + 1) → ℤ) × ℤ)
        (⨁ idx : Fin (n + 2) → ℤ, IterTensor k (fun i ↦ Q.piece i) idx) fun ij ↦
      (DirectSum.lof k (Fin (n + 2) → ℤ) _ (Fin.snoc (α := fun _ ↦ ℤ) ij.1 ij.2)).comp
        (TensorProduct.lift (iterTensorSnoc Q.toZGradedSpace ij.1 ij.2))).comp
      ((TensorProduct.directSum k k
          (fun idx' : Fin (n + 1) → ℤ ↦ IterTensor k (fun i ↦ Q.piece i) idx')
          (fun j : ℤ ↦ Q.piece j)).toLinearMap.comp
        ((TensorProduct.map (tensorPowerDecomp Q (n + 1)) Q.decomp.toLinearMap).comp
          (iterTensorSplit (fun _ : Fin (n + 2) ↦ ())).toLinearMap))

/-- Induced $n$-fold pairing $\bar{\varpi} : C^{\hat{\otimes} n} \to_k C^{\otimes n} \to_k k$
extending $\varpi$ to the $n$-fold completed tensor product (`CompletedTensorN`). -/
noncomputable def completedPairN (Q : QuadraticZGradedCommAlgebra k C) (n : ℕ) :
    CompletedTensorN Q.toZGradedSpace n →ₗ[k] TensorPower k C n →ₗ[k] k where
  toFun X :=
    (DirectSum.toModule k (Fin n → ℤ) k fun jdx ↦
      iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx (X fun r ↦ -jdx r - Q.shift)).comp
      (tensorPowerDecomp Q n)
  map_add' X₁ X₂ := LinearMap.ext fun y ↦ by
    change DirectSum.toModule k (Fin n → ℤ) k
        (fun jdx ↦ iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx
          ((X₁ + X₂) fun r ↦ -jdx r - Q.shift)) (tensorPowerDecomp Q n y) =
      DirectSum.toModule k (Fin n → ℤ) k
        (fun jdx ↦ iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx
          (X₁ fun r ↦ -jdx r - Q.shift)) (tensorPowerDecomp Q n y) +
      DirectSum.toModule k (Fin n → ℤ) k
        (fun jdx ↦ iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx
          (X₂ fun r ↦ -jdx r - Q.shift)) (tensorPowerDecomp Q n y)
    refine DirectSum.induction_on (tensorPowerDecomp Q n y)
      (by simp) (fun jdx u ↦ ?_) fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k (Fin n → ℤ) k _ (DirectSum.lof k (Fin n → ℤ) _ jdx u) =
      DirectSum.toModule k (Fin n → ℤ) k _ (DirectSum.lof k (Fin n → ℤ) _ jdx u) +
      DirectSum.toModule k (Fin n → ℤ) k _ (DirectSum.lof k (Fin n → ℤ) _ jdx u)
    simp
  map_smul' c X := LinearMap.ext fun y ↦ by
    change DirectSum.toModule k (Fin n → ℤ) k
        (fun jdx ↦ iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx
          ((c • X) fun r ↦ -jdx r - Q.shift)) (tensorPowerDecomp Q n y) =
      c * DirectSum.toModule k (Fin n → ℤ) k
        (fun jdx ↦ iterTensorPair Q (fun r ↦ -jdx r - Q.shift) jdx
          (X fun r ↦ -jdx r - Q.shift)) (tensorPowerDecomp Q n y)
    refine DirectSum.induction_on (tensorPowerDecomp Q n y)
      (by simp) (fun jdx u ↦ ?_) fun u v hu hv ↦ by simp only [map_add, hu, hv]; ring
    change DirectSum.toModule k (Fin n → ℤ) k _ (DirectSum.lof k (Fin n → ℤ) _ jdx u) =
      c * DirectSum.toModule k (Fin n → ℤ) k _ (DirectSum.lof k (Fin n → ℤ) _ jdx u)
    simp

private theorem tensorPowerDecomp_elem (Q : QuadraticZGradedCommAlgebra k C) :
    ∀ {n : ℕ} (idx : Fin n → ℤ) (f : ∀ r, Q.piece (idx r)),
      tensorPowerDecomp Q n (tensorPowerElem k C fun r ↦ (f r).1) =
        DirectSum.lof k (Fin n → ℤ) (fun jdx ↦ IterTensor k (fun i ↦ Q.piece i) jdx) idx
          (iterTensorElem Q.toZGradedSpace idx f)
  | 0, idx, f => by
    have hidx : idx = fun x ↦ Fin.elim0 x := funext fun x ↦ Fin.elim0 x
    subst hidx
    simp [tensorPowerDecomp, tensorPowerElem, iterTensorElem]
  | 1, idx, f => by
    have hidx : idx = fun _ ↦ idx 0 := funext fun r ↦ by rw [Fin.eq_zero r]
    dsimp only [tensorPowerDecomp, tensorPowerElem]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [Q.decomp_of_mem (idx 0) (f 0), DirectSum.toModule_lof, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    revert f
    rw [hidx]
    intro f
    rfl
  | n + 2, idx, f => by
    have ih := tensorPowerDecomp_elem Q (Fin.init idx) (fun r ↦ f (Fin.castSucc r))
    have hfin : (Fin.init fun r : Fin (n + 2) ↦ (f r).1) = fun r ↦ (f (Fin.castSucc r)).1 := rfl
    dsimp only [tensorPowerDecomp, tensorPowerElem]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [TensorProduct.map_tmul, hfin, ih, LinearEquiv.coe_toLinearMap,
      Q.decomp_of_mem (idx (Fin.last (n + 1))) (f (Fin.last (n + 1))),
      TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof,
      LinearMap.comp_apply, TensorProduct.lift.tmul]
    exact lof_iterTensorSnoc_eq Q.toZGradedSpace (Fin.snoc_init_self idx) f
      (fun r ↦ f r.castSucc) (fun _ ↦ rfl) (f (Fin.last (n + 1))) rfl

/-- Evaluation of `completedPairN` on pure homogeneous tensors. -/
theorem completedPairN_elem (Q : QuadraticZGradedCommAlgebra k C) {n : ℕ}
    (X : CompletedTensorN Q.toZGradedSpace n) (idx : Fin n → ℤ) (f : ∀ r, Q.piece (idx r)) :
    completedPairN Q n X (tensorPowerElem k C fun r ↦ (f r).1) =
      iterTensorPair Q (fun r ↦ -idx r - Q.shift) idx (X fun r ↦ -idx r - Q.shift)
        (iterTensorElem Q.toZGradedSpace idx f) := by
  change DirectSum.toModule k (Fin n → ℤ) k _
    (tensorPowerDecomp Q n (tensorPowerElem k C fun r ↦ (f r).1)) = _
  rw [tensorPowerDecomp_elem Q idx f, DirectSum.toModule_lof]

/-- Left nondegeneracy of `completedPairN` for every arity $n \in \mathbb{N}$ (in particular for
all $n \ge 2$): if $\bar{\varpi}(X, y) = 0$ for all $y \in C^{\otimes n}$, then $X = 0$. -/
theorem eq_zero_of_completedPairN_eq_zero (Q : QuadraticZGradedCommAlgebra k C) (n : ℕ)
    {X : CompletedTensorN Q.toZGradedSpace n}
    (h : ∀ y : TensorPower k C n, completedPairN Q n X y = 0) : X = 0 := by
  funext idx
  let jdx : Fin n → ℤ := fun r ↦ -idx r - Q.shift
  have hidx : (fun r ↦ -jdx r - Q.shift) = idx := funext fun r ↦ by dsimp [jdx]; omega
  suffices h0 : (X fun r ↦ -jdx r - Q.shift) = 0 by rw [← hidx]; exact h0
  refine iterTensorPair_injective Q n (fun r ↦ -jdx r - Q.shift) jdx
    (fun r ↦ by dsimp [jdx]; omega) ?_
  rw [map_zero]
  refine LinearMap.ext fun w ↦
    iterTensor_vanish_of_forall_elem Q.toZGradedSpace n jdx w _ fun g ↦ ?_
  have hg := h (tensorPowerElem k C fun r ↦ (g r).1)
  rwa [completedPairN_elem Q X jdx g] at hg

end IterTensorPairings

/-! ### Dual completed cocommutative coalgebra (`\label{lem:qdual}` and `\label{ex:lau-quad-co}`) -/

section QuadraticDualCoalgebra
variable {k C : Type*} [Field k] [NonUnitalCommRing C] [Module k C]
  [IsScalarTower k C C] [SMulCommClass k C C]

private def mulSliceDual (Q : QuadraticZGradedCommAlgebra k C) (p q : ℤ) :
    Q.piece (p + q + Q.shift) →ₗ[k]
      Module.Dual k (Q.piece (-p - Q.shift) ⊗[k] Q.piece (-q - Q.shift)) where
  toFun x := TensorProduct.lift
    (LinearMap.mk₂ k (fun y z ↦ Q.form x.1 (y.1 * z.1))
      (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul, map_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add, map_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul]))
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp

/-- Canonical dual completed comultiplication $\bar{\Delta} : C \to_k C\,\hat{\otimes}\,C$ of a
quadratic $\mathbb{Z}$-graded commutative algebra $(C, \varpi)$, satisfying
$\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$. -/
noncomputable def quadraticDualComul (Q : QuadraticZGradedCommAlgebra k C) :
    C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace :=
  LinearMap.pi fun p ↦ LinearMap.pi fun q ↦
    ((TensorProduct.map (piecePairEquiv Q p).symm.toLinearMap
        (piecePairEquiv Q q).symm.toLinearMap).comp
      (TensorProduct.dualDistribEquiv k (Q.piece (-p - Q.shift))
        (Q.piece (-q - Q.shift))).symm.toLinearMap).comp
      ((mulSliceDual Q p q).comp (Q.proj (p + q + Q.shift)))

/-- Evaluation of `completedPair2 Q (quadraticDualComul Q c₁) (c₂ ⊗ₜ c₃)`:
$\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$. -/
theorem completedPair2_quadraticDualComul (Q : QuadraticZGradedCommAlgebra k C)
    (c₁ c₂ c₃ : C) :
    completedPair2 Q (quadraticDualComul Q c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃) := by
  induction c₂ using Q.induction_on with
  | h0 => simp
  | hadd u v hu hv =>
    rw [TensorProduct.add_tmul, add_mul, map_add, map_add, hu, hv]
  | hhom p y₂ =>
    induction c₃ using Q.induction_on with
    | h0 => simp
    | hadd u v hu hv =>
      rw [TensorProduct.tmul_add, mul_add, map_add, map_add, hu, hv]
    | hhom q y₃ =>
      let i : ℤ := -p - Q.shift
      let j : ℤ := -q - Q.shift
      have hpi : -i - Q.shift = p := by dsimp [i]; omega
      have hqj : -j - Q.shift = q := by dsimp [j]; omega
      rw [completedPair2_tmul_of_mem' Q (quadraticDualComul Q c₁) rfl rfl y₂.2 y₃.2]
      have heq : ∀ (w : Module.Dual k (Q.piece (-i - Q.shift) ⊗[k] Q.piece (-j - Q.shift)))
          (u : Q.piece (-i - Q.shift)) (v : Q.piece (-j - Q.shift)),
          dualPair2Form (piecePair Q i) (piecePair Q j)
            (TensorProduct.map (piecePairEquiv Q i).symm.toLinearMap
                (piecePairEquiv Q j).symm.toLinearMap
              ((TensorProduct.dualDistribEquiv k (Q.piece (-i - Q.shift))
                (Q.piece (-j - Q.shift))).symm w))
            (u ⊗ₜ[k] v) = w (u ⊗ₜ[k] v) := by
        intro w u v
        obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k (Q.piece (-i - Q.shift))
          (Q.piece (-j - Q.shift))).surjective w
        rw [LinearEquiv.symm_apply_apply]
        refine TensorProduct.inductionOn t (fun φ₁ φ₂ ↦ ?_)
          fun a b ha hb ↦ by simp only [map_add, LinearMap.add_apply, ha, hb]
        rw [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
          dualPair2Form_tmul, TensorProduct.dualDistribEquiv_tmul_tmul]
        change (piecePairEquiv Q i ((piecePairEquiv Q i).symm φ₁)) u *
          (piecePairEquiv Q j ((piecePairEquiv Q j).symm φ₂)) v = φ₂ v * φ₁ u
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_comm]
      have hqdc : quadraticDualComul Q c₁ i j =
          TensorProduct.map (piecePairEquiv Q i).symm.toLinearMap
              (piecePairEquiv Q j).symm.toLinearMap
            ((TensorProduct.dualDistribEquiv k (Q.piece (-i - Q.shift))
              (Q.piece (-j - Q.shift))).symm
              (mulSliceDual Q i j (Q.proj (i + j + Q.shift) c₁))) := by
        rw [quadraticDualComul, LinearMap.pi_apply, LinearMap.pi_apply]; rfl
      have h1 : dualPair2Form (pieceForm Q i p) (pieceForm Q j q) (quadraticDualComul Q c₁ i j)
            (y₂ ⊗ₜ[k] y₃) =
          Q.form (Q.proj (i + j + Q.shift) c₁).1 (y₂.1 * y₃.1) := by
        let y₂' : Q.piece (-i - Q.shift) := pieceCastAux Q.toZGradedSpace hpi.symm y₂
        let y₃' : Q.piece (-j - Q.shift) := pieceCastAux Q.toZGradedSpace hqj.symm y₃
        have hy₂' : y₂'.1 = y₂.1 := pieceCastAux_coe Q.toZGradedSpace hpi.symm y₂
        have hy₃' : y₃'.1 = y₃.1 := pieceCastAux_coe Q.toZGradedSpace hqj.symm y₃
        have hc : dualPair2Form (pieceForm Q i p) (pieceForm Q j q) (quadraticDualComul Q c₁ i j)
              (y₂ ⊗ₜ[k] y₃) =
            dualPair2Form (piecePair Q i) (piecePair Q j) (quadraticDualComul Q c₁ i j)
              (y₂' ⊗ₜ[k] y₃') := by
          refine TensorProduct.inductionOn (quadraticDualComul Q c₁ i j)
            (fun z₁ z₂ ↦ by
              rw [dualPair2Form_tmul, dualPair2Form_tmul, pieceForm_apply, pieceForm_apply,
                piecePair_apply, piecePair_apply, hy₂', hy₃'])
            fun a b ha hb ↦ by
              rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
        rw [hc, hqdc, heq]
        change Q.form (Q.proj (i + j + Q.shift) c₁).1 (y₂'.1 * y₃'.1) = _
        rw [hy₂', hy₃']
      rw [h1]
      clear h1 hqdc heq
      induction c₁ using Q.induction_on with
      | h0 => rw [map_zero, Submodule.coe_zero, map_zero, LinearMap.zero_apply]
      | hadd u v hu hv =>
        rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply, map_add,
          LinearMap.add_apply, hu, hv]
      | hhom l x₁ =>
        by_cases hl : l = i + j + Q.shift
        · subst hl; rw [Q.proj_coe_same]
        · rw [Q.proj_coe_ne hl, Submodule.coe_zero, map_zero, LinearMap.zero_apply]
          symm
          exact Q.form_graded x₁.2 (Q.mul_mem y₂.2 y₃.2) (by dsimp [i, j]; omega)

/-- Automatic degree-finiteness of any linear map $\bar{\Delta} : C \to_k C\,\hat{\otimes}\,C$
satisfying $\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$. -/
theorem isDegreeFiniteComul_of_completedPair2 (Q : QuadraticZGradedCommAlgebra k C)
    (Δbar : C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace)
    (hpair : ∀ c₁ c₂ c₃ : C, completedPair2 Q (Δbar c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃)) :
    IsDegreeFiniteComul Q.toZGradedSpace Δbar := fun p q ↦
  (Set.finite_singleton (p + q + Q.shift)).subset fun i hi ↦ by
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    apply hi
    refine LinearMap.ext fun x ↦ ?_
    let a : ℤ := -p - Q.shift
    let b : ℤ := -q - Q.shift
    refine dualPair2Form_injective (pieceForm_injective Q (i := p) (p := a) (by omega))
      (pieceForm_injective Q (i := q) (p := b) (by omega)) ?_
    rw [LinearMap.zero_apply, map_zero]
    refine TensorProduct.ext' fun y₁ y₂ ↦ ?_
    rw [comulSlice_apply, ← completedPair2_tmul_of_mem' Q (Δbar x.1) (by omega) (by omega)
      y₁.2 y₂.2, hpair]
    exact Q.form_graded x.2 (Q.mul_mem y₁.2 y₂.2) (by dsimp [a, b]; omega)

/-- Uniqueness of the dual completed coproduct $\bar{\Delta}$ characterized by
$\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$. -/
theorem eq_quadraticDualComul_of_completedPair2 (Q : QuadraticZGradedCommAlgebra k C)
    (Δbar : C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace)
    (hpair : ∀ c₁ c₂ c₃ : C, completedPair2 Q (Δbar c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃)) :
    Δbar = quadraticDualComul Q := LinearMap.ext fun c₁ ↦ sub_eq_zero.mp <|
  eq_zero_of_completedPair2_eq_zero Q fun c₂ c₃ ↦ by
    rw [map_sub, LinearMap.sub_apply, hpair, completedPair2_quadraticDualComul, sub_self]

private theorem completedPair2_completedComulLeft (Q : QuadraticZGradedCommAlgebra k C)
    (Δbar : C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace)
    (hfin : IsDegreeFiniteComul Q.toZGradedSpace Δbar)
    (hpair : ∀ c₁ c₂ c₃ : C, completedPair2 Q (Δbar c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃))
    (c₁ c₂ c₃ c₄ : C) :
    completedPair3 Q (completedCoassocLeft Q.toZGradedSpace Δbar hfin c₁)
        ((c₂ ⊗ₜ[k] c₃) ⊗ₜ[k] c₄) =
      Q.form c₁ ((c₂ * c₃) * c₄) := by
  induction c₂ using Q.induction_on with
  | h0 => simp
  | hadd u v hu hv =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_mul, add_mul, map_add, map_add,
      hu, hv]
  | hhom p x₂ =>
    induction c₃ using Q.induction_on with
    | h0 => simp
    | hadd u v hu hv =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, add_mul, map_add, map_add,
        hu, hv]
    | hhom q x₃ =>
      induction c₄ using Q.induction_on with
      | h0 => simp
      | hadd u v hu hv =>
        rw [TensorProduct.tmul_add, mul_add, map_add, map_add, hu, hv]
      | hhom r x₄ =>
        let a : ℤ := -p - Q.shift
        let b : ℤ := -q - Q.shift
        let d : ℤ := -r - Q.shift
        let s : ℤ := a + b + Q.shift
        have hS : ∀ i, comulSlice Q.toZGradedSpace Δbar i a b ≠ 0 → i ∈ ({s} : Finset ℤ) :=
          fun i hi ↦ Finset.mem_singleton.mpr <| by
            by_contra hne
            apply hi
            refine LinearMap.ext fun x ↦ ?_
            refine dualPair2Form_injective (pieceForm_injective Q (i := a) (p := p) (by omega))
              (pieceForm_injective Q (i := b) (p := q) (by omega)) ?_
            rw [LinearMap.zero_apply, map_zero]
            refine TensorProduct.ext' fun y₁ y₂ ↦ ?_
            rw [comulSlice_apply, ← completedPair2_tmul_of_mem' Q (Δbar x.1) rfl rfl y₁.2 y₂.2,
              hpair]
            exact Q.form_graded x.2 (Q.mul_mem y₁.2 y₂.2) (by dsimp [a, b, s] at *; omega)
        rw [completedPair3_tmul_of_mem' Q _ rfl rfl rfl x₂.2 x₃.2 x₄.2,
          completedCoassocLeft_apply,
          completedComulLeft_apply_eq_sum Q.toZGradedSpace Δbar hfin (Δbar c₁) a b d hS,
          Finset.sum_singleton]
        have hstep : ∀ w : Q.piece s ⊗[k] Q.piece d,
            dualPair2Form (dualPair2Form (pieceForm Q a p) (pieceForm Q b q)) (pieceForm Q d r)
                (((comulSlice Q.toZGradedSpace Δbar s a b).rTensor (Q.piece d)) w)
                ((x₂ ⊗ₜ[k] x₃) ⊗ₜ[k] x₄) =
              dualPair2Form (pieceForm Q s (p + q)) (pieceForm Q d r) w
                (⟨x₂.1 * x₃.1, Q.mul_mem x₂.2 x₃.2⟩ ⊗ₜ[k] x₄) := fun w ↦
          TensorProduct.inductionOn w
            (fun u v ↦ by
              rw [LinearMap.rTensor_tmul, comulSlice_apply, dualPair2Form_tmul, dualPair2Form_tmul,
                ← completedPair2_tmul_of_mem' Q (Δbar u.1) rfl rfl x₂.2 x₃.2, hpair]
              rfl)
            fun u₁ u₂ hu₁ hu₂ ↦ by simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
        rw [hstep, ← completedPair2_tmul_of_mem' Q (Δbar c₁) (by dsimp [s, a, b]; omega) rfl
          (Q.mul_mem x₂.2 x₃.2) x₄.2, hpair]

private theorem completedPair2_completedComulRight (Q : QuadraticZGradedCommAlgebra k C)
    (Δbar : C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace)
    (hfin : IsDegreeFiniteComul Q.toZGradedSpace Δbar)
    (hpair : ∀ c₁ c₂ c₃ : C, completedPair2 Q (Δbar c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃))
    (c₁ c₂ c₃ c₄ : C) :
    completedPair3 Q (completedCoassocRight Q.toZGradedSpace Δbar hfin c₁)
        ((c₂ ⊗ₜ[k] c₃) ⊗ₜ[k] c₄) =
      Q.form c₁ (c₂ * (c₃ * c₄)) := by
  induction c₂ using Q.induction_on with
  | h0 => simp
  | hadd u v hu hv =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_mul, map_add, map_add, hu, hv]
  | hhom p x₂ =>
    induction c₃ using Q.induction_on with
    | h0 => simp
    | hadd u v hu hv =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, add_mul, mul_add, map_add, map_add,
        hu, hv]
    | hhom q x₃ =>
      induction c₄ using Q.induction_on with
      | h0 => simp
      | hadd u v hu hv =>
        rw [TensorProduct.tmul_add, mul_add, mul_add, map_add, map_add, hu, hv]
      | hhom r x₄ =>
        let a : ℤ := -p - Q.shift
        let b : ℤ := -q - Q.shift
        let d : ℤ := -r - Q.shift
        let t : ℤ := b + d + Q.shift
        have hS : ∀ j, comulSlice Q.toZGradedSpace Δbar j b d ≠ 0 → j ∈ ({t} : Finset ℤ) :=
          fun j hj ↦ Finset.mem_singleton.mpr <| by
            by_contra hne
            apply hj
            refine LinearMap.ext fun x ↦ ?_
            refine dualPair2Form_injective (pieceForm_injective Q (i := b) (p := q) (by omega))
              (pieceForm_injective Q (i := d) (p := r) (by omega)) ?_
            rw [LinearMap.zero_apply, map_zero]
            refine TensorProduct.ext' fun y₁ y₂ ↦ ?_
            rw [comulSlice_apply, ← completedPair2_tmul_of_mem' Q (Δbar x.1) rfl rfl y₁.2 y₂.2,
              hpair]
            exact Q.form_graded x.2 (Q.mul_mem y₁.2 y₂.2) (by dsimp [b, d, t] at *; omega)
        rw [completedPair3_tmul_of_mem' Q _ rfl rfl rfl x₂.2 x₃.2 x₄.2,
          completedCoassocRight_apply,
          completedComulRight_apply_eq_sum Q.toZGradedSpace Δbar hfin (Δbar c₁) a b d hS,
          Finset.sum_singleton]
        have hassoc : ∀ (u : Q.piece a) (z : Q.piece b ⊗[k] Q.piece d),
            dualPair2Form (dualPair2Form (pieceForm Q a p) (pieceForm Q b q)) (pieceForm Q d r)
                ((TensorProduct.assoc k (Q.piece a) (Q.piece b) (Q.piece d)).symm (u ⊗ₜ[k] z))
                ((x₂ ⊗ₜ[k] x₃) ⊗ₜ[k] x₄) =
              Q.form u.1 x₂.1 *
                dualPair2Form (pieceForm Q b q) (pieceForm Q d r) z (x₃ ⊗ₜ[k] x₄) :=
          fun u z ↦
          TensorProduct.inductionOn z
            (fun v₁ v₂ ↦ by
              rw [TensorProduct.assoc_symm_tmul, dualPair2Form_tmul, dualPair2Form_tmul,
                dualPair2Form_tmul, pieceForm_apply, pieceForm_apply, pieceForm_apply, mul_assoc])
            fun z₁ z₂ hz₁ hz₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hz₁, hz₂, mul_add]
        have hstep : ∀ w : Q.piece a ⊗[k] Q.piece t,
            dualPair2Form (dualPair2Form (pieceForm Q a p) (pieceForm Q b q)) (pieceForm Q d r)
                ((TensorProduct.assoc k (Q.piece a) (Q.piece b) (Q.piece d)).symm
                  (((comulSlice Q.toZGradedSpace Δbar t b d).lTensor (Q.piece a)) w))
                ((x₂ ⊗ₜ[k] x₃) ⊗ₜ[k] x₄) =
              dualPair2Form (pieceForm Q a p) (pieceForm Q t (q + r)) w
                (x₂ ⊗ₜ[k] ⟨x₃.1 * x₄.1, Q.mul_mem x₃.2 x₄.2⟩) := fun w ↦
          TensorProduct.inductionOn w
            (fun u v ↦ by
              rw [LinearMap.lTensor_tmul, comulSlice_apply, hassoc, dualPair2Form_tmul,
                pieceForm_apply, ← completedPair2_tmul_of_mem' Q (Δbar v.1) rfl rfl x₃.2 x₄.2,
                hpair, pieceForm_apply])
            fun u₁ u₂ hu₁ hu₂ ↦ by simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
        rw [hstep, ← completedPair2_tmul_of_mem' Q (Δbar c₁) rfl (by dsimp [t, b, d]; omega)
          x₂.2 (Q.mul_mem x₃.2 x₄.2), hpair]

/-- If $(C, \varpi)$ is a quadratic $\mathbb{Z}$-graded commutative associative algebra and
$\bar{\Delta} : C \to_k C\,\hat{\otimes}\,C$ satisfies
$\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$ for all
$c_1, c_2, c_3 \in C$, then $(C, \bar{\Delta})$ is a completed cocommutative coassociative
coalgebra. -/
theorem isCompletedCocommCoalgebra_of_completedPair2 (Q : QuadraticZGradedCommAlgebra k C)
    (Δbar : C →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace)
    (hpair : ∀ c₁ c₂ c₃ : C, completedPair2 Q (Δbar c₁) (c₂ ⊗ₜ[k] c₃) = Q.form c₁ (c₂ * c₃)) :
    IsCompletedCocommCoalgebra Q.toZGradedSpace Δbar := by
  have hfin : IsDegreeFiniteComul Q.toZGradedSpace Δbar :=
    isDegreeFiniteComul_of_completedPair2 Q Δbar hpair
  refine ⟨hfin, fun c₁ ↦ ?_, ?_⟩
  · refine sub_eq_zero.mp <| eq_zero_of_completedPair2_eq_zero Q fun c₂ c₃ ↦ ?_
    rw [map_sub, LinearMap.sub_apply, completedPair2_completedSwap, hpair, hpair, mul_comm,
      sub_self]
  · refine LinearMap.ext fun c₁ ↦ sub_eq_zero.mp <|
      eq_zero_of_completedPair3_eq_zero Q fun c₂ c₃ c₄ ↦ ?_
    rw [map_sub, LinearMap.sub_apply, completedPair2_completedComulLeft Q Δbar hfin hpair,
      completedPair2_completedComulRight Q Δbar hfin hpair, mul_assoc, sub_self]

/-- Canonical bundled `CompletedCocommCoalgebra` associated to any `QuadraticZGradedCommAlgebra`. -/
noncomputable def quadraticDualCompletedCoalgebra (Q : QuadraticZGradedCommAlgebra k C) :
    CompletedCocommCoalgebra k C where
  toZGradedSpace := Q.toZGradedSpace
  comul := quadraticDualComul Q
  degree_finite := (isCompletedCocommCoalgebra_of_completedPair2 Q (quadraticDualComul Q)
    (completedPair2_quadraticDualComul Q)).choose
  cocomm := (isCompletedCocommCoalgebra_of_completedPair2 Q (quadraticDualComul Q)
    (completedPair2_quadraticDualComul Q)).choose_spec.1
  coassoc := (isCompletedCocommCoalgebra_of_completedPair2 Q (quadraticDualComul Q)
    (completedPair2_quadraticDualComul Q)).choose_spec.2

end QuadraticDualCoalgebra

/-- The Laurent polynomial completed coproduct `laurentComul k` satisfies
$\bar{\varpi}(\bar{\Delta}(c_1), c_2 \otimes c_3) = \varpi(c_1, c_2 c_3)$ for the quadratic form
`laurentForm k`. -/
theorem completedPair2_laurentComul {k : Type*} [Field k]
    (c₁ c₂ c₃ : LaurentPolynomial k) :
    completedPair2 (laurentQuadraticZGradedCommAlgebra k) (laurentComul k c₁) (c₂ ⊗ₜ[k] c₃) =
      laurentForm k c₁ (c₂ * c₃) := by
  let Q := laurentQuadraticZGradedCommAlgebra k
  let L : LaurentPolynomial k →ₗ[k] CompletedTensor2 Q.toZGradedSpace Q.toZGradedSpace :=
    laurentComul k
  let genQ : ∀ m : ℤ, Q.piece m := fun m ↦ ⟨LaurentPolynomial.T m, mem_laurentPiece_T k m⟩
  change completedPair2 Q (L c₁) (c₂ ⊗ₜ[k] c₃) = laurentForm k c₁ (c₂ * c₃)
  have hT : ∀ i j l : ℤ,
      completedPair2 Q (L (LaurentPolynomial.T i))
          (LaurentPolynomial.T j ⊗ₜ[k] LaurentPolynomial.T l) =
        laurentForm k (LaurentPolynomial.T i)
          (LaurentPolynomial.T j * LaurentPolynomial.T l) := by
    intro i j l
    have hj : LaurentPolynomial.T j ∈ Q.piece j := mem_laurentPiece_T k j
    have hl : LaurentPolynomial.T l ∈ Q.piece l := mem_laurentPiece_T k l
    have hLT : L (LaurentPolynomial.T i) (-j) (-l) =
        if -j + -l = i then genQ (-j) ⊗ₜ[k] genQ (-l) else 0 :=
      laurentComul_T i (-j) (-l)
    rw [completedPair2_tmul_of_mem' Q (L (LaurentPolynomial.T i))
      (i := -j) (j := -l) (by change -j - 0 = -j; omega) (by change -l - 0 = -l; omega) hj hl,
      ← LaurentPolynomial.T_add, laurentForm_T, hLT]
    by_cases h : -j + -l = i
    · have hijl : i + (j + l) = 0 := by omega
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne,
        ite_eq_left_iff.mpr fun hne ↦ absurd hijl hne, dualPair2Form_tmul,
        pieceForm_apply, pieceForm_apply]
      change laurentForm k (LaurentPolynomial.T (-j)) (LaurentPolynomial.T j) *
        laurentForm k (LaurentPolynomial.T (-l)) (LaurentPolynomial.T l) = 1
      rw [laurentForm_T, laurentForm_T]
      simp
    · have hijl : i + (j + l) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hijl, map_zero, LinearMap.zero_apply]
  have h1 : ∀ c₁' : LaurentPolynomial k, ∀ j l : ℤ,
      completedPair2 Q (L c₁')
          (LaurentPolynomial.T j ⊗ₜ[k] LaurentPolynomial.T l) =
        laurentForm k c₁' (LaurentPolynomial.T j * LaurentPolynomial.T l) := fun c₁' j l ↦ by
    refine LaurentPolynomial.induction_on' c₁' (fun f g hf hg ↦ ?_) fun i a ↦ ?_
    · rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hf, hg]
    · rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, LinearMap.smul_apply,
        map_smul, LinearMap.smul_apply, hT]
  have h2 : ∀ c₁' c₂' : LaurentPolynomial k, ∀ l : ℤ,
      completedPair2 Q (L c₁') (c₂' ⊗ₜ[k] LaurentPolynomial.T l) =
        laurentForm k c₁' (c₂' * LaurentPolynomial.T l) := fun c₁' c₂' l ↦ by
    refine LaurentPolynomial.induction_on' c₂' (fun f g hf hg ↦ ?_) fun j b ↦ ?_
    · simp only [TensorProduct.add_tmul, add_mul, map_add, hf, hg]
    · rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        smul_mul_assoc, map_smul, map_smul, h1]
  refine LaurentPolynomial.induction_on' c₃ (fun f g hf hg ↦ ?_) fun l d ↦ ?_
  · simp only [TensorProduct.tmul_add, mul_add, map_add, hf, hg]
  · rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul, mul_smul_comm,
      map_smul, map_smul, h2]

/-- The Laurent completed coproduct `laurentComul k` agrees with the canonical dual coproduct
`quadraticDualComul (laurentQuadraticZGradedCommAlgebra k)`. -/
theorem laurentComul_eq_quadraticDualComul (k : Type*) [Field k] :
    laurentComul k = quadraticDualComul (laurentQuadraticZGradedCommAlgebra k) :=
  eq_quadraticDualComul_of_completedPair2 (laurentQuadraticZGradedCommAlgebra k)
    (laurentComul k) completedPair2_laurentComul

end Papers.arxiv_2412_20028
