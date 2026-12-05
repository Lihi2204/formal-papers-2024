module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19305.TensorPowers
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Derived Scalar Quantity Spaces and Rational Monomials

This module formalizes derived scalar quantity ranges indexed by integer exponent tuples
`Fin N → ℤ`, their positive rays, induced one-dimensional linear orders, canonical factorwise
derived multiplication, inversion, integer powers, finite rational monomials, and unit-based
algebraic parametrizations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.derivedRange`, `Papers.arxiv_2404_19305.derivedPos`,
  `Papers.arxiv_2404_19305.derivedRangeLinearOrder`, and
  `Papers.arxiv_2404_19305.isOneDimOrderedSpace_derivedRange`: derived scalar quantity spaces
  `⨂[ℝ] i : Fin N, intTensorPow (R i) (n i)`, their positive rays, and induced ordered space
  structures.
* `Papers.arxiv_2404_19305.derivedMonomial` and `Papers.arxiv_2404_19305.derivedTprod`:
  canonical derived monomials `∏_i r_i^{n_i}` and pure tensors.
* `Papers.arxiv_2404_19305.derivedZeroEquiv`: canonical unit-independent isomorphism
  `derivedRange R 0 ≃ₗ[ℝ] ℝ`.
* `Papers.arxiv_2404_19305.derivedMulHom`, `Papers.arxiv_2404_19305.derivedMul`,
  `Papers.arxiv_2404_19305.derivedInv`, `Papers.arxiv_2404_19305.derivedZPow`, and
  `Papers.arxiv_2404_19305.derivedFinProd`: canonical unit-independent algebraic operations built
  from factorwise `cancelPow` contractions.
* `Papers.arxiv_2404_19305.derivedParamEquiv` and
  `Papers.arxiv_2404_19305.nonzeroDerivedParamEquiv`: unit-parametrized equivalences with
  `ℝ × (Fin N → ℤ)` and `{x : ℝ // x ≠ 0} × (Fin N → ℤ)` intertwining multiplication and
  inversion.

## Source correspondence

* `SSPDRevision.tex`, Section `sec:SQ` (lines 555–610): equations `defderq`, `deforientderq`,
  `product`, `definvder`, and the unit-based algebraic isomorphism with `ℝ × ℤ^N` (lines 598–610).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module TensorProduct PiTensorProduct FiniteDimensional

private def piUnitEquiv (ι : Type*) : (ι → Unit) ≃ Unit where
  toFun _ := ()
  invFun _ _ := ()
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := rfl

private noncomputable def chooseNonzero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) : {w : W // w ≠ 0} :=
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  ⟨Classical.choose (exists_ne (0 : W)), Classical.choose_spec (exists_ne (0 : W))⟩

/-! ### Derived scalar quantity ranges, multiplication, and inversion -/

/-- Derived scalar quantity range `ℛ^(n) = ⨂[ℝ] i : Fin N, (R i)^(n i)` over `N` fundamental
spaces `R : Fin N → Type u` and integer exponent tuple `n : Fin N → ℤ`. -/
def derivedRange {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    (n : Fin N → ℤ) : Type u :=
  ⨂[ℝ] i : Fin N, intTensorPow (R i) (n i)

/-- Additive commutative group structure on `derivedRange R n`. -/
instance instAddCommGroupDerivedRange {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (n : Fin N → ℤ) : AddCommGroup (derivedRange R n) :=
  inferInstanceAs (AddCommGroup (⨂[ℝ] i : Fin N, intTensorPow (R i) (n i)))

/-- Real vector space structure on `derivedRange R n`. -/
instance instModuleDerivedRange {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (n : Fin N → ℤ) : Module ℝ (derivedRange R n) :=
  inferInstanceAs (Module ℝ (⨂[ℝ] i : Fin N, intTensorPow (R i) (n i)))

/-- Positive ray `ℛ^(n)_{>0}` on `derivedRange R n`. -/
def derivedPos {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    (P : ∀ i, Set (R i)) (n : Fin N → ℤ) : Set (derivedRange R n) :=
  {q | ∃ c : ℝ, 0 < c ∧ ∃ f : ∀ i, intTensorPow (R i) (n i),
    (∀ i, f i ∈ intPowPos (P i) (n i)) ∧ q = c • ⨂ₜ[ℝ] i, f i}

/-- Pure tensor constructor in `derivedRange R n` from factorwise components. -/
noncomputable def derivedTprod {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {n : Fin N → ℤ} (f : ∀ i, intTensorPow (R i) (n i)) :
    derivedRange R n :=
  ⨂ₜ[ℝ] i, f i

/-- Canonical linear equivalence `derivedRange R n₁ ≃ₗ[ℝ] derivedRange R n₂` along an exponent
tuple equality `n₁ = n₂`. -/
noncomputable def derivedCast {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {n₁ n₂ : Fin N → ℤ} (h : n₁ = n₂) :
    derivedRange R n₁ ≃ₗ[ℝ] derivedRange R n₂ := by
  subst h
  exact LinearEquiv.refl ℝ _

@[simp]
theorem derivedCast_rfl {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (n : Fin N → ℤ) (q : derivedRange R n) :
    derivedCast R rfl q = q := by
  unfold derivedCast
  rfl

theorem derivedCast_eq_cast {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {n₁ n₂ : Fin N → ℤ} (h : n₁ = n₂) (q : derivedRange R n₁) :
    derivedCast R h q = cast (congrArg (derivedRange R) h) q := by
  subst h
  exact derivedCast_rfl R _ _

theorem derivedCast_trans {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {n₁ n₂ n₃ : Fin N → ℤ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (q : derivedRange R n₁) :
    derivedCast R h₂ (derivedCast R h₁ q) = derivedCast R (h₁.trans h₂) q := by
  subst h₁
  subst h₂
  simp

/-- Derived monomial `∏_{i=1}^N (r i)^(n i) ∈ derivedRange R n` formed from nonzero fundamental
quantities `r : ∀ i, R i`. -/
noncomputable def derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) (n : Fin N → ℤ) : derivedRange R n :=
  ⨂ₜ[ℝ] i, zpowQuantity (hdim i) (r i) (hr i) (n i)

theorem derivedMonomial_eq_derivedTprod {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) (n : Fin N → ℤ) :
    derivedMonomial hdim r hr n =
      derivedTprod R (fun i ↦ zpowQuantity (hdim i) (r i) (hr i) (n i)) := by
  unfold derivedMonomial derivedTprod
  rfl

@[simp]
theorem derivedCast_derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) {n₁ n₂ : Fin N → ℤ} (h : n₁ = n₂) :
    derivedCast R h (derivedMonomial hdim r hr n₁) = derivedMonomial hdim r hr n₂ := by
  subst h
  exact derivedCast_rfl R _ _

/-- Scaling law for `derivedMonomial` under factorwise nonzero dilations `r i ↦ c i • r i`. -/
theorem derivedMonomial_smul {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) {c : Fin N → ℝ} (hc : ∀ i, c i ≠ 0) (n : Fin N → ℤ) :
    derivedMonomial hdim (fun i ↦ c i • r i) (fun i ↦ smul_ne_zero (hc i) (hr i)) n =
      (∏ i : Fin N, c i ^ n i) • derivedMonomial hdim r hr n := by
  change (⨂ₜ[ℝ] i, zpowQuantity (hdim i) (c i • r i) _ (n i)) = _
  have hfun :
      (fun i ↦ zpowQuantity (hdim i) (c i • r i) (smul_ne_zero (hc i) (hr i)) (n i)) =
        fun i ↦ (c i ^ n i) • zpowQuantity (hdim i) (r i) (hr i) (n i) := by
    ext i
    exact zpowQuantity_smul (hdim i) (hr i) (hc i) (n i)
  rw [hfun, MultilinearMap.map_smul_univ]
  rfl

/-- Singleton basis on `derivedRange R n` induced by nonzero fundamental units `u i`. -/
noncomputable def basisDerivedRange {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (u : ∀ i, R i)
    (hu : ∀ i, u i ≠ 0) (n : Fin N → ℤ) : Basis Unit ℝ (derivedRange R n) :=
  (Basis.piTensorProduct (fun i ↦ basisIntTensorPow (hdim i) (hu i) (n i))).reindex
    (piUnitEquiv (Fin N))

@[simp]
theorem basisDerivedRange_apply {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (u : ∀ i, R i)
    (hu : ∀ i, u i ≠ 0) (n : Fin N → ℤ) :
    basisDerivedRange hdim u hu n () = derivedMonomial hdim u hu n := by
  change ((Basis.piTensorProduct (fun i ↦ basisIntTensorPow (hdim i) (hu i) (n i))).reindex
    (piUnitEquiv (Fin N))) () = ⨂ₜ[ℝ] i, zpowQuantity (hdim i) (u i) (hu i) (n i)
  rw [Basis.reindex_apply, Basis.piTensorProduct_apply]
  congr 1
  ext i
  exact basisIntTensorPow_apply (hdim i) (hu i) (n i)

@[simp]
theorem basisDerivedRange_repr_derivedMonomial {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) (n : Fin N → ℤ) :
    (basisDerivedRange hdim u hu n).repr (derivedMonomial hdim u hu n) () = 1 := by
  rw [← basisDerivedRange_apply hdim u hu n, Basis.repr_self, Finsupp.single_eq_same]

private noncomputable def defaultUnits {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) : ∀ i, R i :=
  fun i ↦ (chooseNonzero (hdim i)).1

private theorem defaultUnits_ne_zero {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) :
    ∀ i, defaultUnits hdim i ≠ 0 :=
  fun i ↦ (chooseNonzero (hdim i)).2

theorem finrank_derivedRange {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (n : Fin N → ℤ) :
    Module.finrank ℝ (derivedRange R n) = 1 := by
  simpa using finrank_eq_card_basis
    (basisDerivedRange hdim (defaultUnits hdim) (defaultUnits_ne_zero hdim) n)

theorem derivedMonomial_ne_zero {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (u : ∀ i, R i)
    (hu : ∀ i, u i ≠ 0) (n : Fin N → ℤ) :
    derivedMonomial hdim u hu n ≠ 0 := by
  rw [← basisDerivedRange_apply hdim u hu n]
  exact (basisDerivedRange hdim u hu n).ne_zero ()

theorem derivedMonomial_mem_derivedPos {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    {u : ∀ i, R i} (hu : ∀ i, u i ∈ P i) (n : Fin N → ℤ) :
    derivedMonomial (fun i ↦ (hP i).finrank_eq_one) u
      (fun i ↦ (hP i).ne_zero_of_mem (hu i)) n ∈ derivedPos P n :=
  ⟨1, one_pos, fun i ↦ zpowQuantity (hP i).finrank_eq_one (u i)
    ((hP i).ne_zero_of_mem (hu i)) (n i),
    fun i ↦ zpowQuantity_mem_intPowPos (hP i) (hu i) (n i), (one_smul _ _).symm⟩

/-- Every derived scalar quantity space `derivedRange R n` carries a one-dimensional positive ray
`derivedPos P n`. -/
theorem isOneDimPosRay_derivedPos {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    (n : Fin N → ℤ) : IsOneDimPosRay (derivedPos P n) := by
  choose u hu using fun i ↦ (hP i).nonempty
  have hdim := fun i ↦ (hP i).finrank_eq_one
  have hu0 := fun i ↦ (hP i).ne_zero_of_mem (hu i)
  let e := derivedMonomial hdim u hu0 n
  have heP : e ∈ derivedPos P n := derivedMonomial_mem_derivedPos hP hu n
  have he0 : e ≠ 0 := derivedMonomial_ne_zero hdim u hu0 n
  refine ⟨finrank_derivedRange hdim n, e, heP, he0, fun q ↦ ?_⟩
  constructor
  · rintro ⟨c, hc, f, hf, rfl⟩
    have hcoord : ∀ i : Fin N,
        ∃ a : ℝ, 0 < a ∧ f i = a • zpowQuantity (hdim i) (u i) (hu0 i) (n i) := fun i ↦
      ((isOneDimPosRay_intPowPos (hP i) (n i)).mem_iff_exists_pos_smul
        (zpowQuantity_mem_intPowPos (hP i) (hu i) (n i)) (f i)).mp (hf i)
    choose a ha hfa using hcoord
    refine ⟨c * ∏ i : Fin N, a i, mul_pos hc (Finset.prod_pos fun i _ ↦ ha i), ?_⟩
    have hfeq : f = fun i ↦ a i • zpowQuantity (hdim i) (u i) (hu0 i) (n i) := funext hfa
    rw [hfeq, MultilinearMap.map_smul_univ, smul_smul]
    rfl
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, fun i ↦ zpowQuantity (hdim i) (u i) (hu0 i) (n i),
      fun i ↦ zpowQuantity_mem_intPowPos (hP i) (hu i) (n i), rfl⟩

/-- Linear order on `derivedRange R n` induced by `derivedPos P n` (kept as an explicit
`@[instance_reducible]` definition rather than a global instance on `derivedRange R n`). -/
@[instance_reducible]
noncomputable def derivedRangeLinearOrder {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (n : Fin N → ℤ) :
    LinearOrder (derivedRange R n) :=
  posRayLinearOrder (isOneDimPosRay_derivedPos hP n)

/-- Derived orientation axiom: `0 < q` in `derivedRangeLinearOrder hP n` iff
`q ∈ derivedPos P n`. -/
theorem derivedRangeLinearOrder_pos_iff {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (n : Fin N → ℤ) {q : derivedRange R n} :
    (let _ : LinearOrder (derivedRange R n) := derivedRangeLinearOrder hP n; 0 < q) ↔
      q ∈ derivedPos P n :=
  posRayLinearOrder_pos_iff (isOneDimPosRay_derivedPos hP n)

/-- The positive ray of `derivedRangeLinearOrder hP n` is `derivedPos P n`. -/
theorem posRay_derivedRangeLinearOrder {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (n : Fin N → ℤ) :
    (let _ : LinearOrder (derivedRange R n) := derivedRangeLinearOrder hP n
    posRay (derivedRange R n)) = derivedPos P n :=
  posRay_posRayLinearOrder (isOneDimPosRay_derivedPos hP n)

/-- `derivedRange R n` equipped with `derivedRangeLinearOrder hP n` is a one-dimensional real
ordered vector space. -/
theorem isOneDimOrderedSpace_derivedRange {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)}
    (hP : ∀ i, IsOneDimPosRay (P i)) (n : Fin N → ℤ) :
    let _ : LinearOrder (derivedRange R n) := derivedRangeLinearOrder hP n
    IsOneDimOrderedSpace (derivedRange R n) :=
  isOneDimOrderedSpace_posRay (isOneDimPosRay_derivedPos hP n)

/-- Canonical unit-independent linear isomorphism `derivedRange R 0 ≃ₗ[ℝ] ℝ` identifying
dimensionless derived quantities with real numbers. -/
noncomputable def derivedZeroEquiv {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] : derivedRange R 0 ≃ₗ[ℝ] ℝ :=
  (PiTensorProduct.congr (fun i ↦ intPowZeroEquiv (R i))) ≪≫ₗ
    (PiTensorProduct.constantBaseRingEquiv (Fin N) ℝ).toLinearEquiv

@[simp]
theorem derivedZeroEquiv_derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (u : ∀ i, R i)
    (hu : ∀ i, u i ≠ 0) :
    derivedZeroEquiv R (derivedMonomial hdim u hu 0) = 1 := by
  unfold derivedZeroEquiv derivedMonomial
  change PiTensorProduct.constantBaseRingEquiv (Fin N) ℝ
    (PiTensorProduct.congr (fun i ↦ intPowZeroEquiv (R i))
      (⨂ₜ[ℝ] i, zpowQuantity (hdim i) (u i) (hu i) 0)) = 1
  rw [PiTensorProduct.congr_tprod, PiTensorProduct.constantBaseRingEquiv_tprod]
  simp

theorem derivedZeroEquiv_pos_iff {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    {q : derivedRange R 0} :
    0 < derivedZeroEquiv R q ↔ q ∈ derivedPos P 0 := by
  choose u hu using fun i ↦ (hP i).nonempty
  have hdim := fun i ↦ (hP i).finrank_eq_one
  have hu0 := fun i ↦ (hP i).ne_zero_of_mem (hu i)
  have hray := isOneDimPosRay_derivedPos hP 0
  have heP := derivedMonomial_mem_derivedPos hP hu 0
  rw [hray.mem_iff_exists_pos_smul heP]
  constructor
  · intro hpos
    refine ⟨derivedZeroEquiv R q, hpos, ?_⟩
    apply (derivedZeroEquiv R).injective
    simp
  · rintro ⟨c, hc, rfl⟩
    simpa using hc

private def derivedRangeEquiv {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (n : Fin N → ℤ) :
    derivedRange R n ≃ₗ[ℝ] ⨂[ℝ] i : Fin N, intTensorPow (R i) (n i) where
  toFun q := q
  invFun q := q
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem derivedRangeEquiv_derivedTprod {N : ℕ} (R : Fin N → Type u)
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {n : Fin N → ℤ}
    (f : ∀ i, intTensorPow (R i) (n i)) :
    derivedRangeEquiv R n (derivedTprod R f) = ⨂ₜ[ℝ] i, f i :=
  rfl

private theorem derivedRangeEquiv_symm_tprod {N : ℕ} (R : Fin N → Type u)
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] {n : Fin N → ℤ}
    (f : ∀ i, intTensorPow (R i) (n i)) :
    (derivedRangeEquiv R n).symm (⨂ₜ[ℝ] i, f i) = derivedTprod R f :=
  rfl

private noncomputable def derivedMulRightMultilinear {N : ℕ} (R : Fin N → Type u)
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (n m : Fin N → ℤ)
    (x : ∀ i, intTensorPow (R i) (n i)) :
    (∀ i, intTensorPow (R i) (m i)) →ₘₗ[ℝ]
      (⨂[ℝ] i : Fin N, intTensorPow (R i) ((n + m) i)) where
  toFun y := ⨂ₜ[ℝ] i, cancelPowHom (R i) (n i) (m i) (x i ⊗ₜ[ℝ] y i)
  map_update_add' y i a b := by
    have hfn (z : intTensorPow (R i) (m i)) :
        (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] Function.update y i z j)) =
          Function.update (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] y j)) i
            (cancelPowHom (R i) (n i) (m i) (x i ⊗ₜ[ℝ] z)) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfn (a + b), hfn a, hfn b, tmul_add, map_add]
    exact (PiTensorProduct.tprod ℝ).map_update_add _ i _ _
  map_update_smul' y i c a := by
    have hfn (z : intTensorPow (R i) (m i)) :
        (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] Function.update y i z j)) =
          Function.update (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] y j)) i
            (cancelPowHom (R i) (n i) (m i) (x i ⊗ₜ[ℝ] z)) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfn (c • a), hfn a, tmul_smul, map_smul]
    exact (PiTensorProduct.tprod ℝ).map_update_smul _ i c _

private noncomputable def derivedMulLeftMultilinear {N : ℕ} (R : Fin N → Type u)
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (n m : Fin N → ℤ) :
    (∀ i, intTensorPow (R i) (n i)) →ₘₗ[ℝ]
      ((⨂[ℝ] i : Fin N, intTensorPow (R i) (m i)) →ₗ[ℝ]
        ⨂[ℝ] i : Fin N, intTensorPow (R i) ((n + m) i)) where
  toFun x := PiTensorProduct.lift (derivedMulRightMultilinear R n m x)
  map_update_add' x i a b := by
    apply PiTensorProduct.ext
    ext y
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.add_apply, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod,
      PiTensorProduct.lift.tprod]
    dsimp [derivedMulRightMultilinear]
    have hfn (z : intTensorPow (R i) (n i)) :
        (fun j ↦ cancelPowHom (R j) (n j) (m j) (Function.update x i z j ⊗ₜ[ℝ] y j)) =
          Function.update (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] y j)) i
            (cancelPowHom (R i) (n i) (m i) (z ⊗ₜ[ℝ] y i)) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfn (a + b), hfn a, hfn b, add_tmul, map_add]
    exact (PiTensorProduct.tprod ℝ).map_update_add _ i _ _
  map_update_smul' x i c a := by
    apply PiTensorProduct.ext
    ext y
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.smul_apply, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    dsimp [derivedMulRightMultilinear]
    have hfn (z : intTensorPow (R i) (n i)) :
        (fun j ↦ cancelPowHom (R j) (n j) (m j) (Function.update x i z j ⊗ₜ[ℝ] y j)) =
          Function.update (fun j ↦ cancelPowHom (R j) (n j) (m j) (x j ⊗ₜ[ℝ] y j)) i
            (cancelPowHom (R i) (n i) (m i) (z ⊗ₜ[ℝ] y i)) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hfn (c • a), hfn a, smul_tmul, tmul_smul, map_smul]
    exact (PiTensorProduct.tprod ℝ).map_update_smul _ i c _

private noncomputable def derivedMulHomAux {N : ℕ} (R : Fin N → Type u)
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (n m : Fin N → ℤ) :
    (⨂[ℝ] i : Fin N, intTensorPow (R i) (n i)) →ₗ[ℝ]
      (⨂[ℝ] i : Fin N, intTensorPow (R i) (m i)) →ₗ[ℝ]
        ⨂[ℝ] i : Fin N, intTensorPow (R i) ((n + m) i) :=
  PiTensorProduct.lift (derivedMulLeftMultilinear R n m)

/-- Canonical bilinear multiplication map `derivedRange R n →ₗ[ℝ] derivedRange R m →ₗ[ℝ]
derivedRange R (n + m)` built directly via `PiTensorProduct.lift` from factorwise
`cancelPowHom` contractions, without any choice of units. -/
noncomputable def derivedMulHom {N : ℕ} (R : Fin N → Type u) [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (n m : Fin N → ℤ) :
    derivedRange R n →ₗ[ℝ] derivedRange R m →ₗ[ℝ] derivedRange R (n + m) :=
  LinearMap.mk₂ ℝ
    (fun q₁ q₂ ↦ (derivedRangeEquiv R (n + m)).symm
      (derivedMulHomAux R n m (derivedRangeEquiv R n q₁) (derivedRangeEquiv R m q₂)))
    (fun a b c ↦ by simp)
    (fun r a b ↦ by simp)
    (fun a b c ↦ by simp)
    (fun r a b ↦ by simp)

/-- Canonical product of derived scalar quantities `q₁ : derivedRange R n` and
`q₂ : derivedRange R m`, landing in `derivedRange R (n + m)` via factorwise cancellation,
independent of any choice of units. -/
noncomputable def derivedMul {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (_hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (q₁ : derivedRange R n) (q₂ : derivedRange R m) : derivedRange R (n + m) :=
  derivedMulHom R n m q₁ q₂

/-- Factorwise evaluation of `derivedMul` on pure tensors matching `⊗_i C(x_i ⊗ y_i)`. -/
theorem derivedMul_eq_factorwise {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (x : ∀ i, intTensorPow (R i) (n i)) (y : ∀ i, intTensorPow (R i) (m i)) :
    derivedMul hdim (derivedTprod R x) (derivedTprod R y) =
      derivedTprod R (fun i ↦ cancelPow (hdim i) (n i) (m i) (x i ⊗ₜ[ℝ] y i)) := by
  unfold derivedMul derivedMulHom
  rw [LinearMap.mk₂_apply, derivedRangeEquiv_derivedTprod, derivedRangeEquiv_derivedTprod]
  unfold derivedMulHomAux
  rw [PiTensorProduct.lift.tprod]
  change (derivedRangeEquiv R (n + m)).symm
    (PiTensorProduct.lift (derivedMulRightMultilinear R n m x) (⨂ₜ[ℝ] i, y i)) = _
  rw [PiTensorProduct.lift.tprod]
  dsimp [derivedMulRightMultilinear]
  have hfn : (fun i ↦ cancelPowHom (R i) (n i) (m i) (x i ⊗ₜ[ℝ] y i)) =
      fun i ↦ cancelPow (hdim i) (n i) (m i) (x i ⊗ₜ[ℝ] y i) :=
    funext fun i ↦ by rw [← LinearEquiv.coe_toLinearMap, cancelPow_toLinearMap]
  rw [hfn]
  exact derivedRangeEquiv_symm_tprod R _

/-- Unit-independence of `derivedMul`: multiplying derived monomials adds their exponent tuples
for any choice of nonzero generators. -/
@[simp]
theorem derivedMul_derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) (n m : Fin N → ℤ) :
    derivedMul hdim (derivedMonomial hdim r hr n) (derivedMonomial hdim r hr m) =
      derivedMonomial hdim r hr (n + m) := by
  rw [derivedMonomial_eq_derivedTprod, derivedMonomial_eq_derivedTprod,
    derivedMul_eq_factorwise hdim]
  simp only [cancelPow_zpowQuantity]
  exact (derivedMonomial_eq_derivedTprod hdim r hr (n + m)).symm

@[simp]
theorem derivedMul_smul_left {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (c : ℝ) (q₁ : derivedRange R n) (q₂ : derivedRange R m) :
    derivedMul hdim (c • q₁) q₂ = c • derivedMul hdim q₁ q₂ := by
  unfold derivedMul
  simp

@[simp]
theorem derivedMul_smul_right {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (q₁ : derivedRange R n) (c : ℝ) (q₂ : derivedRange R m) :
    derivedMul hdim q₁ (c • q₂) = c • derivedMul hdim q₁ q₂ := by
  unfold derivedMul
  simp

theorem derivedMul_add_left {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (q₁ q₂ : derivedRange R n) (q₃ : derivedRange R m) :
    derivedMul hdim (q₁ + q₂) q₃ = derivedMul hdim q₁ q₃ + derivedMul hdim q₂ q₃ := by
  unfold derivedMul
  simp

theorem derivedMul_add_right {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    (q₁ : derivedRange R n) (q₂ q₃ : derivedRange R m) :
    derivedMul hdim q₁ (q₂ + q₃) = derivedMul hdim q₁ q₂ + derivedMul hdim q₁ q₃ := by
  unfold derivedMul
  simp

theorem derivedMul_ne_zero {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n m : Fin N → ℤ}
    {q₁ : derivedRange R n} (hq₁ : q₁ ≠ 0) {q₂ : derivedRange R m} (hq₂ : q₂ ≠ 0) :
    derivedMul hdim q₁ q₂ ≠ 0 := by
  let u := defaultUnits hdim
  let hu := defaultUnits_ne_zero hdim
  let bn := basisDerivedRange hdim u hu n
  let bm := basisDerivedRange hdim u hu m
  set c₁ := bn.repr q₁ ()
  set c₂ := bm.repr q₂ ()
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hq₁ <| by
    have := bn.sum_repr q₁
    simpa [c₁, h0] using this.symm
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hq₂ <| by
    have := bm.sum_repr q₂
    simpa [c₂, h0] using this.symm
  have hq₁_eq : q₁ = c₁ • derivedMonomial hdim u hu n := by
    simpa [bn, c₁] using (bn.sum_repr q₁).symm
  have hq₂_eq : q₂ = c₂ • derivedMonomial hdim u hu m := by
    simpa [bm, c₂] using (bm.sum_repr q₂).symm
  rw [hq₁_eq, hq₂_eq, derivedMul_smul_left, derivedMul_smul_right, smul_smul,
    derivedMul_derivedMonomial]
  exact smul_ne_zero (mul_ne_zero hc₁ hc₂) (derivedMonomial_ne_zero hdim u hu (n + m))

theorem derivedMul_mem_derivedPos {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    {n m : Fin N → ℤ} {q₁ : derivedRange R n} {q₂ : derivedRange R m}
    (hq₁ : q₁ ∈ derivedPos P n) (hq₂ : q₂ ∈ derivedPos P m) :
    derivedMul (fun i ↦ (hP i).finrank_eq_one) q₁ q₂ ∈ derivedPos P (n + m) := by
  choose u hu using fun i ↦ (hP i).nonempty
  have hdim := fun i ↦ (hP i).finrank_eq_one
  have hu0 := fun i ↦ (hP i).ne_zero_of_mem (hu i)
  obtain ⟨c₁, hc₁, rfl⟩ := ((isOneDimPosRay_derivedPos hP n).mem_iff_exists_pos_smul
    (derivedMonomial_mem_derivedPos hP hu n) q₁).mp hq₁
  obtain ⟨c₂, hc₂, rfl⟩ := ((isOneDimPosRay_derivedPos hP m).mem_iff_exists_pos_smul
    (derivedMonomial_mem_derivedPos hP hu m) q₂).mp hq₂
  rw [derivedMul_smul_left, derivedMul_smul_right, smul_smul, derivedMul_derivedMonomial]
  exact (isOneDimPosRay_derivedPos hP (n + m)).smul_mem (mul_pos hc₁ hc₂)
    (derivedMonomial_mem_derivedPos hP hu (n + m))

private noncomputable def derivedMulRightMap {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (_hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    {n : Fin N → ℤ} (q : derivedRange R n) : derivedRange R (-n) →ₗ[ℝ] ℝ :=
  (derivedZeroEquiv R).toLinearMap ∘ₗ
    (derivedCast R (add_neg_cancel n)).toLinearMap ∘ₗ
    (derivedMulHom R n (-n) q)

private theorem derivedMulRightMap_bijective {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    {n : Fin N → ℤ} {q : derivedRange R n} (hq : q ≠ 0) :
    Function.Bijective (derivedMulRightMap hdim q) := by
  let u := defaultUnits hdim
  let hu := defaultUnits_ne_zero hdim
  let bn := basisDerivedRange hdim u hu n
  let bneg := basisDerivedRange hdim u hu (-n)
  have : FiniteDimensional ℝ (derivedRange R (-n)) := Module.Finite.of_basis bneg
  set cq := bn.repr q ()
  have hcq : cq ≠ 0 := fun h0 ↦ hq <| by
    have := bn.sum_repr q
    simpa [cq, h0] using this.symm
  have hq_eq : q = cq • derivedMonomial hdim u hu n := by
    simpa [bn, cq] using (bn.sum_repr q).symm
  have hval : derivedMulRightMap hdim q (derivedMonomial hdim u hu (-n)) = cq := by
    unfold derivedMulRightMap
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change derivedZeroEquiv R
      (derivedCast R (add_neg_cancel n) (derivedMul hdim q (derivedMonomial hdim u hu (-n)))) = cq
    rw [hq_eq, derivedMul_smul_left, derivedMul_derivedMonomial, LinearEquiv.map_smul,
      derivedCast_derivedMonomial, LinearEquiv.map_smul, derivedZeroEquiv_derivedMonomial,
      smul_eq_mul, mul_one]
  have hsurj : Function.Surjective (derivedMulRightMap hdim q) := by
    intro r
    refine ⟨(r * cq⁻¹) • derivedMonomial hdim u hu (-n), ?_⟩
    rw [map_smul, hval, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hcq, mul_one]
  have hfin : Module.finrank ℝ (derivedRange R (-n)) = Module.finrank ℝ ℝ := by
    rw [finrank_derivedRange hdim (-n), Module.finrank_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- Canonical inverse `q⁻¹ ∈ derivedRange R (-n)` of a nonzero derived scalar quantity
`q ∈ derivedRange R n`, uniquely determined by `q * q⁻¹ = 1` in `derivedRange R 0 ≃ ℝ`. -/
noncomputable def derivedInv {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (q : derivedRange R n) (hq : q ≠ 0) : derivedRange R (-n) :=
  (LinearEquiv.ofBijective (derivedMulRightMap hdim q)
    (derivedMulRightMap_bijective hdim hq)).symm 1

/-- Multiplying a nonzero derived quantity by its inverse yields `1` in `derivedRange R 0 ≃ ℝ`. -/
theorem derivedMul_derivedInv_cancel {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (q : derivedRange R n) (hq : q ≠ 0) :
    derivedZeroEquiv R (cast (congrArg (derivedRange R) (add_neg_cancel n))
      (derivedMul hdim q (derivedInv hdim q hq))) = 1 := by
  rw [← derivedCast_eq_cast]
  change derivedMulRightMap hdim q (derivedInv hdim q hq) = 1
  unfold derivedInv
  exact (LinearEquiv.ofBijective (derivedMulRightMap hdim q)
    (derivedMulRightMap_bijective hdim hq)).apply_symm_apply 1

/-- Uniqueness of the inverse `q' : derivedRange R (-n)` satisfying `q * q' = 1`. -/
theorem derivedInv_unique {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    {q : derivedRange R n} (hq : q ≠ 0) {q' : derivedRange R (-n)}
    (hprod : derivedZeroEquiv R (cast (congrArg (derivedRange R) (add_neg_cancel n))
      (derivedMul hdim q q')) = 1) :
    q' = derivedInv hdim q hq := by
  apply (LinearEquiv.ofBijective (derivedMulRightMap hdim q)
    (derivedMulRightMap_bijective hdim hq)).injective
  have h1 : derivedMulRightMap hdim q q' = 1 := by
    unfold derivedMulRightMap
    simpa [derivedMul, derivedCast_eq_cast] using hprod
  have h2 : derivedMulRightMap hdim q (derivedInv hdim q hq) = 1 := by
    unfold derivedMulRightMap
    simpa [derivedMul, derivedCast_eq_cast] using derivedMul_derivedInv_cancel hdim q hq
  exact h1.trans h2.symm

@[simp]
theorem derivedInv_derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) (n : Fin N → ℤ)
    (hne : derivedMonomial hdim r hr n ≠ 0) :
    derivedInv hdim (derivedMonomial hdim r hr n) hne = derivedMonomial hdim r hr (-n) := by
  symm
  apply derivedInv_unique hdim hne
  rw [derivedMul_derivedMonomial, ← derivedCast_eq_cast R (add_neg_cancel n),
    derivedCast_derivedMonomial, derivedZeroEquiv_derivedMonomial]

theorem derivedInv_smul {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    {c : ℝ} (hc : c ≠ 0) {q : derivedRange R n} (hq : q ≠ 0) :
    derivedInv hdim (c • q) (smul_ne_zero hc hq) = c⁻¹ • derivedInv hdim q hq := by
  symm
  apply derivedInv_unique hdim (smul_ne_zero hc hq)
  rw [derivedMul_smul_left, derivedMul_smul_right, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact derivedMul_derivedInv_cancel hdim q hq

theorem derivedInv_ne_zero {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (q : derivedRange R n) (hq : q ≠ 0) :
    derivedInv hdim q hq ≠ 0 := by
  intro h0
  have hcancel := derivedMul_derivedInv_cancel hdim q hq
  rw [h0] at hcancel
  have hmul0 : derivedMul hdim q (0 : derivedRange R (-n)) = 0 := by
    unfold derivedMul
    simp
  rw [hmul0, ← derivedCast_eq_cast R (add_neg_cancel n), map_zero, map_zero] at hcancel
  exact zero_ne_one hcancel

private noncomputable def derivedNPow {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (q : derivedRange R n) : (k : ℕ) → derivedRange R ((k : ℤ) • n)
  | 0 =>
    derivedCast R (zero_smul ℤ n).symm ((derivedZeroEquiv R).symm 1)
  | k + 1 =>
    derivedCast R (by rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
      (derivedMul hdim (derivedNPow hdim q k) q)

private theorem derivedNPow_derivedMonomial {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (r : ∀ i, R i) (hr : ∀ i, r i ≠ 0) (n : Fin N → ℤ) :
    ∀ k : ℕ, derivedNPow hdim (derivedMonomial hdim r hr n) k =
      derivedMonomial hdim r hr ((k : ℤ) • n)
  | 0 => by
    unfold derivedNPow
    have h1 : (derivedZeroEquiv R).symm (1 : ℝ) = derivedMonomial hdim r hr 0 := by
      apply (derivedZeroEquiv R).injective
      simp
    rw [h1, derivedCast_derivedMonomial]
    simp
  | k + 1 => by
    unfold derivedNPow
    rw [derivedNPow_derivedMonomial hdim r hr n k, derivedMul_derivedMonomial,
      derivedCast_derivedMonomial]

private theorem derivedNPow_smul {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (c : ℝ) (q : derivedRange R n) :
    ∀ k : ℕ, derivedNPow hdim (c • q) k = (c ^ k) • derivedNPow hdim q k
  | 0 => by
    unfold derivedNPow
    simp
  | k + 1 => by
    unfold derivedNPow
    rw [derivedNPow_smul hdim c q k, derivedMul_smul_left, derivedMul_smul_right, smul_smul,
      LinearEquiv.map_smul, pow_succ]

private theorem derivedNPow_ne_zero {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    {q : derivedRange R n} (hq : q ≠ 0) :
    ∀ k : ℕ, derivedNPow hdim q k ≠ 0
  | 0 => by
    unfold derivedNPow
    intro h0
    simp only [EmbeddingLike.map_eq_zero_iff] at h0
    exact one_ne_zero h0
  | k + 1 => by
    unfold derivedNPow
    intro h0
    simp only [EmbeddingLike.map_eq_zero_iff] at h0
    exact derivedMul_ne_zero hdim (derivedNPow_ne_zero hdim hq k) hq h0

/-- Integer power `q^p ∈ derivedRange R (p • n)` of a nonzero derived scalar quantity,
built canonically from `derivedMul`, `derivedInv`, and `(derivedZeroEquiv R).symm 1`. -/
noncomputable def derivedZPow {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    (q : derivedRange R n) (hq : q ≠ 0) : (p : ℤ) → derivedRange R (p • n)
  | Int.ofNat k => derivedNPow hdim q k
  | Int.negSucc k =>
    derivedCast R (by rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one])
      (derivedInv hdim (derivedNPow hdim q (k + 1)) (derivedNPow_ne_zero hdim hq (k + 1)))

@[simp]
theorem derivedZPow_derivedMonomial {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (r : ∀ i, R i)
    (hr : ∀ i, r i ≠ 0) (n : Fin N → ℤ) (hne : derivedMonomial hdim r hr n ≠ 0) (p : ℤ) :
    derivedZPow hdim (derivedMonomial hdim r hr n) hne p = derivedMonomial hdim r hr (p • n) := by
  cases p with
  | ofNat k =>
    unfold derivedZPow
    dsimp only
    exact derivedNPow_derivedMonomial hdim r hr n k
  | negSucc k =>
    unfold derivedZPow
    dsimp only
    have hnp : derivedNPow hdim (derivedMonomial hdim r hr n) (k + 1) =
        derivedMonomial hdim r hr (((k + 1 : ℕ) : ℤ) • n) :=
      derivedNPow_derivedMonomial hdim r hr n (k + 1)
    have hinv : derivedInv hdim (derivedNPow hdim (derivedMonomial hdim r hr n) (k + 1))
        (derivedNPow_ne_zero hdim hne (k + 1)) =
        derivedMonomial hdim r hr (-(((k + 1 : ℕ) : ℤ) • n)) := by
      have hne' : derivedMonomial hdim r hr (((k + 1 : ℕ) : ℤ) • n) ≠ 0 :=
        derivedMonomial_ne_zero hdim r hr _
      calc
        derivedInv hdim (derivedNPow hdim (derivedMonomial hdim r hr n) (k + 1))
            (derivedNPow_ne_zero hdim hne (k + 1)) =
            derivedInv hdim (derivedMonomial hdim r hr (((k + 1 : ℕ) : ℤ) • n)) hne' := by
          congr!
        _ = derivedMonomial hdim r hr (-(((k + 1 : ℕ) : ℤ) • n)) :=
          derivedInv_derivedMonomial hdim r hr _ hne'
    rw [hinv, derivedCast_derivedMonomial]

theorem derivedZPow_smul {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1) {n : Fin N → ℤ}
    {c : ℝ} (hc : c ≠ 0) {q : derivedRange R n} (hq : q ≠ 0) (p : ℤ) :
    derivedZPow hdim (c • q) (smul_ne_zero hc hq) p =
      (c ^ p) • derivedZPow hdim q hq p := by
  cases p with
  | ofNat k =>
    unfold derivedZPow
    dsimp only
    rw [derivedNPow_smul hdim c q k]
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc k =>
    unfold derivedZPow
    dsimp only
    have hnp : derivedNPow hdim (c • q) (k + 1) = (c ^ (k + 1)) • derivedNPow hdim q (k + 1) :=
      derivedNPow_smul hdim c q (k + 1)
    have hc_pow : c ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hc
    have hq_pow : derivedNPow hdim q (k + 1) ≠ 0 := derivedNPow_ne_zero hdim hq (k + 1)
    have hinv : derivedInv hdim (derivedNPow hdim (c • q) (k + 1))
        (derivedNPow_ne_zero hdim (smul_ne_zero hc hq) (k + 1)) =
        (c ^ (k + 1))⁻¹ • derivedInv hdim (derivedNPow hdim q (k + 1)) hq_pow := by
      calc
        derivedInv hdim (derivedNPow hdim (c • q) (k + 1))
            (derivedNPow_ne_zero hdim (smul_ne_zero hc hq) (k + 1)) =
            derivedInv hdim ((c ^ (k + 1)) • derivedNPow hdim q (k + 1))
              (smul_ne_zero hc_pow hq_pow) := by
          congr!
        _ = (c ^ (k + 1))⁻¹ • derivedInv hdim (derivedNPow hdim q (k + 1)) hq_pow :=
          derivedInv_smul hdim hc_pow hq_pow
    rw [hinv, LinearEquiv.map_smul, zpow_negSucc]

private noncomputable def derivedFinProdAux {N : ℕ} :
    ∀ {L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
      (_hdim : ∀ i, Module.finrank ℝ (R i) = 1) {m : Fin L → Fin N → ℤ}
      (Q : ∀ ℓ, derivedRange R (m ℓ)) (_hQ : ∀ ℓ, Q ℓ ≠ 0) (p : Fin L → ℤ),
      derivedRange R (∑ ℓ : Fin L, p ℓ • m ℓ)
  | 0, R, _, _, _hdim, _m, _Q, _hQ, _p =>
    derivedCast R (Fin.sum_univ_zero _).symm ((derivedZeroEquiv R).symm 1)
  | _ + 1, R, _, _, hdim, _m, Q, hQ, p =>
    derivedCast R (Fin.sum_univ_succ _).symm
      (derivedMul hdim (derivedZPow hdim (Q 0) (hQ 0) (p 0))
        (derivedFinProdAux hdim (fun ℓ ↦ Q ℓ.succ) (fun ℓ ↦ hQ ℓ.succ) (fun ℓ ↦ p ℓ.succ)))

/-- Finite rational monomial `∏_{ℓ=1}^L (Q ℓ)^(p ℓ)` of `L` nonzero derived quantities, landing in
`derivedRange R (∑ ℓ, p ℓ • m ℓ)`, built from `derivedMul`, `derivedZPow`, and
`(derivedZeroEquiv R).symm 1`. -/
noncomputable def derivedFinProd {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    {m : Fin L → Fin N → ℤ} (Q : ∀ ℓ, derivedRange R (m ℓ)) (hQ : ∀ ℓ, Q ℓ ≠ 0)
    (p : Fin L → ℤ) : derivedRange R (∑ ℓ : Fin L, p ℓ • m ℓ) :=
  derivedFinProdAux hdim Q hQ p

private theorem derivedFinProdAux_derivedMonomial {N : ℕ} :
    ∀ {L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
      (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (v : ∀ i, R i) (hv : ∀ i, v i ≠ 0)
      (m : Fin L → Fin N → ℤ) (p : Fin L → ℤ),
      derivedFinProdAux hdim (fun ℓ ↦ derivedMonomial hdim v hv (m ℓ))
          (fun ℓ ↦ derivedMonomial_ne_zero hdim v hv (m ℓ)) p =
        derivedMonomial hdim v hv (∑ ℓ : Fin L, p ℓ • m ℓ)
  | 0, R, _, _, hdim, v, hv, _m, _p => by
    unfold derivedFinProdAux
    have h1 : (derivedZeroEquiv R).symm (1 : ℝ) = derivedMonomial hdim v hv 0 := by
      apply (derivedZeroEquiv R).injective
      simp
    rw [h1, derivedCast_derivedMonomial]
  | L + 1, R, _, _, hdim, v, hv, m, p => by
    unfold derivedFinProdAux
    rw [derivedZPow_derivedMonomial, derivedFinProdAux_derivedMonomial hdim v hv (fun ℓ ↦ m ℓ.succ)
      (fun ℓ ↦ p ℓ.succ), derivedMul_derivedMonomial, derivedCast_derivedMonomial]

theorem derivedFinProd_smul {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    {m : Fin L → Fin N → ℤ} (Q : ∀ ℓ, derivedRange R (m ℓ)) (hQ : ∀ ℓ, Q ℓ ≠ 0)
    {c : Fin L → ℝ} (hc : ∀ ℓ, c ℓ ≠ 0) (p : Fin L → ℤ) :
    derivedFinProd hdim (fun ℓ ↦ c ℓ • Q ℓ) (fun ℓ ↦ smul_ne_zero (hc ℓ) (hQ ℓ)) p =
      (∏ ℓ : Fin L, c ℓ ^ p ℓ) • derivedFinProd hdim Q hQ p := by
  unfold derivedFinProd
  induction L with
  | zero =>
    unfold derivedFinProdAux
    simp
  | succ k ih =>
    unfold derivedFinProdAux
    rw [derivedZPow_smul hdim (hc 0) (hQ 0) (p 0),
      ih (fun ℓ ↦ Q ℓ.succ) (fun ℓ ↦ hQ ℓ.succ) (fun ℓ ↦ hc ℓ.succ) (fun ℓ ↦ p ℓ.succ),
      derivedMul_smul_left, derivedMul_smul_right, smul_smul, LinearEquiv.map_smul,
      Fin.prod_univ_succ]

/-- Unit-independence of `derivedFinProd` with respect to any nonzero units `v i`. -/
theorem derivedFinProd_eq_with_units {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    {m : Fin L → Fin N → ℤ} (Q : ∀ ℓ, derivedRange R (m ℓ)) (hQ : ∀ ℓ, Q ℓ ≠ 0)
    (p : Fin L → ℤ) (v : ∀ i, R i) (hv : ∀ i, v i ≠ 0) :
    derivedFinProd hdim Q hQ p =
      (∏ ℓ : Fin L, (basisDerivedRange hdim v hv (m ℓ)).repr (Q ℓ) () ^ p ℓ) •
        derivedMonomial hdim v hv (∑ ℓ : Fin L, p ℓ • m ℓ) := by
  let c : Fin L → ℝ := fun ℓ ↦ (basisDerivedRange hdim v hv (m ℓ)).repr (Q ℓ) ()
  have hc0 : ∀ ℓ, c ℓ ≠ 0 := fun ℓ h0 ↦ hQ ℓ <| by
    have := (basisDerivedRange hdim v hv (m ℓ)).sum_repr (Q ℓ)
    simpa [c, h0] using this.symm
  have hQ_eq : Q = fun ℓ ↦ c ℓ • derivedMonomial hdim v hv (m ℓ) := by
    ext ℓ
    simpa [c] using ((basisDerivedRange hdim v hv (m ℓ)).sum_repr (Q ℓ)).symm
  have hne_mon : ∀ ℓ, derivedMonomial hdim v hv (m ℓ) ≠ 0 :=
    fun ℓ ↦ derivedMonomial_ne_zero hdim v hv (m ℓ)
  calc
    derivedFinProd hdim Q hQ p =
        derivedFinProd hdim (fun ℓ ↦ c ℓ • derivedMonomial hdim v hv (m ℓ))
          (fun ℓ ↦ smul_ne_zero (hc0 ℓ) (hne_mon ℓ)) p := by
      congr!
    _ = (∏ ℓ : Fin L, c ℓ ^ p ℓ) •
          derivedFinProd hdim (fun ℓ ↦ derivedMonomial hdim v hv (m ℓ)) hne_mon p :=
      derivedFinProd_smul hdim (fun ℓ ↦ derivedMonomial hdim v hv (m ℓ)) hne_mon hc0 p
    _ = (∏ ℓ : Fin L, c ℓ ^ p ℓ) • derivedMonomial hdim v hv (∑ ℓ : Fin L, p ℓ • m ℓ) := by
      rw [derivedFinProd, derivedFinProdAux_derivedMonomial]

theorem derivedFinProd_mem_derivedPos {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} (hP : ∀ i, IsOneDimPosRay (P i))
    {m : Fin L → Fin N → ℤ} {Q : ∀ ℓ, derivedRange R (m ℓ)}
    (hQ : ∀ ℓ, Q ℓ ∈ derivedPos P (m ℓ)) (p : Fin L → ℤ) :
    derivedFinProd (fun i ↦ (hP i).finrank_eq_one) Q
      (fun ℓ ↦ (isOneDimPosRay_derivedPos hP (m ℓ)).ne_zero_of_mem (hQ ℓ)) p ∈
        derivedPos P (∑ ℓ : Fin L, p ℓ • m ℓ) := by
  choose u hu using fun i ↦ (hP i).nonempty
  have hdim := fun i ↦ (hP i).finrank_eq_one
  have hu0 := fun i ↦ (hP i).ne_zero_of_mem (hu i)
  rw [derivedFinProd_eq_with_units hdim Q _ p u hu0]
  refine (isOneDimPosRay_derivedPos hP _).smul_mem (Finset.prod_pos fun ℓ _ ↦ ?_)
    (derivedMonomial_mem_derivedPos hP hu _)
  obtain ⟨a, ha, hQa⟩ := ((isOneDimPosRay_derivedPos hP (m ℓ)).mem_iff_exists_pos_smul
    (derivedMonomial_mem_derivedPos hP hu (m ℓ)) (Q ℓ)).mp (hQ ℓ)
  have hrepr : (basisDerivedRange hdim u hu0 (m ℓ)).repr (Q ℓ) () = a := by
    rw [hQa, LinearEquiv.map_smul, Finsupp.smul_apply, basisDerivedRange_repr_derivedMonomial,
      smul_eq_mul, mul_one]
  rw [hrepr]
  exact zpow_pos ha (p ℓ)

/-! ### Unit-parametrized algebraic equivalences with `ℝ × ℤ^N` -/

/-- Upon choosing nonzero units `u i`, all derived quantities `(n, q)` biject onto
`ℝ × (Fin N → ℤ)`. -/
noncomputable def derivedParamEquiv {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) :
    (Σ n : Fin N → ℤ, derivedRange R n) ≃ (ℝ × (Fin N → ℤ)) where
  toFun := fun ⟨n, q⟩ ↦ ((basisDerivedRange hdim u hu n).repr q (), n)
  invFun := fun ⟨x, n⟩ ↦ ⟨n, x • basisDerivedRange hdim u hu n ()⟩
  left_inv := fun ⟨n, q⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    simpa using (basisDerivedRange hdim u hu n).sum_repr q
  right_inv := fun ⟨x, n⟩ ↦ by
    ext <;> simp

/-- `derivedParamEquiv` maps `derivedMul` to `(x₁ * x₂, n + m)` in `ℝ × (Fin N → ℤ)`. -/
@[simp]
theorem derivedParamEquiv_mul {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) {n m : Fin N → ℤ}
    (q₁ : derivedRange R n) (q₂ : derivedRange R m) :
    derivedParamEquiv hdim u hu ⟨n + m, derivedMul hdim q₁ q₂⟩ =
      (((derivedParamEquiv hdim u hu ⟨n, q₁⟩).1 *
        (derivedParamEquiv hdim u hu ⟨m, q₂⟩).1), n + m) := by
  unfold derivedParamEquiv
  let bn := basisDerivedRange hdim u hu n
  let bm := basisDerivedRange hdim u hu m
  have hq₁ : q₁ = bn.repr q₁ () • derivedMonomial hdim u hu n := by
    simpa [bn] using (bn.sum_repr q₁).symm
  have hq₂ : q₂ = bm.repr q₂ () • derivedMonomial hdim u hu m := by
    simpa [bm] using (bm.sum_repr q₂).symm
  have hmul : derivedMul hdim q₁ q₂ =
      (bn.repr q₁ () * bm.repr q₂ ()) • derivedMonomial hdim u hu (n + m) := by
    conv_lhs => rw [hq₁, hq₂]
    rw [derivedMul_smul_left, derivedMul_smul_right, smul_smul, derivedMul_derivedMonomial]
  simp [hmul, bn, bm]

/-- Upon choosing nonzero units `u i`, nonzero derived quantities `(n, q)` biject onto
`{x : ℝ // x ≠ 0} × (Fin N → ℤ)` compatibly with multiplication and inversion. -/
noncomputable def nonzeroDerivedParamEquiv {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) :
    (Σ n : Fin N → ℤ, {q : derivedRange R n // q ≠ 0}) ≃
      ({x : ℝ // x ≠ 0} × (Fin N → ℤ)) where
  toFun := fun ⟨n, q, hq⟩ ↦
    ⟨⟨(basisDerivedRange hdim u hu n).repr q (), fun h0 ↦ hq <| by
      have := (basisDerivedRange hdim u hu n).sum_repr q
      simpa [h0] using this.symm⟩, n⟩
  invFun := fun ⟨⟨x, hx⟩, n⟩ ↦
    ⟨n, ⟨x • basisDerivedRange hdim u hu n (),
      smul_ne_zero hx ((basisDerivedRange hdim u hu n).ne_zero ())⟩⟩
  left_inv := fun ⟨n, q, _⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    simpa using (basisDerivedRange hdim u hu n).sum_repr q
  right_inv := fun ⟨⟨x, _⟩, n⟩ ↦ by
    ext <;> simp

/-- `nonzeroDerivedParamEquiv` maps `derivedMul` to `(x₁ * x₂, n + m)` in
`{x : ℝ // x ≠ 0} × (Fin N → ℤ)`. -/
@[simp]
theorem nonzeroDerivedParamEquiv_mul {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) {n m : Fin N → ℤ}
    {q₁ : derivedRange R n} (hq₁ : q₁ ≠ 0) {q₂ : derivedRange R m} (hq₂ : q₂ ≠ 0) :
    nonzeroDerivedParamEquiv hdim u hu
        ⟨n + m, ⟨derivedMul hdim q₁ q₂, derivedMul_ne_zero hdim hq₁ hq₂⟩⟩ =
      (⟨(nonzeroDerivedParamEquiv hdim u hu ⟨n, ⟨q₁, hq₁⟩⟩).1.1 *
          (nonzeroDerivedParamEquiv hdim u hu ⟨m, ⟨q₂, hq₂⟩⟩).1.1,
        mul_ne_zero (nonzeroDerivedParamEquiv hdim u hu ⟨n, ⟨q₁, hq₁⟩⟩).1.2
          (nonzeroDerivedParamEquiv hdim u hu ⟨m, ⟨q₂, hq₂⟩⟩).1.2⟩, n + m) := by
  unfold nonzeroDerivedParamEquiv
  let bn := basisDerivedRange hdim u hu n
  let bm := basisDerivedRange hdim u hu m
  have hq₁_eq : q₁ = bn.repr q₁ () • derivedMonomial hdim u hu n := by
    simpa [bn] using (bn.sum_repr q₁).symm
  have hq₂_eq : q₂ = bm.repr q₂ () • derivedMonomial hdim u hu m := by
    simpa [bm] using (bm.sum_repr q₂).symm
  have hmul : derivedMul hdim q₁ q₂ =
      (bn.repr q₁ () * bm.repr q₂ ()) • derivedMonomial hdim u hu (n + m) := by
    conv_lhs => rw [hq₁_eq, hq₂_eq]
    rw [derivedMul_smul_left, derivedMul_smul_right, smul_smul, derivedMul_derivedMonomial]
  ext
  · simp [hmul, bn, bm]
  · rfl

/-- `nonzeroDerivedParamEquiv` maps `derivedInv` to `(x⁻¹, -n)` in
`{x : ℝ // x ≠ 0} × (Fin N → ℤ)`. -/
@[simp]
theorem nonzeroDerivedParamEquiv_inv {N : ℕ} {R : Fin N → Type u}
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)] (hdim : ∀ i, Module.finrank ℝ (R i) = 1)
    (u : ∀ i, R i) (hu : ∀ i, u i ≠ 0) {n : Fin N → ℤ}
    (q : derivedRange R n) (hq : q ≠ 0) :
    nonzeroDerivedParamEquiv hdim u hu ⟨-n, ⟨derivedInv hdim q hq, derivedInv_ne_zero hdim q hq⟩⟩ =
      (⟨((nonzeroDerivedParamEquiv hdim u hu ⟨n, ⟨q, hq⟩⟩).1.1)⁻¹,
        inv_ne_zero (nonzeroDerivedParamEquiv hdim u hu ⟨n, ⟨q, hq⟩⟩).1.2⟩, -n) := by
  unfold nonzeroDerivedParamEquiv
  let bn := basisDerivedRange hdim u hu n
  have hq_eq : q = bn.repr q () • derivedMonomial hdim u hu n := by
    simpa [bn] using (bn.sum_repr q).symm
  have hc0 : bn.repr q () ≠ 0 := fun h0 ↦ hq (by rw [hq_eq, h0, zero_smul])
  have hinv : derivedInv hdim q hq = (bn.repr q ())⁻¹ • derivedMonomial hdim u hu (-n) := by
    have hq_ne : bn.repr q () • derivedMonomial hdim u hu n ≠ 0 := hq_eq ▸ hq
    calc
      derivedInv hdim q hq =
          derivedInv hdim (bn.repr q () • derivedMonomial hdim u hu n) hq_ne := by
        congr!
      _ = (bn.repr q ())⁻¹ • derivedMonomial hdim u hu (-n) := by
        rw [derivedInv_smul hdim hc0 (derivedMonomial_ne_zero hdim u hu n),
          derivedInv_derivedMonomial]
  ext
  · simp [hinv, bn]
  · rfl

/-! ### Non-vacuous witness -/

/-- Non-vacuous witness on `N = 2` copies of `Fin 1 → ℝ` exhibiting `derivedRangeLinearOrder`,
`isOneDimOrderedSpace_derivedRange`, `derivedMul`, `derivedInv`, `derivedFinProd`, and
`nonzeroDerivedParamEquiv_mul`. -/
theorem derivedQuantities_witness :
    let R : Fin 2 → Type := fun _ ↦ (Fin 1 → ℝ)
    let P : ∀ i, Set (R i) := fun _ ↦ finOnePosRay
    let hP : ∀ i, IsOneDimPosRay (P i) := fun _ ↦ isOneDimPosRay_finOnePosRay
    let n : Fin 2 → ℤ := ![1, -1]
    let m : Fin 2 → ℤ := ![-1, 1]
    let u : ∀ i, R i := fun _ _ ↦ 1
    have hu : ∀ i, u i ≠ 0 := fun _ h ↦
      one_ne_zero (show (1 : ℝ) = 0 from congrFun h 0)
    have hdim : ∀ i, Module.finrank ℝ (R i) = 1 := fun i ↦ (hP i).finrank_eq_one
    let q₁ : derivedRange R n := (2 : ℝ) • derivedMonomial hdim u hu n
    let q₂ : derivedRange R m := (3 : ℝ) • derivedMonomial hdim u hu m
    have hq₁ : q₁ ≠ 0 := smul_ne_zero (by norm_num) (derivedMonomial_ne_zero hdim u hu n)
    have hq₂ : q₂ ≠ 0 := smul_ne_zero (by norm_num) (derivedMonomial_ne_zero hdim u hu m)
    let ms : Fin 2 → Fin 2 → ℤ := ![n, m]
    let Q : ∀ ℓ : Fin 2, derivedRange R (ms ℓ) := fun | 0 => q₁ | 1 => q₂
    have hQ : ∀ ℓ : Fin 2, Q ℓ ≠ 0 := fun | 0 => hq₁ | 1 => hq₂
    let p : Fin 2 → ℤ := ![1, 1]
    (let _ : LinearOrder (derivedRange R n) := derivedRangeLinearOrder hP n
    IsOneDimOrderedSpace (derivedRange R n) ∧ posRay (derivedRange R n) = derivedPos P n) ∧
      derivedZeroEquiv R
          (cast (congrArg (derivedRange R) (show n + m = 0 by ext i; fin_cases i <;> rfl))
            (derivedMul hdim q₁ q₂)) = 6 ∧
      derivedZeroEquiv R
          (cast (congrArg (derivedRange R) (add_neg_cancel n))
            (derivedMul hdim q₁ (derivedInv hdim q₁ hq₁))) = 1 ∧
      derivedZeroEquiv R
          (cast (congrArg (derivedRange R)
              (show (∑ ℓ : Fin 2, p ℓ • ms ℓ) = 0 by ext i; fin_cases i <;> rfl))
            (derivedFinProd hdim Q hQ p)) = 6 ∧
      (nonzeroDerivedParamEquiv hdim u hu
          ⟨n + m, ⟨derivedMul hdim q₁ q₂, derivedMul_ne_zero hdim hq₁ hq₂⟩⟩).1.1 = 6 := by
  intro R P hP n m u hu hdim q₁ q₂ hq₁ hq₂ ms Q hQ p
  refine ⟨⟨isOneDimOrderedSpace_derivedRange hP n, posRay_derivedRangeLinearOrder hP n⟩,
    ?_, derivedMul_derivedInv_cancel hdim q₁ hq₁, ?_, ?_⟩
  · have hmul : derivedMul hdim q₁ q₂ = (6 : ℝ) • derivedMonomial hdim u hu (n + m) := by
      dsimp [q₁, q₂]
      rw [derivedMul_smul_left, derivedMul_smul_right, smul_smul, derivedMul_derivedMonomial]
      norm_num
    rw [hmul, ← derivedCast_eq_cast R (show n + m = 0 by ext i; fin_cases i <;> rfl),
      LinearEquiv.map_smul, derivedCast_derivedMonomial, LinearEquiv.map_smul,
      derivedZeroEquiv_derivedMonomial, smul_eq_mul, mul_one]
  · rw [derivedFinProd_eq_with_units hdim Q hQ p u hu,
      ← derivedCast_eq_cast R
        (show (∑ ℓ : Fin 2, p ℓ • ms ℓ) = 0 by ext i; fin_cases i <;> rfl),
      LinearEquiv.map_smul, derivedCast_derivedMonomial, LinearEquiv.map_smul,
      derivedZeroEquiv_derivedMonomial, smul_eq_mul, mul_one, Fin.prod_univ_two]
    have h0 : (basisDerivedRange hdim u hu (ms 0)).repr (Q 0) () = 2 := by
      change (basisDerivedRange hdim u hu n).repr q₁ () = 2
      dsimp only [q₁]
      rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply,
        basisDerivedRange_repr_derivedMonomial, smul_eq_mul, mul_one]
    have h1 : (basisDerivedRange hdim u hu (ms 1)).repr (Q 1) () = 3 := by
      change (basisDerivedRange hdim u hu m).repr q₂ () = 3
      dsimp only [q₂]
      rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply,
        basisDerivedRange_repr_derivedMonomial, smul_eq_mul, mul_one]
    rw [h0, h1]
    norm_num [p]
  · rw [nonzeroDerivedParamEquiv_mul hdim u hu hq₁ hq₂]
    dsimp only
    have h1 : (nonzeroDerivedParamEquiv hdim u hu ⟨n, ⟨q₁, hq₁⟩⟩).1.1 = 2 := by
      simp [nonzeroDerivedParamEquiv, q₁]
    have h2 : (nonzeroDerivedParamEquiv hdim u hu ⟨m, ⟨q₂, hq₂⟩⟩).1.1 = 3 := by
      simp [nonzeroDerivedParamEquiv, q₂]
    rw [h1, h2]
    norm_num

end Papers.arxiv_2404_19305
