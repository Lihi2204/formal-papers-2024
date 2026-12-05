module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Data.ZMod.FinEquiv
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Reindex
public import PaperLib.InformationTheory.Coding.GroupAlgebraCode
public import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Section 2 (Part 1a): Group Algebras, Polynomial Quotients, and Hamming Distance

This module formalizes the group-algebra and polynomial-quotient setup of Section 2
(`\label{preliminares}`, lines 103–109) of José Joaquín Bernal, Diana H. Bueno-Carreño, and
Juan Jacobo Simón, *"Constructions of Abelian Codes multiplying dimension of cyclic codes"*
(`arXiv:2402.04295v1`):

* The univariate group algebra `CyclicGroupAlg R r := AddMonoidAlgebra R (ZMod r)` and bivariate
  group algebra `AbelianGroupAlg R r₁ r₂ := AddMonoidAlgebra R (ZMod r₁ × ZMod r₂)`.
* Ideals as cyclic codes (`CyclicIdealCode`) and bivariate abelian codes (`AbelianCode`), linked
  to canonical `TauCeti.LinearCode` carriers (`toLinearCode1D`, `toFinLinearCode1D`,
  `toLinearCode2D`), `TauCeti.IsCyclicCode`, and `Set.hammingMinDist` (`minDist1D`, `minDist2D`).
* Canonical `R`-algebra isomorphisms `univariateQuotAlgEquiv` and `bivariateQuotAlgEquiv` with
  `R[X] ⧸ Ideal.span {X ^ r - 1}` and
  `MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 ^ r₁ - 1, X 1 ^ r₂ - 1}`, bridged to
  `InformationTheory.groupAlgebraEquivFun`, `InformationTheory.bivariateQuotAlgEquiv`, and
  `TauCeti.cyclicQuotLinearEquiv`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### Group algebras, coefficient maps, and Hamming metrics -/

section GroupAlgebraCarriers

/-- The univariate cyclic group algebra $\mathbb{F}_q(r) = \mathbb{F}_q C_r$, modeled as
`AddMonoidAlgebra R (ZMod r)`. -/
abbrev CyclicGroupAlg (R : Type*) (r : ℕ) [CommSemiring R] : Type _ :=
  AddMonoidAlgebra R (ZMod r)

/-- The bivariate abelian group algebra $\mathbb{F}_q(r_1, r_2) = \mathbb{F}_q (C_{r_1} \times
C_{r_2})$, modeled as `AddMonoidAlgebra R (ZMod r₁ × ZMod r₂)`. -/
abbrev AbelianGroupAlg (R : Type*) (r₁ r₂ : ℕ) [CommSemiring R] : Type _ :=
  AddMonoidAlgebra R (ZMod r₁ × ZMod r₂)

/-- A cyclic code in $\mathbb{F}_q(r)$ is an ideal of `CyclicGroupAlg R r`. -/
abbrev CyclicIdealCode (R : Type*) (r : ℕ) [CommSemiring R] : Type _ :=
  Ideal (CyclicGroupAlg R r)

/-- A bivariate abelian code in $\mathbb{F}_q(r_1, r_2)$ is an ideal of
`AbelianGroupAlg R r₁ r₂`. -/
abbrev AbelianCode (R : Type*) (r₁ r₂ : ℕ) [CommSemiring R] : Type _ :=
  Ideal (AbelianGroupAlg R r₁ r₂)

variable {R : Type*} [CommSemiring R] {r r₁ r₂ : ℕ}

/-- The vector of coefficients $M(f) = (a_i)_{i \in \mathbb{Z}_r}$ of $f \in R(r)$. -/
def coeffVec1D (f : CyclicGroupAlg R r) : ZMod r → R :=
  fun i ↦ f.coeff i

/-- Defining equation for `coeffVec1D`. -/
theorem coeffVec1D_def (f : CyclicGroupAlg R r) :
    coeffVec1D f = fun i ↦ f.coeff i := (rfl)

@[simp, grind =]
theorem coeffVec1D_apply (f : CyclicGroupAlg R r) (i : ZMod r) :
    coeffVec1D f i = f.coeff i := (rfl)

@[simp]
theorem coeffVec1D_zero : coeffVec1D (0 : CyclicGroupAlg R r) = 0 := by
  ext i; simp

@[simp]
theorem coeffVec1D_add (f g : CyclicGroupAlg R r) :
    coeffVec1D (f + g) = coeffVec1D f + coeffVec1D g := by
  ext i; simp

@[simp]
theorem coeffVec1D_smul (c : R) (f : CyclicGroupAlg R r) :
    coeffVec1D (c • f) = c • coeffVec1D f := by
  ext i; simp

/-- The matrix of coefficients $M(f) = (a_{ij})_{(i, j) \in I}$ of $f \in R(r_1, r_2)$. -/
def coeffMatrix2D (f : AbelianGroupAlg R r₁ r₂) : ZMod r₁ × ZMod r₂ → R :=
  fun p ↦ f.coeff p

/-- Defining equation for `coeffMatrix2D`. -/
theorem coeffMatrix2D_def (f : AbelianGroupAlg R r₁ r₂) :
    coeffMatrix2D f = fun p ↦ f.coeff p := (rfl)

@[simp, grind =]
theorem coeffMatrix2D_apply (f : AbelianGroupAlg R r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    coeffMatrix2D f p = f.coeff p := (rfl)

@[simp]
theorem coeffMatrix2D_zero : coeffMatrix2D (0 : AbelianGroupAlg R r₁ r₂) = 0 := by
  ext p; simp

@[simp]
theorem coeffMatrix2D_add (f g : AbelianGroupAlg R r₁ r₂) :
    coeffMatrix2D (f + g) = coeffMatrix2D f + coeffMatrix2D g := by
  ext p; simp

@[simp]
theorem coeffMatrix2D_smul (c : R) (f : AbelianGroupAlg R r₁ r₂) :
    coeffMatrix2D (c • f) = c • coeffMatrix2D f := by
  ext p; simp

/-- Construct an element of `CyclicGroupAlg R r` from its coefficient vector `ZMod r → R`. -/
noncomputable def ofCoeffVec1D [NeZero r] (v : ZMod r → R) : CyclicGroupAlg R r :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v)

/-- Defining equation for `ofCoeffVec1D`. -/
theorem ofCoeffVec1D_def [NeZero r] (v : ZMod r → R) :
    ofCoeffVec1D v = AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v) := (rfl)

@[simp, grind =]
theorem coeff_ofCoeffVec1D [NeZero r] (v : ZMod r → R) (i : ZMod r) :
    (ofCoeffVec1D v).coeff i = v i :=
  congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply v) i

@[simp]
theorem coeffVec1D_ofCoeffVec1D [NeZero r] (v : ZMod r → R) :
    coeffVec1D (ofCoeffVec1D v) = v := by
  ext i; exact coeff_ofCoeffVec1D v i

@[simp]
theorem ofCoeffVec1D_coeffVec1D [NeZero r] (f : CyclicGroupAlg R r) :
    ofCoeffVec1D (coeffVec1D f) = f := by
  ext i; simp

/-- The canonical `R`-linear equivalence between `CyclicGroupAlg R r` and `ZMod r → R`. -/
noncomputable def coeffVec1DLinearEquiv [NeZero r] :
    CyclicGroupAlg R r ≃ₗ[R] (ZMod r → R) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R (ZMod r))

/-- Defining equation for `coeffVec1DLinearEquiv`. -/
theorem coeffVec1DLinearEquiv_def [NeZero r] :
    (coeffVec1DLinearEquiv (R := R) (r := r) : CyclicGroupAlg R r → (ZMod r → R)) = coeffVec1D :=
  (rfl)

@[simp]
theorem coeffVec1DLinearEquiv_apply [NeZero r] (f : CyclicGroupAlg R r) :
    coeffVec1DLinearEquiv f = coeffVec1D f := by
  ext i; rfl

@[simp]
theorem coeffVec1DLinearEquiv_symm_apply [NeZero r] (v : ZMod r → R) :
    coeffVec1DLinearEquiv.symm v = ofCoeffVec1D v := by
  ext i; simp [coeffVec1DLinearEquiv]

/-- Construct an element of `AbelianGroupAlg R r₁ r₂` from its coefficient matrix
`ZMod r₁ × ZMod r₂ → R`. -/
noncomputable def ofCoeffMatrix2D [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : AbelianGroupAlg R r₁ r₂ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm M)

/-- Defining equation for `ofCoeffMatrix2D`. -/
theorem ofCoeffMatrix2D_def [NeZero r₁] [NeZero r₂] (M : ZMod r₁ × ZMod r₂ → R) :
    ofCoeffMatrix2D M = AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm M) := (rfl)

@[simp, grind =]
theorem coeff_ofCoeffMatrix2D [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) (p : ZMod r₁ × ZMod r₂) :
    (ofCoeffMatrix2D M).coeff p = M p :=
  congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply M) p

@[simp]
theorem coeffMatrix2D_ofCoeffMatrix2D [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    coeffMatrix2D (ofCoeffMatrix2D M) = M := by
  ext p; exact coeff_ofCoeffMatrix2D M p

@[simp]
theorem ofCoeffMatrix2D_coeffMatrix2D [NeZero r₁] [NeZero r₂]
    (f : AbelianGroupAlg R r₁ r₂) :
    ofCoeffMatrix2D (coeffMatrix2D f) = f := by
  ext p; simp

/-- The canonical `R`-linear equivalence between `AbelianGroupAlg R r₁ r₂` and
`ZMod r₁ × ZMod r₂ → R`. -/
noncomputable def coeffMatrix2DLinearEquiv [NeZero r₁] [NeZero r₂] :
    AbelianGroupAlg R r₁ r₂ ≃ₗ[R] (ZMod r₁ × ZMod r₂ → R) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R (ZMod r₁ × ZMod r₂))

/-- Defining equation for `coeffMatrix2DLinearEquiv`. -/
theorem coeffMatrix2DLinearEquiv_def [NeZero r₁] [NeZero r₂] :
    (coeffMatrix2DLinearEquiv (R := R) (r₁ := r₁) (r₂ := r₂) :
        AbelianGroupAlg R r₁ r₂ → (ZMod r₁ × ZMod r₂ → R)) =
      coeffMatrix2D := (rfl)

@[simp]
theorem coeffMatrix2DLinearEquiv_apply [NeZero r₁] [NeZero r₂]
    (f : AbelianGroupAlg R r₁ r₂) :
    coeffMatrix2DLinearEquiv f = coeffMatrix2D f := by
  ext p; rfl

@[simp]
theorem coeffMatrix2DLinearEquiv_symm_apply [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    coeffMatrix2DLinearEquiv.symm M = ofCoeffMatrix2D M := by
  ext p; simp [coeffMatrix2DLinearEquiv]

/-- The Hamming weight $\omega(f)$ of an element $f \in R(r)$. -/
noncomputable def hammingWeight1D [NeZero r] (f : CyclicGroupAlg R r) : ℕ :=
  by classical exact hammingNorm (coeffVec1D f)

/-- Defining equation for `hammingWeight1D`. -/
theorem hammingWeight1D_def [NeZero r] (f : CyclicGroupAlg R r) :
    hammingWeight1D f = by classical exact hammingNorm (coeffVec1D f) := (rfl)

/-- The Hamming weight $\omega(f)$ of an element $f \in R(r_1, r_2)$. -/
noncomputable def hammingWeight2D [NeZero r₁] [NeZero r₂]
    (f : AbelianGroupAlg R r₁ r₂) : ℕ :=
  by classical exact hammingNorm (coeffMatrix2D f)

/-- Defining equation for `hammingWeight2D`. -/
theorem hammingWeight2D_def [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg R r₁ r₂) :
    hammingWeight2D f = by classical exact hammingNorm (coeffMatrix2D f) := (rfl)

/-- The underlying linear code in `ZMod r → R` of a cyclic ideal code `C`. -/
noncomputable def toLinearCode1D [NeZero r] (C : CyclicIdealCode R r) :
    TauCeti.LinearCode R (ZMod r) :=
  (C.restrictScalars R).map coeffVec1DLinearEquiv.toLinearMap

/-- Defining equation for `toLinearCode1D`. -/
theorem toLinearCode1D_def [NeZero r] (C : CyclicIdealCode R r) :
    toLinearCode1D C = (C.restrictScalars R).map coeffVec1DLinearEquiv.toLinearMap := (rfl)

@[simp]
theorem mem_toLinearCode1D_iff [NeZero r] {C : CyclicIdealCode R r} {v : ZMod r → R} :
    v ∈ toLinearCode1D C ↔ ofCoeffVec1D v ∈ C := by
  rw [toLinearCode1D_def, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro hv
    exact ⟨ofCoeffVec1D v, hv, by simp⟩

theorem toLinearCode1D_eq_bot_iff [NeZero r] {C : CyclicIdealCode R r} :
    toLinearCode1D C = ⊥ ↔ C = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hmem : coeffVec1D f ∈ toLinearCode1D C := by
      rw [mem_toLinearCode1D_iff, ofCoeffVec1D_coeffVec1D]; exact hf
    rw [h, Submodule.mem_bot] at hmem
    ext i; simpa [coeffVec1D_apply] using congr_fun hmem i
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [mem_toLinearCode1D_iff, h, Submodule.mem_bot] at hv
    ext i; simpa [coeff_ofCoeffVec1D] using congr_arg (fun f : CyclicGroupAlg R r ↦ f.coeff i) hv

theorem finrank_toLinearCode1D [NeZero r] {F : Type*} [Field F] (C : CyclicIdealCode F r) :
    Module.finrank F (toLinearCode1D C) = Module.finrank F C := by
  rw [toLinearCode1D_def]
  exact LinearEquiv.finrank_map_eq coeffVec1DLinearEquiv (C.restrictScalars F)

end GroupAlgebraCarriers

section FinCodeBridge

variable {F : Type*} [Field F] {r : ℕ}

/-- The canonical `Fin r`-indexed `TauCeti.LinearCode` of a cyclic ideal code `C`, obtained by
reindexing `toLinearCode1D C` along `ZMod.finEquiv r`. -/
noncomputable def toFinLinearCode1D [NeZero r] (C : CyclicIdealCode F r) :
    TauCeti.LinearCode F (Fin r) :=
  TauCeti.reindex (toLinearCode1D C) (ZMod.finEquiv r).toEquiv

/-- Defining equation for `toFinLinearCode1D`. -/
theorem toFinLinearCode1D_def [NeZero r] (C : CyclicIdealCode F r) :
    toFinLinearCode1D C = TauCeti.reindex (toLinearCode1D C) (ZMod.finEquiv r).toEquiv := (rfl)

@[simp]
theorem mem_toFinLinearCode1D_iff [NeZero r] {C : CyclicIdealCode F r} {v : Fin r → F} :
    v ∈ toFinLinearCode1D C ↔
      ofCoeffVec1D (fun z : ZMod r ↦ v ((ZMod.finEquiv r).symm z)) ∈ C := by
  rw [toFinLinearCode1D_def, TauCeti.mem_reindex]
  simp only [mem_toLinearCode1D_iff]
  constructor
  · rintro ⟨x, hx, hv⟩
    convert hx using 2
    ext z
    simpa only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.apply_symm_apply] using
      (hv ((ZMod.finEquiv r).symm z)).symm
  · intro hv
    refine ⟨fun z ↦ v ((ZMod.finEquiv r).symm z), hv, fun j ↦ ?_⟩
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.symm_apply_apply]

theorem toFinLinearCode1D_eq_bot_iff [NeZero r] {C : CyclicIdealCode F r} :
    toFinLinearCode1D C = ⊥ ↔ C = ⊥ := by
  constructor
  · intro h
    rw [← toLinearCode1D_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have hmem : (fun j : Fin r ↦ x (ZMod.finEquiv r j)) ∈ toFinLinearCode1D C := by
      rw [toFinLinearCode1D_def, TauCeti.mem_reindex]
      exact ⟨x, hx, fun _ ↦ rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    ext z
    simpa only [RingEquiv.apply_symm_apply, Pi.zero_apply] using
      congr_fun hmem ((ZMod.finEquiv r).symm z)
  · intro h
    rw [toFinLinearCode1D_def, toLinearCode1D_eq_bot_iff.mpr h, TauCeti.reindex_bot]

theorem isPermutationEquivalent_toFinLinearCode1D [NeZero r] (C : CyclicIdealCode F r) :
    TauCeti.IsPermutationEquivalent (toFinLinearCode1D C) (toLinearCode1D C) :=
  TauCeti.isPermutationEquivalent_reindex (toLinearCode1D C) (ZMod.finEquiv r).toEquiv

theorem finrank_toFinLinearCode1D [NeZero r] (C : CyclicIdealCode F r) :
    Module.finrank F (toFinLinearCode1D C) = Module.finrank F C := by
  rw [toFinLinearCode1D_def, TauCeti.finrank_reindex, finrank_toLinearCode1D]

/-- The `Fin r`-reindexed linear code `toFinLinearCode1D C` of any cyclic ideal code `C` is
cyclic in the sense of `TauCeti.IsCyclicCode`. -/
theorem isCyclicCode_toFinLinearCode1D [NeZero r] (C : CyclicIdealCode F r) :
    TauCeti.IsCyclicCode (toFinLinearCode1D C) := by
  intro v hv
  rw [mem_toFinLinearCode1D_iff] at hv ⊢
  have hmul : AddMonoidAlgebra.single (1 : ZMod r) (1 : F) *
      ofCoeffVec1D (fun z : ZMod r ↦ v ((ZMod.finEquiv r).symm z)) ∈ C :=
    C.mul_mem_left _ hv
  convert hmul using 1
  ext z
  rw [coeff_ofCoeffVec1D, TauCeti.cyclicShift_apply]
  have hid : ((TauCeti.cyclicShiftPerm r).symm ((ZMod.finEquiv r).symm z) : Fin r) =
      (ZMod.finEquiv r).symm (z - 1) := by
    apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_symm_apply_val, ZMod.finEquiv_symm_apply_val,
      ZMod.finEquiv_symm_apply_val]
    have hsub : z - 1 = ((z.val + (r - 1) : ℕ) : ZMod r) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self,
        Nat.cast_one, zero_sub, sub_eq_add_neg]
    rw [hsub, ZMod.val_natCast]
  rw [hid]
  classical
  let f : CyclicGroupAlg F r := ofCoeffVec1D (fun z ↦ v ((ZMod.finEquiv r).symm z))
  have hmul_coeff :
      (AddMonoidAlgebra.single (1 : ZMod r) (1 : F) * f).coeff z = f.coeff (z - 1) := by
    rw [AddMonoidAlgebra.coeff_mul]
    change (Finsupp.single (1 : ZMod r) (1 : F)).sum
      (fun m₁ r₁ ↦ f.coeff.sum fun m₂ r₂ ↦ if m₁ + m₂ = z then r₁ * r₂ else 0) = _
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Finset.sum_eq_single (z - 1)]
    · simp
    · intro b _ hb
      have hne : 1 + b ≠ z := fun h ↦ hb (eq_sub_of_add_eq' h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hmul_coeff, coeff_ofCoeffVec1D]

end FinCodeBridge

section GroupAlgebraCarriers2D

variable {R : Type*} [CommSemiring R] {r r₁ r₂ : ℕ}

/-- The underlying linear code in `ZMod r₁ × ZMod r₂ → R` of a bivariate abelian code `C`. -/
noncomputable def toLinearCode2D [NeZero r₁] [NeZero r₂] (C : AbelianCode R r₁ r₂) :
    TauCeti.LinearCode R (ZMod r₁ × ZMod r₂) :=
  (C.restrictScalars R).map coeffMatrix2DLinearEquiv.toLinearMap

/-- Defining equation for `toLinearCode2D`. -/
theorem toLinearCode2D_def [NeZero r₁] [NeZero r₂] (C : AbelianCode R r₁ r₂) :
    toLinearCode2D C = (C.restrictScalars R).map coeffMatrix2DLinearEquiv.toLinearMap := (rfl)

@[simp]
theorem mem_toLinearCode2D_iff [NeZero r₁] [NeZero r₂]
    {C : AbelianCode R r₁ r₂} {M : ZMod r₁ × ZMod r₂ → R} :
    M ∈ toLinearCode2D C ↔ ofCoeffMatrix2D M ∈ C := by
  rw [toLinearCode2D_def, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro hM
    exact ⟨ofCoeffMatrix2D M, hM, by simp⟩

theorem toLinearCode2D_eq_bot_iff [NeZero r₁] [NeZero r₂] {C : AbelianCode R r₁ r₂} :
    toLinearCode2D C = ⊥ ↔ C = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hmem : coeffMatrix2D f ∈ toLinearCode2D C := by
      rw [mem_toLinearCode2D_iff, ofCoeffMatrix2D_coeffMatrix2D]; exact hf
    rw [h, Submodule.mem_bot] at hmem
    ext p; simpa [coeffMatrix2D_apply] using congr_fun hmem p
  · intro h
    rw [Submodule.eq_bot_iff]
    intro M hM
    rw [mem_toLinearCode2D_iff, h, Submodule.mem_bot] at hM
    ext p
    simpa [coeff_ofCoeffMatrix2D] using
      congr_arg (fun f : AbelianGroupAlg R r₁ r₂ ↦ f.coeff p) hM

theorem finrank_toLinearCode2D [NeZero r₁] [NeZero r₂] {F : Type*} [Field F]
    (C : AbelianCode F r₁ r₂) :
    Module.finrank F (toLinearCode2D C) = Module.finrank F C := by
  rw [toLinearCode2D_def]
  exact LinearEquiv.finrank_map_eq coeffMatrix2DLinearEquiv (C.restrictScalars F)

/-- The minimum Hamming distance $d(C)$ of a cyclic code $C$ in $R(r)$. -/
noncomputable def minDist1D [NeZero r] (C : CyclicIdealCode R r) : ℕ :=
  by classical exact Set.hammingMinDist (toLinearCode1D C : Set (ZMod r → R))

/-- Defining equation for `minDist1D`. -/
theorem minDist1D_def [NeZero r] (C : CyclicIdealCode R r) :
    minDist1D C = by classical exact Set.hammingMinDist (toLinearCode1D C : Set (ZMod r → R)) :=
  (rfl)

theorem minDist1D_eq_hammingMinDist_toFinLinearCode1D [NeZero r] {F : Type*} [Field F]
    [DecidableEq F] (C : CyclicIdealCode F r) :
    minDist1D C = Set.hammingMinDist (toFinLinearCode1D C : Set (Fin r → F)) := by
  rw [minDist1D_def, toFinLinearCode1D_def]
  convert (TauCeti.hammingMinDist_reindex (toLinearCode1D C) (ZMod.finEquiv r).toEquiv).symm

/-- The minimum Hamming distance $d(C)$ of a bivariate abelian code $C$ in $R(r_1, r_2)$. -/
noncomputable def minDist2D [NeZero r₁] [NeZero r₂] (C : AbelianCode R r₁ r₂) : ℕ :=
  by classical exact Set.hammingMinDist (toLinearCode2D C : Set (ZMod r₁ × ZMod r₂ → R))

/-- Defining equation for `minDist2D`. -/
theorem minDist2D_def [NeZero r₁] [NeZero r₂] (C : AbelianCode R r₁ r₂) :
    minDist2D C =
      by classical exact Set.hammingMinDist (toLinearCode2D C : Set (ZMod r₁ × ZMod r₂ → R)) :=
  (rfl)

end GroupAlgebraCarriers2D

section GroupAlgebraFunBridges

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `coeffVec1DLinearEquiv` coincides with the canonical
group-algebra coefficient isomorphism `InformationTheory.groupAlgebraEquivFun`. -/
theorem coeffVec1DLinearEquiv_eq_groupAlgebraEquivFun {r : ℕ} [NeZero r] :
    coeffVec1DLinearEquiv (R := R) (r := r) =
      InformationTheory.groupAlgebraEquivFun (F := R) (G := ZMod r) := (rfl)

/-- Over any commutative ring `R`, `coeffMatrix2DLinearEquiv` coincides with
`InformationTheory.groupAlgebraEquivFun`. -/
theorem coeffMatrix2DLinearEquiv_eq_groupAlgebraEquivFun {r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂] :
    coeffMatrix2DLinearEquiv (R := R) (r₁ := r₁) (r₂ := r₂) =
      InformationTheory.groupAlgebraEquivFun (F := R) (G := ZMod r₁ × ZMod r₂) := (rfl)

end GroupAlgebraFunBridges

/-! ### Canonical polynomial quotient isomorphism $\mathbb{F}_q G \simeq
\mathbb{F}_q[X, Y] / \langle X^{r_1} - 1, Y^{r_2} - 1 \rangle$ -/

section PolynomialQuotientIso

variable (R : Type*) [CommRing R]

private lemma single_one_pow_1D (r : ℕ) (k : ℕ) :
    (AddMonoidAlgebra.single (1 : ZMod r) (1 : R)) ^ k =
      AddMonoidAlgebra.single (k : ZMod r) (1 : R) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_add, Nat.cast_one]

/-- The defining ideal $\langle X^r - 1 \rangle$ in `R[X]`. -/
noncomputable abbrev univariateQuotIdeal (r : ℕ) : Ideal R[X] :=
  Ideal.span ({X ^ r - 1} : Set R[X])

/-- Defining equation for `univariateQuotIdeal`. -/
theorem univariateQuotIdeal_def (r : ℕ) :
    univariateQuotIdeal R r = Ideal.span ({X ^ r - 1} : Set R[X]) := (rfl)

private lemma mk_X_pow_mod_univariateQuotIdeal {r : ℕ} (m : ℕ) :
    Ideal.Quotient.mk (univariateQuotIdeal R r) (X ^ (m % r)) =
      Ideal.Quotient.mk (univariateQuotIdeal R r) (X ^ m) := by
  have hr : (Ideal.Quotient.mk (univariateQuotIdeal R r) X) ^ r = 1 := by
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (univariateQuotIdeal R r)), ← sub_eq_zero,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, univariateQuotIdeal_def]
    exact Ideal.subset_span (Set.mem_singleton _)
  conv_rhs => rw [← Nat.mod_add_div m r]
  rw [pow_add, pow_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

private noncomputable def univariateToQuot (r : ℕ) [NeZero r] :
    CyclicGroupAlg R r →ₐ[R] (R[X] ⧸ univariateQuotIdeal R r) :=
  AddMonoidAlgebra.lift R (R[X] ⧸ univariateQuotIdeal R r) (ZMod r)
    { toFun := fun a ↦
        Ideal.Quotient.mk (univariateQuotIdeal R r) (X ^ (Multiplicative.toAdd a).val)
      map_one' := by
        change Ideal.Quotient.mk _ (X ^ (0 : ZMod r).val) = 1
        simp
      map_mul' := fun a b ↦ by
        let x : ZMod r := Multiplicative.toAdd a
        let y : ZMod r := Multiplicative.toAdd b
        change Ideal.Quotient.mk _ (X ^ (x + y).val) =
          Ideal.Quotient.mk _ (X ^ x.val) * Ideal.Quotient.mk _ (X ^ y.val)
        rw [ZMod.val_add,
          mk_X_pow_mod_univariateQuotIdeal R (r := r) (x.val + y.val),
          pow_add, map_mul] }

private noncomputable def univariateFromPoly (r : ℕ) :
    R[X] →ₐ[R] CyclicGroupAlg R r :=
  Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod r) (1 : R))

private lemma univariateFromPoly_ker (r : ℕ) :
    univariateQuotIdeal R r ≤ RingHom.ker (univariateFromPoly R r).toRingHom := by
  rw [univariateQuotIdeal_def, Ideal.span_le]
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst hf
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change univariateFromPoly R r (X ^ r - 1) = 0
  rw [univariateFromPoly, map_sub, map_pow, map_one, aeval_X, single_one_pow_1D R r r,
    ZMod.natCast_self]
  exact sub_self _

private noncomputable def univariateFromQuot (r : ℕ) :
    (R[X] ⧸ univariateQuotIdeal R r) →ₐ[R] CyclicGroupAlg R r :=
  Ideal.Quotient.liftₐ (univariateQuotIdeal R r) (univariateFromPoly R r)
    (univariateFromPoly_ker R r)

/-- The canonical `R`-algebra isomorphism from the cyclic group algebra
`CyclicGroupAlg R r` to the quotient polynomial algebra `R[X] ⧸ Ideal.span {X ^ r - 1}`. -/
noncomputable def univariateQuotAlgEquiv (r : ℕ) [NeZero r] :
    CyclicGroupAlg R r ≃ₐ[R] (R[X] ⧸ univariateQuotIdeal R r) :=
  AlgEquiv.ofAlgHom (univariateToQuot R r) (univariateFromQuot R r)
    (by
      apply AlgHom.ext
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction f using Polynomial.induction_on' with
      | add f g ihf ihg =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ihf ihg ⊢
        rw [map_add, map_add, map_add, ihf, ihg]
      | monomial n a =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change univariateToQuot R r (univariateFromPoly R r (monomial n a)) =
          Ideal.Quotient.mk _ (monomial n a)
        rw [univariateFromPoly, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, map_pow,
          aeval_X, AlgHom.commutes, single_one_pow_1D R r n]
        change algebraMap R _ a *
            univariateToQuot R r (AddMonoidAlgebra.single (n : ZMod r) 1) =
          Ideal.Quotient.mk _ (C a) * Ideal.Quotient.mk _ (X ^ n)
        rw [univariateToQuot, AddMonoidAlgebra.lift_single, one_smul]
        change algebraMap R _ a * Ideal.Quotient.mk _ (X ^ (n : ZMod r).val) =
          Ideal.Quotient.mk _ (C a) * Ideal.Quotient.mk _ (X ^ n)
        rw [ZMod.val_natCast, mk_X_pow_mod_univariateQuotIdeal R n]
        rfl)
    (by
      refine AddMonoidAlgebra.algHom_ext (fun a ↦ ?_) (AlgHom.ext fun r₀ ↦ ?_)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change univariateFromQuot R r (univariateToQuot R r (AddMonoidAlgebra.single a 1)) =
          AddMonoidAlgebra.single a 1
        rw [univariateToQuot, AddMonoidAlgebra.lift_single, one_smul]
        change univariateFromPoly R r (X ^ a.val) = AddMonoidAlgebra.single a 1
        rw [univariateFromPoly, map_pow, aeval_X, single_one_pow_1D R r a.val,
          ZMod.natCast_zmod_val]
      · exact (((univariateFromQuot R r).comp (univariateToQuot R r)).comp
          AddMonoidAlgebra.singleZeroAlgHom).commutes r₀)

@[simp]
theorem univariateQuotAlgEquiv_single (r : ℕ) [NeZero r] (a : ZMod r) (c : R) :
    univariateQuotAlgEquiv R r (AddMonoidAlgebra.single a c) =
      c • Ideal.Quotient.mk (univariateQuotIdeal R r) (X ^ a.val) := by
  change univariateToQuot R r (AddMonoidAlgebra.single a c) = _
  rw [univariateToQuot, AddMonoidAlgebra.lift_single]
  rfl

@[simp]
theorem univariateQuotAlgEquiv_symm_mk_X (r : ℕ) [NeZero r] :
    (univariateQuotAlgEquiv R r).symm (Ideal.Quotient.mk (univariateQuotIdeal R r) X) =
      AddMonoidAlgebra.single (1 : ZMod r) (1 : R) := by
  change univariateFromQuot R r (Ideal.Quotient.mk (univariateQuotIdeal R r) X) = _
  change univariateFromPoly R r X = _
  simp [univariateFromPoly]

/-- `univariateQuotAlgEquiv R r` coincides as an `R`-linear equivalence with
`coeffVec1DLinearEquiv`, reindexing via `ZMod.finEquiv r`, and `TauCeti.cyclicQuotLinearEquiv`. -/
theorem univariateQuotAlgEquiv_toLinearEquiv_eq (r : ℕ) [NeZero r] :
    (univariateQuotAlgEquiv R r).toLinearEquiv =
      coeffVec1DLinearEquiv.trans
        ((LinearEquiv.funCongrLeft R R (ZMod.finEquiv r).toEquiv).trans
          (TauCeti.cyclicQuotLinearEquiv R r)) := by
  ext f
  have hf : f = ∑ a : ZMod r, f.coeff a • AddMonoidAlgebra.single a (1 : R) := by
    classical
    ext i
    simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul, AlgEquiv.toLinearEquiv_apply, univariateQuotAlgEquiv_single,
    LinearEquiv.trans_apply, TauCeti.cyclicQuotLinearEquiv_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hcw : TauCeti.codewordToPoly
      (LinearEquiv.funCongrLeft R R (ZMod.finEquiv r).toEquiv
        (coeffVec1DLinearEquiv (AddMonoidAlgebra.single a (1 : R)))) =
      (X ^ a.val : R[X]) := by
    classical
    change TauCeti.codewordToPoly
      (fun j : Fin r ↦ (AddMonoidAlgebra.single a (1 : R)).coeff (ZMod.finEquiv r j)) = _
    have hvec : (fun j : Fin r ↦ (AddMonoidAlgebra.single a (1 : R)).coeff (ZMod.finEquiv r j)) =
        Pi.single ((ZMod.finEquiv r).symm a) 1 := by
      ext j
      rw [AddMonoidAlgebra.coeff_single]
      by_cases hj : j = (ZMod.finEquiv r).symm a
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj, Finsupp.single_eq_of_ne]
        intro h
        exact hj (by rw [← h, RingEquiv.symm_apply_apply])
    rw [hvec, TauCeti.codewordToPoly_def]
    change ∑ j : Fin r, monomial (j : ℕ) (Pi.single ((ZMod.finEquiv r).symm a) (1 : R) j) = _
    rw [Finset.sum_eq_single ((ZMod.finEquiv r).symm a)]
    · rw [Pi.single_eq_same, ZMod.finEquiv_symm_apply_val, monomial_one_right_eq_X_pow]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, monomial_zero_right]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcw, one_smul]

/-- Under `TauCeti.cyclicQuotLinearEquiv`, `toFinLinearCode1D C` maps to the image ideal of `C`
under `univariateQuotAlgEquiv F r`. -/
theorem map_toFinLinearCode1D_cyclicQuotLinearEquiv {F : Type*} [Field F] (r : ℕ) [NeZero r]
    (C : CyclicIdealCode F r) :
    (toFinLinearCode1D C).map (TauCeti.cyclicQuotLinearEquiv F r).toLinearMap =
      (Ideal.map (univariateQuotAlgEquiv F r).toRingHom C).restrictScalars F := by
  have hcomp :
      ((TauCeti.cyclicQuotLinearEquiv F r).toLinearMap.comp
          (LinearEquiv.funCongrLeft F F (ZMod.finEquiv r).toEquiv).toLinearMap).comp
          (coeffVec1DLinearEquiv (R := F) (r := r)).toLinearMap =
        (univariateQuotAlgEquiv F r).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (TauCeti.cyclicQuotLinearEquiv F r)
        (LinearEquiv.funCongrLeft F F (ZMod.finEquiv r).toEquiv (coeffVec1DLinearEquiv x)) =
      (univariateQuotAlgEquiv F r).toLinearEquiv x
    rw [univariateQuotAlgEquiv_toLinearEquiv_eq]
    rfl
  have hmap :
      (toFinLinearCode1D C).map (TauCeti.cyclicQuotLinearEquiv F r).toLinearMap =
        (C.restrictScalars F).map (univariateQuotAlgEquiv F r).toLinearEquiv.toLinearMap := by
    rw [toFinLinearCode1D_def, TauCeti.reindex_def, toLinearCode1D_def, ← Submodule.map_comp,
      ← Submodule.map_comp, hcomp]
  rw [hmap]
  ext q
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
  rw [Ideal.mem_map_iff_of_surjective (univariateQuotAlgEquiv F r).toRingHom
    (univariateQuotAlgEquiv F r).surjective]
  rfl

/-- The defining ideal $\langle X^{r_1} - 1, Y^{r_2} - 1 \rangle$ in `MvPolynomial (Fin 2) R`. -/
noncomputable abbrev bivariateQuotIdeal (r₁ r₂ : ℕ) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ r₁ - 1,
    MvPolynomial.X (1 : Fin 2) ^ r₂ - 1} : Set (MvPolynomial (Fin 2) R))

/-- Defining equation for `bivariateQuotIdeal`. -/
theorem bivariateQuotIdeal_def (r₁ r₂ : ℕ) :
    bivariateQuotIdeal R r₁ r₂ =
      Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ r₁ - 1,
        MvPolynomial.X (1 : Fin 2) ^ r₂ - 1} : Set (MvPolynomial (Fin 2) R)) := (rfl)

/-- The canonical `R`-algebra isomorphism from the bivariate group algebra
`AbelianGroupAlg R r₁ r₂` to the quotient polynomial algebra
`MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 ^ r₁ - 1, X 1 ^ r₂ - 1}`
(Section 2, displayed equation on line 106), defined via `InformationTheory.bivariateQuotAlgEquiv`.
-/
noncomputable def bivariateQuotAlgEquiv (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    AbelianGroupAlg R r₁ r₂ ≃ₐ[R]
      (MvPolynomial (Fin 2) R ⧸ bivariateQuotIdeal R r₁ r₂) :=
  (InformationTheory.bivariateQuotAlgEquiv R r₁ r₂).symm

/-- Defining equation for `bivariateQuotAlgEquiv`. -/
theorem bivariateQuotAlgEquiv_def (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    bivariateQuotAlgEquiv R r₁ r₂ =
      (InformationTheory.bivariateQuotAlgEquiv R r₁ r₂).symm := (rfl)

@[simp]
theorem bivariateQuotAlgEquiv_single (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
    (a : ZMod r₁) (b : ZMod r₂) :
    bivariateQuotAlgEquiv R r₁ r₂ (AddMonoidAlgebra.single (a, b) 1) =
      Ideal.Quotient.mk (bivariateQuotIdeal R r₁ r₂)
        (MvPolynomial.X 0 ^ a.val * MvPolynomial.X 1 ^ b.val) :=
  InformationTheory.bivariateQuotAlgEquiv_symm_single R r₁ r₂ a b

@[simp]
theorem bivariateQuotAlgEquiv_symm_mk_X_zero (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    (bivariateQuotAlgEquiv R r₁ r₂).symm
        (Ideal.Quotient.mk (bivariateQuotIdeal R r₁ r₂) (MvPolynomial.X 0)) =
      InformationTheory.torusGenU R r₁ r₂ :=
  InformationTheory.bivariateQuotAlgEquiv_mk_X_zero R r₁ r₂

@[simp]
theorem bivariateQuotAlgEquiv_symm_mk_X_one (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    (bivariateQuotAlgEquiv R r₁ r₂).symm
        (Ideal.Quotient.mk (bivariateQuotIdeal R r₁ r₂) (MvPolynomial.X 1)) =
      InformationTheory.torusGenV R r₁ r₂ :=
  InformationTheory.bivariateQuotAlgEquiv_mk_X_one R r₁ r₂

theorem bivariateQuotAlgEquiv_symm_apply (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    (bivariateQuotAlgEquiv R r₁ r₂).symm = InformationTheory.bivariateQuotAlgEquiv R r₁ r₂ := (rfl)

end PolynomialQuotientIso

end Papers.arxiv_2402_04295
