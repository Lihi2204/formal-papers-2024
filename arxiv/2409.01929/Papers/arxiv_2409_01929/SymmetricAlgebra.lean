module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2409_01929.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Symmetric Algebras and Additive Characters over Polynomial Quotients

This module formalizes Section 6.1 of Mináč, Nguyen, and Tân, establishing the symmetric algebra
structure and additive character theory of `PolyQuot f = K[X] ⧸ Ideal.span {f}` over finite fields.
It proves:

- `zmodAddCharEquiv` (Proposition 6.1): isomorphism `ZMod n ≃ AddChar (ZMod n) ℂ` via a primitive
  `n`-th root of unity.
- `IsNonDegenerateLinearFunctional` and `IsSymmetricFAlgebra` (Definition 6.2), with Example 6.3
  (`finiteField_trace_nonDegenerate`) and transitivity under field trace (Lemma 6.4).
- `symmetricDualEquiv` (Proposition 6.5) and `symmetricAddCharEquiv` (Corollary 6.6).
- `topCoeffFunctional`, its non-degeneracy (Proposition 6.7 and Corollary 6.8), the character
  bijection on `PolyQuot f` (Proposition 6.9), and induced functionals on quotients by divisors
  (Proposition 6.10).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section ZModCharacters

private lemma pow_mod_eq_pow_of_isPrimitiveRoot {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma pow_zmod_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x y : ZMod n) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, ZMod.val_add, pow_mod_eq_pow_of_isPrimitiveRoot hζ]

/-- The additive character `b ↦ ζ ^ (a * b).val` on `ZMod n` associated with a primitive `n`-th
root of unity `ζ` and an element `a : ZMod n`. -/
noncomputable def zmodAddChar {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (a : ZMod n) : AddChar (ZMod n) ℂ where
  toFun b := ζ ^ (a * b).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' b₁ b₂ := by rw [mul_add, pow_zmod_add hζ]

@[simp]
lemma zmodAddChar_apply {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (a b : ZMod n) : zmodAddChar ζ hζ a b = ζ ^ (a * b).val := by
  unfold zmodAddChar; rfl

lemma zmodAddChar_zero {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    zmodAddChar ζ hζ 0 = 1 := by
  ext b
  simp

lemma zmodAddChar_add {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (a₁ a₂ : ZMod n) :
    zmodAddChar ζ hζ (a₁ + a₂) = zmodAddChar ζ hζ a₁ * zmodAddChar ζ hζ a₂ := by
  ext b
  simp only [zmodAddChar_apply, mul_apply, add_mul, pow_zmod_add hζ]

/-- Bijection `ZMod n ≃ AddChar (ZMod n) ℂ` sending `a ↦ (b ↦ ζ ^ (a * b).val)`
(Proposition 6.1). -/
noncomputable def zmodAddCharEquiv {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃ AddChar (ZMod n) ℂ :=
  Equiv.ofBijective (zmodAddChar ζ hζ) (by
    constructor
    · intro a₁ a₂ h
      have h1 : zmodAddChar ζ hζ a₁ 1 = zmodAddChar ζ hζ a₂ 1 := congrArg (fun χ => χ 1) h
      simp only [zmodAddChar_apply, mul_one] at h1
      exact ZMod.val_injective n (hζ.pow_inj a₁.val_lt a₂.val_lt h1)
    · intro χ
      have hpow : (χ 1) ^ n = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      obtain ⟨k, hk, hzk⟩ := hζ.eq_pow_of_pow_eq_one hpow
      refine ⟨(k : ZMod n), ?_⟩
      ext b
      simp only [zmodAddChar_apply]
      have hb : b = b.val • (1 : ZMod n) := by simp
      conv_rhs => rw [hb, AddChar.map_nsmul_eq_pow, ← hzk, ← pow_mul]
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hk,
        pow_mod_eq_pow_of_isPrimitiveRoot hζ])

@[simp]
lemma zmodAddCharEquiv_apply {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n)
    (a : ZMod n) : zmodAddCharEquiv ζ hζ a = zmodAddChar ζ hζ a := by
  unfold zmodAddCharEquiv; rfl

/-- Additive isomorphism `ZMod n ≃+ Additive (AddChar (ZMod n) ℂ)` sending `a ↦ (b ↦ ζ ^ (ab))`
(Proposition 6.1). -/
noncomputable def zmodAddCharAddEquiv {n : ℕ} [NeZero n] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃+ Additive (AddChar (ZMod n) ℂ) where
  toEquiv := (zmodAddCharEquiv ζ hζ).trans Additive.ofMul
  map_add' a₁ a₂ := by
    change Additive.ofMul (zmodAddChar ζ hζ (a₁ + a₂)) =
      Additive.ofMul (zmodAddChar ζ hζ a₁) + Additive.ofMul (zmodAddChar ζ hζ a₂)
    rw [zmodAddChar_add, ofMul_mul]

end ZModCharacters

section SymmetricAlgebras

/-- A `K`-linear functional `φ : A →ₗ[K] K` on a commutative `K`-algebra `A` is non-degenerate if
its kernel contains no nonzero ideal of `A` (Definition 6.2). -/
def IsNonDegenerateLinearFunctional {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) : Prop :=
  ∀ I : Ideal A, (∀ x ∈ I, φ x = 0) → I = ⊥

lemma isNonDegenerateLinearFunctional_def {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) :
    IsNonDegenerateLinearFunctional φ = ∀ I : Ideal A, (∀ x ∈ I, φ x = 0) → I = ⊥ := by
  unfold IsNonDegenerateLinearFunctional; rfl

/-- A commutative `K`-algebra `A` is a symmetric `K`-algebra if it is finite-dimensional over `K`
and admits a non-degenerate `K`-linear functional (Definition 6.2). -/
def IsSymmetricFAlgebra (K A : Type*) [Field K] [CommRing A] [Algebra K A] : Prop :=
  FiniteDimensional K A ∧ ∃ φ : A →ₗ[K] K, IsNonDegenerateLinearFunctional φ

lemma isSymmetricFAlgebra_def (K A : Type*) [Field K] [CommRing A] [Algebra K A] :
    IsSymmetricFAlgebra K A =
      (FiniteDimensional K A ∧ ∃ φ : A →ₗ[K] K, IsNonDegenerateLinearFunctional φ) := by
  unfold IsSymmetricFAlgebra; rfl

/-- A `K`-linear functional `φ` is non-degenerate iff `∀ b, φ (a * b) = 0` implies `a = 0`. -/
lemma isNonDegenerate_iff_forall_mul {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {φ : A →ₗ[K] K} :
    IsNonDegenerateLinearFunctional φ ↔ ∀ a : A, (∀ b : A, φ (a * b) = 0) → a = 0 := by
  constructor
  · intro hφ a ha
    have hbot : Ideal.span ({a} : Set A) = ⊥ := by
      apply hφ
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨b, rfl⟩ := hx
      exact ha b
    have hmem : a ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span (Set.mem_singleton a)
    exact Ideal.mem_bot.mp hmem
  · intro h I hI
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    exact h a fun b => hI (a * b) (I.mul_mem_right b ha)

/-- Example 6.3: For a finite field extension `L / K`, the field trace `Algebra.trace K L` is a
non-degenerate `K`-linear functional on `L`. -/
theorem finiteField_trace_nonDegenerate (K L : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] : IsNonDegenerateLinearFunctional (Algebra.trace K L) := by
  rw [isNonDegenerate_iff_forall_mul]
  have : FiniteDimensional K L := Module.Finite.of_finite
  have htr_ne : Algebra.trace K L ≠ 0 :=
    ((traceForm_nondegenerate_tfae (K := K) (L := L)).out 1 2).mp
      (inferInstance : Algebra.IsSeparable K L)
  intro a ha
  by_contra ha0
  apply htr_ne
  ext c
  have h := ha (a⁻¹ * c)
  rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at h
  exact h

/-- Example 6.3: Every finite extension `L` of a finite field `K` is a symmetric `K`-algebra. -/
theorem finiteField_isSymmetricFAlgebra (K L : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] : IsSymmetricFAlgebra K L :=
  ⟨Module.Finite.of_finite, Algebra.trace K L, finiteField_trace_nonDegenerate K L⟩

/-- Lemma 6.4 (`lem:symmetric_F_q`): If `φ : A →ₗ[L] L` is non-degenerate over a finite field
extension `L / K`, then `Tr_{L/K} ∘ φ` is a non-degenerate `K`-linear functional on `A`. -/
theorem isNonDegenerate_trace_comp {K L A : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [CommRing A] [Algebra K L] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    {φ : A →ₗ[L] L} (hφ : IsNonDegenerateLinearFunctional φ) :
    IsNonDegenerateLinearFunctional ((Algebra.trace K L).comp (φ.restrictScalars K)) := by
  rw [isNonDegenerate_iff_forall_mul] at hφ ⊢
  have htr := isNonDegenerate_iff_forall_mul.mp (finiteField_trace_nonDegenerate K L)
  intro a ha
  apply hφ a
  intro b
  apply htr (φ (a * b))
  intro c
  have h1 := ha (c • b)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, mul_smul_comm,
    map_smul, smul_eq_mul, mul_comm c] at h1
  exact h1

/-- Lemma 6.4 (`lem:symmetric_F_q`): A symmetric `L`-algebra over a finite field extension `L / K`
is a symmetric `K`-algebra. -/
theorem isSymmetricFAlgebra_of_tower (K L A : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [CommRing A] [Algebra K L] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    (hA : IsSymmetricFAlgebra L A) : IsSymmetricFAlgebra K A := by
  obtain ⟨hfin, φ, hφ⟩ := hA
  have : FiniteDimensional K L := Module.Finite.of_finite
  have : FiniteDimensional L A := hfin
  exact ⟨Module.Finite.trans L A, (Algebra.trace K L).comp (φ.restrictScalars K),
    isNonDegenerate_trace_comp hφ⟩

/-- The `K`-linear map `a ↦ (b ↦ φ (a * b))` from `A` to `Module.Dual K A`. -/
def symmetricDualMap {K A : Type*} [Field K] [CommRing A] [Algebra K A] (φ : A →ₗ[K] K) :
    A →ₗ[K] Module.Dual K A where
  toFun a :=
    { toFun := fun b => φ (a * b)
      map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
      map_smul' := fun c b => by simp }
  map_add' a₁ a₂ := by
    ext b
    simp [add_mul, map_add]
  map_smul' c a := by
    ext b
    simp

@[simp]
lemma symmetricDualMap_apply {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) (a b : A) : symmetricDualMap φ a b = φ (a * b) := by
  unfold symmetricDualMap; rfl

/-- Proposition 6.5 (`prop:dual_A`): For a finite-dimensional commutative `K`-algebra `A` with
non-degenerate functional `φ : A →ₗ[K] K`, the map `a ↦ (b ↦ φ (a * b))` is a `K`-linear
equivalence `A ≃ₗ[K] Module.Dual K A`. -/
noncomputable def symmetricDualEquiv {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] {φ : A →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ) :
    A ≃ₗ[K] Module.Dual K A :=
  LinearEquiv.ofBijective (symmetricDualMap φ) (by
    have hinj : Function.Injective (symmetricDualMap φ) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      apply (isNonDegenerate_iff_forall_mul.mp hφ) a
      intro b
      exact congrArg (fun f => f b) ha
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj)

@[simp]
lemma symmetricDualEquiv_apply {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] {φ : A →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ) (a b : A) :
    symmetricDualEquiv hφ a b = φ (a * b) := by
  unfold symmetricDualEquiv symmetricDualMap; rfl

/-- The additive character `b ↦ ζ ^ (φ (a * b)).val` on a `ZMod p`-algebra `A`. -/
noncomputable def symmetricAddChar (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (φ : A →ₗ[ZMod p] ZMod p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (a : A) :
    AddChar A ℂ where
  toFun b := ζ ^ (φ (a * b)).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' b₁ b₂ := by rw [mul_add, map_add, pow_zmod_add hζ]

@[simp]
lemma symmetricAddChar_apply (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (φ : A →ₗ[ZMod p] ZMod p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (a b : A) :
    symmetricAddChar p φ ζ hζ a b = ζ ^ (φ (a * b)).val := by
  unfold symmetricAddChar; rfl

lemma symmetricAddChar_add (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] (φ : A →ₗ[ZMod p] ZMod p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (a₁ a₂ : A) :
    symmetricAddChar p φ ζ hζ (a₁ + a₂) =
      symmetricAddChar p φ ζ hζ a₁ * symmetricAddChar p φ ζ hζ a₂ := by
  ext b
  simp only [symmetricAddChar_apply, mul_apply, add_mul, map_add, pow_zmod_add hζ]

/-- Corollary 6.6 (`cor:all_char_A`): For a finite-dimensional `ZMod p`-algebra `A` with
non-degenerate `φ : A →ₗ[ZMod p] ZMod p` and primitive `p`-th root of unity `ζ`, the map
`a ↦ (b ↦ ζ ^ (φ (a * b)).val)` is a bijection `A ≃ AddChar A ℂ`. -/
noncomputable def symmetricAddCharEquiv (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] {φ : A →ₗ[ZMod p] ZMod p}
    (hφ : IsNonDegenerateLinearFunctional φ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    A ≃ AddChar A ℂ :=
  Equiv.ofBijective (symmetricAddChar p φ ζ hζ) (by
    constructor
    · intro a₁ a₂ h
      have hsub : a₁ - a₂ = 0 := by
        apply (isNonDegenerate_iff_forall_mul.mp hφ) (a₁ - a₂)
        intro b
        have hb : symmetricAddChar p φ ζ hζ a₁ b = symmetricAddChar p φ ζ hζ a₂ b :=
          congrArg (fun χ => χ b) h
        simp only [symmetricAddChar_apply] at hb
        have heq : φ (a₁ * b) = φ (a₂ * b) :=
          ZMod.val_injective p (hζ.pow_inj (φ (a₁ * b)).val_lt (φ (a₂ * b)).val_lt hb)
        rw [sub_mul, map_sub, heq, sub_self]
      exact sub_eq_zero.mp hsub
    · intro χ
      have hpow : ∀ b : A, (χ b) ^ p = 1 := by
        intro b
        have hpb : p • b = 0 := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
        rw [← AddChar.map_nsmul_eq_pow, hpb, AddChar.map_zero_eq_one]
      have hex : ∀ b : A, ∃ k : ZMod p, ζ ^ k.val = χ b := by
        intro b
        obtain ⟨k, hk, hzk⟩ := hζ.eq_pow_of_pow_eq_one (hpow b)
        refine ⟨(k : ZMod p), ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
        exact hzk
      choose f hf using hex
      have hf_add : ∀ b₁ b₂ : A, f (b₁ + b₂) = f b₁ + f b₂ := by
        intro b₁ b₂
        have h1 : ζ ^ (f (b₁ + b₂)).val = ζ ^ (f b₁ + f b₂).val := by
          rw [hf (b₁ + b₂), AddChar.map_add_eq_mul, ← hf b₁, ← hf b₂, pow_zmod_add hζ]
        exact ZMod.val_injective p
          (hζ.pow_inj (f (b₁ + b₂)).val_lt (f b₁ + f b₂).val_lt h1)
      have hf_nsmul : ∀ (n : ℕ) (b : A), f (n • b) = (n : ZMod p) * f b := by
        intro n b
        induction n with
        | zero =>
          have h0 : f 0 = 0 := by
            have := hf_add 0 0
            simpa using this
          simp [h0]
        | succ n ih =>
          rw [succ_nsmul, hf_add, ih, Nat.cast_succ, add_mul, one_mul]
      let ψ : Module.Dual (ZMod p) A :=
        { toFun := f
          map_add' := hf_add
          map_smul' := fun c b => by
            have hc : c • b = c.val • b := by
              rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
            rw [hc, hf_nsmul, ZMod.natCast_zmod_val]
            rfl }
      refine ⟨(symmetricDualEquiv hφ).symm ψ, ?_⟩
      ext b
      have hψ : symmetricDualEquiv hφ ((symmetricDualEquiv hφ).symm ψ) b = ψ b :=
        congrArg (fun g => g b) ((symmetricDualEquiv hφ).apply_symm_apply ψ)
      rw [symmetricDualEquiv_apply] at hψ
      rw [symmetricAddChar_apply, hψ]
      exact hf b)

@[simp]
lemma symmetricAddCharEquiv_apply (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] {φ : A →ₗ[ZMod p] ZMod p}
    (hφ : IsNonDegenerateLinearFunctional φ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (a : A) :
    symmetricAddCharEquiv p hφ ζ hζ a = symmetricAddChar p φ ζ hζ a := by
  unfold symmetricAddCharEquiv; rfl

/-- Additive isomorphism `A ≃+ Additive (AddChar A ℂ)` induced by `symmetricAddCharEquiv`
(Corollary 6.6). -/
noncomputable def symmetricAddCharAddEquiv (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] {φ : A →ₗ[ZMod p] ZMod p}
    (hφ : IsNonDegenerateLinearFunctional φ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    A ≃+ Additive (AddChar A ℂ) where
  toEquiv := (symmetricAddCharEquiv p hφ ζ hζ).trans Additive.ofMul
  map_add' a₁ a₂ := by
    change Additive.ofMul (symmetricAddChar p φ ζ hζ (a₁ + a₂)) =
      Additive.ofMul (symmetricAddChar p φ ζ hζ a₁) +
        Additive.ofMul (symmetricAddChar p φ ζ hζ a₂)
    rw [symmetricAddChar_add, ofMul_mul]

end SymmetricAlgebras

section PolyQuotSymmetric

variable {K : Type*} [Field K]

/-- The canonical top-coefficient `K`-linear functional `ψ : PolyQuot f →ₗ[K] K` sending
`mkQ f g ↦ (g %ₘ f).coeff (f.natDegree - 1)` when `f` is monic of positive degree, and `0`
otherwise (Section 6.1). -/
noncomputable def topCoeffFunctional (f : K[X]) : PolyQuot f →ₗ[K] K :=
  let _ := Classical.propDecidable (f.Monic ∧ 0 < f.natDegree)
  if hf : f.Monic ∧ 0 < f.natDegree then
    (Polynomial.lcoeff K (f.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hf.1)
  else
    0

lemma topCoeffFunctional_mkQ {f : K[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) (g : K[X]) :
    topCoeffFunctional f (mkQ f g) = (g %ₘ f).coeff (f.natDegree - 1) := by
  unfold topCoeffFunctional
  dsimp only
  split_ifs with h
  · rw [mkQ_def]
    exact congrArg (fun p : K[X] => p.coeff (f.natDegree - 1)) (AdjoinRoot.modByMonicHom_mk hf g)
  · exact absurd ⟨hf, hdeg⟩ h

lemma topCoeffFunctional_mkQ_of_natDegree_eq_zero {f : K[X]} (hdeg : f.natDegree = 0) (g : K[X]) :
    topCoeffFunctional f (mkQ f g) = 0 := by
  unfold topCoeffFunctional
  dsimp only
  split_ifs with h
  · omega
  · rfl

/-- Proposition 6.7: For a monic polynomial `f`, if `topCoeffFunctional f (h * g) = 0` for all
`h : PolyQuot f`, then `g = 0`. -/
theorem topCoeffFunctional_mul_eq_zero_imp {f : K[X]} (hf : f.Monic) (g : PolyQuot f)
    (hg : ∀ h : PolyQuot f, topCoeffFunctional f (h * g) = 0) : g = 0 := by
  by_cases hdeg : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    obtain ⟨p, rfl⟩ := mkQ_surjective f g
    rw [mkQ_eq_zero_iff, hf1]
    exact one_dvd p
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg
    obtain ⟨p, rfl⟩ := mkQ_surjective f g
    set r : K[X] := p %ₘ f with hr_def
    have hpr : mkQ f p = mkQ f r := by
      rw [mkQ_eq_iff]
      have hdiv : r + f * (p /ₘ f) = p := Polynomial.modByMonic_add_div p f
      refine ⟨p /ₘ f, ?_⟩
      linear_combination -hdiv
    rw [hpr] at hg ⊢
    have hr_deg : r.degree < f.degree := Polynomial.degree_modByMonic_lt p hf
    have hcoeff_ge : ∀ i, f.natDegree ≤ i → r.coeff i = 0 := by
      intro i hi
      by_cases hr0 : r = 0
      · simp [hr0]
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        have hfdeg : f.degree = (f.natDegree : WithBot ℕ) :=
          Polynomial.degree_eq_natDegree hf.ne_zero
        rw [hfdeg] at hr_deg
        exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hi)
    have hzero : ∀ m, m < f.natDegree → ∀ j, f.natDegree - 1 - m ≤ j → r.coeff j = 0 := by
      intro m hm
      induction m with
      | zero =>
        intro j hj
        by_cases hj' : j = f.natDegree - 1
        · subst hj'
          have h0 := hg 1
          rw [one_mul, topCoeffFunctional_mkQ hf hpos,
            (Polynomial.modByMonic_eq_self_iff hf).mpr hr_deg] at h0
          exact h0
        · exact hcoeff_ge j (by omega)
      | succ m ih =>
        intro j hj
        by_cases hj' : j = f.natDegree - 1 - (m + 1)
        · subst hj'
          have hdeg_mul : (X ^ (m + 1) * r).degree < f.degree := by
            rw [Polynomial.degree_eq_natDegree hf.ne_zero]
            refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_
            rw [Polynomial.coeff_X_pow_mul']
            split_ifs with hmk
            · exact ih (by omega) (k - (m + 1)) (by omega)
            · rfl
          have h0 := hg (mkQ f (X ^ (m + 1)))
          rw [← map_mul, topCoeffFunctional_mkQ hf hpos,
            (Polynomial.modByMonic_eq_self_iff hf).mpr hdeg_mul,
            Polynomial.coeff_X_pow_mul'] at h0
          split_ifs at h0 with hle
          · exact h0
          · omega
        · exact ih (by omega) j (by omega)
    have hr0 : r = 0 := by
      ext j
      simp only [Polynomial.coeff_zero]
      exact hzero (f.natDegree - 1) (by omega) j (by omega)
    rw [hr0, map_zero]

/-- Corollary 6.8: For a monic polynomial `f`, `topCoeffFunctional f` is a non-degenerate
`K`-linear functional on `PolyQuot f`. -/
theorem topCoeffFunctional_nonDegenerate {f : K[X]} (hf : f.Monic) :
    IsNonDegenerateLinearFunctional (topCoeffFunctional f) := by
  rw [isNonDegenerate_iff_forall_mul]
  intro a ha
  exact topCoeffFunctional_mul_eq_zero_imp hf a fun h => by rw [mul_comm]; exact ha h

/-- Corollary 6.8: For a monic polynomial `f`, `PolyQuot f` is a symmetric `K`-algebra. -/
theorem polyQuot_isSymmetricFAlgebra {f : K[X]} (hf : f.Monic) :
    IsSymmetricFAlgebra K (PolyQuot f) := by
  refine ⟨?_, topCoeffFunctional f, topCoeffFunctional_nonDegenerate hf⟩
  exact Module.Finite.of_basis (AdjoinRoot.powerBasis hf.ne_zero).basis

/-- Additive character on `PolyQuot f` defined from a `K`-linear functional `φ`, field trace
`Tr_{K / F_p}`, and primitive `p`-th root of unity `ζ` (Proposition 6.9). -/
noncomputable def polyQuotAddChar (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f : K[X]) (φ : PolyQuot f →ₗ[K] K) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (a : PolyQuot f) :
    AddChar (PolyQuot f) ℂ :=
  symmetricAddChar p ((Algebra.trace (ZMod p) K).comp (φ.restrictScalars (ZMod p))) ζ hζ a

@[simp]
lemma polyQuotAddChar_apply (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f : K[X]) (φ : PolyQuot f →ₗ[K] K) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (a b : PolyQuot f) :
    polyQuotAddChar p f φ ζ hζ a b =
      ζ ^ (Algebra.trace (ZMod p) K (φ (a * b))).val := by
  unfold polyQuotAddChar symmetricAddChar; rfl

/-- Proposition 6.9 (`prop:bijection_characters`): For a finite field `K` of characteristic `p`,
monic `f : K[X]`, non-degenerate `φ : PolyQuot f →ₗ[K] K`, and primitive `p`-th root of unity `ζ`,
`a ↦ (b ↦ ζ ^ (Tr(φ(a * b))).val)` is a bijection `PolyQuot f ≃ AddChar (PolyQuot f) ℂ`. -/
noncomputable def polyQuotAddCharEquiv [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : K[X]} (hf : f.Monic) {φ : PolyQuot f →ₗ[K] K}
    (hφ : IsNonDegenerateLinearFunctional φ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    PolyQuot f ≃ AddChar (PolyQuot f) ℂ :=
  let _ : Finite (PolyQuot f) := polyQuot_finite hf.ne_zero
  let _ : FiniteDimensional (ZMod p) (PolyQuot f) := Module.Finite.of_finite
  symmetricAddCharEquiv p (isNonDegenerate_trace_comp hφ) ζ hζ

@[simp]
lemma polyQuotAddCharEquiv_apply [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {f : K[X]} (hf : f.Monic) {φ : PolyQuot f →ₗ[K] K}
    (hφ : IsNonDegenerateLinearFunctional φ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (a : PolyQuot f) :
    polyQuotAddCharEquiv p hf hφ ζ hζ a = polyQuotAddChar p f φ ζ hζ a := by
  unfold polyQuotAddCharEquiv polyQuotAddChar symmetricAddCharEquiv; rfl

/-- Canonical instantiation of Proposition 6.9 using `topCoeffFunctional f`. -/
noncomputable def polyQuotTopCoeffAddCharEquiv [Finite K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) K] {f : K[X]} (hf : f.Monic) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    PolyQuot f ≃ AddChar (PolyQuot f) ℂ :=
  polyQuotAddCharEquiv p hf (topCoeffFunctional_nonDegenerate hf) ζ hζ

/-- Induced linear functional `ψ_g(a) = ψ((f / g) * a)` on `PolyQuot g` for a divisor `g ∣ f`
(Proposition 6.10). -/
noncomputable def inducedFunctional {f g : K[X]} (hgf : g ∣ f) (φ : PolyQuot f →ₗ[K] K) :
    PolyQuot g →ₗ[K] K :=
  let q : K[X] := f / g
  have hfg : g * q = f := by
    obtain ⟨r, rfl⟩ := hgf
    by_cases hg0 : g = 0
    · simp [q, hg0]
    · simp [q, mul_div_cancel_left₀ r hg0]
  let toFun : PolyQuot g → K := fun x =>
    Quotient.liftOn x (fun a => φ (mkQ f (q * a))) (fun a₁ a₂ h => by
      have hdvd : g ∣ a₁ - a₂ := by
        have hmem : a₁ - a₂ ∈ Ideal.span ({g} : Set K[X]) := by
          simpa [Submodule.quotientRel_def] using h
        exact Ideal.mem_span_singleton.mp hmem
      have hsub : mkQ f (q * a₁) = mkQ f (q * a₂) := by
        rw [mkQ_eq_iff, ← mul_sub, ← hfg, mul_comm g q]
        exact mul_dvd_mul_left q hdvd
      rw [hsub])
  have htoFun : ∀ a : K[X], toFun (mkQ g a) = φ (mkQ f (q * a)) := by
    intro a
    rw [mkQ_def]
    rfl
  { toFun := toFun
    map_add' := fun x y => by
      obtain ⟨a, rfl⟩ := mkQ_surjective g x
      obtain ⟨b, rfl⟩ := mkQ_surjective g y
      rw [← map_add, htoFun, htoFun, htoFun, mul_add, map_add, map_add]
    map_smul' := fun c x => by
      obtain ⟨a, rfl⟩ := mkQ_surjective g x
      have hsmul : c • mkQ g a = mkQ g (c • a) := by
        rw [mkQ_def]
        exact (map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({g} : Set K[X]))) c a).symm
      rw [hsmul, htoFun, htoFun, mul_smul_comm]
      have hsmul2 : mkQ f (c • (q * a)) = c • mkQ f (q * a) := by
        rw [mkQ_def]
        exact map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({f} : Set K[X]))) c (q * a)
      rw [hsmul2, map_smul]
      rfl }

@[simp]
lemma inducedFunctional_mkQ {f g : K[X]} (hgf : g ∣ f) (φ : PolyQuot f →ₗ[K] K) (a : K[X]) :
    inducedFunctional hgf φ (mkQ g a) = φ (mkQ f ((f / g) * a)) := by
  unfold inducedFunctional
  dsimp only
  rw [mkQ_def g]
  rfl

/-- Proposition 6.10 (`prop:induced_primitive`): If `φ` is a non-degenerate `K`-linear functional
on `PolyQuot f` and `g ∣ f` with `f, g` monic, then `inducedFunctional hgf φ` is non-degenerate
on `PolyQuot g`. -/
theorem inducedFunctional_nonDegenerate {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hgf : g ∣ f) {φ : PolyQuot f →ₗ[K] K} (hφ : IsNonDegenerateLinearFunctional φ) :
    IsNonDegenerateLinearFunctional (inducedFunctional hgf φ) := by
  set q : K[X] := f / g with hq_def
  have hfg : g * q = f := by
    obtain ⟨r, rfl⟩ := hgf
    rw [hq_def, mul_div_cancel_left₀ r hg.ne_zero]
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfg
    exact hf.ne_zero hfg.symm
  rw [isNonDegenerate_iff_forall_mul] at hφ ⊢
  intro x hx
  obtain ⟨a, rfl⟩ := mkQ_surjective g x
  have h0 : mkQ f (q * a) = 0 := by
    apply hφ (mkQ f (q * a))
    intro y
    obtain ⟨b, rfl⟩ := mkQ_surjective f y
    have hxb := hx (mkQ g b)
    rw [← map_mul, inducedFunctional_mkQ, ← hq_def] at hxb
    rw [← map_mul, mul_assoc]
    exact hxb
  rw [mkQ_eq_zero_iff] at h0
  rw [mkQ_eq_zero_iff]
  rw [← hfg, mul_comm g q] at h0
  exact (mul_dvd_mul_iff_left hqne).mp h0

end PolyQuotSymmetric

end Papers.arxiv_2409_01929
