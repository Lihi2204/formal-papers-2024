module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v3, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.GroupTheory.Finiteness

/-!
# Integral Finite $\mathbb{Z}$-Algebras and Orders in $\mathbb{Q}$-Algebras (`arXiv:2405.07002`)

Formalizes the integral-domain and order foundations from Section 4 of Martin Kreuzer and Florian
Walsh, *Computing the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`):
integral finite $\mathbb{Z}$-algebras (number field orders in characteristic zero and finite fields
in prime characteristic, together with finite generation of their unit groups via Dirichlet's unit
theorem) and the basis characterization of orders in zero-dimensional reduced $\mathbb{Q}$-algebras
via `TauCeti.IntegralOrder.IsOrder`.

## Main declarations

* `Papers.«arxiv-2405.07002».prime_isMaximal_iff_comap_int_ne_bot`,
  `Papers.«arxiv-2405.07002».ratBaseChangeEquivFractionRing`,
  `Papers.«arxiv-2405.07002».ratBaseChangeEquivFractionRing_includeRight`,
  `Papers.«arxiv-2405.07002».numberField_fractionRing_of_finite_int`,
  `Papers.«arxiv-2405.07002».integral_finite_int_algebra_char_zero`,
  `Papers.«arxiv-2405.07002».integral_poly_quotient_char_zero`,
  `Papers.«arxiv-2405.07002».integral_finite_int_algebra_char_prime`,
  `Papers.«arxiv-2405.07002».integral_poly_quotient_char_prime`,
  `Papers.«arxiv-2405.07002».integral_finite_int_algebra_units_fg`: integral finite
  $\mathbb{Z}$-algebras in characteristic zero and prime characteristic, and unconditional finite
  generation of their unit groups.
* `Papers.«arxiv-2405.07002».isOrder_iff_exists_basis`,
  `Papers.«arxiv-2405.07002».rat_baseChange_reduced_artinian_and_order`: equivalence between
  `TauCeti.IntegralOrder.IsOrder` and $\mathbb{Z}$-spans of $\mathbb{Q}$-bases, and Artinian
  reduced base change of reduced torsion-free finite $\mathbb{Z}$-algebras.

## Source correspondence

* `unit_group_paper.tex`, Section 4 (`arXiv:2405.07002`):
  * Remark (`\label{remark:integral}`, lines 617–635): `prime_isMaximal_iff_comap_int_ne_bot`,
    `ratBaseChangeEquivFractionRing`, `numberField_fractionRing_of_finite_int`,
    `integral_finite_int_algebra_char_zero`, `integral_poly_quotient_char_zero`,
    `integral_finite_int_algebra_char_prime`, `integral_poly_quotient_char_prime`,
    `integral_finite_int_algebra_units_fg`.
  * Definition (order in a zero-dimensional reduced $\mathbb{Q}$-algebra, lines 652–660):
    `isOrder_iff_exists_basis`, `rat_baseChange_reduced_artinian_and_order`.

-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped TensorProduct

/-! ### Part 1: Integral finite $\mathbb{Z}$-algebras (`remark:integral`) -/

section IntegralFiniteIntAlgebras

private lemma exists_rat_tensor_eq_inv_tmul {M : Type*} [AddCommGroup M] (z : ℚ ⊗[ℤ] M) :
    ∃ (d : ℤ) (_ : d ≠ 0) (m : M), z = ((d : ℚ)⁻¹) ⊗ₜ[ℤ] m := by
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    refine ⟨(q.den : ℤ), Int.ofNat_ne_zero.mpr q.den_nz, q.num • m, ?_⟩
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
    congr 1
    rw [Int.cast_natCast, mul_comm, ← div_eq_mul_inv]
    exact (Rat.num_div_den q).symm
  | add x y ihx ihy =>
    rcases ihx with ⟨d₁, hd₁, m₁, rfl⟩
    rcases ihy with ⟨d₂, hd₂, m₂, rfl⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • m₁ + d₁ • m₂, ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      zsmul_eq_mul, zsmul_eq_mul]
    have hd₁q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
    have hd₂q : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₂
    have h1 : (d₂ : ℚ) * ((d₁ * d₂ : ℤ) : ℚ)⁻¹ = (d₁ : ℚ)⁻¹ := by push_cast; field_simp
    have h2 : (d₁ : ℚ) * ((d₁ * d₂ : ℤ) : ℚ)⁻¹ = (d₂ : ℚ)⁻¹ := by push_cast; field_simp
    rw [h1, h2]

private lemma exists_mul_eq_nonzero_int_of_isIntegral {R : Type*} [CommRing R] [IsDomain R]
    {b : R} (hb0 : b ≠ 0) (hb : IsIntegral ℤ b) :
    ∃ (c : ℤ) (_ : c ≠ 0) (b' : R), b * b' = (c : R) := by
  classical
  rcases hb with ⟨f, hf_monic, hfb⟩
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  obtain ⟨g, hg, hnotdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  rw [map_zero, sub_zero] at hg hnotdvd
  have hg0 : g ≠ 0 := fun h ↦ hf0 (by rwa [h, mul_zero] at hg)
  have hg_eval : Polynomial.aeval b g = 0 := by
    have hmul : Polynomial.aeval b ((Polynomial.X : Polynomial ℤ) ^ f.rootMultiplicity 0) *
        Polynomial.aeval b g = 0 := by rw [← map_mul, ← hg]; exact hfb
    rw [map_pow, Polynomial.aeval_X] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hb0)
  have hg_coeff0 : g.coeff 0 ≠ 0 := fun h0 ↦ hnotdvd (Polynomial.X_dvd_iff.mpr h0)
  let q : Polynomial ℤ := g.divX
  have hdecomp : Polynomial.C (g.coeff 0) + Polynomial.X * q = g := by
    simpa [q, add_comm] using Polynomial.X_mul_divX_add g
  have hsum : (g.coeff 0 : R) + b * Polynomial.aeval b q = 0 := by
    have h := congrArg (Polynomial.aeval b) hdecomp
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hg_eval] at h
    simpa using h
  refine ⟨-g.coeff 0, neg_ne_zero.mpr hg_coeff0, Polynomial.aeval b q, ?_⟩
  rw [Int.cast_neg]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

private lemma prime_ideal_int_exists_nat_prime {q : Ideal ℤ} [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ q = Ideal.span {(p : ℤ)} := by
  let d : ℤ := Submodule.IsPrincipal.generator q
  have hq_span : q = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator q).symm
  have hd0 : d ≠ 0 := fun h0 ↦ hq (by rw [hq_span, h0, Ideal.span_singleton_eq_bot])
  have hspan_prime : (Ideal.span {d} : Ideal ℤ).IsPrime := hq_span ▸ inferInstance
  have hd_prime : Prime d := (Ideal.span_singleton_prime hd0).mp hspan_prime
  refine ⟨d.natAbs, Int.prime_iff_natAbs_prime.mp hd_prime, ?_⟩
  rw [hq_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs d)

/-- A prime ideal `p` of a finite `ℤ`-algebra `R` is maximal if and only if its contraction
`p ∩ ℤ` is nonzero (`\label{remark:integral}`). -/
theorem prime_isMaximal_iff_comap_int_ne_bot {R : Type*} [CommRing R] [Module.Finite ℤ R]
    (p : Ideal R) [p.IsPrime] :
    p.IsMaximal ↔ p.comap (Int.castRingHom R) ≠ ⊥ := by
  have : Module.Finite ℤ (R ⧸ p) :=
    Module.Finite.of_surjective (Ideal.Quotient.mk p).toIntAlgHom.toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral ℤ (R ⧸ p) := Algebra.IsIntegral.of_finite ℤ (R ⧸ p)
  constructor
  · intro hmax hbot
    have hfield : IsField (R ⧸ p) := (Ideal.Quotient.field p).toIsField
    have hinj : Function.Injective (algebraMap ℤ (R ⧸ p)) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hz' : z ∈ p.comap (Int.castRingHom R) := by
        rw [Ideal.mem_comap, Int.coe_castRingHom]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hz)
      rwa [hbot, Ideal.mem_bot] at hz'
    exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField hinj).mpr hfield)
  · intro hne
    let q : Ideal ℤ := p.comap (Int.castRingHom R)
    have : q.IsPrime := Ideal.IsPrime.comap (Int.castRingHom R)
    obtain ⟨n, hn_prime, hq_eq⟩ := prime_ideal_int_exists_nat_prime (q := q) hne
    have : Fact n.Prime := ⟨hn_prime⟩
    have hn_mem : (n : R) ∈ p := by
      have h1 : (n : ℤ) ∈ q := by rw [hq_eq]; exact Ideal.mem_span_singleton_self (n : ℤ)
      simpa [q] using h1
    have hn_zero : ((n : ℕ) : R ⧸ p) = 0 := by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hn_mem
    have : CharP (R ⧸ p) n := (CharP.charP_iff_prime_eq_zero hn_prime).mpr hn_zero
    let φ : ZMod n →+* R ⧸ p := ZMod.castHom dvd_rfl (R ⧸ p)
    let : Algebra (ZMod n) (R ⧸ p) := φ.toAlgebra
    have : IsScalarTower ℤ (ZMod n) (R ⧸ p) :=
      IsScalarTower.of_algebraMap_eq fun z ↦ by
        change (z : R ⧸ p) = φ (z : ZMod n); rw [map_intCast]
    have : Module.Finite (ZMod n) (R ⧸ p) :=
      Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (R ⧸ p)
    have : IsArtinianRing (R ⧸ p) := IsArtinianRing.of_finite (ZMod n) (R ⧸ p)
    exact Ideal.Quotient.maximal_of_isField p (IsArtinianRing.isField_of_isDomain (R ⧸ p))

private noncomputable def ratBaseChangeToFractionRingHom (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] : (ℚ ⊗[ℤ] R) →+* FractionRing R :=
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let fL : ℚ →ₐ[ℤ] FractionRing R :=
    { algebraMap ℚ (FractionRing R) with
      commutes' := fun z ↦ by
        change algebraMap ℚ (FractionRing R) (z : ℚ) = algebraMap ℤ (FractionRing R) z
        rw [map_intCast, IsScalarTower.algebraMap_apply ℤ R (FractionRing R)]
        change (z : FractionRing R) = algebraMap R (FractionRing R) (z : R)
        rw [map_intCast] }
  let fR : R →ₐ[ℤ] FractionRing R :=
    { algebraMap R (FractionRing R) with
      commutes' := fun z ↦ (IsScalarTower.algebraMap_apply ℤ R (FractionRing R) z).symm }
  (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom

private lemma ratBaseChangeToFractionRingHom_tmul (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [CharZero (FractionRing R)] (q : ℚ) (r : R) :
    ratBaseChangeToFractionRingHom R (q ⊗ₜ[ℤ] r) =
      algebraMap ℚ (FractionRing R) q * algebraMap R (FractionRing R) r := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ q r

/-- For a characteristic-zero integral domain `R` that is finite over `ℤ`, the base change
`ℚ ⊗[ℤ] R` is canonically isomorphic as a ring to `FractionRing R`. -/
noncomputable def ratBaseChangeEquivFractionRing (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] [CharZero R] :
    (ℚ ⊗[ℤ] R) ≃+* FractionRing R := by
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let fwd : (ℚ ⊗[ℤ] R) →+* FractionRing R := ratBaseChangeToFractionRingHom R
  have hfwd_tmul (q : ℚ) (r : R) :
      fwd (q ⊗ₜ[ℤ] r) = algebraMap ℚ (FractionRing R) q * algebraMap R (FractionRing R) r :=
    ratBaseChangeToFractionRingHom_tmul R q r
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rcases exists_rat_tensor_eq_inv_tmul z with ⟨d, hd, r, rfl⟩
    rw [hfwd_tmul] at hz
    have hdK : algebraMap ℚ (FractionRing R) ((d : ℚ)⁻¹) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap ℚ (FractionRing R)).injective]
      exact inv_ne_zero (Int.cast_ne_zero.mpr hd)
    have hr0 : r = 0 := IsFractionRing.injective R (FractionRing R)
      (by rw [(mul_eq_zero.mp hz).resolve_left hdK, map_zero])
    rw [hr0, TensorProduct.tmul_zero]
  have hsurj : Function.Surjective fwd := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨c, hc0, b', hbb'⟩ := exists_mul_eq_nonzero_int_of_isIntegral hb0
      ((Algebra.IsIntegral.of_finite ℤ R).isIntegral b)
    refine ⟨((c : ℚ)⁻¹) ⊗ₜ[ℤ] (a * b'), ?_⟩
    rw [hfwd_tmul]
    have hbK : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0
    have hcK : algebraMap ℚ (FractionRing R) (c : ℚ) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap ℚ (FractionRing R)).injective]
      exact Int.cast_ne_zero.mpr hc0
    have hbb'K : algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) b' =
        algebraMap ℚ (FractionRing R) (c : ℚ) := by
      rw [← map_mul, hbb', map_intCast, map_intCast]
    rw [map_inv₀]
    field_simp [hbK, hcK]
    calc algebraMap R (FractionRing R) (a * b') * algebraMap R (FractionRing R) b
        = algebraMap R (FractionRing R) a *
            (algebraMap R (FractionRing R) b * algebraMap R (FractionRing R) b') := by
          rw [map_mul]; ring
      _ = algebraMap ℚ (FractionRing R) (c : ℚ) * algebraMap R (FractionRing R) a := by
          rw [hbb'K, mul_comm]
  exact RingEquiv.ofBijective fwd ⟨hinj, hsurj⟩

/-- Evaluation of `ratBaseChangeEquivFractionRing` on `1 ⊗ r`. -/
theorem ratBaseChangeEquivFractionRing_includeRight (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] [CharZero R] (r : R) :
    ratBaseChangeEquivFractionRing R
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) r) =
      algebraMap R (FractionRing R) r := by
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  change ratBaseChangeToFractionRingHom R ((1 : ℚ) ⊗ₜ[ℤ] r) = _
  rw [ratBaseChangeToFractionRingHom_tmul, map_one, one_mul]

/-- The fraction field of a characteristic-zero domain finite over `ℤ` is a number field. -/
theorem numberField_fractionRing_of_finite_int (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] [CharZero R] :
    NumberField (FractionRing R) := by
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let e : (ℚ ⊗[ℤ] R) ≃+* FractionRing R := ratBaseChangeEquivFractionRing R
  have he_smul (q : ℚ) (z : ℚ ⊗[ℤ] R) : e (q • z) = q • e z := by
    induction z using TensorProduct.inductionOn with
    | tmul a r =>
      change ratBaseChangeToFractionRingHom R ((q * a) ⊗ₜ[ℤ] r) =
        q • ratBaseChangeToFractionRingHom R (a ⊗ₜ[ℤ] r)
      rw [ratBaseChangeToFractionRingHom_tmul, ratBaseChangeToFractionRingHom_tmul, map_mul,
        Algebra.smul_def, mul_assoc]
    | add x y ihx ihy => rw [smul_add, map_add, ihx, ihy, map_add, smul_add]
  let eLin : (ℚ ⊗[ℤ] R) ≃ₗ[ℚ] FractionRing R := { e.toAddEquiv with map_smul' := he_smul }
  have : FiniteDimensional ℚ (FractionRing R) := eLin.finiteDimensional
  exact ⟨⟩

private lemma includeRight_range_isOrder {R : Type*} [CommRing R] [Module.Finite ℤ R] :
    TauCeti.IntegralOrder.IsOrder ℚ
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).range := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  refine ⟨Module.Finite.of_surjective
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).rangeRestrict.toLinearMap
      (AlgHom.rangeRestrict_surjective _), eq_top_iff.mpr fun z _ ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul q r =>
    have hq : q ⊗ₜ[ℤ] r = q • ((1 : ℚ) ⊗ₜ[ℤ] r) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq]
    exact Submodule.smul_mem _ q (Submodule.subset_span ⟨r, rfl⟩)
  | add x y ihx ihy => exact Submodule.add_mem _ (ihx Submodule.mem_top) (ihy Submodule.mem_top)

/-- Characteristic-zero case of Remark `\label{remark:integral}`(a): if `R` is a
characteristic-zero domain finite over `ℤ`, then `ℚ ⊗[ℤ] R` is a finite-dimensional field over
`ℚ`, `R` embeds into `ℚ ⊗[ℤ] R` as an integral order, `FractionRing R` is a number field, and
`R` is isomorphic to `NumberFieldOrder.ofIsFractionRing R (FractionRing R)`. -/
theorem integral_finite_int_algebra_char_zero (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] [CharZero R] :
    IsField (ℚ ⊗[ℤ] R) ∧
    Module.Finite ℚ (ℚ ⊗[ℤ] R) ∧
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)) ∧
    TauCeti.IntegralOrder.IsOrder ℚ
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).range ∧
    ∃ (_ : NumberField (FractionRing R)),
      Nonempty (R ≃+*
        (TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRing
          R (FractionRing R)).toSubalgebra) := by
  let e : (ℚ ⊗[ℤ] R) ≃+* FractionRing R := ratBaseChangeEquivFractionRing R
  have hField : IsField (ℚ ⊗[ℤ] R) := e.toMulEquiv.isField (Field.toIsField _)
  have hInj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)) := fun r₁ r₂ h ↦
    IsFractionRing.injective R (FractionRing R) (by
      rw [← ratBaseChangeEquivFractionRing_includeRight R r₁,
        ← ratBaseChangeEquivFractionRing_includeRight R r₂, h])
  have hNF : NumberField (FractionRing R) := numberField_fractionRing_of_finite_int R
  exact ⟨hField, inferInstance, hInj, includeRight_range_isOrder, hNF,
    ⟨TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRingEquiv R (FractionRing R)⟩⟩

/-- Polynomial quotient specialization of Remark `\label{remark:integral}`(a): if `p ⊆ ℤ[x₁,…,xₙ]`
is prime with `ℤ[x₁,…,xₙ] ⧸ p` finite over `ℤ` and `p ∩ ℤ = ⊥`, then `ℤ[x₁,…,xₙ] ⧸ p` has
characteristic zero and embeds as an order in the number field `FractionRing (ℤ[x₁,…,xₙ] ⧸ p)`. -/
theorem integral_poly_quotient_char_zero {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℤ)) [p.IsPrime]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ p)]
    (hp : p.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥) :
    CharZero (MvPolynomial (Fin n) ℤ ⧸ p) ∧
    IsField (ℚ ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ p)) ∧
    Module.Finite ℚ (ℚ ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ p)) ∧
    Function.Injective
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := MvPolynomial (Fin n) ℤ ⧸ p)) ∧
    TauCeti.IntegralOrder.IsOrder ℚ
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (B := MvPolynomial (Fin n) ℤ ⧸ p)).range ∧
    ∃ (_ : NumberField (FractionRing (MvPolynomial (Fin n) ℤ ⧸ p))),
      Nonempty ((MvPolynomial (Fin n) ℤ ⧸ p) ≃+*
        (TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRing
          (MvPolynomial (Fin n) ℤ ⧸ p)
          (FractionRing (MvPolynomial (Fin n) ℤ ⧸ p))).toSubalgebra) := by
  have hcz : CharZero (MvPolynomial (Fin n) ℤ ⧸ p) := by
    refine charZero_of_injective_algebraMap (R := ℤ) (A := MvPolynomial (Fin n) ℤ ⧸ p) ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hmem : z ∈ p.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) := by
      rw [Ideal.mem_comap]
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hC : Ideal.Quotient.mk p (MvPolynomial.C z) =
          algebraMap ℤ (MvPolynomial (Fin n) ℤ ⧸ p) z := by simp
      rwa [hC]
    rwa [hp, Ideal.mem_bot] at hmem
  exact ⟨hcz, integral_finite_int_algebra_char_zero (MvPolynomial (Fin n) ℤ ⧸ p)⟩

/-- Prime-characteristic case of Remark `\label{remark:integral}`(b): if `R` is a finite
`ℤ`-algebra domain in which a prime `p` vanishes, then `R` is a finite field with cyclic unit
group and `ZMod p ⊗[ℤ] R ≃+* R`. -/
theorem integral_finite_int_algebra_char_prime (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) :
    Finite R ∧ IsField R ∧ IsCyclic Rˣ ∧ Nonempty ((ZMod p ⊗[ℤ] R) ≃+* R) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  let φ : ZMod p →+* R := ZMod.castHom dvd_rfl R
  let : Algebra (ZMod p) R := φ.toAlgebra
  have : IsScalarTower ℤ (ZMod p) R :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by change (z : R) = φ (z : ZMod p); rw [map_intCast]
  have : Module.Finite (ZMod p) R := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) R
  have hfin : Finite R := Module.finite_of_finite (ZMod p)
  have : IsArtinianRing R := IsArtinianRing.of_finite (ZMod p) R
  have hfield : IsField R := IsArtinianRing.isField_of_isDomain R
  let fL : ZMod p →ₐ[ℤ] R := φ.toIntAlgHom
  let fR : R →ₐ[ℤ] R := AlgHom.id ℤ R
  let fwd : (ZMod p ⊗[ℤ] R) →+* R :=
    (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom
  let bwd : R →+* (ZMod p ⊗[ℤ] R) :=
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ZMod p) (B := R)).toRingHom
  have heq : (ZMod p ⊗[ℤ] R) ≃+* R :=
    RingEquiv.ofRingHom fwd bwd
      (RingHom.ext fun r ↦ by
        change Algebra.TensorProduct.lift fL fR (fun _ _ ↦ Commute.all _ _)
          ((1 : ZMod p) ⊗ₜ[ℤ] r) = r
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl)
      (RingHom.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a r =>
          change (1 : ZMod p) ⊗ₜ[ℤ] (φ a * r) = a ⊗ₜ[ℤ] r
          obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
          rw [map_intCast φ k, ← zsmul_eq_mul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
        | add x y ihx ihy => simp only [map_add, RingHom.id_apply] at ihx ihy ⊢; rw [ihx, ihy])
  exact ⟨hfin, hfield, inferInstance, ⟨heq⟩⟩

/-- Polynomial quotient specialization of Remark `\label{remark:integral}`(b): if `q ⊆ ℤ[x₁,…,xₙ]`
is prime with `ℤ[x₁,…,xₙ] ⧸ q` finite over `ℤ` and `q ∩ ℤ = ⟨p⟩` for a prime `p`, then
`ℤ[x₁,…,xₙ] ⧸ q` is a finite field with cyclic unit group isomorphic to
`ZMod p ⊗[ℤ] (ℤ[x₁,…,xₙ] ⧸ q)`. -/
theorem integral_poly_quotient_char_prime {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℤ)) [q.IsPrime]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ q)] (p : ℕ) [Fact p.Prime]
    (hq : q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) = Ideal.span {(p : ℤ)}) :
    Finite (MvPolynomial (Fin n) ℤ ⧸ q) ∧
    IsField (MvPolynomial (Fin n) ℤ ⧸ q) ∧
    IsCyclic (MvPolynomial (Fin n) ℤ ⧸ q)ˣ ∧
    Nonempty ((ZMod p ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ q)) ≃+* (MvPolynomial (Fin n) ℤ ⧸ q)) := by
  have hp_mem : MvPolynomial.C (p : ℤ) ∈ q := by
    change (p : ℤ) ∈ q.comap (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ)
    rw [hq]; exact Ideal.mem_span_singleton_self (p : ℤ)
  have hp_zero : ((p : ℕ) : MvPolynomial (Fin n) ℤ ⧸ q) = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
  exact integral_finite_int_algebra_char_prime (MvPolynomial (Fin n) ℤ ⧸ q) p hp_zero

/-- Every integral commutative finite `ℤ`-algebra has a finitely generated unit group.
In characteristic zero, `R` embeds as an order in the number field `FractionRing R`, hence `Rˣ`
embeds into `(𝓞 (FractionRing R))ˣ` which is finitely generated by Dirichlet's unit theorem;
in prime characteristic, `R` is a finite field so `Rˣ` is finite. -/
theorem integral_finite_int_algebra_units_fg (R : Type*) [CommRing R] [IsDomain R]
    [Module.Finite ℤ R] : Group.FG Rˣ := by
  rcases CharP.exists R with ⟨p, hp⟩
  rcases CharP.char_is_prime_or_zero R p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    have hp0 : (p : R) = 0 := (CharP.cast_eq_zero_iff R p p).mpr dvd_rfl
    obtain ⟨hfin, _, _, _⟩ := integral_finite_int_algebra_char_prime R p hp0
    have : Finite Rˣ := Finite.of_injective Units.val Units.val_injective
    exact Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  · have : CharZero R := CharP.charP_to_charZero R
    have : NumberField (FractionRing R) := numberField_fractionRing_of_finite_int R
    let O := TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRing R (FractionRing R)
    let eR : R ≃+* O.toRingOfIntegers :=
      (TauCeti.GlobalNumberFields.NumberFieldOrder.ofIsFractionRingEquiv R (FractionRing R)).trans
        O.toRingOfIntegersEquiv.symm
    let φ : Rˣ →* (NumberField.RingOfIntegers (FractionRing R))ˣ :=
      (Units.map O.toRingOfIntegers.val.toMonoidHom).comp (Units.mapEquiv eR.toMulEquiv).toMonoidHom
    have hφ_inj : Function.Injective φ := fun u v huv ↦
      (Units.mapEquiv eR.toMulEquiv).injective (Units.ext (Subtype.ext (congrArg Units.val huv)))
    have : Group.FG (NumberField.RingOfIntegers (FractionRing R))ˣ :=
      Group.fg_iff_monoid_fg.mpr inferInstance
    have : Group.FG φ.range := Subgroup.fg_of_commGroup φ.range
    let eRange : Rˣ ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun u v h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    exact Group.fg_of_surjective (f := eRange.symm.toMonoidHom) eRange.symm.surjective

end IntegralFiniteIntAlgebras

/-! ### Part 2: Orders in zero-dimensional reduced $\mathbb{Q}$-algebras -/

section OrdersInRatAlgebras

/-- A `ℤ`-subalgebra `𝒪` of a `ℚ`-algebra `A` is a `ℤ`-order
(`TauCeti.IntegralOrder.IsOrder ℚ 𝒪`) if and only if it is the `ℤ`-span of a finite `ℚ`-basis of `A`
(matching Definition at lines 656–660 of `arXiv:2405.07002`). -/
theorem isOrder_iff_exists_basis {A : Type*} [CommRing A] [Algebra ℚ A]
    (𝒪 : Subalgebra ℤ A) :
    TauCeti.IntegralOrder.IsOrder ℚ 𝒪 ↔
      ∃ (m : ℕ) (b : Module.Basis (Fin m) ℚ A),
        Submodule.span ℤ (Set.range b) = 𝒪.toSubmodule := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  constructor
  · rintro ⟨hfin, hspan⟩
    have : Module.Finite ℤ 𝒪 := hfin
    have : Module.IsTorsionFree ℤ A := Module.IsTorsionFree.of_smul_eq_zero fun {z x} hzx ↦ by
      by_cases hz : z = 0
      · exact Or.inl hz
      · right
        have h1 : (z : ℚ) • x = 0 := by rwa [Int.cast_smul_eq_zsmul]
        have h2 := congrArg (fun y : A ↦ (z : ℚ)⁻¹ • y) h1
        rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hz), one_smul, smul_zero] at h2
        exact h2
    have : Module.IsTorsionFree ℤ 𝒪 :=
      Module.IsTorsionFree.of_smul_eq_zero fun {z x} hzx ↦
        (smul_eq_zero.mp (congrArg Subtype.val hzx)).imp id Subtype.ext
    have : Module.Free ℤ 𝒪 := Module.free_of_finite_type_torsion_free'
    let ι := Module.Free.ChooseBasisIndex ℤ 𝒪
    let b₀ : Module.Basis (Fin (Fintype.card ι)) ℤ 𝒪 :=
      (Module.Free.chooseBasis ℤ 𝒪).reindex (Fintype.equivFin ι)
    let v : Fin (Fintype.card ι) → A := fun i ↦ (b₀ i : A)
    have hv_spanZ : Submodule.span ℤ (Set.range v) = 𝒪.toSubmodule := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (b₀ i).2) fun x hx ↦ ?_
      have hmem : (⟨x, hx⟩ : 𝒪) ∈ Submodule.span ℤ (Set.range b₀) := by
        rw [b₀.span_eq]; exact Submodule.mem_top
      have hmap := Submodule.apply_mem_span_image_of_mem_span 𝒪.toSubmodule.subtype hmem
      have himg : 𝒪.toSubmodule.subtype '' Set.range b₀ = Set.range v := by
        ext y
        exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
          by rintro ⟨i, rfl⟩; exact ⟨b₀ i, ⟨i, rfl⟩, rfl⟩⟩
      rwa [himg] at hmap
    have hv_spanQ : Submodule.span ℚ (Set.range v) = ⊤ := by
      refine eq_top_iff.mpr ?_
      rw [← hspan, Submodule.span_le]
      intro x hx
      have hxZ : x ∈ Submodule.span ℤ (Set.range v) := hv_spanZ.symm ▸ hx
      suffices h : ∀ y, y ∈ Submodule.span ℤ (Set.range v) → y ∈ Submodule.span ℚ (Set.range v) from
        h x hxZ
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span hz
      | zero => exact Submodule.zero_mem _
      | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul c y _ ihy =>
        rw [← Int.cast_smul_eq_zsmul ℚ c y]
        exact Submodule.smul_mem _ (c : ℚ) ihy
    have hv_linind : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let D : ℕ := ∏ i : Fin (Fintype.card ι), (c i).den
      have hDq0 : (D : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (c i).den_nz)
      let z : Fin (Fintype.card ι) → ℤ := fun i ↦ ((D / (c i).den : ℕ) : ℤ) * (c i).num
      have hzc : ∀ i, (z i : ℚ) = (D : ℚ) * c i := fun i ↦ by
        have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
        simp only [z, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0]
        calc (D : ℚ) / ((c i).den : ℚ) * ((c i).num : ℚ)
            = (D : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
          _ = (D : ℚ) * c i := by rw [Rat.num_div_den]
      have hsum0 : ∑ i, z i • b₀ i = 0 := by
        apply Subtype.ext
        have h1 : (D : ℚ) • (∑ i, c i • v i) = 0 := by rw [hc, smul_zero]
        rw [Finset.smul_sum] at h1
        have h2 : ∑ i, z i • v i = 0 := by
          convert h1 using 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← hzc i, Int.cast_smul_eq_zsmul]
        simpa [v] using h2
      have hz0 := Fintype.linearIndependent_iff.mp b₀.linearIndependent z hsum0
      intro i
      have hmul0 : (D : ℚ) * c i = 0 := by rw [← hzc i, hz0 i, Int.cast_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hDq0
    let b : Module.Basis (Fin (Fintype.card ι)) ℚ A := Module.Basis.mk hv_linind hv_spanQ.ge
    refine ⟨Fintype.card ι, b, ?_⟩
    have hrange : Set.range b = Set.range v := by
      ext x
      exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, by rw [Module.Basis.coe_mk]⟩,
        by rintro ⟨i, rfl⟩; exact ⟨i, by rw [Module.Basis.coe_mk]⟩⟩
    rw [hrange, hv_spanZ]
  · rintro ⟨m, b, hb⟩
    refine ⟨Module.Finite.of_fg (R := ℤ) (M := A) (N := 𝒪.toSubmodule) (by
        rw [← hb]; exact Submodule.fg_span (Set.finite_range b)), eq_top_iff.mpr ?_⟩
    rw [← b.span_eq]
    refine Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ?_
    subst hi
    have hi : b i ∈ Submodule.span ℤ (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rw [hb] at hi
    exact hi

/-- A reduced torsion-free finite `ℤ`-algebra `R` embeds into `ℚ ⊗[ℤ] R` as an integral order in
a reduced Artinian finite-dimensional `ℚ`-algebra. -/
theorem rat_baseChange_reduced_artinian_and_order (R : Type*) [CommRing R] [IsReduced R]
    [Module.IsTorsionFree ℤ R] [Module.Finite ℤ R] :
    Module.Finite ℚ (ℚ ⊗[ℤ] R) ∧
    IsArtinianRing (ℚ ⊗[ℤ] R) ∧
    IsReduced (ℚ ⊗[ℤ] R) ∧
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)) ∧
    TauCeti.IntegralOrder.IsOrder ℚ
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).range := by
  have : Module.Finite ℚ (ℚ ⊗[ℤ] R) := inferInstance
  have hArt : IsArtinianRing (ℚ ⊗[ℤ] R) := IsArtinianRing.of_finite ℚ (ℚ ⊗[ℤ] R)
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ R
  let bQ := b.baseChange ℚ
  have hInj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply b.repr.injective
    ext i
    have hcoeff := congrArg (fun z ↦ bQ.repr z i) hr
    have hbase : bQ.repr ((1 : ℚ) ⊗ₜ[ℤ] r) i = (b.repr r i : ℚ) := by
      have hrepr : (1 : ℚ) ⊗ₜ[ℤ] r = ∑ j, (b.repr r j : ℚ) • bQ j := by
        conv_lhs => rw [← b.sum_repr r]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← TensorProduct.smul_tmul, ← Int.cast_smul_eq_zsmul ℚ, b.baseChange_apply ℚ j,
          TensorProduct.smul_tmul']
      rw [hrepr, map_sum]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    have h0 : (b.repr r i : ℚ) = 0 := by rw [← hbase]; simpa using hcoeff
    simpa using Int.cast_eq_zero.mp h0
  have hRed : IsReduced (ℚ ⊗[ℤ] R) := by
    refine ⟨fun z ⟨k, hzk⟩ ↦ ?_⟩
    rcases exists_rat_tensor_eq_inv_tmul z with ⟨d, hd, r, rfl⟩
    have hpow : ∀ m : ℕ, (((d : ℚ)⁻¹) ⊗ₜ[ℤ] r) ^ m = (((d : ℚ) ^ m)⁻¹) ⊗ₜ[ℤ] (r ^ m) := by
      intro m
      induction m with
      | zero => simp [Algebra.TensorProduct.one_def]
      | succ m ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_inv]
    rw [hpow k] at hzk
    have hscale := congrArg (fun w : ℚ ⊗[ℤ] R ↦ ((d : ℚ) ^ k) • w) hzk
    rw [smul_zero, TensorProduct.smul_tmul', smul_eq_mul,
      mul_inv_cancel₀ (pow_ne_zero k (Int.cast_ne_zero.mpr hd))] at hscale
    have hr0 : r = 0 := IsReduced.eq_zero r ⟨k, hInj (by simpa using hscale)⟩
    rw [hr0, TensorProduct.tmul_zero]
  exact ⟨inferInstance, hArt, hRed, hInj, includeRight_range_isOrder⟩

end OrdersInRatAlgebras

end Papers.arxiv_2405_07002
