module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Polynomial.Content

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial Additive Characters and Multivariate Arithmetic Functions over `F[X]`

This module formalizes the additive character and multivariate arithmetic function foundations over
a finite field `F` from Karthick Babu, Bera, and Sury (arXiv:2403.01914), Section 6.

## Main definitions and results

* `polyModAddChar`, `polyAddChar`: additive characters `E(G, H)` modulo `H` on `F[X]`, together
  with uniqueness (`existsUnique_polyAddChar_eq`) and orthogonality (`sum_polyAddChar_eq`).
* `IsPolyArithFun`, `polyMultivarConv`, `polyMultivarUnit`: multivariate arithmetic functions on
  `F[X]`, convolution invertibility (`polyMultivar_invertible_iff`), and multivariate Möbius
  inversion (`polyMultivar_moebius_inversion`, `polyMultivar_moebius_inversion_iff`).

All proofs use only standard Lean axioms.
-/

public section

open Polynomial
open scoped Polynomial

namespace Polynomial

export PaperLib.Polynomial (polyMoebius)

private noncomputable def modTopCoeffHom {F : Type*} [Field F] {Q : F[X]} (hQ : Q.Monic) :
    (F[X] ⧸ Ideal.span {Q}) →+ F :=
  QuotientAddGroup.lift (Ideal.span {Q}).toAddSubgroup
    { toFun := fun A ↦ (A %ₘ Q).coeff (Q.natDegree - 1)
      map_zero' := by simp
      map_add' := fun A B ↦ by rw [Polynomial.add_modByMonic, Polynomial.coeff_add] }
    (fun A hA ↦ by
      change (A %ₘ Q).coeff (Q.natDegree - 1) = 0
      have hdiv : Q ∣ A := Ideal.mem_span_singleton.mp hA
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hdiv, Polynomial.coeff_zero])

/-- Top-coefficient additive character modulo a monic polynomial `Q : F[X]` (and `1` otherwise). -/
noncomputable def modTopAddChar {F : Type*} [Field F] (Q : F[X]) (ψ : AddChar F ℂ) :
    AddChar (F[X] ⧸ Ideal.span {Q}) ℂ := by
  classical exact if hQ : Q.Monic then ψ.compAddMonoidHom (modTopCoeffHom hQ) else 1

@[simp] private theorem modTopAddChar_one {F : Type*} [Field F] (Q : F[X]) :
    modTopAddChar Q (1 : AddChar F ℂ) = 1 := by
  classical
  unfold modTopAddChar
  split_ifs
  · ext; rfl
  · rfl

private theorem modTopAddChar_mk {F : Type*} [Field F] {Q : F[X]} (hQ : Q.Monic)
    (ψ : AddChar F ℂ) (A : F[X]) :
    modTopAddChar Q ψ (Ideal.Quotient.mk (Ideal.span {Q}) A) =
      ψ ((A %ₘ Q).coeff (Q.natDegree - 1)) := by
  classical
  unfold modTopAddChar
  rw [dite_eq_left hQ]
  rfl

private theorem isPrimitive_modTopAddChar {F : Type*} [Field F] {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (modTopAddChar Q ψ).IsPrimitive := by
  intro a ha hshift
  apply hψ
  ext t
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
  set R := A %ₘ Q
  have hR0 : R ≠ 0 := by
    intro h0
    apply ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mp h0
  have hRdeg : R.natDegree < Q.natDegree := by
    have hdeg := Polynomial.degree_modByMonic_lt A hQ
    rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hQ.ne_zero] at hdeg
    exact Nat.cast_lt.mp hdeg
  set k := Q.natDegree - 1 - R.natDegree
  have hk : R.natDegree + k = Q.natDegree - 1 := by omega
  set B : F[X] := C (t * R.leadingCoeff⁻¹) * X ^ k
  have hcongr := DFunLike.congr_fun hshift (Ideal.Quotient.mk (Ideal.span {Q}) B)
  rw [AddChar.mulShift_apply, one_apply, ← map_mul, modTopAddChar_mk hQ, mul_comm A B] at hcongr
  have hmod1 : (B * A) %ₘ Q = (B * R) %ₘ Q := by
    have hdiff : Q ∣ B * A - B * R := by
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ B
      have hdm := Polynomial.modByMonic_add_div A Q
      exact ⟨A /ₘ Q, by linear_combination hdm.symm⟩
    have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hdiff
    rw [Polynomial.sub_modByMonic, sub_eq_zero] at h0
    exact h0
  have hmod2 : (B * R) %ₘ Q = B * R := by
    by_cases ht : t = 0
    · simp [B, ht]
    · have hc0 : t * R.leadingCoeff⁻¹ ≠ 0 :=
        mul_ne_zero ht (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR0))
      have hB0 : B ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero k X_ne_zero)
      refine Polynomial.modByMonic_eq_self_iff hQ |>.mpr ?_
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hB0 hR0),
        Polynomial.degree_eq_natDegree hQ.ne_zero, Nat.cast_lt,
        Polynomial.natDegree_mul hB0 hR0, Polynomial.natDegree_C_mul hc0,
        Polynomial.natDegree_X_pow]
      omega
  have hcoeff : (B * R).coeff (Q.natDegree - 1) = t := by
    rw [show B * R = C (t * R.leadingCoeff⁻¹) * (X ^ k * R) by ring,
      Polynomial.coeff_C_mul, mul_comm (X ^ k), ← hk, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_natDegree, mul_assoc,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hR0), mul_one]
  rw [hmod1, hmod2, hcoeff] at hcongr
  rw [one_apply]
  exact hcongr

private theorem sum_modTopAddChar_mul {F : Type*} [Field F] [Fintype F]
    {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    [Fintype (F[X] ⧸ Ideal.span {Q})] [DecidableEq (F[X] ⧸ Ideal.span {Q})]
    (a : F[X] ⧸ Ideal.span {Q}) :
    ∑ y : F[X] ⧸ Ideal.span {Q}, modTopAddChar Q ψ (a * y) =
      if a = 0 then (Fintype.card F : ℂ) ^ Q.natDegree else 0 := by
  have hsum := AddChar.sum_mulShift a (isPrimitive_modTopAddChar hQ hd hψ)
  simp_rw [mul_comm a]
  rw [hsum]
  split_ifs with ha
  · have hcard : Fintype.card (F[X] ⧸ Ideal.span {Q}) = Fintype.card F ^ Q.natDegree := by
      rw [← Nat.card_eq_fintype_card,
        PaperLib.Polynomial.natCard_quotient_span_eq_card_pow hQ.ne_zero]
    rw [hcard, Nat.cast_pow]
  · exact Nat.cast_zero

/-- Every finite field admits a nontrivial complex-valued additive character. -/
theorem exists_addChar_complex_ne_one {F : Type*} [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : 1 < Fintype.card (AddChar F ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  exact Fintype.exists_ne_of_one_lt_card hcard 1

end Polynomial

namespace Papers.arxiv_2403_01914

variable {F : Type*} [Field F]

/-! ### Shared algebraic helpers on `F[X]` -/

theorem polyIte_congr {α : Sort*} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (a b : α) : (if p then a else b) = (if q then a else b) := by
  by_cases hq : q <;> simp [h, hq]

private theorem polyDvd_out_mk_sub (H A : F[X]) :
    H ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {H}) A) - A :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))

theorem polyMul_div_cancel_of_dvd {A D : F[X]} (hD : D ∣ A) : D * (A / D) = A := by
  have h := EuclideanDomain.div_add_mod A D
  rwa [EuclideanDomain.mod_eq_zero.mpr hD, add_zero] at h

private theorem polyDiv_mul_cancel_of_dvd {A D : F[X]} (hD : D ∣ A) : A / D * D = A := by
  rw [mul_comm, polyMul_div_cancel_of_dvd hD]

theorem polyDiv_ne_zero_of_dvd {A D : F[X]} (hA : A ≠ 0) (hD : D ∣ A) : A / D ≠ 0 :=
  fun h0 ↦ hA (by
    have := polyMul_div_cancel_of_dvd hD
    rw [h0, mul_zero] at this
    exact this.symm)

theorem polyDiv_dvd_of_dvd {A D : F[X]} (hD : D ∣ A) : A / D ∣ A :=
  ⟨D, (polyDiv_mul_cancel_of_dvd hD).symm⟩

theorem polyDiv_mul_div_of_dvd {A₁ A₂ D₁ D₂ : F[X]} (hD1 : D₁ ≠ 0) (hD2 : D₂ ≠ 0)
    (h1 : D₁ ∣ A₁) (h2 : D₂ ∣ A₂) : (A₁ * A₂) / (D₁ * D₂) = (A₁ / D₁) * (A₂ / D₂) := by
  apply mul_left_cancel₀ (mul_ne_zero hD1 hD2)
  rw [polyMul_div_cancel_of_dvd (mul_dvd_mul h1 h2)]
  calc A₁ * A₂ = (D₁ * (A₁ / D₁)) * (D₂ * (A₂ / D₂)) := by
        rw [polyMul_div_cancel_of_dvd h1, polyMul_div_cancel_of_dvd h2]
    _ = (D₁ * D₂) * ((A₁ / D₁) * (A₂ / D₂)) := by ring

theorem polyDiv_div_of_dvd {H D E : F[X]} (hD : D ∣ H) (hE : E ∣ D) (hD0 : D ≠ 0) :
    H / D = (H / E) / (D / E) := by
  have hE0 : E ≠ 0 := fun h0 ↦ hD0 (zero_dvd_iff.mp (h0 ▸ hE))
  have hKD : D / E ∣ H / E := (mul_dvd_mul_iff_left hE0).mp
    (by rw [polyMul_div_cancel_of_dvd hE, polyMul_div_cancel_of_dvd (dvd_trans hE hD)]; exact hD)
  apply mul_left_cancel₀ hD0; rw [polyMul_div_cancel_of_dvd hD]
  calc H = E * (H / E) := (polyMul_div_cancel_of_dvd (dvd_trans hE hD)).symm
    _ = (E * (D / E)) * ((H / E) / (D / E)) := by rw [mul_assoc, polyMul_div_cancel_of_dvd hKD]
    _ = D * ((H / E) / (D / E)) := by rw [polyMul_div_cancel_of_dvd hE]

theorem polyAssociated_mul_left_cancel {D A B : F[X]} (hD : D ≠ 0)
    (h : Associated (D * A) (D * B)) : Associated A B := by
  obtain ⟨u, hu⟩ := h; exact ⟨u, mul_left_cancel₀ hD (by rw [← mul_assoc, hu])⟩

theorem polyAssociated_div_of_associated {A B D E : F[X]} (hAB : Associated A B)
    (hDE : Associated D E) (hDA : D ∣ A) : Associated (A / D) (B / E) := by
  by_cases hD0 : D = 0
  · subst hD0; obtain rfl := hDE.eq_zero_iff.mp rfl; simp
  · have hEB : E ∣ B := hDE.dvd_iff_dvd_left.mp (hAB.dvd_iff_dvd_right.mp hDA)
    refine polyAssociated_mul_left_cancel hD0 ?_; rw [polyMul_div_cancel_of_dvd hDA]
    exact hAB.trans ((by rw [polyMul_div_cancel_of_dvd hEB] : Associated B (E * (B / E))).trans
      (hDE.symm.mul_right (B / E)))

theorem polyIsCoprime_of_dvd {A B A' B' : F[X]} (h : IsCoprime A B)
    (hA : A' ∣ A) (hB : B' ∣ B) : IsCoprime A' B' := by
  obtain ⟨u, v, huv⟩ := h; obtain ⟨k₁, rfl⟩ := hA; obtain ⟨k₂, rfl⟩ := hB
  exact ⟨u * k₁, v * k₂, by linear_combination huv⟩

private theorem monic_C_inv_mul {H : F[X]} (hH : H ≠ 0) : (C H.leadingCoeff⁻¹ * H).Monic := by
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hH)]

private theorem associated_C_inv_mul {H : F[X]} (hH : H ≠ 0) :
    Associated H (C H.leadingCoeff⁻¹ * H) :=
  (associated_unit_mul_left H _
    (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hH)).isUnit)).symm

private theorem natDegree_C_inv_mul {H : F[X]} (hH : H ≠ 0) :
    (C H.leadingCoeff⁻¹ * H).natDegree = H.natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hH))

theorem polyOne_le_natDegree_of_irreducible {P : F[X]} (hP : Irreducible P) :
    1 ≤ P.natDegree := by
  by_contra h0; exact hP.not_isUnit (isUnit_iff_degree_eq_zero.mpr
    (by rw [degree_eq_natDegree hP.ne_zero, show P.natDegree = 0 by omega]; rfl))

theorem polyNormalize_eq_of_associated [DecidableEq F] {A B : F[X]} (h : Associated A B) :
    normalize A = normalize B := normalize_eq_normalize_iff.mpr h.dvd_dvd

theorem polyGcd_ne_zero_of_left [DecidableEq F] {A B : F[X]} (hA : A ≠ 0) : gcd A B ≠ 0 :=
  fun h0 ↦ hA (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left A B))

theorem polyGcd_ne_zero_of_right [DecidableEq F] {A B : F[X]} (hB : B ≠ 0) : gcd A B ≠ 0 :=
  fun h0 ↦ hB (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right A B))

private theorem polyMonic_gcd_of_ne_zero [DecidableEq F] {A B : F[X]} (h : gcd A B ≠ 0) :
    (gcd A B).Monic := by rw [← normalize_gcd]; exact Polynomial.monic_normalize h

theorem polyNormalize_div_mem_monicDivisors [DecidableEq F] {H D : F[X]} (hH : H ≠ 0)
    (hD : D ∈ monicDivisors H) : normalize (H / D) ∈ monicDivisors H := by
  rw [mem_monicDivisors_of_ne_zero hH] at hD ⊢
  exact ⟨Polynomial.monic_normalize (polyDiv_ne_zero_of_dvd hH hD.2),
    normalize_dvd_iff.mpr (polyDiv_dvd_of_dvd hD.2)⟩

theorem polyNormalize_div_normalize_div [DecidableEq F] {H D : F[X]} (hH : H ≠ 0)
    (hD : D ∈ monicDivisors H) : normalize (H / normalize (H / D)) = D := by
  rw [mem_monicDivisors_of_ne_zero hH] at hD
  have h1 := polyAssociated_div_of_associated Associated.rfl (associated_normalize (H / D)).symm
    (normalize_dvd_iff.mpr (polyDiv_dvd_of_dvd hD.2))
  rw [show H / (H / D) = D from mul_left_cancel₀ (polyDiv_ne_zero_of_dvd hH hD.2) <| by
    rw [polyMul_div_cancel_of_dvd (polyDiv_dvd_of_dvd hD.2),
      polyDiv_mul_cancel_of_dvd hD.2]] at h1
  have hnorm := polyNormalize_eq_of_associated h1; rwa [hD.1.normalize_eq_self] at hnorm

theorem polySum_monicDivisors_compl {M : Type*} [AddCommMonoid M] {H : F[X]} (hH : H ≠ 0)
    (f : F[X] → M) (hf : ∀ A B, Associated A B → f A = f B) :
    ∑ D ∈ monicDivisors H, f (H / D) = ∑ D ∈ monicDivisors H, f D := by
  classical
  refine Finset.sum_nbij (fun D ↦ normalize (H / D))
    (fun D hD ↦ polyNormalize_div_mem_monicDivisors hH hD)
    (fun D₁ hD₁ D₂ hD₂ h ↦ by
      simpa [polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hD₁),
        polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hD₂)] using
        congrArg (fun E ↦ normalize (H / E)) h)
    (fun E hE ↦ ⟨normalize (H / E),
      Finset.mem_coe.mpr (polyNormalize_div_mem_monicDivisors hH (Finset.mem_coe.mp hE)),
      polyNormalize_div_normalize_div hH (Finset.mem_coe.mp hE)⟩)
    (fun D _ ↦ hf _ _ (associated_normalize _))

theorem polyIsCoprime_iff_isUnit_gcd [DecidableEq F] {A B : F[X]} :
    IsCoprime A B ↔ IsUnit (gcd A B) :=
  ⟨fun ⟨a, b, hab⟩ ↦ isUnit_of_dvd_one <| by
      rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left A B) a)
        (dvd_mul_of_dvd_right (gcd_dvd_right A B) b),
   fun hu ↦ EuclideanDomain.gcd_isUnit_iff.mp <| (associated_of_dvd_dvd
      (dvd_gcd (EuclideanDomain.gcd_dvd_left A B) (EuclideanDomain.gcd_dvd_right A B))
      (EuclideanDomain.dvd_gcd (gcd_dvd_left A B) (gcd_dvd_right A B))).isUnit_iff.mpr hu⟩

theorem polyIsCoprime_div_gcd [DecidableEq F] {X Y : F[X]} (hg0 : gcd X Y ≠ 0) :
    IsCoprime (X / gcd X Y) (Y / gcd X Y) := by
  rw [polyIsCoprime_iff_isUnit_gcd]
  have hm := gcd_mul_left' (gcd X Y) (X / gcd X Y) (Y / gcd X Y)
  rw [polyMul_div_cancel_of_dvd (gcd_dvd_left X Y),
    polyMul_div_cancel_of_dvd (gcd_dvd_right X Y)] at hm
  exact associated_one_iff_isUnit.mp
    (polyAssociated_mul_left_cancel hg0 (by simpa using hm : Associated (gcd X Y * 1) _)).symm

theorem polyGcd_eq_of_dvd_sub [DecidableEq F] {A B H : F[X]} (h : H ∣ A - B) :
    gcd A H = gcd B H := by
  have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
    (dvd_gcd (by simpa using dvd_sub (gcd_dvd_left A H) (dvd_trans (gcd_dvd_right A H) h))
      (gcd_dvd_right A H))
    (dvd_gcd (by simpa using dvd_add (dvd_trans (gcd_dvd_right B H) h) (gcd_dvd_left B H))
      (gcd_dvd_right B H)))
  rwa [normalize_gcd, normalize_gcd] at hnorm

theorem polyGcd_mul_right_of_monic_dvd [DecidableEq F] {D H B : F[X]}
    (hDm : D.Monic) (hDH : D ∣ H) (hcop : IsCoprime B (H / D)) : gcd (D * B) H = D := by
  have hnorm := polyNormalize_eq_of_associated ((gcd_mul_left' D B (H / D)).trans
    (associated_mul_unit_right D _ (polyIsCoprime_iff_isUnit_gcd.mp hcop)).symm)
  rwa [normalize_gcd, hDm.normalize_eq_self, polyMul_div_cancel_of_dvd hDH] at hnorm

theorem polyGcd_mul_coprime_associated [DecidableEq F] {G H₁ H₂ : F[X]}
    (hcop : IsCoprime H₁ H₂) : Associated (gcd G (H₁ * H₂)) (gcd G H₁ * gcd G H₂) := by
  have hcop_g := polyIsCoprime_of_dvd hcop (gcd_dvd_right G H₁) (gcd_dvd_right G H₂)
  refine associated_of_dvd_dvd ?_ (dvd_gcd (hcop_g.mul_dvd (gcd_dvd_left _ _) (gcd_dvd_left _ _))
    (mul_dvd_mul (gcd_dvd_right _ _) (gcd_dvd_right _ _)))
  have hlin : ∀ {X Y : F[X]}, ∃ u v : F[X], u * X + v * Y = gcd X Y := fun {X Y} ↦ by
    by_cases hg0 : gcd X Y = 0
    · exact ⟨0, 0, by simp [hg0]⟩
    · obtain ⟨u, v, huv⟩ := polyIsCoprime_div_gcd hg0
      exact ⟨u, v, by
        simpa [add_mul, mul_assoc, polyDiv_mul_cancel_of_dvd (gcd_dvd_left X Y),
          polyDiv_mul_cancel_of_dvd (gcd_dvd_right X Y)] using congrArg (· * gcd X Y) huv⟩
  obtain ⟨u₁, v₁, huv₁⟩ := hlin (X := G) (Y := H₁)
  obtain ⟨u₂, v₂, huv₂⟩ := hlin (X := G) (Y := H₂)
  rw [show gcd G H₁ * gcd G H₂ = u₁ * u₂ * (G * G) + u₁ * v₂ * (G * H₂) +
      v₁ * u₂ * (H₁ * G) + v₁ * v₂ * (H₁ * H₂) by rw [← huv₁, ← huv₂]; ring]
  have hG : gcd G (H₁ * H₂) ∣ G := gcd_dvd_left _ _
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hG _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hG _) _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hG _) _))
    (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)

theorem polyExists_C_mul_eq_of_associated {A B : F[X]} (h : Associated A B) :
    ∃ c : Fˣ, C (c : F) * A = B := by
  obtain ⟨u, rfl⟩ := h; have hu := natDegree_eq_zero_of_isUnit u.isUnit
  exact ⟨Units.mk0 ((u : F[X]).coeff 0)
    (fun h0 ↦ u.ne_zero (by rw [eq_C_of_natDegree_eq_zero hu, h0, map_zero])), by
    rw [Units.val_mk0, ← eq_C_of_natDegree_eq_zero hu, mul_comm]⟩

private theorem C_mul_div_of_dvd {c : F} {H D : F[X]} (hD : D ∣ H) :
    (C c * H) / D = C c * (H / D) := by
  by_cases hD0 : D = 0
  · subst hD0; simp
  · exact mul_left_cancel₀ hD0 (by
      rw [polyMul_div_cancel_of_dvd (dvd_mul_of_dvd_right hD _), mul_left_comm,
        polyMul_div_cancel_of_dvd hD])

theorem polySubsingleton_quotient_span_of_isUnit {H : F[X]} (hu : IsUnit H) :
    Subsingleton (F[X] ⧸ Ideal.span {H}) := ⟨fun x y ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, Ideal.span_singleton_eq_top.mpr hu]; trivial⟩

/-- Multiplication-by-`D` map `F[X] / (H / D) → F[X] / (H)` sending `y` to `D * y.out mod H`. -/
noncomputable def polyMulQuotMap (H D : F[X]) :
    F[X] ⧸ Ideal.span {H / D} → F[X] ⧸ Ideal.span {H} :=
  fun y ↦ Ideal.Quotient.mk (Ideal.span {H}) (D * Quotient.out y)

/-- Definitional unfolding of `polyMulQuotMap`. -/
theorem polyMulQuotMap_def (H D : F[X]) (y : F[X] ⧸ Ideal.span {H / D}) :
    polyMulQuotMap H D y = Ideal.Quotient.mk (Ideal.span {H}) (D * Quotient.out y) := by rfl

theorem polyDvd_out_mulQuotMap {H D : F[X]} (hDH : D ∣ H) (y : F[X] ⧸ Ideal.span {H / D}) :
    D ∣ Quotient.out (polyMulQuotMap H D y) := by
  rw [polyMulQuotMap_def]
  have h2 := dvd_add (dvd_trans hDH (polyDvd_out_mk_sub H (D * Quotient.out y)))
    (dvd_mul_right D (Quotient.out y))
  rwa [sub_add_cancel] at h2

theorem polyMulQuotMap_injective {H D : F[X]} (hD0 : D ≠ 0) (hDH : D ∣ H) :
    Function.Injective (polyMulQuotMap H D) := fun y₁ y₂ hgy ↦ by
  rw [← Ideal.Quotient.mk_out y₁, ← Ideal.Quotient.mk_out y₂]
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left hD0).mp ?_))
  rw [polyMul_div_cancel_of_dvd hDH, mul_sub]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hgy)

theorem polyExists_mulQuotMap_of_dvd {H D : F[X]} (hDH : D ∣ H)
    {x : F[X] ⧸ Ideal.span {H}} (hx : D ∣ Quotient.out x) :
    polyMulQuotMap H D (Ideal.Quotient.mk (Ideal.span {H / D}) (Quotient.out x / D)) = x := by
  have h1 := mul_dvd_mul_left D (polyDvd_out_mk_sub (H / D) (Quotient.out x / D))
  rw [polyMul_div_cancel_of_dvd hDH, mul_sub, polyMul_div_cancel_of_dvd hx] at h1
  rw [polyMulQuotMap_def]; conv_rhs => rw [← Ideal.Quotient.mk_out x]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h1)

/-- Shared double-sum swap over multivariate monic divisors `E ∣ D ∣ H` vs `E ∣ H, K ∣ H / E`. -/
private theorem sum_piFinset_monicDivisors_swap {M : Type*} [AddCommMonoid M] {n : ℕ}
    {H : Fin n → F[X]} (hH : ∀ i, H i ≠ 0)
    (F₁ F₂ : (Fin n → F[X]) → (Fin n → F[X]) → M)
    (hF : ∀ D E, (∀ i, D i ∈ monicDivisors (H i)) → (∀ i, E i ∈ monicDivisors (D i)) →
      F₁ D E = F₂ E (fun i ↦ D i / E i)) :
    ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
        ∑ E ∈ Fintype.piFinset (fun i ↦ monicDivisors (D i)), F₁ D E =
      ∑ E ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
        ∑ K ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i / E i)), F₂ E K := by
  rw [← Finset.sum_sigma (s := Fintype.piFinset (fun i ↦ monicDivisors (H i)))
      (t := fun D ↦ Fintype.piFinset (fun i ↦ monicDivisors (D i))) (f := fun p ↦ F₁ p.1 p.2),
    ← Finset.sum_sigma (s := Fintype.piFinset (fun i ↦ monicDivisors (H i)))
      (t := fun E ↦ Fintype.piFinset (fun i ↦ monicDivisors (H i / E i)))
      (f := fun q ↦ F₂ q.1 q.2)]
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, fun i ↦ p.1 i / p.2 i⟩)
      (fun ⟨D, E⟩ hp ↦ by
        simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
        have hDi := fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mp (hp.1 i)
        have hEi := fun i ↦ (mem_monicDivisors_of_ne_zero (hDi i).1.ne_zero).mp (hp.2 i)
        refine ⟨fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mpr
          ⟨(hEi i).1, dvd_trans (hEi i).2 (hDi i).2⟩, fun i ↦ ?_⟩
        have hEH : E i ∣ H i := dvd_trans (hEi i).2 (hDi i).2
        refine (mem_monicDivisors_of_ne_zero (polyDiv_ne_zero_of_dvd (hH i) hEH)).mpr
          ⟨by have hlc : (E i * (D i / E i)).leadingCoeff = 1 := by
                rw [polyMul_div_cancel_of_dvd (hEi i).2]; exact (hDi i).1.leadingCoeff
              rwa [leadingCoeff_mul, (hEi i).1.leadingCoeff, one_mul] at hlc,
           (mul_dvd_mul_iff_left (hEi i).1.ne_zero).mp
            (by rw [polyMul_div_cancel_of_dvd (hEi i).2, polyMul_div_cancel_of_dvd hEH]
                exact (hDi i).2)⟩)
      (fun ⟨D₁, E₁⟩ hp₁ ⟨D₂, E₂⟩ hp₂ heq ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, hdiv⟩ := heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset] at hp₁ hp₂
        have hD : D₁ = D₂ := funext fun i ↦ by
          have hE1 := ((mem_monicDivisors_of_ne_zero
            ((mem_monicDivisors_of_ne_zero (hH i)).mp (hp₁.1 i)).1.ne_zero).mp (hp₁.2 i)).2
          have hE2 := ((mem_monicDivisors_of_ne_zero
            ((mem_monicDivisors_of_ne_zero (hH i)).mp (hp₂.1 i)).1.ne_zero).mp (hp₂.2 i)).2
          rw [← polyMul_div_cancel_of_dvd hE1, ← polyMul_div_cancel_of_dvd hE2, congrFun hdiv i]
        subst hD; rfl)
      (fun ⟨E, K⟩ hq ↦ by
        simp only [Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset] at hq
        have hEi := fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mp (hq.1 i)
        have hKi := fun i ↦ (mem_monicDivisors_of_ne_zero
          (polyDiv_ne_zero_of_dvd (hH i) (hEi i).2)).mp (hq.2 i)
        exact ⟨⟨fun i ↦ E i * K i, E⟩,
          by simp only [Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset]
             exact ⟨fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mpr ⟨(hEi i).1.mul (hKi i).1,
                 by rw [← polyMul_div_cancel_of_dvd (hEi i).2]
                    exact mul_dvd_mul_left (E i) (hKi i).2⟩,
               fun i ↦ (mem_monicDivisors_of_ne_zero ((hEi i).1.mul (hKi i).1).ne_zero).mpr
                 ⟨(hEi i).1, dvd_mul_right _ _⟩⟩,
          by simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
             exact funext fun i ↦ mul_left_cancel₀ (hEi i).1.ne_zero
               (polyMul_div_cancel_of_dvd (dvd_mul_right (E i) (K i)))⟩)
      (fun ⟨D, E⟩ hp ↦ by
        simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp; exact hF D E hp.1 hp.2)

/-! ### 1. Additive characters modulo `H` (`E(G, H)`) -/

/-- The canonical additive character modulo `H : F[X]`, obtained by transporting
`Polynomial.modTopAddChar (C H.leadingCoeff⁻¹ * H) ψ` along the quotient isomorphism for `H ≠ 0`,
and `1` for `H = 0`. -/
noncomputable def polyModAddChar (H : F[X]) (ψ : AddChar F ℂ) :
    AddChar (F[X] ⧸ Ideal.span {H}) ℂ := by
  classical
  exact if hH : H ≠ 0 then
    (Polynomial.modTopAddChar (C H.leadingCoeff⁻¹ * H) ψ).compAddMonoidHom
      (Ideal.quotEquivOfEq (Ideal.span_singleton_eq_span_singleton.mpr
        (associated_unit_mul_left H _
          (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hH)).isUnit)).symm)).toAddMonoidHom
  else 1

/-- Definitional unfolding of `polyModAddChar`. -/
theorem polyModAddChar_def (H : F[X]) (ψ : AddChar F ℂ) [Decidable (H ≠ 0)] :
    polyModAddChar H ψ = if hH : H ≠ 0 then
      (Polynomial.modTopAddChar (C H.leadingCoeff⁻¹ * H) ψ).compAddMonoidHom
        (Ideal.quotEquivOfEq (Ideal.span_singleton_eq_span_singleton.mpr
          (associated_unit_mul_left H _
            (isUnit_C.mpr
              (inv_ne_zero (leadingCoeff_ne_zero.mpr hH)).isUnit)).symm)).toAddMonoidHom
    else 1 := by unfold polyModAddChar; split_ifs <;> rfl

@[simp] theorem polyModAddChar_zero (ψ : AddChar F ℂ) : polyModAddChar (0 : F[X]) ψ = 1 := by
  classical rw [polyModAddChar_def, dite_eq_right (not_not.mpr rfl)]

@[simp] theorem polyModAddChar_one_char (H : F[X]) : polyModAddChar H (1 : AddChar F ℂ) = 1 := by
  classical rw [polyModAddChar_def]; split_ifs; · ext; simp
  · rfl

/-- Evaluation of `polyModAddChar H ψ` on a coset `A mod H` for nonzero `H`. -/
theorem polyModAddChar_mk {H : F[X]} (hH : H ≠ 0) (ψ : AddChar F ℂ) (A : F[X]) :
    polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A) =
      ψ ((A %ₘ (C H.leadingCoeff⁻¹ * H)).coeff (H.natDegree - 1)) := by
  classical
  rw [polyModAddChar_def, dite_eq_left hH]
  change Polynomial.modTopAddChar (C H.leadingCoeff⁻¹ * H) ψ
    (Ideal.Quotient.mk (Ideal.span {C H.leadingCoeff⁻¹ * H}) A) = _
  rw [Polynomial.modTopAddChar_mk (monic_C_inv_mul hH), natDegree_C_inv_mul hH]

/-- `polyModAddChar H ψ` is primitive for every non-constant `H` and nontrivial `ψ`. -/
theorem isPrimitive_polyModAddChar {H : F[X]} (hd : 1 ≤ H.natDegree)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : (polyModAddChar H ψ).IsPrimitive := by
  classical
  have hH : H ≠ 0 := fun h0 ↦ by subst h0; simp at hd
  let e := Ideal.quotEquivOfEq
    (Ideal.span_singleton_eq_span_singleton.mpr (associated_C_inv_mul hH))
  intro x hx hshift
  refine Polynomial.isPrimitive_modTopAddChar (monic_C_inv_mul hH)
    (by rwa [natDegree_C_inv_mul hH]) hψ (a := e x)
    (fun h0 ↦ hx (e.injective (by simpa using h0))) ?_
  ext y; obtain ⟨z, rfl⟩ := e.surjective y
  have hcongr := DFunLike.congr_fun hshift z
  rw [AddChar.mulShift_apply, one_apply, polyModAddChar_def, dite_eq_left hH] at hcongr
  rw [AddChar.mulShift_apply, one_apply]; simpa [e, map_mul] using hcongr

/-- The polynomial additive character `E(G, H)(A)` modulo `H` associated to `ψ : AddChar F ℂ`. -/
noncomputable def polyAddChar (ψ : AddChar F ℂ) (G H A : F[X]) : ℂ :=
  polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (G * A))

/-- Definitional unfolding of `polyAddChar`. -/
theorem polyAddChar_def (ψ : AddChar F ℂ) (G H A : F[X]) :
    polyAddChar ψ G H A =
      polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (G * A)) := by rfl

@[simp] theorem polyAddChar_zero_right (ψ : AddChar F ℂ) (G H : F[X]) :
    polyAddChar ψ G H 0 = 1 := by
  rw [polyAddChar_def, mul_zero, map_zero, AddChar.map_zero_eq_one]

@[simp] theorem polyAddChar_zero_left (ψ : AddChar F ℂ) (H A : F[X]) :
    polyAddChar ψ 0 H A = 1 := by
  rw [polyAddChar_def, zero_mul, map_zero, AddChar.map_zero_eq_one]

theorem polyAddChar_add_right (ψ : AddChar F ℂ) (G H A B : F[X]) :
    polyAddChar ψ G H (A + B) = polyAddChar ψ G H A * polyAddChar ψ G H B := by
  rw [polyAddChar_def, mul_add, map_add, AddChar.map_add_eq_mul,
    ← polyAddChar_def, ← polyAddChar_def]

theorem polyAddChar_symm (ψ : AddChar F ℂ) (G H A : F[X]) :
    polyAddChar ψ G H A = polyAddChar ψ A H G := by rw [polyAddChar_def, polyAddChar_def, mul_comm]

theorem polyAddChar_congr_right (ψ : AddChar F ℂ) (G H : F[X]) {A B : F[X]} (h : H ∣ A - B) :
    polyAddChar ψ G H A = polyAddChar ψ G H B := by
  rw [polyAddChar_def, polyAddChar_def]; congr 1; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simpa [mul_sub] using dvd_mul_of_dvd_right h G

theorem polyAddChar_of_dvd_right (ψ : AddChar F ℂ) (G H : F[X]) {A : F[X]} (h : H ∣ A) :
    polyAddChar ψ G H A = 1 := by
  rw [polyAddChar_congr_right ψ G H (by simpa using h : H ∣ A - 0), polyAddChar_zero_right]

theorem polyAddChar_neg_right (ψ : AddChar F ℂ) (G H A : F[X]) :
    polyAddChar ψ G H (-A) = polyAddChar ψ (-G) H A := by
  rw [polyAddChar_def, polyAddChar_def, mul_neg, neg_mul]

theorem polyAddChar_associated_mod (ψ : AddChar F ℂ) (G A : F[X]) {H₁ H₂ : F[X]}
    (h : Associated H₁ H₂) : polyAddChar ψ G H₁ A = polyAddChar ψ G H₂ A := by
  by_cases h1 : H₁ = 0
  · subst h1; obtain rfl := h.eq_zero_iff.mp rfl; rfl
  · have h2 : H₂ ≠ 0 := mt h.eq_zero_iff.mpr h1
    rw [polyAddChar_def, polyAddChar_def, polyModAddChar_mk h1, polyModAddChar_mk h2,
      Polynomial.eq_of_monic_of_associated (monic_C_inv_mul h1) (monic_C_inv_mul h2)
        ((associated_C_inv_mul h1).symm.trans (h.trans (associated_C_inv_mul h2)))]
    obtain ⟨c, rfl⟩ := polyExists_C_mul_eq_of_associated h
    rw [natDegree_C_mul c.ne_zero]

/-- Key scaling identity: for `H ≠ 0` and monic `D ∣ H`, `E(G, H)(D * A) = E(G, H / D)(A)`. -/
theorem polyAddChar_mul_dvd (ψ : AddChar F ℂ) (G : F[X]) {H D : F[X]} (hH : H ≠ 0)
    (hDm : D.Monic) (hDH : D ∣ H) (A : F[X]) :
    polyAddChar ψ G H (D * A) = polyAddChar ψ G (H / D) A := by
  have hq0 : H / D ≠ 0 := polyDiv_ne_zero_of_dvd hH hDH
  rw [polyAddChar_def, polyAddChar_def, polyModAddChar_mk hH, polyModAddChar_mk hq0]
  set Q : F[X] := C (H / D).leadingCoeff⁻¹ * (H / D)
  have hQm : Q.Monic := monic_C_inv_mul hq0
  have hnormH : C H.leadingCoeff⁻¹ * H = D * Q :=
    Polynomial.eq_of_monic_of_associated (monic_C_inv_mul hH) (hDm.mul hQm)
      ((associated_C_inv_mul hH).symm.trans
        (by rw [← polyMul_div_cancel_of_dvd hDH]; exact (associated_C_inv_mul hq0).mul_left D))
  have hdegH : H.natDegree = D.natDegree + (H / D).natDegree := by
    rw [← natDegree_C_inv_mul hH, hnormH, natDegree_mul hDm.ne_zero hQm.ne_zero,
      natDegree_C_inv_mul hq0]
  set P : F[X] := G * A
  rw [show G * (D * A) = D * P by ring, hnormH]
  by_cases hQdeg : (H / D).natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hQm (by rwa [natDegree_C_inv_mul hq0]), mul_one,
      (modByMonic_eq_zero_iff_dvd hDm).mpr (dvd_mul_right D P), modByMonic_one, coeff_zero,
      coeff_zero]
  · have hQpos : 1 ≤ Q.natDegree := by rw [natDegree_C_inv_mul hq0]; omega
    set r : F[X] := P %ₘ Q
    have hmod_mul : (D * P) %ₘ (D * Q) = D * r := by
      have hlt : (D * r).degree < (D * Q).degree := by
        by_cases hr0 : r = 0
        · rw [hr0, mul_zero, degree_zero, degree_eq_natDegree (hDm.mul hQm).ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_mul]
          exact WithBot.add_lt_add_left (degree_ne_bot.mpr hDm.ne_zero) (degree_modByMonic_lt P hQm)
      conv_lhs => rw [← modByMonic_add_div P Q, mul_add, ← mul_assoc]
      rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd (hDm.mul hQm)).mpr (dvd_mul_right _ _),
        add_zero, (modByMonic_eq_self_iff (hDm.mul hQm)).mpr hlt]
    rw [hmod_mul, hdegH, ← natDegree_C_inv_mul hq0,
      show D.natDegree + Q.natDegree - 1 = D.natDegree + (Q.natDegree - 1) by omega, coeff_mul,
      Finset.sum_eq_single (D.natDegree, Q.natDegree - 1)]
    · rw [← leadingCoeff, hDm.leadingCoeff, one_mul]
    · intro x hx hne
      have hxsum : x.1 + x.2 = D.natDegree + (Q.natDegree - 1) := Finset.mem_antidiagonal.mp hx
      by_cases h1 : D.natDegree < x.1
      · rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · have h2 : Q.natDegree ≤ x.2 := by
          have : x.1 ≠ D.natDegree := fun heq ↦ hne (Prod.ext heq (by omega)); omega
        rw [show r.coeff x.2 = 0 from by
          by_cases hrz : r = 0; · simp [hrz]
          · exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt P hQm).trans_le
              (by rw [degree_eq_natDegree hQm.ne_zero]; exact Nat.cast_le.mpr h2)), mul_zero]
    · intro hnot; exact (hnot (by simp)).elim

/-- **Lemma 6.1** (Lemma 2.1 of Zheng [ZZ18]): every additive character modulo a non-constant
polynomial `H` has the form `E(G, H)` for a unique polynomial `G` with `deg G < deg H`. -/
theorem existsUnique_polyAddChar_eq [Finite F] {H : F[X]} (hd : 1 ≤ H.natDegree)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : AddChar (F[X] ⧸ Ideal.span {H}) ℂ) :
    ∃! G : F[X], G.degree < H.degree ∧
      ∀ A : F[X], χ (Ideal.Quotient.mk (Ideal.span {H}) A) = polyAddChar ψ G H A := by
  have hH : H ≠ 0 := fun h0 ↦ by subst h0; simp at hd
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  let φ : (F[X] ⧸ Ideal.span {H}) → AddChar (F[X] ⧸ Ideal.span {H}) ℂ :=
    fun x ↦ (polyModAddChar H ψ).mulShift x
  have hinj : Function.Injective φ := fun x₁ x₂ h ↦ by
    by_contra hne
    refine isPrimitive_polyModAddChar hd hψ (sub_ne_zero.mpr hne) ?_
    ext y; have h12 := DFunLike.congr_fun h y
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply] at h12
    have hne0 : polyModAddChar H ψ (x₂ * y) ≠ 0 := fun h0 ↦ one_ne_zero <| by
      rw [← AddChar.map_zero_eq_one (ψ := polyModAddChar H ψ), ← add_neg_cancel (x₂ * y),
        AddChar.map_add_eq_mul, h0, zero_mul]
    rw [AddChar.mulShift_apply, one_apply, sub_mul, AddChar.map_sub_eq_div, h12, div_self hne0]
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, (AddChar.card_eq).symm⟩).2 χ
  set H₀ : F[X] := C H.leadingCoeff⁻¹ * H
  have hH0m : H₀.Monic := monic_C_inv_mul hH
  set G : F[X] := Quotient.out x %ₘ H₀
  have hGdeg : G.degree < H.degree := by
    rw [degree_eq_natDegree hH, ← natDegree_C_inv_mul hH, ← degree_eq_natDegree hH0m.ne_zero]
    exact degree_modByMonic_lt _ hH0m
  have hGmk : Ideal.Quotient.mk (Ideal.span {H}) G = x := by
    rw [← Ideal.Quotient.mk_out x, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine (associated_C_inv_mul hH).dvd_iff_dvd_left.mpr ⟨-(Quotient.out x /ₘ H₀), ?_⟩
    have := modByMonic_add_div (Quotient.out x) H₀; linear_combination this
  refine ⟨G, ⟨hGdeg, fun A ↦ by
    rw [← hx, polyAddChar_def, map_mul, hGmk]; dsimp only [φ]
    rw [AddChar.mulShift_apply, mul_comm]⟩, fun G' ⟨hG'deg, hG'eq⟩ ↦ ?_⟩
  have hφeq : φ (Ideal.Quotient.mk (Ideal.span {H}) G') =
      φ (Ideal.Quotient.mk (Ideal.span {H}) G) := by
    ext y; obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective y; dsimp only [φ]
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, ← map_mul (Ideal.Quotient.mk _),
      ← polyAddChar_def, ← hG'eq A, ← hx]; dsimp only [φ]
    rw [AddChar.mulShift_apply, hGmk, mul_comm]
  by_contra hne
  exact not_lt_of_ge (degree_le_of_dvd
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hinj hφeq))) (sub_ne_zero.mpr hne))
    ((degree_sub_le G' G).trans_lt (max_lt hG'deg hGdeg))

/-- **Lemma 6.2** (Lemma 2.3 of Zheng [ZZ18]): orthogonality relation for additive characters
modulo `H`. -/
theorem sum_polyAddChar_eq [Finite F] {H : F[X]} (hH : H ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (A : F[X]) [Decidable (H ∣ A)] :
    ∑ᶠ x : F[X] ⧸ Ideal.span {H},
        polyModAddChar H ψ (x * Ideal.Quotient.mk (Ideal.span {H}) A) =
      if H ∣ A then (Polynomial.polyNorm H : ℂ) else 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  by_cases hdeg : H.natDegree = 0
  · have hu : IsUnit H :=
      isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hH, hdeg]; rfl)
    have _ := polySubsingleton_quotient_span_of_isUnit hu
    let _ : Unique (F[X] ⧸ Ideal.span {H}) := Unique.mk' _
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hu.dvd).elim), Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (_ * _) 0, AddChar.map_zero_eq_one, polyNorm_of_ne_zero hH, hdeg,
      pow_zero, Nat.cast_one]
  · set H₀ : F[X] := C H.leadingCoeff⁻¹ * H
    have hH0m : H₀.Monic := monic_C_inv_mul hH
    let e := Ideal.quotEquivOfEq
      (Ideal.span_singleton_eq_span_singleton.mpr (associated_C_inv_mul hH))
    have _ := PaperLib.Polynomial.finite_quotient_span hH0m.ne_zero
    let _ : Fintype (F[X] ⧸ Ideal.span {H₀}) := Fintype.ofFinite _
    rw [Fintype.sum_equiv e.toEquiv _ (fun y ↦
        Polynomial.modTopAddChar H₀ ψ (Ideal.Quotient.mk (Ideal.span {H₀}) A * y)) fun x ↦ by
        rw [polyModAddChar_def, dite_eq_left hH]
        change Polynomial.modTopAddChar H₀ ψ (e (x * Ideal.Quotient.mk (Ideal.span {H}) A)) = _
        rw [map_mul, mul_comm]; rfl,
      Polynomial.sum_modTopAddChar_mul hH0m
        (by rw [natDegree_C_inv_mul hH]; exact Nat.one_le_iff_ne_zero.mpr hdeg) hψ,
      polyIte_congr (show Ideal.Quotient.mk (Ideal.span {H₀}) A = 0 ↔ H ∣ A by
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
          (associated_C_inv_mul hH).dvd_iff_dvd_left]) ((Fintype.card F : ℂ) ^ H₀.natDegree) 0,
      polyNorm_of_ne_zero hH, natDegree_C_inv_mul hH, Nat.card_eq_fintype_card, Nat.cast_pow]

/-! ### 2. Multivariate arithmetic functions `𝔉_n`, Lemma 6.3, and Lemma 6.4 (`IMF`) -/

/-- A function `f : (Fin n → F[X]) → ℂ` is a multivariate arithmetic function on `F[X]`
(in `𝔉_n`) if it is invariant under scaling each variable by units of `F` and vanishes whenever
any argument is `0`. -/
def IsPolyArithFun {n : ℕ} (f : (Fin n → F[X]) → ℂ) : Prop :=
  (∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), f (fun i ↦ C (c i : F) * A i) = f A) ∧
    (∀ A, (∃ i, A i = 0) → f A = 0)

/-- Definitional unfolding of `IsPolyArithFun`. -/
theorem isPolyArithFun_def {n : ℕ} (f : (Fin n → F[X]) → ℂ) :
    IsPolyArithFun f =
      ((∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), f (fun i ↦ C (c i : F) * A i) = f A) ∧
        (∀ A, (∃ i, A i = 0) → f A = 0)) := by rfl

@[simp] theorem isPolyArithFun_iff {n : ℕ} {f : (Fin n → F[X]) → ℂ} :
    IsPolyArithFun f ↔
      (∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), f (fun i ↦ C (c i : F) * A i) = f A) ∧
        (∀ A, (∃ i, A i = 0) → f A = 0) := by rfl

/-- Unit-invariant functions agree on coordinatewise associated tuples. -/
theorem congr_associated_of_unit_invariant {n : ℕ} {f : (Fin n → F[X]) → ℂ}
    (hf : ∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), f (fun i ↦ C (c i : F) * A i) = f A)
    {A B : Fin n → F[X]} (h : ∀ i, Associated (A i) (B i)) : f A = f B := by
  choose c hc using fun i ↦ polyExists_C_mul_eq_of_associated (h i)
  rw [← funext hc, hf c A]

theorem IsPolyArithFun.congr_associated {n : ℕ} {f : (Fin n → F[X]) → ℂ} (hf : IsPolyArithFun f)
    {A B : Fin n → F[X]} (h : ∀ i, Associated (A i) (B i)) : f A = f B :=
  congr_associated_of_unit_invariant hf.1 h

private noncomputable def zeroPadArithFun {n : ℕ} (f : (Fin n → F[X]) → ℂ)
    (A : Fin n → F[X]) : ℂ := by classical exact if ∀ i, A i ≠ 0 then f A else 0

private theorem zeroPadArithFun_of_ne_zero {n : ℕ} (f : (Fin n → F[X]) → ℂ)
    {A : Fin n → F[X]} (hA : ∀ i, A i ≠ 0) : zeroPadArithFun f A = f A := by
  classical unfold zeroPadArithFun; exact ite_eq_left_iff.mpr fun h ↦ (h hA).elim

private theorem isPolyArithFun_zeroPad {n : ℕ} {f : (Fin n → F[X]) → ℂ}
    (hf : ∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), f (fun i ↦ C (c i : F) * A i) = f A) :
    IsPolyArithFun (zeroPadArithFun f) := by
  classical
  refine ⟨fun c A ↦ ?_, fun A ⟨i, hi⟩ ↦ by
    unfold zeroPadArithFun; exact ite_eq_right_iff.mpr fun h ↦ (h i hi).elim⟩
  unfold zeroPadArithFun
  have hiff : (∀ i, C (c i : F) * A i ≠ 0) ↔ ∀ i, A i ≠ 0 :=
    forall_congr' fun i ↦ by simp [(c i).ne_zero]
  rw [polyIte_congr hiff, hf c A]

private noncomputable def polyMoebiusTuple {n : ℕ} (A : Fin n → F[X]) : ℂ :=
  ∏ i, (Polynomial.polyMoebius (A i) : ℂ)

private theorem isPolyArithFun_polyMoebiusTuple {n : ℕ} :
    IsPolyArithFun (polyMoebiusTuple (F := F) (n := n)) :=
  ⟨fun c A ↦ by
     unfold polyMoebiusTuple
     exact Finset.prod_congr rfl fun i _ ↦ by
       rw [PaperLib.Polynomial.polyMoebius_C_mul (c i).ne_zero],
   fun A ⟨i, hi⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ i)
     (by rw [hi, PaperLib.Polynomial.polyMoebius_zero, Int.cast_zero])⟩

private theorem piFinset_monicDivisors_eq_singleton {n : ℕ} {H : Fin n → F[X]}
    (hu : ∀ i, IsUnit (H i)) :
    Fintype.piFinset (fun i ↦ monicDivisors (H i)) = {fun _ ↦ (1 : F[X])} := by
  classical
  rw [← Fintype.piFinset_singleton]
  exact congrArg Fintype.piFinset (funext fun i ↦ monicDivisors_of_isUnit (hu i))

/-- Multivariate Dirichlet convolution `(f * g)(H₁, …, H_n)` over monic divisors in `F[X]`. -/
noncomputable def polyMultivarConv {n : ℕ} (f g : (Fin n → F[X]) → ℂ) (H : Fin n → F[X]) : ℂ :=
  ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)), f D * g (fun i ↦ H i / D i)

/-- Definitional unfolding of `polyMultivarConv`. -/
theorem polyMultivarConv_def {n : ℕ} (f g : (Fin n → F[X]) → ℂ) (H : Fin n → F[X]) :
    polyMultivarConv f g H =
      ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)), f D * g (fun i ↦ H i / D i) := by rfl

/-- The convolution identity `ℰ_n(H₁, …, H_n)`: `1` if every `H_i ∈ Fˣ`, and `0` otherwise. -/
noncomputable def polyMultivarUnit {n : ℕ} (H : Fin n → F[X]) : ℂ := by
  classical exact if ∀ i, IsUnit (H i) then 1 else 0

/-- Definitional unfolding of `polyMultivarUnit`. -/
theorem polyMultivarUnit_def {n : ℕ} (H : Fin n → F[X]) [Decidable (∀ i, IsUnit (H i))] :
    polyMultivarUnit H = if ∀ i, IsUnit (H i) then 1 else 0 := by
  unfold polyMultivarUnit; split_ifs <;> rfl

theorem isPolyArithFun_polyMultivarUnit {n : ℕ} :
    IsPolyArithFun (polyMultivarUnit (F := F) (n := n)) := by
  classical
  exact ⟨fun c A ↦ by
    rw [polyMultivarUnit_def, polyMultivarUnit_def]
    exact polyIte_congr (forall_congr' fun i ↦
      ⟨isUnit_of_mul_isUnit_right, (isUnit_C.mpr (c i).isUnit).mul⟩) 1 0,
   fun A ⟨i, hi⟩ ↦ by
    rw [polyMultivarUnit_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_isUnit_zero (hi ▸ h i)).elim⟩

theorem isPolyArithFun_polyMultivarConv {n : ℕ} {f g : (Fin n → F[X]) → ℂ}
    (hg : IsPolyArithFun g) : IsPolyArithFun (polyMultivarConv f g) :=
  ⟨fun c A ↦ by
    rw [polyMultivarConv_def, polyMultivarConv_def,
      congrArg Fintype.piFinset (funext fun i ↦ monicDivisors_C_mul (c i).ne_zero (A i))]
    refine Finset.sum_congr rfl fun D hD ↦ congrArg (f D * ·) ?_
    rw [show (fun i ↦ (C (c i : F) * A i) / D i) = fun i ↦ C (c i : F) * (A i / D i) from
      funext fun i ↦ C_mul_div_of_dvd ((mem_monicDivisors_iff.mp
        ((Fintype.mem_piFinset.mp hD) i)).2.2), hg.1 c],
   fun A ⟨i, hi⟩ ↦ by
    rw [polyMultivarConv_def, Fintype.piFinset_eq_empty.mpr ⟨i, by rw [hi, monicDivisors_zero]⟩,
      Finset.sum_empty]⟩

theorem polyMultivarConv_comm {n : ℕ} {f g : (Fin n → F[X]) → ℂ}
    (hf : IsPolyArithFun f) (hg : IsPolyArithFun g) :
    polyMultivarConv f g = polyMultivarConv g f := by
  classical
  ext H
  by_cases hH : ∃ i, H i = 0
  · rw [(isPolyArithFun_polyMultivarConv hg).2 H hH, (isPolyArithFun_polyMultivarConv hf).2 H hH]
  · push Not at hH; rw [polyMultivarConv_def, polyMultivarConv_def]
    refine Finset.sum_nbij (fun D i ↦ normalize (H i / D i))
      (fun D hD ↦ Fintype.mem_piFinset.mpr fun i ↦
        polyNormalize_div_mem_monicDivisors (hH i) (Fintype.mem_piFinset.mp hD i))
      (fun D₁ hD₁ D₂ hD₂ heq ↦ funext fun i ↦ by
        simpa [polyNormalize_div_normalize_div (hH i)
            (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hD₁) i),
          polyNormalize_div_normalize_div (hH i)
            (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hD₂) i)] using
          congrArg (fun E ↦ normalize (H i / E)) (congrFun heq i))
      (fun E hE ↦ ⟨fun i ↦ normalize (H i / E i),
        Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ polyNormalize_div_mem_monicDivisors
          (hH i) (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hE) i)),
        funext fun i ↦ polyNormalize_div_normalize_div (hH i)
          (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hE) i)⟩)
      (fun D hD ↦ by
        rw [mul_comm]; congr 1
        · exact hg.congr_associated fun i ↦ associated_normalize (H i / D i)
        · exact hf.congr_associated fun i ↦ by
            rw [← polyNormalize_div_normalize_div (hH i) (Fintype.mem_piFinset.mp hD i)]
            exact (associated_normalize _).symm)

theorem polyMultivarConv_assoc {n : ℕ} {f g h : (Fin n → F[X]) → ℂ} (hh : IsPolyArithFun h) :
    polyMultivarConv (polyMultivarConv f g) h = polyMultivarConv f (polyMultivarConv g h) := by
  ext H
  by_cases hH : ∃ i, H i = 0
  · rw [(isPolyArithFun_polyMultivarConv hh).2 H hH,
      (isPolyArithFun_polyMultivarConv (isPolyArithFun_polyMultivarConv hh)).2 H hH]
  · push Not at hH; rw [polyMultivarConv_def, polyMultivarConv_def]
    simp_rw [polyMultivarConv_def, Finset.sum_mul, Finset.mul_sum]
    refine sum_piFinset_monicDivisors_swap hH _ _ fun D E hD hE ↦ ?_
    rw [show (fun i ↦ H i / D i) = fun i ↦ (H i / E i) / (D i / E i) from funext fun i ↦ by
      have hDi := (mem_monicDivisors_of_ne_zero (hH i)).mp (hD i)
      exact polyDiv_div_of_dvd hDi.2 ((mem_monicDivisors_of_ne_zero hDi.1.ne_zero).mp (hE i)).2
        hDi.1.ne_zero, mul_assoc]

theorem polyMultivarConv_unit_left {n : ℕ} {f : (Fin n → F[X]) → ℂ} (hf : IsPolyArithFun f) :
    polyMultivarConv polyMultivarUnit f = f := by
  classical
  ext H
  by_cases hH : ∃ i, H i = 0
  · rw [(isPolyArithFun_polyMultivarConv hf).2 H hH, hf.2 H hH]
  · push Not at hH
    rw [polyMultivarConv_def, Finset.sum_eq_single (fun _ ↦ (1 : F[X]))
      (fun D hD hne ↦ by
        have hnotu : ¬ ∀ i, IsUnit (D i) := fun hu ↦ hne <| funext fun i ↦
          eq_one_of_monic_natDegree_zero
            ((mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)).1
            (natDegree_eq_zero_of_isUnit (hu i))
        rw [polyMultivarUnit_def, ite_eq_right_iff.mpr (fun h ↦ (hnotu h).elim), zero_mul])
      (fun hnot ↦ (hnot (Fintype.mem_piFinset.mpr fun i ↦
        (mem_monicDivisors_of_ne_zero (hH i)).mpr ⟨monic_one, one_dvd _⟩)).elim),
      polyMultivarUnit_def, ite_eq_left_iff.mpr (fun h ↦ (h (fun _ ↦ isUnit_one)).elim),
      one_mul, show (fun i ↦ H i / 1) = H from funext fun _ ↦ by simp]

theorem polyMultivarConv_unit_right {n : ℕ} {f : (Fin n → F[X]) → ℂ} (hf : IsPolyArithFun f) :
    polyMultivarConv f polyMultivarUnit = f := by
  rw [polyMultivarConv_comm hf isPolyArithFun_polyMultivarUnit, polyMultivarConv_unit_left hf]

/-- **Lemma 6.3**: a multivariate arithmetic function `δ ∈ 𝔉_n` is invertible under convolution
if and only if `δ(c₁, …, c_n) ≠ 0` for all `c₁, …, c_n ∈ Fˣ`. -/
theorem polyMultivar_invertible_iff {n : ℕ} {δ : (Fin n → F[X]) → ℂ} (hδ : IsPolyArithFun δ) :
    (∃ γ, IsPolyArithFun γ ∧ polyMultivarConv δ γ = polyMultivarUnit) ↔
      ∀ c : Fin n → Fˣ, δ (fun i ↦ C (c i : F)) ≠ 0 := by
  classical
  constructor
  · rintro ⟨γ, _, hconv⟩ c h0
    have heval := congrFun hconv (fun i ↦ C (c i : F))
    rw [polyMultivarUnit_def,
      ite_eq_left_iff.mpr (fun h ↦ (h (fun i ↦ isUnit_C.mpr (c i).isUnit)).elim),
      polyMultivarConv_def, piFinset_monicDivisors_eq_singleton (fun i ↦ isUnit_C.mpr (c i).isUnit),
      Finset.sum_singleton, show δ (fun _ ↦ (1 : F[X])) = δ (fun i ↦ C (c i : F)) by
        simpa using (hδ.1 c (fun _ ↦ 1)).symm, h0, zero_mul] at heval
    exact zero_ne_one heval
  · intro hne
    have hδ1 : δ (fun _ ↦ (1 : F[X])) ≠ 0 := by simpa using hne (fun _ ↦ (1 : Fˣ))
    let deg : (Fin n → F[X]) → ℕ := fun H ↦ ∑ i, (H i).natDegree
    let γ : (Fin n → F[X]) → ℂ := WellFounded.fix (InvImage.wf deg Nat.lt_wfRel.wf) fun H rec ↦
      if _ : ∀ i, H i ≠ 0 then
        if deg H = 0 then (δ (fun _ ↦ 1))⁻¹
        else -(δ (fun _ ↦ 1))⁻¹ *
          ∑ D ∈ (Fintype.piFinset (fun i ↦ monicDivisors (H i))).erase (fun _ ↦ 1),
            if hlt : deg (fun i ↦ normalize (H i / D i)) < deg H then
              δ D * rec (fun i ↦ normalize (H i / D i)) hlt else 0
      else 0
    have hrec : ∀ H, γ H = _ := fun H ↦ WellFounded.fix_eq (InvImage.wf deg Nat.lt_wfRel.wf) _ H
    have hγ0 : ∀ H, (∃ i, H i = 0) → γ H = 0 := fun H ⟨i, hi⟩ ↦ by
      rw [hrec]; exact dite_eq_right fun h ↦ h i hi
    have hγd0 : ∀ H, (∀ i, H i ≠ 0) → deg H = 0 → γ H = (δ (fun _ ↦ 1))⁻¹ := fun H hH h0 ↦ by
      rw [hrec, dite_eq_left hH, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)]
    have hγp : ∀ H, (∀ i, H i ≠ 0) → deg H ≠ 0 →
        γ H = -(δ (fun _ ↦ 1))⁻¹ *
          ∑ D ∈ (Fintype.piFinset (fun i ↦ monicDivisors (H i))).erase (fun _ ↦ 1),
            δ D * γ (fun i ↦ normalize (H i / D i)) := fun H hH hpos ↦ by
      rw [hrec, dite_eq_left hH, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim)]
      congr 1; refine Finset.sum_congr rfl fun D hD ↦ dite_eq_left ?_
      have hDmem := Fintype.mem_piFinset.mp (Finset.mem_erase.mp hD).2
      obtain ⟨i, hi⟩ : ∃ i, D i ≠ 1 := by
        by_contra hall; push Not at hall; exact (Finset.mem_erase.mp hD).1 (funext hall)
      refine Finset.sum_lt_sum (fun j _ ↦ by
        rw [natDegree_normalize]
        exact natDegree_le_of_dvd (polyDiv_dvd_of_dvd ((mem_monicDivisors_of_ne_zero (hH j)).mp
          (hDmem j)).2) (hH j)) ⟨i, Finset.mem_univ i, ?_⟩
      have hDi := (mem_monicDivisors_of_ne_zero (hH i)).mp (hDmem i)
      have hDdeg : 1 ≤ (D i).natDegree := by
        by_contra h0; exact hi (eq_one_of_monic_natDegree_zero hDi.1 (by omega))
      have hmul := congrArg Polynomial.natDegree (polyMul_div_cancel_of_dvd hDi.2)
      rw [natDegree_mul hDi.1.ne_zero (polyDiv_ne_zero_of_dvd (hH i) hDi.2)] at hmul
      rw [natDegree_normalize]; omega
    have hγa : IsPolyArithFun γ := ⟨fun c H ↦ by
      by_cases hH : ∃ i, H i = 0
      · obtain ⟨i, hi⟩ := hH; rw [hγ0 _ ⟨i, by simp [hi]⟩, hγ0 _ ⟨i, hi⟩]
      · push Not at hH
        have hH' : ∀ i, C (c i : F) * H i ≠ 0 :=
          fun i ↦ mul_ne_zero (C_ne_zero.mpr (c i).ne_zero) (hH i)
        have hdeg : deg (fun i ↦ C (c i : F) * H i) = deg H :=
          Finset.sum_congr rfl fun i _ ↦ natDegree_C_mul (c i).ne_zero
        by_cases h0 : deg H = 0
        · rw [hγd0 _ hH' (hdeg.trans h0), hγd0 _ hH h0]
        · rw [hγp _ hH' (by rwa [hdeg]), hγp _ hH h0,
            congrArg Fintype.piFinset (funext fun i ↦ monicDivisors_C_mul (c i).ne_zero (H i))]
          congr 1; refine Finset.sum_congr rfl fun D hD ↦ ?_; congr 2; funext i
          rw [C_mul_div_of_dvd ((mem_monicDivisors_of_ne_zero (hH i)).mp
            (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hD).2 i)).2]
          exact polyNormalize_eq_of_associated
            (associated_unit_mul_left _ _ (isUnit_C.mpr (c i).isUnit)), hγ0⟩
    refine ⟨γ, hγa, funext fun H ↦ ?_⟩
    by_cases hH : ∃ i, H i = 0
    · rw [(isPolyArithFun_polyMultivarConv hγa).2 H hH, isPolyArithFun_polyMultivarUnit.2 H hH]
    · push Not at hH; rw [polyMultivarConv_def]
      by_cases h0 : deg H = 0
      · have hu : ∀ i, IsUnit (H i) := fun i ↦ isUnit_iff_degree_eq_zero.mpr <| by
          rw [degree_eq_natDegree (hH i), (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)]; rfl
        rw [polyMultivarUnit_def, ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
          piFinset_monicDivisors_eq_singleton hu, Finset.sum_singleton,
          show (fun i ↦ H i / 1) = H from funext fun _ ↦ by simp,
          hγd0 H hH h0, mul_inv_cancel₀ hδ1]
      · have hnotu : ¬ ∀ i, IsUnit (H i) := fun hu ↦
          h0 (Finset.sum_eq_zero fun i _ ↦ natDegree_eq_zero_of_isUnit (hu i))
        have h1mem : (fun _ : Fin n ↦ (1 : F[X])) ∈
            Fintype.piFinset (fun i ↦ monicDivisors (H i)) := Fintype.mem_piFinset.mpr fun i ↦
          (mem_monicDivisors_of_ne_zero (hH i)).mpr ⟨monic_one, one_dvd _⟩
        rw [polyMultivarUnit_def, ite_eq_right_iff.mpr (fun h ↦ (hnotu h).elim),
          ← Finset.add_sum_erase _ _ h1mem,
          show (fun i ↦ H i / 1) = H from funext fun _ ↦ by simp, hγp H hH h0,
          show ∑ D ∈ (Fintype.piFinset (fun i ↦ monicDivisors (H i))).erase (fun _ ↦ 1),
              δ D * γ (fun i ↦ normalize (H i / D i)) =
            ∑ D ∈ (Fintype.piFinset (fun i ↦ monicDivisors (H i))).erase (fun _ ↦ 1),
              δ D * γ (fun i ↦ H i / D i) from Finset.sum_congr rfl fun _ _ ↦
              congrArg (δ _ * ·) (hγa.congr_associated fun _ ↦ (associated_normalize _).symm)]
        field_simp [hδ1]; ring

private theorem polyMultivarConv_zeta_moebius {n : ℕ} :
    polyMultivarConv (F := F) (zeroPadArithFun (n := n) (fun _ ↦ (1 : ℂ)))
      polyMoebiusTuple = polyMultivarUnit := by
  classical
  ext H
  by_cases hH : ∃ i, H i = 0
  · obtain ⟨i, hi⟩ := hH
    rw [polyMultivarConv_def, Fintype.piFinset_eq_empty.mpr ⟨i, by rw [hi, monicDivisors_zero]⟩,
      Finset.sum_empty, isPolyArithFun_polyMultivarUnit.2 H ⟨i, hi⟩]
  · push Not at hH; rw [polyMultivarConv_def, polyMultivarUnit_def]
    rw [show ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
          zeroPadArithFun (fun _ ↦ (1 : ℂ)) D * polyMoebiusTuple (fun i ↦ H i / D i) =
        ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
          ∏ i, (Polynomial.polyMoebius (H i / D i) : ℂ) from Finset.sum_congr rfl fun D hD ↦ by
        rw [zeroPadArithFun_of_ne_zero _ (fun i ↦
          ((mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)).1.ne_zero),
          one_mul]; rfl,
      ← Finset.prod_univ_sum (fun i ↦ monicDivisors (H i))
        (fun i d ↦ (Polynomial.polyMoebius (H i / d) : ℂ))]
    have hfac : ∀ i, ∑ d ∈ monicDivisors (H i), (Polynomial.polyMoebius (H i / d) : ℂ) =
        if IsUnit (H i) then 1 else 0 := fun i ↦ by
      have hdeg_iff : (H i).natDegree = 0 ↔ IsUnit (H i) := by
        rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (hH i), Nat.cast_eq_zero]
      rw [polySum_monicDivisors_compl (hH i) (fun d ↦ (Polynomial.polyMoebius d : ℂ))
        (fun A B h ↦ by
          obtain ⟨c, rfl⟩ := polyExists_C_mul_eq_of_associated h
          rw [PaperLib.Polynomial.polyMoebius_C_mul c.ne_zero]),
        ← Int.cast_sum, PaperLib.Polynomial.sum_monicDivisors_polyMoebius (hH i),
        polyIte_congr hdeg_iff (1 : ℤ) 0]
      split_ifs <;> simp
    simp_rw [hfac]; split_ifs with hu
    · exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr (fun h ↦ (h (hu i)).elim)
    · push Not at hu; obtain ⟨i, hi⟩ := hu
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun h ↦ (hi h).elim))

private theorem polyMultivarConv_zeroPad_zeta {n : ℕ} {f : (Fin n → F[X]) → ℂ}
    {H : Fin n → F[X]} (hH : ∀ i, H i ≠ 0) :
    polyMultivarConv (zeroPadArithFun f) (zeroPadArithFun (fun _ ↦ (1 : ℂ))) H =
      ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)), f D :=
  Finset.sum_congr rfl fun D hD ↦ by
    have hDm := fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)
    rw [zeroPadArithFun_of_ne_zero _ (fun i ↦ (hDm i).1.ne_zero),
      zeroPadArithFun_of_ne_zero _ (fun i ↦ polyDiv_ne_zero_of_dvd (hH i) (hDm i).2), mul_one]

private theorem polyMultivarConv_zeroPad_moebius {n : ℕ} {f : (Fin n → F[X]) → ℂ}
    {H : Fin n → F[X]} (hH : ∀ i, H i ≠ 0) :
    polyMultivarConv (zeroPadArithFun f) polyMoebiusTuple H =
      ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
        f D * ∏ i, (Polynomial.polyMoebius (H i / D i) : ℂ) :=
  Finset.sum_congr rfl fun D hD ↦ by
    rw [zeroPadArithFun_of_ne_zero _ (fun i ↦
      ((mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)).1.ne_zero)]; rfl

/-- **Lemma 6.4** (Multivariate Möbius inversion formula, `IMF`): for unit-invariant `δ`,
if `Δ(H) = ∑_{D ∣ H} δ(D)` for all nonzero tuples `H`, then
`δ(H) = ∑_{D ∣ H} Δ(D) ∏_i μ(H_i / D_i)`. -/
theorem polyMultivar_moebius_inversion {n : ℕ} {Δ δ : (Fin n → F[X]) → ℂ}
    (hδ_unit : ∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), δ (fun i ↦ C (c i : F) * A i) = δ A)
    (hΔ : ∀ H, (∀ i, H i ≠ 0) →
      Δ H = ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)), δ D)
    {H : Fin n → F[X]} (hH : ∀ i, H i ≠ 0) :
    δ H = ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
      Δ D * ∏ i, (Polynomial.polyMoebius (H i / D i) : ℂ) := by
  have heval := congrFun (show polyMultivarConv
      (polyMultivarConv (zeroPadArithFun δ) (zeroPadArithFun (fun _ ↦ (1 : ℂ))))
      polyMoebiusTuple = zeroPadArithFun δ by
    rw [polyMultivarConv_assoc isPolyArithFun_polyMoebiusTuple, polyMultivarConv_zeta_moebius,
      polyMultivarConv_unit_right (isPolyArithFun_zeroPad hδ_unit)]) H
  rw [zeroPadArithFun_of_ne_zero _ hH, polyMultivarConv_def] at heval; rw [← heval]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hD0 : ∀ i, D i ≠ 0 := fun i ↦
    ((mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)).1.ne_zero
  rw [polyMultivarConv_zeroPad_zeta hD0, ← hΔ D hD0]; rfl

/-- Equivalence form of multivariate Möbius inversion (`IMF`) for unit-invariant `Δ, δ`. -/
theorem polyMultivar_moebius_inversion_iff {n : ℕ} {Δ δ : (Fin n → F[X]) → ℂ}
    (hΔ_unit : ∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), Δ (fun i ↦ C (c i : F) * A i) = Δ A)
    (hδ_unit : ∀ (c : Fin n → Fˣ) (A : Fin n → F[X]), δ (fun i ↦ C (c i : F) * A i) = δ A) :
    (∀ H, (∀ i, H i ≠ 0) →
        Δ H = ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)), δ D) ↔
      (∀ H, (∀ i, H i ≠ 0) →
        δ H = ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (H i)),
          Δ D * ∏ i, (Polynomial.polyMoebius (H i / D i) : ℂ)) := by
  refine ⟨fun h H hH ↦ polyMultivar_moebius_inversion hδ_unit h hH, fun h H hH ↦ ?_⟩
  have hζ := isPolyArithFun_zeroPad (F := F) (f := fun _ : Fin n → F[X] ↦ (1 : ℂ)) (fun _ _ ↦ rfl)
  have heval := congrFun (show polyMultivarConv
      (polyMultivarConv (zeroPadArithFun Δ) polyMoebiusTuple)
      (zeroPadArithFun (fun _ ↦ (1 : ℂ))) = zeroPadArithFun Δ by
    rw [polyMultivarConv_assoc hζ, polyMultivarConv_comm isPolyArithFun_polyMoebiusTuple hζ,
      polyMultivarConv_zeta_moebius,
      polyMultivarConv_unit_right (isPolyArithFun_zeroPad hΔ_unit)]) H
  rw [zeroPadArithFun_of_ne_zero _ hH, polyMultivarConv_def] at heval; rw [← heval]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDm := fun i ↦ (mem_monicDivisors_of_ne_zero (hH i)).mp (Fintype.mem_piFinset.mp hD i)
  rw [zeroPadArithFun_of_ne_zero _ (fun i ↦ polyDiv_ne_zero_of_dvd (hH i) (hDm i).2), mul_one,
    polyMultivarConv_zeroPad_moebius (fun i ↦ (hDm i).1.ne_zero), ← h D (fun i ↦ (hDm i).1.ne_zero)]

/-- One-variable Möbius inversion over `ℂ` obtained from `n = 1` of
`polyMultivar_moebius_inversion`. -/
theorem polyMoebius_inversion_one_complex {f g : F[X] → ℂ}
    (hf_unit : ∀ (c : Fˣ) (A : F[X]), f (C (c : F) * A) = f A)
    (hfg : ∀ H, H ≠ 0 → g H = ∑ D ∈ monicDivisors H, f D)
    {H : F[X]} (hH : H ≠ 0) :
    f H = ∑ D ∈ monicDivisors H, g D * (Polynomial.polyMoebius (H / D) : ℂ) := by
  have hpi : ∀ (P : F[X]) (F0 : F[X] → ℂ),
      ∑ D ∈ Fintype.piFinset (fun _ : Fin 1 ↦ monicDivisors P), F0 (D 0) =
        ∑ D ∈ monicDivisors P, F0 D := fun P F0 ↦
    Finset.sum_nbij (fun D ↦ D 0) (fun D hD ↦ Fintype.mem_piFinset.mp hD 0)
      (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
      (fun d hd ↦ ⟨fun _ ↦ d, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ ↦
        Finset.mem_coe.mp hd), rfl⟩) (fun _ _ ↦ rfl)
  simpa only [Fin.prod_univ_one,
    hpi H (fun D ↦ g D * (Polynomial.polyMoebius (H / D) : ℂ))] using
    polyMultivar_moebius_inversion (n := 1) (Δ := fun A ↦ g (A 0)) (δ := fun A ↦ f (A 0))
      (fun c A ↦ hf_unit (c 0) (A 0)) (fun A hA ↦ by
        rw [hfg (A 0) (hA 0), ← hpi (A 0) f]; congr 2; funext i; fin_cases i; rfl)
      (H := fun _ ↦ H) (fun _ ↦ hH)

end Papers.arxiv_2403_01914
