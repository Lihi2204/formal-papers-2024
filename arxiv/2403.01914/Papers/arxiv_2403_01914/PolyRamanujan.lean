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

public import Papers.arxiv_2403_01914.PolyArith
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Polynomial.Content

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial Ramanujan Sums and Discrete Fourier Transform over `F[X]`

This module formalizes polynomial Ramanujan sums `η(G, H)` and the discrete Fourier transform
toolkit over a finite field `F` from Karthick Babu, Bera, and Sury (arXiv:2403.01914), Section 6.

## Main definitions and results

* `polyRamanujanSum`: polynomial Ramanujan sum `η(G, H)`, with divisor-sum identity
  (`sum_monicDivisors_polyRamanujanSum`), Kluyver–Ramanujan formula
  (`polyRamanujanSum_eq_sum_monicDivisors_gcd`), multiplicativity
  (`polyRamanujanSum_mul_of_isCoprime`), and Hölder's formula (`polyRamanujanSum_eq_holder`).
* `polyTotient_eq_sum_monicDivisors_moebius`, `polyTotient_dvd_of_dvd`: Möbius formula and
  divisibility for polynomial Euler's totient.
* `IsPolyPeriodicMod`, `IsPolyEvenMod`, `polyDft`, `polyCauchyConv`, `polyFinCauchyConv`,
  `polyGcdIndicator`, `polyTwistedOrbicyclic`, `polyTwistedOrbicyclicSum`: discrete Fourier
  transform, IDFT (`polyIdft_polyDft`), DFT of `H`-even functions (`polyDft_of_isPolyEvenMod`),
  convolution theorem (`polyDft_polyFinCauchyConv`), `ρ_{H, H₁}` transform
  (`polyDft_polyGcdIndicator`), and the divisor-sum identity
  `sum_monicDivisors_polyTwistedOrbicyclic` (Lemma 6.5).

All proofs use only standard Lean axioms.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2403_01914

variable {F : Type*} [Field F]

private theorem polyDvd_out_mk_sub (H A : F[X]) :
    H ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {H}) A) - A :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _))

private theorem polyMonic_gcd_of_ne_zero [DecidableEq F] {A B : F[X]} (h : gcd A B ≠ 0) :
    (gcd A B).Monic := by rw [← normalize_gcd]; exact Polynomial.monic_normalize h

/-! ### 1. Polynomial Ramanujan sum `η(G, H)`, totient, and properties (i)–(iii) -/

/-- The polynomial Ramanujan sum `η(G, H) = ∑_{A mod H, (A, H) = 1} E(G, H)(A)` for `H ≠ 0`,
and `0` for `H = 0`. -/
noncomputable def polyRamanujanSum (ψ : AddChar F ℂ) (G H : F[X]) : ℂ := by
  classical
  exact if H ≠ 0 then
    ∑ᶠ x : (F[X] ⧸ Ideal.span {H})ˣ,
      polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * (x : F[X] ⧸ Ideal.span {H}))
  else 0

/-- Definitional unfolding of `polyRamanujanSum`. -/
theorem polyRamanujanSum_def (ψ : AddChar F ℂ) (G H : F[X]) [Decidable (H ≠ 0)] :
    polyRamanujanSum ψ G H = if H ≠ 0 then
      ∑ᶠ x : (F[X] ⧸ Ideal.span {H})ˣ,
        polyModAddChar H ψ
          (Ideal.Quotient.mk (Ideal.span {H}) G * (x : F[X] ⧸ Ideal.span {H}))
    else 0 := by unfold polyRamanujanSum; split_ifs <;> rfl

@[simp] theorem polyRamanujanSum_zero_right (ψ : AddChar F ℂ) (G : F[X]) :
    polyRamanujanSum ψ G 0 = 0 := by
  classical rw [polyRamanujanSum_def, ite_eq_right_iff.mpr (fun h ↦ (h rfl).elim)]

@[simp] theorem polyRamanujanSum_one_right (ψ : AddChar F ℂ) (G : F[X]) :
    polyRamanujanSum ψ G 1 = 1 := by
  classical
  have _ := polySubsingleton_quotient_span_of_isUnit (F := F) isUnit_one
  have _ : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])})ˣ :=
    ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩
  let _ : Unique (F[X] ⧸ Ideal.span {(1 : F[X])})ˣ := Unique.mk' _
  rw [polyRamanujanSum_def, ite_eq_left_iff.mpr (fun h ↦ (h one_ne_zero).elim),
    finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (Ideal.Quotient.mk _ G * _) 0, AddChar.map_zero_eq_one]

/-- `Finset.univ` presentation of `polyRamanujanSum` for `H ≠ 0`. -/
theorem polyRamanujanSum_eq_sum (ψ : AddChar F ℂ) (G : F[X]) {H : F[X]} (hH : H ≠ 0)
    [Fintype (F[X] ⧸ Ideal.span {H})ˣ] :
    polyRamanujanSum ψ G H = ∑ x : (F[X] ⧸ Ideal.span {H})ˣ,
      polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * (x : F[X] ⧸ Ideal.span {H})) := by
  classical
  rw [polyRamanujanSum_def, ite_eq_left_iff.mpr (fun h ↦ (h hH).elim), finsum_eq_sum_of_fintype]

theorem polyRamanujanSum_associated_right [Finite F] (ψ : AddChar F ℂ) (G : F[X])
    {H₁ H₂ : F[X]} (h : Associated H₁ H₂) :
    polyRamanujanSum ψ G H₁ = polyRamanujanSum ψ G H₂ := by
  by_cases h1 : H₁ = 0
  · subst h1; obtain rfl := h.eq_zero_iff.mp rfl; rfl
  · have h2 : H₂ ≠ 0 := mt h.eq_zero_iff.mpr h1
    have _ := PaperLib.Polynomial.finite_quotient_span h1
    have _ := PaperLib.Polynomial.finite_quotient_span h2
    let _ : Fintype (F[X] ⧸ Ideal.span {H₁})ˣ := Fintype.ofFinite _
    let _ : Fintype (F[X] ⧸ Ideal.span {H₂})ˣ := Fintype.ofFinite _
    rw [polyRamanujanSum_eq_sum _ _ h1, polyRamanujanSum_eq_sum _ _ h2]
    let e := Ideal.quotEquivOfEq (Ideal.span_singleton_eq_span_singleton.mpr h)
    refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv).toEquiv _ _ fun u ↦ ?_
    obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {H₁})
    have hA2 : (((Units.mapEquiv e.toMulEquiv).toEquiv u : (F[X] ⧸ Ideal.span {H₂})ˣ) :
        F[X] ⧸ Ideal.span {H₂}) = Ideal.Quotient.mk (Ideal.span {H₂}) A := by
      change e (u : F[X] ⧸ Ideal.span {H₁}) = _; rw [← hA]; exact Ideal.quotEquivOfEq_mk _ A
    rw [← hA, hA2, ← map_mul (Ideal.Quotient.mk _), ← map_mul (Ideal.Quotient.mk _),
      ← polyAddChar_def, ← polyAddChar_def]
    exact polyAddChar_associated_mod ψ G A h

theorem polyRamanujanSum_congr_left (ψ : AddChar F ℂ) {G₁ G₂ H : F[X]} (h : H ∣ G₁ - G₂) :
    polyRamanujanSum ψ G₁ H = polyRamanujanSum ψ G₂ H := by
  classical
  rw [polyRamanujanSum_def, polyRamanujanSum_def,
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)]

/-- Private partition lemma: summing `f` over `F[X] ⧸ (H)` splits by `D = gcd(A, H)` into
sums over `(F[X] ⧸ (H / D))ˣ`. -/
private theorem sum_quotient_span_by_gcd [Finite F] {H : F[X]} (hH : H ≠ 0)
    (f : F[X] ⧸ Ideal.span {H} → ℂ) :
    ∑ᶠ x : F[X] ⧸ Ideal.span {H}, f x =
      ∑ D ∈ monicDivisors H, ∑ᶠ u : (F[X] ⧸ Ideal.span {H / D})ˣ,
        f (polyMulQuotMap H D (u : F[X] ⧸ Ideal.span {H / D})) := by
  classical
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := monicDivisors H) (g := fun x : F[X] ⧸ Ideal.span {H} ↦ gcd (Quotient.out x) H)
    (fun x _ ↦ (mem_monicDivisors_of_ne_zero hH).mpr
      ⟨polyMonic_gcd_of_ne_zero (polyGcd_ne_zero_of_right hH), gcd_dvd_right _ _⟩)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDm := (mem_monicDivisors_of_ne_zero hH).mp hD
  have _ := PaperLib.Polynomial.finite_quotient_span (polyDiv_ne_zero_of_dvd hH hDm.2)
  let _ : Fintype (F[X] ⧸ Ideal.span {H / D})ˣ := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_nbij (fun u : (F[X] ⧸ Ideal.span {H / D})ˣ ↦ polyMulQuotMap H D u)
    (fun u _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hBcop : IsCoprime (Quotient.out (u : F[X] ⧸ Ideal.span {H / D})) (H / D) := by
        rw [← PaperLib.Polynomial.isUnit_quotient_span_mk_iff, Ideal.Quotient.mk_out]
        exact u.isUnit
      rw [polyMulQuotMap_def, polyGcd_eq_of_dvd_sub (polyDvd_out_mk_sub H _)]
      exact polyGcd_mul_right_of_monic_dvd hDm.1 hDm.2 hBcop)
    (fun _ _ _ _ hgu ↦ Units.ext (polyMulQuotMap_injective hDm.1.ne_zero hDm.2 hgu))
    (fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hBcop : IsCoprime (Quotient.out x / D) (H / D) := by
        rw [← hx]; exact polyIsCoprime_div_gcd (hx.symm ▸ hDm.1.ne_zero)
      obtain ⟨u, hu⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hBcop
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u), by
        dsimp only; rw [hu]
        exact polyExists_mulQuotMap_of_dvd hDm.2 (hx ▸ gcd_dvd_left _ _)⟩)
    (fun _ _ ↦ rfl)).symm

/-- Divisor-sum identity for polynomial Ramanujan sums:
`∑_{D ∣ H} η(G, D) = |H|` if `H ∣ G`, and `0` otherwise. -/
theorem sum_monicDivisors_polyRamanujanSum [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) [Decidable (H ∣ G)] :
    ∑ D ∈ monicDivisors H, polyRamanujanSum ψ G D =
      if H ∣ G then (Polynomial.polyNorm H : ℂ) else 0 := by
  classical
  have hsum := sum_quotient_span_by_gcd hH
    (fun x ↦ polyModAddChar H ψ (x * Ideal.Quotient.mk (Ideal.span {H}) G))
  rw [sum_polyAddChar_eq hH hψ G] at hsum
  rw [hsum, ← polySum_monicDivisors_compl hH (fun D ↦ polyRamanujanSum ψ G D)
    (fun _ _ h ↦ polyRamanujanSum_associated_right ψ G h)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDm := (mem_monicDivisors_of_ne_zero hH).mp hD
  rw [polyRamanujanSum_def,
    ite_eq_left_iff.mpr (fun h ↦ (h (polyDiv_ne_zero_of_dvd hH hDm.2)).elim)]
  congr 1; ext u; rw [polyMulQuotMap_def]
  rw [mul_comm (Ideal.Quotient.mk (Ideal.span {H}) _), ← map_mul (Ideal.Quotient.mk _),
    ← polyAddChar_def, polyAddChar_mul_dvd ψ G hH hDm.1 hDm.2, polyAddChar_def,
    map_mul (Ideal.Quotient.mk _), Ideal.Quotient.mk_out]

/-- Möbius formula for Euler's totient on `F[X]`:
`φ(H) = ∑_{D ∣ H} μ(H / D) |D|` for `H ≠ 0`. -/
theorem polyTotient_eq_sum_monicDivisors_moebius [Finite F] {H : F[X]} (hH : H ≠ 0) :
    (Polynomial.polyTotient H : ℤ) =
      ∑ D ∈ monicDivisors H, Polynomial.polyMoebius (H / D) * (Polynomial.polyNorm D : ℤ) := by
  apply Int.cast_injective (α := ℂ); push_cast
  rw [polyMoebius_inversion_one_complex (f := fun D ↦ (Polynomial.polyTotient D : ℂ))
    (g := fun D ↦ (Polynomial.polyNorm D : ℂ))
    (fun c A ↦ by rw [Polynomial.polyTotient_C_mul c.ne_zero])
    (fun D hD ↦ by exact_mod_cast (Polynomial.sum_monicDivisors_polyTotient hD).symm) hH]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Property (ii)** (Kluyver–Ramanujan formula over `F[X]`):
`η(G, H) = ∑_{D ∣ (H, G)} |D| μ(H / D)` for `H ≠ 0` and `ψ ≠ 1`. -/
theorem polyRamanujanSum_eq_sum_monicDivisors_gcd [DecidableEq F] [Finite F]
    {H : F[X]} (hH : H ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) :
    polyRamanujanSum ψ G H =
      ∑ D ∈ monicDivisors (gcd H G),
        (Polynomial.polyNorm D : ℂ) * (Polynomial.polyMoebius (H / D) : ℂ) := by
  classical
  rw [polyMoebius_inversion_one_complex (f := fun D ↦ polyRamanujanSum ψ G D)
    (g := fun D ↦ if D ∣ G then (Polynomial.polyNorm D : ℂ) else 0)
    (fun c A ↦ polyRamanujanSum_associated_right ψ G
      (associated_unit_mul_left A _ (isUnit_C.mpr c.isUnit)))
    (fun D hD ↦ (sum_monicDivisors_polyRamanujanSum hD hψ G).symm) hH,
    show monicDivisors (gcd H G) = (monicDivisors H).filter (· ∣ G) from by
      ext D
      simp only [mem_monicDivisors_of_ne_zero (polyGcd_ne_zero_of_left hH), Finset.mem_filter,
        mem_monicDivisors_of_ne_zero hH, dvd_gcd_iff]
      tauto,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

theorem polyRamanujanSum_gcd_left [DecidableEq F] [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) :
    polyRamanujanSum ψ (gcd G H) H = polyRamanujanSum ψ G H := by
  rw [polyRamanujanSum_eq_sum_monicDivisors_gcd hH hψ (gcd G H),
    polyRamanujanSum_eq_sum_monicDivisors_gcd hH hψ G,
    monicDivisors_associated (associated_of_dvd_dvd
      (dvd_gcd (gcd_dvd_left _ _) (dvd_trans (gcd_dvd_right _ _) (gcd_dvd_left _ _)))
      (dvd_gcd (gcd_dvd_left _ _) (dvd_gcd (gcd_dvd_right _ _) (gcd_dvd_left _ _))))]

theorem polyRamanujanSum_associated_left [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {G₁ G₂ : F[X]} (hG : Associated G₁ G₂) :
    polyRamanujanSum ψ G₁ H = polyRamanujanSum ψ G₂ H := by
  classical
  rw [polyRamanujanSum_eq_sum_monicDivisors_gcd hH hψ G₁,
    polyRamanujanSum_eq_sum_monicDivisors_gcd hH hψ G₂,
    monicDivisors_associated (associated_of_dvd_dvd
      (dvd_gcd (gcd_dvd_left _ _) (hG.dvd_iff_dvd_right.mp (gcd_dvd_right _ _)))
      (dvd_gcd (gcd_dvd_left _ _) (hG.symm.dvd_iff_dvd_right.mp (gcd_dvd_right _ _))))]

theorem polyRamanujanSum_neg_left [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) :
    polyRamanujanSum ψ (-G) H = polyRamanujanSum ψ G H :=
  polyRamanujanSum_associated_left hH hψ ⟨-1, by simp⟩

/-- **Property (i)** (multiplicativity): if `(H₁, H₂) = 1`, then
`η(G, H₁ * H₂) = η(G, H₁) * η(G, H₂)`. -/
theorem polyRamanujanSum_mul_of_isCoprime [Finite F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (G : F[X]) {H₁ H₂ : F[X]} (hcop : IsCoprime H₁ H₂) :
    polyRamanujanSum ψ G (H₁ * H₂) = polyRamanujanSum ψ G H₁ * polyRamanujanSum ψ G H₂ := by
  classical
  by_cases h1 : H₁ = 0; · subst h1; simp
  by_cases h2 : H₂ = 0; · subst h2; simp
  have hgcd_cop := polyIsCoprime_of_dvd hcop (gcd_dvd_left H₁ G) (gcd_dvd_left H₂ G)
  have hg10 := polyGcd_ne_zero_of_left (B := G) h1
  have hg20 := polyGcd_ne_zero_of_left (B := G) h2
  rw [polyRamanujanSum_eq_sum_monicDivisors_gcd (mul_ne_zero h1 h2) hψ G,
    polyRamanujanSum_eq_sum_monicDivisors_gcd h1 hψ G,
    polyRamanujanSum_eq_sum_monicDivisors_gcd h2 hψ G, Finset.sum_mul_sum, ← Finset.sum_product',
    monicDivisors_associated ((gcd_comm' _ _).trans
      ((polyGcd_mul_coprime_associated (G := G) hcop).trans
        (Associated.mul_mul (gcd_comm' _ _) (gcd_comm' _ _))))]
  refine (Finset.sum_nbij (fun p : F[X] × F[X] ↦ p.1 * p.2)
    (fun ⟨D₁, D₂⟩ hp ↦ by
      simp only [Finset.mem_product, mem_monicDivisors_of_ne_zero hg10,
        mem_monicDivisors_of_ne_zero hg20] at hp
      exact (mem_monicDivisors_of_ne_zero (mul_ne_zero hg10 hg20)).mpr
        ⟨hp.1.1.mul hp.2.1, mul_dvd_mul hp.1.2 hp.2.2⟩)
    (fun ⟨D₁, D₂⟩ hp₁ ⟨E₁, E₂⟩ hp₂ hmul ↦ by
      dsimp only at hmul
      simp only [Finset.mem_coe, Finset.mem_product, mem_monicDivisors_of_ne_zero hg10,
        mem_monicDivisors_of_ne_zero hg20] at hp₁ hp₂
      obtain rfl : D₁ = E₁ := Polynomial.eq_of_monic_of_associated hp₁.1.1 hp₂.1.1
        (associated_of_dvd_dvd
          ((polyIsCoprime_of_dvd hgcd_cop hp₁.1.2 hp₂.2.2).dvd_of_dvd_mul_right
            (hmul ▸ dvd_mul_right D₁ D₂))
          ((polyIsCoprime_of_dvd hgcd_cop hp₂.1.2 hp₁.2.2).dvd_of_dvd_mul_right
            (hmul.symm ▸ dvd_mul_right E₁ E₂)))
      exact Prod.ext rfl (mul_left_cancel₀ hp₁.1.1.ne_zero hmul))
    (fun D hD ↦ by
      rw [Finset.mem_coe, mem_monicDivisors_of_ne_zero (mul_ne_zero hg10 hg20)] at hD
      have hD1m := polyMonic_gcd_of_ne_zero (B := gcd H₁ G) (polyGcd_ne_zero_of_left hD.1.ne_zero)
      have hD2m := polyMonic_gcd_of_ne_zero (B := gcd H₂ G) (polyGcd_ne_zero_of_left hD.1.ne_zero)
      exact ⟨⟨gcd D (gcd H₁ G), gcd D (gcd H₂ G)⟩, Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(mem_monicDivisors_of_ne_zero hg10).mpr ⟨hD1m, gcd_dvd_right _ _⟩,
         (mem_monicDivisors_of_ne_zero hg20).mpr ⟨hD2m, gcd_dvd_right _ _⟩⟩),
        Polynomial.eq_of_monic_of_associated (hD1m.mul hD2m) hD.1
          ((associated_of_dvd_dvd (dvd_gcd dvd_rfl hD.2) (gcd_dvd_left _ _)).trans
            (polyGcd_mul_coprime_associated hgcd_cop)).symm⟩)
    (fun ⟨D₁, D₂⟩ hp ↦ by
      simp only [Finset.mem_product, mem_monicDivisors_of_ne_zero hg10,
        mem_monicDivisors_of_ne_zero hg20] at hp
      have hD1H1 := dvd_trans hp.1.2 (gcd_dvd_left H₁ G)
      have hD2H2 := dvd_trans hp.2.2 (gcd_dvd_left H₂ G)
      rw [Polynomial.polyNorm_mul,
        polyDiv_mul_div_of_dvd hp.1.1.ne_zero hp.2.1.ne_zero hD1H1 hD2H2,
        PaperLib.Polynomial.polyMoebius_mul_of_isCoprime
          (polyIsCoprime_of_dvd hcop (polyDiv_dvd_of_dvd hD1H1) (polyDiv_dvd_of_dvd hD2H2)),
        Nat.cast_mul, Int.cast_mul]; ring)).symm

/-- Divisibility of polynomial Euler totients: `D ∣ H → φ(D) ∣ φ(H)` for `H ≠ 0`. -/
theorem polyTotient_dvd_of_dvd {D H : F[X]} (hH : H ≠ 0) (hDH : D ∣ H) :
    Polynomial.polyTotient D ∣ Polynomial.polyTotient H := by
  have hD : D ≠ 0 := fun h0 ↦ hH (zero_dvd_iff.mp (h0 ▸ hDH))
  rw [Polynomial.polyTotient_of_ne_zero hD, Polynomial.polyTotient_of_ne_zero hH]
  let f : (F[X] ⧸ Ideal.span {H})ˣ →* (F[X] ⧸ Ideal.span {D})ˣ :=
    Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hDH)).toMonoidHom
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
    (PaperLib.Polynomial.unitsMap_quotient_factor_surjective hH hDH)).toEquiv,
    ← Subgroup.index_eq_card f.ker]
  exact Subgroup.index_dvd_card f.ker

/-- Helper: Hölder's formula for a monic irreducible power `H = P ^ k`. -/
private theorem polyRamanujanSum_prime_pow_eq_holder [DecidableEq F] [Finite F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {k : ℕ} (hk : 1 ≤ k) :
    polyRamanujanSum ψ G (P ^ k) =
      (Polynomial.polyTotient (P ^ k) : ℂ) *
        (Polynomial.polyMoebius (P ^ k / gcd G (P ^ k)) : ℂ) /
        (Polynomial.polyTotient (P ^ k / gcd G (P ^ k)) : ℂ) := by
  have hPk0 : P ^ k ≠ 0 := pow_ne_zero k hPi.ne_zero
  obtain ⟨m, hmle, hmass⟩ := (dvd_prime_pow hPi.prime k).mp (gcd_dvd_right G (P ^ k))
  have hgcd_eq : gcd G (P ^ k) = P ^ m := by
    have hnorm := polyNormalize_eq_of_associated hmass
    rwa [normalize_gcd, (hPm.pow m).normalize_eq_self] at hnorm
  have hdiv_pow : ∀ {a b : ℕ}, b ≤ a → P ^ a / P ^ b = P ^ (a - b) := fun {a b} hba ↦
    mul_left_cancel₀ (pow_ne_zero b hPi.ne_zero) <| by
      rw [polyMul_div_cancel_of_dvd (pow_dvd_pow P hba), ← pow_add, Nat.add_sub_of_le hba]
  have hPd := polyOne_le_natDegree_of_irreducible hPi
  have hmonic_div : monicDivisors (P ^ m) = (Finset.range (m + 1)).image (P ^ ·) := by
    ext D; rw [mem_monicDivisors_of_ne_zero (pow_ne_zero m hPi.ne_zero), Finset.mem_image]
    refine ⟨fun ⟨hDm, hDdvd⟩ ↦ ?_, fun ⟨j, hj, h⟩ ↦
      ⟨h ▸ hPm.pow j, h ▸ pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩⟩
    obtain ⟨j, hjle, hjass⟩ := (dvd_prime_pow hPi.prime m).mp hDdvd
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle),
      Polynomial.eq_of_monic_of_associated (hPm.pow j) hDm hjass.symm⟩
  have hpow_inj : Function.Injective (fun j : ℕ ↦ P ^ j) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_right hPd
      (by simpa [natDegree_pow] using congrArg Polynomial.natDegree hab)
  rw [hgcd_eq, hdiv_pow hmle, polyRamanujanSum_eq_sum_monicDivisors_gcd hPk0 hψ G,
    monicDivisors_associated (hgcd_eq ▸ gcd_comm' (P ^ k) G),
    hmonic_div, Finset.sum_image (fun a _ b _ h ↦ hpow_inj h),
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hdiv_pow ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hmle)]]
  by_cases hkm0 : k - m = 0
  · obtain rfl : m = k := by omega
    rw [hkm0, pow_zero, PaperLib.Polynomial.polyMoebius_one, Polynomial.polyTotient_one,
      Int.cast_one, Nat.cast_one, mul_one, div_one,
      show (Polynomial.polyTotient (P ^ m) : ℂ) = ∑ D ∈ monicDivisors (P ^ m),
        (Polynomial.polyMoebius (P ^ m / D) : ℂ) * (Polynomial.polyNorm D : ℂ) from by
        exact_mod_cast polyTotient_eq_sum_monicDivisors_moebius hPk0,
      hmonic_div, Finset.sum_image (fun a _ b _ h ↦ hpow_inj h)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hdiv_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]
  · by_cases hkm1 : k - m = 1
    · rw [hkm1, pow_one, PaperLib.Polynomial.polyMoebius_irreducible hPi,
        Polynomial.polyTotient_irreducible hPi, Polynomial.polyTotient_prime_pow hPi hk,
        Finset.sum_eq_single m
          (fun j hj _ ↦ by
            rw [PaperLib.Polynomial.polyMoebius_pow_of_two_le
              (by have := Finset.mem_range.mp hj; omega) hPi.not_isUnit, Int.cast_zero, mul_zero])
          (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim),
        hkm1, pow_one, PaperLib.Polynomial.polyMoebius_irreducible hPi, Polynomial.polyNorm_pow,
        show Polynomial.polyNorm P ^ k - Polynomial.polyNorm P ^ (k - 1) =
          Polynomial.polyNorm P ^ m * (Polynomial.polyNorm P - 1) by
          rw [show k - 1 = m by omega, Nat.mul_sub_left_distrib, mul_one, ← pow_succ,
            show m + 1 = k by omega]]
      have hPnorm2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPd
      have hsub_ne : ((Polynomial.polyNorm P - 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (show Polynomial.polyNorm P - 1 ≠ 0 by omega)
      push_cast; field_simp [hsub_ne]
    · rw [PaperLib.Polynomial.polyMoebius_pow_of_two_le (by omega) hPi.not_isUnit,
        Int.cast_zero, mul_zero, zero_div]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [PaperLib.Polynomial.polyMoebius_pow_of_two_le (by have := Finset.mem_range.mp hj; omega)
          hPi.not_isUnit, Int.cast_zero, mul_zero]

/-- **Property (iii)** (Hölder's formula for polynomial Ramanujan sums):
for `H ≠ 0` and `ψ ≠ 1`, with `N = H / (G, H)`, `η(G, H) = φ(H) μ(N) / φ(N)`. -/
theorem polyRamanujanSum_eq_holder [DecidableEq F] [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (G : F[X]) :
    polyRamanujanSum ψ G H =
      (Polynomial.polyTotient H : ℂ) * (Polynomial.polyMoebius (H / gcd G H) : ℂ) /
        (Polynomial.polyTotient (H / gcd G H) : ℂ) := by
  classical
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | _ d ih =>
    by_cases hdeg0 : d = 0
    · subst hdeg0
      have hu : IsUnit H :=
        isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hH, hn]; rfl)
      have h1 : Associated H 1 := associated_one_iff_isUnit.mpr hu
      have hdiv1 : Associated (H / gcd G H) 1 := by
        simpa using polyAssociated_div_of_associated h1
          (associated_one_iff_isUnit.mpr (isUnit_of_dvd_unit (gcd_dvd_right G H) hu))
          (gcd_dvd_right G H)
      obtain ⟨c, hc⟩ := polyExists_C_mul_eq_of_associated hdiv1.symm
      rw [polyRamanujanSum_associated_right ψ G h1, polyRamanujanSum_one_right,
        Polynomial.polyTotient_associated h1, Polynomial.polyTotient_associated hdiv1,
        Polynomial.polyTotient_one, ← hc, mul_one,
        PaperLib.Polynomial.polyMoebius_C c.ne_zero]; simp
    · obtain ⟨P, hPi, hPH⟩ := WfDvdMonoid.exists_irreducible_factor
        (fun hu ↦ hdeg0 (by rw [← hn]; exact natDegree_eq_zero_of_isUnit hu)) hH
      set P₀ : F[X] := normalize P
      have hP0m : P₀.Monic := Polynomial.monic_normalize hPi.ne_zero
      have hP0i : Irreducible P₀ := (associated_normalize P).irreducible hPi
      have hP0H : P₀ ∣ H := (associated_normalize P).symm.dvd_iff_dvd_left.mpr hPH
      have hP0deg := polyOne_le_natDegree_of_irreducible hP0i
      have hex : ∃ m : ℕ, ¬ P₀ ^ m ∣ H := ⟨H.natDegree + 1, fun hd ↦ by
        have := natDegree_le_of_dvd hd hH; rw [natDegree_pow] at this; nlinarith⟩
      set m := Nat.find hex
      have hm0 : m ≠ 0 := fun h0 ↦ Nat.find_spec hex (by
        change P₀ ^ m ∣ H; rw [h0, pow_zero]; exact one_dvd H)
      let k := m - 1
      have hPk1 : ¬ P₀ ^ (k + 1) ∣ H := by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]; exact Nat.find_spec hex
      have hPkH : P₀ ^ k ∣ H :=
        not_not.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one))
      have hk1 : 1 ≤ k := by
        by_contra hk0; rw [show k = 0 by omega] at hPk1; exact hPk1 (by simpa using hP0H)
      set H₂ : F[X] := H / P₀ ^ k
      have hH20 : H₂ ≠ 0 := polyDiv_ne_zero_of_dvd hH hPkH
      have hmul : P₀ ^ k * H₂ = H := polyMul_div_cancel_of_dvd hPkH
      have hcop : IsCoprime (P₀ ^ k) H₂ := (hP0i.coprime_iff_not_dvd.mpr fun hd ↦ hPk1 <| by
        rw [← hmul, pow_succ]; exact mul_dvd_mul_left (P₀ ^ k) hd).pow_left
      have hH2deg : H₂.natDegree < d := by
        have hdeg := congrArg Polynomial.natDegree hmul
        rw [natDegree_mul (pow_ne_zero k hP0i.ne_zero) hH20, natDegree_pow, hn] at hdeg; nlinarith
      have hdiv_assoc : Associated ((P₀ ^ k * H₂) / gcd G (P₀ ^ k * H₂))
          ((P₀ ^ k / gcd G (P₀ ^ k)) * (H₂ / gcd G H₂)) := by
        have h1 := polyAssociated_div_of_associated Associated.rfl
          (polyGcd_mul_coprime_associated (G := G) hcop) (gcd_dvd_right _ _)
        rwa [polyDiv_mul_div_of_dvd (polyGcd_ne_zero_of_right (pow_ne_zero k hP0i.ne_zero))
          (polyGcd_ne_zero_of_right hH20) (gcd_dvd_right _ _) (gcd_dvd_right _ _)] at h1
      have hNcop := polyIsCoprime_of_dvd hcop (polyDiv_dvd_of_dvd (gcd_dvd_right G (P₀ ^ k)))
        (polyDiv_dvd_of_dvd (gcd_dvd_right G H₂))
      obtain ⟨c, hc⟩ := polyExists_C_mul_eq_of_associated hdiv_assoc.symm
      rw [← hmul, polyRamanujanSum_mul_of_isCoprime hψ G hcop,
        polyRamanujanSum_prime_pow_eq_holder hψ G hP0m hP0i hk1, ih H₂.natDegree hH2deg hH20 rfl,
        Polynomial.polyTotient_mul_of_isCoprime hcop, Polynomial.polyTotient_associated hdiv_assoc,
        Polynomial.polyTotient_mul_of_isCoprime hNcop, ← hc,
        PaperLib.Polynomial.polyMoebius_C_mul c.ne_zero,
        PaperLib.Polynomial.polyMoebius_mul_of_isCoprime hNcop,
        Nat.cast_mul, Nat.cast_mul, Int.cast_mul]
      ring

/-! ### 2. Polynomial DFT, IDFT, `H`-even functions, Cauchy convolution, `ρ_{H, H₁}`, & Lemma 6.5 -/

/-- A function `Δ : F[X] → ℂ` is `H`-periodic if `H ∣ (A - B)` implies `Δ A = Δ B`. -/
def IsPolyPeriodicMod (H : F[X]) (Δ : F[X] → ℂ) : Prop := ∀ A B, H ∣ A - B → Δ A = Δ B

/-- Definitional unfolding of `IsPolyPeriodicMod`. -/
theorem isPolyPeriodicMod_def (H : F[X]) (Δ : F[X] → ℂ) :
    IsPolyPeriodicMod H Δ = (∀ A B, H ∣ A - B → Δ A = Δ B) := by rfl

@[simp] theorem isPolyPeriodicMod_iff {H : F[X]} {Δ : F[X] → ℂ} :
    IsPolyPeriodicMod H Δ ↔ ∀ A B, H ∣ A - B → Δ A = Δ B := by rfl

theorem IsPolyPeriodicMod.out_mk {H : F[X]} {Δ : F[X] → ℂ} (hΔ : IsPolyPeriodicMod H Δ)
    (A : F[X]) : Δ (Quotient.out (Ideal.Quotient.mk (Ideal.span {H}) A)) = Δ A :=
  hΔ _ _ (polyDvd_out_mk_sub H A)

/-- A function `Δ : F[X] → ℂ` is `H`-even if `Δ G = Δ (gcd G H)` for all `G`. -/
def IsPolyEvenMod [DecidableEq F] (H : F[X]) (Δ : F[X] → ℂ) : Prop := ∀ G, Δ G = Δ (gcd G H)

/-- Definitional unfolding of `IsPolyEvenMod`. -/
theorem isPolyEvenMod_def [DecidableEq F] (H : F[X]) (Δ : F[X] → ℂ) :
    IsPolyEvenMod H Δ = (∀ G, Δ G = Δ (gcd G H)) := by rfl

@[simp] theorem isPolyEvenMod_iff [DecidableEq F] {H : F[X]} {Δ : F[X] → ℂ} :
    IsPolyEvenMod H Δ ↔ ∀ G, Δ G = Δ (gcd G H) := by rfl

theorem IsPolyEvenMod.isPolyPeriodicMod [DecidableEq F] {H : F[X]} {Δ : F[X] → ℂ}
    (hΔ : IsPolyEvenMod H Δ) : IsPolyPeriodicMod H Δ := fun A B h ↦ by
  rw [hΔ A, hΔ B, polyGcd_eq_of_dvd_sub h]

/-- Discrete Fourier transform `Δ̂(G) = ∑_{A mod H} Δ(A) E(G, H)(A)` modulo `H`. -/
noncomputable def polyDft (ψ : AddChar F ℂ) (H : F[X]) (Δ : F[X] → ℂ) (G : F[X]) : ℂ :=
  ∑ᶠ x : F[X] ⧸ Ideal.span {H},
    Δ (Quotient.out x) * polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * x)

/-- Definitional unfolding of `polyDft`. -/
theorem polyDft_def (ψ : AddChar F ℂ) (H : F[X]) (Δ : F[X] → ℂ) (G : F[X]) :
    polyDft ψ H Δ G = ∑ᶠ x : F[X] ⧸ Ideal.span {H},
      Δ (Quotient.out x) * polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * x) := by rfl

theorem isPolyPeriodicMod_polyDft (ψ : AddChar F ℂ) (H : F[X]) (Δ : F[X] → ℂ) :
    IsPolyPeriodicMod H (polyDft ψ H Δ) := fun A B h ↦ by
  rw [polyDft_def, polyDft_def, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)]

/-- **Inverse DFT (IDFT)** for `H`-periodic functions modulo `H ≠ 0` with `ψ ≠ 1`. -/
theorem polyIdft_polyDft [Finite F] {H : F[X]} (hH : H ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Δ : F[X] → ℂ} (hΔ : IsPolyPeriodicMod H Δ) (G : F[X]) :
    Δ G = (Polynomial.polyNorm H : ℂ)⁻¹ *
      ∑ᶠ x : F[X] ⧸ Ideal.span {H},
        polyDft ψ H Δ (Quotient.out x) *
          polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (-G) * x) := by
  classical
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  simp_rw [polyDft_def, finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : F[X] ⧸ Ideal.span {H},
      ∑ x : F[X] ⧸ Ideal.span {H},
          Δ (Quotient.out y) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (Quotient.out x) * y) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (-G) * x) =
        Δ (Quotient.out y) *
          if y = Ideal.Quotient.mk (Ideal.span {H}) G then (Polynomial.polyNorm H : ℂ) else 0 := by
    intro y
    have hterm : ∀ x : F[X] ⧸ Ideal.span {H},
        Δ (Quotient.out y) *
          polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (Quotient.out x) * y) *
          polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) (-G) * x) =
        Δ (Quotient.out y) *
          polyModAddChar H ψ (x * Ideal.Quotient.mk (Ideal.span {H}) (Quotient.out y - G)) := by
      intro x
      rw [Ideal.Quotient.mk_out, mul_assoc]; congr 1
      rw [← AddChar.map_add_eq_mul,
        show x * y + Ideal.Quotient.mk (Ideal.span {H}) (-G) * x =
          x * Ideal.Quotient.mk (Ideal.span {H}) (Quotient.out y - G) by
          rw [map_sub, Ideal.Quotient.mk_out, map_neg]; ring]
    simp_rw [hterm]; rw [← Finset.mul_sum]; congr 1
    have hortho := sum_polyAddChar_eq hH hψ (Quotient.out y - G)
    rw [finsum_eq_sum_of_fintype] at hortho
    rw [hortho, polyIte_congr
      (show H ∣ Quotient.out y - G ↔ y = Ideal.Quotient.mk (Ideal.span {H}) G by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out])
      (Polynomial.polyNorm H : ℂ) 0]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Ideal.Quotient.mk (Ideal.span {H}) G)
      (fun y _ hy ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), mul_zero])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hΔ.out_mk G]
  have hnorm0 : (Polynomial.polyNorm H : ℂ) ≠ 0 := by
    exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr hH).ne'
  field_simp [hnorm0]

/-- **DFT of an `H`-even function**:
`Δ̂(G) = ∑_{D ∣ H} Δ(D) η(G, H / D)` for `H ≠ 0`. -/
theorem polyDft_of_isPolyEvenMod [DecidableEq F] [Finite F] {H : F[X]} (hH : H ≠ 0)
    (ψ : AddChar F ℂ) {Δ : F[X] → ℂ} (hΔ : IsPolyEvenMod H Δ) (G : F[X]) :
    polyDft ψ H Δ G = ∑ D ∈ monicDivisors H, Δ D * polyRamanujanSum ψ G (H / D) := by
  rw [polyDft_def, sum_quotient_span_by_gcd hH]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDm := (mem_monicDivisors_of_ne_zero hH).mp hD
  have _ := PaperLib.Polynomial.finite_quotient_span (polyDiv_ne_zero_of_dvd hH hDm.2)
  let _ : Fintype (F[X] ⧸ Ideal.span {H / D})ˣ := Fintype.ofFinite _
  rw [polyRamanujanSum_eq_sum _ _ (polyDiv_ne_zero_of_dvd hH hDm.2), finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set B : F[X] := Quotient.out (u : F[X] ⧸ Ideal.span {H / D})
  have hBcop : IsCoprime B (H / D) := by
    rw [← PaperLib.Polynomial.isUnit_quotient_span_mk_iff, Ideal.Quotient.mk_out]; exact u.isUnit
  rw [polyMulQuotMap_def, hΔ.isPolyPeriodicMod.out_mk (D * B), hΔ (D * B),
    polyGcd_mul_right_of_monic_dvd hDm.1 hDm.2 hBcop, ← map_mul (Ideal.Quotient.mk _),
    ← polyAddChar_def, polyAddChar_mul_dvd ψ G hH hDm.1 hDm.2 B, polyAddChar_def,
    map_mul (Ideal.Quotient.mk _), Ideal.Quotient.mk_out]

/-- Cauchy convolution `(Δ ⊗ δ)(G) = ∑_{A mod H} Δ(A) δ(G - A)` modulo `H`. -/
noncomputable def polyCauchyConv (H : F[X]) (Δ δ : F[X] → ℂ) (G : F[X]) : ℂ :=
  ∑ᶠ x : F[X] ⧸ Ideal.span {H}, Δ (Quotient.out x) * δ (G - Quotient.out x)

/-- Definitional unfolding of `polyCauchyConv`. -/
theorem polyCauchyConv_def (H : F[X]) (Δ δ : F[X] → ℂ) (G : F[X]) :
    polyCauchyConv H Δ δ G =
      ∑ᶠ x : F[X] ⧸ Ideal.span {H}, Δ (Quotient.out x) * δ (G - Quotient.out x) := by rfl

theorem isPolyPeriodicMod_polyCauchyConv {H : F[X]} {Δ δ : F[X] → ℂ}
    (hδ : IsPolyPeriodicMod H δ) : IsPolyPeriodicMod H (polyCauchyConv H Δ δ) := fun A B h ↦ by
  rw [polyCauchyConv_def, polyCauchyConv_def]
  congr 1; ext x; congr 1; exact hδ _ _ (by simpa [sub_sub_sub_cancel_right] using h)

/-- Convolution theorem for the polynomial DFT: `widehat{Δ ⊗ δ}(G) = Δ̂(G) δ̂(G)`. -/
theorem polyDft_polyCauchyConv [Finite F] {H : F[X]} (hH : H ≠ 0) (ψ : AddChar F ℂ)
    {Δ δ : F[X] → ℂ} (hδ : IsPolyPeriodicMod H δ) (G : F[X]) :
    polyDft ψ H (polyCauchyConv H Δ δ) G = polyDft ψ H Δ G * polyDft ψ H δ G := by
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  rw [polyDft_def, polyDft_def, polyDft_def]
  simp_rw [polyCauchyConv_def, finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ ?_
  rw [hδ (Quotient.out y - Quotient.out x) (Quotient.out (y - x))
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by simp [Ideal.Quotient.mk_out]))),
    Equiv.subRight_apply,
    show polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * y) =
        polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * x) *
          polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) G * (y - x)) by
      rw [← AddChar.map_add_eq_mul, ← mul_add, add_sub_cancel]]; ring

/-- `k`-fold Cauchy convolution modulo `H`, with `0`-fold identity `1_{H ∣ G}`. -/
noncomputable def polyFinCauchyConv (H : F[X]) : {k : ℕ} → (Fin k → F[X] → ℂ) → F[X] → ℂ
  | 0, _, G => by classical exact if H ∣ G then 1 else 0
  | _ + 1, fs, G => polyCauchyConv H (fs 0) (polyFinCauchyConv H (fun i ↦ fs i.succ)) G

@[simp] theorem polyFinCauchyConv_zero (H : F[X]) (fs : Fin 0 → F[X] → ℂ) (G : F[X])
    [Decidable (H ∣ G)] : polyFinCauchyConv H fs G = if H ∣ G then 1 else 0 := by
  unfold polyFinCauchyConv; split_ifs <;> rfl

@[simp] theorem polyFinCauchyConv_succ (H : F[X]) {k : ℕ} (fs : Fin (k + 1) → F[X] → ℂ)
    (G : F[X]) : polyFinCauchyConv H fs G =
      polyCauchyConv H (fs 0) (polyFinCauchyConv H (fun i ↦ fs i.succ)) G := by rfl

theorem isPolyPeriodicMod_polyFinCauchyConv {H : F[X]} {k : ℕ} (fs : Fin k → F[X] → ℂ) :
    IsPolyPeriodicMod H (polyFinCauchyConv H fs) := by
  induction k with
  | zero =>
    intro A B h; classical
    rw [polyFinCauchyConv_zero, polyFinCauchyConv_zero]
    exact polyIte_congr ⟨fun hA ↦ by simpa using dvd_sub hA h,
      fun hB ↦ by simpa using dvd_add h hB⟩ 1 0
  | succ k ih => exact isPolyPeriodicMod_polyCauchyConv (ih (fun i ↦ fs i.succ))

/-- `k`-fold convolution theorem for the polynomial DFT. -/
theorem polyDft_polyFinCauchyConv [Finite F] {H : F[X]} (hH : H ≠ 0) (ψ : AddChar F ℂ)
    {k : ℕ} (fs : Fin k → F[X] → ℂ) (G : F[X]) :
    polyDft ψ H (polyFinCauchyConv H fs) G = ∏ i, polyDft ψ H (fs i) G := by
  induction k with
  | zero =>
    classical
    have _ := PaperLib.Polynomial.finite_quotient_span hH
    let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
    rw [Finset.univ_eq_empty, Finset.prod_empty, polyDft_def, finsum_eq_sum_of_fintype,
      Finset.sum_eq_single (0 : F[X] ⧸ Ideal.span {H})
        (fun x _ hx ↦ by
          have hnot : ¬ H ∣ Quotient.out x := fun hd ↦ hx <| by
            rw [← Ideal.Quotient.mk_out x]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
          rw [polyFinCauchyConv_zero, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), zero_mul])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
      polyFinCauchyConv_zero, mul_zero, AddChar.map_zero_eq_one, mul_one,
      ite_eq_left_iff.mpr (fun h ↦ (h (Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.Quotient.mk_out 0)))).elim)]
  | succ k ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i ↦ fs i.succ),
      ← polyDft_polyCauchyConv hH ψ (isPolyPeriodicMod_polyFinCauchyConv _)]; rfl

/-- The indicator function `ρ_{H, H₁}(B)` equal to `1` if `(B, H)` is associated to `H₁` and `0`
otherwise. -/
noncomputable def polyGcdIndicator [DecidableEq F] (H H₁ B : F[X]) : ℂ := by
  classical exact if Associated (gcd B H) H₁ then 1 else 0

/-- Definitional unfolding of `polyGcdIndicator`. -/
theorem polyGcdIndicator_def [DecidableEq F] (H H₁ B : F[X])
    [Decidable (Associated (gcd B H) H₁)] :
    polyGcdIndicator H H₁ B = if Associated (gcd B H) H₁ then 1 else 0 := by
  unfold polyGcdIndicator; split_ifs <;> rfl

theorem isPolyEvenMod_polyGcdIndicator [DecidableEq F] (H H₁ : F[X]) :
    IsPolyEvenMod H (polyGcdIndicator H H₁) := fun G ↦ by
  classical
  rw [polyGcdIndicator_def, polyGcdIndicator_def]
  have hnorm := polyNormalize_eq_of_associated (associated_of_dvd_dvd
    (gcd_dvd_left (gcd G H) H) (dvd_gcd dvd_rfl (gcd_dvd_right G H)))
  rw [normalize_gcd, normalize_gcd] at hnorm; rw [hnorm]

/-- DFT of `ρ_{H, H₁}`: for `H ≠ 0`, `H₁ ≠ 0`, and `H₁ ∣ H`,
`widehat{ρ_{H, H₁}}(B) = η(B, H / H₁)`. -/
theorem polyDft_polyGcdIndicator [DecidableEq F] [Finite F] {H H₁ : F[X]} (hH : H ≠ 0)
    (hH₁ : H₁ ≠ 0) (hdiv : H₁ ∣ H) (ψ : AddChar F ℂ) (B : F[X]) :
    polyDft ψ H (polyGcdIndicator H H₁) B = polyRamanujanSum ψ B (H / H₁) := by
  classical
  have hmem : normalize H₁ ∈ monicDivisors H := (mem_monicDivisors_of_ne_zero hH).mpr
    ⟨Polynomial.monic_normalize hH₁, (associated_normalize H₁).symm.dvd_iff_dvd_left.mpr hdiv⟩
  have hgcd_self : ∀ D ∈ monicDivisors H, gcd D H = D := fun D hD ↦ by
    have hDm := (mem_monicDivisors_of_ne_zero hH).mp hD
    have hnorm := polyNormalize_eq_of_associated
      (associated_of_dvd_dvd (gcd_dvd_left _ _) (dvd_gcd dvd_rfl hDm.2))
    rwa [normalize_gcd, hDm.1.normalize_eq_self] at hnorm
  rw [polyDft_of_isPolyEvenMod hH ψ (isPolyEvenMod_polyGcdIndicator H H₁) B,
    Finset.sum_eq_single (normalize H₁)
      (fun D hD hne ↦ by
        have hnot : ¬ Associated D H₁ := fun ha ↦ hne <| by
          rw [← ((mem_monicDivisors_of_ne_zero hH).mp hD).1.normalize_eq_self]
          exact polyNormalize_eq_of_associated ha
        rw [polyGcdIndicator_def, hgcd_self D hD, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
          zero_mul])
      (fun hnot ↦ (hnot hmem).elim),
    polyGcdIndicator_def, hgcd_self _ hmem,
    ite_eq_left_iff.mpr (fun h ↦ (h (associated_normalize H₁).symm).elim), one_mul]
  exact polyRamanujanSum_associated_right ψ B (polyAssociated_div_of_associated Associated.rfl
    (associated_normalize H₁).symm ((associated_normalize H₁).symm.dvd_iff_dvd_left.mpr hdiv))

/-- The twisted orbicyclic sum
`I_H(A; H₁, …, H_n) = |H|⁻¹ ∑_{C mod H} (∏_i η(C, H_i)) E(A, H)(C)`. -/
noncomputable def polyTwistedOrbicyclic (ψ : AddChar F ℂ) (H A : F[X]) {n : ℕ}
    (Hs : Fin n → F[X]) : ℂ :=
  (Polynomial.polyNorm H : ℂ)⁻¹ *
    ∑ᶠ x : F[X] ⧸ Ideal.span {H},
      (∏ i, polyRamanujanSum ψ (Quotient.out x) (Hs i)) *
        polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x)

/-- Definitional unfolding of `polyTwistedOrbicyclic`. -/
theorem polyTwistedOrbicyclic_def (ψ : AddChar F ℂ) (H A : F[X]) {n : ℕ} (Hs : Fin n → F[X]) :
    polyTwistedOrbicyclic ψ H A Hs =
      (Polynomial.polyNorm H : ℂ)⁻¹ *
        ∑ᶠ x : F[X] ⧸ Ideal.span {H},
          (∏ i, polyRamanujanSum ψ (Quotient.out x) (Hs i)) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x) := by rfl

/-- The divisor-sum target `J_H(A; H₁, …, H_n)`:
`(∏_i |H_i|) / |[H₁, …, H_n]|` if `(H / [H₁, …, H_n]) ∣ A`, and `0` otherwise. -/
noncomputable def polyTwistedOrbicyclicSum [DecidableEq F] (H A : F[X]) {n : ℕ}
    (Hs : Fin n → F[X]) : ℂ := by
  classical
  exact if (H / Finset.univ.lcm Hs) ∣ A then
    (∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) / (Polynomial.polyNorm (Finset.univ.lcm Hs) : ℂ)
  else 0

/-- Definitional unfolding of `polyTwistedOrbicyclicSum`. -/
theorem polyTwistedOrbicyclicSum_def [DecidableEq F] (H A : F[X]) {n : ℕ} (Hs : Fin n → F[X])
    [Decidable ((H / Finset.univ.lcm Hs) ∣ A)] :
    polyTwistedOrbicyclicSum H A Hs =
      if (H / Finset.univ.lcm Hs) ∣ A then
        (∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) / (Polynomial.polyNorm (Finset.univ.lcm Hs) : ℂ)
      else 0 := by unfold polyTwistedOrbicyclicSum; split_ifs <;> rfl

/-- **Lemma 6.5** (`MI of E ff`): for `H ≠ 0`, `ψ ≠ 1`, nonzero `H₁, …, H_n` with
`[H₁, …, H_n] ∣ H`,
`∑_{D₁ ∣ H₁, …, D_n ∣ H_n} I_H(A; D₁, …, D_n) = J_H(A; H₁, …, H_n)`. -/
theorem sum_monicDivisors_polyTwistedOrbicyclic [DecidableEq F] [Finite F] {H : F[X]} (hH : H ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (A : F[X]) {n : ℕ} (Hs : Fin n → F[X])
    (hHs : ∀ i, Hs i ≠ 0) (hL : Finset.univ.lcm Hs ∣ H) :
    ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (Hs i)), polyTwistedOrbicyclic ψ H A D =
      polyTwistedOrbicyclicSum H A Hs := by
  classical
  have _ := PaperLib.Polynomial.finite_quotient_span hH
  let _ : Fintype (F[X] ⧸ Ideal.span {H}) := Fintype.ofFinite _
  set L : F[X] := Finset.univ.lcm Hs
  have hL0 : L ≠ 0 := fun h0 ↦ hH (zero_dvd_iff.mp (h0 ▸ hL))
  set L₀ : F[X] := normalize L
  have hL₀m : L₀.Monic := Polynomial.monic_normalize hL0
  have hL₀H : L₀ ∣ H := (associated_normalize L).symm.dvd_iff_dvd_left.mpr hL
  have hq0 : H / L₀ ≠ 0 := polyDiv_ne_zero_of_dvd hH hL₀H
  have _ := PaperLib.Polynomial.finite_quotient_span hq0
  let _ : Fintype (F[X] ⧸ Ideal.span {H / L₀}) := Fintype.ofFinite _
  simp_rw [polyTwistedOrbicyclic_def, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : F[X] ⧸ Ideal.span {H},
      ∑ D ∈ Fintype.piFinset (fun i ↦ monicDivisors (Hs i)),
          (∏ i, polyRamanujanSum ψ (Quotient.out x) (D i)) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x) =
        (if L ∣ Quotient.out x then ∏ i, (Polynomial.polyNorm (Hs i) : ℂ) else 0) *
          polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x) := by
    intro x
    rw [← Finset.sum_mul]; congr 1; rw [← Finset.prod_univ_sum]
    simp_rw [sum_monicDivisors_polyRamanujanSum (hHs _) hψ (Quotient.out x)]
    split_ifs with hLx
    · exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr
        (fun h ↦ (h (dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) hLx)).elim)
    · obtain ⟨i, hi⟩ : ∃ i, ¬ Hs i ∣ Quotient.out x := by
        by_contra hall; push Not at hall; exact hLx (Finset.lcm_dvd fun i _ ↦ hall i)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun h ↦ (hi h).elim))
  simp_rw [hinner]
  have hfilt :
      ∑ x : F[X] ⧸ Ideal.span {H},
          (if L ∣ Quotient.out x then ∏ i, (Polynomial.polyNorm (Hs i) : ℂ) else 0) *
            polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x) =
        (∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) *
          ∑ y : F[X] ⧸ Ideal.span {H / L₀},
            polyModAddChar (H / L₀) ψ (y * Ideal.Quotient.mk (Ideal.span {H / L₀}) A) := by
    trans (∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) *
      ∑ x ∈ Finset.univ.filter (fun x : F[X] ⧸ Ideal.span {H} ↦ L₀ ∣ Quotient.out x),
        polyModAddChar H ψ (Ideal.Quotient.mk (Ideal.span {H}) A * x)
    · rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [polyIte_congr (associated_normalize L).dvd_iff_dvd_left _ 0]; split_ifs <;> ring
    · congr 1
      exact (Finset.sum_nbij (polyMulQuotMap H L₀)
        (fun y _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact polyDvd_out_mulQuotMap hL₀H y)
        (fun _ _ _ _ h ↦ polyMulQuotMap_injective hL₀m.ne_zero hL₀H h)
        (fun x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨_, Finset.mem_coe.mpr (Finset.mem_univ _), polyExists_mulQuotMap_of_dvd hL₀H hx⟩)
        (fun y _ ↦ by
          rw [polyMulQuotMap_def, ← map_mul (Ideal.Quotient.mk _), ← polyAddChar_def,
            polyAddChar_mul_dvd ψ A hH hL₀m hL₀H (Quotient.out y), polyAddChar_def,
            map_mul (Ideal.Quotient.mk _), Ideal.Quotient.mk_out, mul_comm])).symm
  have hortho := sum_polyAddChar_eq hq0 hψ A; rw [finsum_eq_sum_of_fintype] at hortho
  rw [hfilt, hortho, polyTwistedOrbicyclicSum_def,
    polyIte_congr (polyAssociated_div_of_associated Associated.rfl (associated_normalize L).symm
      hL₀H).dvd_iff_dvd_left (Polynomial.polyNorm (H / L₀) : ℂ) 0]
  change (Polynomial.polyNorm H : ℂ)⁻¹ * ((∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) *
    if H / L ∣ A then (Polynomial.polyNorm (H / L₀) : ℂ) else 0) =
    if H / L ∣ A then (∏ i, (Polynomial.polyNorm (Hs i) : ℂ)) / (Polynomial.polyNorm L : ℂ) else 0
  split_ifs with hA
  · have hnormH : (Polynomial.polyNorm H : ℂ) =
        (Polynomial.polyNorm L : ℂ) * (Polynomial.polyNorm (H / L₀) : ℂ) := by
      have hm : Polynomial.polyNorm H = Polynomial.polyNorm L₀ * Polynomial.polyNorm (H / L₀) := by
        rw [← Polynomial.polyNorm_mul, polyMul_div_cancel_of_dvd hL₀H]
      rw [hm, Polynomial.polyNorm_associated (associated_normalize L).symm, Nat.cast_mul]
    have hLnorm0 : (Polynomial.polyNorm L : ℂ) ≠ 0 := by
      exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr hL0).ne'
    have hqnorm0 : (Polynomial.polyNorm (H / L₀) : ℂ) ≠ 0 := by
      exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr hq0).ne'
    rw [hnormH]; field_simp [hLnorm0, hqnorm0]
  · simp

end Papers.arxiv_2403_01914
