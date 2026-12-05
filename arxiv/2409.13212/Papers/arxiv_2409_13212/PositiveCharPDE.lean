module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2409_13212.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13212.CartierManin
import Papers.arxiv_2409_13212.LauricellaSeries

/-!
# Positive-Characteristic Lauricella PDEs for Cartier–Manin Coefficients

This module proves that the truncated Lauricella polynomials $\widetilde{\mathcal{F}}_{i, j}$ and
the genus-two Cartier–Manin matrix entries $c_{ip - j}$ ($1 \le i, j \le 2$) satisfy the
positive-characteristic Lauricella system of partial differential equations
$\mathcal{D}_\ell^{(j)} c_{ip - j} = 0$ and $\mathcal{D}_{\ell, m} c_{ip - j} = 0$ over
$\mathbb{F}_p$ and over every field $K$ of odd prime characteristic $p$.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `thm:PDEinPositiveChar` (`Proof_ver.tex:296-309, 1038, 1073-1183`):
  `truncLauricella_annihilated_by_op`, `truncLauricella_annihilated_by_auxOp`,
  `cartierManinCoeff_annihilated_by_op`, `cartierManinCoeff_annihilated_by_auxOp`,
  `cartierManinCoeff_annihilated_by_op_field`, `cartierManinCoeff_annihilated_by_auxOp_field`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open MvPolynomial Finsupp

section OperatorAlgebra

/-- Additivity of the Lauricella differential operator $\mathcal{D}_\ell$ on polynomials. -/
theorem lauricellaOp_add {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (f g : MvPolynomial (Fin 3) R) :
    lauricellaOp a b c ℓ (f + g) = lauricellaOp a b c ℓ f + lauricellaOp a b c ℓ g := by
  ext n; simp only [coeff_lauricellaOp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

/-- Scalar linearity of the Lauricella differential operator $\mathcal{D}_\ell$ on polynomials. -/
theorem lauricellaOp_C_mul {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (r : R) (f : MvPolynomial (Fin 3) R) :
    lauricellaOp a b c ℓ (C r * f) = C r * lauricellaOp a b c ℓ f := by
  ext n; simp only [coeff_lauricellaOp, MvPolynomial.coeff_C_mul]; ring

/-- Additivity of the auxiliary Lauricella differential operator $\mathcal{D}_{\ell, m}$ on
polynomials. -/
theorem lauricellaAuxOp_add {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (f g : MvPolynomial (Fin 3) R) :
    lauricellaAuxOp b ℓ m (f + g) = lauricellaAuxOp b ℓ m f + lauricellaAuxOp b ℓ m g := by
  ext n; simp only [coeff_lauricellaAuxOp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring

/-- Scalar linearity of the auxiliary Lauricella differential operator $\mathcal{D}_{\ell, m}$ on
polynomials. -/
theorem lauricellaAuxOp_C_mul {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (r : R) (f : MvPolynomial (Fin 3) R) :
    lauricellaAuxOp b ℓ m (C r * f) = C r * lauricellaAuxOp b ℓ m f := by
  ext n; simp only [coeff_lauricellaAuxOp, MvPolynomial.coeff_C_mul]; ring

/-- Additivity of the specialized differential operator $\mathcal{D}_\ell^{(j)}$. -/
theorem lauricellaOpCharP_add {K : Type*} [Field K]
    (j : Fin 2) (ℓ : Fin 3) (f g : MvPolynomial (Fin 3) K) :
    lauricellaOpCharP j ℓ (f + g) = lauricellaOpCharP j ℓ f + lauricellaOpCharP j ℓ g :=
  lauricellaOp_add _ _ _ ℓ f g

/-- Scalar linearity of the specialized differential operator $\mathcal{D}_\ell^{(j)}$. -/
theorem lauricellaOpCharP_C_mul {K : Type*} [Field K]
    (j : Fin 2) (ℓ : Fin 3) (r : K) (f : MvPolynomial (Fin 3) K) :
    lauricellaOpCharP j ℓ (C r * f) = C r * lauricellaOpCharP j ℓ f :=
  lauricellaOp_C_mul _ _ _ ℓ r f

/-- Additivity of the specialized auxiliary differential operator $\mathcal{D}_{\ell, m}$. -/
theorem lauricellaAuxOpHalf_add {K : Type*} [Field K]
    (ℓ m : Fin 3) (f g : MvPolynomial (Fin 3) K) :
    lauricellaAuxOpHalf ℓ m (f + g) = lauricellaAuxOpHalf ℓ m f + lauricellaAuxOpHalf ℓ m g :=
  lauricellaAuxOp_add _ ℓ m f g

/-- Scalar linearity of the specialized auxiliary differential operator
$\mathcal{D}_{\ell, m}$. -/
theorem lauricellaAuxOpHalf_C_mul {K : Type*} [Field K]
    (ℓ m : Fin 3) (r : K) (f : MvPolynomial (Fin 3) K) :
    lauricellaAuxOpHalf ℓ m (C r * f) = C r * lauricellaAuxOpHalf ℓ m f :=
  lauricellaAuxOp_C_mul _ ℓ m r f

/-- Base change of the Lauricella differential operator $\mathcal{D}_\ell$ along a ring
homomorphism. -/
theorem map_lauricellaOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (lauricellaOp a b c ℓ f) =
      lauricellaOp (φ a) (fun k ↦ φ (b k)) (φ c) ℓ (MvPolynomial.map φ f) := by
  ext n
  simp only [MvPolynomial.coeff_map, coeff_lauricellaOp, map_sub, map_mul, map_add, map_one,
    map_natCast]

/-- Base change of the auxiliary Lauricella differential operator $\mathcal{D}_{\ell, m}$ along a
ring homomorphism. -/
theorem map_lauricellaAuxOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Fin 3 → R) (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (lauricellaAuxOp b ℓ m f) =
      lauricellaAuxOp (fun k ↦ φ (b k)) ℓ m (MvPolynomial.map φ f) := by
  ext n
  simp only [MvPolynomial.coeff_map, coeff_lauricellaAuxOp, map_sub, map_mul, map_add, map_one,
    map_natCast]

/-- Base change of $\mathcal{D}_\ell^{(j)}$ along a field homomorphism. -/
theorem map_lauricellaOpCharP {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (j : Fin 2) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.map φ (lauricellaOpCharP j ℓ f) =
      lauricellaOpCharP j ℓ (MvPolynomial.map φ f) := by
  rw [lauricellaOpCharP_def, lauricellaOpCharP_def, map_lauricellaOp]
  simp only [map_sub, map_div₀, map_inv₀, map_add, map_one, map_natCast, map_ofNat]

/-- Base change of $\mathcal{D}_{\ell, m}$ with $(b_1, b_2, b_3) = (1/2, 1/2, 1/2)$ along a field
homomorphism. -/
theorem map_lauricellaAuxOpHalf {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.map φ (lauricellaAuxOpHalf ℓ m f) =
      lauricellaAuxOpHalf ℓ m (MvPolynomial.map φ f) := by
  rw [lauricellaAuxOpHalf_def, lauricellaAuxOpHalf_def, map_lauricellaAuxOp]
  simp only [map_inv₀, map_ofNat]

end OperatorAlgebra

section ModularHelpers

private theorem odd_prime_spec {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) + 1 = p ∧ 3 ≤ p := by
  have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have h2 := (Fact.out : p.Prime).two_le
  exact ⟨by omega, by omega⟩

private theorem not_dvd_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ¬ p ∣ 2 := fun h ↦
  hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out : p.Prime).two_le)

private theorem zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  exact not_dvd_two hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))

private theorem zmod_half_add_e {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p)⁻¹ + (((p - 1) / 2 : ℕ) : ZMod p) = 0 := by
  obtain ⟨h2e, _⟩ := odd_prime_spec hp2
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  apply mul_left_cancel₀ h2ne
  rw [mul_zero, mul_add, mul_inv_cancel₀ h2ne, add_comm]
  have hcast : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by
    rw [h2e, ZMod.natCast_self]
  simpa [Nat.cast_add, Nat.cast_mul] using hcast

private theorem zmod_paramA_add_paramD {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    ((5 : ZMod p) / 2 - (j.val + 1 : ZMod p)) + (truncParamD p i j : ZMod p) = 0 := by
  obtain ⟨h2e, hge3⟩ := odd_prime_spec hp2
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hnat : 2 * truncParamD p i j + 5 = (5 - 2 * (i.val + 1)) * p + 2 * (j.val + 1) := by
    fin_cases i <;> fin_cases j <;> simp only [truncParamD_def] <;> omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self,
    mul_zero, zero_add] at hcast
  apply mul_left_cancel₀ h2ne
  rw [mul_zero, mul_add, mul_sub, mul_div_cancel₀ _ h2ne]
  linear_combination hcast

private theorem zmod_paramC_add_multiDeg_of_boundary {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {i j : Fin 2} {m : ℕ} (hm : m + 1 + (p - 1) / 2 = truncParamD p i j) :
    (3 - (j.val + 1 : ZMod p)) + (m : ZMod p) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  have hhalf := zmod_half_add_e hp2
  have had := zmod_paramA_add_paramD hp2 i j
  have hcast := congrArg (Nat.cast : ℕ → ZMod p) hm
  push_cast at hcast
  have h52 : (5 : ZMod p) / 2 - (2 : ZMod p)⁻¹ = 2 := by
    apply mul_left_cancel₀ h2ne
    rw [mul_sub, mul_div_cancel₀ _ h2ne, mul_inv_cancel₀ h2ne]
    norm_num
  linear_combination had - hhalf + hcast - h52

private theorem not_dvd_den_one {p : ℕ} [Fact p.Prime] : ¬ p ∣ (1 : ℚ).den := by
  simpa using (Fact.out : p.Prime).not_dvd_one

private theorem not_dvd_den_natCast {p : ℕ} [Fact p.Prime] (m : ℕ) : ¬ p ∣ (m : ℚ).den := by
  simpa using (Fact.out : p.Prime).not_dvd_one

private theorem not_dvd_den_add {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := by
  have hden : ¬ (p : ℤ) ∣ ((a.den * b.den : ℕ) : ℤ) := fun h ↦
    ((Fact.out : p.Prime).dvd_mul.mp (Int.natCast_dvd_natCast.mp h)).elim ha hb
  refine not_dvd_den_of_mul_eq (a := a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) hden ?_
  push_cast
  rw [← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]
  ring

private theorem not_dvd_den_div_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ¬ p ∣ ((a : ℚ) / 2).den :=
  not_dvd_den_of_mul_eq (a := a) (b := (2 : ℕ))
    (fun h ↦ not_dvd_two hp2 (Int.natCast_dvd_natCast.mp h)) (by push_cast; ring)

private theorem not_dvd_den_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ p ∣ ((1 : ℚ) / 2).den := by
  simpa using not_dvd_den_div_two hp2 1

private theorem ratToZMod_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ratToZMod p ((1 : ℚ) / 2) = (2 : ZMod p)⁻¹ := by
  have h := ratToZMod_div_of_nat (a := 1) (b := 2) (not_dvd_two hp2)
  simpa using h

private theorem not_dvd_den_truncParamA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : Fin 2) :
    ¬ p ∣ (truncParamA j).den := by
  fin_cases j
  · change ¬ p ∣ (truncParamA 0).den
    rw [truncParamA_zero]
    simpa using not_dvd_den_div_two hp2 3
  · change ¬ p ∣ (truncParamA 1).den
    rw [truncParamA_one]
    exact not_dvd_den_half hp2

private theorem ratToZMod_truncParamA {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : Fin 2) :
    ratToZMod p (truncParamA j) = (5 : ZMod p) / 2 - (j.val + 1 : ZMod p) := by
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  fin_cases j
  · change ratToZMod p (truncParamA 0) = (5 : ZMod p) / 2 - ((0 : ℕ) + 1 : ZMod p)
    rw [truncParamA_zero]
    have h := ratToZMod_div_of_nat (a := 3) (b := 2) (not_dvd_two hp2)
    simp only [Nat.cast_ofNat] at h
    rw [h]
    field_simp [h2ne]
    ring
  · change ratToZMod p (truncParamA 1) = (5 : ZMod p) / 2 - ((1 : ℕ) + 1 : ZMod p)
    rw [truncParamA_one, ratToZMod_half hp2]
    field_simp [h2ne]
    ring

private theorem not_dvd_den_truncParamC {p : ℕ} [Fact p.Prime] (j : Fin 2) :
    ¬ p ∣ (truncParamC j).den := by
  fin_cases j
  · change ¬ p ∣ (truncParamC 0).den
    rw [truncParamC_zero]
    simpa using not_dvd_den_natCast (p := p) 2
  · change ¬ p ∣ (truncParamC 1).den
    rw [truncParamC_one]
    simpa using not_dvd_den_natCast (p := p) 1

private theorem ratToZMod_truncParamC {p : ℕ} [Fact p.Prime] (j : Fin 2) :
    ratToZMod p (truncParamC j) = (3 : ZMod p) - (j.val + 1 : ZMod p) := by
  fin_cases j
  · change ratToZMod p (truncParamC 0) = (3 : ZMod p) - ((0 : ℕ) + 1 : ZMod p)
    rw [truncParamC_zero, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ratToZMod_natCast]
    norm_num
  · change ratToZMod p (truncParamC 1) = (3 : ZMod p) - ((1 : ℕ) + 1 : ZMod p)
    rw [truncParamC_one, ratToZMod_one]
    norm_num

private theorem truncParamB_eq_half : truncParamB = (1 : ℚ) / 2 := rfl

private theorem eq_half_of_mem_of_not_mem {p : ℕ} {i j : Fin 2} {ℓ m : Fin 3}
    {n : Fin 3 →₀ ℕ} (hm : n + Finsupp.single m 1 ∈ truncSupport p i j)
    (hℓ : n + Finsupp.single ℓ 1 ∉ truncSupport p i j) :
    n ℓ = (p - 1) / 2 := by
  rcases mem_truncSupport_iff.mp hm with ⟨hbd, hlo, hhi⟩
  have hdeg_eq : multiDeg (n + Finsupp.single ℓ 1) = multiDeg (n + Finsupp.single m 1) := by
    simp only [multiDeg_add, multiDeg_single]
  have hn_le : ∀ k : Fin 3, n k ≤ (p - 1) / 2 := fun k ↦
    le_trans (Nat.le_add_right _ _) (by simpa [Finsupp.add_apply] using hbd k)
  by_contra hne
  have hlt : n ℓ < (p - 1) / 2 := Nat.lt_of_le_of_ne (hn_le ℓ) hne
  apply hℓ
  refine mem_truncSupport_iff.mpr ⟨fun k ↦ ?_, hdeg_eq ▸ hlo, hdeg_eq ▸ hhi⟩
  by_cases hk : k = ℓ
  · subst hk
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk, add_zero]
    exact hn_le k

end ModularHelpers

section PositiveCharPDEs

/-- Each truncated Lauricella polynomial $\widetilde{\mathcal{F}}_{i, j}$ over $\mathbb{F}_p$ is
annihilated by the partial differential operator $\mathcal{D}_\ell^{(j)}$. -/
theorem truncLauricella_annihilated_by_op {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) (ℓ : Fin 3) :
    lauricellaOpCharP j ℓ (truncLauricella p i j) = 0 := by
  ext n
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, lauricellaOpCharP_def, coeff_lauricellaOp,
    coeff_truncLauricella, coeff_truncLauricella]
  by_cases hn : n ∈ truncSupport p i j
  · by_cases hn' : n + Finsupp.single ℓ 1 ∈ truncSupport p i j
    · -- Case 1: both `n` and `n + e_ℓ` lie in `truncSupport p i j`
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn' h), ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
        sub_eq_zero]
      have hrec := congrArg (ratToZMod p) (truncCoeffQ_add_single_mul i j ℓ n)
      have h1_den : ¬ p ∣ ((n ℓ : ℚ) + 1).den :=
        not_dvd_den_add (not_dvd_den_natCast (n ℓ)) not_dvd_den_one
      have hc_den : ¬ p ∣ (truncParamC j + (multiDeg n : ℚ)).den :=
        not_dvd_den_add (not_dvd_den_truncParamC j) (not_dvd_den_natCast (multiDeg n))
      have hb_den : ¬ p ∣ (truncParamB + (n ℓ : ℚ)).den :=
        not_dvd_den_add (truncParamB_eq_half ▸ not_dvd_den_half hp2) (not_dvd_den_natCast (n ℓ))
      have ha_den : ¬ p ∣ (truncParamA j + (multiDeg n : ℚ)).den :=
        not_dvd_den_add (not_dvd_den_truncParamA hp2 j) (not_dvd_den_natCast (multiDeg n))
      rw [ratToZMod_mul (not_dvd_den_mul h1_den hc_den) (not_dvd_den_truncCoeffQ hp2 hn'),
        ratToZMod_mul h1_den hc_den,
        ratToZMod_add (not_dvd_den_natCast (n ℓ)) not_dvd_den_one,
        ratToZMod_add (not_dvd_den_truncParamC j) (not_dvd_den_natCast (multiDeg n)),
        ratToZMod_mul (not_dvd_den_mul hb_den ha_den) (not_dvd_den_truncCoeffQ hp2 hn),
        ratToZMod_mul hb_den ha_den,
        ratToZMod_add (truncParamB_eq_half ▸ not_dvd_den_half hp2) (not_dvd_den_natCast (n ℓ)),
        ratToZMod_add (not_dvd_den_truncParamA hp2 j) (not_dvd_den_natCast (multiDeg n)),
        truncParamB_eq_half, ratToZMod_half hp2, ratToZMod_truncParamA hp2 j,
        ratToZMod_truncParamC j, ratToZMod_natCast, ratToZMod_natCast, ratToZMod_one] at hrec
      exact hrec
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn'), mul_zero, zero_sub, neg_eq_zero]
      by_cases hne : n ℓ = (p - 1) / 2
      · -- Case 2: `n ℓ = (p - 1) / 2`
        rw [hne, zmod_half_add_e hp2, zero_mul, zero_mul]
      · -- Case 4: `n ∈ truncSupport`, `n + e_ℓ ∉ truncSupport`, and `n ℓ < (p - 1) / 2`
        rcases mem_truncSupport_iff.mp hn with ⟨hbd, hlo, hhi⟩
        have hlt : n ℓ < (p - 1) / 2 := Nat.lt_of_le_of_ne (hbd ℓ) hne
        have hbd' : ∀ k : Fin 3, (n + Finsupp.single ℓ 1 : Fin 3 →₀ ℕ) k ≤ (p - 1) / 2 :=
          fun k ↦ by
            by_cases hk : k = ℓ
            · subst hk
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk, add_zero]
              exact hbd k
        have hlo' : truncParamD p i j ≤ multiDeg (n + Finsupp.single ℓ 1) + (p - 1) / 2 := by
          rw [multiDeg_add, multiDeg_single]
          omega
        have hdeg_gt : ¬ multiDeg (n + Finsupp.single ℓ 1) ≤ truncParamD p i j := fun h ↦
          hn' (mem_truncSupport_iff.mpr ⟨hbd', hlo', h⟩)
        rw [multiDeg_add, multiDeg_single] at hdeg_gt
        have hdeg_eq : multiDeg n = truncParamD p i j := by omega
        rw [hdeg_eq, zmod_paramA_add_paramD hp2 i j, mul_zero, zero_mul]
  · by_cases hn' : n + Finsupp.single ℓ 1 ∈ truncSupport p i j
    · -- Case 3: `n ∉ truncSupport` and `n + e_ℓ ∈ truncSupport`
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), mul_zero, sub_zero]
      rcases mem_truncSupport_iff.mp hn' with ⟨hbd', hlo', hhi'⟩
      rw [multiDeg_add, multiDeg_single] at hlo' hhi'
      have hbd : ∀ k : Fin 3, n k ≤ (p - 1) / 2 := fun k ↦
        le_trans (Nat.le_add_right _ _) (by simpa [Finsupp.add_apply] using hbd' k)
      have hlo_not : ¬ truncParamD p i j ≤ multiDeg n + (p - 1) / 2 := fun h ↦
        hn (mem_truncSupport_iff.mpr ⟨hbd, h, by omega⟩)
      have hbdry : multiDeg n + 1 + (p - 1) / 2 = truncParamD p i j := by omega
      rw [zmod_paramC_add_multiDeg_of_boundary hp2 hbdry, mul_zero, zero_mul]
    · -- Case 5: neither `n` nor `n + e_ℓ` lies in `truncSupport`
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn), mul_zero, mul_zero, sub_self]

/-- Each truncated Lauricella polynomial $\widetilde{\mathcal{F}}_{i, j}$ over $\mathbb{F}_p$ is
annihilated by every auxiliary partial differential operator $\mathcal{D}_{\ell, m}$. -/
theorem truncLauricella_annihilated_by_auxOp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) (ℓ m : Fin 3) :
    lauricellaAuxOpHalf ℓ m (truncLauricella p i j) = 0 := by
  ext n
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, lauricellaAuxOpHalf_def,
    coeff_lauricellaAuxOp, coeff_truncLauricella, coeff_truncLauricella]
  by_cases hm : n + Finsupp.single m 1 ∈ truncSupport p i j
  · by_cases hℓ : n + Finsupp.single ℓ 1 ∈ truncSupport p i j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h),
        sub_eq_zero]
      have hrec := congrArg (ratToZMod p) (truncCoeffQ_cross_mul i j ℓ m n)
      have hℓ_half : ¬ p ∣ ((1 : ℚ) / 2 + (n ℓ : ℚ)).den :=
        not_dvd_den_add (not_dvd_den_half hp2) (not_dvd_den_natCast (n ℓ))
      have hm_one : ¬ p ∣ ((n m : ℚ) + 1).den :=
        not_dvd_den_add (not_dvd_den_natCast (n m)) not_dvd_den_one
      have hℓ_one : ¬ p ∣ ((n ℓ : ℚ) + 1).den :=
        not_dvd_den_add (not_dvd_den_natCast (n ℓ)) not_dvd_den_one
      have hm_half : ¬ p ∣ ((1 : ℚ) / 2 + (n m : ℚ)).den :=
        not_dvd_den_add (not_dvd_den_half hp2) (not_dvd_den_natCast (n m))
      rw [ratToZMod_mul (not_dvd_den_mul hℓ_half hm_one) (not_dvd_den_truncCoeffQ hp2 hm),
        ratToZMod_mul hℓ_half hm_one,
        ratToZMod_add (not_dvd_den_half hp2) (not_dvd_den_natCast (n ℓ)),
        ratToZMod_add (not_dvd_den_natCast (n m)) not_dvd_den_one,
        ratToZMod_mul (not_dvd_den_mul hℓ_one hm_half) (not_dvd_den_truncCoeffQ hp2 hℓ),
        ratToZMod_mul hℓ_one hm_half,
        ratToZMod_add (not_dvd_den_natCast (n ℓ)) not_dvd_den_one,
        ratToZMod_add (not_dvd_den_half hp2) (not_dvd_den_natCast (n m)),
        ratToZMod_half hp2, ratToZMod_natCast, ratToZMod_natCast, ratToZMod_one] at hrec
      linear_combination hrec
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ), mul_zero, sub_zero,
        eq_half_of_mem_of_not_mem hm hℓ, zmod_half_add_e hp2, zero_mul, zero_mul]
  · by_cases hℓ : n + Finsupp.single ℓ 1 ∈ truncSupport p i j
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_zero, zero_sub, neg_eq_zero,
        eq_half_of_mem_of_not_mem hℓ hm, zmod_half_add_e hp2, zero_mul, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ), mul_zero, mul_zero, sub_self]

/-- Each genus-two Cartier–Manin matrix entry $c_{ip - j}$ over $\mathbb{F}_p$ is annihilated by
the partial differential operator $\mathcal{D}_\ell^{(j)}$. -/
theorem cartierManinCoeff_annihilated_by_op {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) (ℓ : Fin 3) :
    lauricellaOpCharP j ℓ
      (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  rw [cartierManinCoeff_eq_smul_truncLauricella hp2 i j, lauricellaOpCharP_C_mul,
    truncLauricella_annihilated_by_op hp2 i j ℓ, mul_zero]

/-- Each genus-two Cartier–Manin matrix entry $c_{ip - j}$ over $\mathbb{F}_p$ is annihilated by
every auxiliary partial differential operator $\mathcal{D}_{\ell, m}$. -/
theorem cartierManinCoeff_annihilated_by_auxOp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) (ℓ m : Fin 3) :
    lauricellaAuxOpHalf ℓ m
      (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  rw [cartierManinCoeff_eq_smul_truncLauricella hp2 i j, lauricellaAuxOpHalf_C_mul,
    truncLauricella_annihilated_by_auxOp hp2 i j ℓ m, mul_zero]

/-- Each genus-two Cartier–Manin matrix entry $c_{ip - j}$ over an arbitrary field $K$ of odd
prime characteristic $p$ is annihilated by $\mathcal{D}_\ell^{(j)}$. -/
theorem cartierManinCoeff_annihilated_by_op_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] (i j : Fin 2) (ℓ : Fin 3) :
    lauricellaOpCharP j ℓ (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  rw [← map_cartierManinCoeff (ZMod.castHom dvd_rfl K), ← map_lauricellaOpCharP,
    cartierManinCoeff_annihilated_by_op hp2 i j ℓ, map_zero]

/-- Each genus-two Cartier–Manin matrix entry $c_{ip - j}$ over an arbitrary field $K$ of odd
prime characteristic $p$ is annihilated by $\mathcal{D}_{\ell, m}$. -/
theorem cartierManinCoeff_annihilated_by_auxOp_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] (i j : Fin 2) (ℓ m : Fin 3) :
    lauricellaAuxOpHalf ℓ m (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  rw [← map_cartierManinCoeff (ZMod.castHom dvd_rfl K), ← map_lauricellaAuxOpHalf,
    cartierManinCoeff_annihilated_by_auxOp hp2 i j ℓ m, map_zero]

end PositiveCharPDEs

end Papers.arxiv_2409_13212
