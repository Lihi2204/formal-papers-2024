module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2410_13053.Kronecker

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Auxiliary Polynomial, Northcott, and Subspace-Avoidance Lemmas for the Masser Bound

This module provides the self-contained algebraic and geometric building blocks used in
`Papers.arxiv_2410_13053.MasserBound` to prove an effective Masser-type generating bound for the
multiplicative relation lattice `multRelSet β`:

* Computable leading-coefficient, degree, and Cauchy bounds on `IPoly 1`, and the reciprocal
  polynomial `reciprocalPoly` mapping roots of `Re β` to roots `β` and `β⁻¹`.
* Explicit Kronecker/Northcott count `northcottCount D₀` of algebraic integers in a number field
  of degree `≤ D₀` whose complex conjugates all have modulus `≤ 2`, yielding an explicit exponent
  `(northcottCount D₀)!` annihilating all roots of unity in `K`.
* Degree bound for finite field extensions `ℚ(β_1, …, β_l)`.
* Subspace-avoidance pigeonhole (`exists_ker_basis_bounded`) producing a full basis of bounded
  integer vectors in the kernel of a real linear map with an integer discreteness gap.

## Main definitions

* `Papers.arxiv_2410_13053.ip1LeadCoeffAbs`, `ip1DegBound`, `intCauchyBound`
* `Papers.arxiv_2410_13053.reciprocalPoly`
* `Papers.arxiv_2410_13053.northcottCount`

## Main results

* `Papers.arxiv_2410_13053.natDegree_reciprocalPoly_and_leadingCoeff`, `aeval_reciprocalPoly`,
  `norm_le_of_aeval_reciprocalPoly`, `isIntegral_leadingCoeff_natAbs_mul`
* `Papers.arxiv_2410_13053.card_le_northcottCount`, `pow_factorial_northcottCount_eq_one`
* `Papers.arxiv_2410_13053.adjoin_range_finrank_le`
* `Papers.arxiv_2410_13053.exists_ker_basis_bounded`
-/

namespace Papers.arxiv_2410_13053

open Polynomial NumberField
open scoped IntermediateField

public section

/-! ### Computable integer polynomial data and reciprocal polynomials -/

/-- Last nonzero coefficient's absolute value in a coefficient list (defaulting to `1`). -/
def lastNonzeroAbsAux : List (IPoly 0) → ℕ → ℕ
  | [], acc => acc
  | c :: cs, acc =>
    let a := c.valZero.natAbs
    lastNonzeroAbsAux cs (if a = 0 then acc else a)

/-- Computable leading-coefficient magnitude `|(ip1ToIntPoly p).leadingCoeff|` for nonzero `p`. -/
def ip1LeadCoeffAbs (p : IPoly 1) : ℕ :=
  lastNonzeroAbsAux p.coeffs 1

/-- Computable upper bound on `(ip1ToIntPoly p).natDegree` (always `≥ 1`). -/
def ip1DegBound (p : IPoly 1) : ℕ :=
  max 1 p.coeffs.length

/-- Computable Cauchy bound `1 + ∑ |c_k|` on the modulus of every complex root of `p : IPoly 1`. -/
def intCauchyBound (p : IPoly 1) : ℕ :=
  1 + p.coeffs.foldl (fun acc c ↦ acc + c.valZero.natAbs) 0

private theorem lastNonzeroAbsAux_pos (cs : List (IPoly 0)) (acc : ℕ) (hacc : 0 < acc) :
    0 < lastNonzeroAbsAux cs acc := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    simp only [lastNonzeroAbsAux]
    split_ifs with h
    · exact ih acc hacc
    · exact ih c.valZero.natAbs (Nat.pos_of_ne_zero h)

/-- `ip1LeadCoeffAbs p` is always strictly positive. -/
theorem ip1LeadCoeffAbs_pos (p : IPoly 1) : 0 < ip1LeadCoeffAbs p :=
  lastNonzeroAbsAux_pos p.coeffs 1 zero_lt_one

private theorem lastNonzeroAbsAux_all_zero (cs : List (IPoly 0)) (acc : ℕ)
    (h : ∀ c ∈ cs, c.valZero = 0) : lastNonzeroAbsAux cs acc = acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [lastNonzeroAbsAux]
    have hc : c.valZero.natAbs = 0 := by rw [h c (by simp)]; rfl
    simp only [hc, ↓reduceIte]
    exact ih acc fun d hd ↦ h d (by simp [hd])

private theorem lastNonzeroAbsAux_append (cs₁ cs₂ : List (IPoly 0)) (acc : ℕ) :
    lastNonzeroAbsAux (cs₁ ++ cs₂) acc = lastNonzeroAbsAux cs₂ (lastNonzeroAbsAux cs₁ acc) := by
  induction cs₁ generalizing acc with
  | nil => rfl
  | cons c cs₁ ih =>
    simp only [List.cons_append, lastNonzeroAbsAux]
    exact ih _

/-- For a nonzero `p : IPoly 1`, `ip1LeadCoeffAbs p` equals `(ip1ToIntPoly p).leadingCoeff.natAbs`.
-/
theorem ip1LeadCoeffAbs_eq_natAbs_leadingCoeff {p : IPoly 1} (hp : ip1ToIntPoly p ≠ 0) :
    ip1LeadCoeffAbs p = (ip1ToIntPoly p).leadingCoeff.natAbs := by
  set d := (ip1ToIntPoly p).natDegree
  have hlc_ne : (ip1ToIntPoly p).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd_lt : d < p.coeffs.length := by
    by_contra hge
    push Not at hge
    have hc0 : (ip1ToIntPoly p).coeff d = 0 := by
      rw [coeff_ip1ToIntPoly, upCoeff_eq_zero_of_ge p (by rw [upLen_eq_length_coeffs]; exact hge)]
      have h0 : ipToMvPoly (ipZero 0) = MvPolynomial.C (ipZero 0).valZero :=
        ipToMvPoly_zero_dim (ipZero 0)
      rw [ipToMvPoly_zero] at h0
      exact MvPolynomial.C_injective (Fin 0) ℤ (by simpa using h0.symm)
    exact hlc_ne hc0
  have hsplit : p.coeffs = p.coeffs.take d ++ [p.coeffs[d]'hd_lt] ++ p.coeffs.drop (d + 1) := by
    calc p.coeffs
        = p.coeffs.take d ++ p.coeffs.drop d := (List.take_append_drop d p.coeffs).symm
      _ = p.coeffs.take d ++ [p.coeffs[d]'hd_lt] ++ p.coeffs.drop (d + 1) := by
          rw [List.drop_eq_getElem_cons hd_lt, List.append_assoc, List.singleton_append]
  unfold ip1LeadCoeffAbs
  rw [hsplit, lastNonzeroAbsAux_append, lastNonzeroAbsAux_append]
  have hdrop0 : ∀ c ∈ p.coeffs.drop (d + 1), c.valZero = 0 := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rw [List.getElem_drop]
    have hidx : d + 1 + j < p.coeffs.length := by
      rw [List.length_drop] at hj; omega
    have hcoeff0 : (ip1ToIntPoly p).coeff (d + 1 + j) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rwa [coeff_ip1ToIntPoly, upCoeff_of_lt p hidx] at hcoeff0
  rw [lastNonzeroAbsAux_all_zero _ _ hdrop0]
  simp only [lastNonzeroAbsAux]
  have hcoeff_d : (p.coeffs[d]'hd_lt).valZero = (ip1ToIntPoly p).leadingCoeff := by
    change (p.coeffs[d]'hd_lt).valZero = (ip1ToIntPoly p).coeff d
    rw [coeff_ip1ToIntPoly, upCoeff_of_lt p hd_lt]
  rw [hcoeff_d]
  have hne : (ip1ToIntPoly p).leadingCoeff.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hlc_ne
  simp only [hne, ↓reduceIte]

/-- `(ip1ToIntPoly p).natDegree ≤ p.coeffs.length`. -/
theorem natDegree_ip1ToIntPoly_le_length (p : IPoly 1) :
    (ip1ToIntPoly p).natDegree ≤ p.coeffs.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_ip1ToIntPoly, upCoeff_eq_zero_of_ge p (by rw [upLen_eq_length_coeffs]; omega)]
  have h0 : ipToMvPoly (ipZero 0) = MvPolynomial.C (ipZero 0).valZero :=
    ipToMvPoly_zero_dim (ipZero 0)
  rw [ipToMvPoly_zero] at h0
  exact MvPolynomial.C_injective (Fin 0) ℤ (by simpa using h0.symm)

/-- `(ip1ToIntPoly p).natDegree ≤ ip1DegBound p`. -/
theorem natDegree_ip1ToIntPoly_le_ip1DegBound (p : IPoly 1) :
    (ip1ToIntPoly p).natDegree ≤ ip1DegBound p :=
  (natDegree_ip1ToIntPoly_le_length p).trans (le_max_right 1 _)

/-- Reciprocal polynomial `R(X) = (2 X)^m Q((X + X⁻¹) / 2) ∈ ℤ[X]` associated to `Q ∈ ℤ[X]`. -/
noncomputable def reciprocalPoly (Q : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ Finset.range (Q.natDegree + 1),
    Polynomial.C (Q.coeff j * 2 ^ (Q.natDegree - j)) *
      Polynomial.X ^ (Q.natDegree - j) * (Polynomial.X ^ 2 + 1) ^ j

/-- Degree, leading coefficient, and nonzeroness of `reciprocalPoly Q`. -/
theorem natDegree_reciprocalPoly_and_leadingCoeff {Q : ℤ[X]} (hQ : Q ≠ 0) :
    (reciprocalPoly Q).natDegree = 2 * Q.natDegree ∧
      (reciprocalPoly Q).leadingCoeff = Q.leadingCoeff ∧
      reciprocalPoly Q ≠ 0 := by
  set m := Q.natDegree
  have hsq_deg : (Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hterm_deg : ∀ j ∈ Finset.range m,
      (Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j) *
        (Polynomial.X ^ 2 + 1) ^ j).natDegree < 2 * m := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : (Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j) *
        (Polynomial.X ^ 2 + 1) ^ j).natDegree ≤
        (Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j)).natDegree +
        ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ j).natDegree := Polynomial.natDegree_mul_le
    have h2 : (Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j)).natDegree ≤
        (Polynomial.C (Q.coeff j * 2 ^ (m - j))).natDegree +
        (Polynomial.X ^ (m - j) : ℤ[X]).natDegree := Polynomial.natDegree_mul_le
    have h3 : ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ j).natDegree ≤ 2 * j := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      rw [hsq_deg]; omega
    have hXdeg : (Polynomial.X ^ (m - j) : ℤ[X]).natDegree = m - j :=
      Polynomial.natDegree_X_pow (m - j)
    have hCdeg : (Polynomial.C (Q.coeff j * 2 ^ (m - j)) : ℤ[X]).natDegree = 0 :=
      Polynomial.natDegree_C _
    rw [hCdeg, hXdeg] at h2
    omega
  have hsum_deg : (∑ j ∈ Finset.range m,
      Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j) *
        (Polynomial.X ^ 2 + 1) ^ j).natDegree < 2 * m ∨
      (∑ j ∈ Finset.range m,
        Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j) *
          (Polynomial.X ^ 2 + 1) ^ j) = 0 := by
    by_cases h0 : (∑ j ∈ Finset.range m,
        Polynomial.C (Q.coeff j * 2 ^ (m - j)) * Polynomial.X ^ (m - j) *
          (Polynomial.X ^ 2 + 1) ^ j) = 0
    · exact Or.inr h0
    · left
      have hne : (Finset.range m).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        exact h0 (by rw [he]; simp)
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (show (⊥ : ℕ) < 2 * m by
        obtain ⟨j, hj⟩ := hne
        have := Finset.mem_range.mp hj
        change 0 < 2 * m
        omega)).mpr hterm_deg
  have hmon1 : (Polynomial.X ^ 2 + 1 : ℤ[X]).Monic :=
    (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
  have hmonic : ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ m).Monic := hmon1.pow m
  have hdeg_pow : ((Polynomial.X ^ 2 + 1 : ℤ[X]) ^ m).natDegree = 2 * m := by
    rw [hmon1.natDegree_pow, hsq_deg]; ring
  have htop_eq : Polynomial.C (Q.coeff m * 2 ^ (m - m)) * Polynomial.X ^ (m - m) *
      (Polynomial.X ^ 2 + 1) ^ m = Polynomial.C Q.leadingCoeff * (Polynomial.X ^ 2 + 1) ^ m := by
    have hcoeff : Q.coeff m = Q.leadingCoeff := rfl
    rw [Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one, hcoeff]
  have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have htop_deg : (Polynomial.C Q.leadingCoeff * (Polynomial.X ^ 2 + 1) ^ m).natDegree =
      2 * m := by
    rw [Polynomial.natDegree_C_mul hlc_ne, hdeg_pow]
  have htop_lc : (Polynomial.C Q.leadingCoeff * (Polynomial.X ^ 2 + 1) ^ m).leadingCoeff =
      Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  have hR_split : reciprocalPoly Q =
      (∑ j ∈ Finset.range m, Polynomial.C (Q.coeff j * 2 ^ (m - j)) *
        Polynomial.X ^ (m - j) * (Polynomial.X ^ 2 + 1) ^ j) +
      Polynomial.C Q.leadingCoeff * (Polynomial.X ^ 2 + 1) ^ m := by
    unfold reciprocalPoly
    rw [Finset.sum_range_succ, htop_eq]
  rcases hsum_deg with hlt | hzero
  · have hdegR : (reciprocalPoly Q).natDegree = 2 * m := by
      rw [hR_split, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [htop_deg]; exact hlt),
        htop_deg]
    have hlcR : (reciprocalPoly Q).leadingCoeff = Q.leadingCoeff := by
      rw [hR_split,
        Polynomial.leadingCoeff_add_of_degree_lt
          (Polynomial.degree_lt_degree (by rw [htop_deg]; exact hlt)),
        htop_lc]
    refine ⟨hdegR, hlcR, ?_⟩
    intro hR0
    rw [hR0, Polynomial.leadingCoeff_zero] at hlcR
    exact hlc_ne hlcR.symm
  · have hR_eq : reciprocalPoly Q = Polynomial.C Q.leadingCoeff * (Polynomial.X ^ 2 + 1) ^ m := by
      rw [hR_split, hzero, zero_add]
    refine ⟨by rw [hR_eq, htop_deg], by rw [hR_eq, htop_lc], ?_⟩
    rw [hR_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlc_ne) hmonic.ne_zero

/-- Evaluation identity `aeval z (reciprocalPoly Q) = (2 * z)^m * aeval ((z + z⁻¹)/2) Q`. -/
theorem aeval_reciprocalPoly (Q : ℤ[X]) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z (reciprocalPoly Q) =
      (2 * z) ^ Q.natDegree * Polynomial.aeval ((z + z⁻¹) / 2) Q := by
  set m := Q.natDegree
  have hQ_eval : Polynomial.aeval ((z + z⁻¹) / 2) Q =
      ∑ j ∈ Finset.range (m + 1), (Q.coeff j : ℂ) * ((z + z⁻¹) / 2) ^ j := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  rw [hQ_eval, Finset.mul_sum]
  unfold reciprocalPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hterm : Polynomial.aeval z (Polynomial.C (Q.coeff j * 2 ^ (m - j)) *
      Polynomial.X ^ (m - j) * (Polynomial.X ^ 2 + 1) ^ j) =
      (Q.coeff j : ℂ) * 2 ^ (m - j) * z ^ (m - j) * (z ^ 2 + 1) ^ j := by
    simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_X,
      eq_intCast, map_intCast, map_ofNat]
  rw [hterm]
  have hpow : (2 * z) ^ m = (2 * z) ^ (m - j) * (2 * z) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have hmul : (2 * z) ^ j * ((z + z⁻¹) / 2) ^ j = (z ^ 2 + 1) ^ j := by
    rw [← mul_pow]
    congr 1
    field_simp [hz]
  calc (Q.coeff j : ℂ) * 2 ^ (m - j) * z ^ (m - j) * (z ^ 2 + 1) ^ j
      = (2 * z) ^ (m - j) * ((Q.coeff j : ℂ) * ((2 * z) ^ j * ((z + z⁻¹) / 2) ^ j)) := by
          rw [hmul, mul_pow]; ring
    _ = ((2 * z) ^ (m - j) * (2 * z) ^ j) * ((Q.coeff j : ℂ) * ((z + z⁻¹) / 2) ^ j) := by ring
    _ = (2 * z) ^ m * ((Q.coeff j : ℂ) * ((z + z⁻¹) / 2) ^ j) := by rw [← hpow]

/-- Complex Cauchy bound: every complex root of nonzero `p : IPoly 1` has
`‖z‖ ≤ intCauchyBound p`. -/
theorem norm_le_intCauchyBound_complex {p : IPoly 1} (hp : ip1ToIntPoly p ≠ 0) {z : ℂ}
    (hroot : Polynomial.aeval z (ip1ToIntPoly p) = 0) :
    ‖z‖ ≤ (intCauchyBound p : ℝ) := by
  have hsum_eq : ∀ (l : List (IPoly 0)) (init : ℕ),
      l.foldl (fun acc c ↦ acc + c.valZero.natAbs) init =
        init + (l.map fun c ↦ c.valZero.natAbs).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons c cs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  set q := ip1ToIntPoly p
  set d := q.natDegree
  have hlc_ne : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_ge1 : (1 : ℝ) ≤ ‖(q.coeff d : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hlc_ne
  by_cases hz1 : ‖z‖ ≤ 1
  · have h1 : (1 : ℝ) ≤ (intCauchyBound p : ℝ) := by
      unfold intCauchyBound; push_cast; linarith
    exact hz1.trans h1
  · push Not at hz1
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hqC, Polynomial.aeval_C] at hroot
      have : q.coeff 0 = 0 := Int.cast_eq_zero.mp hroot
      exact hlc_ne (by simpa [hd0] using this)
    have hsum_zero : (q.coeff d : ℂ) * z ^ d +
        ∑ k ∈ Finset.range d, (q.coeff k : ℂ) * z ^ k = 0 := by
      have hev := Polynomial.eval₂_eq_sum_range (f := Int.castRingHom ℂ) (p := q) (x := z)
      rw [Finset.sum_range_succ] at hev
      have hroot' : Polynomial.eval₂ (Int.castRingHom ℂ) z q = 0 := by
        simpa [Polynomial.aeval_def] using hroot
      rw [hroot'] at hev
      have hcongr : ∑ k ∈ Finset.range d, (Int.castRingHom ℂ) (q.coeff k) * z ^ k =
          ∑ k ∈ Finset.range d, (q.coeff k : ℂ) * z ^ k := rfl
      rw [hcongr] at hev
      change (q.coeff d : ℂ) * z ^ d + ∑ k ∈ Finset.range d, (q.coeff k : ℂ) * z ^ k = 0
      linear_combination -hev
    have hbound1 : ‖(q.coeff d : ℂ)‖ * ‖z‖ ^ d ≤
        (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * ‖z‖ ^ (d - 1) := by
      have heq : ‖(q.coeff d : ℂ)‖ * ‖z‖ ^ d =
          ‖∑ k ∈ Finset.range d, (q.coeff k : ℂ) * z ^ k‖ := by
        have hneg : (q.coeff d : ℂ) * z ^ d = -∑ k ∈ Finset.range d, (q.coeff k : ℂ) * z ^ k :=
          eq_neg_of_add_eq_zero_left hsum_zero
        rw [← norm_pow, ← norm_mul, hneg, norm_neg]
      rw [heq, Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact pow_le_pow_right₀ hz1.le (by have := Finset.mem_range.mp hk; omega)
    have hpow_pos : (0 : ℝ) < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
    have hpow_split : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    have hz_le_sum : ‖z‖ ≤ ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| := by
      have h2 : ‖z‖ * ‖z‖ ^ (d - 1) ≤
          (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * ‖z‖ ^ (d - 1) :=
        calc ‖z‖ * ‖z‖ ^ (d - 1)
            = 1 * ‖z‖ ^ d := by rw [one_mul, hpow_split]
          _ ≤ ‖(q.coeff d : ℂ)‖ * ‖z‖ ^ d :=
            mul_le_mul_of_nonneg_right hlc_ge1 (pow_nonneg (norm_nonneg z) d)
          _ ≤ (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * ‖z‖ ^ (d - 1) := hbound1
      exact le_of_mul_le_mul_right h2 hpow_pos
    have hsum_le : ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| ≤ (intCauchyBound p : ℝ) := by
      have hlen_le : d ≤ p.coeffs.length := natDegree_ip1ToIntPoly_le_length p
      have hsub : ∑ k ∈ Finset.range d, (q.coeff k).natAbs ≤
          (p.coeffs.map fun c ↦ c.valZero.natAbs).sum := by
        have hlist_sum : (p.coeffs.map fun c ↦ c.valZero.natAbs).sum =
            ∑ k ∈ Finset.range p.coeffs.length, (upCoeff p k).valZero.natAbs := by
          have haux : ∀ (l : List (IPoly 0)),
              (l.map fun c ↦ c.valZero.natAbs).sum =
                ∑ k ∈ Finset.range l.length, (l.getD k (ipZero 0)).valZero.natAbs := by
            intro l
            induction l with
            | nil => simp
            | cons c cs ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih,
                add_comm]
              simp
          rw [haux p.coeffs]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k < p.coeffs.length := Finset.mem_range.mp hk
          rw [upCoeff_of_lt p hkl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
            Option.getD_some]
        rw [hlist_sum]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hlen_le))
        refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [coeff_ip1ToIntPoly]
      have hcast : ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| =
          ((∑ k ∈ Finset.range d, (q.coeff k).natAbs : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [hcast]
      unfold intCauchyBound
      rw [hsum_eq, zero_add]
      exact_mod_cast le_trans hsub (Nat.le_add_left _ _)
    exact hz_le_sum.trans hsum_le

/-- Every complex root `z` of `reciprocalPoly (ip1ToIntPoly p)` satisfies
`‖z‖ ≤ 2 * intCauchyBound p + 1`. -/
theorem norm_le_of_aeval_reciprocalPoly {p : IPoly 1} (hp : ip1ToIntPoly p ≠ 0) {z : ℂ}
    (hroot : Polynomial.aeval z (reciprocalPoly (ip1ToIntPoly p)) = 0) :
    ‖z‖ ≤ 2 * (intCauchyBound p : ℝ) + 1 := by
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) (intCauchyBound p)]
  · push Not at hz1
    have hznz : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; linarith
    rw [aeval_reciprocalPoly _ hznz] at hroot
    have h2z_ne : (2 * z) ^ (ip1ToIntPoly p).natDegree ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero hznz)
    have hQroot : Polynomial.aeval ((z + z⁻¹) / 2) (ip1ToIntPoly p) = 0 :=
      (mul_eq_zero.mp hroot).resolve_left h2z_ne
    have hw := norm_le_intCauchyBound_complex hp hQroot
    have hhalf : ‖(z + z⁻¹) / 2‖ = ‖z + z⁻¹‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
    rw [hhalf] at hw
    have hinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz1.le
    have htri : ‖z‖ - ‖z⁻¹‖ ≤ ‖z + z⁻¹‖ := by
      have := norm_sub_norm_le z (-z⁻¹)
      simpa [sub_neg_eq_add, norm_neg] using this
    linarith

/-- If `aeval z R = 0` for a nonzero `R : ℤ[X]`, then `|R.leadingCoeff| * z` is integral over `ℤ`.
-/
theorem isIntegral_leadingCoeff_natAbs_mul {A : Type*} [CommRing A] {R : ℤ[X]}
    {z : A} (hz : Polynomial.aeval z R = 0) :
    IsIntegral ℤ ((R.leadingCoeff.natAbs : A) * z) := by
  set d := R.natDegree
  set a := R.leadingCoeff
  have hint_a : IsIntegral ℤ ((a : A) * z) := by
    by_cases hd0 : d = 0
    · have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have ha_eq : a = R.coeff 0 := by
        change R.coeff d = R.coeff 0
        rw [hd0]
      have h0 : (a : A) = 0 := by
        rw [hRC, Polynomial.aeval_C, eq_intCast] at hz
        rwa [ha_eq]
      rw [h0, zero_mul]
      exact isIntegral_zero
    · let S : ℤ[X] :=
        Polynomial.X ^ d +
          ∑ k ∈ Finset.range d, Polynomial.C (R.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k
      refine ⟨S, ?_, ?_⟩
      · have hsum_deg : (∑ k ∈ Finset.range d,
            Polynomial.C (R.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k).degree <
            (d : WithBot ℕ) := by
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦ ?_
          have hkd : k < d := Finset.mem_range.mp hk
          calc (Polynomial.C (R.coeff k * a ^ (d - 1 - k)) * Polynomial.X ^ k).degree
              ≤ (Polynomial.C (R.coeff k * a ^ (d - 1 - k))).degree +
                (Polynomial.X ^ k : ℤ[X]).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (k : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
            _ < (d : WithBot ℕ) := by rw [zero_add]; exact_mod_cast hkd
        have hmon : (Polynomial.X ^ d : ℤ[X]).Monic := Polynomial.monic_X_pow d
        have hdegX : (Polynomial.X ^ d : ℤ[X]).degree = (d : WithBot ℕ) := Polynomial.degree_X_pow d
        change S.leadingCoeff = 1
        dsimp only [S]
        rw [Polynomial.leadingCoeff_add_of_degree_lt' (by rwa [hdegX])]
        exact hmon.leadingCoeff
      · have halg_eq : algebraMap ℤ A = Int.castRingHom A := RingHom.ext_int _ _
        rw [halg_eq]
        have hev : Polynomial.eval₂ (Int.castRingHom A) ((a : A) * z) S =
            (a : A) ^ (d - 1) * Polynomial.eval₂ (Int.castRingHom A) z R := by
          let ev := Polynomial.eval₂RingHom (Int.castRingHom A) ((a : A) * z)
          change ev S = _
          simp only [S, map_add, map_pow, map_sum, map_mul]
          have hevX : ev Polynomial.X = (a : A) * z := Polynomial.eval₂_X _ _
          have hevC : ∀ c : ℤ, ev (Polynomial.C c) = (c : A) := fun c ↦ Polynomial.eval₂_C _ _
          simp only [hevX, hevC]
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum,
            add_comm (∑ i ∈ Finset.range R.natDegree, _)]
          congr 1
          · rw [mul_pow]
            have hp : (a : A) ^ d = (a : A) ^ (d - 1) * (a : A) := by
              have hd1 : d = (d - 1) + 1 := by omega
              conv_lhs => rw [hd1, pow_succ]
            rw [hp]
            have ha_eq : (Int.castRingHom A) (R.coeff d) = (a : A) := rfl
            rw [ha_eq]; ring
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkd : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
            rw [mul_pow]
            have hp : (a : A) ^ (d - 1 - k) * (a : A) ^ k = (a : A) ^ (d - 1) := by
              rw [← pow_add, Nat.sub_add_cancel hkd]
            calc (R.coeff k : A) * (a : A) ^ (d - 1 - k) * ((a : A) ^ k * z ^ k)
                = ((a : A) ^ (d - 1 - k) * (a : A) ^ k) * ((R.coeff k : A) * z ^ k) := by ring
              _ = (a : A) ^ (d - 1) * ((Int.castRingHom A) (R.coeff k) * z ^ k) := by
                  rw [hp]; rfl
        rw [hev]
        have hzero : Polynomial.eval₂ (Int.castRingHom A) z R = 0 := by
          rw [← halg_eq]
          simpa [Polynomial.aeval_def] using hz
        rw [hzero, mul_zero]
  rcases Int.natAbs_eq a with hpos | hneg
  · have hcast : ((a.natAbs : ℕ) : A) = (a : A) := by
      have := congrArg (Int.cast (R := A)) hpos.symm
      simpa using this
    rwa [hcast]
  · have hcast : ((a.natAbs : ℕ) : A) = -(a : A) := by
      have := congrArg (Int.cast (R := A)) (neg_eq_iff_eq_neg.mpr hneg).symm
      simpa using this
    rw [hcast, neg_mul]
    exact hint_a.neg

/-! ### Explicit Kronecker/Northcott count of bounded algebraic integers -/

/-- Explicit upper bound `D₀ * (2 * 3^D₀ + 1)^(D₀ + 1)` on the number of algebraic integers
`x ∈ 𝓞 K` whose complex conjugates all satisfy `‖σ x‖ ≤ 2`, in a number field of degree `≤ D₀`. -/
def northcottCount (D₀ : ℕ) : ℕ :=
  D₀ * (2 * 3 ^ D₀ + 1) ^ (D₀ + 1)

theorem northcottCount_pos {D₀ : ℕ} (hD₀ : 1 ≤ D₀) : 0 < northcottCount D₀ := by
  unfold northcottCount
  positivity

private theorem sum_norm_coeff_prod_X_sub_C_le (rs : Multiset ℂ)
    (hrs : ∀ r ∈ rs, ‖r‖ ≤ 2) :
    ∀ k : ℕ, ‖((rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff k‖ ≤ 3 ^ rs.card := by
  suffices hsum :
      ∑ k ∈ Finset.range (rs.card + 1),
        ‖((rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff k‖ ≤ 3 ^ rs.card by
    intro k
    by_cases hk : k ≤ rs.card
    · refine le_trans ?_ hsum
      exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))
    · have hdeg : ((rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree ≤ rs.card := by
        calc ((rs.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree
            ≤ ((rs.map fun r ↦ Polynomial.X - Polynomial.C r).map Polynomial.natDegree).sum :=
              Polynomial.natDegree_multiset_prod_le _
          _ = (rs.map fun _ ↦ 1).sum := by congr 1; simp
          _ = rs.card := by simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      positivity
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons r rs ih =>
    have hr : ‖r‖ ≤ 2 := hrs r (Multiset.mem_cons_self r rs)
    have hih := ih fun s hs ↦ hrs s (Multiset.mem_cons_of_mem hs)
    set Q : ℂ[X] := (rs.map fun s ↦ Polynomial.X - Polynomial.C s).prod
    have hprod : ((r ::ₘ rs).map fun s ↦ Polynomial.X - Polynomial.C s).prod =
        (Polynomial.X - Polynomial.C r) * Q := by
      simp [Q]
    have hdegQ : Q.natDegree ≤ rs.card := by
      calc Q.natDegree
          ≤ ((rs.map fun s ↦ Polynomial.X - Polynomial.C s).map Polynomial.natDegree).sum :=
            Polynomial.natDegree_multiset_prod_le _
        _ = (rs.map fun _ ↦ 1).sum := by congr 1; simp
        _ = rs.card := by simp
    rw [hprod, Multiset.card_cons]
    have hcoeff : ∀ k : ℕ, ‖((Polynomial.X - Polynomial.C r) * Q).coeff k‖ ≤
        (if k = 0 then 0 else ‖Q.coeff (k - 1)‖) + 2 * ‖Q.coeff k‖ := by
      intro k
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      | succ k =>
        simp only [Polynomial.coeff_X_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        calc ‖Q.coeff k - r * Q.coeff (k + 1)‖
            ≤ ‖Q.coeff k‖ + ‖r * Q.coeff (k + 1)‖ := norm_sub_le _ _
          _ = ‖Q.coeff k‖ + ‖r‖ * ‖Q.coeff (k + 1)‖ := by rw [norm_mul]
          _ ≤ ‖Q.coeff k‖ + 2 * ‖Q.coeff (k + 1)‖ := by gcongr
    have hsum1 : ∑ k ∈ Finset.range (rs.card + 1 + 1),
        (if k = 0 then (0 : ℝ) else ‖Q.coeff (k - 1)‖) =
        ∑ k ∈ Finset.range (rs.card + 1), ‖Q.coeff k‖ := by
      rw [Finset.sum_range_succ']; simp
    have hsum2 : ∑ k ∈ Finset.range (rs.card + 1 + 1), ‖Q.coeff k‖ =
        ∑ k ∈ Finset.range (rs.card + 1), ‖Q.coeff k‖ := by
      rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero,
        add_zero]
    calc ∑ k ∈ Finset.range (rs.card + 1 + 1), ‖((Polynomial.X - Polynomial.C r) * Q).coeff k‖
        ≤ ∑ k ∈ Finset.range (rs.card + 1 + 1),
            ((if k = 0 then 0 else ‖Q.coeff (k - 1)‖) + 2 * ‖Q.coeff k‖) :=
          Finset.sum_le_sum fun k _ ↦ hcoeff k
      _ = (∑ k ∈ Finset.range (rs.card + 1 + 1), if k = 0 then (0 : ℝ) else ‖Q.coeff (k - 1)‖) +
            2 * ∑ k ∈ Finset.range (rs.card + 1 + 1), ‖Q.coeff k‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 3 * ∑ k ∈ Finset.range (rs.card + 1), ‖Q.coeff k‖ := by rw [hsum1, hsum2]; ring
      _ ≤ 3 * 3 ^ rs.card := by linarith
      _ = 3 ^ (rs.card + 1) := by rw [pow_succ']

private theorem exists_algHom_eq_of_isRoot_minpoly {K : Type*} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) {r : ℂ}
    (hr : Polynomial.aeval r (minpoly ℤ x) = 0) :
    ∃ σ : K →ₐ[ℚ] ℂ, σ x = r := by
  have hxQ : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hminQ : Polynomial.aeval r (minpoly ℚ x) = 0 := by
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hx
    rw [heq, Polynomial.aeval_map_algebraMap]
    exact hr
  let pb := IntermediateField.adjoin.powerBasis hxQ
  let f₀ : ℚ⟮x⟯ →ₐ[ℚ] ℂ := pb.lift r (by
    change Polynomial.aeval r (minpoly ℚ pb.gen) = 0
    have hgen : pb.gen = ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ := rfl
    have hmin_eq : minpoly ℚ pb.gen = minpoly ℚ x := by
      rw [hgen]
      exact (minpoly.algHom_eq (IntermediateField.val ℚ⟮x⟯) Subtype.val_injective _).symm
    rwa [hmin_eq])
  let _ : Algebra ℚ⟮x⟯ ℂ := f₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ ℚ⟮x⟯ ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ ℂ q = f₀ (algebraMap ℚ ℚ⟮x⟯ q)
    exact (f₀.commutes q).symm
  let σ₀ : K →ₐ[ℚ⟮x⟯] ℂ := IsAlgClosed.lift
  refine ⟨σ₀.restrictScalars ℚ, ?_⟩
  rw [AlgHom.restrictScalars_apply]
  exact (σ₀.commutes pb.gen).trans (pb.lift_gen r _)

/-- In any number field `K` with `finrank ℚ K ≤ D₀`, every finite set `F : Finset K` of algebraic
integers whose complex conjugates all satisfy `‖σ x‖ ≤ 2` has `F.card ≤ northcottCount D₀`. -/
theorem card_le_northcottCount {K : Type*} [Field K] [NumberField K] {D₀ : ℕ}
    (hD : Module.finrank ℚ K ≤ D₀) (F : Finset K)
    (hInt : ∀ x ∈ F, IsIntegral ℤ x)
    (hConj : ∀ x ∈ F, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 2) :
    F.card ≤ northcottCount D₀ := by
  classical
  have hDeg : ∀ x ∈ F, (minpoly ℤ x).natDegree ≤ D₀ := by
    intro x hx
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) (hInt x hx)
    have hd1 : (minpoly ℤ x).natDegree = (minpoly ℚ x).natDegree := by
      rw [heq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    rw [hd1]
    have hle : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ K := by
      have h1 : (minpoly ℚ x).natDegree = Module.finrank ℚ ℚ⟮x⟯ :=
        (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)).symm
      rw [h1]
      exact Submodule.finrank_le (ℚ⟮x⟯.toSubalgebra.toSubmodule)
    exact hle.trans hD
  have hCoeff : ∀ x ∈ F, ∀ k : ℕ,
      (minpoly ℤ x).coeff k ∈ Finset.Icc (-(3 ^ D₀ : ℤ)) (3 ^ D₀) := by
    intro x hx k
    set P : ℤ[X] := minpoly ℤ x
    have hmon : P.Monic := minpoly.monic (hInt x hx)
    set PC : ℂ[X] := P.map (Int.castRingHom ℂ)
    have hmonC : PC.Monic := hmon.map _
    have hsplit : PC.Splits := IsAlgClosed.splits PC
    have hPC_eq : PC = (PC.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have h1 := hsplit.eq_prod_roots
      rw [hmonC.leadingCoeff, Polynomial.C_1, one_mul] at h1
      exact h1
    have hroots_le : ∀ r ∈ PC.roots, ‖r‖ ≤ 2 := by
      intro r hr
      have hr_root : Polynomial.aeval r P = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots hmonC.ne_zero).mp hr
      obtain ⟨σ, hσ⟩ := exists_algHom_eq_of_isRoot_minpoly (hInt x hx) hr_root
      rw [← hσ]
      exact hConj x hx σ
    have hcard_roots : PC.roots.card ≤ D₀ := by
      calc PC.roots.card
          ≤ PC.natDegree := Polynomial.card_roots' PC
        _ ≤ P.natDegree := Polynomial.natDegree_map_le
        _ ≤ D₀ := hDeg x hx
    have hbound : ‖PC.coeff k‖ ≤ (3 : ℝ) ^ D₀ := by
      rw [hPC_eq]
      calc ‖((PC.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff k‖
          ≤ 3 ^ PC.roots.card := sum_norm_coeff_prod_X_sub_C_le PC.roots hroots_le k
        _ ≤ 3 ^ D₀ := pow_le_pow_right₀ (by norm_num) hcard_roots
    have hcoeff_eq : ‖PC.coeff k‖ = |(P.coeff k : ℝ)| := by
      simp [PC, Complex.norm_intCast]
    rw [hcoeff_eq] at hbound
    have habs : |P.coeff k| ≤ (3 ^ D₀ : ℤ) := by exact_mod_cast hbound
    rw [Finset.mem_Icc]
    exact abs_le.mp habs
  let Img := F.image (minpoly ℤ)
  have hfiber : ∀ P ∈ Img, (F.filter fun x ↦ minpoly ℤ x = P).card ≤ D₀ := by
    intro P hP
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hP
    set QK : K[X] := (minpoly ℤ x₀).map (Int.castRingHom K)
    have hQK_ne : QK ≠ 0 := ((minpoly.monic (hInt x₀ hx₀)).map (Int.castRingHom K)).ne_zero
    have hsub : (F.filter fun x ↦ minpoly ℤ x = minpoly ℤ x₀).val ⊆ QK.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_filter] at hx
      rw [Polynomial.mem_roots hQK_ne, Polynomial.IsRoot.def]
      have haev := minpoly.aeval ℤ x
      rw [hx.2, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
      exact haev
    have hcard_le : (F.filter fun x ↦ minpoly ℤ x = minpoly ℤ x₀).card ≤ QK.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    calc (F.filter fun x ↦ minpoly ℤ x = minpoly ℤ x₀).card
        ≤ QK.roots.card := hcard_le
      _ ≤ QK.natDegree := Polynomial.card_roots' QK
      _ ≤ (minpoly ℤ x₀).natDegree := Polynomial.natDegree_map_le
      _ ≤ D₀ := hDeg x₀ hx₀
  have hImg_card : Img.card ≤ (2 * 3 ^ D₀ + 1) ^ (D₀ + 1) := by
    let B : Finset ℤ := Finset.Icc (-(3 ^ D₀ : ℤ)) (3 ^ D₀)
    let f : ℤ[X] → Fin (D₀ + 1) → ℤ := fun P k ↦ P.coeff k.val
    have hinj : Set.InjOn f Img := by
      intro P₁ hP₁ P₂ hP₂ heq
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hP₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hP₂
      ext k
      by_cases hk : k ≤ D₀
      · exact congrFun heq ⟨k, by omega⟩
      · push Not at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hDeg x₁ hx₁) hk),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hDeg x₂ hx₂) hk)]
    have hmaps : ∀ P ∈ Img, f P ∈ Fintype.piFinset (fun _ : Fin (D₀ + 1) ↦ B) := by
      intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      rw [Fintype.mem_piFinset]
      intro k
      exact hCoeff x hx k.val
    calc Img.card
        = (Img.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Fintype.piFinset (fun _ : Fin (D₀ + 1) ↦ B)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = ∏ _ : Fin (D₀ + 1), B.card := Fintype.card_piFinset _
      _ = B.card ^ (D₀ + 1) := by simp
      _ = (2 * 3 ^ D₀ + 1) ^ (D₀ + 1) := by
          congr 1
          simp only [B, Int.card_Icc]
          have hnn : (0 : ℤ) ≤ (3 : ℤ) ^ D₀ := by positivity
          have hcast : ((3 : ℕ) ^ D₀ : ℤ) = (3 : ℤ) ^ D₀ := by push_cast; rfl
          omega
  calc F.card
      = ∑ P ∈ Img, (F.filter fun x ↦ minpoly ℤ x = P).card :=
        Finset.card_eq_sum_card_image (minpoly ℤ) F
    _ ≤ ∑ _ ∈ Img, D₀ := Finset.sum_le_sum hfiber
    _ = Img.card * D₀ := by simp
    _ ≤ (2 * 3 ^ D₀ + 1) ^ (D₀ + 1) * D₀ := Nat.mul_le_mul_right D₀ hImg_card
    _ = northcottCount D₀ := by rw [northcottCount, mul_comm]

/-- Every finite-order element `ζ` in a number field `K` of degree `≤ D₀` satisfies
`ζ ^ (northcottCount D₀)! = 1`. -/
theorem pow_factorial_northcottCount_eq_one {K : Type*} [Field K] [NumberField K]
    {D₀ : ℕ} (hD : Module.finrank ℚ K ≤ D₀) {ζ : K} (hζ : IsOfFinOrder ζ) :
    ζ ^ (northcottCount D₀).factorial = 1 := by
  classical
  have hord_pos : 0 < orderOf ζ := hζ.orderOf_pos
  have hζ_nz : ζ ≠ 0 := by
    intro h0
    obtain ⟨m, hmpos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    rw [h0, zero_pow hmpos.ne'] at hpow
    exact zero_ne_one hpow
  let F : Finset K := (Finset.range (orderOf ζ)).image fun j ↦ ζ ^ j
  have hF_card : F.card = orderOf ζ := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb heq
      have ha' : a < orderOf ζ := Finset.mem_range.mp ha
      have hb' : b < orderOf ζ := Finset.mem_range.mp hb
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : ζ ^ (b - a) = 1 := by
          have : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
          exact mul_left_cancel₀ (pow_ne_zero a hζ_nz) this
        have := orderOf_le_of_pow_eq_one (by omega) hpow
        omega
      · have hpow : ζ ^ (a - b) = 1 := by
          have : ζ ^ b * ζ ^ (a - b) = ζ ^ b * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, heq.symm]
          exact mul_left_cancel₀ (pow_ne_zero b hζ_nz) this
        have := orderOf_le_of_pow_eq_one (by omega) hpow
        omega
  have hζ_int : IsIntegral ℤ ζ := by
    obtain ⟨m, hmpos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hmpos.ne', ?_⟩
    simp [hpow]
  have hζ_norm : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ζ‖ ≤ 1 := by
    intro σ
    obtain ⟨m, hmpos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    have h1 : ‖σ ζ‖ ^ m = 1 := by
      rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) < ‖σ ζ‖ ^ m := one_lt_pow₀ hgt hmpos.ne'
    linarith
  have hF_le : F.card ≤ northcottCount D₀ := by
    refine card_le_northcottCount hD F ?_ ?_
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hζ_int.pow j
    · intro x hx σ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [map_pow, norm_pow]
      calc ‖σ ζ‖ ^ j ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) (hζ_norm σ) j
        _ = 1 := one_pow j
        _ ≤ 2 := by norm_num
  have hord_le : orderOf ζ ≤ northcottCount D₀ := by rwa [← hF_card]
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hord_pos hord_le)

/-! ### Finite-dimensionality and degree bound of `ℚ(β_1, …, β_l)` -/

theorem adjoin_range_finrank_le {l : ℕ} (β : Fin l → ℂ) (degB : Fin l → ℕ)
    (halg : ∀ i, IsAlgebraic ℚ (β i) ∧ (minpoly ℚ (β i)).natDegree ≤ degB i) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range β)) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range β)) ≤ ∏ i : Fin l, degB i := by
  induction l with
  | zero =>
    have hbot : IntermediateField.adjoin ℚ (Set.range β) = ⊥ := by
      rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
    rw [hbot]
    refine ⟨inferInstance, ?_⟩
    simp [IntermediateField.finrank_bot]
  | succ l ih =>
    let β' : Fin l → ℂ := fun i ↦ β i.castSucc
    let degB' : Fin l → ℕ := fun i ↦ degB i.castSucc
    obtain ⟨hfd', hfin'⟩ := ih β' degB' fun i ↦ halg i.castSucc
    let K' := IntermediateField.adjoin ℚ (Set.range β')
    have : FiniteDimensional ℚ K' := hfd'
    have hlast_intQ : IsIntegral ℚ (β (Fin.last l)) := (halg (Fin.last l)).1.isIntegral
    have hlast_intK : IsIntegral K' (β (Fin.last l)) := hlast_intQ.tower_top
    let K := IntermediateField.adjoin K' {β (Fin.last l)}
    have : FiniteDimensional K' K := IntermediateField.adjoin.finiteDimensional hlast_intK
    have hrange_eq : Set.range β = Set.range β' ∪ {β (Fin.last l)} := by
      ext z
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last l, rfl⟩
    have hK_eq : K.restrictScalars ℚ = IntermediateField.adjoin ℚ (Set.range β) := by
      change (IntermediateField.adjoin K' {β (Fin.last l)}).restrictScalars ℚ =
        IntermediateField.adjoin ℚ (Set.range β)
      rw [hrange_eq, ← IntermediateField.adjoin_adjoin_left]
    have hfd_K : FiniteDimensional ℚ K := Module.Finite.trans K' K
    have heq_lin : (K.restrictScalars ℚ : Type _) ≃ₗ[ℚ] K :=
      { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hfd_res : FiniteDimensional ℚ (K.restrictScalars ℚ) :=
      Module.Finite.equiv heq_lin.symm
    have hfin_res : Module.finrank ℚ (K.restrictScalars ℚ) =
        Module.finrank ℚ K' * Module.finrank K' K := by
      rw [heq_lin.finrank_eq]
      exact (Module.finrank_mul_finrank ℚ K' K).symm
    have hfin_step : Module.finrank K' K ≤ degB (Fin.last l) := by
      rw [IntermediateField.adjoin.finrank hlast_intK]
      have hdvd : minpoly K' (β (Fin.last l)) ∣
          (minpoly ℚ (β (Fin.last l))).map (algebraMap ℚ K') :=
        minpoly.dvd K' (β (Fin.last l)) (by
          rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
      have hne : (minpoly ℚ (β (Fin.last l))).map (algebraMap ℚ K') ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hlast_intQ)
      calc (minpoly K' (β (Fin.last l))).natDegree
          ≤ ((minpoly ℚ (β (Fin.last l))).map (algebraMap ℚ K')).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hne
        _ = (minpoly ℚ (β (Fin.last l))).natDegree :=
            Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K').injective _
        _ ≤ degB (Fin.last l) := (halg (Fin.last l)).2
    refine ⟨hK_eq ▸ hfd_res, ?_⟩
    rw [← hK_eq, hfin_res, Fin.prod_univ_castSucc]
    exact Nat.mul_le_mul hfin' hfin_step

/-! ### Subspace-avoidance pigeonhole and bounded kernel basis -/

private theorem exists_ker_not_mem_subspace_bounded {l : ℕ} {ι : Type*} [Fintype ι]
    (L : (Fin l → ℝ) →ₗ[ℝ] (ι → ℝ))
    {M₀ B_max N_gap : ℕ} (hM₀_pos : 1 ≤ M₀) (hcard_ι : Fintype.card ι ≤ M₀)
    (hB_pos : 1 ≤ B_max) (hN_pos : 1 ≤ N_gap)
    (hL_bound : ∀ i c, |L (Pi.single i 1) c| ≤ (B_max : ℝ))
    (hdisc : ∀ k : Fin l → ℤ,
      (∀ c : ι, |L (fun i ↦ (k i : ℝ)) c| < (1 : ℝ) / (2 * (N_gap : ℝ))) →
      L (fun i ↦ (k i : ℝ)) = 0)
    (W : Submodule ℝ (Fin l → ℝ))
    (hW_lt : Module.finrank ℝ W < l - Module.finrank ℝ (LinearMap.range L)) :
    let C₁ := 8 * (l + 1) * (l + 1) * M₀ * B_max * N_gap + 2
    let T := C₁ ^ l + 1
    ∃ k : Fin l → ℤ,
      (∀ i, |k i| ≤ (T : ℤ)) ∧
      L (fun i ↦ (k i : ℝ)) = 0 ∧
      (fun i ↦ (k i : ℝ)) ∉ W := by
  classical
  intro C₁ T
  let eL : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let L₂ : (Fin l → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι := eL.toLinearMap.comp L
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range L₂
  set r := Module.finrank ℝ V
  have hr_eq : r = Module.finrank ℝ (LinearMap.range L) := by
    have hV : V = (LinearMap.range L).map eL.toLinearMap := LinearMap.range_comp _ _
    rw [show r = Module.finrank ℝ V from rfl, hV]
    exact eL.finrank_map_eq _
  have hr_le : r ≤ l := by
    calc r = Module.finrank ℝ (LinearMap.range L₂) := rfl
      _ ≤ Module.finrank ℝ (Fin l → ℝ) := LinearMap.finrank_range_le L₂
      _ = l := Module.finrank_fin_fun ℝ
  let qmap := W.mkQ
  have hq_span : Submodule.span ℝ (Set.range fun i : Fin l ↦ qmap (Pi.single i 1)) = ⊤ := by
    have hsp : Submodule.span ℝ (Set.range fun i : Fin l ↦ (Pi.single i (1 : ℝ) : Fin l → ℝ)) =
        ⊤ := by
      let hb := Pi.basisFun ℝ (Fin l)
      have heq : (fun i : Fin l ↦ (Pi.single i (1 : ℝ) : Fin l → ℝ)) = ⇑hb := by
        ext i j; simp [hb, Pi.basisFun_apply]
      rw [heq]
      exact hb.span_eq
    have himg : Set.range (fun i : Fin l ↦ qmap (Pi.single i 1)) =
        qmap '' Set.range (fun i : Fin l ↦ (Pi.single i (1 : ℝ) : Fin l → ℝ)) := by
      ext y; simp
    rw [himg, ← Submodule.map_span, hsp, Submodule.map_top,
      LinearMap.range_eq_top.mpr W.mkQ_surjective]
  obtain ⟨Jset, hJ_sub, hJ_sp, hJ_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun i : Fin l ↦ qmap (Pi.single i 1))
  have hJset_fin : Jset.Finite := (Set.finite_range _).subset hJ_sub
  let _ : Fintype Jset := hJset_fin.fintype
  choose idx hidx using fun x : Jset ↦ hJ_sub x.2
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    apply Subtype.ext
    rw [← hidx a, ← hidx b, hab]
  let J : Finset (Fin l) := Finset.univ.image idx
  have hJ_li_fin : LinearIndependent ℝ (fun i : J ↦ qmap (Pi.single i.1 1)) := by
    have hbi : Function.Bijective (fun x : Jset ↦
        (⟨idx x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : J)) := by
      constructor
      · intro a b hab
        exact hidx_inj (congrArg Subtype.val hab)
      · rintro ⟨i, hi⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨x, rfl⟩
    let e : Jset ≃ J := Equiv.ofBijective _ hbi
    have hcomp : (fun i : J ↦ qmap (Pi.single i.1 1)) ∘ e = fun x : Jset ↦ x.1 := by
      ext x; exact hidx x
    exact (linearIndependent_equiv e).mp (by rw [hcomp]; exact hJ_li)
  have hJ_card : J.card = l - Module.finrank ℝ W := by
    have hsp_top : Submodule.span ℝ (Set.range fun i : J ↦ qmap (Pi.single i.1 1)) = ⊤ := by
      rw [← hq_span, ← hJ_sp]
      congr 1
      ext y
      simp only [Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
        have hx : qmap (Pi.single (idx x) 1) = x.1 := hidx x
        rw [hx]; exact x.2
      · intro hy
        exact ⟨idx ⟨y, hy⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hidx ⟨y, hy⟩⟩
    let bQ : Module.Basis J ℝ ((Fin l → ℝ) ⧸ W) := Module.Basis.mk hJ_li_fin (by rw [hsp_top])
    have hfinQ : Module.finrank ℝ ((Fin l → ℝ) ⧸ W) = Fintype.card J :=
      Module.finrank_eq_card_basis bQ
    have hrn := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hrn
    rw [Fintype.card_coe] at hfinQ
    omega
  have hJ_ge : r + 1 ≤ J.card := by omega
  let bV : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let M_box : ℝ := (M₀ * l * B_max * T : ℕ)
  let δ₀ : ℝ := (1 : ℝ) / (2 * (N_gap : ℝ))
  let s_box : ℝ := δ₀ / (2 * ((l + 1 : ℕ) : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hs_pos : 0 < s_box := by positivity
  let Dom := J → Fin (T + 1)
  let toVec : Dom → (Fin l → ℤ) := fun f i ↦ if h : i ∈ J then (f ⟨i, h⟩).val else 0
  let toReal : Dom → (Fin l → ℝ) := fun f i ↦ (toVec f i : ℝ)
  let bucket : Dom → (Fin r → Fin (C₁ * T)) := fun f j ↦
    let y : ℝ := (bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩) j
    let q : ℕ := Int.toNat ⌊(y + M_box) / s_box⌋
    ⟨min q (C₁ * T - 1), by
      have hpos : 0 < C₁ * T := by positivity
      omega⟩
  have hcard_lt : Fintype.card (Fin r → Fin (C₁ * T)) < Fintype.card Dom := by
    simp only [Fintype.card_fun, Fintype.card_fin, Dom, Fintype.card_coe]
    have hC1_ge1 : 1 ≤ C₁ := by omega
    have hT_ge1 : 1 ≤ T := by omega
    have hC1_pow : C₁ ^ r ≤ C₁ ^ l := Nat.pow_le_pow_right hC1_ge1 hr_le
    calc (C₁ * T) ^ r
        = C₁ ^ r * T ^ r := Nat.mul_pow C₁ T r
      _ ≤ C₁ ^ l * T ^ r := Nat.mul_le_mul_right _ hC1_pow
      _ < T * T ^ r := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hT_ge1)
      _ = T ^ (r + 1) := by rw [pow_succ']
      _ < (T + 1) ^ (r + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self T) (Nat.succ_ne_zero r)
      _ ≤ (T + 1) ^ J.card := Nat.pow_le_pow_right (by omega) hJ_ge
  obtain ⟨f₁, f₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt
  let k : Fin l → ℤ := fun i ↦ toVec f₁ i - toVec f₂ i
  have hk_bound : ∀ i : Fin l, |k i| ≤ (T : ℤ) := by
    intro i
    simp only [k, toVec]
    split_ifs with hi
    · have h1 : (f₁ ⟨i, hi⟩).val ≤ T := Nat.lt_succ_iff.mp (f₁ ⟨i, hi⟩).isLt
      have h2 : (f₂ ⟨i, hi⟩).val ≤ T := Nat.lt_succ_iff.mp (f₂ ⟨i, hi⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  have hk_not_mem : (fun i ↦ (k i : ℝ)) ∉ W := by
    intro hkW
    have hq0 : qmap (fun i ↦ (k i : ℝ)) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hkW
    have hdecomp : (fun i ↦ (k i : ℝ)) = ∑ i : J, (k i.1 : ℝ) • Pi.single i.1 (1 : ℝ) := by
      ext m
      rw [Finset.sum_apply]
      by_cases hm : m ∈ J
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hbm
          have hne_val : b.1 ≠ m := fun h ↦ hbm (Subtype.ext h)
          simp [Pi.single_eq_of_ne (Ne.symm hne_val)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [k, toVec, hm]
        · intro b _
          have hne_val : m ≠ b.1 := fun h ↦ hm (h ▸ b.2)
          simp [Pi.single_eq_of_ne hne_val]
    rw [hdecomp, map_sum] at hq0
    simp_rw [map_smul] at hq0
    have hcoeff0 : ∀ i : J, (k i.1 : ℝ) = 0 :=
      (Fintype.linearIndependent_iff.mp hJ_li_fin) (fun i : J ↦ (k i.1 : ℝ)) hq0
    apply hne
    funext j
    have hj0 : (k j.1 : ℝ) = 0 := hcoeff0 j
    have hjZ : k j.1 = 0 := by exact_mod_cast hj0
    simp only [k, toVec, j.2, ↓reduceDIte] at hjZ
    apply Fin.ext
    have hsub0 : ((f₁ j).val : ℤ) = ((f₂ j).val : ℤ) := sub_eq_zero.mp hjZ
    exact_mod_cast hsub0
  have hy_bound : ∀ (f : Dom) (j : Fin r),
      |(bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩) j| ≤ M_box := by
    intro f j
    have h1 : |(bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩) j| ≤
        ‖bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩) j
    have h2 : ‖bV.repr ⟨L₂ (toReal f), LinearMap.mem_range_self L₂ _⟩‖ = ‖L₂ (toReal f)‖ :=
      bV.repr.norm_map _
    rw [h2] at h1
    refine h1.trans ?_
    have hcoord : ∀ c : ι, |L (toReal f) c| ≤ (l * B_max * T : ℕ) := by
      intro c
      have hdecomp : toReal f = ∑ i : Fin l, toReal f i • Pi.single i (1 : ℝ) := by
        ext m; rw [Finset.sum_apply, Finset.sum_eq_single m] <;> simp +contextual
      rw [hdecomp, map_sum, Finset.sum_apply]
      simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
      calc |∑ i : Fin l, toReal f i * L (Pi.single i 1) c|
          ≤ ∑ i : Fin l, |toReal f i * L (Pi.single i 1) c| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin l, (T : ℝ) * (B_max : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul ?_ (hL_bound i c) (abs_nonneg _) (Nat.cast_nonneg _)
            simp only [toReal, toVec]
            split_ifs with hi
            · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast Nat.lt_succ_iff.mp (f ⟨i, hi⟩).isLt
            · simp
        _ = (l * B_max * T : ℕ) := by simp; ring
    have hsq : ‖L₂ (toReal f)‖ ^ 2 ≤ M_box ^ 2 := by
      have hnorm_sq : ‖L₂ (toReal f)‖ ^ 2 = ∑ c : ι, (L (toReal f) c) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [L₂, eL, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq]
      calc ∑ c : ι, (L (toReal f) c) ^ 2
          ≤ ∑ _ : ι, ((l * B_max * T : ℕ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (L (toReal f) c)]) (hcoord c)
        _ = (Fintype.card ι : ℝ) * ((l * B_max * T : ℕ) : ℝ) ^ 2 := by simp
        _ ≤ (M₀ : ℝ) * ((l * B_max * T : ℕ) : ℝ) ^ 2 := by gcongr
        _ ≤ (M₀ : ℝ) ^ 2 * ((l * B_max * T : ℕ) : ℝ) ^ 2 := by
            have hM1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀_pos
            have hMsq : (M₀ : ℝ) ≤ (M₀ : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hMsq (sq_nonneg _)
        _ = M_box ^ 2 := by simp only [M_box]; push_cast; ring
    have hMnn : 0 ≤ M_box := Nat.cast_nonneg _
    nlinarith [norm_nonneg (L₂ (toReal f))]
  have hdiff_coord : ∀ j : Fin r,
      |(bV.repr ⟨L₂ (toReal f₁), LinearMap.mem_range_self L₂ _⟩) j -
       (bV.repr ⟨L₂ (toReal f₂), LinearMap.mem_range_self L₂ _⟩) j| < s_box := by
    intro j
    set y₁ := (bV.repr ⟨L₂ (toReal f₁), LinearMap.mem_range_self L₂ _⟩) j
    set y₂ := (bV.repr ⟨L₂ (toReal f₂), LinearMap.mem_range_self L₂ _⟩) j
    have hy1 := abs_le.mp (hy_bound f₁ j)
    have hy2 := abs_le.mp (hy_bound f₂ j)
    have hlt_CT : ∀ y : ℝ, -M_box ≤ y → y ≤ M_box →
        Int.toNat ⌊(y + M_box) / s_box⌋ < C₁ * T := by
      intro y hyl hyu
      have hnum : (y + M_box) / s_box < (C₁ * T : ℕ) := by
        have hstep : (y + M_box) / s_box ≤ (2 * M_box) / s_box :=
          div_le_div_of_nonneg_right (by linarith) hs_pos.le
        refine lt_of_le_of_lt hstep ?_
        have hval : (2 * M_box) / s_box =
            ((8 * (l + 1) * l * M₀ * B_max * N_gap * T : ℕ) : ℝ) := by
          simp only [M_box, s_box, δ₀]
          have hN0 : (N_gap : ℝ) ≠ 0 := by positivity
          have hl0 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hN0, hl0]
          ring
        rw [hval]
        have hnat : 8 * (l + 1) * l * M₀ * B_max * N_gap * T < C₁ * T := by
          have hTpos : 0 < T := by positivity
          refine Nat.mul_lt_mul_of_pos_right ?_ hTpos
          have hle : 8 * (l + 1) * l * M₀ * B_max * N_gap ≤
              8 * (l + 1) * (l + 1) * M₀ * B_max * N_gap := by
            gcongr
            exact Nat.le_succ l
          omega
        exact_mod_cast hnat
      have hfl : ⌊(y + M_box) / s_box⌋ < ((C₁ * T : ℕ) : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hnum)
      have hnn : 0 ≤ (y + M_box) / s_box := div_nonneg (by linarith) hs_pos.le
      have hfl0 : 0 ≤ ⌊(y + M_box) / s_box⌋ := Int.floor_nonneg.mpr hnn
      omega
    have hq1_lt := hlt_CT y₁ hy1.1 hy1.2
    have hq2_lt := hlt_CT y₂ hy2.1 hy2.2
    have hCT_pos : 0 < C₁ * T := by positivity
    have hq_eq : Int.toNat ⌊(y₁ + M_box) / s_box⌋ = Int.toNat ⌊(y₂ + M_box) / s_box⌋ := by
      have hb : min (Int.toNat ⌊(y₁ + M_box) / s_box⌋) (C₁ * T - 1) =
          min (Int.toNat ⌊(y₂ + M_box) / s_box⌋) (C₁ * T - 1) :=
        congrArg Fin.val (congrFun hbeq j)
      omega
    have hfl1_nn : 0 ≤ ⌊(y₁ + M_box) / s_box⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) hs_pos.le)
    have hfl2_nn : 0 ≤ ⌊(y₂ + M_box) / s_box⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) hs_pos.le)
    have hfl_eq : ⌊(y₁ + M_box) / s_box⌋ = ⌊(y₂ + M_box) / s_box⌋ := by omega
    set q := ⌊(y₁ + M_box) / s_box⌋
    have h1a : (q : ℝ) ≤ (y₁ + M_box) / s_box := Int.floor_le _
    have h1b : (y₁ + M_box) / s_box < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : (q : ℝ) ≤ (y₂ + M_box) / s_box := by rw [hfl_eq]; exact Int.floor_le _
    have h2b : (y₂ + M_box) / s_box < (q : ℝ) + 1 := by rw [hfl_eq]; exact Int.lt_floor_add_one _
    have hdiv_lt : |(y₁ - y₂) / s_box| < 1 := by
      have heq : (y₁ - y₂) / s_box = (y₁ + M_box) / s_box - (y₂ + M_box) / s_box := by ring
      rw [heq, abs_lt]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hs_pos, div_lt_one hs_pos] at hdiv_lt
    exact hdiv_lt
  have hk_real : (fun i ↦ (k i : ℝ)) = toReal f₁ - toReal f₂ := by
    ext i; simp [k, toReal]
  have hL_small : ∀ c : ι, |L (fun i ↦ (k i : ℝ)) c| < δ₀ := by
    intro c
    have h1 : |L (fun i ↦ (k i : ℝ)) c| ≤ ‖L₂ (fun i ↦ (k i : ℝ))‖ := by
      have := PiLp.norm_apply_le (L₂ (fun i ↦ (k i : ℝ))) c
      simpa [L₂, eL, Real.norm_eq_abs] using this
    refine lt_of_le_of_lt h1 ?_
    have hnorm_sq : ‖L₂ (fun i ↦ (k i : ℝ))‖ ^ 2 < δ₀ ^ 2 := by
      have hmap : ‖L₂ (fun i ↦ (k i : ℝ))‖ =
          ‖bV.repr ⟨L₂ (toReal f₁), LinearMap.mem_range_self L₂ _⟩ -
           bV.repr ⟨L₂ (toReal f₂), LinearMap.mem_range_self L₂ _⟩‖ := by
        rw [← map_sub, bV.repr.norm_map]
        change ‖L₂ (fun i ↦ (k i : ℝ))‖ = ‖L₂ (toReal f₁) - L₂ (toReal f₂)‖
        rw [hk_real, map_sub]
      rw [hmap, EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin r, ‖(bV.repr ⟨L₂ (toReal f₁), LinearMap.mem_range_self L₂ _⟩ -
              bV.repr ⟨L₂ (toReal f₂), LinearMap.mem_range_self L₂ _⟩) j‖ ^ 2
          ≤ ∑ _ : Fin r, s_box ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := (hdiff_coord j).le
            have hnn := abs_nonneg ((bV.repr ⟨L₂ (toReal f₁), LinearMap.mem_range_self L₂ _⟩) j -
              (bV.repr ⟨L₂ (toReal f₂), LinearMap.mem_range_self L₂ _⟩) j)
            simpa [PiLp.sub_apply, Real.norm_eq_abs] using sq_le_sq' (by linarith) hj
        _ = (r : ℝ) * s_box ^ 2 := by simp
        _ ≤ ((l + 1 : ℕ) : ℝ) ^ 2 * s_box ^ 2 := by
            have hr1 : (r : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ l + 1)
            have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + 1)
            have hrsq : (r : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hrsq (sq_nonneg _)
        _ = (δ₀ / 2) ^ 2 := by
            simp only [s_box]
            have hl0 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hl0]
        _ < δ₀ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (L₂ (fun i ↦ (k i : ℝ)))]
  exact ⟨k, hk_bound, hdisc k hL_small, hk_not_mem⟩

/-- Iterating subspace avoidance yields `t = finrank (ker L)` linearly independent integer vectors
in `ker L` of `ℓ∞`-norm at most `T`. -/
theorem exists_ker_basis_bounded {l : ℕ} {ι : Type*} [Fintype ι]
    (L : (Fin l → ℝ) →ₗ[ℝ] (ι → ℝ))
    {M₀ B_max N_gap : ℕ} (hM₀_pos : 1 ≤ M₀) (hcard_ι : Fintype.card ι ≤ M₀)
    (hB_pos : 1 ≤ B_max) (hN_pos : 1 ≤ N_gap)
    (hL_bound : ∀ i c, |L (Pi.single i 1) c| ≤ (B_max : ℝ))
    (hdisc : ∀ k : Fin l → ℤ,
      (∀ c : ι, |L (fun i ↦ (k i : ℝ)) c| < (1 : ℝ) / (2 * (N_gap : ℝ))) →
      L (fun i ↦ (k i : ℝ)) = 0) :
    let C₁ := 8 * (l + 1) * (l + 1) * M₀ * B_max * N_gap + 2
    let T := C₁ ^ l + 1
    let t := Module.finrank ℝ (LinearMap.ker L)
    ∃ v : Fin t → (Fin l → ℤ),
      (∀ j i, |v j i| ≤ (T : ℤ)) ∧
      (∀ j, L (fun i ↦ (v j i : ℝ)) = 0) ∧
      LinearIndependent ℝ (fun j : Fin t ↦ (fun i ↦ (v j i : ℝ))) := by
  intro C₁ T t
  have ht_eq : t = l - Module.finrank ℝ (LinearMap.range L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at hrk
    omega
  suffices h : ∀ k ≤ t, ∃ v : Fin k → (Fin l → ℤ),
      (∀ j i, |v j i| ≤ (T : ℤ)) ∧
      (∀ j, L (fun i ↦ (v j i : ℝ)) = 0) ∧
      LinearIndependent ℝ (fun j : Fin k ↦ (fun i ↦ (v j i : ℝ))) from h t le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨v, hv_bd, hv_ker, hv_li⟩ := ih (Nat.le_of_succ_le hk_le)
    let W : Submodule ℝ (Fin l → ℝ) :=
      Submodule.span ℝ (Set.range fun j : Fin k ↦ (fun i ↦ (v j i : ℝ)))
    have hW_fin : Module.finrank ℝ W = k := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have hW_lt : Module.finrank ℝ W < l - Module.finrank ℝ (LinearMap.range L) := by
      rw [hW_fin, ← ht_eq]; omega
    obtain ⟨w, hw_bd, hw_ker, hw_not_mem⟩ :=
      exists_ker_not_mem_subspace_bounded L hM₀_pos hcard_ι hB_pos hN_pos hL_bound hdisc W hW_lt
    let v' : Fin (k + 1) → (Fin l → ℤ) := Fin.snoc v w
    refine ⟨v', ?_, ?_, ?_⟩
    · intro j i
      refine Fin.lastCases ?_ (fun m ↦ ?_) j
      · simpa only [v', Fin.snoc_last] using hw_bd i
      · simpa only [v', Fin.snoc_castSucc] using hv_bd m i
    · intro j
      refine Fin.lastCases ?_ (fun m ↦ ?_) j
      · simpa only [v', Fin.snoc_last] using hw_ker
      · simpa only [v', Fin.snoc_castSucc] using hv_ker m
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      have hcast : ∀ m : Fin k, (fun i ↦ (v' m.castSucc i : ℝ)) = fun i ↦ (v m i : ℝ) := by
        intro m; ext i; simp [v']
      have hlast : (fun i ↦ (v' (Fin.last k) i : ℝ)) = fun i ↦ (w i : ℝ) := by
        ext i; simp [v']
      simp_rw [hcast, hlast] at hc
      have hclast : c (Fin.last k) = 0 := by
        by_contra hne
        have hw_eq : (fun i ↦ (w i : ℝ)) =
            ∑ m : Fin k, (-(c (Fin.last k))⁻¹ * c m.castSucc) • (fun i ↦ (v m i : ℝ)) := by
          have h1 : c (Fin.last k) • (fun i ↦ (w i : ℝ)) =
              -(∑ m : Fin k, c m.castSucc • (fun i ↦ (v m i : ℝ))) :=
            eq_neg_of_add_eq_zero_right hc
          have h2 := congrArg (fun u ↦ (c (Fin.last k))⁻¹ • u) h1
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum,
            ← Finset.sum_neg_distrib] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← neg_smul, neg_mul]
        have hwW : (fun i ↦ (w i : ℝ)) ∈ W := by
          rw [hw_eq]
          exact Submodule.sum_mem W fun m _ ↦
            Submodule.smul_mem W _ (Submodule.subset_span ⟨m, rfl⟩)
        exact hw_not_mem hwW
      rw [hclast, zero_smul, add_zero] at hc
      have hcm := (Fintype.linearIndependent_iff.mp hv_li) (fun m : Fin k ↦ c m.castSucc) hc
      intro j
      exact Fin.lastCases hclast hcm j

end

end Papers.arxiv_2410_13053
