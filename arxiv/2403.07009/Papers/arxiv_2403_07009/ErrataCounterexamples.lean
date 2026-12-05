module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Solving Functional Equations Dear to W.T. Tutte using the Naive (yet fullly rigorous!) Guess
   And Check Method", arXiv:2403.07009, https://arxiv.org/abs/2403.07009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Papers.arxiv_2403_07009.GeneralApproach

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unqualified Method Claims in Ekhad–Zeilberger

This module formalizes explicit counterexamples showing that two unqualified claims in
`main.tex` (`arXiv:2403.07009v1`, Section "Our General Approach")
fail without the extra hypotheses established in `GeneralApproach.lean`, even when the functional
equation `Q(ψ(x, y), ψ(x, 0), x, y) = 0` uniquely determines a formal power series
`ψ : MvPowerSeries (Fin 2) K` over an arbitrary field `K`:

1. **Step 1 (`main.tex:100-101`)**:
   * `counterQ1` (`y ψ^2 - ψ + y = 0`) admits a unique solution `ψ`, yet `[x⁰] ψ` is an irrational
     power series in `y` (`step1_counterexample_irrational_xCoeff_zero`).
   * `counterQ2` (`y ψ^2 - x ψ + x^2 y = 0`) admits a unique solution `ψ` whose constant term
     `[x⁰] ψ = 0` is rational, yet `(∂_ψ Q)(ψ(0, y), ψ(0, 0), 0, y) = 0` and `[x¹] ψ` is
     irrational (`step1_counterexample_rational_zero_irrational_one`).
2. **Step 3 (`main.tex:124-135`)**:
   * `counterQ3` (`ψ^2 - (1 + y) ψ + x y + g = 0`) admits a unique solution `ψ₁` satisfying all
     Step 1 conditions, `evalUnivarPoly2 counterP1 (ψ₁(x, 0)) = 0` (`P₁(g, x) = g`), and
     `evalBivPoly3 counterP2 ψ₁ = 0` (`P₂(ψ, x, y) = ψ^2 - (1 + y) ψ + x y`, irreducible
     over `K`).
     However, `ψ₂ = 1 + y - ψ₁ ≠ ψ₁` is a second solution of `P₂(ψ, x, y) = 0` with
     `evalBivFE counterQ3 ψ₂ = 1 ≠ 0`, so `(3)` does not uniquely determine `ψ` and does not imply
     `(1)` (`step3_counterexample_nonunique_elim_poly`).

## Main declarations

* `Papers.«arxiv-2403.07009».not_isRational_of_X_mul_sq_sub_add_X`: irrationality of any solution
  `f : PowerSeries K` to `X * f ^ 2 - f + X = 0`.
* `Papers.«arxiv-2403.07009».counterQ1`,
  `Papers.«arxiv-2403.07009».existsUnique_isBivFESolution_counterQ1`,
  `Papers.«arxiv-2403.07009».step1_counterexample_irrational_xCoeff_zero`: Step 1 counterexample
  with irrational `[x⁰] ψ`.
* `Papers.«arxiv-2403.07009».counterQ2`,
  `Papers.«arxiv-2403.07009».existsUnique_isBivFESolution_counterQ2`,
  `Papers.«arxiv-2403.07009».step1_counterexample_rational_zero_irrational_one`: Step 1
  counterexample with rational `[x⁰] ψ = 0`, `dQpsi = 0`, and irrational `[x¹] ψ`.
* `Papers.«arxiv-2403.07009».counterQ3`, `Papers.«arxiv-2403.07009».counterP1`,
  `Papers.«arxiv-2403.07009».counterP2`,
  `Papers.«arxiv-2403.07009».existsUnique_isBivFESolution_counterQ3`,
  `Papers.«arxiv-2403.07009».irreducible_counterP2`,
  `Papers.«arxiv-2403.07009».step3_counterexample_nonunique_elim_poly`: Step 3 counterexample
  with an irreducible elimination polynomial `P₂` admitting a spurious branch violating `(1)`.

## Source correspondence

* `main.tex` (`arXiv:2403.07009v1`), Section "Our General
  Approach", lines 100–101 (Step 1) and lines 124–135 (Step 3).
-/

public section

namespace Papers.arxiv_2403_07009

open scoped Polynomial PowerSeries

/-! ### Part 1: Elementary irrationality of `X * f^2 - f + X = 0` and shifted Catalan series -/

section IrrationalityLemma

private theorem eq_C_or_C_mul_X_of_dvd_X {K : Type*} [Field K] {r : K[X]}
    (hr0 : r ≠ 0) (hrX : r ∣ Polynomial.X) :
    r.natDegree = 0 ∨ ∃ a : K, a ≠ 0 ∧ r = Polynomial.C a * Polynomial.X := by
  have hdeg_le : r.natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_le_of_dvd hrX Polynomial.X_ne_zero
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_le with h0 | h1
  · exact Or.inl h0
  · right
    obtain ⟨u, hu⟩ := hrX
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, mul_zero] at hu
      exact Polynomial.X_ne_zero hu
    have hsum : r.natDegree + u.natDegree = (Polynomial.X : K[X]).natDegree := by
      rw [← Polynomial.natDegree_mul hr0 hu0, ← hu]
    rw [Polynomial.natDegree_X, h1] at hsum
    have hu_deg : u.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact hu0 hc.symm
    refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
    have hmul : Polynomial.X * Polynomial.C c⁻¹ = r * (u * Polynomial.C c⁻¹) := by
      rw [← mul_assoc, ← hu]
    have huc : u * Polynomial.C c⁻¹ = 1 := by
      rw [← hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]
    rw [huc, mul_one, mul_comm] at hmul
    exact hmul.symm

/-- Over any field `K`, any formal power series `f : PowerSeries K` satisfying
`PowerSeries.X * f ^ 2 - f + PowerSeries.X = 0` is irrational. -/
theorem not_isRational_of_X_mul_sq_sub_add_X {K : Type*} [Field K]
    {f : PowerSeries K} (hf : PowerSeries.X * f ^ 2 - f + PowerSeries.X = 0) :
    ¬ PowerSeries.IsRational f := by
  classical
  intro hrat
  obtain ⟨p₀, q₀, hq₀, hmul₀⟩ := PowerSeries.isRational_def.mp hrat
  let g : K[X] := EuclideanDomain.gcd p₀ q₀
  have hg_dvd_p : g ∣ p₀ := EuclideanDomain.gcd_dvd_left p₀ q₀
  have hg_dvd_q : g ∣ q₀ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hg0 : g ≠ 0 := fun h ↦ hq₀ (zero_dvd_iff.mp (h ▸ hg_dvd_q))
  let p : K[X] := p₀ / g
  let q : K[X] := q₀ / g
  have hgp : g * p = p₀ := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_p
  have hgq : g * q = q₀ := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_q
  have hq : q ≠ 0 := fun h ↦ hq₀ (by rw [← hgq, h, mul_zero])
  have hcop : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA p₀ q₀, EuclideanDomain.gcdB p₀ q₀, ?_⟩
    have hbez : g = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ :=
      EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    have hfac :
        g * 1 = g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q) := by
      rw [mul_one]
      calc
        g = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ := hbez
        _ = g * p * EuclideanDomain.gcdA p₀ q₀ + g * q * EuclideanDomain.gcdB p₀ q₀ := by
          rw [hgp, hgq]
        _ = g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q) := by ring
    exact mul_left_cancel₀ hg0 hfac.symm
  have hmul : (q : K⟦X⟧) * f = (p : K⟦X⟧) := by
    have hg_coe : (g : K⟦X⟧) ≠ 0 := fun h ↦
      hg0 (Polynomial.coe_injective K (by simpa using h : (g : K⟦X⟧) = ((0 : K[X]) : K⟦X⟧)))
    refine mul_left_cancel₀ hg_coe ?_
    calc
      (g : K⟦X⟧) * ((q : K⟦X⟧) * f) = ((g * q : K[X]) : K⟦X⟧) * f := by push_cast; ring
      _ = (q₀ : K⟦X⟧) * f := by rw [hgq]
      _ = (p₀ : K⟦X⟧) := hmul₀
      _ = ((g * p : K[X]) : K⟦X⟧) := by rw [hgp]
      _ = (g : K⟦X⟧) * (p : K⟦X⟧) := by push_cast; ring
  have heq_ps :
      ((Polynomial.X * p ^ 2 - p * q + Polynomial.X * q ^ 2 : K[X]) : K⟦X⟧) = 0 := by
    have hmul_sq := congrArg ((q : K⟦X⟧) ^ 2 * ·) hf
    rw [mul_zero] at hmul_sq
    push_cast
    calc
      PowerSeries.X * (p : K⟦X⟧) ^ 2 - (p : K⟦X⟧) * (q : K⟦X⟧) +
          PowerSeries.X * (q : K⟦X⟧) ^ 2
        = PowerSeries.X * ((q : K⟦X⟧) * f) ^ 2 - ((q : K⟦X⟧) * f) * (q : K⟦X⟧) +
            PowerSeries.X * (q : K⟦X⟧) ^ 2 := by rw [hmul]
      _ = (q : K⟦X⟧) ^ 2 * (PowerSeries.X * f ^ 2 - f + PowerSeries.X) := by ring
      _ = 0 := hmul_sq
  have heq : Polynomial.X * p ^ 2 - p * q + Polynomial.X * q ^ 2 = 0 :=
    Polynomial.coe_injective K (by simpa using heq_ps)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, zero_add] at heq
    rcases mul_eq_zero.mp heq with hX | hq2
    · exact Polynomial.X_ne_zero hX
    · exact hq (sq_eq_zero_iff.mp hq2)
  have hp_dvd_X : p ∣ Polynomial.X := by
    have hdvd : p ∣ Polynomial.X * q ^ 2 := ⟨q - Polynomial.X * p, by linear_combination heq⟩
    exact hcop.pow_right.dvd_of_dvd_mul_right hdvd
  have hq_dvd_X : q ∣ Polynomial.X := by
    have hdvd : q ∣ Polynomial.X * p ^ 2 := ⟨p - Polynomial.X * q, by linear_combination heq⟩
    exact hcop.symm.pow_right.dvd_of_dvd_mul_right hdvd
  rcases eq_C_or_C_mul_X_of_dvd_X hp0 hp_dvd_X with hpdeg | ⟨a, ha0, hp_eq⟩
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hpdeg
    have ha0 : a ≠ 0 := fun h ↦ hp0 (by rw [← ha, h, map_zero])
    rcases eq_C_or_C_mul_X_of_dvd_X hq hq_dvd_X with hqdeg | ⟨b, hb0, hq_eq⟩
    · obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
      have hb0 : b ≠ 0 := fun h ↦ hq (by rw [← hb, h, map_zero])
      have hc0 := congrArg (fun r : K[X] ↦ r.coeff 0) heq
      rw [← ha, ← hb] at hc0
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_mul_C, Polynomial.coeff_C_zero, zero_sub, add_zero,
        Polynomial.coeff_zero] at hc0
      exact neg_ne_zero.mpr (mul_ne_zero ha0 hb0) hc0
    · have hc3 := congrArg (fun r : K[X] ↦ r.coeff 3) heq
      rw [← ha, hq_eq] at hc3
      have hpoly :
          Polynomial.X * Polynomial.C a ^ 2 - Polynomial.C a * (Polynomial.C b * Polynomial.X) +
              Polynomial.X * (Polynomial.C b * Polynomial.X) ^ 2 =
            Polynomial.C (b ^ 2) * Polynomial.X ^ 3 +
              Polynomial.C (a ^ 2 - a * b) * Polynomial.X := by
        simp only [map_pow, map_sub, map_mul]
        ring
      rw [hpoly] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Polynomial.coeff_C_mul_X, add_zero,
        Polynomial.coeff_zero] at hc3
      exact pow_ne_zero 2 hb0 hc3
  · rcases eq_C_or_C_mul_X_of_dvd_X hq hq_dvd_X with hqdeg | ⟨b, _, hq_eq⟩
    · obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
      have hb0 : b ≠ 0 := fun h ↦ hq (by rw [← hb, h, map_zero])
      have hc3 := congrArg (fun r : K[X] ↦ r.coeff 3) heq
      rw [hp_eq, ← hb] at hc3
      have hpoly :
          Polynomial.X * (Polynomial.C a * Polynomial.X) ^ 2 -
              (Polynomial.C a * Polynomial.X) * Polynomial.C b +
              Polynomial.X * Polynomial.C b ^ 2 =
            Polynomial.C (a ^ 2) * Polynomial.X ^ 3 +
              Polynomial.C (b ^ 2 - a * b) * Polynomial.X := by
        simp only [map_pow, map_sub, map_mul]
        ring
      rw [hpoly] at hc3
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Polynomial.coeff_C_mul_X, add_zero,
        Polynomial.coeff_zero] at hc3
      exact pow_ne_zero 2 ha0 hc3
    · obtain ⟨u, v, huv⟩ := hcop
      have hev := congrArg (Polynomial.eval 0) huv
      rw [hp_eq, hq_eq] at hev
      simp at hev

end IrrationalityLemma

section QuadCatalan

private def quadCatalanCoeff : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    (if n = 0 then 1 else 0) +
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        if _ : ab.1 < n + 1 ∧ ab.2 < n + 1 then
          quadCatalanCoeff ab.1 * quadCatalanCoeff ab.2
        else 0
termination_by n => n
decreasing_by all_goals omega

private theorem quadCatalanCoeff_zero : quadCatalanCoeff 0 = 0 := by
  simp [quadCatalanCoeff]

private theorem quadCatalanCoeff_succ (n : ℕ) :
    quadCatalanCoeff (n + 1) =
      (if n = 0 then 1 else 0) +
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          quadCatalanCoeff ab.1 * quadCatalanCoeff ab.2 := by
  rw [quadCatalanCoeff]
  congr 1
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  split_ifs with h
  · rfl
  · omega

private def quadCatalanSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (quadCatalanCoeff n : R)

@[simp]
private theorem coeff_quadCatalanSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (quadCatalanSeries R) = (quadCatalanCoeff n : R) := by
  simp [quadCatalanSeries]

private theorem quadCatalanSeries_eq (R : Type*) [CommRing R] :
    PowerSeries.X * quadCatalanSeries R ^ 2 - quadCatalanSeries R + PowerSeries.X = 0 := by
  have hfixed :
      quadCatalanSeries R = PowerSeries.X + PowerSeries.X * quadCatalanSeries R ^ 2 := by
    ext n
    cases n with
    | zero => simp [quadCatalanCoeff_zero]
    | succ m =>
      rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        coeff_quadCatalanSeries, quadCatalanCoeff_succ, Nat.cast_add, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_mul, coeff_quadCatalanSeries]
      rw [show (if m + 1 = 1 then (1 : R) else 0) = if m = 0 then 1 else 0 by
        split_ifs <;> first | rfl | omega]
  linear_combination -hfixed

private theorem eq_quadCatalanSeries_of_eq {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.X * f ^ 2 - f + PowerSeries.X = 0) : f = quadCatalanSeries R := by
  have hf_eq : f = PowerSeries.X + PowerSeries.X * f ^ 2 := by linear_combination -hf
  have hq_eq : quadCatalanSeries R = PowerSeries.X + PowerSeries.X * quadCatalanSeries R ^ 2 := by
    linear_combination -(quadCatalanSeries_eq R)
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hf_eq, hq_eq]
      simp
    | succ m =>
      rw [hf_eq, hq_eq, map_add, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [ih ab.1 (by omega), ih ab.2 (by omega)]

private theorem isUnit_one_sub_two_mul_X_mul_quadCatalan (R : Type*) [CommRing R] :
    IsUnit (1 - 2 * PowerSeries.X * quadCatalanSeries R) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [isUnit_one]

private theorem coeff_C_mul_powerSeries {R : Type*} [CommRing R]
    (c : PowerSeries R) (F : PowerSeries (PowerSeries R)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * F) = c * PowerSeries.coeff n F := by
  rw [PowerSeries.coeff_mul]
  refine (Finset.sum_eq_single (0, n) ?_ ?_).trans ?_
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha0 : a ≠ 0 := by
      intro ha
      subst ha
      have hb : b = n := by omega
      subst hb
      exact hne rfl
    rw [PowerSeries.coeff_C, ite_eq_right ha0, zero_mul]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hnot
  · simp

end QuadCatalan

/-! ### Part 2: Counterexamples to Step 1 (`main.tex:100-101`) -/

section Step1Counterexamples

/-- First Step 1 counterexample functional equation: `Q₁(ψ, g, x, y) = y ψ² - ψ + y`. -/
noncomputable def counterQ1 (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + MvPolynomial.X 3

/-- Definitional unfolding of `counterQ1`. -/
theorem counterQ1_def (R : Type*) [CommRing R] :
    counterQ1 R =
      MvPolynomial.X 3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + MvPolynomial.X 3 := by
  rfl

private theorem isBivFESolution_counterQ1_iff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    IsBivFESolution (counterQ1 R) ψ ↔
      PowerSeries.C PowerSeries.X * (bivEquivIter R ψ) ^ 2 - bivEquivIter R ψ +
        PowerSeries.C PowerSeries.X = 0 := by
  rw [isBivFESolution_def, counterQ1_def]
  simp only [evalBivFE_add, evalBivFE_sub, evalBivFE_mul, evalBivFE_pow, evalBivFE_X_zero,
    evalBivFE_X_three]
  constructor
  · intro h
    have h' := congrArg (bivEquivIter R) h
    simpa [map_add, map_sub, map_mul, map_pow] using h'
  · intro h
    apply (bivEquivIter R).injective
    simpa [map_add, map_sub, map_mul, map_pow] using h

private theorem xCoeff_zero_eq_of_counterQ1 {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R}
    (hF : PowerSeries.C PowerSeries.X * (bivEquivIter R ψ) ^ 2 - bivEquivIter R ψ +
      PowerSeries.C PowerSeries.X = 0) :
    PowerSeries.X * xCoeff ψ 0 ^ 2 - xCoeff ψ 0 + PowerSeries.X = 0 := by
  have hc0 := congrArg (PowerSeries.coeff 0) hF
  rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_C] at hc0
  simp only [↓reduceIte] at hc0
  have hsq0 : PowerSeries.coeff 0 ((bivEquivIter R ψ) ^ 2) = xCoeff ψ 0 ^ 2 := by
    rw [sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, ← xCoeff_def, sq]
  rw [hsq0, ← xCoeff_def] at hc0
  exact hc0

/-- Over any commutative ring `R`, `counterQ1 R` admits a unique bivariate formal power series
solution `ψ(x, y) = quadCatalanSeries R (y)`. -/
theorem existsUnique_isBivFESolution_counterQ1 (R : Type*) [CommRing R] :
    ∃! ψ : MvPowerSeries (Fin 2) R, IsBivFESolution (counterQ1 R) ψ := by
  let ψ₁ : MvPowerSeries (Fin 2) R := (bivEquivIter R).symm (PowerSeries.C (quadCatalanSeries R))
  have hψ₁ : IsBivFESolution (counterQ1 R) ψ₁ := by
    rw [isBivFESolution_counterQ1_iff]
    simp only [ψ₁, AlgEquiv.apply_symm_apply]
    rw [← map_pow, ← map_mul, ← map_sub, ← map_add, quadCatalanSeries_eq R, map_zero]
  refine ⟨ψ₁, hψ₁, ?_⟩
  intro ψ hψ
  have hF := (isBivFESolution_counterQ1_iff ψ).mp hψ
  have hx0 : xCoeff ψ 0 = quadCatalanSeries R :=
    eq_quadCatalanSeries_of_eq (xCoeff_zero_eq_of_counterQ1 hF)
  have hx_succ : ∀ n : ℕ, 1 ≤ n → xCoeff ψ n = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hc := congrArg (PowerSeries.coeff (m + 1)) hF
      rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero m), add_zero] at hc
      have hsq :
          PowerSeries.coeff (m + 1) ((bivEquivIter R ψ) ^ 2) =
            2 * quadCatalanSeries R * xCoeff ψ (m + 1) := by
        rw [sq, PowerSeries.coeff_mul]
        have h0m : (0, m + 1) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))
        have hm0 : (m + 1, 0) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero (m + 1))
        have hne : (m + 1, 0) ≠ (0, m + 1) := fun h ↦ by
          have := congrArg Prod.fst h
          omega
        rw [← Finset.add_sum_erase _ _ hm0,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h0m⟩)]
        have hmid :
            ∑ ab ∈ ((Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (m + 1, 0)).erase
                (0, m + 1),
              PowerSeries.coeff ab.1 (bivEquivIter R ψ) *
                PowerSeries.coeff ab.2 (bivEquivIter R ψ) = 0 := by
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
          simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq,
            Prod.mk.injEq, not_and] at hab
          have ha1 : 1 ≤ a := by omega
          have ha_lt : a < m + 1 := by omega
          dsimp only
          rw [← xCoeff_def, ih a ha_lt ha1, zero_mul]
        rw [hmid, add_zero]
        dsimp only
        rw [← xCoeff_def, ← xCoeff_def, hx0]
        ring
      rw [hsq, ← xCoeff_def] at hc
      have hunit : (1 - 2 * PowerSeries.X * quadCatalanSeries R) * xCoeff ψ (m + 1) = 0 := by
        linear_combination -hc
      exact (isUnit_one_sub_two_mul_X_mul_quadCatalan R).mul_right_eq_zero.mp hunit
  refine ext_xCoeff fun n ↦ ?_
  cases n with
  | zero =>
    rw [hx0]
    simp [ψ₁, xCoeff_def]
  | succ m =>
    rw [hx_succ (m + 1) (Nat.succ_pos m)]
    simp [ψ₁, xCoeff_def]

/-- **Irrationality counterexample (`counterQ1`) at `[x⁰] ψ`.** Over any field `K`, `counterQ1 K`
has a unique solution `ψ`, yet `[x⁰] ψ` is not a rational power series in `y`. -/
theorem step1_counterexample_irrational_xCoeff_zero (K : Type*) [Field K] :
    (∃! ψ : MvPowerSeries (Fin 2) K, IsBivFESolution (counterQ1 K) ψ) ∧
      ∃ ψ : MvPowerSeries (Fin 2) K,
        IsBivFESolution (counterQ1 K) ψ ∧ ¬ PowerSeries.IsRational (xCoeff ψ 0) := by
  have huniq := existsUnique_isBivFESolution_counterQ1 K
  refine ⟨huniq, ?_⟩
  obtain ⟨ψ, hψ, _⟩ := huniq
  refine ⟨ψ, hψ, ?_⟩
  exact not_isRational_of_X_mul_sq_sub_add_X
    (xCoeff_zero_eq_of_counterQ1 ((isBivFESolution_counterQ1_iff ψ).mp hψ))

/-- Second Step 1 counterexample functional equation: `Q₂(ψ, g, x, y) = y ψ² - x ψ + x² y`. -/
noncomputable def counterQ2 (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 * MvPolynomial.X 0 +
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3

/-- Definitional unfolding of `counterQ2`. -/
theorem counterQ2_def (R : Type*) [CommRing R] :
    counterQ2 R =
      MvPolynomial.X 3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 := by
  rfl

private theorem isBivFESolution_counterQ2_iff {R : Type*} [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    IsBivFESolution (counterQ2 R) ψ ↔
      PowerSeries.C PowerSeries.X * (bivEquivIter R ψ) ^ 2 -
          PowerSeries.X * bivEquivIter R ψ +
        PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X = 0 := by
  rw [isBivFESolution_def, counterQ2_def]
  simp only [evalBivFE_add, evalBivFE_sub, evalBivFE_mul, evalBivFE_pow, evalBivFE_X_zero,
    evalBivFE_X_two, evalBivFE_X_three]
  constructor
  · intro h
    have h' := congrArg (bivEquivIter R) h
    simpa [map_add, map_sub, map_mul, map_pow] using h'
  · intro h
    apply (bivEquivIter R).injective
    simpa [map_add, map_sub, map_mul, map_pow] using h

private theorem coeff_X_sq_mul_C {R : Type*} [CommRing R]
    (c : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * PowerSeries.C c) = if n = 2 then c else 0 := by
  rcases n with _ | _ | _ | k
  · simp [sq, mul_assoc]
  · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, zero_mul]
  · simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
  · simp only [show k + 3 ≠ 2 by omega, ↓reduceIte]
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k)]

/-- Over any integral domain `R`, `counterQ2 R` admits a unique bivariate formal power series
solution `ψ(x, y) = x * quadCatalanSeries R (y)`. -/
theorem existsUnique_isBivFESolution_counterQ2 (R : Type*) [CommRing R] [IsDomain R] :
    ∃! ψ : MvPowerSeries (Fin 2) R, IsBivFESolution (counterQ2 R) ψ := by
  let ψ₂ : MvPowerSeries (Fin 2) R :=
    (bivEquivIter R).symm (PowerSeries.X * PowerSeries.C (quadCatalanSeries R))
  have hψ₂ : IsBivFESolution (counterQ2 R) ψ₂ := by
    rw [isBivFESolution_counterQ2_iff]
    simp only [ψ₂, AlgEquiv.apply_symm_apply]
    have hfac :
        PowerSeries.C PowerSeries.X * (PowerSeries.X * PowerSeries.C (quadCatalanSeries R)) ^ 2 -
            PowerSeries.X * (PowerSeries.X * PowerSeries.C (quadCatalanSeries R)) +
            PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X =
          PowerSeries.X ^ 2 * PowerSeries.C
            (PowerSeries.X * quadCatalanSeries R ^ 2 - quadCatalanSeries R + PowerSeries.X) := by
      simp only [map_add, map_sub, map_mul, map_pow]
      ring
    rw [hfac, quadCatalanSeries_eq R, map_zero, mul_zero]
  refine ⟨ψ₂, hψ₂, ?_⟩
  intro ψ hψ
  have hF := (isBivFESolution_counterQ2_iff ψ).mp hψ
  have hx0 : xCoeff ψ 0 = 0 := by
    have hc0 := congrArg (PowerSeries.coeff 0) hF
    rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_zero_X_mul,
      coeff_X_sq_mul_C, ite_eq_right (by decide : (0 : ℕ) ≠ 2), sub_zero, add_zero, sq,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      ← xCoeff_def, ← sq] at hc0
    rcases mul_eq_zero.mp hc0 with hX0 | hsq0
    · exact False.elim (PowerSeries.X_ne_zero hX0)
    · exact sq_eq_zero_iff.mp hsq0
  have hx1 : xCoeff ψ 1 = quadCatalanSeries R := by
    apply eq_quadCatalanSeries_of_eq
    have hc2 := congrArg (PowerSeries.coeff 2) hF
    rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_succ_X_mul,
      coeff_X_sq_mul_C, ite_eq_left rfl, ← xCoeff_def] at hc2
    have hsq2 : PowerSeries.coeff 2 ((bivEquivIter R ψ) ^ 2) = xCoeff ψ 1 ^ 2 := by
      rw [sq, PowerSeries.coeff_mul,
        show Finset.HasAntidiagonal.antidiagonal 2 = {(2, 0), (1, 1), (0, 2)} from by decide]
      simp [← xCoeff_def, hx0, sq]
    rw [hsq2] at hc2
    exact hc2
  have hx_ge2 : ∀ k : ℕ, xCoeff ψ (k + 2) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hc := congrArg (PowerSeries.coeff (k + 3)) hF
      rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_succ_X_mul,
        coeff_X_sq_mul_C, ite_eq_right (by omega : k + 3 ≠ 2), add_zero, ← xCoeff_def] at hc
      have hsq :
          PowerSeries.coeff (k + 3) ((bivEquivIter R ψ) ^ 2) =
            2 * quadCatalanSeries R * xCoeff ψ (k + 2) := by
        rw [sq, PowerSeries.coeff_mul]
        have h1 : (1, k + 2) ∈ Finset.HasAntidiagonal.antidiagonal (k + 3) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        have h2 : (k + 2, 1) ∈ Finset.HasAntidiagonal.antidiagonal (k + 3) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        have hne : (k + 2, 1) ≠ (1, k + 2) := fun h ↦ by
          have := congrArg Prod.fst h
          omega
        rw [← Finset.add_sum_erase _ _ h2,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h1⟩)]
        have hmid :
            ∑ ab ∈ ((Finset.HasAntidiagonal.antidiagonal (k + 3)).erase (k + 2, 1)).erase
                (1, k + 2),
              PowerSeries.coeff ab.1 (bivEquivIter R ψ) *
                PowerSeries.coeff ab.2 (bivEquivIter R ψ) = 0 := by
          refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
          simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq,
            Prod.mk.injEq, not_and] at hab
          dsimp only
          rw [← xCoeff_def, ← xCoeff_def]
          rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha_gt
          · have ha0' : a = 0 := by omega
            rw [ha0', hx0, zero_mul]
          · omega
          · rcases Nat.lt_trichotomy b 1 with hb0 | rfl | hb_gt
            · have hb0' : b = 0 := by omega
              rw [hb0', hx0, mul_zero]
            · omega
            · have ha_lt : a - 2 < k := by omega
              rw [show a = (a - 2) + 2 by omega, ih (a - 2) ha_lt, zero_mul]
        rw [hmid, add_zero]
        dsimp only
        rw [← xCoeff_def, ← xCoeff_def, hx1]
        ring
      rw [hsq] at hc
      have hunit : (1 - 2 * PowerSeries.X * quadCatalanSeries R) * xCoeff ψ (k + 2) = 0 := by
        linear_combination -hc
      exact (isUnit_one_sub_two_mul_X_mul_quadCatalan R).mul_right_eq_zero.mp hunit
  refine ext_xCoeff fun n ↦ ?_
  rcases n with _ | _ | k
  · rw [hx0]
    simp [ψ₂, xCoeff_def]
  · rw [hx1]
    simp [ψ₂, xCoeff_def]
  · rw [hx_ge2 k, xCoeff_def, AlgEquiv.apply_symm_apply, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k)]

/-- **Irrationality counterexample (`counterQ2`) with rational constant term.** Even when `Q₂`
admits a unique solution `ψ` whose constant term `[x⁰] ψ = 0` is rational, vanishing of
`dQpsi Q₂ ψ` allows `[x¹] ψ` to be irrational. -/
theorem step1_counterexample_rational_zero_irrational_one (K : Type*) [Field K] :
    (∃! ψ : MvPowerSeries (Fin 2) K, IsBivFESolution (counterQ2 K) ψ) ∧
      ∃ ψ : MvPowerSeries (Fin 2) K,
        IsBivFESolution (counterQ2 K) ψ ∧
          PowerSeries.IsRational (xCoeff ψ 0) ∧
          dQpsi (counterQ2 K) ψ = 0 ∧
          ¬ PowerSeries.IsRational (xCoeff ψ 1) := by
  let ψ₂ : MvPowerSeries (Fin 2) K :=
    (bivEquivIter K).symm (PowerSeries.X * PowerSeries.C (quadCatalanSeries K))
  have huniq := existsUnique_isBivFESolution_counterQ2 K
  refine ⟨huniq, ψ₂, ?_, ?_, ?_, ?_⟩
  · rw [isBivFESolution_counterQ2_iff]
    simp only [ψ₂, AlgEquiv.apply_symm_apply]
    have hfac :
        PowerSeries.C PowerSeries.X * (PowerSeries.X * PowerSeries.C (quadCatalanSeries K)) ^ 2 -
            PowerSeries.X * (PowerSeries.X * PowerSeries.C (quadCatalanSeries K)) +
            PowerSeries.X ^ 2 * PowerSeries.C PowerSeries.X =
          PowerSeries.X ^ 2 * PowerSeries.C
            (PowerSeries.X * quadCatalanSeries K ^ 2 - quadCatalanSeries K + PowerSeries.X) := by
      simp only [map_add, map_sub, map_mul, map_pow]
      ring
    rw [hfac, quadCatalanSeries_eq K, map_zero, mul_zero]
  · have hx0 : xCoeff ψ₂ 0 = 0 := by simp [ψ₂, xCoeff_def]
    rw [hx0]
    exact PowerSeries.isRational_zero
  · have hx0 : xCoeff ψ₂ 0 = 0 := by simp [ψ₂, xCoeff_def]
    rw [counterQ2_def, sq, sq]
    simp [hx0]
  · have hx1 : xCoeff ψ₂ 1 = quadCatalanSeries K := by simp [ψ₂, xCoeff_def]
    rw [hx1]
    exact not_isRational_of_X_mul_sq_sub_add_X (quadCatalanSeries_eq K)

end Step1Counterexamples

/-! ### Part 3: Counterexample to Step 3 (`main.tex:124-135`) -/

section Step3Counterexample

/-- Step 3 counterexample functional equation: `Q₃(ψ, g, x, y) = ψ² - (1 + y) ψ + x y + g`. -/
noncomputable def counterQ3 (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 ^ 2 - (1 + MvPolynomial.X 3) * MvPolynomial.X 0 +
    MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 1

/-- Definitional unfolding of `counterQ3`. -/
theorem counterQ3_def (R : Type*) [CommRing R] :
    counterQ3 R =
      MvPolynomial.X 0 ^ 2 - (1 + MvPolynomial.X 3) * MvPolynomial.X 0 +
        MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 1 := by
  rfl

/-- Step 3 counterexample univariate elimination polynomial: `P₁(g, x) = g`. -/
noncomputable def counterP1 (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0

/-- Definitional unfolding of `counterP1`. -/
theorem counterP1_def (R : Type*) [CommRing R] :
    counterP1 R = MvPolynomial.X 0 := by
  rfl

/-- Step 3 counterexample bivariate elimination polynomial:
`P₂(ψ, x, y) = ψ² - (1 + y) ψ + x y`. -/
noncomputable def counterP2 (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 ^ 2 - (1 + MvPolynomial.X 2) * MvPolynomial.X 0 +
    MvPolynomial.X 1 * MvPolynomial.X 2

/-- Definitional unfolding of `counterP2`. -/
theorem counterP2_def (R : Type*) [CommRing R] :
    counterP2 R =
      MvPolynomial.X 0 ^ 2 - (1 + MvPolynomial.X 2) * MvPolynomial.X 0 +
        MvPolynomial.X 1 * MvPolynomial.X 2 := by
  rfl

private noncomputable def invOneAddX (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.invOfUnit (1 + PowerSeries.X) 1

private theorem one_add_X_mul_invOneAddX (R : Type*) [CommRing R] :
    (1 + PowerSeries.X) * invOneAddX R = 1 :=
  PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp)

private theorem isRational_invOneAddX (R : Type*) [CommRing R] [Nontrivial R] :
    PowerSeries.IsRational (invOneAddX R) := by
  refine PowerSeries.isRational_def.mpr ⟨1, 1 + Polynomial.X, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : R[X] ↦ p.coeff 0) h0
    simp at hc
  · simpa using one_add_X_mul_invOneAddX R

private noncomputable def counterQ3XCoeff (R : Type*) [CommRing R] : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 =>
    invOneAddX R *
      ((if n = 0 then PowerSeries.X else 0) +
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          if _ : ab.1 < n + 1 ∧ ab.2 < n + 1 then
            counterQ3XCoeff R ab.1 * counterQ3XCoeff R ab.2
          else 0)
termination_by n => n
decreasing_by all_goals omega

private theorem counterQ3XCoeff_zero (R : Type*) [CommRing R] :
    counterQ3XCoeff R 0 = 0 := by
  simp [counterQ3XCoeff]

private theorem counterQ3XCoeff_succ (R : Type*) [CommRing R] (n : ℕ) :
    counterQ3XCoeff R (n + 1) =
      invOneAddX R *
        ((if n = 0 then PowerSeries.X else 0) +
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
            counterQ3XCoeff R ab.1 * counterQ3XCoeff R ab.2) := by
  rw [counterQ3XCoeff]
  congr 2
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hlt : ab.1 < n + 1 ∧ ab.2 < n + 1
  · split_ifs; rfl
  · split_ifs
    rcases (by omega : ab.1 = 0 ∨ ab.2 = 0) with ha | hb
    · rw [ha, counterQ3XCoeff_zero, zero_mul]
    · rw [hb, counterQ3XCoeff_zero, mul_zero]

private theorem constantCoeff_counterQ3XCoeff (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.constantCoeff (counterQ3XCoeff R n) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [counterQ3XCoeff_zero]
    | succ m =>
      rw [counterQ3XCoeff_succ, map_mul, map_add, map_sum]
      have hX : PowerSeries.constantCoeff (if m = 0 then (PowerSeries.X : PowerSeries R) else 0) =
          0 := by
        split_ifs <;> simp
      have hsum :
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
            PowerSeries.constantCoeff (counterQ3XCoeff R ab.1 * counterQ3XCoeff R ab.2) = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [map_mul]
        rcases eq_or_ne ab.1 0 with ha0 | ha_ne
        · rw [ha0, counterQ3XCoeff_zero, map_zero, zero_mul]
        · rw [ih ab.2 (by omega), mul_zero]
      rw [hX, hsum, add_zero, mul_zero]

private theorem isRational_counterQ3XCoeff (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.IsRational (counterQ3XCoeff K n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [counterQ3XCoeff_zero]
      exact PowerSeries.isRational_zero
    | succ m =>
      rw [counterQ3XCoeff_succ]
      refine (isRational_invOneAddX K).mul (PowerSeries.IsRational.add ?_ ?_)
      · split_ifs
        · exact PowerSeries.isRational_X
        · exact PowerSeries.isRational_zero
      · refine Finset.sum_induction _ (fun f ↦ PowerSeries.IsRational f)
          (fun _ _ ha hb ↦ ha.add hb) PowerSeries.isRational_zero fun ab hab ↦ ?_
        have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hlt : ab.1 < m + 1 ∧ ab.2 < m + 1
        · exact (ih ab.1 hlt.1).mul (ih ab.2 hlt.2)
        · rcases (by omega : ab.1 = 0 ∨ ab.2 = 0) with ha | hb
          · rw [ha, counterQ3XCoeff_zero, zero_mul]
            exact PowerSeries.isRational_zero
          · rw [hb, counterQ3XCoeff_zero, mul_zero]
            exact PowerSeries.isRational_zero

private noncomputable def counterQ3Series (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  (bivEquivIter R).symm (PowerSeries.mk (counterQ3XCoeff R))

private theorem xCoeff_counterQ3Series (R : Type*) [CommRing R] (n : ℕ) :
    xCoeff (counterQ3Series R) n = counterQ3XCoeff R n := by
  simp [counterQ3Series, xCoeff_def]

private theorem bivToUnivarYZero_counterQ3Series (R : Type*) [CommRing R] :
    bivToUnivarYZero R (counterQ3Series R) = 0 := by
  ext n
  rw [coeff_bivToUnivarYZero, show Finsupp.single (0 : Fin 2) n =
      Finsupp.single 0 n + Finsupp.single 1 0 by simp, ← coeff_xCoeff, xCoeff_counterQ3Series,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_counterQ3XCoeff, map_zero]

private theorem bivEvalYZero_eq_zero_of_bivToUnivarYZero_eq_zero {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} (h : bivToUnivarYZero R ψ = 0) :
    bivEvalYZero R ψ = 0 := by
  ext d
  rw [coeff_bivEvalYZero]
  split_ifs
  · rw [← coeff_bivToUnivarYZero, h, map_zero, MvPowerSeries.coeff_zero]
  · simp

private theorem bivEvalYZero_eq_one_of_bivToUnivarYZero_eq_one {R : Type*} [CommRing R]
    {ψ : MvPowerSeries (Fin 2) R} (h : bivToUnivarYZero R ψ = 1) :
    bivEvalYZero R ψ = 1 := by
  ext d
  rw [coeff_bivEvalYZero]
  split_ifs with hd
  · rw [← coeff_bivToUnivarYZero, h, PowerSeries.coeff_one]
    split_ifs with hd0
    · have h0 : d = 0 := by ext k; fin_cases k <;> simp [hd0, hd]
      simp [h0]
    · have hne : d ≠ 0 := fun h0 ↦ hd0 (by simp [h0])
      simp [MvPowerSeries.coeff_one, hne]
  · have hne : d ≠ 0 := fun h0 ↦ hd (by simp [h0])
    simp [MvPowerSeries.coeff_one, hne]

private theorem evalBivPoly3_counterP2_counterQ3Series (R : Type*) [CommRing R] :
    evalBivPoly3 (counterP2 R) (counterQ3Series R) = 0 := by
  apply (bivEquivIter R).injective
  have hF : bivEquivIter R (counterQ3Series R) = PowerSeries.mk (counterQ3XCoeff R) := by
    simp [counterQ3Series]
  rw [evalBivPoly3_def, counterP2_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, bivEquivIter_X_zero, bivEquivIter_X_one]
  rw [hF, show (1 + PowerSeries.C PowerSeries.X : PowerSeries (PowerSeries R)) =
      PowerSeries.C (1 + PowerSeries.X) by simp]
  ext n
  cases n with
  | zero =>
    rw [map_zero, map_add, map_sub, PowerSeries.coeff_zero_X_mul, add_zero,
      coeff_C_mul_powerSeries, sq, PowerSeries.coeff_mul,
      Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_mk,
      counterQ3XCoeff_zero, zero_mul, mul_zero, sub_zero]
  | succ m =>
    rw [map_zero, map_add, map_sub, sq, PowerSeries.coeff_mul, coeff_C_mul_powerSeries,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
    simp only [PowerSeries.coeff_mk]
    rw [counterQ3XCoeff_succ, ← mul_assoc, one_add_X_mul_invOneAddX, one_mul]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      rw [add_comm PowerSeries.X, ← sub_sub, sub_self, zero_sub, neg_add_cancel]
    · simp only [hm, ↓reduceIte, zero_add, sub_self, add_zero]

private theorem evalBivFE_counterQ3_eq_evalBivPoly3_add (R : Type*) [CommRing R]
    (ψ : MvPowerSeries (Fin 2) R) :
    evalBivFE (counterQ3 R) ψ = evalBivPoly3 (counterP2 R) ψ + bivEvalYZero R ψ := by
  rw [counterQ3_def, evalBivFE_def, evalBivPoly3_def, counterP2_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- Over any integral domain `R`, `counterQ3 R` admits a unique bivariate formal power series
solution `ψ₁`. -/
theorem existsUnique_isBivFESolution_counterQ3 (R : Type*) [CommRing R] [IsDomain R] :
    ∃! ψ : MvPowerSeries (Fin 2) R, IsBivFESolution (counterQ3 R) ψ := by
  have hψ₁ : IsBivFESolution (counterQ3 R) (counterQ3Series R) := by
    rw [isBivFESolution_def, evalBivFE_counterQ3_eq_evalBivPoly3_add,
      evalBivPoly3_counterP2_counterQ3Series, zero_add,
      bivEvalYZero_eq_zero_of_bivToUnivarYZero_eq_zero (bivToUnivarYZero_counterQ3Series R)]
  refine ⟨counterQ3Series R, hψ₁, ?_⟩
  intro ψ hψ
  have hFE : evalBivFE (counterQ3 R) ψ = 0 := (isBivFESolution_def _ _).mp hψ
  have hy0_eq := congrArg (bivToUnivarYZero R) hFE
  rw [evalBivFE_counterQ3_eq_evalBivPoly3_add, evalBivPoly3_def, counterP2_def] at hy0_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, bivToUnivarYZero_X_zero, bivToUnivarYZero_X_one,
    bivToUnivarYZero_bivEvalYZero, mul_zero, add_zero, one_mul, sub_add_cancel] at hy0_eq
  have hy0 : bivToUnivarYZero R ψ = 0 := sq_eq_zero_iff.mp hy0_eq
  have hP2 : evalBivPoly3 (counterP2 R) ψ = 0 := by
    have h1 := hFE
    rw [evalBivFE_counterQ3_eq_evalBivPoly3_add,
      bivEvalYZero_eq_zero_of_bivToUnivarYZero_eq_zero hy0, add_zero] at h1
    exact h1
  have hF :
      (bivEquivIter R ψ) ^ 2 - PowerSeries.C (1 + PowerSeries.X) * bivEquivIter R ψ +
        PowerSeries.X * PowerSeries.C PowerSeries.X = 0 := by
    have h1 := congrArg (bivEquivIter R) hP2
    rw [evalBivPoly3_def, counterP2_def] at h1
    simpa [map_add, map_sub, map_mul, map_pow, map_one, map_zero] using h1
  have hx_eq : ∀ n : ℕ, xCoeff ψ n = counterQ3XCoeff R n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [counterQ3XCoeff_zero]
        have hc0 := congrArg (PowerSeries.coeff 0) hF
        rw [map_zero, map_add, map_sub, coeff_C_mul_powerSeries, PowerSeries.coeff_zero_X_mul,
          add_zero, sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff] at hc0
        simp_rw [← xCoeff_def] at hc0
        have hfac : xCoeff ψ 0 * (xCoeff ψ 0 - (1 + PowerSeries.X)) = 0 := by
          linear_combination hc0
        have hc_const : PowerSeries.constantCoeff (xCoeff ψ 0) = 0 := by
          have h0 := congrArg (PowerSeries.coeff 0) hy0
          rw [coeff_bivToUnivarYZero, map_zero,
            show Finsupp.single (0 : Fin 2) 0 = Finsupp.single 0 0 + Finsupp.single 1 0 by simp,
            ← coeff_xCoeff, PowerSeries.coeff_zero_eq_constantCoeff] at h0
          exact h0
        have hunit : IsUnit (xCoeff ψ 0 - (1 + PowerSeries.X)) := by
          apply PowerSeries.isUnit_iff_constantCoeff.mpr
          rw [map_sub, map_add, hc_const, map_one, PowerSeries.constantCoeff_X, add_zero,
            zero_sub]
          exact isUnit_one.neg
        exact hunit.mul_left_eq_zero.mp hfac
      | succ m =>
        have hcm := congrArg (PowerSeries.coeff (m + 1)) hF
        rw [map_zero, map_add, map_sub, sq, PowerSeries.coeff_mul, coeff_C_mul_powerSeries,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] at hcm
        simp_rw [← xCoeff_def] at hcm
        have hsum_eq :
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), xCoeff ψ ab.1 * xCoeff ψ ab.2 =
              ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
                counterQ3XCoeff R ab.1 * counterQ3XCoeff R ab.2 := by
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rcases eq_or_ne ab.1 (m + 1) with ha | ha_ne
          · have hb0 : ab.2 = 0 := by omega
            have ha0 : xCoeff ψ 0 = 0 := by
              rw [ih 0 (Nat.succ_pos m), counterQ3XCoeff_zero]
            rw [hb0, ha0, counterQ3XCoeff_zero, mul_zero, mul_zero]
          · rcases eq_or_ne ab.2 (m + 1) with hb | hb_ne
            · have ha0 : ab.1 = 0 := by omega
              have h0 : xCoeff ψ 0 = 0 := by
                rw [ih 0 (Nat.succ_pos m), counterQ3XCoeff_zero]
              rw [ha0, h0, counterQ3XCoeff_zero, zero_mul, zero_mul]
            · rw [ih ab.1 (by omega), ih ab.2 (by omega)]
        rw [hsum_eq] at hcm
        have hmul :
            (1 + PowerSeries.X) * xCoeff ψ (m + 1) =
              (if m = 0 then PowerSeries.X else 0) +
                ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
                  counterQ3XCoeff R ab.1 * counterQ3XCoeff R ab.2 := by
          linear_combination -hcm
        have hmul' := congrArg (invOneAddX R * ·) hmul
        rw [← mul_assoc, mul_comm (invOneAddX R), one_add_X_mul_invOneAddX, one_mul,
          ← counterQ3XCoeff_succ] at hmul'
        exact hmul'
  refine ext_xCoeff fun n ↦ ?_
  rw [hx_eq n, xCoeff_counterQ3Series]

private theorem isUnit_or_dvd_X_one_of_dvd {K : Type*} [Field K] {c : MvPolynomial (Fin 2) K}
    (hc0 : c ≠ 0) (hc_dvd : c ∣ MvPolynomial.X 1) :
    IsUnit c ∨ MvPolynomial.X 1 ∣ c := by
  classical
  let e₀ : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    MvPolynomial.finSuccEquiv K 1
  let e₁ : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he₀_X1 : e₀ (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
    exact MvPolynomial.finSuccEquiv_X_succ
  have he₀_deg : (e₀ c).natDegree = 0 := by
    have hdvd := map_dvd e₀ hc_dvd
    rw [he₀_X1] at hdvd
    have hle :=
      Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 0))
    simpa using hle
  obtain ⟨d, hd⟩ := Polynomial.natDegree_eq_zero.mp he₀_deg
  have hd0 : d ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hd
    exact hc0 (e₀.injective (by rw [← hd, map_zero]))
  have hd_dvd_X0 : d ∣ MvPolynomial.X 0 := by
    have hdvd := map_dvd e₀ hc_dvd
    rw [he₀_X1, ← hd] at hdvd
    simpa using map_dvd (Polynomial.evalRingHom 0) hdvd
  have hd_dvd : e₁ d ∣ Polynomial.X := by
    simpa [e₁] using map_dvd e₁ hd_dvd_X0
  have he₁d0 : e₁ d ≠ 0 := fun h ↦ hd0 (e₁.injective (by rw [h, map_zero]))
  rcases eq_C_or_C_mul_X_of_dvd_X he₁d0 hd_dvd with hdeg0 | ⟨a, _, ha_eq⟩
  · left
    obtain ⟨k, hk⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have hk0 : k ≠ 0 := fun h ↦ he₁d0 (by rw [← hk, h, map_zero])
    have hd_eq : d = MvPolynomial.C k := e₁.injective (by
      rw [← hk, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      simp [Polynomial.algebraMap_eq])
    have hc_eq : c = MvPolynomial.C k := e₀.injective (by
      rw [← hd, hd_eq, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
          (Polynomial (MvPolynomial (Fin 1) K)), Polynomial.algebraMap_eq])
    rw [hc_eq]
    exact ⟨⟨MvPolynomial.C k, MvPolynomial.C k⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hk0, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hk0, map_one]⟩, rfl⟩
  · right
    have hX_dvd_d : MvPolynomial.X 0 ∣ d := by
      refine ⟨e₁.symm (Polynomial.C a), e₁.injective ?_⟩
      rw [map_mul, AlgEquiv.apply_symm_apply,
        show e₁ (MvPolynomial.X 0) = Polynomial.X by simp [e₁], mul_comm, ha_eq]
    obtain ⟨r, hr⟩ := hX_dvd_d
    refine ⟨e₀.symm (Polynomial.C r), e₀.injective ?_⟩
    rw [map_mul, he₀_X1, AlgEquiv.apply_symm_apply, ← map_mul, ← hr, hd]

/-- Over any field `K`, the bivariate elimination polynomial `counterP2 K` is irreducible in
`MvPolynomial (Fin 3) K`. -/
theorem irreducible_counterP2 (K : Type*) [Field K] : Irreducible (counterP2 K) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
    (MvPolynomial.renameEquiv K σ).trans (MvPolynomial.finSuccEquiv K 2)
  let A : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let B : MvPolynomial (Fin 2) K :=
    MvPolynomial.X 0 ^ 2 - (1 + MvPolynomial.X 1) * MvPolynomial.X 0
  let P : Polynomial (MvPolynomial (Fin 2) K) := Polynomial.C A * Polynomial.X + Polynomial.C B
  have he_P : e (counterP2 K) = P := by
    rw [counterP2_def]
    have h0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
      dsimp only [e]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show σ 0 = (0 : Fin 2).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
    have h1 : e (MvPolynomial.X 1) = Polynomial.X := by
      dsimp only [e]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show σ 1 = 0 by decide, MvPolynomial.finSuccEquiv_X_zero]
    have h2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := by
      dsimp only [e]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show σ 2 = (1 : Fin 2).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, h0, h1, h2, P, A, B]
    ring
  have hA0 : A ≠ 0 := MvPolynomial.X_ne_zero 1
  have hP_deg : P.natDegree = 1 := by
    dsimp only [P]
    refine le_antisymm ?_ ?_
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · simp
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [hA0]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have hc1 : A = 0 := by
      simpa [P] using congrArg (fun q : Polynomial (MvPolynomial (Fin 2) K) ↦ q.coeff 1) h0
    exact hA0 hc1
  have hirr_P : Irreducible P := by
    refine ⟨?_, ?_⟩
    · intro hunit
      have hdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · suffices hdeg0_unit : ∀ u v : Polynomial (MvPolynomial (Fin 2) K),
          P = u * v → u.natDegree = 0 → IsUnit u by
        intro u v huv
        have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_mul] at huv; exact hP_ne0 huv
        have hv0 : v ≠ 0 := fun h ↦ by rw [h, mul_zero] at huv; exact hP_ne0 huv
        have hsum : u.natDegree + v.natDegree = 1 := by
          rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hP_deg]
        rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0) with hu | hv
        · exact Or.inl (hdeg0_unit u v huv hu)
        · exact Or.inr (hdeg0_unit v u (by rw [mul_comm, huv]) hv)
      intro u v huv hu_deg
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
      rw [← hc]
      have hc0 : c ≠ 0 := fun h ↦ by
        rw [← hc, h, map_zero, zero_mul] at huv
        exact hP_ne0 huv
      have hc_dvd_A : c ∣ MvPolynomial.X 1 := ⟨v.coeff 1, by
        have h1 := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) K) ↦ q.coeff 1) huv
        rw [← hc, Polynomial.coeff_C_mul] at h1
        simpa [P, A] using h1⟩
      have hc_dvd_B : c ∣ B := ⟨v.coeff 0, by
        have h0 := congrArg (fun q : Polynomial (MvPolynomial (Fin 2) K) ↦ q.coeff 0) huv
        rw [← hc, Polynomial.coeff_C_mul] at h0
        simpa [P] using h0⟩
      rcases isUnit_or_dvd_X_one_of_dvd hc0 hc_dvd_A with hunit_c | hX_dvd_c
      · exact Polynomial.isUnit_C.mpr hunit_c
      · exfalso
        have hA_dvd_B : MvPolynomial.X 1 ∣ B := dvd_trans hX_dvd_c hc_dvd_B
        let ev : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
          MvPolynomial.aeval ![Polynomial.X, (0 : K[X])]
        have hev_dvd := map_dvd ev hA_dvd_B
        have hev_A : ev (MvPolynomial.X 1) = 0 := by simp [ev]
        have hev_B : ev B = Polynomial.X ^ 2 - Polynomial.X := by simp [ev, B]
        rw [hev_A, hev_B, zero_dvd_iff] at hev_dvd
        have hc2 := congrArg (fun q : K[X] ↦ q.coeff 2) hev_dvd
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc2
        simp at hc2
  rw [← he_P] at hirr_P
  exact (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp hirr_P

/-- **Counterexample to the unqualified elimination step.** Over any field `K`, `counterQ3 K`
admits a unique solution `ψ₁` satisfying all rationality and non-vanishing derivative conditions,
`evalUnivarPoly2 (counterP1 K) (ψ₁(x, 0)) = 0`, and `evalBivPoly3 (counterP2 K) ψ₁ = 0`
(`counterP2 K` irreducible). Nevertheless, `ψ₂ = 1 + y - ψ₁ ≠ ψ₁` is a second solution of
`evalBivPoly3 (counterP2 K)` whose evaluation under `counterQ3 K` is `1 ≠ 0`. -/
theorem step3_counterexample_nonunique_elim_poly (K : Type*) [Field K] :
    (∃! ψ : MvPowerSeries (Fin 2) K, IsBivFESolution (counterQ3 K) ψ) ∧
      counterP1 K ≠ 0 ∧ counterP2 K ≠ 0 ∧ Irreducible (counterP2 K) ∧
      ∃ ψ₁ ψ₂ : MvPowerSeries (Fin 2) K,
        IsBivFESolution (counterQ3 K) ψ₁ ∧
        PowerSeries.IsRational (xCoeff ψ₁ 0) ∧
        dQpsi (counterQ3 K) ψ₁ ≠ 0 ∧
        (∀ n : ℕ, PowerSeries.IsRational (xCoeff ψ₁ n)) ∧
        evalUnivarPoly2 (counterP1 K) (bivToUnivarYZero K ψ₁) = 0 ∧
        evalBivPoly3 (counterP2 K) ψ₁ = 0 ∧
        ψ₂ = 1 + MvPowerSeries.X 1 - ψ₁ ∧
        ψ₂ ≠ ψ₁ ∧
        evalBivPoly3 (counterP2 K) ψ₂ = 0 ∧
        bivToUnivarYZero K ψ₂ = 1 ∧
        evalBivFE (counterQ3 K) ψ₂ = 1 ∧
        ¬ IsBivFESolution (counterQ3 K) ψ₂ := by
  have hirr : Irreducible (counterP2 K) := irreducible_counterP2 K
  have hP1_ne : counterP1 K ≠ 0 := by rw [counterP1_def]; exact MvPolynomial.X_ne_zero 0
  have hP2_ne : counterP2 K ≠ 0 := hirr.ne_zero
  have huniq := existsUnique_isBivFESolution_counterQ3 K
  let ψ₁ : MvPowerSeries (Fin 2) K := counterQ3Series K
  let ψ₂ : MvPowerSeries (Fin 2) K := 1 + MvPowerSeries.X 1 - ψ₁
  have hψ₁_sol : IsBivFESolution (counterQ3 K) ψ₁ := by
    rw [isBivFESolution_def, evalBivFE_counterQ3_eq_evalBivPoly3_add,
      evalBivPoly3_counterP2_counterQ3Series, zero_add,
      bivEvalYZero_eq_zero_of_bivToUnivarYZero_eq_zero (bivToUnivarYZero_counterQ3Series K)]
  have hx0_ψ₁ : xCoeff ψ₁ 0 = 0 := by
    rw [xCoeff_counterQ3Series, counterQ3XCoeff_zero]
  have hdQ_ψ₁ : dQpsi (counterQ3 K) ψ₁ = -(1 + PowerSeries.X) := by
    have hev1 : evalBivFE (1 : MvPolynomial (Fin 4) K) ψ₁ = 1 := by
      rw [← MvPolynomial.C_1, evalBivFE_C, map_one]
    rw [counterQ3_def, sq]
    simp [hx0_ψ₁, hev1]
  have hdQ_ne : dQpsi (counterQ3 K) ψ₁ ≠ 0 := by
    rw [hdQ_ψ₁]
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp at hc
  have hP2_ψ₁ : evalBivPoly3 (counterP2 K) ψ₁ = 0 := evalBivPoly3_counterP2_counterQ3Series K
  have hP2_ψ₂ : evalBivPoly3 (counterP2 K) ψ₂ = 0 := by
    have h1 : evalBivPoly3 (counterP2 K) ψ₂ = evalBivPoly3 (counterP2 K) ψ₁ := by
      rw [evalBivPoly3_def, evalBivPoly3_def, counterP2_def]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ψ₂]
      ring
    rw [h1, hP2_ψ₁]
  have hy0_ψ₂ : bivToUnivarYZero K ψ₂ = 1 := by
    dsimp only [ψ₂]
    rw [map_sub, map_add, map_one, bivToUnivarYZero_X_one, bivToUnivarYZero_counterQ3Series,
      add_zero, sub_zero]
  have hev_ψ₂ : evalBivFE (counterQ3 K) ψ₂ = 1 := by
    rw [evalBivFE_counterQ3_eq_evalBivPoly3_add, hP2_ψ₂, zero_add,
      bivEvalYZero_eq_one_of_bivToUnivarYZero_eq_one hy0_ψ₂]
  have hne_ψ : ψ₂ ≠ ψ₁ := by
    intro h
    have h0 := congrArg (bivToUnivarYZero K) h
    rw [hy0_ψ₂, bivToUnivarYZero_counterQ3Series] at h0
    exact one_ne_zero h0
  refine ⟨huniq, hP1_ne, hP2_ne, hirr, ψ₁, ψ₂, hψ₁_sol, ?_, hdQ_ne, ?_, ?_, hP2_ψ₁, rfl,
    hne_ψ, hP2_ψ₂, hy0_ψ₂, hev_ψ₂, ?_⟩
  · rw [hx0_ψ₁]
    exact PowerSeries.isRational_zero
  · intro n
    rw [xCoeff_counterQ3Series]
    exact isRational_counterQ3XCoeff K n
  · rw [evalUnivarPoly2_def, counterP1_def]
    simp [ψ₁, bivToUnivarYZero_counterQ3Series]
  · rw [isBivFESolution_def, hev_ψ₂]
    exact one_ne_zero

end Step3Counterexample

end Papers.arxiv_2403_07009
