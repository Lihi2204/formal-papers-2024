module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2412_19503.MexQSeries

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Warnaar String Functions, $\mathfrak{sl}_2$ Characters, and Branching Functions

Formalization of the formal power-series and Laurent-polynomial Warnaar string functions,
$\mathfrak{sl}_2$ characters, summation-by-parts identities, branching functions, and null-root
degree-$n$ multiplicity identifications with $p^{(r)}_{2, 1}(n)$ and $p^{(r)}_{2, 2}(n)$ from
Appendix B (`\label{secB}`, lines 1759–1816) of Taichiro Takagi, *A polynomial bosonic form of
statistical configuration sums and the odd/even minimal excludant in integer partitions*
(`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19503.warnaarPrefactorExp`,
  `Papers.arxiv_2412_19503.warnaarStringC13`,
  `Papers.arxiv_2412_19503.genFun_one_eq_invOfUnit_tprod`,
  `Papers.arxiv_2412_19503.warnaarStringC13_eq_invOfUnit`: modular anomaly prefactor exponent
  and level-1 Warnaar string functions $C^{(1, 3)}_{m, \ell}(X)$ in `R⟦X⟧`.
- `Papers.arxiv_2412_19503.sl2Char`, `Papers.arxiv_2412_19503.mul_sl2Char_eq_sub`,
  `Papers.arxiv_2412_19503.sl2Char_add_two`,
  `Papers.arxiv_2412_19503.branchingLambda0`, `Papers.arxiv_2412_19503.branchingLambda1`,
  `Papers.arxiv_2412_19503.sum_branchingLambda0_mul_sl2Char`,
  `Papers.arxiv_2412_19503.sum_branchingLambda1_mul_sl2Char`,
  `Papers.arxiv_2412_19503.hasSum_chi0_mode`, `Papers.arxiv_2412_19503.hasSum_chi1_mode`:
  irreducible $\mathfrak{sl}_2$ characters, branching functions, and formal modewise character
  expansions.
- `Papers.arxiv_2412_19503.branchingLambda0_eq_mul_invOfUnit`,
  `Papers.arxiv_2412_19503.branchingLambda1_eq_mul_invOfUnit`,
  `Papers.arxiv_2412_19503.branchingLambda0_eq_mk_countMexOdd`,
  `Papers.arxiv_2412_19503.branchingLambda1_eq_mk_countMexEven`,
  `Papers.arxiv_2412_19503.coeff_branchingLambda0_eq_countMexOdd`,
  `Papers.arxiv_2412_19503.coeff_branchingLambda1_eq_countMexEven`: product factorizations and
  generating-series / degree-$n$ multiplicity identifications with $p^{(r)}_{2, 1}(n)$ and
  $p^{(r)}_{2, 2}(n)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`,
  Appendix B `\label{secB}`, lines 1759–1816):
  - Degree-$n$ $\mathfrak{sl}_2$ multiplicity interpretation (`lines 1764–1780`):
    `coeff_branchingLambda0_eq_countMexOdd`, `coeff_branchingLambda1_eq_countMexEven`.
  - Warnaar string functions, characters, and branching functions (`lines 1781–1816`):
    `warnaarPrefactorExp`, `warnaarStringC13`, `sl2Char`, `branchingLambda0`, `branchingLambda1`,
    `sum_branchingLambda0_mul_sl2Char`, `sum_branchingLambda1_mul_sl2Char`, `hasSum_chi0_mode`,
    `hasSum_chi1_mode`, `branchingLambda0_eq_mul_invOfUnit`, `branchingLambda1_eq_mul_invOfUnit`,
    `branchingLambda0_eq_mk_countMexOdd`, `branchingLambda1_eq_mk_countMexEven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open PowerSeries QAnalogue TauCeti
open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Warnaar String Functions, $\mathfrak{sl}_2$ Characters, and Branching Functions -/

section WarnaarStringsAndBranching

/-- Modular anomaly prefactor exponent $\frac{1}{8} - \frac{(\ell + 1)^2}{12}$ of Warnaar's
character $\chi_\ell^{(1, 3)}(z, q)$ (Appendix B, line 1789). -/
def warnaarPrefactorExp (ℓ : ℕ) : ℚ := 1 / 8 - ((ℓ : ℚ) + 1) ^ 2 / 12
theorem warnaarPrefactorExp_def (ℓ : ℕ) :
    warnaarPrefactorExp ℓ = 1 / 8 - ((ℓ : ℚ) + 1) ^ 2 / 12 := by rfl

/-- Specializations $\frac{1}{8} - \frac{1}{12} = \frac{1}{24}$ ($\ell = 0$) and
$\frac{1}{8} - \frac{4}{12} = -\frac{5}{24}$ ($\ell = 1$; lines 1799 and 1801). -/
theorem warnaarPrefactorExp_zero_and_one :
    warnaarPrefactorExp 0 = 1 / 24 ∧ warnaarPrefactorExp 1 = -5 / 24 := by
  simp only [warnaarPrefactorExp_def]; norm_num

/-- Exact divisibility $4 \mid (m^2 - \ell^2)$ and nonnegativity $\ell^2 \le m^2$ for all level-1
parameters $\ell \le 1$ with $m + \ell \equiv 0 \pmod 2$ (lines 1794–1796). -/
theorem four_dvd_and_sq_le_of_level_le_one {m : ℤ} {ℓ : ℕ} (hℓ : ℓ ≤ 1)
    (hpar : (m + ℓ) % 2 = 0) : 4 ∣ (m ^ 2 - (ℓ : ℤ) ^ 2) ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 := by
  interval_cases ℓ
  · obtain ⟨k, rfl⟩ : 2 ∣ m := Int.dvd_of_emod_eq_zero (by simpa using hpar)
    exact ⟨⟨k ^ 2, by push_cast; ring⟩, by push_cast; nlinarith⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨(m - 1) / 2, by omega⟩
    refine ⟨⟨k * (k + 1), by push_cast; ring⟩, ?_⟩
    push_cast; rcases le_or_gt 0 k with hk | hk <;> nlinarith

/-- **Warnaar level-1 string function** $C^{(1, 3)}_{m, \ell}(X) =
X^{(m^2 - \ell^2)/4} / (X; X)_\infty$ for $m + \ell \equiv 0 \pmod 2$ (and $0$ otherwise) in
`R⟦X⟧` (Appendix B, lines 1793–1796). -/
noncomputable def warnaarStringC13 (R : Type*) [CommRing R] (m : ℤ) (ℓ : ℕ) : R⟦X⟧ :=
  if (m + ℓ) % 2 = 0 ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 then
    (X : R⟦X⟧) ^ Int.toNat ((m ^ 2 - (ℓ : ℤ) ^ 2) / 4) * Nat.Partition.genFun (fun _ _ ↦ (1 : R))
  else 0
theorem warnaarStringC13_def (R : Type*) [CommRing R] (m : ℤ) (ℓ : ℕ) :
    warnaarStringC13 R m ℓ = if (m + ℓ) % 2 = 0 ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 then
      (X : R⟦X⟧) ^ Int.toNat ((m ^ 2 - (ℓ : ℤ) ^ 2) / 4) * Nat.Partition.genFun (fun _ _ ↦ (1 : R))
    else 0 := by rfl
@[simp, grind =] theorem warnaarStringC13_neg (R : Type*) [CommRing R] (m : ℤ) (ℓ : ℕ) :
    warnaarStringC13 R (-m) ℓ = warnaarStringC13 R m ℓ := by
  rw [warnaarStringC13_def, warnaarStringC13_def]
  have hpar : (-m + (ℓ : ℤ)) % 2 = 0 ↔ (m + (ℓ : ℤ)) % 2 = 0 := by omega
  simp only [neg_sq, hpar]

theorem warnaarStringC13_eq_zero_of_mod_ne (R : Type*) [CommRing R] {m : ℤ} {ℓ : ℕ}
    (h : (m + ℓ) % 2 ≠ 0) : warnaarStringC13 R m ℓ = 0 := by
  rw [warnaarStringC13_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 h)]

private lemma genFun_one_mul_one_sub_X (R : Type*) [CommRing R] :
    (1 - (X : R⟦X⟧)) * Nat.Partition.genFun (fun _ _ ↦ (1 : R)) =
      Nat.Partition.genFun (fun i _ ↦ if i = 1 then (0 : R) else 1) := by
  have h1 := mk_countMexOdd_eq_X_pow_mul_genFun R 0
  simp only [sq, mul_zero, pow_zero, one_mul, zero_add] at h1; rw [← h1]
  have hc : ∀ k : ℕ, coeff k (Nat.Partition.genFun (fun _ _ ↦ (1 : R))) =
      (Fintype.card k.Partition : R) := fun k ↦ by
    rw [Nat.Partition.coeff_genFun]
    have hp : ∀ q : k.Partition, q.parts.toFinsupp.prod (fun _ _ ↦ (1 : R)) = 1 :=
      fun _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl
    simp_rw [hp]; simp
  ext n; rw [sub_mul, one_mul, map_sub]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, sub_zero, hc 0, coeff_mk, countMexOdd_def]
    simp
  rw [coeff_succ_X_mul, hc (n + 1), hc n, coeff_mk, countMexOdd_def]
  simp_rw [mexOdd_eq_two_mul_add_one_iff (r := 0)]
  have hfilt : (Finset.univ.filter fun p : (n + 1).Partition ↦
      (∀ k < 0, 2 * k + 1 ∈ p.parts) ∧ 2 * 0 + 1 ∉ p.parts) =
      Finset.univ.filter fun p : (n + 1).Partition ↦ 1 ∉ p.parts := by ext p; simp
  rw [hfilt]
  have hbij : (Finset.univ.filter fun p : (n + 1).Partition ↦ 1 ∈ p.parts).card =
      Fintype.card n.Partition := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p hp ↦
      { parts := p.parts.erase 1
        parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2)
          rw [Multiset.sum_cons, p.parts_sum] at hs; omega })
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Nat.Partition.ext <| by
        have hp : p₁.parts.erase 1 = p₂.parts.erase 1 := congrArg Nat.Partition.parts heq
        rw [← Multiset.cons_erase (Finset.mem_filter.mp hp₁).2,
          ← Multiset.cons_erase (Finset.mem_filter.mp hp₂).2, hp])
      fun q _ ↦ ⟨{ parts := 1 ::ₘ q.parts
                   parts_pos := fun hx ↦ (Multiset.mem_cons.mp hx).elim (by omega) q.parts_pos
                   parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega },
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self 1 q.parts⟩,
        Nat.Partition.ext (Multiset.erase_cons_head 1 q.parts)⟩
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (n + 1).Partition)) (fun p ↦ 1 ∈ p.parts)
  rw [Finset.card_univ, hbij] at htot
  have hcast : ((Fintype.card (n + 1).Partition : ℕ) : R) = (Fintype.card n.Partition : R) +
      ((Finset.univ.filter fun p : (n + 1).Partition ↦ 1 ∉ p.parts).card : R) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast htot.symm
  rw [hcast]; ring

/-- Identification of the unrestricted partition generating series with $(X; X)_\infty^{-1}$ in
`R⟦X⟧`. -/
theorem genFun_one_eq_invOfUnit_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    Nat.Partition.genFun (fun _ _ ↦ (1 : R)) =
      invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  have hu1 : IsUnit (1 - (X : R⟦X⟧)) := by rw [isUnit_iff_constantCoeff]; simp
  refine hu1.mul_left_cancel ?_
  rw [genFun_one_mul_one_sub_X]
  have h0 := mk_countMexOdd_eq_sub_mul_invOfUnit (R := R) 0
  have h1 := mk_countMexOdd_eq_X_pow_mul_genFun R 0
  rw [h1] at h0
  simpa only [sq, mul_zero, pow_zero, one_mul, pow_one, zero_add, mul_one] using h0

/-- Infinite-product representation $C^{(1, 3)}_{m, \ell}(X) = X^{(m^2 - \ell^2)/4}
(X; X)_\infty^{-1}$ in `R⟦X⟧` (Appendix B, line 1794). -/
theorem warnaarStringC13_eq_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℤ) (ℓ : ℕ) :
    warnaarStringC13 R m ℓ = if (m + ℓ) % 2 = 0 ∧ (ℓ : ℤ) ^ 2 ≤ m ^ 2 then
      (X : R⟦X⟧) ^ Int.toNat ((m ^ 2 - (ℓ : ℤ) ^ 2) / 4) *
        invOfUnit (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (k + 1))) 1
    else 0 := by
  rw [warnaarStringC13_def, genFun_one_eq_invOfUnit_tprod]

theorem warnaarExp_even_zero (r : ℕ) :
    Int.toNat (((2 * (r : ℤ)) ^ 2 - ((0 : ℕ) : ℤ) ^ 2) / 4) = r ^ 2 := by
  have hq : ((2 * (r : ℤ)) ^ 2 - ((0 : ℕ) : ℤ) ^ 2) = 4 * ((r ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [hq, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]

theorem warnaarExp_odd_one (r : ℕ) :
    Int.toNat (((2 * (r : ℤ) + 1) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) / 4) = r * (r + 1) := by
  have hq : ((2 * (r : ℤ) + 1) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) = 4 * ((r * (r + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hq, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]

theorem warnaarStringC13_even_zero (R : Type*) [CommRing R] (r : ℕ) :
    warnaarStringC13 R (2 * (r : ℤ)) 0 =
      (X : R⟦X⟧) ^ (r ^ 2) * Nat.Partition.genFun (fun _ _ ↦ (1 : R)) := by
  have hp := (four_dvd_and_sq_le_of_level_le_one (m := 2 * (r : ℤ)) (ℓ := 0) (by decide)
    (by omega)).2
  rw [warnaarStringC13_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hp⟩ h),
    warnaarExp_even_zero]

theorem warnaarStringC13_odd_one (R : Type*) [CommRing R] (r : ℕ) :
    warnaarStringC13 R (2 * (r : ℤ) + 1) 1 =
      (X : R⟦X⟧) ^ (r * (r + 1)) * Nat.Partition.genFun (fun _ _ ↦ (1 : R)) := by
  have hp := (four_dvd_and_sq_le_of_level_le_one (m := 2 * (r : ℤ) + 1) (ℓ := 1) le_rfl
    (by omega)).2
  rw [warnaarStringC13_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, hp⟩ h),
    warnaarExp_odd_one]

/-- Character $\mathrm{ch}_{d/2}(z)$ of the $(d + 1)$-dimensional irreducible $\mathfrak{sl}_2$
module in the half-root variable $w = z^{1/2}$ (`LaurentPolynomial R`; Appendix B,
lines 1804–1805). -/
noncomputable def sl2Char (R : Type*) [CommRing R] (d : ℕ) : LaurentPolynomial R :=
  ∑ k ∈ Finset.range (d + 1), LaurentPolynomial.T ((d : ℤ) - 2 * k)
theorem sl2Char_def (R : Type*) [CommRing R] (d : ℕ) :
    sl2Char R d = ∑ k ∈ Finset.range (d + 1), LaurentPolynomial.T ((d : ℤ) - 2 * k) := by rfl
@[simp, grind =] theorem sl2Char_zero (R : Type*) [CommRing R] : sl2Char R 0 = 1 := by
  simp [sl2Char_def]
theorem sl2Char_one (R : Type*) [CommRing R] :
    sl2Char R 1 = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  simp [sl2Char_def, Finset.sum_range_succ]

/-- Weyl character denominator formula $(w - w^{-1})\, \mathrm{ch}_{d/2} = w^{d + 1} - w^{-(d + 1)}$
(Appendix B, line 1804). -/
theorem mul_sl2Char_eq_sub (R : Type*) [CommRing R] (d : ℕ) :
    (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * sl2Char R d =
      LaurentPolynomial.T ((d : ℤ) + 1) - LaurentPolynomial.T (-((d : ℤ) + 1)) := by
  rw [sl2Char_def, Finset.mul_sum]
  have hstep : ∀ k : ℕ,
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial R) *
        LaurentPolynomial.T ((d : ℤ) - 2 * k) =
      LaurentPolynomial.T ((d : ℤ) + 1 - 2 * k) -
        LaurentPolynomial.T ((d : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ)) := fun k ↦ by
    rw [sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  simp_rw [hstep]; rw [Finset.sum_range_sub']
  simp only [Nat.cast_zero, mul_zero, sub_zero]; congr 1; congr 1; push_cast; ring

/-- Step recurrence $\mathrm{ch}_{(d + 2)/2} = \mathrm{ch}_{d/2} + w^{d + 2} + w^{-(d + 2)}$ for
$\mathfrak{sl}_2$ characters. -/
theorem sl2Char_add_two (R : Type*) [CommRing R] (d : ℕ) :
    sl2Char R (d + 2) =
      sl2Char R d + LaurentPolynomial.T ((d : ℤ) + 2) + LaurentPolynomial.T (-((d : ℤ) + 2)) := by
  rw [sl2Char_def, Finset.sum_range_succ', Finset.sum_range_succ, sl2Char_def]
  have hmid : (∑ k ∈ Finset.range (d + 1),
      (LaurentPolynomial.T (((d + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) : LaurentPolynomial R)) =
      ∑ k ∈ Finset.range (d + 1), LaurentPolynomial.T ((d : ℤ) - 2 * k) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  have htop : (LaurentPolynomial.T (((d + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) : LaurentPolynomial R) =
      LaurentPolynomial.T ((d : ℤ) + 2) := rfl
  have hbot : (LaurentPolynomial.T (((d + 2 : ℕ) : ℤ) - 2 * ((d + 1 + 1 : ℕ) : ℤ)) :
      LaurentPolynomial R) = LaurentPolynomial.T (-((d : ℤ) + 2)) := by
    congr 1; push_cast; ring
  rw [hmid, htop, hbot]; ring

/-- Branching function $b^{V(\Lambda_0)}_{2r \overline{\Lambda}_1}(X) = C^{(1, 3)}_{2r, 0}(X) -
C^{(1, 3)}_{2r + 2, 0}(X)$ for $V(\Lambda_0)$ (Appendix B, line 1808). -/
noncomputable def branchingLambda0 (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  warnaarStringC13 R (2 * r) 0 - warnaarStringC13 R (2 * r + 2) 0
theorem branchingLambda0_def (R : Type*) [CommRing R] (r : ℕ) :
    branchingLambda0 R r = warnaarStringC13 R (2 * r) 0 - warnaarStringC13 R (2 * r + 2) 0 := by
  rfl

/-- Branching function $b^{V(\Lambda_1)}_{(2r + 1) \overline{\Lambda}_1}(X) =
C^{(1, 3)}_{2r + 1, 1}(X) - C^{(1, 3)}_{2r + 3, 1}(X)$ for $V(\Lambda_1)$ (Appendix B,
line 1810). -/
noncomputable def branchingLambda1 (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  warnaarStringC13 R (2 * r + 1) 1 - warnaarStringC13 R (2 * r + 3) 1
theorem branchingLambda1_def (R : Type*) [CommRing R] (r : ℕ) :
    branchingLambda1 R r = warnaarStringC13 R (2 * r + 1) 1 - warnaarStringC13 R (2 * r + 3) 1 := by
  rfl

private lemma sum_Icc_step_symm {A : Type*} [CommRing A] (Cfn : ℤ → A) (ℓ : ℕ)
    (hneg : ∀ m, Cfn (-m) = Cfn m) (hpar : ∀ m : ℤ, (m + ℓ) % 2 ≠ 0 → Cfn m = 0)
    {M : ℤ} (hM : 0 ≤ M) (hodd : (M + 1 + (ℓ : ℤ)) % 2 ≠ 0) :
    (∑ m ∈ Finset.Icc (-(M + 2)) (M + 2),
        LaurentPolynomial.C (Cfn m) * LaurentPolynomial.T (-m)) =
      (∑ m ∈ Finset.Icc (-M) M,
        LaurentPolynomial.C (Cfn m) * LaurentPolynomial.T (-m)) +
      LaurentPolynomial.C (Cfn (M + 2)) *
        (LaurentPolynomial.T (M + 2) + LaurentPolynomial.T (-(M + 2))) := by
  have hsplit : Finset.Icc (-(M + 2)) (M + 2) =
      insert (-(M + 2)) (insert (-(M + 1)) (insert (M + 1) (insert (M + 2)
        (Finset.Icc (-M) M)))) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have h0_pos : Cfn (M + 1) = 0 := hpar (M + 1) hodd
  have h0_neg : Cfn (-(M + 1)) = 0 := hpar (-(M + 1)) (by omega)
  simp only [h0_pos, h0_neg, map_zero, zero_mul, zero_add, hneg (M + 2), neg_neg]
  ring

/-- Abstract finite summation-by-parts identity on even string functions in `A[T;T⁻¹]`. -/
theorem sum_branching_mul_sl2Char_even_gen {A : Type*} [CommRing A] (Cfn : ℤ → A)
    (hneg : ∀ m, Cfn (-m) = Cfn m) (hpar : ∀ m : ℤ, (m + (0 : ℕ)) % 2 ≠ 0 → Cfn m = 0) (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1),
        LaurentPolynomial.C (Cfn (2 * r) - Cfn (2 * r + 2)) * sl2Char A (2 * r)) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        LaurentPolynomial.C (Cfn m) * LaurentPolynomial.T (-m)) -
      LaurentPolynomial.C (Cfn (2 * N + 2)) * sl2Char A (2 * N) := by
  induction N with
  | zero => simp [sl2Char_zero, sub_mul]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := sum_Icc_step_symm Cfn 0 hneg hpar (M := 2 * (N : ℤ)) (by omega) (by omega)
    rw [show (2 * ((N + 1 : ℕ) : ℤ)) = 2 * (N : ℤ) + 2 by push_cast; ring,
      show 2 * (N : ℤ) + 2 + 2 = 2 * (N : ℤ) + 4 by ring,
      show 2 * (N + 1) = 2 * N + 2 by omega, sl2Char_add_two, hstep]
    push_cast; simp only [map_sub, sub_mul, mul_add]
    rw [show (2 * (N : ℤ) + 2 : ℤ) = ((2 * N + 2 : ℕ) : ℤ) by push_cast; ring]
    ring

/-- Abstract finite summation-by-parts identity on odd string functions in `A[T;T⁻¹]`. -/
theorem sum_branching_mul_sl2Char_odd_gen {A : Type*} [CommRing A] (Cfn : ℤ → A)
    (hneg : ∀ m, Cfn (-m) = Cfn m) (hpar : ∀ m : ℤ, (m + (1 : ℕ)) % 2 ≠ 0 → Cfn m = 0) (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1),
        LaurentPolynomial.C (Cfn (2 * r + 1) - Cfn (2 * r + 3)) * sl2Char A (2 * r + 1)) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * N + 1),
        LaurentPolynomial.C (Cfn m) * LaurentPolynomial.T (-m)) -
      LaurentPolynomial.C (Cfn (2 * N + 3)) * sl2Char A (2 * N + 1) := by
  induction N with
  | zero =>
    have hIcc : Finset.Icc (-1 : ℤ) 1 = insert (-1) (insert 0 (insert 1 ∅)) := by decide
    have h0 : Cfn 0 = 0 := hpar 0 (by decide)
    simp only [Nat.cast_zero, mul_zero, zero_add, Finset.sum_range_one, sl2Char_one, hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_empty, h0, map_zero, zero_mul, zero_add, add_zero,
      hneg 1, neg_neg, map_sub, sub_mul, mul_add]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := sum_Icc_step_symm Cfn 1 hneg hpar (M := 2 * (N : ℤ) + 1) (by omega) (by omega)
    rw [show 2 * ((N + 1 : ℕ) : ℤ) + 1 = (2 * (N : ℤ) + 1) + 2 by push_cast; ring,
      show 2 * ((N + 1 : ℕ) : ℤ) + 3 = (2 * (N : ℤ) + 1) + 4 by push_cast; ring,
      show 2 * (N : ℤ) + 3 = (2 * (N : ℤ) + 1) + 2 by ring,
      show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega, sl2Char_add_two, hstep]
    push_cast; simp only [map_sub, sub_mul, mul_add]
    rw [show (2 * (N : ℤ) + 1) + 2 = ((2 * N + 1 + 2 : ℕ) : ℤ) by push_cast; ring]
    ring

/-- **Finite summation-by-parts identity for $V(\Lambda_0)$** in `(R⟦X⟧)[T;T⁻¹]` (Appendix B,
lines 1789–1799). -/
theorem sum_branchingLambda0_mul_sl2Char (R : Type*) [CommRing R] (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1),
        LaurentPolynomial.C (branchingLambda0 R r) * sl2Char (R⟦X⟧) (2 * r)) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        LaurentPolynomial.C (warnaarStringC13 R m 0) * LaurentPolynomial.T (-m)) -
      LaurentPolynomial.C (warnaarStringC13 R (2 * N + 2) 0) * sl2Char (R⟦X⟧) (2 * N) := by
  simp_rw [branchingLambda0_def]
  exact sum_branching_mul_sl2Char_even_gen (fun m ↦ warnaarStringC13 R m 0)
    (fun m ↦ warnaarStringC13_neg R m 0) (fun m h ↦ warnaarStringC13_eq_zero_of_mod_ne R h) N

/-- **Finite summation-by-parts identity for $V(\Lambda_1)$** in `(R⟦X⟧)[T;T⁻¹]` (Appendix B,
lines 1789–1802). -/
theorem sum_branchingLambda1_mul_sl2Char (R : Type*) [CommRing R] (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1),
        LaurentPolynomial.C (branchingLambda1 R r) * sl2Char (R⟦X⟧) (2 * r + 1)) =
      (∑ m ∈ Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * N + 1),
        LaurentPolynomial.C (warnaarStringC13 R m 1) * LaurentPolynomial.T (-m)) -
      LaurentPolynomial.C (warnaarStringC13 R (2 * N + 3) 1) * sl2Char (R⟦X⟧) (2 * N + 1) := by
  simp_rw [branchingLambda1_def]
  exact sum_branching_mul_sl2Char_odd_gen (fun m ↦ warnaarStringC13 R m 1)
    (fun m ↦ warnaarStringC13_neg R m 1) (fun m h ↦ warnaarStringC13_eq_zero_of_mod_ne R h) N

private lemma X_pow_dvd_branchingLambda0 {R : Type*} [CommRing R] (r : ℕ) :
    (X : R⟦X⟧) ^ (r ^ 2) ∣ branchingLambda0 R r := by
  rw [branchingLambda0_def, show (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
    warnaarStringC13_even_zero, warnaarStringC13_even_zero]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_refl _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by simp only [sq]; nlinarith)) _)

private lemma X_pow_dvd_branchingLambda1 {R : Type*} [CommRing R] (r : ℕ) :
    (X : R⟦X⟧) ^ (r * (r + 1)) ∣ branchingLambda1 R r := by
  rw [branchingLambda1_def,
    show (2 * (r : ℤ) + 3) = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
    warnaarStringC13_odd_one, warnaarStringC13_odd_one]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_refl _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _)

private lemma coeff_sum_warnaar_Icc {R : Type*} [CommRing R] {a b k : ℤ}
    (ha : a ≤ -k) (hb : -k ≤ b) (ℓ : ℕ) :
    (∑ m ∈ Finset.Icc a b,
        LaurentPolynomial.C (warnaarStringC13 R m ℓ) * LaurentPolynomial.T (-m)).coeff k =
      warnaarStringC13 R k ℓ := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  rw [Finset.sum_eq_single (-k)]
  · simp [warnaarStringC13_neg]
  · intro m _ hm; simp [show (-m = k) ↔ (m = -k) by omega, hm]
  · intro hk; exact absurd (Finset.mem_Icc.mpr ⟨ha, hb⟩) hk

/-- Modewise $V(\Lambda_0)$ character identity in `R⟦X⟧` at each $w^k = z^{k/2}$ mode (Appendix B,
line 1799). -/
theorem hasSum_chi0_mode (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℤ) :
    HasSum
      (fun r : ℕ ↦ (sl2Char (R⟦X⟧) (2 * r)).coeff k * branchingLambda0 R r)
      (warnaarStringC13 R k 0) := by
  refine hasSum_of_X_pow_dvd_sum_sub (fun d ↦ Int.natAbs k + d + 1) (fun d r hr ↦ by
    have hpow : d + 1 ≤ r ^ 2 := by
      have h1 : d + 1 ≤ r := by omega
      rw [sq]; exact h1.trans (Nat.le_mul_self r)
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hpow).trans (X_pow_dvd_branchingLambda0 r)) _)
    fun d ↦ coeff_eq_of_X_pow_dvd_sub ?_
  set N := Int.natAbs k + d
  have hsum := congrArg (fun p : LaurentPolynomial (R⟦X⟧) ↦ p.coeff k)
    (sum_branchingLambda0_mul_sl2Char R N)
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_sum_warnaar_Icc (by omega) (by omega)] at hsum
  simp_rw [LaurentPolynomial.coeff_C_mul] at hsum
  have hcomm : (∑ r ∈ Finset.range (N + 1),
        (sl2Char (R⟦X⟧) (2 * r)).coeff k * branchingLambda0 R r) =
      ∑ r ∈ Finset.range (N + 1),
        branchingLambda0 R r * (sl2Char (R⟦X⟧) (2 * r)).coeff k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hsum, sub_sub_cancel_left, dvd_neg]
  rw [show (2 * (N : ℤ) + 2) = 2 * ((N + 1 : ℕ) : ℤ) by push_cast; ring,
    warnaarStringC13_even_zero]
  have hNd : d + 1 ≤ N + 1 := by omega
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (by simp only [sq]; nlinarith)) _) _

/-- `tsum` form of `hasSum_chi0_mode` in `R⟦X⟧`. -/
theorem tsum_chi0_mode (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (k : ℤ) :
    (∑' r : ℕ, (sl2Char (R⟦X⟧) (2 * r)).coeff k * branchingLambda0 R r) =
      warnaarStringC13 R k 0 :=
  (hasSum_chi0_mode R k).tsum_eq

/-- Modewise $V(\Lambda_1)$ character identity in `R⟦X⟧` at each $w^k = z^{k/2}$ mode (Appendix B,
line 1801). -/
theorem hasSum_chi1_mode (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℤ) :
    HasSum
      (fun r : ℕ ↦ (sl2Char (R⟦X⟧) (2 * r + 1)).coeff k * branchingLambda1 R r)
      (warnaarStringC13 R k 1) := by
  refine hasSum_of_X_pow_dvd_sum_sub (fun d ↦ Int.natAbs k + d + 1) (fun d r hr ↦ by
    have hpow : d + 1 ≤ r * (r + 1) := by
      have h1 : d + 1 ≤ r := by omega
      exact h1.trans (Nat.le_mul_of_pos_right r (Nat.succ_pos r))
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hpow).trans (X_pow_dvd_branchingLambda1 r)) _)
    fun d ↦ coeff_eq_of_X_pow_dvd_sub ?_
  set N := Int.natAbs k + d
  have hsum := congrArg (fun p : LaurentPolynomial (R⟦X⟧) ↦ p.coeff k)
    (sum_branchingLambda1_mul_sl2Char R N)
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_sum_warnaar_Icc (by omega) (by omega)] at hsum
  simp_rw [LaurentPolynomial.coeff_C_mul] at hsum
  have hcomm : (∑ r ∈ Finset.range (N + 1),
        (sl2Char (R⟦X⟧) (2 * r + 1)).coeff k * branchingLambda1 R r) =
      ∑ r ∈ Finset.range (N + 1),
        branchingLambda1 R r * (sl2Char (R⟦X⟧) (2 * r + 1)).coeff k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hsum, sub_sub_cancel_left, dvd_neg]
  rw [show (2 * (N : ℤ) + 3) = 2 * ((N + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
    warnaarStringC13_odd_one]
  have hNd : d + 1 ≤ N + 1 := by omega
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _

/-- `tsum` form of `hasSum_chi1_mode` in `R⟦X⟧`. -/
theorem tsum_chi1_mode (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (k : ℤ) :
    (∑' r : ℕ, (sl2Char (R⟦X⟧) (2 * r + 1)).coeff k * branchingLambda1 R r) =
      warnaarStringC13 R k 1 :=
  (hasSum_chi1_mode R k).tsum_eq

/-- Infinite-product factorization of the $V(\Lambda_0)$ branching function in `R⟦X⟧` (Appendix B,
lines 1808–1809). -/
theorem branchingLambda0_eq_mul_invOfUnit (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) :
    branchingLambda0 R r =
      ((X : R⟦X⟧) ^ (r ^ 2) * (1 - (X : R⟦X⟧) ^ (2 * r + 1))) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  rw [branchingLambda0_def, show (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
    warnaarStringC13_even_zero, warnaarStringC13_even_zero, genFun_one_eq_invOfUnit_tprod,
    ← sub_mul, show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]
  ring

/-- Infinite-product factorization of the $V(\Lambda_1)$ branching function in `R⟦X⟧` (Appendix B,
lines 1810–1812). -/
theorem branchingLambda1_eq_mul_invOfUnit (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) :
    branchingLambda1 R r =
      ((X : R⟦X⟧) ^ (r * (r + 1)) * (1 - (X : R⟦X⟧) ^ (2 * (r + 1)))) *
        invOfUnit (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (m + 1))) 1 := by
  rw [branchingLambda1_def,
    show (2 * (r : ℤ) + 3) = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
    warnaarStringC13_odd_one, warnaarStringC13_odd_one, genFun_one_eq_invOfUnit_tprod,
    ← sub_mul, show (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) by ring, pow_add]
  ring

private lemma map_genFun_one (R : Type*) [CommRing R] :
    PowerSeries.map (Int.castRingHom R) (Nat.Partition.genFun (fun _ _ ↦ (1 : ℤ))) =
      Nat.Partition.genFun (fun _ _ ↦ (1 : R)) := by
  ext k; rw [coeff_map, Nat.Partition.coeff_genFun, Nat.Partition.coeff_genFun, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    have hZ : q.parts.toFinsupp.prod (fun _ _ ↦ (1 : ℤ)) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
    have hR : q.parts.toFinsupp.prod (fun _ _ ↦ (1 : R)) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
    rw [hZ, hR, map_one]

/-- Generating series identification $b^{V(\Lambda_0)}_{2r \overline{\Lambda}_1}(X) =
\sum_{n \ge 0} p^{(r)}_{2, 1}(n) X^n$ in `R⟦X⟧` (Appendix B, lines 1808–1816). -/
theorem branchingLambda0_eq_mk_countMexOdd (R : Type*) [CommRing R] (r : ℕ) :
    branchingLambda0 R r = PowerSeries.mk fun n ↦ (countMexOdd r n : R) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hZ : branchingLambda0 ℤ r = PowerSeries.mk fun n ↦ (countMexOdd r n : ℤ) := by
    rw [branchingLambda0_eq_mul_invOfUnit, mk_countMexOdd_eq_sub_mul_invOfUnit,
      show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]; ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hlhs : PowerSeries.map (Int.castRingHom R) (branchingLambda0 ℤ r) =
      branchingLambda0 R r := by
    rw [branchingLambda0_def, branchingLambda0_def,
      show (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
      warnaarStringC13_even_zero, warnaarStringC13_even_zero,
      warnaarStringC13_even_zero, warnaarStringC13_even_zero]
    simp only [map_sub, map_mul, map_pow, map_X, map_genFun_one]
  have hrhs : PowerSeries.map (Int.castRingHom R) (PowerSeries.mk fun n ↦ (countMexOdd r n : ℤ)) =
      PowerSeries.mk fun n ↦ (countMexOdd r n : R) := by
    ext n; simp
  rwa [hlhs, hrhs] at hmap

/-- Generating series identification $b^{V(\Lambda_1)}_{(2r + 1) \overline{\Lambda}_1}(X) =
\sum_{n \ge 0} p^{(r)}_{2, 2}(n) X^n$ in `R⟦X⟧` (Appendix B, lines 1810–1816). -/
theorem branchingLambda1_eq_mk_countMexEven (R : Type*) [CommRing R] (r : ℕ) :
    branchingLambda1 R r = PowerSeries.mk fun n ↦ (countMexEven r n : R) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hZ : branchingLambda1 ℤ r = PowerSeries.mk fun n ↦ (countMexEven r n : ℤ) := by
    rw [branchingLambda1_eq_mul_invOfUnit, mk_countMexEven_eq_sub_mul_invOfUnit,
      show r * (r + 1) = r ^ 2 + r by ring,
      show (r + 1) ^ 2 + (r + 1) = (r ^ 2 + r) + 2 * (r + 1) by ring, pow_add]; ring
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  have hlhs : PowerSeries.map (Int.castRingHom R) (branchingLambda1 ℤ r) =
      branchingLambda1 R r := by
    rw [branchingLambda1_def, branchingLambda1_def,
      show (2 * (r : ℤ) + 3) = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      warnaarStringC13_odd_one, warnaarStringC13_odd_one,
      warnaarStringC13_odd_one, warnaarStringC13_odd_one]
    simp only [map_sub, map_mul, map_pow, map_X, map_genFun_one]
  have hrhs : PowerSeries.map (Int.castRingHom R)
      (PowerSeries.mk fun n ↦ (countMexEven r n : ℤ)) =
      PowerSeries.mk fun n ↦ (countMexEven r n : R) := by
    ext n; simp
  rwa [hlhs, hrhs] at hmap

/-- In each null-root degree `n`, the multiplicity of the `(2 * r + 1)`-dimensional
$\mathfrak{sl}_2$ module in $V(\Lambda_0)$ equals $p^{(r)}_{2, 1}(n)$ (Appendix B,
lines 1774–1780). -/
theorem coeff_branchingLambda0_eq_countMexOdd (R : Type*) [CommRing R] (r n : ℕ) :
    (branchingLambda0 R r).coeff n = (countMexOdd r n : R) := by
  rw [branchingLambda0_eq_mk_countMexOdd, coeff_mk]

/-- In each null-root degree `n`, the multiplicity of the `(2 * r + 2)`-dimensional
$\mathfrak{sl}_2$ module in $V(\Lambda_1)$ equals $p^{(r)}_{2, 2}(n)$ (Appendix B,
lines 1774–1780). -/
theorem coeff_branchingLambda1_eq_countMexEven (R : Type*) [CommRing R] (r n : ℕ) :
    (branchingLambda1 R r).coeff n = (countMexEven r n : R) := by
  rw [branchingLambda1_eq_mk_countMexEven, coeff_mk]

end WarnaarStringsAndBranching

end Papers.arxiv_2412_19503
