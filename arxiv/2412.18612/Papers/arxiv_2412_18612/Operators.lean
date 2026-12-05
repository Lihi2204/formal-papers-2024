/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awatif Muflih Alqahtani, Saleem Yousuf,
   Shahid Ahmad Wani, Roberto S. Costas-Santos, "Investigating Multidimensional Degenerate
   Hybrid Special Polynomials and Their Connection to Appell Sequences: Properties and
   Applications", arXiv:2412.18612 (v1), https://arxiv.org/abs/2412.18612. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18612/README.md.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2412_18612.Defs

import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Multiplicative and Derivative Operators, Differential Equations, and Operational Formalism

This module formalizes the monomiality operators, differential equations, partial derivative
identities, and operational exponential representation for the degenerate multidimensional
Hermite-based Appell polynomials (DMHAP) from Sections 2 and 4 of `arXiv:2412.18612v1`.

## Main declarations

* `Papers.«arxiv-2412.18612».pderiv_dmhapPoly`,
  `Papers.«arxiv-2412.18612».pderiv_zero_dmhapPoly_succ`,
  `Papers.«arxiv-2412.18612».iterate_pderiv_zero_dmhapPoly`, and
  `Papers.«arxiv-2412.18612».lam_pow_mul_pderiv_dmhapPoly`: partial derivatives and higher-order
  heat-type PDEs satisfied by DMHAP (eqs. `(4.1)`–`(4.10)`).
* `Papers.«arxiv-2412.18612».dmhapDerivOp`, `Papers.«arxiv-2412.18612».dmhapSeriesOp`, and
  `Papers.«arxiv-2412.18612».dmhapMulOp`: the derivative and multiplicative operators of DMHAP
  (Theorem 2.2, eqs. `(2.7)`–`(2.8)`).
* `Papers.«arxiv-2412.18612».dmhapDerivOp_comp_dmhapMulOp_sub` and
  `Papers.«arxiv-2412.18612».dmhapMulOp_dmhapDerivOp_dmhapPoly`: the Weyl commutator relation
  (eq. `(1.18)`) and differential equation satisfied by DMHAP (Theorem 2.3, eq. `(2.17)`).
* `Papers.«arxiv-2412.18612».dmhapEval_one_singleVarPoint`,
  `Papers.«arxiv-2412.18612».expNilpotentOp`, `Papers.«arxiv-2412.18612».dmhapShiftDiffOp`, and
  `Papers.«arxiv-2412.18612».dmhapPoly_eq_expNilpotentOp_dmhap1VarPoly`: initial value at
  `l_2 = \dots = l_r = 0, \kappa = 0` and operational exponential representation (eqs.
  `(4.11)`–`(4.12)`).

## Source correspondence

* `articlee.tex` (`arXiv:2412.18612v1`), Section 1 Eqs. (6)–(7), Section 2 Theorem 2.2
  (Eqs. (15)–(16)), Theorem 2.3 (Eq. (26)), and Section 4 Eqs. (40)–(51).
-/

public section

namespace Papers.arxiv_2412_18612

open Finset MvPolynomial PowerSeries

section PDeriv

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem inv_succ_factorial_mul_succ (m : ℕ) :
    algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : R) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
  have hq : (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, inv_mul_cancel_right₀]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq]

private theorem descFactorial_cast_mul_factorial_cast {S : Type*} [Semiring S] {n k : ℕ}
    (hle : k ≤ n) :
    (n.descFactorial k : S) * ((n - k).factorial : S) = (n.factorial : S) := by
  suffices h : n.descFactorial k * (n - k).factorial = n.factorial by rw [← Nat.cast_mul, h]
  induction k with
  | zero => simp
  | succ k ih =>
    have hle' : k ≤ n := Nat.le_of_succ_le hle
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ, mul_comm (n - k), mul_assoc, hsub, ← Nat.factorial_succ, ← hsub,
      ih hle']

private theorem sum_antidiagonal_shift_snd {M : Type*} [AddCommMonoid M] (n d : ℕ)
    (hle : d ≤ n) (f : ℕ → ℕ → M) :
    (∑ pq ∈ (antidiagonal n).filter (fun pq ↦ d ≤ pq.2), f pq.1 (pq.2 - d)) =
      ∑ ab ∈ antidiagonal (n - d), f ab.1 ab.2 := by
  refine sum_bij (fun pq _ ↦ (pq.1, pq.2 - d)) ?_ ?_ ?_ ?_
  · intro pq hpq
    rw [mem_filter, mem_antidiagonal] at hpq
    rw [mem_antidiagonal]; omega
  · intro pq1 hpq1 pq2 hpq2 heq
    rw [mem_filter] at hpq1 hpq2
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    exact Prod.ext h1 (by omega)
  · intro ab hab
    rw [mem_antidiagonal] at hab
    refine ⟨(ab.1, ab.2 + d), ?_, by simp⟩
    rw [mem_filter, mem_antidiagonal]; exact ⟨by omega, by omega⟩
  · intro _ _; rfl

private theorem coeff_degHermiteFactor_eq (r : ℕ) (lam : R) (j : Fin r) (n : ℕ) :
    PowerSeries.coeff n (degHermiteFactor r lam j) =
      if ((j : ℕ) + 1) ∣ n then
        MvPolynomial.C (algebraMap ℚ R (((n / ((j : ℕ) + 1)).factorial : ℚ)⁻¹)) *
          (MvPolynomial.C lam * MvPolynomial.X j) ^ (n / ((j : ℕ) + 1))
      else 0 := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  let c : MvPolynomial (Fin r) R := MvPolynomial.C lam * MvPolynomial.X j
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) :=
    PowerSeries.HasSubst.mul_right (PowerSeries.HasSubst.X_pow hd.ne')
  rw [degHermiteFactor_def, PowerSeries.coeff_subst' hsub]
  have hterm_eq : ∀ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
        PowerSeries.coeff n
          ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m) =
        algebraMap ℚ (MvPolynomial (Fin r) R) ((m.factorial : ℚ)⁻¹) *
          (c ^ m * if n = d * m then (1 : MvPolynomial (Fin r) R) else 0) := by
    intro m
    rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C c m, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, coeff_exp, smul_eq_mul, one_div]
  have hfin : (∑ᶠ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp (MvPolynomial (Fin r) R)) •
        PowerSeries.coeff n
          ((PowerSeries.C c * (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ d) ^ m)) =
      ∑ m ∈ range (n + 1),
        algebraMap ℚ (MvPolynomial (Fin r) R) ((m.factorial : ℚ)⁻¹) *
          (c ^ m * if n = d * m then (1 : MvPolynomial (Fin r) R) else 0) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun m hm ↦ ?_]
    · exact sum_congr rfl fun m _ ↦ hterm_eq m
    · rw [Function.mem_support, hterm_eq] at hm
      rw [Finset.mem_coe, mem_range, Nat.lt_succ_iff]
      by_contra hlt; push Not at hlt
      have hne : n ≠ d * m := by have : d * m ≥ 1 * (n + 1) := Nat.mul_le_mul hd hlt; omega
      rw [ite_eq_right (fun h ↦ absurd h hne), mul_zero, mul_zero] at hm
      exact hm rfl
  rw [hfin]
  by_cases hdvd : d ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    have hdvd' : d ∣ d * q := dvd_mul_right d q
    dsimp only [d, c]
    split_ifs with hdvd''
    · rw [Nat.mul_div_cancel_left q hd]
      have huniq : ∀ m ∈ range (d * q + 1),
          (algebraMap ℚ (MvPolynomial (Fin r) R) ((m.factorial : ℚ)⁻¹) *
            ((MvPolynomial.C lam * MvPolynomial.X j) ^ m *
              if d * q = d * m then (1 : MvPolynomial (Fin r) R) else 0)) =
          if m = q then
            MvPolynomial.C (algebraMap ℚ R ((q.factorial : ℚ)⁻¹)) *
              (MvPolynomial.C lam * MvPolynomial.X j) ^ q
          else 0 := by
        intro m _
        have heq : d * q = d * m ↔ m = q := by rw [mul_right_inj' hd.ne', eq_comm]
        split_ifs with h1 h2 h2
        · subst h2
          rw [IsScalarTower.algebraMap_eq ℚ R (MvPolynomial (Fin r) R), RingHom.comp_apply,
            MvPolynomial.C_eq_algebraMap]; ring
        · exact absurd (heq.mp h1) h2
        · exact absurd (heq.mpr h2) h1
        · ring
      have hqmem : q ∈ range (d * q + 1) :=
        mem_range.mpr (by have : q ≤ d * q := Nat.le_mul_of_pos_left q hd; omega)
      rw [sum_congr rfl huniq, sum_ite_eq' (range (d * q + 1)) q]
      simp only [hqmem, ↓reduceIte]
    · exact absurd hdvd' hdvd''
  · split_ifs with hdvd'
    · exact absurd hdvd' hdvd
    · refine sum_eq_zero fun m _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hdvd ⟨m, h⟩), mul_zero, mul_zero]

private theorem pderiv_coeff_degHermiteFactor_of_ne {r : ℕ} (lam : R) {i j : Fin r}
    (hij : j ≠ i) (n : ℕ) :
    MvPolynomial.pderiv i (PowerSeries.coeff n (degHermiteFactor r lam j)) = 0 := by
  rw [coeff_degHermiteFactor_eq]
  split_ifs with hdvd
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hij, mul_zero, zero_mul, add_zero,
      mul_zero, mul_zero]
  · rw [map_zero]

private theorem pderiv_coeff_degHermiteFactor_self_of_lt {r : ℕ} (lam : R) (i : Fin r) {n : ℕ}
    (hlt : n < (i : ℕ) + 1) :
    MvPolynomial.pderiv i (PowerSeries.coeff n (degHermiteFactor r lam i)) = 0 := by
  rw [coeff_degHermiteFactor_eq]
  split_ifs with hdvd
  · rw [Nat.div_eq_of_lt hlt, pow_zero, mul_one, MvPolynomial.pderiv_C]
  · rw [map_zero]

private theorem pderiv_coeff_degHermiteFactor_self_of_le {r : ℕ} (lam : R) (i : Fin r) {n : ℕ}
    (hle : (i : ℕ) + 1 ≤ n) :
    MvPolynomial.pderiv i (PowerSeries.coeff n (degHermiteFactor r lam i)) =
      MvPolynomial.C lam * PowerSeries.coeff (n - ((i : ℕ) + 1)) (degHermiteFactor r lam i) := by
  let d : ℕ := (i : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  rw [coeff_degHermiteFactor_eq, coeff_degHermiteFactor_eq]
  change MvPolynomial.pderiv i (if d ∣ n then _ else 0) =
    MvPolynomial.C lam * if d ∣ (n - d) then _ else 0
  have hdvd_iff : d ∣ (n - d) ↔ d ∣ n := by
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q + 1, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q - 1, ?_⟩⟩
    · rw [mul_add_one]; omega
    · subst hq
      rcases q with _ | m
      · simp [d] at hle
      · rw [Nat.add_sub_cancel_right, mul_add_one, Nat.add_sub_cancel]
  split_ifs with hdvd hdvd' hdvd'
  · rcases hdvd with ⟨q, rfl⟩
    rcases q with _ | m
    · simp [d] at hle
    · have hsub : d * (m + 1) - d = d * m := by rw [Nat.mul_add_one, Nat.add_sub_cancel]
      rw [Nat.mul_div_cancel_left (m + 1) hd, hsub, Nat.mul_div_cancel_left m hd,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_X_self, mul_one]
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc, ← mul_assoc, ← map_natCast (MvPolynomial.C (R := R)), ← map_mul,
        inv_succ_factorial_mul_succ]
      ring
  · exact absurd (hdvd_iff.mpr hdvd) hdvd'
  · exact absurd (hdvd_iff.mp hdvd') hdvd
  · rw [map_zero, mul_zero]

private theorem pderiv_coeff_prod_degHermiteFactor_of_notMem {r : ℕ} (lam : R)
    (s : Finset (Fin r)) {i : Fin r} (hi : i ∉ s) (n : ℕ) :
    MvPolynomial.pderiv i
      (PowerSeries.coeff n (∏ j ∈ s, degHermiteFactor r lam j)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul, map_sum]
    have hai : a ≠ i := fun h ↦ hi (h ▸ mem_insert_self a s)
    have his : i ∉ s := fun h ↦ hi (mem_insert_of_mem h)
    refine sum_eq_zero fun pq _ ↦ ?_
    rw [MvPolynomial.pderiv_mul, pderiv_coeff_degHermiteFactor_of_ne lam hai, ih his,
      zero_mul, mul_zero, add_zero]

private theorem pderiv_coeff_prod_degHermiteFactor_of_mem {r : ℕ} (lam : R)
    (s : Finset (Fin r)) {i : Fin r} (hi : i ∈ s) (n : ℕ) :
    MvPolynomial.pderiv i
        (PowerSeries.coeff n (∏ j ∈ s, degHermiteFactor r lam j)) =
      if ((i : ℕ) + 1) ≤ n then
        MvPolynomial.C lam *
          PowerSeries.coeff (n - ((i : ℕ) + 1)) (∏ j ∈ s, degHermiteFactor r lam j)
      else 0 := by
  classical
  let d : ℕ := (i : ℕ) + 1
  rw [← Finset.mul_prod_erase s _ hi, PowerSeries.coeff_mul, map_sum]
  have herase : ∀ pq : ℕ × ℕ,
      MvPolynomial.pderiv i
        (PowerSeries.coeff pq.1 (degHermiteFactor r lam i) *
          PowerSeries.coeff pq.2 (∏ j ∈ s.erase i, degHermiteFactor r lam j)) =
      MvPolynomial.pderiv i (PowerSeries.coeff pq.1 (degHermiteFactor r lam i)) *
        PowerSeries.coeff pq.2 (∏ j ∈ s.erase i, degHermiteFactor r lam j) := by
    intro pq
    rw [MvPolynomial.pderiv_mul,
      pderiv_coeff_prod_degHermiteFactor_of_notMem lam (s.erase i) (notMem_erase i s),
      mul_zero, add_zero]
  simp_rw [herase]
  split_ifs with hle
  · rw [PowerSeries.coeff_mul, Finset.mul_sum]
    have hsplit : ∑ pq ∈ antidiagonal n,
        MvPolynomial.pderiv i (PowerSeries.coeff pq.1 (degHermiteFactor r lam i)) *
          PowerSeries.coeff pq.2 (∏ j ∈ s.erase i, degHermiteFactor r lam j) =
        ∑ pq ∈ (antidiagonal n).filter (fun pq ↦ d ≤ pq.1),
          MvPolynomial.pderiv i (PowerSeries.coeff pq.1 (degHermiteFactor r lam i)) *
            PowerSeries.coeff pq.2 (∏ j ∈ s.erase i, degHermiteFactor r lam j) := by
      symm
      refine sum_subset (filter_subset _ _) fun pq hpq hnot ↦ ?_
      rw [mem_filter, not_and_or] at hnot
      have hlt : pq.1 < d := by
        rcases hnot with h1 | h2
        · exact absurd hpq h1
        · exact not_le.mp h2
      rw [pderiv_coeff_degHermiteFactor_self_of_lt lam i hlt, zero_mul]
    rw [hsplit]
    refine sum_bij (fun pq _ ↦ (pq.1 - d, pq.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      rw [mem_filter, mem_antidiagonal] at hpq
      rw [mem_antidiagonal]; omega
    · intro pq1 hpq1 pq2 hpq2 heq
      rw [mem_filter] at hpq1 hpq2
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      exact Prod.ext (by omega) h2
    · intro ab hab
      rw [mem_antidiagonal] at hab
      refine ⟨(ab.1 + d, ab.2), ?_, by simp⟩
      rw [mem_filter, mem_antidiagonal]; exact ⟨by omega, by omega⟩
    · intro pq hpq
      rw [mem_filter] at hpq
      rw [pderiv_coeff_degHermiteFactor_self_of_le lam i hpq.2]
      dsimp only [d]; ring
  · refine sum_eq_zero fun pq hpq ↦ ?_
    rw [mem_antidiagonal] at hpq
    rw [pderiv_coeff_degHermiteFactor_self_of_lt lam i (by omega), zero_mul]

private theorem pderiv_coeff_dmhapGenSeries (A : R⟦X⟧) (r : ℕ) (lam : R) (j : Fin r) (n : ℕ) :
    MvPolynomial.pderiv j (PowerSeries.coeff n (dmhapGenSeries A r lam)) =
      if ((j : ℕ) + 1) ≤ n then
        MvPolynomial.C lam *
          PowerSeries.coeff (n - ((j : ℕ) + 1)) (dmhapGenSeries A r lam)
      else 0 := by
  let d : ℕ := (j : ℕ) + 1
  rw [dmhapGenSeries_def, degHermiteGenSeries_def, PowerSeries.coeff_mul, map_sum]
  have hterm : ∀ pq : ℕ × ℕ,
      MvPolynomial.pderiv j
        (PowerSeries.coeff pq.1 (PowerSeries.map MvPolynomial.C A) *
          PowerSeries.coeff pq.2 (∏ i : Fin r, degHermiteFactor r lam i)) =
      if d ≤ pq.2 then
        MvPolynomial.C lam *
          (PowerSeries.coeff pq.1 (PowerSeries.map MvPolynomial.C A) *
            PowerSeries.coeff (pq.2 - d) (∏ i : Fin r, degHermiteFactor r lam i))
      else 0 := by
    intro pq
    rw [PowerSeries.coeff_map, MvPolynomial.pderiv_C_mul,
      pderiv_coeff_prod_degHermiteFactor_of_mem lam univ (mem_univ j)]
    split_ifs <;> ring
  simp_rw [hterm]
  split_ifs with hle
  · rw [PowerSeries.coeff_mul, Finset.mul_sum, ← sum_filter, ← Finset.mul_sum,
      sum_antidiagonal_shift_snd n d hle
        (fun a b ↦ PowerSeries.coeff a (PowerSeries.map MvPolynomial.C A) *
          PowerSeries.coeff b (∏ i : Fin r, degHermiteFactor r lam i)),
      Finset.mul_sum]
  · refine sum_eq_zero fun pq hpq ↦ ?_
    rw [mem_antidiagonal] at hpq
    split_ifs with hd
    · omega
    · rfl

/-- Partial derivative of `dmhapPoly A r lam n` with respect to `l_{j+1}` vanishes whenever
`n < j + 1`. -/
theorem pderiv_dmhapPoly_of_lt (A : R⟦X⟧) (r : ℕ) (lam : R) (j : Fin r) {n : ℕ}
    (hlt : n < (j : ℕ) + 1) :
    MvPolynomial.pderiv j (dmhapPoly A r lam n) = 0 := by
  rw [dmhapPoly_def, ← nsmul_eq_mul, map_nsmul, pderiv_coeff_dmhapGenSeries]
  split_ifs with hle
  · omega
  · exact smul_zero _

/-- Partial derivative of `dmhapPoly A r lam n` with respect to `l_{j+1}` for `j + 1 ≤ n`
(Section 4, eqs. `(4.5)`–`(4.7)`, with repaired subscript `n - (j + 1)`). -/
theorem pderiv_dmhapPoly (A : R⟦X⟧) (r : ℕ) (lam : R) (j : Fin r) {n : ℕ}
    (hle : (j : ℕ) + 1 ≤ n) :
    MvPolynomial.pderiv j (dmhapPoly A r lam n) =
      MvPolynomial.C (lam * (n.descFactorial ((j : ℕ) + 1) : R)) *
        dmhapPoly A r lam (n - ((j : ℕ) + 1)) := by
  rw [dmhapPoly_def, dmhapPoly_def, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
    pderiv_coeff_dmhapGenSeries]
  split_ifs
  rw [← descFactorial_cast_mul_factorial_cast hle, map_mul, map_natCast]; ring

/-- The first partial derivative with respect to `l_1` annihilates `dmhapPoly A r lam 0`. -/
theorem pderiv_zero_dmhapPoly_zero (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) :
    MvPolynomial.pderiv ⟨0, hr⟩ (dmhapPoly A r lam 0) = 0 :=
  pderiv_dmhapPoly_of_lt A r lam ⟨0, hr⟩ (Nat.zero_lt_succ 0)

/-- First partial derivative of DMHAP with respect to `l_1` (Section 4, eq. `(4.1)`). -/
theorem pderiv_zero_dmhapPoly_succ (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) (n : ℕ) :
    MvPolynomial.pderiv ⟨0, hr⟩ (dmhapPoly A r lam (n + 1)) =
      MvPolynomial.C (lam * ((n + 1 : ℕ) : R)) * dmhapPoly A r lam n := by
  simpa using pderiv_dmhapPoly A r lam ⟨0, hr⟩ (Nat.le_add_left 1 n)

/-- Higher-order partial derivatives with respect to `l_1` for `m ≤ n` (Section 4,
eqs. `(4.2)`–`(4.4)`, with repaired subscript `n - m`). -/
theorem iterate_pderiv_zero_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) {m n : ℕ}
    (hle : m ≤ n) :
    (MvPolynomial.pderiv ⟨0, hr⟩)^[m] (dmhapPoly A r lam n) =
      MvPolynomial.C (lam ^ m * (n.descFactorial m : R)) * dmhapPoly A r lam (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle' : m ≤ n := Nat.le_of_succ_le hle
    rw [Function.iterate_succ_apply', ih hle', MvPolynomial.pderiv_C_mul]
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, pderiv_zero_dmhapPoly_succ, ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    rw [pow_succ, ← hsub, Nat.descFactorial_succ, Nat.cast_mul]; ring

/-- Higher-order partial derivatives with respect to `l_1` vanish whenever `n < m`. -/
theorem iterate_pderiv_zero_dmhapPoly_of_lt (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) {m n : ℕ}
    (hlt : n < m) :
    (MvPolynomial.pderiv ⟨0, hr⟩)^[m] (dmhapPoly A r lam n) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · rw [ih hlt', map_zero]
    · rw [iterate_pderiv_zero_dmhapPoly A r hr lam le_rfl, Nat.sub_self,
        MvPolynomial.pderiv_C_mul, pderiv_zero_dmhapPoly_zero, mul_zero]

/-- Cleared-denominator higher-order PDEs relating `\partial / \partial l_{j+1}` and
`\partial^{j+1} / \partial l_1^{j+1}` unconditionally over any `\mathbb{Q}`-algebra
(Section 4, eqs. `(4.8)`–`(4.10)`). -/
theorem lam_pow_mul_pderiv_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) (j : Fin r)
    (m : ℕ) :
    MvPolynomial.C (lam ^ (j : ℕ)) * MvPolynomial.pderiv j (dmhapPoly A r lam m) =
      (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (dmhapPoly A r lam m) := by
  by_cases hle : (j : ℕ) + 1 ≤ m
  · rw [pderiv_dmhapPoly A r lam j hle, iterate_pderiv_zero_dmhapPoly A r hr lam hle,
      ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2
    rw [pow_succ']; ring
  · have hlt : m < (j : ℕ) + 1 := by omega
    rw [pderiv_dmhapPoly_of_lt A r lam j hlt, iterate_pderiv_zero_dmhapPoly_of_lt A r hr lam hlt,
      mul_zero]

/-- Higher-order PDEs for DMHAP when `lamInv * lam = 1` (Section 4, eqs. `(4.8)`–`(4.10)`). -/
theorem pderiv_dmhapPoly_eq_lamInv_mul_iterate (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hlam : lamInv * lam = 1) (j : Fin r) (m : ℕ) :
    MvPolynomial.pderiv j (dmhapPoly A r lam m) =
      MvPolynomial.C (lamInv ^ (j : ℕ)) *
        (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (dmhapPoly A r lam m) := by
  rw [← lam_pow_mul_pderiv_dmhapPoly A r hr lam j m, ← mul_assoc, ← MvPolynomial.C_mul,
    ← mul_pow, hlam, one_pow, map_one, one_mul]

/-- Higher-order PDEs for the real DMHAP `{}_{\mathbb{H}}\mathbb{A}^{[r]}_m(l;\kappa)` when
`-1 < \kappa` (Section 4, eqs. `(4.8)`–`(4.10)`). -/
theorem pderiv_realDmhapPoly_eq_iterate (A : ℝ⟦X⟧) (r : ℕ) (hr : 0 < r) {κ : ℝ} (hκ : -1 < κ)
    (j : Fin r) (m : ℕ) :
    MvPolynomial.pderiv j (realDmhapPoly A r κ m) =
      MvPolynomial.C ((degLogScale κ)⁻¹ ^ (j : ℕ)) *
        (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (realDmhapPoly A r κ m) := by
  rw [realDmhapPoly_def]
  exact pderiv_dmhapPoly_eq_lamInv_mul_iterate A r hr
    (inv_mul_cancel₀ (degLogScale_ne_zero hκ)) j m

end PDeriv

/-! ### Multiplicative and Derivative Operators and Differential Equation -/

section Operators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The derivative operator `\hat{\mathbb{D}} = \lambda^{-1} D_{l_1}` on `MvPolynomial (Fin r) R`
(Theorem 2.2, eq. `(2.8)`). -/
noncomputable def dmhapDerivOp (r : ℕ) (hr : 0 < r) (lamInv : R) :
    MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R :=
  lamInv • (MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap

omit [Algebra ℚ R] in
theorem dmhapDerivOp_def (r : ℕ) (hr : 0 < r) (lamInv : R) :
    dmhapDerivOp r hr lamInv = lamInv • (MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap := by
  rfl

omit [Algebra ℚ R] in
@[simp]
theorem dmhapDerivOp_apply (r : ℕ) (hr : 0 < r) (lamInv : R) (p : MvPolynomial (Fin r) R) :
    dmhapDerivOp r hr lamInv p = lamInv • MvPolynomial.pderiv ⟨0, hr⟩ p := by
  rfl

theorem dmhapDerivOp_dmhapPoly_zero (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam lamInv : R) :
    dmhapDerivOp r hr lamInv (dmhapPoly A r lam 0) = 0 := by
  rw [dmhapDerivOp_apply, pderiv_zero_dmhapPoly_zero, smul_zero]

/-- Action of `\hat{\mathbb{D}}` on `{}_{\mathbb{H}}\mathbb{A}^{[r]}_{n+1}` (Theorem 2.2,
eq. `(2.8)`). -/
theorem dmhapDerivOp_dmhapPoly_succ (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hlam : lamInv * lam = 1) (n : ℕ) :
    dmhapDerivOp r hr lamInv (dmhapPoly A r lam (n + 1)) =
      ((n + 1 : ℕ) : R) • dmhapPoly A r lam n := by
  rw [dmhapDerivOp_apply, pderiv_zero_dmhapPoly_succ, Algebra.smul_def,
    ← MvPolynomial.C_eq_algebraMap, ← mul_assoc, ← MvPolynomial.C_mul, ← mul_assoc, hlam,
    one_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

omit [Algebra ℚ R] in
private theorem pow_dmhapDerivOp_apply (r : ℕ) (hr : 0 < r) (lamInv : R) (k : ℕ)
    (p : MvPolynomial (Fin r) R) :
    (dmhapDerivOp r hr lamInv ^ k) p =
      lamInv ^ k • (MvPolynomial.pderiv ⟨0, hr⟩)^[k] p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, dmhapDerivOp_apply, Function.iterate_succ_apply',
      Derivation.map_smul, smul_smul, pow_succ']

theorem pow_dmhapDerivOp_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hlam : lamInv * lam = 1) {k n : ℕ} (hle : k ≤ n) :
    (dmhapDerivOp r hr lamInv ^ k) (dmhapPoly A r lam n) =
      (n.descFactorial k : R) • dmhapPoly A r lam (n - k) := by
  rw [pow_dmhapDerivOp_apply, iterate_pderiv_zero_dmhapPoly A r hr lam hle, Algebra.smul_def,
    ← MvPolynomial.C_eq_algebraMap, ← mul_assoc, ← MvPolynomial.C_mul, ← mul_assoc, ← mul_pow,
    hlam, one_pow, one_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

theorem pow_dmhapDerivOp_dmhapPoly_of_lt (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam lamInv : R)
    {k n : ℕ} (hlt : n < k) :
    (dmhapDerivOp r hr lamInv ^ k) (dmhapPoly A r lam n) = 0 := by
  rw [pow_dmhapDerivOp_apply, iterate_pderiv_zero_dmhapPoly_of_lt A r hr lam hlt, smul_zero]

/-- Degree of a multivariate polynomial in the first variable `X_0`. -/
noncomputable def varZeroDegree {r : ℕ} (hr : 0 < r) (p : MvPolynomial (Fin r) R) : ℕ :=
  p.support.sup (fun m ↦ m ⟨0, hr⟩)

omit [Algebra ℚ R] in
private theorem iterate_pderiv_monomial_of_lt {r : ℕ} (i : Fin r) (m : Fin r →₀ ℕ) (a : R)
    {k : ℕ} (hk : m i < k) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial m a) = 0 := by
  have hiter : ∀ t : ℕ,
      (MvPolynomial.pderiv i)^[t] (MvPolynomial.monomial m a) =
        MvPolynomial.monomial (m - Finsupp.single i t) (a * ((m i).descFactorial t : R)) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hsub : m - Finsupp.single i t - Finsupp.single i 1 = m - Finsupp.single i (t + 1) := by
        ext x
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [Function.iterate_succ_apply', iht, MvPolynomial.pderiv_monomial, Finsupp.tsub_apply,
        Finsupp.single_eq_same, hsub, mul_assoc, ← Nat.cast_mul, mul_comm ((m i).descFactorial t),
        ← Nat.descFactorial_succ]
  rw [hiter, Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, mul_zero,
    MvPolynomial.monomial_zero]

omit [Algebra ℚ R] in
private theorem iterate_pderiv_zero_zero {r : ℕ} (hr : 0 < r) (t : ℕ) :
    (MvPolynomial.pderiv ⟨0, hr⟩)^[t] (0 : MvPolynomial (Fin r) R) = 0 := by
  induction t with
  | zero => rfl
  | succ t iht => rw [Function.iterate_succ_apply', iht, map_zero]

omit [Algebra ℚ R] in
private theorem iterate_pderiv_eq_zero_of_varZeroDegree_lt {r : ℕ} (hr : 0 < r)
    (p : MvPolynomial (Fin r) R) {k : ℕ} (hk : varZeroDegree hr p < k) :
    (MvPolynomial.pderiv ⟨0, hr⟩)^[k] p = 0 := by
  have hadd : ∀ (t : ℕ) (u v : MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[t] (u + v) =
        (MvPolynomial.pderiv ⟨0, hr⟩)^[t] u + (MvPolynomial.pderiv ⟨0, hr⟩)^[t] v := by
    intro t; induction t with
    | zero => intro u v; rfl
    | succ t iht => intro u v; simp only [Function.iterate_succ_apply', iht, map_add]
  have hsum : ∀ (s : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[k] (∑ m ∈ s, f m) =
        ∑ m ∈ s, (MvPolynomial.pderiv ⟨0, hr⟩)^[k] (f m) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty, iterate_pderiv_zero_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, hadd, ih]
  rw [p.as_sum, hsum]; refine sum_eq_zero fun m hm ↦ ?_
  exact iterate_pderiv_monomial_of_lt ⟨0, hr⟩ m (p.coeff m)
    (lt_of_le_of_lt (Finset.le_sup (f := fun s : Fin r →₀ ℕ ↦ s ⟨0, hr⟩) hm) hk)

omit [Algebra ℚ R] in
private theorem pow_dmhapDerivOp_eq_zero_of_varZeroDegree_lt (r : ℕ) (hr : 0 < r) (lamInv : R)
    (p : MvPolynomial (Fin r) R) {k : ℕ} (hk : varZeroDegree hr p < k) :
    (dmhapDerivOp r hr lamInv ^ k) p = 0 := by
  rw [pow_dmhapDerivOp_apply, iterate_pderiv_eq_zero_of_varZeroDegree_lt hr p hk, smul_zero]

omit [Algebra ℚ R] in
private theorem sum_pow_dmhapDerivOp_eq_of_le (F : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lamInv : R)
    (p : MvPolynomial (Fin r) R) {N : ℕ} (hN : varZeroDegree hr p ≤ N) :
    (∑ k ∈ range (N + 1), (PowerSeries.coeff k F) • (dmhapDerivOp r hr lamInv ^ k) p) =
      ∑ k ∈ range (varZeroDegree hr p + 1),
        (PowerSeries.coeff k F) • (dmhapDerivOp r hr lamInv ^ k) p := by
  symm; refine sum_subset (range_mono (Nat.succ_le_succ hN)) fun k _ hnot ↦ ?_
  rw [mem_range, Nat.lt_succ_iff, not_le] at hnot
  rw [pow_dmhapDerivOp_eq_zero_of_varZeroDegree_lt r hr lamInv p hnot, smul_zero]

/-- Action of a formal power series `F(\hat{\mathbb{D}})` as an `R`-linear endomorphism of
`MvPolynomial (Fin r) R`, evaluated via local nilpotency of `\hat{\mathbb{D}}`. -/
noncomputable def dmhapSeriesOp (F : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lamInv : R) :
    MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R where
  toFun p := ∑ k ∈ range (varZeroDegree hr p + 1),
    (PowerSeries.coeff k F) • (dmhapDerivOp r hr lamInv ^ k) p
  map_add' p q := by
    rw [← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv (p + q) (le_max_left _ _),
      ← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv p
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      ← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv q
        (le_trans (le_max_right _ _) (le_max_right _ _)), ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [map_add, smul_add]
  map_smul' c p := by
    rw [← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv (c • p) (le_max_left _ _),
      ← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv p (le_max_right _ _),
      RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [map_smul, smul_comm]

omit [Algebra ℚ R] in
theorem dmhapSeriesOp_def (F : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lamInv : R) :
    ⇑(dmhapSeriesOp F r hr lamInv) = fun p ↦
      ∑ k ∈ range (varZeroDegree hr p + 1),
        (PowerSeries.coeff k F) • (dmhapDerivOp r hr lamInv ^ k) p := by
  rfl

omit [Algebra ℚ R] in
theorem dmhapSeriesOp_apply_of_le (F : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lamInv : R)
    (p : MvPolynomial (Fin r) R) {N : ℕ}
    (hvanish : ∀ k : ℕ, N < k → (dmhapDerivOp r hr lamInv ^ k) p = 0) :
    dmhapSeriesOp F r hr lamInv p =
      ∑ k ∈ range (N + 1), (PowerSeries.coeff k F) • (dmhapDerivOp r hr lamInv ^ k) p := by
  rw [dmhapSeriesOp_def]; dsimp only
  rw [← sum_pow_dmhapDerivOp_eq_of_le F r hr lamInv p (le_max_left (varZeroDegree hr p) N)]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (le_max_right (varZeroDegree hr p) N)))
    fun k _ hnot ↦ ?_
  rw [mem_range, Nat.lt_succ_iff, not_le] at hnot; rw [hvanish k hnot, smul_zero]

/-- The multiplicative operator `\hat{\mathbb{M}}` for DMHAP associated with `A \in R⟦X⟧`
(Theorem 2.2, eq. `(2.7)`). -/
noncomputable def dmhapMulOp (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam lamInv : R) :
    MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R :=
  dmhapSeriesOp (PowerSeries.derivative A * Ring.inverse A) r hr lamInv +
    ∑ j : Fin r,
      (LinearMap.mulLeft R (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j)).comp
        (dmhapDerivOp r hr lamInv ^ (j : ℕ))

omit [Algebra ℚ R] in
theorem dmhapMulOp_def (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam lamInv : R) :
    dmhapMulOp A r hr lam lamInv =
      dmhapSeriesOp (PowerSeries.derivative A * Ring.inverse A) r hr lamInv +
        ∑ j : Fin r,
          (LinearMap.mulLeft R
              (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j)).comp
            (dmhapDerivOp r hr lamInv ^ (j : ℕ)) := by
  rfl

omit [Algebra ℚ R] in
theorem dmhapMulOp_apply (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam lamInv : R)
    (p : MvPolynomial (Fin r) R) :
    dmhapMulOp A r hr lam lamInv p =
      dmhapSeriesOp (PowerSeries.derivative A * Ring.inverse A) r hr lamInv p +
        ∑ j : Fin r,
          (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j) *
            (dmhapDerivOp r hr lamInv ^ (j : ℕ)) p := by
  rw [dmhapMulOp_def, LinearMap.add_apply, LinearMap.sum_apply]; rfl

private theorem derivative_degHermiteFactor_eq (r : ℕ) (lam : R) (j : Fin r) :
    PowerSeries.derivative (degHermiteFactor r lam j) =
      PowerSeries.C
          (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j) *
        (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ (j : ℕ) *
        degHermiteFactor r lam j := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  ext m
  rw [PowerSeries.coeff_derivative, coeff_degHermiteFactor_eq, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hlt : m < (j : ℕ)
  · have hnotdvd : ¬ ((j : ℕ) + 1 ∣ (m + 1)) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) (by omega)
    have hnotle : ¬ ((j : ℕ) ≤ m) := not_le.mpr hlt
    simp only [hnotdvd, hnotle, ↓reduceIte, zero_mul, mul_zero]
  · have hle : (j : ℕ) ≤ m := not_lt.mp hlt
    have hd_eq : d = (j : ℕ) + 1 := rfl
    have hm1_eq : m + 1 = m - (j : ℕ) + d := by rw [hd_eq]; omega
    have hdvd_iff : d ∣ (m - (j : ℕ) + d) ↔ d ∣ (m - (j : ℕ)) := Nat.dvd_add_self_right
    by_cases hdvd : d ∣ (m - (j : ℕ))
    · have hdvd' : (j : ℕ) + 1 ∣ m - (j : ℕ) := hdvd
      have hdvd1' : (j : ℕ) + 1 ∣ m + 1 := hm1_eq ▸ hdvd_iff.mpr hdvd
      rw [coeff_degHermiteFactor_eq]; simp only [hdvd', hdvd1', hle, ↓reduceIte]
      rcases hdvd with ⟨q, hq⟩
      have hq' : m - (j : ℕ) = ((j : ℕ) + 1) * q := hq
      have hnat : m + 1 = ((j : ℕ) + 1) * (q + 1) := by rw [mul_add_one, ← hq']; omega
      have hdiv1 : (m + 1) / ((j : ℕ) + 1) = q + 1 := by
        rw [hnat, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      have hdiv2 : (m - (j : ℕ)) / ((j : ℕ) + 1) = q := by
        rw [hq', Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      have hm1 : ((m : MvPolynomial (Fin r) R) + 1) =
          MvPolynomial.C (((j : ℕ) + 1 : ℕ) : R) * MvPolynomial.C ((q + 1 : ℕ) : R) := by
        rw [← Nat.cast_add_one, hnat, Nat.cast_mul, map_natCast, map_natCast]
      have hfac : (MvPolynomial.C (σ := Fin r) (algebraMap ℚ R (((q + 1).factorial : ℚ)⁻¹))) *
          MvPolynomial.C ((q + 1 : ℕ) : R) =
          MvPolynomial.C (algebraMap ℚ R ((q.factorial : ℚ)⁻¹)) := by
        rw [← map_mul, inv_succ_factorial_mul_succ]
      rw [hdiv1, hdiv2, hm1]; congr 2
      calc
        MvPolynomial.C (algebraMap ℚ R (((q + 1).factorial : ℚ)⁻¹)) *
            (MvPolynomial.C lam * MvPolynomial.X j) ^ (q + 1) *
            (MvPolynomial.C (((j : ℕ) + 1 : ℕ) : R) * MvPolynomial.C ((q + 1 : ℕ) : R))
            = (MvPolynomial.C (algebraMap ℚ R (((q + 1).factorial : ℚ)⁻¹)) *
                MvPolynomial.C ((q + 1 : ℕ) : R)) *
              (MvPolynomial.C (((j : ℕ) + 1 : ℕ) : R) *
                (MvPolynomial.C lam * MvPolynomial.X j) ^ (q + 1)) := by ring
        _ = _ := by
              rw [hfac, pow_succ', map_mul MvPolynomial.C (((j : ℕ) + 1 : ℕ) : R) lam,
                map_natCast]; ring
    · have hdvd' : ¬ ((j : ℕ) + 1 ∣ m - (j : ℕ)) := hdvd
      have hdvd1' : ¬ ((j : ℕ) + 1 ∣ m + 1) := fun h ↦ hdvd (hdvd_iff.mp (hm1_eq ▸ h))
      rw [coeff_degHermiteFactor_eq]; simp only [hdvd', hdvd1', hle, ↓reduceIte, zero_mul, mul_zero]

private theorem derivative_prod_degHermiteFactor (r : ℕ) (lam : R) (s : Finset (Fin r)) :
    PowerSeries.derivative (∏ j ∈ s, degHermiteFactor r lam j) =
      (∑ j ∈ s,
        PowerSeries.C (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j) *
          (PowerSeries.X : (MvPolynomial (Fin r) R)⟦X⟧) ^ (j : ℕ)) *
        ∏ j ∈ s, degHermiteFactor r lam j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih,
      derivative_degHermiteFactor_eq, smul_eq_mul, smul_eq_mul]; ring

/-- Multiplicative raising property of `\hat{\mathbb{M}}` on DMHAP (Theorem 2.2,
eq. `(2.7)`): `\hat{\mathbb{M}}\{{}_{\mathbb{H}}\mathbb{A}^{[r]}_n\} =
{}_{\mathbb{H}}\mathbb{A}^{[r]}_{n+1}`. -/
theorem dmhapMulOp_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hA : IsUnit (PowerSeries.constantCoeff A)) (hlam : lamInv * lam = 1) (n : ℕ) :
    dmhapMulOp A r hr lam lamInv (dmhapPoly A r lam n) = dmhapPoly A r lam (n + 1) := by
  rw [dmhapMulOp_apply,
    dmhapSeriesOp_apply_of_le _ _ _ _ _
      (fun k hk ↦ pow_dmhapDerivOp_dmhapPoly_of_lt A r hr lam lamInv hk)]
  have h1 : (∑ k ∈ range (n + 1),
      (PowerSeries.coeff k (PowerSeries.derivative A * Ring.inverse A)) •
        (dmhapDerivOp r hr lamInv ^ k) (dmhapPoly A r lam n)) =
      (n.factorial : MvPolynomial (Fin r) R) *
        PowerSeries.coeff n
          (PowerSeries.map MvPolynomial.C (PowerSeries.derivative A) *
            degHermiteGenSeries r lam) := by
    have hunit : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr hA
    have hinv : PowerSeries.derivative A * Ring.inverse A * A = PowerSeries.derivative A := by
      rw [mul_assoc, Ring.inverse_mul_cancel A hunit, mul_one]
    have h1_rhs : PowerSeries.map MvPolynomial.C (PowerSeries.derivative A) *
        degHermiteGenSeries r lam =
        PowerSeries.map MvPolynomial.C (PowerSeries.derivative A * Ring.inverse A * A) *
          degHermiteGenSeries r lam := by rw [hinv]
    rw [h1_rhs, RingHom.map_mul, mul_assoc, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [pow_dmhapDerivOp_dmhapPoly A r hr hlam hle, dmhapPoly_def, dmhapGenSeries_def,
      PowerSeries.coeff_map, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ← descFactorial_cast_mul_factorial_cast hle]; ring
  have h2 : (∑ j : Fin r,
      (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j) *
        (dmhapDerivOp r hr lamInv ^ (j : ℕ)) (dmhapPoly A r lam n)) =
      (n.factorial : MvPolynomial (Fin r) R) *
        PowerSeries.coeff n
          (PowerSeries.map MvPolynomial.C A *
            PowerSeries.derivative (degHermiteGenSeries r lam)) := by
    rw [degHermiteGenSeries_def, derivative_prod_degHermiteFactor, ← mul_assoc,
      mul_comm (PowerSeries.map MvPolynomial.C A), mul_assoc, sum_mul, map_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [pow_dmhapDerivOp_dmhapPoly A r hr hlam hle, dmhapPoly_def, dmhapGenSeries_def,
        degHermiteGenSeries_def, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
        ← descFactorial_cast_mul_factorial_cast hle]; ring
    · have hlt : n < (j : ℕ) := not_le.mp hle
      rw [pow_dmhapDerivOp_dmhapPoly_of_lt A r hr lam lamInv hlt, mul_zero, mul_zero]
  have hderiv_map : PowerSeries.map (MvPolynomial.C (σ := Fin r)) (PowerSeries.derivative A) =
      PowerSeries.derivative (PowerSeries.map (MvPolynomial.C (σ := Fin r)) A) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_map, map_mul, map_add, map_natCast, map_one]
  rw [h1, h2, hderiv_map, ← mul_add, ← map_add, add_comm,
    mul_comm (PowerSeries.derivative (PowerSeries.map MvPolynomial.C A)),
    ← smul_eq_mul (PowerSeries.map MvPolynomial.C A),
    ← smul_eq_mul (degHermiteGenSeries r lam),
    ← Derivation.leibniz, ← dmhapGenSeries_def, PowerSeries.coeff_derivative, dmhapPoly_def,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

omit [Algebra ℚ R] in
private theorem commute_dmhapDerivOp_pow (r : ℕ) (hr : 0 < r) (lamInv : R) (k : ℕ) :
    Commute (dmhapDerivOp r hr lamInv) (dmhapDerivOp r hr lamInv ^ k) :=
  Commute.self_pow (dmhapDerivOp r hr lamInv) k

omit [Algebra ℚ R] in
private theorem dmhapSeriesOp_commute_dmhapDerivOp (F : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lamInv : R)
    (p : MvPolynomial (Fin r) R) :
    dmhapDerivOp r hr lamInv (dmhapSeriesOp F r hr lamInv p) =
      dmhapSeriesOp F r hr lamInv (dmhapDerivOp r hr lamInv p) := by
  rw [dmhapSeriesOp_apply_of_le F r hr lamInv p
        (fun k hk ↦ pow_dmhapDerivOp_eq_zero_of_varZeroDegree_lt r hr lamInv p
          (lt_of_le_of_lt (le_max_left _ _) hk)),
    dmhapSeriesOp_apply_of_le F r hr lamInv (dmhapDerivOp r hr lamInv p)
        (fun k hk ↦ pow_dmhapDerivOp_eq_zero_of_varZeroDegree_lt r hr lamInv _
          (lt_of_le_of_lt (le_max_right _ _) hk)),
    map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← mul_apply_eq_comp, (commute_dmhapDerivOp_pow r hr lamInv k).eq,
    mul_apply_eq_comp]

omit [Algebra ℚ R] in
/-- Operator Weyl commutator `[\hat{\mathbb{D}}, \hat{\mathbb{M}}] = \mathrm{id}` on
`MvPolynomial (Fin r) R` (Section 1, eq. `(1.18)`). -/
theorem dmhapDerivOp_comp_dmhapMulOp_sub (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hlam : lamInv * lam = 1) :
    (dmhapDerivOp r hr lamInv).comp (dmhapMulOp A r hr lam lamInv) -
      (dmhapMulOp A r hr lam lamInv).comp (dmhapDerivOp r hr lamInv) = LinearMap.id := by
  refine LinearMap.ext_iff.mpr fun p ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    dmhapMulOp_apply, dmhapMulOp_apply, map_add, dmhapSeriesOp_commute_dmhapDerivOp,
    add_sub_add_left_eq_sub, map_sum, ← sum_sub_distrib, Finset.sum_eq_single ⟨0, hr⟩]
  · rw [pow_zero, one_apply_eq_self ((dmhapDerivOp r hr lamInv) p)]
    simp only [dmhapDerivOp_apply, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    rw [mul_assoc (MvPolynomial.C _), MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, one_mul]
    have h1 : ((0 + 1 : ℕ) : R) = 1 := by simp
    rw [h1, one_mul]
    calc
      MvPolynomial.C lamInv *
            (MvPolynomial.C lam * (p + MvPolynomial.X ⟨0, hr⟩ * MvPolynomial.pderiv ⟨0, hr⟩ p)) -
          MvPolynomial.C lam * MvPolynomial.X ⟨0, hr⟩ *
            (MvPolynomial.C lamInv * MvPolynomial.pderiv ⟨0, hr⟩ p)
        = MvPolynomial.C (lamInv * lam) *
              (p + MvPolynomial.X ⟨0, hr⟩ * MvPolynomial.pderiv ⟨0, hr⟩ p) -
            MvPolynomial.C (lamInv * lam) *
              (MvPolynomial.X ⟨0, hr⟩ * MvPolynomial.pderiv ⟨0, hr⟩ p) := by
          rw [MvPolynomial.C_mul]; ring
      _ = p := by rw [hlam, map_one]; ring
  · intro j _ hj0
    have hcomm : (dmhapDerivOp r hr lamInv ^ (j : ℕ)) (dmhapDerivOp r hr lamInv p) =
        dmhapDerivOp r hr lamInv ((dmhapDerivOp r hr lamInv ^ (j : ℕ)) p) := by
      rw [← mul_apply_eq_comp, ← (commute_dmhapDerivOp_pow r hr lamInv (j : ℕ)).eq,
        mul_apply_eq_comp]
    rw [hcomm]
    simp only [dmhapDerivOp_apply, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    rw [mul_assoc (MvPolynomial.C _), MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne hj0, zero_mul, zero_add]
    ring
  · intro hmem
    exact absurd (mem_univ (⟨0, hr⟩ : Fin r)) hmem

/-- Weyl commutator identity `[\hat{\mathbb{D}}, \hat{\mathbb{M}}]
\{{}_{\mathbb{H}}\mathbb{A}^{[r]}_n\} = {}_{\mathbb{H}}\mathbb{A}^{[r]}_n` (Section 1,
eq. `(1.18)`). -/
theorem weyl_commutator_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hlam : lamInv * lam = 1) (n : ℕ) :
    dmhapDerivOp r hr lamInv (dmhapMulOp A r hr lam lamInv (dmhapPoly A r lam n)) -
      dmhapMulOp A r hr lam lamInv (dmhapDerivOp r hr lamInv (dmhapPoly A r lam n)) =
      dmhapPoly A r lam n := by
  have h := LinearMap.congr_fun (dmhapDerivOp_comp_dmhapMulOp_sub A r hr hlam)
    (dmhapPoly A r lam n)
  simpa using h

/-- Monomiality eigenfunction equation `\hat{\mathbb{M}}\hat{\mathbb{D}}
\{{}_{\mathbb{H}}\mathbb{A}^{[r]}_n\} = n {}_{\mathbb{H}}\mathbb{A}^{[r]}_n`
(Section 1 eq. `(1.19)` and Theorem 2.3 eq. `(2.17)`). -/
theorem dmhapMulOp_dmhapDerivOp_dmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hA : IsUnit (PowerSeries.constantCoeff A)) (hlam : lamInv * lam = 1) (n : ℕ) :
    dmhapMulOp A r hr lam lamInv (dmhapDerivOp r hr lamInv (dmhapPoly A r lam n)) =
      (n : R) • dmhapPoly A r lam n := by
  rcases n with _ | m
  · rw [dmhapDerivOp_dmhapPoly_zero, map_zero, Nat.cast_zero, zero_smul]
  · rw [dmhapDerivOp_dmhapPoly_succ A r hr hlam m, map_smul,
      dmhapMulOp_dmhapPoly A r hr hA hlam m]

/-- Expanded partial differential equation satisfied by DMHAP (Theorem 2.3, eq. `(2.17)`, with
repaired `A'/A` prefactor and exponent `(j : ℕ)` on `\lambda^{-1}`). -/
theorem dmhapPoly_differential_eq (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) {lam lamInv : R}
    (hA : IsUnit (PowerSeries.constantCoeff A)) (hlam : lamInv * lam = 1) (n : ℕ) :
    dmhapSeriesOp (PowerSeries.derivative A * Ring.inverse A) r hr lamInv
        (lamInv • MvPolynomial.pderiv ⟨0, hr⟩ (dmhapPoly A r lam n)) +
      (∑ j : Fin r,
        (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam * lamInv ^ ((j : ℕ) + 1)) * MvPolynomial.X j) *
          (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (dmhapPoly A r lam n)) -
      (n : R) • dmhapPoly A r lam n = 0 := by
  have heig := dmhapMulOp_dmhapDerivOp_dmhapPoly A r hr hA hlam n
  rw [dmhapMulOp_apply] at heig
  have hsum : (∑ j : Fin r,
      (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam) * MvPolynomial.X j) *
        (dmhapDerivOp r hr lamInv ^ (j : ℕ)) (dmhapDerivOp r hr lamInv
          (dmhapPoly A r lam n))) =
      ∑ j : Fin r,
        (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam * lamInv ^ ((j : ℕ) + 1)) * MvPolynomial.X j) *
          (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (dmhapPoly A r lam n) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_apply_eq_comp, ← pow_succ, pow_dmhapDerivOp_apply, Algebra.smul_def,
      ← MvPolynomial.C_eq_algebraMap, ← mul_assoc,
      mul_right_comm (MvPolynomial.C (((j : ℕ) + 1 : ℕ) * lam)) (MvPolynomial.X j)
        (MvPolynomial.C (lamInv ^ ((j : ℕ) + 1))), ← MvPolynomial.C_mul]
  rw [hsum, dmhapDerivOp_apply] at heig
  exact sub_eq_zero.mpr heig

end Operators

/-! ### Operational Formalism and Single-Variable Specialization -/

section Operational

section SingleVar

variable {R : Type*} [CommRing R]

/-- The point `(x, 0, \dots, 0) \in R^r` setting `l_1 = x` and `l_2 = \dots = l_r = 0`. -/
def dmhapSingleVarPoint (r : ℕ) (x : R) : Fin r → R :=
  fun j : Fin r ↦ if (j : ℕ) = 0 then x else 0

theorem dmhapSingleVarPoint_def (r : ℕ) (x : R) :
    dmhapSingleVarPoint r x = fun j : Fin r ↦ if (j : ℕ) = 0 then x else 0 := by
  rfl

@[simp]
theorem dmhapSingleVarPoint_apply (r : ℕ) (x : R) (j : Fin r) :
    dmhapSingleVarPoint r x j = if (j : ℕ) = 0 then x else 0 := by
  rfl

end SingleVar

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem eval_singleVarPoint_degHermiteGenSeries (r : ℕ) (hr : 0 < r) (lam x : R) :
    PowerSeries.map (MvPolynomial.eval (dmhapSingleVarPoint r x))
        (degHermiteGenSeries r lam) =
      PowerSeries.rescale (lam * x) (PowerSeries.exp R) := by
  have hzero_factors : ∀ j ∈ univ.erase (⟨0, hr⟩ : Fin r),
      PowerSeries.map (MvPolynomial.eval (dmhapSingleVarPoint r x))
        (degHermiteFactor r lam j) = 1 := by
    intro j hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
    ext k
    rw [PowerSeries.coeff_map, coeff_degHermiteFactor_eq, PowerSeries.coeff_one]
    split_ifs with hdvd hk hk
    · subst hk
      simp only [Nat.zero_div, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero,
        mul_one]
    · rw [map_mul, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
        MvPolynomial.eval_X, dmhapSingleVarPoint_apply]
      split_ifs with hj0'
      · exact absurd hj0' hj0
      · rw [mul_zero, zero_pow, mul_zero]
        intro hdiv0
        rcases hdvd with ⟨q, rfl⟩
        rcases q with _ | q
        · exact hk rfl
        · have : 0 < (((j : ℕ) + 1) * (q + 1)) / ((j : ℕ) + 1) := by
            rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]; exact Nat.succ_pos q
          omega
    · rw [hk] at hdvd; exact absurd (dvd_zero _) hdvd
    · simp only [map_zero]
  have hfactor0 : PowerSeries.map (MvPolynomial.eval (dmhapSingleVarPoint r x))
      (degHermiteFactor r lam ⟨0, hr⟩) =
      PowerSeries.rescale (lam * x) (PowerSeries.exp R) := by
    ext k
    rw [PowerSeries.coeff_map, coeff_degHermiteFactor_eq, PowerSeries.coeff_rescale, coeff_exp,
      one_div]
    split_ifs with hdvd
    · simp only [Nat.zero_add, Nat.div_one, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, dmhapSingleVarPoint_apply, ↓reduceIte]; ring
    · exact absurd (one_dvd k) hdvd
  rw [degHermiteGenSeries_def, ← Finset.mul_prod_erase univ _ (mem_univ (⟨0, hr⟩ : Fin r)),
    map_mul, map_prod, prod_eq_one hzero_factors, mul_one, hfactor0]

/-- Initial condition at `l_2 = \dots = l_r = 0` and `\lambda = 1`:
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1, 0, \dots, 0; 1) = \mathbb{A}_n(l_1)` (Section 4,
eq. `(4.11)`). -/
theorem dmhapEval_one_singleVarPoint (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (n : ℕ) (x : R) :
    dmhapEval A r 1 n (dmhapSingleVarPoint r x) = (appellPoly A n).eval x := by
  rw [dmhapEval_def, dmhapPoly_def, dmhapGenSeries_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_mul]
  have hmapA : PowerSeries.map (MvPolynomial.eval (dmhapSingleVarPoint r x))
      (PowerSeries.map MvPolynomial.C A) = A := by ext k; simp
  rw [hmapA, eval_singleVarPoint_degHermiteGenSeries r hr 1 x, one_mul,
    ← mk_appellPoly_eq_mul_exp A x, PowerSeries.coeff_mk, ← mul_assoc]
  have hfact : (n.factorial : R) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹) = 1 := by
    have hq : (n.factorial : ℚ) * ((n.factorial : ℚ)⁻¹) = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_one]
  rw [hfact, one_mul]

/-- Real initial condition at `l_2 = \dots = l_r = 0` and `\kappa = 0`:
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1, 0, \dots, 0; 0) = \mathbb{A}_n(l_1)` (Section 4,
eq. `(4.11)`). -/
theorem realDmhapEval_zero_singleVarPoint (A : ℝ⟦X⟧) (r : ℕ) (hr : 0 < r) (n : ℕ) (x : ℝ) :
    realDmhapEval A r 0 n (dmhapSingleVarPoint r x) = (appellPoly A n).eval x := by
  rw [realDmhapEval_def, degLogScale_zero]; exact dmhapEval_one_singleVarPoint A r hr n x

/-- The `1`-variable degenerate Hermite-Appell polynomial
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1, 0, \dots, 0; \lambda)` obtained by setting
`l_2 = \dots = l_r = 0`. -/
noncomputable def dmhap1VarPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) (n : ℕ) :
    MvPolynomial (Fin r) R :=
  (n.factorial : MvPolynomial (Fin r) R) *
    PowerSeries.coeff n (PowerSeries.map MvPolynomial.C A * degHermiteFactor r lam ⟨0, hr⟩)

theorem dmhap1VarPoly_def (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R) (n : ℕ) :
    dmhap1VarPoly A r hr lam n = (n.factorial : MvPolynomial (Fin r) R) *
      PowerSeries.coeff n
        (PowerSeries.map MvPolynomial.C A * degHermiteFactor r lam ⟨0, hr⟩) := by
  rfl

/-- Truncated exponential `\sum_{k=0}^N \frac{T^k}{k!}` of a locally nilpotent `R`-linear
endomorphism `T`. -/
noncomputable def expNilpotentOp {M : Type*} [AddCommMonoid M] [Module R M]
    (T : M →ₗ[R] M) (N : ℕ) : M →ₗ[R] M :=
  ∑ k ∈ range (N + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (T ^ k)

theorem expNilpotentOp_def {M : Type*} [AddCommMonoid M] [Module R M]
    (T : M →ₗ[R] M) (N : ℕ) : expNilpotentOp T N =
      ∑ k ∈ range (N + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (T ^ k) := by
  rfl

@[simp]
theorem expNilpotentOp_apply {M : Type*} [AddCommMonoid M] [Module R M]
    (T : M →ₗ[R] M) (N : ℕ) (x : M) : expNilpotentOp T N x =
      ∑ k ∈ range (N + 1), algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • ((T ^ k) x) := by
  rw [expNilpotentOp_def, LinearMap.sum_apply]; rfl

omit [Algebra ℚ R] in
private theorem pderiv_toLinearMap_pow_apply {r : ℕ} (i : Fin r) (k : ℕ)
    (p : MvPolynomial (Fin r) R) :
    ((MvPolynomial.pderiv i).toLinearMap ^ k) p = (MvPolynomial.pderiv i)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl

/-- The higher-order operational shift-differential operator
`\sum_{j=2}^r \lambda^{-(j-1)} l_j D_{l_1}^j` on `MvPolynomial (Fin r) R` (Section 4,
eq. `(4.12)`). -/
noncomputable def dmhapShiftDiffOp (r : ℕ) (hr : 0 < r) (lamInv : R) :
    MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R :=
  ∑ j ∈ univ.erase (⟨0, hr⟩ : Fin r),
    (LinearMap.mulLeft R (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j)).comp
      ((MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap ^ ((j : ℕ) + 1))

omit [Algebra ℚ R] in
theorem dmhapShiftDiffOp_def (r : ℕ) (hr : 0 < r) (lamInv : R) :
    dmhapShiftDiffOp r hr lamInv =
      ∑ j ∈ univ.erase (⟨0, hr⟩ : Fin r),
        (LinearMap.mulLeft R (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j)).comp
          ((MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap ^ ((j : ℕ) + 1)) := by rfl

omit [Algebra ℚ R] in
theorem dmhapShiftDiffOp_apply (r : ℕ) (hr : 0 < r) (lamInv : R) (p : MvPolynomial (Fin r) R) :
    dmhapShiftDiffOp r hr lamInv p =
      ∑ j ∈ univ.erase (⟨0, hr⟩ : Fin r),
        (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j) *
          (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] p := by
  rw [dmhapShiftDiffOp_def, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, pderiv_toLinearMap_pow_apply]

private noncomputable def partialDmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R)
    (s : Finset (Fin r)) (n : ℕ) : MvPolynomial (Fin r) R :=
  (n.factorial : MvPolynomial (Fin r) R) *
    PowerSeries.coeff n
      (PowerSeries.map MvPolynomial.C A *
        (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j))

private theorem iterate_pderiv_zero_partialDmhapPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R)
    {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s) (m n : ℕ) :
    (MvPolynomial.pderiv ⟨0, hr⟩)^[m] (partialDmhapPoly A r hr lam s n) =
      if m ≤ n then
        MvPolynomial.C (lam ^ m * (n.descFactorial m : R)) *
          partialDmhapPoly A r hr lam s (n - m)
      else 0 := by
  have h0 : ∀ k : ℕ,
      MvPolynomial.pderiv ⟨0, hr⟩ (partialDmhapPoly A r hr lam s k) =
        if 1 ≤ k then
          MvPolynomial.C (lam * (k : R)) * partialDmhapPoly A r hr lam s (k - 1)
        else 0 := by
    intro k
    rw [partialDmhapPoly, ← nsmul_eq_mul, map_nsmul, PowerSeries.coeff_mul, map_sum]
    have hcoeff_prod : ∀ q : ℕ,
        MvPolynomial.pderiv ⟨0, hr⟩
          (PowerSeries.coeff q
            (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j)) =
        if 1 ≤ q then
          MvPolynomial.C lam *
            PowerSeries.coeff (q - 1)
              (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j)
        else 0 := by
      intro q
      rw [← Finset.prod_insert hs]
      simpa using pderiv_coeff_prod_degHermiteFactor_of_mem lam (insert ⟨0, hr⟩ s)
        (mem_insert_self _ _) q
    have hterm : ∀ pq : ℕ × ℕ,
        MvPolynomial.pderiv ⟨0, hr⟩
          (PowerSeries.coeff pq.1 (PowerSeries.map MvPolynomial.C A) *
            PowerSeries.coeff pq.2
              (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j)) =
        if 1 ≤ pq.2 then
          MvPolynomial.C lam *
            (PowerSeries.coeff pq.1 (PowerSeries.map MvPolynomial.C A) *
              PowerSeries.coeff (pq.2 - 1)
                (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j))
        else 0 := by
      intro pq
      rw [PowerSeries.coeff_map, MvPolynomial.pderiv_C_mul, hcoeff_prod]
      split_ifs <;> ring
    simp_rw [hterm]
    split_ifs with h1
    · rw [partialDmhapPoly, PowerSeries.coeff_mul, Finset.mul_sum, ← sum_filter,
        ← Finset.mul_sum,
        sum_antidiagonal_shift_snd k 1 h1
          (fun a b ↦ PowerSeries.coeff a (PowerSeries.map MvPolynomial.C A) *
            PowerSeries.coeff b
              (degHermiteFactor r lam ⟨0, hr⟩ * ∏ j ∈ s, degHermiteFactor r lam j)),
        nsmul_eq_mul]
      have hfact : (k.factorial : MvPolynomial (Fin r) R) =
          (k : MvPolynomial (Fin r) R) * ((k - 1).factorial : MvPolynomial (Fin r) R) := by
        have hk : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk, Nat.factorial_succ, Nat.cast_mul, ← hk]
      rw [hfact, map_mul, map_natCast, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun _ _ ↦ by ring
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hle : m ≤ n
    · by_cases hle' : m + 1 ≤ n
      · have h1nm : 1 ≤ n - m := by omega
        simp only [hle, hle', h1nm, ↓reduceIte, MvPolynomial.pderiv_C_mul, h0 (n - m),
          ← mul_assoc, ← MvPolynomial.C_mul]
        congr 2; rw [Nat.descFactorial_succ, Nat.cast_mul]; ring
      · have h1nm : ¬ (1 ≤ n - m) := by omega
        simp only [hle, hle', h1nm, ↓reduceIte, MvPolynomial.pderiv_C_mul, h0 (n - m), mul_zero]
    · have hle' : ¬ (m + 1 ≤ n) := by omega
      simp only [hle, hle', ↓reduceIte, map_zero]

private noncomputable def singleVarShiftOp (r : ℕ) (hr : 0 < r) (lamInv : R) (j : Fin r) :
    MvPolynomial (Fin r) R →ₗ[R] MvPolynomial (Fin r) R :=
  (LinearMap.mulLeft R (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j)).comp
    ((MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap ^ ((j : ℕ) + 1))

omit [Algebra ℚ R] in
private theorem singleVarShiftOp_apply (r : ℕ) (hr : 0 < r) (lamInv : R) (j : Fin r)
    (p : MvPolynomial (Fin r) R) :
    singleVarShiftOp r hr lamInv j p =
      (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j) *
        (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] p := by
  change (MvPolynomial.C (lamInv ^ (j : ℕ)) * MvPolynomial.X j) *
    ((MvPolynomial.pderiv ⟨0, hr⟩).toLinearMap ^ ((j : ℕ) + 1)) p = _
  rw [pderiv_toLinearMap_pow_apply]

omit [Algebra ℚ R] in
private theorem pow_singleVarShiftOp_apply (r : ℕ) (hr : 0 < r) (lamInv : R) {j : Fin r}
    (hj : j ≠ ⟨0, hr⟩) (q : ℕ) (p : MvPolynomial (Fin r) R) :
    (singleVarShiftOp r hr lamInv j ^ q) p =
      (MvPolynomial.C (lamInv ^ (q * (j : ℕ))) * MvPolynomial.X j ^ q) *
        (MvPolynomial.pderiv ⟨0, hr⟩)^[q * ((j : ℕ) + 1)] p := by
  have hcomm_iter : ∀ (k : ℕ) (u : MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[k] (MvPolynomial.X j * u) =
        MvPolynomial.X j * (MvPolynomial.pderiv ⟨0, hr⟩)^[k] u := by
    intro k; induction k with
    | zero => intro u; rfl
    | succ k ihk =>
      intro u; rw [Function.iterate_succ_apply', ihk, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne hj, zero_mul, zero_add, Function.iterate_succ_apply']
  have hiter_C : ∀ (k : ℕ) (c : R) (u : MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[k] (MvPolynomial.C c * u) =
        MvPolynomial.C c * (MvPolynomial.pderiv ⟨0, hr⟩)^[k] u := by
    intro k c; induction k with
    | zero => intro u; rfl
    | succ k ihk =>
      intro u; rw [Function.iterate_succ_apply', ihk, MvPolynomial.pderiv_C_mul,
        Function.iterate_succ_apply']
  have hiter_Xpow : ∀ (k m : ℕ) (u : MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[k] (MvPolynomial.X j ^ m * u) =
        MvPolynomial.X j ^ m * (MvPolynomial.pderiv ⟨0, hr⟩)^[k] u := by
    intro k m; induction m with
    | zero => intro u; simp
    | succ m ihm => intro u; rw [pow_succ', mul_assoc, hcomm_iter, ihm, ← mul_assoc]
  induction q with
  | zero => simp
  | succ q ihq =>
    rw [pow_succ', mul_apply_eq_comp, ihq, singleVarShiftOp_apply,
      mul_assoc (MvPolynomial.C (lamInv ^ (q * (j : ℕ)))), hiter_C, hiter_Xpow,
      ← Function.iterate_add_apply (f := ⇑(MvPolynomial.pderiv (⟨0, hr⟩ : Fin r))),
      ← mul_assoc, ← mul_assoc,
      mul_right_comm (MvPolynomial.C (lamInv ^ (j : ℕ))) (MvPolynomial.X j)
        (MvPolynomial.C (lamInv ^ (q * (j : ℕ)))),
      ← MvPolynomial.C_mul, ← pow_add, mul_assoc (MvPolynomial.C _), ← pow_succ',
      Nat.succ_mul, add_comm]
    have hexp : ((j : ℕ) + 1) + q * ((j : ℕ) + 1) = (q + 1) * ((j : ℕ) + 1) := by ring
    rw [hexp]

private theorem expNilpotentOp_singleVarShiftOp (A : R⟦X⟧) (r : ℕ) (hr : 0 < r)
    {lam lamInv : R} (hlam : lamInv * lam = 1) {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s)
    {j : Fin r} (hj0 : j ≠ ⟨0, hr⟩) (hjs : j ∉ s) (n : ℕ) :
    expNilpotentOp (singleVarShiftOp r hr lamInv j) n (partialDmhapPoly A r hr lam s n) =
      partialDmhapPoly A r hr lam (insert j s) n := by
  let d : ℕ := (j : ℕ) + 1
  have hd : 0 < d := Nat.succ_pos _
  rw [expNilpotentOp_apply]
  conv_rhs =>
    rw [partialDmhapPoly, Finset.prod_insert hjs, mul_left_comm (degHermiteFactor r lam ⟨0, hr⟩),
      ← mul_assoc, mul_comm (PowerSeries.map MvPolynomial.C A), mul_assoc, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  have hterm : ∀ q ∈ range (n + 1),
      algebraMap ℚ R ((q.factorial : ℚ)⁻¹) •
        ((singleVarShiftOp r hr lamInv j ^ q) (partialDmhapPoly A r hr lam s n)) =
      if q * d ≤ n then
        (n.factorial : MvPolynomial (Fin r) R) *
          (PowerSeries.coeff (q * d) (degHermiteFactor r lam j) *
            PowerSeries.coeff (n - q * d)
              (PowerSeries.map MvPolynomial.C A *
                (degHermiteFactor r lam ⟨0, hr⟩ * ∏ i ∈ s, degHermiteFactor r lam i)))
      else 0 := by
    intro q _
    rw [pow_singleVarShiftOp_apply r hr lamInv hj0,
      iterate_pderiv_zero_partialDmhapPoly A r hr lam hs]
    change algebraMap ℚ R ((q.factorial : ℚ)⁻¹) •
      ((MvPolynomial.C (lamInv ^ (q * (j : ℕ))) * MvPolynomial.X j ^ q) *
        if q * d ≤ n then _ else 0) = _
    split_ifs with hle
    · rw [coeff_degHermiteFactor_eq]
      have hdvd : d ∣ (q * d) := dvd_mul_left d q
      have hdiv : (q * d) / d = q := Nat.mul_div_cancel q hd
      change algebraMap ℚ R ((q.factorial : ℚ)⁻¹) • _ =
        (n.factorial : MvPolynomial (Fin r) R) * ((if d ∣ (q * d) then _ else 0) * _)
      simp only [hdvd, ↓reduceIte]
      rw [hdiv, partialDmhapPoly, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
      have hlam_pow : lamInv ^ (q * (j : ℕ)) * lam ^ (q * d) = lam ^ q := by
        have hqd : q * d = q * (j : ℕ) + q := by dsimp only [d]; ring
        rw [hqd, pow_add, ← mul_assoc, ← mul_pow, hlam, one_pow, one_mul]
      calc
        MvPolynomial.C (algebraMap ℚ R ((q.factorial : ℚ)⁻¹)) *
            ((MvPolynomial.C (lamInv ^ (q * (j : ℕ))) * MvPolynomial.X j ^ q) *
              (MvPolynomial.C (lam ^ (q * d) * (n.descFactorial (q * d) : R)) *
                (((n - q * d).factorial : MvPolynomial (Fin r) R) *
                  PowerSeries.coeff (n - q * d)
                    (PowerSeries.map MvPolynomial.C A *
                      (degHermiteFactor r lam ⟨0, hr⟩ * ∏ i ∈ s, degHermiteFactor r lam i)))))
            = ((n.descFactorial (q * d) : MvPolynomial (Fin r) R) *
                ((n - q * d).factorial : MvPolynomial (Fin r) R)) *
              (MvPolynomial.C (algebraMap ℚ R ((q.factorial : ℚ)⁻¹)) *
                (MvPolynomial.C (lamInv ^ (q * (j : ℕ)) * lam ^ (q * d)) *
                  MvPolynomial.X j ^ q) *
                PowerSeries.coeff (n - q * d)
                  (PowerSeries.map MvPolynomial.C A *
                    (degHermiteFactor r lam ⟨0, hr⟩ * ∏ i ∈ s, degHermiteFactor r lam i))) := by
              rw [MvPolynomial.C_mul, MvPolynomial.C_mul, map_natCast]; ring
        _ = _ := by
              rw [descFactorial_cast_mul_factorial_cast hle, hlam_pow, mul_pow, map_pow]
    · rw [mul_zero, smul_zero]
  rw [sum_congr rfl hterm, ← sum_filter]
  conv_rhs =>
    rw [← sum_subset (filter_subset (fun k ↦ d ∣ k) (range (n + 1))) fun k hk hnot ↦ by
      rw [coeff_degHermiteFactor_eq, ite_eq_right (fun hdvd ↦ hnot (mem_filter.mpr ⟨hk, hdvd⟩)),
        zero_mul, mul_zero]]
  refine sum_bij (fun q _ ↦ q * d) ?_ ?_ ?_ ?_
  · intro q hq; rw [mem_filter, mem_range] at hq ⊢; exact ⟨Nat.lt_succ_of_le hq.2, dvd_mul_left d q⟩
  · intro q1 _ q2 _ heq; exact Nat.mul_right_cancel hd heq
  · intro k hk; rw [mem_filter, mem_range] at hk; rcases hk.2 with ⟨q, rfl⟩
    refine ⟨q, ?_, (mul_comm d q).symm⟩; rw [mem_filter, mem_range]
    have hle : q * d ≤ n := by linarith [hk.1]
    exact ⟨Nat.lt_succ_of_le (le_trans (Nat.le_mul_of_pos_right q hd) hle), hle⟩
  · intro _ _; rfl

private theorem expNilpotentOp_add_of_commute {M : Type*} [AddCommMonoid M] [Module R M]
    {S T : M →ₗ[R] M} (hcomm : Commute S T) (N : ℕ) (x : M)
    (hvanish : ∀ a b : ℕ, N < a + b → (S ^ a) ((T ^ b) x) = 0) :
    expNilpotentOp (S + T) N x = expNilpotentOp S N (expNilpotentOp T N x) := by
  rw [expNilpotentOp_apply]
  conv_rhs => arg 2; rw [expNilpotentOp_apply]
  rw [map_sum]
  let term : ℕ × ℕ → M := fun ab ↦
    algebraMap ℚ R ((ab.1.factorial : ℚ)⁻¹ * (ab.2.factorial : ℚ)⁻¹) • ((S ^ ab.1) ((T ^ ab.2) x))
  have hrhs : (∑ b ∈ range (N + 1),
      expNilpotentOp S N (algebraMap ℚ R ((b.factorial : ℚ)⁻¹) • ((T ^ b) x))) =
      ∑ ab ∈ range (N + 1) ×ˢ range (N + 1), term ab := by
    rw [sum_product, Finset.sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, expNilpotentOp_apply, smul_sum]; refine sum_congr rfl fun a _ ↦ ?_
    dsimp only [term]; rw [smul_smul, map_mul, mul_comm (algebraMap ℚ R ((b.factorial : ℚ)⁻¹))]
  have hfilter : (∑ ab ∈ range (N + 1) ×ˢ range (N + 1), term ab) =
      ∑ ab ∈ (range (N + 1) ×ˢ range (N + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ N), term ab := by
    symm; refine sum_subset (filter_subset _ _) fun ab hab hnot ↦ ?_
    rw [mem_filter, not_and_or] at hnot
    have hgt : N < ab.1 + ab.2 := hnot.elim (fun h1 ↦ absurd hab h1) (fun h2 ↦ Nat.lt_of_not_le h2)
    dsimp only [term]; rw [hvanish ab.1 ab.2 hgt, smul_zero]
  have hunion : (range (N + 1)).biUnion antidiagonal =
      (range (N + 1) ×ˢ range (N + 1)).filter (fun ab ↦ ab.1 + ab.2 ≤ N) := by
    ext ab; simp only [mem_biUnion, mem_range, mem_antidiagonal, mem_filter, mem_product]
    exact ⟨fun ⟨k, hk, hab⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
      fun ⟨_, hle⟩ ↦ ⟨ab.1 + ab.2, Nat.lt_succ_of_le hle, rfl⟩⟩
  conv_rhs =>
    rw [hrhs, hfilter, ← hunion, Finset.sum_biUnion (fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun ab ha hb ↦ by
        rw [mem_antidiagonal] at ha hb; exact hij (ha.symm.trans hb))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hcomm.add_pow, LinearMap.sum_apply, smul_sum]
  have hanti : (∑ ab ∈ antidiagonal k, term ab) = ∑ a ∈ range (k + 1), term (a, k - a) := by
    refine sum_bij (fun ab _ ↦ ab.1) ?_ ?_ ?_ ?_
    · intro ab hab; rw [mem_antidiagonal] at hab; rw [mem_range]; omega
    · intro ab1 hab1 ab2 hab2 heq; rw [mem_antidiagonal] at hab1 hab2; exact Prod.ext heq (by omega)
    · intro a ha; rw [mem_range] at ha; refine ⟨(a, k - a), ?_, rfl⟩; rw [mem_antidiagonal]; omega
    · intro ab hab; rw [mem_antidiagonal] at hab; have hsub : k - ab.1 = ab.2 := by omega
      dsimp only [term]; rw [hsub]
  conv_rhs => rw [hanti]
  refine sum_congr rfl fun a ha ↦ ?_
  have hle : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ha)
  change algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • ((S ^ a) ((T ^ (k - a)) (k.choose a • x))) = _
  dsimp only [term]
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (R := R), smul_smul]
  congr 1
  have hq : ((k.factorial : ℚ)⁻¹) * (k.choose a : ℚ) =
      (a.factorial : ℚ)⁻¹ * ((k - a).factorial : ℚ)⁻¹ := by
    rw [Nat.choose_eq_factorial_div_factorial hle,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
        (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero a)
          (Nat.factorial_ne_zero (k - a))))]
    push_cast
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq]

omit [Algebra ℚ R] in
private theorem commute_singleVarShiftOp (r : ℕ) (hr : 0 < r) (lamInv : R)
    {i j : Fin r} (hi : i ≠ ⟨0, hr⟩) (hj : j ≠ ⟨0, hr⟩) :
    Commute (singleVarShiftOp r hr lamInv i) (singleVarShiftOp r hr lamInv j) := by
  have hiter_C_X : ∀ (k : ℕ) (c : R) {l : Fin r} (hl : l ≠ ⟨0, hr⟩) (u : MvPolynomial (Fin r) R),
      (MvPolynomial.pderiv ⟨0, hr⟩)^[k] ((MvPolynomial.C c * MvPolynomial.X l) * u) =
        (MvPolynomial.C c * MvPolynomial.X l) * (MvPolynomial.pderiv ⟨0, hr⟩)^[k] u := by
    intro k c l hl; induction k with
    | zero => intro u; rfl
    | succ k ihk =>
      intro u; rw [Function.iterate_succ_apply', ihk, mul_assoc (MvPolynomial.C c),
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hl,
        zero_mul, zero_add, ← mul_assoc, Function.iterate_succ_apply']
  refine LinearMap.ext_iff.mpr fun p ↦ ?_
  simp only [mul_apply_eq_comp, singleVarShiftOp_apply]
  rw [hiter_C_X _ _ hj, hiter_C_X _ _ hi,
    mul_left_comm (MvPolynomial.C (lamInv ^ (i : ℕ)) * MvPolynomial.X i),
    ← Function.iterate_add_apply (f := ⇑(MvPolynomial.pderiv (⟨0, hr⟩ : Fin r))),
    ← Function.iterate_add_apply (f := ⇑(MvPolynomial.pderiv (⟨0, hr⟩ : Fin r))),
    add_comm ((j : ℕ) + 1)]

omit [Algebra ℚ R] in
private theorem singleVarShiftOp_monomial (r : ℕ) (hr : 0 < r) (lamInv : R) {j : Fin r}
    (_hj : j ≠ ⟨0, hr⟩) (m : Fin r →₀ ℕ) (a : R) :
    singleVarShiftOp r hr lamInv j (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (m - Finsupp.single ⟨0, hr⟩ ((j : ℕ) + 1) + Finsupp.single j 1)
        (lamInv ^ (j : ℕ) * (a * ((m ⟨0, hr⟩).descFactorial ((j : ℕ) + 1) : R))) := by
  have hmon : (MvPolynomial.pderiv ⟨0, hr⟩)^[(j : ℕ) + 1] (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (m - Finsupp.single ⟨0, hr⟩ ((j : ℕ) + 1))
        (a * ((m ⟨0, hr⟩).descFactorial ((j : ℕ) + 1) : R)) := by
    generalize (j : ℕ) + 1 = d; induction d with
    | zero => simp
    | succ d ihd =>
      have hsub : m - Finsupp.single ⟨0, hr⟩ d - Finsupp.single ⟨0, hr⟩ 1 =
          m - Finsupp.single ⟨0, hr⟩ (d + 1) := by
        ext x; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
      rw [Function.iterate_succ_apply', ihd, MvPolynomial.pderiv_monomial, Finsupp.tsub_apply,
        Finsupp.single_eq_same, hsub, mul_assoc, ← Nat.cast_mul,
        mul_comm ((m ⟨0, hr⟩).descFactorial d), ← Nat.descFactorial_succ]
  rw [singleVarShiftOp_apply, hmon, ← pow_one (MvPolynomial.X j),
    MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_comm]

omit [Algebra ℚ R] in
private theorem varZeroDegree_singleVarShiftOp_lt (r : ℕ) (hr : 0 < r) (lamInv : R)
    {j : Fin r} (hj : j ≠ ⟨0, hr⟩) (p : MvPolynomial (Fin r) R) {k : ℕ}
    (hk : varZeroDegree hr p ≤ k + 1) :
    varZeroDegree hr (singleVarShiftOp r hr lamInv j p) ≤ k := by
  rw [varZeroDegree, Finset.sup_le_iff]; intro m' hm'
  rw [p.as_sum, map_sum] at hm'
  obtain ⟨m, hm, hm'_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
  rw [singleVarShiftOp_monomial r hr lamInv hj] at hm'_supp
  have hm'_eq := MvPolynomial.support_monomial_subset hm'_supp
  rw [mem_singleton] at hm'_eq; subst hm'_eq
  have hm_le : m ⟨0, hr⟩ ≤ k + 1 :=
    le_trans (Finset.le_sup (f := fun s : Fin r →₀ ℕ ↦ s ⟨0, hr⟩) hm) hk
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm hj), add_zero]; omega

omit [Algebra ℚ R] in
private theorem varZeroDegree_sum_singleVarShiftOp_lt (r : ℕ) (hr : 0 < r) (lamInv : R)
    {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s) (p : MvPolynomial (Fin r) R) {k : ℕ}
    (hk : varZeroDegree hr p ≤ k + 1) :
    varZeroDegree hr ((∑ j ∈ s, singleVarShiftOp r hr lamInv j) p) ≤ k := by
  rw [varZeroDegree, Finset.sup_le_iff]; intro m hm; rw [LinearMap.sum_apply] at hm
  obtain ⟨j, hjs, hm_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact le_trans (Finset.le_sup (f := fun u : Fin r →₀ ℕ ↦ u ⟨0, hr⟩) hm_supp)
    (varZeroDegree_singleVarShiftOp_lt r hr lamInv (fun h ↦ hs (h ▸ hjs)) p hk)

omit [Algebra ℚ R] in
private theorem sum_singleVarShiftOp_eq_zero_of_varZeroDegree_zero (r : ℕ) (hr : 0 < r)
    (lamInv : R) {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s) (p : MvPolynomial (Fin r) R)
    (hp0 : varZeroDegree hr p = 0) :
    (∑ j ∈ s, singleVarShiftOp r hr lamInv j) p = 0 := by
  rw [LinearMap.sum_apply]; refine sum_eq_zero fun j hjs ↦ ?_
  have hj0 : j ≠ ⟨0, hr⟩ := fun h ↦ hs (h ▸ hjs)
  rw [p.as_sum, map_sum]; refine sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ⟨0, hr⟩ ≤ varZeroDegree hr p :=
    Finset.le_sup (f := fun u : Fin r →₀ ℕ ↦ u ⟨0, hr⟩) hm
  rw [singleVarShiftOp_monomial r hr lamInv hj0,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero,
    MvPolynomial.monomial_zero]

omit [Algebra ℚ R] in
private theorem pow_sum_singleVarShiftOp_eq_zero (r : ℕ) (hr : 0 < r) (lamInv : R)
    {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s) (p : MvPolynomial (Fin r) R) {k : ℕ}
    (hk : varZeroDegree hr p < k) :
    ((∑ j ∈ s, singleVarShiftOp r hr lamInv j) ^ k) p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [pow_one]
      exact sum_singleVarShiftOp_eq_zero_of_varZeroDegree_zero r hr lamInv hs p (by omega)
    · rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (Nat.lt_succ_of_le (varZeroDegree_sum_singleVarShiftOp_lt r hr lamInv hs p
        (by omega)))

omit [Algebra ℚ R] in
private theorem pow_sum_singleVarShiftOp_zero_or_deg (r : ℕ) (hr : 0 < r) (lamInv : R)
    {s : Finset (Fin r)} (hs : ⟨0, hr⟩ ∉ s) (p : MvPolynomial (Fin r) R) {n y : ℕ}
    (hp : varZeroDegree hr p ≤ n) (hy : 0 < y) :
    ((∑ j ∈ s, singleVarShiftOp r hr lamInv j) ^ y) p = 0 ∨
      varZeroDegree hr (((∑ j ∈ s, singleVarShiftOp r hr lamInv j) ^ y) p) + y ≤ n := by
  induction y with
  | zero => omega
  | succ y ihy =>
    rcases y with _ | y
    · rw [pow_one]; by_cases h0 : varZeroDegree hr p = 0
      · exact Or.inl (sum_singleVarShiftOp_eq_zero_of_varZeroDegree_zero r hr lamInv hs p h0)
      · right; have hstep := varZeroDegree_sum_singleVarShiftOp_lt r hr lamInv hs p
          (k := n - 1) (by omega); omega
    · rcases ihy (Nat.succ_pos y) with hzero | hdeg
      · left; rw [pow_succ', mul_apply_eq_comp, hzero, map_zero]
      · rw [pow_succ', mul_apply_eq_comp]
        set q := ((∑ j ∈ s, singleVarShiftOp r hr lamInv j) ^ (y + 1)) p
        by_cases h0 : varZeroDegree hr q = 0
        · exact Or.inl (sum_singleVarShiftOp_eq_zero_of_varZeroDegree_zero r hr lamInv hs q h0)
        · right; have hstep := varZeroDegree_sum_singleVarShiftOp_lt r hr lamInv hs q
            (k := n - (y + 2)) (by omega); omega

private theorem varZeroDegree_dmhap1VarPoly_le (A : R⟦X⟧) (r : ℕ) (hr : 0 < r) (lam : R)
    (n : ℕ) : varZeroDegree hr (dmhap1VarPoly A r hr lam n) ≤ n := by
  rw [varZeroDegree, Finset.sup_le_iff]; intro m hm
  rw [dmhap1VarPoly_def, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum] at hm
  obtain ⟨k, hk, hm_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [PowerSeries.coeff_map, coeff_degHermiteFactor_eq] at hm_supp; dsimp only at hm_supp
  split_ifs at hm_supp with hdvd
  · rw [mul_pow, ← map_pow (MvPolynomial.C (R := R)), ← map_natCast (MvPolynomial.C (R := R)),
      ← mul_assoc, ← map_mul (MvPolynomial.C (R := R)), MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial] at hm_supp
    have hm_eq := MvPolynomial.support_monomial_subset hm_supp
    rw [mem_singleton] at hm_eq; subst hm_eq
    rw [Finsupp.single_eq_same, Nat.zero_add, Nat.div_one]; omega
  · rw [mul_zero, mul_zero, MvPolynomial.support_zero] at hm_supp
    exact absurd hm_supp (Finset.notMem_empty m)

/-- Operational exponential representation of DMHAP: applying
`\exp\big(\sum_{j=2}^r \lambda^{-(j-1)} l_j D_{l_1}^j\big)` to the `1`-variable degenerate
polynomial `{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1, 0, \dots, 0; \lambda)` recovers
`{}_{\mathbb{H}}\mathbb{A}^{[r]}_n(l_1, \dots, l_r; \lambda)` (Section 4, eq. `(4.12)`). -/
theorem dmhapPoly_eq_expNilpotentOp_dmhap1VarPoly (A : R⟦X⟧) (r : ℕ) (hr : 0 < r)
    {lam lamInv : R} (hlam : lamInv * lam = 1) (n : ℕ) :
    expNilpotentOp (dmhapShiftDiffOp r hr lamInv) n (dmhap1VarPoly A r hr lam n) =
      dmhapPoly A r lam n := by
  have hind : ∀ s : Finset (Fin r), ⟨0, hr⟩ ∉ s →
      expNilpotentOp (∑ j ∈ s, singleVarShiftOp r hr lamInv j) n
        (dmhap1VarPoly A r hr lam n) = partialDmhapPoly A r hr lam s n := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _; rw [sum_empty, expNilpotentOp_apply, Finset.sum_eq_single 0]
      · simp [dmhap1VarPoly_def, partialDmhapPoly]
      · intro k _ hk0; rw [zero_pow hk0, LinearMap.zero_apply, smul_zero]
      · intro hmem; exact absurd (mem_range.mpr (Nat.zero_lt_succ n)) hmem
    | insert a s ha ih =>
      intro hs
      have ha0 : a ≠ ⟨0, hr⟩ := fun h ↦ hs (h ▸ mem_insert_self a s)
      have hs' : ⟨0, hr⟩ ∉ s := fun h ↦ hs (mem_insert_of_mem h)
      have hcomm : Commute (singleVarShiftOp r hr lamInv a)
          (∑ j ∈ s, singleVarShiftOp r hr lamInv j) := Commute.sum_right _ _ _ fun j hj ↦
        commute_singleVarShiftOp r hr lamInv ha0 (fun h ↦ hs' (h ▸ hj))
      rw [Finset.sum_insert ha, expNilpotentOp_add_of_commute hcomm n _ (fun x y hxy ↦ ?_),
        ih hs', expNilpotentOp_singleVarShiftOp A r hr hlam hs' ha0 ha n]
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · simp only [pow_zero, one_apply_eq_self]
        have hx : varZeroDegree hr (dmhap1VarPoly A r hr lam n) < x :=
          lt_of_le_of_lt (varZeroDegree_dmhap1VarPoly_le A r hr lam n) (by omega)
        simpa using pow_sum_singleVarShiftOp_eq_zero r hr lamInv (s := {a})
          (by simp [ha0.symm]) (dmhap1VarPoly A r hr lam n) hx
      · rcases pow_sum_singleVarShiftOp_zero_or_deg r hr lamInv hs'
            (dmhap1VarPoly A r hr lam n) (varZeroDegree_dmhap1VarPoly_le A r hr lam n) hypos with
          hzero | hdeg
        · rw [hzero, map_zero]
        · have hx : varZeroDegree hr (((∑ j ∈ s, singleVarShiftOp r hr lamInv j) ^ y)
              (dmhap1VarPoly A r hr lam n)) < x := by omega
          simpa using pow_sum_singleVarShiftOp_eq_zero r hr lamInv (s := {a})
            (by simp [ha0.symm]) _ hx
  have hshift : dmhapShiftDiffOp r hr lamInv =
      ∑ j ∈ univ.erase (⟨0, hr⟩ : Fin r), singleVarShiftOp r hr lamInv j := rfl
  rw [hshift, hind (univ.erase (⟨0, hr⟩ : Fin r)) (notMem_erase _ _), partialDmhapPoly,
    Finset.mul_prod_erase univ _ (mem_univ (⟨0, hr⟩ : Fin r)), ← degHermiteGenSeries_def,
    ← dmhapGenSeries_def, ← dmhapPoly_def]
end Operational
end Papers.arxiv_2412_18612
