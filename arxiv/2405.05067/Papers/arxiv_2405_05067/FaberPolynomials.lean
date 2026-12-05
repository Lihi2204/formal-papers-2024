module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Explicit Faber Polynomials for `arXiv:2405.05067v1`

Formalizes the explicit Faber polynomial formulas in Section 3.2.1 and Section 3.2.3 from
Hübner and Rubin, *Computing Chebyshev polynomials using the complex Remez algorithm*
(`arXiv:2405.05067v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_05067

open scoped LaurentSeries Polynomial

private lemma eq_faberPoly_iff {R : Type*} [CommRing R] (c : ℕ → R) (m : ℕ) (P : R[X]) :
    P = Polynomial.faberPoly c m ↔
      ∀ n : ℤ, n ≤ 0 →
        (P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff n =
          if n = -(m : ℤ) then 1 else 0 := by
  refine ⟨fun h n hn ↦ h ▸ Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c m hn,
    fun hP ↦ ?_⟩
  have hmem :
      P - Polynomial.faberPoly c m ∈ Submodule.span R (Set.range (Polynomial.faberPoly c)) := by
    rw [Polynomial.span_range_faberPoly]; exact Submodule.mem_top
  obtain ⟨a, hsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have ha : ∀ j ∈ a.support, a j = 0 := fun j hj ↦ by
    let ev : R[X] →+* R⸨X⸩ :=
      Polynomial.eval₂RingHom HahnSeries.C (LaurentSeries.simplePoleLaurent c)
    have hcoeff : (ev (∑ i ∈ a.support, a i • Polynomial.faberPoly c i)).coeff (-(j : ℤ)) =
        (ev (P - Polynomial.faberPoly c m)).coeff (-(j : ℤ)) :=
      congrArg (fun f : R⸨X⸩ ↦ f.coeff (-(j : ℤ))) (congrArg ev hsum)
    have hlhs : (ev (P - Polynomial.faberPoly c m)).coeff (-(j : ℤ)) = 0 := by
      rw [map_sub, HahnSeries.coeff_sub]
      change (P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff (-(j : ℤ)) -
        ((Polynomial.faberPoly c m).eval₂ HahnSeries.C
          (LaurentSeries.simplePoleLaurent c)).coeff (-(j : ℤ)) = 0
      rw [hP (-(j : ℤ)) (by omega),
        Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c m (by omega), sub_self]
    have hrhs : (ev (∑ i ∈ a.support, a i • Polynomial.faberPoly c i)).coeff (-(j : ℤ)) = a j := by
      simp only [ev, Algebra.smul_def, Polynomial.algebraMap_eq,
        map_sum, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, HahnSeries.coeff_sum,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c j (by omega),
          ite_eq_left rfl, mul_one]
      · intro i _ hij
        rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c i (by omega),
          ite_eq_right (by omega), mul_zero]
      · exact fun h ↦ absurd hj h
    exact hrhs.symm.trans (hcoeff.trans hlhs)
  have hzero : (∑ j ∈ a.support, a j • Polynomial.faberPoly c j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [ha j hj, zero_smul]
  exact sub_eq_zero.mp (hsum.symm.trans hzero)

private lemma catalan_even_series_eq (α : ℂ) :
    let A : PowerSeries ℂ := PowerSeries.mk fun n ↦
      if n % 2 = 0 then α ^ (n / 2) * (catalan (n / 2) : ℂ) else 0
    A = 1 + PowerSeries.C α * PowerSeries.X ^ 2 * A ^ 2 := by
  intro A; ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · simp [A]
    · have hmul : (PowerSeries.C α * PowerSeries.X ^ 2 * A ^ 2).coeff (2 * (m + 1)) =
          α * (A ^ 2).coeff (2 * m) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, show 2 * (m + 1) = 2 * m + 2 by ring,
          PowerSeries.coeff_X_pow_mul]
      have hsq : (A ^ 2).coeff (2 * m) = α ^ m * (catalan (m + 1) : ℂ) := by
        rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hfilt : (∑ k ∈ Finset.range (2 * m + 1), A.coeff k * A.coeff (2 * m - k)) =
            ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k ↦ k % 2 = 0),
              A.coeff k * A.coeff (2 * m - k) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k % 2 = 0 <;> simp [A, hk]
        have hbij : (∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k ↦ k % 2 = 0),
              A.coeff k * A.coeff (2 * m - k)) =
            ∑ j ∈ Finset.range (m + 1),
              (α ^ j * (catalan j : ℂ)) * (α ^ (m - j) * (catalan (m - j) : ℂ)) := by
          refine Finset.sum_bij (fun k _ ↦ k / 2)
            (fun k hk ↦ by
              rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega)
            (fun k₁ hk₁ k₂ hk₂ heq ↦ by
              rw [Finset.mem_filter] at hk₁ hk₂; omega)
            (fun j hj ↦ by
              rw [Finset.mem_range] at hj
              exact ⟨2 * j, by rw [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
            (fun k hk ↦ by
              rw [Finset.mem_filter, Finset.mem_range] at hk
              have hk2 : (2 * m - k) % 2 = 0 := by omega
              have hdiv : (2 * m - k) / 2 = m - k / 2 := by omega
              simp [A, hk.2, hk2, hdiv])
        rw [hfilt, hbij, catalan_succ, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
        simp only [Nat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
      rw [show A.coeff (2 * (m + 1)) = α ^ (m + 1) * (catalan (m + 1) : ℂ) by simp [A],
        map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, hmul, hsq]; ring
  · rw [show A.coeff (2 * m + 1) = 0 by simp [A], map_add, PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_add, mul_assoc, PowerSeries.coeff_C_mul]
    refine (mul_eq_zero_of_right α ?_).symm
    rcases m with _ | m
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, PowerSeries.coeff_X_pow_mul, sq,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      by_cases hk2 : k % 2 = 0
      · simp [A, show (2 * m + 1 - k) % 2 ≠ 0 by omega]
      · simp [A, hk2]

private lemma even_odd_series_eq_single_mul (c : ℕ → ℂ) (g : ℕ → ℂ)
    (h0 : ∀ m, c (2 * m) = 0) (h1 : ∀ m, c (2 * m + 1) = g m) :
    ((1 + PowerSeries.X ^ 2 * PowerSeries.mk fun n ↦
        if n % 2 = 0 then g (n / 2) else 0 : PowerSeries ℂ) : ℂ⸨X⸩) =
      HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.simplePoleLaurent c := by
  ext n; rw [HahnSeries.coeff_single_mul, one_mul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [PowerSeries.coeff_coe, ite_eq_left (by omega),
      LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c (by omega)]
  · change ((1 + PowerSeries.X ^ 2 * PowerSeries.mk fun n ↦
        if n % 2 = 0 then g (n / 2) else 0 : PowerSeries ℂ) : ℂ⸨X⸩).coeff ((0 : ℕ) : ℤ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, map_add, PowerSeries.coeff_one,
      ite_eq_left rfl, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    rw [LaurentSeries.coeff_coe_powerSeries, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      LaurentSeries.coeff_simplePoleLaurent_natCast]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine (Finset.sum_eq_zero fun j hj ↦ ?_).trans (h0 m).symm
      rw [Finset.mem_range] at hj; rw [PowerSeries.coeff_X_pow]
      split_ifs with hj2
      · simp [show (2 * m + 1 - j) % 2 ≠ 0 by omega]
      · simp
    · simp [show 2 * m + 1 + 1 = 2 * m + 2 by ring, h1 m]

/-- Explicit degree-3 Faber polynomial `F_3^L(z) = z (z^2 - 3/2)` for the classical Bernoulli
lemniscate `L = {z : |z^2 - 1| = 1}` (`§3.2.1`, line 557). -/
noncomputable def faberPolyBernoulliThree : ℂ[X] :=
  Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ))

/-- Unfolding identity for `faberPolyBernoulliThree`. -/
theorem faberPolyBernoulliThree_def :
    faberPolyBernoulliThree = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ)) := by
  rw [faberPolyBernoulliThree]

/-- Laurent coefficients at infinity of the inverse exterior conformal map
`Φ_L⁻¹(w) = √(w^2 + 1) = w + (1/2) w⁻¹ - (1/8) w⁻³ + ...` for the Bernoulli lemniscate `L`. -/
noncomputable def cBernoulli (k : ℕ) : ℂ :=
  if k % 2 = 0 then 0
  else (-1 : ℂ) ^ ((k - 1) / 2) * (catalan ((k - 1) / 2) : ℂ) /
    (2 * (4 : ℂ) ^ ((k - 1) / 2))

/-- The formal Laurent series `simplePoleLaurent cBernoulli` satisfies `f^2 = q⁻² + 1`,
verifying that it is the Laurent expansion at infinity of `Φ_L⁻¹(w) = √(w^2 + 1)`. -/
theorem simplePoleLaurent_cBernoulli_sq :
    LaurentSeries.simplePoleLaurent cBernoulli ^ 2 = HahnSeries.single (-2 : ℤ) (1 : ℂ) + 1 := by
  let A : PowerSeries ℂ := PowerSeries.mk fun n ↦
    if n % 2 = 0 then (-1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ) else 0
  have hA := catalan_even_series_eq (-1 / 4 : ℂ)
  change A = 1 + PowerSeries.C (-1 / 4 : ℂ) * PowerSeries.X ^ 2 * A ^ 2 at hA
  let T : PowerSeries ℂ := 1 + PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X ^ 2 * A
  have hC : (PowerSeries.C (1 / 2 : ℂ)) ^ 2 = -PowerSeries.C (-1 / 4 : ℂ) := by
    rw [← map_pow, ← map_neg]; congr 1; norm_num
  have hC2 : PowerSeries.C (1 / 2 : ℂ) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have hT_sq : T ^ 2 = 1 + PowerSeries.X ^ 2 := by
    calc T ^ 2
        = 1 + (PowerSeries.C (1 / 2 : ℂ) * 2) * PowerSeries.X ^ 2 * A +
            (PowerSeries.C (1 / 2 : ℂ)) ^ 2 * PowerSeries.X ^ 4 * A ^ 2 := by
          simp only [T]; ring
      _ = 1 + PowerSeries.X ^ 2 * (A - PowerSeries.C (-1 / 4 : ℂ) * PowerSeries.X ^ 2 * A ^ 2) :=
          by rw [hC2, hC]; ring
      _ = 1 + PowerSeries.X ^ 2 := by rw [← eq_sub_iff_add_eq.mpr hA.symm, mul_one]
  set f : ℂ⸨X⸩ := LaurentSeries.simplePoleLaurent cBernoulli
  have hTf : (T : ℂ⸨X⸩) = HahnSeries.single (1 : ℤ) (1 : ℂ) * f := by
    have h := even_odd_series_eq_single_mul cBernoulli
      (fun m ↦ (1 / 2 : ℂ) * ((-1 / 4 : ℂ) ^ m * (catalan m : ℂ)))
      (fun m ↦ by simp [cBernoulli])
      (fun m ↦ by
        simp only [cBernoulli, show (2 * m + 1) % 2 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
          Nat.mul_div_cancel_left _ two_pos, div_pow]
        ring)
    have hps : T = 1 + PowerSeries.X ^ 2 * PowerSeries.mk fun n ↦
        if n % 2 = 0 then (1 / 2 : ℂ) * ((-1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ))
        else 0 := by
      rw [show T = 1 + PowerSeries.X ^ 2 * (PowerSeries.C (1 / 2 : ℂ) * A) by
        simp only [T]; ring]
      congr 2; ext n; simp only [PowerSeries.coeff_C_mul, A, PowerSeries.coeff_mk]
      split_ifs <;> ring
    exact hps ▸ h
  have hsq1 : HahnSeries.single (2 : ℤ) (1 : ℂ) * f ^ 2 =
      1 + HahnSeries.single (2 : ℤ) (1 : ℂ) := by
    calc HahnSeries.single (2 : ℤ) (1 : ℂ) * f ^ 2
        = (HahnSeries.single (1 : ℤ) (1 : ℂ) * f) ^ 2 := by
            rw [mul_pow, HahnSeries.single_pow, one_pow]; rfl
      _ = ((1 + PowerSeries.X ^ 2 : PowerSeries ℂ) : ℂ⸨X⸩) := by
            rw [← hTf, ← map_pow, hT_sq]
      _ = 1 + HahnSeries.single (2 : ℤ) (1 : ℂ) := by simp [HahnSeries.ofPowerSeries_X_pow]
  simpa [← mul_assoc, HahnSeries.single_mul_single, mul_add] using
    congrArg (HahnSeries.single (-2 : ℤ) (1 : ℂ) * ·) hsq1

/-- **§3.2.1 (`line 542`)**: for all `n : ℕ`, the even-degree Faber polynomial `F_{2n}^L`
for the Bernoulli lemniscate `L` equals `(z^2 - 1)^n`. -/
theorem faberPoly_bernoulli_even (n : ℕ) :
    faberPolyOfCoeffs cBernoulli (2 * n) = (Polynomial.X ^ 2 - 1) ^ n := by
  rw [faberPolyOfCoeffs_def, eq_comm, eq_faberPoly_iff]
  intro j _
  set f : ℂ⸨X⸩ := LaurentSeries.simplePoleLaurent cBernoulli
  have heval : ((Polynomial.X ^ 2 - 1 : ℂ[X]) ^ n).eval₂ HahnSeries.C f =
      HahnSeries.single (-(2 * n : ℕ) : ℤ) (1 : ℂ) := by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, simplePoleLaurent_cBernoulli_sq, add_sub_cancel_right,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    congr 1; push_cast; ring
  rw [heval, HahnSeries.coeff_single]
  by_cases h : j = -((2 * n : ℕ) : ℤ) <;> simp [h]

/-- **§3.2.1 (`line 557`)**: `faberPolyBernoulliThree = X (X^2 - 3/2)` equals the degree-3
Faber polynomial `F_3^L` associated with `cBernoulli`. -/
theorem faberPolyBernoulliThree_eq_faberPoly :
    faberPolyBernoulliThree = faberPolyOfCoeffs cBernoulli 3 := by
  rw [faberPolyOfCoeffs_def, eq_faberPoly_iff]
  intro n hn
  set f : ℂ⸨X⸩ := LaurentSeries.simplePoleLaurent cBernoulli
  have heval : faberPolyBernoulliThree.eval₂ HahnSeries.C f =
      HahnSeries.single (-2 : ℤ) (1 : ℂ) * f - HahnSeries.C (1 / 2 : ℂ) * f := by
    rw [faberPolyBernoulliThree_def, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      simplePoleLaurent_cBernoulli_sq, show HahnSeries.single (-2 : ℤ) (1 : ℂ) + 1 -
        HahnSeries.C (3 / 2 : ℂ) = HahnSeries.single (-2 : ℤ) (1 : ℂ) - HahnSeries.C (1 / 2 : ℂ)
        by ext m; simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_one,
          HahnSeries.C_apply, HahnSeries.coeff_single]; split_ifs <;> norm_num,
      mul_sub, mul_comm f (HahnSeries.single (-2 : ℤ) 1), mul_comm f (HahnSeries.C (1 / 2 : ℂ))]
  rw [heval, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, show n - (-2 : ℤ) = n + 2 by ring]
  rcases lt_or_ge n (-3 : ℤ) with hlt | hge
  · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one cBernoulli (by omega),
      LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one cBernoulli (by omega),
      mul_zero, sub_zero, ite_eq_right (by omega)]
  · obtain rfl | rfl | rfl | rfl : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 := by omega
    · simp [f]
    · simp [f, cBernoulli]
    · dsimp [f]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_simplePoleLaurent_natCast]
      simp [cBernoulli]
    · dsimp [f]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        LaurentSeries.coeff_simplePoleLaurent_natCast, LaurentSeries.coeff_simplePoleLaurent_zero]
      simp [cBernoulli]

/-- Explicit degree-`(2n + l)` Faber polynomial `F_{2n+l}^{C_{1/2}}` for the circular lune
`C_{1/2}` (`§3.2.3`, line 585). -/
noncomputable def faberPolyCircularLuneHalf (n l : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((Nat.choose (2 * n + l) k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
      Polynomial.X ^ (2 * n + l - 2 * k)

/-- Unfolding identity for `faberPolyCircularLuneHalf`. -/
theorem faberPolyCircularLuneHalf_def (n l : ℕ) :
    faberPolyCircularLuneHalf n l =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((Nat.choose (2 * n + l) k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
          Polynomial.X ^ (2 * n + l - 2 * k) := by
  rw [faberPolyCircularLuneHalf]

/-- For all `n l : ℕ`, `faberPolyCircularLuneHalf n l` has `natDegree` equal to `2 * n + l`. -/
theorem faberPolyCircularLuneHalf_natDegree (n l : ℕ) :
    (faberPolyCircularLuneHalf n l).natDegree = 2 * n + l := by
  rw [faberPolyCircularLuneHalf_def]
  have hle : (∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((Nat.choose (2 * n + l) k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
        Polynomial.X ^ (2 * n + l - 2 * k)).natDegree ≤ 2 * n + l :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hcoeff : (∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((Nat.choose (2 * n + l) k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
        Polynomial.X ^ (2 * n + l - 2 * k)).coeff (2 * n + l) = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0; rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · simp
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero)

/-- For all `n l : ℕ`, `faberPolyCircularLuneHalf n l` is monic. -/
theorem faberPolyCircularLuneHalf_monic (n l : ℕ) :
    (faberPolyCircularLuneHalf n l).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, faberPolyCircularLuneHalf_natDegree,
    faberPolyCircularLuneHalf_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0; rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp

/-- Laurent coefficients at infinity of the inverse exterior conformal map
`Φ_{C_{1/2}}⁻¹(w) = (w + √(w^2 - 1)) / 2 = w - (1/4) w⁻¹ - (1/16) w⁻³ - ...`
for the circular lune `C_{1/2}`. -/
noncomputable def cLuneHalf (k : ℕ) : ℂ :=
  if k % 2 = 0 then 0
  else -(catalan ((k - 1) / 2) : ℂ) / (4 : ℂ) ^ ((k - 1) / 2 + 1)

private noncomputable def luneHalfScaledPS : PowerSeries ℂ :=
  1 - PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 *
    PowerSeries.mk fun n ↦
      if n % 2 = 0 then (1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ) else 0

private lemma luneHalfScaledPS_eq_single_mul :
    (luneHalfScaledPS : ℂ⸨X⸩) =
      HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.simplePoleLaurent cLuneHalf := by
  have h := even_odd_series_eq_single_mul cLuneHalf
    (fun m ↦ -(1 / 4 : ℂ) * ((1 / 4 : ℂ) ^ m * (catalan m : ℂ)))
    (fun m ↦ by simp [cLuneHalf])
    (fun m ↦ by
      simp only [cLuneHalf, show (2 * m + 1) % 2 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ two_pos, one_div, inv_pow, pow_succ']
      ring)
  have hps : luneHalfScaledPS = 1 + PowerSeries.X ^ 2 * PowerSeries.mk fun n ↦
      if n % 2 = 0 then -(1 / 4 : ℂ) * ((1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ))
      else 0 := by
    rw [show luneHalfScaledPS = 1 + PowerSeries.X ^ 2 * (PowerSeries.C (-(1 / 4 : ℂ)) *
        PowerSeries.mk fun n ↦
          if n % 2 = 0 then (1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ) else 0) by
      simp only [luneHalfScaledPS, map_neg]; ring]
    congr 2; ext n; simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; split_ifs <;> ring
  exact hps ▸ h

private lemma luneHalfScaledPS_quad :
    luneHalfScaledPS ^ 2 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 = luneHalfScaledPS := by
  let A : PowerSeries ℂ := PowerSeries.mk fun n ↦
    if n % 2 = 0 then (1 / 4 : ℂ) ^ (n / 2) * (catalan (n / 2) : ℂ) else 0
  have hA := catalan_even_series_eq (1 / 4 : ℂ)
  change A = 1 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 * A ^ 2 at hA
  have hlhs : luneHalfScaledPS ^ 2 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 =
      luneHalfScaledPS + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 *
        (1 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 * A ^ 2 - A) := by
    change (1 - PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 * A) ^ 2 +
        PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 =
      (1 - PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 * A) +
        PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 *
          (1 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 * A ^ 2 - A)
    ring
  rw [hlhs, ← hA, sub_self, mul_zero, add_zero]

/-- The formal Laurent series `simplePoleLaurent cLuneHalf` satisfies the Joukowsky equation
`f + (1/4) f⁻¹ = q⁻¹`, verifying that it is the Laurent expansion at infinity of
`Φ_{C_{1/2}}⁻¹(w) = (w + √(w^2 - 1)) / 2`. -/
theorem simplePoleLaurent_cLuneHalf_joukowsky :
    LaurentSeries.simplePoleLaurent cLuneHalf +
        HahnSeries.C (1 / 4 : ℂ) * (LaurentSeries.simplePoleLaurent cLuneHalf)⁻¹ =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
  set f : ℂ⸨X⸩ := LaurentSeries.simplePoleLaurent cLuneHalf
  have hf_ne : f ≠ 0 := fun h ↦ by
    have hc := congrArg (fun g : ℂ⸨X⸩ ↦ g.coeff (-1)) h; simp [f] at hc
  have hsq : HahnSeries.single (2 : ℤ) (1 : ℂ) * f ^ 2 +
      HahnSeries.single (2 : ℤ) (1 / 4 : ℂ) = HahnSeries.single (1 : ℤ) (1 : ℂ) * f := by
    calc HahnSeries.single (2 : ℤ) (1 : ℂ) * f ^ 2 + HahnSeries.single (2 : ℤ) (1 / 4 : ℂ)
        = (HahnSeries.single (1 : ℤ) (1 : ℂ) * f) ^ 2 +
            ((PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 : PowerSeries ℂ) : ℂ⸨X⸩) := by
            rw [mul_pow, HahnSeries.single_pow, one_pow, show (2 : ℕ) • (1 : ℤ) = 2 by rfl]
            simp [HahnSeries.ofPowerSeries_X_pow]
      _ = ((luneHalfScaledPS ^ 2 + PowerSeries.C (1 / 4 : ℂ) * PowerSeries.X ^ 2 :
              PowerSeries ℂ) : ℂ⸨X⸩) := by rw [← luneHalfScaledPS_eq_single_mul]; simp
      _ = HahnSeries.single (1 : ℤ) (1 : ℂ) * f := by
            rw [luneHalfScaledPS_quad, luneHalfScaledPS_eq_single_mul]
  have hpoly : f ^ 2 + HahnSeries.C (1 / 4 : ℂ) = HahnSeries.single (-1 : ℤ) (1 : ℂ) * f := by
    simpa [mul_add, ← mul_assoc, HahnSeries.single_mul_single, ← HahnSeries.C_apply] using
      congrArg (HahnSeries.single (-2 : ℤ) (1 : ℂ) * ·) hsq
  calc f + HahnSeries.C (1 / 4 : ℂ) * f⁻¹
      = (f ^ 2 + HahnSeries.C (1 / 4 : ℂ)) * f⁻¹ := by
          rw [add_mul, sq, mul_assoc f f f⁻¹, mul_inv_cancel₀ hf_ne, mul_one]
    _ = HahnSeries.single (-1 : ℤ) (1 : ℂ) := by
          rw [hpoly, mul_assoc, mul_inv_cancel₀ hf_ne, mul_one]

/-- **§3.2.3 (`line 585`)**: for `l ∈ {0, 1}` (`l ≤ 1`), `faberPolyCircularLuneHalf n l`
equals `F_{2n+l}^{C_{1/2}}`, the `(2n + l)`-th Faber polynomial associated with `cLuneHalf`. -/
theorem faberPolyCircularLuneHalf_eq_faberPoly (n : ℕ) {l : ℕ} (hl : l ≤ 1) :
    faberPolyCircularLuneHalf n l = faberPolyOfCoeffs cLuneHalf (2 * n + l) := by
  rw [faberPolyOfCoeffs_def, eq_faberPoly_iff]
  intro j hj
  set f : ℂ⸨X⸩ := LaurentSeries.simplePoleLaurent cLuneHalf
  have hf_ne : f ≠ 0 := fun h ↦ by
    have hc := congrArg (fun g : ℂ⸨X⸩ ↦ g.coeff (-1)) h; simp [f] at hc
  have hunit : IsUnit luneHalfScaledPS := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [luneHalfScaledPS])
  set U : PowerSeries ℂ := Ring.inverse luneHalfScaledPS
  have hinv_f : f⁻¹ = HahnSeries.single (1 : ℤ) (1 : ℂ) * (U : ℂ⸨X⸩) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc f * (HahnSeries.single (1 : ℤ) (1 : ℂ) * (U : ℂ⸨X⸩))
        = (HahnSeries.single (1 : ℤ) (1 : ℂ) * f) * (U : ℂ⸨X⸩) := by ring
      _ = ((luneHalfScaledPS : ℂ⸨X⸩) * (U : ℂ⸨X⸩)) := by rw [luneHalfScaledPS_eq_single_mul]
      _ = ((luneHalfScaledPS * U : PowerSeries ℂ) : ℂ⸨X⸩) := by simp
      _ = 1 := by rw [Ring.mul_inverse_cancel luneHalfScaledPS hunit]; simp
  have hinv_pow_coeff : ∀ r : ℕ, 1 ≤ r → ((f⁻¹) ^ r).coeff j = 0 := fun r hr ↦ by
    have hpow :
        (f⁻¹) ^ r = HahnSeries.single (r : ℤ) (1 : ℂ) * ((U ^ r : PowerSeries ℂ) : ℂ⸨X⸩) := by
      rw [hinv_f, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]; simp
    rw [hpow, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, ite_eq_left (by omega)]
  set m : ℕ := 2 * n + l
  have hbin : (f + HahnSeries.C (1 / 4 : ℂ) * f⁻¹) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        HahnSeries.C (((Nat.choose m k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
          (f ^ (m - k) * (f⁻¹) ^ k) := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← map_pow, zpow_neg, zpow_natCast, one_div, ← inv_pow,
      ← map_natCast HahnSeries.C]
    calc HahnSeries.C ((4 : ℂ)⁻¹ ^ k) * (f⁻¹) ^ k * f ^ (m - k) * HahnSeries.C (m.choose k : ℂ)
        = (HahnSeries.C (m.choose k : ℂ) * HahnSeries.C ((4 : ℂ)⁻¹ ^ k)) *
            (f ^ (m - k) * (f⁻¹) ^ k) := by ring
      _ = HahnSeries.C (((Nat.choose m k : ℂ)) * (4 : ℂ)⁻¹ ^ k) *
            (f ^ (m - k) * (f⁻¹) ^ k) := by rw [← map_mul]
  have hpow_jouk : (f + HahnSeries.C (1 / 4 : ℂ) * f⁻¹) ^ m =
      HahnSeries.single (-(m : ℤ)) (1 : ℂ) := by
    rw [simplePoleLaurent_cLuneHalf_joukowsky, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      mul_neg_one]
  have hsplit : (∑ k ∈ Finset.range (m + 1),
        HahnSeries.C (((Nat.choose m k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
          (f ^ (m - k) * (f⁻¹) ^ k)) =
      (faberPolyCircularLuneHalf n l).eval₂ HahnSeries.C f +
        ∑ k ∈ Finset.Ico (n + 1) (m + 1),
          HahnSeries.C (((Nat.choose m k : ℂ)) * (4 : ℂ) ^ (-(k : ℤ))) *
            (f⁻¹) ^ (2 * k - m) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ m + 1)]
    congr 1
    · rw [faberPolyCircularLuneHalf_def, ← Polynomial.coe_eval₂RingHom, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
      congr 1; rw [show m - k = (m - 2 * k) + k by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hf_ne, one_pow, mul_one]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk; congr 1
      have hk1 : k = (m - k) + (2 * k - m) := by omega
      calc f ^ (m - k) * (f⁻¹) ^ k
          = f ^ (m - k) * (f⁻¹) ^ ((m - k) + (2 * k - m)) := by rw [← hk1]
        _ = (f * f⁻¹) ^ (m - k) * (f⁻¹) ^ (2 * k - m) := by rw [pow_add, ← mul_assoc, mul_pow]
        _ = (f⁻¹) ^ (2 * k - m) := by rw [mul_inv_cancel₀ hf_ne, one_pow, one_mul]
  have hsum_eq := eq_sub_of_add_eq (hsplit.symm.trans (hbin.symm.trans hpow_jouk))
  rw [hsum_eq, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_sum,
    Finset.sum_eq_zero fun k hk ↦ ?_, sub_zero]
  · split_ifs <;> rfl
  · rw [Finset.mem_Ico] at hk
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      hinv_pow_coeff (2 * k - m) (by omega), mul_zero]

end Papers.arxiv_2405_05067
