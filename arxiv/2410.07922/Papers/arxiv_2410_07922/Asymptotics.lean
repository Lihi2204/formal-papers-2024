module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.BinetFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Analysis and Dresden–Du Rounding for $k$-Generalized Fibonacci Numbers

Formalization of Section 5 of S. R. Mane (`arXiv:2410.07922v1`):
* Principal term `principalTerm` (eq. (5.1)) and `principalTerm_eq_add_one`.
* Dilworth–Mane Corollary 4 (`asympDelta`, `asympKappa`, `asympThreshold`, `asympThreshold_eq`,
  eqs. (5.2)–(5.5)) and relative bound `abs_fibSeq_sub_principalTerm_lt` /
  `norm_sum_secondary_lt`.
* Dresden–Du rounding: `abs_principalTerm_sub_fibSeq_lt_half` and
  `fibSeq_eq_floor_principalTerm_add_half` are proved in
  `Papers.arxiv_2410_07922.DresdenDuRounding` (which imports `Asymptotics`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07922

open Filter Polynomial
open scoped Topology

/-! ### 1. Principal asymptotic term and secondary Binet sum -/

section PrincipalTerm

/-- Principal asymptotic term $P_k(n) = \frac{\zeta_0 - 1}{(k+1)\zeta_0 - 2k} \zeta_0^{n-k+1}$
(eq. (5.1)). -/
@[expose] noncomputable def principalTerm (k : ℕ) (n : ℤ) : ℝ :=
  ((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) *
    principalRoot k ^ (n - (k : ℤ) + 1)

/-- Definitional unfolding of `principalTerm`. -/
theorem principalTerm_def (k : ℕ) (n : ℤ) :
    principalTerm k n = ((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) *
      principalRoot k ^ (n - (k : ℤ) + 1) := rfl

theorem principalRoot_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < principalRoot k :=
  (principalRoot_dominates hk ⟨1, by omega⟩ (by simp)).2.1

theorem k_add_one_mul_principalRoot_sub_two_k_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (k + 1 : ℝ) * principalRoot k - 2 * k := by
  have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
    (by linarith [(principalRoot_dm_bounds hk).1] : 2 - principalRoot k < 2 / ((k : ℝ) + 1))
  linarith

theorem principalRoot_pow_k_mul_two_sub {k : ℕ} (hk : 2 ≤ k) :
    principalRoot k ^ k * (2 - principalRoot k) = 1 := by
  have hB := isRoot_principalRoot_trinomialPoly hk
  rw [Polynomial.IsRoot.def, trinomialPoly_def] at hB
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hB
  rw [pow_succ] at hB; linear_combination -hB

/-- For $k \ge 2$ and $n \in \mathbb{Z}$, the principal term is strictly positive. -/
theorem principalTerm_pos {k : ℕ} (hk : 2 ≤ k) (n : ℤ) : 0 < principalTerm k n :=
  mul_pos (div_pos (sub_pos.mpr (principalRoot_gt_one hk))
    (k_add_one_mul_principalRoot_sub_two_k_pos hk))
    (zpow_pos (by linarith [principalRoot_gt_one hk]) _)

/-- Alternative form of eq. (5.1) using $\zeta_0^{-k} = 2 - \zeta_0$ ($k \ge 2$,
$n \in \mathbb{Z}$). -/
theorem principalTerm_eq_add_one {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    principalTerm k n = ((2 - principalRoot k) * (principalRoot k - 1) /
      ((k + 1 : ℝ) * principalRoot k - 2 * k)) * principalRoot k ^ (n + 1) := by
  have hne : principalRoot k ≠ 0 := by linarith [principalRoot_gt_one hk]
  have hinv : principalRoot k ^ (-(k : ℤ)) = 2 - principalRoot k := by
    rw [zpow_neg, zpow_natCast]
    exact inv_eq_of_mul_eq_one_right (principalRoot_pow_k_mul_two_sub hk)
  rw [principalTerm_def, show n - (k : ℤ) + 1 = (n + 1) + (-(k : ℤ)) by ring,
    zpow_add₀ hne, hinv]; ring

/-- Identification of `(principalTerm k n : ℂ)` with the $j = 0$ summand of the Binet formula. -/
theorem principalTerm_ofReal_eq_binetCoeff {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (principalTerm k n : ℂ) = binetCoeff k ⟨0, by omega⟩ * fibRoot k ⟨0, by omega⟩ ^ n := by
  have hne : (principalRoot k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [principalRoot_gt_one hk])
  have hden_c : ((k + 1 : ℂ) * (principalRoot k : ℂ) - 2 * (k : ℂ)) ≠ 0 := by
    exact_mod_cast (k_add_one_mul_principalRoot_sub_two_k_pos hk).ne'
  rw [principalTerm_def, binetCoeff_zero_eq_ofReal (by omega : 1 ≤ k), fibRoot_zero (by omega)]
  push_cast
  rw [← zpow_natCast (principalRoot k : ℂ) (k - 1),
    ← (show n - ((k - 1 : ℕ) : ℤ) = n - (k : ℤ) + 1 by omega), zpow_sub₀ hne]
  field_simp [zpow_ne_zero ((k - 1 : ℕ) : ℤ) hne, hden_c]

theorem map_fibSeq {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k : ℕ} (hk : 0 < k) (n : ℕ) : f (fibSeq k R n) = fibSeq k S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n (k - 1) with hlt | rfl | hgt
    · rw [fibSeq_eq_zero_of_lt R hlt, fibSeq_eq_zero_of_lt S hlt, map_zero]
    · rw [fibSeq_sub_one hk R, fibSeq_sub_one hk S, map_one]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
      rw [fibSeq_add_order hk R m, fibSeq_add_order hk S m, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ih (m + i) (by omega)

/-- Complex difference between `fibSeq k ℝ n` and `principalTerm k n` equals the sum of all
secondary Binet terms (`j ≠ 0`). -/
theorem fibSeq_sub_principalTerm_eq_sum {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((fibSeq k ℝ n - principalTerm k n : ℝ) : ℂ) =
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, binetCoeff k j * fibRoot k j ^ n := by
  have hcast : ((fibSeq k ℝ n : ℝ) : ℂ) = fibSeq k ℂ n :=
    map_fibSeq (algebraMap ℝ ℂ) (by omega : 0 < k) n
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ binetCoeff k j * fibRoot k j ^ n) (Finset.mem_univ ⟨0, by omega⟩)).symm
  have hprin := principalTerm_ofReal_eq_binetCoeff hk n; rw [zpow_natCast] at hprin
  rw [Complex.ofReal_sub, hcast, fibSeq_eq_sum_binetCoeff hk n, hsplit, hprin, add_sub_cancel_left]

/-- Equality between `|fibSeq k ℝ n - principalTerm k n|` and the norm of the secondary Binet
sum for $k \ge 2$ and $n \in \mathbb{N}$. -/
theorem abs_fibSeq_sub_principalTerm_eq_norm_sum {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    |fibSeq k ℝ n - principalTerm k n| =
      ‖∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, binetCoeff k j * fibRoot k j ^ n‖ := by
  rw [← fibSeq_sub_principalTerm_eq_sum hk n, Complex.norm_real, Real.norm_eq_abs]

end PrincipalTerm

/-! ### 2. Dilworth–Mane Corollary 4 error parameters and asymptotic bound -/

section AsymptoticBounds

/-- Relative error decay parameter $\delta$ (eq. (5.4) of `arXiv:2410.07922v1`). -/
@[expose] noncomputable def asympDelta (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-(1 / (k : ℝ))) * (1 + 1 / ((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ)) -
    Real.sqrt (1 + 1 / ((2 : ℝ) ^ (2 * ((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) ^ 2) +
      Real.cos (2 * Real.pi / (k : ℝ)) / ((2 : ℝ) ^ (1 / (k : ℝ)) * (k : ℝ))))

/-- Definitional unfolding of `asympDelta`. -/
theorem asympDelta_def (k : ℕ) :
    asympDelta k = ((k : ℝ) + 1) ^ (-(1 / (k : ℝ))) *
      (1 + 1 / ((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ)) -
        Real.sqrt (1 + 1 / ((2 : ℝ) ^ (2 * ((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) ^ 2) +
          Real.cos (2 * Real.pi / (k : ℝ)) / ((2 : ℝ) ^ (1 / (k : ℝ)) * (k : ℝ)))) := rfl

/-- Contraction rate $\kappa = \min\{(k + 1) / (2k),\, 1 - \delta\}$ (eq. (5.3)). -/
@[expose] noncomputable def asympKappa (k : ℕ) : ℝ :=
  min (((k : ℝ) + 1) / (2 * (k : ℝ))) (1 - asympDelta k)

/-- Definitional unfolding of `asympKappa`. -/
theorem asympKappa_def (k : ℕ) :
    asympKappa k = min (((k : ℝ) + 1) / (2 * (k : ℝ))) (1 - asympDelta k) := rfl

/-- Threshold index $N(k, \varepsilon) = k + \frac{\ln(\varepsilon / (k - 1))}{\ln \kappa}$
(eqs. (5.2) and (5.5)). -/
@[expose] noncomputable def asympThreshold (k : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) + Real.log (ε / ((k : ℝ) - 1)) / Real.log (asympKappa k)

/-- Definitional unfolding of `asympThreshold`. -/
theorem asympThreshold_def (k : ℕ) (ε : ℝ) :
    asympThreshold k ε =
      (k : ℝ) + Real.log (ε / ((k : ℝ) - 1)) / Real.log (asympKappa k) := rfl

private lemma asympDelta_bounds_aux {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ asympDelta k ∧ asympDelta k ≤
      1 / (((k : ℝ) + 1) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ)) * (k : ℝ)) := by
  rw [asympDelta_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := 2 * Real.pi / (k : ℝ)
  set c : ℝ := 1 / ((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ))
  set a : ℝ := 1 / ((2 : ℝ) ^ (1 / (k : ℝ)) * (k : ℝ))
  have ha_eq : a = 2 * c := by
    have h2r : (2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) = 2 * (2 : ℝ) ^ (1 / (k : ℝ)) := by
      rw [show ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) by field_simp [hk_ne],
        Real.rpow_add zero_lt_two, Real.rpow_one]
    dsimp [a, c]; rw [h2r]; field_simp [(Real.rpow_pos_of_pos zero_lt_two _).ne', hk_ne]
  have hrad_eq : 1 + 1 / ((2 : ℝ) ^ (2 * ((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) ^ 2) +
      Real.cos θ / ((2 : ℝ) ^ (1 / (k : ℝ)) * (k : ℝ)) = 1 + c ^ 2 + Real.cos θ * a := by
    have h2r2 : (2 : ℝ) ^ (2 * ((k : ℝ) + 1) / (k : ℝ)) =
        ((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ))) ^ 2 := by
      rw [show 2 * ((k : ℝ) + 1) / (k : ℝ) = (((k : ℝ) + 1) / (k : ℝ)) * 2 by ring,
        Real.rpow_mul zero_le_two, Real.rpow_two]
    dsimp [c, a]; rw [h2r2]; ring
  have hsqrt_le : Real.sqrt (1 + c ^ 2 + Real.cos θ * a) ≤ 1 + c := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [ha_eq, mul_le_of_le_one_left (by positivity : 0 ≤ a) (Real.cos_le_one θ)]
  have hsqrt_ge : 1 - c ≤ Real.sqrt (1 + c ^ 2 + Real.cos θ * a) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [ha_eq, Real.neg_one_le_cos θ, show (0 : ℝ) ≤ a by positivity]
  have hk1_pos := Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ) + 1) (-(1 / (k : ℝ)))
  rw [hrad_eq]
  refine ⟨mul_nonneg hk1_pos.le (sub_nonneg.mpr hsqrt_le),
    (mul_le_mul_of_nonneg_left (by linarith [ha_eq, hsqrt_ge] :
      1 + c - Real.sqrt (1 + c ^ 2 + Real.cos θ * a) ≤ a) hk1_pos.le).trans_eq ?_⟩
  dsimp [a]; rw [Real.rpow_neg (by positivity)]; ring

/-- Nonnegativity $\delta \ge 0$ of `asympDelta` for $k \ge 2$. -/
theorem asympDelta_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ asympDelta k :=
  (asympDelta_bounds_aux hk).1

/-- Inequality $\frac{k+1}{2k} \le 1 - \delta$ for all $k \ge 2$ (eq. (5.3)). -/
theorem kappa_le_one_sub_asympDelta {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 - asympDelta k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : asympDelta k ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) by
    have : 1 - ((k : ℝ) + 1) / (2 * (k : ℝ)) = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']; ring
    linarith
  refine (asympDelta_bounds_aux hk).2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  suffices hmul : 2 ≤ ((k : ℝ) - 1) * (((k : ℝ) + 1) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ))) by
    nlinarith only [hmul, hk_pos]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hsq : (((3 : ℝ) ^ (1 / (2 : ℝ)) * (2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2) = 6 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hle := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (by positivity : 0 ≤ (3 : ℝ) ^ (1 / (2 : ℝ)) * (2 : ℝ) ^ (1 / (2 : ℝ)))
      (by rw [hsq]; norm_num : (2 : ℝ) ^ 2 ≤ _)
    norm_num; exact hle
  · have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / (k : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (k : ℝ)) := Real.one_le_rpow one_le_two (by positivity)
    nlinarith only [hk3', mul_le_mul h1 h2 zero_le_one (by positivity)]

/-- Simplification $\kappa = \frac{k + 1}{2k}$ for every $k \ge 2$ (eqs. (5.3)–(5.5)). -/
theorem asympKappa_eq {k : ℕ} (hk : 2 ≤ k) :
    asympKappa k = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
  rw [asympKappa_def]; exact min_eq_left (kappa_le_one_sub_asympDelta hk)

/-- Explicit threshold formula
$N(k, \varepsilon) = k + \frac{\ln(\varepsilon / (k - 1))}{\ln((k + 1) / (2k))}$
for $k \ge 2$ (eq. (5.5) of `arXiv:2410.07922v1`). -/
theorem asympThreshold_eq {k : ℕ} (hk : 2 ≤ k) (ε : ℝ) :
    asympThreshold k ε =
      (k : ℝ) + Real.log (ε / ((k : ℝ) - 1)) / Real.log (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
  rw [asympThreshold_def, asympKappa_eq hk]

/-- Limit $\lim_{k \to \infty} \delta(k) = 0$ (Section 5 of `arXiv:2410.07922v1`). -/
theorem tendsto_asympDelta_zero : Tendsto asympDelta atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (nhds 0))
    (eventually_atTop.mpr ⟨2, fun _ hk ↦ asympDelta_nonneg hk⟩)
    (eventually_atTop.mpr ⟨2, fun k hk ↦ (asympDelta_bounds_aux hk).2.trans ?_⟩)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (k : ℝ)) := Real.one_le_rpow one_le_two (by positivity)
  exact one_div_le_one_div_of_le hk_pos
    (by nlinarith only [hk_pos, mul_le_mul h1 h2 zero_le_one (by positivity)])

theorem norm_sub_one_sq_lt_two_mul {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : (j : ℕ) ≠ 0) :
    ‖fibRoot k j - 1‖ ^ 2 < 2 * (1 - (fibRoot k j).re) := by
  have hsq : (fibRoot k j).re ^ 2 + (fibRoot k j).im ^ 2 = ‖fibRoot k j‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  have h1 : ‖fibRoot k j - 1‖ ^ 2 = ((fibRoot k j).re - 1) ^ 2 + (fibRoot k j).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  nlinarith only [hsq, h1, (principalRoot_dominates hk j hj).1, norm_nonneg (fibRoot k j)]

private lemma norm_deriv_sq_eq (k : ℕ) (ζ : ℂ) :
    ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 =
      (2 * (k : ℝ) - ((k : ℝ) + 1) * ζ.re) ^ 2 + (((k : ℝ) + 1) * ζ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_sub_one_div_deriv_lt {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : (j : ℕ) ≠ 0) :
    ‖fibRoot k j - 1‖ / ‖(k + 1 : ℂ) * fibRoot k j - 2 * k‖ <
      1 / Real.sqrt (2 * ((k : ℝ) - 1) * ((k : ℝ) + 1)) := by
  set ζ : ℂ := fibRoot k j
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < 2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) := by nlinarith only [hk_ge]
  have hden_sq_ge : (2 * (k : ℝ) - ((k : ℝ) + 1) * ζ.re) ^ 2 ≤ ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 := by
    rw [norm_deriv_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hid : (2 * (k : ℝ) - ((k : ℝ) + 1) * ζ.re) ^ 2 -
      2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) * (2 - 2 * ζ.re) = (((k : ℝ) + 1) * ζ.re - 2) ^ 2 := by
    ring
  have hmul_sq_lt : (Real.sqrt (2 * ((k : ℝ) - 1) * ((k : ℝ) + 1)) * ‖ζ - 1‖) ^ 2 <
      ‖(k + 1 : ℂ) * ζ - 2 * k‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_pos.le]
    nlinarith only [norm_sub_one_sq_lt_two_mul hk hj, hden_sq_ge, hid, hc_pos,
      sq_nonneg (((k : ℝ) + 1) * ζ.re - 2)]
  have hmul_lt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hmul_sq_lt
  rw [div_lt_div_iff₀ (norm_pos_iff.mpr (k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j))
    (Real.sqrt_pos.mpr hc_pos)]; linarith

private lemma inv_sqrt_lt_principalTerm_self {k : ℕ} (hk : 2 ≤ k) :
    1 / Real.sqrt (2 * ((k : ℝ) - 1) * ((k : ℝ) + 1)) < principalTerm k k := by
  have hpt_eq : principalTerm k k =
      ((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) * principalRoot k := by
    rw [principalTerm_def, show (k : ℤ) - (k : ℤ) + 1 = 1 by ring, zpow_one]
  have hden_pos := k_add_one_mul_principalRoot_sub_two_k_pos hk
  have hden_lt2 : (k + 1 : ℝ) * principalRoot k - 2 * k < 2 := by
    nlinarith only [(principalRoot_wolfram_bounds hk).2, show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  rw [hpt_eq]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hb := principalRoot_bounds (le_refl 2); norm_num at hb
    have hpt_gt : (3 / 5 : ℝ) < ((principalRoot 2 - 1) /
        (((2 : ℕ) + 1 : ℝ) * principalRoot 2 - 2 * ((2 : ℕ) : ℝ))) * principalRoot 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; norm_num; nlinarith only [hb]
    have hdiv_lt : 1 / Real.sqrt (2 * ((2 : ℝ) - 1) * ((2 : ℝ) + 1)) < 1 / 2 :=
      one_div_lt_one_div_of_lt zero_lt_two
        (Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 2 * ((2 : ℝ) - 1) * ((2 : ℝ) + 1)))
    norm_num at hdiv_lt ⊢; linarith
  · have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (k - 1) from Nat.pow_le_pow_right (by omega) (by omega))
    have hlo : (7 / 4 : ℝ) < principalRoot k := by
      linarith [(principalRoot_bounds hk).1,
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hpow4]
    have hpt_gt : (21 / 32 : ℝ) <
        ((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) * principalRoot k := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]; nlinarith only [hlo, hden_lt2]
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (2 * ((k : ℝ) - 1) * ((k : ℝ) + 1)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hk3'])
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hsqrt_ge]

theorem two_mul_le_two_pow : ∀ r : ℕ, 2 * r ≤ 2 ^ r
  | 0 => by norm_num
  | 1 => by norm_num
  | m + 2 => by have := two_mul_le_two_pow (m + 1); rw [pow_succ']; omega

theorem k_add_one_le_two_pow_sub_one {k : ℕ} (hk : 3 ≤ k) : k + 1 ≤ 2 ^ (k - 1) := by
  have := two_mul_le_two_pow (k - 1); omega

theorem half_lt_principalTerm_sub_one_lt_one {k : ℕ} (hk : 2 ≤ k) :
    1 / 2 < principalTerm k ((k - 1 : ℕ) : ℤ) ∧ principalTerm k ((k - 1 : ℕ) : ℤ) < 1 := by
  have hpt_eq : principalTerm k ((k - 1 : ℕ) : ℤ) =
      (principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k) := by
    rw [principalTerm_def, show ((k - 1 : ℕ) : ℤ) - (k : ℤ) + 1 = 0 by omega, zpow_zero, mul_one]
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos := k_add_one_mul_principalRoot_sub_two_k_pos hk
  have hlo_diff : (k + 1 : ℝ) * principalRoot k - 2 * k < 2 * (principalRoot k - 1) := by
    nlinarith only [(principalRoot_wolfram_bounds hk).2, hk_ge]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpow_le : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num
    · exact_mod_cast (by have := k_add_one_le_two_pow_sub_one hk3; omega : k ≤ 2 ^ (k - 1))
  have hlo : (2 * (k : ℝ) - 1) / (k : ℝ) < principalRoot k := by
    rw [show (2 * (k : ℝ) - 1) / (k : ℝ) = 2 - 1 / (k : ℝ) by field_simp [hk_pos.ne']]
    linarith [(principalRoot_bounds hk).1, one_div_le_one_div_of_le hk_pos hpow_le]
  have hmul_gt := (div_lt_iff₀ hk_pos).mp hlo
  rw [hpt_eq, lt_div_iff₀ hden_pos, div_lt_one hden_pos]; exact ⟨by linarith, by linarith⟩

theorem binetCoeff_mul_nat_pow {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (n : ℕ) :
    binetCoeff k j * fibRoot k j ^ n =
      ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1) := by
  have hz_ne := fibRoot_ne_zero hk j
  rw [binetCoeff_def, ← zpow_natCast (fibRoot k j) n, ← zpow_natCast (fibRoot k j) (k - 1),
    ← (show (n : ℤ) - ((k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) + 1 by omega), zpow_sub₀ hz_ne]
  field_simp [zpow_ne_zero ((k - 1 : ℕ) : ℤ) hz_ne, k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j]

private lemma norm_secondary_term_le_of_ge {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : (j : ℕ) ≠ 0)
    {n : ℕ} (hn : k ≤ n) :
    ‖binetCoeff k j * fibRoot k j ^ n‖ < principalTerm k n * (asympKappa k) ^ (n - k) := by
  have hterm : binetCoeff k j * fibRoot k j ^ n =
      ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j * fibRoot k j ^ (n - k) := by
    rw [binetCoeff_mul_nat_pow hk j n,
      show (n : ℤ) - (k : ℤ) + 1 = ((1 + (n - k) : ℕ) : ℤ) by omega,
      zpow_natCast, pow_add, pow_one]; ring
  have hpt_split : principalTerm k n = principalTerm k k * principalRoot k ^ (n - k) := by
    rw [principalTerm_def, principalTerm_def, show (k : ℤ) - (k : ℤ) + 1 = 1 by ring,
      show (n : ℤ) - (k : ℤ) + 1 = ((1 + (n - k) : ℕ) : ℤ) by omega,
      zpow_one, zpow_natCast, pow_add, pow_one]; ring
  rw [hterm, norm_mul, norm_mul, norm_div, norm_pow]
  have hnorm_lt1 := (principalRoot_dominates hk j hj).1
  have hprod1 : ‖fibRoot k j - 1‖ / ‖(k + 1 : ℂ) * fibRoot k j - 2 * k‖ * ‖fibRoot k j‖ <
      principalTerm k k := lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hnorm_lt1.le)
    ((norm_sub_one_div_deriv_lt hk hj).trans (inv_sqrt_lt_principalTerm_self hk))
  have hζ0_pos : 0 < principalRoot k := by linarith [principalRoot_gt_one hk]
  have hratio_le : ‖fibRoot k j‖ / principalRoot k ≤ asympKappa k := by
    have hdm : 2 * (k : ℝ) / ((k : ℝ) + 1) < principalRoot k := by
      rw [show 2 * (k : ℝ) / ((k : ℝ) + 1) = 2 - 2 / ((k : ℝ) + 1) by
        field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1).ne']; ring]
      exact (principalRoot_dm_bounds hk).1
    have hmul_gt : 2 * (k : ℝ) < ((k : ℝ) + 1) * principalRoot k :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hdm |>.trans_eq (mul_comm _ _)
    rw [asympKappa_eq hk, div_le_div_iff₀ hζ0_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hnorm_lt1.le (by positivity : 0 ≤ 2 * (k : ℝ))]
  have hpow_le : ‖fibRoot k j‖ ^ (n - k) ≤ principalRoot k ^ (n - k) * asympKappa k ^ (n - k) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hζ0_pos).mp hratio_le) _
  rw [hpt_split]
  linarith [mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hprod1 hpow_le (by positivity)
    (by rw [asympKappa_eq hk]; positivity : 0 < principalRoot k ^ (n - k) * asympKappa k ^ (n - k))]

private lemma asympKappa_pow_le_of_threshold {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : asympThreshold k ε ≤ (n : ℝ)) :
    (k ≤ n ∧ asympKappa k ^ (n - k) ≤ ε / ((k : ℝ) - 1)) ∨ (n < k ∧ 1 < ε) := by
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hκ_pos : 0 < asympKappa k := by rw [asympKappa_eq hk]; positivity
  have hκ_lt1 : asympKappa k < 1 := by rw [asympKappa_eq hk, div_lt_one (by positivity)]; linarith
  have hlog_neg := Real.log_neg hκ_pos hκ_lt1
  have hr_pos : 0 < ε / ((k : ℝ) - 1) := div_pos hε (by linarith)
  have hdiv_le : Real.log (ε / ((k : ℝ) - 1)) / Real.log (asympKappa k) ≤ (n : ℝ) - (k : ℝ) := by
    rw [asympThreshold_def] at hn; linarith
  by_cases hkn : k ≤ n
  · left; refine ⟨hkn, ?_⟩
    have hmul_le : ((n - k : ℕ) : ℝ) * Real.log (asympKappa k) ≤ Real.log (ε / ((k : ℝ) - 1)) := by
      rw [Nat.cast_sub hkn]; exact (div_le_iff_of_neg hlog_neg).mp hdiv_le
    rw [← Real.log_pow] at hmul_le
    exact (Real.log_le_log_iff (pow_pos hκ_pos _) hr_pos).mp hmul_le
  · right; have hnk : n < k := Nat.lt_of_not_le hkn; refine ⟨hnk, ?_⟩
    have hdiv_neg := lt_of_le_of_lt hdiv_le (sub_neg.mpr (by exact_mod_cast hnk))
    have hlog_pos : 0 < Real.log (ε / ((k : ℝ) - 1)) := by
      by_contra hle; push Not at hle; linarith [div_nonneg_of_nonpos hle hlog_neg.le]
    linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) - 1)).mp
      ((Real.log_pos_iff hr_pos.le).mp hlog_pos)]

theorem norm_sum_secondary_lt_of_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {B : ℝ}
    (hB : ∀ j : Fin k, (j : ℕ) ≠ 0 → ‖binetCoeff k j * fibRoot k j ^ n‖ < B) :
    ‖∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, binetCoeff k j * fibRoot k j ^ n‖ <
      ((k : ℝ) - 1) * B := by
  have hne : (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne
    (f := fun j ↦ ‖binetCoeff k j * fibRoot k j ^ n‖) (g := fun _ ↦ B) fun j hj ↦
    hB j fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
  refine (norm_sum_le _ _).trans_lt (hsum_lt.trans_eq ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

/-- Complex secondary Binet sum bound for Dilworth–Mane Corollary 4: for $k \ge 2$,
$\varepsilon > 0$, and $n \ge N(k, \varepsilon)$,
$\left\|\sum_{j=1}^{k-1} c_j \zeta_j^n\right\| < \varepsilon |P_k(n)|$. -/
theorem norm_sum_secondary_lt {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : asympThreshold k ε ≤ (n : ℝ)) :
    ‖∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, binetCoeff k j * fibRoot k j ^ n‖ <
      ε * |principalTerm k n| := by
  have hpt_pos := principalTerm_pos hk n; rw [abs_of_pos hpt_pos]
  rcases asympKappa_pow_le_of_threshold hk hε hn with ⟨hkn, hκ_pow⟩ | ⟨hnk, hε1⟩
  · have hk_sub_ne : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
    have hbd := norm_sum_secondary_lt_of_bound hk n
        (B := (ε / ((k : ℝ) - 1)) * principalTerm k n) fun j hj0 ↦ by
      refine (norm_secondary_term_le_of_ge hk hj0 hkn).trans_le ?_
      rw [mul_comm (ε / ((k : ℝ) - 1))]; exact mul_le_mul_of_nonneg_left hκ_pow hpt_pos.le
    refine hbd.trans_eq ?_; field_simp [hk_sub_ne]
  · rw [← abs_fibSeq_sub_principalTerm_eq_norm_sum hk n]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hnk) with hlt | rfl
    · rw [fibSeq_eq_zero_of_lt ℝ hlt, zero_sub, abs_neg, abs_of_pos hpt_pos]
      exact lt_mul_of_one_lt_left hpt_pos hε1
    · rw [fibSeq_sub_one (by omega : 0 < k) ℝ]
      obtain ⟨hlo, hhi⟩ := half_lt_principalTerm_sub_one_lt_one hk
      have hdiff_lt : |1 - principalTerm k ((k - 1 : ℕ) : ℤ)| <
          principalTerm k ((k - 1 : ℕ) : ℤ) := by rw [abs_of_pos (by linarith)]; linarith
      exact hdiff_lt.trans (lt_mul_of_one_lt_left hpt_pos hε1)

/-- Dilworth–Mane Corollary 4 relative asymptotic error bound (eqs. (5.2)–(5.5) of
`arXiv:2410.07922v1`): $|F_k(n) - P_k(n)| < \varepsilon |P_k(n)|$ for $n \ge N(k, \varepsilon)$. -/
theorem abs_fibSeq_sub_principalTerm_lt {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : asympThreshold k ε ≤ (n : ℝ)) :
    |fibSeq k ℝ n - principalTerm k n| < ε * |principalTerm k n| := by
  rw [abs_fibSeq_sub_principalTerm_eq_norm_sum hk n]; exact norm_sum_secondary_lt hk hε hn

/-- Ratio limit $\lim_{n \to \infty} \frac{F_k(n)}{\zeta_0^n} =
\frac{\zeta_0 - 1}{(k + 1)\zeta_0 - 2k} \, \zeta_0^{-(k - 1)}$ for every $k \ge 2$
(Section 5 of `arXiv:2410.07922v1`). -/
theorem tendsto_fibSeq_div_principalRoot_pow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ fibSeq k ℝ n / principalRoot k ^ n) atTop
      (nhds (((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) *
        principalRoot k ^ (-(k : ℤ) + 1))) := by
  set c : ℝ := ((principalRoot k - 1) / ((k + 1 : ℝ) * principalRoot k - 2 * k)) *
    principalRoot k ^ (-(k : ℤ) + 1)
  have hgt1 := principalRoot_gt_one hk
  have hpt_eq : ∀ n : ℕ, principalTerm k n = c * principalRoot k ^ n := fun n ↦ by
    rw [principalTerm_def, show (n : ℤ) - (k : ℤ) + 1 = (-(k : ℤ) + 1) + (n : ℤ) by ring,
      zpow_add₀ (by linarith), zpow_natCast]
    dsimp [c]
    ring
  have hratio_eq : ∀ n : ℕ,
      fibSeq k ℝ n / principalRoot k ^ n - c =
        (fibSeq k ℝ n - principalTerm k n) / principalRoot k ^ n := fun n ↦ by
    rw [hpt_eq n]
    have hpow_ne : principalRoot k ^ n ≠ 0 := pow_ne_zero n (by linarith)
    field_simp [hpow_ne]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc_pos : 0 < c := mul_pos (div_pos (sub_pos.mpr hgt1)
    (k_add_one_mul_principalRoot_sub_two_k_pos hk)) (zpow_pos (by linarith) _)
  set δ : ℝ := ε / c
  have hδ_pos : 0 < δ := div_pos hε hc_pos
  obtain ⟨N, hN⟩ := exists_nat_ge (asympThreshold k δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow_pos : 0 < principalRoot k ^ n := pow_pos (by linarith) n
  rw [Real.dist_eq, hratio_eq n, abs_div, abs_of_pos hpow_pos]
  have hbd := abs_fibSeq_sub_principalTerm_lt hk hδ_pos (hN.trans (Nat.cast_le.mpr hn))
  rw [hpt_eq n, abs_of_pos (mul_pos hc_pos hpow_pos)] at hbd
  rw [div_lt_iff₀ hpow_pos, hpt_eq n]
  calc
    |fibSeq k ℝ n - c * principalRoot k ^ n|
      < δ * (c * principalRoot k ^ n) := hbd
    _ = ε * principalRoot k ^ n := by dsimp [δ]; field_simp [hc_pos.ne']

end AsymptoticBounds

end Papers.arxiv_2410_07922
