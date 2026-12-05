module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Hypergeometric `₂F₂` Series and Bessel Cauchy Products

This module defines the `₂F₂` generalized hypergeometric function via
`Hypergeometric.generalized`, proves its term-by-term derivative formula, and derives the Cauchy
product expansions of `((2 / u) I_1(u))^2` and `((2 / u) J_1(u))^2` used for the Gaussian
massless heat kernel in Section 4.1 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of
fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard Lean axioms.

## Main definitions and results

* `pFq_2F2`, `pFq_2F2_def`, `pFq_2F2_apply`, `pFq_2F2_zero`, `pFq_2F2_eq_tsum`: the `₂F₂`
  hypergeometric series on `ℝ`.
* `eval_ascPochhammer_pos`, `summable_pFq_2F2_coeff`, `hasDerivAt_pFq_2F2`: positivity, absolute
  summability, and term-by-term differentiation of `₂F₂`.
* `hasSum_two_div_mul_besselI_one_sq`, `hasSum_two_div_mul_besselJ_one_sq`,
  `pFq_2F2_half_three_half_coeff`: Cauchy product series for `((2 / u) I_1(u))^2` and
  `((2 / u) J_1(u))^2` and coefficient matching for `₂F₂(1/2, 3/2; 2, 3; 4 z)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter

/-! ## `₂F₂` Hypergeometric Series and Bessel Cauchy Products -/

/-- Generalized hypergeometric function `₂F₂(a₁, a₂; b₁, b₂; z)` on `ℝ`, defined via canonical
`Hypergeometric.generalized ![a₁, a₂] ![b₁, b₂] z`. -/
def pFq_2F2 (a₁ a₂ b₁ b₂ z : ℝ) : ℝ :=
  Hypergeometric.generalized ![a₁, a₂] ![b₁, b₂] z

/-- Unapplied definitional equation for `pFq_2F2`. -/
theorem pFq_2F2_def :
    pFq_2F2 = fun (a₁ a₂ b₁ b₂ z : ℝ) ↦ Hypergeometric.generalized ![a₁, a₂] ![b₁, b₂] z := by
  rfl

@[simp]
theorem pFq_2F2_apply (a₁ a₂ b₁ b₂ z : ℝ) :
    pFq_2F2 a₁ a₂ b₁ b₂ z = Hypergeometric.generalized ![a₁, a₂] ![b₁, b₂] z := by
  rfl

theorem pFq_2F2_zero (a₁ a₂ b₁ b₂ : ℝ) : pFq_2F2 a₁ a₂ b₁ b₂ 0 = 1 := by
  rw [pFq_2F2_apply, Hypergeometric.generalized_zero]

theorem pFq_2F2_eq_tsum (a₁ a₂ b₁ b₂ z : ℝ) :
    pFq_2F2 a₁ a₂ b₁ b₂ z =
      ∑' n : ℕ,
        (((ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ n).eval a₂) * z ^ n) /
          ((n.factorial : ℝ) *
            ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂)) := by
  rw [pFq_2F2_apply, Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp

/-- Positivity of `(ascPochhammer ℝ n).eval b` for `0 < b`. -/
theorem eval_ascPochhammer_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private theorem eval_ascPochhammer_ge_factorial {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    have hstep : ((n + 1 : ℕ) : ℝ) ≤ b + (n : ℝ) := by push_cast; linarith
    calc ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
        ≤ (b + (n : ℝ)) * (ascPochhammer ℝ n).eval b :=
          mul_le_mul hstep ih (by positivity) (by positivity)
      _ = (ascPochhammer ℝ n).eval b * (b + (n : ℝ)) := mul_comm _ _

/-- Absolute summability of the `₂F₂(a₁, a₂; b₁, b₂; R)` series coefficients for `0 < b₁, b₂`. -/
theorem summable_pFq_2F2_coeff {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (a₁ a₂ R : ℝ) :
    Summable fun n : ℕ ↦
      |(ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ n).eval a₂| * R ^ n /
        ((n.factorial : ℝ) *
          ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂)) := by
  let M : ℕ := Nat.ceil (max |a₁| |a₂|) + 1
  have hM1 : |a₁| ≤ M := (le_max_left _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hM2 : |a₂| ≤ M := (le_max_right _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have poch_le : ∀ (a : ℝ), |a| ≤ M → ∀ n : ℕ,
      |(ascPochhammer ℝ n).eval a| ≤ ((n + M).factorial : ℝ) := fun a ha n ↦ by
    induction n with
    | zero =>
      simp only [ascPochhammer_zero, Polynomial.eval_one, abs_one, zero_add]
      exact_mod_cast Nat.factorial_pos M
    | succ n ih =>
      rw [ascPochhammer_succ_eval, abs_mul]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have habs : |a + (n : ℝ)| ≤ ((n + 1 + M : ℕ) : ℝ) := by
        calc |a + (n : ℝ)| ≤ |a| + |(n : ℝ)| := abs_add_le _ _
          _ = |a| + (n : ℝ) := by rw [abs_of_nonneg hn0]
          _ ≤ (M : ℝ) + (n : ℝ) + 1 := by linarith
          _ = ((n + 1 + M : ℕ) : ℝ) := by push_cast; ring
      calc |(ascPochhammer ℝ n).eval a| * |a + (n : ℝ)|
          ≤ ((n + M).factorial : ℝ) * ((n + 1 + M : ℕ) : ℝ) :=
            mul_le_mul ih habs (abs_nonneg _) (by positivity)
        _ = ((n + 1 + M).factorial : ℝ) := by
            rw [show n + 1 + M = (n + M) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
            ring
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦
      ((M.factorial : ℝ) ^ 2 * (4 : ℝ) ^ M / (b₁ * b₂)) *
        ((16 * |R|) ^ n / (n.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial (16 * |R|)).mul_left _
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hpb1 : b₁ * (m.factorial : ℝ) ≤ (ascPochhammer ℝ (m + 1)).eval b₁ := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact mul_le_mul_of_nonneg_left (eval_ascPochhammer_ge_factorial (by linarith) m) hb₁.le
    have hpb2 : b₂ * (m.factorial : ℝ) ≤ (ascPochhammer ℝ (m + 1)).eval b₂ := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact mul_le_mul_of_nonneg_left (eval_ascPochhammer_ge_factorial (by linarith) m) hb₂.le
    have hchoose : ∀ k : ℕ, ((k + M).factorial : ℝ) ≤
        (M.factorial : ℝ) * (k.factorial : ℝ) * (2 : ℝ) ^ (k + M) := fun k ↦ by
      have hc : (k + M).choose k ≤ 2 ^ (k + M) := Nat.choose_le_two_pow (k + M) k
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k M)
      have hsub : k + M - k = M := by omega
      rw [hsub] at hfac
      have hle : (k + M).factorial ≤ 2 ^ (k + M) * k.factorial * M.factorial := by
        rw [← hfac]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      calc ((k + M).factorial : ℝ)
          ≤ ((2 ^ (k + M) * k.factorial * M.factorial : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (M.factorial : ℝ) * (k.factorial : ℝ) * (2 : ℝ) ^ (k + M) := by push_cast; ring
    have hnum1 := (poch_le a₁ hM1 (m + 1)).trans (hchoose (m + 1))
    have hnum2 := (poch_le a₂ hM2 (m + 1)).trans (hchoose (m + 1))
    have hden_pos : 0 < ((m + 1).factorial : ℝ) *
        ((ascPochhammer ℝ (m + 1)).eval b₁ * (ascPochhammer ℝ (m + 1)).eval b₂) :=
      mul_pos (by positivity) (mul_pos (eval_ascPochhammer_pos hb₁ _)
        (eval_ascPochhammer_pos hb₂ _))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow, abs_of_pos hden_pos]
    have hden_ge : ((m + 1).factorial : ℝ) * (b₁ * b₂ * ((m.factorial : ℝ) ^ 2)) ≤
        ((m + 1).factorial : ℝ) *
          ((ascPochhammer ℝ (m + 1)).eval b₁ * (ascPochhammer ℝ (m + 1)).eval b₂) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc b₁ * b₂ * ((m.factorial : ℝ) ^ 2)
          = (b₁ * (m.factorial : ℝ)) * (b₂ * (m.factorial : ℝ)) := by ring
        _ ≤ (ascPochhammer ℝ (m + 1)).eval b₁ * (ascPochhammer ℝ (m + 1)).eval b₂ :=
            mul_le_mul hpb1 hpb2 (by positivity) (eval_ascPochhammer_pos hb₁ _).le
    have hsq_pow : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (m + 1) := by
      have hlt : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self).le
      have hle_nat : (m + 1) ^ 2 ≤ 4 ^ (m + 1) := by
        calc (m + 1) ^ 2 ≤ (2 ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
          _ = 4 ^ (m + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast hle_nat
    calc |(ascPochhammer ℝ (m + 1)).eval a₁ * (ascPochhammer ℝ (m + 1)).eval a₂| * |R| ^ (m + 1) /
            (((m + 1).factorial : ℝ) *
              ((ascPochhammer ℝ (m + 1)).eval b₁ * (ascPochhammer ℝ (m + 1)).eval b₂))
        ≤ (((M.factorial : ℝ) * ((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1 + M)) ^ 2 *
            |R| ^ (m + 1)) /
            (((m + 1).factorial : ℝ) * (b₁ * b₂ * ((m.factorial : ℝ) ^ 2))) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden_ge
          rw [abs_mul, sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hnum1 hnum2 (abs_nonneg _) (by positivity)) (by positivity)
      _ = ((M.factorial : ℝ) ^ 2 * (4 : ℝ) ^ M / (b₁ * b₂)) *
            (((m + 1 : ℕ) : ℝ) ^ 2 * ((4 * |R|) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hpow2 : ((2 : ℝ) ^ (m + 1 + M)) ^ 2 = (4 : ℝ) ^ M * (4 : ℝ) ^ (m + 1) := by
            rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm M 2,
              pow_mul, pow_mul]
            norm_num; ring
          field_simp [hb₁.ne', hb₂.ne', hmf]
          rw [hm1, hpow2, mul_pow]; ring
      _ ≤ ((M.factorial : ℝ) ^ 2 * (4 : ℝ) ^ M / (b₁ * b₂)) *
            ((4 : ℝ) ^ (m + 1) * ((4 * |R|) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_pow (by positivity)) (by positivity)
      _ = ((M.factorial : ℝ) ^ 2 * (4 : ℝ) ^ M / (b₁ * b₂)) *
            ((16 * |R|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          congr 1
          rw [← mul_div_assoc, ← mul_pow]; ring

/-- Term-by-term derivative of `pFq_2F2` when `0 < b₁` and `0 < b₂`:
`d/dz ₂F₂(a₁, a₂; b₁, b₂; z) = (a₁ a₂ / (b₁ b₂)) ₂F₂(a₁ + 1, a₂ + 1; b₁ + 1, b₂ + 1; z)`. -/
theorem hasDerivAt_pFq_2F2 (a₁ a₂ : ℝ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (z : ℝ) :
    HasDerivAt (pFq_2F2 a₁ a₂ b₁ b₂)
      ((a₁ * a₂ / (b₁ * b₂)) * pFq_2F2 (a₁ + 1) (a₂ + 1) (b₁ + 1) (b₂ + 1) z) z := by
  let c : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval a₁ * (ascPochhammer ℝ n).eval a₂) /
      ((n.factorial : ℝ) * ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂))
  let c' : ℕ → ℝ := fun m ↦
    ((ascPochhammer ℝ m).eval (a₁ + 1) * (ascPochhammer ℝ m).eval (a₂ + 1)) /
      ((m.factorial : ℝ) *
        ((ascPochhammer ℝ m).eval (b₁ + 1) * (ascPochhammer ℝ m).eval (b₂ + 1)))
  have hb₁' : 0 < b₁ + 1 := by linarith
  have hb₂' : 0 < b₂ + 1 := by linarith
  have hc_shift : ∀ m : ℕ, c (m + 1) * ((m + 1 : ℕ) : ℝ) =
      (a₁ * a₂ / (b₁ * b₂)) * c' m := fun m ↦ by
    have hshift : ∀ x : ℝ, (ascPochhammer ℝ (m + 1)).eval x =
        x * (ascPochhammer ℝ m).eval (x + 1) := fun x ↦ by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    dsimp [c, c']
    rw [hshift a₁, hshift a₂, hshift b₁, hshift b₂, Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hbp1 : (ascPochhammer ℝ m).eval (b₁ + 1) ≠ 0 := (eval_ascPochhammer_pos hb₁' m).ne'
    have hbp2 : (ascPochhammer ℝ m).eval (b₂ + 1) ≠ 0 := (eval_ascPochhammer_pos hb₂' m).ne'
    field_simp [hb₁.ne', hb₂.ne', hm1, hmf, hbp1, hbp2]
  let R : ℝ := |z| + 1
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun n w ↦ c n * w ^ n
  let g' : ℕ → ℝ → ℝ := fun n w ↦
    match n with
    | 0 => 0
    | m + 1 => (a₁ * a₂ / (b₁ * b₂)) * (c' m * w ^ m)
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => |a₁ * a₂ / (b₁ * b₂)| * (|c' m| * R ^ m)
  have hsum_c' : Summable fun m : ℕ ↦ |c' m| * R ^ m := by
    refine (summable_pFq_2F2_coeff hb₁' hb₂' (a₁ + 1) (a₂ + 1) R).congr fun m ↦ ?_
    dsimp [c']
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    rw [abs_div, abs_of_pos (mul_pos hfac_pos
      (mul_pos (eval_ascPochhammer_pos hb₁' m) (eval_ascPochhammer_pos hb₂' m))),
      mul_div_right_comm]
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact hsum_c'.mul_left _
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      dsimp [g, g']
      simpa using hasDerivAt_const y (c 0)
    | succ m =>
      dsimp [g, g']
      have hd : HasDerivAt (fun w : ℝ ↦ c (m + 1) * w ^ (m + 1))
          (c (m + 1) * (((m + 1 : ℕ) : ℝ) * y ^ m)) y := by
        simpa using (hasDerivAt_pow (m + 1) y).const_mul (c (m + 1))
      refine hd.congr_deriv ?_
      rw [← mul_assoc, hc_shift m, mul_assoc]
  have hg_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    cases n with
    | zero => simp [g', u]
    | succ m =>
      dsimp [g', u]
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy.le m) (abs_nonneg _))
        (abs_nonneg _)
  have hg0 : Summable fun n : ℕ ↦ g n 0 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [g, zero_pow hn0]
  have hz_mem : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp [R]; linarith
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR_pos) hg0 hz_mem
  have hfun : (fun w : ℝ ↦ ∑' n : ℕ, g n w) = pFq_2F2 a₁ a₂ b₁ b₂ := by
    ext w
    rw [pFq_2F2_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp [g, c]; ring
  have hval : (∑' n : ℕ, g' n z) =
      (a₁ * a₂ / (b₁ * b₂)) * pFq_2F2 (a₁ + 1) (a₂ + 1) (b₁ + 1) (b₂ + 1) z := by
    have hs_shift : Summable fun m : ℕ ↦ g' (m + 1) z := by
      refine (hsum_c'.mul_left |a₁ * a₂ / (b₁ * b₂)|).of_norm_bounded fun m ↦ ?_
      dsimp [g']
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg z) (by dsimp [R]; linarith) m) (abs_nonneg _))
        (abs_nonneg _)
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hs_shift)]
    dsimp [g']
    rw [zero_add, tsum_mul_left, pFq_2F2_eq_tsum]
    congr 1
    refine tsum_congr fun m ↦ ?_
    dsimp [c']; ring
  rwa [hfun, hval] at htsum

private theorem vandermonde_besselI_one_sq (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n,
        ((ij.1.factorial : ℝ) * ((ij.1 + 1).factorial : ℝ) *
          (ij.2.factorial : ℝ) * ((ij.2 + 1).factorial : ℝ))⁻¹ =
      ((2 * n + 2).factorial : ℝ) /
        ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ))) := by
  have hnat := Nat.add_choose_eq (n + 1) (n + 1) n
  have h2 : n + 1 + (n + 1) = 2 * n + 2 := by omega
  rw [h2] at hnat
  have hreal :
      ∑ ij ∈ Finset.antidiagonal n,
          ((n + 1).choose ij.1 : ℝ) * ((n + 1).choose ij.2 : ℝ) =
        ((2 * n + 2).choose n : ℝ) := by
    exact_mod_cast hnat.symm
  have hterm : ∀ ij ∈ Finset.antidiagonal n,
      ((ij.1.factorial : ℝ) * ((ij.1 + 1).factorial : ℝ) *
        (ij.2.factorial : ℝ) * ((ij.2 + 1).factorial : ℝ))⁻¹ =
        (((n + 1).choose ij.1 : ℝ) * ((n + 1).choose ij.2 : ℝ)) /
          (((n + 1).factorial : ℝ) ^ 2) := fun ij hij ↦ by
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have hle1 : ij.1 ≤ n + 1 := by omega
    have hle2 : ij.2 ≤ n + 1 := by omega
    have hf1 := Nat.choose_mul_factorial_mul_factorial hle1
    have hf2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hs1 : n + 1 - ij.1 = ij.2 + 1 := by omega
    have hs2 : n + 1 - ij.2 = ij.1 + 1 := by omega
    rw [hs1] at hf1
    rw [hs2] at hf2
    have hf1r : ((n + 1).choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * ((ij.2 + 1).factorial : ℝ) =
        ((n + 1).factorial : ℝ) := by exact_mod_cast hf1
    have hf2r : ((n + 1).choose ij.2 : ℝ) * (ij.2.factorial : ℝ) * ((ij.1 + 1).factorial : ℝ) =
        ((n + 1).factorial : ℝ) := by exact_mod_cast hf2
    have hnz : (ij.1.factorial : ℝ) ≠ 0 ∧ ((ij.1 + 1).factorial : ℝ) ≠ 0 ∧
        (ij.2.factorial : ℝ) ≠ 0 ∧ ((ij.2 + 1).factorial : ℝ) ≠ 0 ∧
        ((n + 1).factorial : ℝ) ≠ 0 :=
      ⟨Nat.cast_ne_zero.mpr ij.1.factorial_ne_zero,
       Nat.cast_ne_zero.mpr (ij.1 + 1).factorial_ne_zero,
       Nat.cast_ne_zero.mpr ij.2.factorial_ne_zero,
       Nat.cast_ne_zero.mpr (ij.2 + 1).factorial_ne_zero,
       Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero⟩
    field_simp [hnz.1, hnz.2.1, hnz.2.2.1, hnz.2.2.2.1, hnz.2.2.2.2]
    nlinarith [hf1r, hf2r]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hreal]
  have hfc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n + 2 by omega)
  have hsub : 2 * n + 2 - n = n + 2 := by omega
  rw [hsub] at hfc
  have hfcr : ((2 * n + 2).choose n : ℝ) * (n.factorial : ℝ) * ((n + 2).factorial : ℝ) =
      ((2 * n + 2).factorial : ℝ) := by exact_mod_cast hfc
  have hnz : (n.factorial : ℝ) ≠ 0 ∧ ((n + 1).factorial : ℝ) ≠ 0 ∧ ((n + 2).factorial : ℝ) ≠ 0 :=
    ⟨Nat.cast_ne_zero.mpr n.factorial_ne_zero,
     Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero,
     Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero⟩
  field_simp [hnz.1, hnz.2.1, hnz.2.2]
  linarith

private theorem bessel_one_sq_antidiag_le (u : ℝ) (n : ℕ) :
    ∑ kl ∈ Finset.antidiagonal n,
        ((u / 2) ^ (2 * kl.1) / ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((u / 2) ^ (2 * kl.2) / ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))) ≤
      (2 * (u / 2) ^ 2) ^ n / (n.factorial : ℝ) := by
  refine (Finset.sum_le_sum (g := fun kl : ℕ × ℕ ↦
      ((n.choose kl.1 : ℝ) * ((u / 2) ^ 2) ^ kl.1 * ((u / 2) ^ 2) ^ kl.2) /
        (n.factorial : ℝ)) fun kl hkl ↦ ?_).trans ?_
  · have hsub : n - kl.1 = kl.2 := by
      have := Finset.mem_antidiagonal.mp hkl; omega
    have hfac : (n.choose kl.1 : ℝ) * (kl.1.factorial : ℝ) * (kl.2.factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast hsub ▸ Nat.choose_mul_factorial_mul_factorial
        (by have := Finset.mem_antidiagonal.mp hkl; omega : kl.1 ≤ n)
    have hge1 : (1 : ℝ) ≤ ((kl.1 + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (kl.1 + 1)
    have hge2 : (1 : ℝ) ≤ ((kl.2 + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (kl.2 + 1)
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    rw [le_div_iff₀ hnf, ← hfac]
    have hpow : (u / 2) ^ (2 * kl.1) = ((u / 2) ^ 2) ^ kl.1 := by rw [pow_mul]
    have hpow2 : (u / 2) ^ (2 * kl.2) = ((u / 2) ^ 2) ^ kl.2 := by rw [pow_mul]
    rw [hpow, hpow2]
    have h1_le : (kl.1.factorial : ℝ) * (kl.2.factorial : ℝ) ≤
        ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ)) *
          ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)) := by
      calc (kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)
          = ((kl.1.factorial : ℝ) * 1) * ((kl.2.factorial : ℝ) * 1) := by ring
        _ ≤ ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ)) *
              ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)) := by
            gcongr
    have hdiv_le : ((u / 2) ^ 2) ^ kl.1 /
          ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ)) *
          (((u / 2) ^ 2) ^ kl.2 /
            ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))) ≤
        (((u / 2) ^ 2) ^ kl.1 * ((u / 2) ^ 2) ^ kl.2) /
          ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)) := by
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Nat.cast_pos.mpr kl.1.factorial_pos) (Nat.cast_pos.mpr kl.2.factorial_pos))
        h1_le
    calc _ ≤ (((u / 2) ^ 2) ^ kl.1 * ((u / 2) ^ 2) ^ kl.2) /
          ((kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)) *
          ((n.choose kl.1 : ℝ) * (kl.1.factorial : ℝ) * (kl.2.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (n.choose kl.1 : ℝ) * ((u / 2) ^ 2) ^ kl.1 * ((u / 2) ^ 2) ^ kl.2 := by
        field_simp [Nat.cast_ne_zero.mpr kl.1.factorial_ne_zero,
          Nat.cast_ne_zero.mpr kl.2.factorial_ne_zero]
  · rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hbin : (((u / 2) ^ 2 + (u / 2) ^ 2) ^ n) =
        ∑ kl ∈ Finset.antidiagonal n,
          (n.choose kl.1 : ℝ) * ((u / 2) ^ 2) ^ kl.1 * ((u / 2) ^ 2) ^ kl.2 := by
      rw [add_pow, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ ((u / 2) ^ 2) ^ x * ((u / 2) ^ 2) ^ y * (n.choose x : ℝ))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      ring
    have h2eq : (u / 2) ^ 2 + (u / 2) ^ 2 = 2 * (u / 2) ^ 2 := by ring
    rw [← h2eq, hbin]

/-- Power series expansion of `((2 / u) I_1(u))^2` via Cauchy product and Vandermonde's
identity, for `u ≠ 0`. -/
theorem hasSum_two_div_mul_besselI_one_sq (u : ℝ) (hu : u ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (((2 * n + 2).factorial : ℝ) /
          ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))) *
          (u / 2) ^ (2 * n))
      (((2 / u) * Real.besselI 1 u) ^ 2) := by
  have h1 : HasSum (fun j : ℕ ↦ (u / 2) ^ (2 * j) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      ((2 / u) * Real.besselI 1 u) := by
    have hraw : HasSum (fun j : ℕ ↦
        (2 / u) * ((u / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))))
        ((2 / u) * Real.besselI 1 u) := by
      simpa using (Real.hasSum_besselI_natCast 1 u).mul_left (2 / u)
    refine hraw.congr_fun fun j ↦ ?_
    have hpow : (u / 2) ^ (2 * j + 1) = (u / 2) ^ (2 * j) * (u / 2) := pow_succ _ _
    rw [hpow]
    field_simp [hu]
  have habs : Summable fun j : ℕ ↦
      ‖(u / 2) ^ (2 * j) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))‖ := by
    refine (Real.summable_pow_div_factorial ((u / 2) ^ 2)).of_norm_bounded fun j ↦ ?_
    have hden_abs :
        |(j.factorial : ℝ) * ((j + 1).factorial : ℝ)| =
          (j.factorial : ℝ) * ((j + 1).factorial : ℝ) :=
      abs_of_pos (mul_pos (Nat.cast_pos.mpr j.factorial_pos)
        (Nat.cast_pos.mpr (j + 1).factorial_pos))
    rw [norm_norm, Real.norm_eq_abs, abs_div, abs_pow, hden_abs]
    have hge : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
      nlinarith [Nat.cast_nonneg (α := ℝ) j.factorial]
    have hp : |(u / 2)| ^ (2 * j) = ((u / 2) ^ 2) ^ j := by rw [pow_mul, sq_abs]
    rw [hp]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr j.factorial_pos) hge
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs
  rw [h1.tsum_eq, ← sq] at hprod
  have hsum_anti : Summable fun n : ℕ ↦
      ∑ kl ∈ Finset.antidiagonal n,
        ((u / 2) ^ (2 * kl.1) / ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((u / 2) ^ (2 * kl.2) / ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))) := by
    refine (Real.summable_pow_div_factorial (2 * (u / 2) ^ 2)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun kl _ ↦ by
      rw [pow_mul, pow_mul]; positivity)]
    exact bessel_one_sq_antidiag_le u n
  have hterm_eq : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((u / 2) ^ (2 * kl.1) / ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((u / 2) ^ (2 * kl.2) / ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)))) =
      (((2 * n + 2).factorial : ℝ) /
        ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))) *
        (u / 2) ^ (2 * n) := fun n ↦ by
    rw [← vandermonde_besselI_one_sq n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    have hpow : (u / 2) ^ (2 * kl.1) * (u / 2) ^ (2 * kl.2) = (u / 2) ^ (2 * n) := by
      rw [← pow_add, show 2 * kl.1 + 2 * kl.2 = 2 * n by omega]
    calc ((u / 2) ^ (2 * kl.1) / ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
            ((u / 2) ^ (2 * kl.2) / ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)))
        = ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ) *
            (kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))⁻¹ *
            ((u / 2) ^ (2 * kl.1) * (u / 2) ^ (2 * kl.2)) := by ring
      _ = _ := by rw [hpow]
  have hhas := hsum_anti.hasSum
  rw [← hprod] at hhas
  exact hhas.congr_fun fun n ↦ (hterm_eq n).symm

/-- Alternating power series expansion of `((2 / u) J_1(u))^2` via Cauchy product and
Vandermonde's identity, for `u ≠ 0`. -/
theorem hasSum_two_div_mul_besselJ_one_sq (u : ℝ) (hu : u ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n *
          (((2 * n + 2).factorial : ℝ) /
            ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))) *
          (u / 2) ^ (2 * n))
      (((2 / u) * Real.besselJ 1 u) ^ 2) := by
  have h1 : HasSum (fun j : ℕ ↦
      (-1 : ℝ) ^ j * (u / 2) ^ (2 * j) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      ((2 / u) * Real.besselJ 1 u) := by
    have hraw : HasSum (fun j : ℕ ↦
        (2 / u) * ((-1 : ℝ) ^ j * (u / 2) ^ (2 * j + 1) /
          ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))))
        ((2 / u) * Real.besselJ 1 u) := by
      simpa using (Real.hasSum_besselJ_natCast 1 u).mul_left (2 / u)
    refine hraw.congr_fun fun j ↦ ?_
    have hpow : (u / 2) ^ (2 * j + 1) = (u / 2) ^ (2 * j) * (u / 2) := pow_succ _ _
    rw [hpow]
    field_simp [hu]
  have habs : Summable fun j : ℕ ↦
      ‖(-1 : ℝ) ^ j * (u / 2) ^ (2 * j) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))‖ := by
    refine (Real.summable_pow_div_factorial ((u / 2) ^ 2)).of_norm_bounded fun j ↦ ?_
    have hden_abs :
        |(j.factorial : ℝ) * ((j + 1).factorial : ℝ)| =
          (j.factorial : ℝ) * ((j + 1).factorial : ℝ) :=
      abs_of_pos (mul_pos (Nat.cast_pos.mpr j.factorial_pos)
        (Nat.cast_pos.mpr (j + 1).factorial_pos))
    rw [norm_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_pow, hden_abs]
    have hge : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
      nlinarith [Nat.cast_nonneg (α := ℝ) j.factorial]
    have hp : |(u / 2)| ^ (2 * j) = ((u / 2) ^ 2) ^ j := by rw [pow_mul, sq_abs]
    rw [hp]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr j.factorial_pos) hge
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs
  rw [h1.tsum_eq, ← sq] at hprod
  have hsum_anti : Summable fun n : ℕ ↦
      ∑ kl ∈ Finset.antidiagonal n,
        ((-1 : ℝ) ^ kl.1 * (u / 2) ^ (2 * kl.1) /
            ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((-1 : ℝ) ^ kl.2 * (u / 2) ^ (2 * kl.2) /
            ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))) := by
    refine (Real.summable_pow_div_factorial (2 * (u / 2) ^ 2)).of_norm_bounded fun n ↦ ?_
    refine (norm_sum_le _ _).trans ?_
    have hterm_norm : ∀ kl ∈ Finset.antidiagonal n,
        ‖((-1 : ℝ) ^ kl.1 * (u / 2) ^ (2 * kl.1) /
            ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((-1 : ℝ) ^ kl.2 * (u / 2) ^ (2 * kl.2) /
            ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)))‖ =
          ((u / 2) ^ (2 * kl.1) / ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
            ((u / 2) ^ (2 * kl.2) / ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))) := by
      intro kl _
      have hpos1 : 0 < (kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr kl.1.factorial_pos) (Nat.cast_pos.mpr (kl.1 + 1).factorial_pos)
      have hpos2 : 0 < (kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr kl.2.factorial_pos) (Nat.cast_pos.mpr (kl.2 + 1).factorial_pos)
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hpos1, abs_of_pos hpos2, h2]
      simp only [pow_mul, div_pow, sq_abs]
    rw [Finset.sum_congr rfl hterm_norm]
    exact bessel_one_sq_antidiag_le u n
  have hterm_eq : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((-1 : ℝ) ^ kl.1 * (u / 2) ^ (2 * kl.1) /
            ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
          ((-1 : ℝ) ^ kl.2 * (u / 2) ^ (2 * kl.2) /
            ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)))) =
      (-1 : ℝ) ^ n *
        (((2 * n + 2).factorial : ℝ) /
          ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))) *
        (u / 2) ^ (2 * n) := fun n ↦ by
    rw [← vandermonde_besselI_one_sq n, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    have hsign : (-1 : ℝ) ^ kl.1 * (-1 : ℝ) ^ kl.2 = (-1 : ℝ) ^ n := by
      rw [← pow_add, hsum]
    have hpow : (u / 2) ^ (2 * kl.1) * (u / 2) ^ (2 * kl.2) = (u / 2) ^ (2 * n) := by
      rw [← pow_add, show 2 * kl.1 + 2 * kl.2 = 2 * n by omega]
    calc ((-1 : ℝ) ^ kl.1 * (u / 2) ^ (2 * kl.1) /
            ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ))) *
            ((-1 : ℝ) ^ kl.2 * (u / 2) ^ (2 * kl.2) /
              ((kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ)))
        = ((-1 : ℝ) ^ kl.1 * (-1 : ℝ) ^ kl.2) *
            ((kl.1.factorial : ℝ) * ((kl.1 + 1).factorial : ℝ) *
              (kl.2.factorial : ℝ) * ((kl.2 + 1).factorial : ℝ))⁻¹ *
            ((u / 2) ^ (2 * kl.1) * (u / 2) ^ (2 * kl.2)) := by ring
      _ = _ := by rw [hsign, hpow]
  have hhas := hsum_anti.hasSum
  rw [← hprod] at hhas
  exact hhas.congr_fun fun n ↦ (hterm_eq n).symm

/-- Coefficient identity matching the `n`-th term of `₂F₂(1/2, 3/2; 2, 3; 4 z)` with the
Gaussian moment of the `((2 / u) I_1(u))^2` series. -/
theorem pFq_2F2_half_three_half_coeff (n : ℕ) :
    (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) * (4 : ℝ) ^ n) /
        ((n.factorial : ℝ) *
          ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (3 : ℝ))) =
      (((2 * n + 2).factorial : ℝ) /
        ((n.factorial : ℝ) * (((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)))) *
        ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ)) := by
  have h2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih,
        show ((m + 1 + 1).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) by
          rw [show m + 1 + 1 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]]
      push_cast; ring
  have h3 : (ascPochhammer ℝ n).eval (3 : ℝ) = ((n + 2).factorial : ℝ) / 2 := by
    clear h2
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ih,
        show ((m + 1 + 2).factorial : ℝ) = ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) by
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]]
      push_cast; ring
  have hhalf : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) =
      ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ)) := by
    have h1 := Real.Gamma_add_nat_div_Gamma_eq (n := n) (1 / 2 : ℝ) fun k ↦ by
      intro hk
      have : (2 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ) * (-(k : ℝ)) := congrArg (2 * ·) hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [← h1, add_comm, Real.Gamma_nat_add_half_eq_factorial n, Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hpi, hnf]
  have h3half : (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      ((2 * n + 2).factorial : ℝ) / ((4 : ℝ) ^ n * ((n + 1).factorial : ℝ) * 2) := by
    have hshift : (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    have h1 := Real.Gamma_add_nat_div_Gamma_eq (n := n + 1) (1 / 2 : ℝ) fun k ↦ by
      intro hk
      have : (2 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ) * (-(k : ℝ)) := congrArg (2 * ·) hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnp1 : (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
        ((2 * (n + 1)).factorial : ℝ) / ((4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
      rw [← h1, add_comm, Real.Gamma_nat_add_half_eq_factorial (n + 1), Real.Gamma_one_half_eq]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hnf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
      field_simp [hpi, hnf]
    have h2n2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2n2] at hnp1
    have hnf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have h4n : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ, mul_comm]
    rw [h4n] at hnp1
    field_simp [hnf] at hshift hnp1 ⊢
    rw [← hshift]
    linear_combination hnp1
  rw [hhalf, h3half, h2, h3]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
  have hn2 : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero
  have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [hpow4]
  field_simp [hn, hn1, hn2]

end Papers.arxiv_2405_05056
