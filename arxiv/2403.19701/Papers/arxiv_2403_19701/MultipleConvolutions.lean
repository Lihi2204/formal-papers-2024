module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Karol Gryszka, "General
   convolution sums involving Fibonacci m-step numbers", arXiv:2403.19701 (v1),
   https://arxiv.org/abs/2403.19701. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19701.GeneratingFunctions

/-!
# Convolutions of Multiple Sequences

Formalization of Section 3 of `arXiv:2403.19701v1` (*General convolution sums involving Fibonacci
$m$-step numbers* by Robert Frontczak and Karol Gryszka):

* Section 3.1: `pell_fibStep_triple_conv` (Theorem `P-Fib-conv`), `conv_pell_fib`,
  `conv_pell_fib_trib_sub`, `conv_pell_trib_two_mul`, `conv_pell_fib_trib_two_mul`,
  `conv_pell_fib_trib` (Corollary `Pell-F-T`), `pellGen_mul_fibGen_pow`, `conv_pell_fib_pow`,
  `conv_pell_fib_sq_five_mul`, `conv_pell_fib_sq`, `conv_pell_fib_cube_fifty_mul`,
  `conv_pell_fib_cube`.
* Section 3.2: `triple_fibStep_genSeries` (Theorem `main_thm_mult`),
  `triple_fibStep_consec_genSeries`, `fibStep_succ_mul_genSeries`, `conv_fibStep_succ_mul`
  (Theorem `th:x^mF^mF^m+1F^p`), `conv_fib_trib_tetra` (Theorem `thrm:FTQ=Q+Q-T+F`),
  `conv_trib_tetra_penta_two_mul`, `conv_trib_tetra_penta`, `conv_fib_tetra_penta_two_mul`,
  `conv_fib_tetra_penta` (Theorem `th:FQP_conv`), `conv_fib_trib_penta_two_mul`,
  `conv_fib_trib_penta` (Theorem `th:FTP_conv`).
* Section 3.3: `quad_fibStep_consec_genSeries`, `conv_fib_trib_tetra_penta_two_mul`,
  `conv_fib_trib_tetra_penta`, `fib_trib_tetra_penta_genSeries`, `quad_conv_consecutive_diff`
  (Theorem `thrm:conv_quad_()()`), and `quad_conv_typo_counterexample` (counterexample at
  $(m, n) = (1, 8)$ to the literal repeated subscript $F^{(m+3)}_{k_3}$ on line 1001).
-/

public section

namespace Papers.arxiv_2403_19701

open PowerSeries

/-! ### Private auxiliary lemmas -/

private lemma one_sub_X_mul_cancel {f g : PowerSeries ℤ}
    (h : (1 - (X : PowerSeries ℤ)) * f = (1 - (X : PowerSeries ℤ)) * g) : f = g := by
  ext n; induction n with
  | zero => have h0 := congrArg (coeff 0) h; simpa [sub_mul] using h0
  | succ k ih =>
    have hk := congrArg (coeff (k + 1)) h
    rw [sub_mul, one_mul, map_sub, sub_mul, one_mul, map_sub,
      show (X : PowerSeries ℤ) * f = (X : PowerSeries ℤ) ^ 1 * f by rw [pow_one],
      show (X : PowerSeries ℤ) * g = (X : PowerSeries ℤ) ^ 1 * g by rw [pow_one],
      coeff_X_pow_mul' f 1 (k + 1), coeff_X_pow_mul' g 1 (k + 1)] at hk
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel] at hk; linarith

private lemma one_sub_X_mul_range_shift (m p : ℕ) :
    (1 - (X : PowerSeries ℤ)) * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k) =
      (X : PowerSeries ℤ) ^ m * (1 - (X : PowerSeries ℤ) ^ p) := by
  have hgeom : (1 - (X : PowerSeries ℤ)) * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ k =
      1 - (X : PowerSeries ℤ) ^ p := by
    linear_combination -(geom_sum_mul (X : PowerSeries ℤ) p)
  have hf : ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k) =
      (X : PowerSeries ℤ) ^ m * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add _ _ _
  calc
    (1 - (X : PowerSeries ℤ)) * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k) =
        (X : PowerSeries ℤ) ^ m *
          ((1 - (X : PowerSeries ℤ)) * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ k) := by
      rw [hf]; ring
    _ = (X : PowerSeries ℤ) ^ m * (1 - (X : PowerSeries ℤ) ^ p) := by rw [hgeom]

private lemma half_rat_of_two_mul {a b : ℤ} (h : 2 * a = b) :
    (a : ℚ) = (1 / 2 : ℚ) * (b : ℚ) := by
  have hq : (2 : ℚ) * (a : ℚ) = (b : ℚ) := by exact_mod_cast h
  linarith

private lemma coeff_zero_mul (f g : PowerSeries ℤ) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_zero_FSeries (m : ℕ) : coeff 0 (FSeries m) = 0 := by simp

private lemma coeff_zero_pellGen : coeff 0 pellGen = 0 := by
  rw [PowerSeries.coeff_pellGenSeries, Nat.pell_zero, Nat.cast_zero]

private lemma coeff_fibGen (n : ℕ) : coeff n fibGen = (fib n : ℤ) := by
  rw [PowerSeries.coeff_fibStepGenSeries, Nat.fibStep_two_left]

private lemma coeff_tribGen (n : ℕ) : coeff n tribGen = (trib n : ℤ) := by
  rw [PowerSeries.coeff_fibStepGenSeries]

private lemma coeff_tetraGen (n : ℕ) : coeff n tetraGen = (tetra n : ℤ) := by
  rw [PowerSeries.coeff_fibStepGenSeries]
  exact_mod_cast (Nat.tetranacci_def n).symm

private lemma coeff_pentaGen (n : ℕ) : coeff n pentaGen = (penta n : ℤ) := by
  rw [PowerSeries.coeff_fibStepGenSeries]
  exact_mod_cast (Nat.pentanacci_def n).symm

private lemma coeff_pellGen (n : ℕ) : coeff n pellGen = (pell n : ℤ) :=
  PowerSeries.coeff_pellGenSeries ℤ n

private lemma fib_add_two_cast (n : ℕ) :
    (fib (n + 2) : ℤ) = (fib (n + 1) : ℤ) + (fib n : ℤ) := by
  have h := Nat.fib_add_two (n := n)
  exact_mod_cast (show Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n by omega)

private lemma coeff_X_pow_mul₂ (f₁ f₂ : PowerSeries ℤ) (hf₁ : coeff 0 f₁ = 0) (m n : ℕ) :
    coeff n ((X : PowerSeries ℤ) ^ m * f₁ * f₂) =
      ∑ j ∈ Finset.Iic (n - m), coeff j f₁ * coeff (n - m - j) f₂ := by
  have h0 : coeff 0 (f₁ * f₂) = 0 := by rw [coeff_zero_mul, hf₁, zero_mul]
  rw [mul_assoc, coeff_X_pow_mul_of_coeff_zero h0 m n, coeff_mul_eq_sum_Iic]

private lemma coeff_X_pow_mul₃ (f₁ f₂ f₃ : PowerSeries ℤ) (hf₁ : coeff 0 f₁ = 0) (m n : ℕ) :
    coeff n ((X : PowerSeries ℤ) ^ m * f₁ * f₂ * f₃) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - m),
        coeff (k 0) f₁ * coeff (k 1) f₂ * coeff (k 2) f₃ := by
  have h0 : coeff 0 (f₁ * f₂ * f₃) = 0 := by
    rw [coeff_zero_mul, coeff_zero_mul, hf₁, zero_mul, zero_mul]
  rw [mul_assoc ((X : PowerSeries ℤ) ^ m), mul_assoc ((X : PowerSeries ℤ) ^ m),
    coeff_X_pow_mul_of_coeff_zero h0 m n, coeff_mul₃_eq_sum_antidiagonalTuple]

private lemma coeff_X_pow_mul₄ (f₁ f₂ f₃ f₄ : PowerSeries ℤ) (hf₁ : coeff 0 f₁ = 0) (m n : ℕ) :
    coeff n ((X : PowerSeries ℤ) ^ m * f₁ * f₂ * f₃ * f₄) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 4 (n - m),
        coeff (k 0) f₁ * coeff (k 1) f₂ * coeff (k 2) f₃ * coeff (k 3) f₄ := by
  have h0 : coeff 0 (f₁ * f₂ * f₃ * f₄) = 0 := by
    rw [coeff_zero_mul, coeff_zero_mul, coeff_zero_mul, hf₁, zero_mul, zero_mul, zero_mul]
  rw [mul_assoc ((X : PowerSeries ℤ) ^ m), mul_assoc ((X : PowerSeries ℤ) ^ m),
    mul_assoc ((X : PowerSeries ℤ) ^ m), coeff_X_pow_mul_of_coeff_zero h0 m n,
    coeff_mul₄_eq_sum_antidiagonalTuple]

private lemma coeff_X_pow_sub_X_pow_mul (f : PowerSeries ℤ) (hf : coeff 0 f = 0) (a b n : ℕ) :
    coeff n (((X : PowerSeries ℤ) ^ a - (X : PowerSeries ℤ) ^ (a + b)) * f) =
      coeff (n - a) f - coeff (n - (a + b)) f := by
  rw [sub_mul, map_sub, coeff_X_pow_mul_of_coeff_zero hf a n,
    coeff_X_pow_mul_of_coeff_zero hf (a + b) n]

private lemma coeff_one_sub_X_mul (f : PowerSeries ℤ) (hf : coeff 0 f = 0) (n : ℕ) :
    coeff n ((1 - (X : PowerSeries ℤ)) * f) = coeff n f - coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub, show (X : PowerSeries ℤ) * f = (X : PowerSeries ℤ) ^ 1 * f by
    rw [pow_one], coeff_X_pow_mul_of_coeff_zero hf 1 n]

private lemma one_sub_X_sub_X_sq_mul_fibGen : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen = X := by
  have hf := one_sub_sum_mul_FSeries (show 1 ≤ 2 by omega)
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc2, Finset.sum_pair (by omega)] at hf; simpa only [pow_one, sub_sub] using hf

private lemma fibStep_diff_mul_genSeries {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    ((X : PowerSeries ℤ) ^ m - (X : PowerSeries ℤ) ^ (m + p)) * (FSeries m * FSeries (m + p)) =
      (1 - X) * (FSeries (m + p) - FSeries m) := by
  have h1 := FSeries_add_sub_eq hm p
  have hS : (1 - (X : PowerSeries ℤ)) * ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k) =
      (X : PowerSeries ℤ) ^ m - (X : PowerSeries ℤ) ^ (m + p) := by
    rw [one_sub_X_mul_range_shift, mul_sub, mul_one, ← pow_add]
  calc
    ((X : PowerSeries ℤ) ^ m - (X : PowerSeries ℤ) ^ (m + p)) * (FSeries m * FSeries (m + p)) =
        (1 - X) * ((∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k)) *
          FSeries m * FSeries (m + p)) := by rw [← hS]; ring
    _ = (1 - X) * (FSeries (m + p) - FSeries m) := by rw [← h1]

private lemma conv_fib_trib (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (trib (n - j) : ℤ) =
      (trib (n + 2) : ℤ) - (fib (n + 2) : ℤ) := by
  have hgf : (X : PowerSeries ℤ) ^ 2 * fibGen * tribGen = tribGen - fibGen := by
    simpa using (FSeries_succ_sub_eq (show 1 ≤ 2 by omega)).symm
  have hcoeff := congrArg (coeff (n + 2)) hgf
  rw [coeff_X_pow_mul₂ fibGen tribGen (coeff_zero_FSeries 2) 2 (n + 2),
    show n + 2 - 2 = n by omega, map_sub] at hcoeff
  simpa only [coeff_fibGen, coeff_tribGen] using hcoeff

private lemma conv_fib_tetra (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ) =
      (tetra (n + 1) : ℤ) + (tetra (n - 1) : ℤ) - (fib (n + 1) : ℤ) := by
  have hgf : ((X : PowerSeries ℤ) ^ 2 - (X : PowerSeries ℤ) ^ (2 + 2)) * (fibGen * tetraGen) =
      (1 - X) * (tetraGen - fibGen) := fibStep_diff_mul_genSeries (by omega) 2
  set a : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.Iic k, (fib j : ℤ) * (tetra (k - j) : ℤ)
  have ha_coeff : ∀ k : ℕ, coeff k (fibGen * tetraGen) = a k := fun k ↦ by
    rw [coeff_mul_eq_sum_Iic]; simp only [a, coeff_fibGen, coeff_tetraGen]
  have ha0 : coeff 0 (fibGen * tetraGen) = 0 := by rw [coeff_zero_mul, coeff_zero_FSeries, zero_mul]
  have ha_step : ∀ k : ℕ, a (k + 2) - a k =
      (tetra (k + 4) : ℤ) - (tetra (k + 3) : ℤ) - (fib (k + 4) : ℤ) + (fib (k + 3) : ℤ) := by
    intro k; have hcoeff := congrArg (coeff (k + 4)) hgf
    rw [coeff_X_pow_sub_X_pow_mul _ ha0 2 2 (k + 4), coeff_one_sub_X_mul _ (by simp) (k + 4),
      show k + 4 - 2 = k + 2 by omega, show k + 4 - (2 + 2) = k by omega,
      show k + 4 - 1 = k + 3 by omega, ha_coeff, ha_coeff, map_sub, map_sub] at hcoeff
    simp only [coeff_tetraGen, coeff_fibGen] at hcoeff; linarith
  suffices h : ∀ k : ℕ, a k = (tetra (k + 1) : ℤ) + (tetra (k - 1) : ℤ) - (fib (k + 1) : ℤ) from h n
  intro k; induction k using Nat.twoStepInduction with
  | zero => simp [a]
  | one =>
    have ha1 : a 1 = 0 := by simp [a, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
    simp [ha1]
  | more m ih0 ih1 =>
    have hs := ha_step m
    have hq4 : (tetra (m + 4) : ℤ) = (tetra (m + 3) : ℤ) + (tetra (m + 2) : ℤ) +
        (tetra (m + 1) : ℤ) + (tetra m : ℤ) := by exact_mod_cast Nat.tetranacci_add_four m
    have hf4 := fib_add_two_cast (m + 2); have hf3 := fib_add_two_cast (m + 1)
    rw [show m + 2 - 1 = m + 1 by omega]
    rcases m with _ | r
    · simp only [zero_add, Nat.zero_sub, Nat.tetranacci_zero, Nat.cast_zero] at ih0 hs hq4 hf4 hf3 ⊢
      have hq3 : (tetra 3 : ℤ) = 2 := by simp
      have hq2 : (tetra 2 : ℤ) = 1 := by simp
      have hq1 : (tetra 1 : ℤ) = 1 := by simp
      have hf2 : (fib 2 : ℤ) = 1 := by simp
      have hf1 : (fib 1 : ℤ) = 1 := by simp
      linarith
    · have hq3 : (tetra (r + 4) : ℤ) = (tetra (r + 3) : ℤ) + (tetra (r + 2) : ℤ) +
          (tetra (r + 1) : ℤ) + (tetra r : ℤ) := by exact_mod_cast Nat.tetranacci_add_four r
      rw [show r + 1 - 1 = r by omega] at ih0; linarith

private lemma conv_fib_penta (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (penta (n - j) : ℤ) =
      (penta (n + 2) : ℤ) + (penta (n - 1) : ℤ) - (fib (n + 2) : ℤ) := by
  have hgf : ((X : PowerSeries ℤ) ^ 2 - (X : PowerSeries ℤ) ^ (2 + 3)) * (fibGen * pentaGen) =
      (1 - X) * (pentaGen - fibGen) := fibStep_diff_mul_genSeries (by omega) 3
  set b : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.Iic k, (fib j : ℤ) * (penta (k - j) : ℤ)
  have hb_coeff : ∀ k : ℕ, coeff k (fibGen * pentaGen) = b k := fun k ↦ by
    rw [coeff_mul_eq_sum_Iic]; simp only [b, coeff_fibGen, coeff_pentaGen]
  have hb0 : coeff 0 (fibGen * pentaGen) = 0 := by rw [coeff_zero_mul, coeff_zero_FSeries, zero_mul]
  have hb_step : ∀ k : ℕ, b (k + 3) - b k =
      (penta (k + 5) : ℤ) - (penta (k + 4) : ℤ) - (fib (k + 5) : ℤ) + (fib (k + 4) : ℤ) := by
    intro k; have hcoeff := congrArg (coeff (k + 5)) hgf
    rw [coeff_X_pow_sub_X_pow_mul _ hb0 2 3 (k + 5), coeff_one_sub_X_mul _ (by simp) (k + 5),
      show k + 5 - 2 = k + 3 by omega, show k + 5 - (2 + 3) = k by omega,
      show k + 5 - 1 = k + 4 by omega, hb_coeff, hb_coeff, map_sub, map_sub] at hcoeff
    simp only [coeff_pentaGen, coeff_fibGen] at hcoeff; linarith
  suffices h : ∀ k : ℕ, 2 * b k = (penta (k + 2) : ℤ) + (penta (k - 1) : ℤ) - (fib (k + 2) : ℤ)
    from h n
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | r
    · simp [b]
    · have hb1 : b 1 = 0 := by simp [b, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
      have hf3 : (fib 3 : ℤ) = 2 := by have := fib_add_two_cast 1; simp at this ⊢; linarith
      rw [show 0 + 1 - 1 = 0 by omega]; simp [hb1, hf3]
    · have hb2 : b 2 = 1 := by simp [b, show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide]
      have hf4 : (fib 4 : ℤ) = 3 := by
        have h1 := fib_add_two_cast 1; have h2 := fib_add_two_cast 2; simp at h1 h2 ⊢; linarith
      rw [show 0 + 1 + 1 - 1 = 1 by omega]; simp [hb2, hf4]
    · have ihr := ih r (by omega); have hs := hb_step r
      have hp5 : (penta (r + 5) : ℤ) = (penta (r + 4) : ℤ) + (penta (r + 3) : ℤ) +
          (penta (r + 2) : ℤ) + (penta (r + 1) : ℤ) + (penta r : ℤ) := by
        exact_mod_cast Nat.pentanacci_add_five r
      have hp4 : (penta (r + 4) : ℤ) = (penta (r + 3) : ℤ) + (penta (r + 2) : ℤ) +
          (penta (r + 1) : ℤ) + (penta r : ℤ) + (penta (r - 1) : ℤ) := by
        rcases r with _ | s
        · simp
        · exact_mod_cast Nat.pentanacci_add_five s
      have hf5 := fib_add_two_cast (r + 3); have hf4 := fib_add_two_cast (r + 2)
      rw [show r + 3 - 1 = r + 2 by omega]; linarith

private lemma conv_trib_penta (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (trib j : ℤ) * (penta (n - j) : ℤ) =
      (penta (n + 3) : ℤ) + (penta (n + 1) : ℤ) + (penta (n - 1) : ℤ) -
        (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ) := by
  have hgf : ((X : PowerSeries ℤ) ^ 3 - (X : PowerSeries ℤ) ^ (3 + 2)) * (tribGen * pentaGen) =
      (1 - X) * (pentaGen - tribGen) := fibStep_diff_mul_genSeries (by omega) 2
  set c : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.Iic k, (trib j : ℤ) * (penta (k - j) : ℤ)
  have hc_coeff : ∀ k : ℕ, coeff k (tribGen * pentaGen) = c k := fun k ↦ by
    rw [coeff_mul_eq_sum_Iic]; simp only [c, coeff_tribGen, coeff_pentaGen]
  have hc0 : coeff 0 (tribGen * pentaGen) = 0 := by
    rw [coeff_zero_mul, coeff_zero_FSeries, zero_mul]
  have hc_step : ∀ k : ℕ, c (k + 2) - c k =
      (penta (k + 5) : ℤ) - (penta (k + 4) : ℤ) - (trib (k + 5) : ℤ) + (trib (k + 4) : ℤ) := by
    intro k; have hcoeff := congrArg (coeff (k + 5)) hgf
    rw [coeff_X_pow_sub_X_pow_mul _ hc0 3 2 (k + 5), coeff_one_sub_X_mul _ (by simp) (k + 5),
      show k + 5 - 3 = k + 2 by omega, show k + 5 - (3 + 2) = k by omega,
      show k + 5 - 1 = k + 4 by omega, hc_coeff, hc_coeff, map_sub, map_sub] at hcoeff
    simp only [coeff_pentaGen, coeff_tribGen] at hcoeff; linarith
  suffices h : ∀ k : ℕ, 2 * c k = (penta (k + 3) : ℤ) + (penta (k + 1) : ℤ) +
      (penta (k - 1) : ℤ) - (trib (k + 3) : ℤ) - (trib (k + 1) : ℤ) from h n
  intro k; induction k using Nat.twoStepInduction with
  | zero => simp [c]
  | one =>
    have hc1 : c 1 = 0 := by simp [c, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
    simp [hc1]
  | more m ih0 ih1 =>
    have hs := hc_step m
    have hp5 : (penta (m + 5) : ℤ) = (penta (m + 4) : ℤ) + (penta (m + 3) : ℤ) +
        (penta (m + 2) : ℤ) + (penta (m + 1) : ℤ) + (penta m : ℤ) := by
      exact_mod_cast Nat.pentanacci_add_five m
    have hp4 : (penta (m + 4) : ℤ) = (penta (m + 3) : ℤ) + (penta (m + 2) : ℤ) +
        (penta (m + 1) : ℤ) + (penta m : ℤ) + (penta (m - 1) : ℤ) := by
      rcases m with _ | s
      · simp
      · exact_mod_cast Nat.pentanacci_add_five s
    have ht5 : (trib (m + 5) : ℤ) = (trib (m + 4) : ℤ) + (trib (m + 3) : ℤ) +
        (trib (m + 2) : ℤ) := by exact_mod_cast trib_add_three (m + 2)
    have ht4 : (trib (m + 4) : ℤ) = (trib (m + 3) : ℤ) + (trib (m + 2) : ℤ) +
        (trib (m + 1) : ℤ) := by exact_mod_cast trib_add_three (m + 1)
    rw [show m + 2 - 1 = m + 1 by omega]; linarith

/-! ### Section 3.1: A Pell--Fibonacci relation -/

/-- Theorem `P-Fib-conv` (`arXiv:2403.19701v1`, Section 3.1): for `2 ≤ m` and `1 ≤ n`,
$\sum_{K(3,n-1)} \mathcal{P}_{k_1} F_{k_2}^{(m-1)} F_{k_3}^{(m)} =
  \sum_{j=0}^n F_j^{(m-1)} (\mathcal{P}_{n-j} - F_{n-j}^{(m)}) -
  \sum_{j=0}^{n-1} \mathcal{P}_j F_{n-1-j}^{(m)}$. -/
theorem pell_fibStep_triple_conv {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 1),
      (pell (k 0) : ℤ) * (fibStep (m - 1) (k 1) : ℤ) * (fibStep m (k 2) : ℤ) =
    (∑ j ∈ Finset.Iic n,
      (fibStep (m - 1) j : ℤ) * ((pell (n - j) : ℤ) - (fibStep m (n - j) : ℤ))) -
      ∑ j ∈ Finset.Iic (n - 1), (pell j : ℤ) * (fibStep m (n - 1 - j) : ℤ) := by
  have _ := hn; have hrel := congrArg (coeff n) (pell_genSeries_rel hm)
  rw [show (X : PowerSeries ℤ) * pellGen * FSeries (m - 1) * FSeries m =
      (X : PowerSeries ℤ) ^ 1 * pellGen * FSeries (m - 1) * FSeries m by rw [pow_one],
    show (X : PowerSeries ℤ) * pellGen * FSeries m =
      (X : PowerSeries ℤ) ^ 1 * pellGen * FSeries m by rw [pow_one],
    coeff_X_pow_mul₃ pellGen (FSeries (m - 1)) (FSeries m) coeff_zero_pellGen 1 n,
    map_sub, coeff_mul_eq_sum_Iic,
    coeff_X_pow_mul₂ pellGen (FSeries m) coeff_zero_pellGen 1 n] at hrel
  simpa only [coeff_pellGen, PowerSeries.coeff_fibStepGenSeries, map_sub] using hrel

/-- Generating-function product identity `P(X) * F(X) = P(X) - F(X)` in `ℤ⟦X⟧`. -/
theorem pellGen_mul_fibGen : pellGen * fibGen = pellGen - fibGen := by
  apply PowerSeries.X_mul_cancel
  have hp := PowerSeries.one_sub_two_X_sub_X_sq_mul_pellGenSeries ℤ
  have hf := one_sub_X_sub_X_sq_mul_fibGen
  have h1 : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen * pellGen = X * pellGen := by rw [hf]
  have h2 : (1 - 2 * (X : PowerSeries ℤ) - X ^ 2) * pellGen * fibGen = X * fibGen := by rw [hp]
  linear_combination h1 - h2

/-- Unlabelled Corollary (`arXiv:2403.19701v1`, Section 3.1):
$\sum_{j=0}^n \mathcal{P}_j F_{n-j} = \mathcal{P}_n - F_n$. -/
theorem conv_pell_fib (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (pell j : ℤ) * (fib (n - j) : ℤ) = (pell n : ℤ) - (fib n : ℤ) := by
  have hcoeff := congrArg (coeff n) pellGen_mul_fibGen
  rw [coeff_mul_eq_sum_Iic, map_sub] at hcoeff
  simpa only [coeff_pellGen, coeff_fibGen] using hcoeff

/-- First form of Corollary `Pell-F-T` (`arXiv:2403.19701v1`, Section 3.1):
$\sum_{K(3,n)} \mathcal{P}_{k_1} F_{k_2} T_{k_3} =
  \mathcal{P}_{n+1} + F_{n+2} - T_{n+3} - \sum_{j=0}^n \mathcal{P}_j T_{n-j}$. -/
theorem conv_pell_fib_trib_sub (n : ℕ) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
      (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (trib (k 2) : ℤ) =
    (pell (n + 1) : ℤ) + (fib (n + 2) : ℤ) - (trib (n + 3) : ℤ) -
      ∑ j ∈ Finset.Iic n, (pell j : ℤ) * (trib (n - j) : ℤ) := by
  have h3 := pell_fibStep_triple_conv (m := 3) (n := n + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h3
  have hsplit : ∑ j ∈ Finset.Iic (n + 1),
        (fib j : ℤ) * ((pell (n + 1 - j) : ℤ) - (trib (n + 1 - j) : ℤ)) =
      (∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) * (pell (n + 1 - j) : ℤ)) -
        ∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) * (trib (n + 1 - j) : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfp : ∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) * (pell (n + 1 - j) : ℤ) =
      (pell (n + 1) : ℤ) - (fib (n + 1) : ℤ) := by
    rw [← conv_pell_fib (n + 1)]
    refine Finset.sum_bij (fun j _ ↦ n + 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Iic] at hj ⊢; omega
    · simp only [Finset.mem_Iic] at hj₁ hj₂; omega
    · simp only [Finset.mem_Iic] at hj
      exact ⟨n + 1 - j, Finset.mem_Iic.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Iic] at hj; rw [show n + 1 - (n + 1 - j) = j by omega, mul_comm]
  have hft := conv_fib_trib (n + 1); have hf3 := fib_add_two_cast (n + 1)
  have h3' : ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (trib (k 2) : ℤ) =
      (∑ j ∈ Finset.Iic (n + 1),
        (fib j : ℤ) * ((pell (n + 1 - j) : ℤ) - (trib (n + 1 - j) : ℤ))) -
        ∑ j ∈ Finset.Iic n, (pell j : ℤ) * (trib (n - j) : ℤ) := by
    simpa only [show 3 - 1 = 2 by omega, Nat.fibStep_two_left, trib_def] using h3
  rw [h3', hsplit, hfp, hft]; linarith

/-- Intermediate Pell--Tribonacci convolution (`arXiv:2403.19701v1`, Section 3.1):
$2 \sum_{j=0}^n \mathcal{P}_j T_{n-j} = \mathcal{P}_{n+1} - T_{n+1} - T_n$. -/
theorem conv_pell_trib_two_mul (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (pell j : ℤ) * (trib (n - j) : ℤ) =
      (pell (n + 1) : ℤ) - (trib (n + 1) : ℤ) - (trib n : ℤ) := by
  have hgf : (1 - (X : PowerSeries ℤ) ^ 2) * (pellGen * tribGen) = pellGen - tribGen := by
    apply PowerSeries.X_mul_cancel
    have hp := PowerSeries.one_sub_two_X_sub_X_sq_mul_pellGenSeries ℤ
    have ht := one_sub_sum_mul_FSeries (show 1 ≤ 3 by omega)
    have hIcc3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc3] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at ht
    have h1 : (1 - ((X : PowerSeries ℤ) ^ 1 + (X ^ 2 + X ^ 3))) * tribGen * pellGen =
        X * pellGen := by rw [ht]
    have h2 : (1 - 2 * (X : PowerSeries ℤ) - X ^ 2) * pellGen * tribGen = X * tribGen := by rw [hp]
    linear_combination h1 - h2
  set d : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.Iic k, (pell j : ℤ) * (trib (k - j) : ℤ)
  have hd_coeff : ∀ k : ℕ, coeff k (pellGen * tribGen) = d k := fun k ↦ by
    rw [coeff_mul_eq_sum_Iic]; simp only [d, coeff_pellGen, coeff_tribGen]
  have hd0 : coeff 0 (pellGen * tribGen) = 0 := by rw [coeff_zero_mul, coeff_zero_pellGen, zero_mul]
  have hd_step : ∀ k : ℕ, d (k + 2) - d k = (pell (k + 2) : ℤ) - (trib (k + 2) : ℤ) := by
    intro k; have hcoeff := congrArg (coeff (k + 2)) hgf
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_of_coeff_zero hd0 2 (k + 2),
      show k + 2 - 2 = k by omega, hd_coeff, hd_coeff, map_sub] at hcoeff
    simpa only [coeff_pellGen, coeff_tribGen] using hcoeff
  suffices h : ∀ k : ℕ, 2 * d k = (pell (k + 1) : ℤ) - (trib (k + 1) : ℤ) - (trib k : ℤ) from h n
  intro k; induction k using Nat.twoStepInduction with
  | zero => simp [d]
  | one =>
    have hd1 : d 1 = 0 := by simp [d, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
    simp [hd1]
  | more m ih0 ih1 =>
    have hs := hd_step m
    have hp3 : (pell (m + 3) : ℤ) = 2 * (pell (m + 2) : ℤ) + (pell (m + 1) : ℤ) := by
      exact_mod_cast Nat.pell_add_two (n := m + 1)
    have ht3 : (trib (m + 3) : ℤ) = (trib (m + 2) : ℤ) + (trib (m + 1) : ℤ) + (trib m : ℤ) := by
      exact_mod_cast trib_add_three m
    linarith

/-- Corollary `Pell-F-T` (`arXiv:2403.19701v1`, `\eqref{Pell-F-T}`, integer form):
$2 \sum_{K(3,n)} \mathcal{P}_{k_1} F_{k_2} T_{k_3} =
  \mathcal{P}_{n+1} - T_{n+3} - T_{n+2} + 2 F_{n+2}$. -/
theorem conv_pell_fib_trib_two_mul (n : ℕ) :
    2 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
      (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (trib (k 2) : ℤ) =
    (pell (n + 1) : ℤ) - (trib (n + 3) : ℤ) - (trib (n + 2) : ℤ) + 2 * (fib (n + 2) : ℤ) := by
  have h1 := conv_pell_fib_trib_sub n; have h2 := conv_pell_trib_two_mul n
  have ht3 : (trib (n + 3) : ℤ) = (trib (n + 2) : ℤ) + (trib (n + 1) : ℤ) + (trib n : ℤ) := by
    exact_mod_cast trib_add_three n
  linarith

/-- Corollary `Pell-F-T` (`arXiv:2403.19701v1`, `\eqref{Pell-F-T}`, rational form):
$\sum_{K(3,n)} \mathcal{P}_{k_1} F_{k_2} T_{k_3} =
  \frac{1}{2}(\mathcal{P}_{n+1} - T_{n+3} - T_{n+2}) + F_{n+2}$. -/
theorem conv_pell_fib_trib (n : ℕ) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
      (pell (k 0) : ℚ) * (fib (k 1) : ℚ) * (trib (k 2) : ℚ) =
    (1 / 2 : ℚ) * ((pell (n + 1) : ℚ) - (trib (n + 3) : ℚ) - (trib (n + 2) : ℚ)) +
      (fib (n + 2) : ℚ) := by
  have h := half_rat_of_two_mul (conv_pell_fib_trib_two_mul n); push_cast at h; linarith

/-- Iterated Pell--Fibonacci generating-function identity (`arXiv:2403.19701v1`, Section 3.1): for
`1 ≤ r`, $\mathcal{P}(X) F^r(X) = \mathcal{P}(X) - \sum_{s=1}^r F^s(X)$. -/
theorem pellGen_mul_fibGen_pow {r : ℕ} (hr : 1 ≤ r) :
    pellGen * fibGen ^ r = pellGen - ∑ s ∈ Finset.Icc 1 r, fibGen ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => simp [pellGen_mul_fibGen]
  | succ m ih =>
    calc
      pellGen * fibGen ^ (1 + (m + 1)) = (pellGen * fibGen ^ (1 + m)) * fibGen := by
        rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ, mul_assoc]
      _ = (pellGen - ∑ s ∈ Finset.Icc 1 (1 + m), fibGen ^ s) * fibGen := by rw [ih (by omega)]
      _ = pellGen * fibGen - ∑ s ∈ Finset.Icc 1 (1 + m), fibGen ^ (s + 1) := by
        rw [sub_mul, Finset.sum_mul]; simp_rw [← pow_succ]
      _ = pellGen - (fibGen ^ 1 + ∑ s ∈ Finset.Icc 1 (1 + m), fibGen ^ (s + 1)) := by
        rw [pellGen_mul_fibGen, pow_one]; ring
      _ = pellGen - ∑ s ∈ Finset.Icc 1 (1 + (m + 1)), fibGen ^ s := by
        congr 1
        have hIcc' : Finset.Icc 1 (1 + (m + 1)) = insert 1 (Finset.Icc 2 (1 + (m + 1))) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        congr 1
        refine Finset.sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Icc] at hs ⊢; omega
        · simp only [Finset.mem_Icc] at ht
          exact ⟨t - 1, Finset.mem_Icc.mpr (by omega), by omega⟩

/-- Iterated Pell--Fibonacci power convolution (`arXiv:2403.19701v1`, Section 3.1): for `1 ≤ r`,
$\sum_{K(r+1,n)} \mathcal{P}_{k_1} F_{k_2} \cdots F_{k_{r+1}} =
  \mathcal{P}_n - \sum_{s=1}^r \sum_{K(s,n)} F_{k_1} \cdots F_{k_s}$. -/
theorem conv_pell_fib_pow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple (r + 1) n,
      (pell (k 0) : ℤ) * ∏ i : Fin r, (fib (k i.succ) : ℤ) =
    (pell n : ℤ) -
      ∑ s ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.Nat.antidiagonalTuple s n, ∏ i : Fin s, (fib (k i) : ℤ) := by
  have hcoeff := congrArg (coeff n) (pellGen_mul_fibGen_pow hr)
  have hprodL : pellGen * fibGen ^ r =
      ∏ j : Fin (r + 1), Fin.cons pellGen (fun _ : Fin r ↦ fibGen) j := by
    rw [Fin.prod_univ_succ]; simp
  have hprodR : ∀ s : ℕ, fibGen ^ s = ∏ _ : Fin s, fibGen := fun _ ↦ by simp
  rw [hprodL, coeff_prod_eq_sum_antidiagonalTuple, map_sub, map_sum] at hcoeff
  simp_rw [hprodR, coeff_prod_eq_sum_antidiagonalTuple] at hcoeff
  simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, coeff_pellGen,
    coeff_fibGen] using hcoeff

private lemma five_mul_conv_fib_sq {n : ℕ} (hn : 1 ≤ n) :
    5 * ∑ k ∈ Finset.Nat.antidiagonalTuple 2 n, (fib (k 0) : ℤ) * (fib (k 1) : ℤ) =
      ((n : ℤ) - 1) * (fib n : ℤ) + 2 * (n : ℤ) * (fib (n - 1) : ℤ) := by
  set c : ℕ → ℤ :=
    fun k ↦ ∑ t ∈ Finset.Nat.antidiagonalTuple 2 k, (fib (t 0) : ℤ) * (fib (t 1) : ℤ)
  have hc_coeff : ∀ k : ℕ, coeff k (fibGen ^ 2) = c k := fun k ↦ by
    have h2 : fibGen ^ 2 = ∏ _ : Fin 2, fibGen := by simp
    rw [h2, coeff_prod_eq_sum_antidiagonalTuple]; simp only [c, Fin.prod_univ_two, coeff_fibGen]
  have hc0 : coeff 0 (fibGen ^ 2) = 0 := by
    rw [pow_two, coeff_zero_mul, coeff_zero_FSeries, zero_mul]
  have hgf : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 2 = X * fibGen := by
    calc
      (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 2 =
          ((1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen) * fibGen := by ring
      _ = X * fibGen := by rw [one_sub_X_sub_X_sq_mul_fibGen]
  have hc_step : ∀ k : ℕ, c (k + 2) - c (k + 1) - c k = (fib (k + 1) : ℤ) := by
    intro k; have hcoeff := congrArg (coeff (k + 2)) hgf
    have hmul : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 2 =
        fibGen ^ 2 - (X : PowerSeries ℤ) ^ 1 * fibGen ^ 2 -
          (X : PowerSeries ℤ) ^ 2 * fibGen ^ 2 := by ring
    rw [hmul, map_sub, map_sub, coeff_X_pow_mul_of_coeff_zero hc0 1 (k + 2),
      coeff_X_pow_mul_of_coeff_zero hc0 2 (k + 2), show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega, hc_coeff, hc_coeff, hc_coeff,
      show (X : PowerSeries ℤ) * fibGen = (X : PowerSeries ℤ) ^ 1 * fibGen by rw [pow_one],
      coeff_X_pow_mul_of_coeff_zero (coeff_zero_FSeries 2) 1 (k + 2),
      show k + 2 - 1 = k + 1 by omega] at hcoeff
    simpa only [coeff_fibGen] using hcoeff
  have hc2 : c 2 = 1 := by
    rw [← hc_coeff, pow_two, coeff_mul_eq_sum_Iic]
    simp [show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide]
  suffices h : ∀ k : ℕ, 1 ≤ k →
      5 * c k = ((k : ℤ) - 1) * (fib k : ℤ) + 2 * (k : ℤ) * (fib (k - 1) : ℤ) from h n hn
  intro k hk; induction k using Nat.twoStepInduction with
  | zero => omega
  | one =>
    have h0 := hc_step 0; have hc_base : c 0 = 0 := by rw [← hc_coeff, hc0]
    simp only [zero_add, Nat.fib_one, Nat.cast_one] at h0
    have hc1 : c 1 = 0 := by linarith
    simp [hc1]
  | more m ih0 ih1 =>
    rcases m with _ | r
    · simp [hc2]
    · set s := r + 1; have hs := hc_step s
      have ihr0 := ih0 (by omega); have ihr1 := ih1 (by omega)
      have hf3 := fib_add_two_cast s; have hf2 := fib_add_two_cast r
      rw [show r + 2 = s + 1 by omega, show r + 1 = s by omega] at hf2
      rw [show s - 1 = r by omega] at ihr0; rw [show s + 1 - 1 = s by omega] at ihr1
      rw [show s + 2 - 1 = s + 1 by omega]
      have hsc : (s : ℤ) = (r : ℤ) + 1 := by simp [s]
      push_cast at ihr0 ihr1 ⊢; rw [hsc] at ihr0 ihr1 ⊢
      linear_combination 5 * hs + ihr1 + ihr0 - ((r : ℤ) + 2) * hf3 - (2 * (r : ℤ) + 2) * hf2

private lemma fifty_mul_conv_fib_cube {n : ℕ} (hn : 2 ≤ n) :
    50 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (fib (k 0) : ℤ) * (fib (k 1) : ℤ) * (fib (k 2) : ℤ) =
      (5 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 2) * (fib (n - 1) : ℤ) +
        (5 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 2) * (fib (n - 2) : ℤ) := by
  set d : ℕ → ℤ := fun k ↦ ∑ t ∈ Finset.Nat.antidiagonalTuple 3 k,
      (fib (t 0) : ℤ) * (fib (t 1) : ℤ) * (fib (t 2) : ℤ)
  set c : ℕ → ℤ := fun k ↦ ∑ t ∈ Finset.Nat.antidiagonalTuple 2 k, (fib (t 0) : ℤ) * (fib (t 1) : ℤ)
  have hd_coeff : ∀ k : ℕ, coeff k (fibGen ^ 3) = d k := fun k ↦ by
    have h3 : fibGen ^ 3 = ∏ _ : Fin 3, fibGen := by simp
    rw [h3, coeff_prod_eq_sum_antidiagonalTuple]
    simp only [d, Fin.prod_univ_three, mul_assoc, coeff_fibGen]
  have hc_coeff : ∀ k : ℕ, coeff k (fibGen ^ 2) = c k := fun k ↦ by
    have h2 : fibGen ^ 2 = ∏ _ : Fin 2, fibGen := by simp
    rw [h2, coeff_prod_eq_sum_antidiagonalTuple]; simp only [c, Fin.prod_univ_two, coeff_fibGen]
  have hd0 : coeff 0 (fibGen ^ 3) = 0 := by
    rw [pow_succ, coeff_zero_mul, coeff_zero_FSeries, mul_zero]
  have hc0 : coeff 0 (fibGen ^ 2) = 0 := by
    rw [pow_two, coeff_zero_mul, coeff_zero_FSeries, zero_mul]
  have hgf : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 3 = X * fibGen ^ 2 := by
    calc
      (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 3 =
          ((1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen) * fibGen ^ 2 := by ring
      _ = X * fibGen ^ 2 := by rw [one_sub_X_sub_X_sq_mul_fibGen]
  have hd_step : ∀ k : ℕ, d (k + 2) - d (k + 1) - d k = c (k + 1) := by
    intro k; have hcoeff := congrArg (coeff (k + 2)) hgf
    have hmul : (1 - (X : PowerSeries ℤ) - X ^ 2) * fibGen ^ 3 =
        fibGen ^ 3 - (X : PowerSeries ℤ) ^ 1 * fibGen ^ 3 -
          (X : PowerSeries ℤ) ^ 2 * fibGen ^ 3 := by ring
    rw [hmul, map_sub, map_sub, coeff_X_pow_mul_of_coeff_zero hd0 1 (k + 2),
      coeff_X_pow_mul_of_coeff_zero hd0 2 (k + 2), show k + 2 - 1 = k + 1 by omega,
      show k + 2 - 2 = k by omega, hd_coeff, hd_coeff, hd_coeff,
      show (X : PowerSeries ℤ) * fibGen ^ 2 = (X : PowerSeries ℤ) ^ 1 * fibGen ^ 2 by rw [pow_one],
      coeff_X_pow_mul_of_coeff_zero hc0 1 (k + 2),
      show k + 2 - 1 = k + 1 by omega, hc_coeff] at hcoeff
    exact hcoeff
  have hd1 : d 1 = 0 := by
    rw [← hd_coeff, show fibGen ^ 3 = fibGen * (fibGen * fibGen) by ring, coeff_mul_eq_sum_Iic]
    simp [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
  have hd2 : d 2 = 0 := by
    have h0 := hd_step 0; have hd_base : d 0 = 0 := by rw [← hd_coeff, hd0]
    have h5 := five_mul_conv_fib_sq (n := 1) (le_refl 1); change 5 * c 1 = _ at h5
    simp only [Nat.cast_one, sub_self, zero_mul, Nat.sub_self, Nat.fib_zero, Nat.cast_zero,
      mul_zero, add_zero] at h5; linarith
  have hd3 : d 3 = 1 := by
    have h1 := hd_step 1; have h5 := five_mul_conv_fib_sq (n := 2) (by omega)
    change 5 * c 2 = _ at h5
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by omega, Nat.fib_two, Nat.fib_one,
      Nat.cast_one] at h5; linarith
  suffices h : ∀ k : ℕ, 2 ≤ k → 50 * d k = (5 * (k : ℤ) ^ 2 - 9 * (k : ℤ) - 2) *
      (fib (k - 1) : ℤ) + (5 * (k : ℤ) ^ 2 - 3 * (k : ℤ) - 2) * (fib (k - 2) : ℤ) from h n hn
  intro k hk; induction k using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more m ih0 ih1 =>
    rcases m with _ | _ | r
    · simp [hd2]
    · simp [hd3]
    · set s := r + 2; have hs := hd_step s
      have ihr0 := ih0 (by omega); have ihr1 := ih1 (by omega)
      have hc3 := five_mul_conv_fib_sq (n := s + 1) (by omega)
      have hf3 := fib_add_two_cast (r + 1); have hf2 := fib_add_two_cast r
      rw [show r + 1 + 2 = s + 1 by omega, show r + 1 + 1 = s by omega] at hf3
      rw [show r + 2 = s by omega] at hf2
      rw [show s - 1 = r + 1 by omega, show s - 2 = r by omega] at ihr0
      rw [show s + 1 - 1 = s by omega, show s + 1 - 2 = r + 1 by omega] at ihr1
      rw [show s + 1 - 1 = s by omega] at hc3
      rw [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega]
      change 5 * c (s + 1) = _ at hc3
      have hsc : (s : ℤ) = (r : ℤ) + 2 := by simp [s]
      push_cast at ihr0 ihr1 hc3 ⊢; rw [hsc] at ihr0 ihr1 hc3 ⊢
      linear_combination 50 * hs + ihr1 + ihr0 + 10 * hc3 -
        (5 * (r : ℤ) ^ 2 + 21 * (r : ℤ) + 22) * hf3 - (5 * (r : ℤ) ^ 2 + 17 * (r : ℤ) + 12) * hf2

/-- Special case `r = 2` (`arXiv:2403.19701v1`, Section 3.1, integer form): for `1 ≤ n`,
$5 \sum_{K(3,n)} \mathcal{P}_{k_1} F_{k_2} F_{k_3} =
  5 \mathcal{P}_n - 5 F_n - ((n - 1) F_n + 2 n F_{n-1})$. -/
theorem conv_pell_fib_sq_five_mul {n : ℕ} (hn : 1 ≤ n) :
    5 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (fib (k 2) : ℤ) =
      5 * (pell n : ℤ) - 5 * (fib n : ℤ) -
        (((n : ℤ) - 1) * (fib n : ℤ) + 2 * (n : ℤ) * (fib (n - 1) : ℤ)) := by
  have hpow := conv_pell_fib_pow (r := 2) (by omega) n
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by omega)] at hpow
  have hs1 :
      ∑ k ∈ Finset.Nat.antidiagonalTuple 1 n, ∏ i : Fin 1, (fib (k i) : ℤ) = (fib n : ℤ) := by
    rw [Finset.Nat.antidiagonalTuple_one]; simp
  have hL : ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (pell (k 0) : ℤ) * ∏ i : Fin 2, (fib (k i.succ) : ℤ) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (fib (k 2) : ℤ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Fin.prod_univ_two, mul_assoc]
  have h2' : 5 * ∑ k ∈ Finset.Nat.antidiagonalTuple 2 n, ∏ i : Fin 2, (fib (k i) : ℤ) =
      ((n : ℤ) - 1) * (fib n : ℤ) + 2 * (n : ℤ) * (fib (n - 1) : ℤ) := by
    simpa [Fin.prod_univ_two] using five_mul_conv_fib_sq hn
  rw [hL, hs1] at hpow; linarith

/-- Special case `r = 2` (`arXiv:2403.19701v1`, Section 3.1, rational form): for `1 ≤ n`,
$\sum_{K(3,n)} \mathcal{P}_{k_1} F_{k_2} F_{k_3} =
  \mathcal{P}_n - F_n - \frac{1}{5}((n - 1) F_n + 2 n F_{n-1})$. -/
theorem conv_pell_fib_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        (pell (k 0) : ℚ) * (fib (k 1) : ℚ) * (fib (k 2) : ℚ) =
      (pell n : ℚ) - (fib n : ℚ) -
        (1 / 5 : ℚ) * (((n : ℚ) - 1) * (fib n : ℚ) + 2 * (n : ℚ) * (fib (n - 1) : ℚ)) := by
  have hz :
      (5 : ℚ) * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
          (pell (k 0) : ℚ) * (fib (k 1) : ℚ) * (fib (k 2) : ℚ) =
        5 * (pell n : ℚ) - 5 * (fib n : ℚ) -
          (((n : ℚ) - 1) * (fib n : ℚ) + 2 * (n : ℚ) * (fib (n - 1) : ℚ)) := by
    exact_mod_cast conv_pell_fib_sq_five_mul hn
  linarith

/-- Special case `r = 3` (`arXiv:2403.19701v1`, Section 3.1, integer form): for `2 ≤ n`,
$50 \sum_{K(4,n)} \mathcal{P}_{k_1} F_{k_2} F_{k_3} F_{k_4} =
  50 \mathcal{P}_n - 50 F_n - 10 ((n - 1) F_n + 2 n F_{n-1}) -
    ((5 n^2 - 9 n - 2) F_{n-1} + (5 n^2 - 3 n - 2) F_{n-2})$. -/
theorem conv_pell_fib_cube_fifty_mul {n : ℕ} (hn : 2 ≤ n) :
    50 * ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
        (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (fib (k 2) : ℤ) * (fib (k 3) : ℤ) =
      50 * (pell n : ℤ) - 50 * (fib n : ℤ) -
        10 * (((n : ℤ) - 1) * (fib n : ℤ) + 2 * (n : ℤ) * (fib (n - 1) : ℤ)) -
        ((5 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 2) * (fib (n - 1) : ℤ) +
          (5 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 2) * (fib (n - 2) : ℤ)) := by
  have hpow := conv_pell_fib_pow (r := 3) (by omega) n
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc] at hpow
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hpow
  have hs1 :
      ∑ k ∈ Finset.Nat.antidiagonalTuple 1 n, ∏ i : Fin 1, (fib (k i) : ℤ) = (fib n : ℤ) := by
    rw [Finset.Nat.antidiagonalTuple_one]; simp
  have hL : ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
        (pell (k 0) : ℤ) * ∏ i : Fin 3, (fib (k i.succ) : ℤ) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
        (pell (k 0) : ℤ) * (fib (k 1) : ℤ) * (fib (k 2) : ℤ) * (fib (k 3) : ℤ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Fin.prod_univ_three, mul_assoc]
  have h2' : 5 * ∑ k ∈ Finset.Nat.antidiagonalTuple 2 n, ∏ i : Fin 2, (fib (k i) : ℤ) =
      ((n : ℤ) - 1) * (fib n : ℤ) + 2 * (n : ℤ) * (fib (n - 1) : ℤ) := by
    simpa [Fin.prod_univ_two] using five_mul_conv_fib_sq (show 1 ≤ n by omega)
  have h3' : 50 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n, ∏ i : Fin 3, (fib (k i) : ℤ) =
      (5 * (n : ℤ) ^ 2 - 9 * (n : ℤ) - 2) * (fib (n - 1) : ℤ) +
        (5 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 2) * (fib (n - 2) : ℤ) := by
    simpa [Fin.prod_univ_three, mul_assoc] using fifty_mul_conv_fib_cube hn
  rw [hL, hs1] at hpow; linarith

/-- Special case `r = 3` (`arXiv:2403.19701v1`, Section 3.1, rational form): for `2 ≤ n`,
$\sum_{K(4,n)} \mathcal{P}_{k_1} F_{k_2} F_{k_3} F_{k_4} =
  \mathcal{P}_n - F_n - \frac{1}{5}((n - 1) F_n + 2 n F_{n-1}) -
    \frac{1}{50}((5 n^2 - 9 n - 2) F_{n-1} + (5 n^2 - 3 n - 2) F_{n-2})$. -/
theorem conv_pell_fib_cube {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
        (pell (k 0) : ℚ) * (fib (k 1) : ℚ) * (fib (k 2) : ℚ) * (fib (k 3) : ℚ) =
      (pell n : ℚ) - (fib n : ℚ) -
        (1 / 5 : ℚ) * (((n : ℚ) - 1) * (fib n : ℚ) + 2 * (n : ℚ) * (fib (n - 1) : ℚ)) -
        (1 / 50 : ℚ) *
          ((5 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 2) * (fib (n - 1) : ℚ) +
            (5 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) * (fib (n - 2) : ℚ)) := by
  have hz :
      (50 : ℚ) * ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
          (pell (k 0) : ℚ) * (fib (k 1) : ℚ) * (fib (k 2) : ℚ) * (fib (k 3) : ℚ) =
        50 * (pell n : ℚ) - 50 * (fib n : ℚ) -
          10 * (((n : ℚ) - 1) * (fib n : ℚ) + 2 * (n : ℚ) * (fib (n - 1) : ℚ)) -
          ((5 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 2) * (fib (n - 1) : ℚ) +
            (5 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) * (fib (n - 2) : ℚ)) := by
    exact_mod_cast conv_pell_fib_cube_fifty_mul hn
  linarith

/-! ### Section 3.2: Convolution of three Fibonacci $m$-step sequences -/

/-- Theorem `main_thm_mult` (`arXiv:2403.19701v1`, Section 3.2): for `1 ≤ m`, `1 ≤ p`, `1 ≤ q`,
$X^{2m+p} (1 - X^p)(1 - X^q) F^{(m)}(X) F^{(m+p)}(X) F^{(m+p+q)}(X) =
  X^m (1 - X)(1 - X^p) F^{(m)}(X) F^{(m+p+q)}(X) - (1 - X)^2 (F^{(m+p)}(X) - F^{(m)}(X))$. -/
theorem triple_fibStep_genSeries {m p q : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (X : PowerSeries ℤ) ^ (2 * m + p) * (1 - X ^ p) * (1 - X ^ q) *
        FSeries m * FSeries (m + p) * FSeries (m + p + q) =
      (X : PowerSeries ℤ) ^ m * (1 - X) * (1 - X ^ p) * FSeries m * FSeries (m + p + q) -
        (1 - X) ^ 2 * (FSeries (m + p) - FSeries m) := by
  have _ := hp; have _ := hq
  have h1 := FSeries_add_sub_eq hm p; have h2 := FSeries_add_sub_eq (show 1 ≤ m + p by omega) q
  set Sp : PowerSeries ℤ := ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k)
  set Sq : PowerSeries ℤ := ∑ k ∈ Finset.range q, (X : PowerSeries ℤ) ^ (m + p + k)
  have hSp : (1 - (X : PowerSeries ℤ)) * Sp = (X : PowerSeries ℤ) ^ m * (1 - X ^ p) :=
    one_sub_X_mul_range_shift m p
  have hSq : (1 - (X : PowerSeries ℤ)) * Sq = (X : PowerSeries ℤ) ^ (m + p) * (1 - X ^ q) :=
    one_sub_X_mul_range_shift (m + p) q
  have hcore : Sp * Sq * FSeries m * FSeries (m + p) * FSeries (m + p + q) =
      Sp * FSeries m * FSeries (m + p + q) - (FSeries (m + p) - FSeries m) := by
    calc
      Sp * Sq * FSeries m * FSeries (m + p) * FSeries (m + p + q) =
          Sp * FSeries m * (Sq * FSeries (m + p) * FSeries (m + p + q)) := by ring
      _ = Sp * FSeries m * (FSeries (m + p + q) - FSeries (m + p)) := by rw [← h2]
      _ = Sp * FSeries m * FSeries (m + p + q) - (Sp * FSeries m * FSeries (m + p)) := by ring
      _ = Sp * FSeries m * FSeries (m + p + q) - (FSeries (m + p) - FSeries m) := by rw [← h1]
  have hmul := congrArg ((1 - (X : PowerSeries ℤ)) ^ 2 * ·) hcore
  have hexp : (X : PowerSeries ℤ) ^ (2 * m + p) =
      (X : PowerSeries ℤ) ^ m * (X : PowerSeries ℤ) ^ (m + p) := by
    rw [← pow_add, show m + (m + p) = 2 * m + p by omega]
  calc
    (X : PowerSeries ℤ) ^ (2 * m + p) * (1 - X ^ p) * (1 - X ^ q) *
        FSeries m * FSeries (m + p) * FSeries (m + p + q) =
      ((1 - (X : PowerSeries ℤ)) * Sp) * ((1 - (X : PowerSeries ℤ)) * Sq) *
        FSeries m * FSeries (m + p) * FSeries (m + p + q) := by rw [hSp, hSq, hexp]; ring
    _ = (1 - (X : PowerSeries ℤ)) ^ 2 *
          (Sp * Sq * FSeries m * FSeries (m + p) * FSeries (m + p + q)) := by ring
    _ = (1 - (X : PowerSeries ℤ)) ^ 2 *
          (Sp * FSeries m * FSeries (m + p + q) - (FSeries (m + p) - FSeries m)) := hmul
    _ = (1 - (X : PowerSeries ℤ)) * ((1 - (X : PowerSeries ℤ)) * Sp) *
          FSeries m * FSeries (m + p + q) -
          (1 - (X : PowerSeries ℤ)) ^ 2 * (FSeries (m + p) - FSeries m) := by ring
    _ = (X : PowerSeries ℤ) ^ m * (1 - X) * (1 - X ^ p) * FSeries m * FSeries (m + p + q) -
          (1 - X) ^ 2 * (FSeries (m + p) - FSeries m) := by rw [hSp]; ring

/-- Case `p = q = 1` of `main_thm_mult` (`arXiv:2403.19701v1`,
`\eqref{eq:FmFm+1Fm+2=FmFM+2-Fm+1+Fm}`):
$X^{2m+1} F^{(m)}(X) F^{(m+1)}(X) F^{(m+2)}(X) =
  X^m F^{(m)}(X) F^{(m+2)}(X) - F^{(m+1)}(X) + F^{(m)}(X)$. -/
theorem triple_fibStep_consec_genSeries {m : ℕ} (hm : 1 ≤ m) :
    (X : PowerSeries ℤ) ^ (2 * m + 1) * FSeries m * FSeries (m + 1) * FSeries (m + 2) =
      (X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 2) - FSeries (m + 1) + FSeries m := by
  have h := triple_fibStep_genSeries hm (le_refl 1) (le_refl 1)
  simp only [pow_one, show m + 1 + 1 = m + 2 by omega] at h
  have hfact :
      (1 - (X : PowerSeries ℤ)) * ((1 - (X : PowerSeries ℤ)) *
          ((X : PowerSeries ℤ) ^ (2 * m + 1) * FSeries m * FSeries (m + 1) * FSeries (m + 2))) =
        (1 - (X : PowerSeries ℤ)) * ((1 - (X : PowerSeries ℤ)) *
          ((X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 2) -
            FSeries (m + 1) + FSeries m)) := by
    calc
      (1 - (X : PowerSeries ℤ)) * ((1 - (X : PowerSeries ℤ)) *
          ((X : PowerSeries ℤ) ^ (2 * m + 1) * FSeries m * FSeries (m + 1) * FSeries (m + 2))) =
        (X : PowerSeries ℤ) ^ (2 * m + 1) * (1 - X) * (1 - X) *
          FSeries m * FSeries (m + 1) * FSeries (m + 2) := by ring
      _ = (X : PowerSeries ℤ) ^ m * (1 - X) * (1 - X) * FSeries m * FSeries (m + 2) -
            (1 - X) ^ 2 * (FSeries (m + 1) - FSeries m) := h
      _ = (1 - (X : PowerSeries ℤ)) * ((1 - (X : PowerSeries ℤ)) *
            ((X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 2) -
              FSeries (m + 1) + FSeries m)) := by ring
  exact one_sub_X_mul_cancel (one_sub_X_mul_cancel hfact)

/-- Generating-function identity in Theorem `th:x^mF^mF^m+1F^p` (`arXiv:2403.19701v1`, Section 3.2):
$X^m F^{(m)}(X) F^{(m+1)}(X) F^{(p)}(X) = F^{(p)}(X) F^{(m+1)}(X) - F^{(p)}(X) F^{(m)}(X)$. -/
theorem fibStep_succ_mul_genSeries {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 1) * FSeries p =
      FSeries p * FSeries (m + 1) - FSeries p * FSeries m := by
  have _ := hp
  calc
    (X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 1) * FSeries p =
        FSeries p * ((X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 1)) := by ring
    _ = FSeries p * (FSeries (m + 1) - FSeries m) := by rw [← FSeries_succ_sub_eq hm]
    _ = FSeries p * FSeries (m + 1) - FSeries p * FSeries m := by ring

/-- Theorem `th:x^mF^mF^m+1F^p` (`arXiv:2403.19701v1`, Section 3.2): for `1 ≤ p`, `1 ≤ m`, `m ≤ n`,
$\sum_{K(3,n-m)} F_{k_1}^{(m)} F_{k_2}^{(m+1)} F_{k_3}^{(p)} =
  \sum_{j=0}^n F_j^{(p)} F_{n-j}^{(m+1)} - \sum_{j=0}^n F_j^{(p)} F_{n-j}^{(m)}$. -/
theorem conv_fibStep_succ_mul {p m n : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hn : m ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - m),
      (fibStep m (k 0) : ℤ) * (fibStep (m + 1) (k 1) : ℤ) * (fibStep p (k 2) : ℤ) =
    (∑ j ∈ Finset.Iic n, (fibStep p j : ℤ) * (fibStep (m + 1) (n - j) : ℤ)) -
      ∑ j ∈ Finset.Iic n, (fibStep p j : ℤ) * (fibStep m (n - j) : ℤ) := by
  have _ := hn; have hcoeff := congrArg (coeff n) (fibStep_succ_mul_genSeries hp hm)
  rw [coeff_X_pow_mul₃ (FSeries m) (FSeries (m + 1)) (FSeries p) (coeff_zero_FSeries m) m n,
    map_sub, coeff_mul_eq_sum_Iic, coeff_mul_eq_sum_Iic] at hcoeff
  simpa only [PowerSeries.coeff_fibStepGenSeries] using hcoeff

/-- Theorem `thrm:FTQ=Q+Q-T+F` (`arXiv:2403.19701v1`, `\eqref{eq:FTQ=Q+Q-T+F}`):
$\sum_{K(3,n)} F_{k_1} T_{k_2} Q_{k_3} = Q_{n+4} + Q_{n+2} - T_{n+5} + F_{n+3}$. -/
theorem conv_fib_trib_tetra (n : ℕ) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
      (fib (k 0) : ℤ) * (trib (k 1) : ℤ) * (tetra (k 2) : ℤ) =
    (tetra (n + 4) : ℤ) + (tetra (n + 2) : ℤ) - (trib (n + 5) : ℤ) + (fib (n + 3) : ℤ) := by
  have hcoeff := congrArg (coeff (n + 5)) (triple_fibStep_consec_genSeries (m := 2) (by omega))
  change coeff (n + 5) ((X : PowerSeries ℤ) ^ 5 * fibGen * tribGen * tetraGen) =
    coeff (n + 5) ((X : PowerSeries ℤ) ^ 2 * fibGen * tetraGen - tribGen + fibGen) at hcoeff
  rw [coeff_X_pow_mul₃ fibGen tribGen tetraGen (coeff_zero_FSeries 2) 5 (n + 5),
    show n + 5 - 5 = n by omega, map_add, map_sub,
    coeff_X_pow_mul₂ fibGen tetraGen (coeff_zero_FSeries 2) 2 (n + 5),
    show n + 5 - 2 = n + 3 by omega] at hcoeff
  have hfq := conv_fib_tetra (n + 3)
  rw [show n + 3 + 1 = n + 4 by omega, show n + 3 - 1 = n + 2 by omega] at hfq
  have hf5 := fib_add_two_cast (n + 3)
  simp only [coeff_fibGen, coeff_tribGen, coeff_tetraGen] at hcoeff; linarith

/-- Unlabelled Theorem (`arXiv:2403.19701v1`, Section 3.2, integer form): for `7 ≤ n`,
$2 \sum_{K(3,n-7)} T_{k_1} Q_{k_2} P_{k_3} = (P_n + P_{n-2} + P_{n-4} + T_n - T_{n-2}) - 2 Q_n$. -/
theorem conv_trib_tetra_penta_two_mul {n : ℕ} (hn : 7 ≤ n) :
    2 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 7),
        (trib (k 0) : ℤ) * (tetra (k 1) : ℤ) * (penta (k 2) : ℤ) =
      ((penta n : ℤ) + (penta (n - 2) : ℤ) + (penta (n - 4) : ℤ) +
        (trib n : ℤ) - (trib (n - 2) : ℤ)) - 2 * (tetra n : ℤ) := by
  have hcoeff := congrArg (coeff n) (triple_fibStep_consec_genSeries (m := 3) (by omega))
  change coeff n ((X : PowerSeries ℤ) ^ 7 * tribGen * tetraGen * pentaGen) =
    coeff n ((X : PowerSeries ℤ) ^ 3 * tribGen * pentaGen - tetraGen + tribGen) at hcoeff
  rw [coeff_X_pow_mul₃ tribGen tetraGen pentaGen (coeff_zero_FSeries 3) 7 n, map_add, map_sub,
    coeff_X_pow_mul₂ tribGen pentaGen (coeff_zero_FSeries 3) 3 n] at hcoeff
  have htp := conv_trib_penta (n - 3)
  rw [show n - 3 + 3 = n by omega, show n - 3 + 1 = n - 2 by omega,
    show n - 3 - 1 = n - 4 by omega] at htp
  simp only [coeff_tribGen, coeff_tetraGen, coeff_pentaGen] at hcoeff; linarith

/-- Unlabelled Theorem (`arXiv:2403.19701v1`, Section 3.2, rational form): for `7 ≤ n`,
$\sum_{K(3,n-7)} T_{k_1} Q_{k_2} P_{k_3} =
  \frac{1}{2}(P_n + P_{n-2} + P_{n-4} + T_n - T_{n-2}) - Q_n$. -/
theorem conv_trib_tetra_penta {n : ℕ} (hn : 7 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 7),
        (trib (k 0) : ℚ) * (tetra (k 1) : ℚ) * (penta (k 2) : ℚ) =
      (1 / 2 : ℚ) *
        ((penta n : ℚ) + (penta (n - 2) : ℚ) + (penta (n - 4) : ℚ) +
          (trib n : ℚ) - (trib (n - 2) : ℚ)) - (tetra n : ℚ) := by
  have h := half_rat_of_two_mul (conv_trib_tetra_penta_two_mul hn); push_cast at h; linarith

/-- Theorem `th:FQP_conv` (`arXiv:2403.19701v1`, `\eqref{eq:conv_FQP}`, integer form): for `5 ≤ n`,
$2 \sum_{K(3,n-5)} F_{k_1} Q_{k_2} P_{k_3} =
  -2 Q_n - 2 Q_{n-2} + (P_{n+1} + P_{n-2} - F_{n+1}) + 2 F_n$. -/
theorem conv_fib_tetra_penta_two_mul {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 5),
        (fib (k 0) : ℤ) * (tetra (k 1) : ℤ) * (penta (k 2) : ℤ) =
      -2 * (tetra n : ℤ) - 2 * (tetra (n - 2) : ℤ) +
        ((penta (n + 1) : ℤ) + (penta (n - 2) : ℤ) - (fib (n + 1) : ℤ)) +
        2 * (fib n : ℤ) := by
  have hgf : (X : PowerSeries ℤ) ^ 5 * fibGen * tetraGen * pentaGen =
      (X : PowerSeries ℤ) ^ 1 * fibGen * pentaGen -
        (X : PowerSeries ℤ) ^ 1 * fibGen * tetraGen := by
    have h := fibStep_succ_mul_genSeries (p := 2) (m := 4) (by omega) (by omega)
    calc
      (X : PowerSeries ℤ) ^ 5 * fibGen * tetraGen * pentaGen =
          (X : PowerSeries ℤ) * ((X : PowerSeries ℤ) ^ 4 * tetraGen * pentaGen * fibGen) := by ring
      _ = (X : PowerSeries ℤ) * (fibGen * pentaGen - fibGen * tetraGen) := by rw [h]
      _ = (X : PowerSeries ℤ) ^ 1 * fibGen * pentaGen -
            (X : PowerSeries ℤ) ^ 1 * fibGen * tetraGen := by ring
  have hcoeff := congrArg (coeff n) hgf
  rw [coeff_X_pow_mul₃ fibGen tetraGen pentaGen (coeff_zero_FSeries 2) 5 n, map_sub,
    coeff_X_pow_mul₂ fibGen pentaGen (coeff_zero_FSeries 2) 1 n,
    coeff_X_pow_mul₂ fibGen tetraGen (coeff_zero_FSeries 2) 1 n] at hcoeff
  have hfp := conv_fib_penta (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 - 1 = n - 2 by omega] at hfp
  have hfq := conv_fib_tetra (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hfq
  simp only [coeff_fibGen, coeff_tetraGen, coeff_pentaGen] at hcoeff; linarith

/-- Theorem `th:FQP_conv` (`arXiv:2403.19701v1`, `\eqref{eq:conv_FQP}`, rational form): for `5 ≤ n`,
$\sum_{K(3,n-5)} F_{k_1} Q_{k_2} P_{k_3} =
  -Q_n - Q_{n-2} + \frac{1}{2}(P_{n+1} + P_{n-2} - F_{n+1}) + F_n$. -/
theorem conv_fib_tetra_penta {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 5),
        (fib (k 0) : ℚ) * (tetra (k 1) : ℚ) * (penta (k 2) : ℚ) =
      -(tetra n : ℚ) - (tetra (n - 2) : ℚ) +
        (1 / 2 : ℚ) * ((penta (n + 1) : ℚ) + (penta (n - 2) : ℚ) - (fib (n + 1) : ℚ)) +
        (fib n : ℚ) := by
  have h := half_rat_of_two_mul (conv_fib_tetra_penta_two_mul hn); push_cast at h; linarith

/-- Theorem `th:FTP_conv` (`arXiv:2403.19701v1`, Section 3.2, integer form): for `5 ≤ n`,
$2 \sum_{K(3,n-5)} F_{k_1} T_{k_2} P_{k_3} =
  P_n - P_{n-1} + P_{n-2} - T_n - T_{n-2} + F_{n-1}$. -/
theorem conv_fib_trib_penta_two_mul {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 5),
        (fib (k 0) : ℤ) * (trib (k 1) : ℤ) * (penta (k 2) : ℤ) =
      (penta n : ℤ) - (penta (n - 1) : ℤ) + (penta (n - 2) : ℤ) -
        (trib n : ℤ) - (trib (n - 2) : ℤ) + (fib (n - 1) : ℤ) := by
  have hgf : (X : PowerSeries ℤ) ^ 5 * fibGen * tribGen * pentaGen =
      (X : PowerSeries ℤ) ^ 3 * tribGen * pentaGen -
        (X : PowerSeries ℤ) ^ 3 * fibGen * pentaGen := by
    have h := fibStep_succ_mul_genSeries (p := 5) (m := 2) (by omega) (by omega)
    calc
      (X : PowerSeries ℤ) ^ 5 * fibGen * tribGen * pentaGen =
          (X : PowerSeries ℤ) ^ 3 * ((X : PowerSeries ℤ) ^ 2 * fibGen * tribGen * pentaGen) := by
        ring
      _ = (X : PowerSeries ℤ) ^ 3 * (pentaGen * tribGen - pentaGen * fibGen) := by rw [h]
      _ = (X : PowerSeries ℤ) ^ 3 * tribGen * pentaGen -
            (X : PowerSeries ℤ) ^ 3 * fibGen * pentaGen := by ring
  have hcoeff := congrArg (coeff n) hgf
  rw [coeff_X_pow_mul₃ fibGen tribGen pentaGen (coeff_zero_FSeries 2) 5 n, map_sub,
    coeff_X_pow_mul₂ tribGen pentaGen (coeff_zero_FSeries 3) 3 n,
    coeff_X_pow_mul₂ fibGen pentaGen (coeff_zero_FSeries 2) 3 n] at hcoeff
  have htp := conv_trib_penta (n - 3)
  rw [show n - 3 + 3 = n by omega, show n - 3 + 1 = n - 2 by omega,
    show n - 3 - 1 = n - 4 by omega] at htp
  have hfp := conv_fib_penta (n - 3)
  rw [show n - 3 + 2 = n - 1 by omega, show n - 3 - 1 = n - 4 by omega] at hfp
  simp only [coeff_fibGen, coeff_tribGen, coeff_pentaGen] at hcoeff; linarith

/-- Theorem `th:FTP_conv` (`arXiv:2403.19701v1`, Section 3.2, rational form): for `5 ≤ n`,
$\sum_{K(3,n-5)} F_{k_1} T_{k_2} P_{k_3} =
  \frac{1}{2}(P_n - P_{n-1} + P_{n-2} - T_n - T_{n-2} + F_{n-1})$. -/
theorem conv_fib_trib_penta {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 3 (n - 5),
        (fib (k 0) : ℚ) * (trib (k 1) : ℚ) * (penta (k 2) : ℚ) =
      (1 / 2 : ℚ) *
        ((penta n : ℚ) - (penta (n - 1) : ℚ) + (penta (n - 2) : ℚ) -
          (trib n : ℚ) - (trib (n - 2) : ℚ) + (fib (n - 1) : ℚ)) := by
  have h := half_rat_of_two_mul (conv_fib_trib_penta_two_mul hn); push_cast at h; linarith

/-! ### Section 3.3: Convolutions of four Fibonacci $m$-step sequences -/

/-- Unlabelled Theorem (`arXiv:2403.19701v1`, `\eqref{eq:quad_conv_consecutive}`): for `1 ≤ m`,
$X^{2m+1} F^{(m)}(X) F^{(m+1)}(X) F^{(m+2)}(X) F^{(m+3)}(X) =
  X^m F^{(m)}(X) F^{(m+2)}(X) F^{(m+3)}(X) - F^{(m+1)}(X) F^{(m+3)}(X) +
    F^{(m)}(X) F^{(m+3)}(X)$. -/
theorem quad_fibStep_consec_genSeries {m : ℕ} (hm : 1 ≤ m) :
    (X : PowerSeries ℤ) ^ (2 * m + 1) *
        FSeries m * FSeries (m + 1) * FSeries (m + 2) * FSeries (m + 3) =
      (X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 2) * FSeries (m + 3) -
        FSeries (m + 1) * FSeries (m + 3) + FSeries m * FSeries (m + 3) := by
  have h := congrArg (· * FSeries (m + 3)) (triple_fibStep_consec_genSeries hm)
  simpa [sub_mul, add_mul] using h

/-- Unlabelled Theorem (`arXiv:2403.19701v1`, Section 3.3, integer form): for `5 ≤ n`,
$2 \sum_{K(4,n-5)} F_{k_1} T_{k_2} Q_{k_3} P_{k_4} =
  (P_{n+4} - P_{n+3} + P_{n+2} + T_{n+3} + T_{n+1} - F_n) - 2 Q_{n+3} - 2 Q_{n+1}$. -/
theorem conv_fib_trib_tetra_penta_two_mul {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ k ∈ Finset.Nat.antidiagonalTuple 4 (n - 5),
        (fib (k 0) : ℤ) * (trib (k 1) : ℤ) * (tetra (k 2) : ℤ) * (penta (k 3) : ℤ) =
      ((penta (n + 4) : ℤ) - (penta (n + 3) : ℤ) + (penta (n + 2) : ℤ) +
        (trib (n + 3) : ℤ) + (trib (n + 1) : ℤ) - (fib n : ℤ)) -
        2 * (tetra (n + 3) : ℤ) - 2 * (tetra (n + 1) : ℤ) := by
  have hcoeff := congrArg (coeff n) (quad_fibStep_consec_genSeries (m := 2) (by omega))
  change coeff n ((X : PowerSeries ℤ) ^ 5 * fibGen * tribGen * tetraGen * pentaGen) =
    coeff n ((X : PowerSeries ℤ) ^ 2 * fibGen * tetraGen * pentaGen -
      tribGen * pentaGen + fibGen * pentaGen) at hcoeff
  rw [coeff_X_pow_mul₄ fibGen tribGen tetraGen pentaGen (coeff_zero_FSeries 2) 5 n,
    map_add, map_sub,
    coeff_X_pow_mul₃ fibGen tetraGen pentaGen (coeff_zero_FSeries 2) 2 n,
    coeff_mul_eq_sum_Iic, coeff_mul_eq_sum_Iic] at hcoeff
  have hfqp := conv_fib_tetra_penta_two_mul (n := n + 3) (by omega)
  rw [show n + 3 - 5 = n - 2 by omega, show n + 3 + 1 = n + 4 by omega,
    show n + 3 - 2 = n + 1 by omega] at hfqp
  have htp := conv_trib_penta n; have hfp := conv_fib_penta n
  have hf4 := fib_add_two_cast (n + 2); have hf3 := fib_add_two_cast (n + 1)
  have hf2 := fib_add_two_cast n
  simp only [coeff_fibGen, coeff_tribGen, coeff_tetraGen, coeff_pentaGen] at hcoeff; linarith

/-- Unlabelled Theorem (`arXiv:2403.19701v1`, Section 3.3, rational form): for `5 ≤ n`,
$\sum_{K(4,n-5)} F_{k_1} T_{k_2} Q_{k_3} P_{k_4} =
  \frac{1}{2}(P_{n+4} - P_{n+3} + P_{n+2} + T_{n+3} + T_{n+1} - F_n) - Q_{n+3} - Q_{n+1}$. -/
theorem conv_fib_trib_tetra_penta {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 4 (n - 5),
        (fib (k 0) : ℚ) * (trib (k 1) : ℚ) * (tetra (k 2) : ℚ) * (penta (k 3) : ℚ) =
      (1 / 2 : ℚ) *
        ((penta (n + 4) : ℚ) - (penta (n + 3) : ℚ) + (penta (n + 2) : ℚ) +
          (trib (n + 3) : ℚ) + (trib (n + 1) : ℚ) - (fib n : ℚ)) -
        (tetra (n + 3) : ℚ) - (tetra (n + 1) : ℚ) := by
  have h := half_rat_of_two_mul (conv_fib_trib_tetra_penta_two_mul hn); push_cast at h; linarith

/-- Generating-function identity (`arXiv:2403.19701v1`, `\eqref{eq:FTQP=(T-F)(P-Q)}`):
$X^6 F(X) T(X) Q(X) P(X) = (T(X) - F(X)) (P(X) - Q(X))$. -/
theorem fib_trib_tetra_penta_genSeries :
    (X : PowerSeries ℤ) ^ 6 * fibGen * tribGen * tetraGen * pentaGen =
      (tribGen - fibGen) * (pentaGen - tetraGen) := by
  have h1 := FSeries_succ_sub_eq (show 1 ≤ 2 by omega)
  have h2 := FSeries_succ_sub_eq (show 1 ≤ 4 by omega)
  calc
    (X : PowerSeries ℤ) ^ 6 * fibGen * tribGen * tetraGen * pentaGen =
        ((X : PowerSeries ℤ) ^ 2 * FSeries 2 * FSeries (2 + 1)) *
          ((X : PowerSeries ℤ) ^ 4 * FSeries 4 * FSeries (4 + 1)) := by ring
    _ = (tribGen - fibGen) * (pentaGen - tetraGen) := by rw [← h1, ← h2]

/-- Theorem `thrm:conv_quad_()()` (`arXiv:2403.19701v1`, Section 3.3, corrected subscript $k_4$):
$\sum_{K(4,n-2m-2)} F_{k_1}^{(m)} F_{k_2}^{(m+1)} F_{k_3}^{(m+2)} F_{k_4}^{(m+3)} =
  \sum_{j=0}^n (F_j^{(m+3)} - F_j^{(m+2)})(F_{n-j}^{(m+1)} - F_{n-j}^{(m)})$. -/
theorem quad_conv_consecutive_diff {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ n) :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 4 (n - 2 * m - 2),
      (fibStep m (k 0) : ℤ) * (fibStep (m + 1) (k 1) : ℤ) *
        (fibStep (m + 2) (k 2) : ℤ) * (fibStep (m + 3) (k 3) : ℤ) =
    ∑ j ∈ Finset.Iic n,
      ((fibStep (m + 3) j : ℤ) - (fibStep (m + 2) j : ℤ)) *
        ((fibStep (m + 1) (n - j) : ℤ) - (fibStep m (n - j) : ℤ)) := by
  have _ := hn
  have hgf :
      (X : PowerSeries ℤ) ^ (2 * m + 2) *
          FSeries m * FSeries (m + 1) * FSeries (m + 2) * FSeries (m + 3) =
        (FSeries (m + 3) - FSeries (m + 2)) * (FSeries (m + 1) - FSeries m) := by
    have h1 := FSeries_succ_sub_eq hm
    have h2 := FSeries_succ_sub_eq (show 1 ≤ m + 2 by omega)
    rw [show m + 2 + 1 = m + 3 by omega] at h2
    have hexp : (X : PowerSeries ℤ) ^ (2 * m + 2) =
        (X : PowerSeries ℤ) ^ (m + 2) * (X : PowerSeries ℤ) ^ m := by
      rw [← pow_add, show m + 2 + m = 2 * m + 2 by omega]
    calc
      (X : PowerSeries ℤ) ^ (2 * m + 2) *
          FSeries m * FSeries (m + 1) * FSeries (m + 2) * FSeries (m + 3) =
        ((X : PowerSeries ℤ) ^ (m + 2) * FSeries (m + 2) * FSeries (m + 3)) *
          ((X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 1)) := by rw [hexp]; ring
      _ = (FSeries (m + 3) - FSeries (m + 2)) * (FSeries (m + 1) - FSeries m) := by rw [← h2, ← h1]
  have hcoeff := congrArg (coeff n) hgf
  rw [coeff_X_pow_mul₄ (FSeries m) (FSeries (m + 1)) (FSeries (m + 2)) (FSeries (m + 3))
      (coeff_zero_FSeries m) (2 * m + 2) n,
    show n - (2 * m + 2) = n - 2 * m - 2 by omega, coeff_mul_eq_sum_Iic] at hcoeff
  simpa only [PowerSeries.coeff_fibStepGenSeries, map_sub] using hcoeff

/-- Counterexample (`m = 1`, `n = 8`) showing that the literal repeated subscript $F^{(m+3)}_{k_3}$
(`k 2` in 0-indexed `Fin 4`) in `main.tex` line 1001 fails: the
literal sum evaluates to `4` while the right-hand side evaluates to `1`. -/
theorem quad_conv_typo_counterexample :
    ∑ k ∈ Finset.Nat.antidiagonalTuple 4 (8 - 2 * 1 - 2),
      (fibStep 1 (k 0) : ℤ) * (fibStep (1 + 1) (k 1) : ℤ) *
        (fibStep (1 + 2) (k 2) : ℤ) * (fibStep (1 + 3) (k 2) : ℤ) ≠
    ∑ j ∈ Finset.Iic 8,
      ((fibStep (1 + 3) j : ℤ) - (fibStep (1 + 2) j : ℤ)) *
        ((fibStep (1 + 1) (8 - j) : ℤ) - (fibStep 1 (8 - j) : ℤ)) := by
  have hf1 : ∀ x : ℕ, fibStep 1 x = if x = 0 then 0 else 1 := Nat.fibStep_one_left
  have hf2 : ∀ x : ℕ, fibStep (1 + 1) x = Nat.fib x := Nat.fibStep_two_left
  have hf3 : ∀ x : ℕ, fibStep (1 + 2) x = trib x := fun _ ↦ rfl
  have hf4 : ∀ x : ℕ, fibStep (1 + 3) x = tetra x := fun x ↦ (Nat.tetranacci_def x).symm
  simp only [hf1, hf2, hf3, hf4]
  have hrhs : ∑ j ∈ Finset.Iic 8, ((tetra j : ℤ) - (trib j : ℤ)) *
      ((Nat.fib (8 - j) : ℤ) - ((if 8 - j = 0 then 0 else 1 : ℕ) : ℤ)) = 1 := by
    rw [show Finset.Iic 8 = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
    simp only [Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one, Finset.mem_insert, zero_ne_one,
      OfNat.zero_ne_ofNat, Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert,
      Nat.tetranacci_zero, trib_zero, sub_self, tsub_zero, OfNat.ofNat_ne_zero,
      ↓reduceIte, zero_mul, OfNat.one_ne_ofNat, Nat.tetranacci_one, trib_one,
      Nat.add_one_sub_one, Nat.reduceEqDiff, Nat.tetranacci_two, trib_two,
      Nat.reduceSub, Nat.tetranacci_three, Nat.cast_ofNat, trib_add_three, zero_add,
      Nat.reduceAdd, add_zero, Nat.tetranacci_add_four, Int.reduceSub, one_mul, Nat.fib_two,
      mul_zero, Nat.fib_one, one_ne_zero, Finset.sum_singleton, tsub_self, Nat.fib_zero]
    decide
  rw [show 8 - 2 * 1 - 2 = 4 by omega, hrhs]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : Fin 4 → ℕ ↦ ((if k 0 = 0 then 0 else 1 : ℕ) : ℤ) * (Nat.fib (k 1) : ℤ) *
      (trib (k 2) : ℤ) * (tetra (k 2) : ℤ))
    (s := ({![1, 1, 1, 1], ![1, 1, 2, 0]} : Finset (Fin 4 → ℕ)))
    (t := Finset.Nat.antidiagonalTuple 4 4)
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Finset.Nat.mem_antidiagonalTuple] <;> decide)
    (fun (x : Fin 4 → ℕ) _ _ ↦ by positivity)
  rw [Finset.sum_pair (by decide)] at hsub
  have hv1 : ((if (![1, 1, 1, 1] : Fin 4 → ℕ) 0 = 0 then 0 else 1 : ℕ) : ℤ) *
      (Nat.fib ((![1, 1, 1, 1] : Fin 4 → ℕ) 1) : ℤ) *
      (trib ((![1, 1, 1, 1] : Fin 4 → ℕ) 2) : ℤ) *
      (tetra ((![1, 1, 1, 1] : Fin 4 → ℕ) 2) : ℤ) = 1 := by simp
  have hv2 : ((if (![1, 1, 2, 0] : Fin 4 → ℕ) 0 = 0 then 0 else 1 : ℕ) : ℤ) *
      (Nat.fib ((![1, 1, 2, 0] : Fin 4 → ℕ) 1) : ℤ) *
      (trib ((![1, 1, 2, 0] : Fin 4 → ℕ) 2) : ℤ) *
      (tetra ((![1, 1, 2, 0] : Fin 4 → ℕ) 2) : ℤ) = 1 := by simp
  linarith

end Papers.arxiv_2403_19701
