module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_11849.BinomialIdentities
public import Papers.arxiv_2411_11849.ComplexHarmonic

import Papers.arxiv_2411_11849.DigammaForwardDiff
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Main Identity (Theorem 1) and Analytic Differentiation of Reciprocal Binomial Series

This module proves the main identity `Theorem 1` (`Eq. (1)`) of Adegoke–Frontczak
(`arXiv:2411.11849v1`) on its exact half-plane of convergence $\mathrm{Re}(z) > -1$ by
combining the trigamma forward-difference expansion (`DigammaForwardDiff`) with Frisch's binomial
identity (`BinomialIdentities`). It also develops the complex derivative formulas and uniform
ball bounds required to differentiate reciprocal binomial series
$\sum_{n=1}^\infty a_n / \binom{n+z}{n}$ term-by-term with respect to $z$.

## Main declarations

- `hasSum_one_div_sq_mul_gammaChoose`, `tsum_one_div_sq_mul_gammaChoose`,
  `hasSum_one_div_sq_mul_gammaChoose_nat`: Theorem 1 (`Eq. (1)`) on
  $\mathrm{Re}(z) > -1$.
- `hasDerivAt_inv_gammaChoose_natCast_add`, `hasDerivAt_harmonicDiff_div_gammaChoose`: first and
  second complex derivatives of $z \mapsto 1 / \binom{n + z}{n}$.
- `norm_harmonicDiff_div_gammaChoose_ball_bound`, `summable_coeff_div_gammaChoose`,
  `summable_coeff_mul_harmonicDiff_div_gammaChoose`, `hasSum_deriv_tsum_div_gammaChoose`,
  `hasSum_second_deriv_tsum_div_gammaChoose`: uniform ball bounds and term-by-term complex
  differentiation for reciprocal binomial series.

## Source correspondence

- `arXiv:2411.11849v1`:
  - Section 1 (`Eq. (1)`, line 102) & Section 2 (lines 167–189):
    `hasSum_one_div_sq_mul_gammaChoose`, `tsum_one_div_sq_mul_gammaChoose`,
    `hasSum_one_div_sq_mul_gammaChoose_nat`.
  - Section 4 (lines 271, 310, 393, 449, 525, 577, 636, 682):
    `hasDerivAt_inv_gammaChoose_natCast_add`, `hasDerivAt_harmonicDiff_div_gammaChoose`,
    `hasSum_deriv_tsum_div_gammaChoose`, `hasSum_second_deriv_tsum_div_gammaChoose`.

## Formalization Notes

- In `arXiv:2411.11849v1` (lines 102 and 168), Theorem 1 is stated for
  $z \in \mathbb{C} \setminus \mathbb{Z}^-$, whereas the series
  $\sum_{n=1}^\infty \frac{1}{n^2 \binom{n+z}{n}}$ converges if and only if
  $\mathrm{Re}(z) > -1$.
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset Set
open scoped Topology

/-! ### Theorem 1 (`Eq. (1)`) -/

private lemma succ_mul_choose_eq_succ (m r : ℕ) :
    (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 : 1 < r + 2 := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1),
        Nat.choose_eq_zero_of_lt h1]
      simp
  | succ m ih =>
    cases r with
    | zero => simp [Nat.choose_one_right]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      rw [Nat.choose_succ_succ (m + 1) (r + 1), Nat.choose_succ_succ m r]
      rw [Nat.choose_succ_succ m r] at h1
      simp only [Nat.succ_eq_add_one] at *
      linarith

/-- **Main Identity (`Theorem 1`, `Eq. (1)` of `arXiv:2411.11849v1`)**:
for every complex number $z$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{1}{n^2 \binom{n+z}{n}} = \zeta(2) - H_z^{(2)}.$$ -/
theorem hasSum_one_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (riemannZeta 2 - genHarmonic 2 z) := by
  have hz1_re : 0 < (z + 1).re := by
    simp only [add_re, one_re]
    linarith
  have hnonpole : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0 := not_neg_natCast_of_neg_one_lt_re hz
  have hgen : riemannZeta 2 - genHarmonic 2 z = Complex.polygamma 1 (z + 1) := by
    have h2 := genHarmonic_eq_riemannZeta_add_polygamma (r := 2) (le_refl 2) fun j ↦ by
      simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hnonpole j
    norm_num [Nat.factorial] at h2
    linear_combination -h2
  rw [hgen]
  refine (hasSum_polygamma_one_forwardDiff hz1_re).congr_fun fun m ↦ ?_
  set n : ℕ := m + 1
  have hn1 : 1 ≤ n := Nat.succ_pos m
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreindex :
      (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℂ) * ((-1 : ℂ) ^ k / ((z + 1) + (k : ℂ)))) =
        ∑ j ∈ Finset.Icc 1 n,
          (m.choose (j - 1) : ℂ) * ((-1 : ℂ) ^ (j - 1) / (z + (j : ℂ))) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp only [Nat.add_sub_cancel]
      have hden : z + 1 + (k : ℂ) = z + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hden]
  have hchoose_term :
      (∑ j ∈ Finset.Icc 1 n,
          (m.choose (j - 1) : ℂ) * ((-1 : ℂ) ^ (j - 1) / (z + (j : ℂ)))) =
        (1 / (n : ℂ)) *
          ∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℂ) * ((-1 : ℂ) ^ (j - 1) * (j : ℂ) / (z + (j : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
    have hchC : (n : ℂ) * (m.choose r : ℂ) = ((r + 1 : ℕ) : ℂ) * (n.choose (r + 1) : ℂ) := by
      exact_mod_cast succ_mul_choose_eq_succ m r
    simp only [Nat.add_sub_cancel]
    calc
      (m.choose r : ℂ) * ((-1 : ℂ) ^ r / (z + ((r + 1 : ℕ) : ℂ)))
        = ((n : ℂ) * (m.choose r : ℂ)) *
            ((-1 : ℂ) ^ r / ((n : ℂ) * (z + ((r + 1 : ℕ) : ℂ)))) := by
          field_simp [hn0]
      _ = (((r + 1 : ℕ) : ℂ) * (n.choose (r + 1) : ℂ)) *
            ((-1 : ℂ) ^ r / ((n : ℂ) * (z + ((r + 1 : ℕ) : ℂ)))) := by
          rw [hchC]
      _ = (1 / (n : ℂ)) *
            ((n.choose (r + 1) : ℂ) *
              ((-1 : ℂ) ^ r * ((r + 1 : ℕ) : ℂ) / (z + ((r + 1 : ℕ) : ℂ)))) := by
          field_simp [hn0]
  have hfrisch := sum_Icc_choose_mul_neg_one_pow_div_add hn1 hnonpole
  have hm_cast : (m : ℂ) + 1 = (n : ℂ) := by simp [n]
  rw [hm_cast, hreindex, hchoose_term, hfrisch]
  field_simp [hn0]

/-- `tsum` form of Theorem 1 (`Eq. (1)`) on $\mathrm{Re}(z) > -1$. -/
theorem tsum_one_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      riemannZeta 2 - genHarmonic 2 z :=
  (hasSum_one_div_sq_mul_gammaChoose hz).tsum_eq

/-- `ℕ`-indexed form of Theorem 1 (noting that the `n = 0` summand is `0` by division by zero). -/
theorem hasSum_one_div_sq_mul_gammaChoose_nat {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun n : ℕ ↦ 1 / ((n : ℂ) ^ 2 * gammaChoose ((n : ℂ) + z) (n : ℂ)))
      (riemannZeta 2 - genHarmonic 2 z) := by
  have h := (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ 1 / ((n : ℂ) ^ 2 * gammaChoose ((n : ℂ) + z) (n : ℂ))) 1).mp
    (hasSum_one_div_sq_mul_gammaChoose hz)
  simpa using h

/-! ### Complex Derivatives of $z \mapsto 1 / \binom{n + z}{n}$ -/

private lemma hasDerivAt_prod_Icc_add (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ∏ k ∈ Finset.Icc 1 n, (w + (k : ℂ)))
      ((∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) *
        (genHarmonic 1 ((n : ℂ) + z) - genHarmonic 1 z)) z := by
  have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.prod_empty, Nat.cast_zero,
      zero_add, sub_self, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hfn : (fun w : ℂ ↦ ∏ k ∈ Finset.Icc 1 (n + 1), (w + (k : ℂ))) =
        fun w : ℂ ↦ (w + ((n + 1 : ℕ) : ℂ)) * ∏ k ∈ Finset.Icc 1 n, (w + (k : ℂ)) := by
      ext w
      rw [hIcc, Finset.prod_insert hnotmem]
    rw [hfn]
    have hlin : HasDerivAt (fun w : ℂ ↦ w + ((n + 1 : ℕ) : ℂ)) 1 z := by
      simpa using (hasDerivAt_id' z).add_const (((n + 1 : ℕ) : ℂ))
    have hmul := hlin.mul ih
    refine hmul.congr_deriv ?_
    rw [hIcc, Finset.prod_insert hnotmem]
    have hzn1 : z + ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      simpa [add_assoc] using hz n
    have hstep_harm :
        genHarmonic 1 (((n + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z =
          (genHarmonic 1 ((n : ℂ) + z) - genHarmonic 1 z) + 1 / (z + ((n + 1 : ℕ) : ℂ)) := by
      rw [genHarmonic_nat_add_sub 1 (n + 1) hz_shift, genHarmonic_nat_add_sub 1 n hz_shift,
        Finset.sum_range_succ]
      simp only [Complex.cpow_one]
      have hden : (n : ℂ) + 1 + z = z + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hden]
    rw [hstep_harm]
    field_simp [hzn1]
    ring

private lemma isOpen_not_neg_natCast : IsOpen {w : ℂ | ∀ k : ℕ, w + (k : ℂ) + 1 ≠ 0} := by
  have heq : {w : ℂ | ∀ k : ℕ, w + (k : ℂ) + 1 ≠ 0} =
      (fun w : ℂ ↦ w + 1) ⁻¹' {u : ℂ | ∀ k : ℕ, u + (k : ℂ) ≠ 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor <;> intro h k <;> simpa [add_assoc, add_comm (1 : ℂ) (k : ℂ)] using h k
  rw [heq]
  exact isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

private lemma prod_Icc_add_ne_zero' (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  simpa [add_assoc] using hz r

/-- First complex derivative of $z \mapsto 1 / \binom{n + z}{n}$ for
$z + 1 \notin -\mathbb{N}$:
$$\frac{d}{dz}\left(\frac{1}{\binom{n + z}{n}}\right) =
-\frac{H_{n + z} - H_z}{\binom{n + z}{n}}.$$ -/
theorem hasDerivAt_inv_gammaChoose_natCast_add (n : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ 1 / gammaChoose ((n : ℂ) + w) (n : ℂ))
      (-((genHarmonic 1 ((n : ℂ) + z) - genHarmonic 1 z) /
        gammaChoose ((n : ℂ) + z) (n : ℂ))) z := by
  have hprod_ne : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := prod_Icc_add_ne_zero' n hz
  have hdiv := ((hasDerivAt_prod_Icc_add n hz).inv hprod_ne).const_mul (n.factorial : ℂ)
  have hev : (fun w : ℂ ↦ 1 / gammaChoose ((n : ℂ) + w) (n : ℂ)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (n.factorial : ℂ) * (∏ k ∈ Finset.Icc 1 n, (w + (k : ℂ)))⁻¹ := by
    filter_upwards [isOpen_not_neg_natCast.mem_nhds hz] with w hw
    rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod n hw, div_eq_mul_inv]
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [div_eq_mul_one_div (genHarmonic 1 ((n : ℂ) + z) - genHarmonic 1 z),
    inv_gammaChoose_natCast_add_eq_factorial_div_prod n hz]
  field_simp [hprod_ne]

/-- Second-order logarithmic derivative identity for $z + 1 \notin -\mathbb{N}$:
$$\frac{d}{dz}\left(\frac{H_{n + z} - H_z}{\binom{n + z}{n}}\right) =
-\frac{(H_{n + z} - H_z)^2 + H_{n + z}^{(2)} - H_z^{(2)}}{\binom{n + z}{n}}.$$ -/
theorem hasDerivAt_harmonicDiff_div_gammaChoose (n : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt
      (fun w : ℂ ↦
        (genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w) / gammaChoose ((n : ℂ) + w) (n : ℂ))
      (-(((genHarmonic 1 ((n : ℂ) + z) - genHarmonic 1 z) ^ 2 +
          (genHarmonic 2 ((n : ℂ) + z) - genHarmonic 2 z)) /
        gammaChoose ((n : ℂ) + z) (n : ℂ))) z := by
  have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j
  have hzn_shift : ∀ j : ℕ, ((n : ℂ) + z) + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    have hj := hz (n + j)
    push_cast at hj ⊢
    simpa [add_assoc, add_left_comm, add_comm] using hj
  have hd_nz : HasDerivAt (fun w : ℂ ↦ genHarmonic 1 ((n : ℂ) + w))
      (riemannZeta 2 - genHarmonic 2 ((n : ℂ) + z)) z := by
    have hcomp := (hasDerivAt_genHarmonic (le_refl 1) hzn_shift).comp z
      ((hasDerivAt_id' z).const_add (n : ℂ))
    simpa [Function.comp_def] using hcomp
  have hd_z : HasDerivAt (genHarmonic 1) (riemannZeta 2 - genHarmonic 2 z) z := by
    simpa using hasDerivAt_genHarmonic (le_refl 1) hz_shift
  have hd_diff : HasDerivAt (fun w : ℂ ↦ genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w)
      (-(genHarmonic 2 ((n : ℂ) + z) - genHarmonic 2 z)) z := by
    refine (hd_nz.sub hd_z).congr_deriv ?_
    ring
  have hd_inv := hasDerivAt_inv_gammaChoose_natCast_add n hz
  have hmul := hd_diff.mul hd_inv
  have hfn :
      ((fun w : ℂ ↦ genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w) *
        fun w : ℂ ↦ 1 / gammaChoose ((n : ℂ) + w) (n : ℂ)) =
        fun w : ℂ ↦
          (genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose ((n : ℂ) + w) (n : ℂ) := by
    ext w
    simp [div_eq_mul_inv]
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  ring

/-! ### Uniform Ball Bounds and Term-by-Term Holomorphic Differentiation -/

private lemma prod_Icc_le_prod_Icc {f g : ℕ → ℝ} (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, 0 ≤ f k ∧ f k ≤ g k) :
    ∏ k ∈ Finset.Icc 1 n, f k ≤ ∏ k ∈ Finset.Icc 1 n, g k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
    have hm1 := h (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    have hsub : ∀ k ∈ Finset.Icc 1 m, 0 ≤ f k ∧ f k ≤ g k := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact h k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 m, f k :=
      Finset.prod_nonneg fun k hk ↦ (hsub k hk).1
    exact mul_le_mul hm1.2 (ih hsub) hprod_nn (hm1.1.trans hm1.2)

private lemma log_succ_le_harmonic_Icc {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.reduceAdd, Nat.cast_ofNat, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      div_one]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  | succ m hm ih =>
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep :
        Real.log (((m + 1 + 1 : ℕ) : ℝ)) - Real.log (((m + 1 : ℕ) : ℝ)) ≤
          1 / (((m + 1 : ℕ) : ℝ)) := by
      have harg : 0 < 1 + 1 / (((m + 1 : ℕ) : ℝ)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hrew : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + 1 / (((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1.ne']
      rw [← Real.log_div (by positivity) hm1.ne', hrew]
      linarith
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    linarith

private lemma log_le_harmonic_Icc {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
  have h1 : Real.log (n : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_succ n)
  exact h1.trans (log_succ_le_harmonic_Icc hn)

private lemma harmonic_Icc_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / (((m + 1 : ℕ) : ℝ)) ≤
        Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (m : ℝ) := by
      have harg : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      rw [Real.log_div hm0.ne' hm1.ne'] at hlog
      have hrew : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    linarith

private lemma real_gammaChoose_natCast_add_pos (n : ℕ) {σ : ℝ} (hσ : -1 < σ) :
    0 < Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) := by
  rw [Real.gammaChoose_def, add_sub_cancel_left]
  have h1 : 0 < Real.Gamma ((n : ℝ) + σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma inv_real_gammaChoose_eq_factorial_div_prod (n : ℕ) {σ : ℝ} (hσ : -1 < σ) :
    1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) =
      (n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) := by
  have hσC : -1 < (σ : ℂ).re := by simpa using hσ
  have hC := inv_gammaChoose_natCast_add_eq_factorial_div_prod n
    (not_neg_natCast_of_neg_one_lt_re hσC)
  have hcast_lhs : 1 / gammaChoose ((n : ℂ) + (σ : ℂ)) (n : ℂ) =
      ((1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_add, gammaChoose_ofReal]
    push_cast; rfl
  have hcast_rhs :
      (n.factorial : ℂ) / ∏ k ∈ Finset.Icc 1 n, ((σ : ℂ) + (k : ℂ)) =
        (((n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) : ℝ) : ℂ) := by
    have hprod_cast :
        (∏ k ∈ Finset.Icc 1 n, ((σ : ℂ) + (k : ℂ))) =
          ((∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      congr 1; ext k; push_cast; rfl
    rw [hprod_cast]
    push_cast; rfl
  rw [hcast_lhs, hcast_rhs] at hC
  exact Complex.ofReal_injective hC

/-- For `-1 < σ` and `σ ≤ w.re`, the modulus of `1 / gammaChoose (n + w) n` is bounded above by
`1 / Real.gammaChoose (n + σ) n`. -/
theorem norm_inv_gammaChoose_natCast_add_le (n : ℕ) {σ : ℝ} (hσ : -1 < σ) {w : ℂ}
    (hσw : σ ≤ w.re) :
    ‖1 / gammaChoose ((n : ℂ) + w) (n : ℂ)‖ ≤
      1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) := by
  have hw : -1 < w.re := hσ.trans_le hσw
  rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod n
      (not_neg_natCast_of_neg_one_lt_re hw),
    inv_real_gammaChoose_eq_factorial_div_prod n hσ, norm_div, Complex.norm_natCast,
    Complex.norm_prod]
  have hprod_σ : 0 < ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprod_σ
    (prod_Icc_le_prod_Icc n fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  refine ⟨by linarith, ?_⟩
  calc
    σ + (k : ℝ) ≤ w.re + (k : ℝ) := by linarith
    _ = (w + (k : ℂ)).re := by simp
    _ ≤ ‖w + (k : ℂ)‖ := Complex.re_le_norm _

/-- Uniform ball domination for both $1 / \binom{m + 1 + w}{m + 1}$ and
$(H_{m + 1 + w} - H_w) / \binom{m + 1 + w}{m + 1}$ around any $z$ with $\mathrm{Re}(z) > -1$:
there exist $\delta > 0$, $\sigma' > -1$, and $C > 0$ such that on `Metric.ball z δ`, both
quantities are uniformly bounded by constant multiples of $1 / \binom{m + 1 + \sigma'}{m + 1}$. -/
theorem norm_harmonicDiff_div_gammaChoose_ball_bound {z : ℂ} (hz : -1 < z.re) :
    ∃ δ > 0, ∃ σ' : ℝ, -1 < σ' ∧ ∃ C : ℝ, 0 < C ∧
      Metric.ball z δ ⊆ {w : ℂ | -1 < w.re} ∧
      (∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
        ‖1 / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)‖ ≤
          1 / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)) ∧
      (∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
        ‖(genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)‖ ≤
          C / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)) := by
  let σ : ℝ := min ((-1 + z.re) / 2) 0
  have hσ_gt : -1 < σ := lt_min (by linarith) (by norm_num)
  have hσ1 : 0 < σ + 1 := by linarith
  have hσ_le_zero : σ ≤ 0 := min_le_right _ _
  have hσ_lt_z : σ < z.re := (min_le_left _ _).trans_lt (by linarith)
  let δ : ℝ := (z.re - σ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hσ_lt_z)
  let α : ℝ := (σ + 1) / 2
  have hα : 0 < α := half_pos hσ1
  let σ' : ℝ := σ - α
  have hσ' : -1 < σ' := by dsimp [σ', α]; linarith
  let C : ℝ := (1 + 1 / α) / (σ + 1)
  have hC : 0 < C := by positivity
  have hball_re : ∀ w ∈ Metric.ball z δ, σ ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] at hw
    have hre : z.re - w.re ≤ ‖z - w‖ := by simpa using Complex.re_le_norm (z - w)
    dsimp [δ] at hw
    linarith
  refine ⟨δ, hδ, σ', hσ', C, hC, ?_, ?_, ?_⟩
  · intro w hw
    exact hσ_gt.trans_le (hball_re w hw)
  · intro m w hw
    have hσw := hball_re w hw
    have hle1 := norm_inv_gammaChoose_natCast_add_le (m + 1) hσ_gt hσw
    have hle2 : 1 / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ) ((m + 1 : ℕ) : ℝ) ≤
        1 / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ) := by
      rw [inv_real_gammaChoose_eq_factorial_div_prod (m + 1) hσ_gt,
        inv_real_gammaChoose_eq_factorial_div_prod (m + 1) hσ']
      have hprod_σ' : 0 < ∏ k ∈ Finset.Icc 1 (m + 1), (σ' + (k : ℝ)) := by
        refine Finset.prod_pos fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprod_σ' ?_
      refine prod_Icc_le_prod_Icc (m + 1) fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      refine ⟨by linarith, ?_⟩
      dsimp [σ']; linarith
    exact hle1.trans hle2
  · intro m w hw
    have hσw := hball_re w hw
    have hw_gt : -1 < w.re := hσ_gt.trans_le hσw
    set n : ℕ := m + 1
    have hn1 : 1 ≤ n := Nat.succ_pos m
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hharm_bound :
        ‖genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w‖ ≤
          (1 + Real.log (n : ℝ)) / (σ + 1) := by
      rw [genHarmonic_nat_add_sub 1 n (fun j ↦ by
        simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using
          not_neg_natCast_of_neg_one_lt_re hw_gt j)]
      have hreindex :
          (∑ k ∈ Finset.range n, 1 / ((k : ℂ) + 1 + w) ^ (1 : ℂ)) =
            ∑ k ∈ Finset.Icc 1 n, 1 / (w + (k : ℂ)) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          simp only [Complex.cpow_one]; congr 1; push_cast; ring
      rw [hreindex]
      calc
        ‖∑ k ∈ Finset.Icc 1 n, 1 / (w + (k : ℂ))‖
          ≤ ∑ k ∈ Finset.Icc 1 n, ‖1 / (w + (k : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 / ((σ + 1) * (k : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          rw [norm_div, norm_one]
          have hden_ge : (σ + 1) * (k : ℝ) ≤ ‖w + (k : ℂ)‖ := by
            have h1 : (σ + 1) * (k : ℝ) ≤ σ + (k : ℝ) := by nlinarith
            have h2 : σ + (k : ℝ) ≤ (w + (k : ℂ)).re := by simp [hσw]
            exact h1.trans (h2.trans (Complex.re_le_norm _))
          exact one_div_le_one_div_of_le (by positivity) hden_ge
        _ = (1 / (σ + 1)) * ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp
        _ ≤ (1 / (σ + 1)) * (1 + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log hn1) (by positivity)
        _ = (1 + Real.log (n : ℝ)) / (σ + 1) := by ring
    have hinv_ratio :
        1 / Real.gammaChoose ((n : ℝ) + σ) (n : ℝ) ≤
          (n : ℝ) ^ (-α) * (1 / Real.gammaChoose ((n : ℝ) + σ') (n : ℝ)) := by
      rw [inv_real_gammaChoose_eq_factorial_div_prod n hσ_gt,
        inv_real_gammaChoose_eq_factorial_div_prod n hσ']
      have hprod_σ : 0 < ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)) := by
        refine Finset.prod_pos fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith
      have hprod_σ' : 0 < ∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ)) := by
        refine Finset.prod_pos fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        linarith
      have hprod_le :
          (∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ))) / (∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ))) ≤
            (n : ℝ) ^ (-α) := by
        rw [← Finset.prod_div_distrib]
        calc
          ∏ k ∈ Finset.Icc 1 n, ((σ' + (k : ℝ)) / (σ + (k : ℝ)))
            ≤ ∏ k ∈ Finset.Icc 1 n, Real.exp (-α / (k : ℝ)) := by
              refine prod_Icc_le_prod_Icc n fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
              have hσk_pos : 0 < σ + (k : ℝ) := by linarith
              have hσ'k_pos : 0 < σ' + (k : ℝ) := by linarith
              have hσk_le : σ + (k : ℝ) ≤ (k : ℝ) := by linarith
              have hquot : (σ' + (k : ℝ)) / (σ + (k : ℝ)) = 1 - α / (σ + (k : ℝ)) := by
                dsimp [σ']; field_simp [hσk_pos.ne']; ring
              have hdiv_le : α / (k : ℝ) ≤ α / (σ + (k : ℝ)) :=
                div_le_div_of_nonneg_left hα.le hσk_pos hσk_le
              have hexp := Real.add_one_le_exp (-α / (k : ℝ))
              have hneg_div : -α / (k : ℝ) = -(α / (k : ℝ)) := neg_div _ _
              exact ⟨by positivity, by linarith⟩
          _ = Real.exp (∑ k ∈ Finset.Icc 1 n, (-α / (k : ℝ))) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (-α * Real.log (n : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hsum_eq : (∑ k ∈ Finset.Icc 1 n, (-α / (k : ℝ))) =
                  -α * ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hsum_eq]
              exact mul_le_mul_of_nonpos_left (log_le_harmonic_Icc hn1) (by linarith)
          _ = (n : ℝ) ^ (-α) := by
              rw [Real.rpow_def_of_pos hn_pos]
              ring_nf
      rw [div_le_iff₀ hprod_σ] at hprod_le
      calc
        (n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ))
          = ((n.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ))) /
              ((∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ))) *
                ∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ))) := by
              field_simp [hprod_σ.ne', hprod_σ'.ne']
        _ ≤ ((n.factorial : ℝ) *
              ((n : ℝ) ^ (-α) * ∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ)))) /
              ((∏ k ∈ Finset.Icc 1 n, (σ + (k : ℝ))) *
                ∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ))) := by
              gcongr
        _ = (n : ℝ) ^ (-α) * ((n.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 n, (σ' + (k : ℝ))) := by
              field_simp [hprod_σ.ne', hprod_σ'.ne']
    have hlog_rpow : (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α) ≤ 1 + 1 / α := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α := by
        have hlr := Real.log_rpow hn_pos α
        have hls := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos α)
        rw [le_div_iff₀ hα]
        linarith
      have h2 : (n : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
      have h3 : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      calc
        (1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α)
          ≤ (1 + (n : ℝ) ^ α / α) * (n : ℝ) ^ (-α) := by gcongr
        _ = (n : ℝ) ^ (-α) + ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) / α := by ring
        _ ≤ 1 + 1 / α := by rw [h3]; linarith
    rw [div_eq_mul_one_div, norm_mul]
    calc
      ‖genHarmonic 1 ((n : ℂ) + w) - genHarmonic 1 w‖ *
          ‖1 / gammaChoose ((n : ℂ) + w) (n : ℂ)‖
        ≤ ((1 + Real.log (n : ℝ)) / (σ + 1)) *
            ((n : ℝ) ^ (-α) * (1 / Real.gammaChoose ((n : ℝ) + σ') (n : ℝ))) :=
          mul_le_mul hharm_bound
            ((norm_inv_gammaChoose_natCast_add_le n hσ_gt hσw).trans hinv_ratio)
            (norm_nonneg _) (by positivity)
      _ = (((1 + Real.log (n : ℝ)) * (n : ℝ) ^ (-α)) / (σ + 1)) *
            (1 / Real.gammaChoose ((n : ℝ) + σ') (n : ℝ)) := by ring
      _ ≤ ((1 + 1 / α) / (σ + 1)) *
            (1 / Real.gammaChoose ((n : ℝ) + σ') (n : ℝ)) := by
          have hpos_g := real_gammaChoose_natCast_add_pos n hσ'
          gcongr
      _ = C / Real.gammaChoose ((n : ℝ) + σ') (n : ℝ) := by
          dsimp [C]; ring

/-- Summability of `1 / ((m + 1)^2 * Real.gammaChoose (m + 1 + σ) (m + 1))` for any real
`σ > -1`. -/
theorem summable_one_div_sq_mul_real_gammaChoose {σ : ℝ} (hσ : -1 < σ) :
    Summable
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ) ((m + 1 : ℕ) : ℝ))) := by
  have hσC : -1 < (σ : ℂ).re := by simpa using hσ
  refine (hasSum_one_div_sq_mul_gammaChoose hσC).summable.norm.congr fun m ↦ ?_
  have hpos := real_gammaChoose_natCast_add_pos (m + 1) hσ
  have hcast :
      1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
        gammaChoose (((m + 1 : ℕ) : ℂ) + (σ : ℂ)) ((m + 1 : ℕ) : ℂ)) =
        ((1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ) ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast (m + 1), ← Complex.ofReal_add, gammaChoose_ofReal]
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- Any sequence `a : ℕ → ℂ` satisfying `‖a (m + 1)‖ ≤ M / (m + 1)^2` yields a summable
reciprocal-binomial series `∑' m, a (m + 1) / gammaChoose (m + 1 + z) (m + 1)` on `-1 < z.re`. -/
theorem summable_coeff_div_gammaChoose {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ M / (((m + 1 : ℕ) : ℝ) ^ 2)) {z : ℂ} (hz : -1 < z.re) :
    Summable
      (fun m : ℕ ↦
        a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) := by
  refine Summable.of_norm_bounded
    ((summable_one_div_sq_mul_real_gammaChoose hz).mul_left M) fun m ↦ ?_
  rw [div_eq_mul_one_div, norm_mul]
  have hpos := real_gammaChoose_natCast_add_pos (m + 1) hz
  calc
    ‖a (m + 1)‖ * ‖1 / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)‖
      ≤ (M / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          (1 / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + z.re) ((m + 1 : ℕ) : ℝ)) := by
        gcongr
        · exact ha m
        · exact norm_inv_gammaChoose_natCast_add_le (m + 1) hz (le_refl z.re)
    _ = M * (1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.gammaChoose (((m + 1 : ℕ) : ℝ) + z.re) ((m + 1 : ℕ) : ℝ))) := by
        ring

/-- Any sequence `a : ℕ → ℂ` satisfying `‖a (m + 1)‖ ≤ M / (m + 1)^2` yields a summable
harmonic-weighted reciprocal-binomial series on `-1 < z.re`. -/
theorem summable_coeff_mul_harmonicDiff_div_gammaChoose {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ M / (((m + 1 : ℕ) : ℝ) ^ 2)) {z : ℂ} (hz : -1 < z.re) :
    Summable
      (fun m : ℕ ↦
        a (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) := by
  obtain ⟨δ, hδ, σ', hσ', C, hC, _, _, hbound⟩ :=
    norm_harmonicDiff_div_gammaChoose_ball_bound hz
  refine Summable.of_norm_bounded
    ((summable_one_div_sq_mul_real_gammaChoose hσ').mul_left (M * C)) fun m ↦ ?_
  rw [norm_mul]
  have hpos := real_gammaChoose_natCast_add_pos (m + 1) hσ'
  calc
    ‖a (m + 1)‖ *
        ‖(genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)‖
      ≤ (M / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          (C / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)) := by
        gcongr
        · exact ha m
        · exact hbound m z (Metric.mem_ball_self hδ)
    _ = M * C * (1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ))) := by
        ring

/-- **Term-by-term first derivative of a reciprocal binomial series** on
$\mathrm{Re}(z) > -1$: if $F(w) = \sum_{m=0}^\infty a_{m+1} / \binom{m + 1 + w}{m + 1}$ for
$\mathrm{Re}(w) > -1$ with $|a_{m+1}| \le M / (m + 1)^2$, then
$$\sum_{m=0}^\infty -a_{m+1} \frac{H_{m + 1 + z} - H_z}{\binom{m + 1 + z}{m + 1}} = F'(z).$$ -/
theorem hasSum_deriv_tsum_div_gammaChoose {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ M / (((m + 1 : ℕ) : ℝ) ^ 2))
    {F : ℂ → ℂ} (hF : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)) (F w))
    {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        -(a (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))))
      (deriv F z) := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨δ, hδ, σ', hσ', _, _, hball_sub, hbound1, _⟩ :=
    norm_harmonicDiff_div_gammaChoose_ball_bound hz
  let u : ℕ → ℝ := fun m ↦
    M * (1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
      Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)))
  have hu_sum : Summable u := (summable_one_div_sq_mul_real_gammaChoose hσ').mul_left M
  have hF_bound : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
      ‖a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)‖ ≤ u m := by
    intro m w hw
    rw [div_eq_mul_one_div, norm_mul]
    have hpos := real_gammaChoose_natCast_add_pos (m + 1) hσ'
    calc
      ‖a (m + 1)‖ * ‖1 / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)‖
        ≤ (M / (((m + 1 : ℕ) : ℝ) ^ 2)) *
            (1 / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)) := by
          gcongr
          · exact ha m
          · exact hbound1 m w hw
      _ = u m := by dsimp [u]; ring
  have hF_diff : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
      DifferentiableWithinAt ℂ
        (fun w' : ℂ ↦ a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ))
        (Metric.ball z δ) w := by
    intro m w hw
    have hw_re : -1 < w.re := hball_sub hw
    have hd := (hasDerivAt_inv_gammaChoose_natCast_add (m + 1)
      (not_neg_natCast_of_neg_one_lt_re hw_re)).const_mul (a (m + 1))
    have hfn :
        (fun w' : ℂ ↦
          a (m + 1) * (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ))) =
          fun w' : ℂ ↦ a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ) := by
      ext w'; rw [mul_one_div]
    rw [hfn] at hd
    exact hd.differentiableAt.differentiableWithinAt
  have hd := hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_bound
    (Metric.mem_ball_self hδ)
  have hev :
      (fun w : ℂ ↦
        ∑' m : ℕ,
          a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)) =ᶠ[𝓝 z] F := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact (hF w hw).tsum_eq
  rw [hev.deriv_eq] at hd
  refine hd.congr_fun fun m ↦ ?_
  have hd_m := (hasDerivAt_inv_gammaChoose_natCast_add (m + 1)
    (not_neg_natCast_of_neg_one_lt_re hz)).const_mul (a (m + 1))
  have hfn :
      (fun w' : ℂ ↦
        a (m + 1) * (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ))) =
        fun w' : ℂ ↦ a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ) := by
    ext w'; rw [mul_one_div]
  rw [hfn] at hd_m
  rw [hd_m.deriv]
  ring

/-- **Term-by-term second derivative of a reciprocal binomial series** on
$\mathrm{Re}(z) > -1$: if
$G(w) = \sum_{m=0}^\infty a_{m+1} \frac{H_{m + 1 + w} - H_w}{\binom{m + 1 + w}{m + 1}}$ for
$\mathrm{Re}(w) > -1$ with $|a_{m+1}| \le M / (m + 1)^2$, then
$$\sum_{m=0}^\infty a_{m+1} \frac{(H_{m + 1 + z} - H_z)^2 + H_{m + 1 + z}^{(2)} - H_z^{(2)}}
{\binom{m + 1 + z}{m + 1}} = -G'(z).$$ -/
theorem hasSum_second_deriv_tsum_div_gammaChoose {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ M / (((m + 1 : ℕ) : ℝ) ^ 2))
    {G : ℂ → ℂ} (hG : ∀ w : ℂ, -1 < w.re →
      HasSum (fun m : ℕ ↦
        a (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))) (G w))
    {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        a (m + 1) *
          (((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
              (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (-deriv G z) := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨δ, hδ, σ', hσ', C, hC, hball_sub, _, hbound2⟩ :=
    norm_harmonicDiff_div_gammaChoose_ball_bound hz
  let u : ℕ → ℝ := fun m ↦
    M * C * (1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
      Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)))
  have hu_sum : Summable u := (summable_one_div_sq_mul_real_gammaChoose hσ').mul_left (M * C)
  have hG_bound : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
      ‖a (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))‖ ≤ u m := by
    intro m w hw
    rw [norm_mul]
    have hpos := real_gammaChoose_natCast_add_pos (m + 1) hσ'
    calc
      ‖a (m + 1)‖ *
          ‖(genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)‖
        ≤ (M / (((m + 1 : ℕ) : ℝ) ^ 2)) *
            (C / Real.gammaChoose (((m + 1 : ℕ) : ℝ) + σ') ((m + 1 : ℕ) : ℝ)) := by
          gcongr
          · exact ha m
          · exact hbound2 m w hw
      _ = u m := by dsimp [u]; ring
  have hG_diff : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball z δ →
      DifferentiableWithinAt ℂ
        (fun w' : ℂ ↦
          a (m + 1) *
            ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w') - genHarmonic 1 w') /
              gammaChoose (((m + 1 : ℕ) : ℂ) + w') ((m + 1 : ℕ) : ℂ)))
        (Metric.ball z δ) w := by
    intro m w hw
    have hw_re : -1 < w.re := hball_sub hw
    exact ((hasDerivAt_harmonicDiff_div_gammaChoose (m + 1)
      (not_neg_natCast_of_neg_one_lt_re hw_re)).const_mul
      (a (m + 1))).differentiableAt.differentiableWithinAt
  have hd := hasSum_deriv_of_summable_norm hu_sum hG_diff Metric.isOpen_ball hG_bound
    (Metric.mem_ball_self hδ)
  have hev :
      (fun w : ℂ ↦
        ∑' m : ℕ,
          a (m + 1) *
            ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
              gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))) =ᶠ[𝓝 z] G := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact (hG w hw).tsum_eq
  rw [hev.deriv_eq] at hd
  have hd_neg := hd.neg
  refine hd_neg.congr_fun fun m ↦ ?_
  have hd_m := (hasDerivAt_harmonicDiff_div_gammaChoose (m + 1)
    (not_neg_natCast_of_neg_one_lt_re hz)).const_mul (a (m + 1))
  rw [hd_m.deriv]
  ring

end Papers.arxiv_2411_11849
