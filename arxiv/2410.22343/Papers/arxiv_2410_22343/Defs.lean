module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Series
   associated with a forgotten identity of N\"orlund", arXiv:2410.22343 (v1),
   https://arxiv.org/abs/2410.22343. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexHarmonic
public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Analytic

import PaperLib.Analysis.SpecialFunctions.GammaBinomial
import PaperLib.Analysis.SpecialFunctions.NorlundDigamma
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Combinatorics.Enumerative.Catalan
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Shared Lemmas and Identities for `arXiv:2410.22343v1`

This module formalizes the foundational identities from Sections 1–2 of Kunle Adegoke and
Robert Frontczak, *Series associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`),
alongside domain-regularity and binomial/harmonic bridges reused across the paper:

* Regularity helpers for complex half-plane domains (`Re(z) > -1/2` with `z ≠ 0`, `Re(z) > 1/2`)
  and specializations of `Complex.digamma`, `Complex.Gamma`, `Complex.gammaChoose`, and
  `Harmonic.oddHarmonic`.
* Lemma `lem.ho` (`main.tex:253–261`): `harmonic_nat_sub_half`, `genHarmonic_two_nat_sub_half`,
  `genHarmonic_three_neg_half`, and `genHarmonic_succ_nat_sub_half_sub`.
* Lemma `lem.iyajmzy` (`main.tex:263–269`): `gamma_add_half_eq`, `gamma_add_half_ne_zero`, and
  `gamma_neg_nat_sub_half`.
* Half-integer binomial identities (`gammaChoose_nat_sub_half`, `gammaChoose_nat_add_half`,
  `gammaChoose_nat_add_three_halves`), used across `Cat_series2`, `Cat_series5`, `Cat_series6`,
  and Section 3.

## Main declarations

* `Papers.arxiv_2410_22343.harmonic_nat_sub_half`
* `Papers.arxiv_2410_22343.genHarmonic_two_nat_sub_half`
* `Papers.arxiv_2410_22343.genHarmonic_three_neg_half`
* `Papers.arxiv_2410_22343.genHarmonic_succ_nat_sub_half_sub`
* `Papers.arxiv_2410_22343.gamma_add_half_eq`
* `Papers.arxiv_2410_22343.gamma_add_half_ne_zero`
* `Papers.arxiv_2410_22343.gamma_neg_nat_sub_half`
* `Papers.arxiv_2410_22343.gammaChoose_nat_sub_half`
* `Papers.arxiv_2410_22343.gammaChoose_nat_add_half`
* `Papers.arxiv_2410_22343.gammaChoose_nat_add_three_halves`

## Source correspondence

* `main.tex`:
  - Eq. `\eqref{psi_expr3}` (L124–126) and Eq. `\eqref{psi_expr4}` (L249–251): covered via
    `Complex.hasSum_norlundDigamma` and `Complex.analyticHarmonic_add_sub_analyticHarmonic_eq_tsum`.
  - Lemma `\label{lem.ho}` (L253–261): `harmonic_nat_sub_half`, `genHarmonic_two_nat_sub_half`,
    `genHarmonic_three_neg_half`, `genHarmonic_succ_nat_sub_half_sub`.
  - Lemma `\label{lem.iyajmzy}` (L263–269): `gamma_add_half_eq`, `gamma_add_half_ne_zero`,
    `gamma_neg_nat_sub_half`.
  - Half-integer identity (L405) & Eq. `\eqref{eq.vgfrd3}` (L537):
    `gammaChoose_nat_add_three_halves`, `gammaChoose_nat_sub_half`.

## Formalization Notes

* Lemma `\label{lem.iyajmzy}` Eq. (266) (`main.tex:266`) states `r ∈ ℂ \ ℤ⁻` without excluding
  `2r ∈ ℤ⁻` (i.e., negative odd half-integers `r = -1/2, -3/2, ...`, where `(r - 1/2)!` and
  `(2r)!` hit simple poles of `Γ`). `gamma_add_half_ne_zero` captures the non-pole hypothesis
  `∀ k : ℕ, 2 * r + 1 + k ≠ 0`, while `gamma_add_half_eq` generalizes cleanly under totalized `Γ`;
  see `Papers/arxiv_2410_22343/Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset PaperLib Set
open scoped Nat Real Topology

namespace Papers.arxiv_2410_22343

/-! ### Domain Regularity and Complex-Real Bridges -/

/-- If `-(1/2) < z.re` and `z ≠ 0`, then `z + k ≠ 0` for all `k : ℕ`. -/
lemma add_natCast_ne_zero_of_re_gt_neg_half {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) (hz0 : z ≠ 0) :
    ∀ k : ℕ, z + k ≠ 0 := by
  intro k hk
  rcases k with _ | k
  · exact hz0 (by simpa using hk)
  · have h1 := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h1
    push_cast at h1
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- If `-(1/2) < z.re`, then `z + 1 + k ≠ 0` for all `k : ℕ`. -/
lemma add_one_add_natCast_ne_zero_of_re_gt_neg_half {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) :
    ∀ k : ℕ, z + 1 + k ≠ 0 := by
  intro k hk
  have h1 := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at h1
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- If `-(1/2) < z.re`, then `z + 1/2 + k ≠ 0` for all `k : ℕ`. -/
lemma add_half_add_natCast_ne_zero_of_re_gt_neg_half {z : ℂ} (hre : -(1 / 2 : ℝ) < z.re) :
    ∀ k : ℕ, z + 1 / 2 + k ≠ 0 := by
  intro k hk
  have h1 := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
    Complex.zero_re] at h1
  norm_num at h1
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- If `(1/2) < z.re`, then `z - 1/2 + k ≠ 0` for all `k : ℕ`. -/
lemma sub_half_add_natCast_ne_zero_of_re_gt_half {z : ℂ} (hre : (1 / 2 : ℝ) < z.re) :
    ∀ k : ℕ, z - 1 / 2 + k ≠ 0 := by
  intro k hk
  have h1 := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.natCast_re, Complex.zero_re] at h1
  norm_num at h1
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- If `-(1/2) < z.re`, then `2 * z + 1 + k ≠ 0` for all `k : ℕ`. -/
lemma two_mul_add_one_add_natCast_ne_zero_of_re_gt_neg_half {z : ℂ}
    (hre : -(1 / 2 : ℝ) < z.re) :
    ∀ k : ℕ, 2 * z + 1 + k ≠ 0 := by
  intro k hk
  have h1 := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
    Complex.natCast_re, Complex.zero_re, zero_mul, sub_zero] at h1
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Complex cast of `Harmonic.oddHarmonic k (r : ℝ)` for naturals `k` and `r`. -/
lemma complex_oddHarmonic_eq_sum_Icc (k r : ℕ) :
    (Harmonic.oddHarmonic k (r : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc 1 k, (2 * (j : ℂ) - 1)⁻¹ ^ r := by
  rw [Harmonic.oddHarmonic_natCast k r, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rw [one_div, inv_pow]

/-- Complex cast of `Harmonic.oddHarmonic k 1`. -/
lemma complex_oddHarmonic_one_eq_sum_range (k : ℕ) :
    (Harmonic.oddHarmonic k 1 : ℂ) = ∑ j ∈ Finset.range k, (2 * (j : ℂ) + 1)⁻¹ := by
  have h := Harmonic.oddHarmonic_natCast_eq_sum_range k 1
  simp only [Nat.cast_one, pow_one] at h
  rw [h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rw [one_div]

/-- Rational cast of Catalan numbers `C_n = (2n).choose n / (n + 1)` in any `CharZero` field. -/
lemma catalan_cast_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (catalan n : K) = ((2 * n).choose n : K) / ((n : K) + 1) := by
  have h : ((n : K) + 1) * (catalan n : K) = ((2 * n).choose n : K) := by
    have hnat := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at hnat
    exact_mod_cast hnat
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [eq_div_iff hn1, mul_comm]
  exact h

/-- Complex value of `Complex.Gamma (-1 / 2)`. -/
lemma gamma_neg_half : Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.pi.sqrt : ℂ) := by
  have h1 : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hrec := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, h1] at hrec
  linear_combination 2 * hrec

/-! ### Lemma `lem.ho` (`main.tex:253–261`) -/

/-- Evaluation of `Complex.analyticHarmonic (-1 / 2)` as `-2 * Real.log 2`. -/
lemma harmonic_neg_half : Complex.analyticHarmonic (-1 / 2 : ℂ) = -2 * (Real.log 2 : ℂ) := by
  rw [Complex.analyticHarmonic_neg_half, ← Complex.ofReal_ofNat,
    Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Lemma `lem.ho`, part 1** (`main.tex:256`):
`H_{k - 1 / 2} = 2 O_k - 2 ln 2` for every `k : ℕ`. -/
theorem harmonic_nat_sub_half (k : ℕ) :
    Complex.analyticHarmonic ((k : ℂ) - 1 / 2) =
      2 * (Harmonic.oddHarmonic k 1 : ℂ) - 2 * (Real.log 2 : ℂ) := by
  have h := Complex.analyticHarmonic_intCast_sub_half_sub_neg_half (k : ℤ)
  rw [Int.cast_natCast, Harmonic.oddHarmonicInt_natCast, harmonic_neg_half] at h
  linear_combination h

/-- **Lemma `lem.ho`, part 4** (`main.tex:259`):
`H_{k - 1 / 2}^{(m + 1)} - H_{-1 / 2}^{(m + 1)} = 2^(m + 1) O_k^{(m + 1)}` for all
`k, m : ℕ`. -/
theorem genHarmonic_succ_nat_sub_half_sub (k m : ℕ) :
    Complex.genHarmonic (m + 1) ((k : ℂ) - 1 / 2) -
        Complex.genHarmonic (m + 1) (-1 / 2 : ℂ) =
      (2 : ℂ) ^ (m + 1) * (Harmonic.oddHarmonic k (m + 1 : ℕ) : ℂ) := by
  have hreg : ∀ n : ℕ, (-1 / 2 : ℂ) + 1 + n ≠ 0 := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show (k : ℂ) - 1 / 2 = (-1 / 2 : ℂ) + k by ring,
    Complex.genHarmonic_add_nat (m + 1) hreg k, add_sub_cancel_left,
    show ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by rfl,
    Harmonic.oddHarmonic_natCast_eq_sum_range, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rw [show (-1 / 2 : ℂ) + (j : ℂ) + 1 = (2 * (j : ℂ) + 1) / 2 by ring, inv_div,
    div_pow, one_div, div_eq_mul_inv]

/-- Evaluation of `Complex.genHarmonic 2 (-1 / 2)` as `-2 * ζ(2)`. -/
lemma genHarmonic_two_neg_half : Complex.genHarmonic 2 (-1 / 2 : ℂ) = -2 * riemannZeta 2 := by
  rw [show (2 : ℕ) = 0 + 2 by omega, Complex.genHarmonic_def]
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, neg_one_mul,
    Nat.cast_ofNat]
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Complex.polygamma_one_one_half, riemannZeta_two]
  ring

/-- **Lemma `lem.ho`, part 2** (`main.tex:257`):
`H_{k - 1 / 2}^{(2)} = -2 ζ(2) + 4 O_k^{(2)}` for every `k : ℕ`. -/
theorem genHarmonic_two_nat_sub_half (k : ℕ) :
    Complex.genHarmonic 2 ((k : ℂ) - 1 / 2) =
      -2 * riemannZeta 2 + 4 * (Harmonic.oddHarmonic k 2 : ℂ) := by
  have h := genHarmonic_succ_nat_sub_half_sub k 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, genHarmonic_two_neg_half] at h
  norm_num at h
  linear_combination h

/-- **Lemma `lem.ho`, part 3** (`main.tex:258`):
`H_{-1 / 2}^{(3)} = -6 ζ(3)`. -/
theorem genHarmonic_three_neg_half :
    Complex.genHarmonic 3 (-1 / 2 : ℂ) = -6 * riemannZeta 3 := by
  rw [show (3 : ℕ) = 1 + 2 by omega, Complex.genHarmonic_def,
    show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num]
  have hdup := Complex.two_pow_mul_polygamma_two_mul (m := 2) (by omega) (z := (1 / 2 : ℂ)) (by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re, Complex.zero_re,
      zero_mul, sub_zero] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [show 2 * (1 / 2 : ℂ) = 1 by ring, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring] at hdup
  have hz1 : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp1 : Complex.polygamma 2 1 = -2 * riemannZeta 3 := by
    have hs := (Complex.hasSum_polygamma (m := 2) (by omega) hz1).tsum_eq
    have hre : 1 < (3 : ℂ).re := by norm_num
    rw [← hs, show (2 + 1 : ℕ) = 3 by omega,
      _root_.zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      add_comm (1 : ℂ) (k : ℂ)]
    norm_num [Nat.factorial]
    ring
  have hp_half : Complex.polygamma 2 (1 / 2 : ℂ) = -14 * riemannZeta 3 := by
    rw [hp1] at hdup
    linear_combination -hdup
  norm_num [Nat.factorial] at hp_half ⊢
  rw [hp_half]
  ring

/-! ### Lemma `lem.iyajmzy` (`main.tex:263–269`) and Half-Integer Binomials -/

/-- **Lemma `lem.iyajmzy`, part 1** (`main.tex:266`):
`Γ(r + 1 / 2) = √π / 2^(2r) * gammaChoose (2r) r * Γ(r + 1)` for all `r : ℂ` with
`∀ k : ℕ, r + 1 + k ≠ 0` (under totalized `Complex.Gamma`, both sides vanish when `2r + 1 ∈ -ℕ`
and `r + 1 ∉ -ℕ`). -/
theorem gamma_add_half_eq {r : ℂ} (hr : ∀ k : ℕ, r + 1 + k ≠ 0) :
    Complex.Gamma (r + 1 / 2) =
      (Real.pi.sqrt : ℂ) / (2 : ℂ) ^ (2 * r) * Complex.gammaChoose (2 * r) r *
        Complex.Gamma (r + 1) := by
  have hr1 : ∀ k : ℕ, r + 1 ≠ -(k : ℂ) := fun k hk ↦ hr k (by linear_combination hk)
  have hΓ : Complex.Gamma (r + 1) ≠ 0 := Complex.Gamma_ne_zero hr1
  have h12 : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hdup := Complex.gammaChoose_sub_half_self hΓ
  rw [Complex.gammaChoose_def, show r - 1 / 2 + 1 = r + 1 / 2 by ring,
    show r - 1 / 2 - r + 1 = 1 / 2 by ring, h12] at hdup
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    Complex.Gamma (r + 1 / 2)
      = Complex.Gamma (r + 1) * (Real.pi.sqrt : ℂ) *
          (Complex.Gamma (r + 1 / 2) / (Complex.Gamma (r + 1) * (Real.pi.sqrt : ℂ))) := by
        field_simp [hΓ, hpi]
    _ = Complex.Gamma (r + 1) * (Real.pi.sqrt : ℂ) *
          (Complex.gammaChoose (2 * r) r / (2 : ℂ) ^ (2 * r)) := by rw [hdup]
    _ = (Real.pi.sqrt : ℂ) / (2 : ℂ) ^ (2 * r) * Complex.gammaChoose (2 * r) r *
          Complex.Gamma (r + 1) := by ring

/-- Non-pole condition for **Lemma `lem.iyajmzy`, part 1** (`main.tex:266`): when `2 * r + 1 ∉ -ℕ`,
both `Complex.Gamma (r + 1 / 2)` and `Complex.Gamma (2 * r + 1)` are regular and nonzero. -/
theorem gamma_add_half_ne_zero {r : ℂ} (hr2 : ∀ k : ℕ, 2 * r + 1 + k ≠ 0) :
    Complex.Gamma (r + 1 / 2) ≠ 0 ∧ Complex.Gamma (2 * r + 1) ≠ 0 := by
  refine ⟨Complex.Gamma_ne_zero fun k hk ↦ ?_, Complex.Gamma_ne_zero fun k hk ↦ ?_⟩
  · exact hr2 (2 * k) (by push_cast; linear_combination 2 * hk)
  · exact hr2 k (by linear_combination hk)

/-- **Lemma `lem.iyajmzy`, part 2** (`main.tex:267`):
`Γ(-r + 1 / 2) = √π * ((-1)^r / r!) * (2^(2r) / choose(2r, r))` for all `r : ℕ`. -/
theorem gamma_neg_nat_sub_half (r : ℕ) :
    Complex.Gamma (-(r : ℂ) + 1 / 2) =
      (Real.pi.sqrt : ℂ) * ((-1 : ℂ) ^ r / (r ! : ℂ)) *
        ((2 : ℂ) ^ (2 * r) / ((2 * r).choose r : ℂ)) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_zero, Nat.choose_zero_right, mul_one]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  | succ r ih =>
    have hstep_ne : -(r : ℂ) - 1 / 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.zero_re] at hre
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hrec := Complex.Gamma_add_one (-(r : ℂ) - 1 / 2) hstep_ne
    rw [show -(r : ℂ) - 1 / 2 + 1 = -(r : ℂ) + 1 / 2 by ring, ih] at hrec
    have hlhs : -((r + 1 : ℕ) : ℂ) + 1 / 2 = -(r : ℂ) - 1 / 2 := by push_cast; ring
    have hbinom_nat : (r + 1) * (2 * (r + 1)).choose (r + 1) =
        2 * (2 * r + 1) * (2 * r).choose r := by
      have h1 := Nat.add_two_mul_catalan_succ r
      have h2 := succ_mul_catalan_eq_centralBinom (r + 1)
      rw [Nat.centralBinom_eq_two_mul_choose] at h2
      have h3 := succ_mul_catalan_eq_centralBinom r
      rw [Nat.centralBinom_eq_two_mul_choose] at h3
      calc
        (r + 1) * (2 * (r + 1)).choose (r + 1)
          = (r + 1) * ((r + 2) * catalan (r + 1)) := by rw [← h2]
        _ = (r + 1) * (2 * (2 * r + 1) * catalan r) := by rw [h1]
        _ = 2 * (2 * r + 1) * ((r + 1) * catalan r) := by ring
        _ = 2 * (2 * r + 1) * (2 * r).choose r := by rw [h3]
    have hbinom : ((r : ℂ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℂ) =
        2 * (2 * (r : ℂ) + 1) * ((2 * r).choose r : ℂ) := by
      exact_mod_cast hbinom_nat
    have h2r1 : 2 * (r : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hfac_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hcb_ne : ((2 * r).choose r : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose r ▸ Nat.centralBinom_pos r).ne'
    have hfac1 : ((r + 1)! : ℂ) = ((r : ℂ) + 1) * (r ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℂ) ^ (2 * (r + 1)) = 4 * (2 : ℂ) ^ (2 * r) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; norm_num; ring
    rw [hlhs]
    apply mul_left_cancel₀ hstep_ne
    rw [← hrec, hfac1, hpow2, pow_succ]
    have hcb_eq : ((2 * (r + 1)).choose (r + 1) : ℂ) =
        2 * (2 * (r : ℂ) + 1) * ((2 * r).choose r : ℂ) / ((r : ℂ) + 1) :=
      (eq_div_iff hr1).mpr (by linear_combination hbinom)
    rw [hcb_eq]
    have hstep_eq : -(r : ℂ) - 1 / 2 = -(2 * (r : ℂ) + 1) / 2 := by ring
    rw [hstep_eq]
    field_simp [h2r1, hr1, hfac_ne, hcb_ne]
    ring

/-- Explicit formula `\binom{n - 1 / 2}{n}_Γ = \binom{2n}{n} / 2^(2n)` (`main.tex:537`). -/
theorem gammaChoose_nat_sub_half (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) - 1 / 2) n = ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
  have hn_reg : ∀ k : ℕ, (n : ℂ) + 1 + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hΓn := gamma_add_half_eq hn_reg
  have hΓ12 : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Complex.gammaChoose_def, show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring,
    show (n : ℂ) - 1 / 2 - (n : ℂ) + 1 = 1 / 2 by ring, hΓ12, hΓn,
    Complex.Gamma_nat_eq_factorial]
  have hch : Complex.gammaChoose (2 * (n : ℂ)) (n : ℂ) = ((2 * n).choose n : ℂ) := by
    rw [← Complex.gammaChoose_natCast (2 * n) n]
    push_cast
    rfl
  have hpow : (2 : ℂ) ^ (2 * (n : ℂ)) = (2 : ℂ) ^ (2 * n) := by
    rw [show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  rw [hch, hpow]
  field_simp [hpi, hfac]

/-- Explicit formula `\binom{n + 1 / 2}{n}_Γ = (2n + 1) \binom{2n}{n} / 2^(2n)`. -/
theorem gammaChoose_nat_add_half (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) + 1 / 2) n =
      (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by
  have hhalf_ne : (n : ℂ) + 1 / 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.zero_re] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ12 : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hΓ32 : Complex.Gamma (3 / 2 : ℂ) = (Real.pi.sqrt : ℂ) / 2 := by
    have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, hΓ12] at h
    linear_combination h
  have hsub := gammaChoose_nat_sub_half n
  rw [Complex.gammaChoose_def, show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring,
    show (n : ℂ) - 1 / 2 - (n : ℂ) + 1 = 1 / 2 by ring, hΓ12] at hsub
  rw [Complex.gammaChoose_def, show (n : ℂ) + 1 / 2 + 1 = ((n : ℂ) + 1 / 2) + 1 by ring,
    show (n : ℂ) + 1 / 2 - (n : ℂ) + 1 = 3 / 2 by ring, hΓ32,
    Complex.Gamma_add_one _ hhalf_ne]
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Complex.Gamma_nat_eq_factorial] at hsub ⊢
  calc
    ((n : ℂ) + 1 / 2) * Complex.Gamma ((n : ℂ) + 1 / 2) / ((n ! : ℂ) * ((Real.pi.sqrt : ℂ) / 2))
      = (2 * (n : ℂ) + 1) * (Complex.Gamma ((n : ℂ) + 1 / 2) / ((n ! : ℂ) * Real.pi.sqrt)) := by
        field_simp [hpi, hfac]
    _ = (2 * (n : ℂ) + 1) * (((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n)) := by rw [hsub]
    _ = (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n) := by ring

/-- Explicit formula `\binom{n + 3 / 2}{n}_Γ = (2n + 1)(2n + 3) / (2^(2n) * 3) * \binom{2n}{n}`
(`main.tex:405`). -/
theorem gammaChoose_nat_add_three_halves (n : ℕ) :
    Complex.gammaChoose ((n : ℂ) + 3 / 2) n =
      (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3) / ((2 : ℂ) ^ (2 * n) * 3) *
        ((2 * n).choose n : ℂ) := by
  have h32_ne : (n : ℂ) + 3 / 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.zero_re] at hre
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ12 : Complex.Gamma (1 / 2 : ℂ) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hΓ32 : Complex.Gamma (3 / 2 : ℂ) = (Real.pi.sqrt : ℂ) / 2 := by
    have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, hΓ12] at h
    linear_combination h
  have hΓ52 : Complex.Gamma (5 / 2 : ℂ) = 3 * (Real.pi.sqrt : ℂ) / 4 := by
    have h := Complex.Gamma_add_one (3 / 2 : ℂ) (by norm_num)
    rw [show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num, hΓ32] at h
    linear_combination h
  have hadd := gammaChoose_nat_add_half n
  rw [Complex.gammaChoose_def, show (n : ℂ) + 1 / 2 + 1 = (n : ℂ) + 3 / 2 by ring,
    show (n : ℂ) + 1 / 2 - (n : ℂ) + 1 = 3 / 2 by ring, hΓ32,
    Complex.Gamma_nat_eq_factorial] at hadd
  rw [Complex.gammaChoose_def, show (n : ℂ) + 3 / 2 + 1 = ((n : ℂ) + 3 / 2) + 1 by ring,
    show (n : ℂ) + 3 / 2 - (n : ℂ) + 1 = 5 / 2 by ring, hΓ52,
    Complex.Gamma_add_one _ h32_ne, Complex.Gamma_nat_eq_factorial]
  have hpi : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ((n : ℂ) + 3 / 2) * Complex.Gamma ((n : ℂ) + 3 / 2) /
          ((n ! : ℂ) * (3 * (Real.pi.sqrt : ℂ) / 4))
      = ((2 * (n : ℂ) + 3) / 3) *
          (Complex.Gamma ((n : ℂ) + 3 / 2) / ((n ! : ℂ) * ((Real.pi.sqrt : ℂ) / 2))) := by
        field_simp [hpi, hfac]; ring
    _ = ((2 * (n : ℂ) + 3) / 3) *
          ((2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n)) := by rw [hadd]
    _ = (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 3) / ((2 : ℂ) ^ (2 * n) * 3) *
          ((2 * n).choose n : ℂ) := by ring

end Papers.arxiv_2410_22343
