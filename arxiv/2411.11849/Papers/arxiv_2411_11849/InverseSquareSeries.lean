module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_11849.HalfIntegerHarmonic
public import Papers.arxiv_2411_11849.MainIdentity

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Inverse-Square Reciprocal Binomial Series and Quadratic Euler Sums (Section 4)

This module formalizes Section 4 (`Theorems 2, 3, 5`, `Corollary 4`, and `Remark 6`, lines 239–332)
of Kunle Adegoke and Robert Frontczak, *"New harmonic number series"* (`arXiv:2411.11849v1`),
under standard Lean axioms.

## Main declarations

- `hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half`,
  `hasSum_two_pow_div_sq_mul_centralBinom_mul_choose`,
  `hasSum_two_pow_div_sq_mul_centralBinom`: Theorem 2, the intermediate
  specialization of Theorem 1 at $z = m' - 1/2$, Eq. (17), and its $m' = 0$
  specialization $\sum_{n=1}^\infty 2^{2n} / (n^2 \binom{2n}{n}) = \pi^2 / 2$.
- `hasSum_harmonicDiff_div_sq_mul_gammaChoose`, `hasSum_harmonic_div_sq_mul_gammaChoose`,
  `hasSum_harmonic_div_sq`, `hasSum_harmonic_div_sq_mul_add_two`,
  `hasSum_harmonic_div_sq_mul_add_two_mul_add_three`: Theorem 3, its
  differentiated intermediate series, and the specializations at
  $z = 0, 1, 2$.
- `hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose`: Corollary 4, obtained by
  specializing `\label{eq.lchpe3r}` at $z = m' - 1/2$.
- `hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose`,
  `hasSum_harmonic_sq_add_harmonicTwo_div_sq`,
  `hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo`: Theorem 5 and
  its specializations at $z = 0$ and $z = -1/2$.
- `hasSum_harmonic_sq_div_sq`: Remark 6, the Borwein–Borwein weight-4 quadratic
  Euler sum $\sum_{n=1}^\infty H_n^2 / n^2 = \frac{17}{4} \zeta(4)$.

## Source correspondence

- `arXiv:2411.11849v1`:
  - Section 4 (`\label{thm.f6brbmb}`, lines 239–256):
    `hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half`,
    `hasSum_two_pow_div_sq_mul_centralBinom_mul_choose`, `hasSum_two_pow_div_sq_mul_centralBinom`.
  - Section 4 (`\label{thm.zj0cogg}`, lines 258–285):
    `hasSum_harmonicDiff_div_sq_mul_gammaChoose`, `hasSum_harmonic_div_sq_mul_gammaChoose`,
    `hasSum_harmonic_div_sq`, `hasSum_harmonic_div_sq_mul_add_two`,
    `hasSum_harmonic_div_sq_mul_add_two_mul_add_three`.
  - Section 4 (`Corollary 4`, lines 287–296):
    `hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose`.
  - Section 4 (`Theorem 5`, lines 298–311):
    `hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose`,
    `hasSum_harmonic_sq_add_harmonicTwo_div_sq`,
    `hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo`.
  - Section 4 (`Remark 6`, lines 313–332): `hasSum_harmonic_sq_div_sq`.

## Formalization Notes

- In Theorems 3 and 5 (`arXiv:2411.11849v1`, lines 259 and 299), the domain is written as
  $z \in \mathbb{C} \setminus \mathbb{Z}^-$, whereas the series converge on
  $\mathrm{Re}(z) > -1$.
- In Theorem 5 (`arXiv:2411.11849v1`, line 306), the right-hand side of the $z = -1/2$
  specialization is printed as $\pi^2 / 4$ rather than $\pi^4 / 4$.
-/

@[expose] public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset
open scoped Topology

/-! ### Auxiliary `HasSum`, Zeta, Shifted Basel, and Telescoping Helpers -/

private lemma hasSum_congr_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f g : ℕ → α} {a b : α} (h : HasSum f a) (hfg : ∀ m, f m = g m) (hab : a = b) :
    HasSum g b :=
  hab ▸ h.congr_fun fun m ↦ (hfg m).symm

private lemma hasSum_ofReal_re {f : ℕ → ℂ} {g : ℕ → ℝ} {a : ℂ} {b : ℝ}
    (h : HasSum f a) (hfg : ∀ m, f m = (g m : ℂ)) (hab : a = (b : ℂ)) :
    HasSum g b := by
  refine hasSum_congr_eq (Complex.reCLM.hasSum h) (fun m ↦ ?_) ?_
  · rw [Complex.reCLM_apply, hfg m, Complex.ofReal_re]
  · rw [Complex.reCLM_apply, hab, Complex.ofReal_re]

private lemma coe_re_riemannZeta_two : (((riemannZeta 2).re : ℝ) : ℂ) = riemannZeta 2 := by
  simpa using Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 2)

private lemma coe_re_riemannZeta_three : (((riemannZeta 3).re : ℝ) : ℂ) = riemannZeta 3 := by
  simpa using Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 3)

private lemma coe_re_riemannZeta_four : (((riemannZeta 4).re : ℝ) : ℂ) = riemannZeta 4 := by
  simpa using Harmonic.coe_re_riemannZeta_nat (by decide : 2 ≤ 4)

private lemma hasSum_one_div_nat_add_one_sq :
    HasSum (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) ^ 2)) (riemannZeta 2) := by
  have hreal := Harmonic.hasSum_one_div_nat_add_one_pow (n := 2) (by decide)
  have hcast :
      (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) ^ 2)) =
        fun m : ℕ ↦ ((1 / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    ext m
    push_cast
    rfl
  rw [hcast, ← coe_re_riemannZeta_two]
  exact Complex.ofRealCLM.hasSum hreal

private lemma hasSum_one_div_nat_add_two_sq :
    HasSum (fun m : ℕ ↦ 1 / (((m + 2 : ℕ) : ℂ) ^ 2)) (riemannZeta 2 - 1) := by
  have h0 :
      HasSum (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) ^ 2))
        ((riemannZeta 2 - 1) + ∑ i ∈ Finset.range 1, 1 / (((i + 1 : ℕ) : ℂ) ^ 2)) := by
    convert hasSum_one_div_nat_add_one_sq using 1
    simp
  refine hasSum_congr_eq ((hasSum_nat_add_iff 1).mpr h0) (fun m ↦ ?_) rfl
  push_cast
  ring

private lemma hasSum_one_div_nat_add_three_sq :
    HasSum (fun m : ℕ ↦ 1 / (((m + 3 : ℕ) : ℂ) ^ 2)) (riemannZeta 2 - 5 / 4) := by
  have h0 :
      HasSum (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) ^ 2))
        ((riemannZeta 2 - 5 / 4) + ∑ i ∈ Finset.range 2, 1 / (((i + 1 : ℕ) : ℂ) ^ 2)) := by
    convert hasSum_one_div_nat_add_one_sq using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow,
      div_one, Nat.cast_one]
    ring
  refine hasSum_congr_eq ((hasSum_nat_add_iff 2).mpr h0) (fun m ↦ ?_) rfl
  push_cast
  ring

private lemma tendsto_one_div_nat_add_cast (k : ℕ) :
    Tendsto (fun N : ℕ ↦ 1 / ((N : ℂ) + (k : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm :
      (fun N : ℕ ↦ ‖1 / ((N : ℂ) + (k : ℂ))‖) = fun N : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ)) := by
    ext N
    have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (k : ℝ) tendsto_natCast_atTop_atTop)

private lemma hasSum_one_div_nat_add_sub_succ {k : ℕ} (hk : 1 ≤ k) :
    HasSum
      (fun m : ℕ ↦ 1 / ((m : ℂ) + (k : ℂ)) - 1 / ((m : ℂ) + ((k + 1 : ℕ) : ℂ)))
      (1 / (k : ℂ)) := by
  have hsumm :
      Summable
        (fun m : ℕ ↦ 1 / ((m : ℂ) + (k : ℂ)) - 1 / ((m : ℂ) + ((k + 1 : ℕ) : ℂ))) := by
    refine Summable.of_norm_bounded
      (Harmonic.summable_one_div_nat_add_one_pow (n := 2) (by decide)) fun m ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (m : ℂ) + (k : ℂ) ≠ 0 := by exact_mod_cast (show m + k ≠ 0 by omega)
    have h2 : (m : ℂ) + ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + (k + 1) ≠ 0 by omega)
    have hdiff :
        1 / ((m : ℂ) + (k : ℂ)) - 1 / ((m : ℂ) + ((k + 1 : ℕ) : ℂ)) =
          1 / (((m : ℂ) + (k : ℂ)) * ((m : ℂ) + ((k + 1 : ℕ) : ℂ))) := by
      field_simp [h1, h2]
      push_cast
      ring
    have hcast :
        ((m : ℂ) + (k : ℂ)) * ((m : ℂ) + ((k + 1 : ℕ) : ℂ)) =
          ((((m : ℝ) + (k : ℝ)) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hdiff, norm_div, norm_one, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have ha : (m : ℝ) + 1 ≤ (m : ℝ) + (k : ℝ) := by linarith
    have hb : (m : ℝ) + 1 ≤ (m : ℝ) + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have ht :
      Tendsto
        (fun N : ℕ ↦
          ∑ m ∈ Finset.range N,
            (1 / ((m : ℂ) + (k : ℂ)) - 1 / ((m : ℂ) + ((k + 1 : ℕ) : ℂ))))
        atTop (𝓝 (1 / (k : ℂ))) := by
    have hpart (N : ℕ) :
        (∑ m ∈ Finset.range N,
          (1 / ((m : ℂ) + (k : ℂ)) - 1 / ((m : ℂ) + ((k + 1 : ℕ) : ℂ)))) =
          1 / (k : ℂ) - 1 / ((N : ℂ) + (k : ℂ)) := by
      have hsub := Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℂ) + (k : ℂ))) N
      simpa [Nat.cast_add, add_assoc, add_comm (1 : ℂ) (k : ℂ)] using hsub
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_nat_add_cast k)
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat ht ▸ hsumm.hasSum

/-! ### Theorem 2 (`\label{thm.f6brbmb}`, lines 239–249) -/

/-- Intermediate half-integer specialization of Theorem 1 (`line 253` of `arXiv:2411.11849v1`):
for $m' \in \mathbb{N}$,
$$\sum_{n=1}^\infty \frac{1}{n^2 \binom{n + m' - 1/2}{n}} = \zeta(2) - H_{m' - 1/2}^{(2)}.$$ -/
theorem hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)))
      (riemannZeta 2 - genHarmonic 2 ((m' : ℂ) - 1 / 2)) := by
  refine hasSum_one_div_sq_mul_gammaChoose ?_
  have hre : (((m' : ℂ) - 1 / 2)).re = (m' : ℝ) - 1 / 2 := by norm_num
  rw [hre]
  linarith [Nat.cast_nonneg (α := ℝ) m']

/-- `tsum` form of `hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half`. -/
theorem tsum_one_div_sq_mul_gammaChoose_natCast_sub_half (m' : ℕ) :
    (∑' m : ℕ,
        1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ))) =
      riemannZeta 2 - genHarmonic 2 ((m' : ℂ) - 1 / 2) :=
  (hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half m').tsum_eq

/-- **Theorem 2 (`Eq. (17)` / `\label{eq.nw1yuwc}` of `arXiv:2411.11849v1`, complex form)**:
for any $m' \in \mathbb{N}$,
$$\sum_{n=1}^\infty \frac{2^{2n}}{n^2 \binom{2(n + m')}{n + m'} \binom{n + m'}{m'}}
= \frac{1}{\binom{2m'}{m'}} \left(3 \zeta(2) - 4 O_{m'}^{(2)}\right).$$ -/
theorem hasSum_two_pow_div_sq_mul_centralBinom_mul_choose (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ)))
      ((1 / (Nat.centralBinom m' : ℂ)) *
        (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ))) := by
  have hcb : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have h := (hasSum_one_div_sq_mul_gammaChoose_natCast_sub_half m').mul_left
    (1 / (Nat.centralBinom m' : ℂ))
  rw [genHarmonic_two_natCast_sub_half m'] at h
  have hrhs :
      (1 / (Nat.centralBinom m' : ℂ)) *
          (riemannZeta 2 - (-2 * riemannZeta 2 + 4 * (Harmonic.oddHarmonic m' 2 : ℂ))) =
        (1 / (Nat.centralBinom m' : ℂ)) *
          (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) := by
    ring
  refine hasSum_congr_eq h (fun m ↦ ?_) hrhs
  have hbin := inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m'
  calc
    (1 / (Nat.centralBinom m' : ℂ)) *
        (1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)))
      = (1 / (Nat.centralBinom m' : ℂ)) * (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) := by
        ring
    _ = (1 / (Nat.centralBinom m' : ℂ)) * (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          ((2 : ℂ) ^ (2 * (m + 1)) * (Nat.centralBinom m' : ℂ) /
            ((Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ))) := by
        rw [hbin]
    _ = (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ)) := by
        field_simp [hcb]

/-- `tsum` form of `hasSum_two_pow_div_sq_mul_centralBinom_mul_choose`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom_mul_choose (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ))) =
      (1 / (Nat.centralBinom m' : ℂ)) *
        (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) :=
  (hasSum_two_pow_div_sq_mul_centralBinom_mul_choose m').tsum_eq

/-- Real form of Theorem 2 (`Eq. (17)` / `\label{eq.nw1yuwc}`). -/
theorem hasSum_two_pow_div_sq_mul_centralBinom_mul_choose_real (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℝ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℝ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℝ) * ((m + 1 + m').choose m' : ℝ)))
      ((1 / (Nat.centralBinom m' : ℝ)) *
        (3 * (riemannZeta 2).re - 4 * Harmonic.oddHarmonic m' 2)) :=
  hasSum_ofReal_re (hasSum_two_pow_div_sq_mul_centralBinom_mul_choose m')
    (fun m ↦ by push_cast; rfl)
    (by rw [← coe_re_riemannZeta_two]; push_cast; rfl)

/-- `tsum` form of `hasSum_two_pow_div_sq_mul_centralBinom_mul_choose_real`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom_mul_choose_real (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℝ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℝ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℝ) * ((m + 1 + m').choose m' : ℝ))) =
      (1 / (Nat.centralBinom m' : ℝ)) *
        (3 * (riemannZeta 2).re - 4 * Harmonic.oddHarmonic m' 2) :=
  (hasSum_two_pow_div_sq_mul_centralBinom_mul_choose_real m').tsum_eq

/-- **Theorem 2 specialization (`line 247` of `arXiv:2411.11849v1`, complex form)**:
$$\sum_{n=1}^\infty \frac{2^{2n}}{n^2 \binom{2n}{n}} = \frac{\pi^2}{2}.$$ -/
theorem hasSum_two_pow_div_sq_mul_centralBinom :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 * (Nat.centralBinom (m + 1) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 2) := by
  have h := hasSum_two_pow_div_sq_mul_centralBinom_mul_choose 0
  have hodd0 : Harmonic.oddHarmonic 0 2 = 0 := by
    have hc : (Harmonic.oddHarmonic 0 ((2 : ℕ) : ℝ) : ℂ) = 0 := by
      rw [← oddGenHarmonic_natCast_eq_real 2 0, Nat.cast_zero]
      exact oddGenHarmonic_zero_right 2
    rw [Nat.cast_ofNat] at hc
    exact Complex.ofReal_eq_zero.mp hc
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    div_one, one_mul, hodd0, Complex.ofReal_zero, mul_zero, sub_zero] at h
  rw [riemannZeta_two] at h
  have hrhs : 3 * ((Real.pi : ℂ) ^ 2 / 6) = (Real.pi : ℂ) ^ 2 / 2 := by ring
  rwa [hrhs] at h

/-- `tsum` form of `hasSum_two_pow_div_sq_mul_centralBinom`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 * (Nat.centralBinom (m + 1) : ℂ))) =
      (Real.pi : ℂ) ^ 2 / 2 :=
  hasSum_two_pow_div_sq_mul_centralBinom.tsum_eq

/-- Real form of the $m' = 0$ specialization of Theorem 2 (`line 247` of `arXiv:2411.11849v1`):
$\sum_{n=1}^\infty \frac{2^{2n}}{n^2 \binom{2n}{n}} = \frac{\pi^2}{2}$. -/
theorem hasSum_two_pow_div_sq_mul_centralBinom_real :
    HasSum
      (fun m : ℕ ↦
        (2 : ℝ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (m + 1) : ℝ)))
      (Real.pi ^ 2 / 2) :=
  hasSum_ofReal_re hasSum_two_pow_div_sq_mul_centralBinom
    (fun m ↦ by push_cast; rfl) (by push_cast; rfl)

/-- `tsum` form of `hasSum_two_pow_div_sq_mul_centralBinom_real`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom_real :
    (∑' m : ℕ,
        (2 : ℝ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (m + 1) : ℝ))) =
      Real.pi ^ 2 / 2 :=
  hasSum_two_pow_div_sq_mul_centralBinom_real.tsum_eq

/-! ### Theorem 3 (`\label{thm.zj0cogg}`, lines 258–285) -/

/-- Differentiated form of Theorem 1 (`\label{eq.lchpe3r}`, line 273 of `arXiv:2411.11849v1`):
for every $z \in \mathbb{C}$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{H_{n + z} - H_z}{n^2 \binom{n + z}{n}}
= 2 \left(\zeta(3) - H_z^{(3)}\right).$$ -/
theorem hasSum_harmonicDiff_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (2 * (riemannZeta 3 - genHarmonic 3 z)) := by
  let a : ℕ → ℂ := fun n ↦ 1 / (n : ℂ) ^ 2
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    dsimp [a]
    have hcast : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, norm_pow, hcast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hF :
      ∀ w : ℂ, -1 < w.re →
        HasSum
          (fun m : ℕ ↦
            a (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))
          (riemannZeta 2 - genHarmonic 2 w) := by
    intro w hw
    refine (hasSum_one_div_sq_mul_gammaChoose hw).congr_fun fun m ↦ ?_
    dsimp [a]
    rw [div_div]
  have hd := (hasSum_deriv_tsum_div_gammaChoose zero_le_one ha hF hz).neg
  have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using not_neg_natCast_of_neg_one_lt_re hz j
  have hderiv :
      HasDerivAt (fun w : ℂ ↦ riemannZeta 2 - genHarmonic 2 w)
        (-(2 * (riemannZeta 3 - genHarmonic 3 z))) z := by
    have h2 := (hasDerivAt_genHarmonic (r := 2) (by decide) hz_shift).const_sub (riemannZeta 2)
    simpa using h2
  rw [hderiv.deriv, neg_neg] at hd
  refine hd.congr_fun fun m ↦ ?_
  dsimp [a]
  ring

/-- `tsum` form of `hasSum_harmonicDiff_div_sq_mul_gammaChoose`. -/
theorem tsum_harmonicDiff_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      2 * (riemannZeta 3 - genHarmonic 3 z) :=
  (hasSum_harmonicDiff_div_sq_mul_gammaChoose hz).tsum_eq

/-- **Theorem 3 (`Eq. (19)` / `\label{eq.jdzztai}` of `arXiv:2411.11849v1`)**:
for every $z \in \mathbb{C}$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{H_{n + z}}{n^2 \binom{n + z}{n}}
= H_z \left(\zeta(2) - H_z^{(2)}\right) + 2 \left(\zeta(3) - H_z^{(3)}\right).$$ -/
theorem hasSum_harmonic_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (genHarmonic 1 z * (riemannZeta 2 - genHarmonic 2 z) +
        2 * (riemannZeta 3 - genHarmonic 3 z)) := by
  have h1 := hasSum_harmonicDiff_div_sq_mul_gammaChoose hz
  have h2 := (hasSum_one_div_sq_mul_gammaChoose hz).mul_left (genHarmonic 1 z)
  rw [add_comm (genHarmonic 1 z * (riemannZeta 2 - genHarmonic 2 z))]
  refine (h1.add h2).congr_fun fun m ↦ ?_
  ring

/-- `tsum` form of `hasSum_harmonic_div_sq_mul_gammaChoose`. -/
theorem tsum_harmonic_div_sq_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
      genHarmonic 1 z * (riemannZeta 2 - genHarmonic 2 z) +
        2 * (riemannZeta 3 - genHarmonic 3 z) :=
  (hasSum_harmonic_div_sq_mul_gammaChoose hz).tsum_eq

/-- **Theorem 3 specialization at $z = 0$ (`line 265` of `arXiv:2411.11849v1`, complex form)**:
$$\sum_{n=1}^\infty \frac{H_n}{n^2} = 2 \zeta(3).$$ -/
theorem hasSum_harmonic_div_sq :
    HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2))
      (2 * riemannZeta 3) := by
  have h := hasSum_harmonic_div_sq_mul_gammaChoose (z := 0) (by norm_num)
  simp only [add_zero, gammaChoose_natCast, Nat.choose_self, Nat.cast_one, mul_one,
    genHarmonic_one_natCast, genHarmonic_zero_right, zero_mul, sub_zero, zero_add] at h
  exact h

/-- `tsum` form of `hasSum_harmonic_div_sq`. -/
theorem tsum_harmonic_div_sq :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2)) = 2 * riemannZeta 3 :=
  hasSum_harmonic_div_sq.tsum_eq

/-- Real form of Theorem 3 at $z = 0$ (`line 265` of `arXiv:2411.11849v1`):
$\sum_{n=1}^\infty \frac{H_n}{n^2} = 2 \zeta(3)$. -/
theorem hasSum_harmonic_div_sq_real :
    HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2))
      (2 * (riemannZeta 3).re) :=
  hasSum_ofReal_re hasSum_harmonic_div_sq
    (fun m ↦ by push_cast; rfl)
    (by rw [← coe_re_riemannZeta_three]; push_cast; rfl)

/-- `tsum` form of `hasSum_harmonic_div_sq_real`. -/
theorem tsum_harmonic_div_sq_real :
    (∑' m : ℕ, (harmonic (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) = 2 * (riemannZeta 3).re :=
  hasSum_harmonic_div_sq_real.tsum_eq

/-- **Theorem 3 specialization at $z = 1$ (`\label{eq.b4jk2f8}`, line 266, complex form)**:
$$\sum_{n=1}^\infty \frac{H_n}{n^2 (n + 1)} = 2 \zeta(3) - \zeta(2).$$ -/
theorem hasSum_harmonic_div_sq_mul_add_two :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)))
      (2 * riemannZeta 3 - riemannZeta 2) := by
  have h1 := hasSum_harmonic_div_sq_mul_gammaChoose (z := 1) (by norm_num)
  have hterm :
      (fun m : ℕ ↦
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + 1) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + 1) ((m + 1 : ℕ) : ℂ))) =
        fun m : ℕ ↦
          (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ)) +
            (1 / (((m + 1 : ℕ) : ℂ) ^ 2) + 1 / (((m + 2 : ℕ) : ℂ) ^ 2) -
              2 * (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + ((1 + 1 : ℕ) : ℂ)))) := by
    ext m
    have harg : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    have hch :
        gammaChoose (((m + 1 : ℕ) : ℂ) + 1) ((m + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := by
      rw [harg, gammaChoose_natCast, Nat.choose_succ_self_right]
    have hh :
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + 1) =
          (harmonic (m + 1) : ℂ) + 1 / ((m + 2 : ℕ) : ℂ) := by
      rw [harg, genHarmonic_one_natCast, harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast]
      push_cast
      ring
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    rw [hch, hh]
    push_cast
    field_simp [hm1, hm2]
    ring
  have htail :
      HasSum
        (fun m : ℕ ↦
          1 / (((m + 1 : ℕ) : ℂ) ^ 2) + 1 / (((m + 2 : ℕ) : ℂ) ^ 2) -
            2 * (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + ((1 + 1 : ℕ) : ℂ))))
        (2 * riemannZeta 2 - 3) := by
    have hs := (hasSum_one_div_nat_add_one_sq.add hasSum_one_div_nat_add_two_sq).sub
      ((hasSum_one_div_nat_add_sub_succ (k := 1) (le_refl 1)).mul_left 2)
    have hrhs : riemannZeta 2 + (riemannZeta 2 - 1) - 2 * (1 / ((1 : ℕ) : ℂ)) =
        2 * riemannZeta 2 - 3 := by
      simp only [Nat.cast_one]
      ring
    exact hasSum_congr_eq hs (fun m ↦ by simp only [Nat.cast_one]) hrhs
  rw [hterm] at h1
  have hsub := h1.sub htail
  have hg1 : genHarmonic 1 1 = 1 := by
    simpa [genHarmonic_natCast] using genHarmonic_natCast 1 1
  have hg2 : genHarmonic 2 1 = 1 := by
    simpa [genHarmonic_natCast] using genHarmonic_natCast 2 1
  have hg3 : genHarmonic 3 1 = 1 := by
    simpa [genHarmonic_natCast] using genHarmonic_natCast 3 1
  rw [hg1, hg2, hg3] at hsub
  have hrhs :
      1 * (riemannZeta 2 - 1) + 2 * (riemannZeta 3 - 1) - (2 * riemannZeta 2 - 3) =
        2 * riemannZeta 3 - riemannZeta 2 := by
    ring
  exact hasSum_congr_eq hsub (fun m ↦ by ring) hrhs

/-- `tsum` form of `hasSum_harmonic_div_sq_mul_add_two`. -/
theorem tsum_harmonic_div_sq_mul_add_two :
    (∑' m : ℕ,
        (harmonic (m + 1) : ℂ) / (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ))) =
      2 * riemannZeta 3 - riemannZeta 2 :=
  hasSum_harmonic_div_sq_mul_add_two.tsum_eq

/-- Real form of Theorem 3 at $z = 1$ (`\label{eq.b4jk2f8}`, line 266). -/
theorem hasSum_harmonic_div_sq_mul_add_two_real :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ)))
      (2 * (riemannZeta 3).re - (riemannZeta 2).re) :=
  hasSum_ofReal_re hasSum_harmonic_div_sq_mul_add_two
    (fun m ↦ by push_cast; rfl)
    (by
      rw [← coe_re_riemannZeta_three, ← coe_re_riemannZeta_two]
      push_cast
      rfl)

/-- `tsum` form of `hasSum_harmonic_div_sq_mul_add_two_real`. -/
theorem tsum_harmonic_div_sq_mul_add_two_real :
    (∑' m : ℕ,
        (harmonic (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ))) =
      2 * (riemannZeta 3).re - (riemannZeta 2).re :=
  hasSum_harmonic_div_sq_mul_add_two_real.tsum_eq

/-- **Theorem 3 specialization at $z = 2$ (`line 267` of `arXiv:2411.11849v1`, complex form)**:
$$\sum_{n=1}^\infty \frac{H_n}{n^2 (n + 1) (n + 2)}
= \zeta(3) - \frac{3}{4} \zeta(2) + \frac{1}{4}.$$ -/
theorem hasSum_harmonic_div_sq_mul_add_two_mul_add_three :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℂ) /
          (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)))
      (riemannZeta 3 - (3 / 4) * riemannZeta 2 + 1 / 4) := by
  have h2 := (hasSum_harmonic_div_sq_mul_gammaChoose (z := 2) (by norm_num)).mul_left (1 / 2 : ℂ)
  have hterm :
      (fun m : ℕ ↦
        (1 / 2 : ℂ) *
          (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + 2) /
            (((m + 1 : ℕ) : ℂ) ^ 2 *
              gammaChoose (((m + 1 : ℕ) : ℂ) + 2) ((m + 1 : ℕ) : ℂ)))) =
        fun m : ℕ ↦
          (harmonic (m + 1) : ℂ) /
            (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) +
            ((3 / 4 : ℂ) * (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) +
              (1 / (((m + 2 : ℕ) : ℂ) ^ 2)) -
              (1 / 4 : ℂ) * (1 / (((m + 3 : ℕ) : ℂ) ^ 2)) -
              (7 / 4 : ℂ) * (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + ((1 + 1 : ℕ) : ℂ))) +
              (1 / 4 : ℂ) * (1 / ((m : ℂ) + 2) - 1 / ((m : ℂ) + ((2 + 1 : ℕ) : ℂ)))) := by
    ext m
    have harg : ((m + 1 : ℕ) : ℂ) + 2 = ((m + 3 : ℕ) : ℂ) := by push_cast; ring
    have hchoose_nat : 2 * (m + 3).choose (m + 1) = (m + 2) * (m + 3) := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ m + 3),
        show m + 3 - (m + 1) = 2 by omega, Nat.choose_two_right]
      have hdvd : 2 ∣ (m + 2) * (m + 3) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact dvd_mul_of_dvd_left (by omega) _
        · exact dvd_mul_of_dvd_right (by omega) _
      have hprod : (m + 3) * (m + 3 - 1) = (m + 2) * (m + 3) := by
        have hsub : m + 3 - 1 = m + 2 := by omega
        rw [hsub, mul_comm]
      rw [hprod]
      exact Nat.mul_div_cancel' hdvd
    have hch :
        gammaChoose (((m + 1 : ℕ) : ℂ) + 2) ((m + 1 : ℕ) : ℂ) =
          (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) / 2 := by
      rw [harg, gammaChoose_natCast]
      have hcast : (2 : ℂ) * ((m + 3).choose (m + 1) : ℂ) =
          ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) := by
        exact_mod_cast hchoose_nat
      linear_combination (1 / 2 : ℂ) * hcast
    have hh :
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + 2) =
          (harmonic (m + 1) : ℂ) + 1 / ((m + 2 : ℕ) : ℂ) + 1 / ((m + 3 : ℕ) : ℂ) := by
      rw [harg, genHarmonic_one_natCast, harmonic_succ, harmonic_succ, Rat.cast_add, Rat.cast_add,
        Rat.cast_inv, Rat.cast_inv, Rat.cast_natCast, Rat.cast_natCast]
      push_cast
      ring
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hm3 : (m : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 2)
    rw [hch, hh]
    push_cast
    field_simp [hm1, hm2, hm3]
    ring
  have htail :
      HasSum
        (fun m : ℕ ↦
          (3 / 4 : ℂ) * (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) +
            (1 / (((m + 2 : ℕ) : ℂ) ^ 2)) -
            (1 / 4 : ℂ) * (1 / (((m + 3 : ℕ) : ℂ) ^ 2)) -
            (7 / 4 : ℂ) * (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + ((1 + 1 : ℕ) : ℂ))) +
            (1 / 4 : ℂ) * (1 / ((m : ℂ) + 2) - 1 / ((m : ℂ) + ((2 + 1 : ℕ) : ℂ))))
        ((3 / 2 : ℂ) * riemannZeta 2 - 37 / 16) := by
    have hs1 := hasSum_one_div_nat_add_one_sq.mul_left (3 / 4 : ℂ)
    have hs2 := hasSum_one_div_nat_add_two_sq
    have hs3 := hasSum_one_div_nat_add_three_sq.mul_left (1 / 4 : ℂ)
    have hs4 := (hasSum_one_div_nat_add_sub_succ (k := 1) (le_refl 1)).mul_left (7 / 4 : ℂ)
    have hs5 := (hasSum_one_div_nat_add_sub_succ (k := 2) (by decide)).mul_left (1 / 4 : ℂ)
    have hs := (((hs1.add hs2).sub hs3).sub hs4).add hs5
    have hrhs :
        (3 / 4 : ℂ) * riemannZeta 2 + (riemannZeta 2 - 1) -
            (1 / 4 : ℂ) * (riemannZeta 2 - 5 / 4) -
            (7 / 4 : ℂ) * (1 / ((1 : ℕ) : ℂ)) + (1 / 4 : ℂ) * (1 / ((2 : ℕ) : ℂ)) =
          (3 / 2 : ℂ) * riemannZeta 2 - 37 / 16 := by
      simp only [Nat.cast_one, Nat.cast_ofNat]
      ring
    exact hasSum_congr_eq hs (fun m ↦ by simp only [Nat.cast_one, Nat.cast_ofNat]) hrhs
  rw [hterm] at h2
  have hsub := h2.sub htail
  have hg1 : genHarmonic 1 2 = 3 / 2 := by
    have h := genHarmonic_natCast 1 2
    rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton] at h
    rw [h]
    norm_num
  have hg2 : genHarmonic 2 2 = 5 / 4 := by
    have h := genHarmonic_natCast 2 2
    rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton] at h
    rw [h]
    norm_num
  have hg3 : genHarmonic 3 2 = 9 / 8 := by
    have h := genHarmonic_natCast 3 2
    rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton] at h
    rw [h]
    norm_num
  rw [hg1, hg2, hg3] at hsub
  have hrhs :
      (1 / 2 : ℂ) * ((3 / 2) * (riemannZeta 2 - 5 / 4) + 2 * (riemannZeta 3 - 9 / 8)) -
          ((3 / 2 : ℂ) * riemannZeta 2 - 37 / 16) =
        riemannZeta 3 - (3 / 4) * riemannZeta 2 + 1 / 4 := by
    ring
  exact hasSum_congr_eq hsub (fun m ↦ by ring) hrhs

/-- `tsum` form of `hasSum_harmonic_div_sq_mul_add_two_mul_add_three`. -/
theorem tsum_harmonic_div_sq_mul_add_two_mul_add_three :
    (∑' m : ℕ,
        (harmonic (m + 1) : ℂ) /
          (((m + 1 : ℕ) : ℂ) ^ 2 * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) =
      riemannZeta 3 - (3 / 4) * riemannZeta 2 + 1 / 4 :=
  hasSum_harmonic_div_sq_mul_add_two_mul_add_three.tsum_eq

/-- Real form of Theorem 3 at $z = 2$ (`line 267` of `arXiv:2411.11849v1`). -/
theorem hasSum_harmonic_div_sq_mul_add_two_mul_add_three_real :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℝ) /
          (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)))
      ((riemannZeta 3).re - (3 / 4) * (riemannZeta 2).re + 1 / 4) :=
  hasSum_ofReal_re hasSum_harmonic_div_sq_mul_add_two_mul_add_three
    (fun m ↦ by push_cast; rfl)
    (by
      rw [← coe_re_riemannZeta_three, ← coe_re_riemannZeta_two]
      push_cast
      rfl)

/-- `tsum` form of `hasSum_harmonic_div_sq_mul_add_two_mul_add_three_real`. -/
theorem tsum_harmonic_div_sq_mul_add_two_mul_add_three_real :
    (∑' m : ℕ,
        (harmonic (m + 1) : ℝ) /
          (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))) =
      (riemannZeta 3).re - (3 / 4) * (riemannZeta 2).re + 1 / 4 :=
  hasSum_harmonic_div_sq_mul_add_two_mul_add_three_real.tsum_eq

/-! ### Corollary 4 (lines 287–296) -/

/-- **Corollary 4 (`line 290` of `arXiv:2411.11849v1`, complex form)**:
for any $m' \in \mathbb{N}$,
$$\sum_{n=1}^\infty \frac{2^{2n} O_{n + m'}}{n^2 \binom{2(n + m')}{n + m'} \binom{n + m'}{m'}}
= \frac{1}{\binom{2m'}{m'}} \left( O_{m'} \left(3 \zeta(2) - 4 O_{m'}^{(2)}\right) +
\left(7 \zeta(3) - 8 O_{m'}^{(3)}\right) \right).$$ -/
theorem hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ)))
      ((1 / (Nat.centralBinom m' : ℂ)) *
        ((Harmonic.oddHarmonic m' 1 : ℂ) *
            (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) +
          (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ)))) := by
  have hre : -1 < (((m' : ℂ) - 1 / 2)).re := by
    have hr : (((m' : ℂ) - 1 / 2)).re = (m' : ℝ) - 1 / 2 := by norm_num
    rw [hr]
    linarith [Nat.cast_nonneg (α := ℝ) m']
  have hcb : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have hdiff := (hasSum_harmonicDiff_div_sq_mul_gammaChoose hre).mul_left
    (1 / (2 * (Nat.centralBinom m' : ℂ)))
  have hh3 := genHarmonic_succ_natCast_sub_half 2 m'
  rw [genHarmonic_three_neg_one_half] at hh3
  have hh3' :
      genHarmonic 3 ((m' : ℂ) - 1 / 2) =
        -6 * riemannZeta 3 + 8 * (Harmonic.oddHarmonic m' 3 : ℂ) := by
    have h2 : (2 : ℂ) ^ (2 + 1) = 8 := by norm_num
    rw [h2] at hh3
    linear_combination hh3
  rw [hh3'] at hdiff
  have hrhs1 :
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (2 * (riemannZeta 3 - (-6 * riemannZeta 3 + 8 * (Harmonic.oddHarmonic m' 3 : ℂ)))) =
        (1 / (Nat.centralBinom m' : ℂ)) *
          (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ)) := by
    field_simp [hcb]
    ring
  have hdiff_sum :
      HasSum
        (fun m : ℕ ↦
          (2 : ℂ) ^ (2 * (m + 1)) *
              ((Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) - (Harmonic.oddHarmonic m' 1 : ℂ)) /
            (((m + 1 : ℕ) : ℂ) ^ 2 *
              (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ)))
        ((1 / (Nat.centralBinom m' : ℂ)) *
          (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ))) := by
    refine hasSum_congr_eq hdiff (fun m ↦ ?_) hrhs1
    have harg :
        ((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2) = (((m + 1 + m' : ℕ) : ℂ) - 1 / 2) := by
      push_cast
      ring
    have hbin := inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m'
    rw [harg, genHarmonic_one_natCast_sub_half (m + 1 + m'), genHarmonic_one_natCast_sub_half m']
    calc
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          (((2 * (Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) - 2 * (Real.log 2 : ℂ)) -
              (2 * (Harmonic.oddHarmonic m' 1 : ℂ) - 2 * (Real.log 2 : ℂ))) /
            (((m + 1 : ℕ) : ℂ) ^ 2 *
              gammaChoose (((m + 1 + m' : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)))
        = (1 / (2 * (Nat.centralBinom m' : ℂ))) *
            ((2 * ((Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) -
              (Harmonic.oddHarmonic m' 1 : ℂ))) / (((m + 1 : ℕ) : ℂ) ^ 2)) *
            (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) := by
          rw [harg]
          ring
      _ = (1 / (2 * (Nat.centralBinom m' : ℂ))) *
            ((2 * ((Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) -
              (Harmonic.oddHarmonic m' 1 : ℂ))) / (((m + 1 : ℕ) : ℂ) ^ 2)) *
            ((2 : ℂ) ^ (2 * (m + 1)) * (Nat.centralBinom m' : ℂ) /
              ((Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ))) := by
          rw [hbin]
      _ = (2 : ℂ) ^ (2 * (m + 1)) *
            ((Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) - (Harmonic.oddHarmonic m' 1 : ℂ)) /
            (((m + 1 : ℕ) : ℂ) ^ 2 *
              (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ)) := by
          field_simp [hcb]
  have hshift := (hasSum_two_pow_div_sq_mul_centralBinom_mul_choose m').mul_left
    (Harmonic.oddHarmonic m' 1 : ℂ)
  rw [add_comm ((Harmonic.oddHarmonic m' 1 : ℂ) * _)]
  exact hasSum_congr_eq (hdiff_sum.add hshift) (fun m ↦ by ring) (by ring)

/-- `tsum` form of `hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose`. -/
theorem tsum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℂ) * ((m + 1 + m').choose m' : ℂ))) =
      (1 / (Nat.centralBinom m' : ℂ)) *
        ((Harmonic.oddHarmonic m' 1 : ℂ) *
            (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) +
          (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ))) :=
  (hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose m').tsum_eq

/-- Real form of Corollary 4 (`line 290` of `arXiv:2411.11849v1`). -/
theorem hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose_real (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℝ) ^ (2 * (m + 1)) * Harmonic.oddHarmonic (m + 1 + m') 1 /
          (((m + 1 : ℕ) : ℝ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℝ) * ((m + 1 + m').choose m' : ℝ)))
      ((1 / (Nat.centralBinom m' : ℝ)) *
        (Harmonic.oddHarmonic m' 1 * (3 * (riemannZeta 2).re - 4 * Harmonic.oddHarmonic m' 2) +
          (7 * (riemannZeta 3).re - 8 * Harmonic.oddHarmonic m' 3))) :=
  hasSum_ofReal_re (hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose m')
    (fun m ↦ by push_cast; rfl)
    (by
      rw [← coe_re_riemannZeta_two, ← coe_re_riemannZeta_three]
      push_cast
      rfl)

/-- `tsum` form of `hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose_real`. -/
theorem tsum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose_real (m' : ℕ) :
    (∑' m : ℕ,
        (2 : ℝ) ^ (2 * (m + 1)) * Harmonic.oddHarmonic (m + 1 + m') 1 /
          (((m + 1 : ℕ) : ℝ) ^ 2 *
            (Nat.centralBinom (m + 1 + m') : ℝ) * ((m + 1 + m').choose m' : ℝ))) =
      (1 / (Nat.centralBinom m' : ℝ)) *
        (Harmonic.oddHarmonic m' 1 * (3 * (riemannZeta 2).re - 4 * Harmonic.oddHarmonic m' 2) +
          (7 * (riemannZeta 3).re - 8 * Harmonic.oddHarmonic m' 3)) :=
  (hasSum_two_pow_mul_oddHarmonic_div_sq_mul_centralBinom_mul_choose_real m').tsum_eq

/-! ### Theorem 5 and Remark 6 (lines 298–332) -/

/-- **Theorem 5 (`line 301` of `arXiv:2411.11849v1`)**:
for every $z \in \mathbb{C}$ with $\mathrm{Re}(z) > -1$,
$$\sum_{n=1}^\infty \frac{\left(H_{n + z} - H_z\right)^2 + H_{n + z}^{(2)} - H_z^{(2)}}
{n^2 \binom{n + z}{z}} = 6 \zeta(4) - 6 H_z^{(4)}.$$ -/
theorem hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose
    {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
          (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z))
      (6 * riemannZeta 4 - 6 * genHarmonic 4 z) := by
  let a : ℕ → ℂ := fun n ↦ 1 / (n : ℂ) ^ 2
  have ha : ∀ m : ℕ, ‖a (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦ by
    dsimp [a]
    have hcast : ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_one, norm_pow, hcast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hG :
      ∀ w : ℂ, -1 < w.re →
        HasSum
          (fun m : ℕ ↦
            a (m + 1) *
              ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
                gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)))
          (2 * (riemannZeta 3 - genHarmonic 3 w)) := by
    intro w hw
    refine (hasSum_harmonicDiff_div_sq_mul_gammaChoose hw).congr_fun fun m ↦ ?_
    dsimp [a]
    ring
  have hd := hasSum_second_deriv_tsum_div_gammaChoose zero_le_one ha hG hz
  have hz_shift : ∀ j : ℕ, z + ((j : ℂ) + 1) ≠ 0 := fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using not_neg_natCast_of_neg_one_lt_re hz j
  have hderiv :
      HasDerivAt (fun w : ℂ ↦ 2 * (riemannZeta 3 - genHarmonic 3 w))
        (2 * -(3 * (riemannZeta 4 - genHarmonic 4 z))) z := by
    have h3 := (hasDerivAt_genHarmonic (r := 3) (by decide) hz_shift).const_sub (riemannZeta 3)
    simpa using h3.const_mul (2 : ℂ)
  have hrhs :
      -(2 * -(3 * (riemannZeta 4 - genHarmonic 4 z))) =
        6 * riemannZeta 4 - 6 * genHarmonic 4 z := by
    ring
  rw [hderiv.deriv, hrhs] at hd
  refine hd.congr_fun fun m ↦ ?_
  dsimp [a]
  rw [← gammaChoose_natCast_add_natCast (m + 1) z]
  ring

/-- `tsum` form of `hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose`. -/
theorem tsum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose
    {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ,
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
          (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z)) =
      6 * riemannZeta 4 - 6 * genHarmonic 4 z :=
  (hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose hz).tsum_eq

/-- **Theorem 5 specialization at $z = 0$ (`\label{eq.hyyfilz}`, line 305, complex form)**:
$$\sum_{n=1}^\infty \frac{H_n^2 + H_n^{(2)}}{n^2} = 6 \zeta(4).$$ -/
theorem hasSum_harmonic_sq_add_harmonicTwo_div_sq :
    HasSum
      (fun m : ℕ ↦
        ((harmonic (m + 1) : ℂ) ^ 2 + (Harmonic.genHarmonic (m + 1) 2 : ℂ)) /
          (((m + 1 : ℕ) : ℂ) ^ 2))
      (6 * riemannZeta 4) := by
  have h := hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose (z := 0) (by norm_num)
  refine hasSum_congr_eq h (fun m ↦ ?_) (by simp)
  have hch : gammaChoose (((m + 1 : ℕ) : ℂ)) 0 = 1 := by
    rw [← Nat.cast_zero, gammaChoose_natCast, Nat.choose_zero_right, Nat.cast_one]
  rw [add_zero, genHarmonic_zero_right, sub_zero, genHarmonic_zero_right, sub_zero,
    genHarmonic_one_natCast, genHarmonic_natCast_eq_real 2 (m + 1), hch, mul_one]
  norm_num

/-- `tsum` form of `hasSum_harmonic_sq_add_harmonicTwo_div_sq`. -/
theorem tsum_harmonic_sq_add_harmonicTwo_div_sq :
    (∑' m : ℕ,
        ((harmonic (m + 1) : ℂ) ^ 2 + (Harmonic.genHarmonic (m + 1) 2 : ℂ)) /
          (((m + 1 : ℕ) : ℂ) ^ 2)) =
      6 * riemannZeta 4 :=
  hasSum_harmonic_sq_add_harmonicTwo_div_sq.tsum_eq

/-- Real form of Theorem 5 at $z = 0$ (`\label{eq.hyyfilz}`, line 305). -/
theorem hasSum_harmonic_sq_add_harmonicTwo_div_sq_real :
    HasSum
      (fun m : ℕ ↦
        ((harmonic (m + 1) : ℝ) ^ 2 + Harmonic.genHarmonic (m + 1) 2) /
          (((m + 1 : ℕ) : ℝ) ^ 2))
      (6 * (riemannZeta 4).re) :=
  hasSum_ofReal_re hasSum_harmonic_sq_add_harmonicTwo_div_sq
    (fun m ↦ by push_cast; rfl)
    (by rw [← coe_re_riemannZeta_four]; push_cast; rfl)

/-- `tsum` form of `hasSum_harmonic_sq_add_harmonicTwo_div_sq_real`. -/
theorem tsum_harmonic_sq_add_harmonicTwo_div_sq_real :
    (∑' m : ℕ,
        ((harmonic (m + 1) : ℝ) ^ 2 + Harmonic.genHarmonic (m + 1) 2) /
          (((m + 1 : ℕ) : ℝ) ^ 2)) =
      6 * (riemannZeta 4).re :=
  hasSum_harmonic_sq_add_harmonicTwo_div_sq_real.tsum_eq

/-- **Theorem 5 specialization at $z = -1/2$ (`line 306` of `arXiv:2411.11849v1`, complex form)**:
$$\sum_{n=1}^\infty \frac{1}{n^2} \frac{2^{2n}}{\binom{2n}{n}} \left(O_n^2 + O_n^{(2)}\right)
= \frac{\pi^4}{4}.$$
(In `arXiv:2411.11849v1`, line 306 prints $\pi^2 / 4$ in place of $\pi^4 / 4$.) -/
theorem hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo :
    HasSum
      (fun m : ℕ ↦
        (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          ((2 : ℂ) ^ (2 * (m + 1)) / (Nat.centralBinom (m + 1) : ℂ)) *
          ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ)))
      ((Real.pi : ℂ) ^ 4 / 4) := by
  have h := (hasSum_harmonicDiff_sq_add_harmonicTwoDiff_div_sq_mul_gammaChoose
    (z := -1 / 2) (by norm_num)).mul_left (1 / 4 : ℂ)
  rw [genHarmonic_four_neg_one_half, riemannZeta_four] at h
  have hrhs :
      (1 / 4 : ℂ) * (6 * ((Real.pi : ℂ) ^ 4 / 90) - 6 * (-14 * ((Real.pi : ℂ) ^ 4 / 90))) =
        (Real.pi : ℂ) ^ 4 / 4 := by
    ring
  refine hasSum_congr_eq h (fun m ↦ ?_) hrhs
  have harg : ((m + 1 : ℕ) : ℂ) + (-1 / 2 : ℂ) = ((m + 1 : ℕ) : ℂ) - 1 / 2 := by ring
  have hh1 := genHarmonic_succ_natCast_sub_half 0 (m + 1)
  have hh2 := genHarmonic_succ_natCast_sub_half 1 (m + 1)
  simp only [zero_add, pow_one, Nat.cast_one] at hh1
  have h2pow : (2 : ℂ) ^ (1 + 1) = 4 := by norm_num
  rw [h2pow] at hh2
  rw [← gammaChoose_natCast_add_natCast (m + 1) (-1 / 2), harg, hh1, hh2]
  have hbin := inv_gammaChoose_natCast_sub_half (m + 1)
  calc
    (1 / 4 : ℂ) *
        (((2 * (Harmonic.oddHarmonic (m + 1) 1 : ℂ)) ^ 2 +
            4 * (Harmonic.oddHarmonic (m + 1) 2 : ℂ)) /
          (((m + 1 : ℕ) : ℂ) ^ 2 *
            gammaChoose (((m + 1 : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)))
      = (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          (1 / gammaChoose (((m + 1 : ℕ) : ℂ) - 1 / 2) ((m + 1 : ℕ) : ℂ)) *
          ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ)) := by
        ring
    _ = (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          ((2 : ℂ) ^ (2 * (m + 1)) / (Nat.centralBinom (m + 1) : ℂ)) *
          ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ)) := by
        rw [hbin]

/-- `tsum` form of
`hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo :
    (∑' m : ℕ,
        (1 / (((m + 1 : ℕ) : ℂ) ^ 2)) *
          ((2 : ℂ) ^ (2 * (m + 1)) / (Nat.centralBinom (m + 1) : ℂ)) *
          ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ))) =
      (Real.pi : ℂ) ^ 4 / 4 :=
  hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo.tsum_eq

/-- Real form of Theorem 5 at $z = -1/2$ (`line 306` of `arXiv:2411.11849v1`):
$\sum_{n=1}^\infty \frac{1}{n^2} \frac{2^{2n}}{\binom{2n}{n}} \left(O_n^2 + O_n^{(2)}\right)
= \frac{\pi^4}{4}$. -/
theorem hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo_real :
    HasSum
      (fun m : ℕ ↦
        (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          ((2 : ℝ) ^ (2 * (m + 1)) / (Nat.centralBinom (m + 1) : ℝ)) *
          (Harmonic.oddHarmonic (m + 1) 1 ^ 2 + Harmonic.oddHarmonic (m + 1) 2))
      (Real.pi ^ 4 / 4) :=
  hasSum_ofReal_re
    hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo
    (fun m ↦ by push_cast; rfl) (by push_cast; rfl)

/-- `tsum` form of
`hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo_real`. -/
theorem tsum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo_real :
    (∑' m : ℕ,
        (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) *
          ((2 : ℝ) ^ (2 * (m + 1)) / (Nat.centralBinom (m + 1) : ℝ)) *
          (Harmonic.oddHarmonic (m + 1) 1 ^ 2 + Harmonic.oddHarmonic (m + 1) 2)) =
      Real.pi ^ 4 / 4 :=
  hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo_real.tsum_eq

/-- **Remark 6 (`\label{bowen}`, line 328 of `arXiv:2411.11849v1`, real form)**:
the Borwein–Borwein weight-4 quadratic Euler sum
$$\sum_{n=1}^\infty \frac{H_n^2}{n^2} = \frac{17}{4} \zeta(4),$$
obtained by subtracting $\sum_{n=1}^\infty H_n^{(2)} / n^2 = \frac{7}{4} \zeta(4)$ from
Theorem 5 at $z = 0$. -/
theorem hasSum_harmonic_sq_div_sq_real :
    HasSum
      (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2))
      ((17 / 4) * (riemannZeta 4).re) := by
  have h1 := hasSum_harmonic_sq_add_harmonicTwo_div_sq_real
  have h2 :
      HasSum (fun m : ℕ ↦ Harmonic.genHarmonic (m + 1) 2 / (((m + 1 : ℕ) : ℝ) ^ 2))
        (7 / 4 * (riemannZeta 4).re) := by
    simpa [Nat.cast_add, Nat.cast_one] using hasSum_genHarmonic_two_div_sq
  have hrhs : 6 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 4).re =
      (17 / 4) * (riemannZeta 4).re := by
    ring
  exact hasSum_congr_eq (h1.sub h2) (fun m ↦ by ring) hrhs

/-- `tsum` form of `hasSum_harmonic_sq_div_sq_real`. -/
theorem tsum_harmonic_sq_div_sq_real :
    (∑' m : ℕ, (harmonic (m + 1) : ℝ) ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2)) =
      (17 / 4) * (riemannZeta 4).re :=
  hasSum_harmonic_sq_div_sq_real.tsum_eq

/-- Complex form of Remark 6 (`\label{bowen}`, line 328 of `arXiv:2411.11849v1`):
$\sum_{n=1}^\infty \frac{H_n^2}{n^2} = \frac{17}{4} \zeta(4)$. -/
theorem hasSum_harmonic_sq_div_sq :
    HasSum
      (fun m : ℕ ↦ (harmonic (m + 1) : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) ^ 2))
      ((17 / 4) * riemannZeta 4) := by
  have h := Complex.ofRealCLM.hasSum hasSum_harmonic_sq_div_sq_real
  refine hasSum_congr_eq h (fun m ↦ ?_) ?_
  · rw [Complex.ofRealCLM_apply]
    push_cast
    rfl
  · rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, coe_re_riemannZeta_four]
    push_cast
    rfl

/-- `tsum` form of `hasSum_harmonic_sq_div_sq`. -/
theorem tsum_harmonic_sq_div_sq :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) ^ 2)) =
      (17 / 4) * riemannZeta 4 :=
  hasSum_harmonic_sq_div_sq.tsum_eq

end Papers.arxiv_2411_11849
