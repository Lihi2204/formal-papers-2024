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
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Analytic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Papers.arxiv_2410_22343.BinomialOddHarmonicSeries
import Papers.arxiv_2410_22343.CatalanSeries
import Papers.arxiv_2410_22343.Defs
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Combinatorics.Enumerative.Catalan
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Domain Counterexamples and Repaired-Domain Non-Vacuity for `arXiv:2410.22343v1`

Standard-Lean-axioms counterexamples showing why the domain repairs in `Defs.lean`,
`CatalanSeries.lean`, `CatalanHarmonicSeries.lean`, and `BinomialOddHarmonicSeries.lean` are
necessary for Kunle Adegoke and Robert Frontczak, *Series associated with a forgotten identity of
Nörlund* (`arXiv:2410.22343v1`), with joint non-vacuity witnesses on `z = 3 / 2`, `h = 1 / 3`,
`r = 1 / 3`.

## Main declarations

* `Papers.arxiv_2410_22343.erratum_lem_iyajmzy_pole`, `erratum_cat_series1_diverges`,
  `erratum_cat_series2_diverges`, `erratum_cat_series3_diverges_zero`,
  `erratum_cat_series3_diverges`, `erratum_cat_series4_diverges`, `erratum_cat_series5_diverges`,
  `erratum_cat_series6_diverges`, `erratum_giggzhv_diverges`, `erratum_z7cdm1p_diverges`,
  `erratum_pp9z2ev_diverges`: literal pole and divergence counterexamples.
* `Papers.arxiv_2410_22343.nonvacuity_repaired_domains`, `nonvacuity_repaired_series_converge`:
  joint satisfiability and convergence witnesses for the repaired domains.

## Source correspondence

* `main.tex`: `\label{lem.iyajmzy}` (L266), `\eqref{eq.n0r1wj4}`
  (L279–282), `\eqref{eq.ue5hg8p}` (L310–314), `\eqref{eq.cat_series3}` (L334–337),
  `\eqref{eq.cat_series4}` (L344–347), `\eqref{eq.cat_series5}` (L361–365),
  `\eqref{eq.cat_series6}` (L384–389), `\eqref{eq.giggzhv}` (L418–422, L176–177),
  `\eqref{eq.z7cdm1p}` (L532–535), and `\eqref{eq.pp9z2ev}` (L575–578).

## Formalization Notes

* Every counterexample verifies all literal hypotheses of `arXiv:2410.22343v1` while refuting
  differentiability or convergence (`¬ Summable` and `¬ HasSum`).
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped Nat Real Topology

namespace Papers.arxiv_2410_22343

/-! ### Private Domain, Divergence, and Ratio Helpers -/

private lemma ne_int_of_mul_eq (x : ℂ) (a : ℤ) (b : ℕ) (hnd : ¬ (b : ℤ) ∣ a)
    (hx : (b : ℂ) * x = (a : ℂ)) (k : ℤ) : x ≠ (k : ℂ) := fun h ↦
  hnd ⟨k, by exact_mod_cast (by push_cast; rw [← hx, h] : ((a : ℤ) : ℂ) = (((b : ℤ) * k : ℤ) : ℂ))⟩

private lemma add_nat_ne_zero_of_mul (x : ℂ) (a : ℤ) (b : ℕ) (hnd : ¬ (b : ℤ) ∣ a)
    (hx : (b : ℂ) * x = (a : ℂ)) (n : ℕ) : x + (n : ℂ) ≠ 0 := fun hn ↦
  ne_int_of_mul_eq x a b hnd hx (-(n : ℤ)) (by push_cast; linear_combination hn)

private lemma gamma_nat_add_ne_zero_of_mul (x : ℂ) (a : ℤ) (b : ℕ) (hnd : ¬ (b : ℤ) ∣ a)
    (hx : (b : ℂ) * x = (a : ℂ)) (n : ℕ) : Complex.Gamma ((n : ℂ) + x) ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦
    ne_int_of_mul_eq x a b hnd hx (-((n + k : ℕ) : ℤ)) (by push_cast; linear_combination hk)

private lemma gamma_half_ne_zero : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma succ_mul_choose_two_mul_succ_K {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((n : K) + 1) * ((2 * (n + 1)).choose (n + 1) : K) =
      2 * (2 * (n : K) + 1) * ((2 * n).choose n : K) := by
  have h1 := Nat.add_two_mul_catalan_succ n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2 h3
  exact_mod_cast show (n + 1) * (2 * (n + 1)).choose (n + 1) =
    2 * (2 * n + 1) * (2 * n).choose n by rw [← h2, h1]; linear_combination 2 * (2 * n + 1) * h3

private lemma choose_two_mul_succ_div_pow {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * (n + 1)).choose (n + 1) : K) / (2 : K) ^ (2 * (n + 1)) =
      (2 * (n : K) + 1) / (2 * ((n : K) + 1)) * (((2 * n).choose n : K) / (2 : K) ^ (2 * n)) := by
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow : (2 : K) ^ (2 * (n + 1)) = 2 * 2 * (2 : K) ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring
  rw [hpow, show ((2 * (n + 1)).choose (n + 1) : K) =
      2 * (2 * (n : K) + 1) * ((2 * n).choose n : K) / ((n : K) + 1) by
    rw [eq_div_iff hn1, mul_comm]; exact succ_mul_choose_two_mul_succ_K n]
  field_simp [hn1, pow_ne_zero (2 * n) (two_ne_zero (α := K)), two_ne_zero (α := K)]

private lemma choose_two_mul_ne_zero_c (n : ℕ) : ((2 * n).choose n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n).ne'

private lemma not_summable_and_not_hasSum {f : ℕ → ℂ} {s : ℂ} (hns : ¬ Summable f) :
    ¬ Summable f ∧ ¬ HasSum f s := ⟨hns, fun hs ↦ hns hs.summable⟩

private lemma not_summable_of_norm_eventually_ge {f : ℕ → ℂ} {c : ℝ} {N : ℕ}
    (hc : 0 < c) (hge : ∀ n : ℕ, N ≤ n → c ≤ ‖f n‖) : ¬ Summable f := fun hs ↦ by
  have h0 := ge_of_tendsto hs.tendsto_atTop_zero.norm (eventually_atTop.mpr ⟨N, hge⟩)
  rw [norm_zero] at h0; linarith

private lemma norm_ge_of_step_ratio {f : ℕ → ℂ} {r : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ n : ℕ, N ≤ n → f (n + 1) = f n * (r n : ℂ))
    (hr : ∀ n : ℕ, N ≤ n → 1 ≤ r n) {n : ℕ} (hn : N ≤ n) : ‖f N‖ ≤ ‖f n‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hNm : N ≤ N + m := Nat.le_add_right N m
    rw [← add_assoc, hstep (N + m) hNm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr (N + m) hNm])]
    exact (ih hNm).trans (le_mul_of_one_le_right (norm_nonneg _) (hr (N + m) hNm))

private lemma not_summable_mul_harmonic_shift {g : ℕ → ℂ} {z : ℂ} {c : ℝ} {N : ℕ}
    (hc : 0 < c) (hg : ∀ n : ℕ, N ≤ n → c ≤ ‖g n‖) (hshift : (N : ℂ) + z = 1 / 4) :
    ¬ Summable (fun n : ℕ ↦ g n * Complex.analyticHarmonic ((n : ℂ) + z)) := by
  let c₀ : ℝ := Real.digamma (5 / 4 : ℝ) + Real.eulerMascheroniConstant
  have hc₀ : 0 < c₀ := by
    have hmono := Real.strictMonoOn_digamma_Ioi
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (5 / 4 : ℝ) ∈ Set.Ioi 0) (by norm_num)
    rw [Real.digamma_one] at hmono; dsimp [c₀]; linarith
  refine not_summable_of_norm_eventually_ge (mul_pos hc hc₀) (N := N) fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hreg : ∀ k : ℕ, (1 / 4 : ℂ) + 1 ≠ -(k : ℂ) := fun k hk ↦
    add_nat_ne_zero_of_mul ((1 / 4 : ℂ) + 1) 5 4 (by decide) (by norm_num) k
      (by linear_combination hk)
  let x : ℝ := c₀ + ∑ k ∈ Finset.range m, ((1 / 4 : ℝ) + 1 + (k : ℝ))⁻¹
  have hx_ge : c₀ ≤ x := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ by positivity)
  have h0 : Complex.analyticHarmonic (1 / 4 : ℂ) = (c₀ : ℂ) := by
    rw [Complex.analyticHarmonic_def, show (1 / 4 : ℂ) + 1 = ((5 / 4 : ℝ) : ℂ) by norm_num,
      Complex.digamma_ofReal]; dsimp [c₀]; push_cast; rfl
  have hval : Complex.analyticHarmonic (((N + m : ℕ) : ℂ) + z) = (x : ℂ) := by
    rw [show ((N + m : ℕ) : ℂ) + z = ((N : ℂ) + z) + m by push_cast; ring, hshift,
      Complex.analyticHarmonic_add_nat hreg m, h0]; dsimp [x]; push_cast; rfl
  rw [norm_mul, hval, Complex.norm_real, Real.norm_of_nonneg (hc₀.le.trans hx_ge)]
  exact mul_le_mul (hg (N + m) hn) hx_ge hc₀.le (norm_nonneg _)

private lemma cat_series1_term_succ {z : ℂ} (hz1 : ∀ k : ℕ, z + 1 + k ≠ 0) (n : ℕ) :
    ((catalan (n + 1) : ℂ) /
        ((2 : ℂ) ^ (2 * (n + 1)) *
          Complex.gammaChoose (((n + 1 : ℕ) : ℂ) + z) ((n + 1 : ℕ) : ℂ))) =
      ((catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose ((n : ℂ) + z) n)) *
        ((2 * (n : ℂ) + 1) * ((n : ℂ) + 1) / ((2 * (n : ℂ) + 4) * (z + (n : ℂ) + 1))) := by
  have hprod_ne : ∏ j ∈ Finset.range n, (z + j + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by rw [add_right_comm]; exact hz1 j
  have hzn_ne : z + (n : ℂ) + 1 ≠ 0 := by rw [add_right_comm]; exact hz1 n
  have hn2_ne : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [add_comm ((n + 1 : ℕ) : ℂ) z, add_comm (n : ℂ) z,
    div_eq_mul_inv (catalan (n + 1) : ℂ), div_eq_mul_inv (catalan n : ℂ),
    mul_inv, mul_inv, Complex.inv_gammaChoose_add_nat_right hz1 (n + 1),
    Complex.inv_gammaChoose_add_nat_right hz1 n, Nat.catalan_succ_cast_eq (K := ℂ) n,
    show (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring,
    show (((n + 1)! : ℕ) : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) by
      rw [Nat.factorial_succ]; push_cast; ring,
    Finset.prod_range_succ, show 2 * (n : ℂ) + 4 = 2 * ((n : ℂ) + 2) by ring]
  field_simp [hprod_ne, hzn_ne, hn2_ne, pow_ne_zero (2 * n) (two_ne_zero (α := ℂ))]; ring

private lemma cat_series_weighted_norm_ge {z : ℂ} {u : ℕ → ℂ} {r : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (hz1 : ∀ k : ℕ, z + 1 + k ≠ 0)
    (hN : c ≤ ‖u N * ((catalan N : ℂ) /
      ((2 : ℂ) ^ (2 * N) * Complex.gammaChoose (N + z) N))‖)
    (hu : ∀ m : ℕ, N ≤ m →
      u (m + 1) * ((2 * (m : ℂ) + 1) * ((m : ℂ) + 1) /
        ((2 * (m : ℂ) + 4) * (z + (m : ℂ) + 1))) = u m * (r m : ℂ))
    (hr : ∀ m : ℕ, N ≤ m → 1 ≤ r m) {n : ℕ} (hn : N ≤ n) :
    c ≤ ‖u n * ((catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + z) n))‖ := by
  let f : ℕ → ℂ := fun m ↦
    u m * ((catalan m : ℂ) / ((2 : ℂ) ^ (2 * m) * Complex.gammaChoose (m + z) m))
  have hstep : ∀ m : ℕ, N ≤ m → f (m + 1) = f m * (r m : ℂ) := fun m hm ↦ by
    dsimp [f]; rw [cat_series1_term_succ hz1 m, ← mul_assoc, mul_right_comm (u (m + 1)), hu m hm]
    ring
  exact hN.trans (norm_ge_of_step_ratio hstep hr hn)

private lemma neg_seven_fourths_add_one_ne_zero : ∀ k : ℕ, (-7 / 4 : ℂ) + 1 + k ≠ 0 := by
  simpa [add_assoc] using add_nat_ne_zero_of_mul ((-7 / 4 : ℂ) + 1) (-3) 4 (by decide) (by norm_num)

private lemma cat_series1_neg_seven_fourths_ge {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : c ≤ ‖(catalan N : ℂ) /
        ((2 : ℂ) ^ (2 * N) * Complex.gammaChoose (N + (-7 / 4 : ℂ)) N)‖)
    {n : ℕ} (hn : N ≤ n) :
    c ≤ ‖(catalan n : ℂ) /
        ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (-7 / 4 : ℂ)) n)‖ := by
  simpa using cat_series_weighted_norm_ge (u := fun _ ↦ (1 : ℂ))
    (r := fun m ↦ (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) / ((2 * (m : ℝ) + 4) * ((m : ℝ) - 3 / 4)))
    neg_seven_fourths_add_one_ne_zero (by simpa using hc) (fun m _ ↦ by push_cast; ring)
    (fun m hm ↦ by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hN.trans hm
      rw [one_le_div (by nlinarith)]; nlinarith) hn

private lemma cat_series1_neg_seven_fourths_val12 :
    ‖(catalan 1 : ℂ) /
        ((2 : ℂ) ^ (2 * 1) * Complex.gammaChoose ((1 : ℕ) + (-7 / 4 : ℂ)) (1 : ℕ))‖ = 1 / 3 ∧
      ‖(catalan 2 : ℂ) /
        ((2 : ℂ) ^ (2 * 2) * Complex.gammaChoose ((2 : ℕ) + (-7 / 4 : ℂ)) (2 : ℕ))‖ = 4 / 3 := by
  have hΓ : Complex.Gamma ((-7 / 4 : ℂ) + 1) ≠ 0 := by
    simpa using gamma_nat_add_ne_zero_of_mul ((-7 / 4 : ℂ) + 1) (-3) 4 (by decide) (by norm_num) 0
  have hf0 : (catalan 0 : ℂ) /
      ((2 : ℂ) ^ (2 * 0) * Complex.gammaChoose ((0 : ℕ) + (-7 / 4 : ℂ)) (0 : ℕ)) = 1 := by
    simp [Complex.gammaChoose_zero_right hΓ]
  have hf1 : (catalan 1 : ℂ) /
      ((2 : ℂ) ^ (2 * 1) * Complex.gammaChoose ((1 : ℕ) + (-7 / 4 : ℂ)) (1 : ℕ)) = -1 / 3 := by
    have hs := cat_series1_term_succ neg_seven_fourths_add_one_ne_zero 0
    rw [zero_add] at hs; rw [hs, hf0]; norm_num
  have hf2 : (catalan 2 : ℂ) /
      ((2 : ℂ) ^ (2 * 2) * Complex.gammaChoose ((2 : ℕ) + (-7 / 4 : ℂ)) (2 : ℕ)) = -4 / 3 := by
    have hs := cat_series1_term_succ neg_seven_fourths_add_one_ne_zero 1
    rw [show (1 + 1 : ℕ) = 2 from rfl] at hs; rw [hs, hf1]; norm_num
  rw [hf1, hf2, show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by norm_num,
    show (-4 / 3 : ℂ) = ((-4 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real]
  norm_num

private lemma neg_three_fourths_add_one_ne_zero : ∀ k : ℕ, (-3 / 4 : ℂ) + 1 + k ≠ 0 := by
  simpa [add_assoc] using add_nat_ne_zero_of_mul ((-3 / 4 : ℂ) + 1) 1 4 (by decide) (by norm_num)

private lemma gamma_neg_three_fourths_add_one_ne_zero : Complex.Gamma ((-3 / 4 : ℂ) + 1) ≠ 0 := by
  simpa using gamma_nat_add_ne_zero_of_mul ((-3 / 4 : ℂ) + 1) 1 4 (by decide) (by norm_num) 0

private lemma cat_series3_neg_three_fourths_ge (n : ℕ) :
    1 ≤ ‖(2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
        ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)‖ := by
  have h0 : 1 ≤ ‖(2 * ((0 : ℕ) : ℂ) + 1) * ((catalan 0 : ℂ) /
      ((2 : ℂ) ^ (2 * 0) * Complex.gammaChoose ((0 : ℕ) + (-3 / 4 : ℂ)) (0 : ℕ)))‖ := by
    simp [Complex.gammaChoose_zero_right gamma_neg_three_fourths_add_one_ne_zero]
  simpa only [show (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
      ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n) =
    (2 * (n : ℂ) + 1) * ((catalan n : ℂ) /
      ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) by ring] using
    cat_series_weighted_norm_ge (u := fun m ↦ 2 * (m : ℂ) + 1)
      (r := fun m ↦ (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) / ((2 * (m : ℝ) + 4) * ((m : ℝ) + 1 / 4)))
      neg_three_fourths_add_one_ne_zero h0 (fun m _ ↦ by push_cast; ring) (fun m _ ↦ by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; rw [one_le_div (by nlinarith)]; nlinarith)
      (Nat.zero_le n)

private lemma cat_series4_neg_three_fourths_ge (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ‖(n : ℂ) / (2 : ℂ) ^ (2 * n) *
        ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)‖ := by
  have h1 : 1 ≤ ‖((1 : ℕ) : ℂ) * ((catalan 1 : ℂ) /
      ((2 : ℂ) ^ (2 * 1) * Complex.gammaChoose ((1 : ℕ) + (-3 / 4 : ℂ)) (1 : ℕ)))‖ := by
    rw [Nat.cast_one, show (1 : ℂ) + (-3 / 4 : ℂ) = (-3 / 4 : ℂ) + 1 by ring,
      Complex.gammaChoose_one_right gamma_neg_three_fourths_add_one_ne_zero]; norm_num [catalan_one]
  simpa only [show (n : ℂ) / (2 : ℂ) ^ (2 * n) *
      ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n) =
    (n : ℂ) * ((catalan n : ℂ) /
      ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) by ring] using
    cat_series_weighted_norm_ge (u := fun m ↦ (m : ℂ))
      (r := fun m ↦ (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 /
        ((m : ℝ) * (2 * (m : ℝ) + 4) * ((m : ℝ) + 1 / 4)))
      neg_three_fourths_add_one_ne_zero h1
      (fun m hm ↦ by have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                     push_cast; field_simp [this]; ring)
      (fun m hm ↦ by have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
                     rw [one_le_div (by positivity)]; nlinarith) hn

private lemma inv_succ_gammaChoose_pair {z : ℂ} (hGz1 : Complex.Gamma (z + 1) ≠ 0)
    (hGnz1 : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + (z + 1)) ≠ 0)
    (hGnz12 : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + z + 1 / 2) ≠ 0) (n : ℕ) :
    1 / (((n : ℂ) + 1) * Complex.gammaChoose ((n : ℂ) + z) z *
        Complex.gammaChoose ((n : ℂ) + z - 1 / 2) ((n : ℂ) + z)) =
      Complex.Gamma (z + 1) * Complex.Gamma (1 / 2 : ℂ) *
        ((n ! : ℂ) / (((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + z + 1 / 2))) := by
  rw [Complex.gammaChoose_def, Complex.gammaChoose_def,
    show (n : ℂ) + z - z + 1 = (n : ℂ) + 1 by ring,
    show (n : ℂ) + z - 1 / 2 + 1 = (n : ℂ) + z + 1 / 2 by ring,
    show (n : ℂ) + z - 1 / 2 - ((n : ℂ) + z) + 1 = 1 / 2 by ring,
    add_assoc (n : ℂ) z 1, Complex.Gamma_nat_eq_factorial]
  set Gp := Complex.Gamma ((n : ℂ) + (z + 1)); set Gm := Complex.Gamma ((n : ℂ) + z + 1 / 2)
  have hGp : Gp ≠ 0 := hGnz1 n; have hGm : Gm ≠ 0 := hGnz12 n
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac, hGz1, gamma_half_ne_zero, hGp, hGm]

private lemma not_summable_gamma_inv_mul {f g : ℕ → ℂ} {c w : ℂ} {r : ℕ → ℝ}
    (hc : c ≠ 0) (hg1 : g 1 ≠ 0) (hw : ∀ n : ℕ, (n : ℂ) + w ≠ 0)
    (hG : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + w) ≠ 0)
    (hfeq : ∀ n : ℕ, f n = g n * (c *
      ((n ! : ℂ) / (((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + w)))))
    (hgstep : ∀ n : ℕ, 1 ≤ n →
      g (n + 1) * (((n : ℂ) + 1) ^ 2 / (((n : ℂ) + 2) * ((n : ℂ) + w))) = g n * (r n : ℂ))
    (hr : ∀ n : ℕ, 1 ≤ n → 1 ≤ r n) : ¬ Summable f := by
  have hf1_ne : f 1 ≠ 0 := by
    rw [hfeq 1]
    exact mul_ne_zero hg1 (mul_ne_zero hc (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (hG 1))))
  have hstep : ∀ n : ℕ, 1 ≤ n → f (n + 1) = f n * (r n : ℂ) := fun n hn ↦ by
    have hgr : ((n + 1)! : ℂ) / (((n : ℂ) + 2) * Complex.Gamma (((n + 1 : ℕ) : ℂ) + w)) =
        ((n ! : ℂ) / (((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + w))) *
          (((n : ℂ) + 1) ^ 2 / (((n : ℂ) + 2) * ((n : ℂ) + w))) := by
      have hGstep : Complex.Gamma (((n + 1 : ℕ) : ℂ) + w) =
          ((n : ℂ) + w) * Complex.Gamma ((n : ℂ) + w) := by
        rw [show ((n + 1 : ℕ) : ℂ) + w = ((n : ℂ) + w) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ (hw n)]
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      set G := Complex.Gamma ((n : ℂ) + w); have hGne : G ≠ 0 := hG n
      rw [hGstep, Nat.factorial_succ]; push_cast; field_simp [hn1, hn2, hw n, hGne]
    rw [hfeq (n + 1), hfeq n, show ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 by push_cast; ring, hgr]
    linear_combination (c * ((n ! : ℂ) / (((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) + w)))) *
      hgstep n hn
  exact not_summable_of_norm_eventually_ge (norm_pos_iff.mpr hf1_ne)
    fun _ hn ↦ norm_ge_of_step_ratio hstep hr hn

/-! ### Source Counterexamples (`arXiv:2410.22343v1`) -/

/-- Counterexample to Lemma `lem.iyajmzy` (`main.tex:266`) at `r = -1 / 2`. -/
theorem erratum_lem_iyajmzy_pole :
    (∀ k : ℤ, k < 0 → (-1 / 2 : ℂ) ≠ (k : ℂ)) ∧
      ¬ DifferentiableAt ℂ Complex.Gamma ((-1 / 2 : ℂ) + 1 / 2) ∧
      ¬ DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (2 * w + 1)) (-1 / 2 : ℂ) := by
  refine ⟨fun k _ ↦ ne_int_of_mul_eq (-1 / 2 : ℂ) (-1) 2 (by decide) (by norm_num) k, ?_, ?_⟩
  · rw [show (-1 / 2 : ℂ) + 1 / 2 = 0 by norm_num]; exact Complex.not_differentiableAt_Gamma_zero
  · intro hdiff
    have hdiff' : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (2 * w + 1)) (((0 : ℂ) - 1) / 2) :=
      by rwa [show ((0 : ℂ) - 1) / 2 = (-1 / 2 : ℂ) by norm_num]
    have hcomp := hdiff'.comp (0 : ℂ) (by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ (u - 1) / 2) 0)
    rw [show ((fun w : ℂ ↦ Complex.Gamma (2 * w + 1)) ∘ fun u : ℂ ↦ (u - 1) / 2) = Complex.Gamma
      by ext u; dsimp; congr 1; ring] at hcomp
    exact Complex.not_differentiableAt_Gamma_zero hcomp

/-- Counterexample to `\eqref{eq.n0r1wj4}` (`main.tex:279–282`) at `z = -7 / 4`. -/
theorem erratum_cat_series1_diverges :
    (-7 / 4 : ℂ) ≠ 0 ∧
      (∀ k : ℤ, k < 0 → (-7 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (-7 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (-7 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (-7 / 4 : ℂ)) n))
        (-2 * (-7 / 4 : ℂ) *
          (Complex.analyticHarmonic ((-7 / 4 : ℂ) - 1) -
            Complex.analyticHarmonic ((-7 / 4 : ℂ) - 1 / 2))) :=
  ⟨by norm_num, fun k _ ↦ ne_int_of_mul_eq (-7 / 4 : ℂ) (-7) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (2 * (-7 / 4 : ℂ)) (-7) 2 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum
      (not_summable_of_norm_eventually_ge (c := (1 / 3 : ℝ)) (N := 1) (by norm_num) fun _ hn ↦
        cat_series1_neg_seven_fourths_ge (by decide) cat_series1_neg_seven_fourths_val12.1.ge hn)⟩

/-- Counterexample to `\eqref{eq.ue5hg8p}` (`main.tex:310–314`) at `z = -7 / 4`. -/
theorem erratum_cat_series2_diverges :
    (-7 / 4 : ℂ) ≠ 0 ∧
      (∀ k : ℤ, k < 0 → (-7 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (-7 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          (Complex.analyticHarmonic (n + (-7 / 4 : ℂ)) /
            Complex.gammaChoose (n + (-7 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
            (Complex.analyticHarmonic (n + (-7 / 4 : ℂ)) /
              Complex.gammaChoose (n + (-7 / 4 : ℂ)) n))
        (2 *
            (Complex.analyticHarmonic ((-7 / 4 : ℂ) - 1) -
              Complex.analyticHarmonic ((-7 / 4 : ℂ) - 1 / 2)) *
            (1 - (-7 / 4 : ℂ) * Complex.analyticHarmonic (-7 / 4 : ℂ)) +
          2 * (-7 / 4 : ℂ) *
            (-Complex.genHarmonic 2 ((-7 / 4 : ℂ) - 1) +
              Complex.genHarmonic 2 ((-7 / 4 : ℂ) - 1 / 2))) :=
  ⟨by norm_num, fun k _ ↦ ne_int_of_mul_eq (-7 / 4 : ℂ) (-7) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (2 * (-7 / 4 : ℂ)) (-7) 2 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum fun hs ↦
      not_summable_mul_harmonic_shift (c := (4 / 3 : ℝ)) (N := 2) (z := (-7 / 4 : ℂ))
        (by norm_num) (fun _ hn ↦ cat_series1_neg_seven_fourths_ge (by decide)
          cat_series1_neg_seven_fourths_val12.2.ge hn)
        (by norm_num) (hs.congr fun n ↦ by ring)⟩

/-- Counterexample to `\eqref{eq.cat_series3}` (`main.tex:334–337`) at `z = 0`. -/
theorem erratum_cat_series3_diverges_zero :
    (∀ k : ℤ, k < 0 → (0 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + (0 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) / Complex.gammaChoose (n + (0 : ℂ)) n))
        (2 * (0 : ℂ) *
          (Complex.analyticHarmonic ((0 : ℂ) - 1) -
            Complex.analyticHarmonic ((0 : ℂ) - 3 / 2))) := by
  have hge_one : ∀ n : ℕ, 1 ≤ (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) / (2 : ℝ) ^ (2 * n) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      have heq : (2 * ((n + 1 : ℕ) : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) /
            (2 : ℝ) ^ (2 * (n + 1)) = (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) *
            ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) / (2 : ℝ) ^ (2 * n)) := by
        rw [mul_div_assoc, choose_two_mul_succ_div_pow (K := ℝ) n]; push_cast; ring
      have hr : 1 ≤ (2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2) := by
        rw [one_le_div (by positivity)]; linarith
      rw [heq]; nlinarith
  refine ⟨fun k _ ↦ ne_int_of_mul_eq ((0 : ℂ) - 3 / 2) (-3) 2 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum fun hs ↦ ?_⟩
  have hharm : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
    (Complex.hasSum_re hs.hasSum).summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      have hcast :
          (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
              ((catalan n : ℂ) / Complex.gammaChoose ((n : ℂ) + (0 : ℂ)) n) =
            (((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) / (2 : ℝ) ^ (2 * n) /
                ((n : ℝ) + 1) : ℝ) : ℂ) := by
        rw [add_zero, Complex.gammaChoose_natCast, Nat.choose_self, Nat.cast_one, div_one,
          catalan_cast_eq]; push_cast; ring
      rw [hcast, Complex.ofReal_re]; exact div_le_div_of_nonneg_right (hge_one n) (by positivity)
  exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 1).mp
    (hharm.congr fun n ↦ by push_cast; rfl))

/-- Counterexample to `\eqref{eq.cat_series3}` (`main.tex:334–337`) at `z = -3 / 4`. -/
theorem erratum_cat_series3_diverges :
    (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n))
        (2 * (-3 / 4 : ℂ) *
          (Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1) -
            Complex.analyticHarmonic ((-3 / 4 : ℂ) - 3 / 2))) :=
  ⟨fun k _ ↦ ne_int_of_mul_eq ((-3 / 4 : ℂ) - 3 / 2) (-9) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum
      (not_summable_of_norm_eventually_ge (N := 0) (by norm_num) fun n _ ↦
        cat_series3_neg_three_fourths_ge n)⟩

/-- Counterexample to `\eqref{eq.cat_series4}` (`main.tex:344–347`) at `z = -3 / 4`. -/
theorem erratum_cat_series4_diverges :
    (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (n : ℂ) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) / Complex.gammaChoose (n + (-3 / 4 : ℂ)) n))
        (2 * (-3 / 4 : ℂ) * Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1) - (-3 / 4 : ℂ) *
          (Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1 / 2) +
            Complex.analyticHarmonic ((-3 / 4 : ℂ) - 3 / 2))) :=
  ⟨fun k _ ↦ ne_int_of_mul_eq ((-3 / 4 : ℂ) - 3 / 2) (-9) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum
      (not_summable_of_norm_eventually_ge (by norm_num) cat_series4_neg_three_fourths_ge)⟩

/-- Counterexample to `\eqref{eq.cat_series5}` (`main.tex:361–365`) at `z = -3 / 4`. -/
theorem erratum_cat_series5_diverges :
    (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + (-3 / 4 : ℂ)) /
            Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) * Complex.analyticHarmonic (n + (-3 / 4 : ℂ)) /
              Complex.gammaChoose (n + (-3 / 4 : ℂ)) n))
        (2 * ((-3 / 4 : ℂ) * Complex.analyticHarmonic (-3 / 4 : ℂ) - 1) *
            (Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1) -
              Complex.analyticHarmonic ((-3 / 4 : ℂ) - 3 / 2)) +
          2 * (-3 / 4 : ℂ) *
            (Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 1) -
              Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 3 / 2))) :=
  ⟨fun k _ ↦ ne_int_of_mul_eq ((-3 / 4 : ℂ) - 3 / 2) (-9) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum fun hs ↦
      not_summable_mul_harmonic_shift (c := (1 : ℝ)) (N := 1) (z := (-3 / 4 : ℂ))
        (by norm_num) (fun n _ ↦ cat_series3_neg_three_fourths_ge n) (by norm_num)
        (hs.congr fun n ↦ by ring)⟩

/-- Counterexample to `\eqref{eq.cat_series6}` (`main.tex:384–389`) at `z = -3 / 4`. -/
theorem erratum_cat_series6_diverges :
    (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) * Complex.analyticHarmonic (n + (-3 / 4 : ℂ)) /
            Complex.gammaChoose (n + (-3 / 4 : ℂ)) n)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (n : ℂ) / (2 : ℂ) ^ (2 * n) *
            ((catalan n : ℂ) * Complex.analyticHarmonic (n + (-3 / 4 : ℂ)) /
              Complex.gammaChoose (n + (-3 / 4 : ℂ)) n))
        (((-3 / 4 : ℂ) * Complex.analyticHarmonic (-3 / 4 : ℂ) - 1) *
            (2 * Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1) -
              Complex.analyticHarmonic ((-3 / 4 : ℂ) - 1 / 2) -
              Complex.analyticHarmonic ((-3 / 4 : ℂ) - 3 / 2)) +
          (-3 / 4 : ℂ) *
            (2 * Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 1) -
              Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 1 / 2) -
              Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 3 / 2))) :=
  ⟨fun k _ ↦ ne_int_of_mul_eq ((-3 / 4 : ℂ) - 3 / 2) (-9) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum fun hs ↦
      not_summable_mul_harmonic_shift (c := (1 : ℝ)) (N := 1) (z := (-3 / 4 : ℂ))
        (by norm_num) cat_series4_neg_three_fourths_ge (by norm_num) (hs.congr fun n ↦ by ring)⟩

/-- Counterexample to `\eqref{eq.giggzhv}` (`main.tex:418–422` and `176–177`) at `h = -9 / 4`. -/
theorem erratum_giggzhv_diverges :
    (∀ k : ℤ, (-9 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (-9 / 4 : ℂ) ≠ (k : ℂ)) ∧
      ¬ Summable (fun n : ℕ ↦
        (2 : ℂ) ^ (2 * n) /
          (Complex.gammaChoose n (-9 / 4 : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
            ((n : ℂ) + 1) ^ 2)) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          (2 : ℂ) ^ (2 * n) /
            (Complex.gammaChoose n (-9 / 4 : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
              ((n : ℂ) + 1) ^ 2))
        ((Real.pi : ℂ) / 4 *
          ((Complex.analyticHarmonic ((-9 / 4 : ℂ) - 1 / 2) - Complex.analyticHarmonic (-1 / 2)) /
            Complex.sin (Real.pi * (-9 / 4 : ℂ)))) := by
  let f : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ (2 * n) /
    (Complex.gammaChoose n (-9 / 4 : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) * ((n : ℂ) + 1) ^ 2)
  let r : ℕ → ℝ := fun n ↦
    2 * ((n : ℝ) + 13 / 4) * ((n : ℝ) + 1) / ((2 * (n : ℝ) + 3) * ((n : ℝ) + 2))
  have hG5 : Complex.Gamma ((-9 / 4 : ℂ) + 1) ≠ 0 := by
    simpa using gamma_nat_add_ne_zero_of_mul ((-9 / 4 : ℂ) + 1) (-5) 4 (by decide) (by norm_num) 0
  have hG13 : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + 13 / 4) ≠ 0 := fun n ↦
    gamma_nat_add_ne_zero_of_mul (13 / 4 : ℂ) 13 4 (by decide) (by norm_num) n
  have hgc_ne : ∀ n : ℕ, Complex.gammaChoose (n : ℂ) (-9 / 4 : ℂ) ≠ 0 := fun n ↦ by
    rw [Complex.gammaChoose_ne_zero_iff, Complex.Gamma_nat_eq_factorial]
    exact ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hG5,
      by rw [show (n : ℂ) - (-9 / 4 : ℂ) + 1 = (n : ℂ) + 13 / 4 by ring]; exact hG13 n⟩
  have hf0_ne : f 0 ≠ 0 := div_ne_zero (pow_ne_zero _ two_ne_zero)
    (mul_ne_zero (mul_ne_zero (hgc_ne 0) (choose_two_mul_ne_zero_c 1)) (by norm_num))
  have hstep : ∀ n : ℕ, 0 ≤ n → f (n + 1) = f n * (r n : ℂ) := fun n _ ↦ by
    have hnh_ne : (n : ℂ) + 13 / 4 ≠ 0 := by
      rw [add_comm]; exact add_nat_ne_zero_of_mul (13 / 4 : ℂ) 13 4 (by decide) (by norm_num) n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have h2n3 : 2 * (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (Nat.succ_pos (2 * n + 2)).ne'
    have hgc_rec : Complex.gammaChoose ((n + 1 : ℕ) : ℂ) (-9 / 4 : ℂ) =
        Complex.gammaChoose (n : ℂ) (-9 / 4 : ℂ) * (((n : ℂ) + 1) / ((n : ℂ) + 13 / 4)) := by
      rw [Complex.gammaChoose_def, Complex.gammaChoose_def, Complex.Gamma_nat_eq_factorial,
        Complex.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_succ,
        show (n : ℂ) + 1 - (-9 / 4 : ℂ) + 1 = ((n : ℂ) + 13 / 4) + 1 by ring,
        Complex.Gamma_add_one _ hnh_ne, show (n : ℂ) - (-9 / 4 : ℂ) + 1 = (n : ℂ) + 13 / 4 by ring]
      set G13 := Complex.Gamma ((n : ℂ) + 13 / 4); have hG13' : G13 ≠ 0 := hG13 n
      push_cast; field_simp [hG5, hG13', hnh_ne]
    have hcb_eq : ((2 * (n + 2)).choose (n + 2) : ℂ) =
        2 * (2 * (n : ℂ) + 3) * ((2 * (n + 1)).choose (n + 1) : ℂ) / ((n : ℂ) + 2) := by
      rw [eq_div_iff hn2, mul_comm]; exact_mod_cast succ_mul_choose_two_mul_succ_K (K := ℂ) (n + 1)
    dsimp [f, r]; rw [show n + 1 + 1 = n + 2 by omega,
      show ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 by push_cast; ring, hgc_rec, hcb_eq,
      show (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; norm_num; ring]
    push_cast; set G := Complex.gammaChoose (n : ℂ) (-9 / 4 : ℂ)
    set C1 := ((2 * (n + 1)).choose (n + 1) : ℂ)
    set P := 2 * (n : ℂ) + 3; set Q := (n : ℂ) + 2
    have hG : G ≠ 0 := hgc_ne n; have hC1 : C1 ≠ 0 := choose_two_mul_ne_zero_c (n + 1)
    field_simp [hG, hC1, hn1, hn2, h2n3, hnh_ne]; ring
  exact ⟨ne_int_of_mul_eq (-9 / 4 : ℂ) (-9) 4 (by decide) (by norm_num),
    fun k _ ↦ ne_int_of_mul_eq (2 * (-9 / 4 : ℂ)) (-9) 2 (by decide) (by norm_num) k,
    not_summable_and_not_hasSum (not_summable_of_norm_eventually_ge (norm_pos_iff.mpr hf0_ne)
      fun _ hn ↦ norm_ge_of_step_ratio hstep (fun n _ ↦ by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        dsimp [r]; rw [one_le_div (by positivity)]; nlinarith) hn)⟩

/-- Counterexample to `\eqref{eq.z7cdm1p}` (`main.tex:532–535`) at `z = -3 / 4`. -/
theorem erratum_z7cdm1p_diverges :
    (∀ k : ℤ, k < 0 → (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (-3 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (-3 / 4 : ℂ) ≠ 0 ∧ (-3 / 4 : ℂ) ≠ 1 / 2 ∧
      ¬ Summable (fun n : ℕ ↦
        1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + (-3 / 4 : ℂ)) (-3 / 4 : ℂ) *
          Complex.gammaChoose (n + (-3 / 4 : ℂ) - 1 / 2) (n + (-3 / 4 : ℂ)))) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          1 / (((n : ℂ) + 1) * Complex.gammaChoose (n + (-3 / 4 : ℂ)) (-3 / 4 : ℂ) *
            Complex.gammaChoose (n + (-3 / 4 : ℂ) - 1 / 2) (n + (-3 / 4 : ℂ))))
        ((-3 / 4 : ℂ) / Complex.gammaChoose ((-3 / 4 : ℂ) - 3 / 2) ((-3 / 4 : ℂ) - 1) *
          (riemannZeta 2 - Complex.genHarmonic 2 ((-3 / 4 : ℂ) - 3 / 2))) := by
  have hGn_neg : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + (-1 / 4 : ℂ)) ≠ 0 := fun n ↦
    gamma_nat_add_ne_zero_of_mul (-1 / 4 : ℂ) (-1) 4 (by decide) (by norm_num) n
  have hw : ∀ n : ℕ, (n : ℂ) + (-1 / 4 : ℂ) ≠ 0 := fun n ↦ by
    rw [add_comm]; exact add_nat_ne_zero_of_mul (-1 / 4 : ℂ) (-1) 4 (by decide) (by norm_num) n
  refine ⟨fun k _ ↦ ne_int_of_mul_eq (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (2 * (-3 / 4 : ℂ)) (-3) 2 (by decide) (by norm_num) k,
    by norm_num, by norm_num, not_summable_and_not_hasSum ?_⟩
  refine not_summable_gamma_inv_mul (g := fun _ ↦ (1 : ℂ))
    (c := Complex.Gamma ((-3 / 4 : ℂ) + 1) * Complex.Gamma (1 / 2 : ℂ)) (w := (-1 / 4 : ℂ))
    (r := fun n ↦ ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) - 1 / 4)))
    (mul_ne_zero gamma_neg_three_fourths_add_one_ne_zero gamma_half_ne_zero)
    one_ne_zero hw hGn_neg (fun n ↦ ?_) (fun n _ ↦ by push_cast; ring) fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [one_le_div (by nlinarith)]; nlinarith
  rw [one_mul, ← show (n : ℂ) + (-3 / 4 : ℂ) + 1 / 2 = (n : ℂ) + (-1 / 4 : ℂ) by ring]
  exact inv_succ_gammaChoose_pair gamma_neg_three_fourths_add_one_ne_zero
    (gamma_nat_add_ne_zero_of_mul ((-3 / 4 : ℂ) + 1) 1 4 (by decide) (by norm_num))
    (fun k ↦ by rw [show (k : ℂ) + (-3 / 4 : ℂ) + 1 / 2 = (k : ℂ) + (-1 / 4 : ℂ) by ring]
                exact hGn_neg k) n

/-- Counterexample to `\eqref{eq.pp9z2ev}` (`main.tex:575–578`) at `z = -5 / 4`. -/
theorem erratum_pp9z2ev_diverges :
    (∀ k : ℤ, k < 0 → (-5 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (-5 / 4 : ℂ) ≠ (k : ℂ)) ∧
      (-5 / 4 : ℂ) ≠ 0 ∧ (-5 / 4 : ℂ) ≠ 1 / 2 ∧
      ¬ Summable (fun n : ℕ ↦
        Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
          (((n : ℂ) + 1) * Complex.gammaChoose (n + (-5 / 4 : ℂ) - 1 / 2) (n + (-5 / 4 : ℂ)) *
            Complex.gammaChoose (n + (-5 / 4 : ℂ)) (-5 / 4 : ℂ))) ∧
      ¬ HasSum
        (fun n : ℕ ↦
          Complex.gammaChoose ((n : ℂ) - 1 / 2) n /
            (((n : ℂ) + 1) *
              Complex.gammaChoose (n + (-5 / 4 : ℂ) - 1 / 2) (n + (-5 / 4 : ℂ)) *
              Complex.gammaChoose (n + (-5 / 4 : ℂ)) (-5 / 4 : ℂ)))
        (2 * (-5 / 4 : ℂ) / Complex.gammaChoose ((-5 / 4 : ℂ) - 3 / 2) ((-5 / 4 : ℂ) - 1) *
          (Complex.analyticHarmonic ((-5 / 4 : ℂ) - 1) -
            Complex.analyticHarmonic ((-5 / 4 : ℂ) - 3 / 2))) := by
  have hGm14 : Complex.Gamma ((-5 / 4 : ℂ) + 1) ≠ 0 := by
    simpa using gamma_nat_add_ne_zero_of_mul ((-5 / 4 : ℂ) + 1) (-1) 4 (by decide) (by norm_num) 0
  have hGn_34 : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + (-3 / 4 : ℂ)) ≠ 0 := fun n ↦
    gamma_nat_add_ne_zero_of_mul (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) n
  have hw : ∀ n : ℕ, (n : ℂ) + (-3 / 4 : ℂ) ≠ 0 := fun n ↦ by
    rw [add_comm]; exact add_nat_ne_zero_of_mul (-3 / 4 : ℂ) (-3) 4 (by decide) (by norm_num) n
  refine ⟨fun k _ ↦ ne_int_of_mul_eq (-5 / 4 : ℂ) (-5) 4 (by decide) (by norm_num) k,
    fun k _ ↦ ne_int_of_mul_eq (2 * (-5 / 4 : ℂ)) (-5) 2 (by decide) (by norm_num) k,
    by norm_num, by norm_num, not_summable_and_not_hasSum ?_⟩
  refine not_summable_gamma_inv_mul (g := fun n ↦ ((2 * n).choose n : ℂ) / (2 : ℂ) ^ (2 * n))
    (c := Complex.Gamma ((-5 / 4 : ℂ) + 1) * Complex.Gamma (1 / 2 : ℂ)) (w := (-3 / 4 : ℂ))
    (r := fun n ↦ (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2) * ((n : ℝ) - 3 / 4)))
    (mul_ne_zero hGm14 gamma_half_ne_zero)
    (div_ne_zero (choose_two_mul_ne_zero_c 1) (by norm_num)) hw hGn_34 (fun n ↦ ?_)
    (fun n _ ↦ by
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      rw [choose_two_mul_succ_div_pow (K := ℂ) n]; push_cast
      rw [show (n : ℂ) - 3 / 4 = (n : ℂ) + (-3 / 4 : ℂ) by ring]
      field_simp [hn1, hn2, pow_ne_zero (2 * n) (two_ne_zero (α := ℂ)), hw n])
    (fun n hn ↦ by have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                   rw [one_le_div (by nlinarith)]; nlinarith)
  have hpair := inv_succ_gammaChoose_pair hGm14
    (gamma_nat_add_ne_zero_of_mul ((-5 / 4 : ℂ) + 1) (-1) 4 (by decide) (by norm_num))
    (fun k ↦ by rw [show (k : ℂ) + (-5 / 4 : ℂ) + 1 / 2 = (k : ℂ) + (-3 / 4 : ℂ) by ring]
                exact hGn_34 k) n
  rw [show (n : ℂ) + (-5 / 4 : ℂ) + 1 / 2 = (n : ℂ) + (-3 / 4 : ℂ) by ring] at hpair
  rw [div_eq_mul_inv, gammaChoose_nat_sub_half n, ← one_div,
    mul_assoc ((n : ℂ) + 1), mul_comm (Complex.gammaChoose _ _), ← mul_assoc ((n : ℂ) + 1), hpair]

/-! ### Non-Vacuity Witnesses for the Repaired Domains -/

/-- Joint non-vacuity witness for all repaired domain hypotheses on `z = 3 / 2`, `h = 1 / 3`,
`r = 1 / 3`. -/
theorem nonvacuity_repaired_domains :
    (∀ k : ℤ, (3 / 2 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (3 / 2 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → (3 / 2 : ℂ) - 3 / 2 ≠ (k : ℂ)) ∧
      (3 / 2 : ℂ) ≠ 0 ∧ (3 / 2 : ℂ) ≠ 1 / 2 ∧
      -(1 / 2 : ℝ) < (3 / 2 : ℂ).re ∧ 0 < (3 / 2 : ℂ).re ∧ (1 / 2 : ℝ) < (3 / 2 : ℂ).re ∧
      (∀ k : ℤ, (1 / 3 : ℂ) ≠ (k : ℂ)) ∧
      (∀ k : ℤ, k < 0 → 2 * (1 / 3 : ℂ) ≠ (k : ℂ)) ∧
      -(1 / 2 : ℝ) < (1 / 3 : ℂ).re ∧
      (∀ k : ℕ, (1 / 3 : ℂ) + 1 + k ≠ 0) ∧
      (∀ k : ℕ, 2 * (1 / 3 : ℂ) + 1 + k ≠ 0) := by
  refine ⟨ne_int_of_mul_eq (3 / 2 : ℂ) 3 2 (by decide) (by norm_num), fun k hk heq ↦ ?_,
    fun k hk heq ↦ ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ne_int_of_mul_eq (1 / 3 : ℂ) 1 3 (by decide) (by norm_num),
    fun k _ ↦ ne_int_of_mul_eq (2 * (1 / 3 : ℂ)) 2 3 (by decide) (by norm_num) k, by norm_num,
    fun k ↦ by simpa [add_assoc] using
      add_nat_ne_zero_of_mul ((1 / 3 : ℂ) + 1) 4 3 (by decide) (by norm_num) k,
    fun k ↦ by simpa [add_assoc] using
      add_nat_ne_zero_of_mul (2 * (1 / 3 : ℂ) + 1) 5 3 (by decide) (by norm_num) k⟩
  all_goals
    have hre := congrArg Complex.re heq; norm_num at hre
    linarith [(by exact_mod_cast hk : (k : ℝ) < 0)]

/-- Joint convergence witness for the repaired theorems on `z = 3 / 2`, `h = 1 / 3`, `r = 1 / 3`. -/
theorem nonvacuity_repaired_series_converge :
    (Complex.Gamma ((1 / 3 : ℂ) + 1 / 2) ≠ 0 ∧ Complex.Gamma (2 * (1 / 3 : ℂ) + 1) ≠ 0) ∧
      Summable (fun n : ℕ ↦
        (catalan n : ℂ) / ((2 : ℂ) ^ (2 * n) * Complex.gammaChoose (n + (3 / 2 : ℂ)) n)) ∧
      Summable (fun n : ℕ ↦
        (catalan n : ℂ) / (2 : ℂ) ^ (2 * n) *
          (Complex.analyticHarmonic (n + (3 / 2 : ℂ)) / Complex.gammaChoose (n + (3 / 2 : ℂ)) n)) ∧
      Summable (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + (3 / 2 : ℂ)) n)) ∧
      Summable (fun n : ℕ ↦
        (n : ℂ) / (2 : ℂ) ^ (2 * n) *
          ((catalan n : ℂ) / Complex.gammaChoose (n + (3 / 2 : ℂ)) n)) ∧
      Summable (fun n : ℕ ↦
        (2 : ℂ) ^ (2 * n) /
          (Complex.gammaChoose n (1 / 3 : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) *
            ((n : ℂ) + 1) ^ 2)) := by
  obtain ⟨_, _, _, hz0, _, hre_z, _, hre_zh, hh_int, _, hre_h, _, hr2⟩ :=
    nonvacuity_repaired_domains
  exact ⟨gamma_add_half_ne_zero hr2, (cat_series1_general hre_z hz0).summable,
    (cat_series2_general hre_z hz0).summable, (cat_series3_general hre_zh).summable,
    (cat_series4_general hre_zh).summable, (binomial_centralBinom_series hre_h hh_int).summable⟩

end Papers.arxiv_2410_22343
