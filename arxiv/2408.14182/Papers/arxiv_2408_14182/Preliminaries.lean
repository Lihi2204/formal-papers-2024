module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Combinatorics.Enumerative.Bell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Bell Number Preliminaries, Dobiński's Formula, and Lambert $W$ Estimates

This module establishes the foundational combinatorial and analytic preliminaries for explicit
bounds on the Bell numbers $B_n$ (`Nat.bell n`) from `arXiv:2408.14182`:

* Binomial recurrence for $B_{n+1}$ (`bell_succ_eq_sum_range`) and a formal refutation of the
  printed $k \ge 1$ typo (`not_forall_bell_succ_eq_sum_Icc_one`).
* Dobiński's infinite-series representation $B_n = e^{-1} \sum_{k=0}^\infty k^n / k!$, together
  with finite partial-sum lower bounds and geometric-tail upper bounds.
* Convergence and closed form $\exp(e^z - 1)$ of the exponential generating function of the Bell
  numbers over both $\mathbb{C}$ and $\mathbb{R}$.
* Positivity and definitional APIs for the two saddle-point asymptotic approximations $E_n$
  (`bellAsympE`) and $E_n^*$ (`bellAsympEStar`).
* Exponential identity $e^{W_0(x)} = x / W_0(x)$, derivative, strict antitonicity of $W_0'$,
  concavity, first- and second-order increment bounds, logarithmic bounds, bounds on the omega
  constant $\Omega = W_0(1)$, and definite integral formula for the principal Lambert $W$ branch
  `Real.lambertW`.
* The Borwein--Chan upper bound $\Gamma(p, x) \le x^p e^{-x} / (x - p + 1)$ for $p \ge 1$ and
  $x > p - 1$ on `Real.upperIncompleteGamma`.

## Main declarations

* `bell_succ_eq_sum_range`, `not_forall_bell_succ_eq_sum_Icc_one`: forward-indexed Bell
  recurrence and counterexample to the $k = 0$-omitted sum.
* `summable_natCast_pow_div_factorial`, `hasSum_pow_div_factorial_eq_exp_mul_bell`,
  `bell_eq_exp_neg_one_mul_tsum`, `sum_Icc_pow_div_factorial_le_exp_mul_bell`,
  `exp_mul_bell_le_sum_range_add_tail`: Dobiński's formula and finite truncation bounds.
* `summable_complex_bell_div_factorial`, `hasSum_complex_bell_div_factorial`,
  `tsum_complex_bell_div_factorial`, `summable_bell_div_factorial`,
  `hasSum_bell_div_factorial`, `tsum_bell_div_factorial`: complex and real exponential
  generating functions of the Bell numbers.
* `bellAsympE`, `bellAsympE_def`, `bellAsympE_pos`, `bellAsympEStar`,
  `bellAsympEStar_def`, `bellAsympEStar_pos`: saddle-point asymptotic forms $E_n$ and $E_n^*$.
* `exp_lambertW_eq_div`, `hasDerivAt_lambertW_eq_inv_add_exp`, `deriv_lambertW_eq_inv_add_exp`,
  `strictAntiOn_deriv_lambertW`, `concaveOn_lambertW`, `lambertW_sub_le_deriv_mul`,
  `lambertW_sub_le_div_add_exp`, `lambertW_sub_le_div`, `deriv_lambertW_sub_le`,
  `lambertW_bounds_log`: identities, concavity, increment bounds, and logarithmic bounds for
  `Real.lambertW`.
* `omegaConst`, `omegaConst_def`, `omegaConst_bounds`, `one_half_lt_lambertW_one`: the omega
  constant $\Omega = W_0(1)$ and tight rational enclosures $0.567 < \Omega < 0.568$.
* `intervalIntegrable_lambertW`, `integral_lambertW`: interval integrability and exact
  antiderivative evaluation of `Real.lambertW`.
* `upperIncompleteGamma_le_rpow_mul_exp_neg_div`: rational-exponential upper bound on the
  upper incomplete Gamma function.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - Section 2.1, unlabelled recurrence (line 250): `bell_succ_eq_sum_range`,
    `not_forall_bell_succ_eq_sum_Icc_one`.
  - `\label{eq:egf}` (line 253): `summable_complex_bell_div_factorial`,
    `hasSum_complex_bell_div_factorial`, `tsum_complex_bell_div_factorial`,
    `summable_bell_div_factorial`, `hasSum_bell_div_factorial`, `tsum_bell_div_factorial`.
  - `\label{eq:Dobinski}` (line 257): `summable_natCast_pow_div_factorial`,
    `hasSum_pow_div_factorial_eq_exp_mul_bell`, `bell_eq_exp_neg_one_mul_tsum`,
    `sum_Icc_pow_div_factorial_le_exp_mul_bell`, `exp_mul_bell_le_sum_range_add_tail`.
  - `\label{eq:E_n}` (line 261): `bellAsympE`, `bellAsympE_def`, `bellAsympE_pos`.
  - `\label{eq:E_n^*}` (line 262): `bellAsympEStar`, `bellAsympEStar_def`, `bellAsympEStar_pos`.
  - `\label{eq:eW=x/W}` (line 269): `exp_lambertW_eq_div`.
  - `\label{eq:derW}` (line 282): `hasDerivAt_lambertW_eq_inv_add_exp`,
    `deriv_lambertW_eq_inv_add_exp`, `strictAntiOn_deriv_lambertW`, `concaveOn_lambertW`.
  - `\label{eq:aux7}` (line 286) and Section 5 second-order increment estimate (line 941):
    `lambertW_sub_le_deriv_mul`, `lambertW_sub_le_div_add_exp`,
    `lambertW_sub_le_div`, `deriv_lambertW_sub_le`.
  - `\label{eq:Wbounds0}` (line 294): `lambertW_bounds_log`.
  - `\label{eq:omega}` (line 316): `omegaConst`, `omegaConst_def`,
    `omegaConst_bounds`, `one_half_lt_lambertW_one`.
  - `\label{eq:intW}` (line 321): `intervalIntegrable_lambertW`, `integral_lambertW`.
  - Section 3, Borwein--Chan incomplete Gamma inequality (line 576):
    `upperIncompleteGamma_le_rpow_mul_exp_neg_div`.

## Formalization Notes

* In Section 2.1 (line 250 of `Bounds_for_Bell_numbers_-_final.tex`), the Bell recurrence is
  printed as $B_{n+1} = \sum_{k=1}^n \binom{n}{k} B_k$, omitting the $k = 0$ term
  $\binom{n}{0} B_0 = 1$. At $n = 0$ the right-hand side is empty ($0 \ne 1 = B_1$), refuted in
  `not_forall_bell_succ_eq_sum_Icc_one`; the sharp repaired recurrence summing over
  $0 \le k \le n$ is proved in `bell_succ_eq_sum_range`.
-/

public section

namespace Papers.arxiv_2408_14182

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Bell number recurrence and errata disproof -/

/-- Forward-indexed binomial recurrence for the Bell numbers: for every $n \in \mathbb{N}$,
$B_{n+1} = \sum_{k=0}^n \binom{n}{k} B_k$. -/
theorem bell_succ_eq_sum_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.bell k := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]

/-- Disproof of the $k = 0$-omitted Bell recurrence: it is false that
$B_{n+1} = \sum_{k=1}^n \binom{n}{k} B_k$ for all $n \in \mathbb{N}$ (witnessed at $n = 0$, where
$B_1 = 1$ while $\mathrm{Icc}(1, 0) = \emptyset$). -/
theorem not_forall_bell_succ_eq_sum_Icc_one :
    ¬ ∀ n : ℕ, Nat.bell (n + 1) = ∑ k ∈ Finset.Icc 1 n, n.choose k * Nat.bell k := by
  intro h
  have h0 := h 0
  simp at h0

/-! ### Dobiński's formula and finite truncation bounds -/

/-- Dobiński's series evaluation in `HasSum` form: for every $n \in \mathbb{N}$,
$\sum_{k=0}^\infty k^n / k! = e B_n$. -/
theorem hasSum_pow_div_factorial_eq_exp_mul_bell (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n / (k.factorial : ℝ)) (Real.exp 1 * (Nat.bell n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · have hexp : HasSum (fun k : ℕ ↦ (1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp 1) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
      simpa [Nat.bell_zero] using hexp
    · have hshift : ∀ m : ℕ,
          (((m + 1 : ℕ) : ℝ) ^ (n + 1) / ((m + 1).factorial : ℝ)) =
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * ((m : ℝ) ^ j / (m.factorial : ℝ)) := by
        intro m
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        calc
          (((m + 1 : ℕ) : ℝ) ^ (n + 1) / ((m + 1).factorial : ℝ))
              = (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ n) /
                  (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
                rw [pow_succ', Nat.factorial_succ]
                push_cast
                rfl
          _ = ((m : ℝ) + 1) ^ n / (m.factorial : ℝ) :=
                mul_div_mul_left _ _ hm1
          _ = (∑ j ∈ Finset.range (n + 1), (m : ℝ) ^ j * 1 ^ (n - j) * (n.choose j : ℝ)) /
                (m.factorial : ℝ) := by
                rw [add_pow]
          _ = ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * ((m : ℝ) ^ j / (m.factorial : ℝ)) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [one_pow, mul_one, mul_comm, mul_div_assoc]
      have hsum_succ : HasSum
          (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (n + 1) / ((m + 1).factorial : ℝ)))
          (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (Real.exp 1 * (Nat.bell j : ℝ))) := by
        rw [funext hshift]
        refine hasSum_sum fun j hj ↦ ?_
        have hjn : j < n + 1 := Finset.mem_range.mp hj
        exact (ih j hjn).mul_left (n.choose j : ℝ)
      have hbell : (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (Real.exp 1 * (Nat.bell j : ℝ))) =
          Real.exp 1 * (Nat.bell (n + 1) : ℝ) := by
        rw [bell_succ_eq_sum_range, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [hbell] at hsum_succ
      rw [← hasSum_nat_add_iff' 1]
      simpa using hsum_succ

/-- Summability of the Dobiński series $\sum_{k=0}^\infty k^n / k!$ for every $n \in \mathbb{N}$. -/
theorem summable_natCast_pow_div_factorial (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n / (k.factorial : ℝ)) :=
  (hasSum_pow_div_factorial_eq_exp_mul_bell n).summable

/-- Dobiński's formula for the Bell numbers: for every $n \in \mathbb{N}$,
$B_n = e^{-1} \sum_{k=0}^\infty k^n / k!$. -/
theorem bell_eq_exp_neg_one_mul_tsum (n : ℕ) :
    (Nat.bell n : ℝ) = Real.exp (-1) * ∑' k : ℕ, (k : ℝ) ^ n / (k.factorial : ℝ) := by
  rw [(hasSum_pow_div_factorial_eq_exp_mul_bell n).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Any finite interval partial sum $\sum_{k=a}^b k^n / k!$ is bounded above by $e B_n$. -/
theorem sum_Icc_pow_div_factorial_le_exp_mul_bell (n a b : ℕ) :
    (∑ k ∈ Finset.Icc a b, (k : ℝ) ^ n / (k.factorial : ℝ)) ≤ Real.exp 1 * (Nat.bell n : ℝ) := by
  rw [← (hasSum_pow_div_factorial_eq_exp_mul_bell n).tsum_eq]
  exact (summable_natCast_pow_div_factorial n).sum_le_tsum (Finset.Icc a b)
    fun k _ ↦ by positivity

/-- Geometric-tail upper bound on Dobiński's series: if $b \ge 1$, $0 \le r < 1$, and
$(1 + 1 / b)^n / (b + 1) \le r$, then
$e B_n \le \sum_{k=0}^b \frac{k^n}{k!} + \frac{r}{1 - r} \frac{b^n}{b!}$. -/
theorem exp_mul_bell_le_sum_range_add_tail {n b : ℕ} {r : ℝ} (hb : 1 ≤ b) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hstep : (1 + 1 / (b : ℝ)) ^ n / ((b : ℝ) + 1) ≤ r) :
    Real.exp 1 * (Nat.bell n : ℝ) ≤
      (∑ k ∈ Finset.range (b + 1), (k : ℝ) ^ n / (k.factorial : ℝ)) +
        r / (1 - r) * ((b : ℝ) ^ n / (b.factorial : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) ^ n / (k.factorial : ℝ)
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by dsimp [f]; positivity
  have hratio : ∀ k : ℕ, b ≤ k → f (k + 1) ≤ r * f k := by
    intro k hbk
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbk_cast : (b : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hbk
    have hk_pos : (0 : ℝ) < (k : ℝ) := hb_pos.trans_le hbk_cast
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
    have heq : f (k + 1) = ((1 + 1 / (k : ℝ)) ^ n / ((k : ℝ) + 1)) * f k := by
      dsimp [f]
      have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
        push_cast
        field_simp [hk_pos.ne']
      rw [hk_add, mul_pow, Nat.factorial_succ]
      push_cast
      field_simp [hk_pos.ne', hk1_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    have hpow_le : (1 + 1 / (k : ℝ)) ^ n ≤ (1 + 1 / (b : ℝ)) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      linarith [one_div_le_one_div_of_le hb_pos hbk_cast]
    have hdiv_le : (1 + 1 / (k : ℝ)) ^ n / ((k : ℝ) + 1) ≤ r := by
      refine le_trans ?_ hstep
      exact div_le_div₀ (by positivity) hpow_le hb1_pos (by linarith)
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv_le (hf_nonneg k)
  have hgeom_bound : ∀ m : ℕ, f (m + (b + 1)) ≤ (r * f b) * r ^ m := by
    intro m
    induction m with
    | zero =>
      simpa [zero_add, pow_zero, mul_one] using hratio b le_rfl
    | succ m ih =>
      have hbm : b ≤ m + (b + 1) := by omega
      calc
        f (m + 1 + (b + 1)) = f ((m + (b + 1)) + 1) := by ring_nf
        _ ≤ r * f (m + (b + 1)) := hratio (m + (b + 1)) hbm
        _ ≤ r * ((r * f b) * r ^ m) := mul_le_mul_of_nonneg_left ih hr0
        _ = (r * f b) * r ^ (m + 1) := by ring
  have hsum_f : Summable f := summable_natCast_pow_div_factorial n
  have hsplit := (hsum_f.sum_add_tsum_nat_add (b + 1)).symm
  rw [← (hasSum_pow_div_factorial_eq_exp_mul_bell n).tsum_eq]
  change ∑' k : ℕ, f k ≤ (∑ k ∈ Finset.range (b + 1), f k) + r / (1 - r) * f b
  rw [hsplit]
  have hgeom_hasSum : HasSum (fun m : ℕ ↦ (r * f b) * r ^ m) (r / (1 - r) * f b) := by
    convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r * f b) using 1
    ring
  have htail_le : (∑' m : ℕ, f (m + (b + 1))) ≤ r / (1 - r) * f b := by
    rw [← hgeom_hasSum.tsum_eq]
    exact (hsum_f.comp_injective (add_left_injective (b + 1))).tsum_le_tsum hgeom_bound
      hgeom_hasSum.summable
  linarith

/-! ### Exponential generating function of the Bell numbers -/

private lemma hasSum_natCast_pow_div_factorial_eq_exp_mul_bell (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℂ) ^ n / (k.factorial : ℂ))
      (Complex.exp 1 * (Nat.bell n : ℂ)) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_pow_div_factorial_eq_exp_mul_bell n)
  convert hreal using 1
  · ext k
    push_cast
    rfl
  · simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_one, Complex.ofReal_natCast]

/-- Evaluation of the exponential generating function of the Bell numbers on $\mathbb{C}$ in
`HasSum` form: $\sum_{n=0}^\infty B_n \frac{z^n}{n!} = \exp(e^z - 1)$. -/
theorem hasSum_complex_bell_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.exp z - 1)) := by
  let g : ℕ × ℕ → ℂ := fun p ↦
    ((p.1 : ℂ) * z) ^ p.2 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ))
  have hg_norm : ∀ p : ℕ × ℕ,
      ‖g p‖ = (((p.1 : ℝ) * ‖z‖) ^ p.2 / (p.2.factorial : ℝ)) / (p.1.factorial : ℝ) := by
    intro ⟨k, n⟩
    simp only [g, norm_div, norm_pow, norm_mul, Complex.norm_natCast, div_div]
  have hg_summable_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) := by
    rw [summable_prod_of_nonneg (fun p ↦ norm_nonneg (g p))]
    constructor
    · intro k
      simp_rw [hg_norm]
      exact (Real.summable_pow_div_factorial ((k : ℝ) * ‖z‖)).div_const (k.factorial : ℝ)
    · have hrow : ∀ k : ℕ,
          (∑' n : ℕ, ‖g (k, n)‖) = (Real.exp ‖z‖) ^ k / (k.factorial : ℝ) := by
        intro k
        simp_rw [hg_norm]
        have hexp : HasSum (fun n : ℕ ↦ ((k : ℝ) * ‖z‖) ^ n / (n.factorial : ℝ))
            (Real.exp ((k : ℝ) * ‖z‖)) := by
          rw [Real.exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) * ‖z‖)
        rw [(hexp.div_const (k.factorial : ℝ)).tsum_eq, Real.exp_nat_mul]
      simp_rw [hrow]
      exact Real.summable_pow_div_factorial (Real.exp ‖z‖)
  have hg_summable : Summable g := Summable.of_norm hg_summable_norm
  have hrow_c : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ g (k, n)) ((Complex.exp z) ^ k / (k.factorial : ℂ)) := by
    intro k
    have hexp : HasSum (fun n : ℕ ↦ ((k : ℂ) * z) ^ n / (n.factorial : ℂ))
        (Complex.exp ((k : ℂ) * z)) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp ((k : ℂ) * z)
    have hdiv := hexp.div_const (k.factorial : ℂ)
    rw [Complex.exp_nat_mul] at hdiv
    refine hdiv.congr_fun fun n ↦ ?_
    simp only [g, div_div]
  have hsum_rows : HasSum (fun k : ℕ ↦ (Complex.exp z) ^ k / (k.factorial : ℂ))
      (Complex.exp (Complex.exp z)) := by
    simpa only [← Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (Complex.exp z)
  have hfib := hg_summable.hasSum.prod_fiberwise hrow_c
  have htsum_eq : (∑' p : ℕ × ℕ, g p) = Complex.exp (Complex.exp z) :=
    hfib.unique hsum_rows
  have hg_total : HasSum g (Complex.exp (Complex.exp z)) :=
    htsum_eq ▸ hg_summable.hasSum
  have hg_swap : HasSum (fun p : ℕ × ℕ ↦ g (p.2, p.1)) (Complex.exp (Complex.exp z)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hg_total
  have hcol_c : ∀ n : ℕ, HasSum (fun k : ℕ ↦ g (k, n))
      (Complex.exp 1 * ((Nat.bell n : ℂ) * z ^ n / (n.factorial : ℂ))) := by
    intro n
    have hmul := (hasSum_natCast_pow_div_factorial_eq_exp_mul_bell n).mul_left
      (z ^ n / (n.factorial : ℂ))
    convert hmul using 1
    · ext k
      simp only [g, mul_pow]
      ring
    · ring
  have hcol_sum := hg_swap.prod_fiberwise hcol_c
  have hfinal := hcol_sum.mul_left (Complex.exp (-1))
  convert hfinal using 1
  · ext n
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · rw [← Complex.exp_add]
    congr 1
    ring

/-- Summability of the Bell exponential generating series $\sum_{n=0}^\infty B_n \frac{z^n}{n!}$
for every $z \in \mathbb{C}$. -/
theorem summable_complex_bell_div_factorial (z : ℂ) :
    Summable (fun n : ℕ ↦ (Nat.bell n : ℂ) * z ^ n / (n.factorial : ℂ)) :=
  (hasSum_complex_bell_div_factorial z).summable

/-- Closed-form `tsum` identity for the complex Bell exponential generating function:
$\sum_{n=0}^\infty B_n \frac{z^n}{n!} = \exp(e^z - 1)$ for all $z \in \mathbb{C}$. -/
theorem tsum_complex_bell_div_factorial (z : ℂ) :
    (∑' n : ℕ, (Nat.bell n : ℂ) * z ^ n / (n.factorial : ℂ)) =
      Complex.exp (Complex.exp z - 1) :=
  (hasSum_complex_bell_div_factorial z).tsum_eq

section RealPart

open Real

/-- Evaluation of the real exponential generating function of the Bell numbers in `HasSum` form:
$\sum_{n=0}^\infty B_n \frac{t^n}{n!} = \exp(e^t - 1)$ for all $t \in \mathbb{R}$. -/
theorem hasSum_bell_div_factorial (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp t - 1)) := by
  rw [← Complex.hasSum_ofReal]
  convert hasSum_complex_bell_div_factorial (t : ℂ) using 1
  · ext n
    push_cast
    rfl
  · simp only [Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one]

/-- Summability of the real Bell exponential generating series
$\sum_{n=0}^\infty B_n \frac{t^n}{n!}$ for every $t \in \mathbb{R}$. -/
theorem summable_bell_div_factorial (t : ℝ) :
    Summable (fun n : ℕ ↦ (Nat.bell n : ℝ) * t ^ n / (n.factorial : ℝ)) :=
  (hasSum_bell_div_factorial t).summable

/-- Closed-form `tsum` identity for the real Bell exponential generating function:
$\sum_{n=0}^\infty B_n \frac{t^n}{n!} = \exp(e^t - 1)$ for all $t \in \mathbb{R}$. -/
theorem tsum_bell_div_factorial (t : ℝ) :
    (∑' n : ℕ, (Nat.bell n : ℝ) * t ^ n / (n.factorial : ℝ)) =
      Real.exp (Real.exp t - 1) :=
  (hasSum_bell_div_factorial t).tsum_eq

/-! ### Saddle-point asymptotic forms $E_n$ and $E_n^*$ -/

/-- First saddle-point asymptotic approximation $E_n$ for the $n$th Bell number:
$E_n = \frac{n! \exp(e^R - 1)}{R^n \sqrt{2 \pi (n + 1) (R + 1)}}$ with $R = W_0(n + 1)$. -/
noncomputable def bellAsympE (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) - 1) /
    (Real.lambertW ((n : ℝ) + 1) ^ n *
      Real.sqrt (2 * Real.pi * ((n : ℝ) + 1) * (Real.lambertW ((n : ℝ) + 1) + 1)))

/-- Definitional unfolding of `bellAsympE`. -/
theorem bellAsympE_def (n : ℕ) :
    bellAsympE n =
      (n.factorial : ℝ) * Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) - 1) /
        (Real.lambertW ((n : ℝ) + 1) ^ n *
          Real.sqrt (2 * Real.pi * ((n : ℝ) + 1) * (Real.lambertW ((n : ℝ) + 1) + 1))) := by
  rfl

/-- Strict positivity $E_n > 0$ of the asymptotic form `bellAsympE` for every
$n \in \mathbb{N}$. -/
theorem bellAsympE_pos (n : ℕ) : 0 < bellAsympE n := by
  rw [bellAsympE_def]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hW : 0 < lambertW ((n : ℝ) + 1) := lambertW_pos hn1
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrad : 0 < 2 * Real.pi * ((n : ℝ) + 1) * (lambertW ((n : ℝ) + 1) + 1) :=
    mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hn1) (by linarith)
  exact div_pos (mul_pos hfac (exp_pos _)) (mul_pos (pow_pos hW n) (sqrt_pos.mpr hrad))

/-- Second (Stirling-reduced) asymptotic approximation $E_n^*$ for the $n$th Bell number:
$E_n^* = \frac{\exp(e^{W_0(n)} + n W_0(n) - (n + 1))}{\sqrt{1 + W_0(n)}}$. -/
noncomputable def bellAsympEStar (n : ℕ) : ℝ :=
  Real.exp (Real.exp (Real.lambertW (n : ℝ)) + (n : ℝ) * Real.lambertW (n : ℝ) - ((n : ℝ) + 1)) /
    Real.sqrt (1 + Real.lambertW (n : ℝ))

/-- Definitional unfolding of `bellAsympEStar`. -/
theorem bellAsympEStar_def (n : ℕ) :
    bellAsympEStar n =
      Real.exp (Real.exp (Real.lambertW (n : ℝ)) + (n : ℝ) * Real.lambertW (n : ℝ) -
          ((n : ℝ) + 1)) /
        Real.sqrt (1 + Real.lambertW (n : ℝ)) := by
  rfl

/-- Strict positivity $E_n^* > 0$ of `bellAsympEStar` for every $n \in \mathbb{N}$. -/
theorem bellAsympEStar_pos (n : ℕ) : 0 < bellAsympEStar n := by
  rw [bellAsympEStar_def]
  have hW : 0 ≤ lambertW (n : ℝ) := lambertW_nonneg (Nat.cast_nonneg n)
  exact div_pos (exp_pos _) (sqrt_pos.mpr (by linarith))

/-! ### Lambert $W$ derivatives, concavity, increment bounds, omega constant, and integral -/

/-- Defining exponential-quotient relation $e^{W_0(x)} = x / W_0(x)$ for every $x > 0$. -/
theorem exp_lambertW_eq_div {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.lambertW x) = x / Real.lambertW x :=
  Real.exp_lambertW ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx.le)
    (Real.lambertW_pos hx).ne'

private lemma add_exp_lambertW_eq {x : ℝ} (hx : -exp (-1) ≤ x) :
    x + exp (lambertW x) = (1 + lambertW x) * exp (lambertW x) := by
  have hmul := lambertW_mul_exp hx
  linarith

private lemma add_exp_lambertW_pos {x : ℝ} (hx : -exp (-1) < x) :
    0 < x + exp (lambertW x) := by
  rw [add_exp_lambertW_eq hx.le]
  exact mul_pos (by linarith [lambertW_neg_one_lt hx]) (exp_pos _)

/-- Derivative of the principal Lambert $W$ branch in additive denominator form: for every
$x > -e^{-1}$, $W_0'(x) = \frac{1}{x + e^{W_0(x)}}$. -/
theorem hasDerivAt_lambertW_eq_inv_add_exp {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt Real.lambertW (1 / (x + Real.exp (Real.lambertW x))) x := by
  convert hasDerivAt_lambertW hx using 1
  have hW1 : 1 + lambertW x ≠ 0 := by linarith [lambertW_neg_one_lt hx]
  rw [add_exp_lambertW_eq hx.le, exp_neg]
  field_simp [hW1, exp_ne_zero (lambertW x)]

/-- Pointwise `deriv` identity $W_0'(x) = \frac{1}{x + e^{W_0(x)}}$ for all $x > -e^{-1}$. -/
theorem deriv_lambertW_eq_inv_add_exp {x : ℝ} (hx : -Real.exp (-1) < x) :
    deriv Real.lambertW x = 1 / (x + Real.exp (Real.lambertW x)) :=
  (hasDerivAt_lambertW_eq_inv_add_exp hx).deriv

/-- The derivative $W_0'$ of the principal Lambert $W$ branch is strictly decreasing on
$(-e^{-1}, \infty)$. -/
theorem strictAntiOn_deriv_lambertW :
    StrictAntiOn (deriv Real.lambertW) (Set.Ioi (-Real.exp (-1))) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  rw [deriv_lambertW_eq_inv_add_exp hx, deriv_lambertW_eq_inv_add_exp hy]
  have hux : 0 < x + exp (lambertW x) := add_exp_lambertW_pos hx
  have hlt : x + exp (lambertW x) < y + exp (lambertW y) :=
    add_lt_add hxy (exp_lt_exp.mpr (lambertW_strictMonoOn hx.le hy.le hxy))
  exact one_div_lt_one_div_of_lt hux hlt

/-- The principal Lambert $W$ branch is concave on $[-e^{-1}, \infty)$. -/
theorem concaveOn_lambertW : ConcaveOn ℝ (Set.Ici (-Real.exp (-1))) Real.lambertW := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici (-exp (-1))) continuousOn_lambertW ?_ ?_
  · rw [interior_Ici]
    exact differentiableOn_lambertW
  · rw [interior_Ici]
    exact strictAntiOn_deriv_lambertW.antitoneOn

/-- First-order concavity increment bound for `Real.lambertW`: for $0 < x \le y$,
$W_0(y) - W_0(x) \le W_0'(x) (y - x)$. -/
theorem lambertW_sub_le_deriv_mul {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.lambertW y - Real.lambertW x ≤ deriv Real.lambertW x * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
    have hx' : -exp (-1) < x := hneg.trans hx
    have hcont : ContinuousOn lambertW (Icc x y) :=
      continuousOn_lambertW.mono fun s hs ↦ (hx'.trans_le hs.1).le
    have hdiff : DifferentiableOn ℝ lambertW (Ioo x y) :=
      differentiableOn_lambertW.mono fun s hs ↦ hx'.trans hs.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope lambertW hlt hcont hdiff
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have heq : lambertW y - lambertW x = deriv lambertW c * (y - x) :=
      ((eq_div_iff hsub_pos.ne').mp hslope).symm
    have hanti : deriv lambertW c < deriv lambertW x :=
      strictAntiOn_deriv_lambertW hx' (hx'.trans hc.1) hc.1
    rw [heq]
    exact mul_le_mul_of_nonneg_right hanti.le hsub_pos.le

/-- Explicit first-order increment bound for `Real.lambertW`: for $0 < x \le y$,
$W_0(y) - W_0(x) \le \frac{y - x}{x + e^{W_0(x)}}$. -/
theorem lambertW_sub_le_div_add_exp {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.lambertW y - Real.lambertW x ≤ (y - x) / (x + Real.exp (Real.lambertW x)) := by
  have hx' : -exp (-1) < x := (neg_lt_zero.mpr (exp_pos (-1))).trans hx
  calc
    lambertW y - lambertW x ≤ deriv lambertW x * (y - x) := lambertW_sub_le_deriv_mul hx hxy
    _ = (y - x) / (x + exp (lambertW x)) := by
      rw [deriv_lambertW_eq_inv_add_exp hx', one_div_mul_eq_div]

/-- Simplified relative increment bound for `Real.lambertW`: for $0 < x \le y$,
$W_0(y) - W_0(x) \le \frac{y - x}{x}$. -/
theorem lambertW_sub_le_div {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.lambertW y - Real.lambertW x ≤ (y - x) / x := by
  refine (lambertW_sub_le_div_add_exp hx hxy).trans ?_
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hx (by linarith [exp_pos (lambertW x)])

/-- Second-order derivative-increment bound for `Real.lambertW`: for $0 < x \le y$,
$W_0'(x) - W_0'(y) \le \frac{1 + 1 / x}{x^2} (y - x)$. -/
theorem deriv_lambertW_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    deriv Real.lambertW x - deriv Real.lambertW y ≤ (1 + 1 / x) / x ^ 2 * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
    let g : ℝ → ℝ := fun s ↦ 1 / (s + exp (lambertW s))
    let g' : ℝ → ℝ := fun s ↦
      -(1 + exp (lambertW s) / (s + exp (lambertW s))) / (s + exp (lambertW s)) ^ 2
    have hg_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g (g' s) s := by
      intro s hs
      have hs' : -exp (-1) < s := hneg.trans hs
      have hu_pos : 0 < s + exp (lambertW s) := add_exp_lambertW_pos hs'
      have hW_der := hasDerivAt_lambertW_eq_inv_add_exp hs'
      have hexp_der : HasDerivAt (fun t ↦ exp (lambertW t))
          (exp (lambertW s) * (1 / (s + exp (lambertW s)))) s := hW_der.exp
      have hu_der : HasDerivAt (fun t ↦ t + exp (lambertW t))
          (1 + exp (lambertW s) / (s + exp (lambertW s))) s :=
        ((hasDerivAt_id s).add hexp_der).congr_deriv (by ring)
      exact ((hasDerivAt_const s (1 : ℝ)).div hu_der hu_pos.ne').congr_deriv (by dsimp [g']; ring)
    have hg_cont : ContinuousOn g (Icc x y) := fun s hs ↦
      (hg_deriv s (hx.trans_le hs.1)).continuousAt.continuousWithinAt
    have hg_diff : ∀ s ∈ Ioo x y, HasDerivAt g (g' s) s := fun s hs ↦
      hg_deriv s (hx.trans hs.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_diff
    have hc_pos : 0 < c := hx.trans hc.1
    have hc' : -exp (-1) < c := hneg.trans hc_pos
    have hw_pos : 0 < lambertW c := lambertW_pos hc_pos
    have hmul_c : lambertW c * exp (lambertW c) = c := lambertW_mul_exp hc'.le
    have hneg_g'_le : -g' c ≤ 1 / c ^ 2 := by
      dsimp [g']
      rw [neg_div, neg_neg, add_exp_lambertW_eq hc'.le]
      have hw1 : 0 < 1 + lambertW c := by linarith
      have hexp_c : 0 < exp (lambertW c) := exp_pos (lambertW c)
      have hsimp : (1 + exp (lambertW c) / ((1 + lambertW c) * exp (lambertW c))) /
            ((1 + lambertW c) * exp (lambertW c)) ^ 2 =
          (lambertW c + 2) / ((1 + lambertW c) ^ 3 * exp (lambertW c) ^ 2) := by
        field_simp [hw1.ne', hexp_c.ne']
        ring
      have hc2 : 1 / c ^ 2 = 1 / (lambertW c ^ 2 * exp (lambertW c) ^ 2) := by
        rw [← mul_pow, hmul_c]
      rw [hsimp, hc2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : lambertW c ^ 2 * (lambertW c + 2) ≤ (1 + lambertW c) ^ 3 := by
        nlinarith [sq_nonneg (lambertW c)]
      nlinarith [sq_pos_of_pos hexp_c]
    have hc_le_x : 1 / c ^ 2 ≤ (1 + 1 / x) / x ^ 2 := by
      have h1 : 1 / c ^ 2 ≤ 1 / x ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hx)
          (pow_le_pow_left₀ hx.le hc.1.le 2)
      have h2 : 1 / x ^ 2 ≤ (1 + 1 / x) / x ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [one_div_pos.mpr hx]) (sq_nonneg x)
      exact h1.trans h2
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have hg_diff_eq : g x - g y = (-g' c) * (y - x) := by
      have h1 : g y - g x = g' c * (y - x) := ((eq_div_iff hsub_pos.ne').mp hslope).symm
      linarith
    rw [deriv_lambertW_eq_inv_add_exp (hneg.trans hx),
      deriv_lambertW_eq_inv_add_exp (hneg.trans (hx.trans hlt))]
    change g x - g y ≤ (1 + 1 / x) / x ^ 2 * (y - x)
    rw [hg_diff_eq]
    exact mul_le_mul_of_nonneg_right (hneg_g'_le.trans hc_le_x) hsub_pos.le

/-- Two-sided elementary logarithmic bounds $\ln x - \ln \ln x \le W_0(x) \le \ln x$ for all
$x \ge e$. -/
theorem lambertW_bounds_log {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) ≤ Real.lambertW x ∧ Real.lambertW x ≤ Real.log x :=
  ⟨Real.log_sub_log_log_le_lambertW hx, Real.lambertW_le_log hx⟩

/-- The omega constant $\Omega = W_0(1) \approx 0.567143$, the unique real root of
$\Omega e^\Omega = 1$. -/
noncomputable def omegaConst : ℝ := Real.lambertW 1

/-- Definitional unfolding of `omegaConst`. -/
theorem omegaConst_def : omegaConst = Real.lambertW 1 := by
  rfl

/-- Tight rational bounds $0.567 < \Omega < 0.568$ for `omegaConst`. -/
theorem omegaConst_bounds :
    (567 / 1000 : ℝ) < omegaConst ∧ omegaConst < (568 / 1000 : ℝ) := by
  rw [omegaConst_def]
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  have h1_mem : (1 : ℝ) ∈ Ici (-exp (-1)) := hneg.trans zero_le_one
  constructor
  · have h567_exp : (567 / 1000 : ℝ) * exp (567 / 1000) < 1 := by
      have hbound := Real.exp_bound' (x := (567 / 1000 : ℝ)) (by norm_num) (by norm_num)
        (n := 6) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        at hbound
      linarith [hbound]
    have h567_mem : (567 / 1000 : ℝ) * exp (567 / 1000) ∈ Ici (-exp (-1)) :=
      hneg.trans (by positivity)
    calc
      (567 / 1000 : ℝ) = lambertW ((567 / 1000 : ℝ) * exp (567 / 1000)) :=
        (lambertW_mul_exp_self (by norm_num)).symm
      _ < lambertW 1 := lambertW_strictMonoOn h567_mem h1_mem h567_exp
  · have h568_exp : 1 < (568 / 1000 : ℝ) * exp (568 / 1000) := by
      have hlow := Real.sum_le_exp_of_nonneg (x := (568 / 1000 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlow
      linarith [hlow]
    have h568_mem : (568 / 1000 : ℝ) * exp (568 / 1000) ∈ Ici (-exp (-1)) :=
      hneg.trans (by positivity)
    calc
      lambertW 1 < lambertW ((568 / 1000 : ℝ) * exp (568 / 1000)) :=
        lambertW_strictMonoOn h1_mem h568_mem h568_exp
      _ = 568 / 1000 := lambertW_mul_exp_self (by norm_num)

/-- Lower bound $\frac{1}{2} < W_0(1)$ on the value of the principal Lambert $W$ branch at $1$. -/
theorem one_half_lt_lambertW_one : (1 / 2 : ℝ) < Real.lambertW 1 := by
  have h := omegaConst_bounds.1
  rw [omegaConst_def] at h
  linarith

/-- The principal Lambert $W$ branch is interval-integrable on $[a, b]$ whenever
$a, b \ge -e^{-1}$. -/
theorem intervalIntegrable_lambertW {a b : ℝ} (ha : -Real.exp (-1) ≤ a)
    (hb : -Real.exp (-1) ≤ b) :
    IntervalIntegrable Real.lambertW MeasureTheory.volume a b := by
  refine (continuousOn_lambertW.mono ?_).intervalIntegrable
  intro s hs
  exact le_trans (le_min ha hb) hs.1

/-- Definite integral of the principal Lambert $W$ branch: for every $x \ge 0$,
$\int_0^x W_0(s)\,ds = e^{W_0(x)} + x W_0(x) - x - 1$. -/
theorem integral_lambertW {x : ℝ} (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..x, Real.lambertW s) =
      Real.exp (Real.lambertW x) + x * Real.lambertW x - x - 1 := by
  have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
  let F : ℝ → ℝ := fun s ↦ exp (lambertW s) + s * lambertW s - s - 1
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt F (lambertW s) s := by
    intro s hs
    rw [uIcc_of_le hx] at hs
    have hs' : -exp (-1) < s := hneg.trans_le hs.1
    have hu_pos : 0 < s + exp (lambertW s) := add_exp_lambertW_pos hs'
    have hW := hasDerivAt_lambertW_eq_inv_add_exp hs'
    have h1 : HasDerivAt (fun t ↦ exp (lambertW t))
        (exp (lambertW s) * (1 / (s + exp (lambertW s)))) s := hW.exp
    have h2 : HasDerivAt (fun t ↦ t * lambertW t)
        (1 * lambertW s + s * (1 / (s + exp (lambertW s)))) s :=
      (hasDerivAt_id s).mul hW
    have h3 : HasDerivAt F
        (exp (lambertW s) * (1 / (s + exp (lambertW s))) +
          (1 * lambertW s + s * (1 / (s + exp (lambertW s)))) - 1 - 0) s :=
      ((h1.add h2).sub (hasDerivAt_id s)).sub (hasDerivAt_const s 1)
    convert h3 using 1
    field_simp [hu_pos.ne']
    ring
  have hint : IntervalIntegrable lambertW volume 0 x :=
    intervalIntegrable_lambertW hneg.le (hneg.le.trans hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, lambertW_zero]

/-! ### Borwein--Chan upper bound on the upper incomplete Gamma function -/

/-- Borwein--Chan upper bound on the upper incomplete Gamma function: for $p \ge 1$ and
$x > p - 1$, $\Gamma(p, x) \le \frac{x^p e^{-x}}{x - p + 1}$. -/
theorem upperIncompleteGamma_le_rpow_mul_exp_neg_div {p x : ℝ} (hp : 1 ≤ p) (hx : p - 1 < x) :
    Real.upperIncompleteGamma p x ≤ x ^ p * Real.exp (-x) / (x - p + 1) := by
  let h : ℝ → ℝ := fun t ↦ t ^ p * exp (-t) / (t - p + 1) - upperIncompleteGamma p t
  have hh_deriv : ∀ t : ℝ, p - 1 < t →
      HasDerivAt h (-(p - 1) * t ^ (p - 1) * exp (-t) / (t - p + 1) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hden : 0 < t - p + 1 := by linarith
    have htp : t ^ p = t ^ (p - 1) * t := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, rpow_add_one ht0.ne']
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t := by
      simpa using hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0.ne')
    have hexp : HasDerivAt (fun u : ℝ ↦ exp (-u)) (-exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ p * exp (-u))
        ((p - t) * t ^ (p - 1) * exp (-t)) t :=
      (hrpow.mul hexp).congr_deriv (by rw [htp]; ring)
    have hlin : HasDerivAt (fun u : ℝ ↦ u - p + 1) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const p).add_const (1 : ℝ)
    have hquot := hnum.div hlin hden.ne'
    have hgam := hasDerivAt_upperIncompleteGamma p ht0
    refine (hquot.sub hgam).congr_deriv ?_
    rw [htp]
    field_simp [hden.ne']
    ring
  have hh_anti : AntitoneOn h (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x) ?_ ?_ ?_
    · intro t ht
      exact (hh_deriv t (hx.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hh_deriv t (hx.trans ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_gt : p - 1 < t := hx.trans ht
      have ht0 : 0 < t := by linarith
      rw [(hh_deriv t ht_gt).deriv]
      have hnonneg : 0 ≤ (p - 1) * t ^ (p - 1) * exp (-t) / (t - p + 1) ^ 2 :=
        div_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (rpow_nonneg ht0.le _)) (exp_nonneg _))
          (sq_nonneg _)
      have heq_neg : -(p - 1) * t ^ (p - 1) * exp (-t) / (t - p + 1) ^ 2 =
          -((p - 1) * t ^ (p - 1) * exp (-t) / (t - p + 1) ^ 2) := by ring
      rw [heq_neg]
      exact neg_nonpos.mpr hnonneg
  have htend_num : Tendsto (fun t : ℝ ↦ t ^ p * exp (-t) / (t - p + 1)) atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ ↦ t ^ p * exp (-t)) atTop (𝓝 0) := by
      simpa only [neg_one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop p] with t ht
      have ht0 : 0 ≤ t := by linarith
      exact div_nonneg (mul_nonneg (rpow_nonneg ht0 _) (exp_nonneg _)) (by linarith)
    · filter_upwards [eventually_ge_atTop p] with t ht
      have ht0 : 0 ≤ t := by linarith
      exact div_le_self (mul_nonneg (rpow_nonneg ht0 _) (exp_nonneg _)) (by linarith)
  have htend_h : Tendsto h atTop (𝓝 0) := by
    simpa [h] using htend_num.sub (tendsto_upperIncompleteGamma_atTop p)
  have h0_le : 0 ≤ h x := by
    refine le_of_tendsto htend_h ?_
    filter_upwards [eventually_ge_atTop x] with t ht
    exact hh_anti self_mem_Ici ht ht
  dsimp [h] at h0_le
  linarith

end RealPart

end Papers.arxiv_2408_14182
