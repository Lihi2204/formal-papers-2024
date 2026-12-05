module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2405_01877.DivisorSeries
public import Papers.arxiv_2405_01877.GeneralIdentity

import PaperLib.Analysis.QCalculus.ClassicalLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Generalization of Gupta--Kumar and Andrews--Crippa--Simon Identities

This module formalizes the rational-polynomial identities generalizing the Gupta--Kumar and
Andrews--Crippa--Simon divisor generating series formulas from `arXiv:2405.01877` (Section 2.2
and Section 5), together with their supporting differentiation and Stirling-number lemmas and a
counterexample witnessing necessity of $\lVert a \rVert < 1$.

## Source correspondence (`arXiv:2405.01877`, `main.tex`)

* `\label{lemma 5}`: `hasSum_iteratedDeriv_qPochhammerInf_div_at_one_prod`,
  `iteratedDeriv_qPochhammerInf_div_at_one_prod`, `iteratedDeriv_qPochhammerInf_div_at_one`.
* `\label{new t function}`, `\label{differentiation of new t function}`: `divisorT`, `divisorT_def`,
  `hasDerivAt_divisorT`, `deriv_divisorT`.
* `\label{lemma 6}`: `derivRatioPoly`, `derivRatioPoly_one`, `derivRatioPoly_two`,
  `derivRatioPoly_totalDegree`, `iteratedDeriv_qPochhammerInf_div_eq_mul_eval_derivRatioPoly`,
  `exists_poly_iteratedDeriv_qPochhammerInf_div`.
* `\label{lemma 7}`: `guptaKumarQ`, `guptaKumarQ_def`, `guptaKumarQ_zero_one`,
  `pow_div_one_sub_pow_eq_sum_guptaKumarQ_polylog`, `divisorT_at_one_eq_sum_divisorFrakS`,
  `divisorT_zero_at_one_eq_sum_divisorS`.
* `\label{polynomial version generalization of gupta-kumar}`, `\eqref{guptakumar polynomial}`,
  and `\eqref{dilcher 2}`: `guptaKumarPoly`, `guptaKumarPoly_one`, `guptaKumarPoly_totalDegree`,
  `tsum_gupta_kumar_poly_generalization_explicit`, `tsum_gupta_kumar_poly_generalization_prod`,
  `exists_poly_gupta_kumar_generalization`, `counterexample_gupta_kumar_poly_without_norm_a_lt_one`,
  `tsum_gupta_kumar_poly_explicit`, `tsum_gupta_kumar_poly_prod`,
  `tsum_andrews_crippa_simon_one_var_explicit`, `exists_poly_andrews_crippa_simon_one_var`,
  `tsum_andrews_crippa_simon_explicit`.

## Formalization notes

* `\label{polynomial version generalization of gupta-kumar}` (`main.tex:517`) omits
  $\lVert a \rVert < 1$ (and $a \ne 0$, $c \ne 0$); at $q = 1 / 2$, $c = 1 / 6$, $a = 3$, $k = 1$,
  the left-hand series diverges while the right-hand side is nonzero
  (`counterexample_gupta_kumar_poly_without_norm_a_lt_one`).
* `\label{lemma 5}` (`main.tex:976`) requires $q \ne 0$ for the quotient $a / q$ (its
  removable-singularity form holds for all $\lVert q \rVert < 1$).
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology
open scoped Nat

/-! ### Iterated derivative of the $q$-binomial quotient at $x = 1$ -/

private lemma iteratedDeriv_pow_complex (n : ℕ) :
    ∀ (m : ℕ) (w : ℂ),
      iteratedDeriv m (fun x : ℂ ↦ x ^ n) w = (n.descFactorial m : ℂ) * w ^ (n - m)
  | 0, w => by simp
  | m + 1, w => by
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun x : ℂ ↦ x ^ n) =
        fun z : ℂ ↦ (n.descFactorial m : ℂ) * z ^ (n - m) from
        funext (iteratedDeriv_pow_complex n m)]
    rcases le_or_gt (m + 1) n with hle | hgt
    · rw [((hasDerivAt_pow (n - m) w).const_mul (n.descFactorial m : ℂ)).deriv,
        Nat.descFactorial_succ, Nat.cast_mul, show n - m - 1 = n - (m + 1) by omega]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, show n - m = 0 by omega]; simp

private lemma norm_mul_pow_le_of_norm_lt_one {w q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖w * q ^ n‖ ≤ ‖w‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_qPochhammerInf_tail_le_two_exp {w q : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (w * q ^ n) q‖ ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have hwn : ‖w * q ^ n‖ ≤ 1 := (norm_mul_pow_le_of_norm_lt_one hq n).trans hw
  have h1 : ‖1 - w * q ^ n‖ ≤ 2 := (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖w * q ^ n‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q) hwn) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq _).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  have hinv : (TauCeti.qPochhammer q q n)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ n) q / TauCeti.qPochhammerInf q q := by
    rw [hfac]
    field_simp [left_ne_zero_of_mul (hfac ▸ hq_inf), right_ne_zero_of_mul (hfac ▸ hq_inf)]
  rw [hinv, norm_div]
  exact div_le_div_of_nonneg_right (norm_qPochhammerInf_tail_le_two_exp hq hq.le n) (norm_nonneg _)

private lemma prod_sub_mul_pow_eq_pow_mul_qPochhammer {a q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range n, (q - a * q ^ j)) = q ^ n * TauCeti.qPochhammer (a / q) q n := by
  rw [TauCeti.qPochhammer_def, show q ^ n = ∏ _j ∈ Finset.range n, q by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hq0]

private lemma deriv_sub_const_mul (a c : ℂ) :
    deriv (fun x : ℂ ↦ 1 - x * a * c) = fun _ ↦ -(a * c) := funext fun x ↦ by
  rw [show (fun z : ℂ ↦ 1 - z * a * c) = fun z ↦ 1 - z * (a * c) from funext fun _ ↦ by ring]; simp

private lemma iteratedDeriv_sub_const_mul (a c : ℂ) :
    ∀ r : ℕ, iteratedDeriv r (fun x : ℂ ↦ 1 - x * a * c) 1 =
      if r = 0 then 1 - a * c else if r = 1 then -(a * c) else 0
  | 0 => by simp
  | 1 => by simp [iteratedDeriv_one]
  | r + 2 => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sub_const_mul,
      show deriv (fun _ : ℂ ↦ -(a * c)) = fun _ ↦ (0 : ℂ) from funext fun x ↦ deriv_const x _]; simp

/-- Removable-singularity `HasSum` form of the $r$-th derivative of
$(x a c; q)_\infty / (x c q; q)_\infty$ at $x = 1$, valid for all $r \in \mathbb{N}$ and
$a, c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$ (including
$q = 0$). -/
theorem hasSum_iteratedDeriv_qPochhammerInf_div_at_one_prod (r : ℕ) (a : ℂ) {c q : ℂ}
    (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (r.factorial : ℂ) * (n.choose r : ℂ) *
        ((∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n) * c ^ n)
      (iteratedDeriv r
        (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q)
        1) := by
  by_cases hq0 : q = 0
  · subst hq0
    let f : ℕ → ℂ := fun n ↦ (r.factorial : ℂ) * (n.choose r : ℂ) *
      ((∏ j ∈ Finset.range n, ((0 : ℂ) - a * 0 ^ j)) / TauCeti.qPochhammer 0 0 n) * c ^ n
    rw [show (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * a * c) 0 /
          TauCeti.qPochhammerInf (x * c * 0) 0) = fun x : ℂ ↦ 1 - x * a * c from
        funext fun x ↦ by simp [TauCeti.qPochhammerInf_zero_right],
      iteratedDeriv_sub_const_mul]
    have hhs : HasSum f (∑ b ∈ ({0, 1} : Finset ℕ), f b) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; dsimp only [f]
        rw [Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by simp)]; simp
    have hval : (∑ b ∈ ({0, 1} : Finset ℕ), f b) =
        if r = 0 then 1 - a * c else if r = 1 then -(a * c) else 0 := by
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      rcases r with _ | _ | r <;> [ (simp [f]; ring); simp [f];
        simp [f, Nat.choose_eq_zero_of_lt (by omega : 0 < r + 2),
          Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)] ]
    rwa [hval] at hhs
  · obtain ⟨R, hR1, hR_lt⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖c * q‖ < 1 := by
      rcases eq_or_lt_of_le (norm_nonneg (c * q)) with h0 | hpos
      · exact ⟨2, by norm_num, by rw [← h0, mul_zero]; exact zero_lt_one⟩
      · refine ⟨(1 + ‖c * q‖⁻¹) / 2, by linarith [(one_lt_inv₀ hpos).mpr hcq], ?_⟩
        rw [show (1 + ‖c * q‖⁻¹) / 2 * ‖c * q‖ = (‖c * q‖ + 1) / 2 by field_simp [hpos.ne']]
        linarith
    let coeff : ℕ → ℂ := fun n ↦
      TauCeti.qPochhammer (a / q) q n / TauCeti.qPochhammer q q n * (c * q) ^ n
    let C : ℝ := Real.exp (‖a / q‖ / (1 - ‖q‖)) *
      (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
    have hcoeff_le : ∀ n : ℕ, ‖coeff n‖ ≤ C * ‖c * q‖ ^ n := fun n ↦ by
      dsimp only [coeff, C]; rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (QCalculus.norm_qPochhammer_le_exp (a / q) hq n)
        (norm_inv_qPochhammer_self_le hq n) (norm_nonneg _) (Real.exp_nonneg _)) (by positivity)
    have hbound : ∀ p : ℕ, p ≤ r → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
        ‖iteratedDeriv p (fun x ↦ coeff n * x ^ n) w‖ ≤ u n := fun p _ ↦ by
      have hρ : ‖R * ‖c * q‖‖ < 1 := by
        rwa [Real.norm_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
      refine ⟨fun n : ℕ ↦ C * ((n : ℝ) ^ p * (R * ‖c * q‖) ^ n),
        (summable_pow_mul_geometric_of_norm_lt_one p hρ).mul_left C, fun n w hw ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_complex, norm_mul,
        norm_mul (n.descFactorial p : ℂ), Complex.norm_natCast, norm_pow]
      have hdesc : (n.descFactorial p : ℝ) ≤ (n : ℝ) ^ p := by
        exact_mod_cast Nat.descFactorial_le_pow n p
      have hw_pow : ‖w‖ ^ (n - p) ≤ R ^ n :=
        (pow_le_pow_left₀ (norm_nonneg w) hw.le _).trans (pow_le_pow_right₀ hR1.le (Nat.sub_le n p))
      refine (mul_le_mul (hcoeff_le n) (mul_le_mul hdesc hw_pow (by positivity) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      dsimp only; rw [mul_pow]; ring
    have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR1
    have hev : (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * a * c) q /
          TauCeti.qPochhammerInf (x * c * q) q) =ᶠ[𝓝 (1 : ℂ)]
        fun x ↦ ∑' n : ℕ, coeff n * x ^ n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h1_mem] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hxcq : ‖x * c * q‖ < 1 := by
        rw [mul_assoc, norm_mul]
        exact (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)).trans_lt hR_lt
      have hqbin := QCalculus.tsum_qBinomial (a / q) hq hxcq
      rw [show a / q * (x * c * q) = x * a * c by field_simp [hq0]] at hqbin; rw [← hqbin]
      exact tsum_congr fun n ↦ by dsimp only [coeff]; rw [mul_assoc x c q, mul_pow]; ring
    rw [hev.iteratedDeriv_eq r]
    refine (iteratedDeriv_tsum_of_summable_norm Metric.isOpen_ball
      (fun n ↦ ((differentiable_pow n).const_mul (coeff n)).differentiableOn)
      r hbound 1 h1_mem).congr_fun fun n ↦ ?_
    dsimp only [coeff]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_complex, one_pow, mul_one,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      prod_sub_mul_pow_eq_pow_mul_qPochhammer hq0 n, mul_pow]; ring

/-- Removable-singularity form of the $r$-th derivative of $(x a c; q)_\infty / (x c q; q)_\infty$
at $x = 1$, valid for all $r \in \mathbb{N}$ and $\lVert q \rVert < 1$, $\lVert c q \rVert < 1$. -/
theorem iteratedDeriv_qPochhammerInf_div_at_one_prod (r : ℕ) (a : ℂ) {c q : ℂ}
    (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    iteratedDeriv r
        (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q)
        1 =
      (r.factorial : ℂ) * ∑' n : ℕ, (n.choose r : ℂ) *
        ((∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n) * c ^ n := by
  rw [← (hasSum_iteratedDeriv_qPochhammerInf_div_at_one_prod r a hq hcq).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Iterated derivative of the $q$-binomial quotient at $x = 1$: for $r \in \mathbb{N}$,
$\lVert q \rVert < 1$, $q \ne 0$, and $\lVert c q \rVert < 1$,
$$\left.\frac{d^r}{dx^r}\left[\frac{(x a c; q)_\infty}{(x c q; q)_\infty}\right]\right|_{x = 1}
  = r! \sum_{n = 0}^\infty \binom{n}{r} \frac{(a / q; q)_n}{(q; q)_n} c^n q^n.$$ -/
theorem iteratedDeriv_qPochhammerInf_div_at_one (r : ℕ) (a : ℂ) {c q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hcq : ‖c * q‖ < 1) :
    iteratedDeriv r
        (fun x : ℂ ↦ TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q)
        1 =
      (r.factorial : ℂ) * ∑' n : ℕ, (n.choose r : ℂ) *
        (TauCeti.qPochhammer (a / q) q n / TauCeti.qPochhammer q q n) * c ^ n * q ^ n := by
  rw [iteratedDeriv_qPochhammerInf_div_at_one_prod r a hq hcq]
  exact congrArg _ (tsum_congr fun n ↦ by rw [prod_sub_mul_pow_eq_pow_mul_qPochhammer hq0 n]; ring)

/-! ### Auxiliary function $T_{r, a, c}(x, q)$ and its differentiation law -/

/-- Auxiliary logarithmic-derivative series
$$T_{r, a, c}(x, q) = \sum_{n = 1}^\infty \frac{c^r q^{n r}}{(1 - x c q^n)^r}
  - \sum_{n = 0}^\infty \frac{a^r c^r q^{n r}}{(1 - x a c q^n)^r}.$$ -/
noncomputable def divisorT (r : ℕ) (a c x q : ℂ) : ℂ :=
  (∑' n : ℕ, c ^ r * q ^ ((n + 1) * r) / (1 - x * c * q ^ (n + 1)) ^ r) -
    ∑' n : ℕ, a ^ r * c ^ r * q ^ (n * r) / (1 - x * a * c * q ^ n) ^ r

/-- Definitional expansion of `divisorT`. -/
theorem divisorT_def (r : ℕ) (a c x q : ℂ) :
    divisorT r a c x q =
      (∑' n : ℕ, c ^ r * q ^ ((n + 1) * r) / (1 - x * c * q ^ (n + 1)) ^ r) -
        ∑' n : ℕ, a ^ r * c ^ r * q ^ (n * r) / (1 - x * a * c * q ^ n) ^ r := rfl

private noncomputable def tSeries (r : ℕ) (w x q : ℂ) : ℂ :=
  ∑' n : ℕ, (w * q ^ n) ^ r / (1 - x * (w * q ^ n)) ^ r

private lemma divisorT_eq_sub_tSeries (r : ℕ) (a c x q : ℂ) :
    divisorT r a c x q = tSeries r (c * q) x q - tSeries r (a * c) x q := by
  dsimp only [divisorT, tSeries]
  refine congrArg₂ (· - ·) (tsum_congr fun n ↦ ?_) (tsum_congr fun n ↦ ?_)
  · rw [mul_assoc c q (q ^ n), ← pow_succ' q n, mul_pow, ← pow_mul, mul_assoc x c]
  · rw [mul_pow, mul_pow, ← pow_mul]; congr 2; ring

private lemma exists_cutoff_ball (w x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ M : ℕ, (‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M < 1 / 2 := by
  have hlim : Tendsto (fun M : ℕ ↦ (‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul
      ((‖x‖ + 1) * ‖w‖)
  exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists

private lemma norm_mul_pow_tail_lt_half {w x q z : ℂ} {M : ℕ} (hq : ‖q‖ < 1)
    (hM : (‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M < 1 / 2) (hz : z ∈ Metric.ball x 1) (n : ℕ) :
    ‖z * (w * q ^ (n + M))‖ < 1 / 2 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz_le : ‖z‖ ≤ ‖x‖ + 1 := by linarith [norm_le_norm_sub_add z x]
  rw [norm_mul, norm_mul, norm_pow, pow_add]
  have hqn : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖z‖ * (‖w‖ * (‖q‖ ^ n * ‖q‖ ^ M)) ≤ ((‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M) * 1 := by
    rw [show ‖z‖ * (‖w‖ * (‖q‖ ^ n * ‖q‖ ^ M)) = (‖z‖ * ‖w‖ * ‖q‖ ^ M) * ‖q‖ ^ n by ring]
    exact mul_le_mul (by gcongr) hqn (by positivity) (by positivity)
  linarith

private lemma one_sub_tail_norm_ge_half {w x q z : ℂ} {M : ℕ} (hq : ‖q‖ < 1)
    (hM : (‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M < 1 / 2) (hz : z ∈ Metric.ball x 1) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ‖1 - z * (w * q ^ (n + M))‖ := by
  have hlt := norm_mul_pow_tail_lt_half hq hM hz n
  have hrev := norm_sub_norm_le (1 : ℂ) (z * (w * q ^ (n + M))); rw [norm_one] at hrev; linarith

private lemma hasDerivAt_tsum_ball {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {x : ℂ} (hu : Summable u)
    (hf : ∀ n : ℕ, DifferentiableOn ℂ (f n) (Metric.ball x 1))
    (hbound : ∀ n : ℕ, ∀ z ∈ Metric.ball x 1, ‖f n z‖ ≤ u n) :
    HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, f n z) (∑' n : ℕ, deriv (f n) x) x := by
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self one_pos
  have h1 := ((Complex.differentiableOn_tsum_of_summable_norm hu hf Metric.isOpen_ball
    hbound).differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt
  rwa [← (Complex.hasSum_deriv_of_summable_norm hu hf Metric.isOpen_ball hbound hx).tsum_eq] at h1

private lemma hasDerivAt_tSeries_term (r : ℕ) {w x : ℂ} (h1 : 1 - x * w ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ w ^ r / (1 - z * w) ^ r)
      ((r : ℂ) * w ^ (r + 1) / (1 - x * w) ^ (r + 1)) x := by
  have hbase : HasDerivAt (fun z : ℂ ↦ 1 - z * w) (-w) x := by
    simpa using ((hasDerivAt_id x).mul_const w).const_sub 1
  have hden : HasDerivAt (fun z : ℂ ↦ (1 - z * w) ^ r)
      ((r : ℂ) * (1 - x * w) ^ (r - 1) * (-w)) x := (hasDerivAt_pow r (1 - x * w)).comp x hbase
  refine ((hasDerivAt_const x (w ^ r)).div hden (pow_ne_zero r h1)).congr_deriv ?_
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel, zero_mul, zero_sub]
    rw [pow_succ w (r + 1), pow_succ (1 - x * w) (r + 1), pow_succ (1 - x * w) r]; field_simp [h1]

private lemma summable_tSeries_tail {r : ℕ} (hr : 1 ≤ r) {w x q : ℂ} {M : ℕ} (hq : ‖q‖ < 1)
    (hM : (‖x‖ + 1) * ‖w‖ * ‖q‖ ^ M < 1 / 2) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ z ∈ Metric.ball x 1,
        ‖(w * q ^ (n + M)) ^ r / (1 - z * (w * q ^ (n + M))) ^ r‖ ≤ u n := by
  have hqr : ‖q‖ ^ r < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  refine ⟨fun n : ℕ ↦ 2 ^ r * ‖w‖ ^ r * (‖q‖ ^ r) ^ n,
    (summable_geometric_of_lt_one (by positivity) hqr).mul_left _, fun n z hz ↦ ?_⟩
  rw [norm_div, norm_pow, norm_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (n + M) r,
    pow_mul, pow_add]
  have hqM : (‖q‖ ^ r) ^ M ≤ 1 := pow_le_one₀ (by positivity) hqr.le
  have hden_ge : (1 / 2 : ℝ) ^ r ≤ ‖1 - z * (w * q ^ (n + M))‖ ^ r :=
    pow_le_pow_left₀ (by norm_num) (one_sub_tail_norm_ge_half hq hM hz n) r
  refine (div_le_div₀ (by positivity) (by gcongr : ‖w‖ ^ r * ((‖q‖ ^ r) ^ n * (‖q‖ ^ r) ^ M) ≤
    ‖w‖ ^ r * ((‖q‖ ^ r) ^ n * 1)) (by positivity) hden_ge).trans_eq ?_
  rw [one_div, inv_pow, div_inv_eq_mul]; ring

private lemma hasDerivAt_tSeries {r : ℕ} (hr : 1 ≤ r) {w x q : ℂ} (hq : ‖q‖ < 1)
    (hw : ∀ n : ℕ, x * (w * q ^ n) ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ tSeries r w z q) ((r : ℂ) * tSeries (r + 1) w x q) x := by
  obtain ⟨M, hM⟩ := exists_cutoff_ball w x hq
  obtain ⟨u, hu, hbound⟩ := summable_tSeries_tail hr hq hM
  obtain ⟨u', hu', hbound'⟩ := summable_tSeries_tail (Nat.le_succ_of_le hr) hq hM
  let term : ℕ → ℂ → ℂ := fun n z ↦ (w * q ^ n) ^ r / (1 - z * (w * q ^ n)) ^ r
  let tail : ℕ → ℂ → ℂ := fun n z ↦ term (n + M) z
  have htail_diff : ∀ n : ℕ, DifferentiableOn ℂ (tail n) (Metric.ball x 1) := fun n z hz ↦
    (hasDerivAt_tSeries_term r (norm_pos_iff.mp (by
      linarith [one_sub_tail_norm_ge_half hq hM hz n]))).differentiableAt.differentiableWithinAt
  have htail_hd : HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, tail n z)
      (∑' n : ℕ, (r : ℂ) * ((w * q ^ (n + M)) ^ (r + 1) / (1 - x * (w * q ^ (n + M))) ^ (r + 1)))
      x := (hasDerivAt_tsum_ball hu htail_diff hbound).congr_deriv (tsum_congr fun n ↦ by
    rw [(hasDerivAt_tSeries_term r (sub_ne_zero.mpr (hw (n + M)).symm)).deriv]; ring)
  have hhead_hd : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.range M, term n z)
      (∑ n ∈ Finset.range M, (r : ℂ) * ((w * q ^ n) ^ (r + 1) / (1 - x * (w * q ^ n)) ^ (r + 1)))
      x := HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_tSeries_term r (sub_ne_zero.mpr (hw n).symm)).congr_deriv (by ring)
  have heq : (fun z : ℂ ↦ tSeries r w z q) =ᶠ[𝓝 x]
      fun z : ℂ ↦ (∑ n ∈ Finset.range M, term n z) + ∑' n : ℕ, tail n z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)] with z hz
    exact (((summable_nat_add_iff M).mp (hu.of_norm_bounded fun n ↦ hbound n z hz) :
      Summable fun n : ℕ ↦ term n z).sum_add_tsum_nat_add M).symm
  have hsum_r1 : Summable fun n : ℕ ↦
      (w * q ^ n) ^ (r + 1) / (1 - x * (w * q ^ n)) ^ (r + 1) :=
    (summable_nat_add_iff M).mp
      (hu'.of_norm_bounded fun n ↦ hbound' n x (Metric.mem_ball_self one_pos))
  refine (hhead_hd.add htail_hd).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [← Finset.mul_sum, tsum_mul_left, ← mul_add, hsum_r1.sum_add_tsum_nat_add M]; rfl

/-- Complex derivative of `divisorT r a c · q`: for $r \ge 1$, $\lVert q \rVert < 1$, and
pole-avoidance $x a c q^n \ne 1$ and $x c q^{n + 1} \ne 1$ for all $n \in \mathbb{N}$,
`HasDerivAt (fun x ↦ divisorT r a c x q) ((r : ℂ) * divisorT (r + 1) a c x q) x`. -/
theorem hasDerivAt_divisorT {r : ℕ} (hr : 1 ≤ r) {a c x q : ℂ} (hq : ‖q‖ < 1)
    (hxac : ∀ n : ℕ, x * a * c * q ^ n ≠ 1) (hxcq : ∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ divisorT r a c z q) ((r : ℂ) * divisorT (r + 1) a c x q) x := by
  rw [show (fun z : ℂ ↦ divisorT r a c z q) =
      fun z ↦ tSeries r (c * q) z q - tSeries r (a * c) z q from
      funext fun z ↦ divisorT_eq_sub_tSeries r a c z q, divisorT_eq_sub_tSeries]
  exact ((hasDerivAt_tSeries hr hq fun n ↦ by simpa [mul_assoc, ← pow_succ' q n] using hxcq n).sub
    (hasDerivAt_tSeries hr hq fun n ↦ by simpa [mul_assoc] using hxac n)).congr_deriv (by ring)

/-- Derivative identity $\frac{d}{dx} T_{r, a, c}(x, q) = r\, T_{r + 1, a, c}(x, q)$ for $r \ge 1$,
$\lVert q \rVert < 1$, and pole-avoidance $x a c q^n \ne 1$, $x c q^{n + 1} \ne 1$. -/
theorem deriv_divisorT {r : ℕ} (hr : 1 ≤ r) {a c x q : ℂ} (hq : ‖q‖ < 1)
    (hxac : ∀ n : ℕ, x * a * c * q ^ n ≠ 1) (hxcq : ∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) :
    deriv (fun z : ℂ ↦ divisorT r a c z q) x = (r : ℂ) * divisorT (r + 1) a c x q :=
  (hasDerivAt_divisorT hr hq hxac hxcq).deriv

/-! ### Rational derivative-ratio polynomials $N_i$ -/

/-- Explicit rational multivariate polynomial $N_i(x_1, \dots, x_i) \in \mathbb{Q}[x_1, \dots, x_i]$
given by evaluating the complete exponential Bell polynomial $Y_i$ at $u_k = (k - 1)!\, x_k$. -/
noncomputable def derivRatioPoly (i : ℕ) : MvPolynomial (Fin i) ℚ :=
  completeBellPoly i fun k ↦
    if h : 1 ≤ k ∧ k ≤ i then
      ((k - 1).factorial : MvPolynomial (Fin i) ℚ) * MvPolynomial.X ⟨k - 1, by omega⟩
    else 0

/-- At $i = 1$, $N_1(x_1) = x_1$. -/
theorem derivRatioPoly_one : derivRatioPoly 1 = MvPolynomial.X 0 := by
  simp [derivRatioPoly]

/-- At $i = 2$, $N_2(x_1, x_2) = x_1^2 + x_2$. -/
theorem derivRatioPoly_two : derivRatioPoly 2 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 := by
  rw [derivRatioPoly, completeBellPoly_two]; simp

private lemma totalDegree_sum_le_of_forall_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℚ) (n : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_completeBellPoly_le {σ : Type*} {u : ℕ → MvPolynomial σ ℚ}
    (hu : ∀ k : ℕ, (u k).totalDegree ≤ 1) :
    ∀ m : ℕ, (completeBellPoly m u).totalDegree ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [completeBellPoly_succ]; refine totalDegree_sum_le_of_forall_le _ _ (m + 1) fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hC : (m.choose k : MvPolynomial σ ℚ).totalDegree = 0 := by
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C]
    have h1 := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hC.le (hu (k + 1)))
    have h2 := (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add h1 (totalDegree_completeBellPoly_le hu (m - k)))
    omega

private lemma natDegree_aeval_single_le {σ : Type*} [DecidableEq σ] (s₀ : σ)
    (p : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval (fun j : σ ↦ if j = s₀ then (Polynomial.X : Polynomial ℚ) else 0)
      p).natDegree ≤ p.totalDegree := by
  let f : σ → Polynomial ℚ := fun j ↦ if j = s₀ then Polynomial.X else 0
  rw [show MvPolynomial.aeval f p =
      ∑ d ∈ p.support, Polynomial.C (p.coeff d) * ∏ j ∈ d.support, f j ^ d j by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun d _ ↦ by
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      simp only [Finsupp.prod, Polynomial.smul_eq_C_mul, mul_one]]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  have hprod : (∏ j ∈ d.support, f j ^ d j).natDegree ≤ d.sum fun _ e ↦ e :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      Polynomial.natDegree_pow_le.trans (by dsimp only [f]; split_ifs <;> simp))
  exact (Polynomial.natDegree_mul_le.trans (by simpa using hprod)).trans
    (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hd)

private lemma completeBellPoly_coeff_X_pow_self (c : ℕ → ℚ) :
    ∀ m : ℕ,
      (completeBellPoly m fun k ↦ Polynomial.C (c k) * Polynomial.X).coeff m = c 1 ^ m ∧
      (completeBellPoly m fun k ↦ Polynomial.C (c k) * Polynomial.X).natDegree ≤ m
  | 0 => by simp
  | m + 1 => by
    let u : ℕ → Polynomial ℚ := fun k ↦ Polynomial.C (c k) * Polynomial.X
    have hterm_deg : ∀ k ≤ m,
        ((m.choose k : Polynomial ℚ) * u (k + 1) * completeBellPoly (m - k) u).natDegree ≤
          1 + (m - k) := fun k _ ↦ by
      have hch : (m.choose k : Polynomial ℚ).natDegree = 0 := by
        rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
      have hu1 : (u (k + 1)).natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
      have hih : (completeBellPoly (m - k) u).natDegree ≤ m - k :=
        (completeBellPoly_coeff_X_pow_self c (m - k)).2
      have h1 := Polynomial.natDegree_mul_le (p := (m.choose k : Polynomial ℚ) * u (k + 1))
        (q := completeBellPoly (m - k) u)
      have h2 := Polynomial.natDegree_mul_le (p := (m.choose k : Polynomial ℚ)) (q := u (k + 1))
      omega
    refine ⟨?_, ?_⟩
    · rw [completeBellPoly_succ, Finset.sum_range_succ', Polynomial.coeff_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun k hk ↦
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm_deg (k + 1)
            (by have := Finset.mem_range.mp hk; omega)).trans_lt
            (by have := Finset.mem_range.mp hk; omega)),
        zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, (completeBellPoly_coeff_X_pow_self c m).1,
        pow_succ']
    · rw [completeBellPoly_succ]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (hterm_deg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans (by omega)

/-- Exact total degree of `derivRatioPoly`: $(N_i).\mathrm{totalDegree} = i$ for every $i \in
\mathbb{N}$. -/
theorem derivRatioPoly_totalDegree (i : ℕ) : (derivRatioPoly i).totalDegree = i := by
  apply le_antisymm
  · refine totalDegree_completeBellPoly_le (fun k ↦ ?_) i
    split_ifs with h
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · simp
  · cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      let z₀ : Fin (i + 1) := ⟨0, Nat.succ_pos i⟩
      let evalX : MvPolynomial (Fin (i + 1)) ℚ →ₐ[ℚ] Polynomial ℚ :=
        MvPolynomial.aeval fun j : Fin (i + 1) ↦ if j = z₀ then Polynomial.X else 0
      have hevalX : evalX (derivRatioPoly (i + 1)) =
          completeBellPoly (i + 1) fun k ↦ Polynomial.C (if k = 1 then (1 : ℚ) else 0) *
            Polynomial.X := by
        change evalX.toRingHom (derivRatioPoly (i + 1)) = _
        rw [derivRatioPoly, map_completeBellPoly evalX.toRingHom]
        refine completeBellPoly_congr fun k hk1 hki ↦ ?_
        have hcond : 1 ≤ k ∧ k ≤ i + 1 := ⟨hk1, hki⟩
        simp only [hcond, and_self, ↓reduceDIte, map_mul, map_natCast, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, evalX, MvPolynomial.aeval_X]
        by_cases hk : k = 1
        · subst hk; simp [z₀]
        · have hne : (⟨k - 1, by omega⟩ : Fin (i + 1)) ≠ z₀ :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [z₀] at this; omega
          simp [hk, hne]
      exact (Polynomial.le_natDegree_of_ne_zero (by
        rw [hevalX, (completeBellPoly_coeff_X_pow_self _ (i + 1)).1]; simp)).trans
        (natDegree_aeval_single_le z₀ (derivRatioPoly (i + 1)))

private lemma hasDerivAt_qPochhammerInf_tail {w x q : ℂ} (hq : ‖q‖ < 1)
    (hwx : (‖x‖ + 1) * ‖w‖ < 1 / 2) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * w) q)
      (-TauCeti.qPochhammerInf (x * w) q * tSeries 1 w x q) x := by
  let g : ℕ → ℂ → ℂ := fun k z ↦
    w ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1))) * z ^ (k + 1)
  let g' : ℕ → ℂ → ℂ := fun k z ↦ w ^ (k + 1) / (1 - q ^ (k + 1)) * z ^ k
  have hzw : ∀ z ∈ Metric.ball x 1, ‖z * w‖ < 1 / 2 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [norm_le_norm_sub_add z x] : ‖z‖ ≤ ‖x‖ + 1)
      (norm_nonneg w)).trans_lt hwx
  have hg_diff : ∀ k : ℕ, DifferentiableOn ℂ (g k) (Metric.ball x 1) := fun k ↦
    ((differentiable_pow (k + 1)).const_mul _).differentiableOn
  have hu : Summable fun k : ℕ ↦ (1 - ‖q‖)⁻¹ * (1 / 2 : ℝ) ^ (k + 1) :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 : ℝ)).mul_left (1 - ‖q‖)⁻¹).congr fun k ↦ by rw [pow_succ']
  have hg_bound : ∀ k : ℕ, ∀ z ∈ Metric.ball x 1,
      ‖g k z‖ ≤ (1 - ‖q‖)⁻¹ * (1 / 2 : ℝ) ^ (k + 1) := fun k z hz ↦ by
    have h1q : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (k + 1)); rw [norm_one, norm_pow] at hrev
      linarith [show ‖q‖ ^ (k + 1) ≤ ‖q‖ from pow_le_of_le_one (norm_nonneg q) hq.le (by omega)]
    have hden : 1 - ‖q‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖1 - q ^ (k + 1)‖ := by
      simpa only [one_mul] using mul_le_mul (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ _) h1q
        (sub_pos.mpr hq).le (by positivity)
    dsimp only [g]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
    calc ‖w‖ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * ‖1 - q ^ (k + 1)‖)⁻¹ * ‖z‖ ^ (k + 1)
        ≤ ‖w‖ ^ (k + 1) * (1 - ‖q‖)⁻¹ * ‖z‖ ^ (k + 1) := by gcongr
      _ = (1 - ‖q‖)⁻¹ * ‖z * w‖ ^ (k + 1) := by rw [norm_mul, mul_pow]; ring
      _ ≤ (1 - ‖q‖)⁻¹ * (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hzw z hz).le _)
            (inv_nonneg.mpr (sub_pos.mpr hq).le)
  have hG_hd : HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, g k z) (∑' k : ℕ, g' k x) x :=
    (hasDerivAt_tsum_ball hu hg_diff hg_bound).congr_deriv (tsum_congr fun k ↦
      (((hasDerivAt_pow (k + 1) x).const_mul _).congr_deriv (by
        dsimp only [g']; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)])).deriv)
  have heq : (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * w) q) =ᶠ[𝓝 x]
      fun z : ℂ ↦ Complex.exp (-∑' k : ℕ, g k z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)] with z hz
    rw [QCalculus.qPochhammerInf_eq_exp_neg_tsum hq ((hzw z hz).trans (by norm_num))]
    congr 2; exact tsum_congr fun k ↦ by dsimp only [g]; rw [mul_pow]; ring
  have hswap : (∑' k : ℕ, g' k x) = tSeries 1 w x q := by
    let K : ℕ → ℕ → ℂ := fun k n ↦ w ^ (k + 1) * x ^ k * (q ^ (k + 1)) ^ n
    have hxw : ‖x * w‖ < 1 / 2 := hzw x (Metric.mem_ball_self one_pos)
    have hK_sum : Summable (Function.uncurry K) := by
      have h1 : Summable fun k : ℕ ↦ ‖w‖ * (1 / 2 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ‖w‖
      have h2 : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
      refine (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_norm_bounded
        fun p ↦ ?_
      dsimp only [Function.uncurry, K]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, ← pow_mul, pow_succ',
        mul_assoc ‖w‖]
      have hqp : ‖q‖ ^ ((p.1 + 1) * p.2) ≤ ‖q‖ ^ p.2 := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity)
          (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero p.1)) p.2
      have hxwk : ‖w‖ ^ p.1 * ‖x‖ ^ p.1 ≤ (1 / 2 : ℝ) ^ p.1 := by
        rw [← mul_pow, mul_comm ‖w‖, ← norm_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hxw.le p.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxwk (norm_nonneg w)) hqp
        (by positivity) (by positivity)
    have hrow : ∀ k : ℕ, (∑' n : ℕ, K k n) = g' k x := fun k ↦ by
      have hqk : ‖q ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
      dsimp only [K, g']
      rw [tsum_mul_left, (hasSum_geometric_of_norm_lt_one hqk).tsum_eq, div_eq_mul_inv]; ring
    have hcol : ∀ n : ℕ, (∑' k : ℕ, K k n) = (w * q ^ n) ^ 1 / (1 - x * (w * q ^ n)) ^ 1 :=
      fun n ↦ by
        have hlt : ‖x * (w * q ^ n)‖ < 1 := by
          rw [← mul_assoc]
          exact ((norm_mul_pow_le_of_norm_lt_one hq n).trans_lt hxw).trans (by norm_num)
        rw [pow_one, pow_one, div_eq_mul_inv,
          ← ((hasSum_geometric_of_norm_lt_one hlt).mul_left (w * q ^ n)).tsum_eq]
        exact tsum_congr fun k ↦ by
          dsimp only [K]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) n, pow_succ' w k,
            mul_add n k 1, mul_one, pow_add q (n * k) n]; ring
    rw [← tsum_congr hrow, ← hK_sum.tsum_comm, tsum_congr hcol, tSeries]
  refine ((Complex.hasDerivAt_exp _).comp x hG_hd.neg).congr_of_eventuallyEq heq |>.congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [← heq.eq_of_nhds, hswap]; ring

private lemma hasDerivAt_qPochhammer_mul (w x q : ℂ) :
    ∀ M : ℕ, (∀ n < M, x * (w * q ^ n) ≠ 1) →
      HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammer (z * w) q M)
        (-TauCeti.qPochhammer (x * w) q M *
          ∑ n ∈ Finset.range M, (w * q ^ n) / (1 - x * (w * q ^ n))) x
  | 0, _ => by simpa using hasDerivAt_const x (1 : ℂ)
  | M + 1, hw => by
    have ih := hasDerivAt_qPochhammer_mul w x q M (fun n hn ↦ hw n (Nat.lt_succ_of_lt hn))
    have hstep : HasDerivAt (fun z : ℂ ↦ 1 - z * (w * q ^ M)) (-(w * q ^ M)) x := by
      simpa using ((hasDerivAt_id x).mul_const (w * q ^ M)).const_sub 1
    rw [show (fun z : ℂ ↦ TauCeti.qPochhammer (z * w) q (M + 1)) =
        fun z ↦ TauCeti.qPochhammer (z * w) q M * (1 - z * (w * q ^ M)) from
        funext fun z ↦ by rw [TauCeti.qPochhammer_succ, mul_assoc z w]]
    refine (ih.mul hstep).congr_deriv ?_
    have h1x : 1 - x * (w * q ^ M) ≠ 0 := sub_ne_zero.mpr (hw M (Nat.lt_succ_self M)).symm
    rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, mul_assoc x w (q ^ M)]
    have hc : TauCeti.qPochhammer (x * w) q M * (1 - x * (w * q ^ M)) *
        (w * q ^ M / (1 - x * (w * q ^ M))) = TauCeti.qPochhammer (x * w) q M * (w * q ^ M) := by
      rw [mul_assoc, mul_div_cancel₀ _ h1x]
    linear_combination hc

private lemma hasDerivAt_qPochhammerInf_mul {w x q : ℂ} (hq : ‖q‖ < 1)
    (hw : ∀ n : ℕ, x * (w * q ^ n) ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * w) q)
      (-TauCeti.qPochhammerInf (x * w) q * tSeries 1 w x q) x := by
  obtain ⟨M, hM⟩ := exists_cutoff_ball w x hq
  have hM' : (‖x‖ + 1) * ‖w * q ^ M‖ < 1 / 2 := by rw [norm_mul, norm_pow, ← mul_assoc]; exact hM
  rw [show (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * w) q) =
      fun z ↦ TauCeti.qPochhammer (z * w) q M * TauCeti.qPochhammerInf (z * (w * q ^ M)) q from
      funext fun z ↦ by rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (z * w) M, mul_assoc z w]]
  refine ((hasDerivAt_qPochhammer_mul w x q M fun n _ ↦ hw n).mul
    (hasDerivAt_qPochhammerInf_tail (w := w * q ^ M) hq hM')).congr_deriv ?_
  obtain ⟨u, hu, hbound⟩ := summable_tSeries_tail (r := 1) le_rfl hq hM
  have hs_all : Summable fun n : ℕ ↦ (w * q ^ n) ^ 1 / (1 - x * (w * q ^ n)) ^ 1 :=
    (summable_nat_add_iff M).mp
      (hu.of_norm_bounded fun n ↦ hbound n x (Metric.mem_ball_self one_pos))
  have ht_split : tSeries 1 w x q =
      (∑ n ∈ Finset.range M, (w * q ^ n) / (1 - x * (w * q ^ n))) + tSeries 1 (w * q ^ M) x q := by
    dsimp only [tSeries]; rw [← hs_all.sum_add_tsum_nat_add M]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by simp) (tsum_congr fun n ↦ by
      rw [pow_one, pow_one, pow_one, pow_one, mul_assoc w (q ^ M), ← pow_add, add_comm M n])
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (x * w) M, mul_assoc x w (q ^ M), ht_split]; ring

private lemma isOpen_poleAvoid_one (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    IsOpen {z : ℂ | ∀ n : ℕ, z * (w * q ^ n) ≠ 1} := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨M, hM⟩ := exists_cutoff_ball w x hq
  have hopen : IsOpen (Metric.ball x 1 ∩ ⋂ n ∈ Finset.range M, {z : ℂ | z * (w * q ^ n) ≠ 1}) :=
    Metric.isOpen_ball.inter
      (isOpen_biInter_finset fun n _ ↦ isOpen_ne.preimage (continuous_id.mul continuous_const))
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen x
    ⟨Metric.mem_ball_self one_pos, Set.mem_iInter₂.mpr fun n _ ↦ hx n⟩
  refine ⟨ε, hε, fun z hz n ↦ ?_⟩
  obtain ⟨hz1, hz_fin⟩ := hsub hz
  by_cases hn : n < M
  · exact Set.mem_iInter₂.mp hz_fin n (Finset.mem_range.mpr hn)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show M ≤ n by omega)
    intro h; have hlt := norm_mul_pow_tail_lt_half hq hM hz1 k; rw [h, norm_one] at hlt; linarith

private lemma isOpen_poleAvoid {a c q : ℂ} (hq : ‖q‖ < 1) :
    IsOpen {z : ℂ | (∀ n : ℕ, z * a * c * q ^ n ≠ 1) ∧ (∀ n : ℕ, z * c * q ^ (n + 1) ≠ 1)} := by
  rw [show {z : ℂ | (∀ n : ℕ, z * a * c * q ^ n ≠ 1) ∧ (∀ n : ℕ, z * c * q ^ (n + 1) ≠ 1)} =
      {z : ℂ | ∀ n : ℕ, z * (a * c * q ^ n) ≠ 1} ∩ {z : ℂ | ∀ n : ℕ, z * (c * q * q ^ n) ≠ 1} by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun n ↦ by simpa [mul_assoc] using h1 n,
      fun n ↦ by simpa [mul_assoc, ← pow_succ' q n] using h2 n⟩]
  exact (isOpen_poleAvoid_one (a * c) hq).inter (isOpen_poleAvoid_one (c * q) hq)

private lemma hasDerivAt_qPochhammerInf_div {a c x q : ℂ} (hq : ‖q‖ < 1)
    (hxac : ∀ n : ℕ, x * a * c * q ^ n ≠ 1) (hxcq : ∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) :
    HasDerivAt
      (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q / TauCeti.qPochhammerInf (z * c * q) q)
      (TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q *
        divisorT 1 a c x q) x := by
  have h1 : ∀ n : ℕ, x * (a * c * q ^ n) ≠ 1 := fun n ↦ by simpa [mul_assoc] using hxac n
  have h2 : ∀ n : ℕ, x * (c * q * q ^ n) ≠ 1 := fun n ↦ by
    simpa [mul_assoc, ← pow_succ' q n] using hxcq n
  have hden_ne : TauCeti.qPochhammerInf (x * (c * q)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun n ↦ by simpa [mul_assoc] using h2 n
  rw [show (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q /
        TauCeti.qPochhammerInf (z * c * q) q) =
      fun z ↦ TauCeti.qPochhammerInf (z * (a * c)) q / TauCeti.qPochhammerInf (z * (c * q)) q from
      funext fun _ ↦ by simp only [mul_assoc]]
  refine ((hasDerivAt_qPochhammerInf_mul hq h1).div
    (hasDerivAt_qPochhammerInf_mul hq h2) hden_ne).congr_deriv ?_
  rw [divisorT_eq_sub_tSeries, mul_assoc x a c, mul_assoc x c q]; field_simp [hden_ne]; ring

private lemma iteratedDeriv_divisorT_one {a c q : ℂ} (hq : ‖q‖ < 1) :
    ∀ (k : ℕ) {x : ℂ}, (∀ n : ℕ, x * a * c * q ^ n ≠ 1) →
      (∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) →
      iteratedDeriv k (fun z : ℂ ↦ divisorT 1 a c z q) x =
        (k.factorial : ℂ) * divisorT (k + 1) a c x q
  | 0, _, _, _ => by simp
  | k + 1, x, hxac, hxcq => by
    have hev : iteratedDeriv k (fun z : ℂ ↦ divisorT 1 a c z q) =ᶠ[𝓝 x]
        fun z : ℂ ↦ (k.factorial : ℂ) * divisorT (k + 1) a c z q := by
      filter_upwards [(isOpen_poleAvoid hq).mem_nhds ⟨hxac, hxcq⟩] with z hz
      exact iteratedDeriv_divisorT_one hq k hz.1 hz.2
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_divisorT (Nat.succ_pos k) hq hxac hxcq).const_mul (k.factorial : ℂ)).deriv,
      Nat.factorial_succ, Nat.cast_mul]; ring

/-- Explicit rational-polynomial formula for the $i$-th derivative of
$(x a c; q)_\infty / (x c q; q)_\infty$: for every $i \in \mathbb{N}$, $\lVert q \rVert < 1$,
and pole-avoidance $x a c q^n \ne 1$, $x c q^{n + 1} \ne 1$,
$$\frac{d^i}{dx^i}\left[\frac{(x a c; q)_\infty}{(x c q; q)_\infty}\right]
  = \frac{(x a c; q)_\infty}{(x c q; q)_\infty}
    N_i\bigl(T_{1, a, c}(x, q), \dots, T_{i, a, c}(x, q)\bigr).$$ -/
theorem iteratedDeriv_qPochhammerInf_div_eq_mul_eval_derivRatioPoly (i : ℕ) {a c x q : ℂ}
    (hq : ‖q‖ < 1)
    (hxac : ∀ n : ℕ, x * a * c * q ^ n ≠ 1) (hxcq : ∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) :
    iteratedDeriv i
        (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q / TauCeti.qPochhammerInf (z * c * q) q)
        x =
      TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q *
        MvPolynomial.aeval (fun j : Fin i ↦ divisorT (j.1 + 1) a c x q) (derivRatioPoly i) := by
  let U : Set ℂ :=
    {z : ℂ | (∀ n : ℕ, z * a * c * q ^ n ≠ 1) ∧ (∀ n : ℕ, z * c * q ^ (n + 1) ≠ 1)}
  let F : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammerInf (z * a * c) q / TauCeti.qPochhammerInf (z * c * q) q
  have hU : IsOpen U := isOpen_poleAvoid hq
  have hF_d : DifferentiableOn ℂ F U := fun z hz ↦
    (hasDerivAt_qPochhammerInf_div hq hz.1 hz.2).differentiableAt.differentiableWithinAt
  have hT1_d : DifferentiableOn ℂ (fun z ↦ divisorT 1 a c z q) U := fun z hz ↦
    (hasDerivAt_divisorT le_rfl hq hz.1 hz.2).differentiableAt.differentiableWithinAt
  have hF_cd : ContDiffOn ℂ ⊤ F U := (hF_d.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn
  have hT1_cd : ContDiffOn ℂ ⊤ (fun z ↦ divisorT 1 a c z q) U :=
    (hT1_d.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn
  have hbell : ∀ m : ℕ, ∀ z ∈ U, iteratedDeriv m F z = F z * completeBellPoly m (fun k ↦
      if 1 ≤ k then ((k - 1).factorial : ℂ) * divisorT k a c z q else 0) := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro z hz; cases m with
      | zero => simp
      | succ m =>
        have hderiv_ev : deriv F =ᶠ[𝓝 z] fun w ↦ divisorT 1 a c w q * F w := by
          filter_upwards [hU.mem_nhds hz] with w hw
          rw [(hasDerivAt_qPochhammerInf_div hq hw.1 hw.2).deriv, mul_comm]
        rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
          iteratedDeriv_fun_mul ((hT1_cd.contDiffAt (hU.mem_nhds hz)).of_le (by simp))
            ((hF_cd.contDiffAt (hU.mem_nhds hz)).of_le (by simp)),
          completeBellPoly_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [iteratedDeriv_divisorT_one hq k hz.1 hz.2, ih (m - k) (by omega) z hz]
        simp only [show 1 ≤ k + 1 from Nat.succ_pos k, ↓reduceIte, Nat.add_sub_cancel]; ring
  rw [hbell i x ⟨hxac, hxcq⟩]; congr 1
  change _ = (MvPolynomial.aeval (fun j : Fin i ↦ divisorT (j.1 + 1) a c x q)).toRingHom
    (derivRatioPoly i)
  rw [derivRatioPoly, map_completeBellPoly]
  refine completeBellPoly_congr fun k hk1 hki ↦ ?_
  have hcond : 1 ≤ k ∧ k ≤ i := ⟨hk1, hki⟩
  simp only [hk1, ↓reduceIte, hcond, and_self, ↓reduceDIte, map_mul, map_natCast,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Nat.sub_add_cancel hk1]

/-- Existential form of the iterated-derivative polynomial theorem: for every $i \in \mathbb{N}$
and $\lVert q \rVert < 1$, there exists a rational polynomial
$N_i \in \mathbb{Q}[x_1, \dots, x_i]$ of total degree $i$ expressing
$\frac{d^i}{dx^i}\bigl[(x a c; q)_\infty / (x c q; q)_\infty\bigr]$ in terms of
$T_{1, a, c}(x, q), \dots, T_{i, a, c}(x, q)$. -/
theorem exists_poly_iteratedDeriv_qPochhammerInf_div (i : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ N : MvPolynomial (Fin i) ℚ, N.totalDegree = i ∧
      ∀ (a c x : ℂ), (∀ n : ℕ, x * a * c * q ^ n ≠ 1) →
        (∀ n : ℕ, x * c * q ^ (n + 1) ≠ 1) →
        iteratedDeriv i
            (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q /
              TauCeti.qPochhammerInf (z * c * q) q) x =
          TauCeti.qPochhammerInf (x * a * c) q / TauCeti.qPochhammerInf (x * c * q) q *
            MvPolynomial.aeval (fun j : Fin i ↦ divisorT (j.1 + 1) a c x q) N :=
  ⟨derivRatioPoly i, derivRatioPoly_totalDegree i, fun _ _ _ hxac hxcq ↦
    iteratedDeriv_qPochhammerInf_div_eq_mul_eval_derivRatioPoly i hq hxac hxcq⟩

/-! ### Stirling coefficients $Q_{h, r}$ and polylogarithm expansion of $T_{r, a, c}(1, q)$ -/

/-- Explicit rational Stirling coefficients
$$Q_{h, r} = \sum_{j = 0}^{r - h - 1} \frac{(-1)^{r + h - 1}}{(r - j - 1)!}
  \binom{r - 1}{j} s(r - j - 1, h).$$ -/
def guptaKumarQ (h r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (r - h),
    ((-1 : ℚ) ^ (r + h - 1) / ((r - j - 1).factorial : ℚ)) *
      ((r - 1).choose j : ℚ) * (Nat.signedStirlingFirst (r - j - 1) h : ℚ)

/-- Definitional expansion of `guptaKumarQ`. -/
theorem guptaKumarQ_def (h r : ℕ) :
    guptaKumarQ h r =
      ∑ j ∈ Finset.range (r - h),
        ((-1 : ℚ) ^ (r + h - 1) / ((r - j - 1).factorial : ℚ)) *
          ((r - 1).choose j : ℚ) * (Nat.signedStirlingFirst (r - j - 1) h : ℚ) := rfl

/-- Base evaluation $Q_{0, 1} = 1$. -/
@[simp, grind =]
theorem guptaKumarQ_zero_one : guptaKumarQ 0 1 = 1 := by
  simp [guptaKumarQ]

private lemma polylog_neg_natCast (h : ℕ) (z : ℂ) :
    Complex.polylog (-(h : ℂ)) z = ∑' m : ℕ, ((m + 1 : ℂ) ^ h) * z ^ (m + 1) := by
  rw [Complex.polylog_def]
  exact tsum_congr fun m ↦ by rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul, mul_comm]

private lemma ascPochhammer_eval_eq_neg_descPochhammer (u : ℂ) :
    ∀ d : ℕ, (ascPochhammer ℂ d).eval u = (-1 : ℂ) ^ d * (descPochhammer ℂ d).eval (-u)
  | 0 => by simp
  | d + 1 => by
    rw [ascPochhammer_succ_eval, descPochhammer_succ_eval,
      ascPochhammer_eval_eq_neg_descPochhammer u d, pow_succ]; ring

private lemma ascPochhammer_eval_nat_eq_descFactorial (m : ℕ) :
    ∀ d : ℕ, (ascPochhammer ℂ d).eval ((m + 1 : ℕ) : ℂ) = (((d + m).descFactorial d : ℕ) : ℂ)
  | 0 => by simp
  | d + 1 => by
    rw [ascPochhammer_succ_eval, ascPochhammer_eval_nat_eq_descFactorial m d,
      show (d + 1 + m).descFactorial (d + 1) = (d + m + 1) * (d + m).descFactorial d by
        rw [show d + 1 + m = (d + m) + 1 by omega, Nat.succ_descFactorial_succ],
      Nat.cast_mul]; push_cast; ring

private lemma ringChoose_add_nat_eq_sum_signedStirlingFirst (d m : ℕ) :
    Ring.choose (((d + 1 : ℕ) : ℂ) + (m : ℂ) - 1) m =
      ((-1 : ℂ) ^ d / (d.factorial : ℂ)) *
        ∑ h ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ h * (Nat.signedStirlingFirst d h : ℂ) * ((m + 1 : ℂ) ^ h) := by
  rw [show ((d + 1 : ℕ) : ℂ) + (m : ℂ) - 1 = ((d + m : ℕ) : ℂ) by push_cast; ring,
    Ring.choose_natCast, add_comm d m, Nat.choose_symm_add, add_comm m d]
  have hdf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hmul : (d.factorial : ℂ) * (((d + m).choose d : ℕ) : ℂ) =
      (((d + m).descFactorial d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (d + m) d).symm
  rw [show (((d + m).choose d : ℕ) : ℂ) =
      (ascPochhammer ℂ d).eval ((m + 1 : ℕ) : ℂ) / (d.factorial : ℂ) by
      rw [ascPochhammer_eval_nat_eq_descFactorial, ← hmul, mul_div_cancel_left₀ _ hdf],
    ascPochhammer_eval_eq_neg_descPochhammer, descPochhammer_eq_sum_C_signedStirlingFirst,
    Polynomial.eval_finsetSum, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show (-((m + 1 : ℕ) : ℂ)) = (-1 : ℂ) * (m + 1 : ℂ) by push_cast; ring, mul_pow]; ring

/-- Polylogarithm expansion of $x^r / (1 - x)^r$ on the open unit disk: for $r \ge 1$ and
$\lVert x \rVert < 1$,
$$\frac{x^r}{(1 - x)^r} = \sum_{h = 0}^{r - 1} Q_{h, r}\, \mathrm{Li}_{-h}(x).$$ -/
theorem pow_div_one_sub_pow_eq_sum_guptaKumarQ_polylog {r : ℕ} (hr : 1 ≤ r) {x : ℂ}
    (hx : ‖x‖ < 1) :
    x ^ r / (1 - x) ^ r =
      ∑ h ∈ Finset.range r, (guptaKumarQ h r : ℂ) * Complex.polylog (-(h : ℂ)) x := by
  have h1x : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ norm_one (α := ℂ)]
  have hbinom : x ^ r / (1 - x) ^ r =
      ∑ j ∈ Finset.range r, ((r - 1).choose j : ℂ) * (-1 : ℂ) ^ j * (x / (1 - x) ^ (r - j)) := by
    have hpow := add_pow (-(1 - x)) (1 : ℂ) (r - 1)
    rw [show -(1 - x) + 1 = x by ring, Nat.sub_add_cancel hr] at hpow
    rw [show x ^ r = x * x ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr], hpow,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
      show (1 - x) ^ r = (1 - x) ^ j * (1 - x) ^ (r - j) by
        rw [← pow_add, Nat.add_sub_of_le hjr.le]]
    field_simp [pow_ne_zero j h1x, pow_ne_zero (r - j) h1x]
  have hterm : ∀ j ∈ Finset.range r, x / (1 - x) ^ (r - j) =
      ∑ h ∈ Finset.range (r - j), ((-1 : ℂ) ^ (r - j - 1) / ((r - j - 1).factorial : ℂ)) *
        (-1 : ℂ) ^ h * (Nat.signedStirlingFirst (r - j - 1) h : ℂ) *
        Complex.polylog (-(h : ℂ)) x := fun j hj ↦ by
    have hjr : j < r := Finset.mem_range.mp hj
    set d : ℕ := r - j - 1
    have hhs := (hasSum_ringChoose_mul_pow ((d + 1 : ℕ) : ℂ) hx).mul_left x
    rw [Complex.cpow_natCast, mul_one_div] at hhs
    rw [show r - j = d + 1 by omega, ← hhs.tsum_eq,
      show (fun m : ℕ ↦ x * (Ring.choose (((d + 1 : ℕ) : ℂ) + (m : ℂ) - 1) m * x ^ m)) =
        fun m : ℕ ↦ ∑ h ∈ Finset.range (d + 1),
          (((-1 : ℂ) ^ d / (d.factorial : ℂ)) * (-1 : ℂ) ^ h *
            (Nat.signedStirlingFirst d h : ℂ)) * (((m + 1 : ℂ) ^ h) * x ^ (m + 1)) from
        funext fun m ↦ by
          rw [ringChoose_add_nat_eq_sum_signedStirlingFirst d m, Finset.mul_sum, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ ↦ by rw [pow_succ']; ring,
      Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun h _ ↦ by rw [tsum_mul_left, polylog_neg_natCast]
    · exact fun h _ ↦ ((Complex.summable_polylog_term (-(h : ℂ)) hx).congr fun m ↦ by
        rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul, mul_comm]).mul_left _
  rw [hbinom, show (∑ j ∈ Finset.range r,
      ((r - 1).choose j : ℂ) * (-1 : ℂ) ^ j * (x / (1 - x) ^ (r - j))) =
      ∑ j ∈ Finset.range r, ∑ h ∈ Finset.range r,
        if h < r - j then (((-1 : ℂ) ^ (r + h - 1) / ((r - j - 1).factorial : ℂ)) *
          ((r - 1).choose j : ℂ) * (Nat.signedStirlingFirst (r - j - 1) h : ℂ)) *
          Complex.polylog (-(h : ℂ)) x else 0 from Finset.sum_congr rfl fun j hj ↦ by
      have hjr : j < r := Finset.mem_range.mp hj
      rw [hterm j hj, Finset.mul_sum,
        ← Finset.sum_filter (p := fun h ↦ h < r - j) (s := Finset.range r),
        show (Finset.range r).filter (fun h ↦ h < r - j) = Finset.range (r - j) by
          ext h; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r - j - 1) * (-1 : ℂ) ^ h = (-1 : ℂ) ^ (r + h - 1) :=
        by rw [← pow_add, ← pow_add, show j + (r - j - 1) + h = r + h - 1 by omega]
      rw [← hsign]; ring, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hhr : h < r := Finset.mem_range.mp hh
  rw [← Finset.sum_filter, show (Finset.range r).filter (fun j ↦ h < r - j) = Finset.range (r - h)
    by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    ← Finset.sum_mul, guptaKumarQ_def]; push_cast; rfl

private lemma summable_double_polylog_mul_pow_succ (h : ℕ) {c q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    Summable (Function.uncurry fun n m : ℕ ↦ ((m + 1 : ℂ) ^ h) * (c * q ^ (n + 1)) ^ (m + 1)) := by
  have hq_sum : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hcq_r : ‖(‖c * q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hm_sum : Summable fun m : ℕ ↦ ((m + 1 : ℝ) ^ h) * ‖c * q‖ ^ (m + 1) := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (summable_pow_mul_geometric_of_norm_lt_one h hcq_r).comp_injective Nat.succ_injective
  have hprod := hq_sum.mul_of_nonneg hm_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.of_norm_bounded fun p ↦ ?_
  dsimp only [Function.uncurry]
  rw [show c * q ^ (p.1 + 1) = (c * q) * q ^ p.1 by rw [pow_succ']; ring, mul_pow, ← mul_assoc,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, ← pow_mul,
    show ((p.2 + 1 : ℂ)) = ((p.2 + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm _ (‖q‖ ^ _)]
  have hqp : ‖q‖ ^ (p.1 * (p.2 + 1)) ≤ ‖q‖ ^ p.1 := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero p.2)) p.1
  exact mul_le_mul_of_nonneg_right hqp (by positivity)

private lemma summable_and_tsum_polylog_mul_pow_succ (h : ℕ) {c q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    Summable (fun n : ℕ ↦ Complex.polylog (-(h : ℂ)) (c * q ^ (n + 1))) ∧
    (∑' n : ℕ, Complex.polylog (-(h : ℂ)) (c * q ^ (n + 1))) = divisorS h c q := by
  have hK := summable_double_polylog_mul_pow_succ h hq hcq
  have hrow : ∀ n : ℕ, (∑' m : ℕ, ((m + 1 : ℂ) ^ h) * (c * q ^ (n + 1)) ^ (m + 1)) =
      Complex.polylog (-(h : ℂ)) (c * q ^ (n + 1)) := fun n ↦ (polylog_neg_natCast h _).symm
  have hcol : ∀ m : ℕ, (∑' n : ℕ, ((m + 1 : ℂ) ^ h) * (c * q ^ (n + 1)) ^ (m + 1)) =
      ((m + 1 : ℂ) ^ h) * c ^ (m + 1) * q ^ (m + 1) / (1 - q ^ (m + 1)) := fun m ↦ by
    have hqm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    rw [div_eq_mul_inv, ← ((hasSum_geometric_of_norm_lt_one hqm).mul_left
      (((m + 1 : ℂ) ^ h) * c ^ (m + 1) * q ^ (m + 1))).tsum_eq]
    exact tsum_congr fun n ↦ by
      rw [mul_pow, ← pow_mul, ← pow_mul, add_mul, one_mul, pow_add, mul_comm n (m + 1)]; ring
  refine ⟨hK.prod.congr hrow, ?_⟩
  rw [← tsum_congr hrow, ← hK.tsum_comm, tsum_congr hcol, divisorS_def]

private lemma summable_and_tsum_polylog_mul_pow (h : ℕ) {w q : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ Complex.polylog (-(h : ℂ)) (w * q ^ n)) ∧
    (∑' n : ℕ, Complex.polylog (-(h : ℂ)) (w * q ^ n)) = divisorR h w q := by
  have hwq : ‖w * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hq.le).trans_lt hw
  obtain ⟨hs, hts⟩ := summable_and_tsum_polylog_mul_pow_succ h hq hwq
  have hs0 : Summable fun n : ℕ ↦ Complex.polylog (-(h : ℂ)) (w * q ^ n) :=
    (summable_nat_add_iff 1).mp hs
  exact ⟨hs0, by rw [hs0.tsum_eq_zero_add, pow_zero, mul_one, hts, divisorR_def]⟩

private lemma tSeries_at_one_eq_sum_guptaKumarQ {r : ℕ} (hr : 1 ≤ r) {w q : ℂ}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    tSeries r w 1 q =
      ∑ h ∈ Finset.range r,
        (guptaKumarQ h r : ℂ) * ∑' n : ℕ, Complex.polylog (-(h : ℂ)) (w * q ^ n) := by
  dsimp only [tSeries]
  rw [show (fun n : ℕ ↦ (w * q ^ n) ^ r / (1 - 1 * (w * q ^ n)) ^ r) =
      fun n : ℕ ↦ ∑ h ∈ Finset.range r,
        (guptaKumarQ h r : ℂ) * Complex.polylog (-(h : ℂ)) (w * q ^ n) from funext fun n ↦ by
    rw [one_mul]
    exact pow_div_one_sub_pow_eq_sum_guptaKumarQ_polylog hr
      ((norm_mul_pow_le_of_norm_lt_one hq n).trans_lt hw),
    Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl fun h _ ↦ tsum_mul_left
  · exact fun h _ ↦ (summable_and_tsum_polylog_mul_pow h hq hw).1.mul_left _

/-- Expansion of $T_{r, a, c}(1, q)$ in terms of $\mathfrak{S}_{h, a, c}(q)$: for $r \ge 1$,
$\lVert q \rVert < 1$, $\lVert a c \rVert < 1$, and $\lVert c q \rVert < 1$,
$$T_{r, a, c}(1, q) = \sum_{h = 0}^{r - 1} Q_{h, r}\, \mathfrak{S}_{h, a, c}(q).$$ -/
theorem divisorT_at_one_eq_sum_divisorFrakS {r : ℕ} (hr : 1 ≤ r) {a c q : ℂ}
    (hq : ‖q‖ < 1) (hac : ‖a * c‖ < 1) (hcq : ‖c * q‖ < 1) :
    divisorT r a c 1 q =
      ∑ h ∈ Finset.range r, (guptaKumarQ h r : ℂ) * divisorFrakS h a c q := by
  rw [divisorT_eq_sub_tSeries, tSeries_at_one_eq_sum_guptaKumarQ hr hq hcq,
    tSeries_at_one_eq_sum_guptaKumarQ hr hq hac, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hS : (∑' n : ℕ, Complex.polylog (-(h : ℂ)) (c * q * q ^ n)) = divisorS h c q := by
    rw [← (summable_and_tsum_polylog_mul_pow_succ h hq hcq).2]
    exact tsum_congr fun n ↦ by rw [mul_assoc, ← pow_succ' q n]
  rw [hS, (summable_and_tsum_polylog_mul_pow h hq hac).2, divisorFrakS_def]; ring

private lemma divisorFrakS_zero_left (h : ℕ) (c q : ℂ) :
    divisorFrakS h 0 c q = divisorS h c q := by
  simp [divisorFrakS_def, divisorR_def, divisorS_def]

/-- Specialization of `divisorT_at_one_eq_sum_divisorFrakS` at $a = 0$: for $r \ge 1$,
$\lVert q \rVert < 1$, and $\lVert c q \rVert < 1$,
$$T_{r, 0, c}(1, q) = \sum_{h = 0}^{r - 1} Q_{h, r}\, S_{h, c}(q).$$ -/
theorem divisorT_zero_at_one_eq_sum_divisorS {r : ℕ} (hr : 1 ≤ r) {c q : ℂ}
    (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    divisorT r 0 c 1 q =
      ∑ h ∈ Finset.range r, (guptaKumarQ h r : ℂ) * divisorS h c q := by
  rw [divisorT_at_one_eq_sum_divisorFrakS hr hq (a := 0) (by simp) hcq]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [divisorFrakS_zero_left]

/-! ### Explicit universal rational polynomial $P_k$ -/

/-- Explicit universal rational polynomial $P_k \in \mathbb{Q}[x_1, \dots, x_k]$ obtained by
substituting $x_s \mapsto \sum_{h = 0}^{s - 1} Q_{h, s}\, X_h$ into `derivRatioPoly r` and
summing $\frac{1}{r!} \binom{k - 1}{k - r} N_r$ over $1 \le r \le k$. -/
noncomputable def guptaKumarPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∑ r ∈ Finset.Icc 1 k,
    MvPolynomial.C (((k - 1).choose (k - r) : ℚ) / (r.factorial : ℚ)) *
      MvPolynomial.aeval (fun j : Fin r ↦ ∑ h ∈ Finset.range (j.1 + 1),
        if hh : h < k then
          MvPolynomial.C (guptaKumarQ h (j.1 + 1)) * MvPolynomial.X ⟨h, hh⟩ else 0)
        (derivRatioPoly r)

/-- At $k = 1$, $P_1(x_1) = x_1$. -/
theorem guptaKumarPoly_one : guptaKumarPoly 1 = MvPolynomial.X 0 := by
  rw [guptaKumarPoly, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, derivRatioPoly_one,
    MvPolynomial.aeval_X]; simp

private lemma aeval_aeval_mvPoly {σ τ : Type*} (f : σ → MvPolynomial τ ℚ) (g : τ → ℂ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval g (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun j : σ ↦ MvPolynomial.aeval g (f j)) p :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (MvPolynomial.aeval g).comp (MvPolynomial.aeval f)) fun j ↦ by simp) p

private lemma aeval_guptaKumarPoly (k : ℕ) (g : Fin k → ℂ) :
    MvPolynomial.aeval g (guptaKumarPoly k) = ∑ r ∈ Finset.Icc 1 k,
      (((k - 1).choose (k - r) : ℂ) / (r.factorial : ℂ)) * MvPolynomial.aeval (fun j : Fin r ↦
        ∑ h ∈ Finset.range (j.1 + 1),
          if hh : h < k then (guptaKumarQ h (j.1 + 1) : ℂ) * g ⟨h, hh⟩ else 0)
        (derivRatioPoly r) := by
  rw [guptaKumarPoly, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, aeval_aeval_mvPoly]
  congr 1
  · simp
  · congr 2; funext j; rw [map_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by split_ifs with hh <;> simp

/-- Exact total degree of `guptaKumarPoly`: $(P_k).\mathrm{totalDegree} = k$ for every
$k \in \mathbb{N}$. -/
theorem guptaKumarPoly_totalDegree (k : ℕ) : (guptaKumarPoly k).totalDegree = k := by
  let sub (m r : ℕ) (j : Fin r) : MvPolynomial (Fin m) ℚ := ∑ h ∈ Finset.range (j.1 + 1),
    if hh : h < m then MvPolynomial.C (guptaKumarQ h (j.1 + 1)) * MvPolynomial.X ⟨h, hh⟩ else 0
  apply le_antisymm
  · rw [guptaKumarPoly]
    refine totalDegree_sum_le_of_forall_le _ _ k fun r hr ↦ ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have hsub_deg : ∀ j : Fin r, (sub k r j).totalDegree ≤ 1 := fun j ↦
      totalDegree_sum_le_of_forall_le _ _ 1 fun h _ ↦ by
        split_ifs with hh
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · simp
    have haev_deg : (MvPolynomial.aeval (sub k r) (derivRatioPoly r)).totalDegree ≤ r := by
      change ((MvPolynomial.aeval (sub k r)).toRingHom (derivRatioPoly r)).totalDegree ≤ r
      rw [derivRatioPoly, map_completeBellPoly]
      refine totalDegree_completeBellPoly_le (fun s ↦ ?_) r
      split_ifs with hs
      · rw [map_mul, map_natCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [← MvPolynomial.C_eq_natCast, MvPolynomial.totalDegree_C, zero_add]
          exact hsub_deg ⟨s - 1, by omega⟩)
      · simp
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact haev_deg.trans hrk)
  · cases k with
    | zero => exact Nat.zero_le _
    | succ m =>
      let z₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      let evalX : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] Polynomial ℚ :=
        MvPolynomial.aeval fun j : Fin (m + 1) ↦ if j = z₀ then Polynomial.X else 0
      have hevalC : ∀ q : ℚ, evalX (MvPolynomial.C q) = Polynomial.C q := fun q ↦ by simp [evalX]
      have hterm_eq : ∀ r ∈ Finset.Icc 1 (m + 1),
          evalX (MvPolynomial.aeval (sub (m + 1) r) (derivRatioPoly r)) =
            completeBellPoly r fun s ↦ Polynomial.C
              (if 1 ≤ s ∧ s ≤ r then ((s - 1).factorial : ℚ) * guptaKumarQ 0 s else 0) *
              Polynomial.X := fun r _ ↦ by
        let comp := evalX.comp (MvPolynomial.aeval (sub (m + 1) r))
        change comp.toRingHom (derivRatioPoly r) = _
        rw [derivRatioPoly, map_completeBellPoly comp.toRingHom]
        refine completeBellPoly_congr fun s hs1 hsr ↦ ?_
        have hcond : 1 ≤ s ∧ s ≤ r := ⟨hs1, hsr⟩
        simp only [hcond, and_self, ↓reduceDIte, ↓reduceIte, map_mul, map_natCast,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comp, AlgHom.comp_apply, MvPolynomial.aeval_X,
          sub]
        rw [map_sum, Finset.sum_eq_single 0]
        · simp only [Nat.succ_pos m, ↓reduceDIte, map_mul, evalX, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one, z₀, ↓reduceIte,
            Polynomial.smul_eq_C_mul, mul_one, Nat.sub_add_cancel hs1]
          rw [← Polynomial.C_eq_natCast]; ring
        · intro h _ hh0; split_ifs with hh
          · have hne : (⟨h, hh⟩ : Fin (m + 1)) ≠ z₀ := fun heq ↦ hh0 (congrArg Fin.val heq)
            simp [evalX, hne]
          · simp
        · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
      dsimp only [sub] at hterm_eq
      have hcoeff : (evalX (guptaKumarPoly (m + 1))).coeff (m + 1) =
          1 / ((m + 1).factorial : ℚ) := by
        rw [guptaKumarPoly, map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (m + 1)]
        · rw [map_mul, hevalC, hterm_eq _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩),
            Polynomial.coeff_C_mul, (completeBellPoly_coeff_X_pow_self _ (m + 1)).1]; simp
        · intro r hr hrm
          rw [map_mul, hevalC, hterm_eq r hr, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt
              ((completeBellPoly_coeff_X_pow_self _ r).2.trans_lt
                (lt_of_le_of_ne (Finset.mem_Icc.mp hr).2 hrm)), mul_zero]
        · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) hm
      exact (Polynomial.le_natDegree_of_ne_zero (by
        rw [hcoeff]; exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).trans
        (natDegree_aeval_single_le z₀ (guptaKumarPoly (m + 1)))

/-! ### Polynomial generalizations of Gupta--Kumar and Andrews--Crippa--Simon identities -/

private lemma prod_sub_mul_pow_succ_eq_neg_mul_qPochhammer (a q : ℂ) :
    ∀ n : ℕ, (∏ j ∈ Finset.range (n + 1), (q - a * q ^ j)) =
      -((a - q) * q ^ n * TauCeti.qPochhammer a q n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_sub_mul_pow_succ_eq_neg_mul_qPochhammer a q n,
      TauCeti.qPochhammer_succ, pow_succ q n]; ring

private lemma prod_sub_pow_succ_eq_qPochhammer_mul_pow {a q : ℂ} (ha0 : a ≠ 0) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (a - q ^ (j + 1))) =
      TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) := by
  rw [TauCeti.qPochhammer_def, show a ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), a by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ' q j]; field_simp [ha0]

private lemma choose_two_add_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  have h := Nat.choose_succ_succ n 1
  change (n + 1).choose 2 = n.choose 1 + n.choose 2 at h
  rw [Nat.choose_one_right] at h; omega

private lemma prod_neg_pow_succ (q : ℂ) :
    ∀ n : ℕ, (∏ j ∈ Finset.range (n + 1), ((0 : ℂ) - q ^ (j + 1))) =
      -((-1 : ℂ) ^ n * q ^ ((n + 2).choose 2))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_neg_pow_succ q n, zero_sub, pow_succ (-1 : ℂ) n,
      choose_two_add_succ (n + 2), pow_add]; ring

private lemma qPochhammerInf_div_mul_aeval_guptaKumarPoly {k : ℕ} (hk : 1 ≤ k) {a c q : ℂ}
    (hq : ‖q‖ < 1) (hac : ‖a * c‖ < 1) (hcq : ‖c * q‖ < 1) :
    TauCeti.qPochhammerInf (a * c) q / TauCeti.qPochhammerInf (c * q) q *
        MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k) =
      ∑' n : ℕ, ((k + n).choose k : ℂ) *
        ((∏ j ∈ Finset.range (n + 1), (q - a * q ^ j)) / TauCeti.qPochhammer q q (n + 1)) *
        c ^ (n + 1) := by
  have hne_of_lt : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ n : ℕ, w * q ^ n ≠ 1 := fun {w} hw n h ↦ by
    have hlt := (norm_mul_pow_le_of_norm_lt_one hq n).trans_lt hw; rw [h, norm_one] at hlt; linarith
  have hxac : ∀ n : ℕ, (1 : ℂ) * a * c * q ^ n ≠ 1 := fun n ↦ by
    simpa [one_mul, mul_assoc] using hne_of_lt hac n
  have hxcq : ∀ n : ℕ, (1 : ℂ) * c * q ^ (n + 1) ≠ 1 := fun n ↦ by
    simpa [one_mul, pow_succ', mul_assoc] using hne_of_lt hcq n
  have hderiv_sum :
      TauCeti.qPochhammerInf (a * c) q / TauCeti.qPochhammerInf (c * q) q *
          MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k) =
        ∑ r ∈ Finset.Icc 1 k, (((k - 1).choose (k - r) : ℂ) / (r.factorial : ℂ)) *
          iteratedDeriv r (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q /
            TauCeti.qPochhammerInf (z * c * q) q) 1 := by
    rw [aeval_guptaKumarPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have harg : (fun j : Fin r ↦ ∑ h ∈ Finset.range (j.1 + 1),
          if hh : h < k then (guptaKumarQ h (j.1 + 1) : ℂ) * divisorFrakS h a c q else 0) =
        fun j : Fin r ↦ divisorT (j.1 + 1) a c 1 q := funext fun j ↦ by
      rw [divisorT_at_one_eq_sum_divisorFrakS (Nat.succ_pos j.1) hq hac hcq]
      exact Finset.sum_congr rfl fun h hh ↦ by
        have hhk : h < k := by have := Finset.mem_range.mp hh; omega
        simp [hhk]
    have hd := iteratedDeriv_qPochhammerInf_div_eq_mul_eval_derivRatioPoly r hq hxac hxcq
    simp only [one_mul] at hd; rw [harg, mul_left_comm, ← hd]
  have hhasSum : HasSum
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 1 k, ((k - 1).choose (k - r) : ℂ) * (n.choose r : ℂ) *
        ((∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n) * c ^ n)
      (∑ r ∈ Finset.Icc 1 k, (((k - 1).choose (k - r) : ℂ) / (r.factorial : ℂ)) *
        iteratedDeriv r (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * a * c) q /
          TauCeti.qPochhammerInf (z * c * q) q) 1) :=
    hasSum_sum fun r _ ↦
      ((hasSum_iteratedDeriv_qPochhammerInf_div_at_one_prod r a hq hcq).mul_left
        (((k - 1).choose (k - r) : ℂ) / (r.factorial : ℂ))).congr_fun fun n ↦ by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
  rw [hderiv_sum, ← hhasSum.tsum_eq, hhasSum.summable.tsum_eq_zero_add,
    Finset.sum_eq_zero fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]; simp, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
  have hcv := congrArg (Nat.cast (R := ℂ)) (sum_choose_mul_choose_eq_choose_add_sub_one hk (n + 1))
  rw [show k + (n + 1) - 1 = k + n by omega, Nat.cast_sum] at hcv
  rw [hcv]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_mul, mul_comm]

/-- Explicit two-variable polynomial generalization of the Gupta--Kumar identity: for $k \ge 1$
and $a, c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $a \ne 0$,
$c \ne 0$, $\lVert a c \rVert < 1$, and $\lVert c q \rVert < 1$ (valid also at $q = 0$),
$$\sum_{n = 0}^\infty \frac{(q / a; q)_{n + 1} a^{n + 1}}{(1 - c q^{n + 1})^{k + 1} (q; q)_n}
  = -\frac{1}{c} \frac{(q; q)_\infty (a c; q)_\infty}{(c q; q)_\infty (a; q)_\infty}
    P_k\bigl(\mathfrak{S}_{0, a, c}(q), \dots, \mathfrak{S}_{k - 1, a, c}(q)\bigr).$$ -/
theorem tsum_gupta_kumar_poly_generalization_explicit {k : ℕ} (hk : 1 ≤ k) {a c q : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (hac : ‖a * c‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
      -(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
          (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
        MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k) := by
  have h := congrArg (fun s ↦ (a - q) * s) (tsum_two_var_rajat_rahul (a := a) (b := q ^ 2)
    (c := c * q) (q := q) (α := ((k + 1 : ℕ) : ℂ)) hq ha ha0 hcq)
  rw [← tsum_mul_left, ← tsum_mul_left] at h
  have hlhs : (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, (a - q) * (TauCeti.qPochhammer (q ^ 2 / a) q n * a ^ n /
        ((1 - c * q * q ^ n) ^ ((k + 1 : ℕ) : ℂ) * TauCeti.qPochhammer q q n)) :=
    tsum_congr fun n ↦ by
      rw [Complex.cpow_natCast, mul_assoc c q (q ^ n), ← pow_succ' q n,
        TauCeti.qPochhammer_succ_left (q / a) q n, pow_succ' a n,
        show q / a * q = q ^ 2 / a by ring]; field_simp [ha0]
  have hrhs : (∑' n : ℕ, (a - q) * ((c * q) ^ n * Ring.choose (((k + 1 : ℕ) : ℂ) + (n : ℂ) - 1) n *
        (TauCeti.qPochhammerInf (q ^ 2 * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q))) =
      -(1 / c) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q) *
        ∑' n : ℕ, ((k + n).choose k : ℂ) *
          ((∏ j ∈ Finset.range (n + 1), (q - a * q ^ j)) / TauCeti.qPochhammer q q (n + 1)) *
          c ^ (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hqq := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    have ha_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
    have han := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      ((norm_mul_pow_le_of_norm_lt_one hq n).trans_lt ha)
    have hqinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
    have hainf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n
    have han_fin : TauCeti.qPochhammer a q n ≠ 0 := left_ne_zero_of_mul (hainf ▸ ha_inf)
    rw [show ((k + 1 : ℕ) : ℂ) + (n : ℂ) - 1 = ((k + n : ℕ) : ℂ) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_symm_add,
      show q ^ 2 * q ^ n = q * q ^ (n + 1) by rw [pow_succ' q n, sq]; ring,
      prod_sub_mul_pow_succ_eq_neg_mul_qPochhammer a q n, mul_pow, pow_succ c n, hqinf, hainf]
    field_simp [hc0, hqq, han, ha_inf, han_fin]
  rw [hlhs, h, hrhs, ← qPochhammerInf_div_mul_aeval_guptaKumarPoly hk hq hac hcq]; ring

/-- Explicit one-variable polynomial generalization of the Andrews--Crippa--Simon identity
($a \to 0$ limit): for $k \ge 1$ and $c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$, $c \ne 0$,
and $\lVert c q \rVert < 1$ (including $c = 1$),
$$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 2}{2}}}{(1 - c q^{n + 1})^{k + 1} (q; q)_n}
  = \frac{1}{c} \frac{(q; q)_\infty}{(c q; q)_\infty}
    P_k\bigl(S_{0, c}(q), \dots, S_{k - 1, c}(q)\bigr).$$ -/
theorem tsum_andrews_crippa_simon_one_var_explicit {k : ℕ} (hk : 1 ≤ k) {c q : ℂ}
    (hq : ‖q‖ < 1) (hc0 : c ≠ 0) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
      (1 / c) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) *
        MvPolynomial.aeval (fun j : Fin k ↦ divisorS j.1 c q) (guptaKumarPoly k) := by
  have h := congrArg (fun s ↦ q * s) (tsum_two_var_rajat_rahul_a_zero (b := q ^ 2) (c := c * q)
    (q := q) (α := ((k + 1 : ℕ) : ℂ)) hq hcq)
  rw [← tsum_mul_left, ← tsum_mul_left] at h
  have hlhs : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, q * ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (q ^ 2) ^ n /
        ((1 - c * q * q ^ n) ^ ((k + 1 : ℕ) : ℂ) * TauCeti.qPochhammer q q n)) :=
    tsum_congr fun n ↦ by
      rw [Complex.cpow_natCast, mul_assoc c q (q ^ n), ← pow_succ' q n, ← pow_mul,
        show (n + 2).choose 2 = 1 + (n.choose 2 + 2 * n) by
          rw [choose_two_add_succ (n + 1), choose_two_add_succ n]; omega,
        pow_add, pow_add, pow_one]; ring
  have hrhs : (∑' n : ℕ, q * ((c * q) ^ n * Ring.choose (((k + 1 : ℕ) : ℂ) + (n : ℂ) - 1) n *
        TauCeti.qPochhammerInf (q ^ 2 * q ^ n) q)) =
      (1 / c) * TauCeti.qPochhammerInf q q *
        ∑' n : ℕ, ((k + n).choose k : ℂ) *
          ((∏ j ∈ Finset.range (n + 1), (q - (0 : ℂ) * q ^ j)) / TauCeti.qPochhammer q q (n + 1)) *
          c ^ (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hqq := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    rw [show ((k + 1 : ℕ) : ℂ) + (n : ℂ) - 1 = ((k + n : ℕ) : ℂ) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_symm_add,
      show q ^ 2 * q ^ n = q * q ^ (n + 1) by rw [pow_succ' q n, sq]; ring,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1),
      show (∏ j ∈ Finset.range (n + 1), (q - (0 : ℂ) * q ^ j)) = q ^ (n + 1) by simp,
      mul_pow, pow_succ q n, pow_succ c n]
    field_simp [hc0, hqq]
  have hbridge := qPochhammerInf_div_mul_aeval_guptaKumarPoly hk hq (a := 0) (by simp) hcq
  simp_rw [divisorFrakS_zero_left] at hbridge
  rw [hlhs, h, hrhs, ← hbridge, zero_mul, TauCeti.qPochhammerInf_zero_left]; ring

/-- Removable-singularity form of the two-variable Gupta--Kumar polynomial identity, valid for all
$a, c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $c \ne 0$,
$\lVert a c \rVert < 1$, and $\lVert c q \rVert < 1$ (including both $a = 0$ and $q = 0$). -/
theorem tsum_gupta_kumar_poly_generalization_prod {k : ℕ} (hk : 1 ≤ k) {a c q : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hc0 : c ≠ 0) (hac : ‖a * c‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (∏ j ∈ Finset.range (n + 1), (a - q ^ (j + 1))) /
        ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
      -(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
          (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
        MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hlhs : (∑' n : ℕ, (∏ j ∈ Finset.range (n + 1), ((0 : ℂ) - q ^ (j + 1))) /
          ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
        -(∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) := by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [prod_neg_pow_succ, neg_div]
    simp_rw [divisorFrakS_zero_left]
    rw [hlhs, tsum_andrews_crippa_simon_one_var_explicit hk hq hc0 hcq, zero_mul,
      TauCeti.qPochhammerInf_zero_left]; ring
  · rw [← tsum_gupta_kumar_poly_generalization_explicit hk hq ha ha0 hc0 hac hcq]
    exact tsum_congr fun n ↦ by rw [prod_sub_pow_succ_eq_qPochhammer_mul_pow ha0 n]

/-- Existential form of the two-variable polynomial generalization of the Gupta--Kumar identity:
for every $k \ge 1$, there exists a universal rational polynomial
$P \in \mathbb{Q}[x_1, \dots, x_k]$ of total degree $k$ satisfying the two-variable identity. -/
theorem exists_poly_gupta_kumar_generalization {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree = k ∧
      ∀ {a c q : ℂ}, ‖q‖ < 1 → ‖a‖ < 1 → a ≠ 0 → c ≠ 0 → ‖a * c‖ < 1 → ‖c * q‖ < 1 →
        (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
            ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
          -(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
              (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
            MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) P :=
  ⟨guptaKumarPoly k, guptaKumarPoly_totalDegree k, fun hq ha ha0 hc0 hac hcq ↦
    tsum_gupta_kumar_poly_generalization_explicit hk hq ha ha0 hc0 hac hcq⟩

private lemma summable_real_divisorS_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Summable fun n : ℕ ↦ r ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 2)
  · have : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (n + 1) :=
      sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    positivity
  · have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
    have hnum : r ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr _) (by positivity)).trans
        (by rw [← mul_pow, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
    exact (div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith)).trans_eq (by ring)

/-- Counterexample showing that $\lVert a \rVert < 1$ cannot be omitted from the two-variable
Gupta--Kumar polynomial identity: at $q = 1 / 2$, $c = 1 / 6$, $a = 3$, $k = 1$, all stated
bounds $\lVert q \rVert < 1$, $\lVert a c \rVert < 1$, $\lVert c q \rVert < 1$, $a \ne 0$,
$c \ne 0$, and $a q^n \ne 1$ hold, yet the left-hand series diverges while the right-hand side is
nonzero, so the two sides disagree. -/
theorem counterexample_gupta_kumar_poly_without_norm_a_lt_one :
    let q : ℂ := 1 / 2
    let c : ℂ := 1 / 6
    let a : ℂ := 3
    let k : ℕ := 1
    ‖q‖ < 1 ∧ ‖a * c‖ < 1 ∧ ‖c * q‖ < 1 ∧ a ≠ 0 ∧ c ≠ 0 ∧
      (∀ n : ℕ, a * q ^ n ≠ 1) ∧
      (¬ Summable fun n : ℕ ↦ TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
          ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) ∧
      (-(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
          (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
        MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k)) ≠ 0 ∧
      (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
          ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) ≠
        -(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
            (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
          MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k) := by
  intro q c a k
  have ⟨hq, hac, hcq, ha0, hc0⟩ : ‖q‖ < 1 ∧ ‖a * c‖ < 1 ∧ ‖c * q‖ < 1 ∧ a ≠ 0 ∧ c ≠ 0 := by
    norm_num [q, c, a]
  have hne1 : ∀ n : ℕ, a * q ^ n ≠ 1 := fun n hn ↦ by
    have h2 : (3 : ℂ) = (2 : ℂ) ^ n := by
      dsimp only [a, q] at hn; rw [one_div, inv_pow] at hn
      have h := congrArg (· * (2 : ℂ) ^ n) hn
      rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), mul_one, one_mul] at h
    have hnat : (3 : ℕ) = 2 ^ n := by exact_mod_cast h2
    rcases n with _ | _ | n <;> [norm_num at hnat; norm_num at hnat;
      exact absurd hnat (ne_of_lt ((by norm_num : 3 < 2 ^ 2).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))))]
  have ⟨hqa_lt, hq_ratio⟩ : ‖q / a‖ < 1 ∧ ‖q‖ / (1 - ‖q‖) = 1 := by norm_num [q, a]
  let term : ℕ → ℂ := fun n ↦ TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
    ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)
  have hnot_sum : ¬ Summable term := fun hs ↦ by
    have hinf_pos : 0 < ‖TauCeti.qPochhammerInf (q / a) q‖ :=
      norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqa_lt)
    have hlb : ∀ n : ℕ, ‖TauCeti.qPochhammerInf (q / a) q‖ / (8 * Real.exp 2) ≤ ‖term n‖ :=
      fun n ↦ by
        have hnum1 : ‖TauCeti.qPochhammerInf (q / a) q‖ / (2 * Real.exp 1) ≤
            ‖TauCeti.qPochhammer (q / a) q (n + 1)‖ := by
          rw [div_le_iff₀ (by positivity),
            TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q / a) (n + 1), norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [hq_ratio] using norm_qPochhammerInf_tail_le_two_exp hq hqa_lt.le (n + 1))
            (norm_nonneg _)
        have hcqn_lt : ‖c * q ^ (n + 1)‖ < 1 := by
          rw [pow_succ', ← mul_assoc]; exact (norm_mul_pow_le_of_norm_lt_one hq n).trans_lt hcq
        have hden1 : ‖(1 - c * q ^ (n + 1)) ^ (k + 1)‖ ≤ 4 := by
          have h1c : ‖1 - c * q ^ (n + 1)‖ ≤ 2 :=
            (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
          rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1c _).trans (by norm_num [k])
        have hden_pos : 0 < ‖(1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n‖ := by
          rw [norm_mul]
          exact mul_pos (norm_pos_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ by
              rw [← h, norm_one] at hcqn_lt; linarith)))
            (norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n))
        have hden_le : ‖(1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n‖ ≤
            4 * Real.exp 1 := by
          have hden2 : ‖TauCeti.qPochhammer q q n‖ ≤ Real.exp 1 := by
            simpa [hq_ratio] using QCalculus.norm_qPochhammer_le_exp q hq n
          rw [norm_mul]; exact mul_le_mul hden1 hden2 (norm_nonneg _) (by positivity)
        dsimp only [term]; rw [norm_div, norm_mul]
        refine (show ‖TauCeti.qPochhammerInf (q / a) q‖ / (8 * Real.exp 2) =
            (‖TauCeti.qPochhammerInf (q / a) q‖ / (2 * Real.exp 1) * 1) / (4 * Real.exp 1) by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; field_simp; ring).trans_le ?_
        exact div_le_div₀ (by positivity)
          (mul_le_mul hnum1 (by rw [norm_pow]; exact one_le_pow₀ (by norm_num [a])) zero_le_one
            (norm_nonneg _)) hden_pos hden_le
    exact not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using hs.tendsto_atTop_zero.norm) (Eventually.of_forall hlb))
      (div_pos hinf_pos (by positivity))
  have hfrak_ne : divisorFrakS 0 a c q ≠ 0 := by
    have hre_of : ∀ r : ℝ, (divisorS 0 (r : ℂ) (1 / 2 : ℂ)).re =
        ∑' n : ℕ, r ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1)) := fun r ↦ by
      rw [divisorS_def, show (fun n : ℕ ↦ ((n + 1 : ℂ) ^ 0) * (r : ℂ) ^ (n + 1) *
            (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1))) =
          fun n ↦ ((r ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) / (1 - (1 / 2 : ℝ) ^ (n + 1)) : ℝ) : ℂ) from
          funext fun n ↦ by push_cast; simp, ← Complex.ofReal_tsum, Complex.ofReal_re]
    have hli : Complex.polylog (-(0 : ℕ) : ℂ) (1 / 2 : ℂ) = 1 := by
      rw [polylog_neg_natCast, show (fun m : ℕ ↦ ((m + 1 : ℂ) ^ 0) * (1 / 2 : ℂ) ^ (m + 1)) =
          fun m ↦ (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ m from
          funext fun m ↦ by rw [pow_zero, one_mul, pow_succ'],
        ((hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).mul_left _).tsum_eq]
      norm_num
    have hle : (divisorS 0 c q).re ≤ (divisorS 0 (1 / 2) q).re := by
      rw [show (c : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num [c],
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, show q = (1 / 2 : ℂ) from rfl,
        hre_of (1 / 6), hre_of (1 / 2)]
      refine (summable_real_divisorS_half (by norm_num) (by norm_num)).tsum_le_tsum (fun n ↦
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
          (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))).le)
        (summable_real_divisorS_half (by norm_num) le_rfl)
    intro h0
    have hre_lt : (divisorFrakS 0 a c q).re < 0 := by
      rw [divisorFrakS_def, divisorR_def, show a * c = (1 / 2 : ℂ) by norm_num [a, c],
        Complex.sub_re, Complex.add_re, hli, Complex.one_re]; linarith
    rw [h0, Complex.zero_re] at hre_lt; exact lt_irrefl _ hre_lt
  have hrhs_ne : (-(1 / c) * (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * c) q /
        (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf a q)) *
      MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a c q) (guptaKumarPoly k)) ≠ 0 := by
    dsimp only [k]; rw [guptaKumarPoly_one, MvPolynomial.aeval_X]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hc0)) (div_ne_zero
      (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hac))
      (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcq)
        (TauCeti.qPochhammerInf_ne_zero hq hne1)))) hfrak_ne
  refine ⟨hq, hac, hcq, ha0, hc0, hne1, hnot_sum, hrhs_ne, ?_⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum]; exact hrhs_ne.symm

/-! ### Specializations at $c = 1$ and $a = 0$ -/

private lemma mul_qPochhammer_succ_eq (k n : ℕ) (q : ℂ) :
    (1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1) =
      (1 - 1 * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n := by
  rw [TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, one_mul, pow_succ]; ring

/-- Explicit Gupta--Kumar polynomial identity ($c = 1$ specialization): for $k \ge 1$ and
$a, q \in \mathbb{C}$ with $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and $a \ne 0$,
$$-\sum_{n = 0}^\infty \frac{(q / a; q)_{n + 1} a^{n + 1}}{(1 - q^{n + 1})^k (q; q)_{n + 1}}
  = P_k\bigl(\mathfrak{S}_{0, a, 1}(q), \dots, \mathfrak{S}_{k - 1, a, 1}(q)\bigr).$$ -/
theorem tsum_gupta_kumar_poly_explicit {k : ℕ} (hk : 1 ≤ k) {a q : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) :
    -(∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a 1 q) (guptaKumarPoly k) := by
  have h := tsum_gupta_kumar_poly_generalization_explicit hk hq ha ha0 one_ne_zero
    (by simpa using ha) (by simpa using hq)
  rw [tsum_congr fun n ↦ by rw [mul_qPochhammer_succ_eq k n q], h, mul_one, one_mul, div_one,
    div_self (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha))]; ring

/-- Removable-singularity form of the Gupta--Kumar polynomial identity ($c = 1$), valid for all
$a, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $\lVert a \rVert < 1$ (including $a = 0$). -/
theorem tsum_gupta_kumar_poly_prod {k : ℕ} (hk : 1 ≤ k) {a q : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    -(∑' n : ℕ, (∏ j ∈ Finset.range (n + 1), (a - q ^ (j + 1))) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a 1 q) (guptaKumarPoly k) := by
  have h := tsum_gupta_kumar_poly_generalization_prod hk hq ha one_ne_zero
    (by simpa using ha) (by simpa using hq)
  rw [tsum_congr fun n ↦ by rw [mul_qPochhammer_succ_eq k n q], h, mul_one, one_mul, div_one,
    div_self (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha))]; ring

/-- Existential form of the one-variable Andrews--Crippa--Simon polynomial corollary: for every
$k \ge 1$, there exists a universal rational polynomial $P \in \mathbb{Q}[x_1, \dots, x_k]$ of
total degree $k$ satisfying the $a \to 0$ polynomial identity. -/
theorem exists_poly_andrews_crippa_simon_one_var {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : MvPolynomial (Fin k) ℚ, P.totalDegree = k ∧
      ∀ {c q : ℂ}, ‖q‖ < 1 → c ≠ 0 → ‖c * q‖ < 1 →
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
            ((1 - c * q ^ (n + 1)) ^ (k + 1) * TauCeti.qPochhammer q q n)) =
          (1 / c) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q) *
            MvPolynomial.aeval (fun j : Fin k ↦ divisorS j.1 c q) P :=
  ⟨guptaKumarPoly k, guptaKumarPoly_totalDegree k, fun hq hc0 hcq ↦
    tsum_andrews_crippa_simon_one_var_explicit hk hq hc0 hcq⟩

/-- Explicit Andrews--Crippa--Simon polynomial theorem ($(a, c) = (0, 1)$ specialization): for
$k \ge 1$ and $\lVert q \rVert < 1$,
$$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 2}{2}}}{(1 - q^{n + 1})^k (q; q)_{n + 1}}
  = P_k\bigl(S_{0, 1}(q), \dots, S_{k - 1, 1}(q)\bigr).$$ -/
theorem tsum_andrews_crippa_simon_explicit {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      MvPolynomial.aeval (fun j : Fin k ↦ divisorS j.1 1 q) (guptaKumarPoly k) := by
  have h := tsum_andrews_crippa_simon_one_var_explicit hk hq one_ne_zero (by simpa using hq)
  rw [tsum_congr fun n ↦ by rw [mul_qPochhammer_succ_eq k n q], h, one_mul, div_one,
    div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)]; ring

end Papers.arxiv_2405_01877
