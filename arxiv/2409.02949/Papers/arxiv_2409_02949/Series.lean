module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "An alternative proof of the
   Puiseux representation of the exponential integral", arXiv:2409.02949 (v1),
   https://arxiv.org/abs/2409.02949v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02949.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Repeated Integration by Parts, Binomial-Harmonic Sums, and Series Convolution

This module formalizes Lemma 1, the binomial-harmonic identity, and the Cauchy series
convolution from
Section 2 of Glenn Bruda's *"An alternative proof of the Puiseux representation of the exponential
integral"* (`arXiv:2409.02949v1`):

- Integral representation of harmonic numbers $H_n = \int_0^1 \frac{1 - t^n}{1 - t}\,dt$ and the
  binomial-harmonic identity $\sum_{k=0}^n \binom{n}{k} H_k (-1)^{k+1} = \frac{1}{n}$ for $n > 0$.
- Cauchy series convolution
  $e^x \sum_{n \ge 0} \frac{(-1)^{n+1} H_n x^n}{n!} = \sum_{n \ge 1} \frac{x^n}{n(n!)}$.
- Inductive $n$-fold antiderivative $\Phi_n(t) = \frac{t^n}{n!}(\log|t| - H_n)$ of $1/t$, finite
  $N$-step integration by parts, and the repaired infinite series expansion for
  functions extending to entire functions on $\mathbb{C}$ (both for $x > 0$ as an ordinary
  integral and for $x < 0$ as a Cauchy principal value around $t = 0$), together with an explicit
  rational counterexample showing that local analyticity at $x$ and $1$ alone is insufficient for
  convergence.

## Main declarations

- `Papers.arxiv_2409_02949.harmonicNum_eq_integral`:
  $H_n = \int_0^1 \frac{1 - t^n}{1 - t}\,dt$.
- `Papers.arxiv_2409_02949.sum_choose_mul_harmonicNum`:
  $\sum_{k=0}^n \binom{n}{k} H_k (-1)^{k+1} = \frac{1}{n}$ for $n > 0$.
- `Papers.arxiv_2409_02949.exp_mul_tsum_harmonicNum_eq`:
  $e^x \sum_{n=0}^\infty \frac{(-1)^{n+1} H_n x^n}{n!} =
  \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$.
- `Papers.arxiv_2409_02949.integral_div_eq_tsum_iteratedDeriv_of_entire`,
  `Papers.arxiv_2409_02949.integral_eq_tsum_iteratedDeriv_of_entire`,
  `Papers.arxiv_2409_02949.cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`: repaired Lemma 1
  series expansions for entire generators ($x > 0$ and Cauchy-PV $x < 0$).
- `Papers.arxiv_2409_02949.lem1_counterexample`: counterexample showing local analyticity of
  $f$ at $x = 1/2$ and $1$ does not imply summability of the series in Lemma 1.

## Source correspondence

- `main.tex` (Lemma 1, lines 190–208):
  `integral_div_eq_tsum_iteratedDeriv_of_entire`, `integral_eq_tsum_iteratedDeriv_of_entire`,
  `cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`, `lem1_counterexample`.
- `main.tex` (Theorem 1 binomial-harmonic identity, lines 257–261):
  `harmonicNum_eq_integral`, `sum_choose_mul_harmonicNum`.
- `main.tex` (Theorem 1 series convolution, lines 262–264):
  `exp_mul_tsum_harmonicNum_eq`.

## Formalization Notes

Lemma 1 (`main.tex`, lines 190–196) assumes only that $f$ is analytic at $x \in \mathbb{R}$ and
$1$; `lem1_counterexample` constructs $f(t) = (t - 2)^{-1}$ at $x = 1/2$, where $f$ is real-analytic
at both $1/2$ and $1$ yet the second series diverges (`¬ Summable`). Furthermore, when $x < 0$,
$\int_1^x \frac{g(t)}{t}\,dt$ crosses the pole at $t = 0$ and must be interpreted as the Cauchy
principal value `cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`. See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_02949

/-! ### Integral Form of Harmonic Numbers and Binomial-Harmonic Identity -/

private lemma ae_ne_one : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by
  rw [ae_iff]
  simp

private lemma intervalIntegrable_finset_sum_zero_one {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_zero_one {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      intervalIntegral.integral_add (hf a (mem_insert_self a s))
        (intervalIntegrable_finset_sum_zero_one s f fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Integral representation of the $n$-th harmonic number:
$H_n = \int_0^1 \frac{1 - t^n}{1 - t}\,dt$. -/
theorem harmonicNum_eq_integral (n : ℕ) :
    harmonicNum n = ∫ t in (0 : ℝ)..1, (1 - t ^ n) / (1 - t) := by
  have hsum_eq : harmonicNum n = ∑ k ∈ range n, ∫ t in (0 : ℝ)..1, t ^ k := by
    rw [harmonicNum_eq_sum_Icc]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_Icc_succ_top (Nat.succ_pos n), ih, integral_pow]
      push_cast
      ring
  have hae : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
      (1 - t ^ n) / (1 - t) = ∑ k ∈ range n, t ^ k := by
    filter_upwards [ae_ne_one] with t ht _
    rw [geom_sum_eq ht]
    have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    field_simp [h1mt, htm1]
    ring
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral_finset_sum_zero_one (range n) _ fun k _ ↦
      (continuous_pow k).intervalIntegrable 0 1,
    hsum_eq]

/-- Upper bound $H_n \le n$ for all $n \in \mathbb{N}$. -/
lemma harmonicNum_le_natCast (n : ℕ) : harmonicNum n ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonicNum_succ]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    push_cast
    linarith

/-- Nonnegativity $0 \le H_n$ for all $n \in \mathbb{N}$. -/
lemma harmonicNum_nonneg (n : ℕ) : 0 ≤ harmonicNum n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonicNum_succ]
    positivity

/-- Monotonicity $H_m \le H_n$ for $m \le n$. -/
lemma harmonicNum_mono {m n : ℕ} (hmn : m ≤ n) : harmonicNum m ≤ harmonicNum n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [harmonicNum_succ]
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]

/-- Binomial-harmonic sum identity (Batır 2021, Corollary 3 / Footnote 3):
for every integer $n > 0$,
$\sum_{k=0}^n \binom{n}{k} H_k (-1)^{k+1} = \frac{1}{n}$. -/
theorem sum_choose_mul_harmonicNum {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1) =
      1 / (n : ℝ) := by
  have hint_step :
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1)) =
        ∫ t in (0 : ℝ)..1,
          ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - t ^ k) / (1 - t)) := by
    have hsum_int :
        (∫ t in (0 : ℝ)..1,
          ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - t ^ k) / (1 - t))) =
          ∑ k ∈ range (n + 1),
            ∫ t in (0 : ℝ)..1,
              (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - t ^ k) / (1 - t)) := by
      refine intervalIntegral_finset_sum_zero_one _ _ fun k _ ↦ ?_
      have hint_k : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ range k, t ^ j) volume 0 1 :=
        intervalIntegrable_finset_sum_zero_one (range k) _ fun j _ ↦
          (continuous_pow j).intervalIntegrable 0 1
      have hae : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
          (1 - t ^ k) / (1 - t) = ∑ j ∈ range k, t ^ j := by
        filter_upwards [ae_ne_one] with t ht _
        rw [geom_sum_eq ht]
        have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
        have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
        field_simp [h1mt, htm1]
        ring
      have hae_restrict : (fun t : ℝ ↦ ∑ j ∈ range k, t ^ j) =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
          fun t : ℝ ↦ (1 - t ^ k) / (1 - t) :=
        (ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun t ht hmem ↦ (ht hmem).symm)
      exact (hint_k.congr_ae hae_restrict).const_mul _
    rw [hsum_int]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← harmonicNum_eq_integral]
    ring
  rw [hint_step]
  have hae :
      ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
        (∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - t ^ k) / (1 - t))) =
          (1 - t) ^ (n - 1) := by
    filter_upwards [ae_ne_one] with t ht _
    have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have hbinom1 :
        (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) = 0 := by
      rw [← add_pow (-1 : ℝ) 1 n]
      simp [hn.ne']
    have hbinomt :
        (∑ k ∈ range (n + 1), (-t) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) =
          (1 - t) ^ n := by
      rw [← add_pow (-t) 1 n]
      ring
    have hsplit :
        (∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - t ^ k) / (1 - t))) =
          (-(∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) +
            (∑ k ∈ range (n + 1), (-t) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ))) /
            (1 - t) := by
      rw [← sum_neg_distrib, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ (-1 : ℝ), neg_eq_neg_one_mul t, mul_pow]
      field_simp [h1mt]
      ring
    rw [hsplit, hbinom1, hbinomt, neg_zero, zero_add]
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [h1mt]
  rw [intervalIntegral.integral_congr_ae hae]
  have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1)) = ∫ t in (0 : ℝ)..1, t ^ (n - 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (n - 1)) (1 : ℝ)]
    norm_num
  rw [hsub, integral_pow]
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => simp

/-! ### Series Convolution -/

private lemma summable_norm_exp_term (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖x ^ n / (n.factorial : ℝ)‖) := by
  simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial |x|

private lemma summable_pow_div_mul_factorial (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
  refine Summable.of_norm (((Real.summable_pow_div_factorial |x|).mul_left |x|).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast, Nat.abs_cast, pow_succ']
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  calc |x| * |x| ^ n / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
    _ ≤ |x| * |x| ^ n / ((n + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfac_pos (le_mul_of_one_le_left hfac_pos.le h1)
    _ = |x| * (|x| ^ n / ((n + 1).factorial : ℝ)) := by ring
    _ ≤ |x| * (|x| ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) n)
          (Nat.cast_pos.mpr (Nat.factorial_pos n))
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))))
        (abs_nonneg x)

/-- Absolute summability of $\sum_{n \ge 0} \frac{(-1)^{n+1} H_n x^n}{n!}$. -/
theorem summable_norm_harmonic_exp_term (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)‖) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun n : ℕ ↦ |x| * (|x| ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial |x|).mul_left |x|
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (harmonicNum_nonneg (n + 1)), norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hle : harmonicNum (n + 1) ≤ ((n + 1 : ℕ) : ℝ) := harmonicNum_le_natCast (n + 1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  calc harmonicNum (n + 1) * (|x| * |x| ^ n) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
    _ ≤ ((n + 1 : ℕ) : ℝ) * (|x| * |x| ^ n) / (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
    _ = |x| * (|x| ^ n / (n.factorial : ℝ)) := by
      field_simp [hpos.ne']

/-- Summability of $\sum_{n \ge 0} \frac{(-1)^{n+1} H_n x^n}{n!}$. -/
theorem summable_harmonic_exp_term (x : ℝ) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) :=
  (summable_norm_harmonic_exp_term x).of_norm

/-- Cauchy series convolution:
$e^x \sum_{n=0}^\infty \frac{(-1)^{n+1} H_n x^n}{n!} =
\sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$. -/
theorem exp_mul_tsum_harmonicNum_eq (x : ℝ) :
    Real.exp x *
        (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * harmonicNum n * x ^ n / (n.factorial : ℝ)) =
      ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_exp_term x) (summable_norm_harmonic_exp_term x)]
  have hanti :
      ∀ m : ℕ,
        (∑ kl ∈ antidiagonal m,
          (x ^ kl.1 / (kl.1.factorial : ℝ)) *
            ((-1 : ℝ) ^ (kl.2 + 1) * harmonicNum kl.2 * x ^ kl.2 / (kl.2.factorial : ℝ))) =
          (x ^ m / (m.factorial : ℝ)) *
            ∑ k ∈ range (m + 1), (m.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1) := by
    intro m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, ← Finset.sum_flip]
    refine sum_congr rfl fun k hk ↦ ?_
    dsimp only
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hpow : x ^ (m - k) * x ^ k = x ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hch_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hfac_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac_mk : ((m - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    rw [Nat.sub_sub_self hkm]
    calc (x ^ (m - k) / ((m - k).factorial : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) * harmonicNum k * x ^ k / (k.factorial : ℝ))
      _ = (x ^ (m - k) * x ^ k) * (harmonicNum k * (-1 : ℝ) ^ (k + 1)) /
            ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by ring
      _ = x ^ m * ((m.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1)) /
            ((m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
          rw [hpow]
          field_simp [hch_ne, hfac_k, hfac_mk]
      _ = (x ^ m / (m.factorial : ℝ)) *
            ((m.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1)) := by
          rw [hchoose]; ring
  simp_rw [hanti]
  have hsum_main :
      Summable (fun m : ℕ ↦
        (x ^ m / (m.factorial : ℝ)) *
          ∑ k ∈ range (m + 1), (m.choose k : ℝ) * harmonicNum k * (-1 : ℝ) ^ (k + 1)) := by
    have hsub :
        Summable (fun m : ℕ ↦
          if m = 0 then (0 : ℝ)
          else x ^ m / (((m : ℝ) * (m.factorial : ℝ)))) := by
      rw [← summable_nat_add_iff 1]
      simpa using summable_pow_div_mul_factorial x
    refine hsub.congr fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [sum_choose_mul_harmonicNum (Nat.succ_pos k)]
      ring
  rw [Summable.tsum_eq_zero_add hsum_main]
  rw [sum_range_one]
  simp only [Nat.choose_self, Nat.cast_one, harmonicNum_zero, mul_zero, zero_mul, zero_add]
  refine tsum_congr (α := ℝ) fun n ↦ ?_
  rw [sum_choose_mul_harmonicNum (Nat.succ_pos n)]
  ring

/-! ### Repeated Antiderivatives of $1/t$ and Lemma 1 -/

/-- The $n$-fold antiderivative $\Phi_n(t) = \frac{t^n}{n!} (\log|t| - H_n)$ of $1/t$. -/
@[expose] noncomputable def iteratedLogAntideriv (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n / (n.factorial : ℝ) * (Real.log |t| - harmonicNum n)

/-- Definitional unfolding lemma for `iteratedLogAntideriv`. -/
lemma iteratedLogAntideriv_def :
    iteratedLogAntideriv = fun (n : ℕ) (t : ℝ) ↦
      t ^ n / (n.factorial : ℝ) * (Real.log |t| - harmonicNum n) := rfl

/-- Pointwise evaluation of `iteratedLogAntideriv`. -/
@[simp]
lemma iteratedLogAntideriv_apply (n : ℕ) (t : ℝ) :
    iteratedLogAntideriv n t =
      t ^ n / (n.factorial : ℝ) * (Real.log |t| - harmonicNum n) := rfl

/-- Value of `iteratedLogAntideriv` at $t = 1$: $\Phi_n(1) = -H_n / n!$. -/
lemma iteratedLogAntideriv_one (n : ℕ) :
    iteratedLogAntideriv n 1 = -harmonicNum n / (n.factorial : ℝ) := by
  simp only [iteratedLogAntideriv_apply, one_pow, abs_one, Real.log_one, zero_sub]
  ring

/-- Base derivative $\frac{d}{dt} \Phi_0(t) = \frac{1}{t}$ for $t \ne 0$. -/
lemma hasDerivAt_iteratedLogAntideriv_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (iteratedLogAntideriv 0) (1 / t) t := by
  have hev : iteratedLogAntideriv 0 =ᶠ[𝓝 t] Real.log := by
    filter_upwards [isOpen_ne.mem_nhds ht] with u (hu : u ≠ 0)
    simp [iteratedLogAntideriv_def, Real.log_abs]
  exact ((Real.hasDerivAt_log ht).congr_of_eventuallyEq hev).congr_deriv (one_div t).symm

/-- Inductive derivative $\frac{d}{dt} \Phi_{n+1}(t) = \Phi_n(t)$ for $t \ne 0$. -/
lemma hasDerivAt_iteratedLogAntideriv (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (iteratedLogAntideriv (n + 1)) (iteratedLogAntideriv n t) t := by
  have hev :
      iteratedLogAntideriv (n + 1) =ᶠ[𝓝 t]
        fun u : ℝ ↦
          (u ^ (n + 1) / ((n + 1).factorial : ℝ)) * (Real.log u - harmonicNum (n + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds ht] with u (hu : u ≠ 0)
    simp [iteratedLogAntideriv_def, Real.log_abs]
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1) / ((n + 1).factorial : ℝ))
      (t ^ n / (n.factorial : ℝ)) t := by
    refine ((hasDerivAt_pow (n + 1) t).div_const _).congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp [hn1, hfac]
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log u - harmonicNum (n + 1)) t⁻¹ t :=
    (Real.hasDerivAt_log ht).sub_const _
  refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [iteratedLogAntideriv_apply, harmonicNum_succ]
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', Real.log_abs]
  push_cast
  field_simp [ht, hn1, hfac]
  ring

private lemma continuousOn_iteratedLogAntideriv_of_not_mem (n : ℕ) {a b : ℝ}
    (h0 : (0 : ℝ) ∉ uIcc a b) :
    ContinuousOn (iteratedLogAntideriv n) (uIcc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
  have hcont_log : ContinuousAt (fun u : ℝ ↦ Real.log |u|) t :=
    (Real.continuousAt_log (abs_ne_zero.mpr ht0)).comp continuous_abs.continuousAt
  exact (((continuous_pow n).continuousAt.div_const _).mul
    (hcont_log.sub continuousAt_const)).continuousWithinAt

/-- Finite $N$-step integration by parts for $\int_a^b \frac{g(t)}{t}\,dt$ on any interval
avoiding $0$:
$\int_a^b \frac{g(t)}{t}\,dt =
\sum_{n=0}^N (-1)^n \bigl(g^{(n)}(b)\Phi_n(b) - g^{(n)}(a)\Phi_n(a)\bigr) +
(-1)^{N+1} \int_a^b g^{(N+1)}(t)\Phi_N(t)\,dt$. -/
theorem integral_div_eq_sum_iteratedDeriv_add_remainder_of_not_mem {g : ℝ → ℝ} (N : ℕ)
    (hg : ContDiff ℝ (N + 1) g) {a b : ℝ} (h0 : (0 : ℝ) ∉ uIcc a b) :
    (∫ t in a..b, g t / t) =
      (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
        (iteratedDeriv n g b * iteratedLogAntideriv n b -
          iteratedDeriv n g a * iteratedLogAntideriv n a)) +
      (-1 : ℝ) ^ (N + 1) *
        ∫ t in a..b, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t := by
  have hnonzero : ∀ t ∈ uIcc a b, t ≠ 0 := fun t ht h ↦ h0 (h ▸ ht)
  induction N with
  | zero =>
    have hd_g : ∀ t ∈ uIcc a b, HasDerivAt g (iteratedDeriv 1 g t) t := by
      intro t _
      rw [iteratedDeriv_one]
      exact (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hd_phi : ∀ t ∈ uIcc a b, HasDerivAt (iteratedLogAntideriv 0) (1 / t) t :=
      fun t ht ↦ hasDerivAt_iteratedLogAntideriv_zero (hnonzero t ht)
    have hint_g' : IntervalIntegrable (iteratedDeriv 1 g) volume a b := by
      rw [iteratedDeriv_one]
      exact (hg.continuous_deriv le_rfl).intervalIntegrable a b
    have hint_phi' : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume a b :=
      ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id hnonzero)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_g hd_phi hint_g' hint_phi'
    have hcongr : (∫ t in a..b, g t / t) = ∫ t in a..b, g t * (1 / t) :=
      intervalIntegral.integral_congr fun t _ ↦ div_eq_mul_one_div (g t) t
    rw [hcongr, hibp, sum_range_one]
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    ring
  | succ N ih =>
    have hgN : ContDiff ℝ (N + 1) g := hg.of_le (by exact_mod_cast Nat.le_succ (N + 1))
    rw [ih hgN]
    have hd_g : ∀ t ∈ uIcc a b,
        HasDerivAt (iteratedDeriv (N + 1) g) (iteratedDeriv (N + 2) g t) t := by
      intro t _
      rw [iteratedDeriv_succ (n := N + 1)]
      have hdiff : Differentiable ℝ (iteratedDeriv (N + 1) g) :=
        hg.differentiable_iteratedDeriv (N + 1) (by exact_mod_cast Nat.lt_succ_self (N + 1))
      exact (hdiff t).hasDerivAt
    have hd_phi : ∀ t ∈ uIcc a b,
        HasDerivAt (iteratedLogAntideriv (N + 1)) (iteratedLogAntideriv N t) t :=
      fun t ht ↦ hasDerivAt_iteratedLogAntideriv N (hnonzero t ht)
    have hint_g' : IntervalIntegrable (iteratedDeriv (N + 2) g) volume a b :=
      (hg.continuous_iteratedDeriv (N + 2) le_rfl).intervalIntegrable a b
    have hint_phi' : IntervalIntegrable (iteratedLogAntideriv N) volume a b :=
      (continuousOn_iteratedLogAntideriv_of_not_mem N h0).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_g hd_phi hint_g' hint_phi'
    rw [hibp, sum_range_succ _ (N + 1)]
    simp only [pow_succ']
    ring

/-- Finite $N$-step integration by parts for $\int_1^x \frac{g(t)}{t}\,dt$ ($x > 0$):
$\int_1^x \frac{g(t)}{t}\,dt =
\sum_{n=0}^N (-1)^n g^{(n)}(x) \Phi_n(x) +
\sum_{n=0}^N \frac{(-1)^n H_n g^{(n)}(1)}{n!} +
(-1)^{N+1} \int_1^x g^{(N+1)}(t) \Phi_N(t)\,dt$. -/
theorem integral_div_eq_sum_iteratedDeriv_add_remainder {g : ℝ → ℝ} (N : ℕ)
    (hg : ContDiff ℝ (N + 1) g) {x : ℝ} (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, g t / t) =
      (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
      (∑ n ∈ range (N + 1),
        (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
      (-1 : ℝ) ^ (N + 1) *
        ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t := by
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) x := by
    intro hmem
    rcases le_total (1 : ℝ) x with h1x | hx1
    · rw [uIcc_of_le h1x] at hmem; linarith [hmem.1]
    · rw [Set.uIcc_comm, uIcc_of_le hx1] at hmem; linarith [hmem.1]
  rw [integral_div_eq_sum_iteratedDeriv_add_remainder_of_not_mem N hg h0]
  have hsplit :
      (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
        (iteratedDeriv n g x * iteratedLogAntideriv n x -
          iteratedDeriv n g 1 * iteratedLogAntideriv n 1)) =
      (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
      (∑ n ∈ range (N + 1),
        (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [iteratedLogAntideriv_one]
    ring
  rw [hsplit]

private lemma iteratedDeriv_ofReal_eq_of_entire {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hgG : ∀ t : ℝ, G t = (g t : ℂ))
    (hg_smooth : ContDiff ℝ ⊤ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv n G (t : ℂ) = ((iteratedDeriv n g t : ℝ) : ℂ) := by
  induction n generalizing t with
  | zero => simp [hgG t]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hGn_diff : Differentiable ℂ (iteratedDeriv n G) :=
      (hG.contDiff (n := (⊤ : WithTop ℕ∞))).differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    have hdC : HasDerivAt (fun u : ℝ ↦ iteratedDeriv n G (u : ℂ))
        (deriv (iteratedDeriv n G) (t : ℂ)) t := by
      simpa using (hGn_diff (t : ℂ)).hasDerivAt.comp_ofReal
    have hdR : HasDerivAt (fun u : ℝ ↦ ((iteratedDeriv n g u : ℝ) : ℂ))
        ((deriv (iteratedDeriv n g) t : ℝ) : ℂ) t := by
      have hgn_diff : Differentiable ℝ (iteratedDeriv n g) :=
        hg_smooth.differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
      exact (hgn_diff t).hasDerivAt.ofReal_comp
    have hfun : (fun u : ℝ ↦ iteratedDeriv n G (u : ℂ)) =
        fun u : ℝ ↦ ((iteratedDeriv n g u : ℝ) : ℂ) := funext ih
    rw [hfun] at hdC
    exact hdC.unique hdR

private lemma exists_cauchy_bound_on_Icc {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (a b R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t ∈ Icc a b,
      ‖iteratedDeriv n G (t : ℂ)‖ ≤ (n.factorial : ℝ) * C / R ^ n := by
  let M : ℝ := max |a| |b| + R + 1
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall (0 : ℂ) M
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn hG.continuous.continuousOn
  let B : ℝ := max C₀ 0
  refine ⟨B, le_max_right _ _, fun n t ht ↦ ?_⟩
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := B) n hR
    hG.differentiableOn.diffContOnCl fun z hz ↦ ?_).trans le_rfl
  refine (hC₀ z ?_).trans (le_max_left _ _)
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have ht_le : ‖(t : ℂ)‖ ≤ max |a| |b| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
    _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
    _ ≤ R + max |a| |b| := by rw [hz]; linarith
    _ ≤ M := by dsimp [M]; linarith

private lemma summable_half_pow_mul_const_add_nat (C L : ℝ) :
    Summable (fun n : ℕ ↦ C * (L + (n : ℝ)) * (1 / 2 : ℝ) ^ n) := by
  have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  refine ((h0.mul_left (C * L)).add (h1.mul_left C)).congr fun n ↦ ?_
  ring

private lemma tendsto_half_pow_mul_quad_zero (C R L : ℝ) :
    Tendsto (fun N : ℕ ↦ C / R * ((N : ℝ) + 1) * (L + (N : ℝ)) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
  have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hsum : Summable (fun N : ℕ ↦ C / R * ((N : ℝ) + 1) * (L + (N : ℝ)) * (1 / 2 : ℝ) ^ N) := by
    refine (((h0.mul_left (C / R * L)).add (h1.mul_left (C / R * (L + 1)))).add
      (h2.mul_left (C / R))).congr fun N ↦ ?_
    ring
  exact hsum.tendsto_atTop_zero

/-- Repaired Lemma 1 for $\int_1^x \frac{g(t)}{t}\,dt$:
when $g : \mathbb{R} \to \mathbb{R}$ extends to an entire function on $\mathbb{C}$ and $x > 0$,
both infinite series converge and
$\int_1^x \frac{g(t)}{t}\,dt =
\sum_{n=0}^\infty (-1)^n g^{(n)}(x) \left(\frac{x^n}{n!}(\log|x| - H_n)\right) +
\sum_{n=0}^\infty \frac{(-1)^n H_n g^{(n)}(1)}{n!}$. -/
theorem integral_div_eq_tsum_iteratedDeriv_of_entire {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hgG : ∀ t : ℝ, G t = (g t : ℂ))
    {x : ℝ} (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, g t / t) =
      (∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x *
        (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
      (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
  have hg_smooth : ContDiff ℝ ⊤ g := by
    have hre : g = fun t : ℝ ↦ (G t).re := by ext t; simp [hgG t]
    rw [hre]
    exact Complex.reCLM.contDiff.comp
      (((hG.contDiff (n := (⊤ : WithTop ℕ∞))).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff)
  let a : ℝ := min 1 x
  let b : ℝ := max 1 x
  let R : ℝ := 2 * max |x| 1 + 2
  have hR : 0 < R := by positivity
  obtain ⟨C, _, hC⟩ := exists_cauchy_bound_on_Icc hG a b R hR
  have hderiv_bound : ∀ n : ℕ, ∀ t ∈ uIcc (1 : ℝ) x,
      |iteratedDeriv n g t| ≤ (n.factorial : ℝ) * C / R ^ n := by
    intro n t ht
    have ht' : t ∈ Icc a b := by
      dsimp [a, b]
      rcases le_total (1 : ℝ) x with h1x | hx1
      · rw [uIcc_of_le h1x] at ht; rw [min_eq_left h1x, max_eq_right h1x]; exact ht
      · rw [Set.uIcc_comm, uIcc_of_le hx1] at ht
        rw [min_eq_right hx1, max_eq_left hx1]; exact ht
    have heq := iteratedDeriv_ofReal_eq_of_entire hG hgG hg_smooth n t
    have hnorm : |iteratedDeriv n g t| = ‖iteratedDeriv n G (t : ℂ)‖ := by
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hC n t ht'
  let L : ℝ := max |Real.log x| 1
  have hlog_bound : ∀ t ∈ uIcc (1 : ℝ) x, |Real.log (|t|)| ≤ L := by
    intro t ht
    rcases le_total (1 : ℝ) x with h1x | hx1
    · rw [uIcc_of_le h1x] at ht
      have h1t : (1 : ℝ) ≤ t := ht.1
      have htpos : 0 < t := by linarith
      rw [abs_of_pos htpos, abs_of_nonneg (Real.log_nonneg h1t)]
      exact (Real.log_le_log htpos ht.2).trans
        ((le_abs_self (Real.log x)).trans (le_max_left _ _))
    · rw [Set.uIcc_comm, uIcc_of_le hx1] at ht
      have ht1 : t ≤ (1 : ℝ) := ht.2
      have htpos : 0 < t := by linarith [ht.1]
      rw [abs_of_pos htpos, abs_of_nonpos (Real.log_nonpos htpos.le ht1)]
      have hle : -Real.log t ≤ -Real.log x := neg_le_neg (Real.log_le_log hx ht.1)
      exact hle.trans ((neg_le_abs (Real.log x)).trans (le_max_left _ _))
  have ht_half_R : ∀ t ∈ uIcc (1 : ℝ) x, |t| ≤ R / 2 := by
    intro t ht
    rcases le_total (1 : ℝ) x with h1x | hx1
    · rw [uIcc_of_le h1x] at ht
      rw [abs_of_pos (by linarith [ht.1])]
      dsimp [R]; linarith [ht.2, le_abs_self x, le_max_left |x| 1]
    · rw [Set.uIcc_comm, uIcc_of_le hx1] at ht
      rw [abs_of_pos (by linarith [ht.1])]
      dsimp [R]; linarith [ht.2, le_max_right |x| 1]
  have hterm_bound : ∀ (n m : ℕ), ∀ t ∈ uIcc (1 : ℝ) x,
      |iteratedDeriv m g t * iteratedLogAntideriv n t| ≤
        ((m.factorial : ℝ) * C / R ^ m) * ((R / 2) ^ n / (n.factorial : ℝ) * (L + (n : ℝ))) := by
    intro n m t ht
    rw [abs_mul, iteratedLogAntideriv_apply, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hlog_hn : |Real.log (|t|) - harmonicNum n| ≤ L + (n : ℝ) := by
      calc |Real.log (|t|) - harmonicNum n|
        _ ≤ |Real.log (|t|)| + |harmonicNum n| := abs_sub _ _
        _ ≤ L + (n : ℝ) := by
          rw [abs_of_nonneg (harmonicNum_nonneg n)]
          exact add_le_add (hlog_bound t ht) (harmonicNum_le_natCast n)
    have hphi_bound :
        |t| ^ n / (n.factorial : ℝ) * |Real.log (|t|) - harmonicNum n| ≤
          (R / 2) ^ n / (n.factorial : ℝ) * (L + (n : ℝ)) := by
      refine mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) (ht_half_R t ht) n)
          (Nat.cast_nonneg _))
        hlog_hn (abs_nonneg _) (by positivity)
    exact mul_le_mul (hderiv_bound m t ht) hphi_bound (by positivity) (by positivity)
  have hhalf_two : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
    intro n; rw [← mul_pow]; norm_num
  have hsum1 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) := by
    refine Summable.of_norm ((summable_half_pow_mul_const_add_nat C L).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hle := hterm_bound n n x right_mem_uIcc
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine hle.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp [hR.ne', hfac]
    calc C * (L + (n : ℝ))
      _ = C * (L + (n : ℝ)) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ n * (L + (n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
  have hsum2 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
    refine Summable.of_norm ((summable_half_pow_mul_const_add_nat C L).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have heq :
        (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ) =
          -((-1 : ℝ) ^ n * iteratedDeriv n g 1 * iteratedLogAntideriv n 1) := by
      rw [iteratedLogAntideriv_one]; ring
    rw [heq, norm_neg, Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have hle := hterm_bound n n 1 left_mem_uIcc
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine hle.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp [hR.ne', hfac]
    calc C * (L + (n : ℝ))
      _ = C * (L + (n : ℝ)) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ n * (L + (n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
  have hrem_tendsto :
      Tendsto
        (fun N : ℕ ↦
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_half_pow_mul_quad_zero C R L).mul_const |x - 1|)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C / R * ((N : ℝ) + 1) * (L + (N : ℝ)) * (1 / 2 : ℝ) ^ N) fun t ht ↦ ?_).trans
      (le_of_eq (by rw [one_div, inv_pow]))
    rw [Real.norm_eq_abs]
    have hle := hterm_bound N (N + 1) t (Set.uIoc_subset_uIcc ht)
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    refine hle.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ R, div_pow]
    push_cast
    field_simp [hR.ne', hfac]
    calc C * (L + (N : ℝ))
      _ = C * (L + (N : ℝ)) * ((1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N) := by
        rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ N * (L + (N : ℝ)) * (1 / 2 : ℝ) ^ N := by ring
  have hpartial :
      Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
        atTop
        (𝓝 ((∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑' n : ℕ,
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) + 0)) :=
    ((hsum1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
      (hsum2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).add hrem_tendsto
  have hconst :
      Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
        atTop (𝓝 (∫ t in (1 : ℝ)..x, g t / t)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    exact integral_div_eq_sum_iteratedDeriv_add_remainder N (hg_smooth.of_le le_top) hx
  have huniq := tendsto_nhds_unique hconst hpartial
  simpa only [add_zero, iteratedLogAntideriv_apply] using huniq

/-- Repaired Lemma 1 for an entire function $f : \mathbb{R} \to \mathbb{R}$
and $x > 0$: setting $g(t) = t f(t)$,
$\int_1^x f(t)\,dt =
\sum_{n=0}^\infty (-1)^n g^{(n)}(x) \left(\frac{x^n}{n!}(\log|x| - H_n)\right) +
\sum_{n=0}^\infty \frac{(-1)^n H_n g^{(n)}(1)}{n!}$. -/
theorem integral_eq_tsum_iteratedDeriv_of_entire {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hfF : ∀ t : ℝ, F t = (f t : ℂ))
    {x : ℝ} (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, f t) =
      (∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ t * f t) x *
        (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
      (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n *
        iteratedDeriv n (fun t ↦ t * f t) 1 / (n.factorial : ℝ)) := by
  have hcongr : (∫ t in (1 : ℝ)..x, f t) = ∫ t in (1 : ℝ)..x, (t * f t) / t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htpos : 0 < t := by
      rcases le_total (1 : ℝ) x with h1x | hx1
      · rw [uIcc_of_le h1x] at ht; linarith [ht.1]
      · rw [Set.uIcc_comm, uIcc_of_le hx1] at ht; linarith [ht.1]
    exact (mul_div_cancel_left₀ (f t) htpos.ne').symm
  rw [hcongr]
  refine integral_div_eq_tsum_iteratedDeriv_of_entire (G := fun z : ℂ ↦ z * F z)
    (differentiable_id.mul hF) (fun t ↦ by simp [hfF t]) hx

private lemma intervalIntegrable_iteratedLogAntideriv (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (iteratedLogAntideriv n) volume a b := by
  have hcongr : iteratedLogAntideriv n =
      fun t : ℝ ↦ (Real.log t - harmonicNum n) * (t ^ n / (n.factorial : ℝ)) := by
    ext t
    simp [iteratedLogAntideriv_def, Real.log_abs]
    ring
  rw [hcongr]
  exact (intervalIntegral.intervalIntegrable_log'.sub intervalIntegrable_const).mul_continuousOn
    ((continuous_pow n).div_const _).continuousOn

private lemma tendsto_mul_log_abs_zero :
    Tendsto (fun u : ℝ ↦ u * Real.log |u|) (𝓝 0) (𝓝 0) := by
  have hcongr : (fun u : ℝ ↦ u * Real.log |u|) = fun u : ℝ ↦ u * Real.log u := by
    ext u; rw [Real.log_abs]
  rw [hcongr]
  simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto

private lemma tendsto_intervalIntegral_left_nhdsGT_zero_of_pos {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [Set.uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [Set.uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

private lemma tendsto_intervalIntegral_neg_right_nhdsGT_zero {f : ℝ → ℝ} {x : ℝ} (hx : x < 0)
    (hint : IntervalIntegrable f volume x 0) :
    Tendsto (fun δ : ℝ ↦ ∫ t in x..(-δ), f t) (𝓝[>] 0) (𝓝 (∫ t in x..(0 : ℝ), f t)) := by
  let g : ℝ → ℝ := fun u : ℝ ↦ f (-u)
  have hint_g : IntervalIntegrable g volume 0 (-x) := by
    have hc : IntervalIntegrable (fun u : ℝ ↦ f (0 - u)) volume (0 - x) (0 - 0) :=
      hint.comp_sub_left 0
    simpa [g] using hc.symm
  have hlim := tendsto_intervalIntegral_left_nhdsGT_zero_of_pos (neg_pos.mpr hx) hint_g
  have heq : ∀ δ : ℝ, (∫ t in x..(-δ), f t) = ∫ u in δ..(-x), g u := by
    intro δ
    have hc := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ f (-u)) (a := x) (b := -δ)
    simp [g] at hc ⊢
  simp_rw [heq]
  have h0 : (∫ t in x..(0 : ℝ), f t) = ∫ u in (0 : ℝ)..(-x), g u := by
    have hc := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ f (-u)) (a := x) (b := 0)
    simp [g] at hc ⊢
  rw [h0]
  exact hlim

private lemma tendsto_boundary_diff_zero {g : ℝ → ℝ} (N : ℕ) (hg : ContDiff ℝ (N + 1) g)
    (n : ℕ) (hn : n ≤ N) :
    Tendsto
      (fun ε : ℝ ↦
        iteratedDeriv n g ε * iteratedLogAntideriv n ε -
          iteratedDeriv n g (-ε) * iteratedLogAntideriv n (-ε))
      (𝓝[>] 0) (𝓝 0) := by
  cases n with
  | zero =>
    have hd : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiable (by positivity)).differentiableAt.hasDerivAt
    have hpos_slope : Tendsto (fun ε : ℝ ↦ (g ε - g 0) / ε) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      (hd.tendsto_slope_zero_right).congr fun ε ↦ by simp [div_eq_inv_mul]
    have hneg_slope : Tendsto (fun ε : ℝ ↦ (g (-ε) - g 0) / (-ε)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
      have h0 : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 (deriv g 0)) := hasDerivAt_iff_tendsto_slope.mp hd
      have hmap : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact neg_ne_zero.mpr hε.ne'
      exact (h0.comp hmap).congr fun ε ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    have hprod := ((hpos_slope.add hneg_slope).mul hmul_log)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [iteratedDeriv_zero, iteratedLogAntideriv_apply, pow_zero,
      harmonicNum_zero, sub_zero, abs_neg, abs_of_pos hε]
    field_simp [hε.ne']
    ring
  | succ m =>
    have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_le.mpr (hn.trans (Nat.le_succ N))
    have hcont : ContinuousAt (iteratedDeriv (m + 1) g) 0 :=
      (hg.continuous_iteratedDeriv (m + 1) hm1).continuousAt
    have hphi : Tendsto (iteratedLogAntideriv (m + 1)) (𝓝 0) (𝓝 0) := by
      have heq : iteratedLogAntideriv (m + 1) =
          fun u : ℝ ↦
            (u ^ m / ((m + 1).factorial : ℝ)) * (u * Real.log |u| - u * harmonicNum (m + 1)) := by
        ext u
        rw [iteratedLogAntideriv_apply, pow_succ]
        ring
      rw [heq]
      have h1 : Tendsto (fun u : ℝ ↦ u ^ m / ((m + 1).factorial : ℝ)) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ m / ((m + 1).factorial : ℝ))) :=
        (((continuous_pow m).div_const _).continuousAt (x := (0 : ℝ))).tendsto
      have h2 : Tendsto (fun u : ℝ ↦ u * Real.log |u| - u * harmonicNum (m + 1)) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_mul_log_abs_zero.sub
          (((continuous_id.mul continuous_const).continuousAt (x := (0 : ℝ))).tendsto)
      simpa using h1.mul h2
    have hpos : Tendsto
        (fun ε : ℝ ↦ iteratedDeriv (m + 1) g ε * iteratedLogAntideriv (m + 1) ε)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hcont.tendsto.mul hphi).mono_left nhdsWithin_le_nhds
    have hneg : Tendsto
        (fun ε : ℝ ↦ iteratedDeriv (m + 1) g (-ε) * iteratedLogAntideriv (m + 1) (-ε))
        (𝓝[>] 0) (𝓝 0) := by
      have hmap : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      have hc := (hcont.tendsto.mul hphi).comp hmap
      rw [mul_zero] at hc
      exact hc
    simpa using hpos.sub hneg

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, f i ε) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Finite $N$-step integration by parts for the Cauchy principal value
$\dashint_1^x \frac{g(t)}{t}\,dt = -\dashint_x^1 \frac{g(t)}{t}\,dt$ when $x < 0$. -/
theorem tendsto_neg_cauchyPVApprox_div_eq_sum_iteratedDeriv_add_remainder {g : ℝ → ℝ} (N : ℕ)
    (hg : ContDiff ℝ (N + 1) g) {x : ℝ} (hx : x < 0) :
    Tendsto
      (fun ε : ℝ ↦ -cauchyPVApprox (fun t : ℝ ↦ g t / t) (x : EReal) (1 : EReal) 0 ε)
      (𝓝[>] 0)
      (𝓝 ((∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
        (∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
        (-1 : ℝ) ^ (N + 1) *
          ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)) := by
  let R : ℝ → ℝ := fun t ↦ iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t
  have hR_int : IntervalIntegrable R volume x 1 :=
    (intervalIntegrable_iteratedLogAntideriv N x 1).continuousOn_mul
      (hg.continuous_iteratedDeriv (N + 1) le_rfl).continuousOn
  have hR_int_x0 : IntervalIntegrable R volume x 0 :=
    hR_int.mono_set (by
      rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le (by linarith : x ≤ 1)]
      exact Icc_subset_Icc_right zero_le_one)
  have hR_int_01 : IntervalIntegrable R volume 0 1 :=
    hR_int.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by linarith : x ≤ 1)]
      exact Icc_subset_Icc_left hx.le)
  have hrem_lim :
      Tendsto (fun ε : ℝ ↦ (-1 : ℝ) ^ (N + 1) * -((∫ t in x..(-ε), R t) + ∫ t in ε..1, R t))
        (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ (N + 1) * ∫ t in (1 : ℝ)..x, R t)) := by
    have h1 := tendsto_intervalIntegral_neg_right_nhdsGT_zero hx hR_int_x0
    have h2 := tendsto_intervalIntegral_left_nhdsGT_zero_of_pos zero_lt_one hR_int_01
    have hsum := (h1.add h2).neg.const_mul ((-1 : ℝ) ^ (N + 1))
    have hadd : (∫ t in x..(0 : ℝ), R t) + ∫ t in (0 : ℝ)..1, R t = ∫ t in x..1, R t :=
      intervalIntegral.integral_add_adjacent_intervals hR_int_x0 hR_int_01
    rw [hadd, intervalIntegral.integral_symm 1 x, neg_neg] at hsum
    exact hsum
  have hbd_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
            (iteratedDeriv n g ε * iteratedLogAntideriv n ε -
              iteratedDeriv n g (-ε) * iteratedLogAntideriv n (-ε)))
        (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_finset_sum_zero (range (N + 1)) _ fun n hn ↦ ?_
    simpa using (tendsto_boundary_diff_zero N hg n (Nat.lt_succ_iff.mp (mem_range.mp hn))).const_mul
      ((-1 : ℝ) ^ n)
  have htot :
      Tendsto
        (fun ε : ℝ ↦
          ((∑ n ∈ range (N + 1),
              (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
            (∑ n ∈ range (N + 1),
              (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ))) +
          (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
            (iteratedDeriv n g ε * iteratedLogAntideriv n ε -
              iteratedDeriv n g (-ε) * iteratedLogAntideriv n (-ε))) +
          ((-1 : ℝ) ^ (N + 1) * -((∫ t in x..(-ε), R t) + ∫ t in ε..1, R t)))
        (𝓝[>] 0)
        (𝓝 ((∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
          (-1 : ℝ) ^ (N + 1) * ∫ t in (1 : ℝ)..x, R t)) := by
    simpa using ((tendsto_const_nhds.add hbd_lim).add hrem_lim)
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (neg_pos.mpr hx) zero_lt_one)] with ε hε
  have hεx : ε < -x := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have h0_left : (0 : ℝ) ∉ uIcc x (-ε) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro hm; linarith [hm.2, hε.1]
  have h0_right : (0 : ℝ) ∉ uIcc ε 1 := by
    rw [Set.uIcc_of_le hε1.le]
    intro hm; linarith [hm.1, hε.1]
  have hleft := integral_div_eq_sum_iteratedDeriv_add_remainder_of_not_mem N hg h0_left
  have hright := integral_div_eq_sum_iteratedDeriv_add_remainder_of_not_mem N hg h0_right
  rw [cauchyPVApprox_apply, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
    cauchyPVUpper_coe, cauchyPVLower_coe, zero_add, zero_sub]
  rw [hright, hleft]
  have hsum_eq :
      -(∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
          (iteratedDeriv n g 1 * iteratedLogAntideriv n 1 -
            iteratedDeriv n g ε * iteratedLogAntideriv n ε) +
        ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
          (iteratedDeriv n g (-ε) * iteratedLogAntideriv n (-ε) -
            iteratedDeriv n g x * iteratedLogAntideriv n x)) =
      ((∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
        (∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ))) +
      (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n *
        (iteratedDeriv n g ε * iteratedLogAntideriv n ε -
          iteratedDeriv n g (-ε) * iteratedLogAntideriv n (-ε))) := by
    rw [← sum_add_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [iteratedLogAntideriv_one]
    ring
  linarith [hsum_eq]

private lemma abs_mul_log_abs_le {M : ℝ} (hM : 1 ≤ M) {t : ℝ} (ht : |t| ≤ M) :
    abs (t * Real.log |t|) ≤ max 2 (M ^ 2) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have habs : 0 < |t| := abs_pos.mpr ht0
    rw [abs_mul]
    rcases le_or_gt |t| 1 with h1 | h1
    · have hlog_nonpos : Real.log |t| ≤ 0 := Real.log_nonpos habs.le h1
      rw [abs_of_nonpos hlog_nonpos]
      have hsqrt_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr habs
      have hsqrt_le : Real.sqrt |t| ≤ 1 := Real.sqrt_le_one.mpr h1
      have hlog_inv : Real.log (|t|⁻¹) = 2 * Real.log ((Real.sqrt |t|)⁻¹) := by
        rw [← Real.log_rpow (inv_pos.mpr hsqrt_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_pow, Real.sq_sqrt habs.le]
      have hle_sqrt : Real.log ((Real.sqrt |t|)⁻¹) ≤ (Real.sqrt |t|)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)]
      have hmul : |t| * (-Real.log |t|) ≤ 2 * Real.sqrt |t| := by
        rw [← Real.log_inv, hlog_inv]
        have hcalc : |t| * (2 * Real.log (Real.sqrt |t|)⁻¹) ≤ |t| * (2 * (Real.sqrt |t|)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sqrt zero_le_two) habs.le
        have hsq : |t| * (2 * (Real.sqrt |t|)⁻¹) = 2 * Real.sqrt |t| := by
          calc |t| * (2 * (Real.sqrt |t|)⁻¹)
            _ = 2 * (Real.sqrt |t| * Real.sqrt |t| * (Real.sqrt |t|)⁻¹) := by
                rw [Real.mul_self_sqrt habs.le]; ring
            _ = 2 * Real.sqrt |t| := by
                rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
        exact hcalc.trans_eq hsq
      exact hmul.trans (by linarith [le_max_left 2 (M ^ 2)])
    · have hlog_nonneg : 0 ≤ Real.log |t| := Real.log_nonneg h1.le
      rw [abs_of_nonneg hlog_nonneg]
      have hlog_le : Real.log |t| ≤ M := by
        linarith [Real.log_le_sub_one_of_pos habs]
      exact (mul_le_mul ht hlog_le hlog_nonneg (by positivity)).trans
        (by nlinarith [le_max_right 2 (M ^ 2)])

/-- Repaired Cauchy-PV Lemma 1 for $\dashint_1^x \frac{g(t)}{t}\,dt =
-\dashint_x^1 \frac{g(t)}{t}\,dt$ when $g : \mathbb{R} \to \mathbb{R}$ extends to an entire
function on $\mathbb{C}$ and $x < 0$. -/
theorem hasCauchyPV_div_neg_tsum_iteratedDeriv_of_entire {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hgG : ∀ t : ℝ, G t = (g t : ℂ))
    {x : ℝ} (hx : x < 0) :
    HasCauchyPV (fun t : ℝ ↦ g t / t) (x : EReal) (1 : EReal) 0
      (-((∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x *
          (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
        (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)))) := by
  have hg_smooth : ContDiff ℝ ⊤ g := by
    have hre : g = fun t : ℝ ↦ (G t).re := by ext t; simp [hgG t]
    rw [hre]
    exact Complex.reCLM.contDiff.comp
      (((hG.contDiff (n := (⊤ : WithTop ℕ∞))).restrict_scalars ℝ).comp
        Complex.ofRealCLM.contDiff)
  have hlim_N : ∀ N : ℕ,
      Tendsto
        (fun ε : ℝ ↦ -cauchyPVApprox (fun t : ℝ ↦ g t / t) (x : EReal) (1 : EReal) 0 ε)
        (𝓝[>] 0)
        (𝓝 ((∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)) :=
    fun N ↦ tendsto_neg_cauchyPVApprox_div_eq_sum_iteratedDeriv_add_remainder N
      (hg_smooth.of_le le_top) hx
  let I : ℝ :=
    (∑ n ∈ range 1, (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
    (∑ n ∈ range 1, (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
    (-1 : ℝ) ^ 1 * ∫ t in (1 : ℝ)..x, iteratedDeriv 1 g t * iteratedLogAntideriv 0 t
  have hconst_N : ∀ N : ℕ,
      (∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
        (∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
        (-1 : ℝ) ^ (N + 1) *
          ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t = I :=
    fun N ↦ tendsto_nhds_unique (hlim_N N) (hlim_N 0)
  let M : ℝ := max |x| 1
  have hM : 1 ≤ M := le_max_right |x| 1
  let R : ℝ := 2 * M + 2
  have hR : 0 < R := by positivity
  have hR2 : 1 ≤ R / 2 := by dsimp [R]; linarith
  obtain ⟨C, hC_nonneg, hC⟩ := exists_cauchy_bound_on_Icc hG x 1 R hR
  have hderiv_bound : ∀ n : ℕ, ∀ t ∈ uIcc (1 : ℝ) x,
      |iteratedDeriv n g t| ≤ (n.factorial : ℝ) * C / R ^ n := by
    intro n t ht
    rw [Set.uIcc_comm, uIcc_of_le (by linarith : x ≤ 1)] at ht
    have heq := iteratedDeriv_ofReal_eq_of_entire hG hgG hg_smooth n t
    have hnorm : |iteratedDeriv n g t| = ‖iteratedDeriv n G (t : ℂ)‖ := by
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hC n t ht
  have ht_M : ∀ t ∈ uIcc (1 : ℝ) x, |t| ≤ M := by
    intro t ht
    rw [Set.uIcc_comm, uIcc_of_le (by linarith : x ≤ 1)] at ht
    rw [abs_le]
    have hx_le : -M ≤ x := by linarith [neg_abs_le x, le_max_left |x| 1]
    exact ⟨by linarith [ht.1], by linarith [ht.2, hM]⟩
  have ht_half_R : ∀ t ∈ uIcc (1 : ℝ) x, |t| ≤ R / 2 := by
    intro t ht
    have := ht_M t ht
    dsimp [R]; linarith
  let L₀ : ℝ := max 2 (M ^ 2)
  let Lx : ℝ := max (abs (Real.log |x|)) 1
  have hhalf_two : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
    intro n; rw [← mul_pow]; norm_num
  have hsum1 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) := by
    refine Summable.of_norm ((summable_half_pow_mul_const_add_nat C Lx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      iteratedLogAntideriv_apply, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hlog_hn : abs (Real.log |x| - harmonicNum n) ≤ Lx + (n : ℝ) := by
      calc abs (Real.log |x| - harmonicNum n)
        _ ≤ abs (Real.log |x|) + |harmonicNum n| := abs_sub _ _
        _ ≤ Lx + (n : ℝ) := by
          rw [abs_of_nonneg (harmonicNum_nonneg n)]
          exact add_le_add (le_max_left _ _) (harmonicNum_le_natCast n)
    have hphi_bound :
        |x| ^ n / (n.factorial : ℝ) * |Real.log |x| - harmonicNum n| ≤
          (R / 2) ^ n / (n.factorial : ℝ) * (Lx + (n : ℝ)) :=
      mul_le_mul
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg x) (ht_half_R x right_mem_uIcc) n) (Nat.cast_nonneg _))
        hlog_hn (abs_nonneg _) (by positivity)
    have hprod := mul_le_mul (hderiv_bound n x right_mem_uIcc) hphi_bound
      (by positivity) (by positivity)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine hprod.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp [hR.ne', hfac]
    calc C * (Lx + (n : ℝ))
      _ = C * (Lx + (n : ℝ)) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ n * (Lx + (n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
  have hsum2 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
    refine Summable.of_norm ((summable_half_pow_mul_const_add_nat C Lx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have heq :
        (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ) =
          -((-1 : ℝ) ^ n * iteratedDeriv n g 1 * iteratedLogAntideriv n 1) := by
      rw [iteratedLogAntideriv_one]; ring
    rw [heq, norm_neg, Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, iteratedLogAntideriv_apply, abs_mul, abs_mul, abs_div, abs_pow,
      Nat.abs_cast]
    have hlog_hn : abs (Real.log |1| - harmonicNum n) ≤ Lx + (n : ℝ) := by
      calc abs (Real.log |1| - harmonicNum n)
        _ ≤ abs (Real.log |1|) + |harmonicNum n| := abs_sub _ _
        _ ≤ Lx + (n : ℝ) := by
          rw [abs_of_nonneg (harmonicNum_nonneg n), abs_one, Real.log_one, abs_zero]
          exact add_le_add (zero_le_one.trans (le_max_right _ _)) (harmonicNum_le_natCast n)
    have hphi_bound :
        |(1 : ℝ)| ^ n / (n.factorial : ℝ) * abs (Real.log |1| - harmonicNum n) ≤
          (R / 2) ^ n / (n.factorial : ℝ) * (Lx + (n : ℝ)) :=
      mul_le_mul
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg 1) (ht_half_R 1 left_mem_uIcc) n) (Nat.cast_nonneg _))
        hlog_hn (abs_nonneg _) (by positivity)
    have hprod := mul_le_mul (hderiv_bound n 1 left_mem_uIcc) hphi_bound
      (by positivity) (by positivity)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine hprod.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp [hR.ne', hfac]
    calc C * (Lx + (n : ℝ))
      _ = C * (Lx + (n : ℝ)) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ n * (Lx + (n : ℝ)) * (1 / 2 : ℝ) ^ n := by ring
  have hrem_tendsto :
      Tendsto
        (fun N : ℕ ↦
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom :
        Tendsto (fun N : ℕ ↦ C / R * ((N : ℝ) + 1) * (L₀ + (N : ℝ)) * (1 / 2 : ℝ) ^ N * |x - 1|)
          atTop (𝓝 0) := by
      simpa using (tendsto_half_pow_mul_quad_zero C R L₀).mul_const |x - 1|
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C / R * ((N : ℝ) + 1) * (L₀ + (N : ℝ)) * (1 / 2 : ℝ) ^ N) fun t ht ↦ ?_).trans
      (le_of_eq (by rw [one_div, inv_pow]))
    rw [Real.norm_eq_abs, abs_mul]
    have ht_uIcc := Set.uIoc_subset_uIcc ht
    have hphi_bound : |iteratedLogAntideriv N t| ≤
        (R / 2) ^ N / (N.factorial : ℝ) * (L₀ + (N : ℝ)) := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN) with ⟨m, rfl⟩
      rw [Nat.succ_eq_add_one]
      rw [iteratedLogAntideriv_apply, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      have hsub_le : |t| ^ (m + 1) * abs (Real.log |t| - harmonicNum (m + 1)) ≤
          |t| ^ m * abs (t * Real.log |t|) + |t| ^ (m + 1) * harmonicNum (m + 1) := by
        calc |t| ^ (m + 1) * abs (Real.log |t| - harmonicNum (m + 1))
          _ ≤ |t| ^ (m + 1) * (abs (Real.log |t|) + |harmonicNum (m + 1)|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
          _ = |t| ^ m * (|t| * abs (Real.log |t|)) + |t| ^ (m + 1) * |harmonicNum (m + 1)| := by
              rw [pow_succ]; ring
          _ = |t| ^ m * abs (t * Real.log |t|) + |t| ^ (m + 1) * harmonicNum (m + 1) := by
              rw [abs_mul, abs_of_nonneg (harmonicNum_nonneg _)]
      have h1 : |t| ^ m * abs (t * Real.log |t|) ≤ (R / 2) ^ (m + 1) * L₀ := by
        have hpow_le : |t| ^ m ≤ (R / 2) ^ (m + 1) :=
          (pow_le_pow_left₀ (abs_nonneg t) (ht_half_R t ht_uIcc) m).trans
            (pow_le_pow_right₀ hR2 (Nat.le_succ m))
        exact mul_le_mul hpow_le (abs_mul_log_abs_le hM (ht_M t ht_uIcc))
          (abs_nonneg _) (by positivity)
      have h2 : |t| ^ (m + 1) * harmonicNum (m + 1) ≤ (R / 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) (ht_half_R t ht_uIcc) (m + 1))
          (harmonicNum_le_natCast (m + 1)) (harmonicNum_nonneg _) (by positivity)
      have hdiv := div_le_div_of_nonneg_right (hsub_le.trans (add_le_add h1 h2))
        (Nat.cast_nonneg ((m + 1).factorial))
      calc |t| ^ (m + 1) / ((m + 1).factorial : ℝ) * abs (Real.log |t| - harmonicNum (m + 1))
        _ = |t| ^ (m + 1) * abs (Real.log |t| - harmonicNum (m + 1)) /
              ((m + 1).factorial : ℝ) := by ring
        _ ≤ ((R / 2) ^ (m + 1) * L₀ + (R / 2) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) /
              ((m + 1).factorial : ℝ) := hdiv
        _ = (R / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) * (L₀ + ((m + 1 : ℕ) : ℝ)) := by ring
    have hprod := mul_le_mul (hderiv_bound (N + 1) t ht_uIcc) hphi_bound
      (abs_nonneg _) (by positivity)
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    refine hprod.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ R, div_pow]
    push_cast
    field_simp [hR.ne', hfac]
    calc C * (L₀ + (N : ℝ))
      _ = C * (L₀ + (N : ℝ)) * ((1 / 2 : ℝ) ^ N * (2 : ℝ) ^ N) := by rw [hhalf_two, mul_one]
      _ = C * (2 : ℝ) ^ N * (L₀ + (N : ℝ)) * (1 / 2 : ℝ) ^ N := by ring
  have hpartial :
      Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑ n ∈ range (N + 1),
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
          (-1 : ℝ) ^ (N + 1) *
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
        atTop
        (𝓝 ((∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
          (∑' n : ℕ,
            (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) + 0)) :=
    ((hsum1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
      (hsum2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).add hrem_tendsto
  have hconst : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * iteratedDeriv n g x * iteratedLogAntideriv n x) +
        (∑ n ∈ range (N + 1),
          (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) +
        (-1 : ℝ) ^ (N + 1) *
          ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * iteratedLogAntideriv N t)
      atTop (𝓝 I) :=
    tendsto_const_nhds.congr (fun N ↦ (hconst_N N).symm)
  have hI_eq :
      I = (∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x *
            (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
          (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
    simpa only [add_zero, iteratedLogAntideriv_apply] using tendsto_nhds_unique hconst hpartial
  refine ⟨EReal.coe_lt_coe_iff.mpr hx, EReal.coe_lt_coe_iff.mpr zero_lt_one, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine ContinuousOn.intervalIntegrable
      (hg_smooth.continuous.continuousOn.div continuousOn_id ?_)
    intro t ht
    rw [zero_add, Set.uIcc_of_le hε.2.le] at ht
    linarith [hε.1, ht.1]
  · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hx)] with ε hε
    refine ContinuousOn.intervalIntegrable
      (hg_smooth.continuous.continuousOn.div continuousOn_id ?_)
    intro t ht
    rw [zero_sub, Set.uIcc_of_le (by linarith [hε.2] : x ≤ -ε)] at ht
    linarith [hε.1, ht.2]
  · have hlim0 :
        Tendsto (fun ε : ℝ ↦ cauchyPVApprox (fun t : ℝ ↦ g t / t) (x : EReal) (1 : EReal) 0 ε)
          (𝓝[>] 0) (𝓝 (-I)) := by
      simpa [I] using (hlim_N 0).neg
    rw [hI_eq] at hlim0
    exact hlim0

/-- Repaired Cauchy-PV Lemma 1 for $-\dashint_x^1 \frac{g(t)}{t}\,dt$ when $g$ extends to an
entire function on $\mathbb{C}$ and $x < 0$:
$-\dashint_x^1 \frac{g(t)}{t}\,dt =
\sum_{n=0}^\infty (-1)^n g^{(n)}(x)\left(\frac{x^n}{n!}(\log|x| - H_n)\right) +
\sum_{n=0}^\infty \frac{(-1)^n H_n g^{(n)}(1)}{n!}$. -/
theorem cauchyPV_div_eq_tsum_iteratedDeriv_of_entire {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hgG : ∀ t : ℝ, G t = (g t : ℂ))
    {x : ℝ} (hx : x < 0) :
    -cauchyPV (fun t : ℝ ↦ g t / t) (x : EReal) (1 : EReal) 0 =
      (∑' n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n g x *
        (x ^ n / (n.factorial : ℝ) * (Real.log |x| - harmonicNum n))) +
      (∑' n : ℕ, (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
  rw [(hasCauchyPV_div_neg_tsum_iteratedDeriv_of_entire hG hgG hx).cauchyPV_eq, neg_neg]

/-! ### Counterexample to Unstrengthened Lemma 1 -/

private lemma iteratedDeriv_sub_two_inv (n : ℕ) {t : ℝ} (ht : t ≠ 2) :
    iteratedDeriv n (fun u : ℝ ↦ (u - 2)⁻¹) t =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (t - 2)⁻¹ ^ (n + 1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun u : ℝ ↦ (u - 2)⁻¹) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (u - 2)⁻¹ ^ (n + 1) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u (hu : u ≠ 2)
      exact ih hu
    have hsub : t - 2 ≠ 0 := sub_ne_zero.mpr ht
    have hd_inv : HasDerivAt (fun u : ℝ ↦ (u - 2)⁻¹) (-((t - 2) ^ 2)⁻¹) t := by
      refine (((hasDerivAt_id t).sub_const (2 : ℝ)).inv hsub).congr_deriv ?_
      simp [neg_div]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ (u - 2)⁻¹ ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (t - 2)⁻¹ ^ n * (-((t - 2) ^ 2)⁻¹)) t :=
      hd_inv.pow (n + 1)
    have hd := (hd_pow.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))).congr_of_eventuallyEq hev
    rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ), pow_succ ((t - 2)⁻¹),
      pow_succ ((t - 2)⁻¹)]
    field_simp [hsub]

private lemma iteratedDeriv_const_one (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) x = if k = 0 then 1 else 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) =
        fun _ : ℝ ↦ if k = 0 then 1 else 0 := funext ih
    rw [hfun, deriv_const]; simp

/-- Counterexample showing that the literal hypotheses of Lemma 1 (`main.tex`, lines 190–196) —
real analyticity of $f$ at $x \in \mathbb{R}$ and $1$ — do not suffice for convergence of the
series: for $f(t) = (t - 2)^{-1}$ and $x = 1/2$, $f$ is real-analytic at both $1/2$ and $1$
(with $1/2 \ne 0$), yet the second series $\sum_{n=0}^\infty \frac{(-1)^n H_n g^{(n)}(1)}{n!}$
for $g(t) = t f(t)$ diverges (`¬ Summable`). -/
theorem lem1_counterexample :
    let f : ℝ → ℝ := fun t ↦ (t - 2)⁻¹
    let g : ℝ → ℝ := fun t ↦ t * f t
    AnalyticAt ℝ f (1 / 2) ∧ AnalyticAt ℝ f 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      ¬ Summable
        (fun n : ℕ ↦ (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)) := by
  intro f g
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · exact (analyticAt_id.sub analyticAt_const).inv (by norm_num)
  · exact (analyticAt_id.sub analyticAt_const).inv (by norm_num)
  · intro hsum
    have htend := hsum.tendsto_atTop_zero
    have hterm : ∀ n : ℕ, 1 ≤ n →
        (-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ) =
          2 * (-1 : ℝ) ^ (n + 1) * harmonicNum n := by
      intro n hn
      have hg_ev : g =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ 1 + 2 * (t - 2)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds (by norm_num : (1 : ℝ) ≠ 2)] with t (ht : t ≠ 2)
        have hsub : t - 2 ≠ 0 := sub_ne_zero.mpr ht
        dsimp [g, f]
        calc t * (t - 2)⁻¹
          _ = ((t - 2) + 2) * (t - 2)⁻¹ := by ring
          _ = (t - 2) * (t - 2)⁻¹ + 2 * (t - 2)⁻¹ := by ring
          _ = 1 + 2 * (t - 2)⁻¹ := by rw [mul_inv_cancel₀ hsub]
      have hderiv_g : iteratedDeriv n g 1 = -2 * (n.factorial : ℝ) := by
        have h1_cd : ContDiffAt ℝ n (fun _ : ℝ ↦ (1 : ℝ)) 1 := contDiffAt_const
        have h2_cd : ContDiffAt ℝ n (fun t : ℝ ↦ 2 * (t - 2)⁻¹) 1 :=
          contDiffAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num)).contDiffAt
        have hconst1 : iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := by
          rw [iteratedDeriv_const_one, ite_eq_right]
          intro h0; omega
        rw [hg_ev.iteratedDeriv_eq, iteratedDeriv_fun_add h1_cd h2_cd, hconst1, zero_add,
          iteratedDeriv_const_mul_field, iteratedDeriv_sub_two_inv n (by norm_num)]
        have hneg1 : ((1 : ℝ) - 2)⁻¹ ^ (n + 1) = (-1 : ℝ) ^ (n + 1) := by norm_num
        rw [hneg1, pow_succ (-1 : ℝ)]
        have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc 2 * ((-1 : ℝ) ^ n * (n.factorial : ℝ) * ((-1 : ℝ) ^ n * (-1 : ℝ)))
          _ = -2 * (n.factorial : ℝ) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) := by ring
          _ = -2 * (n.factorial : ℝ) := by rw [hsq, mul_one]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hderiv_g, pow_succ (-1 : ℝ)]
      field_simp [hfac]
    have hge2 : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ≤ ‖(-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)‖ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hterm n hn, norm_mul, norm_mul, Real.norm_ofNat, norm_pow, norm_neg, norm_one,
        one_pow, mul_one, Real.norm_of_nonneg (harmonicNum_nonneg n)]
      have hh1 : (1 : ℝ) ≤ harmonicNum n := by
        calc (1 : ℝ) = harmonicNum 1 := by norm_num [harmonicNum_def]
          _ ≤ harmonicNum n := harmonicNum_mono hn
      linarith
    have hnorm0 :
        Tendsto
          (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n * harmonicNum n * iteratedDeriv n g 1 / (n.factorial : ℝ)‖)
          atTop (𝓝 0) := by
      simpa using htend.norm
    have hlim : (2 : ℝ) ≤ 0 := ge_of_tendsto hnorm0 hge2
    linarith

end Papers.arxiv_2409_02949
