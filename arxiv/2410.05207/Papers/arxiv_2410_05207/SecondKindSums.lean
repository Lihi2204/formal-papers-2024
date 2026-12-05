module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "New formulas involving
   Bernoulli and Stirling numbers of both kinds", arXiv:2410.05207,
   https://arxiv.org/abs/2410.05207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05207.Preliminaries

/-!
# Closed-Form Sums Involving Bernoulli Numbers of the Second Kind and Stirling Numbers

This module formalizes the second-kind Bernoulli and Stirling number identities of Section 2 of
Bakir Farhi, *New Formulas Involving Bernoulli and Stirling Numbers of Both Kinds*
(`arXiv:2410.05207`), under standard Lean axioms.

Specifically, we establish:
1. Two independent falling-factorial expansions of the normalized polynomial antiderivative
   $\int_0^X t^{\underline{n - 1}} \,\mathrm{d}t$, equating falling-factorial coefficients to obtain
   the closed form $\sum_{k \le i \le n} \frac{s(n - 1, i - 1) S(i, k)}{i} =
   \frac{1}{n} \binom{n}{k} B_{n - k}^*$.
2. The unshifted mixed Stirling sum
   $\sum_{k \le i \le n} \frac{s(n, i) S(i, k)}{i} = (-1)^{n - k} \frac{(n - 1)!}{k!}
   \sum_{\ell = 0}^{n - k} \frac{(-1)^{\ell}}{\ell!} B_{\ell}^*$ by telescoping summation, together
   with its power-series interpretation as $[t^{n - k}] \frac{t}{(1 + t) \log(1 + t)}$.
3. Recovery of $B_n^* = \sum_{i = 0}^n \frac{s(n, i)}{i + 1}$ by specializing the mixed Stirling
   sum to $(n + 1, 1)$.
4. The shifted harmonic Stirling sum
   $\sum_{k = 0}^n \frac{s(n, k)}{k + r} = \sum_{k = 0}^{r - 1} \lambda_{r, n, k} B_{n + k}^*$ for
   all $r \ge 1$ and $n \ge 0$, its integral representation
   $\int_0^1 x^{\underline{n}} x^{r - 1} \,\mathrm{d}x$, explicit closed forms for $r = 1, 2, 3$,
   nontrivial dependence of $\lambda_{r, n, k}$ on $n$ for $r \ge 2$, and a joint non-degenerate
   witness across all Section 2 parameters.

## Main declarations

- **Falling-factorial antiderivative expansions and mixed Stirling–Bernoulli sum**:
  `antideriv_descPochhammer_pred_eq_sum_signedStirlingFirst_stirlingSecond`,
  `antideriv_descPochhammer_pred_eq_sum_choose_bernoulliSecond`,
  `derivative_sum_choose_bernoulliSecond_descPochhammer`,
  `derivative_eq_descPochhammer_pred_iff_stirling`,
  `derivative_eq_descPochhammer_pred_iff_bernoulliSecond`,
  `sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div`.
- **Unshifted mixed Stirling sum and generating-series coefficient**:
  `sum_Icc_signedStirlingFirst_mul_stirlingSecond_div`,
  `coeff_inv_one_add_X_mul_bernoulliSecondPowerSeries`,
  `sum_Icc_signedStirlingFirst_mul_stirlingSecond_div_eq_coeff`.
- **Specialization to $B_n^*$ via Stirling numbers of the second kind**:
  `bernoulliSecond_eq_sum_signedStirlingFirst_div_via_stirlingSecond`.
- **General shifted harmonic first-kind Stirling sum**:
  `bernoulliSecondSumCoeff`, `bernoulliSecondSumCoeff_def`, `bernoulliSecondSumCoeff_one`,
  `bernoulliSecondSumCoeff_two_zero`, `bernoulliSecondSumCoeff_two_one`,
  `bernoulliSecondSumCoeff_three_zero`, `bernoulliSecondSumCoeff_three_one`,
  `bernoulliSecondSumCoeff_three_two`, `bernoulliSecondSumCoeff_self_pred`,
  `bernoulliSecondSumCoeff_eq_zero_of_le`, `integral_descPochhammer_mul_pow`,
  `sum_signedStirlingFirst_div_add`, `sum_signedStirlingFirst_div_add_eq_integral`,
  `sum_signedStirlingFirst_div_add_one`, `sum_signedStirlingFirst_div_add_two`,
  `sum_signedStirlingFirst_div_add_three`, `bernoulliSecondSumCoeff_ne_of_ne`,
  `exists_nontrivial_bernoulli_stirling_witness`.

## Source correspondence

Source file: `main.tex`, Section 2 (`\label{sec2}`, lines 334–440
and 496–559):

- `\label{eq15}` (lines 344–357):
  `antideriv_descPochhammer_pred_eq_sum_signedStirlingFirst_stirlingSecond`,
  `derivative_eq_descPochhammer_pred_iff_stirling`
- `\label{eq16}` (lines 358–376):
  `antideriv_descPochhammer_pred_eq_sum_choose_bernoulliSecond`,
  `derivative_sum_choose_bernoulliSecond_descPochhammer`,
  `derivative_eq_descPochhammer_pred_iff_bernoulliSecond`
- `\label{t4}` (lines 336–382):
  `sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div`
- `\label{c5}` (lines 384–418):
  `sum_Icc_signedStirlingFirst_mul_stirlingSecond_div`
- Section 2 remark on $\frac{t}{(1 + t)\log(1 + t)}$ (lines 420–422):
  `coeff_inv_one_add_X_mul_bernoulliSecondPowerSeries`,
  `sum_Icc_signedStirlingFirst_mul_stirlingSecond_div_eq_coeff`
- `\label{c6}` and remark (lines 426–439):
  `bernoulliSecond_eq_sum_signedStirlingFirst_div_via_stirlingSecond`
- `\label{t6}` (lines 498–538):
  `bernoulliSecondSumCoeff`, `bernoulliSecondSumCoeff_def`, `bernoulliSecondSumCoeff_self_pred`,
  `bernoulliSecondSumCoeff_eq_zero_of_le`, `integral_descPochhammer_mul_pow`,
  `sum_signedStirlingFirst_div_add`, `sum_signedStirlingFirst_div_add_eq_integral`
- Section 2 examples for $r = 1, 2, 3$ (lines 540–554):
  `bernoulliSecondSumCoeff_one`, `bernoulliSecondSumCoeff_two_zero`,
  `bernoulliSecondSumCoeff_two_one`, `bernoulliSecondSumCoeff_three_zero`,
  `bernoulliSecondSumCoeff_three_one`, `bernoulliSecondSumCoeff_three_two`,
  `sum_signedStirlingFirst_div_add_one`, `sum_signedStirlingFirst_div_add_two`,
  `sum_signedStirlingFirst_div_add_three`
- Section 2 remark on $n$-dependence of $\lambda_{r, n, k}$ (lines 556–558):
  `bernoulliSecondSumCoeff_ne_of_ne`, `exists_nontrivial_bernoulli_stirling_witness`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2410_05207

/-! ### 1. Falling-factorial expansions of $\int_0^X t^{\underline{n - 1}} \,\mathrm{d}t$ -/

private lemma descPochhammer_eval_zero_of_pos {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (descPochhammer R k).eval 0 = 0 := by
  cases k with
  | zero => omega
  | succ m => rw [descPochhammer_succ_left, eval_mul, eval_X, zero_mul]

/-- Falling-factorial expansion of the normalized polynomial antiderivative of $X^{\underline{n-1}}$
for $n \ge 1$ in terms of signed Stirling numbers of the first kind and Stirling numbers of the
second kind:
$\int_0^X t^{\underline{n - 1}} \,\mathrm{d}t = \sum_{k=1}^n \left(\sum_{k \le i \le n}
\frac{s(n - 1, i - 1) S(i, k)}{i}\right) X^{\underline{k}}$. -/
theorem antideriv_descPochhammer_pred_eq_sum_signedStirlingFirst_stirlingSecond
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.antideriv (descPochhammer ℚ (n - 1)) =
      ∑ k ∈ Finset.Icc 1 n,
        C (∑ i ∈ Finset.Icc k n,
            (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
              (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
          descPochhammer ℚ k := by
  rw [descPochhammer_eq_sum_signedStirlingFirst_X_pow (R := ℚ) (n - 1),
    ← Polynomial.antiderivLinearMap_apply, map_sum]
  have hstep1 :
      ∑ j ∈ Finset.range (n - 1 + 1),
          Polynomial.antiderivLinearMap
            (C (Nat.signedStirlingFirst (n - 1) j : ℚ) * (X : ℚ[X]) ^ j) =
        ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 i,
            C ((Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
              descPochhammer ℚ k := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [← smul_eq_C_mul, LinearMap.map_smul, Polynomial.antiderivLinearMap_apply,
        Polynomial.antideriv_X_pow, Algebra.algebraMap_self, RingHom.id_apply, smul_smul,
        smul_eq_C_mul, X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℚ) (j + 1),
        Finset.sum_range_succ' _ (j + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
        congr 2
        push_cast
        ring
  rw [hstep1]
  have hcomm :
      ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 i,
            C ((Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
              descPochhammer ℚ k =
        ∑ k ∈ Finset.Icc 1 n,
          ∑ i ∈ Finset.Icc k n,
            C ((Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
              descPochhammer ℚ k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ ↦ ⟨s.2, s.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, k⟩ hs
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hs ⊢
      dsimp only at hs ⊢
      omega
    · rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
      cases h; rfl
    · rintro ⟨k, i⟩ hs
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hs
      refine ⟨⟨i, k⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only at hs ⊢
      omega
  rw [hcomm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, map_sum]

/-- Falling-factorial expansion of the normalized polynomial antiderivative of $X^{\underline{n-1}}$
for $n \ge 1$ in terms of Bernoulli numbers of the second kind:
$\int_0^X t^{\underline{n - 1}} \,\mathrm{d}t = \sum_{k=1}^n \frac{1}{n} \binom{n}{k} B_{n - k}^*
X^{\underline{k}}$. -/
theorem antideriv_descPochhammer_pred_eq_sum_choose_bernoulliSecond {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.antideriv (descPochhammer ℚ (n - 1)) =
      ∑ k ∈ Finset.Icc 1 n,
        C ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k)) *
          descPochhammer ℚ k := by
  let F : ℚ[X] := Polynomial.antideriv (descPochhammer ℚ (n - 1))
  let P : ℚ[X] :=
    ∑ k ∈ Finset.Icc 1 n,
      C ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k)) * descPochhammer ℚ k
  change F = P
  have hF_diff : Polynomial.fwdDiffLinearMap F =
      ∑ j ∈ Finset.range n,
        C (((n - 1).choose j : ℚ) * bernoulliSecond (n - 1 - j)) * descPochhammer ℚ j := by
    have hact := PowerSeries.umbralAct_expSubOneDivX (1 : ℚ) (descPochhammer ℚ (n - 1))
    rw [map_one, ← Polynomial.fwdDiffLinearMap_apply] at hact
    dsimp only [F]
    rw [← hact]
    apply Polynomial.funext; intro x
    have hshift :
        Polynomial.antideriv ((descPochhammer ℚ (n - 1)).comp (X + C x)) =
          (Polynomial.antideriv (descPochhammer ℚ (n - 1))).comp (X + C x) -
            C ((Polynomial.antideriv (descPochhammer ℚ (n - 1))).eval x) := by
      symm
      refine Polynomial.antideriv_unique ?_ (by simp)
      rw [derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add, derivative_X,
        derivative_C, add_zero, one_mul, Polynomial.derivative_antideriv]
    have heval1 := congrArg (Polynomial.eval (1 : ℚ)) hshift
    rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_C, add_comm (1 : ℚ) x] at heval1
    have hdiff_eval :
        (PowerSeries.umbralAct (PowerSeries.expSubOneDivX (1 : ℚ))
          (descPochhammer ℚ (n - 1))).eval x =
          (Polynomial.antideriv ((descPochhammer ℚ (n - 1)).comp (X + C x))).eval 1 := by
      rw [hact, Polynomial.eval_fwdDiffLinearMap, ← heval1]
    rw [hdiff_eval, descPochhammer_comp_X_add_C (n - 1) x,
      ← Polynomial.antiderivLinearMap_apply, map_sum, eval_finsetSum, eval_finsetSum,
      show n - 1 + 1 = n by omega]
    refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjn : j ≤ n - 1 := by rw [Finset.mem_range] at hj; omega
      rw [← smul_eq_C_mul, LinearMap.map_smul, Polynomial.antiderivLinearMap_apply, eval_smul,
        smul_eq_mul, ← bernoulliSecond_eq_antideriv_descPochhammer j, eval_mul, eval_C,
        Nat.choose_symm hjn, Nat.sub_sub_self hjn]
      ring
  have hP_diff : Polynomial.fwdDiffLinearMap P =
      ∑ j ∈ Finset.range n,
        C (((n - 1).choose j : ℚ) * bernoulliSecond (n - 1 - j)) * descPochhammer ℚ j := by
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← smul_eq_C_mul, LinearMap.map_smul, fwdDiff_descPochhammer, smul_smul, smul_eq_C_mul]
      congr 2
      have hch_nat : k * n.choose k = n * (n - 1).choose (k - 1) := by
        rcases n with _ | m
        · omega
        · rcases k with _ | j
          · omega
          · simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m j).symm
      have hch : (k : ℚ) * (n.choose k : ℚ) = (n : ℚ) * ((n - 1).choose (k - 1) : ℚ) := by
        exact_mod_cast hch_nat
      have hn0 : (n : ℚ) ≠ 0 := by positivity
      have hsub : n - 1 - (k - 1) = n - k := by omega
      rw [hsub]
      field_simp [hn0]
      linear_combination bernoulliSecond (n - k) * hch
  obtain ⟨c, hc⟩ := fwdDiffLinearMap_eq_fwdDiffLinearMap_iff.mp (hF_diff.trans hP_diff.symm)
  have hF0 : F.eval 0 = 0 := Polynomial.eval_zero_antideriv _
  have hP0 : P.eval 0 = 0 := by
    dsimp only [P]
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [eval_mul, descPochhammer_eval_zero_of_pos (Finset.mem_Icc.mp hk).1, mul_zero]
  have hc0 : c = 0 := by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hc
    rw [hF0, eval_add, hP0, eval_C, zero_add] at hev
    exact hev.symm
  rw [hc, hc0, map_zero, add_zero]

/-- Differentiating the full `Finset.range (n + 1)` falling-factorial expansion with second-kind
Bernoulli coefficients recovers $X^{\underline{n - 1}}$ for $n \ge 1$. -/
theorem derivative_sum_choose_bernoulliSecond_descPochhammer {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative
        (∑ k ∈ Finset.range (n + 1),
          C ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k)) *
            descPochhammer ℚ k) =
      descPochhammer ℚ (n - 1) := by
  rw [Finset.sum_range_succ' _ n, descPochhammer_zero, mul_one, derivative_add, derivative_C,
    add_zero]
  have hreindex :
      ∑ k ∈ Finset.range n,
          C ((1 : ℚ) / (n : ℚ) * (n.choose (k + 1) : ℚ) * bernoulliSecond (n - (k + 1))) *
            descPochhammer ℚ (k + 1) =
        ∑ k ∈ Finset.Icc 1 n,
          C ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k)) *
            descPochhammer ℚ k := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hreindex, ← antideriv_descPochhammer_pred_eq_sum_choose_bernoulliSecond hn,
    Polynomial.derivative_antideriv]

/-- Characterization of formal antiderivatives of $X^{\underline{n - 1}}$ ($n \ge 1$) up to an
additive constant over any commutative $\mathbb{Q}$-algebra $K$ via mixed Stirling numbers:
$P'(X) = X^{\underline{n - 1}}$ if and only if $P(X) = \sum_{k=1}^n \left(\sum_{k \le i \le n}
\frac{s(n - 1, i - 1) S(i, k)}{i}\right) X^{\underline{k}} + c$ for some $c \in K$. -/
theorem derivative_eq_descPochhammer_pred_iff_stirling {K : Type*} [CommRing K] [Algebra ℚ K]
    {n : ℕ} (hn : 1 ≤ n) (P : K[X]) :
    Polynomial.derivative P = descPochhammer K (n - 1) ↔
      ∃ c : K, P =
        ∑ k ∈ Finset.Icc 1 n,
          C (algebraMap ℚ K (∑ i ∈ Finset.Icc k n,
            (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
              (Nat.stirlingSecond i k : ℚ) / (i : ℚ))) *
            descPochhammer K k + C c := by
  have hrat :
      Polynomial.derivative
          (∑ k ∈ Finset.Icc 1 n,
            C (∑ i ∈ Finset.Icc k n,
              (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
              descPochhammer ℚ k) =
        descPochhammer ℚ (n - 1) := by
    rw [← antideriv_descPochhammer_pred_eq_sum_signedStirlingFirst_stirlingSecond hn,
      Polynomial.derivative_antideriv]
  have hmap := congrArg (Polynomial.map (algebraMap ℚ K)) hrat
  rw [← Polynomial.derivative_map, Polynomial.map_sum, descPochhammer_map] at hmap
  have hderiv :
      Polynomial.derivative
          (∑ k ∈ Finset.Icc 1 n,
            C (algebraMap ℚ K (∑ i ∈ Finset.Icc k n,
              (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                (Nat.stirlingSecond i k : ℚ) / (i : ℚ))) *
              descPochhammer K k) =
        descPochhammer K (n - 1) := by
    simpa only [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map] using hmap
  rw [← hderiv, derivative_eq_derivative_iff]

/-- Characterization of formal antiderivatives of $X^{\underline{n - 1}}$ ($n \ge 1$) up to an
additive constant over any commutative $\mathbb{Q}$-algebra $K$ via Bernoulli numbers of the second
kind: $P'(X) = X^{\underline{n - 1}}$ if and only if $P(X) = \sum_{k=0}^n \frac{1}{n} \binom{n}{k}
B_{n - k}^* X^{\underline{k}} + c$ for some $c \in K$. -/
theorem derivative_eq_descPochhammer_pred_iff_bernoulliSecond {K : Type*} [CommRing K]
    [Algebra ℚ K] {n : ℕ} (hn : 1 ≤ n) (P : K[X]) :
    Polynomial.derivative P = descPochhammer K (n - 1) ↔
      ∃ c : K, P =
        ∑ k ∈ Finset.range (n + 1),
          C (algebraMap ℚ K
            ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k))) *
            descPochhammer K k + C c := by
  have hmap := congrArg (Polynomial.map (algebraMap ℚ K))
    (derivative_sum_choose_bernoulliSecond_descPochhammer hn)
  rw [← Polynomial.derivative_map, Polynomial.map_sum, descPochhammer_map] at hmap
  have hderiv :
      Polynomial.derivative
          (∑ k ∈ Finset.range (n + 1),
            C (algebraMap ℚ K
              ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k))) *
              descPochhammer K k) =
        descPochhammer K (n - 1) := by
    simpa only [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map] using hmap
  rw [← hderiv, derivative_eq_derivative_iff]

/-- Closed-form identity for the mixed first- and second-kind Stirling sum divided by $i$:
for all $1 \le k \le n$,
$\sum_{k \le i \le n} \frac{s(n - 1, i - 1) S(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k}^*$. -/
theorem sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
      (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * bernoulliSecond (n - k) := by
  have hn : 1 ≤ n := hk.trans hkn
  let a : ℕ → ℚ := fun j ↦
    if j = 0 then 0
    else ∑ i ∈ Finset.Icc j n,
      (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) * (Nat.stirlingSecond i j : ℚ) / (i : ℚ)
  let b : ℕ → ℚ := fun j ↦
    if j = 0 then 0 else (1 : ℚ) / (n : ℚ) * (n.choose j : ℚ) * bernoulliSecond (n - j)
  have hsum_eq :
      ∑ j ∈ Finset.range (n + 1), C (a j) * descPochhammer ℚ j =
        ∑ j ∈ Finset.range (n + 1), C (b j) * descPochhammer ℚ j := by
    have ha :
        ∑ j ∈ Finset.range (n + 1), C (a j) * descPochhammer ℚ j =
          ∑ j ∈ Finset.Icc 1 n,
            C (∑ i ∈ Finset.Icc j n,
                (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
                  (Nat.stirlingSecond i j : ℚ) / (i : ℚ)) *
              descPochhammer ℚ j := by
      rw [Finset.sum_range_succ' _ n]
      simp only [a, ite_true, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, ite_false]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have hb :
        ∑ j ∈ Finset.range (n + 1), C (b j) * descPochhammer ℚ j =
          ∑ j ∈ Finset.Icc 1 n,
            C ((1 : ℚ) / (n : ℚ) * (n.choose j : ℚ) * bernoulliSecond (n - j)) *
              descPochhammer ℚ j := by
      rw [Finset.sum_range_succ' _ n]
      simp only [b, ite_true, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, ite_false]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [ha, hb, ← antideriv_descPochhammer_pred_eq_sum_signedStirlingFirst_stirlingSecond hn,
      ← antideriv_descPochhammer_pred_eq_sum_choose_bernoulliSecond hn]
  have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hk_lt : k < n + 1 := Nat.lt_succ_of_le hkn
  have hab := eq_of_sum_C_mul_descPochhammer_eq (n + 1) a b hsum_eq k hk_lt
  simpa only [a, b, hk_ne, ite_false] using hab

/-! ### 2. Unshifted mixed Stirling sum and generating-series coefficient -/

private lemma mixedStirlingWeightedSum_step {m k : ℕ} (hk : 1 ≤ k) (hkm : k + 1 ≤ m) :
    (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) *
        (∑ i ∈ Finset.Icc k m,
          (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) -
      (-1 : ℚ) ^ (m - 1) / ((m - 2).factorial : ℚ) *
        (∑ i ∈ Finset.Icc k (m - 1),
          (Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) =
      (-1 : ℚ) ^ m / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) *
        bernoulliSecond (m - k) := by
  have hm1 : 1 ≤ m := by omega
  have hkn : k ≤ m := by omega
  have ht4 := sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div hk hkn
  have hrec :
      ∑ i ∈ Finset.Icc k m,
          (Nat.signedStirlingFirst (m - 1) (i - 1) : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
        (∑ i ∈ Finset.Icc k m,
          (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) +
        ((m - 1 : ℕ) : ℚ) *
          ∑ i ∈ Finset.Icc k (m - 1),
            (Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) := by
    have hsplit_term :
        ∑ i ∈ Finset.Icc k m,
            (Nat.signedStirlingFirst (m - 1) (i - 1) : ℚ) * (Nat.stirlingSecond i k : ℚ) /
              (i : ℚ) =
          (∑ i ∈ Finset.Icc k m,
            (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) +
          ∑ i ∈ Finset.Icc k m,
            ((m - 1 : ℕ) : ℚ) *
              ((Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) /
                (i : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := hk.trans (Finset.mem_Icc.mp hi).1
      have hsr := signedStirlingFirst_recurrence hm1 hi1
      have hsr_q :
          (Nat.signedStirlingFirst (m - 1) (i - 1) : ℚ) =
            (Nat.signedStirlingFirst m i : ℚ) +
              ((m - 1 : ℕ) : ℚ) * (Nat.signedStirlingFirst (m - 1) i : ℚ) := by
        have hcast := congrArg (Int.cast (R := ℚ)) hsr
        push_cast at hcast
        linarith
      rw [hsr_q]
      ring
    rw [hsplit_term, ← Finset.mul_sum]
    congr 2
    symm
    refine Finset.sum_subset (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) ?_
    intro i hi hni
    rw [Finset.mem_Icc] at hi hni
    have him : i = m := by omega
    subst him
    rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : i - 1 < i), Int.cast_zero, zero_mul,
      zero_div]
  rw [hrec] at ht4
  have hm_fac : ((m - 1).factorial : ℚ) = ((m - 1 : ℕ) : ℚ) * ((m - 2).factorial : ℚ) := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.cast_mul, ← h1]
  have hm_pow : (-1 : ℚ) ^ m = -((-1 : ℚ) ^ (m - 1)) := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring
  have hfac1 : ((m - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have hfac2 : ((m - 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 2))
  have hfac_m1 : ((m - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : m - 1 ≠ 0)
  have hcoeff2 :
      -((-1 : ℚ) ^ (m - 1) / ((m - 2).factorial : ℚ)) =
        (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) * ((m - 1 : ℕ) : ℚ) := by
    rw [hm_pow, hm_fac]
    field_simp [hfac2, hfac_m1]
  have hlhs :
      (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) *
          (∑ i ∈ Finset.Icc k m,
            (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) -
        (-1 : ℚ) ^ (m - 1) / ((m - 2).factorial : ℚ) *
          (∑ i ∈ Finset.Icc k (m - 1),
            (Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) =
        (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) *
          ((∑ i ∈ Finset.Icc k m,
              (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) +
            ((m - 1 : ℕ) : ℚ) *
              ∑ i ∈ Finset.Icc k (m - 1),
                (Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) /
                  (i : ℚ)) := by
    linear_combination
      (∑ i ∈ Finset.Icc k (m - 1),
        (Nat.signedStirlingFirst (m - 1) i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) *
        hcoeff2
  rw [hlhs, ht4]
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hk_fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_fac : ((m - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hch_fac :
      (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
        (m : ℚ) * ((m - 1).factorial : ℚ) := by
    have h1 : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
        (m.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have h2 : m.factorial = m * (m - 1).factorial := by
      rcases m with _ | m'
      · omega
      · simp [Nat.factorial_succ]
    rw [h1, h2, Nat.cast_mul]
  have hrat_eq :
      (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) * ((1 : ℚ) / (m : ℚ) * (m.choose k : ℚ)) =
        (-1 : ℚ) ^ m / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
    field_simp [hfac1, hm0, hk_fac, hmk_fac]
    linarith
  linear_combination bernoulliSecond (m - k) * hrat_eq

/-- Closed-form identity for the unshifted mixed Stirling sum divided by $i$:
for all $1 \le k \le n$,
$\sum_{k \le i \le n} \frac{s(n, i) S(i, k)}{i} = (-1)^{n - k} \frac{(n - 1)!}{k!}
\sum_{\ell = 0}^{n - k} \frac{(-1)^{\ell}}{\ell!} B_{\ell}^*$. -/
theorem sum_Icc_signedStirlingFirst_mul_stirlingSecond_div {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
      (-1 : ℚ) ^ (n - k) * (((n - 1).factorial : ℚ) / (k.factorial : ℚ)) *
        ∑ l ∈ Finset.range (n - k + 1), (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l := by
  let g : ℕ → ℚ := fun m ↦
    (-1 : ℚ) ^ m / ((m - 1).factorial : ℚ) *
      ∑ i ∈ Finset.Icc k m,
        (Nat.signedStirlingFirst m i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)
  have hgk : g k = (-1 : ℚ) ^ k / (k.factorial : ℚ) := by
    dsimp only [g]
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.signedStirlingFirst_self,
      Nat.stirlingSecond_self, Int.cast_one, Nat.cast_one, mul_one, one_div]
    have hk_fac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      rcases k with _ | k'
      · omega
      · simp [Nat.factorial_succ]
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    have hk1_fac : ((k - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    rw [hk_fac]
    field_simp [hk0, hk1_fac]
  have htele : ∀ d : ℕ,
      g (k + d) =
        (1 / (k.factorial : ℚ)) *
          ∑ l ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (k + l) / (l.factorial : ℚ) * bernoulliSecond l := by
    intro d
    induction d with
    | zero =>
      rw [add_zero, hgk, Finset.sum_range_one, add_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        bernoulliSecond_zero, mul_one, one_div_mul_eq_div]
    | succ d ih =>
      have hstep := mixedStirlingWeightedSum_step hk (by omega : k + 1 ≤ k + (d + 1))
      have hsub1 : k + (d + 1) - 1 = k + d := by omega
      have hsub2 : k + (d + 1) - 2 = k + d - 1 := by omega
      have hsubk : k + (d + 1) - k = d + 1 := by omega
      rw [hsub1, hsub2, hsubk] at hstep
      change g (k + (d + 1)) - g (k + d) = _ at hstep
      have hgk_succ : g (k + (d + 1)) = g (k + d) +
          (-1 : ℚ) ^ (k + (d + 1)) / ((k.factorial : ℚ) * ((d + 1).factorial : ℚ)) *
            bernoulliSecond (d + 1) := by
        linarith
      rw [hgk_succ, ih, Finset.sum_range_succ (n := d + 1), mul_add]
      congr 1
      have hk_fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hd_fac : ((d + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
      field_simp [hk_fac, hd_fac]
  have hd := htele (n - k)
  rw [Nat.add_sub_of_le hkn] at hd
  dsimp only [g] at hd
  have hn_fac : ((n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hpow_inv : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpow_nk : (-1 : ℚ) ^ n * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (n - k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, pow_add]
    have hkk : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-1 : ℚ) ^ (n - k) * hkk
  have hsum_factor :
      ∑ l ∈ Finset.range (n - k + 1),
          (-1 : ℚ) ^ (k + l) / (l.factorial : ℚ) * bernoulliSecond l =
        (-1 : ℚ) ^ k *
          ∑ l ∈ Finset.range (n - k + 1),
            (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add]
    ring
  rw [hsum_factor] at hd
  calc
    ∑ i ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)
        = ((-1 : ℚ) ^ n * ((n - 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ n / ((n - 1).factorial : ℚ) *
              ∑ i ∈ Finset.Icc k n,
                (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) := by
          field_simp [hn_fac]
          linear_combination -(∑ i ∈ Finset.Icc k n,
            (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ)) * hpow_inv
    _ = ((-1 : ℚ) ^ n * ((n - 1).factorial : ℚ)) *
          (1 / (k.factorial : ℚ) *
            ((-1 : ℚ) ^ k *
              ∑ l ∈ Finset.range (n - k + 1),
                (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l)) := by rw [hd]
    _ = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ k) * (((n - 1).factorial : ℚ) / (k.factorial : ℚ)) *
          ∑ l ∈ Finset.range (n - k + 1),
            (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l := by ring
    _ = (-1 : ℚ) ^ (n - k) * (((n - 1).factorial : ℚ) / (k.factorial : ℚ)) *
          ∑ l ∈ Finset.range (n - k + 1),
            (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l := by rw [hpow_nk]

private lemma invOfUnit_one_add_X_eq {R : Type*} [CommRing R] :
    PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1 =
      PowerSeries.mk fun n ↦ (-1 : R) ^ n := by
  let G : R⟦X⟧ := PowerSeries.mk fun n ↦ (-1 : R) ^ n
  have hprod : (1 + PowerSeries.X : R⟦X⟧) * G = 1 := by
    ext n
    cases n with
    | zero => simp [G]
    | succ m =>
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), pow_succ]
      ring
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.X : R⟦X⟧) = (1 : Rˣ) := by simp
  calc
    PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1
        = PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1 *
            ((1 + PowerSeries.X) * G) := by rw [hprod, mul_one]
    _ = (PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1 * (1 + PowerSeries.X)) * G := by
          rw [mul_assoc]
    _ = G := by rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]

/-- Generating-series coefficient formula:
$[X^m]\left(\frac{1}{1 + X} \cdot \frac{X}{\log(1 + X)}\right) =
(-1)^m \sum_{\ell = 0}^m \frac{(-1)^{\ell}}{\ell!} B_{\ell}^*$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coeff_inv_one_add_X_mul_bernoulliSecondPowerSeries (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
        bernoulliSecondPowerSeries ℚ) =
      (-1 : ℚ) ^ m *
        ∑ l ∈ Finset.range (m + 1), (-1 : ℚ) ^ l / (l.factorial : ℚ) * bernoulliSecond l := by
  rw [invOfUnit_one_add_X_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range_succ_iff] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range_succ_iff] at hj₁ hj₂; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨m - l, Finset.mem_range_succ_iff.mpr (by omega), by omega⟩
  · intro j hj
    have hjm : j ≤ m := Finset.mem_range_succ_iff.mp hj
    dsimp only
    rw [PowerSeries.coeff_mk, coeff_bernoulliSecondPowerSeries, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hpow : (-1 : ℚ) ^ j = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - j) := by
      have hm_eq : m = j + (m - j) := (Nat.add_sub_of_le hjm).symm
      have hsub_sq : (-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ (m - j) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc
        (-1 : ℚ) ^ j = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ (m - j)) := by
          rw [hsub_sq, mul_one]
        _ = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (m - j)) * (-1 : ℚ) ^ (m - j) := by ring
        _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (m - j) := by rw [← pow_add, ← hm_eq]
    rw [hpow]
    ring

/-- Expression of the unshifted mixed Stirling sum directly via the $(n - k)$-th formal power-series
coefficient of $\frac{t}{(1 + t)\log(1 + t)}$. -/
theorem sum_Icc_signedStirlingFirst_mul_stirlingSecond_div_eq_coeff {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
      (((n - 1).factorial : ℚ) / (k.factorial : ℚ)) *
        PowerSeries.coeff (n - k)
          (PowerSeries.invOfUnit (1 + PowerSeries.X) 1 * bernoulliSecondPowerSeries ℚ) := by
  rw [sum_Icc_signedStirlingFirst_mul_stirlingSecond_div hk hkn,
    coeff_inv_one_add_X_mul_bernoulliSecondPowerSeries]
  ring

/-! ### 3. Recovering $B_n^*$ via Stirling numbers of the second kind -/

/-- Expression $B_n^* = \sum_{i = 0}^n \frac{s(n, i)}{i + 1}$ deduced by specializing the mixed
Stirling–Bernoulli identity at $(n + 1, 1)$ and using $S(m, 1) = 1$ for $m \ge 1$. -/
theorem bernoulliSecond_eq_sum_signedStirlingFirst_div_via_stirlingSecond (n : ℕ) :
    bernoulliSecond n =
      ∑ i ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n i : ℚ) / ((i : ℚ) + 1) := by
  have h1n : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have ht4 := sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div le_rfl h1n
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.choose_one_right, one_div_mul_cancel hn1, one_mul] at ht4
  rw [← ht4]
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases j with _ | i
    · omega
    · rw [Nat.add_sub_cancel, Nat.stirlingSecond_one_right, Nat.cast_one, mul_one, Nat.cast_add,
        Nat.cast_one]

/-! ### 4. Shifted harmonic first-kind Stirling sums and second-kind Bernoulli combinations -/

/-- The polynomial-in-$n$ coefficient
$\lambda_{r, n, k} = \sum_{\ell = 0}^{r - 1 - k} \binom{r - 1}{\ell} S(r - 1 - \ell, k) n^{\ell}$
for $r \ge 1$ and $0 \le k < r$ (with `ℕ` truncated subtraction outside that range), expressing
$\sum_{k = 0}^n \frac{s(n, k)}{k + r}$ as $\sum_{k = 0}^{r - 1} \lambda_{r, n, k} B_{n + k}^*$. -/
def bernoulliSecondSumCoeff (r n k : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (r - 1 - k + 1),
    ((r - 1).choose l : ℚ) * (Nat.stirlingSecond (r - 1 - l) k : ℚ) * (n : ℚ) ^ l

/-- Definitional expansion of `bernoulliSecondSumCoeff`. -/
theorem bernoulliSecondSumCoeff_def (r n k : ℕ) :
    bernoulliSecondSumCoeff r n k =
      ∑ l ∈ Finset.range (r - 1 - k + 1),
        ((r - 1).choose l : ℚ) * (Nat.stirlingSecond (r - 1 - l) k : ℚ) * (n : ℚ) ^ l := rfl

/-- Vanishing of `bernoulliSecondSumCoeff r n k` outside $0 \le k \le r - 1$ for $r \ge 1$. -/
theorem bernoulliSecondSumCoeff_eq_zero_of_le {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (n : ℕ) :
    bernoulliSecondSumCoeff r n k = 0 := by
  have hk_gt : ∀ l : ℕ, r - 1 - l < k := fun l ↦ by
    have h1 : r - 1 < r := Nat.sub_lt hr Nat.one_pos
    exact (Nat.sub_le (r - 1) l).trans_lt (h1.trans_le hrk)
  rw [bernoulliSecondSumCoeff_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Nat.stirlingSecond_eq_zero_of_lt (hk_gt l), Nat.cast_zero, mul_zero, zero_mul]

/-- Leading coefficient evaluation $\lambda_{r, n, r - 1} = 1$ for all $r \ge 1$ and $n \in
\mathbb{N}$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_self_pred {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    bernoulliSecondSumCoeff r n (r - 1) = 1 := by
  rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
  rw [bernoulliSecondSumCoeff_def, Nat.add_sub_cancel, Nat.sub_self, zero_add,
    Finset.sum_range_one, Nat.choose_zero_right, Nat.sub_zero, Nat.stirlingSecond_self, pow_zero,
    Nat.cast_one, mul_one, mul_one]

/-- Evaluation $\lambda_{1, n, 0} = 1$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_one (n : ℕ) :
    bernoulliSecondSumCoeff 1 n 0 = 1 :=
  bernoulliSecondSumCoeff_self_pred le_rfl n

/-- Evaluation $\lambda_{2, n, 0} = n$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_two_zero (n : ℕ) :
    bernoulliSecondSumCoeff 2 n 0 = (n : ℚ) := by
  rw [bernoulliSecondSumCoeff_def]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Evaluation $\lambda_{2, n, 1} = 1$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_two_one (n : ℕ) :
    bernoulliSecondSumCoeff 2 n 1 = 1 :=
  bernoulliSecondSumCoeff_self_pred (by omega) n

/-- Evaluation $\lambda_{3, n, 0} = n^2$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_three_zero (n : ℕ) :
    bernoulliSecondSumCoeff 3 n 0 = (n : ℚ) ^ 2 := by
  rw [bernoulliSecondSumCoeff_def]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

/-- Evaluation $\lambda_{3, n, 1} = 2 n + 1$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_three_one (n : ℕ) :
    bernoulliSecondSumCoeff 3 n 1 = 2 * (n : ℚ) + 1 := by
  rw [bernoulliSecondSumCoeff_def]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  ring

/-- Evaluation $\lambda_{3, n, 2} = 1$. -/
@[simp, grind =] theorem bernoulliSecondSumCoeff_three_two (n : ℕ) :
    bernoulliSecondSumCoeff 3 n 2 = 1 :=
  bernoulliSecondSumCoeff_self_pred (by omega) n

private lemma antideriv_descPochhammer_mul_pow_eval_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (Polynomial.antideriv (descPochhammer ℚ n * (X : ℚ[X]) ^ (r - 1))).eval 1 =
      ∑ k ∈ Finset.range r, bernoulliSecondSumCoeff r n k * bernoulliSecond (n + k) := by
  rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel]
  have hpow : (X : ℚ[X]) ^ m = (C (n : ℚ) + (X - C (n : ℚ))) ^ m := by ring
  have hexpand :
      descPochhammer ℚ n * (X : ℚ[X]) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          C (bernoulliSecondSumCoeff (m + 1) n k) * descPochhammer ℚ (n + k) := by
    rw [hpow, add_pow, Finset.mul_sum]
    have hstep :
        ∑ l ∈ Finset.range (m + 1),
            descPochhammer ℚ n *
              (C (n : ℚ) ^ l * (X - C (n : ℚ)) ^ (m - l) * (m.choose l : ℚ[X])) =
          ∑ l ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.range (m - l + 1),
              C ((m.choose l : ℚ) * (Nat.stirlingSecond (m - l) k : ℚ) * (n : ℚ) ^ l) *
                descPochhammer ℚ (n + k) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (X - C (n : ℚ)))
        (X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℚ) (m - l))
      rw [pow_comp, X_comp, Polynomial.sum_comp] at hcomp
      have hterm :
          descPochhammer ℚ n *
              (C (n : ℚ) ^ l * (X - C (n : ℚ)) ^ (m - l) * (m.choose l : ℚ[X])) =
            C ((m.choose l : ℚ) * (n : ℚ) ^ l) *
              (descPochhammer ℚ n * (X - C (n : ℚ)) ^ (m - l)) := by
        rw [← C_eq_natCast, ← map_pow, C_mul]; ring
      rw [hterm, hcomp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comp, C_comp, ← descPochhammer_mul_comp_sub n k]
      simp only [C_mul]
      ring
    rw [hstep]
    have hcomm :
        ∑ l ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.range (m - l + 1),
              C ((m.choose l : ℚ) * (Nat.stirlingSecond (m - l) k : ℚ) * (n : ℚ) ^ l) *
                descPochhammer ℚ (n + k) =
          ∑ k ∈ Finset.range (m + 1),
            ∑ l ∈ Finset.range (m - k + 1),
              C ((m.choose l : ℚ) * (Nat.stirlingSecond (m - l) k : ℚ) * (n : ℚ) ^ l) *
                descPochhammer ℚ (n + k) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ ↦ ⟨s.2, s.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨l, k⟩ hs
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs ⊢
        dsimp only at hs ⊢; omega
      · rintro ⟨l₁, k₁⟩ _ ⟨l₂, k₂⟩ _ h
        cases h; rfl
      · rintro ⟨k, l⟩ hs
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
        refine ⟨⟨l, k⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only at hs ⊢; omega
    rw [hcomm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, bernoulliSecondSumCoeff_def, Nat.add_sub_cancel]
  rw [hexpand, ← Polynomial.antiderivLinearMap_apply, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, LinearMap.map_smul, Polynomial.antiderivLinearMap_apply, eval_smul,
    smul_eq_mul, ← bernoulliSecond_eq_antideriv_descPochhammer (n + k)]

private lemma map_antideriv_rat_real (p : ℚ[X]) :
    (Polynomial.antideriv p).map (algebraMap ℚ ℝ) =
      Polynomial.antideriv (p.map (algebraMap ℚ ℝ)) := by
  ext k; cases k <;> simp

/-- Definite-integral representation of the falling-factorial power moment:
for all $r \ge 1$ and $n \in \mathbb{N}$,
$\int_0^1 x^{\underline{n}} x^{r - 1} \,\mathrm{d}x =
\sum_{k = 0}^{r - 1} \lambda_{r, n, k} B_{n + k}^*$. -/
theorem integral_descPochhammer_mul_pow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x * x ^ (r - 1)) =
      ∑ k ∈ Finset.range r, (bernoulliSecondSumCoeff r n k : ℝ) *
        (bernoulliSecond (n + k) : ℝ) := by
  let Q : ℚ[X] := descPochhammer ℚ n * (X : ℚ[X]) ^ (r - 1)
  have hfun :
      (fun x : ℝ ↦ (descPochhammer ℝ n).eval x * x ^ (r - 1)) =
        fun x : ℝ ↦ (Q.map (algebraMap ℚ ℝ)).eval x := by
    ext x
    simp [Q, Polynomial.map_mul, Polynomial.map_pow, descPochhammer_map]
  rw [hfun, Polynomial.intervalIntegral_real_eq_sub_antideriv, Polynomial.eval_zero_antideriv,
    sub_zero, ← map_antideriv_rat_real, show (1 : ℝ) = algebraMap ℚ ℝ 1 from (map_one _).symm,
    Polynomial.eval_map, Polynomial.eval₂_at_apply,
    antideriv_descPochhammer_mul_pow_eval_one hr n, eq_ratCast]
  push_cast
  rfl

/-- Closed-form identity for the general shifted harmonic sum of signed Stirling numbers of the
first kind: for all $r \ge 1$ and $n \in \mathbb{N}$,
$\sum_{k = 0}^n \frac{s(n, k)}{k + r} = \sum_{k = 0}^{r - 1} \lambda_{r, n, k} B_{n + k}^*$. -/
theorem sum_signedStirlingFirst_div_add {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) / ((k : ℚ) + (r : ℚ)) =
      ∑ k ∈ Finset.range r, bernoulliSecondSumCoeff r n k * bernoulliSecond (n + k) := by
  rw [← antideriv_descPochhammer_mul_pow_eval_one hr n,
    descPochhammer_eq_sum_signedStirlingFirst_X_pow (R := ℚ) n, Finset.sum_mul,
    ← Polynomial.antiderivLinearMap_apply, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
  rw [Nat.add_sub_cancel, mul_assoc, ← pow_add, ← smul_eq_C_mul, LinearMap.map_smul,
    Polynomial.antiderivLinearMap_apply, Polynomial.antideriv_X_pow, Algebra.algebraMap_self,
    RingHom.id_apply, eval_smul, eval_smul, eval_pow, eval_X, one_pow, smul_eq_mul, smul_eq_mul,
    mul_one]
  push_cast
  ring

/-- Real definite-integral representation
$\sum_{k = 0}^n \frac{s(n, k)}{k + r} = \int_0^1 x^{\underline{n}} x^{r - 1} \,\mathrm{d}x$ for
all $r \ge 1$ and $n \in \mathbb{N}$. -/
theorem sum_signedStirlingFirst_div_add_eq_integral {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℝ) / ((k : ℝ) + (r : ℝ)) =
      ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x * x ^ (r - 1) := by
  rw [integral_descPochhammer_mul_pow hr n]
  exact_mod_cast sum_signedStirlingFirst_div_add hr n

/-- Specializing `sum_signedStirlingFirst_div_add` to $r = 1$ recovers
$\sum_{k = 0}^n \frac{s(n, k)}{k + 1} = B_n^*$. -/
theorem sum_signedStirlingFirst_div_add_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) / ((k : ℚ) + 1) =
      bernoulliSecond n := by
  simpa using sum_signedStirlingFirst_div_add (r := 1) le_rfl n

/-- Closed form for $r = 2$:
$\sum_{k = 0}^n \frac{s(n, k)}{k + 2} = n B_n^* + B_{n + 1}^*$ for all $n \in \mathbb{N}$. -/
theorem sum_signedStirlingFirst_div_add_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) / ((k : ℚ) + 2) =
      (n : ℚ) * bernoulliSecond n + bernoulliSecond (n + 1) := by
  have h := sum_signedStirlingFirst_div_add (r := 2) (by omega) n
  rw [Finset.sum_range_succ (n := 1), Finset.sum_range_one, bernoulliSecondSumCoeff_two_zero,
    bernoulliSecondSumCoeff_two_one, add_zero, one_mul] at h
  simpa using h

/-- Closed form for $r = 3$:
$\sum_{k = 0}^n \frac{s(n, k)}{k + 3} = n^2 B_n^* + (2 n + 1) B_{n + 1}^* + B_{n + 2}^*$ for all
$n \in \mathbb{N}$. -/
theorem sum_signedStirlingFirst_div_add_three (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℚ) / ((k : ℚ) + 3) =
      (n : ℚ) ^ 2 * bernoulliSecond n + (2 * (n : ℚ) + 1) * bernoulliSecond (n + 1) +
        bernoulliSecond (n + 2) := by
  have h := sum_signedStirlingFirst_div_add (r := 3) (by omega) n
  rw [Finset.sum_range_succ (n := 2), Finset.sum_range_succ (n := 1), Finset.sum_range_one,
    bernoulliSecondSumCoeff_three_zero, bernoulliSecondSumCoeff_three_one,
    bernoulliSecondSumCoeff_three_two, add_zero, one_mul] at h
  simpa using h

/-- Witness that the coefficients $\lambda_{r, n, k}$ genuinely depend on $n$ for $r \ge 2$:
for every $r \ge 2$ and $n_1 \neq n_2$, $\lambda_{r, n_1, 0} \neq \lambda_{r, n_2, 0}$. -/
theorem bernoulliSecondSumCoeff_ne_of_ne {r n₁ n₂ : ℕ} (hr : 2 ≤ r) (hne : n₁ ≠ n₂) :
    bernoulliSecondSumCoeff r n₁ 0 ≠ bernoulliSecondSumCoeff r n₂ 0 := by
  have heval : ∀ n : ℕ, bernoulliSecondSumCoeff r n 0 = (n : ℚ) ^ (r - 1) := fun n ↦ by
    rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
    have hm1 : m + 2 - 1 = m + 1 := by omega
    rw [bernoulliSecondSumCoeff_def, hm1, Nat.sub_zero, Finset.sum_range_succ]
    have hlow :
        ∑ l ∈ Finset.range (m + 1),
            (((m + 1).choose l : ℚ) * (Nat.stirlingSecond (m + 1 - l) 0 : ℚ) * (n : ℚ) ^ l) =
          0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have hsub : m + 1 - l = (m - l) + 1 := by omega
      rw [hsub, Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_mul]
    rw [hlow, zero_add, Nat.choose_self, Nat.sub_self, Nat.stirlingSecond_zero, Nat.cast_one,
      mul_one, one_mul]
  rw [heval n₁, heval n₂]
  have hr1 : r - 1 ≠ 0 := by omega
  intro heq
  have h12 : n₁ = n₂ := by
    have hnat : n₁ ^ (r - 1) = n₂ ^ (r - 1) := by exact_mod_cast heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact absurd hnat (Nat.pow_lt_pow_left hlt hr1).ne
    · rfl
    · exact absurd hnat.symm (Nat.pow_lt_pow_left hgt hr1).ne
  exact hne h12

/-- Concrete non-degenerate witness on intended parameters $(n, k, r) = (4, 2, 3)$ verifying
nonvanishing of $B_4 = -\frac{1}{30}$, $B_4^* = -\frac{19}{30}$, signed off-diagonal Stirling
numbers $s(4, 2) = 11$ and $s(4, 3) = -6$, $S(4, 2) = 7$, nontrivial $n$-dependence
$\lambda_{3, 4, 0} \neq \lambda_{3, 2, 0}$, and simultaneous evaluation of the mixed and shifted
harmonic Stirling–Bernoulli sums. -/
theorem exists_nontrivial_bernoulli_stirling_witness :
    ∃ n k r : ℕ,
      1 < k ∧ k < n ∧ 2 ≤ r ∧
      _root_.bernoulli n = -1 / 30 ∧
      bernoulliSecond n = -19 / 30 ∧
      Nat.signedStirlingFirst n k = 11 ∧
      Nat.signedStirlingFirst n (k + 1) = -6 ∧
      Nat.stirlingSecond n k = 7 ∧
      bernoulliSecondSumCoeff r n 0 ≠ bernoulliSecondSumCoeff r k 0 ∧
      ∑ i ∈ Finset.Icc k n,
          (Nat.signedStirlingFirst (n - 1) (i - 1) : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
        -1 / 4 ∧
      ∑ i ∈ Finset.Icc k n,
          (Nat.signedStirlingFirst n i : ℚ) * (Nat.stirlingSecond i k : ℚ) / (i : ℚ) =
        5 / 4 ∧
      ∑ j ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n j : ℚ) / ((j : ℚ) + (r : ℚ)) =
        -11 / 70 := by
  refine ⟨4, 2, 3, by omega, by omega, by omega, ?_, bernoulliSecond_four, ?_, ?_, ?_,
    bernoulliSecondSumCoeff_ne_of_ne (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]
  · norm_num [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  · norm_num [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  · norm_num [Nat.stirlingSecond]
  · rw [sum_Icc_signedStirlingFirst_pred_mul_stirlingSecond_div (by omega) (by omega),
      bernoulliSecond_two]
    norm_num [Nat.choose]
  · rw [sum_Icc_signedStirlingFirst_mul_stirlingSecond_div (by omega) (by omega)]
    norm_num [Finset.sum_range_succ, Nat.factorial, bernoulliSecond_zero, bernoulliSecond_one,
      bernoulliSecond_two]
  · rw [Nat.cast_ofNat, sum_signedStirlingFirst_div_add_three]
    norm_num [bernoulliSecond_four, bernoulliSecond_eq_sum_signedStirlingFirst_div,
      Finset.sum_range_succ, Nat.signedStirlingFirst_def, Nat.stirlingFirst]

end Papers.arxiv_2410_05207
