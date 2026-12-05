module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   bivariate Bell polynomials", arXiv:2403.16670, https://arxiv.org/abs/2403.16670. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Enumerative.RStirling
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Analytic and Iterated-Derivative Tools for Probabilistic Bivariate Bell Polynomials

This module establishes the iterated-derivative identities, formal-composition truncation formulas,
falling-factorial evaluations, and `y → 0` asymptotic limits used throughout the formalization of
Kim and Kim's paper *Probabilistic bivariate Bell polynomials* (`arXiv:2403.16670`).

## Main declarations

- `Papers.arxiv_2403_16670.iteratedDeriv_add_nat`: iterated derivative additivity
  `iteratedDeriv m (iteratedDeriv n f) x = iteratedDeriv (m + n) f x`.
- `Papers.arxiv_2403_16670.iteratedDeriv_fin_prod`: general Leibniz rule for a finite product
  indexed by `Fin k`, expressed via `Finset.piAntidiag` and `Nat.multinomial`.
- `Papers.arxiv_2403_16670.iteratedDeriv_pow_eq_sum_piAntidiag_pos`: specialization to powers
  `u ^ k` at a zero `u a = 0`, restricting to positive-part compositions.
- `Papers.arxiv_2403_16670.iteratedDeriv_comp_eq_sum`: Taylor composition coefficient formula
  for `iteratedDeriv n (g ∘ u) 0` when `g` and `u` are analytic at `0` with `u 0 = 0`.
- `Papers.arxiv_2403_16670.iteratedDeriv_one_add_rpow_zero`: `n`-th derivative of
  `u ↦ (1 + u) ^ x` at `0` equals the falling factorial `(descPochhammer ℝ n).eval x`.
- `Papers.arxiv_2403_16670.iteratedDeriv_exp_const_mul_zero`: `n`-th derivative of
  `t ↦ Real.exp (c * t)` at `0` equals `c ^ n`.
- `Papers.arxiv_2403_16670.sum_piAntidiag_pos_multinomial_eq`: combinatorial identity
  `∑ l ∈ (Finset.piAntidiag Finset.univ n).filter (∀ i, 1 ≤ l i), l.multinomial = k! * S(n, k)`.
- `Papers.arxiv_2403_16670.tendsto_descPochhammer_div_sub_mul_pow`,
  `Papers.arxiv_2403_16670.tendsto_descPochhammer_div_mul_pow`: convergence of
  `(x / y - m)_k * y ^ k` to `x ^ k` (and `(x / y)_k * y ^ k` at `m = 0`) as `y → 0` (`y ≠ 0`).

## Source correspondence

- Supports Section 1 (Eq. (11) Taylor-shift calculus and Eq. (1)–Eq. (10) Stirling
  identities) and Section 2 (Eq. (17)–Eq. (26)) of `main.tex`
  (`arXiv:2403.16670`).
-/

public section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2403_16670

/-- Iterated derivative additivity:
`iteratedDeriv m (iteratedDeriv n f) x = iteratedDeriv (m + n) f x`. -/
theorem iteratedDeriv_add_nat (m n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (iteratedDeriv n f) x = iteratedDeriv (m + n) f x := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- The `n`-th iterated derivative of `t ↦ Real.exp (c * t)` at any `t` equals
`c ^ n * Real.exp (c * t)`. -/
theorem iteratedDeriv_exp_const_mul (n : ℕ) (c t : ℝ) :
    iteratedDeriv n (fun s ↦ Real.exp (c * s)) t = c ^ n * Real.exp (c * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun s ↦ Real.exp (c * s)) = fun s ↦ c ^ n * Real.exp (c * s) :=
      funext (ih ·)
    rw [hfun, deriv_const_mul _ (by fun_prop)]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
      convert ((hasDerivAt_id' t).const_mul c).exp using 1
      ring
    rw [hd.deriv, pow_succ]
    ring

/-- The `n`-th iterated derivative of `t ↦ Real.exp (c * t)` at `0` equals `c ^ n`. -/
theorem iteratedDeriv_exp_const_mul_zero (n : ℕ) (c : ℝ) :
    iteratedDeriv n (fun s ↦ Real.exp (c * s)) 0 = c ^ n := by
  simp [iteratedDeriv_exp_const_mul]

private lemma smeval_descPochhammer_int (n : ℕ) (x : ℝ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

/-- The `n`-th iterated derivative of `u ↦ (1 + u) ^ x` at `0` equals the falling factorial
`(descPochhammer ℝ n).eval x`. -/
theorem iteratedDeriv_one_add_rpow_zero (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ (1 + u) ^ x) 0 = (descPochhammer ℝ n).eval x := by
  have hps : HasFPowerSeriesAt (fun u : ℝ ↦ (1 + u) ^ x) (binomialSeries ℝ x) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero
  have hps2 : HasFPowerSeriesAt (fun u : ℝ ↦ (1 + u) ^ x)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ iteratedDeriv k (fun u : ℝ ↦ (1 + u) ^ x) 0 / k !)) 0 :=
    hps.analyticAt.hasFPowerSeriesAt
  have heq := hps.eq_formalMultilinearSeries hps2
  have hcoeff : Ring.choose x n = iteratedDeriv n (fun u : ℝ ↦ (1 + u) ^ x) 0 / n ! := by
    have := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n (fun _ ↦ 1)) heq
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars] using this
  have hfac : (n ! : ℝ) * Ring.choose x n = (descPochhammer ℝ n).eval x := by
    have hsmul := Ring.descPochhammer_eq_factorial_smul_choose x n
    rw [nsmul_eq_mul] at hsmul
    rw [← hsmul, smeval_descPochhammer_int]
  rw [← hfac, hcoeff, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private def finConsEmb (a : ℕ) {k : ℕ} : (Fin k → ℕ) ↪ (Fin (k + 1) → ℕ) where
  toFun g := Fin.cons (α := fun _ ↦ ℕ) a g
  inj' _ _ h := funext fun i ↦ by simpa using congrFun h i.succ

@[simp]
private lemma finConsEmb_apply (a : ℕ) {k : ℕ} (g : Fin k → ℕ) :
    finConsEmb a g = Fin.cons (α := fun _ ↦ ℕ) a g := rfl

private lemma pairwiseDisjoint_finConsEmb (k n : ℕ) :
    (Finset.antidiagonal n : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p : ℕ × ℕ ↦
        (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.2).map (finConsEmb p.1)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hne
  rw [Function.onFun, disjoint_left]
  rintro _ hm₁ hm₂
  rcases Finset.mem_map.mp hm₁ with ⟨g₁, _, rfl⟩
  rcases Finset.mem_map.mp hm₂ with ⟨g₂, _, hg₂⟩
  apply hne
  have ha : a₁ = a₂ := by
    have h0 := congrArg (fun f : Fin (k + 1) → ℕ ↦ f 0) hg₂.symm
    simpa using h0
  subst ha
  simp only [Finset.mem_coe, Finset.mem_antidiagonal] at h₁ h₂
  exact Prod.ext rfl (by omega)

private lemma piAntidiag_fin_succ (k n : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) n =
      (Finset.antidiagonal n).disjiUnion
        (fun p : ℕ × ℕ ↦
          (Finset.piAntidiag (Finset.univ : Finset (Fin k)) p.2).map (finConsEmb p.1))
        (pairwiseDisjoint_finConsEmb k n) := by
  classical
  ext l
  simp only [mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Finset.mem_disjiUnion,
    Finset.mem_antidiagonal, Finset.mem_map, Prod.exists, finConsEmb_apply]
  constructor
  · intro hl
    refine ⟨l 0, ∑ i : Fin k, l i.succ, ?_, fun i ↦ l i.succ, rfl, ?_⟩
    · simpa [Fin.sum_univ_succ] using hl
    · ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
  · rintro ⟨a, b, hab, g, hg, rfl⟩
    simp [Fin.sum_univ_succ, hg, hab]

private lemma multinomial_fin_cons (a : ℕ) {k : ℕ} (g : Fin k → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.cons (α := fun _ ↦ ℕ) a g) =
      (a + ∑ i : Fin k, g i).choose a * Nat.multinomial (Finset.univ : Finset (Fin k)) g := by
  rw [Nat.multinomial, Nat.multinomial, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hdvd : (∏ i : Fin k, (g i)!) ∣ (∑ i : Fin k, g i)! :=
    Nat.prod_factorial_dvd_factorial_sum Finset.univ g
  have hmul : (a ! * ∏ i : Fin k, (g i)!) ∣ (a + ∑ i : Fin k, g i)! := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial a (∑ i : Fin k, g i)]
    exact dvd_trans (mul_dvd_mul_left (a !) hdvd)
      ⟨(a + ∑ i : Fin k, g i).choose (∑ i : Fin k, g i), by ring⟩
  rw [Nat.div_eq_iff_eq_mul_left (mul_pos a.factorial_pos (Nat.prod_factorial_pos _ _)) hmul]
  calc
    (a + ∑ i : Fin k, g i)!
      = (a + ∑ i : Fin k, g i).choose a * a ! * (∑ i : Fin k, g i)! := by
          rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
    _ = (a + ∑ i : Fin k, g i).choose a * a ! *
          (((∑ i : Fin k, g i)! / ∏ i : Fin k, (g i)!) * ∏ i : Fin k, (g i)!) := by
          rw [Nat.div_mul_cancel hdvd]
    _ = (a + ∑ i : Fin k, g i).choose a * ((∑ i : Fin k, g i)! / ∏ i : Fin k, (g i)!) *
          (a ! * ∏ i : Fin k, (g i)!) := by ring

/-- General Leibniz rule for the `n`-th iterated derivative of a finite product
`∏ i : Fin k, f i`. -/
theorem iteratedDeriv_fin_prod {k : ℕ} (f : Fin k → ℝ → ℝ) {a : ℝ} {n : ℕ}
    (hf : ∀ i : Fin k, ContDiffAt ℝ n (f i) a) :
    iteratedDeriv n (fun x ↦ ∏ i : Fin k, f i x) a =
      ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) n,
        (Nat.multinomial Finset.univ l : ℝ) * ∏ i : Fin k, iteratedDeriv (l i) (f i) a := by
  classical
  induction k generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.piAntidiag_empty_of_ne_zero n.succ_ne_zero, Finset.sum_empty,
        iteratedDeriv_const]
      simp
  | succ k ih =>
    have hprod : (fun x ↦ ∏ i : Fin (k + 1), f i x) =
        f 0 * (fun x ↦ ∏ i : Fin k, f i.succ x) := by
      ext x
      simp [Fin.prod_univ_succ]
    have hcont0 : ContDiffAt ℝ n (f 0) a := hf 0
    have hcontTail : ContDiffAt ℝ n (fun x ↦ ∏ i : Fin k, f i.succ x) a :=
      contDiffAt_prod fun i _ ↦ hf i.succ
    rw [hprod, iteratedDeriv_mul hcont0 hcontTail, piAntidiag_fin_succ,
      Finset.sum_disjiUnion (M := ℝ)]
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (M := ℝ) (fun j m ↦
      (n.choose j : ℝ) * iteratedDeriv j (f 0) a *
        iteratedDeriv m (fun x ↦ ∏ i : Fin k, f i.succ x) a) n]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp
    have ihp := ih (fun i ↦ f i.succ) (n := p.2) fun i ↦
      (hf i.succ).of_le (mod_cast (by omega : p.2 ≤ n))
    rw [ihp, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [mem_piAntidiag] at hg
    simp only [finConsEmb_apply, multinomial_fin_cons, hg.1, hp, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
    ring

/-- The `n`-th iterated derivative of `u ^ k` at a zero `u a = 0` expands over positive-part
compositions of `n` into `k` parts. -/
theorem iteratedDeriv_pow_eq_sum_piAntidiag_pos {k n : ℕ} {u : ℝ → ℝ} {a : ℝ}
    (hu0 : u a = 0) (huc : ContDiffAt ℝ n u a) :
    iteratedDeriv n (fun x ↦ u x ^ k) a =
      ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
          (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
        (Nat.multinomial Finset.univ l : ℝ) * ∏ i : Fin k, iteratedDeriv (l i) u a := by
  classical
  have hfun : (fun x ↦ u x ^ k) = fun x ↦ ∏ _ : Fin k, u x := by
    ext x
    simp
  rw [hfun, iteratedDeriv_fin_prod (fun _ ↦ u) (fun _ ↦ huc)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot ↦ ?_
  simp only [Finset.mem_filter, not_and, not_forall, not_le] at hnot
  obtain ⟨i, hi⟩ := hnot (by assumption)
  have hi0 : l i = 0 := by omega
  have hzero : ∏ j : Fin k, iteratedDeriv (l j) u a = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0, hu0])
  simp [hzero]

/-- Taylor composition truncation identity: if `g` and `u` are analytic at `0` with `u 0 = 0`, then
`iteratedDeriv n (g ∘ u) 0` is given by the truncated composition sum of order `n`. -/
theorem iteratedDeriv_comp_eq_sum {g u : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hu : AnalyticAt ℝ u 0)
    (hu0 : u 0 = 0) (n : ℕ) :
    iteratedDeriv n (g ∘ u) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k g 0 / (k ! : ℝ)) * iteratedDeriv n (fun x ↦ u x ^ k) 0 := by
  let c : ℕ → ℝ := fun k ↦ iteratedDeriv k g 0 / (k ! : ℝ)
  let d : ℕ → ℝ := fun k ↦ iteratedDeriv k u 0 / (k ! : ℝ)
  have hg' : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ c) (u 0) :=
    hu0.symm ▸ hg.hasFPowerSeriesAt
  have hgf : HasFPowerSeriesAt (g ∘ u)
      ((FormalMultilinearSeries.ofScalars ℝ c).comp (FormalMultilinearSeries.ofScalars ℝ d)) 0 :=
    hg'.comp hu.hasFPowerSeriesAt
  have hgf2 : HasFPowerSeriesAt (g ∘ u)
      (FormalMultilinearSeries.ofScalars ℝ (fun m ↦ iteratedDeriv m (g ∘ u) 0 / (m ! : ℝ))) 0 :=
    ((hu0.symm ▸ hg).comp hu).hasFPowerSeriesAt
  have hcomp_eq := hgf2.eq_formalMultilinearSeries hgf
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp_eq
  have hLHS : iteratedDeriv n (g ∘ u) 0 / (n ! : ℝ) =
      ∑ p : Composition n, c p.length * ∏ i, d (p.blocksFun i) := by
    have := congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ ↦ s n (fun _ ↦ 1)) hcomp_eq
    simpa [FormalMultilinearSeries.ofScalars] using this
  have hpow : ∀ k : ℕ, iteratedDeriv n (fun x ↦ u x ^ k) 0 / (n ! : ℝ) =
      ∑ p ∈ (Finset.univ : Finset (Composition n)).filter (fun p ↦ p.length = k),
        ∏ i, d (p.blocksFun i) := by
    intro k
    let gk : ℝ → ℝ := fun w ↦ w ^ k
    have hgk : AnalyticAt ℝ gk (u 0) := by fun_prop
    have hp1 : HasFPowerSeriesAt (gk ∘ u)
        ((FormalMultilinearSeries.ofScalars ℝ (fun m ↦ iteratedDeriv m gk 0 / (m ! : ℝ))).comp
          (FormalMultilinearSeries.ofScalars ℝ d)) 0 := by
      have hgk0 : HasFPowerSeriesAt gk
          (FormalMultilinearSeries.ofScalars ℝ (fun m ↦ iteratedDeriv m gk 0 / (m ! : ℝ))) (u 0) :=
        hu0.symm ▸ (by fun_prop : AnalyticAt ℝ gk 0).hasFPowerSeriesAt
      exact hgk0.comp hu.hasFPowerSeriesAt
    have hp2 : HasFPowerSeriesAt (gk ∘ u)
        (FormalMultilinearSeries.ofScalars ℝ
          (fun m ↦ iteratedDeriv m (gk ∘ u) 0 / (m ! : ℝ))) 0 :=
      (hgk.comp hu).hasFPowerSeriesAt
    have hp_eq := hp2.eq_formalMultilinearSeries hp1
    rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hp_eq
    have hp_coeff := congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ ↦ s n (fun _ ↦ 1)) hp_eq
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_fin, one_pow, smul_eq_mul, mul_one] at hp_coeff
    rw [show gk ∘ u = fun x ↦ u x ^ k from rfl] at hp_coeff
    rw [hp_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdk : iteratedDeriv p.length gk 0 / ((p.length)! : ℝ) =
        if p.length = k then 1 else 0 := by
      simp only [gk, iteratedDeriv_fun_pow_zero]
      split_ifs with hpk
      · subst hpk; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      · rw [Nat.cast_zero, zero_div]
    rw [hdk]
    split_ifs <;> simp
  have hn_pos : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← div_left_inj₀ hn_pos, Finset.sum_div, hLHS]
  calc
    ∑ p : Composition n, c p.length * ∏ i, d (p.blocksFun i)
      = ∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.univ : Finset (Composition n)).filter (fun p ↦ p.length = k),
            c p.length * ∏ i, d (p.blocksFun i) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Composition.length_le p)))
          (fun p ↦ c p.length * ∏ i, d (p.blocksFun i))
    _ = ∑ k ∈ Finset.range (n + 1),
          c k * ∑ p ∈ (Finset.univ : Finset (Composition n)).filter (fun p ↦ p.length = k),
            ∏ i, d (p.blocksFun i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact congrArg (· * ∏ i, d (p.blocksFun i)) (congrArg c (Finset.mem_filter.mp hp).2)
    _ = ∑ k ∈ Finset.range (n + 1), c k * iteratedDeriv n (fun x ↦ u x ^ k) 0 / (n ! : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hpow k]
        ring

/-- The `n`-th iterated derivative of `t ↦ (Real.exp t - 1) ^ k` at `0` equals
`(k ! : ℝ) * (n.stirlingSecond k : ℝ)`. -/
theorem iteratedDeriv_exp_sub_one_pow_zero (n k : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (Real.exp t - 1) ^ k) 0 =
      (k ! : ℝ) * (n.stirlingSecond k : ℝ) := by
  have hbin : (fun t : ℝ ↦ (Real.exp t - 1) ^ k) =
      fun t ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * Real.exp ((j : ℝ) * t) := by
    ext t
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_nat_mul]
    ring
  rw [hbin, iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop)]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      iteratedDeriv n (fun t ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * Real.exp ((j : ℝ) * t)) 0 =
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (j : ℝ) ^ n := fun j _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have halt := Nat.factorial_mul_rStirlingSecond_eq_alternating_sum 0 n k
  rw [Nat.rStirlingSecond_zero_left] at halt
  have haltR : ((k ! * n.stirlingSecond k : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * (j : ℝ) ^ n := by
    have hz := congrArg (algebraMap ℤ ℝ) halt
    simpa [mul_comm, mul_left_comm, mul_assoc] using hz
  rw [← haltR]
  push_cast
  ring

/-- The sum of multinomial coefficients over positive compositions of `n` into `k` parts equals
`k! * S(n, k)`. -/
theorem sum_piAntidiag_pos_multinomial_eq (n k : ℕ) :
    ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
        (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
      (Nat.multinomial Finset.univ l : ℝ) = (k ! : ℝ) * (n.stirlingSecond k : ℝ) := by
  have h1 := iteratedDeriv_pow_eq_sum_piAntidiag_pos (k := k) (n := n)
    (u := fun t : ℝ ↦ Real.exp t - 1) (a := 0) (by simp) (by fun_prop)
  have h2 := iteratedDeriv_exp_sub_one_pow_zero n k
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlpos := (Finset.mem_filter.mp hl).2
  have hprod : ∏ i : Fin k, iteratedDeriv (l i) (fun t : ℝ ↦ Real.exp t - 1) 0 = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hli : 0 < l i := hlpos i
    have hsub : (fun t : ℝ ↦ Real.exp t - 1) = fun t ↦ (-1 : ℝ) + Real.exp (1 * t) := by
      ext t; simp [sub_eq_neg_add]
    rw [hsub, iteratedDeriv_const_add hli, iteratedDeriv_exp_const_mul_zero, one_pow]
  rw [hprod, mul_one]

/-- Algebraic expansion of `(descPochhammer ℝ k).eval (x / y) * y ^ k` for `y ≠ 0`. -/
theorem descPochhammer_div_mul_pow (k : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (descPochhammer ℝ k).eval (x / y) * y ^ k = ∏ j ∈ Finset.range k, (x - (j : ℝ) * y) := by
  have hyk : y ^ k = ∏ _j ∈ Finset.range k, y := by simp
  rw [descPochhammer_eval_eq_prod_range, hyk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hy]

/-- Algebraic expansion of `(descPochhammer ℝ k).eval (x / y - m) * y ^ k` for `y ≠ 0`. -/
theorem descPochhammer_div_sub_mul_pow (k m : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (descPochhammer ℝ k).eval (x / y - (m : ℝ)) * y ^ k =
      ∏ j ∈ Finset.range k, (x - ((m : ℝ) + (j : ℝ)) * y) := by
  have hyk : y ^ k = ∏ _j ∈ Finset.range k, y := by simp
  rw [descPochhammer_eval_eq_prod_range, hyk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hy]
  ring

/-- Limit of `(x / y - m)_k * y ^ k` as `y → 0` (`y ≠ 0`) equals `x ^ k`. -/
theorem tendsto_descPochhammer_div_sub_mul_pow (k m : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (descPochhammer ℝ k).eval (x / y - (m : ℝ)) * y ^ k)
      (𝓝[≠] 0) (𝓝 (x ^ k)) := by
  have hev : (fun y : ℝ ↦ (descPochhammer ℝ k).eval (x / y - (m : ℝ)) * y ^ k) =ᶠ[𝓝[≠] 0]
      (fun y : ℝ ↦ ∏ j ∈ Finset.range k, (x - ((m : ℝ) + (j : ℝ)) * y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact descPochhammer_div_sub_mul_pow k m x hy
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun y : ℝ ↦ ∏ j ∈ Finset.range k, (x - ((m : ℝ) + (j : ℝ)) * y))
      (𝓝 0) (𝓝 (∏ _j ∈ Finset.range k, x)) := by
    refine tendsto_finsetProd (Finset.range k) fun j _ ↦ ?_
    have hc : Continuous fun y : ℝ ↦ x - ((m : ℝ) + (j : ℝ)) * y := by fun_prop
    simpa using hc.tendsto 0
  rw [Finset.prod_const, Finset.card_range] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Limit of `(x / y)_k * y ^ k` as `y → 0` (`y ≠ 0`) equals `x ^ k`. -/
theorem tendsto_descPochhammer_div_mul_pow (k : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (descPochhammer ℝ k).eval (x / y) * y ^ k) (𝓝[≠] 0) (𝓝 (x ^ k)) := by
  simpa using tendsto_descPochhammer_div_sub_mul_pow k 0 x

end Papers.arxiv_2403_16670
