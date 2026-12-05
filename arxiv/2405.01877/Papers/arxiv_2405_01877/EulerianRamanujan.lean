module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01877.DivisorSeries

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2405_01877.GeneralIdentity

/-!
# Eulerian-Polynomial $q$-Series, Ramanujan's Entry 4, and Uchimura Identities

This module formalizes the Eulerian-polynomial Ramanujan-type $q$-series expression for the
generalized Uchimura--ABEM identity, Ramanujan's Entry 4 with its Uchimura-type counterpart, and
the $c = 1$ specialization giving a new Ramanujan-type expression for Uchimura's Bell-polynomial
identity from `arXiv:2405.01877`.

## Main declarations

- `uchimuraM_eq_tsum_eulerianPoly`, `tsum_new_expression_abem`: equality of the generalized
  Uchimura series $M_{m, c}(q)$ with the Eulerian-polynomial Ramanujan-type series for all
  $m \in \mathbb{N}$ and full three-way identity with the Bell-polynomial divisor expression for
  $m \ge 1$ on $\lVert q \rVert < 1$, $\lVert c q \rVert < 1$.
- `counterexample_new_expression_abem_zero`, `counterexample_new_expression_abem_divergent`:
  witnesses showing that the Bell-polynomial equality requires $m \ge 1$ and that the series
  identities require $\lVert c q \rVert < 1$.
- `tsum_ramanujan_entry4`, `tsum_entry4_with_uchimura`, `tsum_entry4_with_uchimura_expanded`,
  `tsum_eulerianPoly_one_eq_ramanujan_entry4`, `tsum_uchimura_three_way`,
  `counterexample_entry4_divergent`: Ramanujan's Entry 4, its Uchimura-type three-way identity,
  the $m = 1$ Eulerian-series bridge, Kluyver--Uchimura's $c = 1$ specialization, and a divergence
  witness for $\lVert c q \rVert \ge 1$.
- `uchimuraM_one_eq_tsum_eulerianPoly`, `tsum_uchimura_identity_new_expression`,
  `counterexample_uchimura_new_expression_zero`: the $c = 1$ Eulerian-polynomial expression for
  Uchimura's identity and its $m = 0$ counterexample.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{entry4}` (`main.tex:139`): `tsum_ramanujan_entry4`, `counterexample_entry4_divergent`.
- `\label{Kluyver}` (`main.tex:148`), `\label{Uchimura}` (`main.tex:153`):
  `tsum_uchimura_three_way`.
- Theorem `\label{new expression to ABEM}` (`main.tex:548-553`, proof `1138-1168`):
  `uchimuraM_eq_tsum_eulerianPoly`, `tsum_new_expression_abem`,
  `counterexample_new_expression_abem_zero`, `counterexample_new_expression_abem_divergent`.
- Corollary `\label{Entry 4 with new term}` / `\label{Uchimura-type for Ramanujan's identity}`
  (`main.tex:555-560`, proof `1169-1200`): `tsum_entry4_with_uchimura`,
  `tsum_entry4_with_uchimura_expanded`, `tsum_eulerianPoly_one_eq_ramanujan_entry4`,
  `counterexample_entry4_divergent`.
- Corollary `\label{Uchimura's identity with new expression}` (`main.tex:563-568`, proof
  `1202-1205`): `uchimuraM_one_eq_tsum_eulerianPoly`, `tsum_uchimura_identity_new_expression`,
  `counterexample_uchimura_new_expression_zero`.

## Formalization notes

- In Theorem `\label{new expression to ABEM}` (`main.tex:548-553`) and Corollary
  `\label{Uchimura's identity with new expression}` (`main.tex:563-568`), the statement is given
  for any non-negative integer $m$, whereas the second equality involving the Bell polynomial
  $Y_m$ requires $m \ge 1$ (matching `\label{2nd gen_Uchimura by ABEM}`): at $m = 0$, $c = 1$,
  $q = 1 / 2$, the Uchimura and Ramanujan-type sums agree and equal $1 - (1/2; 1/2)_\infty$, while
  the Bell-polynomial expression evaluates to $1$ (`counterexample_new_expression_abem_zero`,
  `counterexample_uchimura_new_expression_zero`).
- In `\label{entry4}` (`main.tex:137-140`), Theorem `\label{new expression to ABEM}`
  (`main.tex:548-553`), and Corollary `\label{Entry 4 with new term}` (`main.tex:555-560`), the
  convergence condition $\lVert c q \rVert < 1$ is omitted from the stated hypotheses. At $c = 5$,
  $q = 1 / 4$, both $\lVert q \rVert < 1$ and $c q^n \ne 1$ for all $n \ge 1$ hold, yet the
  Uchimura-type and divisor-type series diverge while the Ramanujan-type series converge to nonzero
  values (`counterexample_new_expression_abem_divergent`, `counterexample_entry4_divergent`).
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology

/-! ### Private analytic and arithmetic helpers -/

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma norm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (n : ℕ) :
    1 - ∑ j ∈ Finset.range n, a j ≤ ∏ j ∈ Finset.range n, (1 - a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range n, a j := Finset.sum_nonneg fun j _ ↦ ha0 j
    have hfac_nonneg : 0 ≤ 1 - a n := sub_nonneg.mpr (ha1 n)
    calc
      1 - ((∑ j ∈ Finset.range n, a j) + a n)
          ≤ (1 - ∑ j ∈ Finset.range n, a j) * (1 - a n) := by
            nlinarith [mul_nonneg hsum_nonneg (ha0 n)]
      _ ≤ (∏ j ∈ Finset.range n, (1 - a j)) * (1 - a n) :=
            mul_le_mul_of_nonneg_right ih hfac_nonneg

private lemma qPochhammer_real_lower_bound {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    1 - a / (1 - q) ≤ ‖TauCeti.qPochhammer (a : ℂ) (q : ℂ) n‖ := by
  have hcast : ((TauCeti.qPochhammer a q n : ℝ) : ℂ) = TauCeti.qPochhammer (a : ℂ) (q : ℂ) n := by
    simp [TauCeti.qPochhammer_def]
  have hsum : ∑ j ∈ Finset.range n, a * q ^ j ≤ a / (1 - q) := by
    rw [← Finset.mul_sum, geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
    have hfrac : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring
    rw [hfrac, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) h1q.le
  have hprod : 1 - ∑ j ∈ Finset.range n, a * q ^ j ≤ TauCeti.qPochhammer a q n := by
    rw [TauCeti.qPochhammer_def]
    exact one_sub_sum_le_prod_one_sub (fun j ↦ mul_nonneg ha0 (pow_nonneg hq0 j))
      (fun j ↦ (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1.le)).trans ha1) n
  have hreal : 1 - a / (1 - q) ≤ TauCeti.qPochhammer a q n := by linarith
  rw [← hcast, Complex.norm_real]
  exact hreal.trans (le_abs_self _)

private lemma five_mul_quarter_pow_succ_ne_one (n : ℕ) :
    (5 : ℂ) * (1 / 4 : ℂ) ^ (n + 1) ≠ 1 := by
  intro h
  have h4ne : (4 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (5 : ℂ) = (4 : ℂ) ^ (n + 1) := by
    rw [one_div, inv_pow] at h
    calc (5 : ℂ) = (5 : ℂ) * ((4 : ℂ) ^ (n + 1))⁻¹ * (4 : ℂ) ^ (n + 1) := by field_simp [h4ne]
      _ = 1 * (4 : ℂ) ^ (n + 1) := by rw [h]
      _ = (4 : ℂ) ^ (n + 1) := one_mul _
  have hnat : (5 : ℕ) = 4 ^ (n + 1) := by exact_mod_cast h4
  have hdvd : 4 ∣ 5 := hnat ▸ dvd_pow_self 4 (Nat.succ_ne_zero n)
  omega

private lemma not_summable_uchimuraM_one_five_quarter :
    ¬ Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ 1) * (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) *
        TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ (n + 2)) (1 / 4) := by
  intro hs
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hlim : Tendsto (fun n : ℕ ↦
      ‖((n + 1 : ℂ) ^ 1) * (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) *
        TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ (n + 2)) (1 / 4)‖) atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  let L : ℝ := ‖TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4)‖ / Real.exp (1 / 3)
  have hL_pos : 0 < L := div_pos
    (norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) (Real.exp_pos _)
  have hlb : ∀ n : ℕ, L ≤
      ‖((n + 1 : ℂ) ^ 1) * (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) *
        TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ (n + 2)) (1 / 4)‖ := fun n ↦ by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (1 / 4 : ℂ) (n + 1)
    rw [← pow_succ'] at hfac
    have hpoch_le : ‖TauCeti.qPochhammer (1 / 4 : ℂ) (1 / 4) (n + 1)‖ ≤ Real.exp (1 / 3) := by
      have h := QCalculus.norm_qPochhammer_le_exp (1 / 4 : ℂ) hq (n + 1)
      have hratio : ‖(1 / 4 : ℂ)‖ / (1 - ‖(1 / 4 : ℂ)‖) = 1 / 3 := by norm_num
      rwa [hratio] at h
    have hinf_lb : L ≤ ‖TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ (n + 2)) (1 / 4)‖ := by
      dsimp only [L]
      rw [div_le_iff₀ (Real.exp_pos _), hfac, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hpoch_le (norm_nonneg _)
    have hcoeff : (1 : ℝ) ≤ ‖((n + 1 : ℂ) ^ 1) * (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1)‖ := by
      rw [pow_one, norm_mul, norm_mul, norm_pow, norm_pow,
        show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show ‖(5 : ℂ)‖ = (5 : ℝ) by norm_num, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
        mul_assoc, ← mul_pow]
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (1 : ℝ) ≤ (5 * (1 / 4 : ℝ)) ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    rw [norm_mul]
    calc L = 1 * L := (one_mul L).symm
      _ ≤ ‖((n + 1 : ℂ) ^ 1) * (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1)‖ *
            ‖TauCeti.qPochhammerInf ((1 / 4 : ℂ) ^ (n + 2)) (1 / 4)‖ :=
          mul_le_mul hcoeff hinf_lb hL_pos.le (norm_nonneg _)
  exact not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hlb))
    hL_pos

private lemma not_summable_divisor_five_quarter :
    ¬ Summable fun n : ℕ ↦ (5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) /
        (1 - (1 / 4 : ℂ) ^ (n + 1)) := by
  intro hs
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hlim : Tendsto (fun n : ℕ ↦
      ‖(5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) / (1 - (1 / 4 : ℂ) ^ (n + 1))‖)
      atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hlb : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      ‖(5 : ℂ) ^ (n + 1) * (1 / 4 : ℂ) ^ (n + 1) / (1 - (1 / 4 : ℂ) ^ (n + 1))‖ := fun n ↦ by
    rw [norm_div, norm_mul, norm_pow, norm_pow, show ‖(5 : ℂ)‖ = (5 : ℝ) by norm_num,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, ← mul_pow]
    have hnum : (1 : ℝ) ≤ (5 * (1 / 4 : ℝ)) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hden_pos : 0 < ‖1 - (1 / 4 : ℂ) ^ (n + 1)‖ :=
      norm_pos_iff.mpr (one_sub_pow_succ_ne_zero hq n)
    have hden_le : ‖1 - (1 / 4 : ℂ) ^ (n + 1)‖ ≤ 2 := by
      calc ‖1 - (1 / 4 : ℂ) ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℂ) ^ (n + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖(1 / 4 : ℂ)‖ ^ (n + 1) := by rw [norm_one, norm_pow]
        _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg (1 / 4 : ℂ)) hq.le (n := n + 1)]
        _ = 2 := by norm_num
    exact div_le_div₀ (by positivity) hnum hden_pos hden_le
  exact not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hlb))
    (by norm_num)

private lemma tsum_ne_zero_of_norm_tail_lt {f : ℕ → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hle : ∀ k : ℕ, ‖f (k + 1)‖ ≤ u k) (hlt : ∑' k : ℕ, u k < ‖f 0‖) :
    Summable f ∧ ∑' n : ℕ, f n ≠ 0 := by
  have hf_shift : Summable fun k : ℕ ↦ f (k + 1) := Summable.of_norm_bounded hu hle
  have hf : Summable f := (summable_nat_add_iff 1).1 hf_shift
  have hf_norm : Summable fun k : ℕ ↦ ‖f (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu
  have htail : ‖∑' k : ℕ, f (k + 1)‖ ≤ ∑' k : ℕ, u k :=
    (norm_tsum_le_tsum_norm hf_norm).trans (hf_norm.tsum_le_tsum hle hu)
  refine ⟨hf, fun h0 ↦ ?_⟩
  rw [hf.tsum_eq_zero_add] at h0
  have heq : f 0 = -(∑' k : ℕ, f (k + 1)) := eq_neg_of_add_eq_zero_left h0
  have hnorm0 : ‖f 0‖ ≤ ∑' k : ℕ, u k := by rwa [heq, norm_neg]
  exact not_lt_of_ge hnorm0 hlt

/-! ### Eulerian-polynomial Ramanujan-type expression for the ABEM identity -/

section EulerianABEM

/-- **Eulerian-polynomial Ramanujan-type expression for $M_{m, c}(q)$**: for every
$m \in \mathbb{N}$ and $c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$\sum_{n = 0}^\infty (n + 1)^m c^{n + 1} q^{n + 1} (q^{n + 2}; q)_\infty =
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2}} (c q^{n + 1}) A_m(c q^{n + 1})}%
{(1 - c q^{n + 1})^{m + 1} (q; q)_n}.$$ -/
theorem uchimuraM_eq_tsum_eulerianPoly (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    uchimuraM m c q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
        (eulerianPoly ℂ m).eval (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ (m + 1) * TauCeti.qPochhammer q q n) := by
  let K : ℕ → ℕ → ℂ := fun n j ↦
    ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / TauCeti.qPochhammer q q n) *
      (((j + 1 : ℂ) ^ m) * (c * q ^ (n + 1)) ^ (j + 1))
  have hcq_n : ∀ n : ℕ, ‖c * q ^ (n + 1)‖ ≤ ‖c * q‖ := fun n ↦ by
    rw [pow_succ', ← mul_assoc]
    exact norm_mul_pow_le hq (c * q) n
  have hK_sum : Summable (Function.uncurry K) := by
    let u : ℕ → ℝ := fun n ↦
      ‖(-1 : ℂ) ^ n * q ^ (n.choose 2) * q ^ n / TauCeti.qPochhammer q q n‖
    let v : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ m) * ‖c * q‖ ^ (j + 1)
    have hu : Summable u := QCalculus.summable_norm_euler_qPochhammerInf hq q
    have hv : Summable v := by
      have hcq_r : ‖‖c * q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
      have hbase := summable_pow_mul_geometric_of_norm_lt_one m hcq_r
      simpa [v, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
    have hprod := hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp [v]; positivity)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, K, u, v]
    rw [norm_mul, choose_two_succ, pow_add, ← mul_assoc ((-1 : ℂ) ^ p.1)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, norm_pow, norm_pow, show (p.2 + 1 : ℂ) = ((p.2 + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hcq_n p.1) (p.2 + 1)) (by positivity)
  have hrow : ∀ n : ℕ, (∑' j : ℕ, K n j) =
      (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
        (eulerianPoly ℂ m).eval (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ (m + 1) * TauCeti.qPochhammer q q n) := fun n ↦ by
    dsimp only [K]
    rw [tsum_mul_left,
      (hasSum_pow_mul_pow_succ_eq_mul_div m ((hcq_n n).trans_lt hcq)).tsum_eq,
      div_mul_div_comm, mul_comm (TauCeti.qPochhammer q q n)]
    ring
  have hcol : ∀ j : ℕ, (∑' n : ℕ, K n j) =
      ((j + 1 : ℂ) ^ m) * c ^ (j + 1) * q ^ (j + 1) *
        TauCeti.qPochhammerInf (q ^ (j + 2)) q := fun j ↦ by
    have hre : (fun n : ℕ ↦ K n j) = fun n : ℕ ↦
        (((j + 1 : ℂ) ^ m) * c ^ (j + 1) * q ^ (j + 1)) *
          ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (q ^ (j + 2)) ^ n / TauCeti.qPochhammer q q n) := by
      funext n
      dsimp only [K]
      rw [mul_pow, ← pow_mul, ← pow_mul, choose_two_succ]
      have hexp : n.choose 2 + n + (n + 1) * (j + 1) =
          (j + 1) + n.choose 2 + (j + 2) * n := by ring
      have hqeq : q ^ (n.choose 2 + n) * q ^ ((n + 1) * (j + 1)) =
          q ^ (j + 1) * (q ^ (n.choose 2) * q ^ ((j + 2) * n)) := by
        rw [← pow_add, ← pow_add, ← pow_add, hexp, add_assoc]
      calc ((-1 : ℂ) ^ n * q ^ (n.choose 2 + n) / TauCeti.qPochhammer q q n) *
              ((j + 1 : ℂ) ^ m * (c ^ (j + 1) * q ^ ((n + 1) * (j + 1))))
          = ((j + 1 : ℂ) ^ m * c ^ (j + 1)) *
              ((-1 : ℂ) ^ n * (q ^ (n.choose 2 + n) * q ^ ((n + 1) * (j + 1))) /
                TauCeti.qPochhammer q q n) := by ring
        _ = ((j + 1 : ℂ) ^ m * c ^ (j + 1)) *
              ((-1 : ℂ) ^ n * (q ^ (j + 1) * (q ^ (n.choose 2) * q ^ ((j + 2) * n))) /
                TauCeti.qPochhammer q q n) := by rw [hqeq]
        _ = _ := by ring
    rw [hre, tsum_mul_left, QCalculus.tsum_euler_qPochhammerInf hq (q ^ (j + 2))]
  rw [uchimuraM_def, ← tsum_congr hcol, hK_sum.tsum_comm, tsum_congr hrow]

/-- **Generalized Uchimura--Eulerian--Bell three-way identity**: for every $m \ge 1$ and
$c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$M_{m, c}(q) =
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2}} (c q^{n + 1}) A_m(c q^{n + 1})}%
{(1 - c q^{n + 1})^{m + 1} (q; q)_n} =
\frac{(q; q)_\infty}{(c q; q)_\infty} Y_m\bigl(K_{1, c}(q), \dots, K_{m, c}(q)\bigr).$$ -/
theorem tsum_new_expression_abem {m : ℕ} (hm : 1 ≤ m) {c q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    (uchimuraM m c q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
        (eulerianPoly ℂ m).eval (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ (m + 1) * TauCeti.qPochhammer q q n)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
        (eulerianPoly ℂ m).eval (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ (m + 1) * TauCeti.qPochhammer q q n) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
        completeBellPoly m (fun j ↦ divisorK j c q)) := by
  have h1 := uchimuraM_eq_tsum_eulerianPoly m hq hcq
  have h2 := uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly hm hq hcq
  exact ⟨h1, h1.symm.trans h2⟩

/-- Counterexample showing that the Bell-polynomial equality in the generalized Uchimura--Eulerian
three-way identity fails at $m = 0$: at $m = 0$, $c = 1$, $q = 1 / 2$, the Uchimura and
Eulerian--Ramanujan series agree and equal $1 - (1/2; 1/2)_\infty$, whereas
$(q; q)_\infty / (c q; q)_\infty \cdot Y_0(K_{\bullet, c}(q)) = 1$. -/
theorem counterexample_new_expression_abem_zero :
    let c : ℂ := 1
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧ ‖c * q‖ < 1 ∧
      uchimuraM 0 c q =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
          (eulerianPoly ℂ 0).eval (c * q ^ (n + 1)) /
          ((1 - c * q ^ (n + 1)) ^ (0 + 1) * TauCeti.qPochhammer q q n) ∧
      uchimuraM 0 c q = 1 - TauCeti.qPochhammerInf q q ∧
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
        completeBellPoly 0 (fun j ↦ divisorK j c q) = 1 ∧
      uchimuraM 0 c q ≠
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
          completeBellPoly 0 (fun j ↦ divisorK j c q) := by
  intro c q
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hcq : ‖c * q‖ < 1 := by dsimp only [c, q]; norm_num
  have hinf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hM0 : uchimuraM 0 c q = 1 - TauCeti.qPochhammerInf q q := by
    rw [uchimuraM_zero hq hcq]
    dsimp only [c]
    rw [one_mul, div_self hinf_ne]
  have hBell0 : TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (c * q) q *
      completeBellPoly 0 (fun j ↦ divisorK j c q) = 1 := by
    dsimp only [c]
    rw [one_mul, div_self hinf_ne, completeBellPoly_zero, mul_one]
  refine ⟨hq, hcq, uchimuraM_eq_tsum_eulerianPoly 0 hq hcq, hM0, hBell0, ?_⟩
  rw [hM0, hBell0]
  intro hsub
  exact hinf_ne (by linear_combination -hsub)

/-- Counterexample showing that the convergence condition $\lVert c q \rVert < 1$ cannot be omitted
from the generalized Uchimura--Eulerian identity: at $m = 1$, $c = 5$, $q = 1 / 4$, we have
$\lVert q \rVert < 1$ and $c q^{n + 1} \ne 1$ for all $n \in \mathbb{N}$, yet the Uchimura-type
and divisor-type series diverge while the Eulerian--Ramanujan series converges to a nonzero value.
-/
theorem counterexample_new_expression_abem_divergent :
    let c : ℂ := 5
    let q : ℂ := 1 / 4
    ‖q‖ < 1 ∧ (∀ n : ℕ, c * q ^ (n + 1) ≠ 1) ∧
      (¬ Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ 1) * c ^ (n + 1) * q ^ (n + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 2)) q) ∧
      (¬ Summable fun n : ℕ ↦ c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) ∧
      (Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
          (eulerianPoly ℂ 1).eval (c * q ^ (n + 1)) /
          ((1 - c * q ^ (n + 1)) ^ (1 + 1) * TauCeti.qPochhammer q q n)) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
          (eulerianPoly ℂ 1).eval (c * q ^ (n + 1)) /
          ((1 - c * q ^ (n + 1)) ^ (1 + 1) * TauCeti.qPochhammer q q n)) ≠ 0 ∧
      uchimuraM 1 c q ≠
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
          (eulerianPoly ℂ 1).eval (c * q ^ (n + 1)) /
          ((1 - c * q ^ (n + 1)) ^ (1 + 1) * TauCeti.qPochhammer q q n) := by
  intro c q
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hcq_ne : ∀ n : ℕ, c * q ^ (n + 1) ≠ 1 := five_mul_quarter_pow_succ_ne_one
  let f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
    (eulerianPoly ℂ 1).eval (c * q ^ (n + 1)) /
    ((1 - c * q ^ (n + 1)) ^ (1 + 1) * TauCeti.qPochhammer q q n)
  let u : ℕ → ℝ := fun k ↦ (5 / 16 : ℝ) * (1 / 4 : ℝ) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 16)
  have hf0 : f 0 = 20 := by
    dsimp only [f, c, q]
    simp only [pow_zero, zero_add, pow_one, eulerianPoly_one, Polynomial.eval_one,
      TauCeti.qPochhammer_zero]
    norm_num
  have hle : ∀ k : ℕ, ‖f (k + 1)‖ ≤ u k := fun k ↦ by
    have hpoch : (2 / 3 : ℝ) ≤ ‖TauCeti.qPochhammer q q (k + 1)‖ := by
      have h := qPochhammer_real_lower_bound (a := 1 / 4) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (k + 1)
      have hval : (1 : ℝ) - (1 / 4 : ℝ) / (1 - 1 / 4) = 2 / 3 := by norm_num
      have hcast : ((1 / 4 : ℝ) : ℂ) = q := by dsimp only [q]; push_cast; rfl
      rwa [hval, hcast] at h
    have hcq_le : ‖c * q ^ (k + 2)‖ ≤ 5 / 16 := by
      dsimp only [c, q]
      rw [norm_mul, norm_pow, show ‖(5 : ℂ)‖ = (5 : ℝ) by norm_num,
        show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hpow : (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith
    have h1cq : (11 / 16 : ℝ) ≤ ‖1 - c * q ^ (k + 2)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (c * q ^ (k + 2))
      rw [norm_one] at hrev
      linarith
    have hden_lb : (1 / 4 : ℝ) ≤
        ‖(1 - c * q ^ (k + 2)) ^ (1 + 1) * TauCeti.qPochhammer q q (k + 1)‖ := by
      rw [norm_mul, norm_pow]
      have hsq : (121 / 256 : ℝ) ≤ ‖1 - c * q ^ (k + 2)‖ ^ (1 + 1) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 16) h1cq 2
        norm_num at this ⊢; exact this
      nlinarith
    have hexp : k + 3 ≤ (k + 2).choose 2 + (k + 2) := by
      rw [choose_two_succ (k + 1)]
      omega
    have hnum_le : ‖(-1 : ℂ) ^ (k + 1) * q ^ ((k + 2).choose 2) * (c * q ^ (k + 2)) *
        (eulerianPoly ℂ 1).eval (c * q ^ (k + 2))‖ ≤ (5 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [eulerianPoly_one, Polynomial.eval_one, mul_one, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
      dsimp only [c, q]
      rw [show ‖(5 : ℂ)‖ = (5 : ℝ) by norm_num, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hpow : (1 / 4 : ℝ) ^ ((k + 2).choose 2 + (k + 2)) ≤ (1 / 4 : ℝ) ^ (k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have hrew : (1 / 4 : ℝ) ^ ((k + 2).choose 2) * (5 * (1 / 4 : ℝ) ^ (k + 2)) =
          5 * (1 / 4 : ℝ) ^ ((k + 2).choose 2 + (k + 2)) := by rw [pow_add]; ring
      rw [hrew]
      have h3 : (5 : ℝ) * (1 / 4 : ℝ) ^ (k + 3) = (5 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
        rw [pow_add]; norm_num; ring
      nlinarith
    dsimp only [f, u]
    rw [norm_div]
    calc ‖(-1 : ℂ) ^ (k + 1) * q ^ ((k + 2).choose 2) * (c * q ^ (k + 2)) *
            (eulerianPoly ℂ 1).eval (c * q ^ (k + 2))‖ /
          ‖(1 - c * q ^ (k + 2)) ^ (1 + 1) * TauCeti.qPochhammer q q (k + 1)‖
        ≤ ((5 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_lb
      _ = (5 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  have hlt : ∑' k : ℕ, u k < ‖f 0‖ := by
    have hsum_u : ∑' k : ℕ, u k = 5 / 12 := by
      dsimp only [u]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hsum_u, hf0]
    norm_num
  obtain ⟨hf_sum, hf_ne⟩ := tsum_ne_zero_of_norm_tail_lt hu hle hlt
  refine ⟨hq, hcq_ne, not_summable_uchimuraM_one_five_quarter,
    not_summable_divisor_five_quarter, hf_sum, hf_ne, ?_⟩
  rw [uchimuraM_def, tsum_eq_zero_of_not_summable not_summable_uchimuraM_one_five_quarter]
  exact hf_ne.symm

end EulerianABEM

/-! ### Ramanujan's Entry 4 and Uchimura-type counterpart -/

section RamanujanEntry4

/-- **Ramanujan's Entry 4**: for $c, q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and
$\lVert c q \rVert < 1$,
$$\sum_{n = 0}^\infty \frac{(-1)^n c^{n + 1} q^{\binom{n + 2}{2}}}{(1 - q^{n + 1}) (c q; q)_{n + 1}}
= \sum_{n = 0}^\infty \frac{c^{n + 1} q^{n + 1}}{1 - q^{n + 1}}.$$ -/
theorem tsum_ramanujan_entry4 {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpos : ∀ n : ℕ, (n + 2).choose 2 ≠ 0 := fun n ↦ by
      rw [choose_two_succ (n + 1)]; omega
    simp [zero_pow (hpos _)]
  · have hq2_ne : ∀ k : ℕ, q ^ 2 * q ^ k ≠ 1 := fun k h ↦ by
      have hlt : ‖q ^ 2 * q ^ k‖ < 1 := by
        rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hq2_poch_ne : ∀ n : ℕ, TauCeti.qPochhammer (q ^ 2) q n ≠ 0 := fun n ↦
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hq2_ne k
    have h1q : 1 - q ≠ 0 := by simpa [pow_one] using one_sub_pow_succ_ne_zero hq 0
    have hratio : ∀ n : ℕ,
        TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n =
          (1 - q) / (1 - q ^ (n + 1)) := fun n ↦ by
      have h1 := TauCeti.qPochhammer_succ q q n
      have h2 := TauCeti.qPochhammer_succ_left q q n
      have heq : TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) =
          (1 - q) * TauCeti.qPochhammer (q ^ 2) q n := by
        rw [pow_succ', ← h1, h2, sq]
      rw [div_eq_div_iff (hq2_poch_ne n) (one_sub_pow_succ_ne_zero hq n)]
      exact heq
    have hbase := congrArg (fun s ↦ c * q / (1 - q) * s)
      (tsum_qPochhammer_div_mul_pow (u := q) (d := q ^ 2) (q := q) (x := c * q)
        hq hcq hq2_ne hq0)
    rw [← tsum_mul_left, ← tsum_mul_left] at hbase
    have hlhs : (∑' n : ℕ, c * q / (1 - q) *
          (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n * (c * q) ^ n)) =
        ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
      refine tsum_congr fun n ↦ ?_
      rw [hratio n, mul_pow, pow_succ', pow_succ']
      field_simp [h1q, one_sub_pow_succ_ne_zero hq n]
    have hrhs : (∑' k : ℕ, c * q / (1 - q) *
          (TauCeti.qPochhammer (q ^ 2 / q) q k * (-q * (c * q)) ^ k * q ^ (k.choose 2) /
            (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (c * q) q (k + 1)))) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
      refine tsum_congr fun k ↦ ?_
      have hq2q : q ^ 2 / q = q := by field_simp [hq0]
      have hneg : (-q * (c * q)) ^ k = (-1 : ℂ) ^ k * c ^ k * q ^ (2 * k) := by
        rw [show -q * (c * q) = (-1 : ℂ) * c * q ^ 2 by ring, mul_pow, mul_pow, ← pow_mul]
      have hexp : (k + 2).choose 2 = 1 + 2 * k + k.choose 2 := by
        rw [choose_two_succ (k + 1), choose_two_succ k]; omega
      have hqpow : q * q ^ (2 * k) * q ^ (k.choose 2) = q ^ ((k + 2).choose 2) := by
        rw [hexp, pow_add, pow_add, pow_one]
      have hterm : TauCeti.qPochhammer (q ^ 2 / q) q k * (-q * (c * q)) ^ k * q ^ (k.choose 2) /
            (TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (c * q) q (k + 1)) =
          (TauCeti.qPochhammer q q k / TauCeti.qPochhammer (q ^ 2) q k) *
            ((-1 : ℂ) ^ k * c ^ k * (q ^ (2 * k) * q ^ (k.choose 2)) /
              TauCeti.qPochhammer (c * q) q (k + 1)) := by
        rw [hq2q, hneg]; ring
      rw [hterm, hratio k]
      calc c * q / (1 - q) * ((1 - q) / (1 - q ^ (k + 1)) *
              ((-1 : ℂ) ^ k * c ^ k * (q ^ (2 * k) * q ^ (k.choose 2)) /
                TauCeti.qPochhammer (c * q) q (k + 1)))
          = (-1 : ℂ) ^ k * (c * c ^ k) * (q * q ^ (2 * k) * q ^ (k.choose 2)) /
              ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (c * q) q (k + 1)) := by
            field_simp [h1q, one_sub_pow_succ_ne_zero hq k]
        _ = (-1 : ℂ) ^ k * c ^ (k + 1) * q ^ ((k + 2).choose 2) /
              ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (c * q) q (k + 1)) := by
            rw [← pow_succ', hqpow]
    exact (hrhs.symm.trans hbase.symm).trans hlhs

/-- **Uchimura-type three-way identity for Ramanujan's Entry 4**: for $c, q \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$\frac{(c q; q)_\infty}{(q; q)_\infty} M_{1, c}(q) =
\sum_{n = 0}^\infty \frac{(-1)^n c^{n + 1} q^{\binom{n + 2}{2}}}{(1 - q^{n + 1})(c q; q)_{n + 1}}
= \sum_{n = 0}^\infty \frac{c^{n + 1} q^{n + 1}}{1 - q^{n + 1}}.$$ -/
theorem tsum_entry4_with_uchimura {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf q q * uchimuraM 1 c q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  have hentry4 := tsum_ramanujan_entry4 hq hcq
  have hM1 := uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly (m := 1) le_rfl hq hcq
  rw [completeBellPoly_one, ← divisorS_eq_divisorK 0 hq hcq, divisorS_def] at hM1
  have hS0 : (∑' n : ℕ, ((n + 1 : ℂ) ^ 0) * c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) :=
    tsum_congr fun _ ↦ by simp
  rw [hS0] at hM1
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hcq_ne : TauCeti.qPochhammerInf (c * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcq
  have hleft : TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf q q * uchimuraM 1 c q =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    rw [hM1]
    field_simp [hq_ne, hcq_ne]
  exact ⟨hleft.trans hentry4.symm, hentry4⟩

/-- Expanded-sum Uchimura-type three-way identity for Ramanujan's Entry 4: for
$\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$\frac{(c q; q)_\infty}{(q; q)_\infty} \sum_{n = 0}^\infty (n + 1) c^{n + 1} q^{n + 1}
(q^{n + 2}; q)_\infty =
\sum_{n = 0}^\infty \frac{(-1)^n c^{n + 1} q^{\binom{n + 2}{2}}}{(1 - q^{n + 1})(c q; q)_{n + 1}}
= \sum_{n = 0}^\infty \frac{c^{n + 1} q^{n + 1}}{1 - q^{n + 1}}.$$ -/
theorem tsum_entry4_with_uchimura_expanded {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf q q *
      (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  have h := tsum_entry4_with_uchimura hq hcq
  have hM : uchimuraM 1 c q =
      ∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
    rw [uchimuraM_def]; exact tsum_congr fun _ ↦ by simp
  rwa [hM] at h

/-- Bridge between the $m = 1$ Eulerian--Ramanujan series and Ramanujan's Entry 4 series: for
$\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$,
$$\frac{(c q; q)_\infty}{(q; q)_\infty}
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2}} (c q^{n + 1})}%
{(1 - c q^{n + 1})^2 (q; q)_n} =
\sum_{n = 0}^\infty \frac{(-1)^n c^{n + 1} q^{\binom{n + 2}{2}}}%
{(1 - q^{n + 1}) (c q; q)_{n + 1}}.$$ -/
theorem tsum_eulerianPoly_one_eq_ramanujan_entry4 {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf q q *
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ 2 * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
  have hM := uchimuraM_eq_tsum_eulerianPoly 1 hq hcq
  have hsimp : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) *
        (eulerianPoly ℂ 1).eval (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ (1 + 1) * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) * (c * q ^ (n + 1)) /
        ((1 - c * q ^ (n + 1)) ^ 2 * TauCeti.qPochhammer q q n) :=
    tsum_congr fun _ ↦ by simp [eulerianPoly_one]
  rw [← hsimp, ← hM]
  exact (tsum_entry4_with_uchimura hq hcq).1

/-- **Uchimura's three-way identity** (containing Kluyver's identity as the second equality):
for $\lVert q \rVert < 1$,
$$\sum_{n = 0}^\infty (n + 1) q^{n + 1} (q^{n + 2}; q)_\infty =
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 2}{2}}}{(1 - q^{n + 1}) (q; q)_{n + 1}} =
\sum_{n = 0}^\infty \frac{q^{n + 1}}{1 - q^{n + 1}}.$$ -/
theorem tsum_uchimura_three_way {q : ℂ} (hq : ‖q‖ < 1) :
    ((∑' n : ℕ, (n + 1 : ℂ) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
    ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  have h := tsum_entry4_with_uchimura_expanded (c := 1) hq (by simpa [one_mul] using hq)
  simpa [one_mul, one_pow, mul_one,
    div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)] using h

/-- Counterexample showing that the convergence condition $\lVert c q \rVert < 1$ cannot be omitted
from Ramanujan's Entry 4 or its Uchimura-type three-way extension: at $c = 5$, $q = 1 / 4$, we
have $\lVert q \rVert < 1$ and $c q^{n + 1} \ne 1$ for all $n \in \mathbb{N}$, yet the Entry 4
series converges to a nonzero value while both the divisor-type and Uchimura-type series diverge.
-/
theorem counterexample_entry4_divergent :
    let c : ℂ := 5
    let q : ℂ := 1 / 4
    ‖q‖ < 1 ∧ (∀ n : ℕ, c * q ^ (n + 1) ≠ 1) ∧
      (Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) ≠ 0 ∧
      (¬ Summable fun n : ℕ ↦ c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) ∧
      (¬ Summable fun n : ℕ ↦ ((n + 1 : ℂ) ^ 1) * c ^ (n + 1) * q ^ (n + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 2)) q) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) ≠
        ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) ∧
      TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf q q * uchimuraM 1 c q ≠
        ∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
  intro c q
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hcq_ne : ∀ n : ℕ, c * q ^ (n + 1) ≠ 1 := five_mul_quarter_pow_succ_ne_one
  let g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 2).choose 2) /
    ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))
  let u : ℕ → ℝ := fun k ↦ (20 / 7 : ℝ) * (5 / 64 : ℝ) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (20 / 7)
  have hg0 : g 0 = -(20 / 3 : ℂ) := by
    dsimp only [g, c, q]
    have h22 : Nat.choose (0 + 2) 2 = 1 := by decide
    rw [h22]
    simp only [pow_zero, zero_add, pow_one, one_mul, TauCeti.qPochhammer_one]
    norm_num
  have hle : ∀ k : ℕ, ‖g (k + 1)‖ ≤ u k := fun k ↦ by
    have hpoch_tail : (7 / 12 : ℝ) ≤ ‖TauCeti.qPochhammer (5 / 16 : ℂ) (1 / 4 : ℂ) (k + 1)‖ := by
      have h := qPochhammer_real_lower_bound (a := 5 / 16) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (k + 1)
      have hval : (1 : ℝ) - (5 / 16 : ℝ) / (1 - 1 / 4) = 7 / 12 := by norm_num
      have ha : ((5 / 16 : ℝ) : ℂ) = (5 / 16 : ℂ) := by push_cast; rfl
      have hqc : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
      rwa [hval, ha, hqc] at h
    have hpoch : (7 / 48 : ℝ) ≤ ‖TauCeti.qPochhammer (c * q) q (k + 2)‖ := by
      rw [TauCeti.qPochhammer_succ_left, norm_mul]
      have hcq1 : c * q = (5 / 4 : ℂ) := by dsimp only [c, q]; norm_num
      have hcq2 : c * q * q = (5 / 16 : ℂ) := by dsimp only [c, q]; norm_num
      rw [hcq2, hcq1]
      have h1 : ‖(1 : ℂ) - 5 / 4‖ = (1 / 4 : ℝ) := by
        rw [show (1 : ℂ) - 5 / 4 = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
        norm_num
      dsimp only [q]
      rw [h1]
      linarith
    have h1q : (15 / 16 : ℝ) ≤ ‖1 - q ^ (k + 2)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (k + 2))
      rw [norm_one, norm_pow] at hrev
      dsimp only [q] at hrev ⊢
      have hpow : ‖(1 / 4 : ℂ)‖ ^ (k + 2) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hden_lb : (35 / 256 : ℝ) ≤
        ‖(1 - q ^ (k + 2)) * TauCeti.qPochhammer (c * q) q (k + 2)‖ := by
      rw [norm_mul]
      nlinarith
    have hexp : 3 * k + 3 ≤ (k + 3).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2),
        show k + 3 - 1 = k + 2 by omega]
      rcases k with _ | k <;> nlinarith
    have hnum_le : ‖(-1 : ℂ) ^ (k + 1) * c ^ (k + 2) * q ^ ((k + 3).choose 2)‖ ≤
        (25 / 64 : ℝ) * (5 / 64 : ℝ) ^ k := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
      dsimp only [c, q]
      rw [show ‖(5 : ℂ)‖ = (5 : ℝ) by norm_num, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hpow : (1 / 4 : ℝ) ^ ((k + 3).choose 2) ≤ (1 / 4 : ℝ) ^ (3 * k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have hrew : (5 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (3 * k + 3) =
          (25 / 64 : ℝ) * (5 / 64 : ℝ) ^ k := by
        calc (5 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (3 * k + 3)
            = 5 ^ 2 * (1 / 4 : ℝ) ^ 3 * (5 ^ k * ((1 / 4 : ℝ) ^ 3) ^ k) := by
              rw [pow_add, pow_add, pow_mul]; ring
          _ = (25 / 64 : ℝ) * (5 / 64 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      calc (5 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ ((k + 3).choose 2)
          ≤ (5 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ (3 * k + 3) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (25 / 64 : ℝ) * (5 / 64 : ℝ) ^ k := hrew
    dsimp only [g, u]
    rw [norm_div]
    calc ‖(-1 : ℂ) ^ (k + 1) * c ^ (k + 2) * q ^ ((k + 3).choose 2)‖ /
          ‖(1 - q ^ (k + 2)) * TauCeti.qPochhammer (c * q) q (k + 2)‖
        ≤ ((25 / 64 : ℝ) * (5 / 64 : ℝ) ^ k) / (35 / 256 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hden_lb
      _ = (20 / 7 : ℝ) * (5 / 64 : ℝ) ^ k := by ring
  have hlt : ∑' k : ℕ, u k < ‖g 0‖ := by
    have hsum_u : ∑' k : ℕ, u k = 1280 / 413 := by
      dsimp only [u]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hsum_u, hg0, norm_neg]
    norm_num
  obtain ⟨hg_sum, hg_ne⟩ := tsum_ne_zero_of_norm_tail_lt hu hle hlt
  refine ⟨hq, hcq_ne, hg_sum, hg_ne, not_summable_divisor_five_quarter,
    not_summable_uchimuraM_one_five_quarter, ?_, ?_⟩
  · rw [tsum_eq_zero_of_not_summable not_summable_divisor_five_quarter]
    exact hg_ne
  · rw [uchimuraM_def, tsum_eq_zero_of_not_summable not_summable_uchimuraM_one_five_quarter,
      mul_zero]
    exact hg_ne.symm

end RamanujanEntry4

/-! ### Eulerian-polynomial Ramanujan-type expression for Uchimura's identity -/

section UchimuraEulerian

/-- **Eulerian-polynomial Ramanujan-type expression for $M_{m, 1}(q)$**: for every
$m \in \mathbb{N}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$$\sum_{n = 0}^\infty (n + 1)^m q^{n + 1} (q^{n + 2}; q)_\infty =
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2} + (n + 1)} A_m(q^{n + 1})}%
{(1 - q^{n + 1})^m (q; q)_{n + 1}}.$$ -/
theorem uchimuraM_one_eq_tsum_eulerianPoly (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    uchimuraM m 1 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1)) *
        (eulerianPoly ℂ m).eval (q ^ (n + 1)) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1)) := by
  rw [uchimuraM_eq_tsum_eulerianPoly m hq (by simpa [one_mul] using hq)]
  refine tsum_congr fun n ↦ ?_
  rw [one_mul, pow_add, pow_succ, TauCeti.qPochhammer_succ, ← pow_succ']
  ring

/-- **Three-way Uchimura--Eulerian--Bell identity**: for every $m \ge 1$ and $q \in \mathbb{C}$
with $\lVert q \rVert < 1$,
$$M_{m, 1}(q) =
\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2} + (n + 1)} A_m(q^{n + 1})}%
{(1 - q^{n + 1})^m (q; q)_{n + 1}} =
Y_m\bigl(K_{1, 1}(q), \dots, K_{m, 1}(q)\bigr).$$ -/
theorem tsum_uchimura_identity_new_expression {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (uchimuraM m 1 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1)) *
        (eulerianPoly ℂ m).eval (q ^ (n + 1)) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1)) *
        (eulerianPoly ℂ m).eval (q ^ (n + 1)) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1)) =
      completeBellPoly m (fun j ↦ divisorK j 1 q)) := by
  have h1 := uchimuraM_one_eq_tsum_eulerianPoly m hq
  have h2 := uchimuraM_one_eq_completeBellPoly hm hq
  exact ⟨h1, h1.symm.trans h2⟩

/-- Counterexample showing that the Bell-polynomial equality in the three-way
Uchimura--Eulerian--Bell identity fails at $m = 0$: at $m = 0$, $q = 1 / 2$, the Uchimura and
Eulerian--Ramanujan series agree and equal $1 - (1/2; 1/2)_\infty$, whereas
$Y_0(K_{\bullet, 1}(q)) = 1$. -/
theorem counterexample_uchimura_new_expression_zero :
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧
      uchimuraM 0 1 q =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1)) *
          (eulerianPoly ℂ 0).eval (q ^ (n + 1)) /
          ((1 - q ^ (n + 1)) ^ 0 * TauCeti.qPochhammer q q (n + 1)) ∧
      uchimuraM 0 1 q = 1 - TauCeti.qPochhammerInf q q ∧
      completeBellPoly 0 (fun j ↦ divisorK j 1 q) = 1 ∧
      uchimuraM 0 1 q ≠ completeBellPoly 0 (fun j ↦ divisorK j 1 q) := by
  intro q
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hinf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hM0 : uchimuraM 0 1 q = 1 - TauCeti.qPochhammerInf q q := by
    rw [uchimuraM_zero hq (by simpa [one_mul] using hq), one_mul, div_self hinf_ne]
  refine ⟨hq, uchimuraM_one_eq_tsum_eulerianPoly 0 hq, hM0, completeBellPoly_zero _, ?_⟩
  rw [hM0, completeBellPoly_zero]
  intro hsub
  exact hinf_ne (by linear_combination -hsub)

end UchimuraEulerian

end Papers.arxiv_2405_01877
