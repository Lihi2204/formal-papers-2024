module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import Papers.arxiv_2406_19359.Defs

import Papers.arxiv_2406_19359.IntegralZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-! # Half-Integer Product-Sum Reductions (Section 3.1)
Helper module for `AlgebraicKernels`, formalizing Eqs. (12) and (14) of Federico Zullo, *Lommel
functions, Padé approximants and
hypergeometric functions* (`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Hypergeometric Real
namespace Papers.arxiv_2406_19359

/-! ## Section 3.1: Polynomial hypergeometric reduction for $\nu = n + 1/2$ (Eqs. (12)–(16)) -/
private lemma poch_succ_left (n : ℕ) (a : ℝ) : (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer
    ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := (by simp); rw
    [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
private lemma poch_ne_zero {c : ℝ} {N : ℕ} (hc : ∀ k ≤ N, c + (k : ℝ) ≠ 0) {k : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hj0⟩; exact hc j (hj.le.trans hk)
    (by linear_combination hj0)
private lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s,
    IntervalIntegrable (f i) volume a b) : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj => hf j (mem_insert_of_mem hj); have hfi := hf i
      (mem_insert_self i s); refine ⟨by simp only [sum_insert hi]; exact hfi.add his, ?_⟩; simp only
      [sum_insert hi]; rw [intervalIntegral.integral_add hfi his, hsum]
/-- **Section 3, Eq. (12)**: Kernel reduction for $\nu = n + 1/2$. -/
theorem lommelKernel_add_half_right (μ : ℝ) (n : ℕ) (t : ℝ) : lommelKernel μ ((n : ℝ) + 1 / 2) t =
    (1 - t) ^ (μ - 1 / 2) * (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) ((1 - t) / 2) / ₂F₁ (-(n : ℝ))
    ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ)) := by
  rw [lommelKernel_def, show (1 / 2 + ((n : ℝ) + 1 / 2)) = (n : ℝ) + 1 by ring, show (1 / 2 - ((n :
    ℝ) + 1 / 2)) = -(n : ℝ) by ring, ordinaryHypergeometric_symm ((n : ℝ) + 1) (-(n : ℝ)),
    ordinaryHypergeometric_symm ((n : ℝ) + 1) (-(n : ℝ))]
/-- **Section 3, Eq. (12)**: Polynomial hypergeometric integral representation of
$s_{\mu, n + 1/2}(z)$ for $\mu > -1/2$, $(\mu + 2j + 1)^2 \ne (n + 1/2)^2$, and $z > 0$. -/
theorem lommelS_add_half_right (n : ℕ) {μ z : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ((n : ℝ) + 1 / 2) ^ 2) (hz : 0 < z) :
    lommelS μ ((n : ℝ) + 1 / 2) z =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        sin (z * t) / (1 - t) ^ (1 / 2 - μ) *
          (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) ((1 - t) / 2) /
            ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ)) := by
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz]
  congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ⟨_, ht_le⟩
  have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
  rw [lommelKernel_add_half_right, show μ - 1 / 2 = -(1 / 2 - μ) by ring, rpow_neg h1t.le,
    div_eq_mul_inv]
  ring
private lemma poch_add_one (k : ℕ) {a : ℝ} (ha : a ≠ 0) : (ascPochhammer ℝ k).eval (a + 1) = (a +
    ↑k) / a * (ascPochhammer ℝ k).eval a := by
  rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, ← poch_succ_left, ascPochhammer_succ_eval,
    mul_comm]
/-- One-step telescoping recurrence at $x = 1/2$ for ${}_2F_1(-n, n+1; c; 1/2)$. -/
theorem ordinaryHypergeometric_neg_natCast_half_step (m : ℕ) {c : ℝ} (hc : ∀ k ≤ m + 1, c + (k : ℝ)
    ≠ 0) : c * ₂F₁ (-((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) + 1) c (1 / 2 : ℝ) = (c - ((m + 1 : ℕ) :
    ℝ)) * ₂F₁ (-(m : ℝ)) ((m : ℝ) + 1) (c + 1) (1 / 2 : ℝ) := by
  let T (n : ℕ) (z : ℝ) (k : ℕ) : ℝ := ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ
    k).eval ((n : ℝ) + 1)) / ((k ! : ℝ) * (ascPochhammer ℝ k).eval z) * (1 / 2 : ℝ) ^ k; let u := T
    m (c + 1); let v := T (m + 1) c; let δ : ℕ → ℝ := fun k => ((m : ℝ) + 1 + (k : ℝ)) * u k; have
    hu_top : u (m + 1) = 0 :=
    (by have h0 : (ascPochhammer ℝ (m + 1)).eval (-(m : ℝ)) = 0 :=
          (by rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨m, Nat.lt_succ_self m, by ring⟩); simp [u,
          T, h0]); have hstep : ∀ k ≤ m, c * v (k + 1) - (c - ((m + 1 : ℕ) : ℝ)) * u (k + 1) = δ (k
    + 1) - δ k :=
    (by intro k hk; have hc1 : ∀ j ≤ m, (c + 1) + (j : ℝ) ≠ 0 := fun j hj =>
          (by have h := hc (j + 1) (Nat.succ_le_succ hj); push_cast at h; intro h0; apply h;
                linarith); have hpoch_c := poch_ne_zero hc1 hk; have hck1 := hc1 k hk; have hc0 : c
          ≠ 0 := (by simpa using hc 0 (Nat.zero_le _)); have hm1 : (m : ℝ) + 1 ≠ 0 :=
          (by positivity); have hk1 : (k : ℝ) + 1 ≠ 0 := (by positivity); have hfac : (k ! : ℝ) ≠ 0
          := Nat.cast_ne_zero.mpr k.factorial_ne_zero; dsimp only [δ, u, v, T]; rw [poch_succ_left k
          (-((m + 1 : ℕ) : ℝ)), show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring, show ((m
          + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring, poch_add_one (k + 1) hm1,
          poch_succ_left k c, ascPochhammer_succ_eval k (-(m : ℝ)), ascPochhammer_succ_eval k ((m :
          ℝ) + 1), ascPochhammer_succ_eval k (c + 1), Nat.factorial_succ, pow_succ]; push_cast;
          field_simp [hpoch_c, hck1, hc0, hm1, hk1, hfac]; ring); rw
    [ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer (m + 1),
    ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer m]; change c * ∑ k ∈ range (m + 1 + 1),
    v k = (c - ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ range (m + 1), u k; have h0 : c * v 0 - (c - ((m + 1 : ℕ)
    : ℝ)) * u 0 = δ 0 :=
    (by simp only [u, v, T, δ, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
          mul_one, div_one, pow_zero, Nat.cast_zero, add_zero, Nat.cast_add]; ring); rw [← add_zero
    (∑ k ∈ range (m + 1), u k), ← hu_top, ← sum_range_succ u (m + 1), ← sub_eq_zero, mul_sum,
    mul_sum, ← sum_sub_distrib, sum_range_succ' (fun k => c * v k - (c - ((m + 1 : ℕ) : ℝ)) * u k)
    (m + 1), sum_congr rfl fun k hk => hstep k (Nat.lt_succ_iff.mp (mem_range.mp hk)), sum_range_sub
    δ (m + 1), h0, sub_add_cancel]; simp [δ, hu_top]
private lemma hyp_inv_step (m : ℕ) {c : ℝ} (hc : ∀ k ≤ m + 1, c + (k : ℝ) ≠ 0) : (₂F₁ (-((m + 1 : ℕ)
    : ℝ)) (((m + 1 : ℕ) : ℝ) + 1) c (1 / 2 : ℝ))⁻¹ = (c / (c - ((m + 1 : ℕ) : ℝ))) * (₂F₁ (-(m : ℝ))
    ((m : ℝ) + 1) (c + 1) (1 / 2 : ℝ))⁻¹ := by
  have hc0 : c ≠ 0 := (by simpa using hc 0 (Nat.zero_le _)); have hF2 : ₂F₁ (-((m + 1 : ℕ) : ℝ))
    (((m + 1 : ℕ) : ℝ) + 1) c (1 / 2 : ℝ) = ((c - ((m + 1 : ℕ) : ℝ)) / c) * ₂F₁ (-(m : ℝ)) ((m : ℝ)
    + 1) (c + 1) (1 / 2 : ℝ) :=
    (by rw [div_mul_eq_mul_div, eq_div_iff hc0, mul_comm,
          ordinaryHypergeometric_neg_natCast_half_step m hc]); rw [hF2, mul_inv, inv_div]
private lemma prod_shift (a : ℝ) (n : ℕ) : (a + 2 * (n : ℝ) + 2) * (∏ p ∈ range (n + 1), (a + 2 * (p
    : ℝ))) = a * (a + 2) * ∏ p ∈ range n, (a + 4 + 2 * (p : ℝ)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    calc (a + 2 * ((n + 1 : ℕ) : ℝ) + 2) * (∏ p ∈ range (n + 1 + 1), (a + 2 * (p : ℝ)))
      _ = ((a + 2 * (n : ℝ) + 2) * ∏ p ∈ range (n + 1), (a + 2 * (p : ℝ))) * (a + 4 + 2 * (n : ℝ))
        := by rw [prod_range_succ _ (n + 1)]; push_cast; ring
      _ = a * (a + 2) * ∏ p ∈ range (n + 1), (a + 4 + 2 * (p : ℝ)) := by
          rw [ih, prod_range_succ _ n]; ring
/-- **Section 3, Eq. (14)**: Product formula for ${}_2F_1$ at $1/2$. -/
theorem ordinaryHypergeometric_neg_natCast_half_inv (n : ℕ) (μ : ℝ) (hμ : ∀ k ≤ 2 * n, (2 * μ - 2 *
    (n : ℝ) + 1) + 2 * (k : ℝ) ≠ 0) : (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ))⁻¹ = ∏ p
    ∈ range n, (2 * μ - 4 * (p : ℝ) + 2 * (n : ℝ) - 1) / (2 * μ + 2 * (p : ℝ) - 2 * (n : ℝ) + 1) :=
    by
  induction n generalizing μ with
  | zero =>
    rw [ordinaryHypergeometric_neg_natCast_eq_sum 0]; simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have hc : ∀ k ≤ n + 1, (μ + 1 / 2) + (k : ℝ) ≠ 0 := fun k hk =>
      (by have h := hμ (n + 1 + k) (by omega); intro h0; apply h; push_cast; linear_combination 2 *
            h0); have hμ1 : ∀ k ≤ 2 * n, (2 * (μ + 1) - 2 * (n : ℝ) + 1) + 2 * (k : ℝ) ≠ 0 := fun k
      hk => (by have h := hμ (k + 2) (by omega); intro h0; apply h; push_cast at h0 ⊢; linarith);
      have hcn : (μ + 1 / 2) - ((n + 1 : ℕ) : ℝ) ≠ 0 :=
      (by have h := hμ 0 (Nat.zero_le _); intro h0; apply h; push_cast at h0 ⊢; linear_combination 2
            * h0); have hden_ne : (∏ p ∈ range n, (2 * (μ + 1) + 2 * (p : ℝ) - 2 * (n : ℝ) + 1)) ≠ 0
      :=
      (by rw [prod_ne_zero_iff]; intro p hp; have h := hμ1 p (by have := mem_range.mp hp; omega);
            intro h0; apply h; linarith); have hQd1 : (∏ p ∈ range (n + 1), (2 * μ + 2 * (p : ℝ) - 2
      * ((n + 1 : ℕ) : ℝ) + 1)) ≠ 0 :=
      (by rw [prod_ne_zero_iff]; intro p hp; have h := hμ p (by have := mem_range.mp hp; omega);
            intro h0; apply h; linarith); rw [hyp_inv_step n hc, show (μ + 1 / 2) + 1 = (μ + 1) + 1
      / 2 by ring, ih (μ + 1) hμ1, prod_div_distrib, prod_div_distrib, prod_range_succ _ n]; have
      hden_shift := prod_shift (2 * μ - 2 * (n : ℝ) - 1) n; simp_rw [show ∀ x : ℕ, 2 * μ - 4 * (x :
      ℝ) + 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (μ + 1) - 4 * (x : ℝ) + 2 * (n : ℝ) - 1
      by intro x; push_cast; ring, show ∀ p : ℕ, 2 * μ + 2 * (p : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 1 =
      (2 * μ - 2 * (n : ℝ) - 1) + 2 * (p : ℝ) by intro p; push_cast; ring, show ∀ p : ℕ, 2 * (μ + 1)
      + 2 * (p : ℝ) - 2 * (n : ℝ) + 1 = (2 * μ - 2 * (n : ℝ) - 1) + 4 + 2 * (p : ℝ)
      by intro p; ring] at hQd1 hden_ne ⊢; rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hcn
      hden_ne) hQd1]; push_cast at hden_shift ⊢; linear_combination (∏ x ∈ range n, (2 * (μ + 1) - 4
      * (x : ℝ) + 2 * (n : ℝ) - 1)) * (1 / 2 : ℝ) * hden_shift
/-- Equivalence between the half-argument product of Eq. (14) and the Gamma ratio of Eq. (13). -/
theorem ordinaryHypergeometric_neg_natCast_half_inv_eq_gamma (n : ℕ) {μ : ℝ} (hμ : (n : ℝ) - 1 / 2 <
    μ) : (∏ p ∈ range n, (2 * μ - 4 * (p : ℝ) + 2 * (n : ℝ) - 1) / (2 * μ + 2 * (p : ℝ) - 2 * (n :
    ℝ) + 1)) = Gamma ((2 * μ + 3 + 2 * (n : ℝ)) / 4) * Gamma ((2 * μ + 1 - 2 * (n : ℝ)) / 4) / ((2 :
    ℝ) ^ (1 / 2 - μ) * sqrt π * Gamma (μ + 1 / 2)) := by
  rw [← ordinaryHypergeometric_neg_natCast_half_inv n μ (fun k _ =>
    by linarith [Nat.cast_nonneg (α := ℝ) k])]; have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne';
    induction n generalizing μ with
  | zero =>
    have hdup := Gamma_two_mul_eq ((2 * μ + 1) / 4); rw [show 2 * ((2 * μ + 1) / 4) = μ + 1 / 2
      by ring, show (2 * μ + 1) / 4 + 1 / 2 = (2 * μ + 3) / 4 by ring, show μ + 1 / 2 - 1 = -(1 / 2
      - μ) by ring, rpow_neg two_pos.le, Gamma_one_half_eq] at hdup; have hG1 : Gamma ((2 * μ + 1) /
      4) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'; have hG2 : Gamma ((2 * μ + 3) / 4) ≠ 0 :=
      (Gamma_pos_of_pos (by linarith)).ne'; have h2 : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (rpow_pos_of_pos
      two_pos _).ne'; have h1 : (₂F₁ (-((0 : ℕ) : ℝ)) (((0 : ℕ) : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ))⁻¹
      = 1 :=
      (by rw [ordinaryHypergeometric_neg_natCast_eq_sum 0]; simp
            [ordinaryHypergeometricCoefficient]); rw [h1, Nat.cast_zero, mul_zero, add_zero,
      sub_zero, hdup]; field_simp [hG1, hG2, h2, hpi]
  | succ m ih =>
    have hc : ∀ k ≤ m + 1, (μ + 1 / 2) + (k : ℝ) ≠ 0 := fun k _ =>
      (by linarith [Nat.cast_nonneg (α := ℝ) k]); have hc0 : μ + 1 / 2 ≠ 0 := (by linarith); have
      hG_arg : (2 * μ + 1 - 2 * ((m + 1 : ℕ) : ℝ)) / 4 ≠ 0 := (by push_cast at hμ ⊢; linarith); rw
      [hyp_inv_step m hc, show (μ + 1 / 2) + 1 = (μ + 1) + 1 / 2 by ring, ih
      (by push_cast at hμ; linarith), show (2 * (μ + 1) + 3 + 2 * (m : ℝ)) / 4 = (2 * μ + 3 + 2 *
      ((m + 1 : ℕ) : ℝ)) / 4 by push_cast; ring, show (2 * (μ + 1) + 1 - 2 * (m : ℝ)) / 4 = (2 * μ +
      1 - 2 * ((m + 1 : ℕ) : ℝ)) / 4 + 1 by push_cast; ring, Gamma_add_one hG_arg, show (μ + 1) + 1
      / 2 = (μ + 1 / 2) + 1 by ring, Gamma_add_one hc0, show 1 / 2 - (μ + 1) = (1 / 2 - μ) - 1
      by ring, rpow_sub_one two_pos.ne', show (2 * μ + 1 - 2 * ((m + 1 : ℕ) : ℝ)) / 4 = (μ + 1 / 2 -
      ((m + 1 : ℕ) : ℝ)) / 2 by ring]; have hc0' : μ * 2 + 1 ≠ 0 := (by linarith); have hsub : μ + 1
      / 2 - ((m + 1 : ℕ) : ℝ) ≠ 0 := (by linarith); have hsub' : μ * 2 + 1 - 2 * ((m + 1 : ℕ) : ℝ) ≠
      0 := (by linarith); have hG : Gamma (μ + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne';
      have h2 : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'; field_simp [hc0, hc0',
      hsub, hsub', hG, h2, hpi]
private lemma poch_mul_fact (n k : ℕ) : (ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (n ! : ℝ) = ((n +
    k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.add_succ, Nat.factorial_succ]; push_cast;
      ring
private lemma hyp_term_prod (n k : ℕ) (μ : ℝ) : ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
    (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (μ + 1 / 2) * (2
    : ℝ) ^ k) = ∏ q ∈ range k, (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) / (((q : ℝ) + 1) * (2
    * μ + 2 * (q : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← ih, ascPochhammer_succ_eval k (-(n : ℝ)), ascPochhammer_succ_eval k ((n :
      ℝ) + 1), ascPochhammer_succ_eval k (μ + 1 / 2), Nat.factorial_succ, pow_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_mul_div_comm]; exact congr_arg₂ (· / ·) (by ring) (by ring)
private lemma intervalIntegrable_sin_mul_one_sub_rpow (k : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) (z : ℝ) :
    IntervalIntegrable (fun t : ℝ => sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) volume 0 1 := by
  have hb : 0 < (k : ℝ) + μ + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hw := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one hb
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hw' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) volume 0 1 := by
    have he : (k : ℝ) + μ + 1 / 2 - 1 = (k : ℝ) + μ - 1 / 2 := by ring
    have hfun : (fun t : ℝ => (1 - t) ^ ((k : ℝ) + μ - 1 / 2)) =
        (fun t : ℝ => t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((k : ℝ) + μ + 1 / 2 - 1)) := by
      funext t; rw [sub_self, rpow_zero, one_mul, he]
    rw [hfun]; exact hw
  have hcont : ContinuousOn (fun t : ℝ => sin (z * t)) (Set.uIcc 0 1) :=
    (Continuous.continuousOn (by fun_prop))
  simpa only [mul_comm] using hw'.mul_continuousOn hcont
private lemma integral_sin_lommelKernel_add_half_eq_inv_mul_sum (n : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ)
    (z : ℝ) :
    ∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ ((n : ℝ) + 1 / 2) t =
      (₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ))⁻¹ *
        ∑ k ∈ range (n + 1),
          (∏ q ∈ range k,
            (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) /
              (((q : ℝ) + 1) * (2 * μ + 2 * (q : ℝ) + 1))) *
            ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← (integral_sum (range (n + 1)) _ (fun k _ =>
    (intervalIntegrable_sin_mul_one_sub_rpow k hμ z).const_mul _)).2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ⟨_, ht_le⟩
  have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
  rw [lommelKernel_add_half_right,
    ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer n ((n : ℝ) + 1) (μ + 1 / 2)
      ((1 - t) / 2)]
  set F0 := ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (μ + 1 / 2) (1 / 2 : ℝ)
  have hmul (S : ℝ) : sin (z * t) * ((1 - t) ^ (μ - 1 / 2) * (S / F0)) =
      F0⁻¹ * (S * (sin (z * t) * (1 - t) ^ (μ - 1 / 2))) := by
    rw [div_eq_inv_mul]; ring
  rw [hmul, sum_mul]; congr 1
  refine sum_congr rfl fun k _ => ?_
  have hr : (1 - t) ^ (k : ℝ) * (1 - t) ^ (μ - 1 / 2) = (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
    rw [← rpow_add h1t, add_sub_assoc]
  rw [div_pow, ← hyp_term_prod n k μ, ← rpow_natCast (1 - t) k, ← hr]; ring
/-- **Section 3, Eq. (14)**: Product-sum expansion of kernel integral. -/
theorem integral_sin_lommelKernel_eq_prod_sum (n : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ)
    (hprod : ∀ p < n, 2 * μ + 2 * (p : ℝ) - 2 * (n : ℝ) + 1 ≠ 0) (z : ℝ) :
    z ^ μ * (∫ t in (0 : ℝ)..1, sin (z * t) * lommelKernel μ ((n : ℝ) + 1 / 2) t) =
      z ^ μ *
        (∏ p ∈ range n,
          (2 * μ - 4 * (p : ℝ) + 2 * (n : ℝ) - 1) /
            (2 * μ + 2 * (p : ℝ) - 2 * (n : ℝ) + 1)) *
        ∑ k ∈ range (n + 1),
          (∏ q ∈ range k,
            (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) /
              (((q : ℝ) + 1) * (2 * μ + 2 * (q : ℝ) + 1))) *
            ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  have hne : ∀ k ≤ 2 * n, (2 * μ - 2 * (n : ℝ) + 1) + 2 * (k : ℝ) ≠ 0 := by
    intro k _
    rcases lt_or_ge k n with hlt | hge
    · intro h0; exact hprod k hlt (by linarith)
    · have hk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hge
      linarith
  rw [← ordinaryHypergeometric_neg_natCast_half_inv n μ hne, mul_assoc (z ^ μ),
    integral_sin_lommelKernel_add_half_eq_inv_mul_sum n hμ z]
/-- **Section 3, Eq. (14)**: Product-sum representation of
$s_{\mu, n + 1/2}(z)$ for $\mu > -1/2$, $z > 0$, and non-vanishing product denominators. -/
theorem lommelS_add_half_eq_prod_sum (n : ℕ) {μ z : ℝ} (hμ : -1 / 2 < μ)
    (hprod : ∀ p < n, 2 * μ + 2 * (p : ℝ) - 2 * (n : ℝ) + 1 ≠ 0) (hz : 0 < z) :
    lommelS μ ((n : ℝ) + 1 / 2) z =
      z ^ μ *
        (∏ p ∈ range n,
          (2 * μ - 4 * (p : ℝ) + 2 * (n : ℝ) - 1) /
            (2 * μ + 2 * (p : ℝ) - 2 * (n : ℝ) + 1)) *
        ∑ k ∈ range (n + 1),
          (∏ q ∈ range k,
            (((q : ℝ) - (n : ℝ)) * ((q : ℝ) + (n : ℝ) + 1)) /
              (((q : ℝ) + 1) * (2 * μ + 2 * (q : ℝ) + 1))) *
            ∫ t in (0 : ℝ)..1, sin (z * t) * (1 - t) ^ ((k : ℝ) + μ - 1 / 2) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ((n : ℝ) + 1 / 2) ^ 2 := by
    intro j hsq
    have hpos1 : 0 < μ + 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hpos2 : 0 < (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : μ + 2 * (j : ℝ) + 1 = (n : ℝ) + 1 / 2 := by nlinarith
    have hlt_r : ((2 * j : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    have hlt : 2 * j < n := Nat.cast_lt.mp hlt_r
    exact hprod (2 * j) hlt (by push_cast; linarith)
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz,
    integral_sin_lommelKernel_eq_prod_sum n hμ hprod z]

end Papers.arxiv_2406_19359
end
