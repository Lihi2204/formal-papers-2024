module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Gonzalo Cao Labora, "An
   approach to Borwein integrals from the point of view of residue theory", arXiv:2407.15856
   (v1), https://arxiv.org/abs/2407.15856v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BorweinIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Borwein Integrals with Generic Frequencies

This module formalizes Section 3.1 of Daniel Cao Labora and Gonzalo Cao Labora,
*"An approach to Borwein integrals from the point of view of residue theory"*
(`arXiv:2407.15856v1`), under standard Lean axioms, building directly on
`PaperLib.Analysis.SpecialFunctions.BorweinIntegral`.

Given a non-increasing sequence of strictly positive real numbers $a_0 \ge a_1 \ge \cdots > 0$
and an index $N \ge 2$ such that
$$a_0 > \sum_{j=1}^{N-1} a_j \qquad \text{and} \qquad a_0 < \sum_{j=1}^N a_j,$$
we establish:

1. **Preservation of the plateau value for $n \le N$**: For every $2 \le n \le N$, the Lebesgue
   integral $\int_{-\infty}^{\infty} \prod_{j=0}^{n-1} \mathrm{sinc}(a_j x) \, dx$ equals
   $\pi / a_0$, and for every $1 \le n \le N$, the symmetric improper integral
   $\lim_{R \to \infty} \int_{-R}^{R} \prod_{j=0}^{n-1} \mathrm{sinc}(a_j x) \, dx$ equals
   $\pi / a_0$.
2. **Exact breakdown formulas at $N + 1$**: Both closed-form expressions for $I_{N+1}$ from
   Section 3.1, together with the strict inequality $I_{N+1} < \pi / a_0$ and non-equality
   $I_{N+1} \neq \pi / a_0$.

## Main declarations

* `Papers.arxiv_2407_15856.sum_borweinFreq_pow_mul_parity_head_true`: universal multinomial
  evaluation of the signed frequency power sum over $\sigma_0 = \mathrm{true}$.
* `Papers.arxiv_2407_15856.borweinIntegralValue_eq_pi_div_of_le`: closed-form evaluation of
  `Real.borweinIntegralValue` on prefixes of length $1 \le n \le N$.
* `Papers.arxiv_2407_15856.tendsto_integral_prod_sinc_of_le`: symmetric improper integral
  evaluation
  $\lim_{R \to \infty} \int_{-R}^{R} \prod_{j < n} \mathrm{sinc}(a_j x) \, dx = \pi / a_0$
  for $1 \le n \le N$.
* `Papers.arxiv_2407_15856.integral_prod_sinc_eq_of_le`: Lebesgue integral evaluation
  $\int_{\mathbb{R}} \prod_{j < n} \mathrm{sinc}(a_j x) \, dx = \pi / a_0$ for $2 \le n \le N$.
* `Papers.arxiv_2407_15856.integral_prod_sinc_succ_eq_div` and
  `Papers.arxiv_2407_15856.integral_prod_sinc_succ_eq`: both exact breakdown formulas for
  $I_{N+1}$.
* `Papers.arxiv_2407_15856.integral_prod_sinc_succ_lt`,
  `Papers.arxiv_2407_15856.integral_prod_sinc_succ_ne`, and
  `Papers.arxiv_2407_15856.generic_frequencies_borwein`: strict inequality, non-equality, and
  combined Theorem 3.1 statement.

## Source correspondence

* `ComplexBorwein.tex` (`arXiv:2407.15856v1`, Section 3.1):
  - Theorem 3.1, plateau case $n \le N$:
    `tendsto_integral_prod_sinc_of_le`, `integral_prod_sinc_eq_of_le`, and
    `generic_frequencies_borwein`.
  - Section 3.1 proof, breakdown formulas at $N + 1$:
    `integral_prod_sinc_succ_eq_div`, `integral_prod_sinc_succ_eq`,
    `integral_prod_sinc_succ_lt`, `integral_prod_sinc_succ_ne`, and
    `generic_frequencies_borwein`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Nat Topology

namespace Papers.arxiv_2407_15856

/-- Universal multinomial identity for the signed frequency power sum restricted to sign vectors
with first entry `true`. Holds for all `1 ≤ n` and arbitrary `b : Fin n → ℝ`. -/
theorem sum_borweinFreq_pow_mul_parity_head_true {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
        Real.borweinFreq b σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) *
        ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), b j := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let A : Finset (Fin n → Bool) := Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j₀ = true)
  have hfilter : A = Finset.univ.filter (fun σ : Fin n → Bool ↦
      ∀ j ∈ ({j₀} : Finset (Fin n)), σ j = true) := by
    ext σ
    simp [A]
  have hexp : ∀ σ : Fin n → Bool,
      Real.borweinFreq b σ ^ (n - 1) * Real.borweinParity σ =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
          (Nat.multinomial Finset.univ p : ℝ) * (∏ j : Fin n, b j ^ p j) *
            (∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1)) := by
    intro σ
    rw [Real.borweinFreq_apply, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.borweinParity_apply, mul_assoc,
      mul_assoc (↑(Nat.multinomial Finset.univ p) : ℝ)]
    congr 1
    have hprod : (∏ j : Fin n, Real.signWeight (σ j) ^ p j) *
        (∏ j : Fin n, Real.signWeight (σ j)) =
        ∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.prod_congr rfl (fun j _ ↦ mul_pow (Real.signWeight (σ j)) (b j) (p j)),
      Finset.prod_mul_distrib, mul_right_comm, hprod, mul_comm]
  calc
    (∑ σ ∈ A, Real.borweinFreq b σ ^ (n - 1) * Real.borweinParity σ)
        = ∑ σ ∈ A, ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
            (Nat.multinomial Finset.univ p : ℝ) * (∏ j : Fin n, b j ^ p j) *
              (∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1)) :=
          Finset.sum_congr rfl fun σ _ ↦ hexp σ
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
          (Nat.multinomial Finset.univ p : ℝ) * (∏ j : Fin n, b j ^ p j) *
            ∑ σ ∈ A, ∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
          (Nat.multinomial Finset.univ p : ℝ) * (∏ j : Fin n, b j ^ p j) *
            (if ∀ j ∉ ({j₀} : Finset (Fin n)), Odd (p j) then (2 : ℝ) ^ (n - 1) else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hfilter, Real.sum_borweinParity_mul_pow_eq_ite_odd n {j₀} p, Finset.card_singleton]
    _ = (2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) *
          ∏ j ∈ Finset.univ.erase j₀, b j := by
          let p₀ : Fin n → ℕ := fun j ↦ if j = j₀ then 0 else 1
          have hp₀_sum : (∑ j ∈ (Finset.univ : Finset (Fin n)), p₀ j) = n - 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have h0 : p₀ j₀ = 0 := by simp [p₀]
            have h1 : (∑ j ∈ Finset.univ.erase j₀, p₀ j) = n - 1 := by
              have hcon : (∑ j ∈ Finset.univ.erase j₀, p₀ j) =
                  ∑ _j ∈ Finset.univ.erase j₀, (1 : ℕ) :=
                Finset.sum_congr rfl fun j hj ↦ by
                  simp [p₀, (Finset.mem_erase.mp hj).1]
              rw [hcon, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
            omega
          have hp₀_mem : p₀ ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1) := by
            simp [hp₀_sum]
          have hp₀_odd : ∀ j ∉ ({j₀} : Finset (Fin n)), Odd (p₀ j) := by
            intro j hj
            have hne : j ≠ j₀ := by simpa using hj
            simp only [p₀, hne, ↓reduceIte]
            exact odd_one
          have huniq : ∀ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
              p ≠ p₀ →
              (Nat.multinomial Finset.univ p : ℝ) * (∏ j : Fin n, b j ^ p j) *
                (if ∀ j ∉ ({j₀} : Finset (Fin n)), Odd (p j)
                 then (2 : ℝ) ^ (n - 1) else 0) = 0 := by
            intro p hp hne
            by_cases hodd : ∀ j ∉ ({j₀} : Finset (Fin n)), Odd (p j)
            · exfalso
              apply hne
              have hsum_p : (∑ j : Fin n, p j) = n - 1 := (Finset.mem_piAntidiag.mp hp).1
              have hge1 : ∀ j ∈ Finset.univ.erase j₀, 1 ≤ p j := fun j hj ↦
                (hodd j (by simpa using (Finset.mem_erase.mp hj).1)).pos
              have hcard_le : n - 1 ≤ ∑ j ∈ Finset.univ.erase j₀, p j := by
                have hc : (∑ _j ∈ Finset.univ.erase j₀, (1 : ℕ)) = n - 1 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one,
                    Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
                rw [← hc]
                exact Finset.sum_le_sum hge1
              have hsplit_p : p j₀ + ∑ j ∈ Finset.univ.erase j₀, p j = n - 1 := by
                rw [Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                exact hsum_p
              have hpj₀ : p j₀ = 0 := by omega
              have hsum_eq : (∑ _j ∈ Finset.univ.erase j₀, (1 : ℕ)) =
                  ∑ j ∈ Finset.univ.erase j₀, p j := by
                rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
                omega
              have hp_rest : ∀ j ∈ Finset.univ.erase j₀, p j = 1 := fun j hj ↦
                ((Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq j hj).symm
              ext j
              by_cases hj : j = j₀
              · subst hj; simp [p₀, hpj₀]
              · simp [p₀, hj, hp_rest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
            · rw [ite_eq_right hodd, mul_zero]
          rw [Finset.sum_eq_single p₀ huniq (fun h ↦ False.elim (h hp₀_mem))]
          have hmult : Nat.multinomial Finset.univ p₀ = Nat.factorial (n - 1) := by
            rw [Nat.multinomial, hp₀_sum]
            have hprod1 : (∏ j : Fin n, (p₀ j)!) = 1 :=
              Finset.prod_eq_one fun j _ ↦ by
                by_cases hj : j = j₀ <;> simp [p₀, hj]
            rw [hprod1, Nat.div_one]
          have hprod_b : (∏ j : Fin n, b j ^ p₀ j) = ∏ j ∈ Finset.univ.erase j₀, b j := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
            have h0 : b j₀ ^ p₀ j₀ = 1 := by simp [p₀]
            rw [h0, one_mul]
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [p₀, (Finset.mem_erase.mp hj).1]
          rw [ite_eq_left hp₀_odd, hmult, hprod_b]
          ring

private lemma sum_Ico_one_eq_sum_erase_zero {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico 1 n, f k) =
      ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f (j : ℕ) := by
  have h1 : (∑ k ∈ Finset.Ico 1 n, f k) = ∑ m ∈ Finset.range (n - 1), f (m + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring_nf
  have h2 : (∑ j : Fin n, f (j : ℕ)) =
      f 0 + ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f (j : ℕ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  have h3 : (∑ j : Fin n, f (j : ℕ)) = f 0 + ∑ m ∈ Finset.range (n - 1), f (m + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (k + 1)) m]
  linarith

private lemma borweinFreq_head_true_ge {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha_pos : ∀ j, 0 < a j) (σ : Fin n → Bool) (hσ : σ ⟨0, hn⟩ = true) :
    a 0 - ∑ k ∈ Finset.Ico 1 n, a k ≤ Real.borweinFreq (fun j : Fin n ↦ a j) σ := by
  let j₀ : Fin n := ⟨0, hn⟩
  rw [Real.borweinFreq_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hhead : Real.signWeight (σ j₀) * a (j₀ : ℕ) = a 0 := by
    change Real.signWeight (σ j₀) * a 0 = a 0
    rw [hσ, Real.signWeight_true, one_mul]
  have htail : -(∑ j ∈ Finset.univ.erase j₀, a (j : ℕ)) ≤
      ∑ j ∈ Finset.univ.erase j₀, Real.signWeight (σ j) * a (j : ℕ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases h : σ j
    · simp
    · simp only [Real.signWeight_true, one_mul, neg_le_self_iff]
      exact (ha_pos j).le
  rw [sum_Ico_one_eq_sum_erase_zero hn a]
  linarith

/-- For `1 ≤ n ≤ N` with `∑ j ∈ Finset.Ico 1 N, a j < a 0`, the master Borwein integral value
`Real.borweinIntegralValue (fun j : Fin n ↦ a j)` equals `Real.pi / a 0`. -/
theorem borweinIntegralValue_eq_pi_div_of_le (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j)
    (N : ℕ) (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    Real.borweinIntegralValue (fun j : Fin n ↦ a j) = Real.pi / a 0 := by
  classical
  let a_fin : Fin n → ℝ := fun j ↦ a j
  let j₀ : Fin n := ⟨0, hn1⟩
  have h_lt_n : ∑ j ∈ Finset.Ico 1 n, a j < a 0 := by
    have hsub : Finset.Ico 1 n ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_right hnN
    have hle : ∑ j ∈ Finset.Ico 1 n, a j ≤ ∑ j ∈ Finset.Ico 1 N, a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (ha_pos j).le
    exact hle.trans_lt h_lt
  have hpos_iff : ∀ σ : Fin n → Bool, 0 < Real.borweinFreq a_fin σ ↔ σ j₀ = true := by
    intro σ
    constructor
    · intro hpos
      by_contra hfalse
      have hσf : σ j₀ = false := Bool.eq_false_iff.mpr hfalse
      let not_σ : Fin n → Bool := fun j ↦ !σ j
      have hnot_true : not_σ j₀ = true := by simp [not_σ, hσf]
      have hge := borweinFreq_head_true_ge hn1 a ha_pos not_σ hnot_true
      have hneg : Real.borweinFreq a_fin not_σ = -Real.borweinFreq a_fin σ :=
        Real.borweinFreq_not a_fin σ
      linarith
    · intro htrue
      exact (sub_pos.mpr h_lt_n).trans_le (borweinFreq_head_true_ge hn1 a ha_pos σ htrue)
  rw [Real.borweinIntegralValue_def]
  have hsum_eq :
      (∑ σ : Fin n → Bool,
        if 0 < Real.borweinFreq a_fin σ then
          Real.borweinFreq a_fin σ ^ (n - 1) * Real.borweinParity σ else 0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j₀ = true),
        Real.borweinFreq a_fin σ ^ (n - 1) * Real.borweinParity σ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [hpos_iff σ]
  have hhead_sum := sum_borweinFreq_pow_mul_parity_head_true hn1 a_fin
  have hj₀_def : (⟨0, hn1⟩ : Fin n) = j₀ := rfl
  rw [hj₀_def] at hhead_sum
  rw [hsum_eq, hhead_sum]
  have hprod_split : (∏ j : Fin n, a_fin j) = a 0 * ∏ j ∈ Finset.univ.erase j₀, a_fin j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  rw [hprod_split]
  have ha0_ne : a 0 ≠ 0 := (ha_pos 0).ne'
  have hprod_ne : (∏ j ∈ Finset.univ.erase j₀, a_fin j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha_pos j).ne'
  have h2_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hfact_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Generic-frequency Borwein theorem (improper integral on the plateau $1 \le n \le N$).**
For any $1 \le n \le N$, the symmetric improper integral
$\lim_{R \to \infty} \int_{-R}^{R} \prod_{j < n} \mathrm{sinc}(a_j x) \, dx$ converges to
$\pi / a_0$. -/
theorem tendsto_integral_prod_sinc_of_le (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j)
    (N : ℕ) (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ∏ j : Fin n, Real.sinc (a j * x)) atTop
      (𝓝 (Real.pi / a 0)) := by
  have h := Real.tendsto_integral_prod_sinc_atTop hn1 (fun j : Fin n ↦ a j)
    (fun j ↦ ha_pos j)
  rwa [borweinIntegralValue_eq_pi_div_of_le a ha_pos N h_lt hn1 hnN] at h

/-- **Generic-frequency Borwein theorem (Lebesgue integral on the plateau $2 \le n \le N$).**
For any $2 \le n \le N$, the Lebesgue integral
$\int_{\mathbb{R}} \prod_{j < n} \mathrm{sinc}(a_j x) \, dx$ equals $\pi / a_0$. -/
theorem integral_prod_sinc_eq_of_le (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j)
    (N : ℕ) (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) = Real.pi / a 0 := by
  rw [Real.integral_prod_sinc hn2 (fun j : Fin n ↦ a j) (fun j ↦ ha_pos j),
    borweinIntegralValue_eq_pi_div_of_le a ha_pos N h_lt (by omega) hnN]

/-- **Generic-frequency breakdown formula at $N + 1$ (additive remainder form).**
When $a_0 > a_1 \ge \cdots \ge a_N > 0$ satisfies $\sum_{j=1}^{N-1} a_j < a_0 < \sum_{j=1}^N a_j$,
$$I_{N+1} = \pi \left( \frac{1}{a_0} - \frac{1}{2^{N-1}} \cdot
  \frac{1}{N! \prod_{j=0}^N a_j} \cdot \left| a_0 - \sum_{j=1}^N a_j \right|^N \right).$$ -/
theorem integral_prod_sinc_succ_eq (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (N : ℕ) (hN : 2 ≤ N)
    (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    (h_gt : a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j) :
    (∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) =
      Real.pi * (1 / a 0 - (2 : ℝ)⁻¹ ^ (N - 1) *
        (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) := by
  classical
  let a_fin : Fin (N + 1) → ℝ := fun j ↦ a j
  rw [Real.integral_prod_sinc (by omega : 2 ≤ N + 1) a_fin (fun j ↦ ha_pos j),
    Real.borweinIntegralValue_def]
  simp only [Nat.add_sub_cancel]
  let σ_star : Fin (N + 1) → Bool := fun j ↦ decide (j = 0)
  let not_σ_star : Fin (N + 1) → Bool := fun j ↦ !σ_star j
  have hσ_star_0 : σ_star 0 = true := by simp [σ_star]
  have hσ_star_ne : ∀ j : Fin (N + 1), j ≠ 0 → σ_star j = false := fun j hj ↦ by
    simp [σ_star, hj]
  have hfreq_star :
      Real.borweinFreq a_fin σ_star = a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j := by
    rw [Real.borweinFreq_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, a_fin]
    rw [hσ_star_0, Real.signWeight_true, one_mul]
    have htail :
        (∑ i : Fin N, Real.signWeight (σ_star i.succ) * a (i + 1)) =
          -∑ j ∈ Finset.Ico 1 (N + 1), a j := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
      have hterm : (∑ i : Fin N, Real.signWeight (σ_star i.succ) * a ((i : ℕ) + 1)) =
          ∑ i : Fin N, -a (1 + (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hσ_star_ne _ (Fin.succ_ne_zero i), Real.signWeight_false, neg_one_mul, add_comm 1]
      rw [hterm, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ -a (1 + k)) N]
    rw [htail, sub_eq_add_neg]
  have hfreq_star_neg : Real.borweinFreq a_fin σ_star < 0 := by
    rw [hfreq_star]
    linarith
  have hpos_of_true_ne : ∀ σ : Fin (N + 1) → Bool,
      σ 0 = true → σ ≠ σ_star → 0 < Real.borweinFreq a_fin σ := by
    intro σ hσ0 hne
    have hex : ∃ j₀ : Fin (N + 1), σ j₀ ≠ σ_star j₀ := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_ne : j₀ ≠ 0 := by
      intro h0
      subst h0
      exact hj₀ (hσ0.trans hσ_star_0.symm)
    have hσj₀ : σ j₀ = true := by
      have hsf := hσ_star_ne j₀ hj₀_ne
      cases h : σ j₀
      · exact False.elim (hj₀ (h.trans hsf.symm))
      · rfl
    have hj₀_mem : j₀ ∈ Finset.univ.erase (0 : Fin (N + 1)) :=
      Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
    have hsplit1 :
        Real.borweinFreq a_fin σ =
          a 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.signWeight (σ j) * a j := by
      rw [Real.borweinFreq_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
      change Real.signWeight (σ 0) * a 0 + _ = _
      rw [hσ0, Real.signWeight_true, one_mul]
    have hsplit2 :
        (∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.signWeight (σ j) * a j) =
          a j₀ + ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j₀,
            Real.signWeight (σ j) * a j := by
      rw [← Finset.add_sum_erase _ _ hj₀_mem]
      rw [hσj₀, Real.signWeight_true, one_mul]
    have htail_ge :
        -(∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j₀, a j) ≤
          ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j₀,
            Real.signWeight (σ j) * a j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      cases h : σ j
      · simp
      · simp only [Real.signWeight_true, one_mul, neg_le_self_iff]
        exact (ha_pos j).le
    have herase_sum :
        (∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a (j : ℕ)) =
          a j₀ + ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j₀, a (j : ℕ) :=
      (Finset.add_sum_erase _ (fun j : Fin (N + 1) ↦ a (j : ℕ)) hj₀_mem).symm
    have hIco_split :
        (∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a (j : ℕ)) =
          (∑ k ∈ Finset.Ico 1 N, a k) + a N := by
      have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
      rw [← h0, ← sum_Ico_one_eq_sum_erase_zero (Nat.succ_pos N) a,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ N)]
    have hj₀_le : a N ≤ a j₀ := ha_anti (Nat.lt_succ_iff.mp j₀.isLt)
    have haN_pos : 0 < a N := ha_pos N
    linarith
  have hpos_iff_ne : ∀ σ : Fin (N + 1) → Bool, σ ≠ σ_star → σ ≠ not_σ_star →
      (0 < Real.borweinFreq a_fin σ ↔ σ 0 = true) := by
    intro σ h1 h2
    cases h0 : σ 0
    · simp only [Bool.false_eq_true, iff_false, not_lt]
      let not_σ : Fin (N + 1) → Bool := fun j ↦ !σ j
      have hn0 : not_σ 0 = true := by simp [not_σ, h0]
      have hne : not_σ ≠ σ_star := by
        intro heq
        apply h2
        ext j
        have hj := congr_fun heq j
        dsimp only [not_σ] at hj
        simp [not_σ_star, ← hj]
      have hpos := hpos_of_true_ne not_σ hn0 hne
      rw [Real.borweinFreq_not] at hpos
      linarith
    · simp only [iff_true]
      exact hpos_of_true_ne σ h0 h1
  let F : (Fin (N + 1) → Bool) → ℝ :=
    fun σ ↦ Real.borweinFreq a_fin σ ^ N * Real.borweinParity σ
  let A : Finset (Fin (N + 1) → Bool) :=
    Finset.univ.filter (fun σ : Fin (N + 1) → Bool ↦ σ 0 = true)
  let B : Finset (Fin (N + 1) → Bool) :=
    Finset.univ.filter (fun σ : Fin (N + 1) → Bool ↦ 0 < Real.borweinFreq a_fin σ)
  have hstar_mem_A : σ_star ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_star_0⟩
  have hnot_star_notMem_A : not_σ_star ∉ A := by
    simp [A, not_σ_star, hσ_star_0]
  have hstar_notMem_B : σ_star ∉ B := by
    simp [B, not_lt.mpr hfreq_star_neg.le]
  have hnot_star_mem_B : not_σ_star ∈ B := by
    have hpos : 0 < Real.borweinFreq a_fin not_σ_star := by
      change 0 < Real.borweinFreq a_fin (fun j ↦ !σ_star j)
      rw [Real.borweinFreq_not]
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  have hB_eq : B = insert not_σ_star (A.erase σ_star) := by
    ext σ
    by_cases h1 : σ = σ_star
    · subst h1
      have hne : σ_star ≠ not_σ_star := fun h ↦ by
        have := congr_fun h 0
        simp [not_σ_star, hσ_star_0] at this
      simp [hstar_notMem_B, hne]
    · by_cases h2 : σ = not_σ_star
      · subst h2
        simp [hnot_star_mem_B]
      · simp [B, A, h1, h2, hpos_iff_ne σ h1 h2]
  have hnot_star_notMem_erase : not_σ_star ∉ A.erase σ_star := fun h ↦
    hnot_star_notMem_A (Finset.mem_erase.mp h).2
  have hsum_B : (∑ σ ∈ B, F σ) = (∑ σ ∈ A, F σ) + (-F σ_star + F not_σ_star) := by
    rw [hB_eq, Finset.sum_insert hnot_star_notMem_erase]
    have hA_split : (∑ σ ∈ A, F σ) = F σ_star + ∑ σ ∈ A.erase σ_star, F σ :=
      (Finset.add_sum_erase A F hstar_mem_A).symm
    linarith
  have hpar_star : Real.borweinParity σ_star = (-1 : ℝ) ^ N := by
    rw [Real.borweinParity_apply, Fin.prod_univ_succ, hσ_star_0, Real.signWeight_true, one_mul]
    have hprod : (∏ i : Fin N, Real.signWeight (σ_star i.succ)) = ∏ _i : Fin N, (-1 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hσ_star_ne _ (Fin.succ_ne_zero i), Real.signWeight_false]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpar_not_star : Real.borweinParity not_σ_star = -1 := by
    change Real.borweinParity (fun j ↦ !σ_star j) = -1
    rw [Real.borweinParity_not, hpar_star, pow_succ', mul_assoc, ← mul_pow]
    norm_num
  have habs_star : Real.borweinFreq a_fin σ_star = -|a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| := by
    rw [hfreq_star, abs_of_neg (by linarith)]
    ring
  have habs_not_star :
      Real.borweinFreq a_fin not_σ_star = |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| := by
    change Real.borweinFreq a_fin (fun j ↦ !σ_star j) = _
    rw [Real.borweinFreq_not, habs_star, neg_neg]
  have hdiff_star : -F σ_star + F not_σ_star =
      -2 * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N := by
    dsimp only [F]
    rw [hpar_star, hpar_not_star, habs_star, habs_not_star,
      neg_eq_neg_one_mul |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j|, mul_pow]
    have hneg1 : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      -((-1 : ℝ) ^ N * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N * (-1 : ℝ) ^ N) +
          |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N * (-1 : ℝ)
          = -(((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) -
              |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N := by ring
      _ = -2 * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N := by
            rw [hneg1, one_mul]
            ring
  have hsum_A :
      (∑ σ ∈ A, F σ) =
        (2 : ℝ) ^ N * (Nat.factorial N : ℝ) *
          ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j := by
    have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    simpa [A, F, h0] using sum_borweinFreq_pow_mul_parity_head_true (Nat.succ_pos N) a_fin
  have hfilter_B :
      (∑ σ : Fin (N + 1) → Bool,
        if 0 < Real.borweinFreq a_fin σ then F σ else 0) = ∑ σ ∈ B, F σ := by
    rw [Finset.sum_filter]
  rw [hfilter_B, hsum_B, hsum_A, hdiff_star]
  have hprod_split :
      (∏ j : Fin (N + 1), a_fin j) =
        a 0 * ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    rfl
  have ha0_ne : a 0 ≠ 0 := (ha_pos 0).ne'
  have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha_pos j).ne'
  have hprod_all_ne : (∏ j : Fin (N + 1), a_fin j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha_pos j).ne'
  have h2_pow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs =>
      arg 2
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ N)]
    rw [pow_succ']
  have h2_inv : (2 : ℝ)⁻¹ ^ (N - 1) = ((2 : ℝ) ^ (N - 1))⁻¹ := inv_pow 2 (N - 1)
  have h2_ne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  have hfact_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [h2_inv]
  calc
    Real.pi / ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) * ∏ j : Fin (N + 1), a_fin j) *
        ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) *
            ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j +
          -2 * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N)
        = Real.pi *
            (((2 : ℝ) ^ N * (Nat.factorial N : ℝ) *
                ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j) /
              ((2 : ℝ) ^ N * (Nat.factorial N : ℝ) *
                (a 0 * ∏ j ∈ Finset.univ.erase (0 : Fin (N + 1)), a_fin j)) -
              (2 * |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) /
                ((2 * (2 : ℝ) ^ (N - 1)) * (Nat.factorial N : ℝ) *
                  ∏ j : Fin (N + 1), a_fin j)) := by
          rw [← hprod_split, h2_pow]
          ring
    _ = Real.pi * (1 / a 0 - ((2 : ℝ) ^ (N - 1))⁻¹ *
          (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
          |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) := by
          congr 1
          congr 1
          · field_simp
          · dsimp only [a_fin]
            field_simp

/-- **Generic-frequency breakdown formula at $N + 1$ (normalized multiplicative form).**
Under the hypotheses of `integral_prod_sinc_succ_eq`,
$$I_{N+1} = \frac{\pi}{a_0} \left( 1 - \frac{1}{2^{N-1}} \cdot
  \frac{\prod_{j=0}^N (a_0 / a_j)}{N!} \cdot
  \left| 1 - \sum_{j=1}^N \frac{a_j}{a_0} \right|^N \right).$$ -/
theorem integral_prod_sinc_succ_eq_div (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (N : ℕ) (hN : 2 ≤ N)
    (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    (h_gt : a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j) :
    (∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) =
      (Real.pi / a 0) * (1 - (2 : ℝ)⁻¹ ^ (N - 1) *
        ((∏ j : Fin (N + 1), a 0 / a j) / Nat.factorial N) *
        |1 - ∑ j ∈ Finset.Ico 1 (N + 1), a j / a 0| ^ N) := by
  rw [integral_prod_sinc_succ_eq a ha_pos ha_anti N hN h_lt h_gt]
  have ha0_pos : 0 < a 0 := ha_pos 0
  have ha0_ne : a 0 ≠ 0 := ha0_pos.ne'
  have hprod_div : (∏ j : Fin (N + 1), a 0 / a j) = a 0 ^ (N + 1) / ∏ j : Fin (N + 1), a j := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib]
  have habs_div :
      |1 - ∑ j ∈ Finset.Ico 1 (N + 1), a j / a 0| ^ N =
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N / a 0 ^ N := by
    have h1 : 1 - ∑ j ∈ Finset.Ico 1 (N + 1), a j / a 0 =
        (a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j) / a 0 := by
      rw [← Finset.sum_div, sub_div, div_self ha0_ne]
    rw [h1, abs_div, abs_of_pos ha0_pos, div_pow]
  have hprod_ne : (∏ j : Fin (N + 1), a j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ha_pos j).ne'
  have hfact_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hprod_div, habs_div, pow_succ (a 0) N]
  field_simp

/-- **Strict breakdown inequality at $N + 1$**: $I_{N+1} < \pi / a_0$. -/
theorem integral_prod_sinc_succ_lt (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (N : ℕ) (hN : 2 ≤ N)
    (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    (h_gt : a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j) :
    (∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) < Real.pi / a 0 := by
  rw [integral_prod_sinc_succ_eq a ha_pos ha_anti N hN h_lt h_gt]
  have hrem_pos :
      0 < Real.pi * ((2 : ℝ)⁻¹ ^ (N - 1) *
        (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hprod : 0 < ∏ j : Fin (N + 1), a j := Finset.prod_pos fun j _ ↦ ha_pos j
    have hfact : (0 : ℝ) < Nat.factorial N := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have habs : 0 < |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| :=
      abs_pos.mpr (sub_ne_zero.mpr h_gt.ne)
    positivity
  have hsplit :
      Real.pi * (1 / a 0 - (2 : ℝ)⁻¹ ^ (N - 1) *
        (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) =
      Real.pi / a 0 - Real.pi * ((2 : ℝ)⁻¹ ^ (N - 1) *
        (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N) := by
    ring
  rw [hsplit]
  exact sub_lt_self (Real.pi / a 0) hrem_pos

/-- **Generic-frequency Borwein theorem (non-equality at $N + 1$)**:
$I_{N+1} \neq \pi / a_0$. -/
theorem integral_prod_sinc_succ_ne (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (N : ℕ) (hN : 2 ≤ N)
    (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    (h_gt : a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j) :
    (∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) ≠ Real.pi / a 0 :=
  (integral_prod_sinc_succ_lt a ha_pos ha_anti N hN h_lt h_gt).ne

/-- **Generic-frequency Borwein theorem (combined statement).**
For a non-increasing sequence of positive real numbers `a : ℕ → ℝ` and `N ≥ 2` with
`∑ j ∈ Finset.Ico 1 N, a j < a 0` and `a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j`:
1. For every `1 ≤ n ≤ N`, the symmetric improper integral converges to `Real.pi / a 0`.
2. For every `2 ≤ n ≤ N`, the Lebesgue integral equals `Real.pi / a 0`.
3. For `N + 1`, both breakdown formulas at $N + 1$ hold, and `I_{N+1} < Real.pi / a 0` (hence
   `I_{N+1} ≠ Real.pi / a 0`). -/
theorem generic_frequencies_borwein (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (N : ℕ) (hN : 2 ≤ N)
    (h_lt : ∑ j ∈ Finset.Ico 1 N, a j < a 0)
    (h_gt : a 0 < ∑ j ∈ Finset.Ico 1 (N + 1), a j) :
    (∀ n : ℕ, 1 ≤ n → n ≤ N →
      Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, ∏ j : Fin n, Real.sinc (a j * x)) atTop
        (𝓝 (Real.pi / a 0))) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ N →
      (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) = Real.pi / a 0) ∧
    ((∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) =
      (Real.pi / a 0) * (1 - (2 : ℝ)⁻¹ ^ (N - 1) *
        ((∏ j : Fin (N + 1), a 0 / a j) / Nat.factorial N) *
        |1 - ∑ j ∈ Finset.Ico 1 (N + 1), a j / a 0| ^ N)) ∧
    ((∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) =
      Real.pi * (1 / a 0 - (2 : ℝ)⁻¹ ^ (N - 1) *
        (1 / (Nat.factorial N * ∏ j : Fin (N + 1), a j)) *
        |a 0 - ∑ j ∈ Finset.Ico 1 (N + 1), a j| ^ N)) ∧
    ((∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) < Real.pi / a 0) ∧
    ((∫ x : ℝ, ∏ j : Fin (N + 1), Real.sinc (a j * x)) ≠ Real.pi / a 0) :=
  ⟨fun _ hn1 hnN ↦ tendsto_integral_prod_sinc_of_le a ha_pos N h_lt hn1 hnN,
   fun _ hn2 hnN ↦ integral_prod_sinc_eq_of_le a ha_pos N h_lt hn2 hnN,
   integral_prod_sinc_succ_eq_div a ha_pos ha_anti N hN h_lt h_gt,
   integral_prod_sinc_succ_eq a ha_pos ha_anti N hN h_lt h_gt,
   integral_prod_sinc_succ_lt a ha_pos ha_anti N hN h_lt h_gt,
   integral_prod_sinc_succ_ne a ha_pos ha_anti N hN h_lt h_gt⟩

end Papers.arxiv_2407_15856
