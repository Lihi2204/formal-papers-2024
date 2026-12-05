module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.CMPreserving

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Comparison Principles and Discrete Fractional Barriers

Formalizes the variable-coefficient discrete comparison principle (Lemma 4.1, `\ref{dis-com-prin}`)
and constructs the uniform-in-$\tau$ discrete subsolution and supersolution barriers used in
Theorems 4.1–4.2 of Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete
monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*,
arXiv:2407.00893, under standard Lean axioms.

## Main declarations

- `discreteComparison_le`, `discreteComparisonPrinciple`, `discreteComparison_rpow_le`:
  variable-coefficient discrete fractional comparison principles for $\mathcal{CM}$-preserving
  schemes.
- `rpow_half_neg_le`, `le_mul_rpow_of_div_rpow_le`, `sum_Icc_forward_diff_telescope`:
  auxiliary algebraic and telescoping estimates for discrete fractional barriers.
- `exists_subsolution_barrier`, `exists_supersolution_barrier`:
  uniform-in-$\tau$ discrete subsolution and supersolution barriers on uniform time meshes
  $\{n \tau\}_{n \ge 0}$.

## Source correspondence (`CM-preserving_final.tex`, Section 4)
Lemma `\ref{dis-com-prin}` (Lemma 4.1), and barrier constructions in the proofs of
Theorems `\ref{uni-decay}` (Theorem 4.1) and `\ref{dis-nonli-f}` (Theorem 4.2).
-/

@[expose] public section

open NumericalAnalysis

namespace Papers.arxiv_2407_00893

section DiscreteComparison

/-- Two-sequence variable-coefficient discrete fractional comparison principle for
$\mathcal{CM}$-preserving schemes. -/
theorem discreteComparison_le {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (β : ℝ) {f : ℝ → ℝ} (hf : Monotone f)
    {u w : ℕ → ℝ} (h0 : u 0 ≤ w 0)
    (hle : ∀ n : ℕ, 1 ≤ n →
      discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ β * f (u n) ≤
        discreteCaputo ω α τ w n + ν * ((n : ℝ) * τ) ^ β * f (w n)) :
    ∀ n : ℕ, u n ≤ w n :=
  discreteCaputo_le_of_monotone hω.w0_pos (fun k hk ↦ (hω.wk_neg k hk).le)
    (fun _ hn ↦ (hω.discreteCaputoDelta_neg hn).le) hτ
    (fun n z ↦ ν * ((n : ℝ) * τ) ^ β * f z) (fun _ hn _ _ hab ↦ mul_le_mul_of_nonneg_left
      (hf hab) (mul_nonneg hν.le (Real.rpow_nonneg (mul_pos (Nat.cast_pos.mpr hn) hτ).le β)))
    h0 hle

/-- Variable-coefficient discrete fractional comparison principle for discrete subsolutions and
supersolutions of $\mathcal{D}_\tau^\alpha y_n + \nu t_n^\beta f(y_n) = 0$. -/
theorem discreteComparisonPrinciple {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (β : ℝ) {f : ℝ → ℝ} (hf : Monotone f)
    {u y w : ℕ → ℝ} (h0_uy : u 0 ≤ y 0) (h0_yw : y 0 ≤ w 0)
    (hu : ∀ n : ℕ, 1 ≤ n →
      discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ β * f (u n) ≤ 0)
    (hy : ∀ n : ℕ, 1 ≤ n →
      discreteCaputo ω α τ y n + ν * ((n : ℝ) * τ) ^ β * f (y n) = 0)
    (hw : ∀ n : ℕ, 1 ≤ n →
      0 ≤ discreteCaputo ω α τ w n + ν * ((n : ℝ) * τ) ^ β * f (w n)) :
    ∀ n : ℕ, u n ≤ y n ∧ y n ≤ w n := fun n ↦
  ⟨discreteComparison_le hω hτ hν β hf h0_uy (fun k hk ↦ (hu k hk).trans_eq (hy k hk).symm) n,
   discreteComparison_le hω hτ hν β hf h0_yw (fun k hk ↦ (hy k hk).le.trans (hw k hk)) n⟩

/-- Power-nonlinearity specialization of `discreteComparison_le` for nonnegative sequences. -/
lemma discreteComparison_rpow_le {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {τ ν γ : ℝ} (hτ : 0 < τ) (hν : 0 < ν) (hγ : 0 < γ) (β : ℝ)
    {u w : ℕ → ℝ} (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hw_nn : ∀ n : ℕ, 0 ≤ w n) (h0 : u 0 ≤ w 0)
    (hle : ∀ n : ℕ, 1 ≤ n →
      discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ β * (u n) ^ γ ≤
        discreteCaputo ω α τ w n + ν * ((n : ℝ) * τ) ^ β * (w n) ^ γ) :
    ∀ n : ℕ, u n ≤ w n := by
  let f : ℝ → ℝ := fun z ↦ (max z 0) ^ γ
  refine discreteComparison_le hω hτ hν β (fun a b hab ↦
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max hab le_rfl) hγ.le) h0 fun n hn ↦ ?_
  simpa only [f, max_eq_left (hu_nn n), max_eq_left (hw_nn n)] using hle n hn

end DiscreteComparison

section DiscreteBarrierConstruction

private lemma rpow_neg_diff_le {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    a ^ (-p) - b ^ (-p) ≤ p * a ^ (-p - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-p))
      (fun t ↦ -p * t ^ (-p - 1)) hlt (fun t ht ↦ (Real.continuousAt_rpow_const t (-p)
        (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt)
      (fun _ ht ↦ Real.hasDerivAt_rpow_const (p := -p) (Or.inl (ha.trans ht.1).ne'))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξeq
    have hξ_pow := Real.rpow_le_rpow_of_nonpos ha hξ.1.le (by linarith : -p - 1 ≤ 0)
    calc a ^ (-p) - b ^ (-p) = p * ξ ^ (-p - 1) * (b - a) := by linarith
      _ ≤ p * a ^ (-p - 1) * (b - a) := by gcongr

private lemma rpow_q_sub_alpha_div_le {t q α : ℝ} (ht : 0 < t) (hq : 0 < q) :
    t ^ (q - α) / (t + 1) ^ q ≤ t ^ (-α) := by
  rw [show t ^ (q - α) = t ^ (-α) * t ^ q by rw [← Real.rpow_add ht]; congr 1; ring,
    div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) q)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le (by linarith) hq.le)
    (Real.rpow_nonneg ht.le (-α))

private lemma one_div_one_add_rpow_le {t p : ℝ} (ht : 0 < t) : 1 / (1 + t ^ p) ≤ t ^ (-p) := by
  rw [Real.rpow_neg ht.le, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht p) (by linarith)

/-- Negative-exponent power comparison on the lower half-interval `n / 2 ≤ k`. -/
lemma rpow_half_neg_le {α k n : ℝ} (hα : 0 ≤ α) (hn : 0 < n) (hk : n / 2 ≤ k) :
    k ^ (-α) ≤ 2 ^ α * n ^ (-α) := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hk (neg_nonpos.mpr hα)).trans_eq ?_
  rw [Real.rpow_neg (by positivity), Real.div_rpow hn.le two_pos.le, inv_div,
    div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_comm]

private lemma neg_rpow_cancel_eq {ν C t q α γ : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hγ : γ ≠ 0) :
    ν * t ^ (q - α) * (C * t ^ (-(q / γ))) ^ γ = (ν * C ^ γ) * t ^ (-α) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show -(q / γ) * γ = -q by field_simp]
  calc ν * t ^ (q - α) * (C ^ γ * t ^ (-q)) = (ν * C ^ γ) * (t ^ (q - α) * t ^ (-q)) := by ring
    _ = (ν * C ^ γ) * t ^ (-α) := by rw [← Real.rpow_add ht, show q - α + -q = -α by ring]

private lemma sub_threshold_gamma_eq {C₃ ν y₀ γ : ℝ} (hC₃ : 0 < C₃) (hν : 0 < ν)
    (hy₀ : 0 < y₀) (hγ : 0 < γ) :
    y₀ * (C₃ * y₀ ^ (1 - γ) / (4 * ν)) ^ (1 / γ) = (C₃ * y₀ / (4 * ν)) ^ (1 / γ) := by
  have hy_pos : 0 < y₀ ^ (1 - γ) := Real.rpow_pos_of_pos hy₀ _
  rw [show C₃ * y₀ ^ (1 - γ) / (4 * ν) = (C₃ / (4 * ν)) * y₀ ^ (1 - γ) by ring,
    Real.mul_rpow (by positivity) hy_pos.le, ← Real.rpow_mul hy₀.le,
    show (1 - γ) * (1 / γ) = 1 / γ - 1 by field_simp, Real.rpow_sub hy₀, Real.rpow_one,
    show y₀ * ((C₃ / (4 * ν)) ^ (1 / γ) * (y₀ ^ (1 / γ) / y₀)) =
      (C₃ / (4 * ν)) ^ (1 / γ) * (y₀ ^ (1 / γ) / y₀ * y₀) by ring,
    div_mul_cancel₀ _ hy₀.ne', ← Real.mul_rpow (by positivity) hy₀.le]
  congr 1; ring

/-- Convert `(K / ν) ^ (1 / γ) ≤ M` into `K ≤ ν * M ^ γ` when `K ≥ 0`, `ν > 0`, `γ > 0`. -/
lemma le_mul_rpow_of_div_rpow_le {K ν M γ : ℝ} (hK : 0 ≤ K) (hν : 0 < ν) (hγ : 0 < γ)
    (h : (K / ν) ^ (1 / γ) ≤ M) : K ≤ ν * M ^ γ := by
  have h2 : K / ν ≤ M ^ γ :=
    (by rw [← Real.rpow_mul (div_nonneg hK hν.le), one_div_mul_cancel hγ.ne', Real.rpow_one] :
      K / ν = ((K / ν) ^ (1 / γ)) ^ γ) ▸ Real.rpow_le_rpow (by positivity) h hγ.le
  exact ((div_le_iff₀ hν).mp h2).trans_eq (mul_comm _ _)

private lemma neg_K_div_le {K_req t q α : ℝ} (ht : 0 < t) (hq : 0 < q) (hK_nn : 0 ≤ K_req) :
    -K_req * t ^ (-α) ≤ -K_req * t ^ (q - α) / (t + 1) ^ q := by
  rw [show -K_req * t ^ (-α) = -(K_req * t ^ (-α)) by ring,
    show -K_req * t ^ (q - α) / (t + 1) ^ q = -(K_req * (t ^ (q - α) / (t + 1) ^ q)) by ring,
    neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (rpow_q_sub_alpha_div_le ht hq) hK_nn

private lemma abs_delta_antitone {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |discreteCaputoDelta ω n| ≤ |discreteCaputoDelta ω k| := by
  rw [hω.abs_delta_eq_neg (hk.trans hkn), hω.abs_delta_eq_neg hk]
  have hdiff : discreteCaputoDelta ω k - discreteCaputoDelta ω n = ∑ j ∈ Finset.Ico k n, ω j := by
    simp only [discreteCaputoDelta_def]
    rw [sub_neg_eq_add, ← sub_eq_neg_add, Finset.sum_Ico_eq_sub _ hkn]
  linarith [Finset.sum_nonpos (s := Finset.Ico k n) (f := ω) fun j hj ↦
    (hω.wk_neg j (hk.trans (Finset.mem_Ico.mp hj).1)).le]

private lemma sum_Icc_backward_diff_telescope (u : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc (n + 1 - m) n, (u (n + 1 - k) - u (n - k)) = u m - u 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d generalizing n with
  | zero =>
    simp only [zero_add, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
    rw [show n + 1 - n = 1 by omega]
  | succ d ih =>
    have hsplit : Finset.Icc (n + 1 - (d + 1 + 1)) n =
        insert (n + 1 - (d + 1 + 1)) (Finset.Icc (n + 1 - (d + 1)) n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega) (by omega),
      show n + 1 - (n + 1 - (d + 1 + 1)) = d + 1 + 1 by omega,
      show n - (n + 1 - (d + 1 + 1)) = d + 1 by omega]; ring

/-- Telescoping sum identity for backward differences `w (n - k) - w (n + 1 - k)` over
`k ∈ [a, b]`. -/
lemma sum_Icc_forward_diff_telescope (w : ℕ → ℝ) {a b n : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) :
    ∑ k ∈ Finset.Icc a b, (w (n - k) - w (n + 1 - k)) = w (n - b) - w (n + 1 - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
  | succ d ih =>
    rw [← add_assoc, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ih (by omega) (by omega),
      show n - (a + d) = n + 1 - (a + d + 1) by omega]; ring

private lemma discreteCaputo_rpow_ge {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {C₃ τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q)
    (hC₃ : ∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|)
    {n : ℕ} (hn : 1 ≤ n) :
    C₃ * ((n : ℝ) * τ) ^ (q - α) ≤ discreteCaputo ω α τ (fun k ↦ ((k : ℝ) * τ) ^ q) n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htn_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) * τ) ^ q
  rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul]
  change _ ≤ τ ^ (-α) * (discreteCaputoDelta ω n * g 0 + ∑ k ∈ Finset.range n, ω k • g (n - k))
  rw [show g 0 = 0 by dsimp only [g]; rw [Nat.cast_zero, zero_mul, Real.zero_rpow hq.ne'],
    mul_zero, zero_add, Finset.sum_range_eq_add_Ico _ hn, Nat.sub_zero, smul_eq_mul]
  have hw0 : ω 0 = -discreteCaputoDelta ω n - ∑ k ∈ Finset.Ico 1 n, ω k := by
    rw [discreteCaputoDelta_def, neg_neg, Finset.sum_range_eq_add_Ico _ hn]; ring
  have hsum_sub : ∑ k ∈ Finset.Ico 1 n, (-ω k) * (g n - g (n - k)) =
      -(∑ k ∈ Finset.Ico 1 n, ω k) * g n + ∑ k ∈ Finset.Ico 1 n, ω k * g (n - k) := by
    simp_rw [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hid : ω 0 * g n + ∑ k ∈ Finset.Ico 1 n, ω k • g (n - k) =
      |discreteCaputoDelta ω n| * g n + ∑ k ∈ Finset.Ico 1 n, (-ω k) * (g n - g (n - k)) := by
    simp_rw [smul_eq_mul]; rw [hω.abs_delta_eq_neg hn, hw0, sub_mul, hsum_sub]; ring
  have htail : 0 ≤ ∑ k ∈ Finset.Ico 1 n, (-ω k) * (g n - g (n - k)) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (neg_nonneg.mpr (hω.wk_neg k
      (Finset.mem_Ico.mp hk).1).le) (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n k)) hτ.le) hq.le))
  have hmain : (C₃ / (n : ℝ) ^ α) * g n ≤ ω 0 * g n + ∑ k ∈ Finset.Ico 1 n, ω k • g (n - k) := by
    rw [hid]; linarith [mul_le_mul_of_nonneg_right (hC₃ n hn) (Real.rpow_nonneg htn_pos.le q)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hτ.le (-α)))
  dsimp only [g]; rw [sub_eq_add_neg, Real.rpow_add htn_pos, Real.rpow_neg htn_pos.le,
    Real.mul_rpow hn_pos.le hτ.le, Real.mul_rpow hn_pos.le hτ.le, Real.rpow_neg hτ.le,
    mul_inv]; field_simp

private lemma discreteCaputo_antitone_le {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {C₃ τ : ℝ} (hτ : 0 < τ)
    (hC₃ : ∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|)
    {u : ℕ → ℝ} (hu : Antitone u) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    discreteCaputo ω α τ u n ≤ -(C₃ * (u 0 - u m)) * ((n : ℝ) * τ) ^ (-α) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [discreteCaputo_eq_sum_delta, smul_eq_mul]
  have hIcc : Finset.Icc 1 n = Finset.Icc 1 (n - m) ∪ Finset.Icc (n + 1 - m) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n - m)) (Finset.Icc (n + 1 - m) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hhead : ∑ k ∈ Finset.Icc 1 (n - m),
      (-discreteCaputoDelta ω k) • (u (n + 1 - k) - u (n - k)) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ by
      rw [smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr (hω.discreteCaputoDelta_neg (Finset.mem_Icc.mp hk).1).le)
        (sub_nonpos.mpr (hu (by omega)))
  have htail : ∑ k ∈ Finset.Icc (n + 1 - m) n,
      (-discreteCaputoDelta ω k) • (u (n + 1 - k) - u (n - k)) ≤
      (-discreteCaputoDelta ω n) * (u m - u 0) := by
    calc ∑ k ∈ Finset.Icc (n + 1 - m) n, (-discreteCaputoDelta ω k) • (u (n + 1 - k) - u (n - k))
          ≤ ∑ k ∈ Finset.Icc (n + 1 - m) n,
              (-discreteCaputoDelta ω n) * (u (n + 1 - k) - u (n - k)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk; rw [smul_eq_mul]
            have hδ : -discreteCaputoDelta ω n ≤ -discreteCaputoDelta ω k := by
              rw [← hω.abs_delta_eq_neg hn, ← hω.abs_delta_eq_neg (by omega)]
              exact abs_delta_antitone hω (by omega) hk_mem.2
            exact mul_le_mul_of_nonpos_right hδ (sub_nonpos.mpr (hu (by omega)))
      _ = (-discreteCaputoDelta ω n) * (u m - u 0) := by
          rw [← Finset.mul_sum, sum_Icc_backward_diff_telescope u hm hmn]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, (-discreteCaputoDelta ω k) • (u (n + 1 - k) - u (n - k)) ≤
      -(C₃ / (n : ℝ) ^ α) * (u 0 - u m) := by
    rw [hIcc, Finset.sum_union hdisj]
    have hδn : C₃ / (n : ℝ) ^ α ≤ -discreteCaputoDelta ω n := by
      rw [← hω.abs_delta_eq_neg hn]; exact hC₃ n hn
    linarith [mul_le_mul_of_nonneg_right hδn (sub_nonneg.mpr (hu (Nat.zero_le m)))]
  calc τ ^ (-α) * ∑ k ∈ Finset.Icc 1 n, (-discreteCaputoDelta ω k) • (u (n + 1 - k) - u (n - k))
      ≤ τ ^ (-α) * (-(C₃ / (n : ℝ) ^ α) * (u 0 - u m)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hτ.le (-α))
    _ = -(C₃ * (u 0 - u m)) * ((n : ℝ) * τ) ^ (-α) := by
        rw [Real.mul_rpow hn_pos.le hτ.le, Real.rpow_neg hn_pos.le]; ring

private lemma subsolution_small_tau {ω : ℕ → ℝ} {α C₃ q γ ν y₀ K_req τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hC₃_pos : 0 < C₃)
    (hC₃ : ∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|)
    (hq : 0 < q) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀) (hK_nn : 0 ≤ K_req)
    (hK1 : K_req ≤ ν * y₀ ^ γ) (hK2 : 2 ^ (q + 2) * K_req ≤ C₃ * y₀)
    (hτ : 0 < τ) (hτ_le : τ ^ q ≤ C₃ * y₀ ^ (1 - γ) / (4 * ν)) :
    let p := q / γ; let c_sub := (1 / 2 : ℝ) * (C₃ * y₀ / (4 * ν)) ^ (1 / γ)
    let C₅ := min (y₀ / 2) (2 ^ (-p) * c_sub)
    ∃ u : ℕ → ℝ, u 0 = y₀ ∧ (∀ n : ℕ, 0 < u n) ∧
      (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ p) ≤ u n) ∧
      (∀ n : ℕ, 1 ≤ n →
        discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
          -K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q) := by
  intro p c_sub C₅; have hp : 0 < p := div_pos hq hγ
  let R_sub := C₃ * y₀ ^ (1 - γ) / (4 * ν)
  have hR_pos : 0 < R_sub := div_pos (mul_pos hC₃_pos (Real.rpow_pos_of_pos hy₀ _)) (by positivity)
  let T_sub := R_sub ^ (1 / q)
  have hT_q : T_sub ^ q = R_sub := by
    dsimp only [T_sub]; rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  let n₁ := Nat.floor (T_sub / τ)
  have hn₁_ge1 : 1 ≤ n₁ := Nat.floor_pos.mpr ((one_le_div hτ).mpr
    ((by rw [← Real.rpow_mul hτ.le, mul_one_div_cancel hq.ne', Real.rpow_one] :
      τ = (τ ^ q) ^ (1 / q)) ▸ Real.rpow_le_rpow (by positivity) hτ_le (by positivity)))
  let t₁ := (n₁ : ℝ) * τ; have ht₁_pos : 0 < t₁ := mul_pos (Nat.cast_pos.mpr hn₁_ge1) hτ
  have ht₁_q_le : t₁ ^ q ≤ R_sub := (Real.rpow_le_rpow ht₁_pos.le ((mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) hτ.le).trans_eq (div_mul_cancel₀ T_sub hτ.ne'))
    hq.le).trans_eq hT_q
  have ht₁_gt_half : T_sub / 2 < t₁ := by
    have hn1_real : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁_ge1
    calc T_sub / 2 = ((T_sub / τ) / 2) * τ := by field_simp
      _ < (n₁ : ℝ) * τ :=
        mul_lt_mul_of_pos_right (by linarith [Nat.lt_floor_add_one (T_sub / τ)]) hτ
  let μ := 2 * ν * y₀ ^ γ / C₃
  have hμ_pos : 0 < μ := div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hy₀ γ)) hC₃_pos
  let C₇ := (y₀ / 2) * t₁ ^ p; have hC₇_pos : 0 < C₇ := mul_pos (by linarith) (by positivity)
  let u : ℕ → ℝ := fun n ↦
    if n ≤ n₁ then y₀ - μ * ((n : ℝ) * τ) ^ q else C₇ * ((n : ℝ) * τ) ^ (-p)
  have hy_eq : y₀ ^ γ * y₀ ^ (1 - γ) = y₀ := by
    rw [← Real.rpow_add hy₀, add_sub_cancel, Real.rpow_one]
  have hu_small_ge : ∀ n : ℕ, n ≤ n₁ → y₀ / 2 ≤ u n := fun n hn ↦ by
    dsimp only [u]; simp only [hn, ↓reduceIte]
    have hμ_bd : μ * ((n : ℝ) * τ) ^ q ≤ y₀ / 2 := (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le)
        hq.le).trans ht₁_q_le) hμ_pos.le).trans_eq
      (by dsimp only [μ, R_sub]; field_simp; rw [mul_assoc, hy_eq]; ring)
    linarith
  have hu_anti : Antitone u := fun m n hmn ↦ by
    by_cases hm : m ≤ n₁ <;> by_cases hn : n ≤ n₁
    · dsimp only [u]; simp only [hm, hn, ↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hτ.le) hq.le) hμ_pos.le]
    · have hun : u n ≤ y₀ / 2 := by
        dsimp only [u]; simp only [hn, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht₁_pos
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ.le)
          (neg_nonpos.mpr hp.le)) hC₇_pos.le).trans_eq (by
            dsimp only [C₇]; rw [mul_assoc, ← Real.rpow_add ht₁_pos, add_neg_cancel,
              Real.rpow_zero, mul_one])
      exact hun.trans (hu_small_ge m hm)
    · omega
    · dsimp only [u]; simp only [hm, hn, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos (Nat.cast_pos.mpr
        (by omega)) hτ) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hτ.le)
        (neg_nonpos.mpr hp.le)) hC₇_pos.le
  refine ⟨u, by dsimp only [u]; simp [Real.zero_rpow hq.ne'], fun n ↦ ?_, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · by_cases hn : n ≤ n₁
    · exact lt_of_lt_of_le (by linarith) (hu_small_ge n hn)
    · dsimp only [u]; simp only [hn, ↓reduceIte]
      exact mul_pos hC₇_pos (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hτ) _)
  · by_cases hn : n ≤ n₁
    · exact (div_le_div₀ (by linarith) (min_le_left _ _) zero_lt_one (by
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) * τ) p])).trans
        (by rw [div_one]; exact hu_small_ge n hn)
    · dsimp only [u]; simp only [hn, ↓reduceIte]
      have htn_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (by omega)) hτ
      have hC₇_ge : 2 ^ (-p) * c_sub ≤ C₇ := by
        have hR_gamma : y₀ * R_sub ^ (1 / γ) = 2 * c_sub := by
          dsimp only [R_sub, c_sub]; rw [sub_threshold_gamma_eq hC₃_pos hν hy₀ hγ]; ring
        have hhalf : (T_sub / 2) ^ p = 2 ^ (-p) * R_sub ^ (1 / γ) := by
          rw [Real.div_rpow (Real.rpow_pos_of_pos hR_pos _).le two_pos.le, div_eq_mul_inv,
            Real.rpow_neg two_pos.le, mul_comm, ← Real.rpow_mul hR_pos.le,
            show (1 / q) * p = 1 / γ by dsimp only [p]; field_simp]
        exact (show 2 ^ (-p) * c_sub = (y₀ / 2) * (T_sub / 2) ^ p by
          rw [show c_sub = (y₀ / 2) * R_sub ^ (1 / γ) by linarith, hhalf]; ring).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht₁_gt_half.le hp.le)
            (by linarith))
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity :
        0 ≤ 1 + ((n : ℝ) * τ) ^ p)).trans ((div_eq_mul_one_div _ _).trans_le
        (mul_le_mul hC₇_ge (one_div_one_add_rpow_le htn_pos) (by positivity) hC₇_pos.le))
  · have htn_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hn) hτ
    by_cases hnn₁ : n ≤ n₁
    · let v : ℕ → ℝ := fun k ↦ y₀ - μ * ((k : ℝ) * τ) ^ q
      have hcap_eq : discreteCaputo ω α τ u n = discreteCaputo ω α τ v n := by
        simp only [discreteCaputo_def]; refine congrArg (τ ^ (-α) • ·)
          (Finset.sum_congr rfl fun k hk ↦ by
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            dsimp only [u, v]; simp only [show n - k ≤ n₁ by omega, Nat.zero_le n₁, ↓reduceIte])
      have hv_cap : discreteCaputo ω α τ v n ≤ -2 * ν * y₀ ^ γ * ((n : ℝ) * τ) ^ (q - α) := by
        rw [show v = (fun _ ↦ y₀) - μ • (fun k : ℕ ↦ ((k : ℝ) * τ) ^ q) from rfl,
          discreteCaputo_sub, discreteCaputo_const, zero_sub, discreteCaputo_smul, smul_eq_mul]
        exact (neg_le_neg (mul_le_mul_of_nonneg_left (discreteCaputo_rpow_ge hω hτ hq hC₃ hn)
          hμ_pos.le)).trans_eq (by dsimp only [μ]; field_simp)
      have hnonlin : ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
          ν * ((n : ℝ) * τ) ^ (q - α) * y₀ ^ γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hu_small_ge n hnn₁])
          (show u n ≤ y₀ by
            dsimp only [u]; simp only [hnn₁, ↓reduceIte]
            linarith [mul_nonneg hμ_pos.le (Real.rpow_nonneg htn_pos.le q)]) hγ.le)
          (mul_nonneg hν.le (Real.rpow_nonneg htn_pos.le _))
      have h2 : -K_req * ((n : ℝ) * τ) ^ (q - α) ≤
          -K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q := by
        rw [show -K_req * ((n : ℝ) * τ) ^ (q - α) = -(K_req * ((n : ℝ) * τ) ^ (q - α)) by ring,
          neg_div, neg_le_neg_iff]
        exact div_le_self (mul_nonneg hK_nn (Real.rpow_nonneg htn_pos.le _))
          (Real.one_le_rpow (by linarith) hq.le)
      rw [hcap_eq]; linarith [mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg htn_pos.le (q - α))]
    · have hcap_bd : discreteCaputo ω α τ u n ≤
          -2 * ν * y₀ ^ γ * t₁ ^ q * ((n : ℝ) * τ) ^ (-α) := by
        have hcap_le := discreteCaputo_antitone_le hω hτ hC₃ hu_anti (m := n₁) (n := n)
          hn₁_ge1 (Nat.le_of_not_le hnn₁)
        rw [show u 0 - u n₁ = μ * t₁ ^ q by dsimp only [u]; simp only [Nat.zero_le n₁, le_rfl,
          ↓reduceIte, Nat.cast_zero, zero_mul, Real.zero_rpow hq.ne']; ring] at hcap_le
        exact hcap_le.trans_eq (by
          rw [show C₃ * (μ * t₁ ^ q) = 2 * ν * y₀ ^ γ * t₁ ^ q by dsimp only [μ]; field_simp]; ring)
      have hnonlin_eq : ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ =
          ν * (y₀ / 2) ^ γ * t₁ ^ q * ((n : ℝ) * τ) ^ (-α) := by
        rw [show u n = C₇ * ((n : ℝ) * τ) ^ (-p) by dsimp only [u]; simp [hnn₁],
          neg_rpow_cancel_eq htn_pos hC₇_pos.le hγ.ne', show C₇ ^ γ = (y₀ / 2) ^ γ * t₁ ^ q by
            dsimp only [C₇, p]; rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg ht₁_pos.le _),
              ← Real.rpow_mul ht₁_pos.le, div_mul_cancel₀ _ hγ.ne']]; ring
      have hsum_bd : discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
          -(ν * y₀ ^ γ * t₁ ^ q) * ((n : ℝ) * τ) ^ (-α) := by
        rw [hnonlin_eq]
        have hy_half : (y₀ / 2) ^ γ ≤ y₀ ^ γ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
        linarith [show ν * (y₀ / 2) ^ γ * t₁ ^ q * ((n : ℝ) * τ) ^ (-α) ≤
          ν * y₀ ^ γ * t₁ ^ q * ((n : ℝ) * τ) ^ (-α) by gcongr]
      have ht₁_q_ge : R_sub / 2 ^ q ≤ t₁ ^ q := by
        have hpow := Real.rpow_le_rpow (by positivity) ht₁_gt_half.le hq.le
        rwa [Real.div_rpow (Real.rpow_pos_of_pos hR_pos _).le two_pos.le, hT_q] at hpow
      have h1 : C₃ * y₀ / 2 ^ (q + 2) = ν * y₀ ^ γ * (R_sub / 2 ^ q) := by
        dsimp only [R_sub]; rw [Real.rpow_add two_pos, Real.rpow_two]; field_simp
        rw [mul_assoc, hy_eq]; ring
      have hK_coef : K_req ≤ ν * y₀ ^ γ * t₁ ^ q := ((le_div_iff₀
        (Real.rpow_pos_of_pos two_pos _)).mpr (by linarith)).trans
        (h1.trans_le (mul_le_mul_of_nonneg_left ht₁_q_ge (by positivity)))
      have h2 : -(ν * y₀ ^ γ * t₁ ^ q) * ((n : ℝ) * τ) ^ (-α) ≤ -K_req * ((n : ℝ) * τ) ^ (-α) :=
        by nlinarith [mul_le_mul_of_nonneg_right hK_coef (Real.rpow_nonneg htn_pos.le (-α))]
      exact hsum_bd.trans (h2.trans (neg_K_div_le htn_pos hq hK_nn))

private lemma subsolution_large_tau {ω : ℕ → ℝ} {α C₃ q γ ν y₀ K_req τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hC₃_pos : 0 < C₃)
    (hC₃ : ∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|)
    (hq : 0 < q) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀) (hK_nn : 0 ≤ K_req)
    (hK2 : 2 ^ (q + 2) * K_req ≤ C₃ * y₀)
    (hτ : 0 < τ) (hR_lt : C₃ * y₀ ^ (1 - γ) / (4 * ν) < τ ^ q) :
    let p := q / γ; let c_sub := (1 / 2 : ℝ) * (C₃ * y₀ / (4 * ν)) ^ (1 / γ)
    let C₅ := min (y₀ / 2) (2 ^ (-p) * c_sub)
    ∃ u : ℕ → ℝ, u 0 = y₀ ∧ (∀ n : ℕ, 0 < u n) ∧
      (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ p) ≤ u n) ∧
      (∀ n : ℕ, 1 ≤ n →
        discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
          -K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q) := by
  intro p c_sub C₅; have hp : 0 < p := div_pos hq hγ
  let R_sub := C₃ * y₀ ^ (1 - γ) / (4 * ν)
  have hR_pos : 0 < R_sub := div_pos (mul_pos hC₃_pos (Real.rpow_pos_of_pos hy₀ _)) (by positivity)
  have hc_pos : 0 < c_sub := mul_pos (by norm_num) (by positivity)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then y₀ else c_sub * ((n : ℝ) * τ) ^ (-p)
  have hu1_le : u 1 ≤ y₀ / 2 := by
    have hR_gamma : y₀ * R_sub ^ (1 / γ) = 2 * c_sub := by
      dsimp only [R_sub, c_sub]; rw [sub_threshold_gamma_eq hC₃_pos hν hy₀ hγ]; ring
    have hτ_p : τ ^ (-p) ≤ R_sub ^ (-(1 / γ)) := by
      rw [show τ ^ (-p) = (τ ^ q) ^ (-(1 / γ)) by
        dsimp only [p]; rw [← Real.rpow_mul hτ.le]; congr 1; field_simp]
      exact Real.rpow_le_rpow_of_nonpos hR_pos hR_lt.le (neg_nonpos.mpr (by positivity))
    dsimp only [u]; simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
    exact (mul_le_mul_of_nonneg_left hτ_p hc_pos.le).trans_eq (by
      rw [show c_sub = (y₀ / 2) * R_sub ^ (1 / γ) by linarith, Real.rpow_neg hR_pos.le,
        mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne', mul_one])
  have hu_anti : Antitone u := fun m n hmn ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact le_rfl
      · have hun : u n ≤ u 1 := by
          dsimp only [u]; simp only [hn0, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hτ
            (le_mul_of_one_le_left hτ.le (by exact_mod_cast Nat.pos_of_ne_zero hn0))
            (neg_nonpos.mpr hp.le)) hc_pos.le
        exact hun.trans (hu1_le.trans (by dsimp only [u]; simp only [↓reduceIte]; linarith))
    · have hn0 : n ≠ 0 := by omega
      dsimp only [u]; simp only [hm0, hn0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero hm0)) hτ) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hτ.le)
        (neg_nonpos.mpr hp.le)) hc_pos.le
  refine ⟨u, by dsimp only [u]; simp, fun n ↦ ?_, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · dsimp only [u]; simp [hy₀]
    · dsimp only [u]; simp only [hn0, ↓reduceIte]; exact mul_pos hc_pos
        (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hτ) _)
  · rcases eq_or_ne n 0 with rfl | hn0
    · dsimp only [u]; simp only [Nat.cast_zero, zero_mul, Real.zero_rpow hp.ne', add_zero,
        div_one, ↓reduceIte]; exact (min_le_left _ _).trans (by linarith)
    · dsimp only [u]; simp only [hn0, ↓reduceIte]
      have htn_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hτ
      have hC₅_le : C₅ ≤ c_sub := (min_le_right _ _).trans (mul_le_of_le_one_left hc_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
      exact (div_eq_mul_one_div C₅ _).trans_le (mul_le_mul hC₅_le
        (one_div_one_add_rpow_le htn_pos) (by positivity) hc_pos.le)
  · have htn_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hn) hτ
    have hcap_le := discreteCaputo_antitone_le hω hτ hC₃ hu_anti (m := 1) (n := n) le_rfl hn
    have hc_pow : c_sub ^ γ ≤ C₃ * y₀ / (4 * ν) := by
      dsimp only [c_sub]; rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by norm_num) (by norm_num) hγ.le)
    have hnonlin : ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
        (C₃ * y₀ / 4) * ((n : ℝ) * τ) ^ (-α) := by
      rw [show u n = c_sub * ((n : ℝ) * τ) ^ (-p) by
          dsimp only [u]; simp [Nat.pos_iff_ne_zero.mp hn],
        neg_rpow_cancel_eq htn_pos hc_pos.le hγ.ne']
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htn_pos.le (-α))
      linarith [mul_le_mul_of_nonneg_left hc_pow hν.le,
        show ν * (C₃ * y₀ / (4 * ν)) = C₃ * y₀ / 4 by field_simp]
    have h4_le : (4 : ℝ) ≤ 2 ^ (q + 2) := (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hK_bd : K_req ≤ C₃ * y₀ / 4 := by linarith [mul_le_mul_of_nonneg_right h4_le hK_nn]
    have hu0_eq : u 0 = y₀ := by dsimp only [u]; simp
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : C₃ * y₀ / 2 ≤ C₃ * (u 0 - u 1))
        (Real.rpow_nonneg htn_pos.le (-α)),
      mul_le_mul_of_nonneg_right hK_bd (Real.rpow_nonneg htn_pos.le (-α)),
      neg_K_div_le (α := α) htn_pos hq hK_nn]

/-- Uniform-in-`τ` discrete subsolution barrier for `D_τ^α u_n + ν t_n^{q - α} u_n^γ ≤
-K_req t_n^{q - α} / (t_n + 1)^q`. -/
lemma exists_subsolution_barrier {ω : ℕ → ℝ} {α C₃ q γ ν y₀ K_req : ℝ}
    (hω : IsCMPreservingWeights ω α) (hC₃_pos : 0 < C₃)
    (hC₃ : ∀ n : ℕ, 1 ≤ n → C₃ / (n : ℝ) ^ α ≤ |discreteCaputoDelta ω n|)
    (hq : 0 < q) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀) (hK_nn : 0 ≤ K_req)
    (hK1 : K_req ≤ ν * y₀ ^ γ) (hK2 : 2 ^ (q + 2) * K_req ≤ C₃ * y₀) :
    ∃ C₅ > 0, ∀ τ > 0, ∃ u : ℕ → ℝ, u 0 = y₀ ∧ (∀ n : ℕ, 0 < u n) ∧
        (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ (q / γ)) ≤ u n) ∧
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo ω α τ u n + ν * ((n : ℝ) * τ) ^ (q - α) * (u n) ^ γ ≤
            -K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q) := by
  let p := q / γ; let c_sub := (1 / 2 : ℝ) * (C₃ * y₀ / (4 * ν)) ^ (1 / γ)
  let C₅ := min (y₀ / 2) (2 ^ (-p) * c_sub)
  have hc_pos : 0 < c_sub := mul_pos (by norm_num) (by positivity)
  refine ⟨C₅, lt_min (by linarith) (mul_pos (Real.rpow_pos_of_pos two_pos _) hc_pos), fun τ hτ ↦ ?_⟩
  by_cases hτ_case : τ ^ q ≤ C₃ * y₀ ^ (1 - γ) / (4 * ν)
  · exact subsolution_small_tau hω hC₃_pos hC₃ hq hγ hν hy₀ hK_nn hK1 hK2 hτ hτ_case
  · exact subsolution_large_tau hω hC₃_pos hC₃ hq hγ hν hy₀ hK_nn hK2 hτ (lt_of_not_ge hτ_case)

private lemma discreteCaputo_tail_power_lower {ω : ℕ → ℝ} {α C₄ τ p M C_w : ℝ}
    (hω : IsCMPreservingWeights ω α) (hC₄_pos : 0 < C₄)
    (hC₄ : ∀ n : ℕ, 1 ≤ n → |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α)
    (hτ : 0 < τ) (hp : 0 < p) (hM : 0 < M) (hCw : 0 < C_w) (n₂ : ℕ) (w : ℕ → ℝ)
    (hw_plat : ∀ k : ℕ, k ≤ n₂ → w k = M)
    (hw_tail : ∀ k : ℕ, n₂ + 1 ≤ k → w k = C_w * ((k : ℝ) * τ) ^ (-p))
    (hw_match : 1 ≤ n₂ → C_w * ((n₂ : ℝ) * τ) ^ (-p) = M)
    (hw_step : ∀ m : ℕ, n₂ + 1 ≤ m → C_w * ((m : ℝ) * τ) ^ (-p) ≤ M) {n : ℕ} (hn : n₂ + 1 ≤ n) :
    -(C₄ * 2 ^ α * (p / (1 - α) + 1) * M) * ((n : ℝ) * τ) ^ (-α) ≤
      discreteCaputo ω α τ w n := by
  have hα0 : 0 < α := hω.alpha_pos; have h1α : 0 < 1 - α := sub_pos.mpr hω.alpha_lt_one
  let K_sup := C₄ * 2 ^ α * (p / (1 - α) + 1) * M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_step_from : ∀ m : ℕ, max 1 n₂ ≤ m → m ≤ n → ∀ k ∈ Finset.Icc 1 (n - m),
      w (n - k) - w (n + 1 - k) ≤ M * p / (m : ℝ) := fun m hm _ k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk; let j := n - k
    have htj_pos : 0 < (j : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (by omega)) hτ
    have htm_pos : 0 < (m : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (by omega)) hτ
    have hwj : w j = C_w * ((j : ℝ) * τ) ^ (-p) := by
      rcases eq_or_lt_of_le (show n₂ ≤ j by omega) with heq | hlt
      · rw [← heq, hw_plat n₂ le_rfl, hw_match (by omega)]
      · exact hw_tail j hlt
    have h1 : w j - w (n + 1 - k) ≤ C_w * p * ((j : ℝ) * τ) ^ (-p - 1) * τ := by
      rw [show n + 1 - k = j + 1 by omega, hwj, hw_tail (j + 1) (by omega), ← mul_sub]
      have hdiff := rpow_neg_diff_le hp htj_pos
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hτ.le)
      rw [show ((j + 1 : ℕ) : ℝ) * τ - (j : ℝ) * τ = τ by push_cast; ring] at hdiff
      exact (mul_le_mul_of_nonneg_left hdiff hCw.le).trans_eq (by ring)
    have hpow := Real.rpow_le_rpow_of_nonpos htm_pos (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega : m ≤ j)) hτ.le) (by linarith : -p - 1 ≤ 0)
    have hwm_le : C_w * ((m : ℝ) * τ) ^ (-p) ≤ M := by
      rcases eq_or_lt_of_le (show n₂ ≤ m by omega) with heq | hlt
      · rw [← heq, hw_match (by omega)]
      · exact hw_step m hlt
    have h2 : C_w * p * ((m : ℝ) * τ) ^ (-p - 1) * τ ≤ M * p / (m : ℝ) := by
      rw [show (-p - 1 : ℝ) = -p + -1 by ring, Real.rpow_add htm_pos, Real.rpow_neg_one]
      have hτ_ne : τ ≠ 0 := hτ.ne'
      have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 1 ≤ m)).ne'
      exact (by field_simp : C_w * p * (((m : ℝ) * τ) ^ (-p) * ((m : ℝ) * τ)⁻¹) * τ =
        (C_w * ((m : ℝ) * τ) ^ (-p)) * (p / (m : ℝ))).trans_le
        ((mul_le_mul_of_nonneg_right hwm_le (by positivity)).trans_eq (by ring))
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCw.le hp.le)) hτ.le).trans h2)
  rw [discreteCaputo_eq_sum_delta, smul_eq_mul]
  have hsum_neg : ∑ k ∈ Finset.Icc 1 n, (-discreteCaputoDelta ω k) • (w (n + 1 - k) - w (n - k)) =
      -(∑ k ∈ Finset.Icc 1 (n - n₂), |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k))) := by
    have hIcc : Finset.Icc 1 n = Finset.Icc 1 (n - n₂) ∪ Finset.Icc (n - n₂ + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n - n₂)) (Finset.Icc (n - n₂ + 1) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hzero : ∑ k ∈ Finset.Icc (n - n₂ + 1) n,
        (-discreteCaputoDelta ω k) • (w (n + 1 - k) - w (n - k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_mem := Finset.mem_Icc.mp hk
        rw [hw_plat (n + 1 - k) (by omega), hw_plat (n - k) (by omega), sub_self, smul_zero]
    rw [hIcc, Finset.sum_union hdisj, hzero, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [smul_eq_mul, ← hω.abs_delta_eq_neg (Finset.mem_Icc.mp hk).1]; ring
  rw [hsum_neg, mul_neg]
  have hgoal_sum : ∑ k ∈ Finset.Icc 1 (n - n₂),
      |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k)) ≤ K_sup * (n : ℝ) ^ (-α) := by
    by_cases hmid : 1 ≤ n₂ ∧ n ≤ 2 * n₂
    · have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hmid.1
      have hsum_δ : ∑ k ∈ Finset.Icc 1 (n - n₂), |discreteCaputoDelta ω k| ≤
          C₄ * (n₂ : ℝ) ^ (1 - α) / (1 - α) := (hω.sum_abs_delta_le hC₄ (N := n - n₂)
        (by omega)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n - n₂ ≤ n₂))
            h1α.le) hC₄_pos.le) h1α.le)
      have hsum_step : ∑ k ∈ Finset.Icc 1 (n - n₂),
          |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k)) ≤
          (C₄ * (n₂ : ℝ) ^ (1 - α) / (1 - α)) * (M * p / (n₂ : ℝ)) :=
        (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (hw_step_from n₂ (by omega) (by omega) k hk) (abs_nonneg _)).trans
          (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_δ (by positivity))
      have hpow_merge : (n₂ : ℝ) ^ (1 - α) / (n₂ : ℝ) = (n₂ : ℝ) ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hn₂_pos, Real.rpow_one]; field_simp
      have hn₂_le : (n₂ : ℝ) ^ (-α) ≤ 2 ^ α * (n : ℝ) ^ (-α) := rpow_half_neg_le hα0.le hn_pos (by
        have : (n : ℝ) ≤ 2 * (n₂ : ℝ) := by exact_mod_cast hmid.2
        linarith)
      calc ∑ k ∈ Finset.Icc 1 (n - n₂), |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k))
            ≤ (C₄ * (p / (1 - α)) * M) * (n₂ : ℝ) ^ (-α) :=
              hsum_step.trans_eq (by rw [← hpow_merge]; ring)
        _ ≤ (C₄ * (p / (1 - α)) * M * 2 ^ α) * (n : ℝ) ^ (-α) :=
              (mul_le_mul_of_nonneg_left hn₂_le (by positivity)).trans_eq (by ring)
        _ ≤ K_sup * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_right (by
              dsimp only [K_sup]; nlinarith [mul_pos hC₄_pos hM, Real.rpow_pos_of_pos two_pos α])
              (Real.rpow_nonneg hn_pos.le (-α))
    · let n' := (n + 1) / 2
      have hn'_ge : n₂ + 1 ≤ n' := by omega
      have hIcc_split : Finset.Icc 1 (n - n₂) =
          Finset.Icc 1 (n - n') ∪ Finset.Icc (n - n' + 1) (n - n₂) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (n - n')) (Finset.Icc (n - n' + 1) (n - n₂)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hI3_sum : ∑ k ∈ Finset.Icc 1 (n - n'), |discreteCaputoDelta ω k| ≤
          C₄ * 2 ^ (α - 1) * (n : ℝ) ^ (1 - α) / (1 - α) := by
        by_cases hn_n' : n - n' = 0
        · rw [hn_n', Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
        · have hle_half : ((n - n' : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            have : (2 : ℝ) * ((n - n' : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by omega : 2 * (n - n') ≤ n)
            linarith
          have h2 : ((n - n' : ℕ) : ℝ) ^ (1 - α) ≤ 2 ^ (α - 1) * (n : ℝ) ^ (1 - α) :=
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hle_half h1α.le).trans_eq (by
              rw [Real.div_rpow hn_pos.le two_pos.le, div_eq_mul_inv, mul_comm,
                ← Real.rpow_neg two_pos.le, show -(1 - α) = α - 1 by ring])
          exact (hω.sum_abs_delta_le hC₄ (N := n - n') (Nat.pos_of_ne_zero hn_n')).trans
            ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₄_pos.le) h1α.le).trans_eq
              (by ring))
      have hI3 : ∑ k ∈ Finset.Icc 1 (n - n'),
          |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k)) ≤
          (C₄ * 2 ^ α * (p / (1 - α)) * M) * (n : ℝ) ^ (-α) := by
        have hI3_step : ∀ k ∈ Finset.Icc 1 (n - n'),
            w (n - k) - w (n + 1 - k) ≤ M * (2 * p / (n : ℝ)) := fun k hk ↦ by
          have hn_le_2n' : (n : ℝ) ≤ 2 * (n' : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n')
          refine (hw_step_from n' (by omega) (by omega) k hk).trans ?_
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀
            (Nat.cast_pos.mpr (by omega : 1 ≤ n')) hn_pos).mpr (by nlinarith [hp])) hM.le
        have h1 : ∑ k ∈ Finset.Icc 1 (n - n'),
            |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k)) ≤
            (∑ k ∈ Finset.Icc 1 (n - n'), |discreteCaputoDelta ω k|) * (M * (2 * p / (n : ℝ))) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hI3_step k hk) (abs_nonneg _)
        have h2pow : (2 : ℝ) ^ (α - 1) * 2 = 2 ^ α := by
          nth_rw 2 [← Real.rpow_one 2]; rw [← Real.rpow_add two_pos]; congr 1; ring
        have hnpow : (n : ℝ) ^ (1 - α) / (n : ℝ) = (n : ℝ) ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]; field_simp
        exact h1.trans ((mul_le_mul_of_nonneg_right hI3_sum (by positivity)).trans_eq (by
          calc (C₄ * 2 ^ (α - 1) * (n : ℝ) ^ (1 - α) / (1 - α)) * (M * (2 * p / (n : ℝ)))
                = C₄ * ((2 : ℝ) ^ (α - 1) * 2) * (p / (1 - α)) * M *
                    ((n : ℝ) ^ (1 - α) / (n : ℝ)) := by ring
            _ = (C₄ * 2 ^ α * (p / (1 - α)) * M) * (n : ℝ) ^ (-α) := by rw [h2pow, hnpow]))
      have hI4 : ∑ k ∈ Finset.Icc (n - n' + 1) (n - n₂),
          |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k)) ≤
          (C₄ * 2 ^ α * M) * (n : ℝ) ^ (-α) := by
        have hI4_δ : ∀ k ∈ Finset.Icc (n - n' + 1) (n - n₂),
            |discreteCaputoDelta ω k| ≤ C₄ * 2 ^ α * (n : ℝ) ^ (-α) := fun k hk ↦ by
          have hk_mem := Finset.mem_Icc.mp hk; have hbd := hC₄ k (by omega)
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg k)] at hbd
          have hpow := rpow_half_neg_le hα0.le hn_pos (k := (k : ℝ)) (by
            have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
            linarith)
          exact hbd.trans ((mul_le_mul_of_nonneg_left hpow hC₄_pos.le).trans_eq (by ring))
        have hI4_sum_diff : ∑ k ∈ Finset.Icc (n - n' + 1) (n - n₂),
            (w (n - k) - w (n + 1 - k)) ≤ M := by
          rw [sum_Icc_forward_diff_telescope w (by omega) (by omega), show n - (n - n₂) = n₂ by
            omega, show n + 1 - (n - n' + 1) = n' by omega, hw_plat n₂ le_rfl]
          linarith [(by rw [hw_tail n' hn'_ge]; positivity : 0 ≤ w n')]
        have hstep_nn : ∀ k ∈ Finset.Icc (n - n' + 1) (n - n₂),
            0 ≤ w (n - k) - w (n + 1 - k) := fun k hk ↦ by
          have hk_mem := Finset.mem_Icc.mp hk
          rcases eq_or_lt_of_le (show n₂ ≤ n - k by omega) with heq | hlt
          · rw [show n + 1 - k = n₂ + 1 by omega, ← heq, hw_plat n₂ le_rfl, hw_tail (n₂ + 1) le_rfl]
            linarith [hw_step (n₂ + 1) le_rfl]
          · rw [hw_tail (n - k) hlt, hw_tail (n + 1 - k) (by omega), sub_nonneg]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos (Nat.cast_pos.mpr
              (by omega)) hτ) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ.le)
              (neg_nonpos.mpr hp.le)) hCw.le
        calc ∑ k ∈ Finset.Icc (n - n' + 1) (n - n₂),
              |discreteCaputoDelta ω k| * (w (n - k) - w (n + 1 - k))
              ≤ (C₄ * 2 ^ α * (n : ℝ) ^ (-α)) *
                  ∑ k ∈ Finset.Icc (n - n' + 1) (n - n₂), (w (n - k) - w (n + 1 - k)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_right (hI4_δ k hk) (hstep_nn k hk)
          _ ≤ (C₄ * 2 ^ α * M) * (n : ℝ) ^ (-α) :=
              (mul_le_mul_of_nonneg_left hI4_sum_diff (by positivity)).trans_eq (by ring)
      rw [hIcc_split, Finset.sum_union hdisj]
      linarith [show C₄ * 2 ^ α * (p / (1 - α)) * M * (n : ℝ) ^ (-α) +
        C₄ * 2 ^ α * M * (n : ℝ) ^ (-α) = K_sup * (n : ℝ) ^ (-α) by dsimp only [K_sup]; ring]
  have hmul := mul_le_mul_of_nonneg_left hgoal_sum (Real.rpow_nonneg hτ.le (-α))
  rw [show -(C₄ * 2 ^ α * (p / (1 - α) + 1) * M) * ((n : ℝ) * τ) ^ (-α) =
    -(K_sup * ((n : ℝ) * τ) ^ (-α)) by dsimp only [K_sup]; ring, neg_le_neg_iff]
  exact hmul.trans_eq (by rw [Real.mul_rpow hn_pos.le hτ.le]; ring)

private lemma supersolution_tail_le {R_sup γ p C_w M C₆ t : ℝ}
    (hR_pos : 0 < R_sup) (hM : 0 < M) (ht : 0 < t)
    (hMR : M * R_sup ^ (1 / γ) = C₆ / 2 ^ p - M)
    (hCw_bd : C_w ≤ 2 ^ p * (M * R_sup ^ (1 / γ)))
    (ht_inv : t ^ (-p) ≤ R_sup ^ (-(1 / γ))) : C_w * t ^ (-p) ≤ C₆ / (1 + t ^ p) := by
  refine (le_div_iff₀ (by positivity : 0 < 1 + t ^ p)).mpr ?_
  have hmul_eq : C_w * t ^ (-p) * (1 + t ^ p) = C_w * (t ^ (-p) + 1) := by
    linear_combination C_w * (by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero] : t ^ (-p) * t ^ p = 1)
  rw [hmul_eq]
  calc C_w * (t ^ (-p) + 1) ≤ (2 ^ p * (M * R_sup ^ (1 / γ))) * (R_sup ^ (-(1 / γ)) + 1) :=
          mul_le_mul hCw_bd (by gcongr) (by positivity) (by positivity)
    _ = 2 ^ p * (M + M * R_sup ^ (1 / γ)) := by
        rw [Real.rpow_neg hR_pos.le, mul_assoc (2 ^ p), mul_add, mul_one, mul_assoc M,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hR_pos _).ne', mul_one, add_comm M]
    _ = C₆ := by rw [hMR]; ring_nf; field_simp

/-- Uniform-in-`τ` discrete supersolution barrier for `K_req t_n^{q - α} / (t_n + 1)^q ≤
D_τ^α w_n + ν t_n^{q - α} w_n^γ`. -/
lemma exists_supersolution_barrier {ω : ℕ → ℝ} {α C₄ q γ ν M K_req : ℝ}
    (hω : IsCMPreservingWeights ω α) (hC₄_pos : 0 < C₄)
    (hC₄ : ∀ n : ℕ, 1 ≤ n → |discreteCaputoDelta ω n| ≤ C₄ / (n : ℝ) ^ α)
    (hq : 0 < q) (hγ : 0 < γ) (hν : 0 < ν) (hM : 0 < M) (hK_nn : 0 ≤ K_req)
    (hK_le : K_req ≤ ν * M ^ γ) :
    ∃ C₆ > 0, ∀ τ > 0, ∃ w : ℕ → ℝ, M ≤ w 0 ∧ (∀ n : ℕ, 0 < w n) ∧
        (∀ n : ℕ, w n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ (q / γ))) ∧
        (∀ n : ℕ, 1 ≤ n →
          K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q ≤
            discreteCaputo ω α τ w n + ν * ((n : ℝ) * τ) ^ (q - α) * (w n) ^ γ) := by
  let p := q / γ; have hp : 0 < p := div_pos hq hγ
  have h1α : 0 < 1 - α := sub_pos.mpr hω.alpha_lt_one
  let K_sup := C₄ * 2 ^ α * (p / (1 - α) + 1) * M
  let R_sup := (K_sup + K_req) / (ν * M ^ γ)
  have hR_pos : 0 < R_sup := div_pos (add_pos_of_pos_of_nonneg (mul_pos (mul_pos
    (mul_pos hC₄_pos (by positivity)) (by linarith [div_pos hp h1α])) hM) hK_nn)
    (mul_pos hν (Real.rpow_pos_of_pos hM γ))
  let C₆ := 2 ^ p * (((K_sup + K_req) / ν) ^ (1 / γ) + M)
  have hMR_eq : M * R_sup ^ (1 / γ) = ((K_sup + K_req) / ν) ^ (1 / γ) := by
    dsimp only [R_sup]; have hMγ : 0 < M ^ γ := Real.rpow_pos_of_pos hM γ
    rw [show (K_sup + K_req) / (ν * M ^ γ) = (K_sup + K_req) / ν / M ^ γ by ring,
      Real.div_rpow (by positivity) hMγ.le, ← Real.rpow_mul hM.le, mul_one_div_cancel hγ.ne',
      Real.rpow_one, mul_div_cancel₀ _ hM.ne']
  have hR_gamma : (R_sup ^ (1 / q)) ^ p = R_sup ^ (1 / γ) := by
    rw [← Real.rpow_mul hR_pos.le]; congr 1; dsimp only [p]; field_simp
  refine ⟨C₆, mul_pos (by positivity) (add_pos (by positivity) hM), fun τ hτ ↦ ?_⟩
  let n₂ := if τ ^ q ≤ R_sup then Nat.ceil (R_sup ^ (1 / q) / τ) else 0
  let C_w := if τ ^ q ≤ R_sup then M * ((n₂ : ℝ) * τ) ^ p else M * R_sup ^ (1 / γ)
  let w : ℕ → ℝ := fun n ↦ if n ≤ n₂ then M else C_w * ((n : ℝ) * τ) ^ (-p)
  have hw_plat : ∀ k : ℕ, k ≤ n₂ → w k = M := fun k hk ↦ by dsimp only [w]; simp [hk]
  have hw_tail : ∀ k : ℕ, n₂ + 1 ≤ k → w k = C_w * ((k : ℝ) * τ) ^ (-p) := fun k hk ↦ by
    dsimp only [w]; simp [show ¬k ≤ n₂ by omega]
  have hC_props : 0 < C_w ∧ (1 ≤ n₂ → C_w * ((n₂ : ℝ) * τ) ^ (-p) = M) ∧
      (∀ m : ℕ, n₂ + 1 ≤ m → C_w * ((m : ℝ) * τ) ^ (-p) ≤ M) ∧ K_sup + K_req ≤ ν * C_w ^ γ ∧
      (n₂ : ℝ) * τ ≤ 2 * R_sup ^ (1 / q) ∧ C_w ≤ 2 ^ p * (M * R_sup ^ (1 / γ)) ∧
      (∀ k : ℕ, n₂ + 1 ≤ k → R_sup ^ (1 / q) ≤ (k : ℝ) * τ) := by
    by_cases hτc : τ ^ q ≤ R_sup
    · have hn₂ : 1 ≤ n₂ := by
        dsimp only [n₂]; simp only [hτc, ↓reduceIte, Nat.one_le_ceil_iff]; positivity
      have hn₂_ge : R_sup ^ (1 / q) ≤ (n₂ : ℝ) * τ := by
        dsimp only [n₂]; simp only [hτc, ↓reduceIte]
        exact (show R_sup ^ (1 / q) = (R_sup ^ (1 / q) / τ) * τ by field_simp).trans_le
          (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hτ.le)
      have htn₂_le : (n₂ : ℝ) * τ ≤ 2 * R_sup ^ (1 / q) := by
        have hτ_le_R : τ ≤ R_sup ^ (1 / q) := (by rw [← Real.rpow_mul hτ.le, mul_one_div_cancel
          hq.ne', Real.rpow_one] : τ = (τ ^ q) ^ (1 / q)) ▸
            Real.rpow_le_rpow (by positivity) hτc (by positivity)
        have hn₂_lt : (n₂ : ℝ) < R_sup ^ (1 / q) / τ + 1 := by
          dsimp only [n₂]; simp only [hτc, ↓reduceIte]; exact Nat.ceil_lt_add_one (by positivity)
        calc (n₂ : ℝ) * τ ≤ (R_sup ^ (1 / q) / τ + 1) * τ :=
              mul_le_mul_of_nonneg_right hn₂_lt.le hτ.le
          _ = R_sup ^ (1 / q) + τ := by field_simp
          _ ≤ 2 * R_sup ^ (1 / q) := by linarith
      have hmatch : C_w * ((n₂ : ℝ) * τ) ^ (-p) = M := by
        dsimp only [C_w]; simp only [hτc, ↓reduceIte]
        rw [mul_assoc, ← Real.rpow_add (mul_pos (Nat.cast_pos.mpr hn₂) hτ), add_neg_cancel,
          Real.rpow_zero, mul_one]
      have hCw_pos : 0 < C_w := by dsimp only [C_w]; simp only [hτc, ↓reduceIte]; positivity
      refine ⟨hCw_pos, fun _ ↦ hmatch, fun m hm ↦ ?_, ?_, htn₂_le, ?_, fun k hk ↦ ?_⟩
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (mul_pos (Nat.cast_pos.mpr hn₂) hτ) (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.le_of_succ_le hm)) hτ.le) (neg_nonpos.mpr hp.le))
          hCw_pos.le).trans_eq hmatch
      · dsimp only [C_w]; simp only [hτc, ↓reduceIte]
        rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul (by positivity),
          show p * γ = q by dsimp only [p]; field_simp]
        have hT_q : (R_sup ^ (1 / q)) ^ q = R_sup := by
          rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hq.ne', Real.rpow_one]
        exact (show K_sup + K_req = ν * M ^ γ * R_sup by dsimp only [R_sup]; field_simp).trans_le
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hT_q ▸ Real.rpow_le_rpow (by positivity) hn₂_ge hq.le) (by positivity)) hν.le)
      · dsimp only [C_w]; simp only [hτc, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) htn₂_le hp.le)
          hM.le).trans_eq (by rw [Real.mul_rpow two_pos.le (by positivity), hR_gamma]; ring)
      · exact hn₂_ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ.le)
    · have hCw_eq : C_w = M * R_sup ^ (1 / γ) := by dsimp only [C_w]; simp only [hτc, ↓reduceIte]
      have hτ_le : τ ^ (-p) ≤ R_sup ^ (-(1 / γ)) := by
        rw [show τ ^ (-p) = (τ ^ q) ^ (-(1 / γ)) by
          dsimp only [p]; rw [← Real.rpow_mul hτ.le]; congr 1; field_simp]
        exact Real.rpow_le_rpow_of_nonpos hR_pos (lt_of_not_ge hτc).le
          (neg_nonpos.mpr (by positivity))
      refine ⟨by rw [hCw_eq]; positivity, fun h ↦ by dsimp only [n₂] at h; simp [hτc] at h,
        fun m hm ↦ ?_, ?_, ?_, ?_, ?_⟩
      · have hm_le : ((m : ℝ) * τ) ^ (-p) ≤ τ ^ (-p) := Real.rpow_le_rpow_of_nonpos hτ
          (le_mul_of_one_le_left hτ.le (by exact_mod_cast (by omega : 1 ≤ m)))
          (neg_nonpos.mpr hp.le)
        rw [hCw_eq]; exact (mul_le_mul_of_nonneg_left (hm_le.trans hτ_le) (by positivity)).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero, mul_one])
      · rw [hCw_eq, Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul hR_pos.le,
          one_div_mul_cancel hγ.ne', Real.rpow_one]
        exact (show ν * (M ^ γ * R_sup) = K_sup + K_req by dsimp only [R_sup]; field_simp).ge
      · dsimp only [n₂]; simp only [hτc, ↓reduceIte, Nat.cast_zero, zero_mul]; positivity
      · rw [hCw_eq]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two hp.le)
      · exact fun k hk ↦ ((Real.rpow_le_rpow hR_pos.le (lt_of_not_ge hτc).le
          (by positivity)).trans_eq (by rw [← Real.rpow_mul hτ.le, mul_one_div_cancel hq.ne',
            Real.rpow_one])).trans (le_mul_of_one_le_left hτ.le
              (by exact_mod_cast (by omega : 1 ≤ k)))
  rcases hC_props with ⟨hCw_pos, hw_match, hw_step, hCw_gamma, htn₂_le_gen, hCw_bd_gen, htn_ge_fn⟩
  refine ⟨w, (hw_plat 0 (Nat.zero_le n₂)).ge, fun n ↦ ?_, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · by_cases hn : n ≤ n₂
    · rw [hw_plat n hn]; exact hM
    · rw [hw_tail n (Nat.lt_of_not_le hn)]
      exact mul_pos hCw_pos (Real.rpow_pos_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hτ) _)
  · by_cases hn : n ≤ n₂
    · rw [hw_plat n hn]; have h2p : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow one_le_two hp.le
      rcases eq_or_ne n 0 with rfl | _
      · simp only [Nat.cast_zero, zero_mul, Real.zero_rpow (div_pos hq hγ).ne', add_zero, div_one]
        dsimp only [C₆]; nlinarith [show 0 ≤ ((K_sup + K_req) / ν) ^ (1 / γ) by positivity]
      · refine (le_div_iff₀ (by positivity : 0 < 1 + ((n : ℝ) * τ) ^ p)).mpr ?_
        have htn_p : ((n : ℝ) * τ) ^ p ≤ 2 ^ p * R_sup ^ (1 / γ) :=
          (Real.rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
            hτ.le).trans htn₂_le_gen) hp.le).trans_eq
            (by rw [Real.mul_rpow two_pos.le (by positivity), hR_gamma])
        calc M * (1 + ((n : ℝ) * τ) ^ p) ≤ M * (1 + 2 ^ p * R_sup ^ (1 / γ)) := by gcongr
          _ = M + 2 ^ p * ((K_sup + K_req) / ν) ^ (1 / γ) := by rw [← hMR_eq]; ring
          _ ≤ C₆ := by dsimp only [C₆]; nlinarith
    · rw [hw_tail n (Nat.lt_of_not_le hn)]
      have htn_inv : ((n : ℝ) * τ) ^ (-p) ≤ R_sup ^ (-(1 / γ)) := by
        rw [show R_sup ^ (-(1 / γ)) = (R_sup ^ (1 / q)) ^ (-p) by
          rw [← Real.rpow_mul hR_pos.le]; congr 1; dsimp only [p]; field_simp]
        exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR_pos _)
          (htn_ge_fn n (Nat.lt_of_not_le hn)) (neg_nonpos.mpr hp.le)
      exact supersolution_tail_le hR_pos hM (mul_pos (Nat.cast_pos.mpr (by omega)) hτ)
        (by rw [hMR_eq]; dsimp only [C₆]; field_simp; ring) hCw_bd_gen htn_inv
  · have htn_pos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hn) hτ
    by_cases hn_plat : n ≤ n₂
    · have hcap : discreteCaputo ω α τ w n = 0 := by
        simp only [discreteCaputo_def]
        rw [Finset.sum_eq_zero fun k hk ↦ by
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [hw_plat (n - k) (by omega), hw_plat 0 (Nat.zero_le n₂), sub_self, smul_zero],
          smul_zero]
      rw [hcap, zero_add, hw_plat n hn_plat]
      exact (div_le_self (mul_nonneg hK_nn (by positivity))
        (Real.one_le_rpow (by linarith) hq.le)).trans
        ((mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring))
    · have hcap := discreteCaputo_tail_power_lower hω hC₄_pos hC₄ hτ hp hM hCw_pos n₂ w hw_plat
        hw_tail hw_match hw_step (Nat.lt_of_not_le hn_plat)
      rw [hw_tail n (Nat.lt_of_not_le hn_plat), neg_rpow_cancel_eq htn_pos hCw_pos.le hγ.ne']
      have h1 : K_req * ((n : ℝ) * τ) ^ (q - α) / ((n : ℝ) * τ + 1) ^ q ≤
          K_req * ((n : ℝ) * τ) ^ (-α) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_q_sub_alpha_div_le htn_pos hq) hK_nn
      have h2 : K_req * ((n : ℝ) * τ) ^ (-α) ≤
          -K_sup * ((n : ℝ) * τ) ^ (-α) + (ν * C_w ^ γ) * ((n : ℝ) * τ) ^ (-α) := by
        nlinarith [mul_le_mul_of_nonneg_right hCw_gamma (Real.rpow_nonneg htn_pos.le (-α))]
      exact h1.trans (h2.trans (by dsimp only [K_sup] at hcap ⊢; linarith))

end DiscreteBarrierConstruction

end Papers.arxiv_2407_00893
