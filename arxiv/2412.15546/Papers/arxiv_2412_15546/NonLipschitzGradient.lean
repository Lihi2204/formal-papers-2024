module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v1), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.WeberModel

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Gradient Non-Lipschitzness on the Nonsingular Locus

Diagonal ray difference-quotient formula and proof that `weberGrad` is not Lipschitz continuous on
the nonsingular locus `(singularSet _)ᶜ` across `1 ≤ q ≤ p < 2` (`1 ≤ d`).

## Main declarations

- `Papers.arxiv_2412_15546.weberGrad_single_origin_diag_diff_norm_div`,
  `Papers.arxiv_2412_15546.tendsto_weberGrad_single_origin_diag_diff_atTop`,
  `Papers.arxiv_2412_15546.not_lipschitzWith_weberGrad_single_origin`: single-point origin
  gradient difference quotient and non-Lipschitzness of `weberGrad` on `(singularSet _)ᶜ`.

## Source correspondence

- `arXiv:2412.15546v1` (`AAAI_qppnwaws.tex`):
  - Section 3.3: `weberGrad_single_origin_diag_diff_norm_div`,
    `tendsto_weiszfeldOp`-adjacent divergence `tendsto_weberGrad_single_origin_diag_diff_atTop`,
    and `not_lipschitzWith_weberGrad_single_origin`.

## Formalization Notes

- Section 3.3 (`\label{eqn:counter}`, line 946) asserts divergence of the diagonal difference
  quotient for all $q < 2$, whereas at the boundary $q = 1$ the prefactor $2 - 2^{2-q}$ vanishes.
  Non-Lipschitzness nevertheless holds for all $1 \le q \le p < 2$ by comparing points across a
  coordinate hyperplane (`not_lipschitzWith_weberGrad_single_origin`).
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2412_15546

/-! ### Non-Lipschitz Gradient Counterexample -/

section NonLipschitzGradient

private lemma lpNorm_ones {d : ℕ} {p : ℝ} (hp : 0 < p) :
    lpNorm p (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) = (d : ℝ) ^ (1 / p) := by
  rw [lpNorm_eq_sum hp]
  simp

private lemma norm_ones {d : ℕ} :
    ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ = Real.sqrt d := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma weberGrad_single_origin_smul_ones {d : ℕ} (hd : 1 ≤ d) {p q c : ℝ}
    (hp : 0 < p) (hc : 0 < c) :
    weberGrad p q (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
        (c • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) =
      (q * (d : ℝ) ^ ((q - p) / p) * c ^ (q - 1)) • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  ext t
  rw [weberGrad_apply, Fintype.sum_unique]
  simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul, mul_one]
  rw [lpNorm_smul hp, lpNorm_ones hp, abs_of_pos hc, Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul hd0.le, one_div_mul_eq_div]
  calc q * (c ^ (q - p) * (d : ℝ) ^ ((q - p) / p)) * c ^ (p - 2) * c
      = q * (d : ℝ) ^ ((q - p) / p) * (c ^ (q - p) * c ^ (p - 2) * c ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = q * (d : ℝ) ^ ((q - p) / p) * c ^ (q - 1) := by
        rw [← Real.rpow_add hc, ← Real.rpow_add hc, show (q - p) + (p - 2) + 1 = q - 1 by ring]

/-- For the single-point origin Weber objective with unit weight and `1 ≤ d`, `0 < p`, `1 ≤ q`,
`0 < ε`, the gradient difference quotient between `ε • 1` and `(ε / 2) • 1` equals
`(2 - 2 ^ (2 - q)) * q * d ^ ((q - p) / p) * ε ^ (q - 2)`. -/
theorem weberGrad_single_origin_diag_diff_norm_div {d : ℕ} (hd : 1 ≤ d) {p q ε : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hε : 0 < ε) :
    ‖weberGrad p q (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
          (ε • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) -
        weberGrad p q (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
          ((ε / 2) • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ))‖ /
      ‖ε • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) -
        (ε / 2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ =
      (2 - 2 ^ (2 - q)) * q * (d : ℝ) ^ ((q - p) / p) * ε ^ (q - 2) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  rw [weberGrad_single_origin_smul_ones hd hp hε,
    weberGrad_single_origin_smul_ones hd hp (half_pos hε), ← sub_smul, ← sub_smul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_ones]
  have hdiff_nn : 0 ≤ q * (d : ℝ) ^ ((q - p) / p) * ε ^ (q - 1) -
      q * (d : ℝ) ^ ((q - p) / p) * (ε / 2) ^ (q - 1) := by
    have hpow : (ε / 2) ^ (q - 1) ≤ ε ^ (q - 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.2 hq)
    have hcoef : 0 ≤ q * (d : ℝ) ^ ((q - p) / p) := by positivity
    nlinarith
  have hhalf_pos : 0 < ε - ε / 2 := by linarith
  rw [abs_of_nonneg hdiff_nn, abs_of_pos hhalf_pos, mul_div_mul_right _ _ hsd.ne']
  have hhalf_pow : (ε / 2) ^ (q - 1) = (2 : ℝ) ^ (1 - q) * ε ^ (q - 1) := by
    rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) hε.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul (by norm_num), show (-1 : ℝ) * (q - 1) = 1 - q by ring]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (1 - q) = (2 : ℝ) ^ (2 - q) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (1 - q) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - q) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (1 - q)) := (Real.rpow_add two_pos 1 (1 - q)).symm
      _ = (2 : ℝ) ^ (2 - q) := by ring_nf
  have heps_div : ε ^ (q - 1) / (ε / 2) = 2 * ε ^ (q - 2) := by
    rw [div_div_eq_mul_div, mul_div_right_comm, ← Real.rpow_sub_one hε.ne', mul_comm,
      show q - 1 - 1 = q - 2 by ring]
  calc (q * (d : ℝ) ^ ((q - p) / p) * ε ^ (q - 1) -
          q * (d : ℝ) ^ ((q - p) / p) * (ε / 2) ^ (q - 1)) / (ε - ε / 2)
      = q * (d : ℝ) ^ ((q - p) / p) * (1 - (2 : ℝ) ^ (1 - q)) * (ε ^ (q - 1) / (ε / 2)) := by
        rw [hhalf_pow]; ring
    _ = (2 - 2 ^ (2 - q)) * q * (d : ℝ) ^ ((q - p) / p) * ε ^ (q - 2) := by
        rw [heps_div, ← h2pow]; ring

/-- For `1 < q ≤ p < 2` and `1 ≤ d`, the gradient difference quotient along the diagonal ray
tends to `+∞` as `ε → 0⁺`. -/
theorem tendsto_weberGrad_single_origin_diag_diff_atTop {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hq : 1 < q) (hqp : q ≤ p) (hp2 : p < 2) :
    Tendsto
      (fun ε : ℝ ↦
        ‖weberGrad p q (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              (ε • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) -
            weberGrad p q (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              ((ε / 2) • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ))‖ /
          ‖ε • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) -
            (ε / 2) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖)
      (𝓝[>] 0) atTop := by
  have hp0 : 0 < p := zero_lt_one.trans_le (hq.le.trans hqp)
  have hq2 : q - 2 < 0 := by linarith
  have h2pow : (2 : ℝ) ^ (2 - q) < 2 := by
    calc (2 : ℝ) ^ (2 - q) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hc : 0 < (2 - 2 ^ (2 - q)) * q * (d : ℝ) ^ ((q - p) / p) :=
    mul_pos (mul_pos (sub_pos.2 h2pow) (zero_lt_one.trans hq))
      (Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _)
  refine ((tendsto_rpow_neg_nhdsGT_zero hq2).const_mul_atTop hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (weberGrad_single_origin_diag_diff_norm_div hd hp0 hq.le hε).symm

/-- For `1 ≤ q ≤ p < 2` and `1 ≤ d`, `weberGrad` for the single-point origin objective with unit
weight is not Lipschitz continuous on `(singularSet _)ᶜ`. -/
theorem not_lipschitzWith_weberGrad_single_origin {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hp2 : p < 2) :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L
        (weberGrad p q (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ : Fin 1 ↦ 1))
        (singularSet (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d))))ᶜ := by
  rintro ⟨L, hL⟩
  let x : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let ξ : Fin 1 → ℝ := fun _ ↦ 1
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hmem_smul (c : ℝ) (hc : c ≠ 0) : c • ones ∈ (singularSet x)ᶜ := by
    rw [mem_compl_iff, mem_singularSet_iff]
    rintro ⟨i, t, ht⟩
    exact hc (by simpa [ones, x] using ht)
  have hp0 : 0 < p := zero_lt_one.trans_le (hq.trans hqp)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rcases hq.eq_or_lt with rfl | hq1
  · let t₀ : Fin d := ⟨0, hd⟩
    let ε : ℝ := (d : ℝ) ^ ((1 - p) / p) / (2 * ((L : ℝ) + 1))
    have hε : 0 < ε := div_pos (Real.rpow_pos_of_pos hd0 _) (by positivity)
    let y₁ : EuclideanSpace ℝ (Fin d) := ε • ones
    let y₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun t ↦ if t = t₀ then -ε else ε
    have hy₁ : y₁ ∈ (singularSet x)ᶜ := hmem_smul ε hε.ne'
    have hy₂ : y₂ ∈ (singularSet x)ᶜ := by
      rw [mem_compl_iff, mem_singularSet_iff]
      rintro ⟨i, t, ht⟩
      simp only [y₂, x, PiLp.zero_apply] at ht
      split_ifs at ht <;> [exact hε.ne' (neg_eq_zero.1 ht); exact hε.ne' ht]
    have hnorm₂ : lpNorm p y₂ = ε * (d : ℝ) ^ (1 / p) := by
      rw [lpNorm_eq_sum hp0]
      have hsum : ∑ t : Fin d, |y₂ t| ^ p = (d : ℝ) * ε ^ p := by
        have hterm (t : Fin d) : |y₂ t| ^ p = ε ^ p := by
          change |if t = t₀ then -ε else ε| ^ p = ε ^ p
          split_ifs <;> simp [abs_of_pos hε]
        simp [hterm]
      rw [hsum, Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hε.le p),
        ← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]
    have hg₁ : weberGrad p 1 x ξ y₁ t₀ = (d : ℝ) ^ ((1 - p) / p) := by
      rw [weberGrad_single_origin_smul_ones hd hp0 hε]; simp
    have hg₂ : weberGrad p 1 x ξ y₂ t₀ = -((d : ℝ) ^ ((1 - p) / p)) := by
      rw [weberGrad_apply, Fintype.sum_unique]
      simp only [x, ξ, PiLp.zero_apply, sub_zero, one_mul]
      rw [show y₂ t₀ = -ε by simp [y₂], hnorm₂, abs_neg, abs_of_pos hε,
        Real.mul_rpow hε.le (by positivity), ← Real.rpow_mul hd0.le, one_div_mul_eq_div]
      calc (ε ^ (1 - p) * (d : ℝ) ^ ((1 - p) / p)) * ε ^ (p - 2) * (-ε)
          = -((d : ℝ) ^ ((1 - p) / p) * (ε ^ (1 - p) * ε ^ (p - 2) * ε ^ (1 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = -((d : ℝ) ^ ((1 - p) / p)) := by
            rw [← Real.rpow_add hε, ← Real.rpow_add hε,
              show (1 - p) + (p - 2) + 1 = 0 by ring, Real.rpow_zero, mul_one]
    have hgrad_lb : 2 * (d : ℝ) ^ ((1 - p) / p) ≤
        dist (weberGrad p 1 x ξ y₁) (weberGrad p 1 x ξ y₂) := by
      have hle := PiLp.norm_apply_le (weberGrad p 1 x ξ y₁ - weberGrad p 1 x ξ y₂) t₀
      rw [PiLp.sub_apply, hg₁, hg₂, Real.norm_eq_abs, sub_neg_eq_add, ← two_mul,
        abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hd0 _))] at hle
      rwa [dist_eq_norm]
    have hdist : dist y₁ y₂ = 2 * ε := by
      rw [dist_eq_norm]
      have hsq : ‖y₁ - y₂‖ ^ 2 = (2 * ε) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp_rw [PiLp.sub_apply]
        rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [y₁, y₂, ones, ht])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ t₀)))]
        simp [y₁, y₂, ones, sub_neg_eq_add, ← two_mul]
      nlinarith [norm_nonneg (y₁ - y₂), mul_pos two_pos hε]
    have hlip := hL.dist_le_mul y₁ hy₁ y₂ hy₂
    rw [hdist] at hlip
    have hL1 : 0 < (L : ℝ) + 1 := by positivity
    have hlt : (L : ℝ) / ((L : ℝ) + 1) < 2 := (div_lt_iff₀ hL1).2 (by linarith [L.coe_nonneg])
    have hcontr : (L : ℝ) * (2 * ε) < 2 * (d : ℝ) ^ ((1 - p) / p) := by
      have heq : (L : ℝ) * (2 * ε) = ((L : ℝ) / ((L : ℝ) + 1)) * (d : ℝ) ^ ((1 - p) / p) := by
        dsimp only [ε]; field_simp [hL1.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hd0 _)
    linarith
  · have htend := tendsto_weberGrad_single_origin_diag_diff_atTop hd hq1 hqp hp2
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ((L : ℝ) + 1) < ‖weberGrad p q x ξ (ε • ones) - weberGrad p q x ξ ((ε / 2) • ones)‖ /
          ‖ε • ones - (ε / 2) • ones‖ :=
      htend.eventually (eventually_gt_atTop ((L : ℝ) + 1))
    obtain ⟨ε, hgt, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    let y₁ : EuclideanSpace ℝ (Fin d) := ε • ones
    let y₂ : EuclideanSpace ℝ (Fin d) := (ε / 2) • ones
    have hy₁ : y₁ ∈ (singularSet x)ᶜ := hmem_smul ε hε.ne'
    have hy₂ : y₂ ∈ (singularSet x)ᶜ := hmem_smul (ε / 2) (half_pos hε).ne'
    have hdist_pos : 0 < dist y₁ y₂ := by
      rw [dist_eq_norm, show y₁ - y₂ = (ε - ε / 2) • ones by rw [sub_smul], norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε - ε / 2), norm_ones]
      exact mul_pos (by linarith) (Real.sqrt_pos.2 hd0)
    have hlip := hL.dist_le_mul y₁ hy₁ y₂ hy₂
    have hlt : (L : ℝ) * dist y₁ y₂ < dist (weberGrad p q x ξ y₁) (weberGrad p q x ξ y₂) := by
      rw [dist_eq_norm] at hdist_pos ⊢
      exact (mul_lt_mul_of_pos_right (by linarith) hdist_pos).trans ((lt_div_iff₀ hdist_pos).1 hgt)
    linarith

end NonLipschitzGradient

end Papers.arxiv_2412_15546
