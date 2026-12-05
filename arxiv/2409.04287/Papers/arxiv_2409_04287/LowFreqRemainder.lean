module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04287.LowFreqEstimates

/-!
# Low-Frequency Taylor Remainder Bounds for Asymptotic Profiles

This module combines the 2D Lagrange Taylor remainder (`MixedPartial`) with Proposition 2.1
(`LowFreqEstimates`) to establish pointwise low-frequency remainder bounds for the differences
between the fundamental solution Fourier multipliers and their $k$-th order Taylor asymptotic
profiles on $r \in (0, \varepsilon^*]$ under standard Lean axioms.

## Main declarations

* `charDisc_pos_on_low`: strict positivity of the characteristic discriminant on
  $(0, \varepsilon^*]$ (overdamped regime).
* `targetKernelHat0_sub_profileA0_low`, `targetKernelHat1_sub_profileA1_low`: pointwise
  low-frequency remainder bounds for $\widehat{K_0} - \mathcal{A}_0^k$ and
  $\widehat{K_1} - \mathcal{A}_1^k$.
* `kernelHat02_neg_sub_profileB0_low`, `kernelHat11_sub_profileB1_low`: pointwise
  low-frequency remainder bounds for $-\widehat{K_0^2} - \mathcal{B}_0^k$ and
  $\widehat{K_1^1} - \mathcal{B}_1^k$.

## Source correspondence

Corresponds to the low-frequency Taylor expansion estimates in Section 3.4 (proofs of
`UpperEs2.1` and `UpperEs2.2`) of `main.tex` (`arXiv:2409.04287v1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

/-- Strict positivity of the characteristic discriminant $(r^{2\sigma_1} + r^{2\sigma_2})^2 -
4 r^{2\sigma}$ on the low-frequency interval $r \in (0, \varepsilon^*]$ for
$0 \le \sigma_1 < \sigma / 2 < \sigma_2$. -/
theorem charDisc_pos_on_low {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2)
    (hr₀ : 0 < r) (hr : r ≤ epsStar σ σ₁ σ₂) :
    0 < charDisc σ σ₁ σ₂ r := by
  have h1 : 4 * r ^ (2 * (σ - 2 * σ₁)) ≤ 1 / 2 := by
    have hp := Real.rpow_le_rpow hr₀.le hr (by linarith : 0 ≤ 2 * (σ - 2 * σ₁))
    linarith [four_mul_epsStar_rpow_low_le (σ := σ) (σ₁ := σ₁) (σ₂ := σ₂) hσ₁']
  have hr2_pos : 0 < r ^ (2 * σ₁) := Real.rpow_pos_of_pos hr₀ _
  have hpow : r ^ (2 * σ) = r ^ (2 * (σ - 2 * σ₁)) * (r ^ (2 * σ₁)) ^ 2 := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
    congr 1; ring
  have hdamp : r ^ (2 * σ₁) < dampSum σ₁ σ₂ r := by
    rw [dampSum_def]; linarith [Real.rpow_pos_of_pos hr₀ (2 * σ₂)]
  rw [charDisc_def, hpow]
  have hsq : (r ^ (2 * σ₁)) ^ 2 < (dampSum σ₁ σ₂ r) ^ 2 := sq_lt_sq' (by linarith) hdamp
  nlinarith [sq_nonneg (r ^ (2 * σ₁))]

private lemma sum_antidiagonal_remainder_le {k : ℕ}
    {F : ℕ × ℕ → ℝ} {c1 C1 : ℕ × ℕ → ℝ} {c rpow_exp pow_val t : ℝ}
    (ht : 0 ≤ t) (hrpow : 0 ≤ rpow_exp) (hpow : 0 ≤ pow_val) (hC1 : ∀ p, 0 < C1 p)
    (hc : ∀ p ∈ Finset.antidiagonal k, c ≤ c1 p)
    (hb : ∀ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * |F p| ≤
        C1 p * Real.exp (-c1 p * rpow_exp * t) * pow_val) :
    |∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * F p| ≤
      (∑ p ∈ Finset.antidiagonal k, C1 p) * Real.exp (-c * rpow_exp * t) * pow_val := by
  calc |∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * F p|
      ≤ ∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * |F p| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul, abs_of_pos (by positivity :
          (0 : ℝ) < 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)))]
    _ ≤ ∑ p ∈ Finset.antidiagonal k, C1 p * Real.exp (-c1 p * rpow_exp * t) * pow_val :=
        Finset.sum_le_sum hb
    _ ≤ ∑ p ∈ Finset.antidiagonal k, C1 p * Real.exp (-c * rpow_exp * t) * pow_val := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hcp := hc p hp
        have hexp : Real.exp (-c1 p * rpow_exp * t) ≤ Real.exp (-c * rpow_exp * t) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hrpow ht])
        have hC1p := (hC1 p).le
        gcongr
    _ = (∑ p ∈ Finset.antidiagonal k, C1 p) * Real.exp (-c * rpow_exp * t) * pow_val := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Low-frequency Taylor remainder bound for $\widehat{K_0}(t, r) - \mathcal{A}_0^k(t, r)$ on
$r \in (0, \varepsilon^*]$ and $t \ge 0$. -/
theorem targetKernelHat0_sub_profileA0_low {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |targetKernelHat0 σ σ₁ σ₂ t r - asympProfileA0 σ σ₁ σ₂ k t r| ≤
        C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
              r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) +
            Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
              r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
  have hε_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hδ1 : deltaExp σ σ₁ σ₂ ≤ σ₂ - σ₁ := by rw [deltaExp_def]; exact min_le_left _ _
  have hδ2 : deltaExp σ σ₁ σ₂ ≤ σ - 2 * σ₁ := by rw [deltaExp_def]; exact min_le_right _ _
  have hterm1 : ∀ p : ℕ × ℕ, ∃ c₁ > 0, ∃ C₁ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) θ θ| ≤
          C₁ * Real.exp (-c₁ * r ^ (2 * σ₁) * t) *
            r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd⟩ := prop2_1_kernelHat01_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₁, hc₁, w * C₁, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : 2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        2 * (σ - 2 * σ₁) + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₁ * Real.exp (-c₁ * r ^ (2 * σ₁) * t) *
            r ^ (2 * (σ - 2 * σ₁) + 2 * (p.1 : ℝ) * (σ₂ - σ₁) +
              2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₁ * Real.exp (-c₁ * r ^ (2 * σ₁) * t) *
            r ^ (2 * (σ - 2 * σ₁) + 2 * (p.1 : ℝ) * (σ₂ - σ₁) +
              2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₁ * Real.exp (-c₁ * r ^ (2 * σ₁) * t) *
            r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  have hterm2 : ∀ p : ℕ × ℕ, ∃ c₂ > 0, ∃ C₂ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ θ| ≤
          C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd⟩ := prop2_1_kernelHat02_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₂, hc₂, w * C₂, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  choose c1 hc1 C1 hC1 hb1 using hterm1
  choose c2 hc2 C2 hC2 hb2 using hterm2
  have hne : (Finset.antidiagonal k).Nonempty := ⟨(0, k), Finset.mem_antidiagonal.mpr (zero_add k)⟩
  let c1Min : ℝ := Finset.inf' (Finset.antidiagonal k) hne c1
  let c2Min : ℝ := Finset.inf' (Finset.antidiagonal k) hne c2
  have hc1Min : 0 < c1Min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc1 p
  have hc2Min : 0 < c2Min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc2 p
  let c : ℝ := min c1Min c2Min
  have hc : 0 < c := lt_min hc1Min hc2Min
  let Csum1 : ℝ := ∑ p ∈ Finset.antidiagonal k, C1 p
  let Csum2 : ℝ := ∑ p ∈ Finset.antidiagonal k, C2 p
  have hCsum1 : 0 < Csum1 := Finset.sum_pos (fun p _ ↦ hC1 p) hne
  have hCsum2 : 0 < Csum2 := Finset.sum_pos (fun p _ ↦ hC2 p) hne
  let C : ℝ := max Csum1 Csum2
  refine ⟨c, hc, C, lt_of_lt_of_le hCsum1 (le_max_left _ _), fun r hr t ht ↦ ?_⟩
  have hdisc := charDisc_pos_on_low hσ₁' hr.1 hr.2
  rw [targetKernelHat0_eq_sub_of_charDisc_pos hr.1 hdisc]
  have hk01_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat01 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat01 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  have hk02_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat02 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat02 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  obtain ⟨θ₁, hθ₁, hrem₁⟩ := taylor_2d_unit k hε_pos hk01_sm
  obtain ⟨θ₂, hθ₂, hrem₂⟩ := taylor_2d_unit k hε_pos hk02_sm
  have hsplit : targetKernelHat0 σ σ₁ σ₂ t r - asympProfileA0 σ σ₁ σ₂ k t r =
      (kernelHat01 σ σ₁ σ₂ t r 1 1 - ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) 0 0) -
      (kernelHat02 σ σ₁ σ₂ t r 1 1 - ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0) := by
    rw [targetKernelHat0_eq_sub_of_charDisc_pos hr.1 hdisc, asympProfileA0_def]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [← targetKernelHat0_eq_sub_of_charDisc_pos hr.1 hdisc, hsplit, hrem₁, hrem₂]
  have hle1 : |∑ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) θ₁ θ₁| ≤
      C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
        r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
    refine (sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg hr.1.le _) hC1
      (fun p hp ↦ (min_le_left c1Min c2Min).trans (Finset.inf'_le c1 hp))
      (fun p hp ↦ hb1 p hp r hr t ht θ₁ hθ₁)).trans ?_
    rw [mul_assoc Csum1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _))
  have hle2 : |∑ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ₂ θ₂| ≤
      C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
        r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
    refine (sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg hr.1.le _) hC2
      (fun p hp ↦ (min_le_right c1Min c2Min).trans (Finset.inf'_le c2 hp))
      (fun p hp ↦ hb2 p hp r hr t ht θ₂ hθ₂)).trans ?_
    rw [mul_assoc Csum2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _))
  calc |(∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) θ₁ θ₁) -
        (∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ₂ θ₂)|
      ≤ |∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t r) θ₁ θ₁| +
        |∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ₂ θ₂| := abs_sub _ _
    _ ≤ C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
          r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) +
        C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
          r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := add_le_add hle1 hle2
    _ = C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
          r ^ (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) +
        Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
          r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := (mul_add _ _ _).symm

/-- Low-frequency Taylor remainder bound for $\widehat{K_1}(t, r) - \mathcal{A}_1^k(t, r)$ on
$r \in (0, \varepsilon^*]$ and $t \ge 0$. -/
theorem targetKernelHat1_sub_profileA1_low {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |targetKernelHat1 σ σ₁ σ₂ t r - asympProfileA1 σ σ₁ σ₂ k t r| ≤
        C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
              r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) +
            Real.exp (-c * r ^ (2 * σ₁) * t) *
              r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
  have hε_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hδ1 : deltaExp σ σ₁ σ₂ ≤ σ₂ - σ₁ := by rw [deltaExp_def]; exact min_le_left _ _
  have hδ2 : deltaExp σ σ₁ σ₂ ≤ σ - 2 * σ₁ := by rw [deltaExp_def]; exact min_le_right _ _
  have hterm1 : ∀ p : ℕ × ℕ, ∃ c₁ > 0, ∃ C₁ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ θ| ≤
          C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd⟩ := prop2_1_kernelHat11_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₁, hc₁, w * C₁, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : -2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  have hterm2 : ∀ p : ℕ × ℕ, ∃ c₂ > 0, ∃ C₂ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) θ θ| ≤
          C₂ * Real.exp (-c₂ * r ^ (2 * σ₁) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd⟩ := prop2_1_kernelHat12_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₂, hc₂, w * C₂, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : -2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₂ * Real.exp (-c₂ * r ^ (2 * σ₁) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₂ * Real.exp (-c₂ * r ^ (2 * σ₁) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₂ * Real.exp (-c₂ * r ^ (2 * σ₁) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  choose c1 hc1 C1 hC1 hb1 using hterm1
  choose c2 hc2 C2 hC2 hb2 using hterm2
  have hne : (Finset.antidiagonal k).Nonempty := ⟨(0, k), Finset.mem_antidiagonal.mpr (zero_add k)⟩
  let c1Min : ℝ := Finset.inf' (Finset.antidiagonal k) hne c1
  let c2Min : ℝ := Finset.inf' (Finset.antidiagonal k) hne c2
  have hc1Min : 0 < c1Min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc1 p
  have hc2Min : 0 < c2Min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc2 p
  let c : ℝ := min c1Min c2Min
  have hc : 0 < c := lt_min hc1Min hc2Min
  let Csum1 : ℝ := ∑ p ∈ Finset.antidiagonal k, C1 p
  let Csum2 : ℝ := ∑ p ∈ Finset.antidiagonal k, C2 p
  have hCsum1 : 0 < Csum1 := Finset.sum_pos (fun p _ ↦ hC1 p) hne
  have hCsum2 : 0 < Csum2 := Finset.sum_pos (fun p _ ↦ hC2 p) hne
  let C : ℝ := max Csum1 Csum2
  refine ⟨c, hc, C, lt_of_lt_of_le hCsum1 (le_max_left _ _), fun r hr t ht ↦ ?_⟩
  have hdisc := charDisc_pos_on_low hσ₁' hr.1 hr.2
  rw [targetKernelHat1_eq_sub_of_charDisc_pos hr.1 hdisc]
  have hk11_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat11 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  have hk12_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat12 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat12 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  obtain ⟨θ₁, hθ₁, hrem₁⟩ := taylor_2d_unit k hε_pos hk11_sm
  obtain ⟨θ₂, hθ₂, hrem₂⟩ := taylor_2d_unit k hε_pos hk12_sm
  have hsplit : targetKernelHat1 σ σ₁ σ₂ t r - asympProfileA1 σ σ₁ σ₂ k t r =
      (kernelHat11 σ σ₁ σ₂ t r 1 1 - ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0) -
      (kernelHat12 σ σ₁ σ₂ t r 1 1 - ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) 0 0) := by
    rw [targetKernelHat1_eq_sub_of_charDisc_pos hr.1 hdisc, asympProfileA1_def]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [← targetKernelHat1_eq_sub_of_charDisc_pos hr.1 hdisc, hsplit, hrem₁, hrem₂]
  have hle1 : |∑ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ₁ θ₁| ≤
      C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
        r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
    refine (sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg hr.1.le _) hC1
      (fun p hp ↦ (min_le_left c1Min c2Min).trans (Finset.inf'_le c1 hp))
      (fun p hp ↦ hb1 p hp r hr t ht θ₁ hθ₁)).trans ?_
    rw [mul_assoc Csum1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _))
  have hle2 : |∑ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) θ₂ θ₂| ≤
      C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
        r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := by
    refine (sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
      (Real.rpow_nonneg hr.1.le _) hC2
      (fun p hp ↦ (min_le_right c1Min c2Min).trans (Finset.inf'_le c2 hp))
      (fun p hp ↦ hb2 p hp r hr t ht θ₂ hθ₂)).trans ?_
    rw [mul_assoc Csum2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _))
  calc |(∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ₁ θ₁) -
        (∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) θ₂ θ₂)|
      ≤ |∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ₁ θ₁| +
        |∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t r) θ₂ θ₂| := abs_sub _ _
    _ ≤ C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
          r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) +
        C * (Real.exp (-c * r ^ (2 * σ₁) * t) *
          r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := add_le_add hle1 hle2
    _ = C * (Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
          r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) +
        Real.exp (-c * r ^ (2 * σ₁) * t) *
          r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) := (mul_add _ _ _).symm

/-- Low-frequency Taylor remainder bound for $-\widehat{K_0^2}(t, r, 1, 1) -
\mathcal{B}_0^k(t, r)$ on $r \in (0, \varepsilon^*]$ and $t \ge 0$. -/
theorem kernelHat02_neg_sub_profileB0_low {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |-kernelHat02 σ σ₁ σ₂ t r 1 1 - asympProfileB0 σ σ₁ σ₂ k t r| ≤
        C * Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) * r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
  have hε_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hδ1 : deltaExp σ σ₁ σ₂ ≤ σ₂ - σ₁ := by rw [deltaExp_def]; exact min_le_left _ _
  have hδ2 : deltaExp σ σ₁ σ₂ ≤ σ - 2 * σ₁ := by rw [deltaExp_def]; exact min_le_right _ _
  have hterm : ∀ p : ℕ × ℕ, ∃ c₂ > 0, ∃ C₂ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ θ| ≤
          C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd⟩ := prop2_1_kernelHat02_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₂, hc₂, w * C₂, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₂ * Real.exp (-c₂ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  choose c2 hc2 C2 hC2 hb2 using hterm
  have hne : (Finset.antidiagonal k).Nonempty := ⟨(0, k), Finset.mem_antidiagonal.mpr (zero_add k)⟩
  let c : ℝ := Finset.inf' (Finset.antidiagonal k) hne c2
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc2 p
  let C : ℝ := ∑ p ∈ Finset.antidiagonal k, C2 p
  have hC : 0 < C := Finset.sum_pos (fun p _ ↦ hC2 p) hne
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hk02_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat02 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat02 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  obtain ⟨θ, hθ, hrem⟩ := taylor_2d_unit k hε_pos hk02_sm
  have hneg : -kernelHat02 σ σ₁ σ₂ t r 1 1 - asympProfileB0 σ σ₁ σ₂ k t r =
      -(kernelHat02 σ σ₁ σ₂ t r 1 1 - ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0) := by
    rw [asympProfileB0_def]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hneg, hrem, abs_neg]
  exact sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
    (Real.rpow_nonneg hr.1.le _) hC2 (fun p hp ↦ Finset.inf'_le c2 hp)
    (fun p hp ↦ hb2 p hp r hr t ht θ hθ)

/-- Low-frequency Taylor remainder bound for $\widehat{K_1^1}(t, r, 1, 1) -
\mathcal{B}_1^k(t, r)$ on $r \in (0, \varepsilon^*]$ and $t \ge 0$. -/
theorem kernelHat11_sub_profileB1_low {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |kernelHat11 σ σ₁ σ₂ t r 1 1 - asympProfileB1 σ σ₁ σ₂ k t r| ≤
        C * Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
          r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
  have hε_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hδ1 : deltaExp σ σ₁ σ₂ ≤ σ₂ - σ₁ := by rw [deltaExp_def]; exact min_le_left _ _
  have hδ2 : deltaExp σ σ₁ σ₂ ≤ σ - 2 * σ₁ := by rw [deltaExp_def]; exact min_le_right _ _
  have hterm : ∀ p : ℕ × ℕ, ∃ c₁ > 0, ∃ C₁ > 0, p ∈ Finset.antidiagonal k →
      ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          |mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ θ| ≤
          C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    intro p
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd⟩ := prop2_1_kernelHat11_bound hσ₁ hσ₁' hσ₂ hσ₂' p.1 p.2
    let w : ℝ := 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))
    refine ⟨c₁, hc₁, w * C₁, by positivity, fun hp r hr t ht θ hθ ↦ ?_⟩
    have hr_le : r ≤ 1 := hr.2.trans (epsStar_le_one σ σ₁ σ₂)
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp_ge : -2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
        -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := by
      have hp1 : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hp2 : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le := Real.rpow_le_rpow_of_exponent_ge hr.1 hr_le hexp_ge
    calc w * |mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) θ θ|
        ≤ w * (C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) :=
          mul_le_mul_of_nonneg_left (hbd r hr t ht θ hθ θ hθ) (by positivity)
      _ = w * C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) := by ring
      _ ≤ w * C₁ * Real.exp (-c₁ * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by gcongr
  choose c1 hc1 C1 hC1 hb1 using hterm
  have hne : (Finset.antidiagonal k).Nonempty := ⟨(0, k), Finset.mem_antidiagonal.mpr (zero_add k)⟩
  let c : ℝ := Finset.inf' (Finset.antidiagonal k) hne c1
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc1 p
  let C : ℝ := ∑ p ∈ Finset.antidiagonal k, C1 p
  have hC : 0 < C := Finset.sum_pos (fun p _ ↦ hC1 p) hne
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hk11_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ σ₁ σ₂ t r))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    simpa only [neg_div] using contDiffOn_kernelHat11 hσ₁ hσ₁' hσ₂ hσ₂' t hr
  obtain ⟨θ, hθ, hrem⟩ := taylor_2d_unit k hε_pos hk11_sm
  rw [← asympProfileB1_def σ σ₁ σ₂ k t r] at hrem
  rw [hrem]
  exact sum_antidiagonal_remainder_le ht (Real.rpow_nonneg hr.1.le _)
    (Real.rpow_nonneg hr.1.le _) hC1 (fun p hp ↦ Finset.inf'_le c1 hp)
    (fun p hp ↦ hb1 p hp r hr t ht θ hθ)

end

end

end Papers.arxiv_2409_04287
