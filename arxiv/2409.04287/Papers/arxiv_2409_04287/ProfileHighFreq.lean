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

public import Papers.arxiv_2409_04287.HighFreqAndLp
public import Papers.arxiv_2409_04287.LowFreqEstimates

/-!
# High-Frequency Asymptotic Profile Bounds and $L^2$ Exponential Decay

This module establishes the high-frequency $L^\infty$ bounds for the asymptotic profile
multipliers $\mathcal{A}_0^k, \mathcal{A}_1^k, \mathcal{B}_0^k, \mathcal{B}_1^k$ (Lemma 2.6),
almost-everywhere strong measurability of the radial cutoff and asymptotic profile symbols, and
high-frequency $L^2$ exponential decay bounds under standard Lean axioms.

## Main declarations

* `lemma2_6_A0`, `lemma2_6_A1`: high-frequency exponential $L^\infty$ decay of
  $|\xi|^s \mathcal{A}_0^k(t, |\xi|)$ and $|\xi|^s \mathcal{A}_1^k(t, |\xi|)$ for
  $\sigma_1 > 0$.
* `lemma2_6_B0`, `lemma2_6_B1`: high-frequency exponential $L^\infty$ decay of
  $|\xi|^s \mathcal{B}_0^k(t, |\xi|)$ and $|\xi|^s \mathcal{B}_1^k(t, |\xi|)$ for all
  $0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$.
* `aestronglyMeasurable_asympProfileA0`, `aestronglyMeasurable_asympProfileA1`,
  `aestronglyMeasurable_asympProfileB0`, `aestronglyMeasurable_asympProfileB1`: measurability of
  the radial asymptotic profile symbols on $\mathbb{R}^n$ ($n \ge 1$).
* `eLpNorm_highFreq_profile_le`: high-frequency exponential $L^2$ decay for arbitrary profile
  multipliers satisfying high-frequency $L^\infty$ decay.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), Section 3.3
(`lemma2.6`) and high-frequency profile bounds in Section 3.4 (`Relation2`).

## Formalization Notes

In `lemma2.6`, the bounds for $\mathcal{A}_0^k, \mathcal{A}_1^k$ require $\sigma_1 > 0$ (as used in
Theorem 2.1), whereas the bounds for $\mathcal{B}_0^k, \mathcal{B}_1^k$ hold for all
$0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$; see `ExplicitProfiles.lean` and
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open BesselPotentialSpace FourierTransform MeasureTheory Finset

/-! ### High-Frequency Multiplier Bounds (`lemma2.6`) -/

private lemma rpow_mul_exp_neg_le_half {β γ r₀ : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ r : ℝ, r₀ ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ γ * Real.exp (-r ^ β * t) ≤ C * Real.exp (-(1 / 2) * r₀ ^ β * t) := by
  by_cases hγ : γ ≤ 0
  · refine ⟨r₀ ^ γ, Real.rpow_pos_of_pos hr₀ γ, fun r hr t ht ↦ ?_⟩
    have hrγ : r ^ γ ≤ r₀ ^ γ := Real.rpow_le_rpow_of_nonpos hr₀ hr hγ
    have hpowβ : r₀ ^ β ≤ r ^ β := Real.rpow_le_rpow hr₀.le hr hβ.le
    have hexp : Real.exp (-r ^ β * t) ≤ Real.exp (-(1 / 2) * r₀ ^ β * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hr₀ β, zero_le_one.trans ht])
    exact mul_le_mul hrγ hexp (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg hr₀.le γ)
  · push Not at hγ
    obtain ⟨M : ℕ, hM⟩ := exists_nat_ge (γ / β)
    have hM_ge : γ ≤ (M : ℝ) * β := by
      have := (div_le_iff₀ hβ).mp hM
      linarith
    have hrpow_M : ∀ r : ℝ, r₀ ≤ r →
        r ^ γ ≤ max 1 (r₀ ^ (γ - (M : ℝ) * β)) * (r ^ β) ^ M := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
      have hsub : r ^ (γ - (M : ℝ) * β) ≤ r₀ ^ (γ - (M : ℝ) * β) :=
        Real.rpow_le_rpow_of_nonpos hr₀ hr (by linarith)
      calc r ^ γ = r ^ (γ - (M : ℝ) * β) * r ^ ((M : ℝ) * β) := by
            rw [← Real.rpow_add hr_pos]; congr 1; ring
        _ ≤ max 1 (r₀ ^ (γ - (M : ℝ) * β)) * r ^ ((M : ℝ) * β) :=
            mul_le_mul_of_nonneg_right (hsub.trans (le_max_right _ _))
              (Real.rpow_nonneg hr_pos.le _)
        _ = max 1 (r₀ ^ (γ - (M : ℝ) * β)) * (r ^ β) ^ M := by
            rw [← Real.rpow_natCast (r ^ β) M, ← Real.rpow_mul hr_pos.le, mul_comm β M]
    let B : ℝ := 1 + max 1 (r₀ ^ (γ - (M : ℝ) * β)) * ((M : ℝ) / (1 / 2)) ^ M
    have hB_pos : 0 < B := by dsimp [B]; positivity
    refine ⟨B, hB_pos, fun r hr t ht ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
    have hrβ_nonneg : 0 ≤ r ^ β := Real.rpow_nonneg hr_pos.le β
    have hpow_t : (r ^ β) ^ M ≤ (r ^ β * t) ^ M := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (pow_nonneg hrβ_nonneg M) (one_le_pow₀ ht)
    have hpoly_exp : (r ^ β * t) ^ M * Real.exp (-(1 : ℝ) * (r ^ β * t)) ≤
        ((M : ℝ) / (1 / 2)) ^ M * Real.exp (-(1 / 2) * (r ^ β * t)) := by
      cases M with
      | zero => simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      | succ k =>
        let l : ℕ := k + 1
        have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        let s : ℝ := r ^ β * t
        have hs_nonneg : 0 ≤ s := mul_nonneg hrβ_nonneg (zero_le_one.trans ht)
        let y : ℝ := ((1 / 2 : ℝ) / (l : ℝ)) * s
        have hy_exp : y ^ l ≤ Real.exp ((1 / 2 : ℝ) * s) := by
          calc y ^ l ≤ (Real.exp y) ^ l :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) l
            _ = Real.exp ((l : ℝ) * y) := (Real.exp_nat_mul y l).symm
            _ = Real.exp ((1 / 2 : ℝ) * s) := by
                congr 1; dsimp [y]; field_simp [hl_pos.ne']
        have hs_eq : s = ((l : ℝ) / (1 / 2 : ℝ)) * y := by
          dsimp [y]; field_simp [hl_pos.ne']
        calc s ^ l * Real.exp (-(1 : ℝ) * s)
            = ((l : ℝ) / (1 / 2 : ℝ)) ^ l * (y ^ l * Real.exp (-(1 : ℝ) * s)) := by
              rw [hs_eq, mul_pow, mul_assoc]
          _ ≤ ((l : ℝ) / (1 / 2 : ℝ)) ^ l *
                (Real.exp ((1 / 2 : ℝ) * s) * Real.exp (-(1 : ℝ) * s)) := by gcongr
          _ = ((l : ℝ) / (1 / 2 : ℝ)) ^ l * Real.exp (-(1 / 2) * s) := by
              rw [← Real.exp_add]; congr 2; ring
    have hpowβ : r₀ ^ β ≤ r ^ β := Real.rpow_le_rpow hr₀.le hr hβ.le
    have hexp_r₀ : Real.exp (-(1 / 2) * (r ^ β * t)) ≤ Real.exp (-(1 / 2) * r₀ ^ β * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoeff_le : max 1 (r₀ ^ (γ - (M : ℝ) * β)) * ((M : ℝ) / (1 / 2)) ^ M ≤ B := by
      dsimp [B]; linarith
    calc r ^ γ * Real.exp (-r ^ β * t)
        ≤ (max 1 (r₀ ^ (γ - (M : ℝ) * β)) * (r ^ β) ^ M) * Real.exp (-r ^ β * t) :=
          mul_le_mul_of_nonneg_right (hrpow_M r hr) (le_of_lt (Real.exp_pos _))
      _ ≤ (max 1 (r₀ ^ (γ - (M : ℝ) * β)) * (r ^ β * t) ^ M) *
            Real.exp (-(1 : ℝ) * (r ^ β * t)) := by
          rw [show -(1 : ℝ) * (r ^ β * t) = -r ^ β * t by ring]
          gcongr
      _ = max 1 (r₀ ^ (γ - (M : ℝ) * β)) *
            ((r ^ β * t) ^ M * Real.exp (-(1 : ℝ) * (r ^ β * t))) := by ring
      _ ≤ max 1 (r₀ ^ (γ - (M : ℝ) * β)) *
            (((M : ℝ) / (1 / 2)) ^ M * Real.exp (-(1 / 2) * (r ^ β * t))) := by gcongr
      _ = (max 1 (r₀ ^ (γ - (M : ℝ) * β)) * ((M : ℝ) / (1 / 2)) ^ M) *
            Real.exp (-(1 / 2) * (r ^ β * t)) := by ring
      _ ≤ B * Real.exp (-(1 / 2) * r₀ ^ β * t) :=
          mul_le_mul hcoeff_le hexp_r₀ (le_of_lt (Real.exp_pos _)) hB_pos.le

private lemma pow_mul_exp_neg_quarter {c₀ : ℝ} (hc₀ : 0 < c₀) (h : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ h * Real.exp (-c₀ * t) ≤ ((h : ℝ) / (c₀ / 2)) ^ h * Real.exp (-(c₀ / 2) * t) := by
  cases h with
  | zero => simp only [pow_zero, one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  | succ k =>
    let l : ℕ := k + 1
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    let y : ℝ := ((c₀ / 2) / (l : ℝ)) * t
    have hy_exp : y ^ l ≤ Real.exp ((c₀ / 2) * t) := by
      calc y ^ l ≤ (Real.exp y) ^ l :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) l
        _ = Real.exp ((l : ℝ) * y) := (Real.exp_nat_mul y l).symm
        _ = Real.exp ((c₀ / 2) * t) := by congr 1; dsimp [y]; field_simp [hl_pos.ne']
    have ht_eq : t = ((l : ℝ) / (c₀ / 2)) * y := by
      dsimp [y]; field_simp [hl_pos.ne', hc₀.ne']
    calc t ^ l * Real.exp (-c₀ * t)
        = ((l : ℝ) / (c₀ / 2)) ^ l * (y ^ l * Real.exp (-c₀ * t)) := by
          rw [ht_eq, mul_pow, mul_assoc]
      _ ≤ ((l : ℝ) / (c₀ / 2)) ^ l * (Real.exp ((c₀ / 2) * t) * Real.exp (-c₀ * t)) := by gcongr
      _ = ((l : ℝ) / (c₀ / 2)) ^ l * Real.exp (-(c₀ / 2) * t) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma poly_exp_high_bound {β α r₀ : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀)
    (M : ℕ) (C_star : ℕ → ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, r₀ ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ α * |Real.exp (-r ^ β * t) *
          ∑ h ∈ Finset.range (M + 1), C_star h * (r ^ β * t) ^ h| ≤
        C * Real.exp (-c * t) := by
  let c₀ : ℝ := (1 / 2) * r₀ ^ β
  have hc₀ : 0 < c₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hr₀ β)
  let c : ℝ := c₀ / 2
  have hc : 0 < c := half_pos hc₀
  choose B_h hB_pos hB_le using
    fun h : ℕ ↦ rpow_mul_exp_neg_le_half (γ := α + (h : ℝ) * β) hβ hr₀
  let C : ℝ := 1 + ∑ h ∈ Finset.range (M + 1), |C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ h ∈ Finset.range (M + 1),
        |C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h :=
      Finset.sum_nonneg fun h _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (hB_pos h).le) (by positivity)
    dsimp [C]
    linarith
  refine ⟨c, hc, C, hC_pos, fun r hr t ht ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, mul_comm (r ^ α), mul_assoc]
  have hsum_le : |∑ h ∈ Finset.range (M + 1), C_star h * (r ^ β * t) ^ h| *
      (Real.exp (-r ^ β * t) * r ^ α) ≤
      ∑ h ∈ Finset.range (M + 1), |C_star h| * t ^ h * (r ^ (α + (h : ℝ) * β) *
        Real.exp (-r ^ β * t)) := by
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le β) ht0), mul_pow,
      show (r ^ β) ^ h = r ^ ((h : ℝ) * β) by
        rw [← Real.rpow_natCast (r ^ β) h, ← Real.rpow_mul hr_pos.le, mul_comm β h],
      show r ^ (α + (h : ℝ) * β) = r ^ α * r ^ ((h : ℝ) * β) by rw [Real.rpow_add hr_pos]]
    ring_nf; rfl
  have hterm_le : ∀ h ∈ Finset.range (M + 1),
      |C_star h| * t ^ h * (r ^ (α + (h : ℝ) * β) * Real.exp (-r ^ β * t)) ≤
        (|C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h) * Real.exp (-c * t) := fun h _ ↦ by
    have h1 : r ^ (α + (h : ℝ) * β) * Real.exp (-r ^ β * t) ≤ B_h h * Real.exp (-c₀ * t) := by
      simpa [c₀] using hB_le h r hr t ht
    have h2 := pow_mul_exp_neg_quarter hc₀ h ht0
    calc |C_star h| * t ^ h * (r ^ (α + (h : ℝ) * β) * Real.exp (-r ^ β * t))
        ≤ |C_star h| * t ^ h * (B_h h * Real.exp (-c₀ * t)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = |C_star h| * B_h h * (t ^ h * Real.exp (-c₀ * t)) := by ring
      _ ≤ |C_star h| * B_h h * (((h : ℝ) / (c₀ / 2)) ^ h * Real.exp (-c * t)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (hB_pos h).le)
      _ = (|C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h) * Real.exp (-c * t) := by ring
  calc Real.exp (-r ^ β * t) * (r ^ α * |∑ h ∈ Finset.range (M + 1), C_star h * (r ^ β * t) ^ h|)
      = |∑ h ∈ Finset.range (M + 1), C_star h * (r ^ β * t) ^ h| *
          (Real.exp (-r ^ β * t) * r ^ α) := by ring
    _ ≤ ∑ h ∈ Finset.range (M + 1), |C_star h| * t ^ h *
          (r ^ (α + (h : ℝ) * β) * Real.exp (-r ^ β * t)) := hsum_le
    _ ≤ ∑ h ∈ Finset.range (M + 1),
          (|C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h) * Real.exp (-c * t) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ h ∈ Finset.range (M + 1), |C_star h| * B_h h * ((h : ℝ) / (c₀ / 2)) ^ h) *
          Real.exp (-c * t) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * Real.exp (-c * t) := by dsimp [C]; gcongr; linarith

private lemma finset_sum_exp_combine {ι : Type*} {σ σ₁ σ₂ : ℝ} (S : Finset ι)
    (P : ι → ℝ → ℝ → ℝ) (hP : ∀ i ∈ S, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t → P i r t ≤ C * Real.exp (-c * t)) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
      ∑ i ∈ S, P i r t ≤ C * Real.exp (-c * t) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by
      rw [Finset.sum_empty]; positivity⟩
  | @insert a S ha ih =>
    obtain ⟨ca, hca, Ca, hCa, ha_le⟩ := hP a (Finset.mem_insert_self a S)
    obtain ⟨cS, hcS, CS, hCS, hS_le⟩ :=
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    refine ⟨min ca cS, lt_min hca hcS, Ca + CS, add_pos hCa hCS, fun r hr t ht ↦ ?_⟩
    rw [Finset.sum_insert ha]
    have h1 : P a r t ≤ Ca * Real.exp (-min ca cS * t) :=
      (ha_le r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left ca cS])) hCa.le)
    have h2 : ∑ i ∈ S, P i r t ≤ CS * Real.exp (-min ca cS * t) :=
      (hS_le r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right ca cS])) hCS.le)
    linarith

private lemma kernelHat01_high_partial_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ s * |mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0| ≤ C * Real.exp (-c * t) := by
  obtain ⟨C_star, hC_star⟩ := prop2_1_kernelHat01_zero hσ₁.le hσ₁' hσ₂ hσ₂' j m
  let α := s + (2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
  obtain ⟨c, hc, C, hC, hbd⟩ := poly_exp_high_bound (β := 2 * σ₁) (α := α)
    (r₀ := epsStar σ σ₁ σ₂ / 2) (by linarith) (half_pos (epsStar_pos σ σ₁ σ₂)) (j + m) C_star
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
  rw [hC_star hr_pos t]
  have h1 : r ^ s * |Real.exp (-r ^ (2 * σ₁) * t) *
      r ^ (2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
      ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h| =
      r ^ α * |Real.exp (-r ^ (2 * σ₁) * t) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h| := by
    rw [mul_assoc (Real.exp _), abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrα : r ^ s * r ^ (2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) +
        2 * (m : ℝ) * (σ - 2 * σ₁)) = r ^ α := (Real.rpow_add hr_pos _ _).symm
    linear_combination (Real.exp (-r ^ (2 * σ₁) * t) *
      |∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h|) * hrα
  rw [h1]
  exact hbd r hr t ht

private lemma kernelHat02_high_partial_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ s * |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0| ≤ C * Real.exp (-c * t) := by
  obtain ⟨C_star, hC_star⟩ := prop2_1_kernelHat02_zero hσ₁ hσ₁' hσ₂ hσ₂' j m
  let α := s + (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
  obtain ⟨c, hc, C, hC, hbd⟩ := poly_exp_high_bound (β := 2 * (σ - σ₁)) (α := α)
    (r₀ := epsStar σ σ₁ σ₂ / 2) (by linarith) (half_pos (epsStar_pos σ σ₁ σ₂)) (j + m) C_star
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
  rw [hC_star hr_pos t]
  have h1 : r ^ s * |Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
      r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
      ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h| =
      r ^ α * |Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h| := by
    rw [mul_assoc (Real.exp _), abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrα : r ^ s * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) = r ^ α :=
      (Real.rpow_add hr_pos _ _).symm
    linear_combination (Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
      |∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h|) * hrα
  rw [h1]
  exact hbd r hr t ht

private lemma kernelHat11_high_partial_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ s * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0| ≤ C * Real.exp (-c * t) := by
  obtain ⟨C_star, hC_star⟩ := prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' j m
  let α := s + (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
  obtain ⟨c, hc, C, hC, hbd⟩ := poly_exp_high_bound (β := 2 * (σ - σ₁)) (α := α)
    (r₀ := epsStar σ σ₁ σ₂ / 2) (by linarith) (half_pos (epsStar_pos σ σ₁ σ₂)) (j + m) C_star
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
  rw [hC_star hr_pos t]
  have h1 : r ^ s * |Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
      r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
      ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h| =
      r ^ α * |Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h| := by
    rw [mul_assoc (Real.exp _), abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrα : r ^ s * r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) =
        r ^ α := (Real.rpow_add hr_pos _ _).symm
    linear_combination (Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
      |∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h|) * hrα
  rw [h1]
  exact hbd r hr t ht

private lemma kernelHat12_high_partial_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
      r ^ s * |mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0| ≤ C * Real.exp (-c * t) := by
  obtain ⟨C_star, hC_star⟩ := prop2_1_kernelHat12_zero hσ₁.le hσ₁' hσ₂ hσ₂' j m
  let α := s + (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
  obtain ⟨c, hc, C, hC, hbd⟩ := poly_exp_high_bound (β := 2 * σ₁) (α := α)
    (r₀ := epsStar σ σ₁ σ₂ / 2) (by linarith) (half_pos (epsStar_pos σ σ₁ σ₂)) (j + m) C_star
  refine ⟨c, hc, C, hC, fun r hr t ht ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
  rw [hC_star hr_pos t]
  have h1 : r ^ s * |Real.exp (-r ^ (2 * σ₁) * t) *
      r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
      ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h| =
      r ^ α * |Real.exp (-r ^ (2 * σ₁) * t) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h| := by
    rw [mul_assoc (Real.exp _), abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrα : r ^ s * r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) =
        r ^ α := (Real.rpow_add hr_pos _ _).symm
    linear_combination (Real.exp (-r ^ (2 * σ₁) * t) *
      |∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h|) * hrα
  rw [h1]
  exact hbd r hr t ht

private lemma sum_antidiagonal_high_bound {σ σ₁ σ₂ : ℝ} (s : ℝ) (k : ℕ)
    (F : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ j m : ℕ, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |F j m r t| ≤ C * Real.exp (-c * t)) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d, F p.1 p.2 r t| ≤
        C * Real.exp (-c * t) := by
  let S := (Finset.range k).sigma fun d ↦ Finset.antidiagonal d
  have hS : ∀ idx ∈ S, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |F idx.2.1 idx.2.2 r t| ≤ C * Real.exp (-c * t) :=
    fun idx _ ↦ hF idx.2.1 idx.2.2
  obtain ⟨c, hc, C, hC, hsum_le⟩ := finset_sum_exp_combine S _ hS
  refine ⟨c, hc, C, hC, fun t ht r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
  calc r ^ s * |∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d, F p.1 p.2 r t|
      ≤ r ^ s * ∑ d ∈ Finset.range k, ∑ p ∈ Finset.antidiagonal d, |F p.1 p.2 r t| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun d _ ↦ Finset.abs_sum_le_sum_abs _ _))
          (Real.rpow_nonneg hr_pos.le s)
    _ = ∑ idx ∈ S, r ^ s * |F idx.2.1 idx.2.2 r t| := by
        dsimp only [S]
        rw [Finset.sum_sigma' (s := Finset.range k) (t := fun d ↦ Finset.antidiagonal d),
          Finset.mul_sum]
    _ ≤ C * Real.exp (-c * t) := hsum_le r hr t ht

/-- High-frequency exponential decay of $r^s |\mathcal{A}_0^k(t, r)|$ for $\sigma_1 > 0$,
$r \ge \varepsilon^* / 2$, and $t \ge 1$. -/
theorem lemma2_6_A0 {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |asympProfileA0 σ σ₁ σ₂ k t r| ≤ C * Real.exp (-c * t) := by
  have hterm : ∀ j m : ℕ, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |(1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) *
          (mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0)| ≤
          C * Real.exp (-c * t) := by
    intro j m
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := kernelHat01_high_partial_bound hσ₁ hσ₁' hσ₂ hσ₂' s j m
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂⟩ := kernelHat02_high_partial_bound hσ₁.le hσ₁' hσ₂ hσ₂' s j m
    let w : ℝ := 1 / ((j.factorial : ℝ) * (m.factorial : ℝ))
    have hw : 0 < w := by positivity
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, w * (C₁ + C₂), by positivity, fun r hr t ht ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
    have h1 : r ^ s * |mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0| ≤
        C₁ * Real.exp (-min c₁ c₂ * t) :=
      (hbd₁ r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂])) hC₁.le)
    have h2 : r ^ s * |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0| ≤
        C₂ * Real.exp (-min c₁ c₂ * t) :=
      (hbd₂ r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂])) hC₂.le)
    rw [abs_mul, abs_of_pos hw]
    calc r ^ s * (w * |mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0|)
        ≤ w * (r ^ s * (|mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0| +
            |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0|)) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg hr_pos.le s)) hw.le
      _ = w * (r ^ s * |mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0| +
            r ^ s * |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0|) := by rw [mul_add]
      _ ≤ w * ((C₁ + C₂) * Real.exp (-min c₁ c₂ * t)) :=
          mul_le_mul_of_nonneg_left (by linarith) hw.le
      _ = w * (C₁ + C₂) * Real.exp (-min c₁ c₂ * t) := by ring
  simpa only [asympProfileA0_def] using sum_antidiagonal_high_bound s k _ hterm

/-- High-frequency exponential decay of $r^s |\mathcal{A}_1^k(t, r)|$ for $\sigma_1 > 0$,
$r \ge \varepsilon^* / 2$, and $t \ge 1$. -/
theorem lemma2_6_A1 {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |asympProfileA1 σ σ₁ σ₂ k t r| ≤ C * Real.exp (-c * t) := by
  have hterm : ∀ j m : ℕ, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |(1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) *
          (mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0)| ≤
          C * Real.exp (-c * t) := by
    intro j m
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := kernelHat11_high_partial_bound hσ₁.le hσ₁' hσ₂ hσ₂' s j m
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂⟩ := kernelHat12_high_partial_bound hσ₁ hσ₁' hσ₂ hσ₂' s j m
    let w : ℝ := 1 / ((j.factorial : ℝ) * (m.factorial : ℝ))
    have hw : 0 < w := by positivity
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, w * (C₁ + C₂), by positivity, fun r hr t ht ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos (epsStar_pos σ σ₁ σ₂)) hr
    have h1 : r ^ s * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0| ≤
        C₁ * Real.exp (-min c₁ c₂ * t) :=
      (hbd₁ r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂])) hC₁.le)
    have h2 : r ^ s * |mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0| ≤
        C₂ * Real.exp (-min c₁ c₂ * t) :=
      (hbd₂ r hr t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂])) hC₂.le)
    rw [abs_mul, abs_of_pos hw]
    calc r ^ s * (w * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0 -
            mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0|)
        ≤ w * (r ^ s * (|mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0| +
            |mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0|)) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg hr_pos.le s)) hw.le
      _ = w * (r ^ s * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0| +
            r ^ s * |mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0|) := by rw [mul_add]
      _ ≤ w * ((C₁ + C₂) * Real.exp (-min c₁ c₂ * t)) :=
          mul_le_mul_of_nonneg_left (by linarith) hw.le
      _ = w * (C₁ + C₂) * Real.exp (-min c₁ c₂ * t) := by ring
  simpa only [asympProfileA1_def] using sum_antidiagonal_high_bound s k _ hterm

/-- High-frequency exponential decay of $r^s |\mathcal{B}_0^k(t, r)|$ for all
$0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $r \ge \varepsilon^* / 2$, and $t \ge 1$. -/
theorem lemma2_6_B0 {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |asympProfileB0 σ σ₁ σ₂ k t r| ≤ C * Real.exp (-c * t) := by
  have hterm : ∀ j m : ℕ, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |-(1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) *
          mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0| ≤
          C * Real.exp (-c * t) := by
    intro j m
    obtain ⟨c₂, hc₂, C₂, hC₂, hbd₂⟩ := kernelHat02_high_partial_bound hσ₁ hσ₁' hσ₂ hσ₂' s j m
    let w : ℝ := 1 / ((j.factorial : ℝ) * (m.factorial : ℝ))
    have hw : 0 < w := by positivity
    refine ⟨c₂, hc₂, w * C₂, by positivity, fun r hr t ht ↦ ?_⟩
    rw [abs_mul, abs_neg, abs_of_pos hw]
    calc r ^ s * (w * |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0|)
        = w * (r ^ s * |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0|) := by ring
      _ ≤ w * (C₂ * Real.exp (-c₂ * t)) := mul_le_mul_of_nonneg_left (hbd₂ r hr t ht) hw.le
      _ = w * C₂ * Real.exp (-c₂ * t) := by ring
  simpa only [asympProfileB0_def] using sum_antidiagonal_high_bound s k _ hterm

/-- High-frequency exponential decay of $r^s |\mathcal{B}_1^k(t, r)|$ for all
$0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $r \ge \varepsilon^* / 2$, and $t \ge 1$. -/
theorem lemma2_6_B1 {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (s : ℝ) (k : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |asympProfileB1 σ σ₁ σ₂ k t r| ≤ C * Real.exp (-c * t) := by
  have hterm : ∀ j m : ℕ, ∃ c > 0, ∃ C > 0,
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → ∀ t : ℝ, 1 ≤ t →
        r ^ s * |(1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) *
          mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0| ≤
          C * Real.exp (-c * t) := by
    intro j m
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := kernelHat11_high_partial_bound hσ₁ hσ₁' hσ₂ hσ₂' s j m
    let w : ℝ := 1 / ((j.factorial : ℝ) * (m.factorial : ℝ))
    have hw : 0 < w := by positivity
    refine ⟨c₁, hc₁, w * C₁, by positivity, fun r hr t ht ↦ ?_⟩
    rw [abs_mul, abs_of_pos hw]
    calc r ^ s * (w * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0|)
        = w * (r ^ s * |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0|) := by ring
      _ ≤ w * (C₁ * Real.exp (-c₁ * t)) := mul_le_mul_of_nonneg_left (hbd₁ r hr t ht) hw.le
      _ = w * C₁ * Real.exp (-c₁ * t) := by ring
  simpa only [asympProfileB1_def] using sum_antidiagonal_high_bound s k _ hterm

/-! ### Common Measurability and High-Frequency `L²` Norm Assembly Helpers -/

/-- Measurability of the radial low-frequency cutoff on $\mathbb{R}^n$. -/
theorem measurable_cutoffLow_norm {n : ℕ} (σ σ₁ σ₂ : ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ cutoffLow σ σ₁ σ₂ ‖ξ‖) :=
  ((continuous_cutoffLow σ σ₁ σ₂).comp continuous_norm).measurable

/-- Measurability of the radial high-frequency cutoff on $\mathbb{R}^n$. -/
theorem measurable_cutoffHigh_norm {n : ℕ} (σ σ₁ σ₂ : ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ cutoffHigh σ σ₁ σ₂ ‖ξ‖) :=
  ((continuous_cutoffHigh σ σ₁ σ₂).comp continuous_norm).measurable

private lemma measurable_polyExp_radial (β γ : ℝ) (M : ℕ) (C_star : ℕ → ℝ) (t : ℝ) :
    Measurable (fun r : ℝ ↦ Real.exp (-r ^ β * t) * r ^ γ *
      ∑ h ∈ Finset.range (M + 1), C_star h * (r ^ β * t) ^ h) :=
  ((Real.continuous_exp.measurable.comp ((measurable_id.pow_const β).neg.mul_const t)).mul
    (measurable_id.pow_const γ)).mul
    (Finset.measurable_sum _ fun h _ ↦
      measurable_const.mul (((measurable_id.pow_const β).mul_const t).pow_const h))

private lemma aestronglyMeasurable_of_eqOn_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Measurable g)
    (hfg : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → f ξ = g ξ) :
    AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hzero : volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact measure_singleton 0
  have hae : f =ᵐ[volume] g := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ξ hξ ↦ ?_) hzero
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hξ ⊢
    by_contra hne
    exact hξ (hfg ξ hne)
  exact hg.aestronglyMeasurable.congr hae.symm

/-- Almost-everywhere strong measurability of $\xi \mapsto \mathcal{A}_0^k(t, \|\xi\|)$ on
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem aestronglyMeasurable_asympProfileA0 {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume := by
  let S := (Finset.range k).sigma fun d ↦ Finset.antidiagonal d
  have hcoeff1 : ∀ idx : (d : ℕ) × ℕ × ℕ, ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r →
      mixedPartialAB idx.2.1 idx.2.2 (kernelHat01 σ σ₁ σ₂ t r) 0 0 =
        Real.exp (-r ^ (2 * σ₁) * t) *
          r ^ (2 * (σ - 2 * σ₁) + 2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) +
            2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h :=
    fun idx ↦ ⟨(prop2_1_kernelHat01_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2).choose,
      fun hr ↦ (prop2_1_kernelHat01_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2).choose_spec hr t⟩
  have hcoeff2 : ∀ idx : (d : ℕ) × ℕ × ℕ, ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r →
      mixedPartialAB idx.2.1 idx.2.2 (kernelHat02 σ σ₁ σ₂ t r) 0 0 =
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
          r ^ (2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1),
            C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h :=
    fun idx ↦ ⟨(prop2_1_kernelHat02_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2).choose,
      fun hr ↦ (prop2_1_kernelHat02_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2).choose_spec hr t⟩
  choose C1 hC1 using hcoeff1
  choose C2 hC2 using hcoeff2
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((∑ idx ∈ S, (1 / ((idx.2.1.factorial : ℝ) * (idx.2.2.factorial : ℝ))) *
      (Real.exp (-‖ξ‖ ^ (2 * σ₁) * t) *
        ‖ξ‖ ^ (2 * (σ - 2 * σ₁) + 2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) +
          2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1), C1 idx h * (‖ξ‖ ^ (2 * σ₁) * t) ^ h -
      Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
        ‖ξ‖ ^ (2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1),
          C2 idx h * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ h) : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_sum S fun idx _ ↦ measurable_const.mul
      (((measurable_polyExp_radial _ _ _ (C1 idx) t).comp continuous_norm.measurable).sub
        ((measurable_polyExp_radial _ _ _ (C2 idx) t).comp continuous_norm.measurable)))
  refine aestronglyMeasurable_of_eqOn_ne_zero hn hg fun ξ hξ ↦ ?_
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [asympProfileA0_def]; dsimp only [g, S]; congr 1
  rw [Finset.sum_sigma' (s := Finset.range k) (t := fun d ↦ Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hC1 idx hnorm, hC2 idx hnorm]

/-- Almost-everywhere strong measurability of $\xi \mapsto \mathcal{A}_1^k(t, \|\xi\|)$ on
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem aestronglyMeasurable_asympProfileA1 {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume := by
  let S := (Finset.range k).sigma fun d ↦ Finset.antidiagonal d
  choose C1 hC1 using fun idx : (d : ℕ) × ℕ × ℕ ↦
    prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2
  choose C2 hC2 using fun idx : (d : ℕ) × ℕ × ℕ ↦
    prop2_1_kernelHat12_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((∑ idx ∈ S, (1 / ((idx.2.1.factorial : ℝ) * (idx.2.2.factorial : ℝ))) *
      (Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
        ‖ξ‖ ^ (-2 * σ₁ + 2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1), C1 idx h * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ h -
      Real.exp (-‖ξ‖ ^ (2 * σ₁) * t) *
        ‖ξ‖ ^ (-2 * σ₁ + 2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1),
          C2 idx h * (‖ξ‖ ^ (2 * σ₁) * t) ^ h) : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_sum S fun idx _ ↦ measurable_const.mul
      (((measurable_polyExp_radial _ _ _ (C1 idx) t).comp continuous_norm.measurable).sub
        ((measurable_polyExp_radial _ _ _ (C2 idx) t).comp continuous_norm.measurable)))
  refine aestronglyMeasurable_of_eqOn_ne_zero hn hg fun ξ hξ ↦ ?_
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [asympProfileA1_def]; dsimp only [g, S]; congr 1
  rw [Finset.sum_sigma' (s := Finset.range k) (t := fun d ↦ Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hC1 idx hnorm t, hC2 idx hnorm t]

/-- Almost-everywhere strong measurability of $\xi \mapsto \mathcal{B}_0^k(t, \|\xi\|)$ on
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem aestronglyMeasurable_asympProfileB0 {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (asympProfileB0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume := by
  let S := (Finset.range k).sigma fun d ↦ Finset.antidiagonal d
  choose C2 hC2 using fun idx : (d : ℕ) × ℕ × ℕ ↦
    prop2_1_kernelHat02_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((∑ idx ∈ S, -(1 / ((idx.2.1.factorial : ℝ) * (idx.2.2.factorial : ℝ))) *
      (Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
        ‖ξ‖ ^ (2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1),
          C2 idx h * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ h) : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_sum S fun idx _ ↦ measurable_const.mul
      ((measurable_polyExp_radial _ _ _ (C2 idx) t).comp continuous_norm.measurable))
  refine aestronglyMeasurable_of_eqOn_ne_zero hn hg fun ξ hξ ↦ ?_
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [asympProfileB0_def]; dsimp only [g, S]; congr 1
  rw [Finset.sum_sigma' (s := Finset.range k) (t := fun d ↦ Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hC2 idx hnorm t]

/-- Almost-everywhere strong measurability of $\xi \mapsto \mathcal{B}_1^k(t, \|\xi\|)$ on
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem aestronglyMeasurable_asympProfileB1 {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (asympProfileB1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume := by
  let S := (Finset.range k).sigma fun d ↦ Finset.antidiagonal d
  choose C1 hC1 using fun idx : (d : ℕ) × ℕ × ℕ ↦
    prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' idx.2.1 idx.2.2
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((∑ idx ∈ S, (1 / ((idx.2.1.factorial : ℝ) * (idx.2.2.factorial : ℝ))) *
      (Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
        ‖ξ‖ ^ (-2 * σ₁ + 2 * (idx.2.1 : ℝ) * (σ₂ - σ₁) + 2 * (idx.2.2 : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (idx.2.1 + idx.2.2 + 1),
          C1 idx h * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ h) : ℝ) : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_sum S fun idx _ ↦ measurable_const.mul
      ((measurable_polyExp_radial _ _ _ (C1 idx) t).comp continuous_norm.measurable))
  refine aestronglyMeasurable_of_eqOn_ne_zero hn hg fun ξ hξ ↦ ?_
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [asympProfileB1_def]; dsimp only [g, S]; congr 1
  rw [Finset.sum_sigma' (s := Finset.range k) (t := fun d ↦ Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hC1 idx hnorm t]

/-- High-frequency exponential $L^2$ decay for any profile multiplier `P t r` satisfying an
$L^\infty$ exponential bound on $r \ge \varepsilon^* / 2$. -/
theorem eLpNorm_highFreq_profile_le {n : ℕ} {σ σ₁ σ₂ s₀ : ℝ}
    {P : ℝ → ℝ → ℝ}
    (hP_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (P t ‖ξ‖ : ℂ)) volume)
    (hP_bound : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s₀ * |P t r| ≤ C * Real.exp (-c * t)) :
    ∃ c > 0, ∃ C > 0, ∀ {s' : ℝ} (hs' : 0 ≤ s') (u : H^{s'}(EuclideanSpace ℝ (Fin n)))
      (t : ℝ), 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
        C * Real.exp (-c * t) * ‖u‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨c, hc, C, hC, hbd⟩ := hP_bound
  refine ⟨c, hc, C, hC, fun {s'} hs' u t ht ↦ ?_⟩
  let u₀ : H^{0}(E) := BesselPotentialSpace.inclusion hs' u
  let fu : Lp ℂ 2 (volume : Measure E) := 𝓕 u₀.toLp
  have hm_rpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s₀ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s₀)
  have hm_chi : Measurable (fun ξ : E ↦ (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_cutoffHigh_norm σ σ₁ σ₂)
  have haes : AEStronglyMeasurable (fun ξ : E ↦
      ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) * (fu ξ) * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) volume :=
    (((hm_rpow.aestronglyMeasurable.mul (hP_meas t)).mul (Lp.aestronglyMeasurable fu)).mul
      hm_chi.aestronglyMeasurable)
  have hpw : ∀ ξ : E, ‖((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) * (fu ξ) *
      (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)‖ ≤ C * Real.exp (-c * t) * ‖fu ξ‖ := by
    intro ξ
    by_cases hlow : ‖ξ‖ ≤ epsStar σ σ₁ σ₂ / 2
    · rw [cutoffHigh_eq_zero_of_le σ σ₁ σ₂ (norm_nonneg ξ) hlow, Complex.ofReal_zero, mul_zero,
        norm_zero]
      positivity
    · push Not at hlow
      have hhi : epsStar σ σ₁ σ₂ / 2 ≤ ‖ξ‖ := le_of_lt hlow
      have hchi : ‖(cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (cutoffHigh_nonneg σ σ₁ σ₂ ‖ξ‖)]
        exact cutoffHigh_le_one σ σ₁ σ₂ ‖ξ‖
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s₀)]
      calc ‖ξ‖ ^ s₀ * |P t ‖ξ‖| * ‖fu ξ‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
          ≤ ‖ξ‖ ^ s₀ * |P t ‖ξ‖| * ‖fu ξ‖ * 1 := by
            gcongr; simpa [Complex.norm_real] using hchi
        _ = (‖ξ‖ ^ s₀ * |P t ‖ξ‖|) * ‖fu ξ‖ := by ring
        _ ≤ (C * Real.exp (-c * t)) * ‖fu ξ‖ :=
            mul_le_mul_of_nonneg_right (hbd t ht ‖ξ‖ hhi) (norm_nonneg _)
  have hdom : MemLp ((C * Real.exp (-c * t)) • fun ξ : E ↦ ‖fu ξ‖) 2 volume :=
    (Lp.memLp fu).norm.const_smul (C * Real.exp (-c * t))
  have hmem : MemLp (fun ξ : E ↦ ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) * (fu ξ) *
      (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume :=
    hdom.mono' haes (Filter.Eventually.of_forall fun ξ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hpw ξ)
  refine ⟨hmem, ?_⟩
  have heLp_le : eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) * (fu ξ) *
      (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ≤
      ENNReal.ofReal (C * Real.exp (-c * t) * ‖u‖) := by
    have hK : 0 ≤ C * Real.exp (-c * t) := by positivity
    calc eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s₀ : ℝ) : ℂ) * (P t ‖ξ‖ : ℂ) * (fu ξ) *
            (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume
        ≤ eLpNorm ((C * Real.exp (-c * t)) • fun ξ : E ↦ ‖fu ξ‖) 2 volume := by
          refine eLpNorm_mono_real haes fun ξ ↦ ?_
          simpa only [Pi.smul_apply, smul_eq_mul] using hpw ξ
      _ = ENNReal.ofReal (C * Real.exp (-c * t)) * eLpNorm fu 2 volume := by
          rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable fu),
            Real.eNorm_eq_ofReal hK]
      _ = ENNReal.ofReal (C * Real.exp (-c * t)) * ENNReal.ofReal ‖u₀‖ := by
          rw [← Lp.eNorm_def, ← ofReal_norm, BesselPotentialSpace.norm_fourier_toLp_eq]
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) * ENNReal.ofReal ‖u‖ := by
          gcongr
          exact BesselPotentialSpace.norm_inclusion_apply_le hs' u
      _ = ENNReal.ofReal (C * Real.exp (-c * t) * ‖u‖) :=
          (ENNReal.ofReal_mul hK).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (norm_nonneg u)))

end

end

end Papers.arxiv_2409_04287
