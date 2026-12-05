module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.TimeWindow

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Chung Rate Lemmas and Local Rate Exponents (`arXiv:2405.16954`)

This module formalizes the generalized Chung rate lemmas (including `∀ k ≥ k₀` shifted
forms) and local convergence rate exponent maps `ratePhi`, `ratePsi`, `polyRatePhi`, and
`polyRatePsi` from Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in
the nonconvex setting: A time window-based analysis*, `arXiv:2405.16954` (2024).

## Main declarations

* `Papers.arxiv_2405_16954.generalized_chung_rate_harmonic`,
  `Papers.arxiv_2405_16954.generalized_chung_rate_harmonic_eventually`,
  `Papers.arxiv_2405_16954.generalized_chung_rate_harmonic_isBigO`:
  generalized Chung contraction-perturbation bounds in the harmonic regime (`s = 1`).
* `Papers.arxiv_2405_16954.generalized_chung_rate_subharmonic`,
  `Papers.arxiv_2405_16954.generalized_chung_rate_subharmonic_eventually`,
  `Papers.arxiv_2405_16954.generalized_chung_rate_subharmonic_isBigO`:
  generalized Chung contraction-perturbation bounds in the subharmonic regime (`0 < s < 1`).
* `Papers.arxiv_2405_16954.ratePhi`, `Papers.arxiv_2405_16954.ratePsi`,
  `Papers.arxiv_2405_16954.polyRatePhi`, `Papers.arxiv_2405_16954.polyRatePsi`:
  local rate exponents guarded at `θ = 1 / 2`.

## Source correspondence

* `\label{lem:generalized-Chung}` (`sgdm.tex`, lines 1480–1486):
  `generalized_chung_rate_harmonic`, `generalized_chung_rate_harmonic_isBigO`,
  `generalized_chung_rate_subharmonic`, `generalized_chung_rate_subharmonic_isBigO`.
* `\label{thm:convergence-rate}` (`sgdm.tex`, line 849):
  `ratePhi`, `ratePsi`.
* `\label{coro:local-rate}` (`sgdm.tex`, line 869):
  `polyRatePhi`, `polyRatePsi`.

## Formalization Notes

None. At `θ = 1 / 2`, `ratePhi`, `ratePsi`, `polyRatePhi`, and `polyRatePsi` explicitly guard
`2 * θ - 1 = 0` so that the minimum takes the intended limiting values `r - 1 / 2`, `2 * r`,
`3 / 2 * γ - 1`, and `2 * γ - 1`.
-/

public section

noncomputable section

open Asymptotics Filter ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2405_16954

/-! ### Generalized Chung rate lemmas -/

private lemma generalized_chung_rate_aux {y a : ℕ → ℝ} (hy : ∀ k ≥ 1, 0 ≤ y k)
    {β p q r μ : ℝ} (hβ : 0 ≤ β) (hp : 0 < p) (hμ : 0 < μ)
    (ha_pos : ∀ k : ℕ, 0 < a k) (ha_zero : Tendsto a atTop (𝓝 0)) (ha_ns : ¬ Summable a)
    (hrec : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * a (k - 1)) * y k + p * ((k : ℝ) + β) ^ (-r) * a (k - 1))
    (hlim : Tendsto (fun k : ℕ ↦
      ((1 + (((k + 1 : ℕ) : ℝ) + β)⁻¹) ^ r * (1 - q * a k) - 1) / a k) atTop (𝓝 (-μ))) :
    ∀ ε > 0, ∀ᶠ k in atTop, y k ≤ (p / μ + ε) * ((k : ℝ) + β) ^ (-r) := by
  let γ : ℝ := β + 1
  have hγ : 0 < γ := by linarith
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ)⁻¹
  have hx_eq : ∀ k : ℕ, x k = (((k + 1 : ℕ) : ℝ) + β)⁻¹ := fun k ↦ by
    dsimp [x, γ]
    push_cast
    ring_nf
  have hx_pos : ∀ k : ℕ, 0 < x k := fun k ↦ inv_pos.mpr (by positivity)
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + γ) atTop atTop :=
    tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have hx_zero : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have h1x_lim : Tendsto (fun k : ℕ ↦ (1 + x k) ^ r) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ r) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
      exact continuousAt_const.add continuousAt_id
    have hc_lim : Tendsto (fun t : ℝ ↦ (1 + t) ^ r) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    exact hc_lim.comp hx_zero
  let C : ℝ := p / μ
  let v : ℕ → ℝ := fun k ↦ ((k : ℝ) + γ) ^ r * y (k + 1)
  have hv_nn : ∀ k : ℕ, 0 ≤ v k := fun k ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) r) (hy (k + 1) (Nat.le_add_left 1 k))
  let w : ℕ → ℝ := fun k ↦ max (v k - C) 0
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ le_max_right _ _
  let φ : ℕ → ℝ := fun k ↦ (1 + x k) ^ r * (1 - q * a k)
  have hφ_lim : Tendsto (fun k : ℕ ↦ (φ k - 1) / a k) atTop (𝓝 (-μ)) := by
    refine hlim.congr fun k ↦ ?_
    dsimp [φ]
    rw [hx_eq k]
  let α : ℕ → ℝ := fun k ↦ (μ / 2) * a k
  have hα_nn : ∀ k : ℕ, 0 ≤ α k := fun k ↦ mul_nonneg (half_pos hμ).le (ha_pos k).le
  have hα_ns : ¬ Summable α := by
    intro hs
    apply ha_ns
    exact (hs.mul_left (μ / 2)⁻¹).congr fun k ↦ inv_mul_cancel_left₀ (half_pos hμ).ne' (a k)
  have hα_le : ∀ᶠ k in atTop, α k ≤ 1 := by
    have hlim0 : Tendsto α atTop (𝓝 0) := by
      simpa [α] using ha_zero.const_mul (μ / 2)
    filter_upwards [hlim0.eventually (gt_mem_nhds zero_lt_one)] with k hk using hk.le
  let ψ : ℕ → ℝ := fun k ↦ ((φ k - 1) / a k) * C + p * (1 + x k) ^ r
  have hψ_lim : Tendsto ψ atTop (𝓝 0) := by
    have hmul := hφ_lim.mul_const C
    have hadd := hmul.add (h1x_lim.const_mul p)
    have hzero : (-μ) * C + p * 1 = 0 := by
      dsimp [C]
      field_simp [hμ.ne']
      ring
    rw [hzero] at hadd
    exact hadd
  let β' : ℕ → ℝ := fun k ↦ (2 / μ) * |ψ k|
  have hβ'_lim : Tendsto β' atTop (𝓝 0) := by
    simpa [β'] using hψ_lim.abs.const_mul (2 / μ)
  have hqa_ev : ∀ᶠ k in atTop, q * a k ≤ 1 := by
    have hlim0 : Tendsto (fun k ↦ q * a k) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul q
    filter_upwards [hlim0.eventually (gt_mem_nhds zero_lt_one)] with k hk using hk.le
  have hφ_ev : ∀ᶠ k in atTop, (φ k - 1) / a k ≤ -(μ / 2) := by
    have hlt : -μ < -(μ / 2) := by linarith
    filter_upwards [hφ_lim.eventually (gt_mem_nhds hlt)] with k hk using hk.le
  have hw_rec : ∀ᶠ k in atTop, w (k + 1) ≤ (1 - α k) * w k + α k * β' k + 0 := by
    filter_upwards [hα_le, hqa_ev, hφ_ev] with k hαk hqak hφk
    have h1α : 0 ≤ 1 - α k := sub_nonneg.mpr hαk
    have h1q : 0 ≤ 1 - q * a k := sub_nonneg.mpr hqak
    have hφ_nn : 0 ≤ φ k := mul_nonneg (Real.rpow_nonneg (by positivity) r) h1q
    have hφ_le : φ k ≤ 1 - α k := by
      have hm := mul_le_mul_of_nonneg_right hφk (ha_pos k).le
      rw [div_mul_cancel₀ _ (ha_pos k).ne'] at hm
      dsimp [α]
      linarith
    have hkg_pos : 0 < (k : ℝ) + γ := by positivity
    have hk1g_pos : 0 < ((k + 1 : ℕ) : ℝ) + γ := by positivity
    have hsplit : ((k + 1 : ℕ) : ℝ) + γ = ((k : ℝ) + γ) * (1 + x k) := by
      dsimp [x]
      push_cast
      field_simp [hkg_pos.ne']
      ring
    have hratio : (((k + 1 : ℕ) : ℝ) + γ) ^ r = ((k : ℝ) + γ) ^ r * (1 + x k) ^ r := by
      rw [hsplit, Real.mul_rpow hkg_pos.le (by positivity)]
    have hk1_ge : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hrec_k := hrec (k + 1) hk1_ge
    simp only [Nat.add_sub_cancel] at hrec_k
    have hstep := mul_le_mul_of_nonneg_left hrec_k (Real.rpow_nonneg hk1g_pos.le r)
    have hcast_eq : ((k + 1 : ℕ) : ℝ) + β = (k : ℝ) + γ := by
      dsimp [γ]
      push_cast
      ring
    have hterm1 : (((k + 1 : ℕ) : ℝ) + γ) ^ r * ((1 - q * a k) * y (k + 1)) =
        φ k * v k := by
      rw [hratio]
      dsimp [φ, v]
      ring
    have hterm2 :
        (((k + 1 : ℕ) : ℝ) + γ) ^ r * (p * (((k + 1 : ℕ) : ℝ) + β) ^ (-r) * a k) =
          p * (1 + x k) ^ r * a k := by
      rw [hratio, hcast_eq, Real.rpow_neg hkg_pos.le]
      have hr_ne : (((k : ℝ) + γ) ^ r) ≠ 0 := (Real.rpow_pos_of_pos hkg_pos r).ne'
      field_simp [hr_ne]
    have hv_step : v (k + 1) ≤ φ k * v k + p * (1 + x k) ^ r * a k := by
      dsimp [v]
      calc
        ((↑(k + 1) : ℝ) + γ) ^ r * y (k + 1 + 1)
          ≤ ((↑(k + 1) : ℝ) + γ) ^ r *
              ((1 - q * a k) * y (k + 1) + p * ((↑(k + 1) : ℝ) + β) ^ (-r) * a k) := hstep
        _ = φ k * v k + p * (1 + x k) ^ r * a k := by rw [mul_add, hterm1, hterm2]
    have hvw : v k ≤ C + w k := by
      have : v k - C ≤ w k := le_max_left _ _
      linarith
    have hsub_C : v (k + 1) - C ≤ (1 - α k) * w k + α k * β' k := by
      have h1 : φ k * v k ≤ φ k * (C + w k) := mul_le_mul_of_nonneg_left hvw hφ_nn
      have h2 : φ k * w k ≤ (1 - α k) * w k := mul_le_mul_of_nonneg_right hφ_le (hw_nn k)
      have h3 : (φ k - 1) * C + p * (1 + x k) ^ r * a k = a k * ψ k := by
        dsimp [ψ]
        field_simp [(ha_pos k).ne']
      have h4 : a k * ψ k ≤ α k * β' k := by
        have hψ_le : ψ k ≤ |ψ k| := le_abs_self _
        calc
          a k * ψ k ≤ a k * |ψ k| := mul_le_mul_of_nonneg_left hψ_le (ha_pos k).le
          _ = α k * β' k := by
              dsimp [α, β']
              field_simp [hμ.ne']
      linarith
    have hβ'_nn : 0 ≤ β' k := by dsimp [β']; positivity
    exact max_le (by linarith) (add_nonneg (add_nonneg (mul_nonneg h1α (hw_nn k))
      (mul_nonneg (hα_nn k) hβ'_nn)) le_rfl)
  have hw_zero : Tendsto w atTop (𝓝 0) :=
    tendsto_zero_of_contraction_perturbation hw_nn hα_nn (fun _ ↦ le_rfl)
      hα_ns hα_le hβ'_lim summable_zero hw_rec
  intro ε hε
  have hw_ev : ∀ᶠ k in atTop, w k < ε := hw_zero.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw_ev
  refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmN : N ≤ m := by omega
  have hwm : w m < ε := hN m hmN
  have hvm : v m ≤ C + ε := by
    have : v m - C ≤ w m := le_max_left _ _
    linarith
  have hcast : ((m + 1 : ℕ) : ℝ) + β = (m : ℝ) + γ := by
    dsimp [γ]
    push_cast
    ring
  rw [hcast, Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + γ)]
  have hm_rpow_pos : 0 < ((m : ℝ) + γ) ^ r := Real.rpow_pos_of_pos (by positivity) r
  have hmul := mul_le_mul_of_nonneg_right hvm (inv_nonneg.mpr hm_rpow_pos.le)
  dsimp [v] at hmul
  rw [mul_comm (((m : ℝ) + γ) ^ r) (y (m + 1)), mul_assoc, mul_inv_cancel₀ hm_rpow_pos.ne',
    mul_one] at hmul
  exact hmul.trans_eq (by ring)

private lemma isBigO_of_eventually_le_const_mul {y g : ℕ → ℝ} (C : ℝ) (hy : ∀ᶠ k in atTop, 0 ≤ y k)
    (hg : ∀ᶠ k in atTop, 0 ≤ g k) (hbound : ∀ ε > 0, ∀ᶠ k in atTop, y k ≤ (C + ε) * g k) :
    y =O[atTop] g := by
  refine Asymptotics.isBigO_iff.mpr ⟨C + 1, ?_⟩
  filter_upwards [hy, hg, hbound 1 zero_lt_one] with k hyk hgk hle
  rw [Real.norm_of_nonneg hyk, Real.norm_of_nonneg hgk]
  exact hle

/-- Generalized Chung rate lemma in the harmonic regime (`s = 1`, `t < q + 1`): if `y k ≥ 0`
for `k ≥ 1`, `0 ≤ β`, `0 < p`, `t < q + 1`, and
`y (k + 1) ≤ (1 - q * (k + β) ^ (-1)) * y k + p * (k + β) ^ (-t)` for all `k ≥ 1`, then for
every `ε > 0`, eventually `y k ≤ (p / (q + 1 - t) + ε) * (k + β) ^ (1 - t)`. -/
theorem generalized_chung_rate_harmonic {y : ℕ → ℝ} (hy : ∀ k ≥ 1, 0 ≤ y k)
    {β p q t : ℝ} (hβ : 0 ≤ β) (hp : 0 < p) (htq : t < q + 1)
    (hrec : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-1 : ℝ)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    ∀ ε > 0, ∀ᶠ k in atTop, y k ≤ (p / (q + 1 - t) + ε) * ((k : ℝ) + β) ^ (1 - t) := by
  let r : ℝ := t - 1
  let μ : ℝ := q + 1 - t
  have hμ : 0 < μ := sub_pos.mpr htq
  let γ : ℝ := β + 1
  have hγ : 0 < γ := by linarith
  let a : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) + β)⁻¹
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ inv_pos.mpr (by positivity)
  have htop : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + β) atTop atTop := by
    have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + β) = fun k : ℕ ↦ (k : ℝ) + γ := by
      ext k; dsimp [γ]; push_cast; ring
    rw [heq]
    exact tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have ha_zero : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have ha_ns : ¬ Summable a := by
    have heq : a = polyStepSize 1 γ 1 := by
      ext k
      rw [polyStepSize_apply, Real.rpow_one, one_div]
      dsimp [a, γ]
      push_cast
      ring_nf
    rw [heq]
    exact (isRobbinsMonroStepSize_polyStepSize_one one_pos hγ).not_summable
  have hrec' : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * a (k - 1)) * y k + p * ((k : ℝ) + β) ^ (-r) * a (k - 1) := by
    intro k hk
    have hka : a (k - 1) = ((k : ℝ) + β)⁻¹ := by
      dsimp [a]
      rw [Nat.sub_add_cancel hk]
    have hkb_pos : 0 < (k : ℝ) + β := by positivity
    have h1 : ((k : ℝ) + β) ^ (-1 : ℝ) = a (k - 1) := by
      rw [hka, Real.rpow_neg_one]
    have h2 : ((k : ℝ) + β) ^ (-t) = ((k : ℝ) + β) ^ (-r) * a (k - 1) := by
      rw [hka, ← Real.rpow_neg_one, ← Real.rpow_add hkb_pos]
      congr 1
      dsimp [r]
      ring
    rw [mul_assoc p, ← h2, ← h1]
    exact hrec k hk
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r * (1 - q * x)) (r - q) 0 := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r) r 0 := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using ha.rpow_const (p := r) (Or.inl (by norm_num))
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - q * x) (-q) 0 := by
      have hm : HasDerivAt (fun x : ℝ ↦ q * x) (q * 1) 0 := (hasDerivAt_id 0).const_mul q
      simpa using hm.const_sub 1
    convert hd1.fun_mul hd2 using 1
    simp [sub_eq_add_neg]
  have ha_nhds : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_zero, Eventually.of_forall ha_pos⟩
  have hlim : Tendsto (fun k : ℕ ↦
      ((1 + (((k + 1 : ℕ) : ℝ) + β)⁻¹) ^ r * (1 - q * a k) - 1) / a k) atTop (𝓝 (-μ)) := by
    have hcomp := hderiv.tendsto_slope_zero_right.comp ha_nhds
    have heq_lim : r - q = -μ := by dsimp [r, μ]; ring
    rw [heq_lim] at hcomp
    refine hcomp.congr fun k ↦ ?_
    simp [a, smul_eq_mul, div_eq_inv_mul]
  have haux := generalized_chung_rate_aux hy hβ hp hμ ha_pos ha_zero ha_ns hrec' hlim
  simpa [r, μ, neg_sub] using haux

/-- Big-O form of the generalized Chung rate lemma in the harmonic regime (`s = 1`, `t < q + 1`). -/
theorem generalized_chung_rate_harmonic_isBigO {y : ℕ → ℝ} (hy : ∀ k ≥ 1, 0 ≤ y k)
    {β p q t : ℝ} (hβ : 0 ≤ β) (hp : 0 < p) (htq : t < q + 1)
    (hrec : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-1 : ℝ)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    y =O[atTop] fun k : ℕ ↦ ((k : ℝ) + β) ^ (1 - t) :=
  isBigO_of_eventually_le_const_mul (p / (q + 1 - t))
    (eventually_ge_atTop 1 |>.mono fun k hk ↦ hy k hk)
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (by positivity) (1 - t))
    (generalized_chung_rate_harmonic hy hβ hp htq hrec)

/-- Shifted (`∀ k ≥ k₀`) generalized Chung rate lemma in the harmonic regime (`s = 1`,
`t < q + 1`), yielding `y =O[atTop] fun k ↦ ((k : ℝ) + β) ^ (1 - t)`. -/
theorem generalized_chung_rate_harmonic_eventually {y : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hy : ∀ k ≥ k₀, 0 ≤ y k) {β p q t : ℝ} (hβ : 0 ≤ β) (hp : 0 < p) (htq : t < q + 1)
    (hrec : ∀ k ≥ k₀,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-1 : ℝ)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    y =O[atTop] fun k : ℕ ↦ ((k : ℝ) + β) ^ (1 - t) := by
  let s : ℕ := k₀ - 1
  let y' : ℕ → ℝ := fun k ↦ y (k + s)
  let β' : ℝ := β + (s : ℝ)
  have hβ' : 0 ≤ β' := by positivity
  have hy' : ∀ k ≥ 1, 0 ≤ y' k := fun k hk ↦ hy (k + s) (by omega)
  have hrec' : ∀ k ≥ 1,
      y' (k + 1) ≤ (1 - q * ((k : ℝ) + β') ^ (-1 : ℝ)) * y' k + p * ((k : ℝ) + β') ^ (-t) := by
    intro k hk
    have hadd : ((k : ℝ) + β') = ((k + s : ℕ) : ℝ) + β := by
      dsimp [β']
      push_cast
      ring
    have hsub := hrec (k + s) (by omega)
    rw [show k + s + 1 = k + 1 + s by omega] at hsub
    simpa only [y', hadd] using hsub
  refine isBigO_of_eventually_le_const_mul (p / (q + 1 - t))
    (eventually_ge_atTop k₀ |>.mono fun k hk ↦ hy k hk)
    (eventually_ge_atTop 1 |>.mono fun k _ ↦ Real.rpow_nonneg (by positivity) (1 - t))
    fun ε hε ↦ ?_
  have hshift := generalized_chung_rate_harmonic hy' hβ' hp htq hrec' ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hshift
  refine eventually_atTop.mpr ⟨max N 1 + s, fun k hk ↦ ?_⟩
  have hm := hN (k - s) (by omega)
  have hks : k - s + s = k := Nat.sub_add_cancel (by omega)
  have hcast : (((k - s : ℕ) : ℝ) + β') = (k : ℝ) + β := by
    dsimp [β']
    rw [Nat.cast_sub (by omega)]
    ring
  simpa only [y', hks, hcast] using hm

/-- Generalized Chung rate lemma in the subharmonic regime (`0 < s < 1`): if `y k ≥ 0` for
`k ≥ 1`, `0 ≤ β`, `0 < s < 1`, `0 < p`, `0 < q`, and
`y (k + 1) ≤ (1 - q * (k + β) ^ (-s)) * y k + p * (k + β) ^ (-t)` for all `k ≥ 1`, then for
every `ε > 0`, eventually `y k ≤ (p / q + ε) * (k + β) ^ (s - t)`. -/
theorem generalized_chung_rate_subharmonic {y : ℕ → ℝ} (hy : ∀ k ≥ 1, 0 ≤ y k)
    {β s t p q : ℝ} (hβ : 0 ≤ β) (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 0 < p) (hq : 0 < q)
    (hrec : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-s)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    ∀ ε > 0, ∀ᶠ k in atTop, y k ≤ (p / q + ε) * ((k : ℝ) + β) ^ (s - t) := by
  let r : ℝ := t - s
  let γ : ℝ := β + 1
  have hγ : 0 < γ := by linarith
  let x : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) + β)⁻¹
  let a : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) + β) ^ (-s)
  have hx_pos : ∀ k : ℕ, 0 < x k := fun k ↦ inv_pos.mpr (by positivity)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ Real.rpow_pos_of_pos (by positivity) (-s)
  have htop : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + β) atTop atTop := by
    have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + β) = fun k : ℕ ↦ (k : ℝ) + γ := by
      ext k; dsimp [γ]; push_cast; ring
    rw [heq]
    exact tendsto_atTop_add_const_right atTop γ tendsto_natCast_atTop_atTop
  have hx_zero : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have ha_zero : Tendsto a atTop (𝓝 0) := (tendsto_rpow_neg_atTop hs0).comp htop
  have ha_ns : ¬ Summable a := by
    have heq : a = polyStepSize 1 γ s := by
      ext k
      dsimp [a, γ]
      rw [polyStepSize_apply, Real.rpow_neg (by positivity), one_div]
      push_cast
      ring_nf
    rw [heq, summable_polyStepSize_iff one_pos hγ]
    linarith
  have hrec' : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * a (k - 1)) * y k + p * ((k : ℝ) + β) ^ (-r) * a (k - 1) := by
    intro k hk
    have hka : a (k - 1) = ((k : ℝ) + β) ^ (-s) := by
      dsimp [a]
      rw [Nat.sub_add_cancel hk]
    have hkb_pos : 0 < (k : ℝ) + β := by positivity
    have h2 : ((k : ℝ) + β) ^ (-t) = ((k : ℝ) + β) ^ (-r) * a (k - 1) := by
      rw [hka, ← Real.rpow_add hkb_pos]
      congr 1
      dsimp [r]
      ring
    rw [mul_assoc p, ← h2, hka]
    exact hrec k hk
  have hderiv : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) r 0 := by
    have ha : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using ha.rpow_const (p := r) (Or.inl (by norm_num))
  have hx_nhds : Tendsto x atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_zero, Eventually.of_forall hx_pos⟩
  have hslope : Tendsto (fun k : ℕ ↦ ((1 + x k) ^ r - 1) / x k) atTop (𝓝 r) := by
    have hcomp := hderiv.tendsto_slope_zero_right.comp hx_nhds
    refine hcomp.congr fun k ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hxa : Tendsto (fun k : ℕ ↦ x k / a k) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + β) ^ (-(1 - s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h1s).comp htop
    refine hrpow.congr fun k ↦ ?_
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) + β := by positivity
    dsimp [x, a]
    rw [show -(1 - s) = -1 - (-s) by ring, Real.rpow_sub hk_pos, Real.rpow_neg_one]
  have h1x_lim : Tendsto (fun k : ℕ ↦ (1 + x k) ^ r) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℝ ↦ (1 + u) ^ r) 0 := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))
      exact continuousAt_const.add continuousAt_id
    have hc_lim : Tendsto (fun u : ℝ ↦ (1 + u) ^ r) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    exact hc_lim.comp hx_zero
  have hlim : Tendsto (fun k : ℕ ↦
      ((1 + (((k + 1 : ℕ) : ℝ) + β)⁻¹) ^ r * (1 - q * a k) - 1) / a k) atTop (𝓝 (-q)) := by
    have hcomb : Tendsto (fun k : ℕ ↦
        (((1 + x k) ^ r - 1) / x k) * (x k / a k) - q * (1 + x k) ^ r) atTop (𝓝 (r * 0 - q * 1)) :=
      (hslope.mul hxa).sub (h1x_lim.const_mul q)
    rw [mul_zero, mul_one, zero_sub] at hcomb
    refine hcomb.congr fun k ↦ ?_
    dsimp [x]
    field_simp [(hx_pos k).ne', (ha_pos k).ne']
    ring
  have haux := generalized_chung_rate_aux hy hβ hp hq ha_pos ha_zero ha_ns hrec' hlim
  simpa [r, neg_sub] using haux

/-- Big-O form of the generalized Chung rate lemma in the subharmonic regime (`0 < s < 1`). -/
theorem generalized_chung_rate_subharmonic_isBigO {y : ℕ → ℝ} (hy : ∀ k ≥ 1, 0 ≤ y k)
    {β s t p q : ℝ} (hβ : 0 ≤ β) (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 0 < p) (hq : 0 < q)
    (hrec : ∀ k ≥ 1,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-s)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    y =O[atTop] fun k : ℕ ↦ ((k : ℝ) + β) ^ (s - t) :=
  isBigO_of_eventually_le_const_mul (p / q)
    (eventually_ge_atTop 1 |>.mono fun k hk ↦ hy k hk)
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (by positivity) (s - t))
    (generalized_chung_rate_subharmonic hy hβ hs0 hs1 hp hq hrec)

/-- Shifted (`∀ k ≥ k₀`) generalized Chung rate lemma in the subharmonic regime (`0 < s < 1`),
yielding `y =O[atTop] fun k ↦ ((k : ℝ) + β) ^ (s - t)`. -/
theorem generalized_chung_rate_subharmonic_eventually {y : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hy : ∀ k ≥ k₀, 0 ≤ y k) {β s t p q : ℝ} (hβ : 0 ≤ β) (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 0 < p) (hq : 0 < q)
    (hrec : ∀ k ≥ k₀,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + β) ^ (-s)) * y k + p * ((k : ℝ) + β) ^ (-t)) :
    y =O[atTop] fun k : ℕ ↦ ((k : ℝ) + β) ^ (s - t) := by
  let s₀ : ℕ := k₀ - 1
  let y' : ℕ → ℝ := fun k ↦ y (k + s₀)
  let β' : ℝ := β + (s₀ : ℝ)
  have hβ' : 0 ≤ β' := by positivity
  have hy' : ∀ k ≥ 1, 0 ≤ y' k := fun k hk ↦ hy (k + s₀) (by omega)
  have hrec' : ∀ k ≥ 1,
      y' (k + 1) ≤ (1 - q * ((k : ℝ) + β') ^ (-s)) * y' k + p * ((k : ℝ) + β') ^ (-t) := by
    intro k hk
    have hadd : ((k : ℝ) + β') = ((k + s₀ : ℕ) : ℝ) + β := by
      dsimp [β']
      push_cast
      ring
    have hsub := hrec (k + s₀) (by omega)
    rw [show k + s₀ + 1 = k + 1 + s₀ by omega] at hsub
    simpa only [y', hadd] using hsub
  refine isBigO_of_eventually_le_const_mul (p / q)
    (eventually_ge_atTop k₀ |>.mono fun k hk ↦ hy k hk)
    (eventually_ge_atTop 1 |>.mono fun k _ ↦ Real.rpow_nonneg (by positivity) (s - t))
    fun ε hε ↦ ?_
  have hshift := generalized_chung_rate_subharmonic hy' hβ' hs0 hs1 hp hq hrec' ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hshift
  refine eventually_atTop.mpr ⟨max N 1 + s₀, fun k hk ↦ ?_⟩
  have hm := hN (k - s₀) (by omega)
  have hks : k - s₀ + s₀ = k := Nat.sub_add_cancel (by omega)
  have hcast : (((k - s₀ : ℕ) : ℝ) + β') = (k : ℝ) + β := by
    dsimp [β']
    rw [Nat.cast_sub (by omega)]
    ring
  simpa only [y', hks, hcast] using hm

/-! ### Local rate exponents (`ratePhi`, `ratePsi`, `polyRatePhi`, `polyRatePsi`) -/

/-- General time-clock iterate rate exponent `φ(θ) = min(r - 1/2, (1 - θ)/(2θ - 1))`, guarded at
`θ = 1 / 2` to evaluate to `r - 1 / 2`. -/
def ratePhi (r θ : ℝ) : ℝ :=
  if θ = 1 / 2 then r - 1 / 2 else min (r - 1 / 2) ((1 - θ) / (2 * θ - 1))

/-- General time-clock function/gradient-squared rate exponent
`ψ(θ) = min(2 * r, 1 / (2θ - 1))`, guarded at `θ = 1 / 2` to evaluate to `2 * r`. -/
def ratePsi (r θ : ℝ) : ℝ :=
  if θ = 1 / 2 then 2 * r else min (2 * r) (1 / (2 * θ - 1))

/-- Polynomial step-size iterate rate exponent `Φ(γ, θ) = min(3/2 * γ - 1, (1-γ)(1-θ)/(2θ-1))`,
guarded at `θ = 1 / 2`. -/
def polyRatePhi (γ θ : ℝ) : ℝ :=
  if θ = 1 / 2 then 3 / 2 * γ - 1 else min (3 / 2 * γ - 1) ((1 - γ) * (1 - θ) / (2 * θ - 1))

/-- Polynomial step-size function/gradient-squared rate exponent
`Ψ(γ, θ) = min(2 * γ - 1, (1 - γ) / (2θ - 1))`, guarded at `θ = 1 / 2`. -/
def polyRatePsi (γ θ : ℝ) : ℝ :=
  if θ = 1 / 2 then 2 * γ - 1 else min (2 * γ - 1) ((1 - γ) / (2 * θ - 1))

@[simp, grind =]
lemma ratePhi_inv_two (r : ℝ) : ratePhi r 2⁻¹ = r - 1 / 2 := by
  simp [ratePhi, one_div]

lemma ratePhi_half (r : ℝ) : ratePhi r (1 / 2) = r - 1 / 2 := by simp

lemma ratePhi_of_ne {r θ : ℝ} (hθ : θ ≠ 1 / 2) :
    ratePhi r θ = min (r - 1 / 2) ((1 - θ) / (2 * θ - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

@[simp, grind =]
lemma ratePsi_inv_two (r : ℝ) : ratePsi r 2⁻¹ = 2 * r := by
  simp [ratePsi, one_div]

lemma ratePsi_half (r : ℝ) : ratePsi r (1 / 2) = 2 * r := by simp

lemma ratePsi_of_ne {r θ : ℝ} (hθ : θ ≠ 1 / 2) :
    ratePsi r θ = min (2 * r) (1 / (2 * θ - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

@[simp, grind =]
lemma polyRatePhi_inv_two (γ : ℝ) : polyRatePhi γ 2⁻¹ = 3 / 2 * γ - 1 := by
  simp [polyRatePhi, one_div]

lemma polyRatePhi_half (γ : ℝ) : polyRatePhi γ (1 / 2) = 3 / 2 * γ - 1 := by simp

lemma polyRatePhi_of_ne {γ θ : ℝ} (hθ : θ ≠ 1 / 2) :
    polyRatePhi γ θ = min (3 / 2 * γ - 1) ((1 - γ) * (1 - θ) / (2 * θ - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

@[simp, grind =]
lemma polyRatePsi_inv_two (γ : ℝ) : polyRatePsi γ 2⁻¹ = 2 * γ - 1 := by
  simp [polyRatePsi, one_div]

lemma polyRatePsi_half (γ : ℝ) : polyRatePsi γ (1 / 2) = 2 * γ - 1 := by simp

lemma polyRatePsi_of_ne {γ θ : ℝ} (hθ : θ ≠ 1 / 2) :
    polyRatePsi γ θ = min (2 * γ - 1) ((1 - γ) / (2 * θ - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ

lemma ratePsi_le_two_mul (r θ : ℝ) : ratePsi r θ ≤ 2 * r := by
  by_cases h : θ = 1 / 2
  · rw [h, ratePsi_half]
  · rw [ratePsi_of_ne h]
    exact min_le_left _ _

lemma ratePhi_le_half_ratePsi {r θ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    ratePhi r θ ≤ ratePsi r θ / 2 := by
  by_cases h : θ = 1 / 2
  · rw [h, ratePhi_half, ratePsi_half]
    linarith
  · have hθ_gt : 1 / 2 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h)
    have hden_pos : 0 < 2 * θ - 1 := by linarith
    rw [ratePhi_of_ne h, ratePsi_of_ne h]
    rcases le_total (2 * r) (1 / (2 * θ - 1)) with hle | hle
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hle]
      refine (min_le_right _ _).trans ?_
      calc (1 - θ) / (2 * θ - 1)
          ≤ (1 / 2) / (2 * θ - 1) := by gcongr; linarith
        _ = 1 / (2 * θ - 1) / 2 := by ring

lemma ratePsi_pos {r θ : ℝ} (hr : 1 / 2 < r) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 < ratePsi r θ := by
  by_cases h : θ = 1 / 2
  · rw [h, ratePsi_half]; linarith
  · rw [ratePsi_of_ne h]
    have hθ_gt : 1 / 2 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h)
    exact lt_min (by linarith) (one_div_pos.mpr (by linarith))

lemma ratePhi_pos {r θ : ℝ} (hr : 1 / 2 < r) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 < ratePhi r θ := by
  by_cases h : θ = 1 / 2
  · rw [h, ratePhi_half]; linarith
  · rw [ratePhi_of_ne h]
    have hθ_gt : 1 / 2 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h)
    exact lt_min (by linarith) (div_pos (sub_pos.mpr hθ.2) (by linarith))

end Papers.arxiv_2405_16954
