module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.SyncQNoise
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation

/-!
# Stopped Noise-Averaging Process and Robbins–Siegmund Drift Bound

Formalization of the step-size-weighted martingale-difference average $Z_t$, its stopped
counterpart frozen upon leaving a quadratic ball, and the resulting almost-supermartingale
property for synchronous Q-learning under Huber reward attacks (`arXiv:2409.03237v1`, Section 3,
proof of `Theorem 1`).

## Main declarations

* `Papers.«arxiv-2409.03237».noiseAvg`, `Papers.«arxiv-2409.03237».stoppedNoiseAvg`:
  step-size-weighted noise-averaging recursion and its stopped version.
* `Papers.«arxiv-2409.03237».norm_sub_noiseAvg_le`, `Papers.«arxiv-2409.03237».noiseAvg_shift`:
  deterministic coupling bound between $Q_t - \tilde{Q}^*_c$ and $Z_t$, and restart identity.
* `Papers.«arxiv-2409.03237».measurable_noiseAvg_and_stopped`,
  `Papers.«arxiv-2409.03237».integrable_stoppedNoiseAvg_sq`: adaptedness and $L^2$-integrability.
* `Papers.«arxiv-2409.03237».isAlmostSupermartingale_stoppedNoiseAvg`,
  `Papers.«arxiv-2409.03237».integral_stoppedNoiseAvg_le`: Robbins–Siegmund
  almost-supermartingale structure and uniform second-moment tail bound.

## Source correspondence

* Section 3 (`\label{sec:Motivation}`) and `Theorem 1` (`\label{thm:vulnerability}`):
  `noiseAvg`, `stoppedNoiseAvg`, `norm_sub_noiseAvg_le`,
  `isAlmostSupermartingale_stoppedNoiseAvg`, `integral_stoppedNoiseAvg_le`, `noiseAvg_shift`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2409_03237

/-! ### Noise-Averaging Recursion and Stopped Process -/

section SyncQSupermartingale

/-- Step-size-weighted noise-averaging recursion $Z_{t+1} = (1 - \alpha_t) Z_t + \alpha_t w_t$
initialized at $Z_k = 0$ for all $k \le t_0$. -/
@[expose] def noiseAvg {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (t₀ : ℕ) :
    ℕ → Ω → S × A → ℝ
  | 0, _, _ => 0
  | t + 1, ω, sa =>
    if t < t₀ then 0 else (1 - α t) * noiseAvg α W t₀ t ω sa + α t * W t ω sa

/-- Base case `noiseAvg α W t₀ 0 = 0`. -/
@[simp] lemma noiseAvg_zero {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (t₀ : ℕ) :
    noiseAvg α W t₀ 0 = 0 := rfl

/-- Step equation for `noiseAvg` at `t + 1`. -/
lemma noiseAvg_succ {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (t₀ t : ℕ) (ω : Ω)
    (sa : S × A) : noiseAvg α W t₀ (t + 1) ω sa =
      if t < t₀ then 0 else (1 - α t) * noiseAvg α W t₀ t ω sa + α t * W t ω sa := rfl

/-- Step equation for `noiseAvg` when `t₀ ≤ t`. -/
@[simp] lemma noiseAvg_succ_of_le {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ)
    {t₀ t : ℕ} (ht : t₀ ≤ t) (ω : Ω) (sa : S × A) : noiseAvg α W t₀ (t + 1) ω sa =
      (1 - α t) * noiseAvg α W t₀ t ω sa + α t * W t ω sa := by
  simp [noiseAvg, not_lt.mpr ht]

/-- Stopped version of `noiseAvg`, freezing updates once $\|Z_t\|_2^2 + D_0(\omega) > K$. -/
@[expose] def stoppedNoiseAvg {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ) :
    ℕ → Ω → S × A → ℝ
  | 0, _, _ => 0
  | t + 1, ω, sa =>
    if t < t₀ then 0
    else
      let z := stoppedNoiseAvg α W D₀ t₀ K t ω
      if (∑ sa' : S × A, (z sa') ^ 2) + D₀ ω ≤ K then
        (1 - α t) * z sa + α t * W t ω sa
      else
        z sa

/-- Base case `stoppedNoiseAvg α W D₀ t₀ K 0 = 0`. -/
@[simp] lemma stoppedNoiseAvg_zero {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ) :
    stoppedNoiseAvg α W D₀ t₀ K 0 = 0 := rfl

/-- Step equation for `stoppedNoiseAvg` at `t + 1`. -/
lemma stoppedNoiseAvg_succ {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ)
    (t : ℕ) (ω : Ω) (sa : S × A) :
    stoppedNoiseAvg α W D₀ t₀ K (t + 1) ω sa =
      if t < t₀ then 0
      else
        let z := stoppedNoiseAvg α W D₀ t₀ K t ω
        if (∑ sa' : S × A, (z sa') ^ 2) + D₀ ω ≤ K then
          (1 - α t) * z sa + α t * W t ω sa
        else
          z sa := rfl

/-- `noiseAvg` vanishes for all times `t ≤ t₀`. -/
lemma noiseAvg_eq_zero_of_le {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ)
    {t₀ t : ℕ} (ht : t ≤ t₀) (ω : Ω) :
    noiseAvg α W t₀ t ω = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    ext sa
    simp [noiseAvg, Nat.lt_of_succ_le ht]

/-- `stoppedNoiseAvg` vanishes for all times `t ≤ t₀`. -/
lemma stoppedNoiseAvg_eq_zero_of_le {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) {t₀ t : ℕ} (ht : t ≤ t₀) (K : ℝ) (ω : Ω) :
    stoppedNoiseAvg α W D₀ t₀ K t ω = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    ext sa
    simp [stoppedNoiseAvg, Nat.lt_of_succ_le ht]

/-- `stoppedNoiseAvg` agrees with `noiseAvg` up to time `t` whenever the stopping threshold `K`
is never exceeded prior to `t`. -/
lemma stoppedNoiseAvg_eq_noiseAvg_of_le {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ) (ω : Ω) (t : ℕ)
    (h : ∀ k, t₀ ≤ k → k < t → (∑ sa' : S × A, (noiseAvg α W t₀ k ω sa') ^ 2) + D₀ ω ≤ K) :
    stoppedNoiseAvg α W D₀ t₀ K t ω = noiseAvg α W t₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < t₀
    · rw [stoppedNoiseAvg_eq_zero_of_le _ _ _ ht, noiseAvg_eq_zero_of_le _ _ ht]
    · push Not at ht
      have iht := ih fun k hk1 hk2 ↦ h k hk1 (Nat.lt_succ_of_lt hk2)
      ext sa
      simp only [stoppedNoiseAvg, noiseAvg, not_lt.mpr ht, ↓reduceIte, iht,
        h t ht (Nat.lt_succ_self t)]

/-- Once `stoppedNoiseAvg` crosses the threshold `K` at time `k ≥ t₀`, it remains frozen for
all `N ≥ k`. -/
lemma stoppedNoiseAvg_freeze {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ) (ω : Ω) {k : ℕ}
    (hk : t₀ ≤ k) (hgt : K < (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K k ω sa') ^ 2) + D₀ ω)
    {N : ℕ} (hN : k ≤ N) :
    stoppedNoiseAvg α W D₀ t₀ K N ω = stoppedNoiseAvg α W D₀ t₀ K k ω := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hnot_lt : ¬ n < t₀ := not_lt.mpr (hk.trans hn)
    have hgt_n : K < (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K n ω sa') ^ 2) + D₀ ω := by
      rw [ih]; exact hgt
    ext sa
    simp only [stoppedNoiseAvg, hnot_lt, ↓reduceIte, not_le.mpr hgt_n]
    exact congr_fun ih sa

/-- If `noiseAvg` exceeds threshold `K` at some `t ∈ [t₀, N]`, then `stoppedNoiseAvg` still
exceeds `K` at time `N`. -/
lemma exists_gt_of_stoppedNoiseAvg_gt {S A Ω : Type*} [Fintype S] [Fintype A]
    (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ) (D₀ : Ω → ℝ) (t₀ : ℕ) (K : ℝ) (ω : Ω) {N : ℕ}
    (hex : ∃ t ∈ Finset.Icc t₀ N, K < (∑ sa' : S × A, (noiseAvg α W t₀ t ω sa') ^ 2) + D₀ ω) :
    K < (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K N ω sa') ^ 2) + D₀ ω := by
  classical
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hex
  rw [Finset.mem_Icc] at ht₁_mem
  have ht₀_le_N : t₀ ≤ N := ht₁_mem.1.trans ht₁_mem.2
  by_cases hd0 : K < D₀ ω
  · have h0 : stoppedNoiseAvg α W D₀ t₀ K t₀ ω = 0 :=
      stoppedNoiseAvg_eq_zero_of_le α W D₀ (t₀ := t₀) (t := t₀) le_rfl K ω
    have hgt_t₀ : K < (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K t₀ ω sa') ^ 2) + D₀ ω := by
      simpa [h0] using hd0
    rw [stoppedNoiseAvg_freeze α W D₀ t₀ K ω le_rfl hgt_t₀ ht₀_le_N]
    exact hgt_t₀
  · let P_gt : ℕ → Prop := fun t ↦ K < (∑ sa' : S × A, (noiseAvg α W t₀ t ω sa') ^ 2) + D₀ ω
    have hex_nat : ∃ t, P_gt t := ⟨t₁, ht₁_gt⟩
    let k₀ := Nat.find hex_nat
    have hk₀_spec : P_gt k₀ := Nat.find_spec hex_nat
    have hk₀_le_t₁ : k₀ ≤ t₁ := Nat.find_min' hex_nat ht₁_gt
    have hk₀_le_N : k₀ ≤ N := hk₀_le_t₁.trans ht₁_mem.2
    have ht₀_le_k₀ : t₀ ≤ k₀ := by
      by_contra! hlt
      have h0 : noiseAvg α W t₀ k₀ ω = 0 := noiseAvg_eq_zero_of_le α W hlt.le ω
      have hd0' : K < D₀ ω := by simpa [P_gt, h0] using hk₀_spec
      exact absurd hd0' hd0
    have heq_k₀ : stoppedNoiseAvg α W D₀ t₀ K k₀ ω = noiseAvg α W t₀ k₀ ω := by
      refine stoppedNoiseAvg_eq_noiseAvg_of_le α W D₀ t₀ K ω k₀ fun k _ hk_lt ↦ ?_
      by_contra! hgt_k
      have hle : k₀ ≤ k := Nat.find_min' hex_nat hgt_k
      omega
    have hgt_stopped_k₀ :
        K < (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K k₀ ω sa') ^ 2) + D₀ ω := by
      rw [heq_k₀]; exact hk₀_spec
    rw [stoppedNoiseAvg_freeze α W D₀ t₀ K ω ht₀_le_k₀ hgt_stopped_k₀ hk₀_le_N]
    exact hgt_stopped_k₀

/-- Deterministic pathwise bound comparing the Q-learning error $\Delta_t = Q_t - \tilde{Q}^*_c$
to the averaged noise $Z_t$ for $t \ge t_0$. -/
lemma norm_sub_noiseAvg_le {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℕ → ℝ} (hα₀ : ∀ t, 0 < α t) (hα₁ : ∀ t, α t < 1)
    (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t₀ : ℕ) (ω : Ω) {t : ℕ} (ht : t₀ ≤ t) :
    let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
    let W := noiseTerm γ ε α P R C sNext yObs Q₀
    let Δ := fun k sa ↦ syncQProcess γ α sNext yObs Q₀ k ω sa - Qstar sa
    let Z := fun k ↦ noiseAvg α W t₀ k ω
    ‖Δ t - Z t‖ ≤ ‖Δ t₀‖ + (γ / (1 - γ)) *
      (Finset.Icc t₀ t).sup' (Finset.nonempty_Icc.mpr ht) (fun k ↦ ‖Z k‖) := by
  intro Qstar W Δ Z
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  induction t, ht using Nat.le_induction with
  | base =>
    have hZ0 : Z t₀ = 0 := noiseAvg_eq_zero_of_le α W le_rfl ω
    have hsup_nn : 0 ≤ (γ / (1 - γ)) *
        (Finset.Icc t₀ t₀).sup' (Finset.nonempty_Icc.mpr le_rfl) (fun k ↦ ‖Z k‖) :=
      mul_nonneg (div_nonneg hγ₀ h1γ.le)
        (Finset.le_sup'_of_le _ (Finset.left_mem_Icc.mpr le_rfl) (norm_nonneg _))
    rw [hZ0, sub_zero]
    linarith
  | succ t ht ih =>
    let B : (m : ℕ) → t₀ ≤ m → ℝ := fun m hm ↦ ‖Δ t₀‖ + (γ / (1 - γ)) *
      (Finset.Icc t₀ m).sup' (Finset.nonempty_Icc.mpr hm) (fun k ↦ ‖Z k‖)
    have hB_mono : B t ht ≤ B (t + 1) (ht.trans (Nat.le_succ t)) := by
      dsimp [B]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg hγ₀ h1γ.le)) _
      exact Finset.sup'_mono (fun k ↦ ‖Z k‖) (Finset.Icc_subset_Icc_right (Nat.le_succ t))
        (Finset.nonempty_Icc.mpr ht)
    have hZt_le : (γ / (1 - γ)) * ‖Z t‖ ≤ B (t + 1) (ht.trans (Nat.le_succ t)) := by
      have hmem : t ∈ Finset.Icc t₀ (t + 1) := Finset.mem_Icc.mpr ⟨ht, Nat.le_succ t⟩
      have hsup := Finset.le_sup' (fun k ↦ ‖Z k‖) hmem
      have h1 := mul_le_mul_of_nonneg_left hsup (div_nonneg hγ₀ h1γ.le)
      dsimp [B]
      linarith [norm_nonneg (Δ t₀)]
    have hstep_eq : Δ (t + 1) - Z (t + 1) = (1 - α t) • (Δ t - Z t) +
        α t • (qBellmanOp P (perturbedMeanReward ε R C) γ (syncQProcess γ α sNext yObs Q₀ t ω) -
          qBellmanOp P (perturbedMeanReward ε R C) γ Qstar) := by
      ext sa
      have hnot_lt : ¬ t < t₀ := not_lt.mpr ht
      have hfix : qBellmanOp P (perturbedMeanReward ε R C) γ Qstar sa = Qstar sa :=
        congr_fun (qBellmanOp_optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁) sa
      simp only [Δ, Z, W, noiseAvg, hnot_lt, ↓reduceIte, syncQProcess_apply, syncQProcess_def,
        syncQIter_succ, syncQStep_apply, noiseTerm_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hfix]
      ring
    have hnorm_step : ‖Δ (t + 1) - Z (t + 1)‖ ≤
        (1 - α t * (1 - γ)) * ‖Δ t - Z t‖ + α t * (1 - γ) * ((γ / (1 - γ)) * ‖Z t‖) := by
      rw [hstep_eq]
      have hcon := norm_qBellmanOp_sub_le P (perturbedMeanReward ε R C) hγ₀
        (syncQProcess γ α sNext yObs Q₀ t ω) Qstar
      have hΔ_eq : syncQProcess γ α sNext yObs Q₀ t ω - Qstar = (Δ t - Z t) + Z t := by
        ext sa; simp [Δ]
      rw [hΔ_eq] at hcon
      have htri : ‖(Δ t - Z t) + Z t‖ ≤ ‖Δ t - Z t‖ + ‖Z t‖ := norm_add_le _ _
      calc
        ‖(1 - α t) • (Δ t - Z t) +
            α t • (qBellmanOp P (perturbedMeanReward ε R C) γ
              (syncQProcess γ α sNext yObs Q₀ t ω) -
              qBellmanOp P (perturbedMeanReward ε R C) γ Qstar)‖
          ≤ ‖(1 - α t) • (Δ t - Z t)‖ +
            ‖α t • (qBellmanOp P (perturbedMeanReward ε R C) γ
              (syncQProcess γ α sNext yObs Q₀ t ω) -
              qBellmanOp P (perturbedMeanReward ε R C) γ Qstar)‖ := norm_add_le _ _
        _ = (1 - α t) * ‖Δ t - Z t‖ +
            α t * ‖qBellmanOp P (perturbedMeanReward ε R C) γ
              (syncQProcess γ α sNext yObs Q₀ t ω) -
              qBellmanOp P (perturbedMeanReward ε R C) γ Qstar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hα₁ t).le),
              Real.norm_of_nonneg (hα₀ t).le]
        _ ≤ (1 - α t) * ‖Δ t - Z t‖ + α t * (γ * (‖Δ t - Z t‖ + ‖Z t‖)) := by
            have := mul_le_mul_of_nonneg_left (hcon.trans (mul_le_mul_of_nonneg_left htri hγ₀))
              (hα₀ t).le
            linarith
        _ = (1 - α t * (1 - γ)) * ‖Δ t - Z t‖ + α t * (1 - γ) * ((γ / (1 - γ)) * ‖Z t‖) := by
            have hne : 1 - γ ≠ 0 := h1γ.ne'
            field_simp [hne]; ring
    have h1c : 0 ≤ 1 - α t * (1 - γ) := by nlinarith [hα₀ t, hα₁ t]
    have hih : ‖Δ t - Z t‖ ≤ B t ht := ih
    have ha : (1 - α t * (1 - γ)) * ‖Δ t - Z t‖ ≤
        (1 - α t * (1 - γ)) * B (t + 1) (ht.trans (Nat.le_succ t)) :=
      mul_le_mul_of_nonneg_left (hih.trans hB_mono) h1c
    have hb : α t * (1 - γ) * ((γ / (1 - γ)) * ‖Z t‖) ≤
        α t * (1 - γ) * B (t + 1) (ht.trans (Nat.le_succ t)) :=
      mul_le_mul_of_nonneg_left hZt_le (mul_nonneg (hα₀ t).le h1γ.le)
    change ‖Δ (t + 1) - Z (t + 1)‖ ≤ B (t + 1) (ht.trans (Nat.le_succ t))
    linarith [hnorm_step]

/-- Adaptedness (`ℱ t`-measurability) of `noiseAvg` and `stoppedNoiseAvg`. -/
lemma measurable_noiseAvg_and_stopped {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (t₀ : ℕ) (D₀ : Ω → ℝ) (hD₀_meas : Measurable[ℱ t₀] D₀) (K : ℝ) (t : ℕ) (sa : S × A) :
    Measurable[ℱ t] (fun ω ↦ noiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) t₀ t ω sa) ∧
    Measurable[ℱ t]
      (fun ω ↦ stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa) := by
  classical
  induction t generalizing sa with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ t ih =>
    by_cases ht : t < t₀
    · constructor
      · convert measurable_const (a := (0 : ℝ)) using 1
        ext ω; simp [noiseAvg, ht]
      · convert measurable_const (a := (0 : ℝ)) using 1
        ext ω; simp [stoppedNoiseAvg, ht]
    · push Not at ht
      have hW := measurable_noiseTerm γ ε α P R C hs_meas hy_meas hQ₀_meas t sa
      have hz1 : Measurable[ℱ (t + 1)]
          (fun ω ↦ noiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) t₀ t ω sa) :=
        (ih sa).1.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hz2 : ∀ sa', Measurable[ℱ (t + 1)]
          (fun ω ↦ stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa') :=
        fun sa' ↦ (ih sa').2.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      have hD₀_t1 : Measurable[ℱ (t + 1)] D₀ :=
        hD₀_meas.mono (ℱ.mono (ht.trans (Nat.le_succ t))) le_rfl
      constructor
      · have heq : (fun ω ↦ noiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) t₀ (t + 1) ω sa) =
            fun ω ↦ (1 - α t) * noiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) t₀ t ω sa +
              α t * noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa := by
          ext ω; simp [noiseAvg, not_lt.mpr ht]
        rw [heq]
        exact (measurable_const.mul hz1).add (measurable_const.mul hW)
      · have hcond_meas : Measurable[ℱ (t + 1)] (fun ω ↦
            (∑ sa' : S × A,
              (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa') ^ 2) +
            D₀ ω) :=
          (Finset.measurable_sum Finset.univ fun sa' _ ↦ (hz2 sa').pow_const 2).add hD₀_t1
        have hset : MeasurableSet[ℱ (t + 1)] {ω |
            (∑ sa' : S × A,
              (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa') ^ 2) +
            D₀ ω ≤ K} :=
          hcond_meas measurableSet_Iic
        have heq : (fun ω ↦
            stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K (t + 1) ω sa) =
            fun ω ↦ if (∑ sa' : S × A,
              (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa') ^ 2) +
              D₀ ω ≤ K then
              (1 - α t) *
                stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa +
                α t * noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa
            else stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa := by
          ext ω; simp [stoppedNoiseAvg, not_lt.mpr ht]
        rw [heq]
        exact Measurable.ite hset ((measurable_const.mul (hz2 sa)).add (measurable_const.mul hW))
          (hz2 sa)

/-- Square-integrability of `stoppedNoiseAvg` at every step `t`. -/
lemma integrable_stoppedNoiseAvg_sq {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hy_sq_int : ∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ)
    (t₀ : ℕ) (D₀ : Ω → ℝ) (hD₀_meas : Measurable[ℱ t₀] D₀) (K : ℝ) (t : ℕ) (sa : S × A) :
    Integrable (fun ω ↦
      (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa) ^ 2) μ := by
  classical
  induction t with
  | zero => simp [stoppedNoiseAvg]
  | succ t ih =>
    have hmeas : Measurable[mΩ] (fun ω ↦
        (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K (t + 1) ω sa) ^ 2) :=
      ((measurable_noiseAvg_and_stopped γ ε α P R C hs_meas hy_meas hQ₀_meas
        t₀ D₀ hD₀_meas K (t + 1) sa).2.mono (ℱ.le (t + 1)) le_rfl).pow_const 2
    have hW_sq := integrable_noiseTerm_sq γ ε α P R C hs_meas hy_meas hy_sq_int hQ₀_meas hQ₀_sq t sa
    have hdom : Integrable (fun ω ↦
        (2 * (1 - α t) ^ 2 + 1) *
          (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa) ^ 2 +
        2 * (α t) ^ 2 * (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2) μ :=
      (ih.const_mul _).add (hW_sq.const_mul _)
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [stoppedNoiseAvg]
    split_ifs with ht hcond
    · simp only [zero_pow two_ne_zero]
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (by positivity) (sq_nonneg _))
    · have h2 : ((1 - α t) *
          stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa +
          α t * noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2 ≤
          2 * (1 - α t) ^ 2 *
            (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa) ^ 2 +
          2 * (α t) ^ 2 * (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2 := by
        nlinarith [sq_nonneg ((1 - α t) *
          stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa -
          α t * noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa)]
      linarith [sq_nonneg (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa)]
    · have hz := sq_nonneg (stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa)
      have ha1 := sq_nonneg (1 - α t)
      have hw := sq_nonneg (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa)
      have ha2 := sq_nonneg (α t)
      nlinarith

/-- The squared Euclidean norm of `stoppedNoiseAvg` is a Robbins–Siegmund
`IsAlmostSupermartingale` with step-size-squared drift `(C₀ + C₁ * K) * (α t) ^ 2` for `t ≥ t₀`. -/
lemma isAlmostSupermartingale_stoppedNoiseAvg {S A Ω : Type*} [Fintype S]
    [MeasurableSpace S] [DecidableEq S] [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {γ ε M_bdd : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {α : ℕ → ℝ} (hα₀ : ∀ t, 0 < α t) (hα₁ : ∀ t, α t < 1)
    (P : S → A → PMF S) (R C : S → A → ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hhuber : IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ) :
    ∃ (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ (t₀ : ℕ) (K : ℝ), 0 ≤ K →
      let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
      let W := noiseTerm γ ε α P R C sNext yObs Q₀
      let D₀ : Ω → ℝ := fun ω ↦
        ∑ sa : S × A, (syncQProcess γ α sNext yObs Q₀ t₀ ω sa - Qstar sa) ^ 2
      let U : ℕ → Ω → ℝ := fun t ω ↦ ∑ sa : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa) ^ 2
      let ξ : ℕ → Ω → ℝ := fun t _ ↦ if t₀ ≤ t then (C₀ + C₁ * K) * (α t) ^ 2 else 0
      IsAlmostSupermartingale U 0 0 ξ ℱ μ := by
  let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
  let N_sa : ℝ := (Fintype.card (S × A) : ℝ)
  have hN_nn : 0 ≤ N_sa := Nat.cast_nonneg _
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let C_w0 : ℝ := 4 * M_bdd ^ 2 +
    4 * (∑ sa : S × A, (perturbedMeanReward ε R C sa.1 sa.2) ^ 2) +
    16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2
  have hCw0_nn : 0 ≤ C_w0 := by
    have h1 : 0 ≤ 4 * M_bdd ^ 2 := by positivity
    have h2 : 0 ≤ 4 * (∑ sa : S × A, (perturbedMeanReward ε R C sa.1 sa.2) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ 16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact add_nonneg (add_nonneg h1 h2) h3
  let C_w1 : ℝ := 16 * γ ^ 2
  let C_d : ℝ := 2 * N_sa * (1 / (1 - γ) + 1) ^ 2
  refine ⟨N_sa * C_w0, N_sa * (C_w1 * C_d), mul_nonneg hN_nn hCw0_nn, by positivity, ?_⟩
  intro t₀ K hK
  rw [isAlmostSupermartingale_iff]
  let W := noiseTerm γ ε α P R C sNext yObs Q₀
  let D₀ : Ω → ℝ := fun ω ↦ ∑ sa : S × A, (syncQProcess γ α sNext yObs Q₀ t₀ ω sa - Qstar sa) ^ 2
  let U : ℕ → Ω → ℝ := fun t ω ↦ ∑ sa : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa) ^ 2
  let ξ : ℕ → Ω → ℝ := fun t _ ↦
    if t₀ ≤ t then (N_sa * C_w0 + N_sa * (C_w1 * C_d) * K) * (α t) ^ 2 else 0
  have hD₀_meas : Measurable[ℱ t₀] D₀ :=
    Finset.measurable_sum Finset.univ fun sa _ ↦
      ((measurable_syncQProcess γ α hhuber.2.2.2.1 hhuber.2.2.2.2.1 hQ₀_meas t₀ sa.1 sa.2).sub
        measurable_const).pow_const 2
  have hU_adp : StronglyAdapted ℱ U := fun t ↦
    (Finset.measurable_sum Finset.univ fun sa _ ↦
      ((measurable_noiseAvg_and_stopped γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
        hQ₀_meas t₀ D₀ hD₀_meas K t sa).2).pow_const 2).stronglyMeasurable
  have hξ_adp : StronglyAdapted ℱ ξ := fun _ ↦ stronglyMeasurable_const
  have hU_int : ∀ t, Integrable (U t) μ := fun t ↦
    integrable_finset_sum' Finset.univ
      (fun sa ω ↦ (stoppedNoiseAvg α W D₀ t₀ K t ω sa) ^ 2) fun sa _ ↦
      integrable_stoppedNoiseAvg_sq γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
        hhuber.2.2.2.2.2.1 hQ₀_meas hQ₀_sq t₀ D₀ hD₀_meas K t sa
  have hU_nn : ∀ t, 0 ≤ᵐ[μ] U t := fun t ↦
    Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun sa _ ↦ sq_nonneg _
  have hξ_nn : ∀ t, 0 ≤ᵐ[μ] ξ t := fun t ↦ Filter.Eventually.of_forall fun _ ↦ by
    dsimp [ξ]; split_ifs <;> positivity
  refine ⟨hU_adp, fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const, hξ_adp,
    hU_int, hU_nn, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, hξ_nn, ?_⟩
  intro t
  by_cases ht : t < t₀
  · change μ[U (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦
      (1 + (0 : ℕ → Ω → ℝ) t ω) * U t ω - (0 : ℕ → Ω → ℝ) t ω + ξ t ω
    have hU_eq : U (t + 1) = U t := by
      ext ω
      simp [U, stoppedNoiseAvg_eq_zero_of_le _ _ _ (Nat.succ_le_of_lt ht),
        stoppedNoiseAvg_eq_zero_of_le _ _ _ ht.le]
    rw [hU_eq, condExp_of_stronglyMeasurable (ℱ.le t) (hU_adp t) (hU_int t)]
    filter_upwards with ω
    simp [ξ, not_le.mpr ht]
  · push Not at ht
    let A_t : Set Ω := {ω | U t ω + D₀ ω ≤ K}
    have hAt_meas : MeasurableSet[ℱ t] A_t :=
      ((hU_adp t).measurable.add (hD₀_meas.mono (ℱ.mono ht) le_rfl)) measurableSet_Iic
    have hW_int_prod : ∀ sa : S × A,
        Integrable (fun ω ↦ stoppedNoiseAvg α W D₀ t₀ K t ω sa * W t ω sa) μ := by
      intro sa
      have hm : Measurable[mΩ] (fun ω ↦ stoppedNoiseAvg α W D₀ t₀ K t ω sa * W t ω sa) :=
        ((measurable_noiseAvg_and_stopped γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
          hQ₀_meas t₀ D₀ hD₀_meas K t sa).2.mono (ℱ.le t) le_rfl).mul
          ((measurable_noiseTerm γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
            hQ₀_meas t sa).mono (ℱ.le (t + 1)) le_rfl)
      have hz_sq := integrable_stoppedNoiseAvg_sq γ ε α P R C hhuber.2.2.2.1
        hhuber.2.2.2.2.1 hhuber.2.2.2.2.2.1 hQ₀_meas hQ₀_sq t₀ D₀ hD₀_meas K t sa
      have hw_sq := integrable_noiseTerm_sq γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
        hhuber.2.2.2.2.2.1 hQ₀_meas hQ₀_sq t sa
      refine (hz_sq.add hw_sq).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, W]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|stoppedNoiseAvg α W D₀ t₀ K t ω sa| - |W t ω sa|),
        sq_abs (stoppedNoiseAvg α W D₀ t₀ K t ω sa), sq_abs (W t ω sa)]
    have hW_int : ∀ sa : S × A, Integrable (fun ω ↦ W t ω sa) μ := fun sa ↦
      ((memLp_two_iff_integrable_sq
        ((measurable_noiseTerm γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
          hQ₀_meas t sa).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable).mpr
        (integrable_noiseTerm_sq γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
          hhuber.2.2.2.2.2.1 hQ₀_meas hQ₀_sq t sa)).integrable one_le_two
    have hW_sq_int : ∀ sa : S × A, Integrable (fun ω ↦ (W t ω sa) ^ 2) μ := fun sa ↦
      integrable_noiseTerm_sq γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
        hhuber.2.2.2.2.2.1 hQ₀_meas hQ₀_sq t sa
    let term : S × A → Ω → ℝ := fun sa ω ↦
      (2 * (1 - α t) * α t) • (stoppedNoiseAvg α W D₀ t₀ K t ω sa * W t ω sa) +
      ((α t) ^ 2) • (W t ω sa) ^ 2
    have hterm_int : ∀ sa : S × A, Integrable (term sa) μ := fun sa ↦
      ((hW_int_prod sa).smul (2 * (1 - α t) * α t)).add ((hW_sq_int sa).smul ((α t) ^ 2))
    let inc : Ω → ℝ := fun ω ↦ ∑ sa : S × A, term sa ω
    have hinc_int : Integrable inc μ :=
      integrable_finset_sum' Finset.univ term fun sa _ ↦ hterm_int sa
    have hU_succ_le : ∀ ω, U (t + 1) ω ≤ U t ω + A_t.indicator inc ω := by
      intro ω
      by_cases hω : ω ∈ A_t
      · have hcond : (∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa') ^ 2) + D₀ ω ≤ K := hω
        rw [Set.indicator_of_mem hω]
        dsimp [U, inc, term]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun sa _ ↦ ?_
        simp only [stoppedNoiseAvg, not_lt.mpr ht, ↓reduceIte, hcond]
        have h1a : 0 ≤ 1 - α t := sub_nonneg.mpr (hα₁ t).le
        have h1a2 : (1 - α t) ^ 2 ≤ 1 := by nlinarith [hα₀ t, hα₁ t]
        nlinarith [sq_nonneg (stoppedNoiseAvg α W D₀ t₀ K t ω sa)]
      · have hcond : ¬ ((∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa') ^ 2) + D₀ ω ≤ K) := hω
        rw [Set.indicator_of_notMem hω, add_zero]
        dsimp [U]
        refine Finset.sum_le_sum fun sa _ ↦ ?_
        simp [stoppedNoiseAvg, not_lt.mpr ht, hcond]
    have hce_mono := condExp_mono (m := ℱ t) (hU_int (t + 1))
      ((hU_int t).add (hinc_int.indicator (ℱ.le t A_t hAt_meas)))
      (Filter.Eventually.of_forall hU_succ_le)
    have hce_add := condExp_add (m := ℱ t) (hU_int t) (hinc_int.indicator (ℱ.le t A_t hAt_meas))
    have hce_ind := condExp_indicator (m := ℱ t) hinc_int hAt_meas
    have hce_sum : μ[inc | ℱ t] =ᵐ[μ] ∑ sa : S × A, μ[term sa | ℱ t] := by
      classical
      dsimp [inc]
      induction (Finset.univ : Finset (S × A)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Filter.EventuallyEq.of_eq (condExp_const (ℱ.le t) (0 : ℝ))
      | @insert a₁ S₁ ha₁ ih =>
        simp only [Finset.sum_insert ha₁]
        have hadd := condExp_add (m := ℱ t) (hterm_int a₁)
          (integrable_finset_sum' S₁ term fun sa _ ↦ hterm_int sa)
        filter_upwards [hadd, ih] with ω h1 h2
        simp only [Finset.sum_apply, Pi.add_apply] at h1 h2 ⊢
        exact h1.trans (congrArg _ h2)
    have hce_term : ∀ sa ∈ Finset.univ,
        μ[term sa | ℱ t] =ᵐ[μ]
          fun ω ↦ (α t) ^ 2 * μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω := by
      intro sa _
      have hz_sm : StronglyMeasurable[ℱ t]
          (fun ω ↦ stoppedNoiseAvg α W D₀ t₀ K t ω sa) :=
        ((measurable_noiseAvg_and_stopped γ ε α P R C hhuber.2.2.2.1 hhuber.2.2.2.2.1
          hQ₀_meas t₀ D₀ hD₀_meas K t sa).2).stronglyMeasurable
      have ht_add := condExp_add (m := ℱ t)
        ((hW_int_prod sa).smul (2 * (1 - α t) * α t)) ((hW_sq_int sa).smul ((α t) ^ 2))
      have ht_sm1 := condExp_smul (m₀ := mΩ) (μ := μ) (2 * (1 - α t) * α t)
        (fun ω ↦ stoppedNoiseAvg α W D₀ t₀ K t ω sa * W t ω sa) (ℱ t)
      have ht_sm2 := condExp_smul (m₀ := mΩ) (μ := μ) ((α t) ^ 2)
        (fun ω ↦ (W t ω sa) ^ 2) (ℱ t)
      have ht_mul := condExp_mul_of_stronglyMeasurable_left hz_sm (hW_int_prod sa) (hW_int sa)
      filter_upwards [ht_add, ht_sm1, ht_sm2, ht_mul,
        condExp_noiseTerm_ae_zero hhuber hQ₀_meas hQ₀_sq t sa] with ω h1 h2 h3 h4 hω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, W]
        at h1 h2 h3 h4 hω ⊢
      have h4' : μ[fun ω' ↦
          stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω' sa *
            noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa | ℱ t] ω =
          stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω sa *
            μ[fun ω' ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa | ℱ t] ω := h4
      have hω' : μ[fun ω' ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa | ℱ t] ω = 0 := hω
      calc
        μ[term sa | ℱ t] ω
          = μ[(2 * (1 - α t) * α t) • fun ω' ↦
                stoppedNoiseAvg α (noiseTerm γ ε α P R C sNext yObs Q₀) D₀ t₀ K t ω' sa *
                  noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa | ℱ t] ω +
              μ[(α t) ^ 2 • fun ω' ↦
                noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa ^ 2 | ℱ t] ω := h1
        _ = (α t) ^ 2 *
              μ[fun ω' ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω' sa ^ 2 | ℱ t] ω := by
            rw [h2, h3, h4', hω']
            ring
    have hall : ∀ᵐ ω ∂μ, ∀ sa ∈ Finset.univ,
        μ[term sa | ℱ t] ω = (α t) ^ 2 * μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hce_term
    have hce_inc : μ[inc | ℱ t] =ᵐ[μ] fun ω ↦
        (α t) ^ 2 * ∑ sa : S × A, μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω := by
      filter_upwards [hce_sum, hall] with ω h1 h2
      rw [h1]
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun sa hsa ↦ h2 sa hsa
    have hce_W_all : ∀ᵐ ω ∂μ, ∀ sa ∈ Finset.univ,
        μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω ≤
          4 * M_bdd ^ 2 + 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
          16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
          16 * γ ^ 2 * ∑ sa' : S × A,
            (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun sa _ ↦
        condExp_noiseTerm_sq_le hhuber hQ₀_meas hQ₀_sq Qstar t sa
    filter_upwards [hce_mono, hce_add, hce_ind, hce_inc, hce_W_all] with ω h1 h1_add h1_ind h2 h3
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (hU_adp t) (hU_int t)] at h1_add
    rw [h1_add] at h1
    simp only [Pi.add_apply] at h1
    rw [h1_ind] at h1
    simp only [Pi.zero_apply, sub_zero, ht, ↓reduceIte] at h1 ⊢
    by_cases hω : ω ∈ A_t
    · rw [Set.indicator_of_mem hω, h2] at h1
      have hU_le_K : U t ω ≤ K := by
        have hD0_nn : 0 ≤ D₀ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [show U t ω + D₀ ω ≤ K from hω]
      have hD0_le_K : D₀ ω ≤ K := by
        have hU_nn' : 0 ≤ U t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [show U t ω + D₀ ω ≤ K from hω]
      have hno_freeze : ∀ k, t₀ ≤ k → k < t →
          (∑ sa' : S × A, (noiseAvg α W t₀ k ω sa') ^ 2) + D₀ ω ≤ K := by
        intro k hk1 hk2
        by_contra! hgt_k
        have hex : ∃ j ∈ Finset.Icc t₀ t,
            K < (∑ sa' : S × A, (noiseAvg α W t₀ j ω sa') ^ 2) + D₀ ω :=
          ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2.le⟩, hgt_k⟩
        have hgt_t := exists_gt_of_stoppedNoiseAvg_gt α W D₀ t₀ K ω hex
        exact not_lt.mpr hω hgt_t
      have hZk_le : ∀ k ∈ Finset.Icc t₀ t, ‖noiseAvg α W t₀ k ω‖ ≤ Real.sqrt K := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have heq_k : stoppedNoiseAvg α W D₀ t₀ K k ω = noiseAvg α W t₀ k ω :=
          stoppedNoiseAvg_eq_noiseAvg_of_le α W D₀ t₀ K ω k fun j hj1 hj2 ↦
            hno_freeze j hj1 (hj2.trans_le hk.2)
        have hUk_le : ∑ sa' : S × A, (stoppedNoiseAvg α W D₀ t₀ K k ω sa') ^ 2 ≤ K := by
          by_cases hkt : k = t
          · subst hkt; exact hU_le_K
          · have hlt : k < t := lt_of_le_of_ne hk.2 hkt
            have hle := hno_freeze k hk.1 hlt
            rw [← heq_k] at hle
            have hD0_nn : 0 ≤ D₀ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            linarith
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg K)]
        intro sa'
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have h1' : (noiseAvg α W t₀ k ω sa') ^ 2 ≤
            ∑ sa'' : S × A, (stoppedNoiseAvg α W D₀ t₀ K k ω sa'') ^ 2 := by
          rw [← heq_k]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ sa')
        exact h1'.trans hUk_le
      have hY0_le : ‖syncQProcess γ α sNext yObs Q₀ t₀ ω - Qstar‖ ≤ Real.sqrt K := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg K)]
        intro sa'
        rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have h1' : (syncQProcess γ α sNext yObs Q₀ t₀ ω sa' - Qstar sa') ^ 2 ≤ D₀ ω := by
          dsimp [D₀]
          exact Finset.single_le_sum
            (fun sa _ ↦ sq_nonneg (syncQIter γ α (fun k s a ↦ sNext k ω s a)
              (fun k s a ↦ yObs k ω s a) (Q₀ ω) t₀ sa - Qstar sa))
            (Finset.mem_univ sa')
        exact h1'.trans hD0_le_K
      have hY_bound :
          ‖(syncQProcess γ α sNext yObs Q₀ t ω - Qstar) - noiseAvg α W t₀ t ω‖ ≤
          ‖syncQProcess γ α sNext yObs Q₀ t₀ ω - Qstar‖ +
          (γ / (1 - γ)) * (Finset.Icc t₀ t).sup' (Finset.nonempty_Icc.mpr ht)
            (fun k ↦ ‖noiseAvg α W t₀ k ω‖) :=
        norm_sub_noiseAvg_le (ε := ε) hγ₀ hγ₁ hα₀ hα₁ P R C sNext yObs Q₀ t₀ ω ht
      have hsup_le : (Finset.Icc t₀ t).sup' (Finset.nonempty_Icc.mpr ht)
          (fun k ↦ ‖noiseAvg α W t₀ k ω‖) ≤ Real.sqrt K :=
        Finset.sup'_le (Finset.nonempty_Icc.mpr ht) _ hZk_le
      have hΔ_norm : ‖syncQProcess γ α sNext yObs Q₀ t ω - Qstar‖ ≤
          (1 / (1 - γ) + 1) * Real.sqrt K := by
        have htri : ‖syncQProcess γ α sNext yObs Q₀ t ω - Qstar‖ ≤
            ‖(syncQProcess γ α sNext yObs Q₀ t ω - Qstar) - noiseAvg α W t₀ t ω‖ +
            ‖noiseAvg α W t₀ t ω‖ := by
          simpa using norm_add_le
            ((syncQProcess γ α sNext yObs Q₀ t ω - Qstar) - noiseAvg α W t₀ t ω)
            (noiseAvg α W t₀ t ω)
        have hZt_le := hZk_le t (Finset.right_mem_Icc.mpr ht)
        have h1 : (γ / (1 - γ)) * (Finset.Icc t₀ t).sup' (Finset.nonempty_Icc.mpr ht)
            (fun k ↦ ‖noiseAvg α W t₀ k ω‖) ≤ (γ / (1 - γ)) * Real.sqrt K :=
          mul_le_mul_of_nonneg_left hsup_le (div_nonneg hγ₀ h1γ.le)
        have hcoeff : 1 + γ / (1 - γ) + 1 = 1 / (1 - γ) + 1 := by
          have hne : 1 - γ ≠ 0 := h1γ.ne'
          field_simp [hne]; ring
        calc
          ‖syncQProcess γ α sNext yObs Q₀ t ω - Qstar‖
            ≤ Real.sqrt K + (γ / (1 - γ)) * Real.sqrt K + Real.sqrt K := by linarith
          _ = (1 + γ / (1 - γ) + 1) * Real.sqrt K := by ring
          _ = (1 / (1 - γ) + 1) * Real.sqrt K := by rw [hcoeff]
      have hΔ_sq_sum : ∑ sa' : S × A,
          (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 ≤ C_d * K := by
        have hpw_sq : ∀ sa' : S × A,
            (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 ≤
              (1 / (1 - γ) + 1) ^ 2 * K := by
          intro sa'
          have hcoord : |syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa'| ≤
              (1 / (1 - γ) + 1) * Real.sqrt K :=
            (norm_le_pi_norm (syncQProcess γ α sNext yObs Q₀ t ω - Qstar) sa').trans hΔ_norm
          calc
            (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2
              = |syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa'| ^ 2 := (sq_abs _).symm
            _ ≤ ((1 / (1 - γ) + 1) * Real.sqrt K) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcoord 2
            _ = (1 / (1 - γ) + 1) ^ 2 * K := by rw [mul_pow, Real.sq_sqrt hK]
        calc
          ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2
            ≤ ∑ _sa' : S × A, (1 / (1 - γ) + 1) ^ 2 * K :=
              Finset.sum_le_sum fun sa' _ ↦ hpw_sq sa'
          _ = N_sa * ((1 / (1 - γ) + 1) ^ 2 * K) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ C_d * K := by
              dsimp [C_d]
              nlinarith [mul_nonneg hN_nn (mul_nonneg (sq_nonneg (1 / (1 - γ) + 1)) hK)]
      have hsum_pmr : 4 * ∑ sa : S × A, (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 ≤
          N_sa * (4 * ∑ sa : S × A, (perturbedMeanReward ε R C sa.1 sa.2) ^ 2) := by
        by_cases hne : Nonempty (S × A)
        · have h1 : (1 : ℝ) ≤ N_sa := by
            dsimp [N_sa]; exact_mod_cast Fintype.card_pos
          exact le_mul_of_one_le_left
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h1
        · have hemp : IsEmpty (S × A) := not_nonempty_iff.mp hne
          simp [N_sa]
      have hsum_W : ∑ sa : S × A, μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω ≤
          N_sa * C_w0 + N_sa * (C_w1 * C_d) * K := by
        calc
          ∑ sa : S × A, μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω
            ≤ ∑ sa : S × A,
                (4 * M_bdd ^ 2 + 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
                 16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
                 16 * γ ^ 2 * (C_d * K)) := by
              refine Finset.sum_le_sum fun sa hsa ↦ ?_
              have h3sa := h3 sa hsa
              have hmul : 16 * γ ^ 2 * ∑ sa' : S × A,
                  (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 ≤
                  16 * γ ^ 2 * (C_d * K) :=
                mul_le_mul_of_nonneg_left hΔ_sq_sum (by positivity)
              linarith
          _ = N_sa * (4 * M_bdd ^ 2 + 16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
                16 * γ ^ 2 * (C_d * K)) +
              4 * ∑ sa : S × A, (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]
              ring
          _ ≤ N_sa * C_w0 + N_sa * (C_w1 * C_d) * K := by
              dsimp only [C_w0, C_w1]
              linarith
      simp only [add_zero, one_mul]
      calc
        μ[U (t + 1) | ℱ t] ω
          ≤ U t ω + (α t) ^ 2 * ∑ sa : S × A, μ[fun ω' ↦ (W t ω' sa) ^ 2 | ℱ t] ω := h1
        _ ≤ U t ω + (α t) ^ 2 * (N_sa * C_w0 + N_sa * (C_w1 * C_d) * K) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsum_W (sq_nonneg _)) _
        _ = U t ω + (N_sa * C_w0 + N_sa * (C_w1 * C_d) * K) * (α t) ^ 2 := by ring
    · rw [Set.indicator_of_notMem hω, add_zero] at h1
      simp only [add_zero, one_mul]
      exact h1.trans (le_add_of_nonneg_right (by positivity))

/-- Uniform expectation bound $\mathbb{E}[\|Z_t^{\mathrm{stop}}\|_2^2] \le
(C_0 + C_1 K) \sum_{k=0}^\infty \alpha_{t_0 + k}^2$ from the almost-supermartingale property. -/
lemma integral_stoppedNoiseAvg_le {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {α : ℕ → ℝ} (hα_sq : Summable (fun t ↦ (α t) ^ 2))
    (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ) (Q₀ : Ω → S × A → ℝ)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hasm : ∀ (t₀ : ℕ) (K : ℝ), 0 ≤ K →
      let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
      let W := noiseTerm γ ε α P R C sNext yObs Q₀
      let D₀ : Ω → ℝ := fun ω ↦
        ∑ sa : S × A, (syncQProcess γ α sNext yObs Q₀ t₀ ω sa - Qstar sa) ^ 2
      let U : ℕ → Ω → ℝ := fun t ω ↦ ∑ sa : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa) ^ 2
      let ξ : ℕ → Ω → ℝ := fun t _ ↦ if t₀ ≤ t then (C₀ + C₁ * K) * (α t) ^ 2 else 0
      IsAlmostSupermartingale U (0 : ℕ → Ω → ℝ) (0 : ℕ → Ω → ℝ) ξ ℱ μ)
    (t₀ : ℕ) (K : ℝ) (hK : 0 ≤ K) (t : ℕ) :
    let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
    let W := noiseTerm γ ε α P R C sNext yObs Q₀
    let D₀ : Ω → ℝ := fun ω ↦ ∑ sa : S × A, (syncQProcess γ α sNext yObs Q₀ t₀ ω sa - Qstar sa) ^ 2
    ∫ ω, (∑ sa : S × A, (stoppedNoiseAvg α W D₀ t₀ K t ω sa) ^ 2) ∂μ ≤
      (C₀ + C₁ * K) * ∑' k : ℕ, (α (t₀ + k)) ^ 2 := by
  dsimp only
  let Qstar := optQValue P (perturbedMeanReward ε R C) hγ₀ hγ₁
  let W := noiseTerm γ ε α P R C sNext yObs Q₀
  let D₀ : Ω → ℝ := fun ω ↦ ∑ sa : S × A, (syncQProcess γ α sNext yObs Q₀ t₀ ω sa - Qstar sa) ^ 2
  let U : ℕ → Ω → ℝ := fun k ω ↦ ∑ sa : S × A, (stoppedNoiseAvg α W D₀ t₀ K k ω sa) ^ 2
  let ξ₀ : ℕ → ℝ := fun k ↦ if t₀ ≤ k then (C₀ + C₁ * K) * (α k) ^ 2 else 0
  let ξ : ℕ → Ω → ℝ := fun k _ ↦ ξ₀ k
  have h := hasm t₀ K hK
  have hint_step : ∀ k, ∫ ω, U (k + 1) ω ∂μ ≤ ∫ ω, U k ω ∂μ + ξ₀ k := by
    intro k
    have hce := h.condExp_le k
    have hrhs_int : Integrable (fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * U k ω -
        (0 : ℕ → Ω → ℝ) k ω + ξ k ω) μ := by
      have heq : (fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * U k ω -
          (0 : ℕ → Ω → ℝ) k ω + ξ k ω) = fun ω ↦ U k ω + ξ₀ k := by
        ext ω; simp [ξ]
      rw [heq]
      exact (h.integrable_V k).add (integrable_const (ξ₀ k))
    have h1 := integral_mono_ae integrable_condExp hrhs_int hce
    rw [integral_condExp (ℱ.le k)] at h1
    have h2 : ∫ ω, ((1 + (0 : ℕ → Ω → ℝ) k ω) * U k ω - (0 : ℕ → Ω → ℝ) k ω + ξ k ω) ∂μ =
        ∫ ω, U k ω ∂μ + ξ₀ k := by
      simp only [Pi.zero_apply, add_zero, one_mul, sub_zero, ξ]
      rw [integral_add (h.integrable_V k) (integrable_const _), integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hsum_bound : ∀ t, ∫ ω, U t ω ∂μ ≤ ∑ k ∈ Finset.range t, ξ₀ k := by
    intro t
    induction t with
    | zero =>
      have hU0 : U 0 = 0 := by ext ω; simp [U, stoppedNoiseAvg]
      simp [hU0]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      linarith [hint_step t]
  have hξ_summable : Summable ξ₀ := by
    refine Summable.of_nonneg_of_le (fun k ↦ by dsimp [ξ₀]; split_ifs <;> positivity)
      (fun k ↦ ?_) (hα_sq.mul_left (C₀ + C₁ * K))
    dsimp [ξ₀]; split_ifs
    · exact le_rfl
    · positivity
  have hle_tsum : ∑ k ∈ Finset.range t, ξ₀ k ≤ ∑' k, ξ₀ k :=
    hξ_summable.sum_le_tsum (Finset.range t) (fun k _ ↦ by dsimp [ξ₀]; split_ifs <;> positivity)
  have htsum_eq : ∑' k, ξ₀ k = (C₀ + C₁ * K) * ∑' k, (α (t₀ + k)) ^ 2 := by
    rw [← hξ_summable.sum_add_tsum_nat_add t₀]
    have hhead : ∑ k ∈ Finset.range t₀, ξ₀ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [ξ₀, not_le.mpr (Finset.mem_range.mp hk)]
    have htail : (fun k ↦ ξ₀ (k + t₀)) = fun k ↦ (C₀ + C₁ * K) * (α (t₀ + k)) ^ 2 := by
      ext k; simp [ξ₀, Nat.add_comm]
    rw [hhead, zero_add, htail, tsum_mul_left]
  exact (hsum_bound t).trans (hle_tsum.trans htsum_eq.le)

/-- Restart decomposition for `noiseAvg`: for `t₀ ≤ t₁ ≤ t`, `noiseAvg α W t₀ t` decomposes
into `noiseAvg α W t₁ t` plus `(∏_{j ∈ [t₁, t)} (1 - α_j)) • noiseAvg α W t₀ t₁`. -/
lemma noiseAvg_shift {S A Ω : Type*} (α : ℕ → ℝ) (W : ℕ → Ω → S × A → ℝ)
    {t₀ t₁ : ℕ} (ht₀₁ : t₀ ≤ t₁) (ω : Ω) {t : ℕ} (ht : t₁ ≤ t) :
    noiseAvg α W t₀ t ω = noiseAvg α W t₁ t ω +
      (∏ j ∈ Finset.Ico t₁ t, (1 - α j)) • noiseAvg α W t₀ t₁ ω := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [noiseAvg_eq_zero_of_le α W le_rfl ω]
  | succ t ht ih =>
    have hnot_lt₀ : ¬ t < t₀ := not_lt.mpr (ht₀₁.trans ht)
    have hnot_lt₁ : ¬ t < t₁ := not_lt.mpr ht
    ext sa
    simp only [noiseAvg, hnot_lt₀, hnot_lt₁, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [congr_fun ih sa, Finset.prod_Ico_succ_top ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end SyncQSupermartingale

end Papers.arxiv_2409_03237
