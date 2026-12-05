module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2406_06312.BiasMachine
public import Papers.arxiv_2406_06312.WindowAnalysis

import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Composite Finite-State Entropy Estimation Machine (`alg:ent_est`, `lem:bias_mach2`)

Formalization of the bias-machine linear readout lemma (`lem:bias_mach2`), the explicit
$n \cdot M \cdot (2M) \cdot S_{\mathrm{bias}}$-state composite entropy estimation machine
`entEstMachine` (`alg:ent_est`), and its epoch-level substochastic renewal decomposition in Tomer
Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Linear readout (`lem:bias_mach2`)**: `entBiasStates`, `rawEntEstimate`, `clampedEntEstimate`,
  `clampedEntEstimate_mem_Icc`, `abs_clampedEntEstimate_sub_le`, `lem_bias_mach2`.
- **Composite state space & machine (`alg:ent_est`)**: `entTotalStates`, `entTotalStates_pos`,
  `entStateEquiv`, `entStepTuplePMF`, `entEstMachine`, `entEstEstimator`.
- **Epoch-level lazy Samaniego matrix**: `epochBiasMatrix`, `epochBiasMatrix_isStochasticMatrix`,
  `samaniegoStationary_isStationaryMeasure_epochBiasMatrix`, `epochBiasMatrix_isPrimitive_of_pos`.
- **Epoch substochastic renewal decomposition**: `entProdEquiv`, `entEpochStayKernel`,
  `entEpochExitKernel`, `entEpochBiasKernel`, `entTransMatrix_prodEquiv_eq`,
  `perronRoot_entEpochStayKernel_lt_one`, `entEpochMu`, `sum_entEpochMu_mul_sum_exit_eq_one`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Bias-Machine Linear Readout (`lem:bias_mach2`) -/

section BiasMachineReadout

/-- Bias-machine state count `S_bias = ⌈4 M² / (β² δ)⌉ + 1` from Algorithm 3 (`alg:ent_est`). -/
def entBiasStates (M : ℕ) (β δ : ℝ) : ℕ :=
  Nat.ceil (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) + 1

lemma entBiasStates_def (M : ℕ) (β δ : ℝ) :
    entBiasStates M β δ = Nat.ceil (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) + 1 := by
  rfl

lemma entBiasStates_ge_two {M : ℕ} (hM : 1 ≤ M) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    2 ≤ entBiasStates M β δ := by
  rw [entBiasStates_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpos : 0 < 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) := by positivity
  have hceil : 1 ≤ Nat.ceil (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) := Nat.ceil_pos.mpr hpos
  omega

lemma entBiasStates_sub_one_ge {M : ℕ} (hM : 1 ≤ M) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) ≤ ((entBiasStates M β δ - 1 : ℕ) : ℝ) := by
  rw [entBiasStates_def]
  have _ := hM; have _ := hβ; have _ := hδ
  simpa using Nat.le_ceil (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ))

lemma entBiasStates_le (M : ℕ) {β δ : ℝ} (hδ : 0 ≤ δ) :
    (entBiasStates M β δ : ℝ) ≤ 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2 := by
  rw [entBiasStates_def, Nat.cast_add, Nat.cast_one]
  have hnn : 0 ≤ 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) := by positivity
  linarith [Nat.ceil_lt_add_one hnn]

/-- Unclamped linear entropy readout `Ĥ_raw(s) = 2M · (p̂(s) - a)` (`alg:ent_est`, line 318). -/
def rawEntEstimate (M S_bias : ℕ) (s : Fin S_bias) : ℝ :=
  2 * (M : ℝ) * (samaniegoEstimate S_bias s - entEstOffset M)

lemma rawEntEstimate_def (M S_bias : ℕ) (s : Fin S_bias) :
    rawEntEstimate M S_bias s = 2 * (M : ℝ) * (samaniegoEstimate S_bias s - entEstOffset M) := by
  rfl

/-- Clamped entropy readout `Ĥ(s) = min(log₂ n, max(0, Ĥ_raw(s))) ∈ [0, log₂ n]`. -/
def clampedEntEstimate (n M S_bias : ℕ) (s : Fin S_bias) : ℝ :=
  max 0 (min (Real.logb 2 n) (rawEntEstimate M S_bias s))

lemma clampedEntEstimate_def (n M S_bias : ℕ) (s : Fin S_bias) :
    clampedEntEstimate n M S_bias s =
      max 0 (min (Real.logb 2 n) (rawEntEstimate M S_bias s)) := by
  rfl

lemma clampedEntEstimate_mem_Icc {n : ℕ} (hn : 1 ≤ n) (M S_bias : ℕ) (s : Fin S_bias) :
    clampedEntEstimate n M S_bias s ∈ Set.Icc (0 : ℝ) (Real.logb 2 n) := by
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  rw [clampedEntEstimate_def]
  exact ⟨le_max_left _ _, max_le hlog (min_le_left _ _)⟩

lemma abs_clampedEntEstimate_sub_le {n M S_bias : ℕ} {h : ℝ}
    (hh : h ∈ Set.Icc (0 : ℝ) (Real.logb 2 n)) (s : Fin S_bias) :
    |clampedEntEstimate n M S_bias s - h| ≤ |rawEntEstimate M S_bias s - h| := by
  rw [clampedEntEstimate_def]
  set r := rawEntEstimate M S_bias s
  rcases le_total r 0 with hr0 | hr0
  · have hlog : 0 ≤ Real.logb 2 n := hh.1.trans hh.2
    rw [min_eq_right (hr0.trans hlog), max_eq_left hr0,
      abs_of_nonpos (sub_nonpos.mpr hh.1), abs_of_nonpos (sub_nonpos.mpr (hr0.trans hh.1))]
    linarith
  · rcases le_total r (Real.logb 2 n) with hrL | hrL
    · rw [min_eq_right hrL, max_eq_right hr0]
    · have hlog : 0 ≤ Real.logb 2 n := hh.1.trans hh.2
      rw [min_eq_left hrL, max_eq_right hlog,
        abs_of_nonneg (sub_nonneg.mpr hh.2), abs_of_nonneg (sub_nonneg.mpr (hh.2.trans hrL))]
      linarith

/-- Stationary and asymptotic `lem:bias_mach2` (`EntropyPaper.tex`,
lines 532–547): for `1 ≤ M`, `S_bias = entBiasStates M β δ`, and `θ = a + (H + b)/(2M) ∈ [0, 1]`,
both the stationary Chebyshev error probability and the `biasEstMachine` asymptotic limsup error
probability satisfy `Pr(|Ĥ_raw(s) - (H + b)| > β) ≤ δ` (and hence also for clamped `Ĥ`). -/
theorem lem_bias_mach2 {M : ℕ} (hM : 1 ≤ M) {β δ θ H b : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_eq : θ = entEstOffset M + (H + b) / (2 * (M : ℝ))) :
    (by classical exact ∑ s : Fin (entBiasStates M β δ),
      if |rawEntEstimate M (entBiasStates M β δ) s - (H + b)| > β then
        samaniegoStationary (entBiasStates M β δ) θ s
      else 0) ≤ δ ∧
    Filter.limsup (fun t : ℕ ↦ by
      classical exact ∑ s : Fin (entBiasStates M β δ),
        if |rawEntEstimate M (entBiasStates M β δ) s - (H + b)| > β then
          ((biasEstMachine (entBiasStates M β δ) (entBiasStates_ge_two hM hβ hδ)).stateDist
            (bernoulliPMF θ hθ0 hθ1) t s).toReal
        else 0) Filter.atTop ≤ δ := by
  classical
  set S_b := entBiasStates M β δ
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two hM hβ hδ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hdiff_eq : ∀ s : Fin S_b,
      rawEntEstimate M S_b s - (H + b) =
        2 * (M : ℝ) * (samaniegoEstimate S_b s - θ) := fun s ↦ by
    rw [rawEntEstimate_def, hθ_eq]
    field_simp [h2M_pos.ne']
    ring
  have hgt_iff : ∀ s : Fin S_b,
      (|rawEntEstimate M S_b s - (H + b)| > β) ↔
        (|samaniegoEstimate S_b s - θ| > β / (2 * (M : ℝ))) := fun s ↦ by
    rw [hdiff_eq s, abs_mul, abs_of_pos h2M_pos, gt_iff_lt, gt_iff_lt, div_lt_iff₀ h2M_pos]
    constructor <;> intro h <;> linarith
  have hβM : 0 < β / (2 * (M : ℝ)) := div_pos hβ h2M_pos
  have hSb_bound :
      1 / (4 * ((S_b - 1 : ℕ) : ℝ)) ≤ (β / (2 * (M : ℝ))) ^ 2 * δ := by
    have hceil : 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) ≤ ((S_b - 1 : ℕ) : ℝ) :=
      entBiasStates_sub_one_ge hM hβ hδ
    have hSb_pos : (0 : ℝ) < ((S_b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : 4 * (M : ℝ) ^ 2 ≤ ((S_b - 1 : ℕ) : ℝ) * (β ^ 2 * δ) :=
      (div_le_iff₀ (by positivity)).mp hceil
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h4eq : (2 * (M : ℝ)) ^ 2 = 4 * (M : ℝ) ^ 2 := by ring
    rw [h4eq]
    have h1 : 1 ≤ 4 * (M : ℝ) ^ 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      nlinarith
    have hle_m : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (4 * (M : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (M : ℝ)]
    have hle_rhs : (M : ℝ) ^ 2 ≤ β ^ 2 / (4 * (M : ℝ) ^ 2) * δ * (4 * ((S_b - 1 : ℕ) : ℝ)) *
        (M : ℝ) ^ 2 := by
      have hid : β ^ 2 / (4 * (M : ℝ) ^ 2) * δ * (4 * ((S_b - 1 : ℕ) : ℝ)) * (M : ℝ) ^ 2 =
          ((S_b - 1 : ℕ) : ℝ) * (β ^ 2 * δ) := by
        field_simp [hM_pos.ne']
      rw [hid]
      nlinarith [sq_nonneg (M : ℝ)]
    exact le_of_mul_le_mul_right (hle_rhs.trans' (by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      nlinarith)) (sq_pos_of_pos hM_pos)
  have hstat := samaniego_chebyshev_bound hSb2 hθ0 hθ1 hβM hSb_bound
  have hlim := biasEst_limsup_errProb_le hSb2 hθ0 hθ1 hβM hSb_bound
  have hstat_eq :
      (∑ s : Fin S_b, if |rawEntEstimate M S_b s - (H + b)| > β then
        samaniegoStationary S_b θ s else 0) =
      ∑ s : Fin S_b, if |samaniegoEstimate S_b s - θ| > β / (2 * (M : ℝ)) then
        samaniegoStationary S_b θ s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp only [hgt_iff s]
  have hlim_eq :
      (fun t : ℕ ↦ ∑ s : Fin S_b, if |rawEntEstimate M S_b s - (H + b)| > β then
        ((biasEstMachine S_b hSb2).stateDist (bernoulliPMF θ hθ0 hθ1) t s).toReal else 0) =
      (fun t : ℕ ↦ ∑ s : Fin S_b, if |samaniegoEstimate S_b s - θ| > β / (2 * (M : ℝ)) then
        ((biasEstMachine S_b hSb2).stateDist (bernoulliPMF θ hθ0 hθ1) t s).toReal else 0) :=
    funext fun t ↦ Finset.sum_congr rfl fun s _ ↦ by simp only [hgt_iff s]
  exact ⟨hstat_eq ▸ hstat, hlim_eq ▸ hlim⟩

end BiasMachineReadout

/-! ### 2. Composite Finite-State Machine (`alg:ent_est`) -/

section CompositeEntropyMachine

/-- Total state count `S = n · M · (2M) · S_bias` of Algorithm 3 (`alg:ent_est`, line 358). -/
def entTotalStates (n : ℕ) (c β δ : ℝ) : ℕ :=
  let M := clockStates n c
  n * (M * (2 * M * entBiasStates M β δ))

lemma entTotalStates_def (n : ℕ) (c β δ : ℝ) :
    entTotalStates n c β δ =
      n * (clockStates n c * (2 * clockStates n c * entBiasStates (clockStates n c) β δ)) := by
  rfl

lemma entTotalStates_pos {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) :
    0 < entTotalStates n c β δ := by
  rw [entTotalStates_def]
  have hM : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb : 1 ≤ entBiasStates (clockStates n c) β δ := Nat.succ_pos _
  positivity

/-- Canonical product equivalence between composite memory tuples `(x_reg, clk, cnt, sb)` and
`Fin (entTotalStates n c β δ)`. -/
def entStateEquiv (n : ℕ) (c β δ : ℝ) :
    Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) ×
      Fin (entBiasStates (clockStates n c) β δ) ≃ Fin (entTotalStates n c β δ) :=
  (Equiv.prodCongr (Equiv.refl (Fin n))
    (Equiv.prodCongr (Equiv.refl (Fin (clockStates n c))) finProdFinEquiv)).trans
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv)

/-- Composite transition law of Algorithm 3 (`alg:ent_est`) on product tuples
`(x_reg, clk, cnt, sb)`:
- `clk = 0`: start of a fresh epoch; stores `x_reg' = x_in`, initializes `cnt' = 1`
  (`C_{N_x} = 1`), and runs stage `1` of the Morris clock (`p = 1/2`): if `M = 2` and clock
  advances, the epoch ends immediately (`C_{N_x} = 1 < 2M`), resetting `(0, 0, 0)` and feeding
  `Bern(1 - 1 / (2M))` to `biasEstMachine`; otherwise transitions to `clk' = 2` (advance) or
  `clk' = 1` (stay) with `cnt' = 1` and unchanged `sb`.
- `1 ≤ clk`: advances `cnt` via `morrisStep` when `x_in = x_reg` (mapping `2M - 1 ↦ 0` for
  saturation `C ≥ 2M`, and absorbing at `0` once saturated), and independently advances the
  clock `clk` with probability `2^{-clk}`: if `clk + 1 < M`, moves to `clk + 1`; if
  `clk + 1 = M`, concludes the epoch, resetting `(0, 0, 0)` and either updating `sb` with
  `Bern(1 - cnt' / (2M))` (when `1 ≤ cnt' < 2M`) or leaving `sb` unchanged (when saturated
  `cnt' = 0`). -/
def entStepTuplePMF {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (st : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) ×
      Fin (entBiasStates (clockStates n c) β δ))
    (x_in : Fin n) :
    PMF (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) ×
      Fin (entBiasStates (clockStates n c) β δ)) :=
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let z0 : Fin n := ⟨0, by omega⟩
  let clk0 : Fin M := ⟨0, by omega⟩
  let clk1 : Fin M := ⟨1, by omega⟩
  let cnt0 : Fin (2 * M) := ⟨0, by omega⟩
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  let finishEpoch (cnt' : Fin (2 * M)) (sb : Fin S_b) :
      PMF (Fin n × Fin M × Fin (2 * M) × Fin S_b) :=
    if h0 : cnt'.val = 0 then
      PMF.pure (z0, clk0, cnt0, sb)
    else
      have hu0 : 0 ≤ 1 - (cnt'.val : ℝ) / (2 * (M : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast cnt'.isLt.le
      have hu1 : 1 - (cnt'.val : ℝ) / (2 * (M : ℝ)) ≤ 1 := by
        rw [sub_le_self_iff]
        positivity
      ((bernoulliPMF (1 - (cnt'.val : ℝ) / (2 * (M : ℝ))) hu0 hu1).bind
        ((biasEstMachine S_b hSb2).transition sb)).map fun sb' ↦ (z0, clk0, cnt0, sb')
  let p_adv1 : ℝ := (2 : ℝ) ^ (-(1 : ℤ))
  have hp1_0 : 0 ≤ p_adv1 := by positivity
  have hp1_1 : p_adv1 ≤ 1 := by norm_num [p_adv1]
  if hclk0 : st.2.1.val = 0 then
    (bernoulliPMF p_adv1 hp1_0 hp1_1).bind fun adv ↦
      if adv then
        if hM_eq2 : 2 < M then
          PMF.pure (x_in, ⟨2, hM_eq2⟩, cnt1, st.2.2.2)
        else
          finishEpoch cnt1 st.2.2.2
      else
        PMF.pure (x_in, clk1, cnt1, st.2.2.2)
  else
    let x_reg := st.1
    let clk := st.2.1
    let cnt := st.2.2.1
    let sb := st.2.2.2
    let nextCnt : PMF (Fin (2 * M)) :=
      if x_in = x_reg then
        if hcnt0 : cnt.val = 0 then
          PMF.pure cnt0
        else
          let q_cnt : ℝ := (2 : ℝ) ^ (-(cnt.val : ℤ))
          have hqc0 : 0 ≤ q_cnt := by positivity
          have hqc1 : q_cnt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          (bernoulliPMF q_cnt hqc0 hqc1).map fun inc ↦
            if inc then
              if hlt : cnt.val + 1 < 2 * M then ⟨cnt.val + 1, hlt⟩ else cnt0
            else
              cnt
      else
        PMF.pure cnt
    let p_clk : ℝ := (2 : ℝ) ^ (-(clk.val : ℤ))
    have hpc0 : 0 ≤ p_clk := by positivity
    have hpc1 : p_clk ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    nextCnt.bind fun cnt' ↦
      (bernoulliPMF p_clk hpc0 hpc1).bind fun adv ↦
        if adv then
          if hnext : clk.val + 1 < M then
            PMF.pure (x_reg, ⟨clk.val + 1, hnext⟩, cnt', sb)
          else
            finishEpoch cnt' sb
        else
          PMF.pure (x_reg, clk, cnt', sb)

/-- The finite-state entropy estimation machine (`alg:ent_est`) with `entTotalStates n c β δ`
states over input alphabet `Fin n`. -/
def entEstMachine {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    FiniteStateMachine (entTotalStates n c β δ) (Fin n) where
  init := entStateEquiv n c β δ (⟨0, by omega⟩, ⟨0, by
    have := clockStates_ge_two hn hc; omega⟩, ⟨0, by
    have := clockStates_ge_two hn hc; omega⟩, ⟨0, by simp [entBiasStates]⟩)
  transition s x_in :=
    (entStepTuplePMF hn hc hβ hδ ((entStateEquiv n c β δ).symm s) x_in).map
      (entStateEquiv n c β δ)

/-- The `entTotalStates n c β δ`-state `EntropyEstimator` bundling `entEstMachine` and
`clampedEntEstimate`. -/
def entEstEstimator {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    EntropyEstimator (entTotalStates n c β δ) n where
  machine := entEstMachine hn hc hβ hδ
  estimate s :=
    clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ)
      ((entStateEquiv n c β δ).symm s).2.2.2
  estimate_mem s :=
    clampedEntEstimate_mem_Icc (by omega : 1 ≤ n) (clockStates n c)
      (entBiasStates (clockStates n c) β δ) ((entStateEquiv n c β δ).symm s).2.2.2

lemma entEstEstimator_machine {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) :
    (entEstEstimator hn hc hβ hδ).machine = entEstMachine hn hc hβ hδ := by
  rfl

lemma entEstEstimator_estimate_apply {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (s : Fin (entTotalStates n c β δ)) :
    (entEstEstimator hn hc hβ hδ).estimate s =
      clampedEntEstimate n (clockStates n c) (entBiasStates (clockStates n c) β δ)
        ((entStateEquiv n c β δ).symm s).2.2.2 := by
  rfl

end CompositeEntropyMachine

/-! ### 3. Epoch-Level Lazy Samaniego Bias Matrix and Stationary Convergence -/

section EpochAnalysis

/-- Epoch-level lazy Samaniego transition matrix on `Fin S_b`:
with probability `q` (no counter saturation) performs one `samaniegoMatrix S_b θ` step;
with probability `1 - q` (counter saturation) stays unchanged. -/
def epochBiasMatrix (S_b : ℕ) (q θ : ℝ) : Matrix (Fin S_b) (Fin S_b) ℝ :=
  q • samaniegoMatrix S_b θ + (1 - q) • (1 : Matrix (Fin S_b) (Fin S_b) ℝ)

lemma epochBiasMatrix_def (S_b : ℕ) (q θ : ℝ) :
    epochBiasMatrix S_b q θ =
      q • samaniegoMatrix S_b θ + (1 - q) • (1 : Matrix (Fin S_b) (Fin S_b) ℝ) := by
  rfl

@[simp, grind =]
lemma epochBiasMatrix_apply (S_b : ℕ) (q θ : ℝ) (i j : Fin S_b) :
    epochBiasMatrix S_b q θ i j =
      q * samaniegoMatrix S_b θ i j + (if i = j then 1 - q else 0) := by
  simp [epochBiasMatrix_def, Matrix.one_apply]

theorem epochBiasMatrix_isStochasticMatrix {S_b : ℕ} (hSb : 2 ≤ S_b)
    {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsStochasticMatrix (epochBiasMatrix S_b q θ) := by
  have hP := samaniegoMatrix_isStochasticMatrix hSb hθ0 hθ1
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [epochBiasMatrix_apply]
    have h1 := hP.nonneg i j
    split_ifs
    · have : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      positivity
    · positivity
  · simp_rw [epochBiasMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hP.row_sum i,
      mul_one, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
    ring

theorem samaniegoStationary_isStationaryMeasure_epochBiasMatrix {S_b : ℕ} (hSb : 2 ≤ S_b)
    (q : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsStationaryMeasure (epochBiasMatrix S_b q θ) (samaniegoStationary S_b θ) := by
  have hstat := (isStationaryMeasure_iff _ _).mp
    (samaniegoStationary_isStationaryMeasure hSb hθ0 hθ1)
  rw [isStationaryMeasure_iff, epochBiasMatrix_def, Matrix.vecMul_add, Matrix.vecMul_smul,
    Matrix.vecMul_smul, hstat, Matrix.vecMul_one, ← add_smul, add_sub_cancel, one_smul]

theorem epochBiasMatrix_isPrimitive_of_pos {S_b : ℕ} (hSb : 2 ≤ S_b)
    {q θ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (epochBiasMatrix S_b q θ).IsPrimitive := by
  let A := epochBiasMatrix S_b q θ
  have hStoch := epochBiasMatrix_isStochasticMatrix hSb hq0.le hq1 hθ0.le hθ1.le
  have hSamPrim := samaniegoMatrix_isPrimitive_of_pos hSb hθ0 hθ1
  have hSamIrr : (samaniegoMatrix S_b θ).IsIrreducible := hSamPrim.isIrreducible
  have hSamStoch := samaniegoMatrix_isStochasticMatrix hSb hθ0.le hθ1.le
  have hle : ∀ i j : Fin S_b, q * samaniegoMatrix S_b θ i j ≤ A i j := fun i j ↦ by
    dsimp [A]
    rw [epochBiasMatrix_apply]
    have : 0 ≤ (if i = j then 1 - q else 0) := by
      split_ifs <;> [exact sub_nonneg.mpr hq1; exact le_rfl]
    linarith
  have hpow_le : ∀ (k : ℕ) (i j : Fin S_b),
      q ^ k * (samaniegoMatrix S_b θ ^ k) i j ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, pow_zero, one_mul]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have h1 : q ^ k * (samaniegoMatrix S_b θ ^ k) i m ≤ (A ^ k) i m := ih i m
      have h2 : q * samaniegoMatrix S_b θ m j ≤ A m j := hle m j
      have hn1 : 0 ≤ q ^ k * (samaniegoMatrix S_b θ ^ k) i m :=
        mul_nonneg (pow_nonneg hq0.le k) ((hSamStoch.pow k).nonneg i m)
      have hn2 : 0 ≤ q * samaniegoMatrix S_b θ m j :=
        mul_nonneg hq0.le (hSamStoch.nonneg m j)
      calc q ^ k * q * ((samaniegoMatrix S_b θ ^ k) i m * samaniegoMatrix S_b θ m j)
          = (q ^ k * (samaniegoMatrix S_b θ ^ k) i m) * (q * samaniegoMatrix S_b θ m j) := by
            ring
        _ ≤ (A ^ k) i m * A m j := mul_le_mul h1 h2 hn2 ((hStoch.pow k).nonneg i m)
  obtain ⟨K, hKpos, hKall⟩ := hSamPrim.exists_pos_pow
  refine ⟨hStoch.nonneg, K, hKpos, fun i j ↦ ?_⟩
  have hpos : 0 < q ^ K * (samaniegoMatrix S_b θ ^ K) i j :=
    mul_pos (pow_pos hq0 K) (hKall i j)
  exact lt_of_lt_of_le hpos (hpow_le K i j)

end EpochAnalysis

/-! ### 4. Epoch Block Decomposition and Substochastic Renewal Kernel -/

section EpochBlockDecomposition

/-- Product equivalence grouping the intra-epoch tuple `U = Fin n × Fin M × Fin (2 * M)` and the
bias-machine register `Fin S_b` against `Fin (entTotalStates n c β δ)`. -/
def entProdEquiv (n : ℕ) (c β δ : ℝ) :
    (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ) ≃ Fin (entTotalStates n c β δ) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)).trans (entStateEquiv n c β δ))

lemma entProdEquiv_apply (n : ℕ) (c β δ : ℝ)
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb : Fin (entBiasStates (clockStates n c) β δ)) :
    entProdEquiv n c β δ (u, sb) = entStateEquiv n c β δ (u.1, u.2.1, u.2.2, sb) := by
  rfl

/-- Canonical epoch-start state `u₀ = (0, 0, 0)` in `Fin n × Fin M × Fin (2 * M)`. -/
def entInitEpochU {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) :=
  let M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

lemma entInitEpochU_def {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    entInitEpochU hn hc =
      let M := clockStates n c
      have hM2 : 2 ≤ M := clockStates_ge_two hn hc
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) := by
  rfl

lemma entEstMachine_init_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    (entEstMachine hn hc hβ hδ).init =
      entProdEquiv n c β δ (entInitEpochU hn hc, ⟨0, by simp [entBiasStates]⟩) := by
  rfl

/-- Marginal one-step transition of the truncated Morris counter `cnt : Fin (2 * M)` when the
clock is in phase `1 ≤ clk` under i.i.d. draws `x_in ~ p` given stored symbol `x_reg`. -/
def entNextCntPMF {n M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n)) (x_reg : Fin n)
    (cnt : Fin (2 * M)) : PMF (Fin (2 * M)) :=
  p.bind fun x_in ↦
    if x_in = x_reg then
      if cnt.val = 0 then
        PMF.pure ⟨0, by omega⟩
      else
        let q_cnt : ℝ := (2 : ℝ) ^ (-(cnt.val : ℤ))
        have hqc0 : 0 ≤ q_cnt := by positivity
        have hqc1 : q_cnt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        (bernoulliPMF q_cnt hqc0 hqc1).map fun inc ↦
          if inc then
            if hlt : cnt.val + 1 < 2 * M then ⟨cnt.val + 1, hlt⟩ else ⟨0, by omega⟩
          else cnt
    else PMF.pure cnt

lemma entNextCntPMF_def {n M : ℕ} (hM : 2 ≤ M) (p : PMF (Fin n)) (x_reg : Fin n)
    (cnt : Fin (2 * M)) :
    entNextCntPMF hM p x_reg cnt =
      p.bind fun x_in ↦
        if x_in = x_reg then
          if cnt.val = 0 then
            PMF.pure ⟨0, by omega⟩
          else
            let q_cnt : ℝ := (2 : ℝ) ^ (-(cnt.val : ℤ))
            (bernoulliPMF q_cnt (by positivity)
              (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
                if inc then
                  if hlt : cnt.val + 1 < 2 * M then ⟨cnt.val + 1, hlt⟩ else ⟨0, by omega⟩
                else cnt
        else PMF.pure cnt := by
  rfl

/-- Intra-epoch clock substochastic transition matrix on `Fin M` for `1 ≤ c`. -/
def clkStayKernel (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun c c' ↦
    if c.val = 0 then 0
    else
      (if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0) +
      (if h : c.val + 1 < M then
        if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0
       else 0)

lemma clkStayKernel_apply (M : ℕ) (c c' : Fin M) :
    clkStayKernel M c c' =
      if c.val = 0 then 0
      else
        (if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0) +
        (if h : c.val + 1 < M then
          if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0
         else 0) := by
  rfl

lemma clkStayKernel_apply_zero {M : ℕ} (hM : 1 ≤ M) (c : Fin M) :
    clkStayKernel M c ⟨0, hM⟩ = 0 := by
  rw [clkStayKernel_apply]
  by_cases h0 : c.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hne1 : (⟨0, hM⟩ : Fin M) ≠ c := fun h ↦ h0 (congrArg Fin.val h).symm
    simp only [hne1, ↓reduceIte, zero_add]
    split_ifs with hnext h2
    · exact absurd (congrArg Fin.val h2) (by simp)
    · rfl
    · rfl

/-- Clock exit probability at state `c : Fin M`. -/
def clkExitVec (M : ℕ) (c : Fin M) : ℝ :=
  if c.val + 1 = M then (2 : ℝ) ^ (-(c.val : ℤ)) else 0

lemma clkExitVec_def (M : ℕ) (c : Fin M) :
    clkExitVec M c = if c.val + 1 = M then (2 : ℝ) ^ (-(c.val : ℤ)) else 0 := by
  rfl

/-- Intra-epoch substochastic kernel `Q_ep` on `U = Fin n × Fin M × Fin (2 * M)` describing
non-resetting steps of `entEstMachine`. -/
def entEpochStayKernel {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n)) :
    Matrix (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
      (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ℝ :=
  let M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  let clk1 : Fin M := ⟨1, by omega⟩
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  Matrix.of fun u u' ↦
    if u.2.1.val = 0 then
      if u'.2.2 = cnt1 then
        (p u'.1).toReal * (1 / 2 : ℝ) *
          ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < M then if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0))
      else 0
    else
      (if u'.1 = u.1 then 1 else 0) *
        (entNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
        clkStayKernel M u.2.1 u'.2.1

lemma entEpochStayKernel_apply {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entEpochStayKernel hn hc p u u' =
      if u.2.1.val = 0 then
        if u'.2.2 = ⟨1, by have := clockStates_ge_two hn hc; omega⟩ then
          (p u'.1).toReal * (1 / 2 : ℝ) *
            ((if u'.2.1 = ⟨1, by have := clockStates_ge_two hn hc; omega⟩ then 1 else 0) +
              (if h : 2 < clockStates n c then
                if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0))
        else 0
      else
        (if u'.1 = u.1 then 1 else 0) *
          (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 u'.2.2).toReal *
          clkStayKernel (clockStates n c) u.2.1 u'.2.1 := by
  rfl

/-- Epoch-completion kernel `R_ep k u` giving the probability that one step from `u` terminates
the epoch with final counter value `k : Fin (2 * M)`. -/
def entEpochExitKernel {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (k : Fin (2 * clockStates n c))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) : ℝ :=
  let M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  if u.2.1.val = 0 then
    if 2 < M then 0 else (1 / 2 : ℝ) * (if k = cnt1 then 1 else 0)
  else
    clkExitVec M u.2.1 * (entNextCntPMF hM2 p u.1 u.2.2 k).toReal

lemma entEpochExitKernel_apply {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (k : Fin (2 * clockStates n c))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entEpochExitKernel hn hc p k u =
      if u.2.1.val = 0 then
        if 2 < clockStates n c then 0
        else (1 / 2 : ℝ) * (if k = ⟨1, by have := clockStates_ge_two hn hc; omega⟩ then 1 else 0)
      else
        clkExitVec (clockStates n c) u.2.1 *
          (entNextCntPMF (clockStates_ge_two hn hc) p u.1 u.2.2 k).toReal := by
  rfl

/-- Bias-register transition matrix `B k` applied upon epoch completion with truncated counter
output `k : Fin (2 * M)` (`1` on saturation `k = 0`, `samaniegoMatrix S_b (1 - k/(2M))` else). -/
def entEpochBiasKernel (M S_b : ℕ) (k : Fin (2 * M)) : Matrix (Fin S_b) (Fin S_b) ℝ :=
  if k.val = 0 then (1 : Matrix (Fin S_b) (Fin S_b) ℝ)
  else samaniegoMatrix S_b (1 - (k.val : ℝ) / (2 * (M : ℝ)))

lemma entEpochBiasKernel_def (M S_b : ℕ) (k : Fin (2 * M)) :
    entEpochBiasKernel M S_b k =
      if k.val = 0 then (1 : Matrix (Fin S_b) (Fin S_b) ℝ)
      else samaniegoMatrix S_b (1 - (k.val : ℝ) / (2 * (M : ℝ))) := by
  rfl

private lemma transMatrix_bernoulli_apply {S_b : ℕ} (hSb : 2 ≤ S_b)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (sb sb' : Fin S_b) :
    (((bernoulliPMF θ h0 h1).bind ((biasEstMachine S_b hSb).transition sb)) sb').toReal =
      samaniegoMatrix S_b θ sb sb' := by
  rw [← biasEstMachine_transMatrix_bernoulliPMF hSb h0 h1, FiniteStateMachine.transMatrix_apply,
    PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun b _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (PMF.apply_ne_top _ sb'))]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

private lemma bernoulli_bind_toReal {α : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g : Bool → PMF α) (y : α) :
    (((bernoulliPMF q hq0 hq1).bind g) y).toReal =
      q * (g true y).toReal + (1 - q) * (g false y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]

private lemma entEpochStayKernel_apply_u0_col {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entEpochStayKernel hn hc p u (entInitEpochU hn hc) = 0 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  rw [entEpochStayKernel_apply, entInitEpochU_def]
  dsimp only
  by_cases hu0 : u.2.1.val = 0
  · have hne : (⟨0, by omega⟩ : Fin (2 * clockStates n c)) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    simp only [hu0, ↓reduceIte, hne]
  · simp only [hu0, ↓reduceIte, clkStayKernel_apply_zero (by omega : 1 ≤ clockStates n c),
      mul_zero]

/-- Exact block renewal formula for the transition matrix of `entEstMachine` under `entProdEquiv`:
`P((u, sb), (u', sb')) = Q_ep(u, u') · 1_{sb = sb'} + 1_{u' = u₀} · ∑ k, R_ep(k, u) · B_k(sb, sb')`.
-/
theorem entTransMatrix_prodEquiv_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (u u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb sb' : Fin (entBiasStates (clockStates n c) β δ)) :
    ((entEstMachine hn hc hβ hδ).transMatrix p)
        (entProdEquiv n c β δ (u, sb)) (entProdEquiv n c β δ (u', sb')) =
      entEpochStayKernel hn hc p u u' * (if sb = sb' then 1 else 0) +
        if u' = entInitEpochU hn hc then
          ∑ k : Fin (2 * clockStates n c),
            entEpochExitKernel hn hc p k u *
              entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb'
        else 0 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  let z0 : Fin n := ⟨0, by omega⟩
  let clk0 : Fin (clockStates n c) := ⟨0, by omega⟩
  let clk1 : Fin (clockStates n c) := ⟨1, by omega⟩
  let cnt0 : Fin (2 * clockStates n c) := ⟨0, by omega⟩
  let cnt1 : Fin (2 * clockStates n c) := ⟨1, by omega⟩
  have hbias0 : ∀ k : Fin (2 * clockStates n c),
      0 ≤ 1 - (k.val : ℝ) / (2 * (clockStates n c : ℝ)) := fun k ↦ by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast k.isLt.le
  have hbias1 : ∀ k : Fin (2 * clockStates n c),
      1 - (k.val : ℝ) / (2 * (clockStates n c : ℝ)) ≤ 1 := fun k ↦ by
    rw [sub_le_self_iff]; positivity
  let finishEpoch (k : Fin (2 * clockStates n c))
      (sb₁ : Fin (entBiasStates (clockStates n c) β δ)) :
      PMF (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) ×
        Fin (entBiasStates (clockStates n c) β δ)) :=
    if h0 : k.val = 0 then PMF.pure (z0, clk0, cnt0, sb₁)
    else
      ((bernoulliPMF (1 - (k.val : ℝ) / (2 * (clockStates n c : ℝ)))
          (hbias0 k) (hbias1 k)).bind
        ((biasEstMachine (entBiasStates (clockStates n c) β δ) hSb2).transition sb₁)).map
          fun sb₂ ↦ (z0, clk0, cnt0, sb₂)
  have hfin_eval : ∀ (k : Fin (2 * clockStates n c))
      (sb₁ : Fin (entBiasStates (clockStates n c) β δ)),
      (finishEpoch k sb₁ (u'.1, u'.2.1, u'.2.2, sb')).toReal =
        (if u' = entInitEpochU hn hc then 1 else 0) *
          entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb₁ sb' :=
      fun k sb₁ ↦ by
    dsimp only [finishEpoch]
    rw [entEpochBiasKernel_def]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte, ↓reduceIte, Matrix.one_apply, PMF.pure_apply,
        Prod.mk.injEq]
      by_cases hu' : u' = entInitEpochU hn hc
      · have hz1 : u'.1 = z0 := congrArg Prod.fst hu'
        have hz2 : u'.2.1 = clk0 := congrArg (fun t ↦ t.2.1) hu'
        have hz3 : u'.2.2 = cnt0 := congrArg (fun t ↦ t.2.2) hu'
        by_cases hsb : sb₁ = sb'
        · subst hsb; rw [hz1, hz2, hz3]; simp [hu']
        · rw [hz1, hz2, hz3]; simp [hu', hsb, Ne.symm hsb]
      · have hne : ¬ (u'.1 = z0 ∧ u'.2.1 = clk0 ∧ u'.2.2 = cnt0) := fun ⟨h1, h2, h3⟩ ↦
          hu' (Prod.ext h1 (Prod.ext h2 h3))
        have hfalse : ¬ (u'.1 = z0 ∧ u'.2.1 = clk0 ∧ u'.2.2 = cnt0 ∧ sb' = sb₁) :=
          fun ⟨h1, h2, h3, _⟩ ↦ hne ⟨h1, h2, h3⟩
        simp [hu', hfalse]
    · simp only [hk0, ↓reduceDIte, ↓reduceIte]
      rw [PMF.map_apply]
      by_cases hu' : u' = entInitEpochU hn hc
      · have hz1 : u'.1 = z0 := congrArg Prod.fst hu'
        have hz2 : u'.2.1 = clk0 := congrArg (fun t ↦ t.2.1) hu'
        have hz3 : u'.2.2 = cnt0 := congrArg (fun t ↦ t.2.2) hu'
        conv_lhs =>
          arg 1
          rw [tsum_eq_single sb' (fun sb₂ hne ↦ by
            have hneq : (u'.1, u'.2.1, u'.2.2, sb') ≠ (z0, clk0, cnt0, sb₂) := fun h ↦
              hne (congrArg (fun t ↦ t.2.2.2) h).symm
            simp [hneq])]
        rw [hz1, hz2, hz3, hu']
        simp only [↓reduceIte, one_mul]
        exact transMatrix_bernoulli_apply hSb2 _ (hbias0 k) (hbias1 k) sb₁ sb'
      · conv_lhs =>
          arg 1
          rw [tsum_eq_zero_iff.mpr (fun sb₂ ↦ by
            have hneq : (u'.1, u'.2.1, u'.2.2, sb') ≠ (z0, clk0, cnt0, sb₂) := by
              intro h; apply hu'
              exact Prod.ext (congrArg (fun t ↦ t.1) h)
                (Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2.1) h))
            simp [hneq])]
        rw [ENNReal.toReal_zero]
        simp [hu']
  have htrans_apply : ∀ x_in : Fin n,
      ((entEstMachine hn hc hβ hδ).transition (entProdEquiv n c β δ (u, sb)) x_in
        (entProdEquiv n c β δ (u', sb'))).toReal =
      (entStepTuplePMF hn hc hβ hδ (u.1, u.2.1, u.2.2, sb) x_in
        (u'.1, u'.2.1, u'.2.2, sb')).toReal := fun x_in ↦ by
    change (((entStepTuplePMF hn hc hβ hδ ((entStateEquiv n c β δ).symm
      (entProdEquiv n c β δ (u, sb))) x_in).map (entStateEquiv n c β δ))
      (entProdEquiv n c β δ (u', sb'))).toReal = _
    have hsymm : (entStateEquiv n c β δ).symm (entProdEquiv n c β δ (u, sb)) =
        (u.1, u.2.1, u.2.2, sb) := by
      rw [entProdEquiv_apply, Equiv.symm_apply_apply]
    rw [hsymm, entProdEquiv_apply, PMF.map_apply, tsum_eq_single (u'.1, u'.2.1, u'.2.2, sb')]
    · simp
    · intro st hne
      have hinj : entStateEquiv n c β δ (u'.1, u'.2.1, u'.2.2, sb') ≠
          entStateEquiv n c β δ st := fun h ↦ hne ((entStateEquiv n c β δ).injective h).symm
      simp [hinj]
  rw [FiniteStateMachine.transMatrix_apply]
  simp_rw [htrans_apply]
  by_cases hclk0 : u.2.1.val = 0
  · have hstep_x : ∀ x_in : Fin n,
        (entStepTuplePMF hn hc hβ hδ (u.1, u.2.1, u.2.2, sb) x_in
          (u'.1, u'.2.1, u'.2.2, sb')).toReal =
        (if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates n c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) +
        (if 2 < clockStates n c then 0 else if u' = entInitEpochU hn hc then
          (1 / 2 : ℝ) * entEpochBiasKernel (clockStates n c)
            (entBiasStates (clockStates n c) β δ) cnt1 sb sb' else 0) := by
      intro x_in
      unfold entStepTuplePMF
      dsimp only
      simp only [hclk0, ↓reduceDIte]
      rw [bernoulli_bind_toReal]
      have hp1_eq : (2 : ℝ) ^ (-(1 : ℤ)) = (1 / 2 : ℝ) := by norm_num
      rw [hp1_eq, show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2M : 2 < clockStates n c
      · simp only [h2M, ↓reduceDIte, ↓reduceIte, add_zero]
        have h1 : ((PMF.pure (x_in, ⟨2, h2M⟩, cnt1, sb)) (u'.1, u'.2.1, u'.2.2, sb')).toReal =
            if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = ⟨2, h2M⟩ then 1 else 0 := by
          rw [PMF.pure_apply]
          by_cases h : (u'.1, u'.2.1, u'.2.2, sb') = (x_in, ⟨2, h2M⟩, cnt1, sb)
          · have h1' : u'.1 = x_in := (congrArg (fun t ↦ t.1) h)
            have h2' : u'.2.1 = ⟨2, h2M⟩ := (congrArg (fun t ↦ t.2.1) h)
            have h3' : u'.2.2 = cnt1 := (congrArg (fun t ↦ t.2.2.1) h)
            have h4' : sb = sb' := (congrArg (fun t ↦ t.2.2.2) h).symm
            simp [h1', h2', h3', h4']
          · have h' : ¬ (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = ⟨2, h2M⟩) := by
              rintro ⟨h1', h3', h4', h2'⟩; apply h
              exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'.symm))
            simp [h, h']
        have h2 : ((PMF.pure (x_in, clk1, cnt1, sb)) (u'.1, u'.2.1, u'.2.2, sb')).toReal =
            if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1 then 1 else 0 := by
          rw [PMF.pure_apply]
          by_cases h : (u'.1, u'.2.1, u'.2.2, sb') = (x_in, clk1, cnt1, sb)
          · have h1' : u'.1 = x_in := (congrArg (fun t ↦ t.1) h)
            have h2' : u'.2.1 = clk1 := (congrArg (fun t ↦ t.2.1) h)
            have h3' : u'.2.2 = cnt1 := (congrArg (fun t ↦ t.2.2.1) h)
            have h4' : sb = sb' := (congrArg (fun t ↦ t.2.2.2) h).symm
            simp [h1', h2', h3', h4']
          · have h' : ¬ (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1) := by
              rintro ⟨h1', h3', h4', h2'⟩; apply h
              exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'.symm))
            simp [h, h']
        rw [h1, h2]
        have hne12 : (⟨2, h2M⟩ : Fin (clockStates n c)) ≠ clk1 :=
          Fin.ne_of_val_ne (by simp [clk1])
        by_cases hcond : u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb'
        · simp only [hcond, true_and, ↓reduceIte]
          by_cases hc1 : u'.2.1 = clk1
          · simp [hc1, hne12.symm]
          · by_cases hc2 : u'.2.1 = ⟨2, h2M⟩
            · simp [hc2, hne12]
            · simp [hc1, hc2]
        · have hf1 : ¬ (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = ⟨2, h2M⟩) :=
            fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
          have hf2 : ¬ (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1) :=
            fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hcond, hf1, hf2]
      · simp only [h2M, ↓reduceDIte, ↓reduceIte]
        have hf : (finishEpoch cnt1 sb (u'.1, u'.2.1, u'.2.2, sb')).toReal =
            (if u' = entInitEpochU hn hc then 1 else 0) * entEpochBiasKernel (clockStates n c)
              (entBiasStates (clockStates n c) β δ) cnt1 sb sb' :=
          hfin_eval cnt1 sb
        have h2 : ((PMF.pure (x_in, clk1, cnt1, sb)) (u'.1, u'.2.1, u'.2.2, sb')).toReal =
            if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1 then 1 else 0 := by
          rw [PMF.pure_apply]
          by_cases h : (u'.1, u'.2.1, u'.2.2, sb') = (x_in, clk1, cnt1, sb)
          · have h1' : u'.1 = x_in := (congrArg (fun t ↦ t.1) h)
            have h2' : u'.2.1 = clk1 := (congrArg (fun t ↦ t.2.1) h)
            have h3' : u'.2.2 = cnt1 := (congrArg (fun t ↦ t.2.2.1) h)
            have h4' : sb = sb' := (congrArg (fun t ↦ t.2.2.2) h).symm
            simp [h1', h2', h3', h4']
          · have h' : ¬ (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1) := by
              rintro ⟨h1', h3', h4', h2'⟩; apply h
              exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'.symm))
            simp [h, h']
        change (1 / 2 : ℝ) *
            ((finishEpoch cnt1 sb) (u'.1, u'.2.1, u'.2.2, sb')).toReal +
            (1 / 2 : ℝ) * ((PMF.pure (x_in, clk1, cnt1, sb))
              (u'.1, u'.2.1, u'.2.2, sb')).toReal = _
        rw [hf, h2]
        simp only [show (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' ∧ u'.2.1 = clk1) ↔
          (u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb') ∧ u'.2.1 = clk1 from by tauto,
          add_zero]
        by_cases hcnd : u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb'
        · by_cases hclk : u'.2.1 = clk1 <;>
            by_cases hu' : u' = entInitEpochU hn hc <;>
            simp only [hcnd, hclk, true_and, ↓reduceIte] <;>
            simp only [hu', ↓reduceIte] <;>
            ring
        · by_cases hu' : u' = entInitEpochU hn hc <;>
            simp only [hcnd, false_and, ↓reduceIte] <;>
            simp only [hu', ↓reduceIte] <;>
            ring
    have hadd : ∀ x_in : Fin n,
        (p x_in).toReal * ((if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates n c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) +
          (if 2 < clockStates n c then 0 else if u' = entInitEpochU hn hc then
            (1 / 2 : ℝ) * entEpochBiasKernel (clockStates n c)
              (entBiasStates (clockStates n c) β δ) cnt1 sb sb' else 0)) =
        (p x_in).toReal * (if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates n c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) +
        (p x_in).toReal * (if 2 < clockStates n c then 0 else if u' = entInitEpochU hn hc then
          (1 / 2 : ℝ) * entEpochBiasKernel (clockStates n c)
            (entBiasStates (clockStates n c) β δ) cnt1 sb sb' else 0) :=
      fun _ ↦ mul_add _ _ _
    simp_rw [hstep_x, hadd, Finset.sum_add_distrib]
    have hsum1 : (∑ x_in : Fin n, (p x_in).toReal *
        if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' then
          (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
            (if h : 2 < clockStates n c then
              if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) =
        entEpochStayKernel hn hc p u u' * (if sb = sb' then 1 else 0) := by
      rw [entEpochStayKernel_apply]
      simp only [hclk0, ↓reduceIte]
      by_cases hcs : u'.2.2 = cnt1 ∧ sb = sb'
      · have heq : (∑ x_in : Fin n, (p x_in).toReal *
            if u'.1 = x_in ∧ u'.2.2 = cnt1 ∧ sb = sb' then
              (1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
                (if h : 2 < clockStates n c then
                  if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0) =
            (p u'.1).toReal * ((1 / 2 : ℝ) * ((if u'.2.1 = clk1 then 1 else 0) +
              (if h : 2 < clockStates n c then
                if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0))) := by
          rw [Fintype.sum_eq_single u'.1]
          · simp [hcs.1, hcs.2]
          · intro x hx
            simp [hx.symm]
        rw [heq]
        have hc1' : u'.2.2 = ⟨1, by omega⟩ := hcs.1
        dsimp only [clk1, cnt1]
        simp only [hc1', hcs.2, ↓reduceIte, mul_one]
        ring
      · rw [Finset.sum_eq_zero (fun x _ ↦ by simp [hcs])]
        by_cases hc1 : u'.2.2 = cnt1
        · have hsbf : sb ≠ sb' := fun h ↦ hcs ⟨hc1, h⟩
          simp [hc1, hsbf]
        · have hc1' : u'.2.2 ≠ ⟨1, by omega⟩ := hc1
          simp [hc1']
    have hsum2 : (∑ x_in : Fin n, (p x_in).toReal *
        if 2 < clockStates n c then 0 else if u' = entInitEpochU hn hc then
          (1 / 2 : ℝ) * entEpochBiasKernel (clockStates n c)
            (entBiasStates (clockStates n c) β δ) cnt1 sb sb' else 0) =
        if u' = entInitEpochU hn hc then
          ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u *
            entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb'
        else 0 := by
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
      by_cases hu' : u' = entInitEpochU hn hc
      · simp only [hu', ↓reduceIte]
        have hsumk : (∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u *
            entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb') =
            if 2 < clockStates n c then 0
            else (1 / 2 : ℝ) * entEpochBiasKernel (clockStates n c)
              (entBiasStates (clockStates n c) β δ) cnt1 sb sb' := by
          have hterm : ∀ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u *
              entEpochBiasKernel (clockStates n c) (entBiasStates (clockStates n c) β δ) k sb sb' =
              (if 2 < clockStates n c then 0 else (1 / 2 : ℝ) * (if k = cnt1 then 1 else 0)) *
                entEpochBiasKernel (clockStates n c)
                  (entBiasStates (clockStates n c) β δ) k sb sb' := fun k ↦ by
            rw [entEpochExitKernel_apply]; simp [hclk0, cnt1]
          simp_rw [hterm]
          split_ifs with h2M
          · simp
          · rw [Fintype.sum_eq_single cnt1]
            · simp
            · intro k hk; simp [hk]
        rw [hsumk]
      · simp only [hu', ↓reduceIte]
        split_ifs <;> rfl
    rw [hsum1, hsum2]
  · have hstep_x : ∀ x_in : Fin n,
        (entStepTuplePMF hn hc hβ hδ (u.1, u.2.1, u.2.2, sb) x_in
          (u'.1, u'.2.1, u'.2.2, sb')).toReal =
        ∑ k : Fin (2 * clockStates n c),
          ((if x_in = u.1 then
            if hcnt0 : u.2.2.val = 0 then PMF.pure cnt0
            else (bernoulliPMF ((2 : ℝ) ^ (-(u.2.2.val : ℤ))) (by positivity)
              (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
                if inc then if hlt : u.2.2.val + 1 < 2 * clockStates n c
                  then ⟨u.2.2.val + 1, hlt⟩ else cnt0
                else u.2.2
          else PMF.pure u.2.2) k).toReal *
          (((if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' then
              clkStayKernel (clockStates n c) u.2.1 u'.2.1 else 0) +
            (if u' = entInitEpochU hn hc then
              clkExitVec (clockStates n c) u.2.1 * entEpochBiasKernel (clockStates n c)
                (entBiasStates (clockStates n c) β δ) k sb sb' else 0))) := by
      intro x_in
      unfold entStepTuplePMF
      dsimp only
      simp only [hclk0, ↓reduceDIte]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun k _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [bernoulli_bind_toReal]
      have hstay : ((PMF.pure (u.1, u.2.1, k, sb)) (u'.1, u'.2.1, u'.2.2, sb')).toReal =
          if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = u.2.1 then 1 else 0 := by
        rw [PMF.pure_apply]
        by_cases h : (u'.1, u'.2.1, u'.2.2, sb') = (u.1, u.2.1, k, sb)
        · have h1' : u'.1 = u.1 := congrArg (fun t ↦ t.1) h
          have h2' : u'.2.1 = u.2.1 := congrArg (fun t ↦ t.2.1) h
          have h3' : u'.2.2 = k := congrArg (fun t ↦ t.2.2.1) h
          have h4' : sb = sb' := (congrArg (fun t ↦ t.2.2.2) h).symm
          simp [h1', h2', h3', h4']
        · have h' : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = u.2.1) := by
            rintro ⟨h1', h3', h4', h2'⟩; apply h
            exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'.symm))
          simp [h, h']
      by_cases hnext : u.2.1.val + 1 < clockStates n c
      · simp only [hnext, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        have hadv : ((PMF.pure (u.1, ⟨u.2.1.val + 1, hnext⟩, k, sb))
            (u'.1, u'.2.1, u'.2.2, sb')).toReal =
            if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = ⟨u.2.1.val + 1, hnext⟩
            then 1 else 0 := by
          rw [PMF.pure_apply]
          by_cases h : (u'.1, u'.2.1, u'.2.2, sb') = (u.1, ⟨u.2.1.val + 1, hnext⟩, k, sb)
          · have h1' : u'.1 = u.1 := congrArg (fun t ↦ t.1) h
            have h2' : u'.2.1 = ⟨u.2.1.val + 1, hnext⟩ := congrArg (fun t ↦ t.2.1) h
            have h3' : u'.2.2 = k := congrArg (fun t ↦ t.2.2.1) h
            have h4' : sb = sb' := (congrArg (fun t ↦ t.2.2.2) h).symm
            simp [h1', h2', h3', h4']
          · have h' : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧
                u'.2.1 = ⟨u.2.1.val + 1, hnext⟩) := by
              rintro ⟨h1', h3', h4', h2'⟩; apply h
              exact Prod.ext h1' (Prod.ext h2' (Prod.ext h3' h4'.symm))
            simp [h, h']
        rw [hadv, hstay, clkStayKernel_apply, clkExitVec_def]
        have heq_m : ¬ (u.2.1.val + 1 = clockStates n c) := by omega
        simp only [hclk0, ↓reduceIte, hnext, ↓reduceDIte, heq_m, zero_mul, add_zero, ite_self]
        by_cases hcnd : u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb'
        · have hne_fin : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates n c)) ≠ u.2.1 :=
            Fin.ne_of_val_ne (by simp)
          simp only [hcnd, true_and, ↓reduceIte]
          by_cases h1 : u'.2.1 = u.2.1 <;>
            by_cases h2 : u'.2.1 = ⟨u.2.1.val + 1, hnext⟩
          · exact absurd (h1.symm.trans h2) hne_fin.symm
          · simp [h1]; ring
          · simp [h2]; ring
          · simp [h1, h2]
        · have hf1 : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧
              u'.2.1 = ⟨u.2.1.val + 1, hnext⟩) := fun h ↦ hcnd ⟨h.1, h.2.1, h.2.2.1⟩
          have hf2 : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = u.2.1) :=
            fun h ↦ hcnd ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hcnd, hf1, hf2]
      · have heq_m : u.2.1.val + 1 = clockStates n c := by have := u.2.1.isLt; omega
        simp only [hnext, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        change (2 : ℝ) ^ (-(u.2.1.val : ℤ)) *
            ((finishEpoch k sb) (u'.1, u'.2.1, u'.2.2, sb')).toReal +
            (1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ))) *
              ((PMF.pure (u.1, u.2.1, k, sb)) (u'.1, u'.2.1, u'.2.2, sb')).toReal = _
        rw [hfin_eval k sb, hstay, clkStayKernel_apply, clkExitVec_def]
        simp only [hclk0, ↓reduceIte, hnext, ↓reduceDIte]
        have hcontra : ¬ (u' = entInitEpochU hn hc ∧ u'.2.1 = u.2.1) := by
          rintro ⟨h1, h2⟩
          apply hclk0
          have hv : u'.2.1.val = 0 := by rw [h1, entInitEpochU_def]
          rw [← h2, hv]
        by_cases hu' : u' = entInitEpochU hn hc
        · have hclk : u'.2.1 ≠ u.2.1 := fun h ↦ hcontra ⟨hu', h⟩
          have hfalse : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = u.2.1) :=
            fun h ↦ hclk h.2.2.2
          have h1 : (if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' ∧ u'.2.1 = u.2.1 then
              (1 : ℝ) else 0) = 0 := by simp [hfalse]
          have h2 : (if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' then
              (if u'.2.1 = u.2.1 then 1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ)) else 0) + 0 else 0) =
              0 := by simp [hclk]
          rw [h1, h2]
          simp [hu', heq_m]
        · by_cases hcnd : u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' <;>
            by_cases hclk : u'.2.1 = u.2.1 <;>
            simp [hu', hcnd, hclk]
    simp_rw [hstep_x, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsumk : ∀ k : Fin (2 * clockStates n c),
        (∑ x_in : Fin n, (p x_in).toReal * ((if x_in = u.1 then
          if hcnt0 : u.2.2.val = 0 then PMF.pure cnt0
          else (bernoulliPMF ((2 : ℝ) ^ (-(u.2.2.val : ℤ))) (by positivity)
            (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
              if inc then if hlt : u.2.2.val + 1 < 2 * clockStates n c
                then ⟨u.2.2.val + 1, hlt⟩ else cnt0
              else u.2.2
        else PMF.pure u.2.2) k).toReal) = (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
      rw [entNextCntPMF_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [cnt0]
      rw [ENNReal.toReal_mul]
      by_cases hx : x = u.1 <;> by_cases hc0 : u.2.2.val = 0 <;> simp [hx, hc0]
    have hpull : ∀ k : Fin (2 * clockStates n c),
        (∑ x_in : Fin n, (p x_in).toReal * (((if x_in = u.1 then
          if hcnt0 : u.2.2.val = 0 then PMF.pure cnt0
          else (bernoulliPMF ((2 : ℝ) ^ (-(u.2.2.val : ℤ))) (by positivity)
            (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun inc ↦
              if inc then if hlt : u.2.2.val + 1 < 2 * clockStates n c
                then ⟨u.2.2.val + 1, hlt⟩ else cnt0
              else u.2.2
        else PMF.pure u.2.2) k).toReal *
          ((if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' then
              clkStayKernel (clockStates n c) u.2.1 u'.2.1 else 0) +
           if u' = entInitEpochU hn hc then
             clkExitVec (clockStates n c) u.2.1 * entEpochBiasKernel (clockStates n c)
               (entBiasStates (clockStates n c) β δ) k sb sb' else 0))) =
        (entNextCntPMF hM2 p u.1 u.2.2 k).toReal *
          ((if u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb' then
              clkStayKernel (clockStates n c) u.2.1 u'.2.1 else 0) +
           if u' = entInitEpochU hn hc then
             clkExitVec (clockStates n c) u.2.1 * entEpochBiasKernel (clockStates n c)
               (entBiasStates (clockStates n c) β δ) k sb sb' else 0) := fun k ↦ by
      rw [← hsumk k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hpull, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single u'.2.2]
      · rw [entEpochStayKernel_apply]; simp only [hclk0, ↓reduceIte]
        by_cases h1 : u'.1 = u.1 <;> by_cases h2 : sb = sb' <;> simp [h1, h2]
      · intro k hk
        have hne : ¬ (u'.1 = u.1 ∧ u'.2.2 = k ∧ sb = sb') := fun h ↦ hk h.2.1.symm
        simp [hne]
    · by_cases hu' : u' = entInitEpochU hn hc
      · simp only [hu', ↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [entEpochExitKernel_apply]; simp only [hclk0, ↓reduceIte]; ring
      · simp [hu']

lemma entEpochStayKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entEpochStayKernel hn hc p u u' := by
  rw [entEpochStayKernel_apply]
  by_cases hu0 : u.2.1.val = 0
  · simp only [hu0, ↓reduceIte]
    by_cases hcnt : u'.2.2 = ⟨1, by have := clockStates_ge_two hn hc; omega⟩
    · simp only [hcnt, ↓reduceIte]
      have hite : 0 ≤ (if u'.2.1 = ⟨1, by have := clockStates_ge_two hn hc; omega⟩
            then (1 : ℝ) else 0) +
          if h : 2 < clockStates n c then if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0 := by
        split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by norm_num)) hite
    · simp only [hcnt, ↓reduceIte, le_refl]
  · simp only [hu0, ↓reduceIte]
    have hc0 : 0 ≤ clkStayKernel (clockStates n c) u.2.1 u'.2.1 := by
      rw [clkStayKernel_apply]
      simp only [hu0, ↓reduceIte]
      have h2le : (2 : ℝ) ^ (-(u.2.1.val : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h1sub : 0 ≤ 1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := sub_nonneg.mpr h2le
      have h1 : 0 ≤ if u'.2.1 = u.2.1 then 1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ)) else 0 := by
        split_ifs <;> [exact h1sub; exact le_rfl]
      have h2 : 0 ≤ if h : u.2.1.val + 1 < clockStates n c then
          if u'.2.1 = ⟨u.2.1.val + 1, h⟩ then (2 : ℝ) ^ (-(u.2.1.val : ℤ)) else 0 else 0 := by
        split_ifs <;> positivity
      exact add_nonneg h1 h2
    have hite : 0 ≤ (if u'.1 = u.1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hite ENNReal.toReal_nonneg) hc0

lemma entEpochExitKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (k : Fin (2 * clockStates n c))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entEpochExitKernel hn hc p k u := by
  rw [entEpochExitKernel_apply]
  by_cases hu0 : u.2.1.val = 0
  · simp only [hu0, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hu0, ↓reduceIte]
    have hce : 0 ≤ clkExitVec (clockStates n c) u.2.1 := by
      rw [clkExitVec_def]; split_ifs <;> positivity
    exact mul_nonneg hce ENNReal.toReal_nonneg

lemma entEpochStayKernel_row_add_exit {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    (∑ u', entEpochStayKernel hn hc p u u') +
      (∑ k, entEpochExitKernel hn hc p k u) = 1 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let clk1 : Fin (clockStates n c) := ⟨1, by omega⟩
  let cnt1 : Fin (2 * clockStates n c) := ⟨1, by omega⟩
  by_cases hu0 : u.2.1.val = 0
  · have hstay : (∑ u', entEpochStayKernel hn hc p u u') =
        if 2 < clockStates n c then 1 else 1 / 2 := by
      have hterm : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
          entEpochStayKernel hn hc p u u' =
            if u'.2.2 = cnt1 then (p u'.1).toReal * (1 / 2 : ℝ) *
              ((if u'.2.1 = clk1 then 1 else 0) +
                (if h : 2 < clockStates n c then
                  if u'.2.1 = ⟨2, h⟩ then 1 else 0 else 0)) else 0 := by
        intro u'; rw [entEpochStayKernel_apply]; simp [hu0, clk1, cnt1]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_ite_eq']
      have hclk_sum : (∑ c' : Fin (clockStates n c), ((if c' = clk1 then (1 : ℝ) else 0) +
          if h : 2 < clockStates n c then if c' = ⟨2, h⟩ then 1 else 0 else 0)) =
          if 2 < clockStates n c then 2 else 1 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        split_ifs with h2M
        · simp; norm_num
        · simp
      have hpull_c : ∀ x : Fin n,
          (∑ c' : Fin (clockStates n c), (p x).toReal * (1 / 2 : ℝ) *
            ((if c' = clk1 then (1 : ℝ) else 0) +
              if h : 2 < clockStates n c then if c' = ⟨2, h⟩ then 1 else 0 else 0)) =
          (p x).toReal * (1 / 2 : ℝ) * (if 2 < clockStates n c then 2 else 1) := fun x ↦ by
        rw [← Finset.mul_sum, hclk_sum]
      simp_rw [hpull_c, ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
      split_ifs <;> norm_num
    have hexit : (∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u) =
        if 2 < clockStates n c then 0 else 1 / 2 := by
      have hterm : ∀ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u =
          if 2 < clockStates n c then 0 else (1 / 2 : ℝ) * (if k = cnt1 then 1 else 0) :=
        fun k ↦ by rw [entEpochExitKernel_apply]; simp [hu0, cnt1]
      simp_rw [hterm]
      split_ifs <;> simp
    rw [hstay, hexit]
    split_ifs <;> norm_num
  · have hstay : (∑ u', entEpochStayKernel hn hc p u u') =
        ∑ c' : Fin (clockStates n c), clkStayKernel (clockStates n c) u.2.1 c' := by
      have hterm : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
          entEpochStayKernel hn hc p u u' =
            (if u'.1 = u.1 then 1 else 0) *
              (entNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
              clkStayKernel (clockStates n c) u.2.1 u'.2.1 := by
        intro u'; rw [entEpochStayKernel_apply]; simp [hu0]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hpull_x : ∀ x : Fin n,
          (∑ c' : Fin (clockStates n c), ∑ k : Fin (2 * clockStates n c),
            (if x = u.1 then (1 : ℝ) else 0) *
              (entNextCntPMF hM2 p u.1 u.2.2 k).toReal *
              clkStayKernel (clockStates n c) u.2.1 c') =
          (if x = u.1 then (1 : ℝ) else 0) *
            ∑ c' : Fin (clockStates n c), ∑ k : Fin (2 * clockStates n c),
              (entNextCntPMF hM2 p u.1 u.2.2 k).toReal *
                clkStayKernel (clockStates n c) u.2.1 c' := fun x ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [hpull_x, ← Finset.sum_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [PMF.sum_toReal_eq_one (entNextCntPMF hM2 p u.1 u.2.2), one_mul]
    have hexit : (∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u) =
        clkExitVec (clockStates n c) u.2.1 := by
      have hterm : ∀ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u =
          clkExitVec (clockStates n c) u.2.1 * (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := by
        intro k; rw [entEpochExitKernel_apply]; simp [hu0]
      simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one (entNextCntPMF hM2 p u.1 u.2.2),
        mul_one]
    rw [hstay, hexit]
    simp_rw [clkStayKernel_apply, clkExitVec_def]
    simp only [hu0, ↓reduceIte]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hnext : u.2.1.val + 1 < clockStates n c
    · have hne : ¬ (u.2.1.val + 1 = clockStates n c) := by omega
      simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hne]
      ring
    · have heq : u.2.1.val + 1 = clockStates n c := by have := u.2.1.isLt; omega
      simp only [hnext, ↓reduceDIte, Finset.sum_const_zero, add_zero]
      simp only [heq, ↓reduceIte]
      ring

lemma entEpochStayKernel_isRowSubstochastic {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) : (entEpochStayKernel hn hc p).IsRowSubstochastic := by
  refine ⟨entEpochStayKernel_nonneg hn hc p, fun u ↦ ?_⟩
  have hsum := entEpochStayKernel_row_add_exit hn hc p u
  have he : 0 ≤ ∑ k, entEpochExitKernel hn hc p k u :=
    Finset.sum_nonneg fun k _ ↦ entEpochExitKernel_nonneg hn hc p k u
  linarith

private lemma rowSum_pow_succ_lt_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsRowSubstochastic) {u v : ι} (huv : 0 < Q u v)
    {t : ℕ} (ht : ∑ w : ι, (Q ^ t) v w < 1) :
    ∑ w : ι, (Q ^ (t + 1)) u w < 1 := by
  have hmul_entry : ∀ w : ι, (Q ^ (t + 1)) u w = ∑ z : ι, Q u z * (Q ^ t) z w := fun w ↦ by
    rw [pow_succ']
    exact Matrix.mul_apply
  simp_rw [hmul_entry]
  have hrew : ∑ w : ι, ∑ z : ι, Q u z * (Q ^ t) z w =
      ∑ z : ι, Q u z * ∑ w : ι, (Q ^ t) z w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hlt : ∑ z : ι, Q u z * ∑ w : ι, (Q ^ t) z w < ∑ z : ι, Q u z * 1 := by
    refine Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left
      ((hQ.pow t).rowSum_le_one z) (hQ.nonneg u z)) ?_
    exact ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left ht huv⟩
  simp only [mul_one] at hlt
  exact hlt.trans_le (hQ.rowSum_le_one u)

theorem perronRoot_entEpochStayKernel_lt_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) : Matrix.perronRoot (entEpochStayKernel hn hc p) < 1 := by
  let Q := entEpochStayKernel hn hc p
  have hQ : Q.IsRowSubstochastic := entEpochStayKernel_isRowSubstochastic hn hc p
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hQ ?_
  have hpos_clk : ∀ d : ℕ, ∀ u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
      1 ≤ u.2.1.val → clockStates n c - u.2.1.val ≤ d →
        ∃ t : ℕ, 0 < t ∧ ∑ w, (Q ^ t) u w < 1 := by
    intro d
    induction d with
    | zero =>
      intro u hu1 hd
      exfalso; have := u.2.1.isLt; omega
    | succ d ih =>
      intro u hu1 hd
      by_cases htop : u.2.1.val + 1 = clockStates n c
      · refine ⟨1, Nat.one_pos, ?_⟩
        rw [pow_one]
        have hsum := entEpochStayKernel_row_add_exit hn hc p u
        have hex : ∑ k, entEpochExitKernel hn hc p k u =
            (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by
          have hterm : ∀ k, entEpochExitKernel hn hc p k u =
              (2 : ℝ) ^ (-(u.2.1.val : ℤ)) *
                (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := fun k ↦ by
            rw [entEpochExitKernel_apply, clkExitVec_def]
            have hne0 : u.2.1.val ≠ 0 := by omega
            simp [hne0, htop]
          simp_rw [hterm, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by positivity
        linarith
      · have hnext : u.2.1.val + 1 < clockStates n c := by have := u.2.1.isLt; omega
        have hsum1 : ∑ k : Fin (2 * clockStates n c),
            (entNextCntPMF hM2 p u.1 u.2.2 k).toReal = 1 :=
          PMF.sum_toReal_eq_one _
        have hex : ∃ k : Fin (2 * clockStates n c),
            0 < (entNextCntPMF hM2 p u.1 u.2.2 k).toReal := by
          by_contra hnone
          push Not at hnone
          have hz : ∑ k : Fin (2 * clockStates n c),
              (entNextCntPMF hM2 p u.1 u.2.2 k).toReal = 0 :=
            Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) ENNReal.toReal_nonneg
          linarith
        obtain ⟨k, hk⟩ := hex
        let v : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) :=
          (u.1, ⟨u.2.1.val + 1, hnext⟩, k)
        have huv : 0 < Q u v := by
          dsimp [Q, v]
          rw [entEpochStayKernel_apply]
          have hne0 : u.2.1.val ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, clkStayKernel_apply, hnext, ↓reduceDIte]
          have hne_clk : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates n c)) ≠ u.2.1 :=
            Fin.ne_of_val_ne (by simp)
          simp only [hne_clk, ↓reduceIte, zero_add, one_mul]
          positivity
        obtain ⟨t, ht0, ht⟩ := ih v (by simp [v]) (by simp [v]; omega)
        exact ⟨t + 1, Nat.succ_pos t, rowSum_pow_succ_lt_one_of_pos hQ huv ht⟩
  intro u
  by_cases hu0 : u.2.1.val = 0
  · by_cases h2M : 2 < clockStates n c
    · have hex_x : ∃ x : Fin n, 0 < (p x).toReal := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ x : Fin n, (p x).toReal = 0 :=
          Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) ENNReal.toReal_nonneg
        linarith [PMF.sum_toReal_eq_one p]
      obtain ⟨x, hx⟩ := hex_x
      let v : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c) :=
        (x, ⟨1, by omega⟩, ⟨1, by omega⟩)
      have huv : 0 < Q u v := by
        dsimp [Q, v]
        rw [entEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        have hne12 : (⟨1, by omega⟩ : Fin (clockStates n c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        positivity
      obtain ⟨t, ht0, ht⟩ := hpos_clk (clockStates n c) v (by simp [v]) (by simp [v])
      exact ⟨t + 1, Nat.succ_pos t, rowSum_pow_succ_lt_one_of_pos hQ huv ht⟩
    · refine ⟨1, Nat.one_pos, ?_⟩
      rw [pow_one]
      have hsum := entEpochStayKernel_row_add_exit hn hc p u
      have hex : ∑ k, entEpochExitKernel hn hc p k u = (1 / 2 : ℝ) := by
        have hterm : ∀ k, entEpochExitKernel hn hc p k u =
            (1 / 2 : ℝ) * (if k = ⟨1, by omega⟩ then 1 else 0) := fun k ↦ by
          rw [entEpochExitKernel_apply]; simp [hu0, h2M]
        simp_rw [hterm]
        simp
      linarith
  · exact hpos_clk (clockStates n c) u (Nat.one_le_iff_ne_zero.mpr hu0) (Nat.sub_le _ _)

/-- Unnormalized epoch expected visit count vector `μ = e_{u₀} ᵥ* (1 - Q_ep)⁻¹`. -/
def entEpochMu {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) : ℝ :=
  ((1 - entEpochStayKernel hn hc p)⁻¹) (entInitEpochU hn hc) u

lemma entEpochMu_def {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entEpochMu hn hc p u =
      ((1 - entEpochStayKernel hn hc p)⁻¹) (entInitEpochU hn hc) u := by
  rfl

lemma entEpochMu_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entEpochMu hn hc p u :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (entEpochStayKernel_nonneg hn hc p)
    (perronRoot_entEpochStayKernel_lt_one hn hc p) (entInitEpochU hn hc) u

lemma entEpochMu_hasSum_pow {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    HasSum (fun t : ℕ ↦ ((entEpochStayKernel hn hc p) ^ t) (entInitEpochU hn hc) u)
      (entEpochMu hn hc p u) := by
  have h := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_entEpochStayKernel_lt_one hn hc p)
  exact Pi.hasSum.mp (Pi.hasSum.mp h (entInitEpochU hn hc)) u

lemma entEpochMu_eq_single_add_vecMul {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) :
    entEpochMu hn hc p =
      Pi.single (entInitEpochU hn hc) (1 : ℝ) +
        entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p := by
  have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_entEpochStayKernel_lt_one hn hc p)
  have hdet : IsUnit (1 - entEpochStayKernel hn hc p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (1 - entEpochStayKernel hn hc p)⁻¹ * (1 - entEpochStayKernel hn hc p) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  ext u
  have hrow := congrFun (congrFun hmul (entInitEpochU hn hc)) u
  rw [Matrix.mul_apply, Matrix.one_apply] at hrow
  have hsub : ∀ j, (1 - entEpochStayKernel hn hc p) j u =
      (if j = u then (1 : ℝ) else 0) - entEpochStayKernel hn hc p j u := fun j ↦ by
    simp [Matrix.sub_apply, Matrix.one_apply]
  simp_rw [hsub, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero] at hrow
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
  rw [Pi.add_apply, Pi.single_apply, entEpochMu_def, Matrix.vecMul, dotProduct]
  simp_rw [entEpochMu_def]
  by_cases h : entInitEpochU hn hc = u
  · subst h; simp only [↓reduceIte] at hrow ⊢; linarith
  · simp only [h, Ne.symm h, ↓reduceIte] at hrow ⊢; linarith

lemma entEpochMu_u0_eq_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n)) :
    entEpochMu hn hc p (entInitEpochU hn hc) = 1 := by
  have h := congrFun (entEpochMu_eq_single_add_vecMul hn hc p) (entInitEpochU hn hc)
  simp only [Pi.add_apply, Pi.single_eq_same, Matrix.vecMul, dotProduct,
    entEpochStayKernel_apply_u0_col, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

lemma sum_entEpochMu_ge_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n)) :
    1 ≤ ∑ u, entEpochMu hn hc p u := by
  calc (1 : ℝ) = entEpochMu hn hc p (entInitEpochU hn hc) :=
        (entEpochMu_u0_eq_one hn hc p).symm
    _ ≤ ∑ u, entEpochMu hn hc p u :=
        Finset.single_le_sum (fun u _ ↦ entEpochMu_nonneg hn hc p u) (Finset.mem_univ _)

lemma sum_entEpochMu_mul_sum_exit_eq_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) :
    ∑ u, entEpochMu hn hc p u * ∑ k, entEpochExitKernel hn hc p k u = 1 := by
  have hpoint : ∀ u, entEpochMu hn hc p u =
      (if u = entInitEpochU hn hc then (1 : ℝ) else 0) +
        (entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p) u := fun u ↦ by
    rw [congrFun (entEpochMu_eq_single_add_vecMul hn hc p) u, Pi.add_apply, Pi.single_apply]
  have hbal : ∑ u, entEpochMu hn hc p u =
      1 + ∑ w, entEpochMu hn hc p w * ∑ u, entEpochStayKernel hn hc p w u := by
    calc ∑ u, entEpochMu hn hc p u
        = ∑ u, ((if u = entInitEpochU hn hc then (1 : ℝ) else 0) +
            (entEpochMu hn hc p ᵥ* entEpochStayKernel hn hc p) u) :=
          Finset.sum_congr rfl fun u _ ↦ hpoint u
      _ = 1 + ∑ w, entEpochMu hn hc p w * ∑ u, entEpochStayKernel hn hc p w u := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          congr 1
          simp only [Matrix.vecMul, dotProduct]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ w, entEpochMu hn hc p w * ∑ u, entEpochStayKernel hn hc p w u =
      (∑ w, entEpochMu hn hc p w) -
        ∑ w, entEpochMu hn hc p w * ∑ k, entEpochExitKernel hn hc p k w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hr := entEpochStayKernel_row_add_exit hn hc p w
    have hsub : ∑ u, entEpochStayKernel hn hc p w u =
        1 - ∑ k, entEpochExitKernel hn hc p k w := by linarith
    rw [hsub, mul_sub, mul_one]
  linarith

end EpochBlockDecomposition

end Papers.arxiv_2406_06312

end
