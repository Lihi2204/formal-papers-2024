module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2406_01703.AllToAllSync
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.PhaseBoundVel
public import Papers.arxiv_2406_01703.StronglyConnectedSync
public import Papers.arxiv_2406_01703.System

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Main Asymptotic Frequency Synchronization Theorems and Intended-Domain Witnesses

This module exports the top-level synchronization statements corresponding to Main Theorem A `(i)`
and `(ii)` of Carty, Choi, Cicolani, and Pignotti (`arXiv:2406.01703v1`, Section 1), combining
global well-posedness (`IsKuramotoInitialData`, `IsKuramotoSolution`) with the small-delay and
large-coupling hypotheses of Section 2 (`\label{Main_Strong}`), together with concrete
non-degenerate intended-domain witnesses inhabiting all hypotheses simultaneously on both the
non-universal directed 3-cycle `directedCycleDigraph 3` and the all-to-all digraph on `Fin 3`.

## Main declarations

* `Papers.«arxiv-2406.01703».mainTheoremA_stronglyConnected`: complete frequency synchronization
  for time-delayed Kuramoto oscillators on strongly connected digraphs.
* `Papers.«arxiv-2406.01703».mainTheoremA_allToAll`: exponential complete frequency synchronization
  for time-delayed Kuramoto oscillators on all-to-all connected digraphs.
* `Papers.«arxiv-2406.01703».exists_lemma23_witness_directedCycle`: concrete non-degenerate
  3-oscillator witness on `directedCycleDigraph 3` (`G.diam = 2`, `¬ IsAllToAll G`) with distinct
  natural frequencies, positive arc delays, and distinct initial phases jointly satisfying all
  hypotheses of `mainTheoremA_stronglyConnected` and `theorem_main2`.
* `Papers.«arxiv-2406.01703».exists_lemma23_witness_allToAll`: concrete non-degenerate 3-oscillator
  witness on the all-to-all digraph on `Fin 3` with distinct natural frequencies, positive arc
  delays, and distinct initial phases jointly satisfying all hypotheses of `mainTheoremA_allToAll`
  and `theorem_main1`.

## Source correspondence

* Section 1, Main Theorem A `(i)`: `mainTheoremA_stronglyConnected` (precise quantitative
  hypotheses from Theorem 3.1, `\label{theorem_main2}`).
* Section 1, Main Theorem A `(ii)`: `mainTheoremA_allToAll` (precise quantitative hypotheses from
  Theorem 4.1, `\label{theorem_main1}`).
* Section 5: intended-domain inhabitation on `directedCycleDigraph 3` and all-to-all `Fin 3`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Asymptotic and Exponential Complete Frequency Synchronization -/

/-- Asymptotic complete frequency synchronization on strongly connected digraphs: for `2 ≤ N`, a
strongly connected digraph `G`, positive coupling `κ > 0`, a valid Kuramoto delay matrix `τMat`,
and any global classical Kuramoto solution `θ` in the small-initial-diameter (`D_θ(0) < ζ < ξ < π`),
small-delay, and large-coupling regime, the oscillators achieve asymptotic complete frequency
synchronization `IsCompleteFreqSync (kuramotoVel θ)`. -/
theorem mainTheoremA_stronglyConnected {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    IsCompleteFreqSync (kuramotoVel θ) :=
  theorem_main2 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low

/-- Exponential complete frequency synchronization on all-to-all connected digraphs: for `2 ≤ N`,
an all-to-all connected digraph `G`, positive coupling `κ > 0`, a valid Kuramoto delay matrix
`τMat`, and any global classical Kuramoto solution `θ` in the small-initial-diameter
(`D_θ(0) < ζ < ξ < π`), small-delay, and large-coupling regime, the oscillators achieve exponential
complete frequency synchronization on `[0, ∞)`. -/
theorem mainTheoremA_allToAll {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : IsAllToAll G) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∃ C > 0, ∃ gamma > 0,
      (∀ t ≥ 0, velDiam (kuramotoVel θ) t ≤ C * Real.exp (-gamma * t)) ∧
      IsCompleteFreqSync (kuramotoVel θ) :=
  theorem_main1 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses (`N = 3`) -/

private lemma sin_two_ge_half : (1 / 2 : ℝ) ≤ Real.sin 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hle : Real.sin (5 * Real.pi / 6) ≤ Real.sin 2 := by
    rw [← Real.sin_pi_sub (5 * Real.pi / 6), ← Real.sin_pi_sub 2]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith) (by nlinarith) (by nlinarith)
  have hval : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [← Real.sin_pi_sub, show Real.pi - 5 * Real.pi / 6 = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
  linarith

private lemma kuramotoC_three_ten_two_bounds :
    100 ≤ kuramotoC 3 10 2 ∧ kuramotoC 3 10 2 ≤ 12500 := by
  have huc2 : upperCoeff 3 10 2 = 0 := upperCoeff_of_le (by omega)
  have huc1 : upperCoeff 3 10 1 = 50 := by
    rw [upperCoeff_of_lt (by omega), huc2]; norm_num
  have huc0 : upperCoeff 3 10 0 = 3060 := by
    rw [upperCoeff_of_lt (by omega), huc1]; norm_num
  have hsin2 : (1 / 2 : ℝ) ≤ Real.sin 2 := sin_two_ge_half
  have hsin_le1 : Real.sin 2 ≤ 1 := Real.sin_le_one 2
  have hsin_pos : 0 < Real.sin 2 := lt_of_lt_of_le (by norm_num) hsin2
  rw [kuramotoC_def, huc0]
  constructor
  · calc
      (100 : ℝ) ≤ (3060 + 1) * 2 / 1 := by norm_num
      _ ≤ (3060 + 1) * 2 / Real.sin 2 :=
        div_le_div_of_nonneg_left (by norm_num) hsin_pos hsin_le1
  · exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsin2).trans
      (by norm_num)

private lemma shared_three_oscillator_params
    (G : Digraph (Fin 3)) (hnot_self : ∀ i : Fin 3, ¬ G.Adj i i) :
    let Ω : Fin 3 → ℝ := ![(-1 / 1000 : ℝ), 0, 1 / 1000]
    let κ : ℝ := 10 ^ 5
    let τ : ℝ := (10 : ℝ)⁻¹ ^ 14
    let τMat : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else τ
    let cInit : Fin 3 → ℝ := ![0, 1 / 10, 1 / 5]
    let θ₀ : Fin 3 → ℝ → ℝ := fun i _ => cInit i
    let ζ : ℝ := 1
    let ξ : ℝ := 2
    let dInf : ℝ := 1 / 10
    let η : ℝ := 10
    0 < κ ∧
    0 < natFreqDiam Ω ∧
    IsKuramotoDelayMatrix G τMat ∧
    0 < maxDelay τMat ∧
    IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
    ∃ θ : Fin 3 → ℝ → ℝ,
      IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
      initPhaseDiam θ₀ (maxDelay τMat) < ζ ∧
      ζ < ξ ∧
      ξ < Real.pi ∧
      0 < dInf ∧
      dInf < min (Real.pi / 2) (phaseDiam θ 0) ∧
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η ∧
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ) ∧
      dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2 ∧
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ := by
  intro Ω κ τ τMat cInit θ₀ ζ ξ dInf η
  have hκ_pos : 0 < κ := by dsimp only [κ]; norm_num
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hDΩ_eq : natFreqDiam Ω = 1 / 500 := by
    apply le_antisymm
    · rw [natFreqDiam_def, vecDiam_def]
      refine Finset.sup'_le _ _ fun p _ => ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num [Ω]
    · have h20 := abs_sub_le_natFreqDiam Ω 2 0
      have hv : |Ω 2 - Ω 0| = 1 / 500 := by norm_num [Ω]
      linarith
  have hτ_nn : IsNonnegDelayMatrix τMat := by
    refine ⟨fun i => by simp [τMat], fun i j => ?_⟩
    by_cases hij : i = j <;> simp [τMat, hij, hτ_pos.le]
  have hτ_kur : IsKuramotoDelayMatrix G τMat := by
    refine ⟨hτ_nn, fun i j hadj => ?_⟩
    have hne : i ≠ j := fun h => hnot_self i (h ▸ hadj)
    simp [τMat, hne, hτ_pos]
  have hmaxτ : maxDelay τMat = τ := by
    apply le_antisymm
    · refine maxDelay_le hτ_pos.le fun i j => ?_
      by_cases hij : i = j <;> simp [τMat, hij, hτ_pos.le]
    · have h01 : τMat 0 1 = τ := by
        have hne : (0 : Fin 3) ≠ 1 := by decide
        simp [τMat, hne]
      exact h01 ▸ le_maxDelay τMat 0 1
  have hinit : IsKuramotoInitialData (maxDelay τMat) θ₀ :=
    isKuramotoInitialData_const (maxDelay τMat) cInit
  obtain ⟨θ, hsol, _⟩ := existsUnique_kuramotoSolution (by omega : 2 ≤ 3) G Ω κ hτ_nn hinit.1
  have hD0_eq : initPhaseDiam θ₀ (maxDelay τMat) = 1 / 5 := by
    apply le_antisymm
    · rw [initPhaseDiam_def]
      refine Finset.sup'_le _ _ fun q _ => csSup_le
        (Set.Nonempty.image _ ⟨(0, 0), ⟨by rw [hmaxτ]; linarith, le_rfl⟩,
          ⟨by rw [hmaxτ]; linarith, le_rfl⟩⟩) ?_
      rintro _ ⟨⟨s, t⟩, -, rfl⟩
      rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num [θ₀, cInit]
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (-maxDelay τMat) 0 := ⟨by rw [hmaxτ]; linarith, le_rfl⟩
      have h20 := abs_sub_le_initPhaseDiam hinit.1 2 0 h0_mem h0_mem
      have hv : |θ₀ 2 0 - θ₀ 0 0| = 1 / 5 := by norm_num [θ₀, cInit]
      linarith
  have hp0_eq : phaseDiam θ 0 = 1 / 5 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-maxDelay τMat) 0 := ⟨by rw [hmaxτ]; linarith, le_rfl⟩
    apply le_antisymm
    · rw [phaseDiam_def, vecDiam_def]
      refine Finset.sup'_le _ _ fun p _ => ?_
      rcases p with ⟨i, j⟩
      rw [hsol.eqOn i h0_mem, hsol.eqOn j h0_mem]
      fin_cases i <;> fin_cases j <;> norm_num [θ₀, cInit]
    · have h20 := abs_sub_le_phaseDiam θ 0 2 0
      rw [hsol.eqOn 2 h0_mem, hsol.eqOn 0 h0_mem] at h20
      have hv : |θ₀ 2 0 - θ₀ 0 0| = 1 / 5 := by norm_num [θ₀, cInit]
      linarith
  have hRω_le : velBound Ω κ ≤ 10 ^ 5 + 1 := by
    rw [velBound_def]
    have hsup : (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty (fun i => |Ω i|) ≤ 1 := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      fin_cases i <;> norm_num [Ω]
    dsimp only [κ]
    linarith
  let Rωτ := velBound Ω κ * maxDelay τMat
  have hRωτ_nn : 0 ≤ Rωτ := mul_nonneg (velBound_nonneg Ω hκ_pos.le) (maxDelay_nonneg hτ_nn)
  have hRωτ_le : Rωτ ≤ 2 * (10 : ℝ)⁻¹ ^ 9 := by
    dsimp only [Rωτ]
    rw [hmaxτ]
    have h1 : velBound Ω κ * τ ≤ (10 ^ 5 + 1) * τ :=
      mul_le_mul_of_nonneg_right hRω_le hτ_pos.le
    have h2 : (10 ^ 5 + 1) * τ ≤ 2 * (10 : ℝ)⁻¹ ^ 9 := by dsimp only [τ]; norm_num
    exact h1.trans h2
  have hcos_Rωτ : 1 / 2 ≤ Real.cos Rωτ := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (y := Real.pi / 3)
      hRωτ_nn (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three, hRωτ_le])
    rwa [Real.cos_pi_div_three] at hle
  have hsin_Rωτ : 0 ≤ Real.sin Rωτ ∧ Real.sin Rωτ ≤ Rωτ :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_gt_three, hRωτ_le]),
      Real.sin_le hRωτ_nn⟩
  obtain ⟨hc_lb, hc_ub⟩ := kuramotoC_three_ten_two_bounds
  have hsin2 : 1 / 2 ≤ Real.sin 2 := sin_two_ge_half
  have hη_bound :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos Rωτ) (2 / (1 - ζ / ξ))) < η := by
    refine max_lt ?_ (max_lt ?_ ?_)
    · have hsin_pos : 0 < Real.sin 2 := lt_of_lt_of_le (by norm_num) hsin2
      dsimp only [ξ, η]
      rw [div_lt_iff₀ hsin_pos]
      linarith
    · have hcos_pos : 0 < Real.cos Rωτ := lt_of_lt_of_le (by norm_num) hcos_Rωτ
      dsimp only [η]
      rw [div_lt_iff₀ hcos_pos]
      linarith
    · norm_num [ζ, ξ, η]
  have htan_bound :
      Real.tan Rωτ <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ) := by
    have htan_le : Real.tan Rωτ ≤ 2 * Rωτ := by
      rw [Real.tan_eq_sin_div_cos]
      have hdiv : Real.sin Rωτ / Real.cos Rωτ ≤ Real.sin Rωτ / (1 / 2) :=
        div_le_div_of_nonneg_left hsin_Rωτ.1 (by norm_num) hcos_Rωτ
      linarith [hsin_Rωτ.2]
    rw [hD0_eq]
    dsimp only [ζ, ξ, dInf, η]
    have hden_pos : 0 < (1 + 1 / (1 - (1 / 5 : ℝ))) * 2 * ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 10 2 := by
      positivity [hc_lb]
    have hden_le : (1 + 1 / (1 - (1 / 5 : ℝ))) * 2 * ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 10 2 ≤
        112500 := by
      have : (1 + 1 / (1 - (1 / 5 : ℝ))) * 2 * ((3 - 1 : ℕ) : ℝ) = 9 := by norm_num
      rw [this]
      linarith [hc_ub]
    have hnum_eq : (1 - 2 / (10 : ℝ)) * (1 / 10) = 2 / 25 := by norm_num
    rw [hnum_eq]
    have hrhs_ge : (2 / 25 : ℝ) / 112500 ≤
        (2 / 25) / ((1 + 1 / (1 - (1 / 5 : ℝ))) * 2 * ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 10 2) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have h2R : 2 * Rωτ < (2 / 25 : ℝ) / 112500 := by linarith [hRωτ_le]
    linarith
  have hκ_bound :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin Rωτ) *
          ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ /
          (2 * Real.cos Rωτ)) *
        (1 / ((1 - 2 / η) * dInf)) < κ := by
    rw [hD0_eq, hDΩ_eq]
    dsimp only [ζ, ξ, dInf, η, κ]
    have hsin_small : 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ ≤ 4 * (10 : ℝ)⁻¹ ^ 4 := by
      have h1 : Real.sin Rωτ ≤ 2 * (10 : ℝ)⁻¹ ^ 9 := hsin_Rωτ.2.trans hRωτ_le
      linarith
    have hA_le : (1 / 500 : ℝ) + 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ ≤ 3 / 1000 := by
      linarith [hsin_small]
    have hnum_le :
        ((1 / 500 : ℝ) + 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ) * ((3 - 1 : ℕ) : ℝ) *
          kuramotoC 3 10 2 ≤ (3 / 1000) * 2 * 12500 := by
      have hNm1 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hNm1]
      nlinarith [hA_le, hc_lb, hc_ub, hsin_Rωτ.1]
    have hmid_le :
        ((1 / 500 : ℝ) + 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ) * ((3 - 1 : ℕ) : ℝ) *
          kuramotoC 3 10 2 / (2 * Real.cos Rωτ) ≤ 75 := by
      have h2cos : 1 ≤ 2 * Real.cos Rωτ := by linarith [hcos_Rωτ]
      have hdiv :
          ((1 / 500 : ℝ) + 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ) * ((3 - 1 : ℕ) : ℝ) *
            kuramotoC 3 10 2 / (2 * Real.cos Rωτ) ≤
          ((1 / 500 : ℝ) + 2 * (10 ^ 5 : ℝ) * Real.sin Rωτ) * ((3 - 1 : ℕ) : ℝ) *
            kuramotoC 3 10 2 / 1 :=
        div_le_div_of_nonneg_left (by positivity [hsin_Rωτ.1, hc_lb]) zero_lt_one h2cos
      linarith [hdiv, hnum_le]
    have hcoef1 : (1 + (1 : ℝ) / (1 - 1 / 5)) = 9 / 4 := by norm_num
    have hcoef2 : (1 : ℝ) / ((1 - 2 / 10) * (1 / 10)) = 25 / 2 := by norm_num
    rw [hcoef1, hcoef2]
    linarith
  refine ⟨hκ_pos, by rw [hDΩ_eq]; norm_num, hτ_kur, by rw [hmaxτ]; exact hτ_pos, hinit,
    θ, hsol, by rw [hD0_eq]; norm_num [ζ], by norm_num [ζ, ξ],
    by dsimp only [ξ]; linarith [Real.pi_gt_three], by norm_num [dInf], ?_,
    hη_bound, htan_bound, ?_, hκ_bound⟩
  · rw [hp0_eq]
    exact lt_min (by dsimp only [dInf]; linarith [Real.two_le_pi]) (by norm_num [dInf])
  · dsimp only [dInf, Rωτ] at hRωτ_le ⊢
    linarith [hRωτ_le, Real.two_le_pi]

/-- Concrete 3-oscillator intended-domain non-vacuity witness on the non-universal directed cycle
`directedCycleDigraph 3` (diameter `2`, distinct natural frequencies, positive arc delays, and
distinct initial phases), simultaneously inhabiting all hypotheses of
`mainTheoremA_stronglyConnected` and `theorem_main2` and achieving complete frequency
synchronization. -/
theorem exists_lemma23_witness_directedCycle :
    ∃ (Ω : Fin 3 → ℝ) (κ : ℝ) (τMat : Fin 3 → Fin 3 → ℝ)
      (θ₀ θ : Fin 3 → ℝ → ℝ) (ζ ξ dInf η : ℝ),
      let G := directedCycleDigraph 3
      G.IsStronglyConnected ∧
      ¬ IsAllToAll G ∧
      0 < κ ∧
      0 < natFreqDiam Ω ∧
      IsKuramotoDelayMatrix G τMat ∧
      0 < maxDelay τMat ∧
      IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
      IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
      initPhaseDiam θ₀ (maxDelay τMat) < ζ ∧
      ζ < ξ ∧
      ξ < Real.pi ∧
      0 < dInf ∧
      dInf < min (Real.pi / 2) (phaseDiam θ 0) ∧
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η ∧
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ) ∧
      dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2 ∧
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ ∧
      IsCompleteFreqSync (kuramotoVel θ) := by
  let G := directedCycleDigraph 3
  have hsc : G.IsStronglyConnected := isStronglyConnected_directedCycleDigraph (by omega)
  have hnot_all : ¬ IsAllToAll G := by
    intro hall
    have hadj02 : G.Adj 0 2 := hall 0 2 (by decide)
    rw [directedCycleDigraph_adj] at hadj02
    exact absurd hadj02.1 (by decide)
  have hshared := shared_three_oscillator_params G (fun i h => h.2 rfl)
  dsimp only at hshared
  rcases hshared with ⟨hκ, hDΩ, hτ, hmaxτ, hinit, θ, hsol, hD0ζ, hζξ, hξ, hdInf_pos,
    hdInf_lt, hη, htan, hdelay, hκ_low⟩
  refine ⟨_, _, _, _, θ, _, _, _, _, hsc, hnot_all, hκ, hDΩ, hτ, hmaxτ, hinit, hsol,
    hD0ζ, hζξ, hξ, hdInf_pos, hdInf_lt, hη, htan, hdelay, hκ_low, ?_⟩
  exact mainTheoremA_stronglyConnected (by omega) hsc _ hκ hτ hsol
    hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low

/-- Concrete 3-oscillator intended-domain non-vacuity witness on the all-to-all connected digraph
on `Fin 3` (distinct natural frequencies, positive arc delays, and distinct initial phases),
simultaneously inhabiting all hypotheses of `mainTheoremA_allToAll` and `theorem_main1` and
achieving exponential complete frequency synchronization. -/
theorem exists_lemma23_witness_allToAll :
    ∃ (G : Digraph (Fin 3)) (Ω : Fin 3 → ℝ) (κ : ℝ) (τMat : Fin 3 → Fin 3 → ℝ)
      (θ₀ θ : Fin 3 → ℝ → ℝ) (ζ ξ dInf η : ℝ),
      IsAllToAll G ∧
      0 < κ ∧
      0 < natFreqDiam Ω ∧
      IsKuramotoDelayMatrix G τMat ∧
      0 < maxDelay τMat ∧
      IsKuramotoInitialData (maxDelay τMat) θ₀ ∧
      IsKuramotoSolution G Ω κ τMat θ₀ θ ∧
      initPhaseDiam θ₀ (maxDelay τMat) < ζ ∧
      ζ < ξ ∧
      ξ < Real.pi ∧
      0 < dInf ∧
      dInf < min (Real.pi / 2) (phaseDiam θ 0) ∧
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η ∧
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ) ∧
      dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2 ∧
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((3 - 1 : ℕ) : ℝ) * kuramotoC 3 η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ ∧
      (∃ C > 0, ∃ gamma > 0,
        (∀ t ≥ 0, velDiam (kuramotoVel θ) t ≤ C * Real.exp (-gamma * t)) ∧
        IsCompleteFreqSync (kuramotoVel θ)) := by
  let G : Digraph (Fin 3) := ⟨fun i j => i ≠ j⟩
  have hall : IsAllToAll G := fun _ _ h => h
  have hshared := shared_three_oscillator_params G (fun _ h => h rfl)
  dsimp only at hshared
  rcases hshared with ⟨hκ, hDΩ, hτ, hmaxτ, hinit, θ, hsol, hD0ζ, hζξ, hξ, hdInf_pos,
    hdInf_lt, hη, htan, hdelay, hκ_low⟩
  refine ⟨G, _, _, _, _, θ, _, _, _, _, hall, hκ, hDΩ, hτ, hmaxτ, hinit, hsol,
    hD0ζ, hζξ, hξ, hdInf_pos, hdInf_lt, hη, htan, hdelay, hκ_low, ?_⟩
  exact mainTheoremA_allToAll (by omega) hall _ hκ hτ hsol
    hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low

end Papers.arxiv_2406_01703
