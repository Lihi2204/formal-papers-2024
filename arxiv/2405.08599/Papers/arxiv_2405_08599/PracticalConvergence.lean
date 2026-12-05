module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2405_08599.ErrorEnvelope
public import Papers.arxiv_2405_08599.PracticalTBG

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2405_08599.Benchmarks

/-!
# Practical Pre-Specified Finite-Time (PPT) Convergence Analysis

This module formalizes the convergence analysis of the practical pre-specified finite-time (PPT)
distributed biased min-consensus (DBMC) protocol from Section III and
Section III.A of Yuanqiu Mo and He Wang, *"The distributed biased
min-consensus protocol revisited: pre-specified finite time control strategies and small-gain
based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.ppt_le_zero_of_mem_vPlusClarkeSubdiff`,
  `Papers.arxiv_2405_08599.ppt_le_zero_of_mem_vMinusClarkeSubdiff`: nonpositivity of Clarke
  generalized derivatives of $V^+$ and $V^-$ under the periodic TBG gain (Lemmas 2–3).
- `Papers.arxiv_2405_08599.ppt_vPlus_antitone`,
  `Papers.arxiv_2405_08599.ppt_vMinus_antitone`: antitonicity of $V^+(e(t))$ and $V^-(e(t))$
  on $[0, +\infty)$ along PPT trajectories (Lemmas 2–3).
- `Papers.arxiv_2405_08599.ppt_sourceDist_le`,
  `Papers.arxiv_2405_08599.ppt_eq_zero_of_mem_sources`,
  `Papers.arxiv_2405_08599.ppt_errorVec_le_eMax`,
  `Papers.arxiv_2405_08599.eMax_errorVec_nonneg_of_mem_sources`: persistent overestimate
  invariance $x_i(t) \ge x_i^*$ (Lemma 4), source-node invariance, and
  uniform upper error bound by $e_{\max}(0)$.
- `Papers.arxiv_2405_08599.ppt_layer_error_le`,
  `Papers.arxiv_2405_08599.ppt_layer_error_le_all`: layer-by-layer error decay bound
  $e_i(t) \le \ell \frac{\delta}{1 + \delta} e_{\max}(0)$ for $i \in \mathcal{F}_\ell$ and
  $t \ge \ell T_s$ (Lemma 5, Eq. (22)).
- `Papers.arxiv_2405_08599.ppt_abs_errorVec_le_per_node`,
  `Papers.arxiv_2405_08599.ppt_abs_errorVec_le_diameter`: practical pre-specified finite-time
  error convergence $|e_i(t)| \le \ell \frac{\delta}{1 + \delta} e_{\max}(0)$ and uniform
  diameter bound for all $i \in V$ and $t \ge (\mathcal{D}(G) - 1) T_s$ (Theorem 2, Eq. (23)).
- `Papers.arxiv_2405_08599.pptSol_vPlus_antitone`,
  `Papers.arxiv_2405_08599.pptSol_vMinus_antitone`,
  `Papers.arxiv_2405_08599.pptSol_sourceDist_le`,
  `Papers.arxiv_2405_08599.pptSol_abs_errorVec_le_per_node`,
  `Papers.arxiv_2405_08599.pptSol_abs_errorVec_le_diameter`,
  `Papers.arxiv_2405_08599.ppt_joint_hypotheses_witness`: specializations to the canonical
  global PPT trajectory `pptSol` and non-degenerate joint-hypothesis witness.

## Source correspondence

Corresponds to `manuscript.tex`:
- Lemmas 2–3: lines 514–568.
- Lemma 4: lines 571–576.
- Lemma 5 (`\label{le:bound}`, Eq. (22) `\label{eq:instant}`) and appendix proof: lines 581–587,
  944–989.
- Theorem 2 (`\label{the:ppt}`, Eq. (23) `\label{eq:practical}`) and proof: lines 589–599.
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section PPTTrajectoryEnvelopes

variable {V : Type*}

/-- Lemma 2: every element of the Clarke generalized derivative
`vPlusClarkeSubdiff` under the periodic TBG gain `tbgGain ε T_s δ t` is nonpositive whenever
`ε` is a valid TBG and `0 < δ`. -/
theorem ppt_le_zero_of_mem_vPlusClarkeSubdiff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (t : ℝ) (x : V → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ vPlusClarkeSubdiff G w S (tbgGain ε T_s δ t) x) :
    ξ ≤ 0 :=
  le_zero_of_mem_vPlusClarkeSubdiff hG (tbgGain_nonneg hε hδ t) x hξ

/-- Lemma 3: every element of the Clarke generalized derivative
`vMinusClarkeSubdiff` under the periodic TBG gain `tbgGain ε T_s δ t` is nonpositive whenever
`ε` is a valid TBG and `0 < δ`. -/
theorem ppt_le_zero_of_mem_vMinusClarkeSubdiff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (t : ℝ) (x : V → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ vMinusClarkeSubdiff G w S (tbgGain ε T_s δ t) x) :
    ξ ≤ 0 :=
  le_zero_of_mem_vMinusClarkeSubdiff hG (tbgGain_nonneg hε hδ t) x hξ

/-- Lemma 2: along any continuous trajectory solving the PPT DBMC
right-hand derivative equation on `Set.Ici 0`, the largest overestimate envelope
`t ↦ vPlus (errorVec G w S (x t))` is antitone on `Set.Ici 0`. -/
theorem ppt_vPlus_antitone [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vPlus (errorVec G w S (x t))) (Set.Ici 0) :=
  antitoneOn_vPlus_Ici hG hx_cont (fun t _ ↦ tbgGain_nonneg hε hδ t) hx_deriv

/-- Lemma 3: along any continuous trajectory solving the PPT DBMC right-hand
derivative equation on `Set.Ici 0`, the least underestimate envelope
`t ↦ vMinus (errorVec G w S (x t))` is antitone on `Set.Ici 0`. -/
theorem ppt_vMinus_antitone [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vMinus (errorVec G w S (x t))) (Set.Ici 0) :=
  antitoneOn_vMinus_Ici hG hx_cont (fun t _ ↦ tbgGain_nonneg hε hδ t) hx_deriv

/-- Lemma 4: persistent overestimate invariance along PPT trajectories: if
`x 0` satisfies `IsOverestimateInit` and `0 ≤ x 0 i` on `S`, then `sourceDist G w S i ≤ x t i`
for all `t ≥ 0` and all `i : V`. -/
theorem ppt_sourceDist_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS : ∀ i ∈ S, 0 ≤ x 0 i) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    sourceDist G w S i ≤ x t i :=
  sourceDist_le_of_isOverestimateInit_Ici hG hx_cont (fun s _ ↦ tbgGain_nonneg hε hδ s)
    hx_deriv hS hx₀ ht i

/-- Along any continuous PPT trajectory with `x 0 i = 0` on `S`, every source node `i ∈ S`
satisfies `x t i = 0` for all `t ≥ 0`. -/
theorem ppt_eq_zero_of_mem_sources [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    {ε : ℝ → ℝ} {T_s δ : ℝ} {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) {t : ℝ} (ht : 0 ≤ t) {i : V} (hi : i ∈ S) :
    x t i = 0 :=
  eq_zero_of_mem_sources_of_Ici G w S hx_cont hx_deriv hi (hS0 i hi) ht

/-- Whenever `x₀` vanishes on `S` under `IsDBMCGraph`, the maximum initial error
`eMax (errorVec G w S x₀)` is nonnegative. -/
theorem eMax_errorVec_nonneg_of_mem_sources [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {x₀ : V → ℝ} (hS0 : ∀ i ∈ S, x₀ i = 0) :
    0 ≤ eMax (errorVec G w S x₀) := by
  obtain ⟨s, hs⟩ := hG.sources_nonempty
  calc (0 : ℝ) = errorVec G w S x₀ s := by
        rw [errorVec_of_mem_sources hG x₀ hs, hS0 s hs]
    _ ≤ eMax (errorVec G w S x₀) := le_eMax _ s

/-- Uniform upper error bound along PPT trajectories: if `x 0 i = 0` on `S`, then
`errorVec G w S (x t) i ≤ eMax (errorVec G w S (x 0))` for all `t ≥ 0` and all `i : V`. -/
theorem ppt_errorVec_le_eMax [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    errorVec G w S (x t) i ≤ eMax (errorVec G w S (x 0)) := by
  obtain ⟨s, hs⟩ := hG.sources_nonempty
  exact (le_vPlus_zero_of_Ici hG hx_cont (fun r _ ↦ tbgGain_nonneg hε hδ r) hx_deriv ht i).trans_eq
    (vPlus_eq_eMax_of_mem_sources hG hs (hS0 s hs))

end PPTTrajectoryEnvelopes

section LayerDecayAndPPTConvergence

variable {V : Type*}

private lemma hasDerivWithinAt_errorVec_Ici [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    {η : ℝ → ℝ} {x : ℝ → V → ℝ} {t : ℝ} (i : V)
    (hx_deriv : HasDerivWithinAt (fun s ↦ x s i) (dbmcVecField G w S (η t) (x t) i) (Set.Ioi t) t) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s) i)
      (dbmcVecField G w S (η t) (x t) i) (Set.Ici t) t := by
  have hd : HasDerivWithinAt (fun s ↦ x s i - sourceDist G w S i)
      (dbmcVecField G w S (η t) (x t) i) (Set.Ici t) t :=
    hasDerivWithinAt_Ioi_iff_Ici.mp (hx_deriv.sub_const (sourceDist G w S i))
  simpa only [errorVec_apply] using hd

private lemma continuousOn_errorVec_coord (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {x : ℝ → V → ℝ} {s : Set ℝ} (hx_cont : ContinuousOn x s) (i : V) :
    ContinuousOn (fun t ↦ errorVec G w S (x t) i) s := by
  have hcoord : ContinuousOn (fun t ↦ x t i - sourceDist G w S i) s :=
    ((continuous_apply i).comp_continuousOn hx_cont).sub continuousOn_const
  simpa only [errorVec_apply] using hcoord

private lemma tbg_upper_bound_of_ge_mul {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ)
    (m : ℕ) (c B : ℝ) (hcB : c ≤ B) {y y' : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Ici ((m : ℝ) * T_s)))
    (hy_deriv : ∀ t ∈ Set.Ici ((m : ℝ) * T_s), HasDerivWithinAt y (y' t) (Set.Ici t) t)
    (hy_le : ∀ t ∈ Set.Ici ((m : ℝ) * T_s), y' t ≤ -tbgGain ε T_s δ t * (y t - c))
    (hym : y ((m : ℝ) * T_s) ≤ B) {t : ℝ} (ht : (m : ℝ) * T_s ≤ t) :
    y t ≤ B := by
  have hstep : ∀ (k : ℕ), y ((k : ℝ) * T_s) ≤ B →
      ∀ s ∈ Set.Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s), (m : ℝ) * T_s ≤ (k : ℝ) * T_s →
        y s ≤ B := by
    intro k hyk s hs hmk
    have hsub : Set.Icc ((k : ℝ) * T_s) (((k : ℝ) + 1) * T_s) ⊆ Set.Ici ((m : ℝ) * T_s) :=
      fun r hr ↦ hmk.trans hr.1
    have hcomp := tbg_shifted_comparison_on_Icc hε hδ k c (hy_cont.mono hsub)
      (fun r hr ↦ hy_deriv r (hsub (Set.Ico_subset_Icc_self hr)))
      (fun r hr ↦ hy_le r (hsub (Set.Ico_subset_Icc_self hr))) hs
    have hτ : s - (k : ℝ) * T_s ∈ Set.Ici 0 := sub_nonneg.mpr hs.1
    have hε0 : 0 ≤ ε (s - (k : ℝ) * T_s) := hε.nonneg_of_mem_Ici hτ
    have hε1 : ε (s - (k : ℝ) * T_s) ≤ 1 := hε.le_one_of_mem_Ici hτ
    have h1δ : 0 < 1 + δ := by linarith
    have hfac_nonneg : 0 ≤ 1 - ε (s - (k : ℝ) * T_s) / (1 + δ) := by
      have : ε (s - (k : ℝ) * T_s) / (1 + δ) ≤ 1 := (div_le_one h1δ).mpr (by linarith)
      linarith
    have hfac_le_one : 1 - ε (s - (k : ℝ) * T_s) / (1 + δ) ≤ 1 := by
      have : 0 ≤ ε (s - (k : ℝ) * T_s) / (1 + δ) := div_nonneg hε0 h1δ.le
      linarith
    have h1 : (y ((k : ℝ) * T_s) - c) * (1 - ε (s - (k : ℝ) * T_s) / (1 + δ)) ≤
        (B - c) * (1 - ε (s - (k : ℝ) * T_s) / (1 + δ)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hyk c) hfac_nonneg
    have h2 : (B - c) * (1 - ε (s - (k : ℝ) * T_s) / (1 + δ)) ≤ B - c := by
      simpa using mul_le_mul_of_nonneg_left hfac_le_one (sub_nonneg.mpr hcB)
    linarith
  have hgrid : ∀ d : ℕ, y (((m + d : ℕ) : ℝ) * T_s) ≤ B := by
    intro d
    induction d with
    | zero => simpa using hym
    | succ d ih =>
      have hmk : (m : ℝ) * T_s ≤ ((m + d : ℕ) : ℝ) * T_s := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right m d)) hε.ts_pos.le
      have hb : ((m + d + 1 : ℕ) : ℝ) * T_s ∈
          Set.Icc (((m + d : ℕ) : ℝ) * T_s) ((((m + d : ℕ) : ℝ) + 1) * T_s) := by
        push_cast
        exact ⟨by nlinarith [hε.ts_pos], le_rfl⟩
      simpa [Nat.add_assoc] using hstep (m + d) ih _ hb hmk
  set k : ℕ := Nat.floor (t / T_s)
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg m) hε.ts_pos.le).trans ht
  have hmk_nat : m ≤ k := Nat.le_floor ((le_div_iff₀ hε.ts_pos).mpr ht)
  have hmk : (m : ℝ) * T_s ≤ (k : ℝ) * T_s :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk_nat) hε.ts_pos.le
  have hyk : y ((k : ℝ) * T_s) ≤ B := by
    have hk_eq : m + (k - m) = k := Nat.add_sub_of_le hmk_nat
    simpa [hk_eq] using hgrid (k - m)
  have hk_le : (k : ℝ) * T_s ≤ t :=
    (le_div_iff₀ hε.ts_pos).mp (Nat.floor_le (div_nonneg ht0 hε.ts_pos.le))
  have hk_lt : t < ((k : ℝ) + 1) * T_s :=
    (div_lt_iff₀ hε.ts_pos).mp (Nat.lt_floor_add_one (t / T_s))
  exact hstep k hyk t ⟨hk_le, hk_lt.le⟩ hmk

private lemma ppt_layer_one_error_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {i : V} (hi : i ∈ longestShortestPathLayer G w S 1) {t : ℝ} (ht : T_s ≤ t) :
    errorVec G w S (x t) i ≤ (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
  obtain ⟨j, hj, hj0⟩ := exists_mem_trueParents_mem_longestShortestPathLayer hG le_rfl hi
  have hjS : j ∈ S := by rwa [longestShortestPathLayer_zero hG] at hj0
  have hiS : i ∉ S := notMem_sources_of_mem_trueParents hj
  have hadj : G.Adj i j := adj_of_mem_trueParents hj
  have hdist : sourceDist G w S i = sourceDist G w S j + w i j :=
    sourceDist_eq_add_weight_of_mem_trueParents hj
  have hS_nonneg : ∀ k ∈ S, 0 ≤ x 0 k := fun k hk ↦ (hS0 k hk).ge
  have hode : ∀ s ≥ 0,
      dbmcVecField G w S (tbgGain ε T_s δ s) (x s) i =
        -tbgGain ε T_s δ s * errorVec G w S (x s) i := by
    intro s hs
    have hxj : x s j = 0 := ppt_eq_zero_of_mem_sources G w S hx_cont hx_deriv hS0 hs hjS
    have hmin_eq : dbmcNeighborMin G w (x s) i = sourceDist G w S i := by
      refine le_antisymm ?_ ?_
      · calc dbmcNeighborMin G w (x s) i
            ≤ x s j + w i j := dbmcNeighborMin_le_add_weight G w (x s) hadj
          _ = sourceDist G w S j + w i j := by
              rw [hxj, sourceDist_eq_zero_of_mem hG hjS]
          _ = sourceDist G w S i := hdist.symm
      · refine (le_dbmcNeighborMin_iff hG (x s) i (sourceDist G w S i)).mpr fun k hik ↦ ?_
        have hk1 := sourceDist_le_add_weight hG hik
        have hk2 := ppt_sourceDist_le hG hε hδ hx_cont hx_deriv hS_nonneg hx₀ hs k
        linarith
    rw [dbmcVecField_of_notMem G w S _ (x s) hiS, hmin_eq, errorVec_apply]
  have hts_eq : errorVec G w S (x T_s) i = (δ / (1 + δ)) * errorVec G w S (x 0) i :=
    tbg_linear_ode_at_ts hε hδ
      ((continuousOn_errorVec_coord G w S hx_cont i).mono Set.Icc_subset_Ici_self) rfl
      fun s hs ↦ by
        rw [← hode s hs.1]
        exact hasDerivWithinAt_errorVec_Ici G w S i (hx_deriv s hs.1 i)
  have h1δ : 0 < 1 + δ := by linarith
  have hts_le : errorVec G w S (x T_s) i ≤ (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
    rw [hts_eq]
    exact mul_le_mul_of_nonneg_left (le_eMax _ i) (div_nonneg hδ.le h1δ.le)
  have hsub : Set.Ici ((1 : ℕ) * T_s) ⊆ Set.Ici (0 : ℝ) := fun s hs ↦
    (mul_nonneg (Nat.cast_nonneg 1) hε.ts_pos.le).trans hs
  refine tbg_upper_bound_of_ge_mul hε hδ 1 0
    ((δ / (1 + δ)) * eMax (errorVec G w S (x 0)))
    (mul_nonneg (div_nonneg hδ.le h1δ.le) (eMax_errorVec_nonneg_of_mem_sources hG hS0))
    ((continuousOn_errorVec_coord G w S hx_cont i).mono hsub)
    (fun s hs ↦ hasDerivWithinAt_errorVec_Ici G w S i (hx_deriv s (hsub hs) i))
    (fun s hs ↦ by
      rw [hode s (hsub hs), sub_zero])
    (by simpa using hts_le)
    (by simpa using ht)

/-- Lemma 5 (`\label{le:bound}`, Eq. (22) `\label{eq:instant}`): layer-by-layer upper error bound
along PPT trajectories: for every layer index `ℓ ≥ 1`, every vertex
`i ∈ longestShortestPathLayer G w S ℓ`, and every `t ≥ ℓ * T_s`, the state error satisfies
`errorVec G w S (x t) i ≤ ℓ * (δ / (1 + δ)) * eMax (errorVec G w S (x 0))`. -/
theorem ppt_layer_error_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ)
    {t : ℝ} (ht : (ℓ : ℝ) * T_s ≤ t) :
    errorVec G w S (x t) i ≤ (ℓ : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
  induction ℓ, hℓ using Nat.le_induction generalizing i t with
  | base =>
    simpa using ppt_layer_one_error_le hG hε hδ hx_cont hx_deriv hS0 hx₀ hi (by simpa using ht)
  | succ ℓ hℓ ih =>
    obtain ⟨j, hj, hj_layer⟩ :=
      exists_mem_trueParents_mem_longestShortestPathLayer hG (by omega : 1 ≤ ℓ + 1) hi
    have hj_mem : j ∈ longestShortestPathLayer G w S ℓ := by
      simpa using hj_layer
    have hiS : i ∉ S := notMem_sources_of_mem_trueParents hj
    have hadj : G.Adj i j := adj_of_mem_trueParents hj
    have hdist : sourceDist G w S i = sourceDist G w S j + w i j :=
      sourceDist_eq_add_weight_of_mem_trueParents hj
    set E₀ : ℝ := eMax (errorVec G w S (x 0))
    set C : ℝ := (ℓ : ℝ) * (δ / (1 + δ)) * E₀
    have hE₀ : 0 ≤ E₀ := eMax_errorVec_nonneg_of_mem_sources hG hS0
    have h1δ : 0 < 1 + δ := by linarith
    have hratio : 0 ≤ δ / (1 + δ) := div_nonneg hδ.le h1δ.le
    have hderiv_le : ∀ s ≥ (ℓ : ℝ) * T_s,
        dbmcVecField G w S (tbgGain ε T_s δ s) (x s) i ≤
          -tbgGain ε T_s δ s * (errorVec G w S (x s) i - C) := by
      intro s hs
      have hej : errorVec G w S (x s) j ≤ C := ih hj_mem hs
      have hmin_le : dbmcNeighborMin G w (x s) i ≤ x s j + w i j :=
        dbmcNeighborMin_le_add_weight G w (x s) hadj
      have hdiff_le : errorVec G w S (x s) i - C ≤ x s i - dbmcNeighborMin G w (x s) i := by
        simp only [errorVec_apply] at hej ⊢
        linarith
      rw [dbmcVecField_of_notMem G w S _ (x s) hiS]
      exact mul_le_mul_of_nonpos_left hdiff_le (neg_nonpos.mpr (tbgGain_nonneg hε hδ s))
    have hsub_ℓ : Set.Icc ((ℓ : ℝ) * T_s) (((ℓ : ℝ) + 1) * T_s) ⊆ Set.Ici (0 : ℝ) :=
      fun s hs ↦ (mul_nonneg (Nat.cast_nonneg ℓ) hε.ts_pos.le).trans hs.1
    have hsucc_shift := tbg_shifted_comparison_at_succ hε hδ ℓ C
      ((continuousOn_errorVec_coord G w S hx_cont i).mono hsub_ℓ)
      (fun s hs ↦ hasDerivWithinAt_errorVec_Ici G w S i
        (hx_deriv s (hsub_ℓ (Set.Ico_subset_Icc_self hs)) i))
      (fun s hs ↦ hderiv_le s hs.1)
    have hℓ_bound : errorVec G w S (x ((ℓ : ℝ) * T_s)) i ≤ E₀ :=
      ppt_errorVec_le_eMax hG hε hδ hx_cont hx_deriv hS0
        (mul_nonneg (Nat.cast_nonneg ℓ) hε.ts_pos.le) i
    have hsucc_bound :
        errorVec G w S (x (((ℓ + 1 : ℕ) : ℝ) * T_s)) i ≤
          ((ℓ + 1 : ℕ) : ℝ) * (δ / (1 + δ)) * E₀ := by
      have hcast : ((ℓ + 1 : ℕ) : ℝ) * T_s = ((ℓ : ℝ) + 1) * T_s := by push_cast; ring
      have h1 : errorVec G w S (x (((ℓ : ℝ) + 1) * T_s)) i ≤
          (δ / (1 + δ)) * (E₀ - C) + C := by
        have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hℓ_bound C) hratio
        linarith
      have hsq : 0 ≤ (ℓ : ℝ) * (δ / (1 + δ)) ^ 2 * E₀ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (sq_nonneg _)) hE₀
      have halg : (δ / (1 + δ)) * (E₀ - C) + C =
          ((ℓ + 1 : ℕ) : ℝ) * (δ / (1 + δ)) * E₀ - (ℓ : ℝ) * (δ / (1 + δ)) ^ 2 * E₀ := by
        dsimp [C]
        push_cast
        ring
      rw [hcast]
      linarith
    have hsub_succ : Set.Ici (((ℓ + 1 : ℕ) : ℝ) * T_s) ⊆ Set.Ici (0 : ℝ) := fun s hs ↦
      (mul_nonneg (Nat.cast_nonneg (ℓ + 1)) hε.ts_pos.le).trans hs
    have hge_ℓ : ∀ s ∈ Set.Ici (((ℓ + 1 : ℕ) : ℝ) * T_s), (ℓ : ℝ) * T_s ≤ s := by
      intro s hs
      have hle : (ℓ : ℝ) * T_s ≤ ((ℓ + 1 : ℕ) : ℝ) * T_s :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ ℓ)) hε.ts_pos.le
      exact hle.trans hs
    exact tbg_upper_bound_of_ge_mul hε hδ (ℓ + 1) C
      (((ℓ + 1 : ℕ) : ℝ) * (δ / (1 + δ)) * E₀)
      (by
        have hdiff : ((ℓ + 1 : ℕ) : ℝ) * (δ / (1 + δ)) * E₀ - C = (δ / (1 + δ)) * E₀ := by
          dsimp [C]; push_cast; ring
        have hnn : 0 ≤ (δ / (1 + δ)) * E₀ := mul_nonneg hratio hE₀
        linarith)
      ((continuousOn_errorVec_coord G w S hx_cont i).mono hsub_succ)
      (fun s hs ↦ hasDerivWithinAt_errorVec_Ici G w S i (hx_deriv s (hsub_succ hs) i))
      (fun s hs ↦ hderiv_le s (hge_ℓ s hs))
      hsucc_bound ht

/-- Lemma 5 (`\label{le:bound}`, Eq. (22) `\label{eq:instant}`): unified layer-by-layer error bound
across all layers `ℓ : ℕ` (including `ℓ = 0` on `S`): for every
`i ∈ longestShortestPathLayer G w S ℓ` and `t ≥ ℓ * T_s`,
`errorVec G w S (x t) i ≤ ℓ * (δ / (1 + δ)) * eMax (errorVec G w S (x 0))`. -/
theorem ppt_layer_error_le_all [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {ℓ : ℕ} {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ)
    {t : ℝ} (ht : (ℓ : ℝ) * T_s ≤ t) :
    errorVec G w S (x t) i ≤ (ℓ : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · have hiS : i ∈ S := by rwa [longestShortestPathLayer_zero hG] at hi
    have ht0 : 0 ≤ t := by simpa using ht
    rw [errorVec_of_mem_sources hG (x t) hiS,
      ppt_eq_zero_of_mem_sources G w S hx_cont hx_deriv hS0 ht0 hiS]
    simp
  · exact ppt_layer_error_le hG hε hδ hx_cont hx_deriv hS0 hx₀ hpos hi ht

/-- Theorem 2 (`\label{the:ppt}`, Eq. (23) `\label{eq:practical}`): practical pre-specified
finite-time (PPT) per-node convergence bound: under `IsDBMCGraph`, `IsTBG`, `0 < δ`, zero initial
source states, and `IsOverestimateInit`, every vertex `i : V` satisfies
`|errorVec G w S (x t) i| ≤ maxShortestPathHops G w S i * (δ / (1 + δ)) *
eMax (errorVec G w S (x 0))` for all `t ≥ (effectiveDiameter G w S - 1) * T_s` (covering source
nodes `i ∈ S`, where `maxShortestPathHops G w S i = 0`, as well as non-source nodes in layers
`1 ≤ ℓ ≤ effectiveDiameter G w S - 1`). -/
theorem ppt_abs_errorVec_le_per_node [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * T_s ≤ t) (i : V) :
    |errorVec G w S (x t) i| ≤
      (maxShortestPathHops G w S i : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
  have ht0 : 0 ≤ t :=
    (mul_nonneg (Nat.cast_nonneg (effectiveDiameter G w S - 1)) hε.ts_pos.le).trans ht
  have hS_nonneg : ∀ k ∈ S, 0 ≤ x 0 k := fun k hk ↦ (hS0 k hk).ge
  have herr_nonneg : 0 ≤ errorVec G w S (x t) i := by
    rw [errorVec_apply, sub_nonneg]
    exact ppt_sourceDist_le hG hε hδ hx_cont hx_deriv hS_nonneg hx₀ ht0 i
  have hlt : maxShortestPathHops G w S i < effectiveDiameter G w S :=
    maxShortestPathHops_lt_effectiveDiameter hG i
  have hle_diam : maxShortestPathHops G w S i ≤ effectiveDiameter G w S - 1 := by omega
  have ht_layer : (maxShortestPathHops G w S i : ℝ) * T_s ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_diam) hε.ts_pos.le).trans ht
  rw [abs_of_nonneg herr_nonneg]
  exact ppt_layer_error_le_all hG hε hδ hx_cont hx_deriv hS0 hx₀
    (mem_longestShortestPathLayer_iff G w S _ i |>.mpr rfl) ht_layer

/-- Theorem 2 (`\label{the:ppt}`, Eq. (23) `\label{eq:practical}`): uniform diameter-level
practical pre-specified finite-time (PPT) convergence bound: for all
`t ≥ (effectiveDiameter G w S - 1) * T_s` and all `i : V`,
`|errorVec G w S (x t) i| ≤ (effectiveDiameter G w S - 1) * (δ / (1 + δ)) *
eMax (errorVec G w S (x 0))`. -/
theorem ppt_abs_errorVec_le_diameter [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x : ℝ → V → ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici 0, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (tbgGain ε T_s δ t) (x t) i) (Set.Ioi t) t)
    (hS0 : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * T_s ≤ t) (i : V) :
    |errorVec G w S (x t) i| ≤
      ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hfac : 0 ≤ (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) :=
    mul_nonneg (div_nonneg hδ.le h1δ.le) (eMax_errorVec_nonneg_of_mem_sources hG hS0)
  have hle : (maxShortestPathHops G w S i : ℝ) ≤ ((effectiveDiameter G w S - 1 : ℕ) : ℝ) := by
    have hlt := maxShortestPathHops_lt_effectiveDiameter hG i
    exact Nat.cast_le.mpr (by omega)
  calc |errorVec G w S (x t) i|
      ≤ (maxShortestPathHops G w S i : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) :=
        ppt_abs_errorVec_le_per_node hG hε hδ hx_cont hx_deriv hS0 hx₀ ht i
    _ = (maxShortestPathHops G w S i : ℝ) * ((δ / (1 + δ)) * eMax (errorVec G w S (x 0))) := by
        ring
    _ ≤ ((effectiveDiameter G w S - 1 : ℕ) : ℝ) *
          ((δ / (1 + δ)) * eMax (errorVec G w S (x 0))) :=
        mul_le_mul_of_nonneg_right hle hfac
    _ = ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S (x 0)) := by
        ring

end LayerDecayAndPPTConvergence

section CanonicalPPTSolution

variable {V : Type*}

private lemma continuousOn_pptSol_Ici [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ) :
    ContinuousOn (pptSol G w S ε T_s δ x₀) (Set.Ici 0) :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_pptSol hG hε hδ x₀ t).continuousAt).continuousOn

private lemma hasDerivWithinAt_pptSol_Ioi [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ)
    (t : ℝ) (i : V) :
    HasDerivWithinAt (fun s ↦ pptSol G w S ε T_s δ x₀ s i)
      (dbmcVecField G w S (tbgGain ε T_s δ t) (pptSol G w S ε T_s δ x₀ t) i) (Set.Ioi t) t :=
  (hasDerivAt_pptSol_apply hG hε hδ x₀ t i).hasDerivWithinAt

/-- Antitonicity of `vPlus` along the canonical global PPT solution `pptSol`. -/
theorem pptSol_vPlus_antitone [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ) :
    AntitoneOn (fun t ↦ vPlus (errorVec G w S (pptSol G w S ε T_s δ x₀ t))) (Set.Ici 0) :=
  ppt_vPlus_antitone hG hε hδ (continuousOn_pptSol_Ici hG hε hδ x₀)
    fun t _ i ↦ hasDerivWithinAt_pptSol_Ioi hG hε hδ x₀ t i

/-- Antitonicity of `vMinus` along the canonical global PPT solution `pptSol`. -/
theorem pptSol_vMinus_antitone [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) (x₀ : V → ℝ) :
    AntitoneOn (fun t ↦ vMinus (errorVec G w S (pptSol G w S ε T_s δ x₀ t))) (Set.Ici 0) :=
  ppt_vMinus_antitone hG hε hδ (continuousOn_pptSol_Ici hG hε hδ x₀)
    fun t _ i ↦ hasDerivWithinAt_pptSol_Ioi hG hε hδ x₀ t i

/-- Persistent overestimate invariance along `pptSol` under `IsOverestimateInit` and
`0 ≤ x₀ i` on `S`. -/
theorem pptSol_sourceDist_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x₀ : V → ℝ}
    (hS : ∀ i ∈ S, 0 ≤ x₀ i) (hx₀ : IsOverestimateInit G w S x₀)
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    sourceDist G w S i ≤ pptSol G w S ε T_s δ x₀ t i :=
  ppt_sourceDist_le hG hε hδ (continuousOn_pptSol_Ici hG hε hδ x₀)
    (fun s _ j ↦ hasDerivWithinAt_pptSol_Ioi hG hε hδ x₀ s j)
    (by simpa [pptSol_init] using hS) (by simpa [pptSol_init] using hx₀) ht i

/-- Per-node practical pre-specified finite-time convergence bound along `pptSol` for all
`t ≥ (effectiveDiameter G w S - 1) * T_s` and all `i : V`. -/
theorem pptSol_abs_errorVec_le_per_node [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x₀ : V → ℝ}
    (hS0 : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀)
    {t : ℝ} (ht : ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * T_s ≤ t) (i : V) :
    |errorVec G w S (pptSol G w S ε T_s δ x₀ t) i| ≤
      (maxShortestPathHops G w S i : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S x₀) := by
  simpa [pptSol_init] using ppt_abs_errorVec_le_per_node hG hε hδ
    (continuousOn_pptSol_Ici hG hε hδ x₀)
    (fun s _ j ↦ hasDerivWithinAt_pptSol_Ioi hG hε hδ x₀ s j)
    (by simpa [pptSol_init] using hS0) (by simpa [pptSol_init] using hx₀) ht i

/-- Uniform diameter-level practical pre-specified finite-time convergence bound along `pptSol`
for all `t ≥ (effectiveDiameter G w S - 1) * T_s` and all `i : V`. -/
theorem pptSol_abs_errorVec_le_diameter [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ε : ℝ → ℝ} {T_s δ : ℝ} (hε : IsTBG ε T_s) (hδ : 0 < δ) {x₀ : V → ℝ}
    (hS0 : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀)
    {t : ℝ} (ht : ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * T_s ≤ t) (i : V) :
    |errorVec G w S (pptSol G w S ε T_s δ x₀ t) i| ≤
      ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S x₀) := by
  simpa [pptSol_init] using ppt_abs_errorVec_le_diameter hG hε hδ
    (continuousOn_pptSol_Ici hG hε hδ x₀)
    (fun s _ j ↦ hasDerivWithinAt_pptSol_Ioi hG hε hδ x₀ s j)
    (by simpa [pptSol_init] using hS0) (by simpa [pptSol_init] using hx₀) ht i

/-- **Joint Non-Vacuity Witness**: simultaneous realization of all standing and Section III.A
hypotheses and Theorem 2 (`\label{the:ppt}`, Eqs. (22)–(23)) conclusions on the 9-node benchmark
graph of Figure 2 with `T_s = 4`, `ε = tbgPoly4`,
`δ = 1 / 10`, zero source initialization, strict non-source overestimates (`0 < eMax`), and
explicit convergence bounds for `t ≥ 8` (`(effectiveDiameter - 1) * T_s = 2 * 4 = 8`). -/
theorem ppt_joint_hypotheses_witness :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj) (w : Fin 9 → Fin 9 → ℝ)
      (S : Set (Fin 9)) (_ : DecidablePred (· ∈ S)) (δ : ℝ) (x₀ : Fin 9 → ℝ),
      IsDBMCGraph G w S ∧
      S.Nonempty ∧
      Sᶜ.Nonempty ∧
      2 < effectiveDiameter G w S ∧
      IsTBG tbgPoly4 4 ∧
      0 < δ ∧
      (∀ i ∈ S, x₀ i = 0) ∧
      IsOverestimateInit G w S x₀ ∧
      0 < eMax (errorVec G w S x₀) ∧
      (∀ t ≥ 0, ∀ i : Fin 9, sourceDist G w S i ≤ pptSol G w S tbgPoly4 4 δ x₀ t i) ∧
      (∀ t ≥ ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * 4, ∀ i : Fin 9,
        |errorVec G w S (pptSol G w S tbgPoly4 4 δ x₀ t) i| ≤
          (maxShortestPathHops G w S i : ℝ) * (δ / (1 + δ)) * eMax (errorVec G w S x₀)) ∧
      (∀ t ≥ ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * 4, ∀ i : Fin 9,
        |errorVec G w S (pptSol G w S tbgPoly4 4 δ x₀ t) i| ≤
          ((effectiveDiameter G w S - 1 : ℕ) : ℝ) * (δ / (1 + δ)) *
            eMax (errorVec G w S x₀)) := by
  let δ : ℝ := 1 / 10
  let x₀ : Fin 9 → ℝ := fun i ↦
    if i = 0 ∨ i = 8 then 0 else sourceDist fig2Graph fig2Weight fig2Sources i + 1
  have hδ : 0 < δ := by norm_num [δ]
  have hS0 : ∀ i ∈ fig2Sources, x₀ i = 0 := by
    intro i hi
    rw [fig2Sources_def] at hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    simp [x₀, hi]
  have hx₀ : IsOverestimateInit fig2Graph fig2Weight fig2Sources x₀ := by
    rw [isOverestimateInit_iff]
    intro i hi
    rw [fig2Sources_def] at hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    simp [x₀, hi]
  have hemax : 0 < eMax (errorVec fig2Graph fig2Weight fig2Sources x₀) := by
    have h1_val : errorVec fig2Graph fig2Weight fig2Sources x₀ 1 = 1 := by
      rw [errorVec_apply]
      simp [x₀]
    exact lt_of_lt_of_le zero_lt_one (h1_val ▸ le_eMax _ 1)
  let hdecAdj : DecidableRel fig2Graph.Adj :=
    fun i j ↦ inferInstanceAs (Decidable (fig2Adj i j = true))
  let hdecS : DecidablePred (· ∈ fig2Sources) := Classical.decPred _
  refine ⟨fig2Graph, hdecAdj, fig2Weight, fig2Sources, hdecS, δ, x₀,
    isDBMCGraph_fig2, ⟨0, by rw [fig2Sources_def]; simp⟩, ⟨1, by rw [fig2Sources_def]; simp⟩,
    by rw [effectiveDiameter_fig2]; norm_num, isTBG_tbgPoly4, hδ, hS0, hx₀, hemax, ?_, ?_, ?_⟩
  · intro t ht i
    exact pptSol_sourceDist_le isDBMCGraph_fig2 isTBG_tbgPoly4 hδ
      (fun k hk ↦ (hS0 k hk).ge) hx₀ ht i
  · intro t ht i
    exact pptSol_abs_errorVec_le_per_node isDBMCGraph_fig2 isTBG_tbgPoly4 hδ hS0 hx₀ ht i
  · intro t ht i
    exact pptSol_abs_errorVec_le_diameter isDBMCGraph_fig2 isTBG_tbgPoly4 hδ hS0 hx₀ ht i

end CanonicalPPTSolution

end Papers.arxiv_2405_08599
