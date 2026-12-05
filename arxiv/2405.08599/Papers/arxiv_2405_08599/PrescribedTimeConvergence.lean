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
public import Papers.arxiv_2405_08599.PrescribedTimeODE

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pre-Specified Finite Time Convergence, Error Bounds, and Global Uniqueness

This module formalizes the convergence analysis, error bounds, exact finite-time settling, and
global uniqueness for the pre-specified finite time (PT) distributed biased min-consensus (DBMC)
protocol from Section III.B and the Appendix of Yuanqiu Mo and He Wang, *"The
distributed biased min-consensus protocol revisited: pre-specified finite time control strategies
and small-gain based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.le_zero_of_mem_vPlusClarkeSubdiff_ptGain`,
  `Papers.arxiv_2405_08599.le_zero_of_mem_vMinusClarkeSubdiff_ptGain`,
  `Papers.arxiv_2405_08599.antitoneOn_vPlus_pt_Ico`,
  `Papers.arxiv_2405_08599.antitoneOn_vMinus_pt_Ico`,
  `Papers.arxiv_2405_08599.pt_overestimate_invariance_Ico`: Clarke derivative nonpositivity,
  envelope antitonicity, and persistent overestimate invariance on $[0, \bar{T}_s)$ (Lemma 7).
- `Papers.arxiv_2405_08599.errorVec_eq_ptDecayFactor_mul_of_layer_one`,
  `Papers.arxiv_2405_08599.tendsto_errorVec_layer_nhdsLT`,
  `Papers.arxiv_2405_08599.tendsto_errorVec_nhdsLT`,
  `Papers.arxiv_2405_08599.tendsto_pt_nhdsLT`: layer-1 exact decay and left-hand limit
  convergence $x_i(t) \to x_i^*$ as $t \to \bar{T}_s^-$ across all layers $\mathcal{F}_\ell$
  (Lemma 8, Eq. (29) `\label{eq:leftlimit}`).
- `Papers.arxiv_2405_08599.tendsto_ptGain_mul_errorVec_layer_one_nhdsLT`,
  `Papers.arxiv_2405_08599.tendsto_dbmcVecField_layer_one_nhdsLT`: vanishing left-hand derivative
  limit for first-layer nodes $\mathcal{F}_1$ (Lemma 9 first claim, Eq. (30) `\label{eq:leftdot}`).
- `Papers.arxiv_2405_08599.lemma9_eq_upper_counterexample`,
  `Papers.arxiv_2405_08599.errorVec_le_ptDecayFactor_pow_mul`,
  `Papers.arxiv_2405_08599.errorVec_le_ptDecayFactor_two_pow_mul`: explicit 5-vertex path graph
  counterexample to the unscaled factor $k$ in Eq. (31) at layer $\ell = 4$,
  together with the sharp inductive upper bound with layer-dependent factor $k^{\ell - 1}$ (and
  $k = 2$ specialization).
- `Papers.arxiv_2405_08599.tendsto_ptGain_mul_errorVec_nhdsLT`,
  `Papers.arxiv_2405_08599.tendsto_dbmcVecField_pt_nhdsLT`: squeeze-theorem left-hand limit
  $\lim_{t \to \bar{T}_s^-} \dot{x}_i(t) = 0$ for all vertices (Lemma 10,
  Eq. (32) `\label{eq:remaining}`).
- `Papers.arxiv_2405_08599.ptSolGlobal`,
  `Papers.arxiv_2405_08599.continuousOn_ptSolGlobal_Ici`,
  `Papers.arxiv_2405_08599.hasDerivWithinAt_ptSolGlobal_Ici`,
  `Papers.arxiv_2405_08599.hasDerivAt_ptSolGlobal_Ioi`,
  `Papers.arxiv_2405_08599.ptSolGlobal_eq_sourceDist_of_le`,
  `Papers.arxiv_2405_08599.eq_ptSolGlobal_of_hasDerivWithinAt_Ici`: global continuous and
  differentiable PT trajectory on $[0, +\infty)$, exact finite-time settling at $\bar{T}_s$
  (Theorem 3), and global uniqueness on $[0, +\infty)$ (Theorem 4,
  Section III.B concluding uniqueness theorem).

## Source correspondence

Corresponds to `manuscript.tex`:
- Lemma 7: lines 644–650.
- Lemma 8 (`\label{le:leftlimit}`, Eq. (29) `\label{eq:leftlimit}`): lines 652–657, 1005–1035.
- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
  lines 661–671, 1043–1101.
- Lemma 10 (`\label{le:squeeze}`, Eq. (32) `\label{eq:remaining}`): lines 673–679, 1103–1123.
- Theorem 3: lines 681–689.
- Theorem 4 (Section III.B concluding uniqueness theorem on $[0, +\infty)$): lines 691–696.

## Formalization notes

In Lemma 9 (`\label{le:continuity}`, Eq. (31) `\label{eq:upper}`, line 668), the upper bound for
nodes $i \in \mathcal{F}_\ell$ with $\ell \in \{2, \dots, \mathcal{D}(G) - 1\}$ is stated with a
layer-independent constant factor $k e_{\max}(0)$ for some $k \ge 2$. While valid for $\ell = 2$
(where the proof on lines 1051–1101 carries out the comparison for $i_3 \in \mathcal{F}_2$), on
the 5-vertex unit-weight path graph $0 - 1 - 2 - 3 - 4$ with $S = \{0\}$, $\gamma = 1$, $h = 2$,
$\bar{T}_s = 1$, and initial error $e_i(0) = 1/2$ for $i \ge 1$, the exact solution at
$4 \in \mathcal{F}_4$ satisfies $e_4(t) = \frac{1}{2} e^{-u(t)} \sum_{m=0}^3 u(t)^m / m!$ with
$u(t) = t + 6 \ln(1 / (1 - t))$, which exceeds $\rho(t)^{-2(1 - 1/k)} e^{-\gamma(1 - 1/k) t} k
e_{\max}(0)$ for every $k \ge 2$ at suitable $t \in (0, 1)$ (`lemma9_eq_upper_counterexample`).
Replacing the constant factor $k$ by the inductive layer factor $k^{\ell - 1}$ restores the bound
for all $\ell \ge 1$ (`errorVec_le_ptDecayFactor_pow_mul`).
-/

public section

namespace Papers.arxiv_2405_08599

open Filter Set SimpleGraph
open scoped Topology

private lemma hasDerivWithinAt_Ici_of_Ioi {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ioi t) t) :
    HasDerivWithinAt f f' (Set.Ici t) t :=
  hasDerivWithinAt_Ioi_iff_Ici.mp hf

private lemma continuousOn_errorVec_coord {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {x : ℝ → V → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) (i : V) :
    ContinuousOn (fun t ↦ errorVec G w S (x t) i) s :=
  (((continuous_apply i).comp_continuousOn hx).sub continuousOn_const).congr
    fun t _ ↦ errorVec_apply G w S (x t) i

private lemma hasDerivWithinAt_errorVec_Ici {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) {x : ℝ → V → ℝ} {d t : ℝ} {i : V}
    (hx : HasDerivWithinAt (fun s ↦ x s i) d (Set.Ioi t) t) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s) i) d (Set.Ici t) t :=
  (hasDerivWithinAt_Ici_of_Ioi (hx.sub_const (sourceDist G w S i))).congr
    (fun s _ ↦ errorVec_apply G w S (x s) i) (errorVec_apply G w S (x t) i)

section OverestimateInvariancePT

variable {V : Type*} [Fintype V]

/-- Lemma 7: every element of the Clarke generalized derivative of `vPlus`
under the pre-specified finite time feedback gain `ptGain γ Tbar_s h t` is nonpositive whenever
`0 ≤ γ`. -/
theorem le_zero_of_mem_vPlusClarkeSubdiff_ptGain {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ : ℝ} (Tbar_s : ℝ) (h : ℕ) (hγ : 0 ≤ γ) (x : V → ℝ) (t : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ vPlusClarkeSubdiff G w S (ptGain γ Tbar_s h t) x) :
    ξ ≤ 0 :=
  le_zero_of_mem_vPlusClarkeSubdiff hG (ptGain_nonneg Tbar_s h hγ t) x hξ

/-- Lemma 7: every element of the Clarke generalized derivative of
`vMinus` under the pre-specified finite time feedback gain `ptGain γ Tbar_s h t` is nonpositive
whenever `0 ≤ γ`. -/
theorem le_zero_of_mem_vMinusClarkeSubdiff_ptGain {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ : ℝ} (Tbar_s : ℝ) (h : ℕ) (hγ : 0 ≤ γ) (x : V → ℝ) (t : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ vMinusClarkeSubdiff G w S (ptGain γ Tbar_s h t) x) :
    ξ ≤ 0 :=
  le_zero_of_mem_vMinusClarkeSubdiff hG (ptGain_nonneg Tbar_s h hγ t) x hξ

/-- Lemma 7: along any continuous trajectory solving the pre-specified
finite time DBMC ODE on `Set.Ico 0 Tbar_s` with `0 ≤ γ`, `t ↦ vPlus (errorVec G w S (x t))` is
antitone on `Set.Ico 0 Tbar_s`. -/
theorem antitoneOn_vPlus_pt_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vPlus (errorVec G w S (x t))) (Set.Ico 0 Tbar_s) :=
  antitoneOn_vPlus_Ico hG hx_cont (fun t _ ↦ ptGain_nonneg Tbar_s h hγ t) hx_deriv

/-- Lemma 7: along any continuous trajectory solving the pre-specified
finite time DBMC ODE on `Set.Ico 0 Tbar_s` with `0 ≤ γ`, `t ↦ vMinus (errorVec G w S (x t))` is
antitone on `Set.Ico 0 Tbar_s`. -/
theorem antitoneOn_vMinus_pt_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t) :
    AntitoneOn (fun t ↦ vMinus (errorVec G w S (x t))) (Set.Ico 0 Tbar_s) :=
  antitoneOn_vMinus_Ico hG hx_cont (fun t _ ↦ ptGain_nonneg Tbar_s h hγ t) hx_deriv

/-- Lemma 7: persistent overestimate invariance and upper error bound on
`Set.Ico 0 Tbar_s` under the pre-specified finite time DBMC protocol: if `x 0` vanishes on `S` and
satisfies `IsOverestimateInit`, then for all `t ∈ Set.Ico 0 Tbar_s`, `sourceDist G w S i ≤ x t i`
for all `i : V`, `x t i = 0` for `i ∈ S`, and
`errorVec G w S (x t) i ≤ eMax (errorVec G w S (x 0))`. -/
theorem pt_overestimate_invariance_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    (∀ i : V, sourceDist G w S i ≤ x t i) ∧
      (∀ i ∈ S, x t i = 0) ∧
      (∀ i : V, errorVec G w S (x t) i ≤ eMax (errorVec G w S (x 0))) := by
  have hS_nonneg : ∀ i ∈ S, 0 ≤ x 0 i := fun i hi ↦ (hS₀ i hi).ge
  have hgain : ∀ s ∈ Set.Ico 0 Tbar_s, 0 ≤ ptGain γ Tbar_s h s :=
    fun s _ ↦ ptGain_nonneg Tbar_s h hγ s
  obtain ⟨s₀, hs₀⟩ := hG.sources_nonempty
  have hv0 : vPlus (errorVec G w S (x 0)) = eMax (errorVec G w S (x 0)) :=
    vPlus_eq_eMax_of_mem_sources hG hs₀ (hS₀ s₀ hs₀)
  refine ⟨fun i ↦ sourceDist_le_of_isOverestimateInit_Ico hG hx_cont hgain hx_deriv
      hS_nonneg hx₀ ht i,
    fun i hi ↦ eq_zero_of_mem_sources_of_Ico G w S hx_cont hx_deriv hi (hS₀ i hi) ht,
    fun i ↦ ?_⟩
  rw [← hv0]
  exact le_vPlus_zero_of_Ico hG hx_cont hgain hx_deriv ht i

end OverestimateInvariancePT

section LeftLimitConvergence

variable {V : Type*} [Fintype V]

/-- Differential comparison along any true parent edge `j ∈ trueParents G w S i`: at any state
`x` and gain `η ≥ 0`, `dbmcVecField G w S η x i ≤ -η * (errorVec G w S x i - errorVec G w S x j)`.
-/
theorem dbmcVecField_le_neg_mul_errorVec_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    {η : ℝ} (hη : 0 ≤ η) (x : V → ℝ) {i j : V} (hj : j ∈ trueParents G w S i) :
    dbmcVecField G w S η x i ≤ -η * (errorVec G w S x i - errorVec G w S x j) := by
  have hiS : i ∉ S := notMem_sources_of_mem_trueParents hj
  have hadj : G.Adj i j := adj_of_mem_trueParents hj
  have hdist : sourceDist G w S i = sourceDist G w S j + w i j :=
    sourceDist_eq_add_weight_of_mem_trueParents hj
  have hmin : dbmcNeighborMin G w x i ≤ x j + w i j := dbmcNeighborMin_le_add_weight G w x hadj
  rw [dbmcVecField_of_notMem G w S η x hiS]
  have hdiff : errorVec G w S x i - errorVec G w S x j ≤ x i - dbmcNeighborMin G w x i := by
    simp only [errorVec_apply]
    linarith
  nlinarith

/-- Lower bound on the DBMC vector field for any overestimate state
`x` (`∀ k, sourceDist G w S k ≤ x k`) and gain `η ≥ 0`: for every vertex `i : V`,
`-η * errorVec G w S x i ≤ dbmcVecField G w S η x i`. -/
theorem neg_mul_errorVec_le_dbmcVecField {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {η : ℝ} (hη : 0 ≤ η) {x : V → ℝ} (hover : ∀ k : V, sourceDist G w S k ≤ x k) (i : V) :
    -η * errorVec G w S x i ≤ dbmcVecField G w S η x i := by
  by_cases hiS : i ∈ S
  · rw [dbmcVecField_of_mem G w S η x hiS, errorVec_apply]
    have h0 : 0 ≤ x i - sourceDist G w S i := sub_nonneg.mpr (hover i)
    nlinarith
  · have hle_min : sourceDist G w S i ≤ dbmcNeighborMin G w x i := by
      rw [le_dbmcNeighborMin_iff hG]
      intro k hadj
      exact (sourceDist_le_add_weight hG hadj).trans (add_le_add_left (hover k) (w i k))
    have hdiff : x i - dbmcNeighborMin G w x i ≤ errorVec G w S x i := by
      rw [errorVec_apply]
      linarith
    rw [dbmcVecField_of_notMem G w S η x hiS]
    nlinarith

/-- For any vertex `i ∈ longestShortestPathLayer G w S 1` and any overestimate trajectory `x`
solving the pre-specified finite time DBMC ODE on `Set.Ico 0 Tbar_s` with `x 0 = 0` on `S`,
`dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i = -ptGain γ Tbar_s h t * errorVec G w S (x t) i`
for all `t ∈ Set.Ico 0 Tbar_s`. -/
theorem dbmcVecField_eq_neg_ptGain_mul_errorVec_of_layer_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {i : V} (hi : i ∈ longestShortestPathLayer G w S 1)
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i =
      -ptGain γ Tbar_s h t * errorVec G w S (x t) i := by
  obtain ⟨j, hj, hj0⟩ := exists_mem_trueParents_mem_longestShortestPathLayer hG le_rfl hi
  rw [longestShortestPathLayer_zero hG] at hj0
  obtain ⟨hover, hSt, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
  have hgain : 0 ≤ ptGain γ Tbar_s h t := ptGain_nonneg Tbar_s h hγ t
  have hup := dbmcVecField_le_neg_mul_errorVec_sub hgain (x t) hj
  have hej : errorVec G w S (x t) j = 0 := by
    rw [errorVec_of_mem_sources hG (x t) hj0, hSt j hj0]
  rw [hej, sub_zero] at hup
  have hlow := neg_mul_errorVec_le_dbmcVecField hG hgain hover i
  linarith

/-- Lemma 8 (`\label{le:leftlimit}`, Eq. (29) `\label{eq:leftlimit}`): exact closed-form decay
for first-layer nodes `i ∈ longestShortestPathLayer G w S 1` on `Set.Ico 0 Tbar_s`:
`errorVec G w S (x t) i = ptDecayFactor γ Tbar_s h 2 t * errorVec G w S (x 0) i`. -/
theorem errorVec_eq_ptDecayFactor_mul_of_layer_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {i : V} (hi : i ∈ longestShortestPathLayer G w S 1)
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    errorVec G w S (x t) i = ptDecayFactor γ Tbar_s h 2 t * errorVec G w S (x 0) i := by
  refine eq_ptDecayFactor_mul_of_hasDerivWithinAt_Ico (α := 2) hT
    (continuousOn_errorVec_coord G w S hx_cont i) (fun s hs ↦ ?_) ht
  have hd := hasDerivWithinAt_errorVec_Ici G w S (hx_deriv s hs i)
  rw [dbmcVecField_eq_neg_ptGain_mul_errorVec_of_layer_one hG hγ hx_cont hx_deriv hS₀ hx₀ hi hs,
    ptGain_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hs.1, hs.2⟩ hnot] at hd
  exact hd

/-- Lemma 8 (`\label{le:leftlimit}`, Eq. (29) `\label{eq:leftlimit}`): inductive left-limit
convergence of the state error `errorVec G w S (x t) i` to `0` as `t → Tbar_s⁻` across every
longest-shortest-path layer `longestShortestPathLayer G w S ℓ`. -/
theorem tendsto_errorVec_layer_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    (ℓ : ℕ) {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ) :
    Tendsto (fun t ↦ errorVec G w S (x t) i) (𝓝[<] Tbar_s) (𝓝 0) := by
  induction ℓ generalizing i with
  | zero =>
    rw [longestShortestPathLayer_zero hG] at hi
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    obtain ⟨_, hSt, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
    rw [errorVec_of_mem_sources hG (x t) hi, hSt i hi]
  | succ ℓ ih =>
    obtain ⟨j, hj, hj_layer⟩ :=
      exists_mem_trueParents_mem_longestShortestPathLayer hG (Nat.succ_pos ℓ) hi
    have hj_tend := ih hj_layer
    rw [Metric.tendsto_nhds] at hj_tend ⊢
    intro ε hε
    let ε₂ : ℝ := ε / 2
    have hε₂ : 0 < ε₂ := half_pos hε
    obtain ⟨a, ha_mem, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hj_tend ε₂ hε₂)
    have ha_lt : a < Tbar_s := Set.mem_Iio.mp ha_mem
    let t₀ : ℝ := max 0 ((a + Tbar_s) / 2)
    have ht₀_gt_a : a < t₀ := by
      have hmid : a < (a + Tbar_s) / 2 := by linarith
      exact hmid.trans_le (le_max_right 0 _)
    have ht₀_mem : t₀ ∈ Set.Ico 0 Tbar_s := ⟨le_max_left 0 _, max_lt hT (by linarith)⟩
    have hsub_t₀ : Set.Ico t₀ Tbar_s ⊆ Set.Ico 0 Tbar_s := Set.Ico_subset_Ico_left ht₀_mem.1
    let C₀ : ℝ := (ptRho Tbar_s h t₀ ^ (2 : ℝ) * Real.exp (γ * t₀)) *
      (errorVec G w S (x t₀) i - ε₂)
    have hC₀_tend : Tendsto (fun t ↦ ptDecayFactor γ Tbar_s h 2 t * C₀) (𝓝[<] Tbar_s) (𝓝 0) :=
      tendsto_ptDecayFactor_nhdsLT γ h hT (by norm_num : (0 : ℝ) < 2) C₀
    have hC₀_ev := (Metric.tendsto_nhds.mp hC₀_tend) ε₂ hε₂
    filter_upwards [Ico_mem_nhdsLT ht₀_mem.2, hC₀_ev] with t ht htC₀
    have ht_ico : t ∈ Set.Ico 0 Tbar_s := hsub_t₀ ht
    obtain ⟨hover, _, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht_ico
    have he_nonneg : 0 ≤ errorVec G w S (x t) i := by
      rw [errorVec_apply]
      exact sub_nonneg.mpr (hover i)
    have hcomp : errorVec G w S (x t) i - ε₂ ≤
        (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-2 : ℝ) * Real.exp (-γ * (t - t₀)) *
          (errorVec G w S (x t₀) i - ε₂) := by
      have hcc : Set.Icc t₀ t ⊆ Set.Ico 0 Tbar_s :=
        (Set.Icc_subset_Ico_right ht.2).trans hsub_t₀
      refine le_ptDecayFactor_add_of_hasDerivWithinAt_ptGain ht₀_mem.1 ht.2
        ((continuousOn_errorVec_coord G w S hx_cont i).mono hcc)
        (fun s hs ↦ hasDerivWithinAt_errorVec_Ici G w S
          (hx_deriv s (hcc (Set.Ico_subset_Icc_self hs)) i))
        (fun s hs ↦ ?_) ⟨ht.1, le_rfl⟩
      have hs_j : dist (errorVec G w S (x s) j) 0 < ε₂ :=
        ha_sub ⟨ht₀_gt_a.trans_le hs.1, hs.2.trans ht.2⟩
      rw [Real.dist_eq, sub_zero] at hs_j
      have hle_j : errorVec G w S (x s) j ≤ ε₂ := (le_abs_self _).trans hs_j.le
      have hstep := dbmcVecField_le_neg_mul_errorVec_sub (ptGain_nonneg Tbar_s h hγ s) (x s) hj
      have hgain : 0 ≤ ptGain γ Tbar_s h s := ptGain_nonneg Tbar_s h hγ s
      nlinarith
    have hrho_t : 0 < ptRho Tbar_s h t := ptRho_pos h hT ht.2
    have hrho_t₀ : 0 < ptRho Tbar_s h t₀ := ptRho_pos h hT ht₀_mem.2
    have hrewrite : (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-2 : ℝ) * Real.exp (-γ * (t - t₀)) *
        (errorVec G w S (x t₀) i - ε₂) = ptDecayFactor γ Tbar_s h 2 t * C₀ := by
      dsimp [C₀]
      rw [ptDecayFactor_def, Real.div_rpow hrho_t.le hrho_t₀.le, Real.rpow_neg hrho_t₀.le,
        div_inv_eq_mul]
      have hexp : Real.exp (-γ * (t - t₀)) = Real.exp (-γ * t) * Real.exp (γ * t₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hrewrite] at hcomp
    rw [Real.dist_eq, sub_zero] at htC₀ ⊢
    rw [abs_of_nonneg he_nonneg]
    have hlt_C₀ : ptDecayFactor γ Tbar_s h 2 t * C₀ < ε₂ := (le_abs_self _).trans_lt htC₀
    have hsum_ε : ε₂ + ε₂ = ε := add_halves ε
    linarith

/-- Lemma 8 (`\label{le:leftlimit}`, Eq. (29) `\label{eq:leftlimit}`): left-limit convergence of
the state error `errorVec G w S (x t) i` to `0` as `t → Tbar_s⁻` for every vertex `i : V`. -/
theorem tendsto_errorVec_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0)) (i : V) :
    Tendsto (fun t ↦ errorVec G w S (x t) i) (𝓝[<] Tbar_s) (𝓝 0) :=
  tendsto_errorVec_layer_nhdsLT hG hγ hT hx_cont hx_deriv hS₀ hx₀
    (maxShortestPathHops G w S i) ((mem_longestShortestPathLayer_iff G w S _ i).mpr rfl)

/-- Lemma 8 (`\label{le:leftlimit}`, Eq. (29) `\label{eq:leftlimit}`): left-limit convergence of
every node state `x t i` to the stationary shortest path distance `sourceDist G w S i` as
`t → Tbar_s⁻`. -/
theorem tendsto_pt_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0)) (i : V) :
    Tendsto (fun t ↦ x t i) (𝓝[<] Tbar_s) (𝓝 (sourceDist G w S i)) := by
  have h := (tendsto_errorVec_nhdsLT hG hγ hT hx_cont hx_deriv hS₀ hx₀ i).add_const
    (sourceDist G w S i)
  simpa [errorVec_apply] using h

end LeftLimitConvergence

section LayerBoundsAndCounterexample

variable {V : Type*} [Fintype V]

private lemma tendsto_ptGain_mul_ptDecayFactor_nhdsLT (γ γ' : ℝ) {Tbar_s α : ℝ} {h : ℕ}
    (hT : 0 < Tbar_s) (hα : 1 / (1 + (h : ℝ)) < α) :
    Tendsto (fun t ↦ ptGain γ Tbar_s h t * ptDecayFactor γ' Tbar_s h α t)
      (𝓝[<] Tbar_s) (𝓝 0) := by
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  let β : ℝ := (1 + (h : ℝ)) * α - 1
  have hexp_pos : 0 < β := by
    have h1 : 1 < (1 + (h : ℝ)) * α := (div_lt_iff₀' (by positivity)).mp hα
    dsimp [β]
    linarith
  have hbase : Tendsto (fun t : ℝ ↦ (Tbar_s - t) / Tbar_s) (𝓝[<] Tbar_s) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ (Tbar_s - t) / Tbar_s) (𝓝 Tbar_s)
        (𝓝 ((Tbar_s - Tbar_s) / Tbar_s)) :=
      ((continuous_const.sub continuous_id).div_const Tbar_s).continuousAt.tendsto
    rw [sub_self, zero_div] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hrpow : Tendsto (fun t : ℝ ↦ ((Tbar_s - t) / Tbar_s) ^ β) (𝓝[<] Tbar_s) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ β) 0 :=
      continuousAt_id.rpow_const (Or.inr hexp_pos.le)
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcont.tendsto.comp hbase
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ' * t)) (𝓝[<] Tbar_s)
      (𝓝 (Real.exp (-γ' * Tbar_s))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun t ↦ γ * ptDecayFactor γ' Tbar_s h α t) (𝓝[<] Tbar_s) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_ptDecayFactor_nhdsLT_self γ' h hT hα_pos).const_mul γ
  have hterm2 : Tendsto (fun t ↦ (2 * (1 + (h : ℝ)) / Tbar_s) *
      (((Tbar_s - t) / Tbar_s) ^ β * Real.exp (-γ' * t))) (𝓝[<] Tbar_s) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hrpow.mul hexp).const_mul (2 * (1 + (h : ℝ)) / Tbar_s)
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  have hsub : 0 < Tbar_s - t := sub_pos.mpr ht.2
  have hq : 0 < (Tbar_s - t) / Tbar_s := div_pos hsub hT
  rw [ptGain_eq_of_mem_Ico γ h ht, ptDecayFactor_eq_div_rpow γ' h α hT ht.2]
  have hsplit : ((Tbar_s - t) / Tbar_s) ^ ((1 + (h : ℝ)) * α) =
      ((Tbar_s - t) / Tbar_s) * ((Tbar_s - t) / Tbar_s) ^ β := by
    have hexp_eq : (1 + (h : ℝ)) * α = 1 + β := by dsimp [β]; ring
    rw [hexp_eq, Real.rpow_add hq, Real.rpow_one]
  rw [hsplit]
  field_simp [hT.ne', hsub.ne']

/-- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
vanishing left-hand limit of `ptGain γ Tbar_s h t * errorVec G w S (x t) i` as `t → Tbar_s⁻`
for first-layer nodes `i ∈ longestShortestPathLayer G w S 1`. -/
theorem tendsto_ptGain_mul_errorVec_layer_one_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {i : V} (hi : i ∈ longestShortestPathLayer G w S 1) :
    Tendsto (fun t ↦ ptGain γ Tbar_s h t * errorVec G w S (x t) i) (𝓝[<] Tbar_s) (𝓝 0) := by
  have hα : 1 / (1 + (h : ℝ)) < (2 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hlim := (tendsto_ptGain_mul_ptDecayFactor_nhdsLT γ γ hT hα).mul_const
    (errorVec G w S (x 0) i)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [errorVec_eq_ptDecayFactor_mul_of_layer_one hG hγ hT hx_cont hx_deriv hS₀ hx₀ hi ht,
    mul_assoc]

/-- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
vanishing left-hand derivative limit `dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i → 0`
as `t → Tbar_s⁻` for first-layer nodes `i ∈ longestShortestPathLayer G w S 1`. -/
theorem tendsto_dbmcVecField_layer_one_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {i : V} (hi : i ∈ longestShortestPathLayer G w S 1) :
    Tendsto (fun t ↦ dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (𝓝[<] Tbar_s) (𝓝 0) := by
  have h := (tendsto_ptGain_mul_errorVec_layer_one_nhdsLT hG hγ hT hx_cont hx_deriv hS₀ hx₀ hi).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [dbmcVecField_eq_neg_ptGain_mul_errorVec_of_layer_one hG hγ hx_cont hx_deriv hS₀ hx₀ hi ht,
    neg_mul]

/-- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
repaired layerwise exponential-polynomial upper bound on `[0, Tbar_s)`: for every `k ≥ 2`,
every layer `ℓ ≥ 1`, every vertex `i ∈ longestShortestPathLayer G w S ℓ`, and every
`t ∈ Set.Ico 0 Tbar_s`, the state error satisfies
`errorVec G w S (x t) i ≤ ptDecayFactor (γ * (1 - 1 / k)) Tbar_s h (2 * (1 - 1 / k)) t *
(k ^ (ℓ - 1) * eMax (errorVec G w S (x 0)))`. -/
theorem errorVec_le_ptDecayFactor_pow_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s k : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hk : 2 ≤ k)
    (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    errorVec G w S (x t) i ≤
      ptDecayFactor (γ * (1 - 1 / k)) Tbar_s h (2 * (1 - 1 / k)) t *
        (k ^ (ℓ - 1) * eMax (errorVec G w S (x 0))) := by
  have hk_pos : 0 < k := by linarith
  have hk_one : 1 ≤ k := by linarith
  obtain ⟨s₀, hs₀⟩ := hG.sources_nonempty
  have he₀_nonneg : 0 ≤ eMax (errorVec G w S (x 0)) := by
    have hs_err : errorVec G w S (x 0) s₀ = 0 := by
      rw [errorVec_of_mem_sources hG (x 0) hs₀, hS₀ s₀ hs₀]
    have hle := le_eMax (errorVec G w S (x 0)) s₀
    linarith
  let γk : ℝ := γ * (1 - 1 / k)
  let α : ℝ := 2 * (1 - 1 / k)
  let E : ℕ → ℝ → ℝ := fun m s ↦
    ptDecayFactor γk Tbar_s h α s * (k ^ (m - 1) * eMax (errorVec G w S (x 0)))
  suffices hmain : ∀ m : ℕ, 1 ≤ m → ∀ u ∈ longestShortestPathLayer G w S m,
      ∀ s ∈ Set.Ico 0 Tbar_s, errorVec G w S (x s) u ≤ E m s from
    hmain ℓ hℓ i hi t ht
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro u hu s hs
    dsimp [E]
    rw [pow_zero, one_mul,
      errorVec_eq_ptDecayFactor_mul_of_layer_one hG hγ hT hx_cont hx_deriv hS₀ hx₀ hu hs]
    have h1 : ptDecayFactor γ Tbar_s h 2 s * errorVec G w S (x 0) u ≤
        ptDecayFactor γ Tbar_s h 2 s * eMax (errorVec G w S (x 0)) :=
      mul_le_mul_of_nonneg_left (le_eMax (errorVec G w S (x 0)) u)
        (ptDecayFactor_pos γ h 2 hT hs.2).le
    have h2 : ptDecayFactor γ Tbar_s h 2 s ≤ ptDecayFactor γk Tbar_s h α s := by
      dsimp [γk, α]
      rw [ptDecayFactor_def, ptDecayFactor_def]
      have h1k_le : 1 - 1 / k ≤ 1 := sub_le_self 1 (by positivity)
      refine mul_le_mul ?_ ?_ (Real.exp_pos (-γ * s)).le
        (Real.rpow_nonneg (ptRho_pos h hT hs.2).le _)
      · exact Real.rpow_le_rpow_of_exponent_le (one_le_ptRho h hs) (by linarith)
      · rw [Real.exp_le_exp]
        have hγ_le : γ * (1 - 1 / k) ≤ γ := mul_le_of_le_one_right hγ h1k_le
        nlinarith [hs.1]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 he₀_nonneg)
  | succ m hm ih =>
    intro u hu s hs
    obtain ⟨j, hj, hj_layer⟩ :=
      exists_mem_trueParents_mem_longestShortestPathLayer hG (by omega : 1 ≤ m + 1) hu
    have hE_succ : ∀ r : ℝ, E (m + 1) r = k * E m r := by
      intro r
      dsimp [E]
      have hpow_eq : k ^ m = k * k ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hpow_eq]
      ring
    let g : ℝ → ℝ := fun r ↦ errorVec G w S (x r) u - E (m + 1) r
    let g' : ℝ → ℝ := fun r ↦
      dbmcVecField G w S (ptGain γ Tbar_s h r) (x r) u -
        (-(γk + α * (deriv (ptRho Tbar_s h) r / ptRho Tbar_s h r)) * E (m + 1) r)
    have hg_cont : ContinuousOn g (Set.Ico 0 Tbar_s) := by
      refine (continuousOn_errorVec_coord G w S hx_cont u).sub ?_
      intro r hr
      exact ((hasDerivAt_ptDecayFactor γk h α hT hr.2).mul_const _).continuousAt.continuousWithinAt
    have hg0 : g 0 ≤ 0 := by
      dsimp [g, E]
      rw [ptDecayFactor_zero γk h α hT.ne', one_mul]
      have hpow : 1 ≤ k ^ m := one_le_pow₀ hk_one
      have he_le : errorVec G w S (x 0) u ≤ eMax (errorVec G w S (x 0)) :=
        le_eMax (errorVec G w S (x 0)) u
      nlinarith
    have hgd : ∀ r ∈ Set.Ico 0 Tbar_s, HasDerivWithinAt g (g' r) (Set.Ici r) r := by
      intro r hr
      have hd1 := hasDerivWithinAt_errorVec_Ici G w S (hx_deriv r hr u)
      have hd2 := (hasDerivAt_ptDecayFactor γk h α hT hr.2).mul_const
        (k ^ m * eMax (errorVec G w S (x 0)))
      exact (hd1.sub hd2.hasDerivWithinAt).congr_deriv (by dsimp [g', E]; ring)
    have hsign : ∀ r ∈ Set.Ico 0 Tbar_s, 0 < g r → g' r ≤ 0 := by
      intro r hr hgr
      have hj_le : errorVec G w S (x r) j ≤ E m r := ih j hj_layer r hr
      have hgain_nonneg : 0 ≤ ptGain γ Tbar_s h r := ptGain_nonneg Tbar_s h hγ r
      have hgain_eq : ptGain γ Tbar_s h r =
          γ + 2 * (deriv (ptRho Tbar_s h) r / ptRho Tbar_s h r) := by
        rw [ptGain_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hr.1, hr.2⟩ hnot]
      have hrate : γk + α * (deriv (ptRho Tbar_s h) r / ptRho Tbar_s h r) =
          ptGain γ Tbar_s h r * (1 - 1 / k) := by
        dsimp [γk, α]
        rw [hgain_eq]
        ring
      have hstep := dbmcVecField_le_neg_mul_errorVec_sub hgain_nonneg (x r) hj
      have hjk : k * errorVec G w S (x r) j ≤ E (m + 1) r := by
        rw [hE_succ r]
        exact mul_le_mul_of_nonneg_left hj_le hk_pos.le
      have hjk_div : errorVec G w S (x r) j ≤ (1 / k) * E (m + 1) r := by
        rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]
        linarith
      have h1 : g' r ≤
          -ptGain γ Tbar_s h r * (errorVec G w S (x r) u - errorVec G w S (x r) j) +
            (ptGain γ Tbar_s h r * (1 - 1 / k)) * E (m + 1) r := by
        dsimp [g']
        rw [hrate]
        linarith
      have _h2 : -ptGain γ Tbar_s h r * (errorVec G w S (x r) u - errorVec G w S (x r) j) +
          (ptGain γ Tbar_s h r * (1 - 1 / k)) * E (m + 1) r =
          -ptGain γ Tbar_s h r * g r -
            ptGain γ Tbar_s h r * ((1 / k) * E (m + 1) r - errorVec G w S (x r) j) := by
        dsimp [g]
        ring
      have h3 : 0 ≤ ptGain γ Tbar_s h r * g r := mul_nonneg hgain_nonneg hgr.le
      have h4 : 0 ≤ ptGain γ Tbar_s h r * ((1 / k) * E (m + 1) r - errorVec G w S (x r) j) :=
        mul_nonneg hgain_nonneg (by linarith)
      linarith
    have hnonpos := ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos hg_cont hg0 hgd hsign s hs
    dsimp [g] at hnonpos
    linarith

/-- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
specialization of `errorVec_le_ptDecayFactor_pow_mul` to `k = 2`: for every layer `ℓ ≥ 1`,
every `i ∈ longestShortestPathLayer G w S ℓ`, and every `t ∈ Set.Ico 0 Tbar_s`,
`errorVec G w S (x t) i ≤ ptDecayFactor (γ / 2) Tbar_s h 1 t *
((2 : ℝ) ^ (ℓ - 1) * eMax (errorVec G w S (x 0)))`. -/
theorem errorVec_le_ptDecayFactor_two_pow_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s)
    (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i : V} (hi : i ∈ longestShortestPathLayer G w S ℓ)
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    errorVec G w S (x t) i ≤
      ptDecayFactor (γ / 2) Tbar_s h 1 t *
        ((2 : ℝ) ^ (ℓ - 1) * eMax (errorVec G w S (x 0))) := by
  have hbound := errorVec_le_ptDecayFactor_pow_mul hG hγ hT (by norm_num : (2 : ℝ) ≤ 2)
    hx_cont hx_deriv hS₀ hx₀ hℓ hi ht
  have hγ2 : γ * (1 - 1 / (2 : ℝ)) = γ / 2 := by ring
  have hα2 : 2 * (1 - 1 / (2 : ℝ)) = 1 := by ring
  rwa [hγ2, hα2] at hbound

private def path5Graph : SimpleGraph (Fin 5) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance instDecidablePath5Adj : DecidableRel path5Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

private def path5Weight (_ _ : Fin 5) : ℝ := 1

private def path5Sources : Set (Fin 5) := {0}

private instance instDecidablePath5Sources : DecidablePred (· ∈ path5Sources) :=
  fun a ↦ inferInstanceAs (Decidable (a ∈ ({0} : Set (Fin 5))))

private lemma isDBMCGraph_path5 : IsDBMCGraph path5Graph path5Weight path5Sources := by
  rw [isDBMCGraph_iff]
  refine ⟨inferInstance, ?_, ?_, ⟨0, rfl⟩, fun huniv ↦ ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ n : ℕ, (hn : n < 5) → Reachable path5Graph 0 ⟨n, hn⟩ from
      (h0 a.val a.isLt).symm.trans (h0 b.val b.isLt)
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl 0
    | succ n ih =>
      intro hn
      have hadj : path5Graph.Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ := Or.inl rfl
      exact (ih (by omega)).trans hadj.reachable
  · exact ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  · have h1 : (1 : Fin 5) ∈ path5Sources := by
      rw [huniv]
      exact Set.mem_univ 1
    simp [path5Sources] at h1

private lemma sourceDist_path5 (i : Fin 5) :
    sourceDist path5Graph path5Weight path5Sources i = (i.val : ℝ) := by
  have heq : (fun u : Fin 5 ↦ (u.val : ℝ)) = sourceDist path5Graph path5Weight path5Sources := by
    refine eq_sourceDist_of_bellman isDBMCGraph_path5 ?_ ?_
    · intro u hu
      simp only [path5Sources, Set.mem_singleton_iff] at hu
      simp [hu]
    · intro u hu
      simp only [path5Sources, Set.mem_singleton_iff] at hu
      have hu_pos : 1 ≤ u.val := by
        by_contra h0
        apply hu
        ext
        omega
      refine ⟨fun j hadj ↦ ?_, ⟨⟨u.val - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩⟩
      · dsimp [path5Weight]
        rcases hadj with h1 | h2
        · have hcast : (u.val : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast h1
          linarith
        · have hcast : (j.val : ℝ) + 1 = (u.val : ℝ) := by exact_mod_cast h2
          linarith
      · dsimp [path5Weight]
        have hcast : ((u.val - 1 : ℕ) : ℝ) + 1 = (u.val : ℝ) := by
          have : (u.val - 1) + 1 = u.val := by omega
          exact_mod_cast this
        linarith
  exact (congrFun heq i).symm

private lemma mem_trueParents_path5 {a b : Fin 5} (ha : a ≠ 0) (hab : b.val + 1 = a.val) :
    b ∈ trueParents path5Graph path5Weight path5Sources a := by
  rw [mem_trueParents_iff]
  refine ⟨by simpa [path5Sources] using ha, Or.inr hab, ?_⟩
  rw [sourceDist_path5, sourceDist_path5]
  dsimp [path5Weight]
  exact_mod_cast hab.symm

private lemma isTrueParentChain_path5 :
    IsTrueParentChain path5Graph path5Weight path5Sources [4, 3, 2, 1, 0] := by
  rw [isTrueParentChain_iff]
  refine ⟨by simp, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨mem_trueParents_path5 (by decide) rfl, mem_trueParents_path5 (by decide) rfl,
    mem_trueParents_path5 (by decide) rfl, mem_trueParents_path5 (by decide) rfl⟩

private lemma four_mem_layer_four_path5 :
    (4 : Fin 5) ∈ longestShortestPathLayer path5Graph path5Weight path5Sources 4 := by
  rw [mem_longestShortestPathLayer_iff]
  have hpath : IsShortestPathToSource path5Graph path5Weight path5Sources 4 [4, 3, 2, 1, 0] := by
    rw [isShortestPathToSource_iff]
    exact ⟨isTrueParentChain_path5, rfl, 0, rfl, rfl⟩
  have hge := length_le_maxShortestPathHops_add_one isDBMCGraph_path5 hpath
  simp only [List.length_cons, List.length_nil] at hge
  obtain ⟨l, hl, hlen⟩ :=
    exists_isShortestPathToSource_length_eq_maxShortestPathHops isDBMCGraph_path5 (4 : Fin 5)
  have hchain_l := ((isShortestPathToSource_iff _ _ _ _ _).mp hl).1
  have hcard := (hchain_l.length_le_card isDBMCGraph_path5).2
  simp only [Fintype.card_fin] at hcard
  omega

private noncomputable def path5U (t : ℝ) : ℝ :=
  t + 6 * Real.log (1 / (1 - t))

private noncomputable def path5Poly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, u ^ m / (m.factorial : ℝ)

private noncomputable def path5Err (i : Fin 5) (t : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-path5U t) * path5Poly i.val (path5U t)

private noncomputable def path5State (t : ℝ) (i : Fin 5) : ℝ :=
  (i.val : ℝ) + path5Err i t

private lemma path5U_zero : path5U 0 = 0 := by
  simp [path5U]

private lemma path5U_nonneg {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ path5U t := by
  have hsub : 0 < 1 - t := sub_pos.mpr ht.2
  have hone : 1 ≤ 1 / (1 - t) := (one_le_div hsub).mpr (by linarith [ht.1])
  have hlog : 0 ≤ Real.log (1 / (1 - t)) := Real.log_nonneg hone
  dsimp [path5U]
  linarith [ht.1]

private lemma path5Poly_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ path5Poly n u :=
  Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg hu m) (Nat.cast_nonneg _)

private lemma path5Poly_mono {m n : ℕ} (hmn : m ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    path5Poly m u ≤ path5Poly n u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun k _ _ ↦ div_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _)

private lemma path5Err_nonneg (i : Fin 5) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ path5Err i t :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (path5Poly_nonneg i.val (path5U_nonneg ht))

private lemma path5Err_mono {i j : Fin 5} (hij : i.val ≤ j.val)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    path5Err i t ≤ path5Err j t :=
  mul_le_mul_of_nonneg_left (path5Poly_mono hij (path5U_nonneg ht))
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma hasDerivAt_path5U {t : ℝ} (ht : t < 1) :
    HasDerivAt path5U (1 + 6 / (1 - t)) t := by
  have hsub : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
    hd_sub.log hsub
  have hd_tot : HasDerivAt (fun s : ℝ ↦ s + 6 * (-Real.log (1 - s)))
      (1 + 6 * (-((-1) / (1 - t)))) t :=
    (hasDerivAt_id t).add (hd_log.neg.const_mul 6)
  refine (hd_tot.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds ht] with s _
    dsimp [path5U]
    rw [one_div, Real.log_inv]
  · field_simp [hsub]

private lemma hasDerivAt_path5Err (n : ℕ) (hn : n < 4) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ path5Err ⟨n + 1, by omega⟩ s)
      (-(1 + 6 / (1 - t)) *
        (path5Err ⟨n + 1, by omega⟩ t - path5Err ⟨n, by omega⟩ t)) t := by
  have hpoly_deriv : ∀ u : ℝ, HasDerivAt (path5Poly (n + 1)) (path5Poly n u) u := by
    intro u
    have hsum : HasDerivAt (path5Poly (n + 1))
        (∑ m ∈ Finset.range (n + 1),
          ((m : ℝ) * u ^ (m - 1)) / (m.factorial : ℝ)) u := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      exact (hasDerivAt_pow m u).div_const (m.factorial : ℝ)
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1]
  have hu := hasDerivAt_path5U ht
  have hexp : HasDerivAt (fun s ↦ Real.exp (-path5U s))
      (Real.exp (-path5U t) * -(1 + 6 / (1 - t))) t := hu.neg.exp
  have hcomp : HasDerivAt (fun s ↦ path5Poly (n + 1) (path5U s))
      (path5Poly n (path5U t) * (1 + 6 / (1 - t))) t :=
    (hpoly_deriv (path5U t)).comp t hu
  have hprod : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (Real.exp (-path5U s) * path5Poly (n + 1) (path5U s)))
      ((1 / 2 : ℝ) * ((Real.exp (-path5U t) * -(1 + 6 / (1 - t))) * path5Poly (n + 1) (path5U t) +
        Real.exp (-path5U t) * (path5Poly n (path5U t) * (1 + 6 / (1 - t))))) t :=
    (hexp.mul hcomp).const_mul (1 / 2 : ℝ)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp [path5Err]; ring)).congr_deriv ?_
  dsimp [path5Err]
  ring

private lemma dbmcNeighborMin_path5State {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) (hn : n < 4) :
    dbmcNeighborMin path5Graph path5Weight (path5State t) ⟨n + 1, by omega⟩ =
      ((n + 1 : ℕ) : ℝ) + path5Err ⟨n, by omega⟩ t := by
  refine le_antisymm ?_ ((le_dbmcNeighborMin_iff isDBMCGraph_path5 _ _ _).mpr fun j hadj ↦ ?_)
  · have hadj_prev : path5Graph.Adj ⟨n + 1, by omega⟩ ⟨n, by omega⟩ := Or.inr rfl
    have hle := dbmcNeighborMin_le_add_weight path5Graph path5Weight (path5State t) hadj_prev
    dsimp [path5State, path5Weight] at hle
    push_cast
    linarith
  · dsimp [path5State, path5Weight]
    rcases hadj with hnext | hprev
    · change (n + 1) + 1 = j.val at hnext
      have hj_ge : n ≤ j.val := by omega
      have herr_le : path5Err ⟨n, by omega⟩ t ≤ path5Err j t := path5Err_mono hj_ge ht
      have hj_cast : ((n + 1 : ℕ) : ℝ) + 1 = (j.val : ℝ) := by exact_mod_cast hnext
      push_cast at hj_cast ⊢
      linarith
    · change j.val + 1 = n + 1 at hprev
      have hj_eq : j = ⟨n, by omega⟩ := by ext; dsimp; omega
      rw [hj_eq]
      dsimp
      push_cast
      linarith

private lemma path5State_solves_ode {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (i : Fin 5) :
    HasDerivAt (fun s ↦ path5State s i)
      (dbmcVecField path5Graph path5Weight path5Sources
        (ptGain 1 1 2 t) (path5State t) i) t := by
  have hgain : ptGain 1 1 2 t = 1 + 6 / (1 - t) := by
    rw [ptGain_eq_of_mem_Ico 1 2 ht]
    ring
  rcases eq_or_ne i 0 with rfl | hne
  · have hconst : (fun s ↦ path5State s 0) = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [path5State, path5Err, path5Poly]
    rw [hconst,
      dbmcVecField_of_mem path5Graph path5Weight path5Sources _ _ (by simp [path5Sources])]
    exact hasDerivAt_const t (0 : ℝ)
  · have hi_pos : 1 ≤ i.val := by
      by_contra h0
      apply hne
      ext
      omega
    set n : ℕ := i.val - 1
    have hn : n < 4 := by omega
    have hi_eq : i = ⟨n + 1, by omega⟩ := by ext; dsimp [n]; omega
    rw [hi_eq,
      dbmcVecField_of_notMem path5Graph path5Weight path5Sources _ _ (by simp [path5Sources]),
      hgain, dbmcNeighborMin_path5State ht n hn]
    have hd := (hasDerivAt_path5Err n hn ht.2).const_add (((n + 1 : ℕ) : ℝ))
    exact hd.congr_deriv (by dsimp [path5State]; ring)

private lemma path5_rhs_eq_exp_form {k a : ℝ} (hk : 0 < k) :
    let t := 1 - Real.exp (-a)
    ptRho 1 2 t ^ (-(2 * (1 - 1 / k))) * Real.exp (-(1 - 1 / k) * t) =
      Real.exp (-path5U t) * Real.exp ((t + 6 * a) / k) := by
  intro t
  have hsub : 1 - t = Real.exp (-a) := by dsimp [t]; ring
  have hrho : ptRho 1 2 t = Real.exp (3 * a) := by
    rw [ptRho_def, hsub, one_pow, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hu : path5U t = t + 6 * a := by
    dsimp [path5U]
    rw [hsub, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hrho, hu, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hk.ne']
  ring

/-- Lemma 9 (`\label{le:continuity}`, Eqs. (30)–(31) `\label{eq:leftdot}`):
explicit counterexample to the layer-independent constant factor `k * eMax(0)` upper bound on
state errors across higher layers: on the 5-vertex unit-weight path graph `0 - 1 - 2 - 3 - 4`
with `S = {0}`, `γ = 1`, `h = 2`, `Tbar_s = 1`, and initial error `e_i(0) = 1/2` for `i ≠ 0`
(`eMax(0) = 1/2`), node `4 ∈ longestShortestPathLayer G w S 4` (`4 < effectiveDiameter G w S`)
violates `errorVec G w S (ptSol G w S 1 1 2 x₀ t) 4 ≤ ptRho 1 2 t ^ (-(2 * (1 - 1 / k))) *
Real.exp (-1 * (1 - 1 / k) * t) * (k * eMax (errorVec G w S x₀))` for every `k ≥ 2` at some
time `t ∈ Set.Ico 0 1`. -/
theorem lemma9_eq_upper_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (w : V → V → ℝ) (S : Set V) (_ : DecidablePred (· ∈ S)) (x₀ : V → ℝ) (i : V),
      IsDBMCGraph G w S ∧
      (∀ s ∈ S, x₀ s = 0) ∧
      IsOverestimateInit G w S x₀ ∧
      i ∈ longestShortestPathLayer G w S 4 ∧
      4 < effectiveDiameter G w S ∧
      ∀ k : ℝ, 2 ≤ k → ∃ t ∈ Set.Ico (0 : ℝ) 1,
        ptRho 1 2 t ^ (-(2 * (1 - 1 / k))) * Real.exp (-1 * (1 - 1 / k) * t) *
            (k * eMax (errorVec G w S x₀)) <
          errorVec G w S (ptSol G w S 1 1 2 x₀ t) i := by
  refine ⟨Fin 5, inferInstance, path5Graph, instDecidablePath5Adj, path5Weight, path5Sources,
    instDecidablePath5Sources, path5State 0, 4, isDBMCGraph_path5, ?_, ?_,
    four_mem_layer_four_path5, ?_, ?_⟩
  · intro s hs
    simp only [path5Sources, Set.mem_singleton_iff] at hs
    simp [hs, path5State, path5Err, path5Poly]
  · rw [isOverestimateInit_iff]
    intro u _
    rw [sourceDist_path5]
    dsimp [path5State]
    linarith [path5Err_nonneg u ⟨le_rfl, zero_lt_one⟩]
  · have hle := isTrueParentChain_path5.length_le_effectiveDiameter isDBMCGraph_path5
    simp only [List.length_cons, List.length_nil] at hle
    omega
  · have hemax : eMax (errorVec path5Graph path5Weight path5Sources (path5State 0)) = 1 / 2 := by
      have hv : vPlus (errorVec path5Graph path5Weight path5Sources (path5State 0)) =
          eMax (errorVec path5Graph path5Weight path5Sources (path5State 0)) :=
        vPlus_eq_eMax_of_mem_sources isDBMCGraph_path5 (s := 0) (by simp [path5Sources])
          (by simp [path5State, path5Err, path5Poly])
      rw [← hv]
      refine le_antisymm ?_ ?_
      · rw [vPlus_le_iff]
        refine ⟨by norm_num, fun u ↦ ?_⟩
        rw [errorVec_apply, sourceDist_path5]
        dsimp [path5State, path5Err, path5Poly]
        rw [path5U_zero, neg_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
        rcases eq_or_ne u 0 with rfl | hne
        · norm_num
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.mpr hne)
          rw [hr, Finset.sum_range_succ']
          have htail : ∑ k ∈ Finset.range r, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp
          rw [htail]
          norm_num
      · have h1 := le_vPlus (errorVec path5Graph path5Weight path5Sources (path5State 0)) 1
        have h1_val : errorVec path5Graph path5Weight path5Sources (path5State 0) 1 = 1 / 2 := by
          rw [errorVec_apply, sourceDist_path5]
          dsimp [path5State, path5Err, path5Poly]
          rw [path5U_zero, neg_zero, Real.exp_zero, mul_one]
          norm_num
        linarith
    have hsol : Set.EqOn path5State
        (ptSol path5Graph path5Weight path5Sources 1 1 2 (path5State 0)) (Set.Ico 0 1) := by
      refine eq_ptSol_of_hasDerivAt_Ioo isDBMCGraph_path5 1 1 2 ?_ rfl fun t ht ↦ ?_
      · rw [continuousOn_pi]
        intro u s hs
        exact (path5State_solves_ode hs u).continuousAt.continuousWithinAt
      · exact hasDerivAt_pi.mpr (path5State_solves_ode (Set.Ioo_subset_Ico_self ht))
    intro k hk
    have hk_pos : 0 < k := by linarith
    let a : ℝ := k / 3
    let t : ℝ := 1 - Real.exp (-a)
    have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [t, a]; linarith [Real.exp_le_one_iff.mpr (by linarith : -(k / 3) ≤ 0)],
        by dsimp [t]; linarith [Real.exp_pos (-a)]⟩
    refine ⟨t, ht_mem, ?_⟩
    rw [← hsol ht_mem, errorVec_apply, sourceDist_path5]
    dsimp [path5State]
    rw [add_sub_cancel_left, hemax]
    have hrhs : ptRho 1 2 t ^ (-(2 * (1 - 1 / k))) * Real.exp (-(1 - 1 / k) * t) =
        Real.exp (-path5U t) * Real.exp ((t + 6 * a) / k) := path5_rhs_eq_exp_form hk_pos
    rw [neg_one_mul, hrhs]
    have hexp_le : Real.exp ((t + 6 * a) / k) ≤ Real.exp (5 / 2) := by
      rw [Real.exp_le_exp, div_le_iff₀ hk_pos]
      have ht_lt1 : t < 1 := ht_mem.2
      dsimp [a]
      linarith
    have hexp_lt : Real.exp (5 / 2) < 12.25 := by
      have hpow2 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      by_contra hge
      push Not at hge
      have h2 : (12.25 : ℝ) ^ 2 ≤ Real.exp (5 / 2) ^ 2 := by gcongr
      have h5 : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 := by
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        gcongr
      rw [hpow2] at h2
      linarith [show (2.72 : ℝ) ^ 5 < (12.25 : ℝ) ^ 2 by norm_num]
    have ht_ge : (2 / 5 : ℝ) ≤ t := by
      have ha_ge : (2 / 3 : ℝ) ≤ a := by dsimp [a]; linarith
      have hexp_a : Real.exp (-a) ≤ Real.exp (-(2 / 3 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp23 : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 := by
        rw [Real.exp_neg]
        have hpos : (0 : ℝ) < 5 / 3 := by norm_num
        have hle : (5 / 3 : ℝ) ≤ Real.exp (2 / 3) := by
          linarith [Real.add_one_le_exp (2 / 3 : ℝ)]
        have hinv := inv_anti₀ hpos hle
        norm_num at hinv
        exact hinv
      dsimp [t]
      linarith
    have hu_ge : 2 * k + 2 / 5 ≤ path5U t := by
      dsimp [path5U]
      have hsub : 1 - t = Real.exp (-a) := by dsimp [t]; ring
      rw [hsub, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      dsimp [a]
      linarith
    have hexp4 : path5Poly 4 (path5U t) =
        1 + path5U t + path5U t ^ 2 / 2 + path5U t ^ 3 / 6 := by
      dsimp [path5Poly]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hpoly_ge :
        1 + (2 * k + 2 / 5) + (2 * k + 2 / 5) ^ 2 / 2 + (2 * k + 2 / 5) ^ 3 / 6 ≤
          path5Poly 4 (path5U t) := by
      rw [hexp4]
      set u₀ := 2 * k + 2 / 5
      have hu₀_pos : 0 ≤ u₀ := by dsimp [u₀]; linarith
      have h2 : u₀ ^ 2 ≤ path5U t ^ 2 := by nlinarith
      have h3 : u₀ ^ 3 ≤ path5U t ^ 3 := by nlinarith
      linarith
    have hcubic :
        12.25 * k < 1 + (2 * k + 2 / 5) + (2 * k + 2 / 5) ^ 2 / 2 + (2 * k + 2 / 5) ^ 3 / 6 := by
      set d := k - 2
      have hd : 0 ≤ d := by dsimp [d]; linarith
      have hk_eq : k = d + 2 := by dsimp [d]; ring
      rw [hk_eq]
      nlinarith [sq_nonneg d, pow_nonneg hd 3]
    have herr4 : path5Err 4 t = (1 / 2) * Real.exp (-path5U t) * path5Poly 4 (path5U t) := rfl
    rw [herr4]
    have hexp_pos : 0 < Real.exp (-path5U t) := Real.exp_pos _
    have hprod_lt : k * Real.exp ((t + 6 * a) / k) < 12.25 * k := by
      nlinarith [Real.exp_pos ((t + 6 * a) / k)]
    nlinarith

end LayerBoundsAndCounterexample

section SqueezeAndGlobalExistence

variable {V : Type*} [Fintype V]

/-- Lemma 10 (`\label{le:squeeze}`, Eq. (32) `\label{eq:remaining}`): vanishing left-hand limit
of `ptGain γ Tbar_s h t * errorVec G w S (x t) i` as `t → Tbar_s⁻` for every vertex `i : V`
when `1 ≤ h`. -/
theorem tendsto_ptGain_mul_errorVec_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hh : 1 ≤ h)
    (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0)) (i : V) :
    Tendsto (fun t ↦ ptGain γ Tbar_s h t * errorVec G w S (x t) i) (𝓝[<] Tbar_s) (𝓝 0) := by
  by_cases hiS : i ∈ S
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    obtain ⟨_, hSt, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
    rw [errorVec_of_mem_sources hG (x t) hiS, hSt i hiS, mul_zero]
  · set ℓ : ℕ := maxShortestPathHops G w S i
    have hℓ : 1 ≤ ℓ := maxShortestPathHops_pos_of_notMem hG hiS
    set C : ℝ := (2 : ℝ) ^ (ℓ - 1) * eMax (errorVec G w S (x 0))
    have hα : 1 / (1 + (h : ℝ)) < (1 : ℝ) := by
      rw [div_lt_one (by positivity)]
      have hh_cast : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hupper_tend :
        Tendsto (fun t ↦ (ptGain γ Tbar_s h t * ptDecayFactor (γ / 2) Tbar_s h 1 t) * C)
          (𝓝[<] Tbar_s) (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_ptGain_mul_ptDecayFactor_nhdsLT γ (γ / 2) hT hα).mul_const C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
    · filter_upwards [Ico_mem_nhdsLT hT] with t ht
      obtain ⟨hover, _, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
      have herr_nonneg : 0 ≤ errorVec G w S (x t) i := by
        rw [errorVec_apply]
        exact sub_nonneg.mpr (hover i)
      exact mul_nonneg (ptGain_nonneg Tbar_s h hγ t) herr_nonneg
    · filter_upwards [Ico_mem_nhdsLT hT] with t ht
      have hbound := errorVec_le_ptDecayFactor_two_pow_mul hG hγ hT hx_cont hx_deriv hS₀ hx₀
        hℓ ((mem_longestShortestPathLayer_iff G w S ℓ i).mpr rfl) ht
      calc
        ptGain γ Tbar_s h t * errorVec G w S (x t) i
          ≤ ptGain γ Tbar_s h t * (ptDecayFactor (γ / 2) Tbar_s h 1 t * C) :=
            mul_le_mul_of_nonneg_left hbound (ptGain_nonneg Tbar_s h hγ t)
        _ = (ptGain γ Tbar_s h t * ptDecayFactor (γ / 2) Tbar_s h 1 t) * C := by ring

/-- Lemma 10 (`\label{le:squeeze}`, Eq. (32) `\label{eq:remaining}`): vanishing left-hand
derivative limit `dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i → 0` as `t → Tbar_s⁻` for
every vertex `i : V` when `1 ≤ h`. -/
theorem tendsto_dbmcVecField_pt_nhdsLT {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hh : 1 ≤ h)
    (hx_cont : ContinuousOn x (Set.Ico 0 Tbar_s))
    (hx_deriv : ∀ t ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun s ↦ x s i)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (Set.Ioi t) t)
    (hS₀ : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsOverestimateInit G w S (x 0)) (i : V) :
    Tendsto (fun t ↦ dbmcVecField G w S (ptGain γ Tbar_s h t) (x t) i) (𝓝[<] Tbar_s) (𝓝 0) := by
  by_cases hiS : i ∈ S
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with t
    exact (dbmcVecField_of_mem G w S _ _ hiS).symm
  · obtain ⟨j, hj⟩ := trueParents_nonempty_of_notMem hG hiS
    have hlower :
        Tendsto (fun t ↦ -(ptGain γ Tbar_s h t * errorVec G w S (x t) i)) (𝓝[<] Tbar_s) (𝓝 0) := by
      simpa only [neg_zero] using
        (tendsto_ptGain_mul_errorVec_nhdsLT hG hγ hT hh hx_cont hx_deriv hS₀ hx₀ i).neg
    have hupper :
        Tendsto (fun t ↦ ptGain γ Tbar_s h t * errorVec G w S (x t) j) (𝓝[<] Tbar_s) (𝓝 0) :=
      tendsto_ptGain_mul_errorVec_nhdsLT hG hγ hT hh hx_cont hx_deriv hS₀ hx₀ j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [Ico_mem_nhdsLT hT] with t ht
      obtain ⟨hover, _, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
      have hlow := neg_mul_errorVec_le_dbmcVecField hG (ptGain_nonneg Tbar_s h hγ t) hover i
      linarith
    · filter_upwards [Ico_mem_nhdsLT hT] with t ht
      obtain ⟨hover, _, _⟩ := pt_overestimate_invariance_Ico hG hγ hx_cont hx_deriv hS₀ hx₀ ht
      have hgain := ptGain_nonneg Tbar_s h hγ t
      have hup := dbmcVecField_le_neg_mul_errorVec_sub hgain (x t) hj
      have hei : 0 ≤ errorVec G w S (x t) i := by
        rw [errorVec_apply]
        exact sub_nonneg.mpr (hover i)
      nlinarith

/-- Global pre-specified finite time DBMC trajectory on `[0, +∞)`, equal to
`ptSol G w S γ Tbar_s h x₀ t` for `t < Tbar_s` and pinned at the stationary shortest path distance
`sourceDist G w S` for `t ≥ Tbar_s`. -/
noncomputable def ptSolGlobal (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  if t < Tbar_s then ptSol G w S γ Tbar_s h x₀ t else sourceDist G w S

lemma ptSolGlobal_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) (t : ℝ) :
    ptSolGlobal G w S γ Tbar_s h x₀ t =
      if t < Tbar_s then ptSol G w S γ Tbar_s h x₀ t else sourceDist G w S := by rfl

/-- On `t < Tbar_s`, `ptSolGlobal` agrees with `ptSol`. -/
theorem ptSolGlobal_eq_ptSol_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : t < Tbar_s) :
    ptSolGlobal G w S γ Tbar_s h x₀ t = ptSol G w S γ Tbar_s h x₀ t := by
  rw [ptSolGlobal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]

/-- Theorem 3: exact finite-time settling at and after `Tbar_s`: for
every `t ≥ Tbar_s`, `ptSolGlobal G w S γ Tbar_s h x₀ t = sourceDist G w S`. -/
@[simp]
theorem ptSolGlobal_eq_sourceDist_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : Tbar_s ≤ t) :
    ptSolGlobal G w S γ Tbar_s h x₀ t = sourceDist G w S := by
  rw [ptSolGlobal_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht)]

/-- Initial condition of `ptSolGlobal` at `t = 0` when `0 < Tbar_s`. -/
@[simp]
theorem ptSolGlobal_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (x₀ : V → ℝ) (hT : 0 < Tbar_s) :
    ptSolGlobal G w S γ Tbar_s h x₀ 0 = x₀ := by
  rw [ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hT, ptSol_init]

private lemma ptSol_hasDerivWithinAt_Ioi {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) :
    ∀ s ∈ Set.Ico 0 Tbar_s, ∀ i : V,
      HasDerivWithinAt (fun r ↦ ptSol G w S γ Tbar_s h x₀ r i)
        (dbmcVecField G w S (ptGain γ Tbar_s h s) (ptSol G w S γ Tbar_s h x₀ s) i)
        (Set.Ioi s) s :=
  fun _ hs i ↦ ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_ptSol_Ici hG γ Tbar_s h x₀ hs)) i).mono
    Set.Ioi_subset_Ici_self

/-- Theorem 3: global continuity of `ptSolGlobal G w S γ Tbar_s h x₀`
on `Set.Ici 0`. -/
theorem continuousOn_ptSolGlobal_Ici {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x₀ : V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s)
    (hS₀ : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀) :
    ContinuousOn (ptSolGlobal G w S γ Tbar_s h x₀) (Set.Ici 0) := by
  have hS_init : ∀ i ∈ S, ptSol G w S γ Tbar_s h x₀ 0 i = 0 := by
    intro i hi
    rw [ptSol_init]
    exact hS₀ i hi
  have hx_init : IsOverestimateInit G w S (ptSol G w S γ Tbar_s h x₀ 0) := by
    rwa [ptSol_init]
  intro t ht
  rcases lt_trichotomy t Tbar_s with hlt | heq | hgt
  · have hc := continuousOn_ptSol_Ico hG γ Tbar_s h x₀ t ⟨ht, hlt⟩
    have hc' : ContinuousWithinAt (ptSolGlobal G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) t :=
      hc.congr (fun s hs ↦ ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hs.2)
        (ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hlt)
    have hmem : Set.Ico 0 Tbar_s ∈ 𝓝[Set.Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio Tbar_s, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    exact hc'.mono_of_mem_nhdsWithin hmem
  · subst heq
    rw [ContinuousWithinAt, ptSolGlobal_eq_sourceDist_of_le G w S γ t h x₀ le_rfl,
      tendsto_pi_nhds]
    intro i
    have hunion : Set.Ici (0 : ℝ) = Set.Ico 0 t ∪ Set.Ici t :=
      (Set.Ico_union_Ici_eq_Ici ht).symm
    rw [hunion, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [nhdsWithin_Ico_eq_nhdsLT hT]
      refine (tendsto_pt_nhdsLT hG hγ hT (continuousOn_ptSol_Ico hG γ t h x₀)
        (ptSol_hasDerivWithinAt_Ioi hG γ t h x₀) hS_init hx_init i).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [ptSolGlobal_eq_ptSol_of_lt G w S γ t h x₀ hs]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      rw [ptSolGlobal_eq_sourceDist_of_le G w S γ t h x₀ hs]
  · have heq : (ptSolGlobal G w S γ Tbar_s h x₀) =ᶠ[𝓝[Set.Ici 0] t]
        (fun _ : ℝ ↦ sourceDist G w S) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s (hs : Tbar_s < s)
      exact ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ hs.le
    exact continuousWithinAt_const.congr_of_eventuallyEq heq
      (ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ hgt.le)

/-- Theorem 3: two-sided interior differentiability of
`ptSolGlobal G w S γ Tbar_s h x₀` at every `t > 0` (including at the prescribed settling time
`t = Tbar_s`, where the derivative vanishes) when `1 ≤ h`. -/
theorem hasDerivAt_ptSolGlobal_Ioi {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x₀ : V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hh : 1 ≤ h)
    (hS₀ : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ptSolGlobal G w S γ Tbar_s h x₀)
      (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSolGlobal G w S γ Tbar_s h x₀ t)) t := by
  have hS_init : ∀ i ∈ S, ptSol G w S γ Tbar_s h x₀ 0 i = 0 := by
    intro i hi
    rw [ptSol_init]
    exact hS₀ i hi
  have hx_init : IsOverestimateInit G w S (ptSol G w S γ Tbar_s h x₀ 0) := by
    rwa [ptSol_init]
  rcases lt_trichotomy t Tbar_s with hlt | heq | hgt
  · have hd := hasDerivAt_ptSol_Ioo hG γ Tbar_s h x₀ ⟨ht, hlt⟩
    rw [ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hlt]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hs
  · subst heq
    rw [ptGain_eq_zero_of_le γ h le_rfl, ptSolGlobal_eq_sourceDist_of_le G w S γ t h x₀ le_rfl]
    have hzero : dbmcVecField G w S 0 (sourceDist G w S) = 0 := by
      ext i
      exact dbmcVecField_sourceDist_eq_zero hG 0 i
    rw [hzero, hasDerivAt_pi]
    intro i
    have hd_oo : ∀ r ∈ Set.Ioo 0 t,
        HasDerivAt (fun u ↦ ptSolGlobal G w S γ t h x₀ u i)
          (dbmcVecField G w S (ptGain γ t h r) (ptSol G w S γ t h x₀ r) i) r := by
      intro r hr
      have hd_r := (hasDerivAt_pi.mp (hasDerivAt_ptSol_Ioo hG γ t h x₀ hr)) i
      refine hd_r.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hr.2] with u hu
      rw [ptSolGlobal_eq_ptSol_of_lt G w S γ t h x₀ hu]
    have hdiff_oo : DifferentiableOn ℝ (fun u ↦ ptSolGlobal G w S γ t h x₀ u i) (Set.Ioo 0 t) :=
      fun r hr ↦ (hd_oo r hr).differentiableAt.differentiableWithinAt
    have hcont_oo : ContinuousWithinAt (fun u ↦ ptSolGlobal G w S γ t h x₀ u i) (Set.Ioo 0 t) t :=
      (((continuous_apply i).comp_continuousOn
        (continuousOn_ptSolGlobal_Ici hG (h := h) hγ hT hS₀ hx₀)) t hT.le).mono
        fun r hr ↦ hr.1.le
    have hleft : HasDerivWithinAt (fun u ↦ ptSolGlobal G w S γ t h x₀ u i) 0 (Set.Iic t) t := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_oo hcont_oo
        (Ioo_mem_nhdsLT hT) ?_
      refine (tendsto_dbmcVecField_pt_nhdsLT hG hγ hT hh
        (continuousOn_ptSol_Ico hG γ t h x₀) (ptSol_hasDerivWithinAt_Ioi hG γ t h x₀)
        hS_init hx_init i).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with r hr
      exact (hd_oo r hr).deriv.symm
    have hright : HasDerivWithinAt (fun u ↦ ptSolGlobal G w S γ t h x₀ u i) 0 (Set.Ici t) t := by
      refine (hasDerivWithinAt_const t (Set.Ici t) (sourceDist G w S i)).congr
        (fun r (hr : t ≤ r) ↦ ?_) ?_
      · rw [ptSolGlobal_eq_sourceDist_of_le G w S γ t h x₀ hr]
      · rw [ptSolGlobal_eq_sourceDist_of_le G w S γ t h x₀ le_rfl]
    simpa [Pi.zero_apply] using hleft.union hright
  · rw [ptGain_eq_zero_of_le γ h hgt.le, ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ hgt.le]
    have hzero : dbmcVecField G w S 0 (sourceDist G w S) = 0 := by
      ext i
      exact dbmcVecField_sourceDist_eq_zero hG 0 i
    rw [hzero]
    refine (hasDerivAt_const t (sourceDist G w S)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ hs.le

/-- Theorem 3: global differentiability within `Set.Ici 0` of
`ptSolGlobal G w S γ Tbar_s h x₀` at every `t ∈ Set.Ici 0` when `1 ≤ h`. -/
theorem hasDerivWithinAt_ptSolGlobal_Ici {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x₀ : V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s) (hh : 1 ≤ h)
    (hS₀ : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (ptSolGlobal G w S γ Tbar_s h x₀)
      (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSolGlobal G w S γ Tbar_s h x₀ t))
      (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hd := hasDerivWithinAt_ptSol_Ico hG γ Tbar_s h x₀ ⟨le_rfl, hT⟩
    rw [ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hT]
    have hmem : Set.Ico 0 Tbar_s ∈ 𝓝[Set.Ici 0] 0 :=
      mem_nhdsWithin.mpr ⟨Set.Iio Tbar_s, isOpen_Iio, hT, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
    exact (hd.congr (fun s hs ↦ ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hs.2)
      (ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hT)).mono_of_mem_nhdsWithin hmem
  · exact (hasDerivAt_ptSolGlobal_Ioi hG hγ hT hh hS₀ hx₀ hpos).hasDerivWithinAt

/-- Theorem 4 (Section III.B concluding uniqueness theorem, lines 691–696): global uniqueness
on `[0, +∞)`: any continuous trajectory `y : ℝ → V → ℝ` on `Set.Ici 0` starting at `y 0 = x₀`
(where `x₀` vanishes on `S` and satisfies `IsOverestimateInit`) and solving the pre-specified
finite time DBMC ODE within `Set.Ici 0` at every `t ∈ Set.Ici 0` agrees with
`ptSolGlobal G w S γ Tbar_s h x₀ t` for all `t ∈ Set.Ici 0`. -/
theorem eq_ptSolGlobal_of_hasDerivWithinAt_Ici {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {γ Tbar_s : ℝ} {h : ℕ} {x₀ : V → ℝ} {y : ℝ → V → ℝ}
    (hγ : 0 ≤ γ) (hT : 0 < Tbar_s)
    (hS₀ : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsOverestimateInit G w S x₀)
    (hy_cont : ContinuousOn y (Set.Ici 0)) (hy_init : y 0 = x₀)
    (hy_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt y (dbmcVecField G w S (ptGain γ Tbar_s h t) (y t)) (Set.Ici 0) t) :
    Set.EqOn y (ptSolGlobal G w S γ Tbar_s h x₀) (Set.Ici 0) := by
  have heq_Ico : Set.EqOn y (ptSol G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) :=
    eq_ptSol_of_hasDerivWithinAt_Ico hG γ Tbar_s h (hy_cont.mono Set.Ico_subset_Ici_self) hy_init
      fun t ht ↦ (hy_deriv t ht.1).mono Set.Ico_subset_Ici_self
  have heq_Tbar : y Tbar_s = sourceDist G w S := by
    have hcont_y : Tendsto y (𝓝[Set.Ico 0 Tbar_s] Tbar_s) (𝓝 (y Tbar_s)) :=
      (hy_cont Tbar_s hT.le).mono Set.Ico_subset_Ici_self
    have hc : ContinuousWithinAt (ptSolGlobal G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) Tbar_s :=
      ((continuousOn_ptSolGlobal_Ici hG (h := h) hγ hT hS₀ hx₀) Tbar_s hT.le).mono
        Set.Ico_subset_Ici_self
    rw [ContinuousWithinAt, ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ le_rfl] at hc
    have hcongr : Tendsto y (𝓝[Set.Ico 0 Tbar_s] Tbar_s) (𝓝 (sourceDist G w S)) := by
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Set.Ico 0 Tbar_s)
      rw [ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hs.2, heq_Ico hs]
    have _ : (𝓝[Set.Ico 0 Tbar_s] Tbar_s).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hT]
      infer_instance
    exact tendsto_nhds_unique hcont_y hcongr
  intro t ht
  rcases lt_or_ge t Tbar_s with hlt | hge
  · rw [ptSolGlobal_eq_ptSol_of_lt G w S γ Tbar_s h x₀ hlt]
    exact heq_Ico ⟨ht, hlt⟩
  · rw [ptSolGlobal_eq_sourceDist_of_le G w S γ Tbar_s h x₀ hge]
    ext i
    have hconst_i : ∀ r ∈ Set.Ico Tbar_s (t + 1), y r i = y Tbar_s i := by
      let diff : ℝ → ℝ := fun r ↦ y r i - y Tbar_s i
      have hg_cont : ContinuousOn diff (Set.Ico Tbar_s (t + 1)) :=
        (((continuous_apply i).comp_continuousOn hy_cont).sub continuousOn_const).mono
          fun r hr ↦ hT.le.trans hr.1
      have hg_deriv : ∀ r ∈ Set.Ico Tbar_s (t + 1),
          HasDerivWithinAt diff 0 (Set.Ici r) r := by
        intro r hr
        have hr0 : r ∈ Set.Ici 0 := hT.le.trans hr.1
        have hd := ((hasDerivWithinAt_pi.mp (hy_deriv r hr0)) i).sub_const (y Tbar_s i)
        rw [ptGain_eq_zero_of_le γ h hr.1] at hd
        have hzero : dbmcVecField G w S 0 (y r) i = 0 := by
          by_cases hi : i ∈ S
          · exact dbmcVecField_of_mem G w S 0 (y r) hi
          · rw [dbmcVecField_of_notMem G w S 0 (y r) hi, neg_zero, zero_mul]
        rw [hzero] at hd
        exact hd.mono (Set.Ici_subset_Ici.mpr hr0)
      have hpos := ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos hg_cont (by simp [diff]) hg_deriv
        (fun _ _ _ ↦ le_rfl)
      have hneg := ODE.nonpos_of_hasDerivWithinAt_nonpos_when_pos (g := fun r ↦ -diff r)
        hg_cont.neg (by simp [diff])
        (fun r hr ↦ (hg_deriv r hr).neg) (fun _ _ _ ↦ by simp)
      intro r hr
      have h1 : y r i - y Tbar_s i ≤ 0 := hpos r hr
      have h2 : -(y r i - y Tbar_s i) ≤ 0 := hneg r hr
      linarith
    have heq_i := hconst_i t ⟨hge, lt_add_one t⟩
    rw [heq_i, heq_Tbar]

end SqueezeAndGlobalExistence

end Papers.arxiv_2405_08599
