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
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.PhaseBound
public import Papers.arxiv_2406_01703.System
public import Papers.arxiv_2406_01703.VelTrapping

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Asymptotic Frequency Synchronization on Strongly Connected Digraphs

This module formalizes Section 3 (`\label{sec_syn_str}`) of Carty, Choi, Cicolani, and Pignotti
(`arXiv:2406.01703v1`), establishing asymptotic complete frequency synchronization for the
time-delayed Kuramoto model on strongly connected digraphs.

## Main declarations

* `Papers.«arxiv-2406.01703».blockMaxVel`, `blockMinVel`, `blockMinVel_le_blockMaxVel`:
  block-level velocity extrema `M_n` and `m_n` over backward outgoing-delay windows at times
  `T_n := t_* + 2 * (γ + 1) * n * τ` with `γ := G.diam`.
* `Papers.«arxiv-2406.01703».vel_mem_Icc_of_lemma31`, `vel_mem_Icc_of_remark32`: forward
  trapping of oscillator velocities in `[m_0, M_0]` and `[m_n, M_n]`.
* `Papers.«arxiv-2406.01703».velContractSigma`, `velContractGamma`: Lipschitz plateau width `σ`
  and translation-invariant contraction factor `Γ_rep`.
* `Papers.«arxiv-2406.01703».repaired_lemma32`: repaired one-step velocity contraction on
  `[t_* + (2 * γ + 1) * τ, t_* + 2 * (γ + 1) * τ]` under `2 * τ < t_*`.
* `Papers.«arxiv-2406.01703».theorem_main2`: asymptotic complete frequency synchronization on
  strongly connected digraphs.

## Source correspondence

* Section 3, Definitions 3.1–3.2 (`\label{m0eM0}`, `\label{mneMn}`): `blockMaxVel`, `blockMinVel`.
* Section 3, Lemma 3.1 (`\label{5.1}`) and Remark 3.2 (`\label{remark5.1}`):
  `vel_mem_Icc_of_lemma31`, `vel_mem_Icc_of_remark32`.
* Section 3, `\eqref{sigma}`–`\eqref{Gamma}` and Lemma 3.2 (`\label{lemma 3}`):
  `velContractSigma`, `velContractGamma`, `repaired_lemma32`.
* Section 3, Theorem 3.1 (`\label{theorem_main2}`): `theorem_main2`.
  (See `README.md`, `## Formalization Notes`, for the `2 * τ < t_*` and `γ + 1` hop horizon
  amendments in Lemma 3.2.)
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Graph Degree and Forward Shortest-Path Step Helpers -/

/-- Under a Kuramoto delay matrix `τMat` for `G`, `G` has no self-loops (`¬ G.Adj i i`). -/
theorem not_adj_self_of_isKuramotoDelayMatrix {N : ℕ} {G : Digraph (Fin N)}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) (i : Fin N) :
    ¬ G.Adj i i := by
  rw [isKuramotoDelayMatrix_iff, isNonnegDelayMatrix_iff] at hτ
  intro hadj
  have hpos : 0 < τMat i i := hτ.2 i i hadj
  rw [hτ.1.1 i] at hpos
  exact lt_irrefl 0 hpos

private lemma one_le_outDegree_and_le_pred {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsKuramotoDelayMatrix G τMat) (i : Fin N) :
    1 ≤ G.outDegree i ∧ G.outDegree i ≤ N - 1 := by
  have hirr : Std.Irrefl G.Adj := ⟨not_adj_self_of_isKuramotoDelayMatrix hτ⟩
  exact ⟨one_le_outDegree_of_isStronglyConnected hG hN i, outDegree_le_pred G i⟩

private lemma exists_adj_walk_of_ne {N : ℕ} {G : Digraph (Fin N)} {u v : Fin N}
    (p : TauCeti.ArrowWalk G.AdjHom u v) (hne : u ≠ v) :
    ∃ w : Fin N, G.Adj u w ∧ ∃ q : TauCeti.ArrowWalk G.AdjHom w v,
      q.length + 1 ≤ p.length := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons y z p' e ih =>
    rcases eq_or_ne u y with rfl | huy
    · refine ⟨z, e.down, TauCeti.ArrowWalk.nil z, ?_⟩
      change 0 + 1 ≤ TauCeti.ArrowWalk.length (Q := G.AdjHom) p' + 1
      omega
    · obtain ⟨w, hadj, q, hlen⟩ := ih huy
      refine ⟨w, hadj, q.cons e, ?_⟩
      change TauCeti.ArrowWalk.length (Q := G.AdjHom) q + 1 + 1 ≤
        TauCeti.ArrowWalk.length (Q := G.AdjHom) p' + 1
      omega

private lemma exists_adj_dist_succ {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {u v : Fin N} (hne : u ≠ v) :
    ∃ w : Fin N, G.Adj u w ∧ w ≠ u ∧ G.dist u v = G.dist w v + 1 := by
  obtain ⟨p, -, hlen⟩ := hG.exists_isPath_length_eq_dist u v
  obtain ⟨w, hadj, q, hq_len⟩ := exists_adj_walk_of_ne p hne
  have hq_dist : G.dist w v ≤ q.length := hG.dist_le_length q
  have hwu : w ≠ u := fun h ↦ by
    subst h
    omega
  have hle : G.dist u v ≤ G.dist w v + 1 := by
    have htri := hG.dist_triangle u w v
    have hadj_le := hG.dist_le_of_adj hadj
    omega
  have hge : G.dist w v + 1 ≤ G.dist u v := by
    omega
  exact ⟨w, hadj, hwu, le_antisymm hle hge⟩

/-! ### Block Velocity Extrema and Forward Trapping -/

/-- Block maximum velocity `M_n` over the backward outgoing-delay windows `[T_n - τ_j, T_n]` at
`T_n := tStar + 2 * (G.diam + 1) * n * maxDelay τMat`. -/
noncomputable def blockMaxVel {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) (n : ℕ) : ℝ :=
  windowMaxVel θ (tauOut G τMat)
    (tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat)

/-- Definitional unfolding lemma for `blockMaxVel`. -/
theorem blockMaxVel_def {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) (n : ℕ) :
    blockMaxVel G τMat θ tStar n =
      windowMaxVel θ (tauOut G τMat)
        (tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat) :=
  rfl

/-- At `n = 0`, `blockMaxVel` reduces to `windowMaxVel θ (tauOut G τMat) tStar`. -/
@[simp]
theorem blockMaxVel_zero {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) :
    blockMaxVel G τMat θ tStar 0 = windowMaxVel θ (tauOut G τMat) tStar := by
  rw [blockMaxVel_def]
  simp

/-- Block minimum velocity `m_n` over the backward outgoing-delay windows `[T_n - τ_j, T_n]` at
`T_n := tStar + 2 * (G.diam + 1) * n * maxDelay τMat`. -/
noncomputable def blockMinVel {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) (n : ℕ) : ℝ :=
  windowMinVel θ (tauOut G τMat)
    (tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat)

/-- Definitional unfolding lemma for `blockMinVel`. -/
theorem blockMinVel_def {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) (n : ℕ) :
    blockMinVel G τMat θ tStar n =
      windowMinVel θ (tauOut G τMat)
        (tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat) :=
  rfl

/-- At `n = 0`, `blockMinVel` reduces to `windowMinVel θ (tauOut G τMat) tStar`. -/
@[simp]
theorem blockMinVel_zero {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ → ℝ) (tStar : ℝ) :
    blockMinVel G τMat θ tStar 0 = windowMinVel θ (tauOut G τMat) tStar := by
  rw [blockMinVel_def]
  simp

private lemma blockEndTime_ge {N : ℕ} (G : Digraph (Fin N)) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) (tStar : ℝ) (n : ℕ) :
    tStar ≤ tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat := by
  have h1 : 0 ≤ ((G.diam : ℝ) + 1) := by positivity
  have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h3 : 0 ≤ maxDelay τMat := maxDelay_nonneg hτ
  have hprod : 0 ≤ 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat := by positivity
  linarith

/-- Ordering `blockMinVel ≤ blockMaxVel` for every block index `n` when `0 < N` and
`maxDelay τMat < tStar`. -/
theorem blockMinVel_le_blockMaxVel {N : ℕ} (hN : 0 < N) {G : Digraph (Fin N)}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {Ω : Fin N → ℝ} {κ : ℝ}
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {tStar : ℝ} (htStar : maxDelay τMat < tStar) (n : ℕ) :
    blockMinVel G τMat θ tStar n ≤ blockMaxVel G τMat θ tStar n :=
  windowMinVel_le_windowMaxVel hN hτ hsol
    (lt_of_lt_of_le htStar (blockEndTime_ge G hτ tStar n))
    (tauOut_nonneg G hτ) (tauOut_le_maxDelay G hτ)

/-- Forward trapping of oscillator velocities on block `n`: under nonnegative coupling `0 ≤ κ`,
`maxDelay τMat < tStar`, `0 ≤ dInf`, `dInf + R_ω * τ < π / 2`, and `phaseDiam θ t ≤ dInf` on
`[tStar, ∞)`, every velocity `kuramotoVel θ i t` stays inside
`[blockMinVel G τMat θ tStar n, blockMaxVel G τMat θ tStar n]` for all
`t ≥ T_n - tauOut G τMat i`. -/
theorem vel_mem_Icc_of_remark32 {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (hdInf : 0 ≤ dInf)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf)
    (n : ℕ) (i : Fin N) {t : ℝ}
    (ht : tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat -
      tauOut G τMat i ≤ t) :
    kuramotoVel θ i t ∈
      Set.Icc (blockMinVel G τMat θ tStar n) (blockMaxVel G τMat θ tStar n) := by
  let Tn := tStar + 2 * ((G.diam : ℝ) + 1) * (n : ℝ) * maxDelay τMat
  have hTn_ge : tStar ≤ Tn := blockEndTime_ge G hτ tStar n
  have hTn_gt : maxDelay τMat < Tn := lt_of_lt_of_le htStar hTn_ge
  have hcos : ∀ s ≥ Tn, ∀ a b, 0 ≤ Real.cos (θ b (s - τMat a b) - θ a s) := by
    intro s hs a b
    have hs_tau : maxDelay τMat ≤ s := le_trans hTn_gt.le hs
    have hs_phase : phaseDiam θ s ≤ dInf := hphase s (hTn_ge.trans hs)
    exact (xiStar_pos Ω hκ hτ hdInf hdelay).le.trans
      (xiStar_le_cos_delayed_sub hτ hsol hκ hdelay hs_tau hs_phase b a a)
  exact vel_trapping_on_Icc hτ hsol hκ hTn_gt (tauOut_nonneg G hτ)
    (tauOut_le_maxDelay G hτ) (fun j k hne hadj ↦ le_tauOut_of_adj G τMat hne hadj) hcos i ht

/-- Initial-block forward velocity trapping: under nonnegative coupling `0 ≤ κ`,
`maxDelay τMat < tStar`, `0 ≤ dInf`, `dInf + R_ω * τ < π / 2`, and `phaseDiam θ t ≤ dInf` on
`[tStar, ∞)`, every velocity `kuramotoVel θ i t` stays inside
`[blockMinVel G τMat θ tStar 0, blockMaxVel G τMat θ tStar 0]` for all
`t ≥ tStar - tauOut G τMat i`. -/
theorem vel_mem_Icc_of_lemma31 {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (hdInf : 0 ≤ dInf)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf)
    (i : Fin N) {t : ℝ} (ht : tStar - tauOut G τMat i ≤ t) :
    kuramotoVel θ i t ∈
      Set.Icc (blockMinVel G τMat θ tStar 0) (blockMaxVel G τMat θ tStar 0) := by
  have ht0 : tStar + 2 * ((G.diam : ℝ) + 1) * (0 : ℕ) * maxDelay τMat -
      tauOut G τMat i ≤ t := by
    simpa using ht
  exact vel_mem_Icc_of_remark32 hτ hsol hκ hdInf hdelay htStar hphase 0 i ht0

/-! ### Contraction Step Width and Contraction Factor -/

/-- Lipschitz plateau subinterval length `σ(D) := min (tauMin G τMat) (D / (4 * κ * velBound Ω κ))`.
-/
noncomputable def velContractSigma {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (D : ℝ) : ℝ :=
  min (tauMin G τMat) (D / (4 * κ * velBound Ω κ))

/-- Definitional unfolding lemma for `velContractSigma`. -/
theorem velContractSigma_def {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (D : ℝ) :
    velContractSigma G Ω κ τMat D = min (tauMin G τMat) (D / (4 * κ * velBound Ω κ)) :=
  rfl

/-- Translation-invariant one-block velocity contraction factor with path exponent `G.diam + 1` as
a function of the velocity-window spread `D`. -/
noncomputable def velContractGamma {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (dInf D : ℝ) : ℝ :=
  (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) *
    Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) *
    (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam *
    (1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)))

/-- Definitional unfolding lemma for `velContractGamma`. -/
theorem velContractGamma_def {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (dInf D : ℝ) :
    velContractGamma G Ω κ τMat dInf D =
      (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) *
        Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) *
        (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam *
        (1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ))) :=
  rfl

/-- At `D = 0`, `velContractSigma` vanishes when `τMat` is nonnegative. -/
theorem velContractSigma_zero {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) :
    velContractSigma G Ω κ τMat 0 = 0 := by
  rw [velContractSigma_def, zero_div, min_eq_right (tauMin_nonneg G hτ)]

/-- For `D ≤ 0`, `velContractSigma` is nonpositive when `0 ≤ κ`. -/
theorem velContractSigma_nonpos_of_nonpos {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) {τMat : Fin N → Fin N → ℝ} {D : ℝ} (hD : D ≤ 0) :
    velContractSigma G Ω κ τMat D ≤ 0 := by
  have hden : 0 ≤ 4 * κ * velBound Ω κ := by
    have := velBound_nonneg Ω hκ
    positivity
  rw [velContractSigma_def]
  exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg hD hden)

/-- Strict positivity of `velContractSigma` when `G` is strongly connected, `2 ≤ N`, `0 < κ`,
`τMat` is a Kuramoto delay matrix, and `0 < D`. -/
theorem velContractSigma_pos {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {D : ℝ} (hD : 0 < D) :
    0 < velContractSigma G Ω κ τMat D := by
  have hmin := tauMin_pos_of_isStronglyConnected hG hN hτ
  have hR := velBound_pos Ω hκ
  rw [velContractSigma_def]
  exact lt_min hmin (by positivity)

/-- At `D = 0`, `velContractGamma` vanishes when `τMat` is nonnegative. -/
theorem velContractGamma_zero {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) (dInf : ℝ) :
    velContractGamma G Ω κ τMat dInf 0 = 0 := by
  rw [velContractGamma_def, velContractSigma_zero G Ω hτ]
  simp

/-- For `D ≤ 0`, `velContractGamma` is nonpositive when `0 ≤ κ`, `τMat` is nonnegative, `0 ≤ dInf`,
and `dInf + velBound Ω κ * maxDelay τMat < π / 2`. -/
theorem velContractGamma_nonpos_of_nonpos {N : ℕ} {G : Digraph (Fin N)} (Ω : Fin N → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {dInf D : ℝ} (hdInf : 0 ≤ dInf)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2) (hD : D ≤ 0) :
    velContractGamma G Ω κ τMat dInf D ≤ 0 := by
  have hxi_nn : 0 ≤ xiStar Ω κ τMat dInf := (xiStar_pos Ω hκ hτ hdInf hdelay).le
  have hden_nn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) := by
    positivity
  have h2 : 0 ≤ Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) :=
    (Real.exp_pos _).le
  have hexp_tau : Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (maxDelay_nonneg hτ)) hden_nn
  have h3 : 0 ≤ (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam :=
    pow_nonneg (sub_nonneg.mpr hexp_tau) _
  have hsig : velContractSigma G Ω κ τMat D ≤ 0 :=
    velContractSigma_nonpos_of_nonpos G Ω hκ hD
  have hexp_sig : 1 ≤ Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) := by
    rw [Real.one_le_exp_iff]
    exact div_nonneg (by nlinarith) hden_nn
  have h4 : 1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) ≤ 0 :=
    sub_nonpos.mpr hexp_sig
  rw [velContractGamma_def]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- Strict positivity of `velContractGamma` for `0 < D` when `2 ≤ N`, `G` is strongly connected,
`0 < κ`, `τMat` is a Kuramoto delay matrix, `0 ≤ dInf`, and
`dInf + velBound Ω κ * maxDelay τMat < π / 2`. -/
theorem velContractGamma_pos {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {dInf D : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hD : 0 < D) :
    0 < velContractGamma G Ω κ τMat dInf D := by
  have hxi : 0 < xiStar Ω κ τMat dInf := xiStar_pos Ω hκ.le hτ.1 hdInf hdelay
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have htau : 0 < maxDelay τMat := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have hsig : 0 < velContractSigma G Ω κ τMat D := velContractSigma_pos hN hG Ω hκ hτ hD
  have h1 : 0 < (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) := by
    positivity
  have h2 : 0 < Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) := Real.exp_pos _
  have hexp_tau : Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith) hden
  have h3 : 0 < (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam :=
    pow_pos (sub_pos.mpr hexp_tau) _
  have hexp_sig : Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith) hden
  have h4 : 0 < 1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) :=
    sub_pos.mpr hexp_sig
  rw [velContractGamma_def]
  positivity

/-- Strict upper bound `velContractGamma G Ω κ τMat dInf D < 1` for all `D : ℝ` when `2 ≤ N`, `G`
is strongly connected, `0 < κ`, `τMat` is a Kuramoto delay matrix, `0 ≤ dInf`, and
`dInf + velBound Ω κ * maxDelay τMat < π / 2`. -/
theorem velContractGamma_lt_one {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {dInf : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (D : ℝ) :
    velContractGamma G Ω κ τMat dInf D < 1 := by
  have hxi_pos : 0 < xiStar Ω κ τMat dInf := xiStar_pos Ω hκ.le hτ.1 hdInf hdelay
  have hxi_le1 : xiStar Ω κ τMat dInf ≤ 1 := xiStar_le_one Ω κ τMat dInf
  have hden_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by linarith
  have htau_pos : 0 < maxDelay τMat := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have hdepth_pos : 0 < G.diam := diam_pos hG hN
  have hq_le1 : xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden_pos).mpr (hxi_le1.trans hden_ge1)
  have h1 : (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hq_le1
  have h2_lt : Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hprod : 0 < κ * ((G.diam : ℝ) + 1) * maxDelay τMat := by positivity
    linarith
  have hexp_tau_pos : 0 < Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ)) := Real.exp_pos _
  have hexp_tau_lt1 : Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have h3_nn : 0 ≤ (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam :=
    pow_nonneg (by linarith) _
  have h3_le1 : (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have hexp_sig_pos : 0 < Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) :=
    Real.exp_pos _
  have h4_lt1 : 1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) < 1 := by
    linarith
  rcases le_or_gt D 0 with hD | hD
  · exact (velContractGamma_nonpos_of_nonpos Ω hκ.le hτ.1 hdInf hdelay hD).trans_lt zero_lt_one
  · have h4_pos : 0 < 1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)) := by
      have hsig := velContractSigma_pos hN hG Ω hκ hτ hD
      rw [sub_pos, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
    rw [velContractGamma_def]
    calc
      (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) *
          Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) *
          (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam *
          (1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ)))
          ≤ 1 * Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) * 1 * 1 := by
            have ha : (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) *
                Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) ≤
                1 * Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            have hb : (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) ^ (G.diam + 1) *
                Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) *
                (1 - Real.exp (-κ * maxDelay τMat / ((N - 1 : ℕ) : ℝ))) ^ G.diam ≤
                1 * Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) * 1 :=
              mul_le_mul ha h3_le1 h3_nn (by positivity)
            exact mul_le_mul hb h4_lt1.le h4_pos.le (by positivity)
      _ = Real.exp (-2 * κ * ((G.diam : ℝ) + 1) * maxDelay τMat) := by ring
      _ < 1 := h2_lt

/-- Continuity of `velContractGamma` in the spread argument `D`. -/
theorem continuous_velContractGamma {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (dInf : ℝ) :
    Continuous (fun D : ℝ ↦ velContractGamma G Ω κ τMat dInf D) := by
  have hsig : Continuous (fun D : ℝ ↦ velContractSigma G Ω κ τMat D) :=
    continuous_const.min (continuous_id.div_const _)
  have hexp : Continuous (fun D : ℝ ↦
      1 - Real.exp (-κ * velContractSigma G Ω κ τMat D / ((N - 1 : ℕ) : ℝ))) :=
    continuous_const.sub
      (Real.continuous_exp.comp ((continuous_const.mul hsig).div_const _))
  unfold velContractGamma
  exact continuous_const.mul hexp

/-! ### Repaired One-Step Contraction and Main Strongly Connected Theorem -/

private lemma adjIndicator_eq_one_of_adj {N : ℕ} (G : Digraph (Fin N)) {i j : Fin N}
    (hadj : G.Adj i j) : adjIndicator G i j = 1 := by
  classical
  simp [adjIndicator_def, hadj]

private lemma adjIndicator_eq_zero_of_not_adj {N : ℕ} (G : Digraph (Fin N)) {i j : Fin N}
    (hadj : ¬ G.Adj i j) : adjIndicator G i j = 0 := by
  classical
  simp [adjIndicator_def, hadj]

private lemma signed_gronwall_step {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) {Ω : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) {sgn : ℝ}
    {B : ℝ} (hB_all : ∀ j : Fin N, ∀ t ≥ tStar - tauOut G τMat j, sgn * kuramotoVel θ j t ≤ B)
    (u w : Fin N) (hadj_uw : G.Adj u w) {a b eta eta_init : ℝ} (ha : tStar ≤ a)
    (heta_nn : 0 ≤ eta) (heta_init_nn : 0 ≤ eta_init)
    (hu_init : sgn * kuramotoVel θ u a ≤ B - eta_init)
    (hw_del : ∀ s ∈ Set.Icc a b, sgn * kuramotoVel θ w (s - τMat u w) ≤ B - eta) :
    ∀ t ∈ Set.Icc a b,
      sgn * kuramotoVel θ u t ≤
        B - Real.exp (-κ * (t - a)) * eta_init -
          eta * xiStar Ω κ τMat dInf *
            (1 - Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) := by
  have hwu : w ≠ u := fun h ↦ not_adj_self_of_isKuramotoDelayMatrix hτ u (h ▸ hadj_uw)
  have hdeg := one_le_outDegree_and_le_pred hG hN hτ u
  have hdeg_pos : (0 : ℝ) < (G.outDegree u : ℝ) := by
    exact_mod_cast (by omega : 0 < G.outDegree u)
  have hdeg_le : (G.outDegree u : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hdeg.2
  have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  let lam : ℝ := κ * (G.outDegree u : ℝ) / ((N - 1 : ℕ) : ℝ)
  let C : ℝ := B - eta * xiStar Ω κ τMat dInf / (G.outDegree u : ℝ)
  have hlam_pos : 0 < lam := by positivity
  have hxi_pos : 0 < xiStar Ω κ τMat dInf := xiStar_pos Ω hκ.le hτ.1 hdInf hdelay
  have hderiv : ∀ s ∈ Set.Ioo a b,
      sgn * kuramotoVelDeriv G κ τMat θ u s ≤ lam * (C - sgn * kuramotoVel θ u s) := by
    intro s hs
    have hs_ge_tStar : tStar ≤ s := ha.trans hs.1.le
    have hs_gt_tau : maxDelay τMat < s := lt_of_lt_of_le htStar hs_ge_tStar
    have hs_phase : phaseDiam θ s ≤ dInf := hphase s hs_ge_tStar
    have hcos_ge : ∀ j : Fin N, xiStar Ω κ τMat dInf ≤ Real.cos (θ j (s - τMat u j) - θ u s) :=
      fun j ↦ xiStar_le_cos_delayed_sub hτ.1 hsol hκ.le hdelay hs_gt_tau.le hs_phase j u u
    have hcos_nn : ∀ j : Fin N, 0 ≤ Real.cos (θ j (s - τMat u j) - θ u s) :=
      fun j ↦ hxi_pos.le.trans (hcos_ge j)
    have hself_le_B : sgn * kuramotoVel θ u s ≤ B :=
      hB_all u s (by linarith [tauOut_nonneg G hτ.1 u])
    have hB_sub_nn : 0 ≤ B - sgn * kuramotoVel θ u s := sub_nonneg.mpr hself_le_B
    have hterm : ∀ j : Fin N,
        sgn * (if j ≠ u then
          adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
            (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)
        else 0) ≤
          if j = w then
            Real.cos (θ w (s - τMat u w) - θ u s) *
              (B - eta - sgn * kuramotoVel θ u s)
          else
            adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
              (B - sgn * kuramotoVel θ u s) := by
      intro j
      by_cases hju : j = u
      · rw [hju]
        simp [hwu.symm,
          adjIndicator_eq_zero_of_not_adj G (not_adj_self_of_isKuramotoDelayMatrix hτ u)]
      · simp only [ne_eq, hju, not_false_eq_true, ↓reduceIte]
        by_cases hjw : j = w
        · rw [hjw]
          simp only [↓reduceIte, adjIndicator_eq_one_of_adj G hadj_uw, one_mul]
          have hw_s : sgn * kuramotoVel θ w (s - τMat u w) ≤ B - eta :=
            hw_del s ⟨hs.1.le, hs.2.le⟩
          have hdiff : sgn * (kuramotoVel θ w (s - τMat u w) - kuramotoVel θ u s) ≤
              B - eta - sgn * kuramotoVel θ u s := by
            calc
              sgn * (kuramotoVel θ w (s - τMat u w) - kuramotoVel θ u s)
                  = sgn * kuramotoVel θ w (s - τMat u w) - sgn * kuramotoVel θ u s := by ring
              _ ≤ B - eta - sgn * kuramotoVel θ u s := sub_le_sub_right hw_s _
          have heq_mul :
              sgn * (Real.cos (θ w (s - τMat u w) - θ u s) *
                  (kuramotoVel θ w (s - τMat u w) - kuramotoVel θ u s)) =
                Real.cos (θ w (s - τMat u w) - θ u s) *
                  (sgn * (kuramotoVel θ w (s - τMat u w) - kuramotoVel θ u s)) := by ring
          rw [heq_mul]
          exact mul_le_mul_of_nonneg_left hdiff (hcos_nn w)
        · simp only [hjw, ↓reduceIte]
          by_cases hadj_uj : G.Adj u j
          · have hdel_ge : tStar - tauOut G τMat j ≤ s - τMat u j := by
              linarith [hs_ge_tStar, le_tauOut_of_adj G τMat (Ne.symm hju) hadj_uj]
            have hj_s : sgn * kuramotoVel θ j (s - τMat u j) ≤ B := hB_all j _ hdel_ge
            have hdiff : sgn * (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s) ≤
                B - sgn * kuramotoVel θ u s := by
              calc
                sgn * (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)
                    = sgn * kuramotoVel θ j (s - τMat u j) - sgn * kuramotoVel θ u s := by
                      ring
                _ ≤ B - sgn * kuramotoVel θ u s := sub_le_sub_right hj_s _
            have hc_nn : 0 ≤ adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) :=
              mul_nonneg (adjIndicator_nonneg G u j) (hcos_nn j)
            have heq_mul :
                sgn * (adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
                    (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)) =
                  (adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s)) *
                    (sgn * (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)) := by ring
            rw [heq_mul]
            exact mul_le_mul_of_nonneg_left hdiff hc_nn
          · simp [adjIndicator_eq_zero_of_not_adj G hadj_uj]
    have hsum_cos :
        ∑ j : Fin N, adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) ≤
          (G.outDegree u : ℝ) := by
      calc
        ∑ j : Fin N, adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s)
            ≤ ∑ j : Fin N, adjIndicator G u j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact (mul_le_mul_of_nonneg_left (Real.cos_le_one _)
                (adjIndicator_nonneg G u j)).trans_eq (mul_one _)
        _ = (G.outDegree u : ℝ) := sum_adjIndicator_eq_outDegree G u
    have hsum_rhs :
        ∑ j : Fin N,
          (if j = w then
            Real.cos (θ w (s - τMat u w) - θ u s) *
              (B - eta - sgn * kuramotoVel θ u s)
          else
            adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
              (B - sgn * kuramotoVel θ u s)) ≤
          (G.outDegree u : ℝ) * (B - sgn * kuramotoVel θ u s) -
            eta * xiStar Ω κ τMat dInf := by
      have hterm_eq : ∀ j : Fin N,
          (if j = w then
            Real.cos (θ w (s - τMat u w) - θ u s) *
              (B - eta - sgn * kuramotoVel θ u s)
          else
            adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
              (B - sgn * kuramotoVel θ u s)) =
          adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
            (B - sgn * kuramotoVel θ u s) -
          if j = w then eta * Real.cos (θ w (s - τMat u w) - θ u s) else 0 := by
        intro j
        by_cases hjw : j = w
        · rw [hjw]
          simp only [↓reduceIte, adjIndicator_eq_one_of_adj G hadj_uw, one_mul]
          ring
        · simp [hjw]
      simp only [hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_right hsum_cos hB_sub_nn
      have h2 := mul_le_mul_of_nonneg_left (hcos_ge w) heta_nn
      linarith
    have hsum_le :
        sgn * ∑ j : Fin N,
            (if j ≠ u then
              adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
                (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)
            else 0) ≤
          (G.outDegree u : ℝ) * (B - sgn * kuramotoVel θ u s) -
            eta * xiStar Ω κ τMat dInf := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans hsum_rhs
    rw [kuramotoVelDeriv_def, hNm1]
    have heq_mul :
        sgn * ((κ / ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin N,
            if j ≠ u then
              adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
                (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)
            else 0) =
          (κ / ((N - 1 : ℕ) : ℝ)) * (sgn * ∑ j : Fin N,
            if j ≠ u then
              adjIndicator G u j * Real.cos (θ j (s - τMat u j) - θ u s) *
                (kuramotoVel θ j (s - τMat u j) - kuramotoVel θ u s)
            else 0) := by ring
    rw [heq_mul]
    calc
      (κ / ((N - 1 : ℕ) : ℝ)) * (sgn * ∑ j : Fin N, _)
          ≤ (κ / ((N - 1 : ℕ) : ℝ)) *
              ((G.outDegree u : ℝ) * (B - sgn * kuramotoVel θ u s) -
                eta * xiStar Ω κ τMat dInf) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = lam * (C - sgn * kuramotoVel θ u s) := by
            dsimp only [lam, C]
            field_simp
            ring
  intro t ht
  have hcont : ContinuousOn (fun s ↦ sgn * kuramotoVel θ u s) (Set.Icc a b) :=
    continuousOn_const.mul ((continuousOn_kuramotoVel_Ici_of_pos hτ.1 hsol u (a := a)
      (lt_of_le_of_lt (maxDelay_nonneg hτ.1) (lt_of_lt_of_le htStar ha))).mono
      fun s hs ↦ hs.1)
  have hgron := exp_gronwall_upper
    (g := fun s ↦ sgn * kuramotoVel θ u s)
    (g' := fun s ↦ sgn * kuramotoVelDeriv G κ τMat θ u s)
    hcont
    (fun s hs ↦ ((hasDerivAt_kuramotoVel_of_maxDelay_lt hτ.1 hsol u
      (lt_of_lt_of_le htStar (ha.trans hs.1.le))).const_mul sgn))
    hderiv ht
  have hexp_pos : 0 < Real.exp (-lam * (t - a)) := Real.exp_pos _
  have h1 : Real.exp (-lam * (t - a)) * (sgn * kuramotoVel θ u a) +
      (1 - Real.exp (-lam * (t - a))) * C ≤
      B - Real.exp (-lam * (t - a)) * eta_init -
        eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-lam * (t - a))) / (G.outDegree u : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hu_init hexp_pos.le
    dsimp only [C]
    have hcalc : Real.exp (-lam * (t - a)) * (B - eta_init) +
        (1 - Real.exp (-lam * (t - a))) *
          (B - eta * xiStar Ω κ τMat dInf / (G.outDegree u : ℝ)) =
        B - Real.exp (-lam * (t - a)) * eta_init -
          eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-lam * (t - a))) /
            (G.outDegree u : ℝ) := by
      ring
    linarith
  have hta_nn : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hlam_ge : κ * (t - a) / ((N - 1 : ℕ) : ℝ) ≤ lam * (t - a) := by
    dsimp only [lam]
    have hnum : 1 * (κ * (t - a)) ≤ (G.outDegree u : ℝ) * (κ * (t - a)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg.1) (by positivity)
    calc
      κ * (t - a) / ((N - 1 : ℕ) : ℝ) = 1 * (κ * (t - a)) / ((N - 1 : ℕ) : ℝ) := by ring
      _ ≤ (G.outDegree u : ℝ) * (κ * (t - a)) / ((N - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = κ * (G.outDegree u : ℝ) / ((N - 1 : ℕ) : ℝ) * (t - a) := by ring
  have hlam_le : lam * (t - a) ≤ κ * (t - a) := by
    dsimp only [lam]
    have hdiv : κ * (G.outDegree u : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ κ := by
      rw [div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left hdeg_le hκ.le
    exact mul_le_mul_of_nonneg_right hdiv hta_nn
  have hexp_le : Real.exp (-lam * (t - a)) ≤ Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ)) := by
    rw [Real.exp_le_exp]
    have heq1 : -lam * (t - a) = -(lam * (t - a)) := by ring
    have heq2 : -κ * (t - a) / ((N - 1 : ℕ) : ℝ) = -(κ * (t - a) / ((N - 1 : ℕ) : ℝ)) := by ring
    rw [heq1, heq2]
    exact neg_le_neg hlam_ge
  have hexp_ge : Real.exp (-κ * (t - a)) ≤ Real.exp (-lam * (t - a)) := by
    rw [Real.exp_le_exp]
    linarith
  have hinit_decay : Real.exp (-κ * (t - a)) * eta_init ≤ Real.exp (-lam * (t - a)) * eta_init :=
    mul_le_mul_of_nonneg_right hexp_ge heta_init_nn
  have hnum_nn :
      0 ≤ eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ))) := by
    have hexp_le1 : Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
    exact mul_nonneg (mul_nonneg heta_nn hxi_pos.le) (sub_nonneg.mpr hexp_le1)
  have hfrac1 :
      eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ))) /
        ((N - 1 : ℕ) : ℝ) ≤
      eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ))) /
        (G.outDegree u : ℝ) :=
    div_le_div_of_nonneg_left hnum_nn hdeg_pos hdeg_le
  have hfrac2 :
      eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-κ * (t - a) / ((N - 1 : ℕ) : ℝ))) /
        (G.outDegree u : ℝ) ≤
      eta * xiStar Ω κ τMat dInf * (1 - Real.exp (-lam * (t - a))) / (G.outDegree u : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_le 1) (mul_nonneg heta_nn hxi_pos.le))
      hdeg_pos.le
  linarith

private lemma signed_contract_block {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : 2 * maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {B A : ℝ} (hAB : A ≤ B)
    (hB_all : ∀ j : Fin N, ∀ t ≥ tStar - tauOut G τMat j, sgn * kuramotoVel θ j t ≤ B)
    (hA_hit : ∃ L : Fin N, ∃ s₀ ∈ Set.Icc (tStar - tauOut G τMat L) tStar,
      sgn * kuramotoVel θ L s₀ ≤ A) :
    ∀ i : Fin N, ∀ t ∈ Set.Icc (tStar + (2 * (G.diam : ℝ) + 1) * maxDelay τMat)
      (tStar + 2 * ((G.diam : ℝ) + 1) * maxDelay τMat),
      sgn * kuramotoVel θ i t ≤
        B - (velContractGamma G Ω κ τMat dInf (B - A) / 2) * (B - A) := by
  let τ := maxDelay τMat
  let γ := G.diam
  let D := B - A
  have hD_nn : 0 ≤ D := sub_nonneg.mpr hAB
  have hτ_pos : 0 < τ := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have htStar_gt : τ < tStar := by linarith
  let Tend : ℝ := tStar + 2 * ((γ : ℝ) + 1) * τ
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hBeqA : B = A := by linarith
    have hD_zero : D = 0 := hD0.symm
    have hgam0 : velContractGamma G Ω κ τMat dInf D = 0 := by
      rw [hD_zero]
      exact velContractGamma_zero G Ω hτ.1 dInf
    intro i t ht
    rw [hgam0]
    simp only [zero_div, zero_mul, sub_zero]
    have ht_ge : tStar - tauOut G τMat i ≤ t := by
      have h1 : tStar ≤ t := by
        have hpos : (0 : ℝ) ≤ (2 * (γ : ℝ) + 1) * τ := by positivity
        linarith [ht.1]
      linarith [tauOut_nonneg G hτ.1 i]
    exact hB_all i t ht_ge
  · obtain ⟨L, s₀, hs₀_mem, hs₀_le⟩ := hA_hit
    let σ := velContractSigma G Ω κ τMat D
    have hσ_pos : 0 < σ := velContractSigma_pos hN hG Ω hκ hτ hD_pos
    have hσ_le_tauL : σ ≤ tauOut G τMat L :=
      (min_le_left _ _).trans (tauMin_le_tauOut G τMat L)
    have hσ_le_D : σ ≤ D / (4 * κ * velBound Ω κ) := min_le_right _ _
    let αL : ℝ := min s₀ (tStar - σ)
    let βL : ℝ := αL + σ
    have hαL_ge : tStar - tauOut G τMat L ≤ αL := le_min hs₀_mem.1 (by linarith)
    have hβL_le : βL ≤ tStar := by
      dsimp only [βL, αL]
      have h1 : min s₀ (tStar - σ) ≤ tStar - σ := min_le_right _ _
      linarith
    have hL_plat : ∀ s ∈ Set.Icc αL βL, sgn * kuramotoVel θ L s ≤ B - D / 2 := by
      intro s hs
      have hs_gt_tau : τ < s := by
        have h1 : tStar - τ ≤ tStar - tauOut G τMat L := by linarith [tauOut_le_maxDelay G hτ.1 L]
        linarith [htStar, hs.1]
      have hs₀_gt_tau : τ < s₀ := by
        have h1 : tStar - τ ≤ tStar - tauOut G τMat L := by linarith [tauOut_le_maxDelay G hτ.1 L]
        linarith [htStar, hs₀_mem.1]
      have hlip := abs_kuramotoVel_sub_le_of_maxDelay_lt hτ.1 hsol hκ.le L
        (a := min s s₀) (b := max s s₀)
        (lt_min hs_gt_tau hs₀_gt_tau) ⟨min_le_left s s₀, le_max_left s s₀⟩
        ⟨min_le_right s s₀, le_max_right s s₀⟩
      have hdist : |s - s₀| ≤ σ := by
        have hlo : αL ≤ s₀ := min_le_left s₀ (tStar - σ)
        have hhi : s₀ ≤ βL := by
          dsimp only [βL, αL]
          rcases min_cases s₀ (tStar - σ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith [hs₀_mem.2]
        exact abs_sub_le_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hsgn_abs : |sgn| = 1 := by
        rcases hsgn with rfl | rfl <;> simp
      have hdiff_vel :
          sgn * kuramotoVel θ L s - sgn * kuramotoVel θ L s₀ ≤ D / 2 := by
        calc
          sgn * kuramotoVel θ L s - sgn * kuramotoVel θ L s₀
              ≤ |sgn * (kuramotoVel θ L s - kuramotoVel θ L s₀)| := by
                have := le_abs_self (sgn * (kuramotoVel θ L s - kuramotoVel θ L s₀))
                linarith [show sgn * (kuramotoVel θ L s - kuramotoVel θ L s₀) =
                  sgn * kuramotoVel θ L s - sgn * kuramotoVel θ L s₀ by ring]
          _ = |kuramotoVel θ L s - kuramotoVel θ L s₀| := by
                rw [abs_mul, hsgn_abs, one_mul]
          _ ≤ 2 * κ * velBound Ω κ * |s - s₀| := hlip
          _ ≤ 2 * κ * velBound Ω κ * (D / (4 * κ * velBound Ω κ)) :=
                mul_le_mul_of_nonneg_left (hdist.trans hσ_le_D)
                  (mul_nonneg (mul_nonneg zero_le_two hκ.le) (velBound_pos Ω hκ).le)
          _ = D / 2 := by
                have hR : 0 < velBound Ω κ := velBound_pos Ω hκ
                field_simp
                ring
      linarith
    obtain ⟨i₁, hi₁_ne, hadj_i₁L, hτ_i₁L⟩ := exists_adj_eq_tauOut hG hN τMat L
    let a₀ : ℝ := αL + tauOut G τMat L
    let b₀ : ℝ := βL + tauOut G τMat L
    have ha₀_ge : tStar ≤ a₀ := by
      dsimp only [a₀]; linarith
    have hb₀_ge_tStar : tStar ≤ b₀ := by
      dsimp only [b₀, βL]; linarith
    have hb₀_le_tStar_tau : b₀ ≤ tStar + τ := by
      dsimp only [b₀]
      linarith [tauOut_le_maxDelay G hτ.1 L]
    have hb₀_le_Tend : b₀ ≤ Tend := by
      dsimp only [Tend]
      have h1 : (1 : ℝ) ≤ 2 * ((γ : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (γ : ℝ) := Nat.cast_nonneg γ
        linarith
      nlinarith
    let δ₀ : ℝ := (D / 2) * xiStar Ω κ τMat dInf *
      (1 - Real.exp (-κ * σ / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ)
    have hxi_pos : 0 < xiStar Ω κ τMat dInf := xiStar_pos Ω hκ.le hτ.1 hdInf hdelay
    have hden_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have hδ₀_nn : 0 ≤ δ₀ := by
      have hexp1 : Real.exp (-κ * σ / ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
      dsimp only [δ₀]
      positivity
    have hi₁_b₀ : sgn * kuramotoVel θ i₁ b₀ ≤ B - Real.exp (-κ * (b₀ - tStar)) * δ₀ := by
      have hstep := signed_gronwall_step hN hG hκ hτ hsol hdInf hdelay htStar_gt hphase
        hB_all i₁ L hadj_i₁L (eta := D / 2) (eta_init := 0) ha₀_ge (by linarith) le_rfl
        (by simpa only [sub_zero] using hB_all i₁ a₀ (by linarith [tauOut_nonneg G hτ.1 i₁]))
        (fun s hs ↦ by
          have hs_mem : s - τMat i₁ L ∈ Set.Icc αL βL := by
            dsimp only [a₀, b₀, βL] at hs ⊢
            rw [hτ_i₁L]
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact hL_plat (s - τMat i₁ L) hs_mem)
        b₀ ⟨by dsimp only [a₀, b₀]; linarith, le_rfl⟩
      simp only [mul_zero, sub_zero] at hstep
      have hba : b₀ - a₀ = σ := by dsimp only [a₀, b₀, βL]; ring
      rw [hba] at hstep
      have hexp_le1 : Real.exp (-κ * (b₀ - tStar)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hb₀_ge_tStar)
      have hdec := mul_le_mul_of_nonneg_right hexp_le1 hδ₀_nn
      dsimp only [δ₀] at hdec ⊢
      linarith
    have hi₁_tail : ∀ t ∈ Set.Icc (tStar + τ) Tend,
        sgn * kuramotoVel θ i₁ t ≤ B - Real.exp (-κ * (t - tStar)) * δ₀ := by
      intro t ht
      have hstep := signed_gronwall_step hN hG hκ hτ hsol hdInf hdelay htStar_gt hphase
        hB_all i₁ L hadj_i₁L (b := Tend) (eta := 0)
        (eta_init := Real.exp (-κ * (b₀ - tStar)) * δ₀)
        hb₀_ge_tStar le_rfl
        (mul_nonneg (Real.exp_pos _).le hδ₀_nn) hi₁_b₀
        (fun s hs ↦ by
          have hs_ge : tStar - tauOut G τMat L ≤ s - τMat i₁ L := by
            have hb₀_ge_sig : tStar + σ ≤ b₀ := by dsimp only [b₀, βL]; linarith
            linarith [hs.1, hτ_i₁L]
          simpa only [sub_zero] using hB_all L (s - τMat i₁ L) hs_ge)
        t ⟨hb₀_le_tStar_tau.trans ht.1, ht.2⟩
      simp only [zero_mul, zero_div, sub_zero] at hstep
      have hexp_prod :
          Real.exp (-κ * (t - b₀)) * (Real.exp (-κ * (b₀ - tStar)) * δ₀) =
            Real.exp (-κ * (t - tStar)) * δ₀ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hexp_prod] at hstep
      exact hstep
    let Eexp : ℝ := Real.exp (-2 * κ * ((γ : ℝ) + 1) * τ)
    let r : ℝ := (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) *
      (1 - Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ)))
    have hr_nn : 0 ≤ r := by
      have hexp1 : Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
      dsimp only [r]
      positivity
    have hr_le1 : r ≤ 1 := by
      have hxi_le1 : xiStar Ω κ τMat dInf ≤ 1 := xiStar_le_one Ω κ τMat dInf
      have hden_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
      have hq1 : xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hden_pos).mpr (hxi_le1.trans hden_ge1)
      have hexp_pos : 0 < Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hexp_le1 : Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le
      dsimp only [r]
      calc
        (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) *
            (1 - Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ))) ≤ 1 * 1 :=
          mul_le_mul hq1 (sub_le_self 1 hexp_pos.le) (sub_nonneg.mpr hexp_le1) zero_le_one
        _ = 1 := one_mul 1
    have hind : ∀ k ≤ γ, ∀ u : Fin N, G.dist u i₁ = k →
        ∀ t ∈ Set.Icc (tStar + (2 * (k : ℝ) + 1) * τ) Tend,
          sgn * kuramotoVel θ u t ≤ B - Real.exp (-κ * (t - tStar)) * δ₀ * r ^ k := by
      intro k
      induction k with
      | zero =>
        intro _ u hdist t ht
        have hui : u = i₁ := hG.dist_eq_zero_iff.mp hdist
        subst hui
        simpa using hi₁_tail t ⟨by simpa using ht.1, ht.2⟩
      | succ k ih =>
        intro hk u hdist t ht
        have hui : u ≠ i₁ := fun h ↦ by
          subst h
          rw [G.dist_self] at hdist
          omega
        obtain ⟨w, hadj_uw, hwu, hdist_w⟩ := exists_adj_dist_succ hG hui
        have hdist_w' : G.dist w i₁ = k := by omega
        let ak : ℝ := tStar + (2 * (k : ℝ) + 2) * τ
        let bk : ℝ := tStar + (2 * (k : ℝ) + 3) * τ
        have hak_ge : tStar ≤ ak := by
          dsimp only [ak]
          have : 0 ≤ (2 * (k : ℝ) + 2) * τ := by positivity
          linarith
        have hbk_ge_tStar : tStar ≤ bk := by
          dsimp only [bk]
          have : 0 ≤ (2 * (k : ℝ) + 3) * τ := by positivity
          linarith
        have hbk_le_t : bk ≤ t := by
          have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
          have h1 : tStar + (2 * ((k + 1 : ℕ) : ℝ) + 1) * τ ≤ t := ht.1
          rw [hk_cast] at h1
          dsimp only [bk]
          linarith
        have hbk_le_Tend : bk ≤ Tend := hbk_le_t.trans ht.2
        have hstep := signed_gronwall_step hN hG hκ hτ hsol hdInf hdelay htStar_gt hphase
          hB_all u w hadj_uw (eta := Real.exp (-κ * (bk - tStar)) * δ₀ * r ^ k) (eta_init := 0)
          hak_ge
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hδ₀_nn) (pow_nonneg hr_nn k)) le_rfl
          (by simpa only [sub_zero] using hB_all u ak (by linarith [tauOut_nonneg G hτ.1 u]))
          (fun s hs ↦ by
            have hs_del_mem : s - τMat u w ∈ Set.Icc (tStar + (2 * (k : ℝ) + 1) * τ) Tend := by
              have hs_ge : tStar + (2 * (k : ℝ) + 1) * τ ≤ s - τMat u w := by
                dsimp only [ak] at hs
                linarith [hs.1, le_maxDelay τMat u w]
              have hs_le : s - τMat u w ≤ Tend := by
                linarith [hs.2, hbk_le_Tend, hτ.1.2 u w]
              exact ⟨hs_ge, hs_le⟩
            have hw_bound := ih (by omega) w hdist_w' (s - τMat u w) hs_del_mem
            have hexp_mon :
                Real.exp (-κ * (bk - tStar)) ≤ Real.exp (-κ * (s - τMat u w - tStar)) := by
              rw [Real.exp_le_exp]
              have : s - τMat u w ≤ bk := by linarith [hs.2, hτ.1.2 u w]
              nlinarith
            have hdec := mul_le_mul_of_nonneg_right hexp_mon
              (mul_nonneg hδ₀_nn (pow_nonneg hr_nn k))
            linarith)
          bk ⟨by dsimp only [ak, bk]; linarith, le_rfl⟩
        simp only [mul_zero, sub_zero] at hstep
        have hbk_ak : bk - ak = τ := by dsimp only [ak, bk]; ring
        rw [hbk_ak] at hstep
        have hr_step :
            Real.exp (-κ * (bk - tStar)) * δ₀ * r ^ k * xiStar Ω κ τMat dInf *
              (1 - Real.exp (-κ * τ / ((N - 1 : ℕ) : ℝ))) / ((N - 1 : ℕ) : ℝ) =
            Real.exp (-κ * (bk - tStar)) * δ₀ * r ^ (k + 1) := by
          dsimp only [r]
          rw [pow_succ]
          ring
        rw [hr_step] at hstep
        have htail_step :=
          signed_gronwall_step hN hG hκ hτ hsol hdInf hdelay htStar_gt hphase
            hB_all u w hadj_uw (b := Tend) (eta := 0)
            (eta_init := Real.exp (-κ * (bk - tStar)) * δ₀ * r ^ (k + 1))
            hbk_ge_tStar le_rfl
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le hδ₀_nn) (pow_nonneg hr_nn _)) hstep
          (fun s hs ↦ by
            have hs_ge : tStar - tauOut G τMat w ≤ s - τMat u w := by
              have hbk_ge : tStar + τ ≤ bk := by
                dsimp only [bk]
                have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                nlinarith
              linarith [hs.1, le_tauOut_of_adj G τMat hwu.symm hadj_uw]
            simpa only [sub_zero] using hB_all w (s - τMat u w) hs_ge)
          t ⟨hbk_le_t, ht.2⟩
        simp only [zero_mul, zero_div, sub_zero] at htail_step
        have hexp_prod :
            Real.exp (-κ * (t - bk)) * (Real.exp (-κ * (bk - tStar)) * δ₀ * r ^ (k + 1)) =
              Real.exp (-κ * (t - tStar)) * δ₀ * r ^ (k + 1) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
          congr 3
          ring
        rw [hexp_prod] at htail_step
        exact htail_step
    intro i t ht
    have hdist_le : G.dist i i₁ ≤ γ := hG.dist_le_diam i i₁
    have ht_k : t ∈ Set.Icc (tStar + (2 * (G.dist i i₁ : ℝ) + 1) * τ) Tend := by
      refine ⟨?_, ht.2⟩
      have hk_le : (G.dist i i₁ : ℝ) ≤ (γ : ℝ) := Nat.cast_le.mpr hdist_le
      nlinarith [ht.1]
    have hi := hind (G.dist i i₁) hdist_le i rfl t ht_k
    have hexp_tail : Eexp ≤ Real.exp (-κ * (t - tStar)) := by
      dsimp only [Eexp, Tend] at ht ⊢
      rw [Real.exp_le_exp]
      have ht_sub : t - tStar ≤ 2 * ((γ : ℝ) + 1) * τ := by linarith [ht.2]
      nlinarith
    have hpow_mono : r ^ γ ≤ r ^ G.dist i i₁ :=
      pow_le_pow_of_le_one hr_nn hr_le1 hdist_le
    have hmono1 : Eexp * δ₀ * r ^ γ ≤ Real.exp (-κ * (t - tStar)) * δ₀ * r ^ γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_tail hδ₀_nn)
        (pow_nonneg hr_nn γ)
    have hmono2 : Real.exp (-κ * (t - tStar)) * δ₀ * r ^ γ ≤
        Real.exp (-κ * (t - tStar)) * δ₀ * r ^ G.dist i i₁ :=
      mul_le_mul_of_nonneg_left hpow_mono (mul_nonneg (Real.exp_pos _).le hδ₀_nn)
    have hgam_eq :
        Eexp * δ₀ * r ^ γ = (velContractGamma G Ω κ τMat dInf D / 2) * D := by
      rw [velContractGamma_def]
      dsimp only [Eexp, δ₀, r, σ, D, γ, τ]
      rw [pow_succ', mul_pow]
      ring
    linarith

/-- One-block velocity contraction on a strongly connected digraph: for `2 ≤ N`, `0 < κ`, a
Kuramoto delay matrix `τMat`, `0 ≤ dInf`, `dInf + velBound Ω κ * maxDelay τMat < π / 2`, and
`2 * maxDelay τMat < tStar` with `phaseDiam θ t ≤ dInf` on `[tStar, ∞)`, every oscillator velocity
`kuramotoVel θ i t` lies in `[m₀ + (Γ / 2) * (M₀ - m₀), M₀ - (Γ / 2) * (M₀ - m₀)]` throughout
`[tStar + (2 * G.diam + 1) * maxDelay τMat, tStar + 2 * (G.diam + 1) * maxDelay τMat]`. -/
theorem repaired_lemma32 {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : 2 * maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf)
    (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (tStar + (2 * (G.diam : ℝ) + 1) * maxDelay τMat)
      (tStar + 2 * ((G.diam : ℝ) + 1) * maxDelay τMat)) :
    let M₀ := blockMaxVel G τMat θ tStar 0
    let m₀ := blockMinVel G τMat θ tStar 0
    let Γ := velContractGamma G Ω κ τMat dInf (M₀ - m₀)
    kuramotoVel θ i t ∈ Set.Icc (m₀ + (Γ / 2) * (M₀ - m₀)) (M₀ - (Γ / 2) * (M₀ - m₀)) := by
  intro M₀ m₀ Γ
  have hτ_pos : 0 < maxDelay τMat := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have htStar_gt : maxDelay τMat < tStar := by linarith
  have hmM : m₀ ≤ M₀ := blockMinVel_le_blockMaxVel (by omega) hτ.1 hsol htStar_gt 0
  have htrap : ∀ j : Fin N, ∀ s ≥ tStar - tauOut G τMat j,
      kuramotoVel θ j s ∈ Set.Icc m₀ M₀ :=
    fun j s hs ↦ vel_mem_Icc_of_lemma31 hτ.1 hsol hκ.le hdInf hdelay htStar_gt hphase j hs
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨L_min, s_min, hs_min_mem, hs_min_eq⟩ :=
    exists_eq_windowMinVel hτ.1 hsol htStar_gt (tauOut_nonneg G hτ.1) (tauOut_le_maxDelay G hτ.1)
  obtain ⟨L_max, s_max, hs_max_mem, hs_max_eq⟩ :=
    exists_eq_windowMaxVel hτ.1 hsol htStar_gt (tauOut_nonneg G hτ.1) (tauOut_le_maxDelay G hτ.1)
  have hup := signed_contract_block hN hG Ω hκ hτ hsol hdInf hdelay htStar hphase
    (Or.inl rfl) hmM
    (fun j s hs ↦ by simpa only [one_mul] using (htrap j s hs).2)
    ⟨L_min, s_min, hs_min_mem, by
      rw [one_mul, hs_min_eq, ← blockMinVel_zero G τMat θ tStar]⟩
    i t ht
  have hlo := signed_contract_block hN hG Ω hκ hτ hsol hdInf hdelay htStar hphase
    (Or.inr rfl) (neg_le_neg hmM)
    (fun j s hs ↦ by
      simpa only [neg_mul, one_mul, neg_le_neg_iff] using (htrap j s hs).1)
    ⟨L_max, s_max, hs_max_mem, by
      rw [neg_mul, one_mul, hs_max_eq, ← blockMaxVel_zero G τMat θ tStar]⟩
    i t ht
  simp only [one_mul, neg_mul, sub_neg_eq_add] at hup hlo
  have hdiff_eq : -m₀ + M₀ = M₀ - m₀ := by ring
  rw [hdiff_eq] at hlo
  exact ⟨by linarith, hup⟩

private lemma blockDiam_succ_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar : ℝ}
    (hdInf : 0 ≤ dInf) (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (htStar : 2 * maxDelay τMat < tStar) (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) :
    let Dn := blockMaxVel G τMat θ tStar n - blockMinVel G τMat θ tStar n
    blockMaxVel G τMat θ tStar (n + 1) - blockMinVel G τMat θ tStar (n + 1) ≤
      (1 - velContractGamma G Ω κ τMat dInf Dn) * Dn := by
  intro Dn
  let τ := maxDelay τMat
  let γ := G.diam
  let Tn := tStar + 2 * ((γ : ℝ) + 1) * (n : ℝ) * τ
  let Tn1 := tStar + 2 * ((γ : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * τ
  have hτ_pos : 0 < τ := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have hTn_ge : tStar ≤ Tn := blockEndTime_ge G hτ.1 tStar n
  have hTn_gt2 : 2 * τ < Tn := lt_of_lt_of_le htStar hTn_ge
  have hTn1_gt : τ < Tn1 := by
    have : tStar ≤ Tn1 := blockEndTime_ge G hτ.1 tStar (n + 1)
    linarith
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i_max, s_max, hs_max_mem, hs_max_eq⟩ :=
    exists_eq_windowMaxVel hτ.1 hsol hTn1_gt (tauOut_nonneg G hτ.1) (tauOut_le_maxDelay G hτ.1)
  obtain ⟨i_min, s_min, hs_min_mem, hs_min_eq⟩ :=
    exists_eq_windowMinVel hτ.1 hsol hTn1_gt (tauOut_nonneg G hτ.1) (tauOut_le_maxDelay G hτ.1)
  have hmem_Icc : ∀ j : Fin N, ∀ s ∈ Set.Icc (Tn1 - tauOut G τMat j) Tn1,
      s ∈ Set.Icc (Tn + (2 * (γ : ℝ) + 1) * τ) (Tn + 2 * ((γ : ℝ) + 1) * τ) := by
    intro j s hs
    have hTn1_eq : Tn1 = Tn + 2 * ((γ : ℝ) + 1) * τ := by
      dsimp only [Tn1, Tn]
      push_cast
      ring
    have hleft : Tn + (2 * (γ : ℝ) + 1) * τ ≤ s := by
      have h1 : Tn1 - tauOut G τMat j ≤ s := hs.1
      have h2 : tauOut G τMat j ≤ τ := tauOut_le_maxDelay G hτ.1 j
      rw [hTn1_eq] at h1
      linarith
    exact ⟨hleft, hs.2.trans_eq hTn1_eq⟩
  have hmax_c := repaired_lemma32 hN hG Ω hκ hτ hsol hdInf hdelay hTn_gt2
    (fun t ht ↦ hphase t (hTn_ge.trans ht)) i_max (hmem_Icc i_max s_max hs_max_mem)
  have hmin_c := repaired_lemma32 hN hG Ω hκ hτ hsol hdInf hdelay hTn_gt2
    (fun t ht ↦ hphase t (hTn_ge.trans ht)) i_min (hmem_Icc i_min s_min hs_min_mem)
  have hM0_eq : blockMaxVel G τMat θ Tn 0 = blockMaxVel G τMat θ tStar n := by
    rw [blockMaxVel_zero, blockMaxVel_def]
  have hm0_eq : blockMinVel G τMat θ Tn 0 = blockMinVel G τMat θ tStar n := by
    rw [blockMinVel_zero, blockMinVel_def]
  dsimp only at hmax_c hmin_c
  rw [hM0_eq, hm0_eq] at hmax_c hmin_c
  have hMn1 : blockMaxVel G τMat θ tStar (n + 1) = kuramotoVel θ i_max s_max := by
    rw [blockMaxVel_def, ← hs_max_eq]
  have hmn1 : blockMinVel G τMat θ tStar (n + 1) = kuramotoVel θ i_min s_min := by
    rw [blockMinVel_def, ← hs_min_eq]
  rw [hMn1, hmn1]
  have h1 := hmax_c.2
  have h2 := hmin_c.1
  dsimp only [Dn]
  linarith

/-- Asymptotic complete frequency synchronization on a strongly connected digraph: for `2 ≤ N`,
`G.IsStronglyConnected`, positive coupling `κ > 0`, and a Kuramoto delay matrix `τMat`, under the
small-delay and large-coupling phase-confinement regime, every global classical Kuramoto solution
achieves `IsCompleteFreqSync (kuramotoVel θ)`. -/
theorem theorem_main2 {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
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
    IsCompleteFreqSync (kuramotoVel θ) := by
  obtain ⟨tStar, htStar_max, hphase⟩ := diam_phase_small hN hG Ω hκ hτ.1 hsol
    hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  have hτ_pos : 0 < maxDelay τMat := maxDelay_pos_of_isStronglyConnected hN hG hτ
  have htStar_2tau : 2 * maxDelay τMat < tStar :=
    lt_of_le_of_lt (le_max_right 1 (2 * maxDelay τMat)) htStar_max
  have htStar_tau : maxDelay τMat < tStar := by linarith
  let DSeq : ℕ → ℝ := fun n ↦
    blockMaxVel G τMat θ tStar n - blockMinVel G τMat θ tStar n
  have hD_nn : ∀ n : ℕ, 0 ≤ DSeq n := fun n ↦
    sub_nonneg.mpr (blockMinVel_le_blockMaxVel (by omega) hτ.1 hsol htStar_tau n)
  have hD_step : ∀ n : ℕ, DSeq (n + 1) ≤ (1 - velContractGamma G Ω κ τMat dInf (DSeq n)) * DSeq n :=
    fun n ↦ blockDiam_succ_le hN hG Ω hκ hτ hsol hdInf_pos.le hdelay htStar_2tau hphase n
  have hD_anti : Antitone DSeq := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hgam_nn : 0 ≤ velContractGamma G Ω κ τMat dInf (DSeq n) := by
      rcases eq_or_lt_of_le (hD_nn n) with h0 | hpos
      · rw [← h0]
        exact (velContractGamma_zero G Ω hτ.1 dInf).ge
      · exact (velContractGamma_pos hN hG Ω hκ hτ hdInf_pos.le hdelay hpos).le
    have h1_le : 1 - velContractGamma G Ω κ τMat dInf (DSeq n) ≤ 1 := by linarith
    calc
      DSeq (n + 1) ≤ (1 - velContractGamma G Ω κ τMat dInf (DSeq n)) * DSeq n := hD_step n
      _ ≤ 1 * DSeq n := mul_le_mul_of_nonneg_right h1_le (hD_nn n)
      _ = DSeq n := one_mul _
  have hD_bdd : BddBelow (Set.range DSeq) := ⟨0, forall_mem_range.2 hD_nn⟩
  let Dlim : ℝ := sInf (Set.range DSeq)
  have hD_tend : Tendsto DSeq atTop (𝓝 Dlim) :=
    tendsto_atTop_isGLB hD_anti (isGLB_csInf (Set.range_nonempty DSeq) hD_bdd)
  have hDlim_nn : 0 ≤ Dlim := le_csInf (Set.range_nonempty DSeq) (forall_mem_range.2 hD_nn)
  have hDlim_zero : Dlim = 0 := by
    by_contra hne
    have hDlim_pos : 0 < Dlim := lt_of_le_of_ne hDlim_nn (Ne.symm hne)
    have hgam_pos : 0 < velContractGamma G Ω κ τMat dInf Dlim :=
      velContractGamma_pos hN hG Ω hκ hτ hdInf_pos.le hdelay hDlim_pos
    have hshift : Tendsto (fun n : ℕ ↦ DSeq (n + 1)) atTop (𝓝 Dlim) :=
      hD_tend.comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n : ℕ ↦
        (1 - velContractGamma G Ω κ τMat dInf (DSeq n)) * DSeq n) atTop
        (𝓝 ((1 - velContractGamma G Ω κ τMat dInf Dlim) * Dlim)) :=
      (tendsto_const_nhds.sub
        ((continuous_velContractGamma G Ω κ τMat dInf).continuousAt.tendsto.comp hD_tend)).mul
        hD_tend
    have hlim_le : Dlim ≤ (1 - velContractGamma G Ω κ τMat dInf Dlim) * Dlim :=
      le_of_tendsto_of_tendsto hshift hrhs (Eventually.of_forall hD_step)
    nlinarith
  rw [hDlim_zero] at hD_tend
  rw [isCompleteFreqSync_iff_tendsto_abs_sub]
  intro i j
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hD_tend ε hε
  let T₀ : ℝ := tStar + 2 * ((G.diam : ℝ) + 1) * (N₀ : ℝ) * maxDelay τMat
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hti : T₀ - tauOut G τMat i ≤ t := by
    linarith [tauOut_nonneg G hτ.1 i]
  have htj : T₀ - tauOut G τMat j ≤ t := by
    linarith [tauOut_nonneg G hτ.1 j]
  have hi :=
    vel_mem_Icc_of_remark32 hτ.1 hsol hκ.le hdInf_pos.le hdelay htStar_tau hphase N₀ i hti
  have hj :=
    vel_mem_Icc_of_remark32 hτ.1 hsol hκ.le hdInf_pos.le hdelay htStar_tau hphase N₀ j htj
  have habs_le : |kuramotoVel θ i t - kuramotoVel θ j t| ≤ DSeq N₀ := by
    dsimp only [DSeq]
    exact abs_sub_le_iff.mpr ⟨by linarith [hi.2, hj.1], by linarith [hj.2, hi.1]⟩
  have hD_lt : DSeq N₀ < ε := by
    have hd := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn N₀)] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact habs_le.trans_lt hD_lt

end Papers.arxiv_2406_01703
