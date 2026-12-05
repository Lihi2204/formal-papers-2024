module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic
   Communications", arXiv:2409.17985 (v1), https://arxiv.org/abs/2409.17985. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semantic Communication System Model, Constraints, and Utilities

This module formalizes the system model, computing and bandwidth constraints, semantic reasoning
interventions, and transmitter/receiver utility functions from Sections II and III of
`arXiv:2409.17985v1` (*Hypergame Theory for Decentralized Resource Allocation in Multi-user
Semantic Communications* by Christo Kurisummoottil Thomas and Walid Saad).

## Main declarations

- `Papers.arxiv_2409_17985.SemanticNetwork`: mathematical carrier recording the finite
  transmitter, receiver, semantic concept, bit-allocation, and decoded-symbol index spaces
  together with relevance weights, cycle demands, channel distributions, capacities, and penalties.
- `Papers.arxiv_2409_17985.SemanticNetwork.StandingAssumptions`: full standing positivity,
  simplex-weight, and resource-hierarchy assumptions from Sections II–III.
- `Papers.arxiv_2409_17985.SemanticNetwork.IsTxFeasible` and
  `Papers.arxiv_2409_17985.SemanticNetwork.IsRxFeasible`: bandwidth and local/CC compute
  strategy constraints.
- `Papers.arxiv_2409_17985.SemanticNetwork.txUtility`,
  `Papers.arxiv_2409_17985.SemanticNetwork.reconError`,
  `Papers.arxiv_2409_17985.SemanticNetwork.reasoningDelay`, and
  `Papers.arxiv_2409_17985.SemanticNetwork.rxUtility`: TX utility, semantic concept
  reconstruction error, CC/local reasoning delay, and inverse-QoTE RX utility.
- `Papers.arxiv_2409_17985.SemanticNetwork.txUtility_eq_linear_add_surprise`: proves that
  the TX utility is linear in the TX mixed strategy and that the semantic surprise term is
  independent of the TX strategy.
- `Papers.arxiv_2409_17985.exampleNetwork_standingAssumptions`: intended-domain non-vacuity
  witness on a concrete 2-TX, 2-RX, 2-concept network.

## Source correspondence

- `main.tex:347-354` (`eq_interventions`): `IsOptimalIntervention`, `exists_isOptimalIntervention`.
- `main.tex:359-371` (`Assumption 1`, `assumption_2`): `linkRate`, `SemanticNetwork`,
  `StandingAssumptions`.
- `main.tex:388-408` (`eq_RX_strategy`): `txExpectedBits`, `IsTxFeasible`, `IsRxFeasible`.
- `main.tex:414-422` (`eq_TX_utility`): `semanticSurprise`, `txUtility`,
  `txUtility_eq_linear_add_surprise`.
- `main.tex:430-462` (`eq_recon_error`, `eq_utility_delay`, `eq_QoTE`): `reconError`,
  `gaussianMinDistortion`, `reasoningDelay`, `rxUtility`.
-/

public section

namespace Papers.arxiv_2409_17985

open Finset Convexity

section Elementary

/-- Wireless link rate $R_j(|h_j|) = B \log_2(1 + \frac{|h_j| P_j}{N_0 B})$ between RX $j$
and the cloud computing (CC) server. -/
noncomputable def linkRate (B P N₀ h : ℝ) : ℝ :=
  B * Real.logb 2 (1 + |h| * P / (N₀ * B))

/-- Definitional formula for `linkRate`. -/
theorem linkRate_def (B P N₀ h : ℝ) :
    linkRate B P N₀ h = B * Real.logb 2 (1 + |h| * P / (N₀ * B)) := by
  rfl

/-- `linkRate` is nonnegative when bandwidth, power, and noise spectral density are positive. -/
theorem linkRate_nonneg {B P N₀ : ℝ} (hB : 0 < B) (hP : 0 ≤ P) (hN₀ : 0 < N₀) (h : ℝ) :
    0 ≤ linkRate B P N₀ h := by
  rw [linkRate_def]
  refine mul_nonneg hB.le (Real.logb_nonneg (by norm_num) ?_)
  have hden : 0 < N₀ * B := mul_pos hN₀ hB
  have hnum : 0 ≤ |h| * P := mul_nonneg (abs_nonneg h) hP
  linarith [div_nonneg hnum hden.le]

/-- `linkRate` is strictly positive whenever `h ≠ 0` and `B, P, N₀ > 0`. -/
theorem linkRate_pos {B P N₀ h : ℝ} (hB : 0 < B) (hP : 0 < P) (hN₀ : 0 < N₀) (hh : h ≠ 0) :
    0 < linkRate B P N₀ h := by
  rw [linkRate_def]
  refine mul_pos hB (Real.logb_pos (by norm_num) ?_)
  have hden : 0 < N₀ * B := mul_pos hN₀ hB
  have hnum : 0 < |h| * P := mul_pos (abs_pos.mpr hh) hP
  linarith [div_pos hnum hden]

/-- Gaussian minimum rate-distortion function $\sigma^2 2^{-2 w a / T}$ from `main.tex:445`. -/
noncomputable def gaussianMinDistortion (σ w a T : ℝ) : ℝ :=
  σ ^ 2 * (2 : ℝ) ^ (-2 * (w * a) / T)

/-- Definitional formula for `gaussianMinDistortion`. -/
theorem gaussianMinDistortion_def (σ w a T : ℝ) :
    gaussianMinDistortion σ w a T = σ ^ 2 * (2 : ℝ) ^ (-2 * (w * a) / T) := by
  rfl

/-- `gaussianMinDistortion` is nonnegative. -/
theorem gaussianMinDistortion_nonneg (σ w a T : ℝ) :
    0 ≤ gaussianMinDistortion σ w a T := by
  rw [gaussianMinDistortion_def]
  positivity

/-- Optimal causal intervention posterior maximizer `argmax` over candidate concept values
(Equation (1), `main.tex:349`). -/
def IsOptimalIntervention {ιC₀ : Type*} (postProb : ιC₀ → ℝ) (cStar : ιC₀) : Prop :=
  ∀ c₀ : ιC₀, postProb c₀ ≤ postProb cStar

/-- Characterization of `IsOptimalIntervention`. -/
@[simp, grind =]
theorem isOptimalIntervention_iff {ιC₀ : Type*} {postProb : ιC₀ → ℝ} {cStar : ιC₀} :
    IsOptimalIntervention postProb cStar ↔ ∀ c₀ : ιC₀, postProb c₀ ≤ postProb cStar := by
  rfl

/-- Every nonempty finite intervention candidate space admits an optimal intervention maximizer. -/
theorem exists_isOptimalIntervention {ιC₀ : Type*} [Finite ιC₀] [Nonempty ιC₀]
    (postProb : ιC₀ → ℝ) : ∃ cStar : ιC₀, IsOptimalIntervention postProb cStar := by
  have := Fintype.ofFinite ιC₀
  obtain ⟨cStar, _, hcStar⟩ := Finset.exists_max_image Finset.univ postProb Finset.univ_nonempty
  exact ⟨cStar, fun c₀ ↦ hcStar c₀ (Finset.mem_univ c₀)⟩

end Elementary

/-- Mathematical carrier for a multi-user semantic communication Stackelberg network with TXs
`ιK`, RXs `ιJ`, semantic concepts `ιD` per TX, TX bit-allocation actions `ιA`, and decoded
concept values `ιC`. -/
structure SemanticNetwork (ιK ιJ ιD ιA ιC : Type*) where
  /-- Semantic relevance weights $w_{kr}^{(j)} \in [0, 1]$. -/
  relevance : ιK → ιJ → ιD → ℝ
  /-- Computing cycles $F_{kr}^{(j)}$ required for reasoning concept $c_{kr}$ at RX $j$. -/
  cycles : ιK → ιJ → ιD → ℝ
  /-- Local computing capacity $F_j^{\mathrm{max}}$ (cycles/s) at RX $j$. -/
  localCap : ιJ → ℝ
  /-- Shared cloud computing (CC) capacity $F_0^{\mathrm{max}}$ (cycles/s). -/
  ccCap : ℝ
  /-- CC computing cycles/s $d_j$ reserved for RX $j$. -/
  ccReserved : ιJ → ℝ
  /-- System bandwidth $B$. -/
  bandwidth : ℝ
  /-- Fixed CC-link transmit power $P_j$ for RX $j$. -/
  rxPower : ιJ → ℝ
  /-- Noise power spectral density $N_0$. -/
  noisePSD : ℝ
  /-- Channel variance parameter $\sigma^2$ (with scale $\sigma > 0$). -/
  channelScale : ℝ
  /-- Symbol/frame normalization period $T$. -/
  symbolPeriod : ℝ
  /-- Penalty $P_e$ applied when data is dropped. -/
  dropPenalty : ℝ
  /-- Penalty $P_q$ for reasoning deadline failure. -/
  failPenalty : ℝ
  /-- Reasoning deadline $\tau^{\mathrm{max}}$. -/
  delayMax : ℝ
  /-- TX tradeoff weight $\alpha_1$ for bit count. -/
  alpha1 : ℝ
  /-- TX tradeoff weight $\alpha_2$ for semantic surprise. -/
  alpha2 : ℝ
  /-- Physical bit allocation $a_{l,kr}$ associated with each TX action in `ιA`. -/
  txBits : ιA → ℝ
  /-- Channel conditional probability distribution $p(\widehat{c}_{kr}^{(j)} \mid c_{kr})$. -/
  channelDist : ιK → ιJ → ιD → StdSimplex ℝ ιC
  /-- Realized channel likelihood $p(\widehat{c}_{kr}^{(j)} \mid c_{kr}^{(j)})$. -/
  channelLik : ιK → ιJ → ιD → ℝ
  /-- Expected per-mode concept reconstruction distortion $\mathbb{E}_p[|c - \widehat{c}|^2]$
  for modes $0$ (communication), $1$ (local reasoning), and $2$ (CC reasoning). -/
  modeError : Fin 3 → ιK → ιJ → ιD → ℝ

namespace SemanticNetwork

variable {ιK ιJ ιD ιA ιC : Type*}

/-- Standing positivity, normalization, and hierarchy assumptions from Sections II–III of the
paper for a `SemanticNetwork`. -/
def StandingAssumptions [Fintype ιK] [Fintype ιJ] (net : SemanticNetwork ιK ιJ ιD ιA ιC) : Prop :=
  Nonempty ιK ∧ Nonempty ιJ ∧ Nonempty ιD ∧ Nonempty ιA ∧ Nonempty ιC ∧
  Fintype.card ιK = Fintype.card ιJ ∧
  (∀ k j r, 0 ≤ net.relevance k j r ∧ net.relevance k j r ≤ 1) ∧
  (∀ k j r, 0 < net.cycles k j r) ∧
  (∀ j, 0 < net.localCap j) ∧
  (∀ j, net.localCap j < net.ccCap) ∧
  (∀ j, 0 < net.ccReserved j) ∧
  (∑ j : ιJ, net.ccReserved j ≤ net.ccCap) ∧
  0 < net.bandwidth ∧
  (∀ j, 0 < net.rxPower j) ∧
  0 < net.noisePSD ∧
  0 < net.channelScale ∧
  0 < net.symbolPeriod ∧
  0 < net.dropPenalty ∧
  0 < net.failPenalty ∧
  0 < net.delayMax ∧
  0 ≤ net.alpha1 ∧ 0 ≤ net.alpha2 ∧ net.alpha1 + net.alpha2 = 1 ∧
  (∀ a, 0 ≤ net.txBits a) ∧
  (∀ k j r, 0 ≤ net.channelLik k j r ∧ net.channelLik k j r ≤ 1) ∧
  (∀ d k j r, 0 ≤ net.modeError d k j r)

/-- Unfolding characterization of `StandingAssumptions`. -/
theorem standingAssumptions_iff [Fintype ιK] [Fintype ιJ]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) :
    net.StandingAssumptions ↔
      Nonempty ιK ∧ Nonempty ιJ ∧ Nonempty ιD ∧ Nonempty ιA ∧ Nonempty ιC ∧
      Fintype.card ιK = Fintype.card ιJ ∧
      (∀ k j r, 0 ≤ net.relevance k j r ∧ net.relevance k j r ≤ 1) ∧
      (∀ k j r, 0 < net.cycles k j r) ∧
      (∀ j, 0 < net.localCap j) ∧
      (∀ j, net.localCap j < net.ccCap) ∧
      (∀ j, 0 < net.ccReserved j) ∧
      (∑ j : ιJ, net.ccReserved j ≤ net.ccCap) ∧
      0 < net.bandwidth ∧
      (∀ j, 0 < net.rxPower j) ∧
      0 < net.noisePSD ∧
      0 < net.channelScale ∧
      0 < net.symbolPeriod ∧
      0 < net.dropPenalty ∧
      0 < net.failPenalty ∧
      0 < net.delayMax ∧
      0 ≤ net.alpha1 ∧ 0 ≤ net.alpha2 ∧ net.alpha1 + net.alpha2 = 1 ∧
      (∀ a, 0 ≤ net.txBits a) ∧
      (∀ k j r, 0 ≤ net.channelLik k j r ∧ net.channelLik k j r ≤ 1) ∧
      (∀ d k j r, 0 ≤ net.modeError d k j r) := by
  rfl

/-- Expected physical bits allocated by TX `k` to concept `r` under mixed strategy `πl`. -/
def txExpectedBits [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (k : ιK) (r : ιD) : ℝ :=
  ∑ a : ιA, (πl k r).weights a * net.txBits a

/-- Definitional formula for `txExpectedBits`. -/
theorem txExpectedBits_def [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (k : ιK) (r : ιD) :
    net.txExpectedBits πl k r = ∑ a : ιA, (πl k r).weights a * net.txBits a := by
  rfl

/-- `txExpectedBits` is nonnegative when `txBits` are nonnegative. -/
theorem txExpectedBits_nonneg [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (hbits : ∀ a, 0 ≤ net.txBits a) (πl : ιK → ιD → StdSimplex ℝ ιA) (k : ιK) (r : ιD) :
    0 ≤ net.txExpectedBits πl k r := by
  rw [txExpectedBits_def]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ((πl k r).nonneg a) (hbits a)

/-- Total weighted network bit load across all TXs and concepts (`main.tex:393`). -/
noncomputable def networkWeightedBits [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) : ℝ :=
  ∑ k : ιK, ∑ r : ιD,
    ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k j r) * net.txExpectedBits πl k r

/-- Definitional formula for `networkWeightedBits`. -/
theorem networkWeightedBits_def [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) :
    net.networkWeightedBits πl =
      ∑ k : ιK, ∑ r : ιD,
        ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k j r) *
          net.txExpectedBits πl k r := by
  rfl

/-- Feasibility of the TX mixed strategy profile under the shared network bandwidth limit $B$
(`main.tex:393`). -/
def IsTxFeasible [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) : Prop :=
  net.networkWeightedBits πl ≤ net.bandwidth

/-- Characterization of `IsTxFeasible`. -/
@[simp, grind =]
theorem isTxFeasible_iff [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) :
    net.IsTxFeasible πl ↔ net.networkWeightedBits πl ≤ net.bandwidth := by
  rfl

/-- Local computing load at RX `j` (`eq_RX_strategy`, `main.tex:403`). -/
def rxLocalComputeLoad [Fintype ιK] [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (j : ιJ) : ℝ :=
  ∑ k : ιK, (πf j k).weights 1 * ∑ r : ιD, net.cycles k j r

/-- Definitional formula for `rxLocalComputeLoad`. -/
theorem rxLocalComputeLoad_def [Fintype ιK] [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (j : ιJ) :
    net.rxLocalComputeLoad πf j = ∑ k : ιK, (πf j k).weights 1 * ∑ r : ιD, net.cycles k j r := by
  rfl

/-- Total shared CC computing load across all RXs (`eq_RX_strategy`, `main.tex:405`). -/
def rxCcComputeLoad [Fintype ιK] [Fintype ιJ] [Fintype ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ k : ιK, ∑ j : ιJ, (πf j k).weights 2 * ∑ r : ιD, net.cycles k j r

/-- Definitional formula for `rxCcComputeLoad`. -/
theorem rxCcComputeLoad_def [Fintype ιK] [Fintype ιJ] [Fintype ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    net.rxCcComputeLoad πf =
      ∑ k : ιK, ∑ j : ιJ, (πf j k).weights 2 * ∑ r : ιD, net.cycles k j r := by
  rfl

/-- Feasibility of the RX mixed strategy profile under local capacities $F_j^{\mathrm{max}}$
and shared CC capacity $F_0^{\mathrm{max}}$ (`eq_RX_strategy`, `main.tex:401-407`). -/
def IsRxFeasible [Fintype ιK] [Fintype ιJ] [Fintype ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) : Prop :=
  (∀ j : ιJ, net.rxLocalComputeLoad πf j ≤ net.localCap j) ∧
    net.rxCcComputeLoad πf ≤ net.ccCap

/-- Characterization of `IsRxFeasible`. -/
@[simp, grind =]
theorem isRxFeasible_iff [Fintype ιK] [Fintype ιJ] [Fintype ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    net.IsRxFeasible πf ↔
      (∀ j : ιJ, net.rxLocalComputeLoad πf j ≤ net.localCap j) ∧
        net.rxCcComputeLoad πf ≤ net.ccCap := by
  rfl

/-- Expected relevance-weighted channel log-probability
$\mathbb{E}_p[\sum_r w_{kr}^{(j)} \log p(\widehat{c}_{kr}^{(j)} \mid c_{kr})]$ for link `(k, j)`.
-/
noncomputable def expectedChannelLogProb [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (k : ιK) (j : ιJ) : ℝ :=
  ∑ r : ιD, net.relevance k j r *
    ∑ c : ιC, (net.channelDist k j r).weights c * Real.log ((net.channelDist k j r).weights c)

/-- Definitional formula for `expectedChannelLogProb`. -/
theorem expectedChannelLogProb_def [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (k : ιK) (j : ιJ) :
    net.expectedChannelLogProb k j =
      ∑ r : ιD, net.relevance k j r *
        ∑ c : ιC, (net.channelDist k j r).weights c *
          Real.log ((net.channelDist k j r).weights c) := by
  rfl

/-- `expectedChannelLogProb` is nonpositive whenever relevance weights are nonnegative. -/
theorem expectedChannelLogProb_nonpos [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (hw : ∀ k j r, 0 ≤ net.relevance k j r)
    (k : ιK) (j : ιJ) :
    net.expectedChannelLogProb k j ≤ 0 := by
  rw [expectedChannelLogProb_def]
  refine Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw k j r) ?_
  refine Finset.sum_nonpos fun c _ ↦ ?_
  have h0 : 0 ≤ (net.channelDist k j r).weights c := (net.channelDist k j r).nonneg c
  have h1 : (net.channelDist k j r).weights c ≤ 1 := by
    have hsum : ∑ c', (net.channelDist k j r).weights c' = 1 :=
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨net.channelDist k j r, rfl⟩).2
    rw [← hsum]
    exact Finset.single_le_sum (fun c' _ ↦ (net.channelDist k j r).nonneg c') (Finset.mem_univ c)
  by_cases hc0 : (net.channelDist k j r).weights c = 0
  · simp [hc0]
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

/-- Average semantic surprise $V_{l,k}(\{\pi_{f,j}\}_{j \in \mathcal{J}})$ across decodable links
(`main.tex:414`). -/
noncomputable def semanticSurprise [Fintype ιJ] [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) : ℝ :=
  -∑ j : ιJ, (πf j k).weights 0 * net.expectedChannelLogProb k j

/-- Definitional formula for `semanticSurprise`. -/
theorem semanticSurprise_def [Fintype ιJ] [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) :
    net.semanticSurprise πf k =
      -∑ j : ιJ, (πf j k).weights 0 * net.expectedChannelLogProb k j := by
  rfl

/-- `semanticSurprise` is nonnegative under nonnegativity of relevance weights. -/
theorem semanticSurprise_nonneg [Fintype ιJ] [Fintype ιD] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (hw : ∀ k j r, 0 ≤ net.relevance k j r)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) :
    0 ≤ net.semanticSurprise πf k := by
  rw [semanticSurprise_def, neg_nonneg]
  exact Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos ((πf j k).nonneg 0) (net.expectedChannelLogProb_nonpos hw k j)

/-- TX $k$'s average transmitted weighted bits across RXs under mixed strategy `πl`. -/
noncomputable def txAvgWeightedBits [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) (k : ιK) : ℝ :=
  (Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, ∑ r : ιD, net.relevance k j r * net.txExpectedBits πl k r

/-- Definitional formula for `txAvgWeightedBits`. -/
theorem txAvgWeightedBits_def [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA) (k : ιK) :
    net.txAvgWeightedBits πl k =
      (Fintype.card ιJ : ℝ)⁻¹ *
        ∑ j : ιJ, ∑ r : ιD, net.relevance k j r * net.txExpectedBits πl k r := by
  rfl

/-- TX $k$'s utility function $u_{l,k}$ (`eq_TX_utility`, `main.tex:416-420`), which TX $k$ aims to
minimize. -/
noncomputable def txUtility [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) : ℝ :=
  net.alpha1 * net.txAvgWeightedBits πl k + net.alpha2 * net.semanticSurprise πf k

/-- Definitional formula for `txUtility`. -/
theorem txUtility_def [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) :
    net.txUtility πl πf k =
      net.alpha1 * net.txAvgWeightedBits πl k + net.alpha2 * net.semanticSurprise πf k := by
  rfl

/-- `txUtility` decomposes as a linear functional of TX `k`'s mixed strategy plus an RX-only
semantic surprise term independent of `πl`. -/
theorem txUtility_eq_linear_add_surprise [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) :
    net.txUtility πl πf k =
      (∑ r : ιD, ∑ a : ιA,
        (net.alpha1 * (Fintype.card ιJ : ℝ)⁻¹ * (∑ j : ιJ, net.relevance k j r) *
          net.txBits a) * (πl k r).weights a) +
        net.alpha2 * net.semanticSurprise πf k := by
  rw [txUtility_def, txAvgWeightedBits_def]
  congr 1
  simp only [txExpectedBits_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Semantic concept reconstruction quality (error)
$E(\mathcal{C}_k^{(j)}, \widehat{\mathcal{C}}_k^{(j)})$ for the link from TX `k` to RX `j`
(`eq_recon_error`, `main.tex:430-435`). -/
def reconError [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) : ℝ :=
  (πf j k).weights 0 * (∑ r : ιD, net.relevance k j r * net.modeError 0 k j r) +
    (πf j k).weights 1 * (∑ r : ιD, net.relevance k j r * net.modeError 1 k j r) +
    (πf j k).weights 2 * (∑ r : ιD, net.relevance k j r * net.modeError 2 k j r) +
    (πf j k).weights 3 * (∑ r : ιD, net.relevance k j r * net.dropPenalty)

/-- Definitional formula for `reconError`. -/
theorem reconError_def [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    net.reconError πf k j =
      (πf j k).weights 0 * (∑ r : ιD, net.relevance k j r * net.modeError 0 k j r) +
        (πf j k).weights 1 * (∑ r : ιD, net.relevance k j r * net.modeError 1 k j r) +
        (πf j k).weights 2 * (∑ r : ιD, net.relevance k j r * net.modeError 2 k j r) +
        (πf j k).weights 3 * (∑ r : ιD, net.relevance k j r * net.dropPenalty) := by
  rfl

/-- `reconError` is nonnegative under standing nonnegativity assumptions. -/
theorem reconError_nonneg [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (hw : ∀ k j r, 0 ≤ net.relevance k j r) (herr : ∀ d k j r, 0 ≤ net.modeError d k j r)
    (hPe : 0 ≤ net.dropPenalty) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    0 ≤ net.reconError πf k j := by
  rw [reconError_def]
  have h0 : 0 ≤ ∑ r : ιD, net.relevance k j r * net.modeError 0 k j r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw k j r) (herr 0 k j r)
  have h1 : 0 ≤ ∑ r : ιD, net.relevance k j r * net.modeError 1 k j r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw k j r) (herr 1 k j r)
  have h2 : 0 ≤ ∑ r : ιD, net.relevance k j r * net.modeError 2 k j r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw k j r) (herr 2 k j r)
  have h3 : 0 ≤ ∑ r : ιD, net.relevance k j r * net.dropPenalty :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw k j r) hPe
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg ((πf j k).nonneg 0) h0) (mul_nonneg ((πf j k).nonneg 1) h1))
      (mul_nonneg ((πf j k).nonneg 2) h2))
    (mul_nonneg ((πf j k).nonneg 3) h3)

/-- Average reasoning computation delay $\tau_{kj}$ at RX `j` for link from TX `k` as a function
of CC channel coefficient `h` (`eq_utility_delay`, `main.tex:438-443`). -/
noncomputable def reasoningDelay [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) (h : ℝ) : ℝ :=
  ∑ r : ιD,
    net.channelLik k j r * (πf j k).weights 1 * (net.cycles k j r / net.localCap j) +
  ∑ r : ιD,
    net.channelLik k j r * (πf j k).weights 2 *
      (net.relevance k j r * net.txExpectedBits πl k r /
        linkRate net.bandwidth (net.rxPower j) net.noisePSD h +
      net.cycles k j r / net.ccReserved j)

/-- Definitional formula for `reasoningDelay`. -/
theorem reasoningDelay_def [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) (h : ℝ) :
    net.reasoningDelay πl πf k j h =
      (∑ r : ιD,
        net.channelLik k j r * (πf j k).weights 1 * (net.cycles k j r / net.localCap j)) +
      (∑ r : ιD,
        net.channelLik k j r * (πf j k).weights 2 *
          (net.relevance k j r * net.txExpectedBits πl k r /
            linkRate net.bandwidth (net.rxPower j) net.noisePSD h +
          net.cycles k j r / net.ccReserved j)) := by
  rfl

/-- Inverse-QoTE RX utility function $u_{f,j}$ given link success probabilities
$P(\tau_{kj} \le \tau^{\mathrm{max}})$ (`eq_QoTE`, `main.tex:456-461`). -/
def rxUtility [Fintype ιK] [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (succProb : ιK → ιJ → ℝ) (j : ιJ) : ℝ :=
  ∑ k : ιK,
    (succProb k j * net.reconError πf k j + (1 - succProb k j) * net.failPenalty)

/-- Definitional formula for `rxUtility`. -/
theorem rxUtility_def [Fintype ιK] [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (succProb : ιK → ιJ → ℝ) (j : ιJ) :
    net.rxUtility πf succProb j =
      ∑ k : ιK,
        (succProb k j * net.reconError πf k j + (1 - succProb k j) * net.failPenalty) := by
  rfl

/-- `rxUtility` is nonnegative whenever `succProb k j ∈ [0, 1]` and standing nonnegativity holds.
-/
theorem rxUtility_nonneg [Fintype ιK] [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (hw : ∀ k j r, 0 ≤ net.relevance k j r) (herr : ∀ d k j r, 0 ≤ net.modeError d k j r)
    (hPe : 0 ≤ net.dropPenalty) (hPq : 0 ≤ net.failPenalty)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) {succProb : ιK → ιJ → ℝ} {j : ιJ}
    (hs0 : ∀ k, 0 ≤ succProb k j) (hs1 : ∀ k, succProb k j ≤ 1) :
    0 ≤ net.rxUtility πf succProb j := by
  rw [rxUtility_def]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (hs0 k) (net.reconError_nonneg hw herr hPe πf k j)
  · exact mul_nonneg (sub_nonneg.mpr (hs1 k)) hPq

end SemanticNetwork

section ConcreteWitness

/-- Concrete 2-TX, 2-RX, 2-concept semantic communication network witness (matching the two-TX,
two-RX dimension of Section V in `main.tex:747`). -/
noncomputable def exampleNetwork : SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  relevance := fun k j r ↦ if k = j ∧ r = 0 then (3 / 4 : ℝ) else (1 / 2 : ℝ)
  cycles := fun _ _ _ ↦ 1
  localCap := fun _ ↦ 10
  ccCap := 100
  ccReserved := fun _ ↦ 20
  bandwidth := 10
  rxPower := fun _ ↦ 1
  noisePSD := 1
  channelScale := 1
  symbolPeriod := 1
  dropPenalty := 2
  failPenalty := 3
  delayMax := 10
  alpha1 := 1 / 2
  alpha2 := 1 / 2
  txBits := fun a ↦ (a.val : ℝ) + 1
  channelDist := fun _ _ _ ↦ StdSimplex.barycenter
  channelLik := fun _ _ _ ↦ 1 / 2
  modeError := fun _ _ _ _ ↦ 1

/-- Standing-assumptions non-vacuity witness: `exampleNetwork` satisfies every condition of
`SemanticNetwork.StandingAssumptions` simultaneously, and admits jointly feasible TX and RX
strategies. -/
theorem exampleNetwork_standingAssumptions :
    exampleNetwork.StandingAssumptions ∧
      ∃ (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
        (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
        exampleNetwork.IsTxFeasible πl ∧ exampleNetwork.IsRxFeasible πf := by
  refine ⟨⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k j r
    dsimp [exampleNetwork]
    split_ifs <;> norm_num
  · intro k j r; dsimp [exampleNetwork]; norm_num
  · intro j; dsimp [exampleNetwork]; norm_num
  · intro j; dsimp [exampleNetwork]; norm_num
  · intro j; dsimp [exampleNetwork]; norm_num
  · norm_num [exampleNetwork]
  · dsimp [exampleNetwork]; norm_num
  · intro j; dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · dsimp [exampleNetwork]; norm_num
  · intro a; dsimp [exampleNetwork]; positivity
  · intro k j r; dsimp [exampleNetwork]; norm_num
  · intro d k j r; dsimp [exampleNetwork]; norm_num
  · refine ⟨fun _ _ ↦ StdSimplex.single 0, fun _ _ ↦ StdSimplex.single 0, ?_, ?_⟩
    · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
      dsimp [exampleNetwork, SemanticNetwork.txExpectedBits]
      simp [StdSimplex.weights_single]
      norm_num
    · simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
        SemanticNetwork.rxCcComputeLoad_def]
      dsimp [exampleNetwork]
      simp [StdSimplex.weights_single]

end ConcreteWitness

end Papers.arxiv_2409_17985
