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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2409_17985.Defs
public import Papers.arxiv_2409_17985.ReasoningDelay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproofs of Lemma 2 and Lemma 3 (TX and RX Equilibrium Updates)

This module formalizes concrete standard-Lean-axiom counterexamples and structural disproofs of
Lemma 2 (`eq_Wkj`, `eq_bisection`, and the Appendix A derivative identity `eq_1`) and Lemma 3
(`main.tex:627`, `eq_pi_akj_equi`, `eq_pi_akj_3`) from Section IV-A.1 and Appendices A and C of
`arXiv:2409.17985v1` (*Hypergame Theory for Decentralized Resource Allocation in Multi-user
Semantic Communications* by Christo Kurisummoottil Thomas and Walid Saad).

## Main declarations

- `Papers.arxiv_2409_17985.eqWkjRhs`: RHS of the closed-form TX strategy update `eq_Wkj`.
- `Papers.arxiv_2409_17985.lemma2Network2RX`,
  `Papers.arxiv_2409_17985.lemma2_disproof_j_inconsistency`:
  multi-RX inconsistency refuting `eq_Wkj` for arbitrary `pLik` and `lam`.
- `Papers.arxiv_2409_17985.lemma2Network1RX`,
  `Papers.arxiv_2409_17985.lemma2_disproof_no_nonneg_multiplier_singleRX`,
  `Papers.arxiv_2409_17985.lemma2_disproof_suboptimal_even_arbitrary_lambda`:
  single-RX refutations showing negativity for `0 ≤ lam` and strict suboptimality for any `lam`.
- `Papers.arxiv_2409_17985.lemma2_disproof_universal`,
  `Papers.arxiv_2409_17985.hasDerivAt_txLagrangianLinear`,
  `Papers.arxiv_2409_17985.lemma2_disproof_eq1_appendixA`:
  universal negation of Lemma 2 and exact differentiation refuting Appendix A `eq_1`.
- `Papers.arxiv_2409_17985.thresholdXkjDeriv1`,
  `Papers.arxiv_2409_17985.thresholdXkjDeriv2`,
  `Papers.arxiv_2409_17985.hasDerivAt_thresholdXkj_beta1`,
  `Papers.arxiv_2409_17985.hasDerivAt_thresholdXkj_beta2`:
  verified partial derivatives of `SemanticNetwork.thresholdXkj`.
- `Papers.arxiv_2409_17985.eqPiAkjNum`, `Papers.arxiv_2409_17985.eqPiAkjDenom`,
  `Papers.arxiv_2409_17985.eqPiAkjEquiRhs`: RHS components of `eq_pi_akj_equi`.
- `Papers.arxiv_2409_17985.lemma3Network1D`,
  `Papers.arxiv_2409_17985.lemma3_disproof_1D_nonneg_gamma`,
  `Papers.arxiv_2409_17985.lemma3Network2D`,
  `Papers.arxiv_2409_17985.lemma3_disproof_2D_arbitrary_gamma`,
  `Papers.arxiv_2409_17985.lemma3_disproof_mode0_fixed_suboptimal`:
  refutations of Lemma 3 in one-concept (`0 ≤ γ`) and two-concept (arbitrary `γ`) settings, plus
  strict suboptimality of fixing mode `0`.

## Source correspondence

- `main.tex:614-618`, `main.tex:722`,
  `main.tex:768-773`, `main.tex:786`:
  `eqWkjRhs`, `lemma2_disproof_j_inconsistency`,
  `lemma2_disproof_no_nonneg_multiplier_singleRX`,
  `lemma2_disproof_suboptimal_even_arbitrary_lambda`, `lemma2_disproof_universal`,
  `txLagrangianLinear`, `hasDerivAt_txLagrangianLinear`, `eq1AppendixALhs`,
  `lemma2_disproof_eq1_appendixA`.
- `main.tex:623-633`,
  `main.tex:730`, `main.tex:804-820`:
  `thresholdXkjDeriv1`, `thresholdXkjDeriv2`, `eqPiAkjNum`, `eqPiAkjDenom`, `eqPiAkjEquiRhs`,
  `lemma3_disproof_1D_nonneg_gamma`, `lemma3_disproof_2D_arbitrary_gamma`,
  `lemma3_disproof_mode0_fixed_suboptimal`.

## Formalization Notes

- Lemma 2 (`eq_Wkj`) fails to depend consistently on RX index `j`, yields negative weights for
  all `0 ≤ lam` on valid networks, and assigns weight `(1 / 2) * w₀ > 0` to more expensive bit
  allocations even when `lam` is unconstrained; Appendix A (`eq_1`) differentiates the TX
  Lagrangian as if `V_{l,k}` carried a Gaussian rate-distortion term `2^(-2 E[W]/T)` despite
  `txUtility` being strictly linear in the TX mixed strategy.
- Lemma 3 (`eq_pi_akj_equi`) is singular whenever `w₂ = 0` (or `d = 0` with `β₂₀ = 0`), exceeds
  `1` whenever nonsingular on valid networks with `0 ≤ γ` (and for arbitrary `γ` in the
  two-concept setting), and forces the mode-3 weight in `eq_pi_akj_3` negative; meanwhile fixing
  mode `0` is strictly suboptimal under both the exact Gaussian delay law and the tail bound.
-/

public section

namespace Papers.arxiv_2409_17985

open Finset MeasureTheory ProbabilityTheory Convexity

open scoped NNReal

private lemma simplex_sum_weights {ι : Type*} [Fintype ι] (s : StdSimplex ℝ ι) :
    ∑ i : ι, s.weights i = 1 :=
  (StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨s, rfl⟩).2

private lemma simplex_weight_le_one {ι : Type*} [Finite ι] (s : StdSimplex ℝ ι) (i : ι) :
    s.weights i ≤ 1 := by
  have := Fintype.ofFinite ι
  rw [← simplex_sum_weights s]
  exact Finset.single_le_sum (fun j _ ↦ s.nonneg j) (Finset.mem_univ i)

section Lemma2Disproofs

variable {ιK ιJ ιD ιA ιC : Type*}

/-- Right-hand side of the claimed closed-form TX strategy update formula for mixed strategy
weight `(πl k r).weights a`, evaluated at RX `j`, channel likelihood `pLik`, and multiplier
`lam`. -/
noncomputable def eqWkjRhs [Fintype ιJ] [Fintype ιD] [DecidableEq ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (r : ιD) (a : ιA) (pLik lam : ℝ) : ℝ :=
  (-Real.logb 2 ((net.alpha1 / (Fintype.card ιJ : ℝ) + lam) * net.symbolPeriod /
      (net.alpha2 * net.channelScale ^ 2)) -
    ∑ d ∈ Finset.univ.erase r,
      (πl k d).weights a * (net.relevance k j d * net.txBits a) / net.symbolPeriod -
    Real.logb 2 (pLik * (1 - (πf j k).weights 3))) /
    (2 * (net.relevance k j r * net.txBits a) * net.symbolPeriod⁻¹)

/-- Definitional formula for `eqWkjRhs`. -/
theorem eqWkjRhs_def [Fintype ιJ] [Fintype ιD] [DecidableEq ιD]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (r : ιD) (a : ιA) (pLik lam : ℝ) :
    eqWkjRhs net πl πf k j r a pLik lam =
      (-Real.logb 2 ((net.alpha1 / (Fintype.card ιJ : ℝ) + lam) * net.symbolPeriod /
          (net.alpha2 * net.channelScale ^ 2)) -
        ∑ d ∈ Finset.univ.erase r,
          (πl k d).weights a * (net.relevance k j d * net.txBits a) / net.symbolPeriod -
        Real.logb 2 (pLik * (1 - (πf j k).weights 3))) /
        (2 * (net.relevance k j r * net.txBits a) * net.symbolPeriod⁻¹) := by
  rfl

/-- Concrete 2-TX, 2-RX, 1-concept semantic network with distinct RX relevances `1/2` and `1`
demonstrating cross-RX inconsistency of `eqWkjRhs`. -/
noncomputable def lemma2Network2RX :
    SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2) where
  relevance := fun _ j _ ↦ if j = 0 then (1 / 2 : ℝ) else 1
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

/-- Standing-assumptions and joint feasibility witness for `lemma2Network2RX`. -/
theorem lemma2Network2RX_standingAssumptions :
    lemma2Network2RX.StandingAssumptions ∧
      ∃ (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
        (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
        lemma2Network2RX.IsTxFeasible πl ∧ lemma2Network2RX.IsRxFeasible πf := by
  constructor
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; dsimp [lemma2Network2RX]
    all_goals first | (split_ifs <;> norm_num) | positivity | norm_num [Fin.sum_univ_two]
  · refine ⟨fun _ _ ↦ StdSimplex.single 0, fun _ _ ↦ StdSimplex.single 0, ?_, ?_⟩
    · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
      simp [lemma2Network2RX, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single,
        Fin.sum_univ_two]
      norm_num
    · simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
        SemanticNetwork.rxCcComputeLoad_def, lemma2Network2RX, StdSimplex.weights_single]
      norm_num

/-- Multi-RX inconsistency disproof: on `lemma2Network2RX` with the feasible RX strategy
`StdSimplex.single 0`, no TX mixed strategy and no real `pLik, lam` (even negative) can satisfy
`eqWkjRhs` simultaneously for both RXs `j = 0` and `j = 1`. -/
theorem lemma2_disproof_j_inconsistency :
    let πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    lemma2Network2RX.StandingAssumptions ∧
    lemma2Network2RX.IsRxFeasible πf ∧
    (∃ πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2), lemma2Network2RX.IsTxFeasible πl) ∧
    ¬ ∃ (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (pLik lam : ℝ),
      ∀ (j : Fin 2) (a : Fin 2),
        (πl 0 0).weights a = eqWkjRhs lemma2Network2RX πl πf 0 j 0 a pLik lam := by
  intro πf
  obtain ⟨hStand, πl₀, _, hTx₀, _⟩ := lemma2Network2RX_standingAssumptions
  have hRx : lemma2Network2RX.IsRxFeasible πf := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma2Network2RX, πf, StdSimplex.weights_single]
    norm_num
  refine ⟨hStand, hRx, ⟨πl₀, hTx₀⟩, ?_⟩
  rintro ⟨πl, pLik, lam, hEq⟩
  have hzero : ∀ a : Fin 2, (πl 0 0).weights a = 0 := by
    intro a
    have h0 := hEq 0 a
    have h1 := hEq 1 a
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
    have hpf : ∀ j, (πf j 0).weights 3 = 0 := fun _ ↦ by simp [πf, StdSimplex.weights_single]
    rw [eqWkjRhs_def, herase, Finset.sum_empty, hpf 0] at h0
    rw [eqWkjRhs_def, herase, Finset.sum_empty, hpf 1] at h1
    dsimp [lemma2Network2RX] at h0 h1
    simp only [inv_one, mul_one, sub_zero] at h0 h1
    have hbits : (a.val : ℝ) + 1 ≠ 0 := by positivity
    have hrel : (πl 0 0).weights a = 2 * (πl 0 0).weights a := by
      conv_lhs => rw [h0]
      conv_rhs => rw [h1]
      field_simp [hbits]
    linarith
  have hsum := simplex_sum_weights (πl 0 0)
  rw [Fin.sum_univ_two, hzero 0, hzero 1, add_zero] at hsum
  norm_num at hsum

/-- Concrete 1-TX, 1-RX, 1-concept semantic network with `symbolPeriod = 10` and `channelLik = 1/2`
used to refute `eqWkjRhs` even without multi-RX or multi-concept coupling. -/
noncomputable def lemma2Network1RX :
    SemanticNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 2) (Fin 2) where
  relevance := fun _ _ _ ↦ 1
  cycles := fun _ _ _ ↦ 1
  localCap := fun _ ↦ 10
  ccCap := 100
  ccReserved := fun _ ↦ 20
  bandwidth := 10
  rxPower := fun _ ↦ 1
  noisePSD := 1
  channelScale := 1
  symbolPeriod := 10
  dropPenalty := 2
  failPenalty := 3
  delayMax := 10
  alpha1 := 1 / 2
  alpha2 := 1 / 2
  txBits := fun a ↦ (a.val : ℝ) + 1
  channelDist := fun _ _ _ ↦ StdSimplex.barycenter
  channelLik := fun _ _ _ ↦ 1 / 2
  modeError := fun _ _ _ _ ↦ 1

/-- Standing-assumptions and joint feasibility witness for `lemma2Network1RX`. -/
theorem lemma2Network1RX_standingAssumptions :
    lemma2Network1RX.StandingAssumptions ∧
      ∃ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2))
        (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)),
        lemma2Network1RX.IsTxFeasible πl ∧ lemma2Network1RX.IsRxFeasible πf := by
  constructor
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (intros; dsimp [lemma2Network1RX]; first | (norm_num; done) | positivity)
  · refine ⟨fun _ _ ↦ StdSimplex.single 0, fun _ _ ↦ StdSimplex.single 0, ?_, ?_⟩
    · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
      simp [lemma2Network1RX, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
    · simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
        SemanticNetwork.rxCcComputeLoad_def, lemma2Network1RX, StdSimplex.weights_single]
      norm_num

private lemma lemma2Network1RX_eqWkjRhs_neg
    (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (a : Fin 2)
    {pLik lam : ℝ} (hp : 1 / 10 < pLik) (hlam : 0 ≤ lam) :
    eqWkjRhs lemma2Network1RX πl (fun _ _ ↦ StdSimplex.single 0) 0 0 0 a pLik lam < 0 := by
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
  have hpf : (StdSimplex.single (0 : Fin 4) : StdSimplex ℝ (Fin 4)).weights 3 = 0 := by
    simp [StdSimplex.weights_single]
  rw [eqWkjRhs_def, herase, Finset.sum_empty]
  dsimp [lemma2Network1RX]
  rw [hpf]
  simp only [Fintype.card_fin, Nat.cast_one, div_one, one_pow, mul_one, one_mul, sub_zero]
  have hA : 0 < (1 / 2 + lam) * 10 / (1 / 2) := by linarith
  have hp0 : 0 < pLik := by linarith
  have hlog : 0 < Real.logb 2 ((1 / 2 + lam) * 10 / (1 / 2)) + Real.logb 2 pLik := by
    rw [← Real.logb_mul hA.ne' hp0.ne']
    exact Real.logb_pos (by norm_num) (by nlinarith)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Single-RX disproof for nonnegative multipliers: on `lemma2Network1RX`, every `0 ≤ lam` makes
`eqWkjRhs` strictly negative for all `a` under both `pLik = channelLik 0 0 0` and `pLik = 1`,
contradicting simplex nonnegativity. -/
theorem lemma2_disproof_no_nonneg_multiplier_singleRX :
    let πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    lemma2Network1RX.StandingAssumptions ∧
    lemma2Network1RX.IsRxFeasible πf ∧
    (∀ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (lam : ℝ) (a : Fin 2), 0 ≤ lam →
      eqWkjRhs lemma2Network1RX πl πf 0 0 0 a (lemma2Network1RX.channelLik 0 0 0) lam < 0 ∧
      eqWkjRhs lemma2Network1RX πl πf 0 0 0 a 1 lam < 0) ∧
    ¬ ∃ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (lam : ℝ), 0 ≤ lam ∧
      ((∀ a : Fin 2,
          (πl 0 0).weights a =
            eqWkjRhs lemma2Network1RX πl πf 0 0 0 a (lemma2Network1RX.channelLik 0 0 0) lam) ∨
       (∀ a : Fin 2,
          (πl 0 0).weights a = eqWkjRhs lemma2Network1RX πl πf 0 0 0 a 1 lam)) := by
  intro πf
  obtain ⟨hStand, _⟩ := lemma2Network1RX_standingAssumptions
  have hRx : lemma2Network1RX.IsRxFeasible πf := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma2Network1RX, πf, StdSimplex.weights_single]
    norm_num
  have hneg : ∀ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (lam : ℝ) (a : Fin 2), 0 ≤ lam →
      eqWkjRhs lemma2Network1RX πl πf 0 0 0 a (lemma2Network1RX.channelLik 0 0 0) lam < 0 ∧
      eqWkjRhs lemma2Network1RX πl πf 0 0 0 a 1 lam < 0 := fun πl lam a hlam ↦
    ⟨lemma2Network1RX_eqWkjRhs_neg πl a (by dsimp [lemma2Network1RX]; norm_num) hlam,
      lemma2Network1RX_eqWkjRhs_neg πl a (by norm_num) hlam⟩
  refine ⟨hStand, hRx, hneg, ?_⟩
  rintro ⟨πl, lam, hlam, hEq | hEq⟩
  · have hlt := (hneg πl lam 0 hlam).1
    have hn : (0 : ℝ) ≤ (πl 0 0).weights 0 := (πl 0 0).nonneg 0; linarith [hEq 0]
  · have hlt := (hneg πl lam 0 hlam).2
    have hn : (0 : ℝ) ≤ (πl 0 0).weights 0 := (πl 0 0).nonneg 0; linarith [hEq 0]

/-- Single-RX suboptimality disproof for arbitrary multipliers: even dropping `0 ≤ lam`, any
strategy satisfying `eqWkjRhs` on `lemma2Network1RX` places positive weight `(1/2) * w₀` on action
`1`, making it strictly suboptimal compared to the feasible strategy `StdSimplex.single 0`. -/
theorem lemma2_disproof_suboptimal_even_arbitrary_lambda :
    let πlOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    lemma2Network1RX.StandingAssumptions ∧
    lemma2Network1RX.IsTxFeasible πlOpt ∧
    lemma2Network1RX.IsRxFeasible πf ∧
    ∀ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (pLik lam : ℝ),
      (∀ a : Fin 2, (πl 0 0).weights a = eqWkjRhs lemma2Network1RX πl πf 0 0 0 a pLik lam) →
      (πl 0 0).weights 1 = (1 / 2 : ℝ) * (πl 0 0).weights 0 ∧
      0 < (πl 0 0).weights 1 ∧
      lemma2Network1RX.IsTxFeasible πl ∧
      lemma2Network1RX.txUtility πlOpt πf 0 < lemma2Network1RX.txUtility πl πf 0 := by
  intro πlOpt πf
  obtain ⟨hStand, _⟩ := lemma2Network1RX_standingAssumptions
  have hTxOpt : lemma2Network1RX.IsTxFeasible πlOpt := by
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp [lemma2Network1RX, πlOpt, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
  have hRx : lemma2Network1RX.IsRxFeasible πf := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma2Network1RX, πf, StdSimplex.weights_single]
    norm_num
  refine ⟨hStand, hTxOpt, hRx, fun πl pLik lam hEq ↦ ?_⟩
  have h0 := hEq 0
  have h1 := hEq 1
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
  have hpf : (πf 0 0).weights 3 = 0 := by simp [πf, StdSimplex.weights_single]
  rw [eqWkjRhs_def, herase, Finset.sum_empty, hpf] at h0 h1
  dsimp [lemma2Network1RX] at h0 h1
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two] at h0 h1
  have hratio : (πl 0 0).weights 1 = (1 / 2 : ℝ) * (πl 0 0).weights 0 := by rw [h0, h1]; ring
  have hsum := simplex_sum_weights (πl 0 0)
  rw [Fin.sum_univ_two] at hsum
  have hw0 : (πl 0 0).weights 0 = 2 / 3 := by linarith
  have hw1 : (πl 0 0).weights 1 = 1 / 3 := by linarith
  have hTx : lemma2Network1RX.IsTxFeasible πl := by
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp only [lemma2Network1RX, SemanticNetwork.txExpectedBits_def, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one, Fin.sum_univ_two, nsmul_eq_mul,
      Fin.val_zero, Fin.val_one]
    rw [hw0, hw1]; norm_num
  have hUtil : lemma2Network1RX.txUtility πlOpt πf 0 < lemma2Network1RX.txUtility πl πf 0 := by
    simp only [SemanticNetwork.txUtility_def, SemanticNetwork.txAvgWeightedBits_def,
      SemanticNetwork.txExpectedBits_def, lemma2Network1RX, πlOpt, Fin.sum_univ_one,
      Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm), Fin.val_zero, Fin.val_one]
    rw [hw0, hw1]; norm_num
  exact ⟨hratio, by linarith, hTx, hUtil⟩

/-- Universal negation of the claimed closed-form TX strategy characterization over standing
assumptions and RX-feasible strategies. -/
theorem lemma2_disproof_universal :
    ¬ ∀ (net : SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2))
        (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      net.StandingAssumptions → net.IsRxFeasible πf →
      ∃ (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (pLik lam : ℝ),
        net.IsTxFeasible πl ∧
        ∀ (j : Fin 2) (a : Fin 2),
          (πl 0 0).weights a = eqWkjRhs net πl πf 0 j 0 a pLik lam := by
  intro hAll
  obtain ⟨hStand, hRx, _, hNo⟩ := lemma2_disproof_j_inconsistency
  obtain ⟨πl, pLik, lam, _, hEq⟩ := hAll lemma2Network2RX _ hStand hRx
  exact hNo ⟨πl, pLik, lam, hEq⟩

/-- Linear extension of the leader Lagrangian to ambient real weight tables
`w : ιK → ιD → ιA → ℝ`, matching `u_{l,k} + λ (networkWeightedBits - B)`. -/
noncomputable def txLagrangianLinear [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    [Fintype ιC] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (w : ιK → ιD → ιA → ℝ) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (lam : ℝ) (k : ιK) : ℝ :=
  net.alpha1 * ((Fintype.card ιJ : ℝ)⁻¹ *
      ∑ j : ιJ, ∑ r : ιD, net.relevance k j r * ∑ a : ιA, w k r a * net.txBits a) +
    net.alpha2 * net.semanticSurprise πf k +
    lam * ((∑ k' : ιK, ∑ r : ιD,
      ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k' j r) *
        ∑ a : ιA, w k' r a * net.txBits a) - net.bandwidth)

/-- Definitional formula for `txLagrangianLinear`. -/
theorem txLagrangianLinear_def [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (w : ιK → ιD → ιA → ℝ) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (lam : ℝ) (k : ιK) :
    txLagrangianLinear net w πf lam k =
      net.alpha1 * ((Fintype.card ιJ : ℝ)⁻¹ *
          ∑ j : ιJ, ∑ r : ιD, net.relevance k j r * ∑ a : ιA, w k r a * net.txBits a) +
        net.alpha2 * net.semanticSurprise πf k +
        lam * ((∑ k' : ιK, ∑ r : ιD,
          ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k' j r) *
            ∑ a : ιA, w k' r a * net.txBits a) - net.bandwidth) := by
  rfl

/-- `txLagrangianLinear` agrees identically with the leader Lagrangian on simplex strategies. -/
theorem txLagrangianLinear_eq_of_simplex [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    [Fintype ιC] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (lam : ℝ) (k : ιK) :
    txLagrangianLinear net (fun k' r a ↦ (πl k' r).weights a) πf lam k =
      net.txUtility πl πf k + lam * (net.networkWeightedBits πl - net.bandwidth) := by
  simp only [txLagrangianLinear_def, SemanticNetwork.txUtility_def,
    SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
    SemanticNetwork.networkWeightedBits_def]

/-- Exact coordinate derivative of the TX Lagrangian with respect to weight `w k₀ r₀ a₀`:
constant in `t`, and completely independent of `alpha2`, `channelScale`, `symbolPeriod`, and
`πf`. -/
theorem hasDerivAt_txLagrangianLinear [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    [Fintype ιC] [DecidableEq ιK] [DecidableEq ιD] [DecidableEq ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (w : ιK → ιD → ιA → ℝ)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (lam : ℝ) (k₀ : ιK) (r₀ : ιD) (a₀ : ιA) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ txLagrangianLinear net
        (fun k r a ↦ if k = k₀ ∧ r = r₀ ∧ a = a₀ then t else w k r a) πf lam k₀)
      ((net.alpha1 + lam) *
        ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k₀ j r₀) * net.txBits a₀)
      t₀ := by
  let wBase : ιK → ιD → ιA → ℝ := fun k r a ↦ if k = k₀ ∧ r = r₀ ∧ a = a₀ then 0 else w k r a
  let wPert : ιK → ιD → ιA → ℝ := fun k r a ↦ if k = k₀ ∧ r = r₀ ∧ a = a₀ then 1 else 0
  let slope : ℝ :=
    (net.alpha1 + lam) *
      ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k₀ j r₀) * net.txBits a₀
  have hsplit : ∀ (t : ℝ) (k : ιK) (r : ιD) (a : ιA),
      (if k = k₀ ∧ r = r₀ ∧ a = a₀ then t else w k r a) = wBase k r a + t * wPert k r a := by
    intro t k r a; by_cases h : k = k₀ ∧ r = r₀ ∧ a = a₀ <;> simp [wBase, wPert, h]
  have hform : ∀ t : ℝ,
      txLagrangianLinear net (fun k r a ↦ if k = k₀ ∧ r = r₀ ∧ a = a₀ then t else w k r a)
        πf lam k₀ = slope * t + txLagrangianLinear net wBase πf lam k₀ := by
    intro t
    simp only [txLagrangianLinear_def, hsplit]
    have hinner : ∀ (k : ιK) (r : ιD),
        (∑ a : ιA, (wBase k r a + t * wPert k r a) * net.txBits a) =
        (∑ a : ιA, wBase k r a * net.txBits a) +
          (if k = k₀ ∧ r = r₀ then net.txBits a₀ * t else 0) := by
      intro k r
      have h1 : ∀ a : ιA, (wBase k r a + t * wPert k r a) * net.txBits a =
          wBase k r a * net.txBits a +
            (if k = k₀ ∧ r = r₀ ∧ a = a₀ then net.txBits a₀ * t else 0) := by
        intro a
        by_cases hk : k = k₀ ∧ r = r₀ ∧ a = a₀
        · rcases hk with ⟨rfl, rfl, rfl⟩; simp [wPert]; ring
        · simp [wPert, hk]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      by_cases hkr : k = k₀ ∧ r = r₀
      · rcases hkr with ⟨rfl, rfl⟩
        simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have h0 : ∀ a : ιA, ¬ (k = k₀ ∧ r = r₀ ∧ a = a₀) := fun a h ↦ hkr ⟨h.1, h.2.1⟩
        simp [h0, hkr]
    simp_rw [hinner]
    have hterm1 : (∑ j : ιJ, ∑ r : ιD, net.relevance k₀ j r *
        ((∑ a : ιA, wBase k₀ r a * net.txBits a) +
          (if True ∧ r = r₀ then net.txBits a₀ * t else 0))) =
        (∑ j : ιJ, ∑ r : ιD, net.relevance k₀ j r * ∑ a : ιA, wBase k₀ r a * net.txBits a) +
          (∑ j : ιJ, net.relevance k₀ j r₀) * (net.txBits a₀ * t) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1; simp [Finset.sum_mul]
    have hterm3 : (∑ k' : ιK, ∑ r : ιD,
        ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k' j r) *
          ((∑ a : ιA, wBase k' r a * net.txBits a) +
            (if k' = k₀ ∧ r = r₀ then net.txBits a₀ * t else 0))) =
        (∑ k' : ιK, ∑ r : ιD,
          ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k' j r) *
            ∑ a : ιA, wBase k' r a * net.txBits a) +
          ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k₀ j r₀) * (net.txBits a₀ * t) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      have hite : ∀ k' : ιK, ∑ r : ιD,
          ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k' j r) *
            (if k' = k₀ ∧ r = r₀ then net.txBits a₀ * t else 0) =
          if k' = k₀ then
            ((Fintype.card ιJ : ℝ)⁻¹ * ∑ j : ιJ, net.relevance k₀ j r₀) * (net.txBits a₀ * t)
          else 0 := fun k' ↦ by by_cases hk : k' = k₀ <;> simp [hk]
      simp_rw [hite]; simp
    simp only [hterm1, hterm3, slope]; ring
  have hd : HasDerivAt (fun t ↦ slope * t + txLagrangianLinear net wBase πf lam k₀)
      slope t₀ := by
    simpa using
      ((hasDerivAt_id t₀).const_mul slope).add_const (txLagrangianLinear net wBase πf lam k₀)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hform)

/-- Left-hand side of the claimed TX Lagrangian first-order stationarity equation. -/
noncomputable def eq1AppendixALhs [Fintype ιJ] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (r : ιD) (a : ιA) (pLik lam : ℝ) : ℝ :=
  (net.alpha1 / (Fintype.card ιJ : ℝ) -
    net.alpha2 * net.channelScale ^ 2 / net.symbolPeriod * pLik *
      (((πf j k).weights 0 + (πf j k).weights 1 + (πf j k).weights 2) *
        (2 : ℝ) ^ (-2 * (net.relevance k j r * net.txExpectedBits πl k r) /
          net.symbolPeriod)) + lam) *
    (net.relevance k j r * net.txBits a)

/-- Definitional formula for `eq1AppendixALhs`. -/
theorem eq1AppendixALhs_def [Fintype ιJ] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (r : ιD) (a : ιA) (pLik lam : ℝ) :
    eq1AppendixALhs net πl πf k j r a pLik lam =
      (net.alpha1 / (Fintype.card ιJ : ℝ) -
        net.alpha2 * net.channelScale ^ 2 / net.symbolPeriod * pLik *
          (((πf j k).weights 0 + (πf j k).weights 1 + (πf j k).weights 2) *
            (2 : ℝ) ^ (-2 * (net.relevance k j r * net.txExpectedBits πl k r) /
              net.symbolPeriod)) + lam) *
        (net.relevance k j r * net.txBits a) := by
  rfl

/-- Refutation of the claimed TX Lagrangian first-order condition: on `lemma2Network1RX` with
`πf = single 0`, for any `πl`, any `lam ≥ 0`, any `a`, and both `pLik = channelLik 0 0 0` and
`pLik = 1`, `eq1AppendixALhs` is strictly positive and differs strictly from the true Lagrangian
coordinate derivative. -/
theorem lemma2_disproof_eq1_appendixA :
    let πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    lemma2Network1RX.StandingAssumptions ∧
    lemma2Network1RX.IsRxFeasible πf ∧
    (∃ πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2), lemma2Network1RX.IsTxFeasible πl₀) ∧
    ∀ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (lam : ℝ) (a : Fin 2), 0 ≤ lam →
      (0 < eq1AppendixALhs lemma2Network1RX πl πf 0 0 0 a
          (lemma2Network1RX.channelLik 0 0 0) lam ∧
        0 < eq1AppendixALhs lemma2Network1RX πl πf 0 0 0 a 1 lam) ∧
      ∀ (pLik : ℝ), 0 < pLik →
        eq1AppendixALhs lemma2Network1RX πl πf 0 0 0 a pLik lam <
          (lemma2Network1RX.alpha1 + lam) *
            ((Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ j : Fin 1, lemma2Network1RX.relevance 0 j 0) *
            lemma2Network1RX.txBits a := by
  intro πf
  obtain ⟨hStand, πl₀, _, hTx₀, _⟩ := lemma2Network1RX_standingAssumptions
  have hRx : lemma2Network1RX.IsRxFeasible πf := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma2Network1RX, πf, StdSimplex.weights_single]
    norm_num
  refine ⟨hStand, hRx, ⟨πl₀, hTx₀⟩, fun πl lam a hlam ↦ ?_⟩
  set e : ℝ := (2 : ℝ) ^ (-2 * (lemma2Network1RX.relevance 0 0 0 *
    lemma2Network1RX.txExpectedBits πl 0 0) / lemma2Network1RX.symbolPeriod)
  have hbits_nonneg : 0 ≤ lemma2Network1RX.txExpectedBits πl 0 0 :=
    lemma2Network1RX.txExpectedBits_nonneg (fun _ ↦ by dsimp [lemma2Network1RX]; positivity)
      πl 0 0
  have hexp_le : e ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    have h1 : lemma2Network1RX.relevance 0 0 0 = 1 := rfl
    have h2 : lemma2Network1RX.symbolPeriod = 10 := rfl
    rw [h1, h2]; linarith
  have hexp_pos : 0 < e := by positivity
  have hpf : (πf 0 0).weights 0 + (πf 0 0).weights 1 + (πf 0 0).weights 2 = 1 := by
    simp [πf, StdSimplex.weights_single]
  have ha_pos : 0 < lemma2Network1RX.relevance 0 0 0 * lemma2Network1RX.txBits a := by
    dsimp [lemma2Network1RX]; positivity
  have hc1 : lemma2Network1RX.alpha1 / (Fintype.card (Fin 1) : ℝ) = 1 / 2 := by
    dsimp [lemma2Network1RX]; norm_num
  have hc2 : lemma2Network1RX.alpha2 * lemma2Network1RX.channelScale ^ 2 /
      lemma2Network1RX.symbolPeriod = 1 / 20 := by dsimp [lemma2Network1RX]; norm_num
  have hlik : lemma2Network1RX.channelLik 0 0 0 = 1 / 2 := rfl
  refine ⟨⟨?_, ?_⟩, fun pLik hpLik ↦ ?_⟩
  · rw [eq1AppendixALhs_def, hpf, hc1, hc2, hlik]; exact mul_pos (by linarith) ha_pos
  · rw [eq1AppendixALhs_def, hpf, hc1, hc2]; exact mul_pos (by linarith) ha_pos
  · rw [eq1AppendixALhs_def, hpf, hc1, hc2]
    have hpe : 0 < (1 / 20 : ℝ) * pLik * (1 * e) := by positivity
    have hrhs : (lemma2Network1RX.alpha1 + lam) *
        ((Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ j : Fin 1, lemma2Network1RX.relevance 0 j 0) *
        lemma2Network1RX.txBits a =
        (1 / 2 + lam) * (lemma2Network1RX.relevance 0 0 0 * lemma2Network1RX.txBits a) := by
      dsimp [lemma2Network1RX]; simp
    rw [hrhs]; exact mul_lt_mul_of_pos_right (by linarith) ha_pos

end Lemma2Disproofs

section Lemma3Disproofs

variable {ιK ιJ ιD ιA ιC : Type*}

/-- Delay threshold `thresholdXkj` viewed directly as a function of real parameters `(β₁, β₂)`. -/
noncomputable def thresholdXkjOfBetas (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (j : ιJ) (β₁ β₂ : ℝ) : ℝ :=
  net.noisePSD * net.bandwidth *
    ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁))) - 1) /
    (net.rxPower j * net.channelScale)

/-- Definitional formula for `thresholdXkjOfBetas`. -/
theorem thresholdXkjOfBetas_def (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (j : ιJ) (β₁ β₂ : ℝ) :
    thresholdXkjOfBetas net j β₁ β₂ =
      net.noisePSD * net.bandwidth *
        ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁))) - 1) /
        (net.rxPower j * net.channelScale) := by
  rfl

/-- `SemanticNetwork.thresholdXkj` equals `thresholdXkjOfBetas` evaluated at `(beta1, beta2)`. -/
theorem thresholdXkj_eq_thresholdXkjOfBetas [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) :
    net.thresholdXkj πl πf k j =
      thresholdXkjOfBetas net j (net.beta1 πf k j) (net.beta2 πl πf k j) := by
  rw [SemanticNetwork.thresholdXkj_def, thresholdXkjOfBetas_def]

/-- Exact partial derivative of `thresholdXkjOfBetas` with respect to `β₁`. -/
noncomputable def thresholdXkjDeriv1 (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (β₁ β₂ : ℝ) (j : ιJ) : ℝ :=
  net.noisePSD * net.bandwidth / (net.rxPower j * net.channelScale) *
    ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁)))) * Real.log 2 *
    (β₂ / (net.bandwidth * (net.delayMax - β₁) ^ 2))

/-- Definitional formula for `thresholdXkjDeriv1`. -/
theorem thresholdXkjDeriv1_def (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (β₁ β₂ : ℝ) (j : ιJ) :
    thresholdXkjDeriv1 net β₁ β₂ j =
      net.noisePSD * net.bandwidth / (net.rxPower j * net.channelScale) *
        ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁)))) * Real.log 2 *
        (β₂ / (net.bandwidth * (net.delayMax - β₁) ^ 2)) := by
  rfl

/-- Verification that `thresholdXkjDeriv1` is the true `HasDerivAt` partial derivative of
`thresholdXkjOfBetas` with respect to `β₁` when `β₁ < delayMax` and parameters are positive. -/
theorem hasDerivAt_thresholdXkj_beta1 (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (j : ιJ) (β₁ β₂ : ℝ) (hB : 0 < net.bandwidth) (hP : 0 < net.rxPower j)
    (hσ : 0 < net.channelScale) (hβ₁ : β₁ < net.delayMax) :
    HasDerivAt (fun x ↦ thresholdXkjOfBetas net j x β₂)
      (thresholdXkjDeriv1 net β₁ β₂ j) β₁ := by
  have hτ : net.delayMax - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hsub : HasDerivAt (fun x ↦ net.delayMax - x) (0 - 1) β₁ :=
    (hasDerivAt_const β₁ net.delayMax).sub (hasDerivAt_id β₁)
  have hq : HasDerivAt (fun x ↦ (β₂ / net.bandwidth) / (net.delayMax - x))
      ((0 * (net.delayMax - β₁) - (β₂ / net.bandwidth) * (0 - 1)) / (net.delayMax - β₁) ^ 2)
      β₁ :=
    (hasDerivAt_const β₁ (β₂ / net.bandwidth)).div hsub hτ
  have hpow := (hq.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
  have hfull := (hpow.const_mul (net.noisePSD * net.bandwidth)).div_const
    (net.rxPower j * net.channelScale)
  have heq : (fun x ↦ (net.noisePSD * net.bandwidth *
      ((2 : ℝ) ^ ((β₂ / net.bandwidth) / (net.delayMax - x)) - 1)) /
      (net.rxPower j * net.channelScale)) = (fun x ↦ thresholdXkjOfBetas net j x β₂) := by
    ext x; rw [thresholdXkjOfBetas_def, div_div, mul_comm net.bandwidth (net.delayMax - x)]
  rw [heq] at hfull
  convert hfull using 1
  rw [thresholdXkjDeriv1_def, div_div, mul_comm net.bandwidth (net.delayMax - β₁)]
  have hB0 : net.bandwidth ≠ 0 := hB.ne'
  have hP0 : net.rxPower j ≠ 0 := hP.ne'
  have hσ0 : net.channelScale ≠ 0 := hσ.ne'
  field_simp [hB0, hP0, hσ0, hτ]
  ring

/-- Exact partial derivative of `thresholdXkjOfBetas` with respect to `β₂`. -/
noncomputable def thresholdXkjDeriv2 (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (β₁ β₂ : ℝ) (j : ιJ) : ℝ :=
  net.noisePSD * net.bandwidth / (net.rxPower j * net.channelScale) *
    ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁)))) * Real.log 2 *
    (1 / (net.bandwidth * (net.delayMax - β₁)))

/-- Definitional formula for `thresholdXkjDeriv2`. -/
theorem thresholdXkjDeriv2_def (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (β₁ β₂ : ℝ) (j : ιJ) :
    thresholdXkjDeriv2 net β₁ β₂ j =
      net.noisePSD * net.bandwidth / (net.rxPower j * net.channelScale) *
        ((2 : ℝ) ^ (β₂ / (net.bandwidth * (net.delayMax - β₁)))) * Real.log 2 *
        (1 / (net.bandwidth * (net.delayMax - β₁))) := by
  rfl

/-- Verification that `thresholdXkjDeriv2` is the true `HasDerivAt` partial derivative of
`thresholdXkjOfBetas` with respect to `β₂` when `β₁ < delayMax` and parameters are positive. -/
theorem hasDerivAt_thresholdXkj_beta2 (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (j : ιJ) (β₁ β₂ : ℝ) (hB : 0 < net.bandwidth) (hP : 0 < net.rxPower j)
    (hσ : 0 < net.channelScale) (hβ₁ : β₁ < net.delayMax) :
    HasDerivAt (fun y ↦ thresholdXkjOfBetas net j β₁ y)
      (thresholdXkjDeriv2 net β₁ β₂ j) β₂ := by
  have hq : HasDerivAt (fun y ↦ y / (net.bandwidth * (net.delayMax - β₁)))
      (1 / (net.bandwidth * (net.delayMax - β₁))) β₂ :=
    (hasDerivAt_id β₂).div_const (net.bandwidth * (net.delayMax - β₁))
  have hpow := (hq.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
  have hfull := (hpow.const_mul (net.noisePSD * net.bandwidth)).div_const
    (net.rxPower j * net.channelScale)
  have heq : (fun y ↦ net.noisePSD * net.bandwidth *
      ((2 : ℝ) ^ (y / (net.bandwidth * (net.delayMax - β₁))) - 1) /
      (net.rxPower j * net.channelScale)) = (fun y ↦ thresholdXkjOfBetas net j β₁ y) := by
    ext y; rw [thresholdXkjOfBetas_def]
  rw [heq] at hfull
  convert hfull using 1
  rw [thresholdXkjDeriv2_def]
  have hB0 : net.bandwidth ≠ 0 := hB.ne'
  have hP0 : net.rxPower j ≠ 0 := hP.ne'
  have hσ0 : net.channelScale ≠ 0 := hσ.ne'
  have hτ : net.delayMax - β₁ ≠ 0 := (sub_pos.mpr hβ₁).ne'
  field_simp [hB0, hP0, hσ0, hτ]

/-- Numerator of the claimed RX equilibrium update formula for concept `r`, multiplier `γ`, and
mode error vector `err`. -/
noncomputable def eqPiAkjNum [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (r : ιD) (γ : ℝ) : ℝ :=
  Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) *
    (∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r') +
    γ * net.cycles k j r

/-- Definitional formula for `eqPiAkjNum`. -/
theorem eqPiAkjNum_def [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (r : ιD) (γ : ℝ) :
    eqPiAkjNum net πl πf err k j r γ =
      Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) *
        (∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r') +
        γ * net.cycles k j r := by
  rfl

/-- Denominator of the claimed RX equilibrium update formula for mode `d : Fin 2` (representing
`1` and `2`), expansion point `(β₁₀, β₂₀)`, and mode error vector `err`. -/
noncomputable def eqPiAkjDenom [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (β₁₀ β₂₀ : ℝ) : ℝ :=
  (if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j else thresholdXkjDeriv2 net β₁₀ β₂₀ j) *
    net.thresholdXkj πl πf k j *
    Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) *
    (∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j)) *
    (∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r')

/-- Definitional formula for `eqPiAkjDenom`. -/
theorem eqPiAkjDenom_def [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (β₁₀ β₂₀ : ℝ) :
    eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ =
      (if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j else thresholdXkjDeriv2 net β₁₀ β₂₀ j) *
        net.thresholdXkj πl πf k j *
        Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) *
        (∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j)) *
        (∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r') := by
  rfl

/-- Right-hand side of the claimed RX equilibrium update formula for mode `d : Fin 2`, concept
`r`, expansion point `(β₁₀, β₂₀)`, and multiplier `γ`. -/
noncomputable def eqPiAkjEquiRhs [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (r : ιD) (β₁₀ β₂₀ γ : ℝ) : ℝ :=
  eqPiAkjNum net πl πf err k j r γ / eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀

/-- Definitional formula for `eqPiAkjEquiRhs`. -/
theorem eqPiAkjEquiRhs_def [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (r : ιD) (β₁₀ β₂₀ γ : ℝ) :
    eqPiAkjEquiRhs net πl πf err k j d r β₁₀ β₂₀ γ =
      eqPiAkjNum net πl πf err k j r γ / eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ := by
  rfl

private lemma threshold_le_one_hundredth_of_bounds [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ)
    (hN₀ : net.noisePSD = 1) (hB : net.bandwidth = 1) (hP : net.rxPower j = 100)
    (hσ : net.channelScale = 1) (hτ : 9 ≤ net.delayMax - net.beta1 πf k j)
    (hβ₂0 : 0 ≤ net.beta2 πl πf k j) (hβ₂u : net.beta2 πl πf k j ≤ 2) :
    0 ≤ net.thresholdXkj πl πf k j ∧ net.thresholdXkj πl πf k j ≤ 1 / 100 := by
  rw [SemanticNetwork.thresholdXkj_def, hN₀, hB, hP, hσ]
  have hexp0 : 0 ≤ net.beta2 πl πf k j / (1 * (net.delayMax - net.beta1 πf k j)) := by
    positivity
  have hexp1 : net.beta2 πl πf k j / (1 * (net.delayMax - net.beta1 πf k j)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hpow1 : (1 : ℝ) ≤
      (2 : ℝ) ^ (net.beta2 πl πf k j / (1 * (net.delayMax - net.beta1 πf k j))) :=
    Real.one_le_rpow (by norm_num) hexp0
  have hpow2 :
      (2 : ℝ) ^ (net.beta2 πl πf k j / (1 * (net.delayMax - net.beta1 πf k j))) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1).trans_eq (Real.rpow_one 2)
  constructor <;> linarith

private lemma deriv_le_one_four_hundredth_of_bounds
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (j : ιJ) (d : Fin 2) (β₁₀ β₂₀ : ℝ)
    (hN₀ : net.noisePSD = 1) (hB : net.bandwidth = 1) (hP : net.rxPower j = 100)
    (hσ : net.channelScale = 1) (hτ : 9 ≤ net.delayMax - β₁₀)
    (hβ₂0 : 0 ≤ β₂₀) (hβ₂u : β₂₀ ≤ 2) :
    let D := if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j
      else thresholdXkjDeriv2 net β₁₀ β₂₀ j
    0 ≤ D ∧ D ≤ 1 / 400 := by
  intro D
  have hexp1 : β₂₀ / (1 * (net.delayMax - β₁₀)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hpow_pos : 0 < (2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) := by positivity
  have hpow_le : (2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1).trans_eq (Real.rpow_one 2)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hτ_pos : 0 < net.delayMax - β₁₀ := by linarith
  rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
  · dsimp only [D]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, thresholdXkjDeriv1_def, hN₀, hB, hP, hσ]
    have hq0 : 0 ≤ β₂₀ / (1 * (net.delayMax - β₁₀) ^ 2) :=
      div_nonneg hβ₂0 (mul_nonneg zero_le_one (sq_nonneg _))
    have hq1 : β₂₀ / (1 * (net.delayMax - β₁₀) ^ 2) ≤ 2 / 81 := by
      rw [div_le_div_iff₀ (mul_pos one_pos (sq_pos_of_pos hτ_pos)) (by norm_num)]; nlinarith
    rw [show (1 * 1 / (100 * 1)) * (2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
        (β₂₀ / (1 * (net.delayMax - β₁₀) ^ 2)) =
      (1 / 100 : ℝ) * ((2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
        (β₂₀ / (1 * (net.delayMax - β₁₀) ^ 2))) by ring]
    refine ⟨mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hpow_pos.le hlog_pos.le) hq0), ?_⟩
    calc (1 / 100 : ℝ) * ((2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
          (β₂₀ / (1 * (net.delayMax - β₁₀) ^ 2)))
      _ ≤ (1 / 100 : ℝ) * (2 * 1 * (2 / 81)) := by gcongr
      _ ≤ 1 / 400 := by norm_num
  · dsimp only [D]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), thresholdXkjDeriv2_def,
      hN₀, hB, hP, hσ]
    have hq0 : 0 ≤ 1 / (1 * (net.delayMax - β₁₀)) :=
      div_nonneg zero_le_one (mul_nonneg zero_le_one hτ_pos.le)
    have hq1 : 1 / (1 * (net.delayMax - β₁₀)) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    rw [show (1 * 1 / (100 * 1)) * (2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
        (1 / (1 * (net.delayMax - β₁₀))) =
      (1 / 100 : ℝ) * ((2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
        (1 / (1 * (net.delayMax - β₁₀)))) by ring]
    refine ⟨mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hpow_pos.le hlog_pos.le) hq0), ?_⟩
    calc (1 / 100 : ℝ) * ((2 : ℝ) ^ (β₂₀ / (1 * (net.delayMax - β₁₀))) * Real.log 2 *
          (1 / (1 * (net.delayMax - β₁₀))))
      _ ≤ (1 / 100 : ℝ) * (2 * 1 * (1 / 9)) := by gcongr
      _ ≤ 1 / 400 := by norm_num

private lemma eqPiAkjDenom_eq_zero_imp [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (β₁₀ β₂₀ : ℝ)
    (hB : 0 < net.bandwidth) (hP : 0 < net.rxPower j) (hN₀ : 0 < net.noisePSD)
    (hσ : 0 < net.channelScale) (hτ₀ : β₁₀ < net.delayMax)
    (hτ : net.beta1 πf k j < net.delayMax) (hβ₂0 : 0 ≤ net.beta2 πl πf k j)
    (hSF : 0 < ∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j))
    (hErr : 0 < ∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r')
    (hden0 : eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ = 0) :
    net.beta2 πl πf k j = 0 ∨ (d = 0 ∧ β₂₀ = 0) := by
  simp only [eqPiAkjDenom_def, mul_eq_zero] at hden0
  have hexp_ne : Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  rcases hden0 with (((hD0 | hx0) | hexp0) | hSF0) | hE0
  · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, thresholdXkjDeriv1_def] at hD0
      simp only [mul_eq_zero] at hD0
      have hpow_ne : (2 : ℝ) ^ (β₂₀ / (net.bandwidth * (net.delayMax - β₁₀))) ≠ 0 := by positivity
      have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hden_pos : 0 < net.bandwidth * (net.delayMax - β₁₀) ^ 2 :=
        mul_pos hB (sq_pos_of_pos (sub_pos.mpr hτ₀))
      have hc_pos : 0 < net.noisePSD * net.bandwidth / (net.rxPower j * net.channelScale) :=
        div_pos (mul_pos hN₀ hB) (mul_pos hP hσ)
      rcases hD0 with ((hc0 | hpow0) | hlog0) | hq0
      · exact absurd hc0 hc_pos.ne'
      · exact absurd hpow0 hpow_ne
      · exact absurd hlog0 hlog_ne
      · exact Or.inr ⟨rfl, (div_eq_zero_iff.mp hq0).resolve_right hden_pos.ne'⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hD0
      have hDpos : 0 < thresholdXkjDeriv2 net β₁₀ β₂₀ j := by
        rw [thresholdXkjDeriv2_def]
        have hτ_pos : 0 < net.delayMax - β₁₀ := sub_pos.mpr hτ₀
        have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      linarith
  · rw [SemanticNetwork.thresholdXkj_def] at hx0
    have hPσ : net.rxPower j * net.channelScale ≠ 0 := (mul_pos hP hσ).ne'
    have hNB : net.noisePSD * net.bandwidth ≠ 0 := (mul_pos hN₀ hB).ne'
    have hpow1 :
        (2 : ℝ) ^ (net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j))) =
          1 := by
      have h0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hx0).resolve_right hPσ)).resolve_left hNB
      linarith
    have hτ_pos : 0 < net.bandwidth * (net.delayMax - net.beta1 πf k j) :=
      mul_pos hB (sub_pos.mpr hτ)
    have hexp0 :
        net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j)) = 0 := by
      by_contra hne
      have hpos : 0 < net.beta2 πl πf k j /
          (net.bandwidth * (net.delayMax - net.beta1 πf k j)) :=
        lt_of_le_of_ne (div_nonneg hβ₂0 hτ_pos.le) (Ne.symm hne)
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (net.beta2 πl πf k j /
          (net.bandwidth * (net.delayMax - net.beta1 πf k j))) :=
        Real.one_lt_rpow (by norm_num) hpos
      linarith
    exact Or.inl ((div_eq_zero_iff.mp hexp0).resolve_right hτ_pos.ne')
  · exact absurd hexp0 hexp_ne
  · linarith
  · linarith

private lemma eqPiAkjEquiRhs_gt_100_of_bounds [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (err : ιD → ℝ) (k : ιK) (j : ιJ) (d : Fin 2) (r : ιD) (β₁₀ β₂₀ γ : ℝ)
    (hD0 : 0 ≤ if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j
      else thresholdXkjDeriv2 net β₁₀ β₂₀ j)
    (hDu : (if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j
      else thresholdXkjDeriv2 net β₁₀ β₂₀ j) ≤ 1 / 400)
    (hx0 : 0 ≤ net.thresholdXkj πl πf k j) (hxu : net.thresholdXkj πl πf k j ≤ 1 / 100)
    (hSF0 : 0 ≤ ∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j))
    (hSFu : (∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j)) ≤ 3 / 20)
    (hE0 : 0 ≤ ∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r')
    (hγF : 0 ≤ γ * net.cycles k j r)
    (hden : eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ ≠ 0) :
    100 < eqPiAkjEquiRhs net πl πf err k j d r β₁₀ β₂₀ γ := by
  let D := if d = 0 then thresholdXkjDeriv1 net β₁₀ β₂₀ j
    else thresholdXkjDeriv2 net β₁₀ β₂₀ j
  let x := net.thresholdXkj πl πf k j
  let SF := ∑ r' : ιD, net.channelLik k j r' * (net.cycles k j r' / net.localCap j)
  let E := ∑ r' : ιD, net.channelLik k j r' * net.relevance k j r' * err r'
  have hden_eq : eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ =
      D * x * Real.exp (-x ^ 2 / 2) * SF * E := by rw [eqPiAkjDenom_def]
  have hD_pos : 0 < D := lt_of_le_of_ne hD0 (fun h ↦ hden (by rw [hden_eq, ← h]; ring))
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (fun h ↦ hden (by rw [hden_eq, ← h]; ring))
  have hSF_pos : 0 < SF := lt_of_le_of_ne hSF0 (fun h ↦ hden (by rw [hden_eq, ← h]; ring))
  have hE_pos : 0 < E := lt_of_le_of_ne hE0 (fun h ↦ hden (by rw [hden_eq, ← h]; ring))
  have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  have hden_pos : 0 < eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ := by
    rw [hden_eq]; exact mul_pos (mul_pos (mul_pos (mul_pos hD_pos hx_pos) hexp_pos) hSF_pos) hE_pos
  have hfac : D * x * SF ≤ 1 / 200000 :=
    (mul_le_mul (mul_le_mul hDu hxu hx0 (by norm_num)) hSFu hSF_pos.le (by norm_num)).trans
      (by norm_num)
  have hden_le : eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ ≤
      (1 / 200000 : ℝ) * (Real.exp (-x ^ 2 / 2) * E) := by
    rw [hden_eq, show D * x * Real.exp (-x ^ 2 / 2) * SF * E =
      (D * x * SF) * (Real.exp (-x ^ 2 / 2) * E) by ring]
    exact mul_le_mul_of_nonneg_right hfac (mul_pos hexp_pos hE_pos).le
  rw [eqPiAkjEquiRhs_def, lt_div_iff₀ hden_pos, eqPiAkjNum_def]
  change 100 * eqPiAkjDenom net πl πf err k j d β₁₀ β₂₀ <
    Real.exp (-x ^ 2 / 2) * E + γ * net.cycles k j r
  linarith

private lemma gaussianReal_zero_one_abs_ge_ge_99_100 {x : ℝ} (hx : x ≤ 1 / 100) :
    (99 / 100 : ℝ) ≤ (gaussianReal 0 1).real {h : ℝ | x ≤ |h|} := by
  let S : Set ℝ := {h : ℝ | x ≤ |h|}
  let I : Set ℝ := Set.Icc (-1 / 100 : ℝ) (1 / 100)
  have hmS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hsub : Sᶜ ⊆ I := by
    intro h hh
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh
    have h1 := abs_le.mp (hh.le.trans hx)
    exact Set.mem_Icc.mpr ⟨by linarith, h1.2⟩
  have hmI : MeasurableSet I := measurableSet_Icc
  have hI_eq : (gaussianReal 0 1).real I = ∫ t in I, gaussianPDFReal 0 1 t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero I,
      ENNReal.toReal_ofReal (setIntegral_nonneg hmI fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)]
  have hpt : ∀ t ∈ I, gaussianPDFReal 0 1 t ≤ (1 / 2 : ℝ) := by
    intro t _
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : (2 : ℝ) < √(2 * Real.pi) := by
      have hpi := Real.pi_gt_three
      calc (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      have := (inv_lt_inv₀ (by positivity) (by positivity)).mpr hsqrt; linarith
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    exact (mul_le_mul hinv hexp (by positivity) (by norm_num)).trans_eq (by ring)
  have hI_le : (gaussianReal 0 1).real I ≤ 1 / 100 := by
    rw [hI_eq]
    calc ∫ t in I, gaussianPDFReal 0 1 t
      _ ≤ ∫ _t in I, (1 / 2 : ℝ) := setIntegral_mono_on
          (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) hmI hpt
      _ = volume.real I * (1 / 2 : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ = 1 / 100 := by simp [I]; norm_num
  have hcompl : (gaussianReal 0 1).real Sᶜ ≤ (gaussianReal 0 1).real I := measureReal_mono hsub
  have hadd := probReal_add_probReal_compl (μ := gaussianReal 0 1) hmS
  linarith

private lemma succProb_ge_99_100_of_threshold [Fintype ιK] [Fintype ιJ] [Fintype ιD]
    [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (hStand : net.StandingAssumptions) (hσ : net.channelScale = 1)
    (hβ₁ : net.beta1 πf k j < net.delayMax)
    (hx0 : 0 ≤ net.thresholdXkj πl πf k j) (hxu : net.thresholdXkj πl πf k j ≤ 1 / 100) :
    (99 / 100 : ℝ) ≤ (gaussianReal 0 1).real
        {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} ∧
      (99 / 100 : ℝ) ≤ Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) := by
  have hLaw : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg _⟩) (gaussianReal 0 1) := by
    have hvar : (⟨net.channelScale ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; simp [hσ]
    rw [hvar]; exact HasLaw.id
  have heq : (gaussianReal 0 1).real
      {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} =
      (gaussianReal 0 1).real {h : ℝ | net.channelScale * net.thresholdXkj πl πf k j ≤ |h|} :=
    net.reasoningSuccessProb_eq_abs_ge (gaussianReal 0 1) πl πf k j id hLaw hStand hβ₁
  refine ⟨?_, ?_⟩
  · rw [heq]; simpa [hσ, one_mul] using gaussianReal_zero_one_abs_ge_ge_99_100 hxu
  · have hexp_ge := Real.add_one_le_exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2)
    have hx2 : (net.thresholdXkj πl πf k j) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
    linarith

/-- Concrete 1-TX, 1-RX, 1-concept semantic network with `rxPower = 100` and mode errors
`(10, 10, 1)` used to refute the RX equilibrium update in the one-concept setting. -/
noncomputable def lemma3Network1D :
    SemanticNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 2) (Fin 2) where
  relevance := fun _ _ _ ↦ 1
  cycles := fun _ _ _ ↦ 1
  localCap := fun _ ↦ 10
  ccCap := 100
  ccReserved := fun _ ↦ 20
  bandwidth := 1
  rxPower := fun _ ↦ 100
  noisePSD := 1
  channelScale := 1
  symbolPeriod := 1
  dropPenalty := 10
  failPenalty := 10
  delayMax := 10
  alpha1 := 1 / 2
  alpha2 := 1 / 2
  txBits := fun a ↦ (a.val : ℝ) + 1
  channelDist := fun _ _ _ ↦ StdSimplex.barycenter
  channelLik := fun _ _ _ ↦ 1 / 2
  modeError := fun d _ _ _ ↦ if d = 2 then 1 else 10

/-- Standing-assumptions and joint feasibility witness for `lemma3Network1D`. -/
theorem lemma3Network1D_standingAssumptions :
    lemma3Network1D.StandingAssumptions ∧
      ∃ (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2))
        (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)),
        lemma3Network1D.IsTxFeasible πl ∧ lemma3Network1D.IsRxFeasible πf := by
  constructor
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; dsimp [lemma3Network1D]
    all_goals first | (split_ifs <;> norm_num) | positivity | norm_num [Fin.sum_univ_one]
  · refine ⟨fun _ _ ↦ StdSimplex.single 0, fun _ _ ↦ StdSimplex.single 2, ?_, ?_⟩
    · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
      simp [lemma3Network1D, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
    · simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
        SemanticNetwork.rxCcComputeLoad_def, lemma3Network1D, StdSimplex.weights_single]
      norm_num

private lemma lemma3Network1D_beta1_bounds (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    0 ≤ lemma3Network1D.beta1 πf 0 0 ∧ lemma3Network1D.beta1 πf 0 0 ≤ 1 / 20 := by
  rw [SemanticNetwork.beta1_def]; dsimp [lemma3Network1D]; simp only [Fin.sum_univ_one]
  have h0 : (0 : ℝ) ≤ (πf 0 0).weights 0 := (πf 0 0).nonneg 0
  have h1 : (0 : ℝ) ≤ (πf 0 0).weights 1 := (πf 0 0).nonneg 1
  have h2 : (0 : ℝ) ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
  have h3 : (0 : ℝ) ≤ (πf 0 0).weights 3 := (πf 0 0).nonneg 3
  have hsum := simplex_sum_weights (πf 0 0); rw [Fin.sum_univ_four] at hsum
  constructor <;> linarith

private lemma lemma3Network1D_beta2_bounds
    (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2)) (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    0 ≤ lemma3Network1D.beta2 πl πf 0 0 ∧ lemma3Network1D.beta2 πl πf 0 0 ≤ 1 := by
  rw [SemanticNetwork.beta2_def]
  simp only [SemanticNetwork.txExpectedBits_def, lemma3Network1D, Fin.sum_univ_one,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_mul]
  norm_num
  have h0 : (0 : ℝ) ≤ (πl 0 0).weights 0 := (πl 0 0).nonneg 0
  have h1 : (0 : ℝ) ≤ (πl 0 0).weights 1 := (πl 0 0).nonneg 1
  have hsuml := simplex_sum_weights (πl 0 0); rw [Fin.sum_univ_two] at hsuml
  have hw2_0 : (0 : ℝ) ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
  have hw2_1 := simplex_weight_le_one (πf 0 0) 2
  have hbits_ge : (1 : ℝ) ≤ (πl 0 0).weights 0 + (πl 0 0).weights 1 * 2 := by linarith
  have hbits_le : (πl 0 0).weights 0 + (πl 0 0).weights 1 * 2 ≤ 2 := by linarith
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hw2_0) (by linarith), by nlinarith⟩

private lemma lemma3Network1D_rxUtility_eq_ten_of_weight2_zero
    (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) (hw2 : (πf 0 0).weights 2 = 0)
    (succProb : Fin 1 → Fin 1 → ℝ) :
    lemma3Network1D.rxUtility πf succProb 0 = 10 := by
  rw [SemanticNetwork.rxUtility_def]
  simp only [SemanticNetwork.reconError_def, lemma3Network1D, Fin.sum_univ_one, one_mul, hw2,
    zero_mul, add_zero]
  have h02 : ((0 : Fin 3) ≠ 2) := by decide
  have h12 : ((1 : Fin 3) ≠ 2) := by decide
  simp only [h02, h12, ↓reduceIte]
  have hsum := simplex_sum_weights (πf 0 0); rw [Fin.sum_univ_four, hw2] at hsum
  linear_combination 10 * succProb 0 0 * hsum

private lemma lemma3Network1D_piOpt_bounds :
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πfOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
    lemma3Network1D.IsTxFeasible πl₀ ∧
    lemma3Network1D.IsRxFeasible πfOpt ∧
    lemma3Network1D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
      {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πfOpt 0 0 h ≤ lemma3Network1D.delayMax}) 0 < 2 ∧
    lemma3Network1D.rxUtility πfOpt (fun _ _ ↦
      Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 < 2 := by
  intro πl₀ πfOpt
  obtain ⟨hStand, _⟩ := lemma3Network1D_standingAssumptions
  have hTx : lemma3Network1D.IsTxFeasible πl₀ := by
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp [lemma3Network1D, πl₀, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
  have hRx : lemma3Network1D.IsRxFeasible πfOpt := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma3Network1D, πfOpt, StdSimplex.weights_single]
    norm_num
  have hβ₁_lt : lemma3Network1D.beta1 πfOpt 0 0 < lemma3Network1D.delayMax := by
    have : lemma3Network1D.delayMax = 10 := rfl; linarith [(lemma3Network1D_beta1_bounds πfOpt).2]
  have ⟨hx0, hxu⟩ := threshold_le_one_hundredth_of_bounds lemma3Network1D πl₀ πfOpt 0 0 rfl rfl rfl
    rfl (by have : lemma3Network1D.delayMax = 10 := rfl
            linarith [(lemma3Network1D_beta1_bounds πfOpt).2])
    (lemma3Network1D_beta2_bounds πl₀ πfOpt).1
    (by linarith [(lemma3Network1D_beta2_bounds πl₀ πfOpt).2])
  obtain ⟨hp_exact, hp_chernoff⟩ :=
    succProb_ge_99_100_of_threshold lemma3Network1D πl₀ πfOpt 0 0 hStand rfl hβ₁_lt hx0 hxu
  have hrecon : lemma3Network1D.reconError πfOpt 0 0 = 1 := by
    rw [SemanticNetwork.reconError_def]; simp [lemma3Network1D, πfOpt, StdSimplex.weights_single]
  have hfail : lemma3Network1D.failPenalty = 10 := rfl
  have hlin : ∀ p : ℝ, 99 / 100 ≤ p → p * 1 + (1 - p) * 10 < 2 := fun p hp ↦ by linarith
  refine ⟨hTx, hRx, ?_, ?_⟩
  · rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_one, hrecon, hfail]; exact hlin _ hp_exact
  · rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_one, hrecon, hfail]; exact hlin _ hp_chernoff

/-- One-concept disproof of the claimed RX equilibrium update for `0 ≤ γ`: on `lemma3Network1D`,
for any RX strategy `πf`, any `0 ≤ γ`, any expansion point `(πl0, πf0)`, any mode `d : Fin 2`,
and any nonnegative error vector `err`, either `eqPiAkjDenom = 0` (which for `0 < err 0` occurs
only when `(πf 0 0).weights 2 = 0` or `d = 0 ∧ beta2 πl0 πf0 0 0 = 0`, and whenever
`(πf 0 0).weights 2 = 0`, `πf` is strictly suboptimal under both exact Gaussian success
probabilities and the Gaussian tail Chernoff bound) or `100 < eqPiAkjEquiRhs`, contradicting
probability bounds and forcing the mode-3 weight negative. -/
theorem lemma3_disproof_1D_nonneg_gamma :
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πfOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
    lemma3Network1D.StandingAssumptions ∧
    lemma3Network1D.IsTxFeasible πl₀ ∧
    lemma3Network1D.IsRxFeasible πfOpt ∧
    ∀ (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4))
      (πl0 : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2))
      (πf0 : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4))
      (d : Fin 2) (err : Fin 1 → ℝ) (γ : ℝ),
      (∀ r, 0 ≤ err r) → 0 ≤ γ →
      let β₁₀ := lemma3Network1D.beta1 πf0 0 0
      let β₂₀ := lemma3Network1D.beta2 πl0 πf0 0 0
      ((eqPiAkjDenom lemma3Network1D πl₀ πf err 0 0 d β₁₀ β₂₀ = 0 ∧
        (0 < err 0 → (πf 0 0).weights 2 = 0 ∨ (d = 0 ∧ β₂₀ = 0)) ∧
        ((πf 0 0).weights 2 = 0 →
          lemma3Network1D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
            {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πfOpt 0 0 h ≤
              lemma3Network1D.delayMax}) 0 <
            lemma3Network1D.rxUtility πf (fun _ _ ↦ (gaussianReal 0 1).real
              {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πf 0 0 h ≤
                lemma3Network1D.delayMax}) 0 ∧
          lemma3Network1D.rxUtility πfOpt (fun _ _ ↦
            Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 <
            lemma3Network1D.rxUtility πf (fun _ _ ↦
              Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πf 0 0) ^ 2 / 2)) 0)) ∨
       (eqPiAkjDenom lemma3Network1D πl₀ πf err 0 0 d β₁₀ β₂₀ ≠ 0 ∧
        100 < eqPiAkjEquiRhs lemma3Network1D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ ∧
        (πf 0 0).weights (if d = 0 then 1 else 2) ≠
          eqPiAkjEquiRhs lemma3Network1D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ ∧
        ∀ p₀ p₁ p₂ : ℝ, 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ →
          (if d = 0 then p₁ else p₂) =
            eqPiAkjEquiRhs lemma3Network1D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ →
          1 - (p₀ + p₁ + p₂) < 0)) := by
  intro πl₀ πfOpt
  obtain ⟨hStand, _⟩ := lemma3Network1D_standingAssumptions
  obtain ⟨hTx₀, hRxOpt, hOptG, hOptC⟩ := lemma3Network1D_piOpt_bounds
  refine ⟨hStand, hTx₀, hRxOpt, ?_⟩
  intro πf πl0 πf0 d err γ herr hγ β₁₀ β₂₀
  have hsubopt : (πf 0 0).weights 2 = 0 →
      lemma3Network1D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
        {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πfOpt 0 0 h ≤
          lemma3Network1D.delayMax}) 0 <
        lemma3Network1D.rxUtility πf (fun _ _ ↦ (gaussianReal 0 1).real
          {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πf 0 0 h ≤
            lemma3Network1D.delayMax}) 0 ∧
      lemma3Network1D.rxUtility πfOpt (fun _ _ ↦
        Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 <
        lemma3Network1D.rxUtility πf (fun _ _ ↦
          Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πf 0 0) ^ 2 / 2)) 0 := fun hw2 ↦ by
    rw [lemma3Network1D_rxUtility_eq_ten_of_weight2_zero πf hw2,
      lemma3Network1D_rxUtility_eq_ten_of_weight2_zero πf hw2]
    exact ⟨by linarith, by linarith⟩
  have hβ₁₀_lt : β₁₀ < lemma3Network1D.delayMax := by
    have : lemma3Network1D.delayMax = 10 := rfl; linarith [(lemma3Network1D_beta1_bounds πf0).2]
  have hβ₁_lt : lemma3Network1D.beta1 πf 0 0 < lemma3Network1D.delayMax := by
    have : lemma3Network1D.delayMax = 10 := rfl; linarith [(lemma3Network1D_beta1_bounds πf).2]
  have ⟨hx0, hxu⟩ := threshold_le_one_hundredth_of_bounds lemma3Network1D πl₀ πf 0 0 rfl rfl rfl
    rfl (by have : lemma3Network1D.delayMax = 10 := rfl
            linarith [(lemma3Network1D_beta1_bounds πf).2])
    (lemma3Network1D_beta2_bounds πl₀ πf).1
    (by linarith [(lemma3Network1D_beta2_bounds πl₀ πf).2])
  have ⟨hD0, hDu⟩ := deriv_le_one_four_hundredth_of_bounds lemma3Network1D 0 d β₁₀ β₂₀ rfl rfl rfl
    rfl (by have : lemma3Network1D.delayMax = 10 := rfl
            linarith [(lemma3Network1D_beta1_bounds πf0).2])
    (lemma3Network1D_beta2_bounds πl0 πf0).1
    (by linarith [(lemma3Network1D_beta2_bounds πl0 πf0).2])
  by_cases hden0 : eqPiAkjDenom lemma3Network1D πl₀ πf err 0 0 d β₁₀ β₂₀ = 0
  · refine Or.inl ⟨hden0, fun herr_pos ↦ ?_, hsubopt⟩
    have hSF : 0 < ∑ r' : Fin 1, lemma3Network1D.channelLik 0 0 r' *
        (lemma3Network1D.cycles 0 0 r' / lemma3Network1D.localCap 0) := by
      dsimp [lemma3Network1D]; norm_num
    have hErr : 0 < ∑ r' : Fin 1,
        lemma3Network1D.channelLik 0 0 r' * lemma3Network1D.relevance 0 0 r' * err r' := by
      dsimp [lemma3Network1D]; simp; linarith
    rcases eqPiAkjDenom_eq_zero_imp lemma3Network1D πl₀ πf err 0 0 d β₁₀ β₂₀
        (by dsimp [lemma3Network1D]; norm_num) (by dsimp [lemma3Network1D]; norm_num)
        (by dsimp [lemma3Network1D]; norm_num) (by dsimp [lemma3Network1D]; norm_num)
        hβ₁₀_lt hβ₁_lt (lemma3Network1D_beta2_bounds πl₀ πf).1 hSF hErr hden0 with hβ₂ | h0
    · rw [SemanticNetwork.beta2_def] at hβ₂
      simp only [SemanticNetwork.txExpectedBits_def, lemma3Network1D, πl₀, Fin.sum_univ_one,
        Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm), Fin.val_zero, zero_mul, add_zero,
        one_mul] at hβ₂
      exact Or.inl (by linarith)
    · exact Or.inr h0
  · refine Or.inr ⟨hden0, ?_⟩
    have hSF_eq : ∑ r' : Fin 1, lemma3Network1D.channelLik 0 0 r' *
        (lemma3Network1D.cycles 0 0 r' / lemma3Network1D.localCap 0) = 1 / 20 := by
      dsimp [lemma3Network1D]; norm_num
    have hE0 : 0 ≤ ∑ r' : Fin 1,
        lemma3Network1D.channelLik 0 0 r' * lemma3Network1D.relevance 0 0 r' * err r' := by
      dsimp [lemma3Network1D]; simp; linarith [herr 0]
    have hγF : 0 ≤ γ * lemma3Network1D.cycles 0 0 0 := by dsimp [lemma3Network1D]; linarith
    have hrhs_gt := eqPiAkjEquiRhs_gt_100_of_bounds lemma3Network1D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ
      hD0 hDu hx0 hxu (by rw [hSF_eq]; norm_num) (hSF_eq.le.trans (by norm_num)) hE0 hγF hden0
    refine ⟨hrhs_gt, ?_, fun p₀ p₁ p₂ hp₀ hp₁ hp₂ hp_eq ↦ ?_⟩
    · intro heq; have hle := simplex_weight_le_one (πf 0 0) (if d = 0 then 1 else 2); linarith
    · rcases (by fin_cases d <;> simp : d = 0 ∨ d = 1) with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hp_eq; linarith
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hp_eq; linarith

/-- Concrete 1-TX, 1-RX, 2-concept semantic network with distinct concept cycle demands `1` and
`2` used to refute the RX equilibrium update for arbitrary (even negative) multipliers `γ`. -/
noncomputable def lemma3Network2D :
    SemanticNetwork (Fin 1) (Fin 1) (Fin 2) (Fin 2) (Fin 2) where
  relevance := fun _ _ _ ↦ 1 / 2
  cycles := fun _ _ r ↦ if r = 0 then (1 : ℝ) else 2
  localCap := fun _ ↦ 10
  ccCap := 100
  ccReserved := fun _ ↦ 20
  bandwidth := 1
  rxPower := fun _ ↦ 100
  noisePSD := 1
  channelScale := 1
  symbolPeriod := 1
  dropPenalty := 10
  failPenalty := 10
  delayMax := 10
  alpha1 := 1 / 2
  alpha2 := 1 / 2
  txBits := fun a ↦ (a.val : ℝ) + 1
  channelDist := fun _ _ _ ↦ StdSimplex.barycenter
  channelLik := fun _ _ _ ↦ 1 / 2
  modeError := fun d _ _ _ ↦ if d = 2 then 1 else 10

/-- Standing-assumptions and joint feasibility witness for `lemma3Network2D`. -/
theorem lemma3Network2D_standingAssumptions :
    lemma3Network2D.StandingAssumptions ∧
      ∃ (πl : Fin 1 → Fin 2 → StdSimplex ℝ (Fin 2))
        (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)),
        lemma3Network2D.IsTxFeasible πl ∧ lemma3Network2D.IsRxFeasible πf := by
  constructor
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; dsimp [lemma3Network2D]
    all_goals first | (split_ifs <;> norm_num) | positivity | norm_num [Fin.sum_univ_one]
  · refine ⟨fun _ _ ↦ StdSimplex.single 0, fun _ _ ↦ StdSimplex.single 2, ?_, ?_⟩
    · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
      simp [lemma3Network2D, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
    · simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
        SemanticNetwork.rxCcComputeLoad_def, lemma3Network2D, StdSimplex.weights_single,
        Fin.sum_univ_two]
      norm_num

private lemma lemma3Network2D_beta1_bounds (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    0 ≤ lemma3Network2D.beta1 πf 0 0 ∧ lemma3Network2D.beta1 πf 0 0 ≤ 3 / 20 := by
  rw [SemanticNetwork.beta1_def]; dsimp [lemma3Network2D]; simp only [Fin.sum_univ_two, ite_true]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have h0 : (0 : ℝ) ≤ (πf 0 0).weights 0 := (πf 0 0).nonneg 0
  have h1 : (0 : ℝ) ≤ (πf 0 0).weights 1 := (πf 0 0).nonneg 1
  have h2 : (0 : ℝ) ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
  have h3 : (0 : ℝ) ≤ (πf 0 0).weights 3 := (πf 0 0).nonneg 3
  have hsum := simplex_sum_weights (πf 0 0); rw [Fin.sum_univ_four] at hsum
  constructor <;> linarith

private lemma lemma3Network2D_beta2_bounds
    (πl : Fin 1 → Fin 2 → StdSimplex ℝ (Fin 2)) (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    0 ≤ lemma3Network2D.beta2 πl πf 0 0 ∧ lemma3Network2D.beta2 πl πf 0 0 ≤ 2 := by
  rw [SemanticNetwork.beta2_def]
  simp only [SemanticNetwork.txExpectedBits_def, lemma3Network2D, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one]
  norm_num
  have hbits : ∀ r : Fin 2, 0 ≤ (πl 0 r).weights 0 + (πl 0 r).weights 1 * 2 ∧
      (πl 0 r).weights 0 + (πl 0 r).weights 1 * 2 ≤ 2 := fun r ↦ by
    have ha0 : (0 : ℝ) ≤ (πl 0 r).weights 0 := (πl 0 r).nonneg 0
    have ha1 : (0 : ℝ) ≤ (πl 0 r).weights 1 := (πl 0 r).nonneg 1
    have hsum := simplex_sum_weights (πl 0 r); rw [Fin.sum_univ_two] at hsum
    constructor <;> linarith
  have hw2_0 : (0 : ℝ) ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
  have hw2_1 := simplex_weight_le_one (πf 0 0) 2
  exact ⟨add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hw2_0) (mul_nonneg (by norm_num) (hbits 0).1))
    (mul_nonneg (mul_nonneg (by norm_num) hw2_0) (mul_nonneg (by norm_num) (hbits 1).1)),
    by nlinarith [(hbits 0).1, (hbits 0).2, (hbits 1).1, (hbits 1).2]⟩

private lemma lemma3Network2D_subopt_of_weight2_zero
    (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) (hw2 : (πf 0 0).weights 2 = 0) :
    let πl₀ : Fin 1 → Fin 2 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πfOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
    lemma3Network2D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
      {h : ℝ | lemma3Network2D.reasoningDelay πl₀ πfOpt 0 0 h ≤ lemma3Network2D.delayMax}) 0 <
      lemma3Network2D.rxUtility πf (fun _ _ ↦ (gaussianReal 0 1).real
        {h : ℝ | lemma3Network2D.reasoningDelay πl₀ πf 0 0 h ≤ lemma3Network2D.delayMax}) 0 ∧
    lemma3Network2D.rxUtility πfOpt (fun _ _ ↦
      Real.exp (-(lemma3Network2D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 <
      lemma3Network2D.rxUtility πf (fun _ _ ↦
        Real.exp (-(lemma3Network2D.thresholdXkj πl₀ πf 0 0) ^ 2 / 2)) 0 := by
  intro πl₀ πfOpt
  obtain ⟨hStand, _⟩ := lemma3Network2D_standingAssumptions
  have hutil_pi : ∀ succProb : Fin 1 → Fin 1 → ℝ,
      0 ≤ succProb 0 0 → 10 ≤ lemma3Network2D.rxUtility πf succProb 0 := by
    intro succProb hs0
    rw [SemanticNetwork.rxUtility_def]
    simp only [SemanticNetwork.reconError_def, lemma3Network2D, Fin.sum_univ_one,
      Fin.sum_univ_two, hw2, zero_mul, add_zero]
    have h02 : ((0 : Fin 3) ≠ 2) := by decide
    have h12 : ((1 : Fin 3) ≠ 2) := by decide
    simp only [h02, h12, ↓reduceIte]
    have hsum := simplex_sum_weights (πf 0 0); rw [Fin.sum_univ_four, hw2] at hsum
    have hrecon10 : (πf 0 0).weights 0 * (1 / 2 * 10 + 1 / 2 * 10) +
        (πf 0 0).weights 1 * (1 / 2 * 10 + 1 / 2 * 10) +
        (πf 0 0).weights 3 * (1 / 2 * 10 + 1 / 2 * 10) = 10 := by linear_combination 10 * hsum
    rw [hrecon10]; linarith
  have hβ₁_opt : lemma3Network2D.beta1 πfOpt 0 0 < lemma3Network2D.delayMax := by
    have : lemma3Network2D.delayMax = 10 := rfl; linarith [(lemma3Network2D_beta1_bounds πfOpt).2]
  have ⟨hx0_opt, hxu_opt⟩ := threshold_le_one_hundredth_of_bounds lemma3Network2D πl₀ πfOpt 0 0 rfl
    rfl rfl rfl (by have : lemma3Network2D.delayMax = 10 := rfl
                    linarith [(lemma3Network2D_beta1_bounds πfOpt).2])
    (lemma3Network2D_beta2_bounds πl₀ πfOpt).1 (lemma3Network2D_beta2_bounds πl₀ πfOpt).2
  obtain ⟨hp_exact, hp_chernoff⟩ :=
    succProb_ge_99_100_of_threshold lemma3Network2D πl₀ πfOpt 0 0 hStand rfl hβ₁_opt hx0_opt hxu_opt
  have hrecon_opt : lemma3Network2D.reconError πfOpt 0 0 = 1 := by
    rw [SemanticNetwork.reconError_def]; simp [lemma3Network2D, πfOpt, StdSimplex.weights_single]
  have hfail : lemma3Network2D.failPenalty = 10 := rfl
  have hlin : ∀ p : ℝ, 99 / 100 ≤ p → p * 1 + (1 - p) * 10 < 10 := fun p hp ↦ by linarith
  have hopt_G : lemma3Network2D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
      {h : ℝ | lemma3Network2D.reasoningDelay πl₀ πfOpt 0 0 h ≤
        lemma3Network2D.delayMax}) 0 < 10 := by
    rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_one, hrecon_opt, hfail]; exact hlin _ hp_exact
  have hopt_C : lemma3Network2D.rxUtility πfOpt (fun _ _ ↦
      Real.exp (-(lemma3Network2D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 < 10 := by
    rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_one, hrecon_opt, hfail]
    exact hlin _ hp_chernoff
  exact ⟨lt_of_lt_of_le hopt_G (hutil_pi _ measureReal_nonneg),
    lt_of_lt_of_le hopt_C (hutil_pi _ (Real.exp_pos _).le)⟩

/-- Two-concept disproof of the claimed RX equilibrium update for arbitrary multipliers `γ : ℝ`
(without sign restriction): on `lemma3Network2D`, for any `πf`, any `γ : ℝ`, any expansion point
`(πl0, πf0)`, any mode `d : Fin 2`, and any nonnegative error vector `err`, either
`eqPiAkjDenom = 0` (forcing `(πf 0 0).weights 2 = 0` or `d = 0 ∧ beta2 πl0 πf0 0 0 = 0` when
`0 < err 0 + err 1`, and strictly suboptimal `rxUtility` whenever `(πf 0 0).weights 2 = 0`) or
`eqPiAkjEquiRhs` cannot match `(πf 0 0).weights` for both `r = 0` and `r = 1` (since equating
them forces `γ = 0`, driving the common RHS strictly above `100`). -/
theorem lemma3_disproof_2D_arbitrary_gamma :
    let πl₀ : Fin 1 → Fin 2 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πfOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
    lemma3Network2D.StandingAssumptions ∧
    lemma3Network2D.IsTxFeasible πl₀ ∧
    lemma3Network2D.IsRxFeasible πfOpt ∧
    ∀ (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4))
      (πl0 : Fin 1 → Fin 2 → StdSimplex ℝ (Fin 2))
      (πf0 : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4))
      (d : Fin 2) (err : Fin 2 → ℝ) (γ : ℝ),
      (∀ r, 0 ≤ err r) →
      let β₁₀ := lemma3Network2D.beta1 πf0 0 0
      let β₂₀ := lemma3Network2D.beta2 πl0 πf0 0 0
      ((eqPiAkjDenom lemma3Network2D πl₀ πf err 0 0 d β₁₀ β₂₀ = 0 ∧
        (0 < err 0 + err 1 → (πf 0 0).weights 2 = 0 ∨ (d = 0 ∧ β₂₀ = 0)) ∧
        ((πf 0 0).weights 2 = 0 →
          lemma3Network2D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
            {h : ℝ | lemma3Network2D.reasoningDelay πl₀ πfOpt 0 0 h ≤
              lemma3Network2D.delayMax}) 0 <
            lemma3Network2D.rxUtility πf (fun _ _ ↦ (gaussianReal 0 1).real
              {h : ℝ | lemma3Network2D.reasoningDelay πl₀ πf 0 0 h ≤
                lemma3Network2D.delayMax}) 0 ∧
          lemma3Network2D.rxUtility πfOpt (fun _ _ ↦
            Real.exp (-(lemma3Network2D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 <
            lemma3Network2D.rxUtility πf (fun _ _ ↦
              Real.exp (-(lemma3Network2D.thresholdXkj πl₀ πf 0 0) ^ 2 / 2)) 0)) ∨
       (eqPiAkjDenom lemma3Network2D πl₀ πf err 0 0 d β₁₀ β₂₀ ≠ 0 ∧
        ¬ (∀ r : Fin 2, (πf 0 0).weights (if d = 0 then 1 else 2) =
            eqPiAkjEquiRhs lemma3Network2D πl₀ πf err 0 0 d r β₁₀ β₂₀ γ))) := by
  intro πl₀ πfOpt
  obtain ⟨hStand, _⟩ := lemma3Network2D_standingAssumptions
  have hTx₀ : lemma3Network2D.IsTxFeasible πl₀ := by
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp [lemma3Network2D, πl₀, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
  have hRxOpt : lemma3Network2D.IsRxFeasible πfOpt := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, lemma3Network2D, πfOpt, StdSimplex.weights_single,
      Fin.sum_univ_two]
    norm_num
  refine ⟨hStand, hTx₀, hRxOpt, ?_⟩
  intro πf πl0 πf0 d err γ herr β₁₀ β₂₀
  have hβ₁₀_lt : β₁₀ < lemma3Network2D.delayMax := by
    have : lemma3Network2D.delayMax = 10 := rfl; linarith [(lemma3Network2D_beta1_bounds πf0).2]
  have hβ₁_lt : lemma3Network2D.beta1 πf 0 0 < lemma3Network2D.delayMax := by
    have : lemma3Network2D.delayMax = 10 := rfl; linarith [(lemma3Network2D_beta1_bounds πf).2]
  have ⟨hx0, hxu⟩ := threshold_le_one_hundredth_of_bounds lemma3Network2D πl₀ πf 0 0 rfl rfl rfl
    rfl (by have : lemma3Network2D.delayMax = 10 := rfl
            linarith [(lemma3Network2D_beta1_bounds πf).2])
    (lemma3Network2D_beta2_bounds πl₀ πf).1 (lemma3Network2D_beta2_bounds πl₀ πf).2
  have ⟨hD0, hDu⟩ := deriv_le_one_four_hundredth_of_bounds lemma3Network2D 0 d β₁₀ β₂₀ rfl rfl rfl
    rfl (by have : lemma3Network2D.delayMax = 10 := rfl
            linarith [(lemma3Network2D_beta1_bounds πf0).2])
    (lemma3Network2D_beta2_bounds πl0 πf0).1 (lemma3Network2D_beta2_bounds πl0 πf0).2
  by_cases hden0 : eqPiAkjDenom lemma3Network2D πl₀ πf err 0 0 d β₁₀ β₂₀ = 0
  · refine Or.inl ⟨hden0, fun herr_pos ↦ ?_, lemma3Network2D_subopt_of_weight2_zero πf⟩
    have hSF : 0 < ∑ r' : Fin 2, lemma3Network2D.channelLik 0 0 r' *
        (lemma3Network2D.cycles 0 0 r' / lemma3Network2D.localCap 0) := by
      dsimp [lemma3Network2D]; simp [Fin.sum_univ_two]; norm_num
    have hErr : 0 < ∑ r' : Fin 2,
        lemma3Network2D.channelLik 0 0 r' * lemma3Network2D.relevance 0 0 r' * err r' := by
      dsimp [lemma3Network2D]; simp [Fin.sum_univ_two]; linarith
    rcases eqPiAkjDenom_eq_zero_imp lemma3Network2D πl₀ πf err 0 0 d β₁₀ β₂₀
        (by dsimp [lemma3Network2D]; norm_num) (by dsimp [lemma3Network2D]; norm_num)
        (by dsimp [lemma3Network2D]; norm_num) (by dsimp [lemma3Network2D]; norm_num)
        hβ₁₀_lt hβ₁_lt (lemma3Network2D_beta2_bounds πl₀ πf).1 hSF hErr hden0 with hβ₂ | h0
    · rw [SemanticNetwork.beta2_def] at hβ₂
      simp only [SemanticNetwork.txExpectedBits_def, lemma3Network2D, πl₀, Fin.sum_univ_two,
        StdSimplex.weights_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm), Fin.val_zero, zero_mul, add_zero,
        one_mul] at hβ₂
      exact Or.inl (by linarith)
    · exact Or.inr h0
  · refine Or.inr ⟨hden0, fun hAll ↦ ?_⟩
    have heq_rhs : eqPiAkjEquiRhs lemma3Network2D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ =
        eqPiAkjEquiRhs lemma3Network2D πl₀ πf err 0 0 d 1 β₁₀ β₂₀ γ :=
      (hAll 0).symm.trans (hAll 1)
    rw [eqPiAkjEquiRhs_def, eqPiAkjEquiRhs_def, div_eq_div_iff hden0 hden0] at heq_rhs
    have hnum_eq := mul_right_cancel₀ hden0 heq_rhs
    rw [eqPiAkjNum_def, eqPiAkjNum_def] at hnum_eq; dsimp [lemma3Network2D] at hnum_eq
    have hγ0 : γ = 0 := by linarith
    have hSF_eq : ∑ r' : Fin 2, lemma3Network2D.channelLik 0 0 r' *
        (lemma3Network2D.cycles 0 0 r' / lemma3Network2D.localCap 0) = 3 / 20 := by
      dsimp [lemma3Network2D]; simp only [Fin.sum_univ_two, ite_true]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; norm_num
    have hE0 : 0 ≤ ∑ r' : Fin 2,
        lemma3Network2D.channelLik 0 0 r' * lemma3Network2D.relevance 0 0 r' * err r' := by
      dsimp [lemma3Network2D]; simp only [Fin.sum_univ_two]; linarith [herr 0, herr 1]
    have hγF : 0 ≤ γ * lemma3Network2D.cycles 0 0 0 := by rw [hγ0, zero_mul]
    have hrhs_gt := eqPiAkjEquiRhs_gt_100_of_bounds lemma3Network2D πl₀ πf err 0 0 d 0 β₁₀ β₂₀ γ
      hD0 hDu hx0 hxu (by rw [hSF_eq]; norm_num) (hSF_eq.le.trans (by norm_num)) hE0 hγF hden0
    have hle := simplex_weight_le_one (πf 0 0) (if d = 0 then 1 else 2)
    linarith [hAll 0]

/-- Disproof of fixing mode `0`: on `lemma3Network1D`, any RX strategy with
`(πf 0 0).weights 0 = 1` forces `(πf 0 0).weights 2 = 0` and suffers `rxUtility = 10`, whereas the
feasible CC-reasoning strategy `StdSimplex.single 2` achieves `rxUtility < 2` under both the exact
Gaussian delay law and the Gaussian tail Chernoff bound. -/
theorem lemma3_disproof_mode0_fixed_suboptimal :
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πfOpt : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
    lemma3Network1D.StandingAssumptions ∧
    lemma3Network1D.IsTxFeasible πl₀ ∧
    lemma3Network1D.IsRxFeasible πfOpt ∧
    lemma3Network1D.rxUtility πfOpt (fun _ _ ↦ (gaussianReal 0 1).real
      {h : ℝ | lemma3Network1D.reasoningDelay πl₀ πfOpt 0 0 h ≤ lemma3Network1D.delayMax}) 0 < 2 ∧
    lemma3Network1D.rxUtility πfOpt (fun _ _ ↦
      Real.exp (-(lemma3Network1D.thresholdXkj πl₀ πfOpt 0 0) ^ 2 / 2)) 0 < 2 ∧
    ∀ (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) (succProb : Fin 1 → Fin 1 → ℝ),
      (πf 0 0).weights 0 = 1 →
      (πf 0 0).weights 2 = 0 ∧
      lemma3Network1D.rxUtility πf succProb 0 = 10 := by
  intro πl₀ πfOpt
  obtain ⟨hStand, _⟩ := lemma3Network1D_standingAssumptions
  obtain ⟨hTx₀, hRxOpt, hOptG, hOptC⟩ := lemma3Network1D_piOpt_bounds
  refine ⟨hStand, hTx₀, hRxOpt, hOptG, hOptC, fun πf succProb hw0 ↦ ?_⟩
  have hsum := simplex_sum_weights (πf 0 0); rw [Fin.sum_univ_four, hw0] at hsum
  have hw2 : (πf 0 0).weights 2 = 0 := by
    have h1 : (0 : ℝ) ≤ (πf 0 0).weights 1 := (πf 0 0).nonneg 1
    have h2 : (0 : ℝ) ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
    have h3 : (0 : ℝ) ≤ (πf 0 0).weights 3 := (πf 0 0).nonneg 3
    linarith
  exact ⟨hw2, lemma3Network1D_rxUtility_eq_ten_of_weight2_zero πf hw2 succProb⟩

end Lemma3Disproofs

end Papers.arxiv_2409_17985
