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
public import Papers.arxiv_2409_17985.Hypergame
public import Papers.arxiv_2409_17985.ReasoningDelay
public import Papers.arxiv_2409_17985.StrategyDisproofs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproofs of Lemmas 4–5 and Theorem 1 (Swap Learning and HSE Convergence)

This module formalizes concrete standard-Lean-axiom counterexamples and structural disproofs of
Lemma 4, Lemma 5, and Theorem 1 from Sections IV-A.2–IV-B and Appendices B and D of
`arXiv:2409.17985v1` (*Hypergame Theory for Decentralized Resource Allocation in Multi-user
Semantic Communications* by Christo Kurisummoottil Thomas and Walid Saad).

## Main declarations

- `Papers.arxiv_2409_17985.convNetwork`,
  `Papers.arxiv_2409_17985.convNetwork_standingAssumptions`,
  `Papers.arxiv_2409_17985.convMisperception_hasDerivAt`:
  single-TX, single-RX, single-concept network witnessing `StandingAssumptions`, exact Gaussian
  delay probability `1` for both outcomes, rational RX improvement, intact TX optimality, and
  exact `HasDerivAt` differentiation of `misperceptionBA`.
- `Papers.arxiv_2409_17985.lemma4_disproof_unprojected_and_projected`,
  `Papers.arxiv_2409_17985.lemma4_universal_disproof`:
  refutations of Lemma 4 across every positive step size `η > 0` for both unprojected and
  `[0, 1]`-projected swap learning.
- `Papers.arxiv_2409_17985.lemma5_disproof_unprojected`,
  `Papers.arxiv_2409_17985.lemma5_disproof_projected`:
  period-2 oscillation disproofs of Lemma 5 showing that neither the perception iterates nor the
  misperception values converge for any `η > 0`.
- `Papers.arxiv_2409_17985.thm1NoLemma2Network2RX`,
  `Papers.arxiv_2409_17985.theorem1_disproof_no_lemma2_3_hse_candidate`,
  `Papers.arxiv_2409_17985.theorem1_disproof_unique_hse_no_lemma2_convergence`:
  structural disproof showing that on a 2-RX network satisfying `StandingAssumptions` with the
  exact Gaussian reasoning-delay law, `(πl₀, πf₀)` is the unique HSE, yet every Lemma-2 TX
  strategy across any RX profile and RX index has weight `(2 / 3, 1 / 3) ≠ (1, 0)` (so no Lemma-2
  sequence can converge to any HSE, and no TX strategy satisfies `eqWkjRhs` across all RXs at
  `πf₀`).
- `Papers.arxiv_2409_17985.standingAssumptions_joint_nonvacuity`:
  combined standing-hypothesis non-vacuity witness instantiating `StandingAssumptions`,
  `IsTxFeasible`, `IsRxFeasible`, `HasLaw`, `lemma1_reasoningSuccessProb_le`, `IsHSE` (under the
  exact Gaussian reasoning-delay law), and `¬ IsCompleteInfo` simultaneously on concrete networks.

## Source correspondence

- `main.tex:648-668`: `convNetwork`, `convGrad`, `convMisperception_hasDerivAt`,
  `lemma4_disproof_unprojected_and_projected`, `lemma4_universal_disproof`.
- `main.tex:678-684`: `lemma5_disproof_unprojected`,
  `lemma5_disproof_projected`.
- `main.tex:686-689`, `main.tex:722`, `main.tex:791-794`, `main.tex:822-825`:
  `thm1NoLemma2Network2RX`, `theorem1_disproof_no_lemma2_3_hse_candidate`.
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

private lemma not_tendsto_of_even_odd_ne {f : ℕ → ℝ} {a b : ℝ}
    (heven : ∀ n : ℕ, f (2 * n) = a) (hodd : ∀ n : ℕ, f (2 * n + 1) = b) (hab : a ≠ b) :
    ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have h21 : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have h2L : Filter.Tendsto (fun n : ℕ ↦ f (2 * n)) Filter.atTop (nhds L) := hL.comp h2
  have h21L : Filter.Tendsto (fun n : ℕ ↦ f (2 * n + 1)) Filter.atTop (nhds L) := hL.comp h21
  simp_rw [heven] at h2L
  simp_rw [hodd] at h21L
  exact hab ((tendsto_nhds_unique h2L tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h21L tendsto_const_nhds))

private lemma hasDerivAt_three_mul_abs_sub {wTrue θ : ℝ} (hθ : θ ≠ wTrue) :
    HasDerivAt (fun x : ℝ ↦ 3 * |wTrue - x|)
      (if θ > wTrue then (3 : ℝ) else if θ < wTrue then -3 else 0) θ := by
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have hgrad : (if θ > wTrue then (3 : ℝ) else if θ < wTrue then -3 else 0) = -3 := by
      have hng : ¬ θ > wTrue := not_lt.mpr hlt.le
      simp [hng, hlt]
    rw [hgrad]
    have hd : HasDerivAt (fun x : ℝ ↦ 3 * (wTrue - x)) (-3) θ := by
      simpa using ((hasDerivAt_id θ).const_sub wTrue).const_mul (3 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    rw [abs_of_pos (sub_pos.mpr hx)]
  · have hgrad : (if θ > wTrue then (3 : ℝ) else if θ < wTrue then -3 else 0) = 3 := by
      simp [hgt]
    rw [hgrad]
    have hd : HasDerivAt (fun x : ℝ ↦ 3 * (x - wTrue)) 3 θ := by
      simpa using ((hasDerivAt_id θ).sub_const wTrue).const_mul (3 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [abs_of_neg (sub_neg.mpr hx)]
    ring

section ConvCounterexample

/-- Concrete single-TX, single-RX, single-concept network parameterized by true relevance `wTrue`
and local-reasoning mode error `mode1Err`, used for Lemma 4 and Lemma 5 counterexamples. -/
noncomputable def convNetwork (wTrue mode1Err : ℝ) :
    SemanticNetwork (Fin 1) (Fin 1) (Fin 1) (Fin 2) (Fin 2) where
  relevance := fun _ _ _ ↦ wTrue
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
  modeError := fun d _ _ _ ↦ if d = 1 then mode1Err else 2

/-- Definitional formula for `convNetwork`. -/
theorem convNetwork_def (wTrue mode1Err : ℝ) :
    convNetwork wTrue mode1Err =
      { relevance := fun _ _ _ ↦ wTrue, cycles := fun _ _ _ ↦ 1, localCap := fun _ ↦ 10,
        ccCap := 100, ccReserved := fun _ ↦ 20, bandwidth := 10, rxPower := fun _ ↦ 1,
        noisePSD := 1, channelScale := 1, symbolPeriod := 1, dropPenalty := 2, failPenalty := 3,
        delayMax := 10, alpha1 := 1 / 2, alpha2 := 1 / 2, txBits := fun a ↦ (a.val : ℝ) + 1,
        channelDist := fun _ _ _ ↦ StdSimplex.barycenter, channelLik := fun _ _ _ ↦ 1 / 2,
        modeError := fun d _ _ _ ↦ if d = 1 then mode1Err else 2 } := by rfl

/-- `convNetwork` satisfies `StandingAssumptions` and admits feasible pure TX and RX strategies
whenever `wTrue ∈ [0, 1]` and `0 ≤ mode1Err`. -/
theorem convNetwork_standingAssumptions {wTrue mode1Err : ℝ}
    (hw0 : 0 ≤ wTrue) (hw1 : wTrue ≤ 1) (hm : 0 ≤ mode1Err) :
    (convNetwork wTrue mode1Err).StandingAssumptions ∧
      (convNetwork wTrue mode1Err).IsTxFeasible (fun _ _ ↦ StdSimplex.single 0) ∧
      ∀ d : Fin 4, (convNetwork wTrue mode1Err).IsRxFeasible (fun _ _ ↦ StdSimplex.single d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_⟩
    repeat' constructor
    all_goals intros; dsimp [convNetwork]
    all_goals first | (norm_num [Fin.sum_univ_one]; done) | exact ⟨hw0, hw1⟩ | positivity
  · rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp [SemanticNetwork.txExpectedBits_def, convNetwork, StdSimplex.weights_single,
      Fin.sum_univ_two]
    linarith
  · intro d
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, convNetwork, Fin.sum_univ_one, mul_one,
      StdSimplex.weights_single]
    fin_cases d <;> norm_num

/-- For both outcomes `s = 0` (`single 3`) and `s = 1` (`single 1`) on `convNetwork`, the exact
Gaussian reasoning-delay success probability under `gaussianReal 0 1` equals `1`. -/
theorem convNetwork_delayProb_eq_one (wTrue mode1Err : ℝ) (s : Fin 2) :
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) :=
      if s = 0 then fun _ _ ↦ StdSimplex.single 3 else fun _ _ ↦ StdSimplex.single 1
    (gaussianReal 0 1).real
      {h : ℝ | (convNetwork wTrue mode1Err).reasoningDelay πl₀ πf 0 0 h ≤
        (convNetwork wTrue mode1Err).delayMax} = 1 := by
  intro πl₀ πf
  have huniv :
      {h : ℝ | (convNetwork wTrue mode1Err).reasoningDelay πl₀ πf 0 0 h ≤
        (convNetwork wTrue mode1Err).delayMax} = Set.univ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [SemanticNetwork.reasoningDelay_def]
    fin_cases s <;> dsimp [convNetwork, πf] <;> simp [StdSimplex.weights_single]; norm_num
  rw [huniv, probReal_univ]

/-- True RX outcome utility on `convNetwork` for outcome `s = 0` (drop) vs `s = 1` (local). -/
noncomputable def convTrueOutcomeUtil (wTrue mode1Err : ℝ) (s : Fin 2) : ℝ :=
  (convNetwork wTrue mode1Err).rxUtility
    (if s = 0 then fun _ _ ↦ StdSimplex.single 3 else fun _ _ ↦ StdSimplex.single 1)
    (fun _ _ ↦ 1) 0

/-- Definitional formula for `convTrueOutcomeUtil`. -/
theorem convTrueOutcomeUtil_def (wTrue mode1Err : ℝ) (s : Fin 2) :
    convTrueOutcomeUtil wTrue mode1Err s =
      (convNetwork wTrue mode1Err).rxUtility
        (if s = 0 then fun _ _ ↦ StdSimplex.single 3 else fun _ _ ↦ StdSimplex.single 1)
        (fun _ _ ↦ 1) 0 := by rfl

/-- Closed-form value of `convTrueOutcomeUtil` at outcome `0` (drop). -/
@[simp, grind =]
theorem convTrueOutcomeUtil_zero (wTrue mode1Err : ℝ) :
    convTrueOutcomeUtil wTrue mode1Err 0 = 2 * wTrue := by
  rw [convTrueOutcomeUtil_def, SemanticNetwork.rxUtility_def]
  simp_rw [SemanticNetwork.reconError_def]
  dsimp [convNetwork]
  simp [StdSimplex.weights_single]
  ring

/-- Closed-form value of `convTrueOutcomeUtil` at outcome `1` (local reasoning). -/
@[simp, grind =]
theorem convTrueOutcomeUtil_one (wTrue mode1Err : ℝ) :
    convTrueOutcomeUtil wTrue mode1Err 1 = mode1Err * wTrue := by
  rw [convTrueOutcomeUtil_def, SemanticNetwork.rxUtility_def]
  simp_rw [SemanticNetwork.reconError_def]
  dsimp [convNetwork]
  simp [StdSimplex.weights_single]
  ring

/-- Perceived RX outcome utility on `convNetwork` under belief `θ` about relevance `wTrue`. -/
noncomputable def convPercOutcomeUtil (mode1Err : ℝ) (s : Fin 2) (θ : ℝ) : ℝ :=
  (convNetwork θ mode1Err).rxUtility
    (if s = 0 then fun _ _ ↦ StdSimplex.single 3 else fun _ _ ↦ StdSimplex.single 1)
    (fun _ _ ↦ 1) 0

/-- Definitional formula for `convPercOutcomeUtil`. -/
theorem convPercOutcomeUtil_def (mode1Err : ℝ) (s : Fin 2) (θ : ℝ) :
    convPercOutcomeUtil mode1Err s θ =
      (convNetwork θ mode1Err).rxUtility
        (if s = 0 then fun _ _ ↦ StdSimplex.single 3 else fun _ _ ↦ StdSimplex.single 1)
        (fun _ _ ↦ 1) 0 := by rfl

/-- Closed-form value of `convPercOutcomeUtil` at outcome `0` (drop). -/
@[simp, grind =]
theorem convPercOutcomeUtil_zero (mode1Err θ : ℝ) :
    convPercOutcomeUtil mode1Err 0 θ = 2 * θ :=
  convTrueOutcomeUtil_zero θ mode1Err

/-- Closed-form value of `convPercOutcomeUtil` at outcome `1` (local reasoning). -/
@[simp, grind =]
theorem convPercOutcomeUtil_one (mode1Err θ : ℝ) :
    convPercOutcomeUtil mode1Err 1 θ = mode1Err * θ :=
  convTrueOutcomeUtil_one θ mode1Err

/-- Transitioning from outcome `0` (`single 3`) to outcome `1` (`single 1`) strictly reduces the
RX utility on `convNetwork wTrue 1` whenever `0 < wTrue`. -/
theorem convTrueOutcomeUtil_one_lt_zero {wTrue : ℝ} (hw : 0 < wTrue) :
    convTrueOutcomeUtil wTrue 1 1 < convTrueOutcomeUtil wTrue 1 0 := by
  simp only [convTrueOutcomeUtil_one, convTrueOutcomeUtil_zero, one_mul]
  linarith

/-- On `convNetwork wTrue 1` with `0 ≤ wTrue`, `fun _ _ ↦ StdSimplex.single 1` globally minimizes
`rxUtility` over all RX mixed strategies. -/
theorem convNetwork_single1_rx_optimal {wTrue : ℝ} (hw : 0 ≤ wTrue)
    (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    (convNetwork wTrue 1).rxUtility (fun _ _ ↦ StdSimplex.single 1) (fun _ _ ↦ 1) 0 ≤
      (convNetwork wTrue 1).rxUtility πf (fun _ _ ↦ 1) 0 := by
  rw [SemanticNetwork.rxUtility_def, SemanticNetwork.rxUtility_def]
  simp_rw [SemanticNetwork.reconError_def]
  dsimp [convNetwork]
  simp [StdSimplex.weights_single]
  have hsum : ∑ d : Fin 4, (πf 0 0).weights d = 1 := simplex_sum_weights (πf 0 0)
  rw [Fin.sum_univ_four] at hsum
  have h0 : 0 ≤ (πf 0 0).weights 0 := (πf 0 0).nonneg 0
  have h2 : 0 ≤ (πf 0 0).weights 2 := (πf 0 0).nonneg 2
  have h3 : 0 ≤ (πf 0 0).weights 3 := (πf 0 0).nonneg 3
  nlinarith

/-- On `convNetwork wTrue 1` with `0 ≤ wTrue`, `fun _ _ ↦ StdSimplex.single 0` globally minimizes
`txUtility` over all TX mixed strategies for any RX profile `πf`. -/
theorem convNetwork_single0_tx_optimal {wTrue : ℝ} (hw : 0 ≤ wTrue)
    (πl : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4)) :
    (convNetwork wTrue 1).txUtility (fun _ _ ↦ StdSimplex.single 0) πf 0 ≤
      (convNetwork wTrue 1).txUtility πl πf 0 := by
  rw [SemanticNetwork.txUtility_def, SemanticNetwork.txUtility_def]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [convNetwork]; norm_num)) le_rfl
  simp [SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def, convNetwork,
    Fin.sum_univ_two, StdSimplex.weights_single]
  have hsum : ∑ a : Fin 2, (πl 0 0).weights a = 1 := simplex_sum_weights (πl 0 0)
  rw [Fin.sum_univ_two] at hsum
  have h1 : 0 ≤ (πl 0 0).weights 1 := (πl 0 0).nonneg 1
  nlinarith

/-- Closed-form formula for the two-outcome misperception function on `convNetwork wTrue 1`. -/
theorem convMisperception_eq (wTrue θ : ℝ) :
    misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1) θ =
      3 * |wTrue - θ| := by
  rw [misperceptionBA_def, Fin.sum_univ_two]
  simp only [convTrueOutcomeUtil_zero, convPercOutcomeUtil_zero, convTrueOutcomeUtil_one,
    convPercOutcomeUtil_one, one_mul]
  rw [show 2 * wTrue - 2 * θ = 2 * (wTrue - θ) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Exact derivative of `misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1)` at
all differentiable points `θ ≠ wTrue`. -/
noncomputable def convGrad (wTrue θ : ℝ) : ℝ :=
  if θ > wTrue then 3 else if θ < wTrue then -3 else 0

/-- Definitional formula for `convGrad`. -/
theorem convGrad_def (wTrue θ : ℝ) :
    convGrad wTrue θ = if θ > wTrue then 3 else if θ < wTrue then -3 else 0 := by rfl

/-- Evaluation of `convGrad` to the right of `wTrue`. -/
@[simp]
theorem convGrad_pos {wTrue θ : ℝ} (hθ : wTrue < θ) : convGrad wTrue θ = 3 := by
  rw [convGrad_def]
  simp [hθ]

/-- Evaluation of `convGrad` to the left of `wTrue`. -/
@[simp]
theorem convGrad_neg {wTrue θ : ℝ} (hθ : θ < wTrue) : convGrad wTrue θ = -3 := by
  rw [convGrad_def]
  have hng : ¬ θ > wTrue := not_lt.mpr hθ.le
  simp [hng, hθ]

/-- Evaluation of `convGrad` at the cusp `wTrue`. -/
@[simp]
theorem convGrad_self (wTrue : ℝ) : convGrad wTrue wTrue = 0 := by
  rw [convGrad_def]
  simp

/-- At every `θ ≠ wTrue`, `convGrad wTrue θ` is the exact Fréchet/real derivative `HasDerivAt`
of `misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1)`. -/
theorem convMisperception_hasDerivAt {wTrue θ : ℝ} (hθ : θ ≠ wTrue) :
    HasDerivAt (misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1))
      (convGrad wTrue θ) θ := by
  have hfn : misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1) =
      fun x : ℝ ↦ 3 * |wTrue - x| := funext (convMisperception_eq wTrue)
  rw [hfn, convGrad_def]
  exact hasDerivAt_three_mul_abs_sub hθ

/-- Exact Gaussian delay success probability `1`, strictly rational RX improvement `s₀ → s₁`,
and baseline TX/RX global optimality on `convNetwork wTrue 1`. -/
def ConvRationalGameWitness (wTrue : ℝ) : Prop :=
  let net := convNetwork wTrue 1
  let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
  let πf₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 3
  let πf₁ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
  (gaussianReal 0 1).real {h | net.reasoningDelay πl₀ πf₀ 0 0 h ≤ net.delayMax} = 1 ∧
  (gaussianReal 0 1).real {h | net.reasoningDelay πl₀ πf₁ 0 0 h ≤ net.delayMax} = 1 ∧
  convTrueOutcomeUtil wTrue 1 1 < convTrueOutcomeUtil wTrue 1 0 ∧
  (∀ πf, net.rxUtility πf₁ (fun _ _ ↦ 1) 0 ≤ net.rxUtility πf (fun _ _ ↦ 1) 0) ∧
  (∀ πl πf, net.txUtility πl₀ πf 0 ≤ net.txUtility πl πf 0)

/-- Definitional formula for `ConvRationalGameWitness`. -/
theorem convRationalGameWitness_def (wTrue : ℝ) :
    ConvRationalGameWitness wTrue =
      ((gaussianReal 0 1).real
          {h | (convNetwork wTrue 1).reasoningDelay (fun _ _ ↦ StdSimplex.single 0)
            (fun _ _ ↦ StdSimplex.single 3) 0 0 h ≤ (convNetwork wTrue 1).delayMax} = 1 ∧
      (gaussianReal 0 1).real
          {h | (convNetwork wTrue 1).reasoningDelay (fun _ _ ↦ StdSimplex.single 0)
            (fun _ _ ↦ StdSimplex.single 1) 0 0 h ≤ (convNetwork wTrue 1).delayMax} = 1 ∧
      convTrueOutcomeUtil wTrue 1 1 < convTrueOutcomeUtil wTrue 1 0 ∧
      (∀ πf, (convNetwork wTrue 1).rxUtility (fun _ _ ↦ StdSimplex.single 1) (fun _ _ ↦ 1) 0 ≤
        (convNetwork wTrue 1).rxUtility πf (fun _ _ ↦ 1) 0) ∧
      (∀ πl πf, (convNetwork wTrue 1).txUtility (fun _ _ ↦ StdSimplex.single 0) πf 0 ≤
        (convNetwork wTrue 1).txUtility πl πf 0)) := by rfl

/-- Logical characterization of `ConvRationalGameWitness`. -/
@[simp, grind =]
theorem convRationalGameWitness_iff (wTrue : ℝ) :
    ConvRationalGameWitness wTrue ↔
      (gaussianReal 0 1).real
          {h | (convNetwork wTrue 1).reasoningDelay (fun _ _ ↦ StdSimplex.single 0)
            (fun _ _ ↦ StdSimplex.single 3) 0 0 h ≤ (convNetwork wTrue 1).delayMax} = 1 ∧
      (gaussianReal 0 1).real
          {h | (convNetwork wTrue 1).reasoningDelay (fun _ _ ↦ StdSimplex.single 0)
            (fun _ _ ↦ StdSimplex.single 1) 0 0 h ≤ (convNetwork wTrue 1).delayMax} = 1 ∧
      convTrueOutcomeUtil wTrue 1 1 < convTrueOutcomeUtil wTrue 1 0 ∧
      (∀ πf, (convNetwork wTrue 1).rxUtility (fun _ _ ↦ StdSimplex.single 1) (fun _ _ ↦ 1) 0 ≤
        (convNetwork wTrue 1).rxUtility πf (fun _ _ ↦ 1) 0) ∧
      (∀ πl πf, (convNetwork wTrue 1).txUtility (fun _ _ ↦ StdSimplex.single 0) πf 0 ≤
        (convNetwork wTrue 1).txUtility πl πf 0) := by rfl

/-- Any positive relevance weight `0 < wTrue` realizes `ConvRationalGameWitness wTrue`. -/
theorem convRationalGameWitness_of_pos {wTrue : ℝ} (hw : 0 < wTrue) :
    ConvRationalGameWitness wTrue := by
  rw [convRationalGameWitness_iff]
  refine ⟨?_, ?_, convTrueOutcomeUtil_one_lt_zero hw,
    convNetwork_single1_rx_optimal hw.le, convNetwork_single0_tx_optimal hw.le⟩
  · simpa using convNetwork_delayProb_eq_one wTrue 1 0
  · simpa using convNetwork_delayProb_eq_one wTrue 1 1

end ConvCounterexample

section Lemma4Disproofs

/-- **Disproof of Lemma 4 (unprojected and projected)**: on `convNetwork (1 / 2) 1` (which
satisfies `StandingAssumptions`, has exact Gaussian delay success probability `1` for both
outcomes, admits a strictly rational RX transition `s0 -> s1`, and keeps `πl₀` optimal), for
every step size `η > 0` there is an interior belief `θ₀ ∈ [0, 1] \ {1 / 2}` where the exact
derivative `HasDerivAt` holds and BOTH unprojected and `[0, 1]`-projected swap-learning steps
strictly INCREASE the misperception function. -/
theorem lemma4_disproof_unprojected_and_projected :
    let net := convNetwork (1 / 2) 1
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 3
    let πf₁ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
    let M := misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1)
    net.StandingAssumptions ∧ net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧ net.IsRxFeasible πf₁ ∧
    ConvRationalGameWitness (1 / 2) ∧
    ∀ η : ℝ, 0 < η →
      let θ₀ := (1 / 2 : ℝ) + min (1 / 8) (3 * η / 4)
      θ₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      θ₀ ≠ 1 / 2 ∧
      HasDerivAt M (convGrad (1 / 2) θ₀) θ₀ ∧
      M θ₀ < M (swapLearningStep η (convGrad (1 / 2)) θ₀) ∧
      M θ₀ < M (projectedSwapLearningStep η (convGrad (1 / 2)) θ₀) := by
  intro net πl₀ πf₀ πf₁ M
  obtain ⟨hStand, hTx, hRxAll⟩ :=
    convNetwork_standingAssumptions (wTrue := 1 / 2) (mode1Err := 1)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hStand, hTx, hRxAll 3, hRxAll 1, convRationalGameWitness_of_pos (by norm_num), ?_⟩
  intro η hη θ₀
  have hmin_pos : 0 < min (1 / 8 : ℝ) (3 * η / 4) := lt_min (by norm_num) (by linarith)
  have hmin_le1 : min (1 / 8 : ℝ) (3 * η / 4) ≤ 1 / 8 := min_le_left _ _
  have hmin_le2 : min (1 / 8 : ℝ) (3 * η / 4) ≤ 3 * η / 4 := min_le_right _ _
  have hθ₀_gt : (1 / 2 : ℝ) < θ₀ := by dsimp [θ₀]; linarith
  have hθ₀_ne : θ₀ ≠ 1 / 2 := ne_of_gt hθ₀_gt
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by dsimp [θ₀]; linarith⟩
  have hstep : swapLearningStep η (convGrad (1 / 2)) θ₀ = θ₀ - 3 * η := by
    rw [swapLearningStep_def, convGrad_pos hθ₀_gt, smul_eq_mul]
    ring
  have hstep_lt : swapLearningStep η (convGrad (1 / 2)) θ₀ < 1 / 2 := by
    rw [hstep]
    dsimp [θ₀]
    linarith
  have hneg0 : 1 / 2 - θ₀ < 0 := by dsimp [θ₀]; linarith
  have hMunproj : M θ₀ < M (swapLearningStep η (convGrad (1 / 2)) θ₀) := by
    dsimp [M]
    rw [convMisperception_eq, convMisperception_eq, hstep]
    rw [abs_of_neg hneg0, abs_of_pos (by dsimp [θ₀]; linarith)]
    dsimp [θ₀]
    linarith
  have hMproj : M θ₀ < M (projectedSwapLearningStep η (convGrad (1 / 2)) θ₀) := by
    rw [projectedSwapLearningStep_def, projUnitInterval_def, min_eq_right (by linarith)]
    rcases le_or_gt 0 (swapLearningStep η (convGrad (1 / 2)) θ₀) with hnonneg | hneg
    · rw [max_eq_right hnonneg]
      exact hMunproj
    · rw [max_eq_left hneg.le]
      dsimp [M]
      rw [convMisperception_eq, convMisperception_eq, abs_of_neg hneg0,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 0)]
      dsimp [θ₀]
      linarith
  exact ⟨hθ₀_mem, hθ₀_ne, convMisperception_hasDerivAt hθ₀_ne, hMunproj, hMproj⟩

/-- Universal negation of Lemma 4: no positive step size `η > 0` makes either unprojected or
`[0, 1]`-projected swap learning non-increasing on `[0, 1] \ {1 / 2}` even on the standing
assumptions network `convNetwork (1 / 2) 1` with exact Gaussian delay probability `1`, a strictly
rational RX transition, and intact optimal TX strategy. -/
theorem lemma4_universal_disproof :
    let net := convNetwork (1 / 2) 1
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 3
    let πf₁ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
    net.StandingAssumptions ∧ net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧ net.IsRxFeasible πf₁ ∧
    ConvRationalGameWitness (1 / 2) ∧
    (¬ ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ ≠ 1 / 2 →
        misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1)
          (swapLearningStep η (convGrad (1 / 2)) θ) ≤
        misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1) θ) ∧
    (¬ ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ ≠ 1 / 2 →
        misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1)
          (projectedSwapLearningStep η (convGrad (1 / 2)) θ) ≤
        misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1) θ) := by
  intro net πl₀ πf₀ πf₁
  obtain ⟨h1, h2, h3, h4, h5, hForall⟩ := lemma4_disproof_unprojected_and_projected
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩ <;> rintro ⟨η, hη, hMono⟩
  · obtain ⟨hmem, hne, _, hlt, _⟩ := hForall η hη
    exact absurd (hMono _ hmem hne) (not_le.mpr hlt)
  · obtain ⟨hmem, hne, _, _, hlt⟩ := hForall η hη
    exact absurd (hMono _ hmem hne) (not_le.mpr hlt)

end Lemma4Disproofs

section Lemma5Disproofs

/-- **Disproof of Lemma 5 (unprojected)**: on `convNetwork (1 / 2) 1` (satisfying
`StandingAssumptions`, exact Gaussian delay probability `1`, a strictly rational RX transition, and
intact TX optimality), for every step size `η > 0`, starting from
`θ₀ = (if η ≤ 1 / 3 then 1 / 2 + 3 * η / 2 else 0) ∈ [0, 1]` makes `HasDerivAt` hold at every
iterate `t`, produces a strict period-2 oscillation, and prevents convergence of `swapLearningSeq`.
-/
theorem lemma5_disproof_unprojected {η : ℝ} (hη : 0 < η) :
    let net := convNetwork (1 / 2) 1
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 3
    let πf₁ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
    let θ₀ : ℝ := if η ≤ 1 / 3 then 1 / 2 + 3 * η / 2 else 0
    let θ₁ : ℝ := if η ≤ 1 / 3 then 1 / 2 - 3 * η / 2 else 3 * η
    let seq := swapLearningSeq η (convGrad (1 / 2)) θ₀
    let M := misperceptionBA (convTrueOutcomeUtil (1 / 2) 1) (convPercOutcomeUtil 1)
    net.StandingAssumptions ∧ net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧ net.IsRxFeasible πf₁ ∧
    ConvRationalGameWitness (1 / 2) ∧
    θ₀ ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ n : ℕ, seq (2 * n) = θ₀ ∧ seq (2 * n + 1) = θ₁) ∧
    (∀ t : ℕ, seq t ≠ 1 / 2 ∧ HasDerivAt M (convGrad (1 / 2) (seq t)) (seq t)) ∧
    ¬ ∃ θStar : ℝ, Filter.Tendsto seq Filter.atTop (nhds θStar) := by
  intro net πl₀ πf₀ πf₁ θ₀ θ₁ seq M
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := lemma4_disproof_unprojected_and_projected
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [θ₀]
    split_ifs with hle <;> constructor <;> linarith
  have hper : ∀ n : ℕ, seq (2 * n) = θ₀ ∧ seq (2 * n + 1) = θ₁ := by
    by_cases hle : η ≤ 1 / 3
    · have hθ₀eq : θ₀ = 1 / 2 + 3 * η / 2 := by dsimp [θ₀]; split_ifs; rfl
      have hθ₁eq : θ₁ = 1 / 2 - 3 * η / 2 := by dsimp [θ₁]; split_ifs; rfl
      intro n
      induction n with
      | zero =>
        have h0 : seq 0 = θ₀ := by rw [show seq 0 = _ from swapLearningSeq_zero ..]
        have h1' : seq 1 = θ₁ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ 1 = θ₁
          rw [swapLearningSeq_succ, swapLearningSeq_zero, swapLearningStep_def, hθ₀eq,
            convGrad_pos (by linarith), smul_eq_mul, hθ₁eq]
          ring
        exact ⟨h0, h1'⟩
      | succ n ih =>
        rcases ih with ⟨_, hodd⟩
        have heven : seq (2 * (n + 1)) = θ₀ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ (2 * n + 1 + 1) = θ₀
          rw [swapLearningSeq_succ, swapLearningStep_def]
          change seq (2 * n + 1) - η • convGrad (1 / 2) (seq (2 * n + 1)) = θ₀
          rw [hodd, hθ₁eq, convGrad_neg (by linarith), smul_eq_mul, hθ₀eq]
          ring
        have hodd' : seq (2 * (n + 1) + 1) = θ₁ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ (2 * (n + 1) + 1) = θ₁
          rw [swapLearningSeq_succ, swapLearningStep_def]
          change seq (2 * (n + 1)) - η • convGrad (1 / 2) (seq (2 * (n + 1))) = θ₁
          rw [heven, hθ₀eq, convGrad_pos (by linarith), smul_eq_mul, hθ₁eq]
          ring
        exact ⟨heven, hodd'⟩
    · have hgt : 1 / 3 < η := lt_of_not_ge hle
      have hθ₀eq : θ₀ = 0 := by dsimp [θ₀]; split_ifs; rfl
      have hθ₁eq : θ₁ = 3 * η := by dsimp [θ₁]; split_ifs; rfl
      intro n
      induction n with
      | zero =>
        have h0 : seq 0 = θ₀ := by rw [show seq 0 = _ from swapLearningSeq_zero ..]
        have h1' : seq 1 = θ₁ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ 1 = θ₁
          rw [swapLearningSeq_succ, swapLearningSeq_zero, swapLearningStep_def, hθ₀eq,
            convGrad_neg (by norm_num), smul_eq_mul, hθ₁eq]
          ring
        exact ⟨h0, h1'⟩
      | succ n ih =>
        rcases ih with ⟨_, hodd⟩
        have heven : seq (2 * (n + 1)) = θ₀ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ (2 * n + 1 + 1) = θ₀
          rw [swapLearningSeq_succ, swapLearningStep_def]
          change seq (2 * n + 1) - η • convGrad (1 / 2) (seq (2 * n + 1)) = θ₀
          rw [hodd, hθ₁eq, convGrad_pos (by linarith), smul_eq_mul, hθ₀eq]
          ring
        have hodd' : seq (2 * (n + 1) + 1) = θ₁ := by
          change swapLearningSeq η (convGrad (1 / 2)) θ₀ (2 * (n + 1) + 1) = θ₁
          rw [swapLearningSeq_succ, swapLearningStep_def]
          change seq (2 * (n + 1)) - η • convGrad (1 / 2) (seq (2 * (n + 1))) = θ₁
          rw [heven, hθ₀eq, convGrad_neg (by norm_num), smul_eq_mul, hθ₁eq]
          ring
        exact ⟨heven, hodd'⟩
  have hderiv : ∀ t : ℕ, seq t ≠ 1 / 2 ∧ HasDerivAt M (convGrad (1 / 2) (seq t)) (seq t) := by
    intro t
    have hne : seq t ≠ 1 / 2 := by
      rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
      · rw [(hper n).1]
        intro heq
        dsimp [θ₀] at heq; split_ifs at heq with hle <;> linarith
      · rw [(hper n).2]
        intro heq
        dsimp [θ₁] at heq; split_ifs at heq with hle <;> linarith
    exact ⟨hne, convMisperception_hasDerivAt hne⟩
  have hdiff : θ₀ ≠ θ₁ := by
    intro heq
    dsimp [θ₀, θ₁] at heq; split_ifs at heq with hle <;> linarith
  exact ⟨h1, h2, h3, h4, h5, hθ₀_mem, hper, hderiv,
    not_tendsto_of_even_odd_ne (fun n ↦ (hper n).1) (fun n ↦ (hper n).2) hdiff⟩

/-- **Disproof of Lemma 5 (projected onto `[0, 1]`)**: for every step size `η > 0`, taking
`wTrue = (1 / 3) * min 1 (3 * η) ∈ [0, 1]` and starting from `θ₀ = 0 ∈ [0, 1]`, `convNetwork
wTrue 1` satisfies `StandingAssumptions`, exact Gaussian delay probability `1`, a strictly rational
RX transition `s0 -> s1`, and intact TX optimality, while every iterate of
`projectedSwapLearningSeq` stays in `[0, 1]`, avoids `wTrue` so `HasDerivAt` holds everywhere,
oscillates permanently between `0` and `min 1 (3 * η)`, and prevents convergence of BOTH the
perception iterates AND the misperception values. -/
theorem lemma5_disproof_projected {η : ℝ} (hη : 0 < η) :
    let wTrue : ℝ := (1 / 3 : ℝ) * min 1 (3 * η)
    let net := convNetwork wTrue 1
    let πl₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 3
    let πf₁ : Fin 1 → Fin 1 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
    let seq := projectedSwapLearningSeq η (convGrad wTrue) 0
    let M := misperceptionBA (convTrueOutcomeUtil wTrue 1) (convPercOutcomeUtil 1)
    wTrue ∈ Set.Icc (0 : ℝ) 1 ∧
    net.StandingAssumptions ∧
    net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧
    net.IsRxFeasible πf₁ ∧
    ConvRationalGameWitness wTrue ∧
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ n : ℕ, seq (2 * n) = 0 ∧ seq (2 * n + 1) = min 1 (3 * η)) ∧
    (∀ t : ℕ,
      seq t ∈ Set.Icc (0 : ℝ) 1 ∧
      seq t ≠ wTrue ∧
      HasDerivAt M (convGrad wTrue (seq t)) (seq t)) ∧
    (¬ ∃ θStar : ℝ, Filter.Tendsto seq Filter.atTop (nhds θStar)) ∧
    ¬ ∃ mStar : ℝ, Filter.Tendsto (fun t ↦ M (seq t)) Filter.atTop (nhds mStar) := by
  intro wTrue net πl₀ πf₀ πf₁ seq M
  have hm_pos : 0 < min (1 : ℝ) (3 * η) := lt_min (by norm_num) (by linarith)
  have hm_le1 : min (1 : ℝ) (3 * η) ≤ 1 := min_le_left _ _
  have hm_le2 : min (1 : ℝ) (3 * η) ≤ 3 * η := min_le_right _ _
  have hw_pos : 0 < wTrue := by dsimp [wTrue]; linarith
  have hw_lt_m : wTrue < min (1 : ℝ) (3 * η) := by dsimp [wTrue]; linarith
  have hw_mem : wTrue ∈ Set.Icc (0 : ℝ) 1 := ⟨hw_pos.le, by dsimp [wTrue]; linarith⟩
  obtain ⟨hStand, hTx, hRxAll⟩ :=
    convNetwork_standingAssumptions hw_mem.1 hw_mem.2 (by norm_num : (0 : ℝ) ≤ 1)
  have hstep0 : projectedSwapLearningStep η (convGrad wTrue) 0 = min 1 (3 * η) := by
    rw [projectedSwapLearningStep_def, swapLearningStep_def, convGrad_neg hw_pos, smul_eq_mul,
      projUnitInterval_def, show (0 : ℝ) - η * -3 = 3 * η by ring, max_eq_right hm_pos.le]
  have hstepm : projectedSwapLearningStep η (convGrad wTrue) (min 1 (3 * η)) = 0 := by
    rw [projectedSwapLearningStep_def, swapLearningStep_def, convGrad_pos hw_lt_m, smul_eq_mul,
      projUnitInterval_def, min_eq_right (by linarith), max_eq_left (by linarith)]
  have hper : ∀ n : ℕ, seq (2 * n) = 0 ∧ seq (2 * n + 1) = min 1 (3 * η) := by
    intro n
    induction n with
    | zero =>
      have h0 : seq 0 = 0 := by rw [show seq 0 = _ from projectedSwapLearningSeq_zero ..]
      have h1 : seq 1 = min 1 (3 * η) := by
        change projectedSwapLearningSeq η (convGrad wTrue) 0 1 = min 1 (3 * η)
        rw [projectedSwapLearningSeq_succ, projectedSwapLearningSeq_zero]
        exact hstep0
      exact ⟨h0, h1⟩
    | succ n ih =>
      rcases ih with ⟨_, hodd⟩
      have heven : seq (2 * (n + 1)) = 0 := by
        change projectedSwapLearningSeq η (convGrad wTrue) 0 (2 * n + 1 + 1) = 0
        rw [projectedSwapLearningSeq_succ]
        change projectedSwapLearningStep η (convGrad wTrue) (seq (2 * n + 1)) = 0
        rw [hodd]; exact hstepm
      have hodd' : seq (2 * (n + 1) + 1) = min 1 (3 * η) := by
        change projectedSwapLearningSeq η (convGrad wTrue) 0 (2 * (n + 1) + 1) = min 1 (3 * η)
        rw [projectedSwapLearningSeq_succ]
        change projectedSwapLearningStep η (convGrad wTrue) (seq (2 * (n + 1))) = min 1 (3 * η)
        rw [heven]; exact hstep0
      exact ⟨heven, hodd'⟩
  have hprop : ∀ t : ℕ,
      seq t ∈ Set.Icc (0 : ℝ) 1 ∧ seq t ≠ wTrue ∧
        HasDerivAt M (convGrad wTrue (seq t)) (seq t) := by
    intro t
    have hmem : seq t ∈ Set.Icc (0 : ℝ) 1 :=
      projectedSwapLearningSeq_mem_Icc η (convGrad wTrue) ⟨le_rfl, by norm_num⟩ t
    have hne : seq t ≠ wTrue := by
      rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
      · rw [(hper n).1]; exact hw_pos.ne
      · rw [(hper n).2]; exact hw_lt_m.ne'
    exact ⟨hmem, hne, convMisperception_hasDerivAt hne⟩
  have hMeven : ∀ n : ℕ, M (seq (2 * n)) = min 1 (3 * η) := fun n ↦ by
    dsimp [M]; rw [(hper n).1, convMisperception_eq, sub_zero, abs_of_pos hw_pos]; dsimp [wTrue]
    ring
  have hModd : ∀ n : ℕ, M (seq (2 * n + 1)) = 2 * min 1 (3 * η) := fun n ↦ by
    dsimp [M]
    rw [(hper n).2, convMisperception_eq, abs_of_neg (sub_neg.mpr hw_lt_m)]
    dsimp [wTrue]; ring
  exact ⟨hw_mem, hStand, hTx, hRxAll 3, hRxAll 1, convRationalGameWitness_of_pos hw_pos,
    ⟨le_rfl, by norm_num⟩, hper, hprop,
    not_tendsto_of_even_odd_ne (fun n ↦ (hper n).1) (fun n ↦ (hper n).2) hm_pos.ne,
    not_tendsto_of_even_odd_ne hMeven hModd (by linarith)⟩

end Lemma5Disproofs

section Theorem1Disproofs

section StructuralNoLemma2Candidate

/-- Concrete 2-TX, 2-RX, 1-concept network with distinct RX relevances `1 / 2` and `1` and unique
optimal RX communication mode `0`, refuting the existence of any Lemma 2 TX candidate at an
HSE. -/
noncomputable def thm1NoLemma2Network2RX :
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
  modeError := fun d _ _ _ ↦ if d = 0 then 1 else 2

/-- Definitional formula for `thm1NoLemma2Network2RX`. -/
theorem thm1NoLemma2Network2RX_def :
    thm1NoLemma2Network2RX =
      { relevance := fun _ j _ ↦ if j = 0 then (1 / 2 : ℝ) else 1,
        cycles := fun _ _ _ ↦ 1, localCap := fun _ ↦ 10, ccCap := 100,
        ccReserved := fun _ ↦ 20, bandwidth := 10, rxPower := fun _ ↦ 1, noisePSD := 1,
        channelScale := 1, symbolPeriod := 1, dropPenalty := 2, failPenalty := 3, delayMax := 10,
        alpha1 := 1 / 2, alpha2 := 1 / 2, txBits := fun a ↦ (a.val : ℝ) + 1,
        channelDist := fun _ _ _ ↦ StdSimplex.barycenter, channelLik := fun _ _ _ ↦ 1 / 2,
        modeError := fun d _ _ _ ↦ if d = 0 then 1 else 2 } := by rfl

private lemma no_eqWkj_of_drop_eq (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (pLik : Fin 2 → ℝ) (lam : ℝ)
    (hp : pLik 0 = pLik 1) (hdrop : (πf 0 0).weights 3 = (πf 1 0).weights 3)
    (hEq : ∀ j a, (πl 0 0).weights a =
      eqWkjRhs thm1NoLemma2Network2RX πl πf 0 j 0 a (pLik j) lam) : False := by
  have hzero : ∀ a : Fin 2, (πl 0 0).weights a = 0 := by
    intro a
    have h0 := hEq 0 a
    have h1 := hEq 1 a
    rw [eqWkjRhs_def] at h0 h1
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
    rw [herase, Finset.sum_empty] at h0 h1
    dsimp [thm1NoLemma2Network2RX] at h0 h1
    simp only [inv_one, mul_one, sub_zero] at h0 h1
    rw [hp, hdrop] at h0
    have hbits : (a.val : ℝ) + 1 ≠ 0 := by positivity
    have hnum : (πl 0 0).weights a = 2 * (πl 0 0).weights a := by
      conv_lhs => rw [h0]
      conv_rhs => rw [h1]
      field_simp [hbits]
    linarith
  have hsum : ∑ a : Fin 2, (πl 0 0).weights a = 1 := simplex_sum_weights (πl 0 0)
  rw [Fin.sum_univ_two, hzero 0, hzero 1, add_zero] at hsum
  norm_num at hsum

private lemma exact_delay_prob_mem_Icc {ιK ιJ ιD ιA ιC : Type*} [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    0 ≤ (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} ∧
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private lemma thm1_prob_single0 (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (k j : Fin 2)
    (hj : πf j k = StdSimplex.single 0) :
    (gaussianReal 0 1).real
      {h : ℝ | thm1NoLemma2Network2RX.reasoningDelay πl πf k j h ≤
        thm1NoLemma2Network2RX.delayMax} = 1 := by
  have huniv :
      {h : ℝ | thm1NoLemma2Network2RX.reasoningDelay πl πf k j h ≤
        thm1NoLemma2Network2RX.delayMax} = Set.univ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [SemanticNetwork.reasoningDelay_def]
    dsimp [thm1NoLemma2Network2RX]
    simp [hj, StdSimplex.weights_single]
  rw [huniv, probReal_univ]

private lemma thm1_txFeasible_all (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) :
    thm1NoLemma2Network2RX.IsTxFeasible πl := by
  rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
  dsimp [thm1NoLemma2Network2RX]
  simp only [SemanticNetwork.txExpectedBits_def, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.card_fin]
  have hw0 : (πl 0 0).weights 0 + (πl 0 0).weights 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl 0 0)
  have hw1 : (πl 1 0).weights 0 + (πl 1 0).weights 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl 1 0)
  have h00 : 0 ≤ (πl 0 0).weights 0 := (πl 0 0).nonneg 0
  have h10 : 0 ≤ (πl 1 0).weights 0 := (πl 1 0).nonneg 0
  norm_num
  linarith

private lemma thm1_rxFeasible_all (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) :
    thm1NoLemma2Network2RX.IsRxFeasible πf := by
  rw [SemanticNetwork.isRxFeasible_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [SemanticNetwork.rxLocalComputeLoad_def]
    dsimp [thm1NoLemma2Network2RX]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, mul_one]
    linarith [simplex_weight_le_one (πf j 0) 1, simplex_weight_le_one (πf j 1) 1]
  · rw [SemanticNetwork.rxCcComputeLoad_def]
    dsimp [thm1NoLemma2Network2RX]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, mul_one]
    linarith [simplex_weight_le_one (πf 0 0) 2, simplex_weight_le_one (πf 1 0) 2,
      simplex_weight_le_one (πf 0 1) 2, simplex_weight_le_one (πf 1 1) 2]

private lemma thm1_tx_opt (k₀ : Fin 2)
    (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
    (hmatch : πl k₀ = fun _ ↦ StdSimplex.single 0) (y : Fin 1 → StdSimplex ℝ (Fin 2)) :
    thm1NoLemma2Network2RX.txUtility πl πf k₀ ≤
      thm1NoLemma2Network2RX.txUtility (Function.update πl k₀ y) πf k₀ := by
  rw [SemanticNetwork.txUtility_def, SemanticNetwork.txUtility_def]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [thm1NoLemma2Network2RX]; norm_num))
    le_rfl
  simp only [SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
    Function.update_self, hmatch, StdSimplex.weights_single, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.card_fin]
  dsimp [thm1NoLemma2Network2RX]
  have hsum : (y 0).weights 0 + (y 0).weights 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact simplex_sum_weights (y 0)
  have hy1 : 0 ≤ (y 0).weights 1 := (y 0).nonneg 1
  norm_num
  linarith

private lemma thm1_rx_link_lower (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (k j : Fin 2) :
    let wj : ℝ := if j = 0 then (1 / 2 : ℝ) else 1
    let p : ℝ :=
      (gaussianReal 0 1).real {h : ℝ | thm1NoLemma2Network2RX.reasoningDelay πl πf k j h ≤
        thm1NoLemma2Network2RX.delayMax}
    wj ≤ p * thm1NoLemma2Network2RX.reconError πf k j +
        (1 - p) * thm1NoLemma2Network2RX.failPenalty ∧
      (p * thm1NoLemma2Network2RX.reconError πf k j +
          (1 - p) * thm1NoLemma2Network2RX.failPenalty ≤ wj →
        πf j k = StdSimplex.single 0) := by
  intro wj p
  have hp := exact_delay_prob_mem_Icc thm1NoLemma2Network2RX πl πf k j
  have hwj_pos : 0 < wj := by dsimp [wj]; fin_cases j <;> norm_num
  have hfail : wj < 3 := by dsimp [wj]; fin_cases j <;> norm_num
  have hsum : ∑ d : Fin 4, (πf j k).weights d = 1 := simplex_sum_weights (πf j k)
  rw [Fin.sum_univ_four] at hsum
  have hw1 : 0 ≤ (πf j k).weights 1 := (πf j k).nonneg 1
  have hw2 : 0 ≤ (πf j k).weights 2 := (πf j k).nonneg 2
  have hw3 : 0 ≤ (πf j k).weights 3 := (πf j k).nonneg 3
  have hrecon : thm1NoLemma2Network2RX.reconError πf k j =
      wj * (1 + (πf j k).weights 1 + (πf j k).weights 2 + (πf j k).weights 3) := by
    rw [SemanticNetwork.reconError_def]
    dsimp [thm1NoLemma2Network2RX, wj]
    simp only [Fin.sum_univ_one]
    have hw0eq : (πf j k).weights 0 =
        1 - (πf j k).weights 1 - (πf j k).weights 2 - (πf j k).weights 3 := by linarith
    rw [hw0eq]; fin_cases j <;> simp <;> ring
  have hval : p * thm1NoLemma2Network2RX.reconError πf k j +
        (1 - p) * thm1NoLemma2Network2RX.failPenalty =
      wj + p * (wj * ((πf j k).weights 1 + (πf j k).weights 2 + (πf j k).weights 3)) +
        (1 - p) * (3 - wj) := by
    rw [hrecon]
    have hfailEq : thm1NoLemma2Network2RX.failPenalty = 3 := rfl
    rw [hfailEq]; ring
  have ht1 : 0 ≤ p * (wj * ((πf j k).weights 1 + (πf j k).weights 2 + (πf j k).weights 3)) :=
    mul_nonneg hp.1 (mul_nonneg hwj_pos.le (by linarith))
  have ht2 : 0 ≤ (1 - p) * (3 - wj) := mul_nonneg (sub_nonneg.mpr hp.2) (by linarith)
  rw [hval]
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have ht2z : (1 - p) * (3 - wj) = 0 := by linarith
  have hp1 : p = 1 := by
    have h1p : 1 - p = 0 := (mul_eq_zero.mp ht2z).resolve_right (by linarith)
    linarith
  rw [hp1, one_mul] at ht1 hle
  have h123 : (πf j k).weights 1 + (πf j k).weights 2 + (πf j k).weights 3 ≤ 0 := by nlinarith
  ext d
  fin_cases d <;> simp [StdSimplex.weights_single] <;> linarith

private lemma thm1_rx_opt (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (j : Fin 2) :
    let exactSuccProb :
        (Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) →
        (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ :=
      fun πl' πf' k' j' ↦
        (gaussianReal 0 1).real {h : ℝ | thm1NoLemma2Network2RX.reasoningDelay πl' πf' k' j' h ≤
          thm1NoLemma2Network2RX.delayMax}
    let πf₀ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    thm1NoLemma2Network2RX.rxUtility πf₀ (exactSuccProb πl πf₀) j ≤
      thm1NoLemma2Network2RX.rxUtility πf (exactSuccProb πl πf) j ∧
    (thm1NoLemma2Network2RX.rxUtility πf (exactSuccProb πl πf) j ≤
        thm1NoLemma2Network2RX.rxUtility πf₀ (exactSuccProb πl πf₀) j →
      ∀ k, πf j k = StdSimplex.single 0) := by
  intro exactSuccProb πf₀
  set wj : ℝ := if j = 0 then (1 / 2 : ℝ) else 1
  have h0 := thm1_rx_link_lower πl πf 0 j
  have h1 := thm1_rx_link_lower πl πf 1 j
  dsimp only at h0 h1
  have hp₀0 : exactSuccProb πl πf₀ 0 j = 1 := thm1_prob_single0 πl πf₀ 0 j rfl
  have hp₀1 : exactSuccProb πl πf₀ 1 j = 1 := thm1_prob_single0 πl πf₀ 1 j rfl
  have hval₀ : thm1NoLemma2Network2RX.rxUtility πf₀ (exactSuccProb πl πf₀) j = 2 * wj := by
    rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_two, hp₀0, hp₀1]
    simp_rw [SemanticNetwork.reconError_def]
    dsimp [thm1NoLemma2Network2RX, πf₀, wj]
    simp [StdSimplex.weights_single]
    split_ifs <;> ring
  rw [hval₀, SemanticNetwork.rxUtility_def, Fin.sum_univ_two]
  refine ⟨by linarith [h0.1, h1.1], fun hle k ↦ ?_⟩
  fin_cases k
  · exact h0.2 (by linarith [h1.1])
  · exact h1.2 (by linarith [h0.1])

/-- **Structural refutation of Theorem 1 via Lemma 2 inconsistency**: on `thm1NoLemma2Network2RX`
(a 2-TX, 2-RX network satisfying `StandingAssumptions`, admitting jointly feasible strategies, and
using the exact Gaussian reasoning-delay probability `(gaussianReal 0 1).real {h | ...}` in its
complete-information hypergame `H`), `(πl₀, πf₀)` is an `IsPerceivedStrategyHSE` and HSE of `H`
and `πf₀` is the unique HSE follower profile, yet NO TX strategy `πl` and NO multiplier `lam : ℝ`
can satisfy Lemma 2's closed-form update `eqWkjRhs` across all RXs at `πf₀` (or at any RX profile
with equal drop probabilities). -/
theorem theorem1_disproof_no_lemma2_3_hse_candidate :
    let net := thm1NoLemma2Network2RX
    let πl₀ : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    let exactSuccProb :
        (Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) →
        (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ :=
      fun πl πf k j ↦
        (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax}
    let belief : Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 1) (Fin 2) :=
      fun _ ↦ ⟨net.relevance, exactSuccProb, πl₀, πf₀⟩
    let H := semanticHypergame net exactSuccProb belief belief
    net.StandingAssumptions ∧
    net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧
    IsPerceivedStrategyHSE net exactSuccProb belief belief πl₀ πf₀ ∧
    H.IsHSE πl₀ πf₀ ∧
    (∀ πl πf, H.IsHSE πl πf → πf = πf₀) ∧
    (∀ (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      (πf 0 0).weights 3 = (πf 1 0).weights 3 →
      ¬ ∃ (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (lam : ℝ),
        (∀ j a, (πl 0 0).weights a =
          eqWkjRhs net πl πf 0 j 0 a (net.channelLik 0 j 0) lam) ∨
        ∃ pLik : ℝ, ∀ j a, (πl 0 0).weights a = eqWkjRhs net πl πf 0 j 0 a pLik lam) := by
  intro net πl₀ πf₀ exactSuccProb belief H
  have hStand : net.StandingAssumptions := by
    rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_⟩
    repeat' constructor
    all_goals intros; dsimp [net, thm1NoLemma2Network2RX]
    all_goals first | (split_ifs <;> norm_num) | positivity | norm_num [Fin.sum_univ_two]
  have hPer : IsPerceivedStrategyHSE net exactSuccProb belief belief πl₀ πf₀ := by
    rw [isPerceivedStrategyHSE_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [SecondLevelHypergame.isLeaderSubjNE_iff]
      simp only [semanticHypergame_leaderSubjLeaderFeasible,
        semanticHypergame_leaderSubjFollowerFeasible, semanticHypergame_leaderSubjLeaderUtil,
        semanticHypergame_leaderSubjFollowerUtil, semanticHypergame_leaderBelief]
      dsimp only [belief]
      have hupd : Function.update πl₀ k (πl₀ k) = πl₀ := by ext; simp [Function.update, πl₀]
      rw [hupd]
      have hnet : ({ net with relevance := net.relevance } :
          SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = net := by cases net; rfl
      rw [hnet]
      refine ⟨thm1_txFeasible_all πl₀, thm1_rxFeasible_all πf₀, fun k₀ y _ ↦ ?_, fun j z _ ↦ ?_⟩
      · exact thm1_tx_opt k₀ πl₀ πf₀ rfl y
      · exact (thm1_rx_opt πl₀ (Function.update πf₀ j z) j).1
    · rw [SecondLevelHypergame.isFollowerSubjNE_iff]
      simp only [semanticHypergame_followerSubjLeaderFeasible,
        semanticHypergame_followerSubjFollowerFeasible, semanticHypergame_followerSubjLeaderUtil,
        semanticHypergame_followerSubjFollowerUtil, semanticHypergame_followerBelief]
      dsimp only [belief]
      have hupd : Function.update πf₀ j (πf₀ j) = πf₀ := by ext; simp [Function.update, πf₀]
      rw [hupd]
      have hnet : ({ net with relevance := net.relevance } :
          SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = net := by cases net; rfl
      rw [hnet]
      refine ⟨thm1_txFeasible_all πl₀, thm1_rxFeasible_all πf₀, fun k y _ ↦ ?_, fun j₀ z _ ↦ ?_⟩
      · exact thm1_tx_opt k πl₀ πf₀ rfl y
      · exact (thm1_rx_opt πl₀ (Function.update πf₀ j₀ z) j₀).1
  have hHSE : H.IsHSE πl₀ πf₀ :=
    isPerceivedStrategyHSE_implies_isHSE net exactSuccProb belief belief hPer
  have hUniqueF : ∀ πl πf, H.IsHSE πl πf → πf = πf₀ := by
    intro πl πf h
    rw [SecondLevelHypergame.isHSE_iff] at h
    rcases h with ⟨_, _, hatπlF, hatπfJ, _, hF⟩
    ext j k d
    have hFj := ((SecondLevelHypergame.isFollowerSubjNE_iff H j (hatπlF j) πf (hatπfJ j)).mp
      (hF j)).2.2.2 j (πf₀ j)
      (by
        simp only [H, semanticHypergame_followerSubjFollowerFeasible]
        exact thm1_rxFeasible_all _)
    simp only [H, semanticHypergame_followerSubjFollowerUtil, semanticHypergame_followerBelief]
      at hFj
    dsimp only [belief] at hFj
    have hnet : ({ net with relevance := net.relevance } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = net := by cases net; rfl
    rw [hnet] at hFj
    set πfSubj := Function.update (hatπfJ j) j (πf j)
    have hEq1 : net.rxUtility (Function.update πfSubj j (πf₀ j))
          (exactSuccProb (hatπlF j) (Function.update πfSubj j (πf₀ j))) j =
        net.rxUtility πf₀ (exactSuccProb (hatπlF j) πf₀) j := by
      rw [SemanticNetwork.rxUtility_def, SemanticNetwork.rxUtility_def]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have h1 : exactSuccProb (hatπlF j) (Function.update πfSubj j (πf₀ j)) k' j = 1 :=
        thm1_prob_single0 (hatπlF j) (Function.update πfSubj j (πf₀ j)) k' j
          (by simp [Function.update, πf₀])
      have h2 : exactSuccProb (hatπlF j) πf₀ k' j = 1 :=
        thm1_prob_single0 (hatπlF j) πf₀ k' j rfl
      simp_rw [SemanticNetwork.reconError_def]
      simp [Function.update, h1, h2]
    have hle : net.rxUtility πfSubj (exactSuccProb (hatπlF j) πfSubj) j ≤
        net.rxUtility πf₀ (exactSuccProb (hatπlF j) πf₀) j := hFj.trans_eq hEq1
    have hπfSubj : πfSubj j k = StdSimplex.single 0 :=
      (thm1_rx_opt (hatπlF j) πfSubj j).2 hle k
    have hjEq : πf j k = πfSubj j k := by simp [πfSubj]
    rw [hjEq, hπfSubj]
  refine ⟨hStand, thm1_txFeasible_all πl₀, thm1_rxFeasible_all πf₀, hPer, hHSE, hUniqueF, ?_⟩
  intro πf hdrop
  rintro ⟨πl, lam, hEq | ⟨pLik, hEq⟩⟩
  · exact no_eqWkj_of_drop_eq πl πf (fun j ↦ net.channelLik 0 j 0) lam rfl hdrop hEq
  · exact no_eqWkj_of_drop_eq πl πf (fun _ ↦ pLik) lam rfl hdrop hEq

/-- **Uniqueness and non-convergence strengthening for Theorem 1 (`thm1NoLemma2Network2RX`)**:
on `thm1NoLemma2Network2RX` (`StandingAssumptions`, joint feasibility), `(πl₀, πf₀)` is the unique
Hyper Stackelberg Equilibrium of the complete-information hypergame `H`; moreover, at any RX
profile `πf`, any single RX index `j`, any `pLik : ℝ`, and any multiplier `lam : ℝ`, every TX
strategy satisfying Lemma 2's update `eqWkjRhs` has fixed weights `2 / 3` on action `0` and `1 / 3`
on action `1`. Consequently, no sequence of Lemma-2 TX strategies (even with time-varying RX
strategies, RX indices, likelihoods, and arbitrary multipliers) can converge to any HSE of `H`. -/
theorem theorem1_disproof_unique_hse_no_lemma2_convergence :
    let net := thm1NoLemma2Network2RX
    let πl₀ : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
    let πf₀ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
    let exactSuccProb :
        (Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) →
        (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ :=
      fun πl πf k j ↦
        (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax}
    let belief : Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 1) (Fin 2) :=
      fun _ ↦ ⟨net.relevance, exactSuccProb, πl₀, πf₀⟩
    let H := semanticHypergame net exactSuccProb belief belief
    net.StandingAssumptions ∧
    net.IsTxFeasible πl₀ ∧
    net.IsRxFeasible πf₀ ∧
    (∀ πl πf, H.IsHSE πl πf ↔ πl = πl₀ ∧ πf = πf₀) ∧
    (∀ (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
      (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (j : Fin 2) (pLik lam : ℝ),
      (∀ a : Fin 2, (πl 0 0).weights a = eqWkjRhs net πl πf 0 j 0 a pLik lam) →
      (πl 0 0).weights 0 = 2 / 3 ∧ (πl 0 0).weights 1 = 1 / 3) ∧
    (∀ (πlSeq : ℕ → Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
      (πfSeq : ℕ → Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
      (jSeq : ℕ → Fin 2) (pLikSeq lamSeq : ℕ → ℝ),
      (∀ t a, (πlSeq t 0 0).weights a =
        eqWkjRhs net (πlSeq t) (πfSeq t) 0 (jSeq t) 0 a (pLikSeq t) (lamSeq t)) →
      ∀ πlStar πfStar, H.IsHSE πlStar πfStar →
        ¬ Filter.Tendsto (fun t ↦ (πlSeq t 0 0).weights 0) Filter.atTop
          (nhds ((πlStar 0 0).weights 0))) := by
  intro net πl₀ πf₀ exactSuccProb belief H
  obtain ⟨hStand, hTx, hRx, _, hHSE, hUniqueF, _⟩ := theorem1_disproof_no_lemma2_3_hse_candidate
  have hUnique : ∀ πl πf, H.IsHSE πl πf ↔ πl = πl₀ ∧ πf = πf₀ := by
    intro πl πf
    constructor
    · intro h
      have hpf : πf = πf₀ := hUniqueF πl πf h
      rw [SecondLevelHypergame.isHSE_iff] at h
      rcases h with ⟨hatπlK, hatπfL, _, _, hL, _⟩
      have hcomp : ∀ k : Fin 2, (πl k 0).weights 1 = 0 ∧ (πl k 0).weights 0 = 1 := by
        intro k
        have hLk := ((SecondLevelHypergame.isLeaderSubjNE_iff H k πl (hatπlK k) (hatπfL k)).mp
          (hL k)).2.2.1 k (πl₀ k)
          (by
            simp only [H, semanticHypergame_leaderSubjLeaderFeasible,
              semanticHypergame_leaderBelief]
            dsimp only [belief]
            have hnet : ({ net with relevance := net.relevance } :
                SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = net := by
              cases net; rfl
            rw [hnet]; exact thm1_txFeasible_all _)
        simp only [H, semanticHypergame_leaderSubjLeaderUtil, semanticHypergame_leaderBelief] at hLk
        dsimp only [belief] at hLk
        have hnet : ({ net with relevance := net.relevance } :
            SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = net := by cases net; rfl
        rw [hnet, SemanticNetwork.txUtility_def, SemanticNetwork.txUtility_def] at hLk
        set πlSubj := Function.update (hatπlK k) k (πl k)
        change net.alpha1 * net.txAvgWeightedBits πlSubj k +
            net.alpha2 * net.semanticSurprise (hatπfL k) k ≤
          net.alpha1 * net.txAvgWeightedBits (Function.update πlSubj k (πl₀ k)) k +
            net.alpha2 * net.semanticSurprise (hatπfL k) k at hLk
        have hAvg : net.txAvgWeightedBits πlSubj k ≤
            net.txAvgWeightedBits (Function.update πlSubj k (πl₀ k)) k :=
          le_of_mul_le_mul_left
            ((add_le_add_iff_right (net.alpha2 * net.semanticSurprise (hatπfL k) k)).mp hLk)
            (by dsimp [net, thm1NoLemma2Network2RX]; norm_num)
        simp only [SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
          πlSubj, Function.update_self, πl₀, net, thm1NoLemma2Network2RX, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fintype.card_fin,
          StdSimplex.weights_single, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm)] at hAvg
        have hsum : (πl k 0).weights 0 + (πl k 0).weights 1 = 1 := by
          rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl k 0)
        have hw1_nonneg : 0 ≤ (πl k 0).weights 1 := (πl k 0).nonneg 1
        have hw1_zero : (πl k 0).weights 1 = 0 := by norm_num at hAvg; linarith
        exact ⟨hw1_zero, by linarith⟩
      have hpl : πl = πl₀ := by
        ext k r a
        have hk := hcomp k
        fin_cases r; fin_cases a <;>
          simp [πl₀, StdSimplex.weights_single, hk.1, hk.2]
      exact ⟨hpl, hpf⟩
    · rintro ⟨rfl, rfl⟩
      exact hHSE
  have hWeights : ∀ (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
      (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (j : Fin 2) (pLik lam : ℝ),
      (∀ a : Fin 2, (πl 0 0).weights a = eqWkjRhs net πl πf 0 j 0 a pLik lam) →
      (πl 0 0).weights 0 = 2 / 3 ∧ (πl 0 0).weights 1 = 1 / 3 := by
    intro πf πl j pLik lam hEq
    have h0 := hEq 0
    have h1 := hEq 1
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp
    rw [eqWkjRhs_def, herase, Finset.sum_empty] at h0 h1
    dsimp [net, thm1NoLemma2Network2RX] at h0 h1
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two, inv_one, mul_one,
      sub_zero] at h0 h1
    have hratio : (πl 0 0).weights 1 = (1 / 2 : ℝ) * (πl 0 0).weights 0 := by
      fin_cases j <;> (norm_num at h0 h1; rw [h0, h1]; ring)
    have hsum : (πl 0 0).weights 0 + (πl 0 0).weights 1 = 1 := by
      rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl 0 0)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hStand, hTx, hRx, hUnique, hWeights, ?_⟩
  intro πlSeq πfSeq jSeq pLikSeq lamSeq hSeq πlStar πfStar hStar hTend
  have hconst : (fun t ↦ (πlSeq t 0 0).weights 0) = fun _ ↦ (2 / 3 : ℝ) := by
    ext t
    exact (hWeights (πfSeq t) (πlSeq t) (jSeq t) (pLikSeq t) (lamSeq t) (hSeq t)).1
  obtain ⟨rfl, _⟩ := (hUnique πlStar πfStar).mp hStar
  rw [hconst] at hTend
  have hlim := tendsto_nhds_unique hTend tendsto_const_nhds
  simp [πl₀, StdSimplex.weights_single] at hlim
  norm_num at hlim

end StructuralNoLemma2Candidate

end Theorem1Disproofs

section JointNonVacuity

private noncomputable def convNetwork2x2 (wTrue mode1Err : ℝ) :
    SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2) where
  relevance := fun _ _ _ ↦ wTrue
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
  modeError := fun d _ _ _ ↦ if d = 1 then mode1Err else 2

private lemma convNetwork2x2_standingAssumptions {wTrue mode1Err : ℝ}
    (hw0 : 0 ≤ wTrue) (hw1 : wTrue ≤ 1) (hm : 0 ≤ mode1Err) :
    (convNetwork2x2 wTrue mode1Err).StandingAssumptions ∧
      (∀ πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2),
        (convNetwork2x2 wTrue mode1Err).IsTxFeasible πl) ∧
      (∀ πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4),
        (convNetwork2x2 wTrue mode1Err).IsRxFeasible πf) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_⟩
    repeat' constructor
    all_goals intros; dsimp [convNetwork2x2]
    all_goals first | (norm_num [Fin.sum_univ_two]; done) | exact ⟨hw0, hw1⟩ | positivity
  · intro πl
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    dsimp [convNetwork2x2]
    simp only [SemanticNetwork.txExpectedBits_def, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat]
    have hs0 : (πl 0 0).weights 0 + (πl 0 0).weights 1 = 1 := by
      rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl 0 0)
    have hs1 : (πl 1 0).weights 0 + (πl 1 0).weights 1 = 1 := by
      rw [← Fin.sum_univ_two]; exact simplex_sum_weights (πl 1 0)
    have h00 : 0 ≤ (πl 0 0).weights 0 := (πl 0 0).nonneg 0
    have h10 : 0 ≤ (πl 1 0).weights 0 := (πl 1 0).nonneg 0
    norm_num
    nlinarith
  · intro πf
    rw [SemanticNetwork.isRxFeasible_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [SemanticNetwork.rxLocalComputeLoad_def]
      dsimp [convNetwork2x2]
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, mul_one]
      linarith [simplex_weight_le_one (πf j 0) 1, simplex_weight_le_one (πf j 1) 1]
    · rw [SemanticNetwork.rxCcComputeLoad_def]
      dsimp [convNetwork2x2]
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, mul_one]
      linarith [simplex_weight_le_one (πf 0 0) 2, simplex_weight_le_one (πf 1 0) 2,
        simplex_weight_le_one (πf 0 1) 2, simplex_weight_le_one (πf 1 1) 2]

private lemma convNetwork2x2_delayProb_single1 (wTrue : ℝ)
    (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) (k j : Fin 2) :
    (gaussianReal 0 1).real
      {h : ℝ | (convNetwork2x2 wTrue 1).reasoningDelay πl (fun _ _ ↦ StdSimplex.single 1) k j h ≤
        (convNetwork2x2 wTrue 1).delayMax} = 1 := by
  have huniv :
      {h : ℝ | (convNetwork2x2 wTrue 1).reasoningDelay πl (fun _ _ ↦ StdSimplex.single 1) k j h ≤
        (convNetwork2x2 wTrue 1).delayMax} = Set.univ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [SemanticNetwork.reasoningDelay_def]
    dsimp [convNetwork2x2]
    simp [StdSimplex.weights_single]
    norm_num
  rw [huniv, probReal_univ]

private lemma convNetwork2x2_single0_tx_opt {wTrue : ℝ} (hw : 0 ≤ wTrue) (k₀ : Fin 2)
    (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
    (hmatch : πl k₀ = fun _ ↦ StdSimplex.single 0) (y : Fin 1 → StdSimplex ℝ (Fin 2)) :
    (convNetwork2x2 wTrue 1).txUtility πl πf k₀ ≤
      (convNetwork2x2 wTrue 1).txUtility (Function.update πl k₀ y) πf k₀ := by
  rw [SemanticNetwork.txUtility_def, SemanticNetwork.txUtility_def]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [convNetwork2x2]; norm_num)) le_rfl
  simp only [SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
    Function.update_self, hmatch, StdSimplex.weights_single, Fin.sum_univ_one, Fin.sum_univ_two,
    Fintype.card_fin, Nat.cast_ofNat]
  dsimp [convNetwork2x2]
  have hsum : (y 0).weights 0 + (y 0).weights 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact simplex_sum_weights (y 0)
  have hy1 : 0 ≤ (y 0).weights 1 := (y 0).nonneg 1
  norm_num
  nlinarith

private lemma convNetwork2x2_single1_rx_opt {wTrue : ℝ} (hw0 : 0 ≤ wTrue) (hw3 : wTrue ≤ 3)
    (j : Fin 2) (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (succProb : Fin 2 → Fin 2 → ℝ)
    (hp0 : ∀ k, 0 ≤ succProb k j) (hp1 : ∀ k, succProb k j ≤ 1) :
    (convNetwork2x2 wTrue 1).rxUtility (fun _ _ ↦ StdSimplex.single 1) (fun _ _ ↦ 1) j ≤
      (convNetwork2x2 wTrue 1).rxUtility πf succProb j := by
  have h1 :
      (convNetwork2x2 wTrue 1).rxUtility (fun _ _ ↦ StdSimplex.single 1) (fun _ _ ↦ 1) j =
        2 * wTrue := by
    rw [SemanticNetwork.rxUtility_def, Fin.sum_univ_two]
    simp_rw [SemanticNetwork.reconError_def]
    dsimp [convNetwork2x2]
    simp [StdSimplex.weights_single]
    ring
  have hterm : ∀ k : Fin 2,
      wTrue ≤ succProb k j * (convNetwork2x2 wTrue 1).reconError πf k j +
        (1 - succProb k j) * (convNetwork2x2 wTrue 1).failPenalty := fun k ↦ by
    have hrecon : wTrue ≤ (convNetwork2x2 wTrue 1).reconError πf k j := by
      rw [SemanticNetwork.reconError_def]
      dsimp [convNetwork2x2]
      simp only [Fin.sum_univ_one]
      have hsum : ∑ d : Fin 4, (πf j k).weights d = 1 := simplex_sum_weights (πf j k)
      rw [Fin.sum_univ_four] at hsum
      have h0 : 0 ≤ (πf j k).weights 0 := (πf j k).nonneg 0
      have h1w : 0 ≤ (πf j k).weights 1 := (πf j k).nonneg 1
      have h2 : 0 ≤ (πf j k).weights 2 := (πf j k).nonneg 2
      have h3 : 0 ≤ (πf j k).weights 3 := (πf j k).nonneg 3
      have hw1eq : (πf j k).weights 1 =
          1 - (πf j k).weights 0 - (πf j k).weights 2 - (πf j k).weights 3 := by linarith
      have hexp :
          (πf j k).weights 0 * (wTrue * 2) + (πf j k).weights 1 * (wTrue * 1) +
              (πf j k).weights 2 * (wTrue * 2) + (πf j k).weights 3 * (wTrue * 2) =
            wTrue * (1 + (πf j k).weights 0 + (πf j k).weights 2 + (πf j k).weights 3) := by
        rw [hw1eq]; ring
      nlinarith
    have hfail : (convNetwork2x2 wTrue 1).failPenalty = 3 := rfl
    rw [hfail]
    nlinarith [hp0 k, hp1 k]
  rw [h1, SemanticNetwork.rxUtility_def, Fin.sum_univ_two]
  linarith [hterm 0, hterm 1]

/-- **Combined standing-hypothesis non-vacuity witness**: simultaneously verifies
`StandingAssumptions`, `IsTxFeasible`, `IsRxFeasible`, `HasLaw`, `lemma1_reasoningSuccessProb_le`,
`IsPerceivedStrategyHSE`, `IsHSE` (under the exact Gaussian reasoning-delay law), and
`¬ IsCompleteInfo` on concrete 2-TX, 2-RX intended-domain networks (`exampleNetwork` and
`convNetwork2x2 (1 / 2) 1`). -/
theorem standingAssumptions_joint_nonvacuity :
    (exampleNetwork.StandingAssumptions ∧
      ∃ (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
        (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
        exampleNetwork.IsTxFeasible πl ∧ exampleNetwork.IsRxFeasible πf ∧
        exampleNetwork.beta1 πf 0 0 < exampleNetwork.delayMax ∧
        HasLaw (fun z : ℝ ↦ exampleNetwork.channelScale * z)
          (gaussianReal 0 ⟨exampleNetwork.channelScale ^ 2, sq_nonneg _⟩)
          (gaussianReal 0 1) ∧
        (gaussianReal 0 1).real
          {z : ℝ | exampleNetwork.reasoningDelay πl πf 0 0 (exampleNetwork.channelScale * z) ≤
            exampleNetwork.delayMax} ≤
          Real.exp (-(exampleNetwork.thresholdXkj πl πf 0 0) ^ 2 / 2)) ∧
    ∃ (net : SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2))
      (leaderBelief followerBelief :
        Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 1) (Fin 2))
      (πl : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2))
      (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      let exactSuccProb :
          (Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) →
          (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ :=
        fun πl' πf' k j ↦
          (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl' πf' k j h ≤ net.delayMax}
      net.StandingAssumptions ∧
      net.IsTxFeasible πl ∧
      net.IsRxFeasible πf ∧
      net.beta1 πf 0 0 < net.delayMax ∧
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg _⟩)
        (gaussianReal 0 1) ∧
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf 0 0 h ≤ net.delayMax} ≤
        Real.exp (-(net.thresholdXkj πl πf 0 0) ^ 2 / 2) ∧
      (∀ k, (leaderBelief k).succProb = exactSuccProb) ∧
      (∀ j, (followerBelief j).succProb = exactSuccProb) ∧
      IsPerceivedStrategyHSE net exactSuccProb leaderBelief followerBelief πl πf ∧
      (semanticHypergame net exactSuccProb leaderBelief followerBelief).IsHSE πl πf ∧
      ¬ (semanticHypergame net exactSuccProb leaderBelief followerBelief).IsCompleteInfo := by
  refine ⟨⟨exampleNetwork_standingAssumptions.1, exampleNetwork_lemma1_nonvacuous⟩, ?_⟩
  let net := convNetwork2x2 (1 / 2) 1
  let πl₀ : Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
  let πf₁ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
  let exactSuccProb :
      (Fin 2 → Fin 1 → StdSimplex ℝ (Fin 2)) →
      (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ :=
    fun πl' πf' k j ↦
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl' πf' k j h ≤ net.delayMax}
  let leaderBelief : Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 1) (Fin 2) :=
    fun _ ↦ ⟨fun _ _ _ ↦ 1 / 4, exactSuccProb, πl₀, πf₁⟩
  let followerBelief : Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 1) (Fin 2) :=
    fun _ ↦ ⟨fun _ _ _ ↦ 3 / 4, exactSuccProb, πl₀, πf₁⟩
  obtain ⟨hStand, hTxAll, hRxAll⟩ :=
    convNetwork2x2_standingAssumptions (wTrue := 1 / 2) (mode1Err := 1)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hTxL, _⟩ :=
    convNetwork2x2_standingAssumptions (wTrue := 1 / 4) (mode1Err := 1)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hTxF, _⟩ :=
    convNetwork2x2_standingAssumptions (wTrue := 3 / 4) (mode1Err := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hβ₁ : net.beta1 πf₁ 0 0 < net.delayMax := by
    rw [SemanticNetwork.beta1_def]
    dsimp [net, convNetwork2x2, πf₁]
    simp [StdSimplex.weights_single]
    norm_num
  have hLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg _⟩)
      (gaussianReal 0 1) := by
    have hvar : (⟨net.channelScale ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
      ext; dsimp [net, convNetwork2x2]; norm_num
    rw [hvar]
    exact HasLaw.id
  have hTail :
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl₀ πf₁ 0 0 h ≤ net.delayMax} ≤
        Real.exp (-(net.thresholdXkj πl₀ πf₁ 0 0) ^ 2 / 2) := by
    simpa using net.lemma1_reasoningSuccessProb_le (gaussianReal 0 1) πl₀ πf₁ 0 0 id hLaw
      hStand hβ₁
  have hProbAt1 : ∀ πl, exactSuccProb πl πf₁ = fun _ _ ↦ 1 := fun πl ↦ by
    ext k j; exact convNetwork2x2_delayProb_single1 (1 / 2) πl k j
  have hRxExactOpt : ∀ (wTrue : ℝ) (hw0 : 0 ≤ wTrue) (hw3 : wTrue ≤ 3) (j : Fin 2)
      (πf' : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      ({ net with relevance := fun _ _ _ ↦ wTrue } :
          SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)).rxUtility
        πf₁ (exactSuccProb πl₀ πf₁) j ≤
      ({ net with relevance := fun _ _ _ ↦ wTrue } :
          SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)).rxUtility
        πf' (exactSuccProb πl₀ πf') j := by
    intro wTrue hw0 hw3 j πf'
    have hnetEq : ({ net with relevance := fun _ _ _ ↦ wTrue } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 2)) = convNetwork2x2 wTrue 1 := rfl
    rw [hnetEq, hProbAt1 πl₀]
    exact convNetwork2x2_single1_rx_opt hw0 hw3 j πf' (exactSuccProb πl₀ πf')
      (fun k ↦ (exact_delay_prob_mem_Icc net πl₀ πf' k j).1)
      (fun k ↦ (exact_delay_prob_mem_Icc net πl₀ πf' k j).2)
  have hPer : IsPerceivedStrategyHSE net exactSuccProb leaderBelief followerBelief πl₀ πf₁ := by
    rw [isPerceivedStrategyHSE_iff]
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [SecondLevelHypergame.isLeaderSubjNE_iff]
      simp only [semanticHypergame_leaderSubjLeaderFeasible,
        semanticHypergame_leaderSubjFollowerFeasible, semanticHypergame_leaderSubjLeaderUtil,
        semanticHypergame_leaderSubjFollowerUtil, semanticHypergame_leaderBelief]
      dsimp only [leaderBelief]
      have hupd : Function.update πl₀ k (πl₀ k) = πl₀ := by ext; simp [Function.update, πl₀]
      rw [hupd]
      refine ⟨hTxL πl₀, hRxAll πf₁, fun k₀ y _ ↦ ?_, fun j z _ ↦ ?_⟩
      · exact convNetwork2x2_single0_tx_opt (wTrue := 1 / 4) (by norm_num) k₀ πl₀ πf₁ rfl y
      · exact hRxExactOpt (1 / 4) (by norm_num) (by norm_num) j (Function.update πf₁ j z)
    · rw [SecondLevelHypergame.isFollowerSubjNE_iff]
      simp only [semanticHypergame_followerSubjLeaderFeasible,
        semanticHypergame_followerSubjFollowerFeasible, semanticHypergame_followerSubjLeaderUtil,
        semanticHypergame_followerSubjFollowerUtil, semanticHypergame_followerBelief]
      dsimp only [followerBelief]
      have hupd : Function.update πf₁ j (πf₁ j) = πf₁ := by ext; simp [Function.update, πf₁]
      rw [hupd]
      refine ⟨hTxF πl₀, hRxAll πf₁, fun k y _ ↦ ?_, fun j₀ z _ ↦ ?_⟩
      · exact convNetwork2x2_single0_tx_opt (wTrue := 3 / 4) (by norm_num) k πl₀ πf₁ rfl y
      · exact hRxExactOpt (3 / 4) (by norm_num) (by norm_num) j₀ (Function.update πf₁ j₀ z)
  have hHSE : (semanticHypergame net exactSuccProb leaderBelief followerBelief).IsHSE πl₀ πf₁ :=
    isPerceivedStrategyHSE_implies_isHSE net exactSuccProb leaderBelief followerBelief hPer
  have hIncomp :
      ¬ (semanticHypergame net exactSuccProb leaderBelief followerBelief).IsCompleteInfo := by
    intro hcomp
    rw [SecondLevelHypergame.isCompleteInfo_iff] at hcomp
    have heq := hcomp.1 0 0 πl₀ πf₁
    dsimp only [πl₀, πf₁, leaderBelief] at heq
    simp [semanticHypergame_leaderSubjLeaderUtil, semanticHypergame_leaderBelief,
      semanticHypergame_trueLeaderUtil, SemanticNetwork.txUtility_def,
      SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
      SemanticNetwork.semanticSurprise_def, net, convNetwork2x2,
      StdSimplex.weights_single, Fin.sum_univ_two] at heq
  exact ⟨net, leaderBelief, followerBelief, πl₀, πf₁,
    hStand, hTxAll πl₀, hRxAll πf₁, hβ₁, hLaw, hTail, fun _ ↦ rfl, fun _ ↦ rfl, hPer, hHSE,
    hIncomp⟩

end JointNonVacuity

end Papers.arxiv_2409_17985
