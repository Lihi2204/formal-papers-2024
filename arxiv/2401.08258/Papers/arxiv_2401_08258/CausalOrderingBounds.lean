module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Popovski, "Time, Simultaneity, and
   Causality in Wireless Networks with Sensing and Communications", arXiv:2401.08258 (v2),
   https://arxiv.org/abs/2401.08258. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08258.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.Independence.PositiveAssociation
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sections 4.2–4.3 and Appendices A–C: Causal Ordering Bounds

This module formalizes the multi-input causal ordering setup and probability bounds of Sections
4.2–4.3 and Appendices A–C of Petar Popovski, *"Time, Simultaneity, and Causality in Wireless
Networks with Sensing and Communications"* (`arXiv:2401.08258v2`), under standard Lean axioms.

## Main declarations

- **Section 4.2 (Zero-Window Chain Arrival Times and Transitivity Reduction)**:
  - `chainArrivalTime`, `chainArrivalTime_def`, `chainArrivalTime_apply`,
    `chainArrivalTime_zero`, `chainArrivalTime_succ`
  - `noCausalityViolationZeroWindow`, `noCausalityViolationZeroWindow_def`,
    `noCausalityViolationZeroWindow_iff`
  - `causalIndicator`, `causalIndicator_def`, `causalIndicator_apply`, `causalIndicator_eq_one_iff`
  - `noCausalityViolationZeroWindow_iff_succ`, `prod_causalIndicator_eq_one_iff`,
    `prod_causalIndicator_lt_eq_one_iff`, `prob_prod_causalIndicator_lt_eq_succ`,
    `chainArrivalTime_le_succ_iff`
- **Appendix A & Section 4.2 (Lemma 1: Negative Correlation / Conditional Ordering)**:
  - `lemma1_indep_le_mul`, `lemma1_cond_le`
- **Appendix B & Section 4.2 (Theorem 1: Zero-Window Product Upper Bound)**:
  - `theorem1_zeroWindow_prod_bound`, `theorem1_zeroWindow_chain_bound`,
    `theorem1_zeroWindow_indicator_prod_bound`
- **Appendix C & Section 4.3 (Theorem 2: TWI Hölder Geometric-Mean and Maximum Bounds)**:
  - `theorem2_twi_holder_bound`, `theorem2_twi_all_pairs_bound`,
    `theorem2_twi_indicator_prod_bound`, `theorem2_twi_max_bound`, `theorem2_twi_sup_bound`

## Source correspondence

- **Section 4.2 (Causality Violation with Window Size $W = 0$)**:
  - Chain arrival time $t_i = T_i + \sum_{k=1}^{i-1} \tau_k$ (eq. (27)): `chainArrivalTime`,
    `chainArrivalTime_zero`, `chainArrivalTime_succ`.
  - Zero-window non-violation ordering $t_1 \le t_2 \le \cdots \le t_N$ (eq. (28)) and pairwise
    ordering indicator $I(t_i \le t_j)$ (eq. (29)): `noCausalityViolationZeroWindow`,
    `causalIndicator`, `causalIndicator_eq_one_iff`.
  - Transitivity reduction to adjacent events (eq. (30)):
    `noCausalityViolationZeroWindow_iff_succ`, `prod_causalIndicator_eq_one_iff`,
    `prod_causalIndicator_lt_eq_one_iff`, `prob_prod_causalIndicator_lt_eq_succ`.
  - Repaired adjacent arrival-time inequality $T_k \le \tau_k + T_{k+1}$ (eq. (31)):
    `chainArrivalTime_le_succ_iff`.
  - Lemma 1 (negative correlation and conditional probability bound for three independent arrival
    times): `lemma1_indep_le_mul`, `lemma1_cond_le`.
  - Theorem 1 (product upper bound on the probability of correct zero-window causal ordering):
    `theorem1_zeroWindow_prod_bound`, `theorem1_zeroWindow_chain_bound`,
    `theorem1_zeroWindow_indicator_prod_bound`.
- **Section 4.3 (Causality Violation with Window Size $W > 0$)**:
  - Theorem 2 (Hölder geometric-mean upper bound on the TWI correct causal ordering probability,
    all-pairs eq. (32) form, and indicator-product form) and its $P_{\max}$ upper bound (eq. (33)):
    `theorem2_twi_holder_bound`, `theorem2_twi_all_pairs_bound`,
    `theorem2_twi_indicator_prod_bound`, `theorem2_twi_max_bound`, `theorem2_twi_sup_bound`.
- **Appendices A, B, and C**:
  - Measure-theoretic proofs via product-measure Fubini integration and Chebyshev's
    monotone/antitone covariance inequality (`Monotone.covariance_nonpos_of_antitone`) for
    Appendices A–B, and Hölder's inequality (`ENNReal.lintegral_prod_norm_pow_le`) for Appendix C,
    established for arbitrary almost everywhere measurable real random variables without density or
    support assumptions.

## Formalization notes

Eq. (31) in Section IV-B and eq. (42) in Appendix B are repaired cleanly (see
`Papers/arxiv-2401.08258/README.md`, `## Formalization Notes`):
- In Section IV-B, eq. (31) (`\label{eq:Ckk+1Event}`) is written as $t_k \le \tau_k + t_{k+1}$ in
  terms of the cumulative arrival times $t_k$ rather than the per-hop transmission times
  $T_k \le \tau_k + T_{k+1}$; `chainArrivalTime_le_succ_iff` states and proves the exact equivalence
  $t_k \le t_{k+1} \iff T_k \le \tau_k + T_{k+1}$.
- In Appendix B (`\label{sec:ProofTheorem1}`), eq. (42) asserts the conditional independence
  equality
  $\Pr[I_{k,k+1}=1 \mid \prod_{l=1}^{k-1} I_{l,l+1}=1] = \Pr[I_{k,k+1}=1 \mid I_{k-1,k}=1]$,
  which does not hold in general for $k \ge 3$ because $t_{k-1}$ is coupled to
  $t_1, \dots, t_{k-2}$; `theorem1_zeroWindow_prod_bound` proves Theorem 1 directly by induction
  via Fubini's theorem and Chebyshev's monotone/antitone covariance inequality.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2401_08258

/-! ### Section 4.2: Chain Arrival Times and Zero-Window Transitivity Reduction -/

/-- Cumulative reception time `T i + ∑ k ∈ Finset.range i, τ k` of the `i`-th event in a causal
chain (0-indexed: `i = 0` corresponds to the first event `t₁ = T₁`), where `T i` is the random
transmission/detection time of the `i`-th event and `τ k` is the inter-event action time between
events `k` and `k + 1`. -/
@[expose] def chainArrivalTime (T : ℕ → ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ :=
  T i + ∑ k ∈ Finset.range i, τ k

/-- Definitional unfolding of `chainArrivalTime`. -/
theorem chainArrivalTime_def (T : ℕ → ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    chainArrivalTime T τ i = T i + ∑ k ∈ Finset.range i, τ k :=
  rfl

/-- Evaluation lemma for `chainArrivalTime`. -/
@[simp, grind =]
theorem chainArrivalTime_apply (T : ℕ → ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    chainArrivalTime T τ i = T i + ∑ k ∈ Finset.range i, τ k :=
  rfl

/-- At index `0` (the initiating event), `chainArrivalTime T τ 0` equals `T 0`. -/
theorem chainArrivalTime_zero (T τ : ℕ → ℝ) :
    chainArrivalTime T τ 0 = T 0 := by
  simp

/-- Recurrence relation for `chainArrivalTime` at `i + 1`. -/
theorem chainArrivalTime_succ (T τ : ℕ → ℝ) (i : ℕ) :
    chainArrivalTime T τ (i + 1) = T (i + 1) + ∑ k ∈ Finset.range i, τ k + τ i := by
  rw [chainArrivalTime_apply, Finset.sum_range_succ, ← add_assoc]

/-- Zero-window (`W = 0`) correct causal ordering condition across `N` received events with arrival
times `t : Fin N → ℝ`: `t i ≤ t j` whenever `i < j`. -/
@[expose] def noCausalityViolationZeroWindow (N : ℕ) (t : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i < j → t i ≤ t j

/-- Definitional unfolding of `noCausalityViolationZeroWindow`. -/
theorem noCausalityViolationZeroWindow_def (N : ℕ) (t : Fin N → ℝ) :
    noCausalityViolationZeroWindow N t = (∀ i j : Fin N, i < j → t i ≤ t j) :=
  rfl

/-- Characterization of `noCausalityViolationZeroWindow`. -/
@[simp, grind =]
theorem noCausalityViolationZeroWindow_iff (N : ℕ) (t : Fin N → ℝ) :
    noCausalityViolationZeroWindow N t ↔ ∀ i j : Fin N, i < j → t i ≤ t j :=
  Iff.rfl

/-- Real-valued `{0, 1}` indicator `if p then 1 else 0` of a decidable causal ordering
proposition `p`. -/
@[expose] def causalIndicator (p : Prop) [Decidable p] : ℝ :=
  if p then 1 else 0

/-- Definitional unfolding of `causalIndicator`. -/
theorem causalIndicator_def (p : Prop) [Decidable p] :
    causalIndicator p = if p then 1 else 0 :=
  rfl

/-- Evaluation lemma for `causalIndicator`. -/
@[simp, grind =]
theorem causalIndicator_apply (p : Prop) [Decidable p] :
    causalIndicator p = if p then 1 else 0 :=
  rfl

/-- `causalIndicator p` equals `1` if and only if `p` holds. -/
theorem causalIndicator_eq_one_iff (p : Prop) [Decidable p] :
    causalIndicator p = 1 ↔ p := by
  simp [causalIndicator_apply]

/-- By transitivity of `≤` on `ℝ`, zero-window correct causal ordering across all `i < j` is
equivalent to non-decreasing arrival times across all adjacent pairs `(k, k + 1)`. -/
theorem noCausalityViolationZeroWindow_iff_succ (N : ℕ) (t : Fin N → ℝ) :
    noCausalityViolationZeroWindow N t ↔
      ∀ k : Fin (N - 1), t ⟨k, by omega⟩ ≤ t ⟨k + 1, by omega⟩ := by
  rw [noCausalityViolationZeroWindow_iff]
  constructor
  · intro h k
    exact h ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  · intro h i j hij
    have hmono : ∀ b : ℕ, ∀ (hb : b < N) (a : ℕ) (hab : a ≤ b),
        t ⟨a, by omega⟩ ≤ t ⟨b, hb⟩ := by
      intro b
      induction b with
      | zero =>
        intro hb a hab
        obtain rfl : a = 0 := Nat.le_zero.mp hab
        exact le_rfl
      | succ b ih =>
        intro hb a hab
        rcases eq_or_lt_of_le hab with rfl | hab_lt
        · exact le_rfl
        · have hab_le : a ≤ b := Nat.lt_succ_iff.mp hab_lt
          exact (ih (by omega) a hab_le).trans (h ⟨b, by omega⟩)
    exact hmono j.1 j.2 i.1 (le_of_lt hij)

/-- The product of adjacent causal ordering indicators equals `1` if and only if
`noCausalityViolationZeroWindow N t` holds. -/
theorem prod_causalIndicator_eq_one_iff (N : ℕ) (t : Fin N → ℝ) :
    (∏ k : Fin (N - 1), causalIndicator (t ⟨k, by omega⟩ ≤ t ⟨k + 1, by omega⟩)) = 1 ↔
      noCausalityViolationZeroWindow N t := by
  rw [noCausalityViolationZeroWindow_iff_succ]
  constructor
  · intro hprod k
    by_contra hk
    have hzero : causalIndicator (t ⟨k, by omega⟩ ≤ t ⟨k + 1, by omega⟩) = 0 := by
      simp [causalIndicator_apply, hk]
    have hprod0 :
        (∏ j : Fin (N - 1), causalIndicator (t ⟨j, by omega⟩ ≤ t ⟨j + 1, by omega⟩)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hzero
    linarith
  · intro h
    refine Finset.prod_eq_one fun k _ ↦ ?_
    exact (causalIndicator_eq_one_iff _).mpr (h k)

/-- The double product over all ordered pairs `i < j` of `causalIndicator (t i ≤ t j)` equals `1`
if and only if `noCausalityViolationZeroWindow N t` holds. -/
theorem prod_causalIndicator_lt_eq_one_iff (N : ℕ) (t : Fin N → ℝ) :
    (∏ i : Fin N, ∏ j : Fin N,
        if i < j then causalIndicator (t i ≤ t j) else 1) = 1 ↔
      noCausalityViolationZeroWindow N t := by
  rw [noCausalityViolationZeroWindow_iff]
  constructor
  · intro hprod i j hij
    by_contra hle
    have hzero : (if i < j then causalIndicator (t i ≤ t j) else 1) = 0 := by
      simp [hij, causalIndicator_apply, hle]
    have hinner :
        (∏ j' : Fin N, if i < j' then causalIndicator (t i ≤ t j') else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    have houter :
        (∏ i' : Fin N, ∏ j' : Fin N,
          if i' < j' then causalIndicator (t i' ≤ t j') else 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hinner
    linarith
  · intro h
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Finset.prod_eq_one fun j _ ↦ ?_
    split_ifs with hij
    · exact (causalIndicator_eq_one_iff _).mpr (h i j hij)
    · rfl

/-- Zero-window transitivity reduction in probability (eq. (30)): the probability that the product
of pairwise causal ordering indicators over all `i < j` equals `1` equals the probability that the
product of adjacent causal ordering indicators equals `1`. -/
theorem prob_prod_causalIndicator_lt_eq_succ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (t : Fin N → Ω → ℝ) :
    P.real {ω | (∏ i : Fin N, ∏ j : Fin N,
        if i < j then causalIndicator (t i ω ≤ t j ω) else 1) = 1} =
      P.real {ω | (∏ k : Fin (N - 1),
        causalIndicator (t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω)) = 1} := by
  congr 1
  ext ω
  exact (prod_causalIndicator_lt_eq_one_iff N (fun i ↦ t i ω)).trans
    (prod_causalIndicator_eq_one_iff N (fun i ↦ t i ω)).symm

/-- Adjacent chain arrival times satisfy `chainArrivalTime T τ k ≤ chainArrivalTime T τ (k + 1)`
if and only if `T k ≤ τ k + T (k + 1)`. -/
theorem chainArrivalTime_le_succ_iff (T τ : ℕ → ℝ) (k : ℕ) :
    chainArrivalTime T τ k ≤ chainArrivalTime T τ (k + 1) ↔ T k ≤ τ k + T (k + 1) := by
  rw [chainArrivalTime_succ, chainArrivalTime_apply]
  constructor <;> intro h <;> linarith

/-! ### Appendices A–B: Fubini + Monotone Covariance Lemma, Lemma 1, and Theorem 1 -/

private lemma prob_pair_mem_and_le_le_mul
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → α} {X Y : Ω → ℝ}
    (hZ : AEMeasurable Z P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZX_Y : IndepFun (fun ω ↦ (Z ω, X ω)) Y P)
    (hZ_X : IndepFun Z X P)
    {S : Set (α × ℝ)} (hS : MeasurableSet S)
    (hS_mono : ∀ z x₁ x₂, x₁ ≤ x₂ → (z, x₁) ∈ S → (z, x₂) ∈ S) :
    P.real {ω | (Z ω, X ω) ∈ S ∧ X ω ≤ Y ω} ≤
      P.real {ω | (Z ω, X ω) ∈ S} * P.real {ω | X ω ≤ Y ω} := by
  let μZ : Measure α := P.map Z
  let μX : Measure ℝ := P.map X
  let μY : Measure ℝ := P.map Y
  have hμZ : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ .univ, Set.preimage_univ, measure_univ]⟩
  have hμX : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  have hμY : IsProbabilityMeasure μY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hX_Y : IndepFun X Y P := hZX_Y.comp measurable_snd measurable_id
  have hZX_meas : AEMeasurable (fun ω ↦ (Z ω, X ω)) P := hZ.prodMk hX
  have hZXY_meas : AEMeasurable (fun ω ↦ ((Z ω, X ω), Y ω)) P := hZX_meas.prodMk hY
  have hXY_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hmap_ZX : P.map (fun ω ↦ (Z ω, X ω)) = μZ.prod μX :=
    hZ_X.map_prod_eq_prod_map_map hZ hX
  have hmap_ZXY : P.map (fun ω ↦ ((Z ω, X ω), Y ω)) = (μZ.prod μX).prod μY := by
    rw [hZX_Y.map_prod_eq_prod_map_map hZX_meas hY, hmap_ZX]
  have hmap_XY : P.map (fun ω ↦ (X ω, Y ω)) = μX.prod μY :=
    hX_Y.map_prod_eq_prod_map_map hX hY
  let E₂ : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  have hE₂ : MeasurableSet E₂ := measurableSet_le measurable_fst measurable_snd
  let E : Set ((α × ℝ) × ℝ) :=
    (S ×ˢ (Set.univ : Set ℝ)) ∩ ((fun p : (α × ℝ) × ℝ ↦ (p.1.2, p.2)) ⁻¹' E₂)
  have hE : MeasurableSet E :=
    (hS.prod MeasurableSet.univ).inter
      (hE₂.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let φS : α × ℝ → ℝ := S.indicator 1
  let φ₂ : ℝ × ℝ → ℝ := E₂.indicator 1
  let φE : (α × ℝ) × ℝ → ℝ := E.indicator 1
  have hφS_sm : StronglyMeasurable φS := (measurable_const.indicator hS).stronglyMeasurable
  have hφ₂_sm : StronglyMeasurable φ₂ := (measurable_const.indicator hE₂).stronglyMeasurable
  have hφE_sm : StronglyMeasurable φE := (measurable_const.indicator hE).stronglyMeasurable
  let F : ℝ → ℝ := fun x ↦ ∫ z, φS (z, x) ∂μZ
  let G : ℝ → ℝ := fun x ↦ ∫ y, φ₂ (x, y) ∂μY
  have hF_sm : StronglyMeasurable F := hφS_sm.integral_prod_left'
  have hG_sm : StronglyMeasurable G := hφ₂_sm.integral_prod_right'
  have hF_eq : ∀ x : ℝ, F x = μZ.real ((fun z : α ↦ (z, x)) ⁻¹' S) := fun x ↦ by
    have hSx : MeasurableSet ((fun z : α ↦ (z, x)) ⁻¹' S) :=
      hS.preimage (measurable_id.prodMk measurable_const)
    have hind_eq : (fun z : α ↦ φS (z, x)) = ((fun z : α ↦ (z, x)) ⁻¹' S).indicator 1 := rfl
    dsimp [F]
    rw [hind_eq, integral_indicator_one hSx]
  have hG_eq : ∀ x : ℝ, G x = μY.real (Prod.mk x ⁻¹' E₂) := fun x ↦ by
    have hYx : MeasurableSet (Prod.mk x ⁻¹' E₂) := hE₂.preimage measurable_prodMk_left
    have hind_eq : (fun y : ℝ ↦ φ₂ (x, y)) = (Prod.mk x ⁻¹' E₂).indicator 1 := rfl
    dsimp [G]
    rw [hind_eq, integral_indicator_one hYx]
  have hF_mono : Monotone F := fun x₁ x₂ hx ↦ by
    rw [hF_eq x₁, hF_eq x₂]
    exact measureReal_mono fun z hz ↦ hS_mono z x₁ x₂ hx hz
  have hG_anti : Antitone G := fun x₁ x₂ hx ↦ by
    rw [hG_eq x₂, hG_eq x₁]
    exact measureReal_mono fun y hy ↦ le_trans hx hy
  have hF2 : MemLp F 2 μX := by
    refine MemLp.of_bound hF_sm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [hF_eq x, Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hG2 : MemLp G 2 μX := by
    refine MemLp.of_bound hG_sm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [hG_eq x, Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hφS_int : Integrable φS (μZ.prod μX) := by
    refine Integrable.of_bound hφS_sm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [φS, hp]
  have hφ₂_int : Integrable φ₂ (μX.prod μY) := by
    refine Integrable.of_bound hφ₂_sm.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q ∈ E₂ <;> simp [φ₂, hq]
  have hφE_int : Integrable φE ((μZ.prod μX).prod μY) := by
    refine Integrable.of_bound hφE_sm.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ E <;> simp [φE, hp]
  have hInt1 : P.real {ω | (Z ω, X ω) ∈ S} = ∫ x, F x ∂μX := by
    have hset : {ω | (Z ω, X ω) ∈ S} = (fun ω ↦ (Z ω, X ω)) ⁻¹' S := rfl
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hZX_meas hS, hmap_ZX,
      ← measureReal_def, ← integral_indicator_one hS]
    exact integral_prod_symm φS hφS_int
  have hInt2 : P.real {ω | X ω ≤ Y ω} = ∫ x, G x ∂μX := by
    have hset : {ω | X ω ≤ Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' E₂ := rfl
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hXY_meas hE₂, hmap_XY,
      ← measureReal_def, ← integral_indicator_one hE₂]
    exact integral_prod φ₂ hφ₂_int
  have hInt3 : P.real {ω | (Z ω, X ω) ∈ S ∧ X ω ≤ Y ω} = ∫ x, F x * G x ∂μX := by
    have hset : {ω | (Z ω, X ω) ∈ S ∧ X ω ≤ Y ω} = (fun ω ↦ ((Z ω, X ω), Y ω)) ⁻¹' E := by
      ext ω
      simp [E, E₂]
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hZXY_meas hE, hmap_ZXY,
      ← measureReal_def, ← integral_indicator_one hE]
    change (∫ p, φE p ∂((μZ.prod μX).prod μY)) = ∫ x, F x * G x ∂μX
    rw [integral_prod φE hφE_int]
    have h_inner : ∀ zx : α × ℝ, (∫ y : ℝ, φE (zx, y) ∂μY) = φS zx * G zx.2 := fun zx ↦ by
      have hpt : (fun y : ℝ ↦ φE (zx, y)) = fun y : ℝ ↦ φS zx * φ₂ (zx.2, y) := by
        ext y
        by_cases h1 : zx ∈ S <;> by_cases h2 : zx.2 ≤ y <;> simp [φE, φS, φ₂, E, E₂, h1, h2]
      rw [hpt, integral_const_mul]
    simp_rw [h_inner]
    have hFG_prod_int : Integrable (fun zx : α × ℝ ↦ φS zx * G zx.2) (μZ.prod μX) := by
      refine Integrable.of_bound
        (hφS_sm.aestronglyMeasurable.mul
          (hG_sm.measurable.comp measurable_snd).aestronglyMeasurable)
        1 (Eventually.of_forall fun zx ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φS zx| ≤ 1 := by by_cases hzx : zx ∈ S <;> simp [φS, hzx]
      have h2 : |G zx.2| ≤ 1 := by
        rw [hG_eq zx.2, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      calc
        |φS zx| * |G zx.2| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [integral_prod_symm _ hFG_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact integral_mul_const (G x) fun z ↦ φS (z, x)
  have hcov : cov[F, G; μX] ≤ 0 := hF_mono.covariance_nonpos_of_antitone hG_anti hF2 hG2
  rw [covariance_eq_sub hF2 hG2] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [hInt1, hInt2, hInt3]
  linarith

/-- Joint negative correlation inequality for three mutually independent almost everywhere
measurable real random variables `t₁, t₂, t₃` on a probability space `(Ω, P)`:
`P.real {ω | t₁ ω ≤ t₂ ω ∧ t₂ ω ≤ t₃ ω} ≤ P.real {ω | t₁ ω ≤ t₂ ω} * P.real {ω | t₂ ω ≤ t₃ ω}`. -/
theorem lemma1_indep_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t₁ t₂ t₃ : Ω → ℝ}
    (hm₁ : AEMeasurable t₁ P) (hm₂ : AEMeasurable t₂ P) (hm₃ : AEMeasurable t₃ P)
    (hind : iIndepFun (fun i : Fin 3 ↦ ![t₁, t₂, t₃] i) P) :
    P.real {ω | t₁ ω ≤ t₂ ω ∧ t₂ ω ≤ t₃ ω} ≤
      P.real {ω | t₁ ω ≤ t₂ ω} * P.real {ω | t₂ ω ≤ t₃ ω} := by
  have hm_vec : ∀ i : Fin 3, AEMeasurable (![t₁, t₂, t₃] i) P := fun i ↦ by
    fin_cases i <;> assumption
  have h12 : IndepFun t₁ t₂ P := hind.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have h12_3 : IndepFun (fun ω ↦ (t₁ ω, t₂ ω)) t₃ P :=
    hind.indepFun_prodMk₀ hm_vec 0 1 2 (by decide) (by decide)
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  exact prob_pair_mem_and_le_le_mul hm₁ hm₂ hm₃ h12_3 h12 hS
    (fun _ _ _ hx hzx ↦ le_trans hzx hx)

/-- Conditional ordering inequality for three mutually independent almost everywhere measurable real
random variables `t₁, t₂, t₃` on a probability space `(Ω, P)`: conditioning on `t₁ ≤ t₂` does
not increase the probability that `t₂ ≤ t₃`, i.e.,
`(P[| {ω | t₁ ω ≤ t₂ ω}]).real {ω | t₂ ω ≤ t₃ ω} ≤ P.real {ω | t₂ ω ≤ t₃ ω}`. -/
theorem lemma1_cond_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t₁ t₂ t₃ : Ω → ℝ}
    (hm₁ : AEMeasurable t₁ P) (hm₂ : AEMeasurable t₂ P) (hm₃ : AEMeasurable t₃ P)
    (hind : iIndepFun (fun i : Fin 3 ↦ ![t₁, t₂, t₃] i) P) :
    (P[| {ω | t₁ ω ≤ t₂ ω}]).real {ω | t₂ ω ≤ t₃ ω} ≤ P.real {ω | t₂ ω ≤ t₃ ω} := by
  let A : Set Ω := {ω | t₁ ω ≤ t₂ ω}
  let B : Set Ω := {ω | t₂ ω ≤ t₃ ω}
  by_cases hA0 : P A = 0
  · rw [cond_eq_zero_of_meas_eq_zero hA0]
    simp
  · let t₁' : Ω → ℝ := hm₁.mk t₁
    let t₂' : Ω → ℝ := hm₂.mk t₂
    let t₃' : Ω → ℝ := hm₃.mk t₃
    let A' : Set Ω := {ω | t₁' ω ≤ t₂' ω}
    let B' : Set Ω := {ω | t₂' ω ≤ t₃' ω}
    have hA'm : MeasurableSet A' := measurableSet_le hm₁.measurable_mk hm₂.measurable_mk
    have hB'm : MeasurableSet B' := measurableSet_le hm₂.measurable_mk hm₃.measurable_mk
    have hAA' : A =ᵐ[P] A' := by
      filter_upwards [hm₁.ae_eq_mk, hm₂.ae_eq_mk] with ω h₁ h₂
      change t₁ ω ≤ t₂ ω ↔ t₁' ω ≤ t₂' ω
      rw [h₁, h₂]
    have hBB' : B =ᵐ[P] B' := by
      filter_upwards [hm₂.ae_eq_mk, hm₃.ae_eq_mk] with ω h₂ h₃
      change t₂ ω ≤ t₃ ω ↔ t₂' ω ≤ t₃' ω
      rw [h₂, h₃]
    have hcond_eq : P[| A] = P[| A'] := by
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hAA',
        Measure.restrict_congr_set hAA']
    have hcond_real : (P[| A]).real B = (P.real A)⁻¹ * P.real (A ∩ B) := by
      rw [hcond_eq, measureReal_def, measure_congr (cond_absolutelyContinuous hBB'),
        cond_apply hA'm P B', ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, measureReal_congr hAA',
        measureReal_congr (hAA'.inter hBB')]
    have hA_pos : 0 < P.real A := ENNReal.toReal_pos hA0 (measure_ne_top P A)
    have hmul : P.real (A ∩ B) ≤ P.real A * P.real B :=
      lemma1_indep_le_mul hm₁ hm₂ hm₃ hind
    rw [hcond_real]
    calc
      (P.real A)⁻¹ * P.real (A ∩ B)
          ≤ (P.real A)⁻¹ * (P.real A * P.real B) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hA_pos.le)
      _ = P.real B := by
            rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]

/-- Zero-window product upper bound: for `N` mutually independent almost everywhere measurable
real random variables `t : Fin N → Ω → ℝ` on `(Ω, P)`, the probability of correct zero-window
causal ordering is at most the product of the `N - 1` adjacent ordering probabilities. -/
theorem theorem1_zeroWindow_prod_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) (hind : iIndepFun t P) :
    P.real {ω | noCausalityViolationZeroWindow N (fun i ↦ t i ω)} ≤
      ∏ k : Fin (N - 1), P.real {ω | t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} := by
  have hset_eq : {ω | noCausalityViolationZeroWindow N (fun i ↦ t i ω)} =
      {ω | ∀ k : ℕ, (hk : k < N - 1) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, noCausalityViolationZeroWindow_iff_succ,
      Fin.forall_iff]
  rw [hset_eq]
  have h_ind : ∀ (m : ℕ) (hm : m ≤ N - 1),
      P.real {ω | ∀ k : ℕ, (hk : k < m) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} ≤
        ∏ k : Fin m, P.real {ω | t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} := by
    intro m
    induction m with
    | zero =>
      intro _
      have huniv :
          {ω | ∀ k : ℕ, (hk : k < 0) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} =
            Set.univ := by
        ext ω
        simp
      rw [huniv, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
    | succ m ih =>
      intro hm
      cases m with
      | zero =>
        have h1 : {ω | ∀ k : ℕ, (hk : k < 1) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} =
            {ω | t ⟨0, by omega⟩ ω ≤ t ⟨1, by omega⟩ ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h
            exact h 0 Nat.zero_lt_one
          · intro h k hk
            obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
            exact h
        rw [h1, Fin.prod_univ_one]
        rfl
      | succ r =>
        let α := Fin (r + 1) → ℝ
        let Z : Ω → α := fun ω j ↦ t ⟨j, by omega⟩ ω
        let X : Ω → ℝ := t ⟨r + 1, by omega⟩
        let Y : Ω → ℝ := t ⟨r + 2, by omega⟩
        let S : Set (α × ℝ) :=
          (⋂ j : Fin r, {p : α × ℝ | p.1 ⟨j, by omega⟩ ≤ p.1 ⟨j + 1, by omega⟩}) ∩
            {p : α × ℝ | p.1 ⟨r, by omega⟩ ≤ p.2}
        have hZ : AEMeasurable Z P := aemeasurable_pi_iff.mpr fun j ↦ htm ⟨j, by omega⟩
        have hX : AEMeasurable X P := htm ⟨r + 1, by omega⟩
        have hY : AEMeasurable Y P := htm ⟨r + 2, by omega⟩
        have hS : MeasurableSet S := by
          refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_) ?_
          · exact (measurableSet_le measurable_fst measurable_snd).preimage
              (((measurable_pi_apply (⟨j.1, by omega⟩ : Fin (r + 1))).comp measurable_fst).prodMk
                ((measurable_pi_apply
                  (⟨j.1 + 1, by omega⟩ : Fin (r + 1))).comp measurable_fst))
          · exact (measurableSet_le measurable_fst measurable_snd).preimage
              (((measurable_pi_apply (⟨r, by omega⟩ : Fin (r + 1))).comp measurable_fst).prodMk
                measurable_snd)
        have hS_mono : ∀ z x₁ x₂, x₁ ≤ x₂ → (z, x₁) ∈ S → (z, x₂) ∈ S := by
          intro z x₁ x₂ hx hzx
          simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hzx ⊢
          exact ⟨hzx.1, le_trans hzx.2 hx⟩
        let sZ : Finset (Fin N) :=
          Finset.univ.image (fun j : Fin (r + 1) ↦ (⟨j, by omega⟩ : Fin N))
        let iX : Fin N := ⟨r + 1, by omega⟩
        let iY : Fin N := ⟨r + 2, by omega⟩
        have hiX_notMem : iX ∉ sZ := by
          simp only [sZ, Finset.mem_image, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, iX]
          intro j hj
          omega
        have hiY_notMem : iY ∉ insert iX sZ := by
          simp only [Finset.mem_insert, sZ, Finset.mem_image, Finset.mem_univ, true_and,
            Fin.ext_iff, iX, iY]
          rintro (h | ⟨j, hj⟩) <;> omega
        have hZ_X : IndepFun Z X P := by
          have hind1 := hind.indepFun_finset₀ sZ {iX}
            (Finset.disjoint_singleton_right.mpr hiX_notMem) htm
          let φ : (↥sZ → ℝ) → α := fun f j ↦
            f ⟨⟨j, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          let ψ : (↥({iX} : Finset (Fin N)) → ℝ) → ℝ := fun f ↦
            f ⟨iX, Finset.mem_singleton_self iX⟩
          have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
          have hψ : Measurable ψ := measurable_pi_apply _
          exact hind1.comp hφ hψ
        have hZX_Y : IndepFun (fun ω ↦ (Z ω, X ω)) Y P := by
          have hind2 := hind.indepFun_finset₀ (insert iX sZ) {iY}
            (Finset.disjoint_singleton_right.mpr hiY_notMem) htm
          let φ : (↥(insert iX sZ) → ℝ) → α × ℝ := fun f ↦
            (fun j ↦ f ⟨⟨j, by omega⟩, Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩,
             f ⟨iX, Finset.mem_insert_self iX sZ⟩)
          let ψ : (↥({iY} : Finset (Fin N)) → ℝ) → ℝ := fun f ↦
            f ⟨iY, Finset.mem_singleton_self iY⟩
          have hφ : Measurable φ :=
            (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
          have hψ : Measurable ψ := measurable_pi_apply _
          exact hind2.comp hφ hψ
        have hZX_mem_iff : ∀ ω, (Z ω, X ω) ∈ S ↔
            ∀ k : ℕ, (hk : k < r + 1) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω := by
          intro ω
          simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Z, X]
          constructor
          · rintro ⟨h1, h2⟩ k hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
            · exact h1 ⟨k, hk_lt⟩
            · exact h2
          · intro h
            exact ⟨fun j ↦ h j.1 (Nat.lt_succ_of_lt j.2), h r (Nat.lt_succ_self r)⟩
        have h_main := prob_pair_mem_and_le_le_mul hZ hX hY hZX_Y hZ_X hS hS_mono
        have hset_lhs : {ω | ∀ k : ℕ, (hk : k < r + 2) →
              t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} =
            {ω | (Z ω, X ω) ∈ S ∧ X ω ≤ Y ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hZX_mem_iff, X, Y]
          constructor
          · intro h
            exact ⟨fun k hk ↦ h k (by omega), h (r + 1) (Nat.lt_succ_self (r + 1))⟩
          · rintro ⟨h1, h2⟩ k hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
            · exact h1 k hk_lt
            · exact h2
        have hset_prev : {ω | (Z ω, X ω) ∈ S} =
            {ω | ∀ k : ℕ, (hk : k < r + 1) → t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} := by
          ext ω
          exact hZX_mem_iff ω
        rw [hset_lhs]
        refine h_main.trans ?_
        rw [hset_prev, Fin.prod_univ_castSucc]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) measureReal_nonneg
  exact h_ind (N - 1) le_rfl

/-- Chain arrival-time zero-window product upper bound: for independent per-event
transmission/detection times `T : ℕ → Ω → ℝ` and deterministic inter-event action times
`τ : ℕ → ℝ`, the probability of correct zero-window causal ordering of the `N` cumulative arrival
times `chainArrivalTime (T · ω) τ` is at most
`∏ k : Fin (N - 1), P.real {ω | T k ω ≤ τ k + T (k + 1) ω}`. -/
theorem theorem1_zeroWindow_chain_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, AEMeasurable (T i) P) (hTind : iIndepFun (fun i : Fin N ↦ T i) P)
    (τ : ℕ → ℝ) :
    P.real {ω | noCausalityViolationZeroWindow N (fun i ↦ chainArrivalTime (fun k ↦ T k ω) τ i)} ≤
      ∏ k : Fin (N - 1), P.real {ω | T k ω ≤ τ k + T (k + 1) ω} := by
  let t : Fin N → Ω → ℝ := fun i ω ↦ chainArrivalTime (fun k ↦ T k ω) τ i
  have htm : ∀ i : Fin N, AEMeasurable (t i) P := fun i ↦ by
    simpa [t, chainArrivalTime_apply] using (hTm i.1).add_const (∑ k ∈ Finset.range i.1, τ k)
  have hind : iIndepFun t P := by
    have heq : t = fun i : Fin N ↦ (fun x : ℝ ↦ x + ∑ k ∈ Finset.range i.1, τ k) ∘ T i.1 := by
      ext i ω
      rfl
    rw [heq]
    exact hTind.comp (fun (i : Fin N) (x : ℝ) ↦ x + ∑ k ∈ Finset.range i.1, τ k)
      (fun i ↦ measurable_id.add_const _)
  have hbound := theorem1_zeroWindow_prod_bound htm hind
  have hprod_eq :
      (∏ k : Fin (N - 1), P.real {ω | t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω}) =
        ∏ k : Fin (N - 1), P.real {ω | T k ω ≤ τ k + T (k + 1) ω} := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    ext ω
    exact chainArrivalTime_le_succ_iff (fun r ↦ T r ω) τ k.1
  simpa only [t, hprod_eq] using hbound

/-- Zero-window product upper bound stated directly in terms of pairwise ordering indicators
`causalIndicator`: for mutually independent almost everywhere measurable random variables
`t : Fin N → Ω → ℝ` on `(Ω, P)`, the probability that `∏ k, causalIndicator (t k ≤ t (k + 1))`
equals `1` is at most the product of the adjacent probabilities
`P.real {ω | causalIndicator (t k ω ≤ t (k + 1) ω) = 1}`. -/
theorem theorem1_zeroWindow_indicator_prod_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) (hind : iIndepFun t P) :
    P.real {ω | (∏ k : Fin (N - 1),
        causalIndicator (t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω)) = 1} ≤
      ∏ k : Fin (N - 1),
        P.real {ω | causalIndicator (t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω) = 1} := by
  have h1 :
      {ω | (∏ k : Fin (N - 1),
        causalIndicator (t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω)) = 1} =
        {ω | noCausalityViolationZeroWindow N (fun i ↦ t i ω)} := by
    ext ω
    exact prod_causalIndicator_eq_one_iff N (fun i ↦ t i ω)
  have h2 : ∀ k : Fin (N - 1),
      {ω | causalIndicator (t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω) = 1} =
        {ω | t ⟨k, by omega⟩ ω ≤ t ⟨k + 1, by omega⟩ ω} := fun k ↦ by
    ext ω
    exact causalIndicator_eq_one_iff _
  simp_rw [h1, h2]
  exact theorem1_zeroWindow_prod_bound htm hind

/-! ### Section 4.3 & Appendix C: TWI Hölder Geometric-Mean and Maximum Bounds -/

private lemma measurable_intCeil : Measurable (Int.ceil : ℝ → ℤ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have hset : (Int.ceil : ℝ → ℤ) ⁻¹' {n} = Set.Ioc ((n : ℝ) - 1) (n : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro rfl
      exact ⟨by linarith [Int.ceil_lt_add_one x], Int.le_ceil x⟩
    · rintro ⟨h1, h2⟩
      exact Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  rw [hset]
  exact measurableSet_Ioc

/-- TWI Hölder geometric-mean upper bound: for `N ≥ 2` events with arrival times
`t : Fin N → Ω → ℝ` timestamped by a synchronous Temporal Window of Integration (TWI) of size `W`
and random window offset `ω : Ω → ℝ`, the probability of correct TWI causal ordering is bounded
above by the geometric mean of the `N - 1` adjacent ordering probabilities. -/
theorem theorem2_twi_holder_bound {N : ℕ} (hN : 2 ≤ N) (W : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) {ω : Ω → ℝ} (hωm : AEMeasurable ω P) :
    P.real {η | ∀ k : Fin (N - 1),
      shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} ≤
      ∏ k : Fin (N - 1),
        (P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (N - 1)) := by
  let t' : Fin N → Ω → ℝ := fun i ↦ (htm i).mk (t i)
  let ω' : Ω → ℝ := hωm.mk ω
  have ht'm : ∀ i, Measurable (t' i) := fun i ↦ (htm i).measurable_mk
  have hω'm : Measurable ω' := hωm.measurable_mk
  have ht'_ae : ∀ i, t' i =ᵐ[P] t i := fun i ↦ (htm i).ae_eq_mk.symm
  have hω'_ae : ω' =ᵐ[P] ω := hωm.ae_eq_mk.symm
  let E : Fin (N - 1) → Set Ω := fun k ↦
    {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
      shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)}
  let E' : Fin (N - 1) → Set Ω := fun k ↦
    {η | shiftedTwiTimestamp W (ω' η) (t' ⟨k, by omega⟩ η) ≤
      shiftedTwiTimestamp W (ω' η) (t' ⟨k + 1, by omega⟩ η)}
  have hS_meas : ∀ i : Fin N, Measurable fun η ↦ shiftedTwiTimestamp W (ω' η) (t' i η) := by
    intro i
    simp only [shiftedTwiTimestamp_apply]
    exact measurable_intCeil.comp (((ht'm i).sub hω'm).div_const W)
  have hE' : ∀ k : Fin (N - 1), MeasurableSet (E' k) := fun k ↦ by
    have hpair : Measurable fun η ↦
        (shiftedTwiTimestamp W (ω' η) (t' ⟨k, by omega⟩ η),
          shiftedTwiTimestamp W (ω' η) (t' ⟨k + 1, by omega⟩ η)) :=
      (hS_meas ⟨k, by omega⟩).prodMk (hS_meas ⟨k + 1, by omega⟩)
    exact hpair (MeasurableSet.of_discrete (s := {p : ℤ × ℤ | p.1 ≤ p.2}))
  have hEk_ae : ∀ k : Fin (N - 1), E' k =ᵐ[P] E k := fun k ↦ by
    filter_upwards [hω'_ae, ht'_ae ⟨k, by omega⟩, ht'_ae ⟨k + 1, by omega⟩] with η hω h₁ h₂
    change shiftedTwiTimestamp W (ω' η) (t' ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω' η) (t' ⟨k + 1, by omega⟩ η) ↔
      shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)
    rw [hω, h₁, h₂]
  have hInter_ae : (⋂ k : Fin (N - 1), E' k) =ᵐ[P] (⋂ k : Fin (N - 1), E k) := by
    filter_upwards [ae_all_iff.mpr hEk_ae] with η hη
    simp only [Set.mem_iInter]
    exact forall_congr' hη
  let p : ℝ := (1 : ℝ) / ((N : ℝ) - 1)
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hp_pos : 0 < p := one_div_pos.mpr hN_sub_pos
  have hp_sum : ∑ _k : Fin (N - 1), p = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    exact mul_one_div_cancel hN_sub_pos.ne'
  let f : Fin (N - 1) → Ω → ℝ≥0∞ := fun k ↦ (E' k).indicator (fun _ ↦ 1)
  have hf_meas : ∀ k ∈ (Finset.univ : Finset (Fin (N - 1))), AEMeasurable (f k) P :=
    fun k _ ↦ (measurable_const.indicator (hE' k)).aemeasurable
  have hholder := ENNReal.lintegral_prod_norm_pow_le Finset.univ hf_meas hp_sum
    (fun _ _ ↦ hp_pos.le)
  have hlhs_eq : (∫⁻ η, ∏ k : Fin (N - 1), f k η ^ p ∂P) = P (⋂ k : Fin (N - 1), E' k) := by
    have hpt : ∀ η, (∏ k : Fin (N - 1), f k η ^ p) =
        (⋂ k : Fin (N - 1), E' k).indicator (fun _ ↦ (1 : ℝ≥0∞)) η := fun η ↦ by
      by_cases hη : η ∈ ⋂ k : Fin (N - 1), E' k
      · simp only [Set.mem_iInter] at hη
        rw [Set.indicator_of_mem (Set.mem_iInter.mpr hη)]
        refine Finset.prod_eq_one fun k _ ↦ ?_
        simp [f, hη k]
      · rw [Set.indicator_of_notMem hη]
        simp only [Set.mem_iInter, not_forall] at hη
        obtain ⟨k₀, hk₀⟩ := hη
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        simp [f, hk₀, ENNReal.zero_rpow_of_pos hp_pos]
    simp_rw [hpt]
    rw [lintegral_indicator (MeasurableSet.iInter hE'), setLIntegral_const, one_mul]
  have hrhs_eq : ∀ k : Fin (N - 1), (∫⁻ η, f k η ∂P) = P (E' k) := fun k ↦ by
    rw [lintegral_indicator (hE' k), setLIntegral_const, one_mul]
  rw [hlhs_eq] at hholder
  simp_rw [hrhs_eq] at hholder
  have hrhs_ne_top : (∏ k : Fin (N - 1), P (E' k) ^ p) ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun k _ ↦ ?_
    exact ENNReal.rpow_ne_top_of_nonneg hp_pos.le (measure_ne_top P (E' k))
  have htoReal := (ENNReal.toReal_le_toReal (measure_ne_top P _) hrhs_ne_top).mpr hholder
  rw [ENNReal.toReal_prod] at htoReal
  have hset_inter : {η | ∀ k : Fin (N - 1),
      shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} = ⋂ k : Fin (N - 1), E k := by
    ext η
    simp [E]
  rw [hset_inter, ← measureReal_congr hInter_ae, measureReal_def]
  refine htoReal.trans_eq ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← ENNReal.toReal_rpow, ← measureReal_def, measureReal_congr (hEk_ae k)]

/-- Uniform `P_max` upper bound on TWI causal ordering: if each adjacent TWI ordering probability
is bounded above by `P_max`, then the joint probability of correct TWI causal ordering across all
`N ≥ 2` events is at most `P_max`. -/
theorem theorem2_twi_max_bound {N : ℕ} (hN : 2 ≤ N) (W P_max : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) {ω : Ω → ℝ} (hωm : AEMeasurable ω P)
    (hmax : ∀ k : Fin (N - 1),
      P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} ≤ P_max) :
    P.real {η | ∀ k : Fin (N - 1),
      shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} ≤ P_max := by
  have hholder := theorem2_twi_holder_bound hN W htm hωm
  let p : ℝ := (1 : ℝ) / ((N : ℝ) - 1)
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hp_nonneg : 0 ≤ p := (one_div_pos.mpr hN_sub_pos).le
  have hPmax_nonneg : 0 ≤ P_max :=
    measureReal_nonneg.trans (hmax ⟨0, by omega⟩)
  refine hholder.trans ?_
  have hprod_le :
      (∏ k : Fin (N - 1),
        (P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)}) ^ p) ≤
        ∏ _k : Fin (N - 1), P_max ^ p := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg measureReal_nonneg p) fun k _ ↦ ?_
    exact Real.rpow_le_rpow measureReal_nonneg (hmax k) hp_nonneg
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hPmax_nonneg, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [p, one_div_mul_cancel hN_sub_pos.ne', Real.rpow_one]

/-- All-pairs TWI Hölder geometric-mean upper bound (eq. (32) and Theorem 2): for `N ≥ 2` events
with arrival times `t : Fin N → Ω → ℝ` timestamped by a synchronous Temporal Window of Integration
(TWI) of size `W` and random window offset `ω : Ω → ℝ`, the probability of correct TWI causal
ordering across all pairs `i < j` is bounded above by the geometric mean of the `N - 1` adjacent
ordering probabilities. -/
theorem theorem2_twi_all_pairs_bound {N : ℕ} (hN : 2 ≤ N) (W : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) {ω : Ω → ℝ} (hωm : AEMeasurable ω P) :
    P.real {η | ∀ i j : Fin N, i < j →
      shiftedTwiTimestamp W (ω η) (t i η) ≤ shiftedTwiTimestamp W (ω η) (t j η)} ≤
      ∏ k : Fin (N - 1),
        (P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)}) ^ ((1 : ℝ) / (N - 1)) := by
  have hset :
      {η | ∀ i j : Fin N, i < j →
        shiftedTwiTimestamp W (ω η) (t i η) ≤ shiftedTwiTimestamp W (ω η) (t j η)} =
        {η | ∀ k : Fin (N - 1),
          shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} := by
    ext η
    have hiff := noCausalityViolationZeroWindow_iff_succ N
      (fun i ↦ (shiftedTwiTimestamp W (ω η) (t i η) : ℝ))
    simpa only [Set.mem_ofPred_eq, noCausalityViolationZeroWindow_iff, Int.cast_le] using hiff
  rw [hset]
  exact theorem2_twi_holder_bound hN W htm hωm

/-- TWI Hölder geometric-mean upper bound stated directly in terms of adjacent ordering
indicators `causalIndicator`: for `N ≥ 2` events timestamped by a TWI of size `W` with random
offset `ω`, the probability that the product of adjacent TWI ordering indicators equals `1` is
bounded above by the geometric mean of the `N - 1` adjacent indicator probabilities. -/
theorem theorem2_twi_indicator_prod_bound {N : ℕ} (hN : 2 ≤ N) (W : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) {ω : Ω → ℝ} (hωm : AEMeasurable ω P) :
    P.real {η | (∏ k : Fin (N - 1),
        causalIndicator (shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η))) = 1} ≤
      ∏ k : Fin (N - 1),
        (P.real {η | causalIndicator (shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)) = 1}) ^
            ((1 : ℝ) / (N - 1)) := by
  have h1 :
      {η | (∏ k : Fin (N - 1),
        causalIndicator (shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η))) = 1} =
        {η | ∀ k : Fin (N - 1),
          shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} := by
    ext η
    have hiff := (prod_causalIndicator_eq_one_iff N
      (fun i ↦ (shiftedTwiTimestamp W (ω η) (t i η) : ℝ))).trans
      (noCausalityViolationZeroWindow_iff_succ N
        (fun i ↦ (shiftedTwiTimestamp W (ω η) (t i η) : ℝ)))
    simpa only [Set.mem_ofPred_eq, Int.cast_le] using hiff
  have h2 : ∀ k : Fin (N - 1),
      {η | causalIndicator (shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)) = 1} =
        {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} := fun k ↦ by
    ext η
    exact causalIndicator_eq_one_iff _
  simp_rw [h1, h2]
  exact theorem2_twi_holder_bound hN W htm hωm

/-- Supremum `P_max` upper bound on TWI causal ordering (eq. (33)): defining `P_max` directly as
the supremum over `k : Fin (N - 1)` of the adjacent TWI ordering probabilities, the joint
probability of correct TWI causal ordering across all `N ≥ 2` events is at most `P_max`. -/
theorem theorem2_twi_sup_bound {N : ℕ} (hN : 2 ≤ N) (W : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : Fin N → Ω → ℝ}
    (htm : ∀ i, AEMeasurable (t i) P) {ω : Ω → ℝ} (hωm : AEMeasurable ω P) :
    P.real {η | ∀ k : Fin (N - 1),
      shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)} ≤
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin (N - 1) ↦
          P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
            shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)}) := by
  let P_max : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun k : Fin (N - 1) ↦
      P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨k, by omega⟩ η) ≤
        shiftedTwiTimestamp W (ω η) (t ⟨k + 1, by omega⟩ η)})
  exact theorem2_twi_max_bound hN W P_max htm hωm fun k ↦
    Finset.le_sup'
      (fun j : Fin (N - 1) ↦
        P.real {η | shiftedTwiTimestamp W (ω η) (t ⟨j, by omega⟩ η) ≤
          shiftedTwiTimestamp W (ω η) (t ⟨j + 1, by omega⟩ η)})
      (Finset.mem_univ k)

end Papers.arxiv_2401_08258
