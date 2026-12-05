module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Simulation Environment and LSTM Demand Forecasting

This module formalizes the simulation environment and Long Short-Term Memory (LSTM) demand
forecasting cell from Gustavo Bramao and Ilia Tarygin, "The New Era of Dynamic Pricing:
Synergizing Supervised Learning and Quadratic Programming" (`arXiv:2402.14844`), in Lean with
standard axioms:

1. **Baseline heuristic price and simulation features**: the rule-averaged baseline price
   `P_b = (1 / N) ∑_{i=1}^N p_i` (`baselinePrice`), the six-component simulation feature vector
   `F = (L, T, B, C, D_p, D_{np})` (`PricingFeatures`) together with its real-vector embedding
   (`PricingFeatures.toRealVec`), and the multi-criteria uncertainty-margin objective
   `α * Uncertainty - β * Margin` (`riskAdjustedObjective`) with monotonicity, antitonicity, and
   feature-grouping dominance results.
2. **LSTM demand forecasting cell**: weight and bias parameters (`LSTMWeights`), hidden and cell
   state vectors (`LSTMState` equipped with its product normed-space structure), state-input
   concatenation (`concatStateInput`), the six gate and state update equations (`lstmForgetGate`,
   `lstmInputGate`, `lstmCandidateCell`, `lstmNextCell`, `lstmOutputGate`, `lstmNextHidden`),
   single-step transition (`lstmStep`), multi-step temporal unrolling (`lstmRollout`), strict
   open-unit-interval gate bounds, strict `(-1, 1)` candidate-cell and hidden-state bounds across
   arbitrary rollouts, cell-state growth bounds, `C^∞` smoothness with respect to inputs, and a
   concrete non-degenerate `Fin 2` hidden / `Fin 3` input witness.

## Main declarations

- Simulation environment: `Papers.arxiv_2402_14844.baselinePrice`,
  `Papers.arxiv_2402_14844.baselinePrice_pos`,
  `Papers.arxiv_2402_14844.le_baselinePrice_of_forall_le`,
  `Papers.arxiv_2402_14844.baselinePrice_le_of_forall_le`,
  `Papers.arxiv_2402_14844.PricingFeatures`,
  `Papers.arxiv_2402_14844.PricingFeatures.toRealVec`,
  `Papers.arxiv_2402_14844.riskAdjustedObjective`,
  `Papers.arxiv_2402_14844.riskAdjustedObjective_dominance`,
  `Papers.arxiv_2402_14844.riskAdjustedObjective_grouping_dominance`.
- LSTM forecasting cell: `Papers.arxiv_2402_14844.LSTMWeights`,
  `Papers.arxiv_2402_14844.LSTMState`,
  `Papers.arxiv_2402_14844.concatStateInput`,
  `Papers.arxiv_2402_14844.lstmForgetGate`,
  `Papers.arxiv_2402_14844.lstmInputGate`,
  `Papers.arxiv_2402_14844.lstmCandidateCell`,
  `Papers.arxiv_2402_14844.lstmNextCell`,
  `Papers.arxiv_2402_14844.lstmOutputGate`,
  `Papers.arxiv_2402_14844.lstmNextHidden`,
  `Papers.arxiv_2402_14844.lstmStep`,
  `Papers.arxiv_2402_14844.lstmRollout`,
  `Papers.arxiv_2402_14844.abs_lstmNextHidden_lt_one`,
  `Papers.arxiv_2402_14844.abs_lstmNextCell_le`,
  `Papers.arxiv_2402_14844.abs_lstmNextCell_lt_add_one`,
  `Papers.arxiv_2402_14844.abs_lstmNextCell_le_max_of_sum_le_one`,
  `Papers.arxiv_2402_14844.abs_lstmRollout_hidden_lt_one`,
  `Papers.arxiv_2402_14844.contDiff_lstmStep_input`,
  `Papers.arxiv_2402_14844.exists_nontrivial_lstm_and_baselinePrice_witness`.

## Source correspondence

From `paper.tex` (`arXiv:2402.14844`):

- Section "Overview of the Simulation Environment": baseline heuristic rule price `baselinePrice`,
  pricing feature vector `PricingFeatures`, and uncertainty-margin optimization objective
  `riskAdjustedObjective`.
- Section "Forecasting and Distribution Models": six-equation LSTM cell (`lstmForgetGate`,
  `lstmInputGate`, `lstmCandidateCell`, `lstmNextCell`, `lstmOutputGate`, `lstmNextHidden`),
  combined transition `lstmStep`, sequence rollout `lstmRollout`, gate/state bounds, smoothness,
  and non-degenerate witness `exists_nontrivial_lstm_and_baselinePrice_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_14844

private lemma contDiff_tanh_real {k : WithTop ℕ∞} : ContDiff ℝ k Real.tanh := by
  have hfun : Real.tanh = fun z : ℝ ↦ Real.sinh z / Real.cosh z :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun z ↦ (Real.cosh_pos z).ne'

private lemma contDiff_sigmoid_real {k : WithTop ℕ∞} : ContDiff ℝ k Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-! ### Baseline Heuristic Price and Simulation Features -/

section SimulationEnvironment

/-- Heuristic baseline price `P_b = (1 / N) ∑_{i=1}^N p_i` computed as the arithmetic mean of
rule prices `p : ι → ℝ` over a finite rule index type `ι`. -/
noncomputable def baselinePrice {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  (∑ i : ι, p i) / (Fintype.card ι : ℝ)

/-- Unfolding identity for `baselinePrice`. -/
theorem baselinePrice_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    baselinePrice p = (∑ i : ι, p i) / (Fintype.card ι : ℝ) := rfl

/-- The baseline heuristic price of identically zero rule prices is zero. -/
@[simp, grind =]
theorem baselinePrice_zero {ι : Type*} [Fintype ι] :
    baselinePrice (0 : ι → ℝ) = 0 := by
  simp [baselinePrice_def]

/-- On a nonempty finite rule set, the baseline heuristic price of a constant rule price `c`
equals `c`. -/
theorem baselinePrice_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    baselinePrice (fun _i : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [baselinePrice_def, hcard]

/-- `baselinePrice` is additive in the rule-price vector. -/
@[simp, grind =]
theorem baselinePrice_add {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    baselinePrice (p + q) = baselinePrice p + baselinePrice q := by
  simp [baselinePrice_def, Finset.sum_add_distrib, add_div]

/-- `baselinePrice` commutes with scalar multiplication of rule prices. -/
@[simp, grind =]
theorem baselinePrice_smul {ι : Type*} [Fintype ι] (c : ℝ) (p : ι → ℝ) :
    baselinePrice (c • p) = c * baselinePrice p := by
  simp [baselinePrice_def, ← Finset.mul_sum, mul_div_assoc]

/-- If every rule price is strictly positive on a nonempty finite rule set, then the baseline
heuristic price is strictly positive. -/
theorem baselinePrice_pos {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) : 0 < baselinePrice p :=
  div_pos (Finset.sum_pos (fun i _hi ↦ hp i) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- If every rule price is nonnegative, then the baseline heuristic price is nonnegative. -/
theorem baselinePrice_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ baselinePrice p :=
  div_nonneg (Finset.sum_nonneg fun i _hi ↦ hp i) (Nat.cast_nonneg _)

/-- `baselinePrice` is monotone with respect to pointwise ordering of rule prices. -/
theorem baselinePrice_mono {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) : baselinePrice p ≤ baselinePrice q :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _hi ↦ hpq i) (Nat.cast_nonneg _)

/-- If every rule price on a nonempty finite rule set is at least `b`, then `b ≤ baselinePrice p`.
-/
theorem le_baselinePrice_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    {b : ℝ} (hb : ∀ i, b ≤ p i) : b ≤ baselinePrice p := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [baselinePrice_def, le_div_iff₀ hcard]
  calc b * (Fintype.card ι : ℝ)
      = ∑ _i : ι, b := by simp [mul_comm]
    _ ≤ ∑ i : ι, p i := Finset.sum_le_sum fun i _hi ↦ hb i

/-- If every rule price on a nonempty finite rule set is at most `B`, then `baselinePrice p ≤ B`. -/
theorem baselinePrice_le_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    {B : ℝ} (hB : ∀ i, p i ≤ B) : baselinePrice p ≤ B := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [baselinePrice_def, div_le_iff₀ hcard]
  calc ∑ i : ι, p i
      ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _hi ↦ hB i
    _ = B * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Simulation feature vector `F = (L, T, B, C, D_p, D_{np})` governing baseline pricing, demand
forecasting, and margin estimation. -/
@[ext]
structure PricingFeatures where
  /-- Length of rent `L`. -/
  lengthOfRent : ℝ
  /-- Advanced booking time `T`. -/
  advancedBookingTime : ℝ
  /-- Branch type identifier `B`. -/
  branchType : ℕ
  /-- Car group identifier `C`. -/
  carGroup : ℕ
  /-- Pick-up day indicator `D_p`. -/
  isPickDay : Bool
  /-- Non-pick-up day indicator `D_{np}`. -/
  isNonPickDay : Bool

namespace PricingFeatures

/-- Embed `PricingFeatures` as a 6-dimensional real input vector `(L, T, B, C, D_p, D_{np})`. -/
def toRealVec (f : PricingFeatures) : Fin 6 → ℝ :=
  ![f.lengthOfRent, f.advancedBookingTime, (f.branchType : ℝ), (f.carGroup : ℝ),
    if f.isPickDay then 1 else 0, if f.isNonPickDay then 1 else 0]

/-- Unfolding identity for `PricingFeatures.toRealVec`. -/
theorem toRealVec_def (f : PricingFeatures) :
    f.toRealVec = ![f.lengthOfRent, f.advancedBookingTime, (f.branchType : ℝ),
      (f.carGroup : ℝ), if f.isPickDay then 1 else 0, if f.isNonPickDay then 1 else 0] := rfl

/-- Coordinate `0` of `PricingFeatures.toRealVec` is `lengthOfRent`. -/
@[simp, grind =]
theorem toRealVec_zero (f : PricingFeatures) : f.toRealVec 0 = f.lengthOfRent := rfl

/-- Coordinate `1` of `PricingFeatures.toRealVec` is `advancedBookingTime`. -/
@[simp, grind =]
theorem toRealVec_one (f : PricingFeatures) : f.toRealVec 1 = f.advancedBookingTime := rfl

/-- Coordinate `2` of `PricingFeatures.toRealVec` is `(branchType : ℝ)`. -/
@[simp, grind =]
theorem toRealVec_two (f : PricingFeatures) : f.toRealVec 2 = (f.branchType : ℝ) := rfl

/-- Coordinate `3` of `PricingFeatures.toRealVec` is `(carGroup : ℝ)`. -/
@[simp, grind =]
theorem toRealVec_three (f : PricingFeatures) : f.toRealVec 3 = (f.carGroup : ℝ) := rfl

/-- Coordinate `4` of `PricingFeatures.toRealVec` encodes `isPickDay`. -/
@[simp, grind =]
theorem toRealVec_four (f : PricingFeatures) :
    f.toRealVec 4 = if f.isPickDay then 1 else 0 := rfl

/-- Coordinate `5` of `PricingFeatures.toRealVec` encodes `isNonPickDay`. -/
@[simp, grind =]
theorem toRealVec_five (f : PricingFeatures) :
    f.toRealVec 5 = if f.isNonPickDay then 1 else 0 := rfl

end PricingFeatures

/-- Multi-criteria uncertainty-margin minimization objective
`α * Uncertainty - β * Margin` balancing forecast/elasticity uncertainty against margin. -/
def riskAdjustedObjective (α β uncertainty margin : ℝ) : ℝ :=
  α * uncertainty - β * margin

/-- Unfolding identity for `riskAdjustedObjective`. -/
theorem riskAdjustedObjective_def (α β uncertainty margin : ℝ) :
    riskAdjustedObjective α β uncertainty margin = α * uncertainty - β * margin := rfl

/-- Evaluation of `riskAdjustedObjective` when both weights vanish. -/
@[simp, grind =]
theorem riskAdjustedObjective_zero_weights (uncertainty margin : ℝ) :
    riskAdjustedObjective 0 0 uncertainty margin = 0 := by
  simp [riskAdjustedObjective_def]

/-- Evaluation of `riskAdjustedObjective` at zero uncertainty. -/
@[simp, grind =]
theorem riskAdjustedObjective_zero_uncertainty (α β margin : ℝ) :
    riskAdjustedObjective α β 0 margin = -(β * margin) := by
  simp [riskAdjustedObjective_def]

/-- Evaluation of `riskAdjustedObjective` at zero margin. -/
@[simp, grind =]
theorem riskAdjustedObjective_zero_margin (α β uncertainty : ℝ) :
    riskAdjustedObjective α β uncertainty 0 = α * uncertainty := by
  simp [riskAdjustedObjective_def]

/-- For `0 ≤ α`, `riskAdjustedObjective` is monotone increasing in `uncertainty`. -/
theorem riskAdjustedObjective_le_of_uncertainty_le {α β u₁ u₂ m : ℝ}
    (hα : 0 ≤ α) (hu : u₁ ≤ u₂) :
    riskAdjustedObjective α β u₁ m ≤ riskAdjustedObjective α β u₂ m := by
  rw [riskAdjustedObjective_def, riskAdjustedObjective_def]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hu hα) (β * m)

/-- For `0 ≤ β`, `riskAdjustedObjective` is antitone (monotone decreasing) in `margin`. -/
theorem riskAdjustedObjective_le_of_margin_le {α β u m₁ m₂ : ℝ}
    (hβ : 0 ≤ β) (hm : m₁ ≤ m₂) :
    riskAdjustedObjective α β u m₂ ≤ riskAdjustedObjective α β u m₁ := by
  rw [riskAdjustedObjective_def, riskAdjustedObjective_def]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm hβ) (α * u)

/-- Dominance theorem: for nonnegative weights `0 ≤ α` and `0 ≤ β`, a feature grouping achieving
lower uncertainty (`u₁ ≤ u₂`) and higher margin (`m₂ ≤ m₁`) achieves a lower (better)
`riskAdjustedObjective` value. -/
theorem riskAdjustedObjective_dominance {α β u₁ u₂ m₁ m₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : u₁ ≤ u₂) (hm : m₂ ≤ m₁) :
    riskAdjustedObjective α β u₁ m₁ ≤ riskAdjustedObjective α β u₂ m₂ :=
  (riskAdjustedObjective_le_of_uncertainty_le hα hu).trans
    (riskAdjustedObjective_le_of_margin_le hβ hm)

/-- Strict dominance under strictly smaller uncertainty (`u₁ < u₂`, `0 < α`) and no worse
margin (`m₂ ≤ m₁`, `0 ≤ β`). -/
theorem riskAdjustedObjective_strict_dominance_left {α β u₁ u₂ m₁ m₂ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hu : u₁ < u₂) (hm : m₂ ≤ m₁) :
    riskAdjustedObjective α β u₁ m₁ < riskAdjustedObjective α β u₂ m₂ := by
  rw [riskAdjustedObjective_def, riskAdjustedObjective_def]
  have h1 : α * u₁ < α * u₂ := mul_lt_mul_of_pos_left hu hα
  have h2 : β * m₂ ≤ β * m₁ := mul_le_mul_of_nonneg_left hm hβ
  linarith

/-- Strict dominance under strictly larger margin (`m₂ < m₁`, `0 < β`) and no worse
uncertainty (`u₁ ≤ u₂`, `0 ≤ α`). -/
theorem riskAdjustedObjective_strict_dominance_right {α β u₁ u₂ m₁ m₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hu : u₁ ≤ u₂) (hm : m₂ < m₁) :
    riskAdjustedObjective α β u₁ m₁ < riskAdjustedObjective α β u₂ m₂ := by
  rw [riskAdjustedObjective_def, riskAdjustedObjective_def]
  have h1 : α * u₁ ≤ α * u₂ := mul_le_mul_of_nonneg_left hu hα
  have h2 : β * m₂ < β * m₁ := mul_lt_mul_of_pos_left hm hβ
  linarith

/-- Feature-grouping dominance: for nonnegative weights `0 ≤ α` and `0 ≤ β`, if feature
grouping `g₁` achieves lower uncertainty and higher margin than feature grouping `g₂`, then `g₁`
achieves a lower `riskAdjustedObjective` value than `g₂`. -/
theorem riskAdjustedObjective_grouping_dominance {ι : Type*}
    (uncertainty margin : ι → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {g₁ g₂ : ι} (hu : uncertainty g₁ ≤ uncertainty g₂) (hm : margin g₂ ≤ margin g₁) :
    riskAdjustedObjective α β (uncertainty g₁) (margin g₁) ≤
      riskAdjustedObjective α β (uncertainty g₂) (margin g₂) :=
  riskAdjustedObjective_dominance hα hβ hu hm

end SimulationEnvironment

/-! ### LSTM Demand Forecasting Cell -/

section LSTMCell

open scoped Matrix

/-- Parameters `(W_f, W_i, W_C, W_o, b_f, b_i, b_C, b_o)` of an LSTM cell with hidden dimension
`h` and input dimension `d`, operating on concatenated vectors `[h_{t-1}, x_t] ∈ ℝ^{h + d}`. -/
@[ext]
structure LSTMWeights (h d : ℕ) where
  /-- Forget-gate weight matrix `W_f ∈ ℝ^{h × (h + d)}`. -/
  Wf : Matrix (Fin h) (Fin (h + d)) ℝ
  /-- Input-gate weight matrix `W_i ∈ ℝ^{h × (h + d)}`. -/
  Wi : Matrix (Fin h) (Fin (h + d)) ℝ
  /-- Candidate-cell weight matrix `W_C ∈ ℝ^{h × (h + d)}`. -/
  WC : Matrix (Fin h) (Fin (h + d)) ℝ
  /-- Output-gate weight matrix `W_o ∈ ℝ^{h × (h + d)}`. -/
  Wo : Matrix (Fin h) (Fin (h + d)) ℝ
  /-- Forget-gate bias vector `b_f ∈ ℝ^h`. -/
  bf : Fin h → ℝ
  /-- Input-gate bias vector `b_i ∈ ℝ^h`. -/
  bi : Fin h → ℝ
  /-- Candidate-cell bias vector `b_C ∈ ℝ^h`. -/
  bC : Fin h → ℝ
  /-- Output-gate bias vector `b_o ∈ ℝ^h`. -/
  bo : Fin h → ℝ

/-- State `(h_t, C_t) ∈ ℝ^h × ℝ^h` of an LSTM cell of hidden dimension `h`. -/
@[ext]
structure LSTMState (h : ℕ) where
  /-- Hidden state vector `h_t ∈ ℝ^h`. -/
  hidden : Fin h → ℝ
  /-- Cell state vector `C_t ∈ ℝ^h`. -/
  cell : Fin h → ℝ

/-- Pointwise addition on `LSTMState h`. -/
instance {h : ℕ} : Add (LSTMState h) where
  add s₁ s₂ := ⟨s₁.hidden + s₂.hidden, s₁.cell + s₂.cell⟩

/-- Zero state in `LSTMState h`. -/
instance {h : ℕ} : Zero (LSTMState h) where
  zero := ⟨0, 0⟩

/-- Pointwise negation on `LSTMState h`. -/
instance {h : ℕ} : Neg (LSTMState h) where
  neg s := ⟨-s.hidden, -s.cell⟩

/-- Pointwise subtraction on `LSTMState h`. -/
instance {h : ℕ} : Sub (LSTMState h) where
  sub s₁ s₂ := ⟨s₁.hidden - s₂.hidden, s₁.cell - s₂.cell⟩

/-- Pointwise scalar multiplication on `LSTMState h`. -/
instance {h : ℕ} : SMul ℝ (LSTMState h) where
  smul c s := ⟨c • s.hidden, c • s.cell⟩

/-- Additive commutative group structure on `LSTMState h`. -/
instance {h : ℕ} : AddCommGroup (LSTMState h) where
  add_assoc a b c := by ext j <;> exact add_assoc _ _ _
  zero_add a := by ext j <;> exact zero_add _
  add_zero a := by ext j <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext j <;> exact neg_add_cancel _
  add_comm a b := by ext j <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext j <;> exact sub_eq_add_neg _ _

/-- Real module structure on `LSTMState h`. -/
instance {h : ℕ} : Module ℝ (LSTMState h) where
  one_smul a := by ext j <;> exact one_smul ℝ _
  mul_smul c d a := by ext j <;> exact mul_smul c d _
  smul_zero c := by ext j <;> exact smul_zero c
  smul_add c a b := by ext j <;> exact smul_add c _ _
  add_smul c d a := by ext j <;> exact add_smul c d _
  zero_smul a := by ext j <;> exact zero_smul ℝ _

/-- Additive equivalence between `LSTMState h` and `(Fin h → ℝ) × (Fin h → ℝ)`. -/
def lstmStateAddEquiv (h : ℕ) : LSTMState h ≃+ (Fin h → ℝ) × (Fin h → ℝ) where
  toFun s := (s.hidden, s.cell)
  invFun p := ⟨p.1, p.2⟩
  left_inv _s := rfl
  right_inv _p := rfl
  map_add' _s₁ _s₂ := rfl

/-- Unfolding identity for `lstmStateAddEquiv`. -/
theorem lstmStateAddEquiv_def (h : ℕ) (s : LSTMState h) :
    lstmStateAddEquiv h s = (s.hidden, s.cell) := rfl

/-- First coordinate of `lstmStateAddEquiv`. -/
@[simp, grind =]
theorem lstmStateAddEquiv_apply_fst (h : ℕ) (s : LSTMState h) :
    (lstmStateAddEquiv h s).1 = s.hidden := rfl

/-- Second coordinate of `lstmStateAddEquiv`. -/
@[simp, grind =]
theorem lstmStateAddEquiv_apply_snd (h : ℕ) (s : LSTMState h) :
    (lstmStateAddEquiv h s).2 = s.cell := rfl

/-- Normed additive commutative group structure on `LSTMState h` induced from
`(Fin h → ℝ) × (Fin h → ℝ)`. -/
noncomputable instance {h : ℕ} : NormedAddCommGroup (LSTMState h) :=
  NormedAddCommGroup.induced (LSTMState h) ((Fin h → ℝ) × (Fin h → ℝ))
    (lstmStateAddEquiv h) (AddEquiv.injective _)

/-- Real normed space structure on `LSTMState h`. -/
noncomputable instance {h : ℕ} : NormedSpace ℝ (LSTMState h) where
  norm_smul_le c s := by
    change ‖(c • s.hidden, c • s.cell)‖ ≤ ‖c‖ * ‖(s.hidden, s.cell)‖
    exact norm_smul_le c (s.hidden, s.cell)

/-- Continuous linear embedding from `(Fin h → ℝ) × (Fin h → ℝ)` to `LSTMState h`. -/
noncomputable def lstmStateFromProd (h : ℕ) :
    ((Fin h → ℝ) × (Fin h → ℝ)) →L[ℝ] LSTMState h where
  toFun p := ⟨p.1, p.2⟩
  map_add' _p₁ _p₂ := rfl
  map_smul' _c _p := rfl
  cont := continuous_induced_rng.mpr continuous_id

/-- Unfolding identity for `lstmStateFromProd`. -/
theorem lstmStateFromProd_def (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ)) :
    lstmStateFromProd h p = ⟨p.1, p.2⟩ := rfl

/-- Hidden component of `lstmStateFromProd`. -/
@[simp, grind =]
theorem lstmStateFromProd_hidden (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ)) :
    (lstmStateFromProd h p).hidden = p.1 := rfl

/-- Cell component of `lstmStateFromProd`. -/
@[simp, grind =]
theorem lstmStateFromProd_cell (h : ℕ) (p : (Fin h → ℝ) × (Fin h → ℝ)) :
    (lstmStateFromProd h p).cell = p.2 := rfl

/-- Concatenate previous hidden state `hPrev : Fin h → ℝ` and current input `x : Fin d → ℝ`
into `[h_{t-1}, x_t] : Fin (h + d) → ℝ`. -/
def concatStateInput {h d : ℕ} (hPrev : Fin h → ℝ) (x : Fin d → ℝ) : Fin (h + d) → ℝ :=
  Fin.append hPrev x

/-- Unfolding identity for `concatStateInput`. -/
theorem concatStateInput_def {h d : ℕ} (hPrev : Fin h → ℝ) (x : Fin d → ℝ) :
    concatStateInput hPrev x = Fin.append hPrev x := rfl

/-- Left block evaluation of `concatStateInput` on indices `Fin.castAdd d i`. -/
@[simp, grind =]
theorem concatStateInput_castAdd {h d : ℕ} (hPrev : Fin h → ℝ) (x : Fin d → ℝ) (i : Fin h) :
    concatStateInput hPrev x (Fin.castAdd d i) = hPrev i :=
  Fin.append_left hPrev x i

/-- Right block evaluation of `concatStateInput` on indices `Fin.natAdd h j`. -/
@[simp, grind =]
theorem concatStateInput_natAdd {h d : ℕ} (hPrev : Fin h → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    concatStateInput hPrev x (Fin.natAdd h j) = x j :=
  Fin.append_right hPrev x j

/-- LSTM forget gate `f_t = σ(W_f · [h_{t-1}, x_t] + b_f)`. -/
noncomputable def lstmForgetGate {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ Real.sigmoid ((w.Wf *ᵥ concatStateInput st.hidden x) j + w.bf j)

/-- Unfolding identity for `lstmForgetGate`. -/
theorem lstmForgetGate_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmForgetGate w st x =
      fun j ↦ Real.sigmoid ((w.Wf *ᵥ concatStateInput st.hidden x) j + w.bf j) := rfl

/-- Coordinatewise evaluation of `lstmForgetGate`. -/
@[simp, grind =]
theorem lstmForgetGate_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmForgetGate w st x j =
      Real.sigmoid ((w.Wf *ᵥ concatStateInput st.hidden x) j + w.bf j) := rfl

/-- LSTM input gate `i_t = σ(W_i · [h_{t-1}, x_t] + b_i)`. -/
noncomputable def lstmInputGate {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ Real.sigmoid ((w.Wi *ᵥ concatStateInput st.hidden x) j + w.bi j)

/-- Unfolding identity for `lstmInputGate`. -/
theorem lstmInputGate_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmInputGate w st x =
      fun j ↦ Real.sigmoid ((w.Wi *ᵥ concatStateInput st.hidden x) j + w.bi j) := rfl

/-- Coordinatewise evaluation of `lstmInputGate`. -/
@[simp, grind =]
theorem lstmInputGate_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmInputGate w st x j =
      Real.sigmoid ((w.Wi *ᵥ concatStateInput st.hidden x) j + w.bi j) := rfl

/-- LSTM candidate cell state `C̃_t = tanh(W_C · [h_{t-1}, x_t] + b_C)`. -/
noncomputable def lstmCandidateCell {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ Real.tanh ((w.WC *ᵥ concatStateInput st.hidden x) j + w.bC j)

/-- Unfolding identity for `lstmCandidateCell`. -/
theorem lstmCandidateCell_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmCandidateCell w st x =
      fun j ↦ Real.tanh ((w.WC *ᵥ concatStateInput st.hidden x) j + w.bC j) := rfl

/-- Coordinatewise evaluation of `lstmCandidateCell`. -/
@[simp, grind =]
theorem lstmCandidateCell_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmCandidateCell w st x j =
      Real.tanh ((w.WC *ᵥ concatStateInput st.hidden x) j + w.bC j) := rfl

/-- LSTM next cell state `C_t = f_t * C_{t-1} + i_t * C̃_t`. -/
noncomputable def lstmNextCell {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ lstmForgetGate w st x j * st.cell j +
    lstmInputGate w st x j * lstmCandidateCell w st x j

/-- Unfolding identity for `lstmNextCell`. -/
theorem lstmNextCell_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmNextCell w st x = fun j ↦ lstmForgetGate w st x j * st.cell j +
      lstmInputGate w st x j * lstmCandidateCell w st x j := rfl

/-- Coordinatewise evaluation of `lstmNextCell`. -/
@[simp, grind =]
theorem lstmNextCell_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmNextCell w st x j = lstmForgetGate w st x j * st.cell j +
      lstmInputGate w st x j * lstmCandidateCell w st x j := rfl

/-- LSTM output gate `o_t = σ(W_o · [h_{t-1}, x_t] + b_o)`. -/
noncomputable def lstmOutputGate {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ Real.sigmoid ((w.Wo *ᵥ concatStateInput st.hidden x) j + w.bo j)

/-- Unfolding identity for `lstmOutputGate`. -/
theorem lstmOutputGate_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmOutputGate w st x =
      fun j ↦ Real.sigmoid ((w.Wo *ᵥ concatStateInput st.hidden x) j + w.bo j) := rfl

/-- Coordinatewise evaluation of `lstmOutputGate`. -/
@[simp, grind =]
theorem lstmOutputGate_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmOutputGate w st x j =
      Real.sigmoid ((w.Wo *ᵥ concatStateInput st.hidden x) j + w.bo j) := rfl

/-- LSTM next hidden state `h_t = o_t * tanh(C_t)`. -/
noncomputable def lstmNextHidden {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : Fin h → ℝ :=
  fun j ↦ lstmOutputGate w st x j * Real.tanh (lstmNextCell w st x j)

/-- Unfolding identity for `lstmNextHidden`. -/
theorem lstmNextHidden_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmNextHidden w st x =
      fun j ↦ lstmOutputGate w st x j * Real.tanh (lstmNextCell w st x j) := rfl

/-- Coordinatewise evaluation of `lstmNextHidden`. -/
@[simp, grind =]
theorem lstmNextHidden_apply {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    lstmNextHidden w st x j =
      lstmOutputGate w st x j * Real.tanh (lstmNextCell w st x j) := rfl

/-- Single-step LSTM transition mapping `(h_{t-1}, C_{t-1})` and `x_t` to `(h_t, C_t)`. -/
noncomputable def lstmStep {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : LSTMState h :=
  ⟨lstmNextHidden w st x, lstmNextCell w st x⟩

/-- Unfolding identity for `lstmStep`. -/
theorem lstmStep_def {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) :
    lstmStep w st x = ⟨lstmNextHidden w st x, lstmNextCell w st x⟩ := rfl

/-- Next hidden state projection of `lstmStep`. -/
@[simp, grind =]
theorem lstmStep_hidden {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : (lstmStep w st x).hidden = lstmNextHidden w st x := rfl

/-- Next cell state projection of `lstmStep`. -/
@[simp, grind =]
theorem lstmStep_cell {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) : (lstmStep w st x).cell = lstmNextCell w st x := rfl

/-- Unroll the LSTM transition over an input sequence `xs : ℕ → Fin d → ℝ` for `T` steps
starting from initial state `st₀`. -/
noncomputable def lstmRollout {h d : ℕ} (w : LSTMWeights h d) (st₀ : LSTMState h)
    (xs : ℕ → Fin d → ℝ) (T : ℕ) : LSTMState h :=
  Nat.rec st₀ (fun t st ↦ lstmStep w st (xs t)) T

/-- Unfolding identity for `lstmRollout`. -/
theorem lstmRollout_def {h d : ℕ} (w : LSTMWeights h d) (st₀ : LSTMState h)
    (xs : ℕ → Fin d → ℝ) (T : ℕ) :
    lstmRollout w st₀ xs T = Nat.rec st₀ (fun t st ↦ lstmStep w st (xs t)) T := rfl

/-- Zero-step rollout returns the initial LSTM state `st₀`. -/
@[simp, grind =]
theorem lstmRollout_zero {h d : ℕ} (w : LSTMWeights h d) (st₀ : LSTMState h)
    (xs : ℕ → Fin d → ℝ) : lstmRollout w st₀ xs 0 = st₀ := rfl

/-- Step `t + 1` of `lstmRollout` applies `lstmStep` to the state at step `t` and input `xs t`. -/
@[simp, grind =]
theorem lstmRollout_succ {h d : ℕ} (w : LSTMWeights h d) (st₀ : LSTMState h)
    (xs : ℕ → Fin d → ℝ) (t : ℕ) :
    lstmRollout w st₀ xs (t + 1) = lstmStep w (lstmRollout w st₀ xs t) (xs t) := rfl

/-- Every coordinate of the LSTM forget gate is strictly positive. -/
theorem lstmForgetGate_pos {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : 0 < lstmForgetGate w st x j :=
  Real.sigmoid_pos _

/-- Every coordinate of the LSTM forget gate is strictly less than `1`. -/
theorem lstmForgetGate_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : lstmForgetGate w st x j < 1 :=
  Real.sigmoid_lt_one _

/-- Every coordinate of the LSTM input gate is strictly positive. -/
theorem lstmInputGate_pos {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : 0 < lstmInputGate w st x j :=
  Real.sigmoid_pos _

/-- Every coordinate of the LSTM input gate is strictly less than `1`. -/
theorem lstmInputGate_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : lstmInputGate w st x j < 1 :=
  Real.sigmoid_lt_one _

/-- Every coordinate of the LSTM output gate is strictly positive. -/
theorem lstmOutputGate_pos {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : 0 < lstmOutputGate w st x j :=
  Real.sigmoid_pos _

/-- Every coordinate of the LSTM output gate is strictly less than `1`. -/
theorem lstmOutputGate_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : lstmOutputGate w st x j < 1 :=
  Real.sigmoid_lt_one _

/-- Every coordinate of the LSTM candidate cell state satisfies `-1 < C̃_t j`. -/
theorem neg_one_lt_lstmCandidateCell {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : -1 < lstmCandidateCell w st x j :=
  Real.neg_one_lt_tanh _

/-- Every coordinate of the LSTM candidate cell state satisfies `C̃_t j < 1`. -/
theorem lstmCandidateCell_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : lstmCandidateCell w st x j < 1 :=
  Real.tanh_lt_one _

/-- Every coordinate of the LSTM candidate cell state satisfies `|C̃_t j| < 1`. -/
theorem abs_lstmCandidateCell_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : |lstmCandidateCell w st x j| < 1 :=
  Real.abs_tanh_lt_one _

/-- Every coordinate of the next LSTM hidden state satisfies `|h_t j| < 1`. -/
theorem abs_lstmNextHidden_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : |lstmNextHidden w st x j| < 1 := by
  rw [lstmNextHidden_apply, abs_mul]
  have ho0 : 0 < lstmOutputGate w st x j := lstmOutputGate_pos w st x j
  have ho1 : lstmOutputGate w st x j < 1 := lstmOutputGate_lt_one w st x j
  have ht : |Real.tanh (lstmNextCell w st x j)| < 1 := Real.abs_tanh_lt_one _
  rw [abs_of_pos ho0]
  calc lstmOutputGate w st x j * |Real.tanh (lstmNextCell w st x j)|
      ≤ 1 * |Real.tanh (lstmNextCell w st x j)| :=
        mul_le_mul_of_nonneg_right ho1.le (abs_nonneg _)
    _ = |Real.tanh (lstmNextCell w st x j)| := one_mul _
    _ < 1 := ht

/-- Every coordinate of the next LSTM hidden state satisfies `-1 < h_t j`. -/
theorem neg_one_lt_lstmNextHidden {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : -1 < lstmNextHidden w st x j :=
  (abs_lt.mp (abs_lstmNextHidden_lt_one w st x j)).1

/-- Every coordinate of the next LSTM hidden state satisfies `h_t j < 1`. -/
theorem lstmNextHidden_lt_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) : lstmNextHidden w st x j < 1 :=
  (abs_lt.mp (abs_lstmNextHidden_lt_one w st x j)).2

/-- Cell-state triangle-inequality bound:
`|C_t j| ≤ f_t j * |C_{t-1} j| + i_t j`. -/
theorem abs_lstmNextCell_le {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    |lstmNextCell w st x j| ≤
      lstmForgetGate w st x j * |st.cell j| + lstmInputGate w st x j := by
  rw [lstmNextCell_apply]
  have hf : 0 < lstmForgetGate w st x j := lstmForgetGate_pos w st x j
  have hi : 0 < lstmInputGate w st x j := lstmInputGate_pos w st x j
  have hc : |lstmCandidateCell w st x j| < 1 := abs_lstmCandidateCell_lt_one w st x j
  calc |lstmForgetGate w st x j * st.cell j + lstmInputGate w st x j * lstmCandidateCell w st x j|
      ≤ |lstmForgetGate w st x j * st.cell j| +
          |lstmInputGate w st x j * lstmCandidateCell w st x j| := abs_add_le _ _
    _ = lstmForgetGate w st x j * |st.cell j| +
          lstmInputGate w st x j * |lstmCandidateCell w st x j| := by
        rw [abs_mul, abs_mul, abs_of_pos hf, abs_of_pos hi]
    _ ≤ lstmForgetGate w st x j * |st.cell j| + lstmInputGate w st x j * 1 := by
        gcongr
    _ = lstmForgetGate w st x j * |st.cell j| + lstmInputGate w st x j := by rw [mul_one]

/-- Single-step cell-state growth bound: `|C_t j| < |C_{t-1} j| + 1`. -/
theorem abs_lstmNextCell_lt_add_one {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h)
    (x : Fin d → ℝ) (j : Fin h) :
    |lstmNextCell w st x j| < |st.cell j| + 1 := by
  have hle := abs_lstmNextCell_le w st x j
  have hf : lstmForgetGate w st x j < 1 := lstmForgetGate_lt_one w st x j
  have hi : lstmInputGate w st x j < 1 := lstmInputGate_lt_one w st x j
  have hmul : lstmForgetGate w st x j * |st.cell j| ≤ |st.cell j| := by
    calc lstmForgetGate w st x j * |st.cell j|
        ≤ 1 * |st.cell j| := mul_le_mul_of_nonneg_right hf.le (abs_nonneg _)
      _ = |st.cell j| := one_mul _
  linarith

/-- Convex-combination cell-state bound: if `f_t j + i_t j ≤ 1`, then
`|C_t j| ≤ max |C_{t-1} j| 1`. -/
theorem abs_lstmNextCell_le_max_of_sum_le_one {h d : ℕ} (w : LSTMWeights h d)
    (st : LSTMState h) (x : Fin d → ℝ) (j : Fin h)
    (hsum : lstmForgetGate w st x j + lstmInputGate w st x j ≤ 1) :
    |lstmNextCell w st x j| ≤ max |st.cell j| 1 := by
  set M : ℝ := max |st.cell j| 1
  have hM_cell : |st.cell j| ≤ M := le_max_left _ _
  have hM_one : 1 ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM_one
  have hf : 0 ≤ lstmForgetGate w st x j := (lstmForgetGate_pos w st x j).le
  have hi : 0 ≤ lstmInputGate w st x j := (lstmInputGate_pos w st x j).le
  calc |lstmNextCell w st x j|
      ≤ lstmForgetGate w st x j * |st.cell j| + lstmInputGate w st x j :=
        abs_lstmNextCell_le w st x j
    _ ≤ lstmForgetGate w st x j * M + lstmInputGate w st x j * M := by
        gcongr
        exact le_mul_of_one_le_right hi hM_one
    _ = (lstmForgetGate w st x j + lstmInputGate w st x j) * M := by ring
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsum hM_nonneg
    _ = M := one_mul M

/-- For any positive rollout horizon `0 < T`, every coordinate of the rolled-out hidden state
`(lstmRollout w st₀ xs T).hidden` lies strictly in `(-1, 1)`. -/
theorem abs_lstmRollout_hidden_lt_one {h d : ℕ} (w : LSTMWeights h d) (st₀ : LSTMState h)
    (xs : ℕ → Fin d → ℝ) {T : ℕ} (hT : 0 < T) (j : Fin h) :
    |(lstmRollout w st₀ xs T).hidden j| < 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [lstmRollout_succ, lstmStep_hidden]
  exact abs_lstmNextHidden_lt_one w (lstmRollout w st₀ xs t) (xs t) j

private lemma contDiff_concatStateInput_apply {h d : ℕ} (hPrev : Fin h → ℝ)
    (k : Fin (h + d)) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ concatStateInput hPrev x k) := by
  refine Fin.addCases
    (motive := fun k ↦ ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ concatStateInput hPrev x k))
    (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [concatStateInput_castAdd]
    exact contDiff_const
  · simp only [concatStateInput_natAdd]
    exact contDiff_pi.mp contDiff_id j

private lemma contDiff_affineGate {h d : ℕ} (M : Matrix (Fin h) (Fin (h + d)) ℝ)
    (b : Fin h → ℝ) (hPrev : Fin h → ℝ) (j : Fin h) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ (M *ᵥ concatStateInput hPrev x) j + b j) := by
  change ContDiff ℝ ⊤
    (fun x : Fin d → ℝ ↦ (∑ k : Fin (h + d), M j k * concatStateInput hPrev x k) + b j)
  exact (ContDiff.sum fun k _hk ↦
    contDiff_const.mul (contDiff_concatStateInput_apply hPrev k)).add contDiff_const

/-- Smoothness of the LSTM next cell state `x ↦ (lstmStep w st x).cell` with respect to `x`. -/
theorem contDiff_lstmStep_cell {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ (lstmStep w st x).cell) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  simp only [lstmStep_cell, lstmNextCell_apply, lstmForgetGate_apply, lstmInputGate_apply,
    lstmCandidateCell_apply]
  have hf : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦
      Real.sigmoid ((w.Wf *ᵥ concatStateInput st.hidden x) j + w.bf j)) :=
    contDiff_sigmoid_real.comp (contDiff_affineGate w.Wf w.bf st.hidden j)
  have hi : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦
      Real.sigmoid ((w.Wi *ᵥ concatStateInput st.hidden x) j + w.bi j)) :=
    contDiff_sigmoid_real.comp (contDiff_affineGate w.Wi w.bi st.hidden j)
  have hc : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦
      Real.tanh ((w.WC *ᵥ concatStateInput st.hidden x) j + w.bC j)) :=
    contDiff_tanh_real.comp (contDiff_affineGate w.WC w.bC st.hidden j)
  exact (hf.mul contDiff_const).add (hi.mul hc)

/-- Smoothness of the LSTM next hidden state `x ↦ (lstmStep w st x).hidden` with respect to `x`. -/
theorem contDiff_lstmStep_hidden {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ (lstmStep w st x).hidden) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  simp only [lstmStep_hidden, lstmNextHidden_apply, lstmOutputGate_apply]
  have ho : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦
      Real.sigmoid ((w.Wo *ᵥ concatStateInput st.hidden x) j + w.bo j)) :=
    contDiff_sigmoid_real.comp (contDiff_affineGate w.Wo w.bo st.hidden j)
  have hc : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ lstmNextCell w st x j) :=
    contDiff_pi.mp (contDiff_lstmStep_cell w st) j
  exact ho.mul (contDiff_tanh_real.comp hc)

/-- Smoothness (`ContDiff ℝ ⊤`) of the single-step LSTM transition `x ↦ lstmStep w st x` with
respect to the input feature vector `x : Fin d → ℝ`. -/
theorem contDiff_lstmStep_input {h d : ℕ} (w : LSTMWeights h d) (st : LSTMState h) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ lstmStep w st x) := by
  have hpair : ContDiff ℝ ⊤
      (fun x : Fin d → ℝ ↦ ((lstmStep w st x).hidden, (lstmStep w st x).cell)) :=
    (contDiff_lstmStep_hidden w st).prodMk (contDiff_lstmStep_cell w st)
  have heq : (fun x : Fin d → ℝ ↦ lstmStep w st x) =
      (lstmStateFromProd h) ∘
        (fun x : Fin d → ℝ ↦ ((lstmStep w st x).hidden, (lstmStep w st x).cell)) :=
    rfl
  rw [heq]
  exact (lstmStateFromProd h).contDiff.comp hpair

/-- Concrete non-degenerate witness instantiating `PricingFeatures`, `baselinePrice` on a 3-rule
pricing schedule, `riskAdjustedObjective` dominance, `LSTMWeights 2 3`, and `LSTMState 2` with
explicit non-zero weight matrices, bias vectors, initial state, and input sequence. -/
theorem exists_nontrivial_lstm_and_baselinePrice_witness :
    ∃ (features : PricingFeatures) (rules : Fin 3 → ℝ)
      (w : LSTMWeights 2 3) (st₀ : LSTMState 2) (xs : ℕ → Fin 3 → ℝ),
      features.lengthOfRent = 7 ∧
      features.advancedBookingTime = 14 ∧
      baselinePrice rules = 50 ∧
      riskAdjustedObjective 2 1 3 20 < riskAdjustedObjective 2 1 5 15 ∧
      w.Wf ≠ 0 ∧ w.Wi ≠ 0 ∧ w.WC ≠ 0 ∧ w.Wo ≠ 0 ∧
      w.bf ≠ 0 ∧ w.bi ≠ 0 ∧ w.bC ≠ 0 ∧ w.bo ≠ 0 ∧
      st₀.hidden ≠ 0 ∧ st₀.cell ≠ 0 ∧
      (∀ j : Fin 2, 0 < lstmForgetGate w st₀ (xs 0) j ∧ lstmForgetGate w st₀ (xs 0) j < 1) ∧
      (∀ j : Fin 2, |(lstmRollout w st₀ xs 2).hidden j| < 1) ∧
      (∀ j : Fin 2, |(lstmStep w st₀ (xs 0)).cell j| < |st₀.cell j| + 1) := by
  refine ⟨⟨7, 14, 1, 2, true, false⟩, ![40, 50, 60],
    ⟨Matrix.of ![![1, 0, 1, 0, 1], ![0, 1, 0, 1, 0]],
     Matrix.of ![![1, 1, 0, 0, 1], ![0, 1, 1, 0, 1]],
     Matrix.of ![![1, 0, 0, 1, 1], ![1, 1, 0, 1, 0]],
     Matrix.of ![![1, 1, 1, 0, 0], ![0, 1, 0, 1, 1]],
     ![1, -1], ![1 / 2, 1], ![-(1 / 2), 1], ![1, 1 / 2]⟩,
    ⟨![1 / 2, -(1 / 4)], ![1, -1]⟩,
    fun t ↦ ![(t : ℝ) + 1, 2, -(1 / 2)], ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [baselinePrice_def, Fin.sum_univ_three]
    norm_num
  · simp only [riskAdjustedObjective_def]
    norm_num
  · exact fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  · intro j
    exact ⟨lstmForgetGate_pos _ _ _ j, lstmForgetGate_lt_one _ _ _ j⟩
  · intro j
    exact abs_lstmRollout_hidden_lt_one _ _ _ (by decide) j
  · intro j
    rw [lstmStep_cell]
    exact abs_lstmNextCell_lt_add_one _ _ _ j

end LSTMCell

end Papers.arxiv_2402_14844
