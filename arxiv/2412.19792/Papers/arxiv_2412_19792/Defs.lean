module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v5), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions for InfAlign (`arXiv:2412.19792v5`)

Defines the canonical problem-setup, reward-calibration, and CTRL objects (`sec:setup`,
`sec:calibration`, `sec:ctrl`) from Balashankar et al.,
*InfAlign: Inference-aware language model alignment* (`arXiv:2412.19792v5`):

## Main declarations

- `Papers.arxiv_2412_19792.winIndicator`: pairwise win random variable `w_r(y, z | x)`.
- `Papers.arxiv_2412_19792.calibratedReward`: calibrated reward `C_{r, π}(x, y)`.
- `Papers.arxiv_2412_19792.winRate`: standard win rate `W_r(π₁ ≻ π₂ | x)`.
- `Papers.arxiv_2412_19792.inferenceWinRate`: inference-time win rate `W^T_r(π₁ ≻ π₂ | x)`.
- `Papers.arxiv_2412_19792.klRegRLObj`, `IsKLRegRLMaximizer`, `gibbsPolicy`: KL-regularized RL.
- `Papers.arxiv_2412_19792.infAlignObj`, `IsInfAlignMaximizer`: the InfAlign objective.
- `Papers.arxiv_2412_19792.IsContinuousPolicy`, `IsCalibratedProcedure`: continuous policies
  and calibrated inference-time procedures.
- `Papers.arxiv_2412_19792.ctrlTransformedReward`, `expTiltTransform`,
  `empiricalCalibratedReward`, `practicalCTRLReward`, `practicalCTRLPolicy`: CTRL components.
-/

public section

namespace Papers.arxiv_2412_19792

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

section WinAndCalibration

variable {X Y : Type*}

/-- The pairwise win random variable
`w_r(y, z | x) = 1{r(x, y) > r(x, z)} + (1/2) 1{r(x, y) = r(x, z)}` (`sec:setup`, `main.tex:420`),
returning `1` when `y` strictly outscores `z` under `r x`, `1 / 2` on ties, and `0` otherwise. -/
noncomputable def winIndicator (r : X → Y → ℝ) (x : X) (y z : Y) : ℝ :=
  (if r x z < r x y then (1 : ℝ) else 0) + (if r x y = r x z then (1 / 2 : ℝ) else 0)

theorem winIndicator_def (r : X → Y → ℝ) (x : X) (y z : Y) :
    winIndicator r x y z =
      (if r x z < r x y then (1 : ℝ) else 0) + (if r x y = r x z then (1 / 2 : ℝ) else 0) := by
  rfl

@[simp]
theorem winIndicator_self (r : X → Y → ℝ) (x : X) (y : Y) :
    winIndicator r x y y = 1 / 2 := by
  simp [winIndicator]

theorem winIndicator_nonneg (r : X → Y → ℝ) (x : X) (y z : Y) :
    0 ≤ winIndicator r x y z := by
  unfold winIndicator
  split_ifs <;> norm_num

theorem winIndicator_le_one (r : X → Y → ℝ) (x : X) (y z : Y) :
    winIndicator r x y z ≤ 1 := by
  unfold winIndicator
  split_ifs with h1 h2
  · linarith
  · norm_num
  · norm_num
  · norm_num

theorem winIndicator_mem_Icc (r : X → Y → ℝ) (x : X) (y z : Y) :
    winIndicator r x y z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨winIndicator_nonneg r x y z, winIndicator_le_one r x y z⟩

theorem winIndicator_add_swap (r : X → Y → ℝ) (x : X) (y z : Y) :
    winIndicator r x y z + winIndicator r x z y = 1 := by
  unfold winIndicator
  rcases lt_trichotomy (r x y) (r x z) with h | h | h
  · simp [h, h.ne, h.ne', not_lt.mpr h.le]
  · simp [h]; norm_num
  · simp [h, h.ne, h.ne', not_lt.mpr h.le]

theorem winIndicator_mono_left {r : X → Y → ℝ} {x : X} {y₁ y₂ : Y}
    (h : r x y₂ ≤ r x y₁) (z : Y) :
    winIndicator r x y₂ z ≤ winIndicator r x y₁ z := by
  unfold winIndicator
  split_ifs <;> grind

theorem winIndicator_comp_strictMono {r : X → Y → ℝ} {m : ℝ → ℝ} (hm : StrictMono m)
    (x : X) (y z : Y) :
    winIndicator (fun x' y' ↦ m (r x' y')) x y z = winIndicator r x y z := by
  simp only [winIndicator, hm.lt_iff_lt, hm.injective.eq_iff]

/-- Exponential tilting reward transformation `Φ_t(u) = sign(t) * exp(t * u)`,
where `sign(t) = 1` for `t ≥ 0` and `-1` for `t < 0` (`eqn:exp_transform`, `ctrl_new.tex:295`). -/
noncomputable def expTiltTransform (t u : ℝ) : ℝ :=
  (if 0 ≤ t then (1 : ℝ) else -1) * Real.exp (t * u)

theorem expTiltTransform_def (t u : ℝ) :
    expTiltTransform t u = (if 0 ≤ t then (1 : ℝ) else -1) * Real.exp (t * u) := by
  rfl

/-- Empirical calibrated reward `Ĉ_{r, π_ref}(x, y) = (1 / K) ∑_{i=1}^K w_r(y, z_i | x)`
(`calibrated_score`, `main.tex:612`). -/
noncomputable def empiricalCalibratedReward {κ : Type*} [Fintype κ]
    (r : X → Y → ℝ) (x : X) (z : κ → Y) (y : Y) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, winIndicator r x y (z i)

theorem empiricalCalibratedReward_def {κ : Type*} [Fintype κ]
    (r : X → Y → ℝ) (x : X) (z : κ → Y) (y : Y) :
    empiricalCalibratedReward r x z y =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, winIndicator r x y (z i) := by
  rfl

/-- Practical CTRL transformed reward `Φ ∘ Ĉ_{r, π_ref}` (`alg:practical_algorithm`,
`main.tex:631-639`), composing `Φ` with the empirical calibrated reward over reference rollouts. -/
noncomputable def practicalCTRLReward {κ : Type*} [Fintype κ]
    (Φ : ℝ → ℝ) (r : X → Y → ℝ) (rollouts : X → κ → Y) (x : X) (y : Y) : ℝ :=
  Φ (empiricalCalibratedReward r x (rollouts x) y)

theorem practicalCTRLReward_def {κ : Type*} [Fintype κ]
    (Φ : ℝ → ℝ) (r : X → Y → ℝ) (rollouts : X → κ → Y) (x : X) (y : Y) :
    practicalCTRLReward Φ r rollouts x y = Φ (empiricalCalibratedReward r x (rollouts x) y) := by
  rfl

section MeasurableWin

variable [MeasurableSpace Y]

theorem measurable_winIndicator_right {r : X → Y → ℝ} {x : X}
    (hr : Measurable (r x)) (y : Y) :
    Measurable (fun z ↦ winIndicator r x y z) := by
  unfold winIndicator
  have h1 : MeasurableSet {z | r x z < r x y} := measurableSet_lt hr measurable_const
  have h2 : MeasurableSet {z | r x y = r x z} := measurableSet_eq_fun measurable_const hr
  exact (measurable_const.ite h1 measurable_const).add (measurable_const.ite h2 measurable_const)

theorem measurable_winIndicator_uncurry {r : X → Y → ℝ} {x : X}
    (hr : Measurable (r x)) :
    Measurable (fun p : Y × Y ↦ winIndicator r x p.1 p.2) := by
  unfold winIndicator
  have h1 : MeasurableSet {p : Y × Y | r x p.2 < r x p.1} :=
    measurableSet_lt (hr.comp measurable_snd) (hr.comp measurable_fst)
  have h2 : MeasurableSet {p : Y × Y | r x p.1 = r x p.2} :=
    measurableSet_eq_fun (hr.comp measurable_fst) (hr.comp measurable_snd)
  exact (measurable_const.ite h1 measurable_const).add (measurable_const.ite h2 measurable_const)

theorem integrable_winIndicator_right {r : X → Y → ℝ} {x : X}
    (hr : Measurable (r x)) (μ : Measure Y) [IsFiniteMeasure μ] (y : Y) :
    Integrable (fun z ↦ winIndicator r x y z) μ := by
  refine Integrable.of_bound (measurable_winIndicator_right hr y).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (winIndicator_nonneg r x y z)]
  exact winIndicator_le_one r x y z

theorem integrable_winIndicator_prod {r : X → Y → ℝ} {x : X}
    (hr : Measurable (r x)) (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Integrable (fun p : Y × Y ↦ winIndicator r x p.1 p.2) (μ₁.prod μ₂) := by
  refine Integrable.of_bound (measurable_winIndicator_uncurry hr).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (winIndicator_nonneg r x p.1 p.2)]
  exact winIndicator_le_one r x p.1 p.2

/-- The calibrated reward `C_{r, μ}(x, y) := E_{z ~ μ}[w_r(y, z | x)]`
(`def:calibrate_reward`, `main.tex:424-439`), measuring the expected pairwise win indicator of `y`
against a reference response `z` drawn from `μ` at prompt `x`. -/
noncomputable def calibratedReward (r : X → Y → ℝ) (μ : Measure Y) (x : X) (y : Y) : ℝ :=
  ∫ z, winIndicator r x y z ∂μ

theorem calibratedReward_def (r : X → Y → ℝ) (μ : Measure Y) (x : X) (y : Y) :
    calibratedReward r μ x y = ∫ z, winIndicator r x y z ∂μ := by
  rfl

theorem calibratedReward_eq_measureReal {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsFiniteMeasure μ] (y : Y) :
    calibratedReward r μ x y =
      μ.real {z | r x z < r x y} + (1 / 2 : ℝ) * μ.real {z | r x y = r x z} := by
  rw [calibratedReward_def]
  have h1 : MeasurableSet {z | r x z < r x y} := measurableSet_lt hr measurable_const
  have h2 : MeasurableSet {z | r x y = r x z} := measurableSet_eq_fun measurable_const hr
  have hf1 : (fun z ↦ if r x z < r x y then (1 : ℝ) else 0) =
      Set.indicator {z | r x z < r x y} (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator]
  have hf2 : (fun z ↦ if r x y = r x z then (1 / 2 : ℝ) else 0) =
      Set.indicator {z | r x y = r x z} (fun _ ↦ (1 / 2 : ℝ)) := by
    ext z; simp [Set.indicator]
  have hi1 : Integrable (fun z ↦ if r x z < r x y then (1 : ℝ) else 0) μ := by
    rw [hf1]; exact (integrable_const (1 : ℝ)).indicator h1
  have hi2 : Integrable (fun z ↦ if r x y = r x z then (1 / 2 : ℝ) else 0) μ := by
    rw [hf2]; exact (integrable_const (1 / 2 : ℝ)).indicator h2
  simp_rw [winIndicator_def]
  rw [integral_add hi1 hi2, hf1, hf2, integral_indicator_const _ h1, integral_indicator_const _ h2]
  simp [smul_eq_mul, mul_comm]

theorem measurable_calibratedReward {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [SFinite μ] :
    Measurable (calibratedReward r μ x) := by
  change Measurable (fun y ↦ ∫ z, winIndicator r x y z ∂μ)
  exact (measurable_winIndicator_uncurry hr).stronglyMeasurable.integral_prod_right.measurable

theorem calibratedReward_nonneg (r : X → Y → ℝ) (μ : Measure Y) (x : X) (y : Y) :
    0 ≤ calibratedReward r μ x y := by
  rw [calibratedReward_def]
  exact integral_nonneg (fun z ↦ winIndicator_nonneg r x y z)

theorem calibratedReward_le_one {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsProbabilityMeasure μ] (y : Y) :
    calibratedReward r μ x y ≤ 1 := by
  rw [calibratedReward_def]
  calc
    ∫ z, winIndicator r x y z ∂μ ≤ ∫ _ : Y, (1 : ℝ) ∂μ :=
      integral_mono (integrable_winIndicator_right hr μ y) (integrable_const 1)
        (fun z ↦ winIndicator_le_one r x y z)
    _ = 1 := by simp

theorem integrable_calibratedReward {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Integrable (calibratedReward r μ₂ x) μ₁ := by
  refine Integrable.of_bound (measurable_calibratedReward hr μ₂).aestronglyMeasurable 1 ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (calibratedReward_nonneg r μ₂ x y)]
  exact calibratedReward_le_one hr μ₂ y

/-- Standard win rate `W_r(μ₁ ≻ μ₂ | x) := E_{y ~ μ₁, z ~ μ₂}[w_r(y, z | x)]`
(`def:win_rate`, `main.tex:442-455`), the expected pairwise win indicator of `y ~ μ₁` over
`z ~ μ₂` under reward `r` at prompt `x`. -/
noncomputable def winRate (r : X → Y → ℝ) (μ₁ μ₂ : Measure Y) (x : X) : ℝ :=
  ∫ p : Y × Y, winIndicator r x p.1 p.2 ∂(μ₁.prod μ₂)

theorem winRate_def (r : X → Y → ℝ) (μ₁ μ₂ : Measure Y) (x : X) :
    winRate r μ₁ μ₂ x = ∫ p : Y × Y, winIndicator r x p.1 p.2 ∂(μ₁.prod μ₂) := by
  rfl

/-- `W_r(μ₁ ≻ μ₂ | x) = E_{y ~ μ₁}[C_{r, μ₂}(x, y)]` (`main.tex:456`). -/
theorem winRate_eq_integral_calibratedReward {r : X → Y → ℝ} {x : X}
    (hr : Measurable (r x)) (μ₁ μ₂ : Measure Y) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    winRate r μ₁ μ₂ x = ∫ y, calibratedReward r μ₂ x y ∂μ₁ := by
  rw [winRate_def, integral_prod _ (integrable_winIndicator_prod hr μ₁ μ₂)]
  rfl

theorem winRate_nonneg (r : X → Y → ℝ) (μ₁ μ₂ : Measure Y) (x : X) :
    0 ≤ winRate r μ₁ μ₂ x := by
  rw [winRate_def]
  exact integral_nonneg (fun p ↦ winIndicator_nonneg r x p.1 p.2)

theorem winRate_le_one {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    winRate r μ₁ μ₂ x ≤ 1 := by
  rw [winRate_def]
  calc
    ∫ p : Y × Y, winIndicator r x p.1 p.2 ∂(μ₁.prod μ₂)
      ≤ ∫ _ : Y × Y, (1 : ℝ) ∂(μ₁.prod μ₂) :=
        integral_mono (integrable_winIndicator_prod hr μ₁ μ₂) (integrable_const 1)
          (fun p ↦ winIndicator_le_one r x p.1 p.2)
    _ = 1 := by simp

/-- Inference-time win rate `W^T_r(μ₁ ≻ μ₂ | x) := W_r(T_x(μ₁) ≻ T_x(μ₂) | x)`
(`def:pp_wr`, `main.tex:469-476`), comparing policies after applying the inference-time procedure
`T x`. -/
noncomputable def inferenceWinRate (T : X → Measure Y → Measure Y) (r : X → Y → ℝ)
    (μ₁ μ₂ : Measure Y) (x : X) : ℝ :=
  winRate r (T x μ₁) (T x μ₂) x

theorem inferenceWinRate_def (T : X → Measure Y → Measure Y) (r : X → Y → ℝ)
    (μ₁ μ₂ : Measure Y) (x : X) :
    inferenceWinRate T r μ₁ μ₂ x = winRate r (T x μ₁) (T x μ₂) x := by
  rfl

/-- `W^T_r(μ₁ ≻ μ₂ | x) = E_{y ~ T_x(μ₁)}[C_{r, T_x(μ₂)}(x, y)]`
(`lem:pp_wr`, `main.tex:480-485`, `app_proof.tex:37-49`). -/
theorem inferenceWinRate_eq_integral_calibratedReward (T : X → Measure Y → Measure Y)
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x)) (μ₁ μ₂ : Measure Y)
    [IsFiniteMeasure (T x μ₁)] [IsFiniteMeasure (T x μ₂)] :
    inferenceWinRate T r μ₁ μ₂ x = ∫ y, calibratedReward r (T x μ₂) x y ∂(T x μ₁) :=
  winRate_eq_integral_calibratedReward hr (T x μ₁) (T x μ₂)

/-- Finite-sum form of `lem:pp_wr` (`main.tex:482`, `app_proof.tex:47`). -/
theorem inferenceWinRate_eq_sum_calibratedReward [Fintype Y] [MeasurableSingletonClass Y]
    (T : X → Measure Y → Measure Y) {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ₁ μ₂ : Measure Y) [IsFiniteMeasure (T x μ₁)] [IsFiniteMeasure (T x μ₂)] :
    inferenceWinRate T r μ₁ μ₂ x =
      ∑ y : Y, calibratedReward r (T x μ₂) x y * (T x μ₁).real {y} := by
  rw [inferenceWinRate_eq_integral_calibratedReward T hr μ₁ μ₂,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

end MeasurableWin

end WinAndCalibration

section KLRLAndInfAlign

variable {X Y : Type*} [MeasurableSpace Y]

/-- The KL-regularized RL (RLHF) objective `L_{μ_ref, r, β}(μ)`
(`def:kl_rl`, `main.tex:370-405`), given by expected reward minus `β` times KL divergence from
`μ_ref` (evaluated on feasible policies with `klDiv μ μ_ref ≠ ⊤` so infinite KL is never totalized
to `0`). -/
noncomputable def klRegRLObj (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X)
    (μ : Measure Y) : ℝ :=
  ∫ y, r x y ∂μ - β * (klDiv μ μ_ref).toReal

theorem klRegRLObj_def (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X) (μ : Measure Y) :
    klRegRLObj μ_ref r β x μ = ∫ y, r x y ∂μ - β * (klDiv μ μ_ref).toReal := by
  rfl

/-- Predicate that `μStar` solves the KL-regularized RL optimization problem
(`def:kl_rl`, `main.tex:370-405`) over all probability measures with finite KL divergence from
`μ_ref` and integrable reward. -/
def IsKLRegRLMaximizer (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X)
    (μStar : Measure Y) : Prop :=
  IsProbabilityMeasure μStar ∧ klDiv μStar μ_ref ≠ ⊤ ∧ Integrable (r x) μStar ∧
    ∀ μ : Measure Y, IsProbabilityMeasure μ → klDiv μ μ_ref ≠ ⊤ → Integrable (r x) μ →
      klRegRLObj μ_ref r β x μ ≤ klRegRLObj μ_ref r β x μStar

theorem isKLRegRLMaximizer_iff (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X)
    (μStar : Measure Y) :
    IsKLRegRLMaximizer μ_ref r β x μStar ↔
      IsProbabilityMeasure μStar ∧ klDiv μStar μ_ref ≠ ⊤ ∧ Integrable (r x) μStar ∧
        ∀ μ : Measure Y, IsProbabilityMeasure μ → klDiv μ μ_ref ≠ ⊤ → Integrable (r x) μ →
          klRegRLObj μ_ref r β x μ ≤ klRegRLObj μ_ref r β x μStar :=
  Iff.rfl

/-- Partition function `Z_{μ_ref, r, β}(x) = ∫ exp(r(x, y) / β) dμ_ref(y)`. -/
noncomputable def gibbsPartition (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X) : ℝ :=
  ∫ y, Real.exp (r x y / β) ∂μ_ref

theorem gibbsPartition_def (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X) :
    gibbsPartition μ_ref r β x = ∫ y, Real.exp (r x y / β) ∂μ_ref := by
  rfl

theorem gibbsPartition_pos {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref) :
    0 < gibbsPartition μ_ref r β x := by
  rw [gibbsPartition_def]
  have hnn : 0 ≤ ∫ y, Real.exp (r x y / β) ∂μ_ref :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae : (fun y ↦ Real.exp (r x y / β)) =ᵐ[μ_ref] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint).mp h0.symm
  have hfalse : ∀ᵐ y ∂μ_ref, False := hae.mono fun y hy ↦ (Real.exp_pos _).ne' hy
  simp [ae_iff] at hfalse

/-- The Gibbs (exponentially tilted) policy
`π*_{r, β}(dy | x) ∝ π_ref(dy | x) exp(r(x, y) / β)` (`lem:kl_rl`, `app_proof.tex:16`). -/
noncomputable def gibbsPolicy (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X) : Measure Y :=
  (ENNReal.ofReal (gibbsPartition μ_ref r β x))⁻¹ •
    μ_ref.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r x y / β)))

theorem gibbsPolicy_def (μ_ref : Measure Y) (r : X → Y → ℝ) (β : ℝ) (x : X) :
    gibbsPolicy μ_ref r β x =
      (ENNReal.ofReal (gibbsPartition μ_ref r β x))⁻¹ •
        μ_ref.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (r x y / β))) := by
  rfl

theorem gibbsPolicy_eq_withDensity {μ_ref : Measure Y} {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hZ : 0 < gibbsPartition μ_ref r β x) :
    gibbsPolicy μ_ref r β x =
      μ_ref.withDensity (fun y ↦
        ENNReal.ofReal (Real.exp (r x y / β) / gibbsPartition μ_ref r β x)) := by
  ext s hs
  rw [gibbsPolicy_def, smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')]
  refine setLIntegral_congr_fun hs (fun y _ ↦ ?_)
  rw [← ENNReal.ofReal_inv_of_pos hZ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_eq_div]

theorem isProbabilityMeasure_gibbsPolicy {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref) :
    IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := by
  constructor
  have hpos : 0 < gibbsPartition μ_ref r β x := gibbsPartition_pos hint
  rw [gibbsPolicy_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  change (ENNReal.ofReal (gibbsPartition μ_ref r β x))⁻¹ *
    ENNReal.ofReal (gibbsPartition μ_ref r β x) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

theorem gibbsPolicy_absolutelyContinuous {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref) :
    gibbsPolicy μ_ref r β x ≪ μ_ref := by
  rw [gibbsPolicy_eq_withDensity (gibbsPartition_pos hint)]
  exact withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_gibbsPolicy {μ_ref : Measure Y}
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref) :
    μ_ref ≪ gibbsPolicy μ_ref r β x := by
  rw [gibbsPolicy_def]
  intro s hs
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
  rcases hs with hinv | hwd
  · exfalso
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hinv
  · exact (withDensity_absolutelyContinuous'
      (hint.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')) hwd

/-- The InfAlign objective `W^T_r(μ ≻ μ_ref | x) - β D_KL(μ ‖ μ_ref)`
(`def:kl-constrained-ppwr`, `eqn:kl-constrained-ppwr`, `main.tex:497-505`), trading off
inference-time win rate against KL divergence from `μ_ref`. -/
noncomputable def infAlignObj (T : X → Measure Y → Measure Y) (μ_ref : Measure Y)
    (r : X → Y → ℝ) (β : ℝ) (x : X) (μ : Measure Y) : ℝ :=
  inferenceWinRate T r μ μ_ref x - β * (klDiv μ μ_ref).toReal

theorem infAlignObj_def (T : X → Measure Y → Measure Y) (μ_ref : Measure Y)
    (r : X → Y → ℝ) (β : ℝ) (x : X) (μ : Measure Y) :
    infAlignObj T μ_ref r β x μ =
      inferenceWinRate T r μ μ_ref x - β * (klDiv μ μ_ref).toReal := by
  rfl

/-- Predicate that `μStar` solves the InfAlign optimization problem
(`eqn:kl-constrained-ppwr`, `main.tex:497-505`) over probability measures
with finite KL divergence from `μ_ref`. -/
def IsInfAlignMaximizer (T : X → Measure Y → Measure Y) (μ_ref : Measure Y)
    (r : X → Y → ℝ) (β : ℝ) (x : X) (μStar : Measure Y) : Prop :=
  IsProbabilityMeasure μStar ∧ klDiv μStar μ_ref ≠ ⊤ ∧
    ∀ μ : Measure Y, IsProbabilityMeasure μ → klDiv μ μ_ref ≠ ⊤ →
      infAlignObj T μ_ref r β x μ ≤ infAlignObj T μ_ref r β x μStar

theorem isInfAlignMaximizer_iff (T : X → Measure Y → Measure Y) (μ_ref : Measure Y)
    (r : X → Y → ℝ) (β : ℝ) (x : X) (μStar : Measure Y) :
    IsInfAlignMaximizer T μ_ref r β x μStar ↔
      IsProbabilityMeasure μStar ∧ klDiv μStar μ_ref ≠ ⊤ ∧
        ∀ μ : Measure Y, IsProbabilityMeasure μ → klDiv μ μ_ref ≠ ⊤ →
          infAlignObj T μ_ref r β x μ ≤ infAlignObj T μ_ref r β x μStar :=
  Iff.rfl

end KLRLAndInfAlign

section ContinuousAndCTRL

variable {X Y : Type*} [MeasurableSpace Y]

/-- A continuous language model at prompt `x` (`main.tex:509-513`, `app_proof.tex:1-8`):
`μ` is a probability measure, `r x` is measurable, and the pushforward reward distribution
`μ.map (r x)` is atomless (`NullSingletonClass`). -/
def IsContinuousPolicy (r : X → Y → ℝ) (μ : Measure Y) (x : X) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable (r x) ∧ NullSingletonClass (μ.map (r x))

theorem isContinuousPolicy_iff (r : X → Y → ℝ) (μ : Measure Y) (x : X) :
    IsContinuousPolicy r μ x ↔
      IsProbabilityMeasure μ ∧ Measurable (r x) ∧ NullSingletonClass (μ.map (r x)) :=
  Iff.rfl

/-- A calibrated inference-time procedure (`def:calibrated_transformation`,
`ctrl_new.tex:139-144`): `g : ℝ → ℝ` is measurable, nonnegative on `[0, 1]`, and integrable on
`(0, 1]` with positive integral, and for every continuous policy `μ`,
`T_x(μ)(dy) ∝ μ(dy) * g(C_{r, μ}(x, y))`. -/
def IsCalibratedProcedure (T : X → Measure Y → Measure Y) (r : X → Y → ℝ)
    (g : ℝ → ℝ) : Prop :=
  Measurable g ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) ∧
    IntegrableOn g (Set.Ioc (0 : ℝ) 1) ∧
    0 < ∫ u in Set.Ioc (0 : ℝ) 1, g u ∧
    ∀ (x : X) (μ : Measure Y), IsContinuousPolicy r μ x →
      T x μ =
        (ENNReal.ofReal (∫ y, g (calibratedReward r μ x y) ∂μ))⁻¹ •
          μ.withDensity (fun y ↦ ENNReal.ofReal (g (calibratedReward r μ x y)))

theorem isCalibratedProcedure_iff (T : X → Measure Y → Measure Y) (r : X → Y → ℝ)
    (g : ℝ → ℝ) :
    IsCalibratedProcedure T r g ↔
      Measurable g ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) ∧
        IntegrableOn g (Set.Ioc (0 : ℝ) 1) ∧
        0 < ∫ u in Set.Ioc (0 : ℝ) 1, g u ∧
        ∀ (x : X) (μ : Measure Y), IsContinuousPolicy r μ x →
          T x μ =
            (ENNReal.ofReal (∫ y, g (calibratedReward r μ x y) ∂μ))⁻¹ •
              μ.withDensity (fun y ↦ ENNReal.ofReal (g (calibratedReward r μ x y))) :=
  Iff.rfl

/-- The CTRL transformed reward `R_Φ(x, y) = Φ(C_{r, π_ref}(x, y))` (`ctrl_new.tex:28`). -/
noncomputable def ctrlTransformedReward (Φ : ℝ → ℝ) (r : X → Y → ℝ)
    (π_ref : X → Measure Y) (x : X) (y : Y) : ℝ :=
  Φ (calibratedReward r (π_ref x) x y)

theorem ctrlTransformedReward_def (Φ : ℝ → ℝ) (r : X → Y → ℝ)
    (π_ref : X → Measure Y) (x : X) (y : Y) :
    ctrlTransformedReward Φ r π_ref x y = Φ (calibratedReward r (π_ref x) x y) := by
  rfl

/-- Practical CTRL policy solving KL-regularized RL with the empirical transformed reward
(`alg:practical_algorithm`, `main.tex:631-639`), defined as the Gibbs policy under
`practicalCTRLReward Φ r rollouts`. -/
noncomputable def practicalCTRLPolicy {κ : Type*} [Fintype κ]
    (π_ref : X → Measure Y) (Φ : ℝ → ℝ) (r : X → Y → ℝ)
    (rollouts : X → κ → Y) (β : ℝ) (x : X) : Measure Y :=
  gibbsPolicy (π_ref x) (practicalCTRLReward Φ r rollouts) β x

theorem practicalCTRLPolicy_def {κ : Type*} [Fintype κ]
    (π_ref : X → Measure Y) (Φ : ℝ → ℝ) (r : X → Y → ℝ)
    (rollouts : X → κ → Y) (β : ℝ) (x : X) :
    practicalCTRLPolicy π_ref Φ r rollouts β x =
      gibbsPolicy (π_ref x) (practicalCTRLReward Φ r rollouts) β x := by
  rfl

end ContinuousAndCTRL

end Papers.arxiv_2412_19792

end
