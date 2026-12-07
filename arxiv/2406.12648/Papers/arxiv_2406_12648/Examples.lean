module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munther A. Dahleh, Thibaut Horel, M. Umar
   B. Niazi, "Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents",
   arXiv:2406.12648 (v2), https://arxiv.org/abs/2406.12648. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12648.AdjustmentMechanism
public import Papers.arxiv_2406_12648.HiddenSecondStage

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Degenerate Intended-Domain Examples

Concrete instantiations of all principal-agent contract structures and main theorems across
Sections 2–4 of `arXiv:2406.12648v2` on non-degenerate quadratic and exponential cost models.

## Main declarations

- `Papers.arxiv_2406_12648.quadStackelbergEquilibrium`: explicit closed-form complete-information
  Stackelberg equilibrium `(2 * θ / (1 + θ), 2 / (1 + θ))` for quadratic effort cost
  `φ(a) = a ^ 2 / 2` and concave principal benefit `ρ(a) = 4 * a - a ^ 2`.
- `Papers.arxiv_2406_12648.exists_ratStackelbergEquilibrium`: Stackelberg equilibrium existence
  for bounded-ratio benefit `ρ(a) = a / (1 + a ^ 2)` via
  `exists_isStackelbergEquilibrium_of_isBounded_div`.
- `Papers.arxiv_2406_12648.exists_sinStackelbergEquilibrium`: Stackelberg equilibrium existence
  for bounded continuous benefit `ρ(a) = Real.sin a` via
  `exists_isStackelbergEquilibrium_of_linear_growth`.
- `Papers.arxiv_2406_12648.twoTypeTruthfulStepContract_gt`,
  `Papers.arxiv_2406_12648.twoTypeTruthfulStepContract_lt`: non-constant reactive truthful
  two-stage step contracts over discrete types `{1, 2}` for both `u_H < u_L` and `u_L < u_H`.
- `Papers.arxiv_2406_12648.quadraticAdjustedTruthfulContract`: non-constant increasing
  second-stage schedule `u₂(a₁) = a₁ ^ 2` paired with curve penalty `f(a₁) = (2 / 5) * a₁ ^ 5`
  inducing truthful play across all types `θ ∈ (0, ∞)`.
- `Papers.arxiv_2406_12648.nonmonotoneAdjustedTruthfulContract`: non-monotone consistency curve
  `c(a₁) = a₁ / (a₁ + 1) ^ 2` (decreasing on `(1, ∞)`) still inducing truthful play across all
  `θ ∈ (0, ∞)` because `0 ≤ u₁ + u₂(a₁) c'(a₁)` holds everywhere on `(0, ∞)`.
- `Papers.arxiv_2406_12648.expExtremePenalty_penalizes`,
  `Papers.arxiv_2406_12648.expExtremePenalty_secondStageMax`: inconsistency penalization and
  second-stage optimality for the extreme adjustment penalty under exponential effort cost.

## Source correspondence

- `main.tex` (`arXiv:2406.12648v2`, Sections 2–4): concrete
  instantiations of Lemma 2, Remark 1, Proposition 2,
  Proposition 3, Definition 2, and
  Proposition 4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2406_12648

private lemma deriv_halfSq_ex (a : ℝ) : deriv (fun x : ℝ ↦ x ^ 2 / 2) a = a :=
  (by simpa using (hasDerivAt_pow 2 a).div_const 2 :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) a a).deriv

private lemma toReal_convexConj_halfSq_pos_ex {u : ℝ} (hu : 0 < u) :
    (convexConj (Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) u).toReal = u ^ 2 / 2 := by
  have h := isContractSetting_halfSq_pos.toReal_convexConj_deriv hu
  rw [deriv_halfSq_ex] at h
  rw [h]
  ring

private lemma quadPosPairSetting :
    IsContractSetting (Ioi 0) (Ioi 0) {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) where
  isOpen_A := isContractSetting_halfSq_pos.isOpen_A
  theta_pos := by
    intro θ hθ
    rcases hθ with rfl | rfl <;> norm_num
  u_cases := isContractSetting_halfSq_pos.u_cases
  diff_phi := isContractSetting_halfSq_pos.diff_phi
  strictConvex_phi := isContractSetting_halfSq_pos.strictConvex_phi
  deriv_image := isContractSetting_halfSq_pos.deriv_image

/-- Complete-information Stackelberg equilibrium for quadratic effort cost `φ(a) = a ^ 2 / 2` on
`A = U = (0, ∞)` and principal benefit `ρ(a) = 4 * a - a ^ 2`: for every type `θ > 0`, the unique
Stackelberg equilibrium is `u_e = 2 * θ / (1 + θ)`, `a_e = 2 / (1 + θ)`. -/
theorem quadStackelbergEquilibrium {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    IsStackelbergEquilibrium (Ioi 0) (Ioi 0) (fun a ↦ 4 * a - a ^ 2)
      (fun a ↦ a ^ 2 / 2) θ (2 * θ / (1 + θ)) (2 / (1 + θ)) := by
  rw [isContractSetting_halfSq_pos.isStackelbergEquilibrium_iff _ hθ]
  have hθ_pos : 0 < θ := hθ
  have h1θ_pos : 0 < 1 + θ := by linarith
  have ha_mem : 2 / (1 + θ) ∈ Ioi (0 : ℝ) := div_pos (by norm_num) h1θ_pos
  refine ⟨ha_mem, fun a _ ↦ ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [deriv_halfSq_ex a, deriv_halfSq_ex (2 / (1 + θ))]
    have hsq : 0 ≤ (1 + θ) * (a - 2 / (1 + θ)) ^ 2 :=
      mul_nonneg h1θ_pos.le (sq_nonneg _)
    have hid :
        (4 * (2 / (1 + θ)) - (2 / (1 + θ)) ^ 2 - θ * (2 / (1 + θ)) * (2 / (1 + θ))) -
          (4 * a - a ^ 2 - θ * a * a) =
        (1 + θ) * (a - 2 / (1 + θ)) ^ 2 := by
      have hne : 1 + θ ≠ 0 := h1θ_pos.ne'
      field_simp
      ring
    linarith
  · rw [deriv_halfSq_ex]
    ring

/-- Existence of a complete-information Stackelberg equilibrium on `A = U = ℝ` for quadratic cost
`φ(a) = a ^ 2 / 2` and bounded-ratio benefit `ρ(a) = a / (1 + a ^ 2)` via Remark 1. -/
theorem exists_ratStackelbergEquilibrium {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    ∃ u_e a_e, IsStackelbergEquilibrium univ univ (fun a ↦ a / (1 + a ^ 2))
      (fun a ↦ a ^ 2 / 2) θ u_e a_e := by
  refine isContractSetting_halfSq_univ.exists_isStackelbergEquilibrium_of_isBounded_div hθ
    (continuous_id.div (continuous_const.add (continuous_pow 2))
      fun a ↦ by positivity) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun y hy ↦ ?_⟩
  rcases hy with ⟨a, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  dsimp only
  by_cases ha : a = 0
  · subst ha
    norm_num
  · have heq : (a / (1 + a ^ 2)) / a = 1 / (1 + a ^ 2) := by
      field_simp
    rw [heq, abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (by linarith [sq_nonneg a])

/-- Existence of a complete-information Stackelberg equilibrium on `A = U = ℝ` for quadratic cost
`φ(a) = a ^ 2 / 2` and sinusoidal principal benefit `ρ(a) = Real.sin a` via Remark 1. -/
theorem exists_sinStackelbergEquilibrium {θ : ℝ} (hθ : θ ∈ Ioi (0 : ℝ)) :
    ∃ u_e a_e, IsStackelbergEquilibrium univ univ Real.sin (fun a ↦ a ^ 2 / 2) θ u_e a_e := by
  refine isContractSetting_halfSq_univ.exists_isStackelbergEquilibrium_of_linear_growth hθ
    Real.continuous_sin (C := 1) fun a ↦ ?_
  have h1 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
  linarith [abs_nonneg a]

/-- Non-constant reactive two-stage step contract `stepContract 2 (3 / 2) (5 / 4) 1` (with
`u_H = 1 < 5 / 4 = u_L`) inducing truthful play over discrete types `Θ = {1, 2}` under quadratic
effort cost `φ(a) = a ^ 2 / 2`. -/
theorem twoTypeTruthfulStepContract_gt :
    InducesTruthfulPlay (Ioi 0) (fun a ↦ a ^ 2 / 2) {1, 2} (stepContract 2 (3 / 2) (5 / 4) 1) := by
  refine (inducesTruthfulPlay_stepContract_iff_of_gt quadPosPairSetting Ioi_subset_Ici_self
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [deriv_halfSq_ex]; norm_num) (by rw [deriv_halfSq_ex]; norm_num)
    (by norm_num)).2 ?_
  rw [truthThresholdCond_def,
    toReal_convexConj_halfSq_pos_ex (by norm_num),
    toReal_convexConj_halfSq_pos_ex (by norm_num),
    toReal_convexConj_halfSq_pos_ex (by norm_num)]
  norm_num

/-- Non-constant reactive two-stage step contract `stepContract 2 (6 / 5) 1 (5 / 4)` (with
`u_L = 1 < 5 / 4 = u_H`) inducing truthful play over discrete types `Θ = {1, 2}` under quadratic
effort cost `φ(a) = a ^ 2 / 2`. -/
theorem twoTypeTruthfulStepContract_lt :
    InducesTruthfulPlay (Ioi 0) (fun a ↦ a ^ 2 / 2) {1, 2} (stepContract 2 (6 / 5) 1 (5 / 4)) := by
  refine (inducesTruthfulPlay_stepContract_iff_of_lt quadPosPairSetting Ioi_subset_Ici_self
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [deriv_halfSq_ex]; norm_num) (by rw [deriv_halfSq_ex]; norm_num)
    (by norm_num)).2 ?_
  rw [truthThresholdCond_def,
    toReal_convexConj_halfSq_pos_ex (by norm_num),
    toReal_convexConj_halfSq_pos_ex (by norm_num),
    toReal_convexConj_halfSq_pos_ex (by norm_num)]
  norm_num

/-- Non-trivial adjusted two-stage contract on `A = U = Θ = (0, ∞)` with quadratic effort cost
`φ(a) = a ^ 2 / 2`, strictly increasing second-stage incentive `u₂(a₁) = a₁ ^ 2`, consistency curve
`c(a₁) = a₁ ^ 3`, and curve-supported penalty `f(a₁) = (2 / 5) * a₁ ^ 5` inducing truthful play
across all types `θ ∈ (0, ∞)`. -/
theorem quadraticAdjustedTruthfulContract :
    let A : Set ℝ := Ioi 0
    let φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
    let u₁ : ℝ := 1
    let u₂ : ℝ → ℝ := fun a ↦ a ^ 2
    let f : ℝ → ℝ := fun a ↦ (2 / 5) * a ^ 5
    InducesTruthfulAdjustedPlay A φ (Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ := by
  dsimp only
  set A : Set ℝ := Ioi 0
  set φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
  set u₁ : ℝ := 1
  set u₂ : ℝ → ℝ := fun a ↦ a ^ 2
  set f : ℝ → ℝ := fun a ↦ (2 / 5) * a ^ 5
  have hsetting := isContractSetting_halfSq_pos
  have hu₁ : u₁ ∈ Ioi (0 : ℝ) := zero_lt_one
  have hu₂ : ∀ a ∈ A, u₂ a ∈ Ioi (0 : ℝ) := fun a ha ↦ sq_pos_of_pos ha
  have hu₂diff : DifferentiableOn ℝ u₂ A := by fun_prop
  have hu₂mono : MonotoneOn u₂ A := fun a ha b _ hab ↦
    pow_le_pow_left₀ (ha : 0 < a).le hab 2
  have hdInv : ∀ u ∈ Ioi (0 : ℝ), derivInv A φ u = u := fun u hu ↦ by
    simpa [deriv_halfSq_ex u] using hsetting.derivInv_deriv hu
  have hc_eq : ∀ a ∈ A, consistencyCurve A φ u₁ u₂ a = a ^ 3 := fun a ha ↦ by
    rw [consistencyCurve_def, deriv_halfSq_ex a]
    have hmem : u₂ a / u₁ * a ∈ Ioi (0 : ℝ) := by
      dsimp [u₂, u₁]
      rw [div_one]
      exact mul_pos (sq_pos_of_pos ha) ha
    rw [hdInv _ hmem]
    dsimp [u₂, u₁]
    ring
  have hcdiff : DifferentiableOn ℝ (consistencyCurve A φ u₁ u₂) A := by
    intro a ha
    have hev : consistencyCurve A φ u₁ u₂ =ᶠ[𝓝 a] fun x : ℝ ↦ x ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact hc_eq x hx
    exact (hev.differentiableAt_iff.2 (by fun_prop)).differentiableWithinAt
  rw [inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn_u₂ hsetting u₁ hu₁ u₂ f hu₂
    hu₂diff hcdiff hu₂mono]
  refine ⟨by fun_prop, fun a₁ ha₁ ↦ ?_⟩
  have hevA : ∀ᶠ x in 𝓝 a₁, x ∈ A := isOpen_Ioi.mem_nhds ha₁
  have hf_deriv : deriv f a₁ = 2 * a₁ ^ 4 := by
    rw [((hasDerivAt_pow 5 a₁).const_mul (2 / 5 : ℝ)).deriv]
    ring
  have hg_eq : (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) =ᶠ[𝓝 a₁]
      fun x : ℝ ↦ x ^ 5 := by
    filter_upwards [hevA] with x hx
    rw [hc_eq x hx]
    dsimp [u₂]
    ring
  have hg_deriv : deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ = 5 * a₁ ^ 4 := by
    rw [hg_eq.deriv_eq]
    simp
  have hφc_eq : (φ ∘ consistencyCurve A φ u₁ u₂) =ᶠ[𝓝 a₁]
      fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 6 := by
    filter_upwards [hevA] with x hx
    simp only [Function.comp_apply, hc_eq x hx, φ]
    ring
  have hφc_deriv : deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ = 3 * a₁ ^ 5 := by
    rw [hφc_eq.deriv_eq, ((hasDerivAt_pow 6 a₁).const_mul (1 / 2 : ℝ)).deriv]
    ring
  have ha₁_ne : a₁ ≠ 0 := (ha₁ : 0 < a₁).ne'
  rw [hf_deriv, hg_deriv, hφc_deriv, deriv_halfSq_ex a₁]
  dsimp [u₁]
  field_simp
  ring

private lemma hasDerivAt_inv_add_one_pow (k : ℕ) {a : ℝ} (ha : a + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x + 1)⁻¹ ^ k) (-(k : ℝ) * (a + 1)⁻¹ ^ (k + 1)) a := by
  have hinv : HasDerivAt (fun x : ℝ ↦ (x + 1)⁻¹) (-(a + 1)⁻¹ ^ 2) a := by
    refine ((hasDerivAt_id a).add_const 1).inv ha |>.congr_deriv ?_
    rw [id_eq, neg_div, one_div, inv_pow]
  refine ((hasDerivAt_pow k (a + 1)⁻¹).comp a hinv).congr_deriv ?_
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

/-- Non-monotone adjusted two-stage contract on `A = U = Θ = (0, ∞)` with quadratic effort cost
`φ(a) = a ^ 2 / 2`, `u₁ = 1`, `u₂(a₁) = (a₁ + 1)⁻¹ ^ 2`, consistency curve
`c(a₁) = a₁ * (a₁ + 1)⁻¹ ^ 2` (which decreases on `(1, ∞)`), and
`f(a₁) = (2 / 3) * (a₁ + 1)⁻¹ ^ 3 - (1 / 2) * (a₁ + 1)⁻¹ ^ 4`: `c` is not monotone on `A`,
yet the contract induces truthful play across all `θ ∈ (0, ∞)` via
`inducesTruthfulAdjustedPlay_curve_iff_deriv`. -/
theorem nonmonotoneAdjustedTruthfulContract :
    let A : Set ℝ := Ioi 0
    let φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
    let u₁ : ℝ := 1
    let u₂ : ℝ → ℝ := fun a ↦ (a + 1)⁻¹ ^ 2
    let f : ℝ → ℝ := fun a ↦ (2 / 3) * (a + 1)⁻¹ ^ 3 - (1 / 2) * (a + 1)⁻¹ ^ 4
    ¬ MonotoneOn (consistencyCurve A φ u₁ u₂) A ∧
      InducesTruthfulAdjustedPlay A φ (Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ := by
  dsimp only
  set A : Set ℝ := Ioi 0
  set φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
  set u₁ : ℝ := 1
  set u₂ : ℝ → ℝ := fun a ↦ (a + 1)⁻¹ ^ 2
  set f : ℝ → ℝ := fun a ↦ (2 / 3) * (a + 1)⁻¹ ^ 3 - (1 / 2) * (a + 1)⁻¹ ^ 4
  have hsetting := isContractSetting_halfSq_pos
  have hu₁ : u₁ ∈ Ioi (0 : ℝ) := zero_lt_one
  have hu₂ : ∀ a ∈ A, u₂ a ∈ Ioi (0 : ℝ) := fun a ha ↦ by
    have ha_pos : 0 < a := ha
    change 0 < (a + 1)⁻¹ ^ 2; positivity
  have hdInv : ∀ u ∈ Ioi (0 : ℝ), derivInv A φ u = u := fun u hu ↦ by
    simpa [deriv_halfSq_ex u] using hsetting.derivInv_deriv hu
  have hc_eq : ∀ a ∈ A, consistencyCurve A φ u₁ u₂ a = a * (a + 1)⁻¹ ^ 2 := fun a ha ↦ by
    rw [consistencyCurve_def, deriv_halfSq_ex a]
    have ha_pos : 0 < a := ha
    have hmem : u₂ a / u₁ * a ∈ Ioi (0 : ℝ) := by
      change 0 < u₂ a / u₁ * a
      dsimp [u₂, u₁]; rw [div_one]; positivity
    rw [hdInv _ hmem]
    dsimp [u₂, u₁]; ring
  refine ⟨fun hmono ↦ ?_, ?_⟩
  · have h1A : (1 : ℝ) ∈ A := by norm_num [A]
    have h2A : (2 : ℝ) ∈ A := by norm_num [A]
    have h12 := hmono h1A h2A (by norm_num)
    rw [hc_eq 1 h1A, hc_eq 2 h2A] at h12
    norm_num at h12
  · have hu₂diff : DifferentiableOn ℝ u₂ A := fun a ha ↦ by
      have ha_pos : 0 < a := ha
      have ha1 : a + 1 ≠ 0 := by positivity
      exact (hasDerivAt_inv_add_one_pow 2 ha1).differentiableAt.differentiableWithinAt
    have hcdiff : DifferentiableOn ℝ (consistencyCurve A φ u₁ u₂) A := fun a ha ↦ by
      have ha_pos : 0 < a := ha
      have ha1 : a + 1 ≠ 0 := by positivity
      have hev : consistencyCurve A φ u₁ u₂ =ᶠ[𝓝 a] fun x : ℝ ↦ x * (x + 1)⁻¹ ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx; exact hc_eq x hx
      exact (hev.differentiableAt_iff.2
        ((hasDerivAt_id a).mul (hasDerivAt_inv_add_one_pow 2 ha1)).differentiableAt)
        |>.differentiableWithinAt
    rw [inducesTruthfulAdjustedPlay_curve_iff_deriv hsetting u₁ hu₁ u₂ f hu₂ hu₂diff hcdiff]
    refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ ↦ ?_, fun a₁ ha₁ ↦ ?_⟩
    · have ha_pos : 0 < a := ha
      have ha1 : a + 1 ≠ 0 := by positivity
      exact (((hasDerivAt_inv_add_one_pow 3 ha1).const_mul (2 / 3 : ℝ)).sub
        ((hasDerivAt_inv_add_one_pow 4 ha1).const_mul (1 / 2 : ℝ))).differentiableAt
        |>.differentiableWithinAt
    · have ha₁_pos : 0 < a₁ := ha₁
      have ha1 : a₁ + 1 ≠ 0 := by positivity
      have hevA : ∀ᶠ x in 𝓝 a₁, x ∈ A := isOpen_Ioi.mem_nhds ha₁
      have hf_at : HasDerivAt f (-2 * (a₁ + 1)⁻¹ ^ 4 + 2 * (a₁ + 1)⁻¹ ^ 5) a₁ := by
        refine (((hasDerivAt_inv_add_one_pow 3 ha1).const_mul (2 / 3 : ℝ)).sub
          ((hasDerivAt_inv_add_one_pow 4 ha1).const_mul (1 / 2 : ℝ))).congr_deriv ?_
        norm_num; ring
      have hg_eq : (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) =ᶠ[𝓝 a₁]
          fun x : ℝ ↦ x * (x + 1)⁻¹ ^ 4 := by
        filter_upwards [hevA] with x hx; rw [hc_eq x hx]; dsimp [u₂]; ring
      have hg_at : HasDerivAt (fun x : ℝ ↦ x * (x + 1)⁻¹ ^ 4)
          ((a₁ + 1)⁻¹ ^ 4 - 4 * a₁ * (a₁ + 1)⁻¹ ^ 5) a₁ := by
        refine ((hasDerivAt_id a₁).fun_mul (hasDerivAt_inv_add_one_pow 4 ha1)).congr_deriv ?_
        norm_num; ring
      have hφc_eq : (φ ∘ consistencyCurve A φ u₁ u₂) =ᶠ[𝓝 a₁]
          fun x : ℝ ↦ ((1 / 2 : ℝ) * x ^ 2) * (x + 1)⁻¹ ^ 4 := by
        filter_upwards [hevA] with x hx
        simp only [Function.comp_apply, hc_eq x hx, φ]; ring
      have hφc_at : HasDerivAt (fun x : ℝ ↦ ((1 / 2 : ℝ) * x ^ 2) * (x + 1)⁻¹ ^ 4)
          (a₁ * (a₁ + 1)⁻¹ ^ 4 - 2 * a₁ ^ 2 * (a₁ + 1)⁻¹ ^ 5) a₁ := by
        refine (((hasDerivAt_pow 2 a₁).const_mul (1 / 2 : ℝ)).fun_mul
          (hasDerivAt_inv_add_one_pow 4 ha1)).congr_deriv ?_
        norm_num; ring
      have ha₁_ne : a₁ ≠ 0 := ha₁_pos.ne'
      rw [hf_at.deriv, hg_eq.deriv_eq, hg_at.deriv, hφc_eq.deriv_eq, hφc_at.deriv,
        deriv_halfSq_ex a₁]
      dsimp [u₁]; field_simp; ring
    · have ha₁_pos : 0 < a₁ := ha₁
      have ha1 : a₁ + 1 ≠ 0 := by positivity
      have hev : consistencyCurve A φ u₁ u₂ =ᶠ[𝓝 a₁] fun x : ℝ ↦ x * (x + 1)⁻¹ ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds ha₁] with x hx; exact hc_eq x hx
      have hc_at : HasDerivAt (fun x : ℝ ↦ x * (x + 1)⁻¹ ^ 2)
          ((a₁ + 1)⁻¹ ^ 2 - 2 * a₁ * (a₁ + 1)⁻¹ ^ 3) a₁ := by
        refine ((hasDerivAt_id a₁).fun_mul (hasDerivAt_inv_add_one_pow 2 ha1)).congr_deriv ?_
        norm_num; ring
      rw [hev.deriv_eq, hc_at.deriv]
      dsimp [u₁, u₂]
      have hden : 0 < (a₁ + 1) ^ 5 := by positivity
      have hnum : 0 ≤ (a₁ + 1) ^ 5 + 1 - a₁ := by nlinarith [sq_nonneg a₁, sq_nonneg (a₁ ^ 2)]
      have hid : 1 + (a₁ + 1)⁻¹ ^ 2 * ((a₁ + 1)⁻¹ ^ 2 - 2 * a₁ * (a₁ + 1)⁻¹ ^ 3) =
          ((a₁ + 1) ^ 5 + 1 - a₁) / (a₁ + 1) ^ 5 := by field_simp; ring
      rw [hid]; exact div_nonneg hnum hden.le

/-- Extreme adjustment penalty under exponential effort cost `φ(a) = Real.exp a` on `A = ℝ`,
`U = Θ = (0, ∞)` with `u₁ = 1` and `u₂(a) = Real.exp a` penalizes inconsistency. -/
theorem expExtremePenalty_penalizes :
    PenalizesInconsistency univ Real.exp 1 Real.exp (extremePenalty univ Real.exp 1 Real.exp) :=
  penalizesInconsistency_extremePenalty univ Real.exp 1 Real.exp

/-- Under exponential effort cost `φ(a) = Real.exp a` on `A = ℝ`, `U = Θ = (0, ∞)` with `u₁ = 1`
and `u₂(a) = Real.exp a`, a symmetric inconsistency-penalizing adjustment `π` induces second-stage
optimality across all `θ ∈ (0, ∞)` if and only if `π = extremePenalty`. -/
theorem expExtremePenalty_secondStageMax (π : ℝ → ℝ → EReal)
    (hπ : PenalizesInconsistency univ Real.exp 1 Real.exp π)
    (hsym : ∀ a₁ d : ℝ,
      π a₁ (consistencyCurve univ Real.exp 1 Real.exp a₁ + d) =
        π a₁ (consistencyCurve univ Real.exp 1 Real.exp a₁ - d)) :
    (∀ θHat ∈ Ioi (0 : ℝ), ∀ θ ∈ Ioi (0 : ℝ), ∀ aHat₂ : ℝ,
      let a₁ := bestResponse univ Real.exp θHat 1
      adjustedCumulUtility Real.exp ⟨1, Real.exp, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility Real.exp ⟨1, Real.exp, π⟩ θ a₁
          (consistencyCurve univ Real.exp 1 Real.exp a₁)) ↔
      ∀ a₁ a₂ : ℝ, π a₁ a₂ = extremePenalty univ Real.exp 1 Real.exp a₁ a₂ :=
  secondStageMax_bestResponse_iff_extreme_of_symmetric isContractSetting_exp zero_lt_one
    Real.exp π hπ hsym

end Papers.arxiv_2406_12648
