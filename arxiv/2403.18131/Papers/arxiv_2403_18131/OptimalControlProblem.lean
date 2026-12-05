module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v1),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_18131.EnsembleOCP

/-!
# Robust Fixed-Endpoint Ensemble Optimal Control Problem Formulation

This module formalizes the constrained minimum-energy fixed-endpoint optimal control problem,
box amplitude and slew-rate control bounds, strict energy convexity, and relaxed projected
terminal state transfer from Section II-B (`\label{sec:ocp}`) of Luke S. Baker, Andre Luiz P. de
Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, *"Convergence of Iterative Quadratic
Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems"* (`arXiv:2403.18131v1`), in
Lean with standard Lean axioms.

## Main declarations

* **Endpoint constraints and control bounds**:
  - `Papers.«arxiv-2403.18131».OptimalControl.HasUniformInitialState`,
    `Papers.«arxiv-2403.18131».OptimalControl.HasUniformTerminalState`.
  - `Papers.«arxiv-2403.18131».OptimalControl.IsControlAmplitudeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.IsControlDerivativeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.continuousOn_of_isControlDerivativeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.sub_mem_Icc_of_isControlDerivativeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.convex_controlAmplitudeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.convex_controlDerivativeBounded`,
    `Papers.«arxiv-2403.18131».OptimalControl.convex_controlAmplitudeAndDerivBounded`.
* **Minimum-energy objective and strict convexity**:
  - `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_eq_integral_norm_sq`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_nonneg`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_zero_control`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_eq_zero_iff`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_add_add_controlEnergy_sub`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_combo_eq`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_combo_le`,
    `Papers.«arxiv-2403.18131».OptimalControl.controlEnergy_combo_lt`.
* **Relaxed projected terminal state and full OCP admissibility**:
  - `Papers.«arxiv-2403.18131».OptimalControl.HasRelaxedProjectedTerminalState`,
    `Papers.«arxiv-2403.18131».OptimalControl.hasRelaxedProjectedTerminalState_of_uniformTerminal`,
    `Papers.«arxiv-2403.18131».OptimalControl.hasRelaxedProjectedTerminalState_one_iff`,
    `Papers.«arxiv-2403.18131».OptimalControl.hasRelaxedProjectedTerminalState_one_zero_iff`,
    `Papers.«arxiv-2403.18131».OptimalControl.HasRelaxedProjectedTerminalState.mono`.
  - `Papers.«arxiv-2403.18131».OptimalControl.IsExactOCPAdmissible`,
    `Papers.«arxiv-2403.18131».OptimalControl.IsRelaxedOCPAdmissible`,
    `Papers.«arxiv-2403.18131».OptimalControl.IsExactOCPAdmissible.toRelaxed`,
    `Papers.«arxiv-2403.18131».OptimalControl.isExactOCPAdmissible_zero_of_mulVec_eq_zero`,
    `OptimalControl.eq_zero_of_isExactOCPAdmissible_of_controlEnergy_eq_zero`,
    `Papers.«arxiv-2403.18131».OptimalControl.exists_noncommuting_skewSymmetric_exactOCPAdmissible`.

## Source correspondence

Coverage of Section II-B of `main.tex`:
- `\label{sec:ocp}`, `\label{eq:endpoint_equalities}`, `\label{eq:endpoint_equalities_init}`,
  `\label{eq:endpoint_equalities_term}` (uniform initial and target endpoint equalities):
  `HasUniformInitialState`, `HasUniformTerminalState`.
- `\label{eq:control_inequalities}` (control amplitude and slew-rate bounds):
  `IsControlAmplitudeBounded`, `IsControlDerivativeBounded`, `convex_controlAmplitudeBounded`,
  `convex_controlAmplitudeAndDerivBounded`.
- `\label{eq:ocp_objective}` (minimum-energy control objective): `controlEnergy`,
  `controlEnergy_eq_integral_norm_sq`, `controlEnergy_nonneg`, `controlEnergy_eq_zero_iff`,
  `controlEnergy_combo_lt`.
- `\label{eq:endpoint_equalities_term_relaxed}` (relaxed projected terminal state inequality):
  `HasRelaxedProjectedTerminalState`, `hasRelaxedProjectedTerminalState_of_uniformTerminal`,
  `hasRelaxedProjectedTerminalState_one_iff`, `IsExactOCPAdmissible`, `IsRelaxedOCPAdmissible`.

## Formalization notes

None.
-/

public section

open Set intervalIntegral
open scoped Matrix

namespace Papers.arxiv_2403_18131

namespace OptimalControl

/-! ### Optimal Control Endpoint Constraints and Control Bounds -/

section OptimalControlProblem

/-- Uniform initial endpoint condition requiring `X 0 α β = X₀` for all `α ∈ [α_min, α_max]` and
`β ∈ [β_min, β_max]`. -/
def HasUniformInitialState {n : ℕ} (α_min α_max β_min β_max : ℝ) (X₀ : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X 0 α β = X₀

/-- Unfolded definition of `HasUniformInitialState`. -/
theorem hasUniformInitialState_def {n : ℕ} (α_min α_max β_min β_max : ℝ) (X₀ : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : HasUniformInitialState α_min α_max β_min β_max X₀ X =
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X 0 α β = X₀ := by rfl

@[simp, grind =]
theorem hasUniformInitialState_iff {n : ℕ} (α_min α_max β_min β_max : ℝ) (X₀ : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : HasUniformInitialState α_min α_max β_min β_max X₀ X ↔
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X 0 α β = X₀ := by rfl

/-- Uniform terminal endpoint condition requiring `X T α β = X_T` for all `α ∈ [α_min, α_max]` and
`β ∈ [β_min, β_max]`. -/
def HasUniformTerminalState {n : ℕ} (α_min α_max β_min β_max T : ℝ) (X_T : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X T α β = X_T

/-- Unfolded definition of `HasUniformTerminalState`. -/
theorem hasUniformTerminalState_def {n : ℕ} (α_min α_max β_min β_max T : ℝ) (X_T : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : HasUniformTerminalState α_min α_max β_min β_max T X_T X =
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X T α β = X_T := by rfl

@[simp, grind =]
theorem hasUniformTerminalState_iff {n : ℕ} (α_min α_max β_min β_max T : ℝ) (X_T : Fin n → ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : HasUniformTerminalState α_min α_max β_min β_max T X_T X ↔
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X T α β = X_T := by rfl

/-- Box amplitude constraint `U_min ≤ U t i ≤ U_max` for all `t ∈ [0, T]` and `i : Fin m`. -/
def IsControlAmplitudeBounded {m : ℕ} (U_min U_max T : ℝ) (U : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i : Fin m, U_min ≤ U t i ∧ U t i ≤ U_max

/-- Unfolded definition of `IsControlAmplitudeBounded`. -/
theorem isControlAmplitudeBounded_def {m : ℕ} (U_min U_max T : ℝ) (U : ℝ → Fin m → ℝ) :
    IsControlAmplitudeBounded U_min U_max T U =
      ∀ t ∈ Icc 0 T, ∀ i : Fin m, U_min ≤ U t i ∧ U t i ≤ U_max := by rfl

@[simp, grind =]
theorem isControlAmplitudeBounded_iff {m : ℕ} (U_min U_max T : ℝ) (U : ℝ → Fin m → ℝ) :
    IsControlAmplitudeBounded U_min U_max T U ↔
      ∀ t ∈ Icc 0 T, ∀ i : Fin m, U_min ≤ U t i ∧ U t i ≤ U_max := by rfl

/-- Slew-rate derivative constraint asserting that each coordinate `s ↦ U s i` has derivative
`U' t i` within `[0, T]` satisfying `dU_min ≤ U' t i ≤ dU_max` at every `t ∈ [0, T]`. -/
def IsControlDerivativeBounded {m : ℕ} (dU_min dU_max T : ℝ) (U U' : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i : Fin m,
    HasDerivWithinAt (fun s ↦ U s i) (U' t i) (Icc 0 T) t ∧ dU_min ≤ U' t i ∧ U' t i ≤ dU_max

/-- Unfolded definition of `IsControlDerivativeBounded`. -/
theorem isControlDerivativeBounded_def {m : ℕ} (dU_min dU_max T : ℝ) (U U' : ℝ → Fin m → ℝ) :
    IsControlDerivativeBounded dU_min dU_max T U U' = ∀ t ∈ Icc 0 T, ∀ i : Fin m,
      HasDerivWithinAt (fun s ↦ U s i) (U' t i) (Icc 0 T) t ∧
        dU_min ≤ U' t i ∧ U' t i ≤ dU_max := by rfl

@[simp, grind =]
theorem isControlDerivativeBounded_iff {m : ℕ} (dU_min dU_max T : ℝ) (U U' : ℝ → Fin m → ℝ) :
    IsControlDerivativeBounded dU_min dU_max T U U' ↔ ∀ t ∈ Icc 0 T, ∀ i : Fin m,
      HasDerivWithinAt (fun s ↦ U s i) (U' t i) (Icc 0 T) t ∧
        dU_min ≤ U' t i ∧ U' t i ≤ dU_max := by rfl

/-- Every control admitting a bounded derivative `U'` on `[0, T]` is continuous on `[0, T]`. -/
theorem continuousOn_of_isControlDerivativeBounded {m : ℕ} {dU_min dU_max T : ℝ}
    {U U' : ℝ → Fin m → ℝ} (hU' : IsControlDerivativeBounded dU_min dU_max T U U') :
    ContinuousOn U (Icc 0 T) :=
  continuousOn_pi.2 fun i t ht ↦ (hU' t ht i).1.continuousWithinAt

/-- Mean-value increment bound implied by `IsControlDerivativeBounded`: for any
`t₁, t₂ ∈ [0, T]` with `t₁ ≤ t₂`, each control increment `U t₂ i - U t₁ i` lies in
`[dU_min * (t₂ - t₁), dU_max * (t₂ - t₁)]`. -/
theorem sub_mem_Icc_of_isControlDerivativeBounded {m : ℕ} {dU_min dU_max T : ℝ}
    {U U' : ℝ → Fin m → ℝ} (hU' : IsControlDerivativeBounded dU_min dU_max T U U')
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂) (i : Fin m) :
    dU_min * (t₂ - t₁) ≤ U t₂ i - U t₁ i ∧ U t₂ i - U t₁ i ≤ dU_max * (t₂ - t₁) := by
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁.1 ht₂.2
  have hlow : ∀ s ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ U τ i - dU_min * τ) (U' s i - dU_min) (Icc t₁ t₂) s := fun s hs ↦
    ((hU' s (hsub hs) i).1.mono hsub).sub
      ((hasDerivWithinAt_id s (Icc t₁ t₂)).const_mul dU_min |>.congr_deriv (by ring))
  have hhigh : ∀ s ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ dU_max * τ - U τ i) (dU_max - U' s i) (Icc t₁ t₂) s := fun s hs ↦
    ((hasDerivWithinAt_id s (Icc t₁ t₂)).const_mul dU_max |>.congr_deriv (by ring)).sub
      ((hU' s (hsub hs) i).1.mono hsub)
  have hmono₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
    (fun s hs ↦ (hlow s hs).continuousWithinAt)
    (fun s hs ↦ (hlow s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ sub_nonneg.2 (hU' s (hsub (interior_subset hs)) i).2.1)
  have hmono₂ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
    (fun s hs ↦ (hhigh s hs).continuousWithinAt)
    (fun s hs ↦ (hhigh s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ sub_nonneg.2 (hU' s (hsub (interior_subset hs)) i).2.2)
  have h1 := hmono₁ (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
  have h2 := hmono₂ (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
  constructor <;> linarith

/-- The set of controls satisfying `IsControlAmplitudeBounded` is convex. -/
theorem convex_controlAmplitudeBounded {m : ℕ} (U_min U_max T : ℝ) :
    Convex ℝ {U : ℝ → Fin m → ℝ | IsControlAmplitudeBounded U_min U_max T U} := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab t ht i
  obtain ⟨h₁l, h₁u⟩ := hU₁ t ht i
  obtain ⟨h₂l, h₂u⟩ := hU₂ t ht i
  change U_min ≤ a * U₁ t i + b * U₂ t i ∧ a * U₁ t i + b * U₂ t i ≤ U_max
  refine ⟨?_, ?_⟩
  · calc U_min = (a + b) * U_min := by rw [hab, one_mul]
      _ = a * U_min + b * U_min := add_mul a b U_min
      _ ≤ a * U₁ t i + b * U₂ t i :=
          add_le_add (mul_le_mul_of_nonneg_left h₁l ha) (mul_le_mul_of_nonneg_left h₂l hb)
  · calc a * U₁ t i + b * U₂ t i
        ≤ a * U_max + b * U_max :=
          add_le_add (mul_le_mul_of_nonneg_left h₁u ha) (mul_le_mul_of_nonneg_left h₂u hb)
      _ = (a + b) * U_max := (add_mul a b U_max).symm
      _ = U_max := by rw [hab, one_mul]

/-- The set of control-derivative pairs `(U, U')` satisfying
`IsControlDerivativeBounded` is convex. -/
theorem convex_controlDerivativeBounded {m : ℕ} (dU_min dU_max T : ℝ) :
    Convex ℝ {Q : (ℝ → Fin m → ℝ) × (ℝ → Fin m → ℝ) |
      IsControlDerivativeBounded dU_min dU_max T Q.1 Q.2} := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab t ht i
  obtain ⟨hd₁, h₁l, h₁u⟩ := hQ₁ t ht i
  obtain ⟨hd₂, h₂l, h₂u⟩ := hQ₂ t ht i
  refine ⟨(hd₁.const_smul a).add (hd₂.const_smul b), ?_, ?_⟩
  · change dU_min ≤ a * Q₁.2 t i + b * Q₂.2 t i
    calc dU_min = (a + b) * dU_min := by rw [hab, one_mul]
      _ = a * dU_min + b * dU_min := add_mul a b dU_min
      _ ≤ a * Q₁.2 t i + b * Q₂.2 t i :=
          add_le_add (mul_le_mul_of_nonneg_left h₁l ha) (mul_le_mul_of_nonneg_left h₂l hb)
  · change a * Q₁.2 t i + b * Q₂.2 t i ≤ dU_max
    calc a * Q₁.2 t i + b * Q₂.2 t i
        ≤ a * dU_max + b * dU_max :=
          add_le_add (mul_le_mul_of_nonneg_left h₁u ha) (mul_le_mul_of_nonneg_left h₂u hb)
      _ = (a + b) * dU_max := (add_mul a b dU_max).symm
      _ = dU_max := by rw [hab, one_mul]

/-- The set of control-derivative pairs `(U, U')` jointly satisfying amplitude bounds and
derivative bounds on `[0, T]` is convex. -/
theorem convex_controlAmplitudeAndDerivBounded {m : ℕ} (U_min U_max dU_min dU_max T : ℝ) :
    Convex ℝ {Q : (ℝ → Fin m → ℝ) × (ℝ → Fin m → ℝ) |
      IsControlAmplitudeBounded U_min U_max T Q.1 ∧
      IsControlDerivativeBounded dU_min dU_max T Q.1 Q.2} := by
  have h1 : Convex ℝ {Q : (ℝ → Fin m → ℝ) × (ℝ → Fin m → ℝ) |
      IsControlAmplitudeBounded U_min U_max T Q.1} :=
    (convex_controlAmplitudeBounded U_min U_max T).linear_preimage (LinearMap.fst ℝ _ _)
  exact h1.inter (convex_controlDerivativeBounded dU_min dU_max T)

/-! ### Control Energy Functional and Strict Convexity -/

/-- Total control energy `∑ i : Fin m, ∫ t in 0..T, (U t i) ^ 2` of an `m`-channel control input
`U : ℝ → Fin m → ℝ` over `[0, T]`. -/
noncomputable def controlEnergy {m : ℕ} (T : ℝ) (U : ℝ → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ t in (0 : ℝ)..T, (U t i) ^ 2

/-- Unfolded sum-of-integrals formula for `controlEnergy`. -/
theorem controlEnergy_def {m : ℕ} (T : ℝ) (U : ℝ → Fin m → ℝ) :
    controlEnergy T U = ∑ i : Fin m, ∫ t in (0 : ℝ)..T, (U t i) ^ 2 := by rfl

/-- For a control `U` continuous on `Set.uIcc 0 T`, `controlEnergy` equals the single
time integral of the squared Euclidean $L^2$ norm `‖WithLp.toLp 2 (U t)‖ ^ 2`. -/
theorem controlEnergy_eq_integral_norm_sq {m : ℕ} {T : ℝ} {U : ℝ → Fin m → ℝ}
    (hU : ContinuousOn U (uIcc 0 T)) :
    controlEnergy T U = ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (U t)‖ ^ 2 := by
  rw [controlEnergy_def]
  have hint : ∀ i : Fin m, IntervalIntegrable (fun t ↦ (U t i) ^ 2) MeasureTheory.volume 0 T :=
    fun i ↦ (((continuous_apply i).comp_continuousOn hU).pow 2).intervalIntegrable
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- For `0 ≤ T`, `controlEnergy T U` is nonnegative for every `U`. -/
theorem controlEnergy_nonneg {m : ℕ} {T : ℝ} (hT : 0 ≤ T) (U : ℝ → Fin m → ℝ) :
    0 ≤ controlEnergy T U := by
  rw [controlEnergy_def]
  exact Finset.sum_nonneg fun i _ ↦ intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (U t i)

/-- The identically zero control has zero control energy over every horizon `T`. -/
@[simp, grind =]
theorem controlEnergy_zero_control {m : ℕ} (T : ℝ) :
    controlEnergy T (0 : ℝ → Fin m → ℝ) = 0 := by simp [controlEnergy_def]

/-- For `0 < T` and `U` continuous on `[0, T]`, `controlEnergy T U = 0` holds if and
only if `U t = 0` at every `t ∈ [0, T]`. -/
theorem controlEnergy_eq_zero_iff {m : ℕ} {T : ℝ} {U : ℝ → Fin m → ℝ} (hT : 0 < T)
    (hU : ContinuousOn U (Icc 0 T)) : controlEnergy T U = 0 ↔ ∀ t ∈ Icc 0 T, U t = 0 := by
  constructor
  · intro hzero t ht
    rw [controlEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      intervalIntegral.integral_nonneg hT.le fun s _ ↦ sq_nonneg (U s i)] at hzero
    ext i
    by_contra hne
    have hpos : 0 < ∫ s in (0 : ℝ)..T, (U s i) ^ 2 :=
      intervalIntegral.integral_pos hT (((continuous_apply i).comp_continuousOn hU).pow 2)
        (fun s _ ↦ sq_nonneg (U s i)) ⟨t, ht, sq_pos_of_ne_zero hne⟩
    exact hpos.ne' (hzero i (Finset.mem_univ i))
  · intro hvanish
    rw [controlEnergy_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have heq : EqOn (fun t ↦ (U t i) ^ 2) (fun _ ↦ 0) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact fun t ht ↦ by simp [hvanish t ht]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- Parallelogram identity for `controlEnergy` on continuous controls. -/
theorem controlEnergy_add_add_controlEnergy_sub {m : ℕ} {T : ℝ} {U V : ℝ → Fin m → ℝ}
    (hU : ContinuousOn U (uIcc 0 T)) (hV : ContinuousOn V (uIcc 0 T)) :
    controlEnergy T (U + V) + controlEnergy T (U - V) =
      2 * controlEnergy T U + 2 * controlEnergy T V := by
  simp only [controlEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUi : ContinuousOn (fun t ↦ U t i) (uIcc 0 T) := (continuous_apply i).comp_continuousOn hU
  have hVi : ContinuousOn (fun t ↦ V t i) (uIcc 0 T) := (continuous_apply i).comp_continuousOn hV
  have hint_add : IntervalIntegrable (fun t ↦ (U t i + V t i) ^ 2) MeasureTheory.volume 0 T :=
    ((hUi.add hVi).pow 2).intervalIntegrable
  have hint_sub : IntervalIntegrable (fun t ↦ (U t i - V t i) ^ 2) MeasureTheory.volume 0 T :=
    ((hUi.sub hVi).pow 2).intervalIntegrable
  have hint_U : IntervalIntegrable (fun t ↦ (U t i) ^ 2) MeasureTheory.volume 0 T :=
    (hUi.pow 2).intervalIntegrable
  have hint_V : IntervalIntegrable (fun t ↦ (V t i) ^ 2) MeasureTheory.volume 0 T :=
    (hVi.pow 2).intervalIntegrable
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← intervalIntegral.integral_add hint_add hint_sub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint_U.const_mul 2) (hint_V.const_mul 2)]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Exact quadratic convex-combination identity for `controlEnergy`: whenever
`a + b = 1` and `U, V` are continuous on `Set.uIcc 0 T`,
`controlEnergy T (a • U + b • V) = a * controlEnergy T U + b * controlEnergy T V
  - a * b * controlEnergy T (U - V)`. -/
theorem controlEnergy_combo_eq {m : ℕ} {T a b : ℝ} {U V : ℝ → Fin m → ℝ} (hab : a + b = 1)
    (hU : ContinuousOn U (uIcc 0 T)) (hV : ContinuousOn V (uIcc 0 T)) :
    controlEnergy T (a • U + b • V) =
      a * controlEnergy T U + b * controlEnergy T V - a * b * controlEnergy T (U - V) := by
  rw [controlEnergy_def, controlEnergy_def, controlEnergy_def, controlEnergy_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUi : ContinuousOn (fun t ↦ U t i) (uIcc 0 T) := (continuous_apply i).comp_continuousOn hU
  have hVi : ContinuousOn (fun t ↦ V t i) (uIcc 0 T) := (continuous_apply i).comp_continuousOn hV
  have hint_U : IntervalIntegrable (fun t ↦ (U t i) ^ 2) MeasureTheory.volume 0 T :=
    (hUi.pow 2).intervalIntegrable
  have hint_V : IntervalIntegrable (fun t ↦ (V t i) ^ 2) MeasureTheory.volume 0 T :=
    (hVi.pow 2).intervalIntegrable
  have hint_sub : IntervalIntegrable (fun t ↦ (U t i - V t i) ^ 2) MeasureTheory.volume 0 T :=
    ((hUi.sub hVi).pow 2).intervalIntegrable
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint_U.const_mul a) (hint_V.const_mul b),
    ← intervalIntegral.integral_sub ((hint_U.const_mul a).add (hint_V.const_mul b))
      (hint_sub.const_mul (a * b))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- Convexity (Jensen inequality) of `controlEnergy` for `0 ≤ T` on continuous controls. -/
theorem controlEnergy_combo_le {m : ℕ} {T a b : ℝ} {U V : ℝ → Fin m → ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    controlEnergy T (a • U + b • V) ≤ a * controlEnergy T U + b * controlEnergy T V := by
  have hU' : ContinuousOn U (uIcc 0 T) := by rwa [uIcc_of_le hT]
  have hV' : ContinuousOn V (uIcc 0 T) := by rwa [uIcc_of_le hT]
  rw [controlEnergy_combo_eq hab hU' hV']
  have hnonneg : 0 ≤ a * b * controlEnergy T (U - V) :=
    mul_nonneg (mul_nonneg ha hb) (controlEnergy_nonneg hT (U - V))
  linarith

/-- Strict convexity of `controlEnergy` on `[0, T]` (`0 < T`): for `0 < a`, `0 < b`,
`a + b = 1`, and continuous controls `U, V` that differ at some `t ∈ [0, T]`,
`controlEnergy T (a • U + b • V) < a * controlEnergy T U + b * controlEnergy T V`. -/
theorem controlEnergy_combo_lt {m : ℕ} {T a b : ℝ} {U V : ℝ → Fin m → ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (hne : ∃ t ∈ Icc 0 T, U t ≠ V t) :
    controlEnergy T (a • U + b • V) < a * controlEnergy T U + b * controlEnergy T V := by
  have hU' : ContinuousOn U (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hV' : ContinuousOn V (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  rw [controlEnergy_combo_eq hab hU' hV']
  have hne_zero : controlEnergy T (U - V) ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht, hUt⟩ := hne
    exact hUt (sub_eq_zero.1 ((controlEnergy_eq_zero_iff hT (hU.sub hV)).1 h0 t ht))
  have hpos : 0 < controlEnergy T (U - V) :=
    lt_of_le_of_ne (controlEnergy_nonneg hT.le (U - V)) hne_zero.symm
  have hab_pos : 0 < a * b * controlEnergy T (U - V) := mul_pos (mul_pos ha hb) hpos
  linarith

/-! ### Relaxed Projected Terminal Constraint and Full OCP Admissibility -/

/-- Relaxed projected terminal state condition requiring the Euclidean $L^2$ norm
`‖WithLp.toLp 2 (P.mulVec (X T α β - X_T))‖` to be at most `ε` across `[α_min, α_max] ×
[β_min, β_max]`. -/
def HasRelaxedProjectedTerminalState {n p : ℕ} (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max T ε : ℝ) (X_T : Fin n → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max,
    ‖WithLp.toLp 2 (P.mulVec (X T α β - X_T))‖ ≤ ε

/-- Unfolded definition of `HasRelaxedProjectedTerminalState`. -/
theorem hasRelaxedProjectedTerminalState_def {n p : ℕ} (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max T ε : ℝ) (X_T : Fin n → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X =
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max,
        ‖WithLp.toLp 2 (P.mulVec (X T α β - X_T))‖ ≤ ε := by rfl

@[simp, grind =]
theorem hasRelaxedProjectedTerminalState_iff {n p : ℕ} (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max T ε : ℝ) (X_T : Fin n → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X ↔
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max,
        ‖WithLp.toLp 2 (P.mulVec (X T α β - X_T))‖ ≤ ε := by rfl

/-- For any nonnegative tolerance `0 ≤ ε` and any projection or observation matrix `P`, exact
uniform terminal transfer implies the relaxed projected terminal state condition. -/
theorem hasRelaxedProjectedTerminalState_of_uniformTerminal {n p : ℕ}
    (P : Matrix (Fin p) (Fin n) ℝ) {α_min α_max β_min β_max T ε : ℝ}
    {X_T : Fin n → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ} (hε : 0 ≤ ε)
    (hX_T : HasUniformTerminalState α_min α_max β_min β_max T X_T X) :
    HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X := by
  intro α hα β hβ
  rw [hX_T α hα β hβ, sub_self, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero]
  exact hε

/-- When `P` is the `n × n` identity matrix `1`, `HasRelaxedProjectedTerminalState`
reduces to the unprojected Euclidean $L^2$ error bound `‖WithLp.toLp 2 (X T α β - X_T)‖ ≤ ε`. -/
theorem hasRelaxedProjectedTerminalState_one_iff {n : ℕ}
    (α_min α_max β_min β_max T ε : ℝ) (X_T : Fin n → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    HasRelaxedProjectedTerminalState (1 : Matrix (Fin n) (Fin n) ℝ)
      α_min α_max β_min β_max T ε X_T X ↔
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ‖WithLp.toLp 2 (X T α β - X_T)‖ ≤ ε := by simp

/-- At `P = 1` and tolerance `ε = 0`, `HasRelaxedProjectedTerminalState` is
equivalent to exact uniform terminal state transfer `HasUniformTerminalState`. -/
theorem hasRelaxedProjectedTerminalState_one_zero_iff {n : ℕ}
    (α_min α_max β_min β_max T : ℝ) (X_T : Fin n → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    HasRelaxedProjectedTerminalState (1 : Matrix (Fin n) (Fin n) ℝ)
      α_min α_max β_min β_max T 0 X_T X ↔
      HasUniformTerminalState α_min α_max β_min β_max T X_T X := by
  rw [hasRelaxedProjectedTerminalState_one_iff, hasUniformTerminalState_iff]
  refine forall₂_congr fun α _ ↦ forall₂_congr fun β _ ↦ ?_
  rw [norm_le_zero_iff, ← WithLp.toLp_zero, (WithLp.toLp_injective 2).eq_iff, sub_eq_zero]

/-- Monotonicity of `HasRelaxedProjectedTerminalState` in the error tolerance `ε`. -/
theorem HasRelaxedProjectedTerminalState.mono {n p : ℕ} {P : Matrix (Fin p) (Fin n) ℝ}
    {α_min α_max β_min β_max T ε₁ ε₂ : ℝ} {X_T : Fin n → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (h : HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε₁ X_T X) (hε : ε₁ ≤ ε₂) :
    HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε₂ X_T X :=
  fun α hα β hβ ↦ (h α hα β hβ).trans hε

/-- Full admissibility predicate for the continuous-time exact fixed-endpoint ensemble optimal
control problem: ensemble bilinear dynamics, uniform initial and terminal states, control amplitude
bounds, and control derivative bounds on `[0, T]`. -/
def IsExactOCPAdmissible {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (α_min α_max β_min β_max U_min U_max dU_min dU_max T : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
  HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
  HasUniformTerminalState α_min α_max β_min β_max T X_T X ∧
  IsControlAmplitudeBounded U_min U_max T U ∧
  IsControlDerivativeBounded dU_min dU_max T U U'

/-- Unfolded definition of `IsExactOCPAdmissible`. -/
theorem isExactOCPAdmissible_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (α_min α_max β_min β_max U_min U_max dU_min dU_max T : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsExactOCPAdmissible A B α_min α_max β_min β_max U_min U_max dU_min dU_max T X₀ X_T U U' X =
      (IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
        HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
        HasUniformTerminalState α_min α_max β_min β_max T X_T X ∧
        IsControlAmplitudeBounded U_min U_max T U ∧
        IsControlDerivativeBounded dU_min dU_max T U U') := by rfl

@[simp, grind =]
theorem isExactOCPAdmissible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (α_min α_max β_min β_max U_min U_max dU_min dU_max T : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsExactOCPAdmissible A B α_min α_max β_min β_max U_min U_max dU_min dU_max T X₀ X_T U U' X ↔
      IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
        HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
        HasUniformTerminalState α_min α_max β_min β_max T X_T X ∧
        IsControlAmplitudeBounded U_min U_max T U ∧
        IsControlDerivativeBounded dU_min dU_max T U U' := by rfl

/-- Full admissibility predicate for the continuous-time relaxed projected-endpoint ensemble optimal
control problem with projection matrix `P` and terminal tolerance `ε`. -/
def IsRelaxedOCPAdmissible {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max U_min U_max dU_min dU_max T ε : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
  HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
  HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X ∧
  IsControlAmplitudeBounded U_min U_max T U ∧
  IsControlDerivativeBounded dU_min dU_max T U U'

/-- Unfolded definition of `IsRelaxedOCPAdmissible`. -/
theorem isRelaxedOCPAdmissible_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max U_min U_max dU_min dU_max T ε : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsRelaxedOCPAdmissible A B P α_min α_max β_min β_max U_min U_max dU_min dU_max T ε
        X₀ X_T U U' X =
      (IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
        HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
        HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X ∧
        IsControlAmplitudeBounded U_min U_max T U ∧
        IsControlDerivativeBounded dU_min dU_max T U U') := by rfl

@[simp, grind =]
theorem isRelaxedOCPAdmissible_iff {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    (α_min α_max β_min β_max U_min U_max dU_min dU_max T ε : ℝ)
    (X₀ X_T : Fin n → ℝ) (U U' : ℝ → Fin m → ℝ) (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsRelaxedOCPAdmissible A B P α_min α_max β_min β_max U_min U_max dU_min dU_max T ε
        X₀ X_T U U' X ↔
      IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
        HasUniformInitialState α_min α_max β_min β_max X₀ X ∧
        HasRelaxedProjectedTerminalState P α_min α_max β_min β_max T ε X_T X ∧
        IsControlAmplitudeBounded U_min U_max T U ∧
        IsControlDerivativeBounded dU_min dU_max T U U' := by rfl

/-- Every exact-OCP admissible triple `(U, U', X)` is relaxed-OCP admissible for every matrix `P`
and nonnegative tolerance `0 ≤ ε`. -/
theorem IsExactOCPAdmissible.toRelaxed {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (P : Matrix (Fin p) (Fin n) ℝ)
    {α_min α_max β_min β_max U_min U_max dU_min dU_max T ε : ℝ}
    {X₀ X_T : Fin n → ℝ} {U U' : ℝ → Fin m → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ} (hε : 0 ≤ ε)
    (h : IsExactOCPAdmissible A B α_min α_max β_min β_max U_min U_max dU_min dU_max T
      X₀ X_T U U' X) :
    IsRelaxedOCPAdmissible A B P α_min α_max β_min β_max U_min U_max dU_min dU_max T ε
      X₀ X_T U U' X :=
  ⟨h.1, h.2.1, hasRelaxedProjectedTerminalState_of_uniformTerminal P hε h.2.2.1, h.2.2.2.1,
    h.2.2.2.2⟩

/-- Monotonicity of `IsRelaxedOCPAdmissible` in the terminal tolerance `ε`. -/
theorem IsRelaxedOCPAdmissible.mono {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin p) (Fin n) ℝ}
    {α_min α_max β_min β_max U_min U_max dU_min dU_max T ε₁ ε₂ : ℝ}
    {X₀ X_T : Fin n → ℝ} {U U' : ℝ → Fin m → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (h : IsRelaxedOCPAdmissible A B P α_min α_max β_min β_max U_min U_max dU_min dU_max T ε₁
      X₀ X_T U U' X) (hε : ε₁ ≤ ε₂) :
    IsRelaxedOCPAdmissible A B P α_min α_max β_min β_max U_min U_max dU_min dU_max T ε₂
      X₀ X_T U U' X :=
  ⟨h.1, h.2.1, h.2.2.1.mono hε, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Equilibrium Optimality and Non-Degenerate `𝔰𝔬(3)` Benchmark Witness -/

/-- When `X₀` is a zero-input equilibrium (`A.mulVec X₀ = 0`) and zero lies in both the amplitude
box `[U_min, U_max]` and slew-rate box `[dU_min, dU_max]`, the zero control `(0, 0)` and constant
trajectory `fun _ _ _ ↦ X₀` satisfy `IsExactOCPAdmissible` for steering `X₀` to `X₀`. -/
theorem isExactOCPAdmissible_zero_of_mulVec_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (α_min α_max β_min β_max : ℝ)
    {U_min U_max dU_min dU_max : ℝ} (T : ℝ) {X₀ : Fin n → ℝ}
    (hU_min : U_min ≤ 0) (hU_max : 0 ≤ U_max) (hdU_min : dU_min ≤ 0) (hdU_max : 0 ≤ dU_max)
    (hA : A.mulVec X₀ = 0) :
    IsExactOCPAdmissible A B α_min α_max β_min β_max U_min U_max dU_min dU_max T
      X₀ X₀ 0 0 (fun _ _ _ ↦ X₀) :=
  ⟨isBilinearEnsembleTrajectory_const_of_mulVec_eq_zero B α_min α_max β_min β_max hA
      (fun _ _ ↦ rfl),
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨hU_min, hU_max⟩,
    fun t _ _ ↦ ⟨hasDerivWithinAt_const t (Icc 0 T) 0, hdU_min, hdU_max⟩⟩

/-- Unique zero-energy optimality for equilibrium retention (`0 < T`, `A.mulVec X₀ = 0`): any
exact-OCP admissible triple `(U, U', X)` achieving `controlEnergy T U = 0` must have `U t = 0`,
`U' t = 0`, and `X t α β = X₀` across all `t ∈ [0, T]` and `(α, β)` in the parameter rectangle. -/
theorem eq_zero_of_isExactOCPAdmissible_of_controlEnergy_eq_zero {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α_min α_max β_min β_max U_min U_max dU_min dU_max T : ℝ} {X₀ X_T : Fin n → ℝ}
    {U U' : ℝ → Fin m → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ} (hT : 0 < T) (hA : A.mulVec X₀ = 0)
    (hadm : IsExactOCPAdmissible A B α_min α_max β_min β_max U_min U_max dU_min dU_max T
      X₀ X_T U U' X) (henergy : controlEnergy T U = 0) :
    (∀ t ∈ Icc 0 T, U t = 0) ∧ (∀ t ∈ Icc 0 T, U' t = 0) ∧
      (∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T, X t α β = X₀) := by
  have hcont : ContinuousOn U (Icc 0 T) := continuousOn_of_isControlDerivativeBounded hadm.2.2.2.2
  have hU0 : ∀ t ∈ Icc 0 T, U t = 0 := (controlEnergy_eq_zero_iff hT hcont).1 henergy
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hU'0 : ∀ t ∈ Icc 0 T, U' t = 0 := fun t ht ↦ by
    ext i
    have hd_actual := (hadm.2.2.2.2 t ht i).1
    have hd_zero : HasDerivWithinAt (fun s ↦ U s i) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr (fun s hs ↦ by simp [hU0 s hs])
        (by simp [hU0 t ht])
    exact (huniq t ht).eq_deriv (Icc 0 T) hd_actual hd_zero
  exact ⟨hU0, hU'0, fun α hα β hβ t ht ↦
    bilinearEnsemble_eq_const_of_mulVec_eq_zero hT hA hU0 hadm.1 hadm.2.1 hα hβ ht⟩

private def so3DriftZ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private def so3ControlX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0

private def so3ControlY : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0

private def so3NorthPole : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then 1 else 0

/-- Non-degenerate three-dimensional `𝔰𝔬(3)` ensemble benchmark witness (`n = 3, m = 2`): there
exist non-commuting skew-symmetric drift and control matrices `(A, B)` and a unit-norm initial
state `X₀` over the nontrivial parameter rectangle `[-1, 1] × [9/10, 11/10]` and horizon `T = 1`
for which `(0, 0, fun _ _ _ ↦ X₀)` is exact-OCP and relaxed-OCP admissible and uniquely minimizes
`controlEnergy` at `0`. -/
theorem exists_noncommuting_skewSymmetric_exactOCPAdmissible :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (X₀ : Fin 3 → ℝ),
      Aᵀ = -A ∧ (∀ i, (B i)ᵀ = -(B i)) ∧ A * B 0 ≠ B 0 * A ∧ ‖WithLp.toLp 2 X₀‖ = 1 ∧
      IsExactOCPAdmissible A B (-1) 1 (9 / 10) (11 / 10) (-1) 1 (-1) 1 1
        X₀ X₀ 0 0 (fun _ _ _ ↦ X₀) ∧
      controlEnergy 1 (0 : ℝ → Fin 2 → ℝ) = 0 := by
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦ if k = 0 then so3ControlX else so3ControlY
  have hA_skew : so3DriftZᵀ = -so3DriftZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [so3DriftZ]
  have hB_skew : ∀ k : Fin 2, (B k)ᵀ = -(B k) := fun k ↦ by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [B, so3ControlX, so3ControlY]
  have hnoncomm : so3DriftZ * B 0 ≠ B 0 * so3DriftZ := fun h ↦ by
    have h12 := congrFun (congrFun h 1) 2
    simp [B, so3DriftZ, so3ControlX, Matrix.mul_apply] at h12
  have hnorm : ‖WithLp.toLp 2 so3NorthPole‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 so3NorthPole‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [so3NorthPole]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hmul : so3DriftZ.mulVec so3NorthPole = 0 := by
    ext i; fin_cases i <;> simp [so3DriftZ, so3NorthPole, Matrix.mulVec, dotProduct]
  refine ⟨so3DriftZ, B, so3NorthPole, hA_skew, hB_skew, hnoncomm, hnorm, ?_,
    controlEnergy_zero_control 1⟩
  exact isExactOCPAdmissible_zero_of_mulVec_eq_zero B (-1) 1 (9 / 10) (11 / 10) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmul

end OptimalControlProblem

end OptimalControl

end Papers.arxiv_2403_18131
