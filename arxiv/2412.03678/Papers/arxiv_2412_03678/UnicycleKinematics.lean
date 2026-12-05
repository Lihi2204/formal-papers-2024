module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_03678.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unicycle and Augmented Simplified Bicycle Kinematics (`arXiv:2412.03678`)

Canonical `EuclideanSpace` state, control, and disturbance models, barrier candidates, exact
Fréchet and Lie derivatives, and control-authority characterization for the 5-state kinematic
unicycle motivational model and the 6-state augmented simplified bicycle collision-avoidance
system in Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić, *Robust Control Barrier Function
Design for High Relative Degree Systems: Application to Unknown Moving Obstacle Collision
Avoidance* (`arXiv:2412.03678`).

## Main declarations

* **Canonical carriers**: `ODE.UnicycleState`, `ODE.BicycleState`, `ODE.PlanarCtrl`,
  `ODE.PlanarDist`.
* **Kinematic unicycle model**: `ODE.unicycleF`, `ODE.unicycleG`, `ODE.unicycleP`,
  `ODE.unicycleH`, `ODE.isBarrierCandidate_unicycleH`, `ODE.hasNonzeroSafeGradient_unicycleH`,
  `ODE.lieDerivMap_unicycleG_unicycleH_apply`, `ODE.lieDerivMap_unicycleG_steering_zero`.
* **Augmented simplified bicycle model**: `ODE.bicycleF`, `ODE.bicycleG`, `ODE.bicycleP`,
  `ODE.bicycleH1`, `ODE.bicycleDelta1`, `ODE.bicycleH2`, smoothness (`ODE.contDiff_bicycleF`,
  `ODE.contDiff_bicycleG`, `ODE.contDiff_bicycleP`, `ODE.contDiff_bicycleH1`,
  `ODE.contDiff_bicycleH2`), `ODE.isBarrierCandidate_bicycleH1`,
  `ODE.hasNonzeroSafeGradient_bicycleH1`.
* **First- and second-order Lie derivatives**: `ODE.hasFDerivAt_bicycleH1`,
  `ODE.lieDeriv_bicycleF_bicycleH1`, `ODE.lieDerivMap_bicycleG_bicycleH1`,
  `ODE.lieDerivMap_bicycleP_bicycleH1_apply`, `ODE.norm_sq_lieDerivMap_bicycleP_bicycleH1`,
  `ODE.norm_lieDerivMap_bicycleP_bicycleH1`, `ODE.not_norm_lieDerivMap_bicycleP_bicycleH1_eq_sq`,
  `ODE.smoothRegNorm_bicycleP_bicycleH1`, `ODE.bicycleH2_eq`, `ODE.hasFDerivAt_bicycleH2`,
  `ODE.lieDeriv_bicycleF_bicycleH2`, `ODE.lieDerivMap_bicycleG_bicycleH2_apply`,
  `ODE.lieDerivMap_bicycleP_bicycleH2_apply`.
* **Control authority & singularity characterization**:
  `ODE.norm_sq_lieDerivMap_bicycleG_bicycleH2`, `ODE.lieDerivMap_bicycleG_bicycleH2_eq_zero_iff`,
  `ODE.lieDerivMap_bicycleG_bicycleH2_ne_zero_of_mem_safeSet`.

## Source correspondence

- Specification file: `root.tex` (`arXiv:2412.03678`).
- Section 3 (`\label{motivation}`, lines 158–184): `ODE.UnicycleState`, `ODE.PlanarCtrl`,
  `ODE.PlanarDist`, `ODE.unicycleF`, `ODE.unicycleG`, `ODE.unicycleP`, `ODE.unicycleH`,
  `ODE.isBarrierCandidate_unicycleH`, `ODE.hasNonzeroSafeGradient_unicycleH`,
  `ODE.lieDerivMap_unicycleG_steering_zero`.
- Section 6.1 (`\label{application}`, lines 349–394): `ODE.BicycleState`, `ODE.bicycleF`,
  `ODE.bicycleG`, `ODE.bicycleP`, smoothness, `ODE.isBarrierCandidate_bicycleH1`,
  `ODE.hasNonzeroSafeGradient_bicycleH1`.
- Section 6.2 (lines 403–443): `ODE.bicycleH1`, `ODE.bicycleDelta1`, `ODE.bicycleH2`,
  `ODE.lieDeriv_bicycleF_bicycleH1`, `ODE.lieDerivMap_bicycleG_bicycleH1`,
  `ODE.lieDerivMap_bicycleP_bicycleH1_apply`, `ODE.norm_sq_lieDerivMap_bicycleP_bicycleH1`,
  `ODE.smoothRegNorm_bicycleP_bicycleH1`, `ODE.bicycleH2_eq`.
- Appendix (lines 470–482): `ODE.lieDeriv_bicycleF_bicycleH2`,
  `ODE.lieDerivMap_bicycleG_bicycleH2_apply`, `ODE.lieDerivMap_bicycleP_bicycleH2_apply`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ODE
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Canonical State, Control, and Disturbance Carriers -/

/-- State space `[x, y, θ, x_d, y_d]` of the 5-state kinematic unicycle with moving obstacle. -/
abbrev UnicycleState := EuclideanSpace ℝ (Fin 5)

/-- Augmented state space `[x, y, v, θ, x_d, y_d]` of the 6-state simplified bicycle model. -/
abbrev BicycleState := EuclideanSpace ℝ (Fin 6)

/-- Planar control input `[u_v, u_θ]` (forward drive/acceleration and steering rate). -/
abbrev PlanarCtrl := EuclideanSpace ℝ (Fin 2)

/-- Planar obstacle velocity disturbance `[d_x, d_y]`. -/
abbrev PlanarDist := EuclideanSpace ℝ (Fin 2)

/-! ## 2. Private Helpers for `EuclideanSpace ℝ (Fin 2)` Dual Norms -/

private lemma norm_sq_clm_fin_two (L : PlanarDist →L[ℝ] ℝ) (a b : ℝ)
    (hL : ∀ v : PlanarDist, L v = a * v 0 + b * v 1) :
    ‖L‖ ^ 2 = a ^ 2 + b ^ 2 := by
  let w : PlanarDist := WithLp.toLp 2 ![a, b]
  have hEq : L = InnerProductSpace.toDualMap ℝ PlanarDist w := by
    ext v
    rw [hL v, InnerProductSpace.toDualMap_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, mul_comm]
  rw [hEq, (InnerProductSpace.toDualMap ℝ PlanarDist).norm_map w,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [w]

private lemma cos_sin_orth_sum_sq (dx dy θ : ℝ) :
    (dx * Real.cos θ + dy * Real.sin θ) ^ 2 +
      (dy * Real.cos θ - dx * Real.sin θ) ^ 2 = dx ^ 2 + dy ^ 2 := by
  have htrig := Real.cos_sq_add_sin_sq θ
  linear_combination (dx ^ 2 + dy ^ 2) * htrig

/-! ## 3. Kinematic Unicycle Motivational Model -/

section UnicycleModel

/-- Drift vector field of the kinematic unicycle model (identically zero). -/
def unicycleF : UnicycleState → UnicycleState := fun _ ↦ 0

theorem unicycleF_def : unicycleF = fun _ : UnicycleState ↦ (0 : UnicycleState) := rfl

@[simp, grind =] theorem unicycleF_apply (z : UnicycleState) : unicycleF z = 0 := rfl

/-- Control matrix field `g(z)` of the kinematic unicycle mapping `[u_v, u_θ]` to
`[u_v * cos θ, u_v * sin θ, u_θ, 0, 0]`. -/
def unicycleG (z : UnicycleState) : PlanarCtrl →L[ℝ] UnicycleState where
  toFun u := WithLp.toLp 2 ![u 0 * Real.cos (z 2), u 0 * Real.sin (z 2), u 1, 0, 0]
  map_add' u₁ u₂ := by ext i; fin_cases i <;> simp [add_mul]
  map_smul' c u := by ext i; fin_cases i <;> simp [mul_assoc]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

theorem unicycleG_def (z : UnicycleState) (u : PlanarCtrl) :
    unicycleG z u = WithLp.toLp 2 ![u 0 * Real.cos (z 2), u 0 * Real.sin (z 2), u 1, 0, 0] := rfl

@[simp, grind =] theorem unicycleG_apply (z : UnicycleState) (u : PlanarCtrl) :
    unicycleG z u = WithLp.toLp 2 ![u 0 * Real.cos (z 2), u 0 * Real.sin (z 2), u 1, 0, 0] := rfl

/-- Disturbance matrix field `p(z)` of the kinematic unicycle mapping `[d_x, d_y]` to
`[0, 0, 0, d_x, d_y]`. -/
def unicycleP : UnicycleState → PlanarDist →L[ℝ] UnicycleState :=
  fun _ ↦
    { toFun := fun d ↦ WithLp.toLp 2 ![0, 0, 0, d 0, d 1]
      map_add' := fun d₁ d₂ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c d ↦ by ext i; fin_cases i <;> simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) }

theorem unicycleP_def (z : UnicycleState) (d : PlanarDist) :
    unicycleP z d = WithLp.toLp 2 ![0, 0, 0, d 0, d 1] := rfl

@[simp, grind =] theorem unicycleP_apply (z : UnicycleState) (d : PlanarDist) :
    unicycleP z d = WithLp.toLp 2 ![0, 0, 0, d 0, d 1] := rfl

/-- Squared Euclidean distance barrier candidate `(x - x_d)^2 + (y - y_d)^2 - r^2` on the
5-state kinematic unicycle state space. -/
def unicycleH (r : ℝ) (z : UnicycleState) : ℝ :=
  (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 - r ^ 2

theorem unicycleH_def (r : ℝ) (z : UnicycleState) :
    unicycleH r z = (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 - r ^ 2 := rfl

@[simp, grind =] theorem unicycleH_apply (r : ℝ) (z : UnicycleState) :
    unicycleH r z = (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 - r ^ 2 := rfl

/-- Exact Fréchet derivative of `ODE.unicycleH r` at any state `z : ODE.UnicycleState`. -/
theorem hasFDerivAt_unicycleH (r : ℝ) (z : UnicycleState) :
    HasFDerivAt (unicycleH r)
      ((2 * (z 0 - z 3)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) : UnicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5) : UnicycleState →L[ℝ] ℝ)) +
        (2 * (z 1 - z 4)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5) : UnicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) : UnicycleState →L[ℝ] ℝ)))
      z := by
  let p0 : UnicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)
  let p1 : UnicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)
  let p3 : UnicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)
  let p4 : UnicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)
  have h03 : HasFDerivAt (fun w : UnicycleState ↦ w 0 - w 3) (p0 - p3) z :=
    p0.hasFDerivAt.sub p3.hasFDerivAt
  have h14 : HasFDerivAt (fun w : UnicycleState ↦ w 1 - w 4) (p1 - p4) z :=
    p1.hasFDerivAt.sub p4.hasFDerivAt
  have hsq : HasFDerivAt (fun w : UnicycleState ↦ (w 0 - w 3) ^ 2 + (w 1 - w 4) ^ 2)
      ((2 * (z 0 - z 3)) • (p0 - p3) + (2 * (z 1 - z 4)) • (p1 - p4)) z := by
    convert (h03.pow 2).add (h14.pow 2) using 2 <;> simp [nsmul_eq_mul]
  exact hsq.sub_const (r ^ 2)

/-- For `r ≠ 0`, `ODE.unicycleH r` is a barrier function candidate. -/
theorem isBarrierCandidate_unicycleH {r : ℝ} (hr : r ≠ 0) :
    IsBarrierCandidate (unicycleH r) := by
  rw [isBarrierCandidate_iff_exists]
  refine ⟨fun z ↦ (hasFDerivAt_unicycleH r z).differentiableAt, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    simpa [unicycleH_apply] using sq_pos_iff.mpr hr
  · refine ⟨WithLp.toLp 2 ![|r| + 1, 0, 0, 0, 0], ?_⟩
    simp only [unicycleH_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [abs_nonneg r, sq_abs r]

/-- For `r ≠ 0`, `ODE.unicycleH r` has nonzero gradient everywhere on its safe set. -/
theorem hasNonzeroSafeGradient_unicycleH {r : ℝ} (hr : r ≠ 0) :
    HasNonzeroSafeGradient (unicycleH r) := by
  intro z hz hzero
  have hmem : r ^ 2 ≤ (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 := by
    have h0 := mem_safeSet_iff.mp hz
    rw [unicycleH_apply] at h0
    linarith
  have hpos : 0 < (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 :=
    (sq_pos_iff.mpr hr).trans_le hmem
  have hfd := (hasFDerivAt_unicycleH r z).fderiv
  have he0 : fderiv ℝ (unicycleH r) z (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) = 0 := by
    rw [hzero]; rfl
  have he1 : fderiv ℝ (unicycleH r) z (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) = 0 := by
    rw [hzero]; rfl
  rw [hfd] at he0 he1
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, sub_zero, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at he0 he1
  have hz03 : z 0 - z 3 = 0 := by linarith
  have hz14 : z 1 - z 4 = 0 := by linarith
  rw [hz03, hz14] at hpos
  norm_num at hpos

/-- Control Lie derivative of `ODE.unicycleH r` along `ODE.unicycleG`: only the forward drive
input `u 0` appears (`u 1` has zero coefficient). -/
theorem lieDerivMap_unicycleG_unicycleH_apply (r : ℝ) (z : UnicycleState) (u : PlanarCtrl) :
    lieDerivMap unicycleG (unicycleH r) z u =
      (2 * (z 0 - z 3) * Real.cos (z 2) + 2 * (z 1 - z 4) * Real.sin (z 2)) * u 0 := by
  rw [lieDerivMap_apply, (hasFDerivAt_unicycleH r z).fderiv, unicycleG_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, smul_eq_mul]
  ring

/-- Mixed relative degree obstruction: steering input `u_θ` (`EuclideanSpace.single 1 1`)
has zero coefficient in the first time derivative of `ODE.unicycleH r`. -/
theorem lieDerivMap_unicycleG_steering_zero (r : ℝ) (z : UnicycleState) :
    lieDerivMap unicycleG (unicycleH r) z (EuclideanSpace.single 1 1) = 0 := by
  rw [lieDerivMap_unicycleG_unicycleH_apply]
  simp

end UnicycleModel

/-! ## 4. Augmented 6-State Simplified Bicycle System -/

section BicycleModel

/-- Drift vector field `f(z) = [v * cos θ, v * sin θ, 0, 0, 0, 0]` of the augmented 6-state
simplified bicycle model. -/
def bicycleF : BicycleState → BicycleState :=
  fun z ↦ WithLp.toLp 2 ![z 2 * Real.cos (z 3), z 2 * Real.sin (z 3), 0, 0, 0, 0]

theorem bicycleF_def (z : BicycleState) :
    bicycleF z = WithLp.toLp 2 ![z 2 * Real.cos (z 3), z 2 * Real.sin (z 3), 0, 0, 0, 0] := rfl

@[simp, grind =] theorem bicycleF_apply (z : BicycleState) :
    bicycleF z = WithLp.toLp 2 ![z 2 * Real.cos (z 3), z 2 * Real.sin (z 3), 0, 0, 0, 0] := rfl

/-- Control matrix field `g(z)` of the augmented simplified bicycle model mapping `[u_v, u_θ]` to
`[0, 0, u_v, u_θ, 0, 0]`. -/
def bicycleG : BicycleState → PlanarCtrl →L[ℝ] BicycleState :=
  fun _ ↦
    { toFun := fun u ↦ WithLp.toLp 2 ![0, 0, u 0, u 1, 0, 0]
      map_add' := fun u₁ u₂ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) }

theorem bicycleG_def (z : BicycleState) (u : PlanarCtrl) :
    bicycleG z u = WithLp.toLp 2 ![0, 0, u 0, u 1, 0, 0] := rfl

@[simp, grind =] theorem bicycleG_apply (z : BicycleState) (u : PlanarCtrl) :
    bicycleG z u = WithLp.toLp 2 ![0, 0, u 0, u 1, 0, 0] := rfl

/-- Disturbance matrix field `p(z)` of the augmented simplified bicycle model mapping `[d_x, d_y]`
to `[0, 0, 0, 0, d_x, d_y]`. -/
def bicycleP : BicycleState → PlanarDist →L[ℝ] BicycleState :=
  fun _ ↦
    { toFun := fun d ↦ WithLp.toLp 2 ![0, 0, 0, 0, d 0, d 1]
      map_add' := fun d₁ d₂ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c d ↦ by ext i; fin_cases i <;> simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) }

theorem bicycleP_def (z : BicycleState) (d : PlanarDist) :
    bicycleP z d = WithLp.toLp 2 ![0, 0, 0, 0, d 0, d 1] := rfl

@[simp, grind =] theorem bicycleP_apply (z : BicycleState) (d : PlanarDist) :
    bicycleP z d = WithLp.toLp 2 ![0, 0, 0, 0, d 0, d 1] := rfl

/-- Squared Euclidean distance barrier candidate `h₁(z) = (x - x_d)^2 + (y - y_d)^2 - r^2` on the
6-state simplified bicycle state space. -/
def bicycleH1 (r : ℝ) (z : BicycleState) : ℝ :=
  (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 - r ^ 2

theorem bicycleH1_def (r : ℝ) (z : BicycleState) :
    bicycleH1 r z = (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 - r ^ 2 := rfl

@[simp, grind =] theorem bicycleH1_apply (r : ℝ) (z : BicycleState) :
    bicycleH1 r z = (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 - r ^ 2 := rfl

/-- Smooth disturbance-norm regularization `δ₁(z) = √(ε₁ + 4(x - x_d)^2 + 4(y - y_d)^2)`. -/
def bicycleDelta1 (ε₁ : ℝ) (z : BicycleState) : ℝ :=
  Real.sqrt (ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2)

theorem bicycleDelta1_def (ε₁ : ℝ) (z : BicycleState) :
    bicycleDelta1 ε₁ z = Real.sqrt (ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2) := rfl

@[simp, grind =] theorem bicycleDelta1_apply (ε₁ : ℝ) (z : BicycleState) :
    bicycleDelta1 ε₁ z = Real.sqrt (ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2) := rfl

/-- For `0 < ε₁`, `ODE.bicycleDelta1 ε₁ z` is everywhere strictly positive. -/
theorem bicycleDelta1_pos {ε₁ : ℝ} (hε₁ : 0 < ε₁) (z : BicycleState) :
    0 < bicycleDelta1 ε₁ z := by
  rw [bicycleDelta1_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Backstepping sRCBF target barrier `h₂(z) = c₁ h₁(z) + L_f h₁(z) - M δ₁(z)` for the augmented
6-state simplified bicycle model. -/
def bicycleH2 (r M c₁ ε₁ : ℝ) (z : BicycleState) : ℝ :=
  c₁ * bicycleH1 r z + 2 * (z 0 - z 4) * (z 2 * Real.cos (z 3)) +
    2 * (z 1 - z 5) * (z 2 * Real.sin (z 3)) - M * bicycleDelta1 ε₁ z

theorem bicycleH2_def (r M c₁ ε₁ : ℝ) (z : BicycleState) :
    bicycleH2 r M c₁ ε₁ z = c₁ * bicycleH1 r z + 2 * (z 0 - z 4) * (z 2 * Real.cos (z 3)) +
      2 * (z 1 - z 5) * (z 2 * Real.sin (z 3)) - M * bicycleDelta1 ε₁ z := rfl

@[simp, grind =] theorem bicycleH2_apply (r M c₁ ε₁ : ℝ) (z : BicycleState) :
    bicycleH2 r M c₁ ε₁ z = c₁ * bicycleH1 r z + 2 * (z 0 - z 4) * (z 2 * Real.cos (z 3)) +
      2 * (z 1 - z 5) * (z 2 * Real.sin (z 3)) - M * bicycleDelta1 ε₁ z := rfl

/-- The simplified bicycle drift vector field `ODE.bicycleF` is `C^∞`. -/
theorem contDiff_bicycleF : ContDiff ℝ ⊤ bicycleF := by
  let p2 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)
  let p3 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)
  have hpi : ContDiff ℝ ⊤
      (fun z : BicycleState ↦ ![z 2 * Real.cos (z 3), z 2 * Real.sin (z 3), 0, 0, 0, 0]) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact p2.contDiff.mul p3.contDiff.cos
      · exact p2.contDiff.mul p3.contDiff.sin
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
  exact ((EuclideanSpace.equiv (Fin 6) ℝ).symm : (Fin 6 → ℝ) →L[ℝ] BicycleState).contDiff.comp
    hpi

/-- The simplified bicycle control matrix field `ODE.bicycleG` is `C^∞`. -/
theorem contDiff_bicycleG : ContDiff ℝ ⊤ bicycleG := contDiff_const

/-- The simplified bicycle disturbance matrix field `ODE.bicycleP` is `C^∞`. -/
theorem contDiff_bicycleP : ContDiff ℝ ⊤ bicycleP := contDiff_const

/-- The safety barrier `ODE.bicycleH1 r` is `C^∞`. -/
theorem contDiff_bicycleH1 (r : ℝ) : ContDiff ℝ ⊤ (bicycleH1 r) := by
  let p0 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)
  let p1 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)
  let p4 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)
  let p5 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)
  have h04 : ContDiff ℝ ⊤ (fun z : BicycleState ↦ z 0 - z 4) := p0.contDiff.sub p4.contDiff
  have h15 : ContDiff ℝ ⊤ (fun z : BicycleState ↦ z 1 - z 5) := p1.contDiff.sub p5.contDiff
  exact ((h04.pow 2).add (h15.pow 2)).sub contDiff_const

/-- For `0 < ε₁`, the backstepping target barrier `ODE.bicycleH2 r M c₁ ε₁` is `C^∞`. -/
theorem contDiff_bicycleH2 (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ContDiff ℝ ⊤ (bicycleH2 r M c₁ ε₁) := by
  let p0 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)
  let p1 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)
  let p2 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)
  let p3 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)
  let p4 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)
  let p5 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)
  have h04 : ContDiff ℝ ⊤ (fun z : BicycleState ↦ z 0 - z 4) := p0.contDiff.sub p4.contDiff
  have h15 : ContDiff ℝ ⊤ (fun z : BicycleState ↦ z 1 - z 5) := p1.contDiff.sub p5.contDiff
  have hdelta : ContDiff ℝ ⊤ (bicycleDelta1 ε₁) := by
    have hrad : ContDiff ℝ ⊤
        (fun z : BicycleState ↦ ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2) :=
      ((contDiff_const (c := ε₁)).add ((contDiff_const (c := (4 : ℝ))).mul (h04.pow 2))).add
        ((contDiff_const (c := (4 : ℝ))).mul (h15.pow 2))
    exact hrad.sqrt fun z ↦ (by positivity : ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 ≠ 0)
  have h1 : ContDiff ℝ ⊤
      (fun z : BicycleState ↦ c₁ * bicycleH1 r z + 2 * (z 0 - z 4) * (z 2 * Real.cos (z 3))) :=
    ((contDiff_const (c := c₁)).mul (contDiff_bicycleH1 r)).add
      (((contDiff_const (c := (2 : ℝ))).mul h04).mul (p2.contDiff.mul p3.contDiff.cos))
  have h2' : ContDiff ℝ ⊤ (fun z : BicycleState ↦
      c₁ * bicycleH1 r z + 2 * (z 0 - z 4) * (z 2 * Real.cos (z 3)) +
        2 * (z 1 - z 5) * (z 2 * Real.sin (z 3))) :=
    h1.add (((contDiff_const (c := (2 : ℝ))).mul h15).mul (p2.contDiff.mul p3.contDiff.sin))
  exact h2'.sub ((contDiff_const (c := M)).mul hdelta)

/-- Exact Fréchet derivative of `ODE.bicycleH1 r` at any state `z : ODE.BicycleState`. -/
theorem hasFDerivAt_bicycleH1 (r : ℝ) (z : BicycleState) :
    HasFDerivAt (bicycleH1 r)
      ((2 * (z 0 - z 4)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6) : BicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) : BicycleState →L[ℝ] ℝ)) +
        (2 * (z 1 - z 5)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6) : BicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) : BicycleState →L[ℝ] ℝ)))
      z := by
  let p0 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)
  let p1 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)
  let p4 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)
  let p5 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)
  have h04 : HasFDerivAt (fun w : BicycleState ↦ w 0 - w 4) (p0 - p4) z :=
    p0.hasFDerivAt.sub p4.hasFDerivAt
  have h15 : HasFDerivAt (fun w : BicycleState ↦ w 1 - w 5) (p1 - p5) z :=
    p1.hasFDerivAt.sub p5.hasFDerivAt
  have hsq : HasFDerivAt (fun w : BicycleState ↦ (w 0 - w 4) ^ 2 + (w 1 - w 5) ^ 2)
      ((2 * (z 0 - z 4)) • (p0 - p4) + (2 * (z 1 - z 5)) • (p1 - p5)) z := by
    convert (h04.pow 2).add (h15.pow 2) using 2 <;> simp [nsmul_eq_mul]
  exact hsq.sub_const (r ^ 2)

/-- For `r ≠ 0`, `ODE.bicycleH1 r` is a barrier function candidate. -/
theorem isBarrierCandidate_bicycleH1 {r : ℝ} (hr : r ≠ 0) :
    IsBarrierCandidate (bicycleH1 r) := by
  rw [isBarrierCandidate_iff_exists]
  refine ⟨fun z ↦ (hasFDerivAt_bicycleH1 r z).differentiableAt, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    simpa [bicycleH1_apply] using sq_pos_iff.mpr hr
  · refine ⟨WithLp.toLp 2 ![|r| + 1, 0, 0, 0, 0, 0], ?_⟩
    simp only [bicycleH1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [abs_nonneg r, sq_abs r]

/-- For `r ≠ 0`, `ODE.bicycleH1 r` has nonzero gradient everywhere on its safe set. -/
theorem hasNonzeroSafeGradient_bicycleH1 {r : ℝ} (hr : r ≠ 0) :
    HasNonzeroSafeGradient (bicycleH1 r) := by
  intro z hz hzero
  have hmem : r ^ 2 ≤ (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 := by
    have h0 := mem_safeSet_iff.mp hz
    rw [bicycleH1_apply] at h0
    linarith
  have hpos : 0 < (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 :=
    (sq_pos_iff.mpr hr).trans_le hmem
  have hfd := (hasFDerivAt_bicycleH1 r z).fderiv
  have he0 : fderiv ℝ (bicycleH1 r) z (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) = 0 := by
    rw [hzero]; rfl
  have he1 : fderiv ℝ (bicycleH1 r) z (EuclideanSpace.single (1 : Fin 6) (1 : ℝ)) = 0 := by
    rw [hzero]; rfl
  rw [hfd] at he0 he1
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, sub_zero, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at he0 he1
  have hz04 : z 0 - z 4 = 0 := by linarith
  have hz15 : z 1 - z 5 = 0 := by linarith
  rw [hz04, hz15] at hpos
  norm_num at hpos

/-! ## 5. Exact First- and Second-Order Lie Derivatives for the Simplified Bicycle -/

/-- Drift Lie derivative `L_f h₁(z)` of `ODE.bicycleH1 r` along `ODE.bicycleF`. -/
theorem lieDeriv_bicycleF_bicycleH1 (r : ℝ) (z : BicycleState) :
    lieDeriv bicycleF (bicycleH1 r) z =
      2 * (z 0 - z 4) * (z 2 * Real.cos (z 3)) + 2 * (z 1 - z 5) * (z 2 * Real.sin (z 3)) := by
  rw [lieDeriv_apply, (hasFDerivAt_bicycleH1 r z).fderiv, bicycleF_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, smul_eq_mul]

/-- Control Lie derivative `L_g h₁(z)` vanishes identically (`ODE.bicycleH1 r` has relative degree
two with respect to both velocity and steering inputs). -/
theorem lieDerivMap_bicycleG_bicycleH1 (r : ℝ) (z : BicycleState) :
    lieDerivMap bicycleG (bicycleH1 r) z = 0 := by
  ext u
  rw [lieDerivMap_apply, (hasFDerivAt_bicycleH1 r z).fderiv, bicycleG_apply]
  simp

/-- Disturbance Lie derivative `L_p h₁(z) d` of `ODE.bicycleH1 r` along `ODE.bicycleP`. -/
theorem lieDerivMap_bicycleP_bicycleH1_apply (r : ℝ) (z : BicycleState) (d : PlanarDist) :
    lieDerivMap bicycleP (bicycleH1 r) z d =
      -2 * (z 0 - z 4) * d 0 - 2 * (z 1 - z 5) * d 1 := by
  rw [lieDerivMap_apply, (hasFDerivAt_bicycleH1 r z).fderiv, bicycleP_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_sub, smul_eq_mul]
  ring

/-- Squared operator norm `‖L_p h₁(z)‖² = 4(x - x_d)² + 4(y - y_d)²`. -/
theorem norm_sq_lieDerivMap_bicycleP_bicycleH1 (r : ℝ) (z : BicycleState) :
    ‖lieDerivMap bicycleP (bicycleH1 r) z‖ ^ 2 = 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 := by
  have hsq := norm_sq_clm_fin_two (lieDerivMap bicycleP (bicycleH1 r) z)
    (-2 * (z 0 - z 4)) (-2 * (z 1 - z 5)) fun d ↦ by
      rw [lieDerivMap_bicycleP_bicycleH1_apply]
      ring
  linarith

/-- Operator norm `‖L_p h₁(z)‖ = 2 √((x - x_d)² + (y - y_d)²)`. -/
theorem norm_lieDerivMap_bicycleP_bicycleH1 (r : ℝ) (z : BicycleState) :
    ‖lieDerivMap bicycleP (bicycleH1 r) z‖ =
      2 * Real.sqrt ((z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2) := by
  have hsq := norm_sq_lieDerivMap_bicycleP_bicycleH1 r z
  have hrt : ‖lieDerivMap bicycleP (bicycleH1 r) z‖ =
      Real.sqrt (4 * ((z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg (lieDerivMap bicycleP (bicycleH1 r) z)), hsq]
    ring_nf
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrt, Real.sqrt_mul (by norm_num), h4]

/-- Counterexample to the unsquared formula `‖L_p h₁(z)‖ = 4(x - x_d)² + 4(y - y_d)²` at the
safe interior state `(1, 0, 0, 0, 0, 0)` with `r = 1 / 2`. -/
theorem not_norm_lieDerivMap_bicycleP_bicycleH1_eq_sq :
    let r : ℝ := 1 / 2
    let z : BicycleState := WithLp.toLp 2 ![1, 0, 0, 0, 0, 0]
    0 < r ∧ 0 < bicycleH1 r z ∧
      ‖lieDerivMap bicycleP (bicycleH1 r) z‖ = 2 ∧
      4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 = 4 ∧
      ‖lieDerivMap bicycleP (bicycleH1 r) z‖ ≠
        4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 := by
  intro r z
  have hz0 : z 0 - z 4 = 1 := by simp [z]
  have hz1 : z 1 - z 5 = 0 := by simp [z]
  have hnorm : ‖lieDerivMap bicycleP (bicycleH1 r) z‖ = 2 := by
    rw [norm_lieDerivMap_bicycleP_bicycleH1, hz0, hz1]
    norm_num
  have hsq : 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 = 4 := by
    rw [hz0, hz1]; norm_num
  refine ⟨by norm_num [r], ?_, hnorm, hsq, by linarith⟩
  rw [bicycleH1_apply, hz0, hz1]
  norm_num [r]

/-- Identification of `ODE.smoothRegNorm bicycleP (bicycleH1 r) ε₁ z` with
`ODE.bicycleDelta1 ε₁ z`. -/
theorem smoothRegNorm_bicycleP_bicycleH1 (r ε₁ : ℝ) (z : BicycleState) :
    smoothRegNorm bicycleP (bicycleH1 r) ε₁ z = bicycleDelta1 ε₁ z := by
  rw [smoothRegNorm_apply, norm_sq_lieDerivMap_bicycleP_bicycleH1, bicycleDelta1_apply, add_assoc]

/-- Backstepping identification `h₂(z) = c₁ h₁(z) + L_f h₁(z) - M √(ε₁ + ‖L_p h₁(z)‖²)`. -/
theorem bicycleH2_eq (r M c₁ ε₁ : ℝ) (z : BicycleState) :
    bicycleH2 r M c₁ ε₁ z =
      c₁ * bicycleH1 r z + lieDeriv bicycleF (bicycleH1 r) z -
        M * smoothRegNorm bicycleP (bicycleH1 r) ε₁ z := by
  rw [bicycleH2_apply, lieDeriv_bicycleF_bicycleH1, smoothRegNorm_bicycleP_bicycleH1]
  ring

/-- Exact Fréchet derivative of `ODE.bicycleH2 r M c₁ ε₁` for `0 < ε₁`. -/
theorem hasFDerivAt_bicycleH2 (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (z : BicycleState) :
    HasFDerivAt (bicycleH2 r M c₁ ε₁)
      ((2 * c₁ * (z 0 - z 4) + 2 * z 2 * Real.cos (z 3) -
          4 * M / bicycleDelta1 ε₁ z * (z 0 - z 4)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6) : BicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) : BicycleState →L[ℝ] ℝ)) +
        (2 * c₁ * (z 1 - z 5) + 2 * z 2 * Real.sin (z 3) -
          4 * M / bicycleDelta1 ε₁ z * (z 1 - z 5)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6) : BicycleState →L[ℝ] ℝ) -
            (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) : BicycleState →L[ℝ] ℝ)) +
        (2 * (z 0 - z 4) * Real.cos (z 3) + 2 * (z 1 - z 5) * Real.sin (z 3)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6) : BicycleState →L[ℝ] ℝ) +
        (2 * (z 1 - z 5) * z 2 * Real.cos (z 3) -
          2 * (z 0 - z 4) * z 2 * Real.sin (z 3)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6) : BicycleState →L[ℝ] ℝ))
      z := by
  let p04 : BicycleState →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6) : BicycleState →L[ℝ] ℝ) -
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) : BicycleState →L[ℝ] ℝ)
  let p15 : BicycleState →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6) : BicycleState →L[ℝ] ℝ) -
      (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) : BicycleState →L[ℝ] ℝ)
  let p2 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)
  let p3 : BicycleState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)
  have hp04 : HasFDerivAt (fun w : BicycleState ↦ w 0 - w 4) p04 z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).hasFDerivAt.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).hasFDerivAt
  have hp15 : HasFDerivAt (fun w : BicycleState ↦ w 1 - w 5) p15 z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).hasFDerivAt.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : BicycleState ↦ w 2) p2 z := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun w : BicycleState ↦ w 3) p3 z := p3.hasFDerivAt
  have hcos : HasFDerivAt (fun w : BicycleState ↦ Real.cos (w 3))
      ((-Real.sin (z 3)) • p3) z :=
    hp3.cos
  have hsin : HasFDerivAt (fun w : BicycleState ↦ Real.sin (w 3))
      ((Real.cos (z 3)) • p3) z :=
    hp3.sin
  have hterm1 : HasFDerivAt (fun w : BicycleState ↦ c₁ * bicycleH1 r w)
      (c₁ • ((2 * (z 0 - z 4)) • p04 + (2 * (z 1 - z 5)) • p15)) z :=
    (hasFDerivAt_bicycleH1 r z).const_mul c₁
  have hvcos : HasFDerivAt (fun w : BicycleState ↦ w 2 * Real.cos (w 3))
      (z 2 • ((-Real.sin (z 3)) • p3) + Real.cos (z 3) • p2) z :=
    hp2.mul hcos
  have hvsin : HasFDerivAt (fun w : BicycleState ↦ w 2 * Real.sin (w 3))
      (z 2 • (Real.cos (z 3) • p3) + Real.sin (z 3) • p2) z :=
    hp2.mul hsin
  have hterm2 : HasFDerivAt
      (fun w : BicycleState ↦ 2 * (w 0 - w 4) * (w 2 * Real.cos (w 3)))
      ((2 * (z 0 - z 4)) • (z 2 • ((-Real.sin (z 3)) • p3) + Real.cos (z 3) • p2) +
        (z 2 * Real.cos (z 3)) • ((2 : ℝ) • p04)) z :=
    (hp04.const_mul 2).mul hvcos
  have hterm3 : HasFDerivAt
      (fun w : BicycleState ↦ 2 * (w 1 - w 5) * (w 2 * Real.sin (w 3)))
      ((2 * (z 1 - z 5)) • (z 2 • (Real.cos (z 3) • p3) + Real.sin (z 3) • p2) +
        (z 2 * Real.sin (z 3)) • ((2 : ℝ) • p15)) z :=
    (hp15.const_mul 2).mul hvsin
  have hrad : HasFDerivAt
      (fun w : BicycleState ↦ ε₁ + 4 * (w 0 - w 4) ^ 2 + 4 * (w 1 - w 5) ^ 2)
      ((4 : ℝ) • ((2 * (z 0 - z 4)) • p04) + (4 : ℝ) • ((2 * (z 1 - z 5)) • p15)) z := by
    have hs04 : HasFDerivAt (fun w : BicycleState ↦ (w 0 - w 4) ^ 2)
        ((2 * (z 0 - z 4)) • p04) z := by
      convert hp04.pow 2 using 2; simp [nsmul_eq_mul]
    have hs15 : HasFDerivAt (fun w : BicycleState ↦ (w 1 - w 5) ^ 2)
        ((2 * (z 1 - z 5)) • p15) z := by
      convert hp15.pow 2 using 2; simp [nsmul_eq_mul]
    exact ((hs04.const_mul 4).const_add ε₁).add (hs15.const_mul 4)
  have hrad_ne : ε₁ + 4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 ≠ 0 := by positivity
  have hdelta : HasFDerivAt (bicycleDelta1 ε₁)
      ((1 / (2 * bicycleDelta1 ε₁ z)) •
        ((4 : ℝ) • ((2 * (z 0 - z 4)) • p04) + (4 : ℝ) • ((2 * (z 1 - z 5)) • p15))) z :=
    hrad.sqrt hrad_ne
  have hcomb := ((hterm1.add hterm2).add hterm3).sub (hdelta.const_mul M)
  change HasFDerivAt (bicycleH2 r M c₁ ε₁) _ z at hcomb
  convert hcomb using 1
  ext ξ
  dsimp only [p04, p15, p2, p3]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hδpos : bicycleDelta1 ε₁ z ≠ 0 := (bicycleDelta1_pos hε₁ z).ne'
  field_simp [hδpos]
  ring

/-- Drift Lie derivative `L_f h₂(z)` of `ODE.bicycleH2 r M c₁ ε₁` along `ODE.bicycleF`. -/
theorem lieDeriv_bicycleF_bicycleH2 (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (z : BicycleState) :
    lieDeriv bicycleF (bicycleH2 r M c₁ ε₁) z =
      2 * c₁ * ((z 0 - z 4) * (z 2 * Real.cos (z 3)) +
          (z 1 - z 5) * (z 2 * Real.sin (z 3))) +
        2 * z 2 ^ 2 -
        4 * M / bicycleDelta1 ε₁ z *
          ((z 0 - z 4) * (z 2 * Real.cos (z 3)) + (z 1 - z 5) * (z 2 * Real.sin (z 3))) := by
  rw [lieDeriv_apply, (hasFDerivAt_bicycleH2 r M c₁ hε₁ z).fderiv, bicycleF_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero, smul_eq_mul, mul_zero, add_zero]
  linear_combination (2 * z 2 ^ 2) * Real.cos_sq_add_sin_sq (z 3)

/-- Control Lie derivative `L_g h₂(z) u` of `ODE.bicycleH2 r M c₁ ε₁` along `ODE.bicycleG`. -/
theorem lieDerivMap_bicycleG_bicycleH2_apply (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (z : BicycleState) (u : PlanarCtrl) :
    lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) z u =
      (2 * (z 0 - z 4) * Real.cos (z 3) + 2 * (z 1 - z 5) * Real.sin (z 3)) * u 0 +
        (2 * (z 1 - z 5) * z 2 * Real.cos (z 3) -
          2 * (z 0 - z 4) * z 2 * Real.sin (z 3)) * u 1 := by
  rw [lieDerivMap_apply, (hasFDerivAt_bicycleH2 r M c₁ hε₁ z).fderiv, bicycleG_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_self, smul_eq_mul, mul_zero, zero_add]

/-- Disturbance Lie derivative `L_p h₂(z) d` of `ODE.bicycleH2 r M c₁ ε₁` along `ODE.bicycleP`. -/
theorem lieDerivMap_bicycleP_bicycleH2_apply (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (z : BicycleState) (d : PlanarDist) :
    lieDerivMap bicycleP (bicycleH2 r M c₁ ε₁) z d =
      ((4 * M / bicycleDelta1 ε₁ z - 2 * c₁) * (z 0 - z 4) - 2 * z 2 * Real.cos (z 3)) * d 0 +
        ((4 * M / bicycleDelta1 ε₁ z - 2 * c₁) * (z 1 - z 5) - 2 * z 2 * Real.sin (z 3)) *
          d 1 := by
  rw [lieDerivMap_apply, (hasFDerivAt_bicycleH2 r M c₁ hε₁ z).fderiv, bicycleP_apply]
  simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_sub, smul_eq_mul, mul_zero, add_zero]
  ring

/-! ## 6. Control Authority and Singularity Characterization -/

/-- Squared Euclidean operator norm `‖L_g h₂(z)‖²` for `0 < ε₁`. -/
theorem norm_sq_lieDerivMap_bicycleG_bicycleH2 (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (z : BicycleState) :
    ‖lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) z‖ ^ 2 =
      4 * ((z 0 - z 4) * Real.cos (z 3) + (z 1 - z 5) * Real.sin (z 3)) ^ 2 +
        4 * z 2 ^ 2 * ((z 1 - z 5) * Real.cos (z 3) - (z 0 - z 4) * Real.sin (z 3)) ^ 2 := by
  have hsq := norm_sq_clm_fin_two (lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) z)
    (2 * (z 0 - z 4) * Real.cos (z 3) + 2 * (z 1 - z 5) * Real.sin (z 3))
    (2 * (z 1 - z 5) * z 2 * Real.cos (z 3) - 2 * (z 0 - z 4) * z 2 * Real.sin (z 3))
    fun u ↦ lieDerivMap_bicycleG_bicycleH2_apply r M c₁ hε₁ z u
  linarith

/-- Exact characterization of when the control Lie derivative `L_g h₂(z)` vanishes for `0 < ε₁`. -/
theorem lieDerivMap_bicycleG_bicycleH2_eq_zero_iff (r M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (z : BicycleState) :
    lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) z = 0 ↔
      (z 0 = z 4 ∧ z 1 = z 5) ∨
        (z 2 = 0 ∧ (z 0 - z 4) * Real.cos (z 3) + (z 1 - z 5) * Real.sin (z 3) = 0) := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_lieDerivMap_bicycleG_bicycleH2 r M c₁ hε₁ z]
  have hnonneg₁ :
      0 ≤ 4 * ((z 0 - z 4) * Real.cos (z 3) + (z 1 - z 5) * Real.sin (z 3)) ^ 2 := by
    positivity
  have hnonneg₂ :
      0 ≤ 4 * z 2 ^ 2 * ((z 1 - z 5) * Real.cos (z 3) - (z 0 - z 4) * Real.sin (z 3)) ^ 2 := by
    positivity
  rw [add_eq_zero_iff_of_nonneg hnonneg₁ hnonneg₂]
  constructor
  · rintro ⟨ha, hb⟩
    have ha0 : (z 0 - z 4) * Real.cos (z 3) + (z 1 - z 5) * Real.sin (z 3) = 0 := by
      nlinarith
    have hb0 : z 2 = 0 ∨
        (z 1 - z 5) * Real.cos (z 3) - (z 0 - z 4) * Real.sin (z 3) = 0 := by
      rcases mul_eq_zero.mp hb with hz2 | horth
      · exact Or.inl (by nlinarith)
      · exact Or.inr (sq_eq_zero_iff.mp horth)
    rcases hb0 with hz2 | horth
    · exact Or.inr ⟨hz2, ha0⟩
    · left
      have hsum : (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 = 0 := by
        rw [← cos_sin_orth_sum_sq (z 0 - z 4) (z 1 - z 5) (z 3), ha0, horth]
        norm_num
      have hx0 : z 0 - z 4 = 0 := by nlinarith [sq_nonneg (z 1 - z 5)]
      have hy0 : z 1 - z 5 = 0 := by nlinarith [sq_nonneg (z 0 - z 4)]
      exact ⟨sub_eq_zero.mp hx0, sub_eq_zero.mp hy0⟩
  · rintro (⟨hx, hy⟩ | ⟨hv, ha⟩)
    · simp [hx, hy]
    · simp [hv, ha]

/-- Inside the safe set `ODE.safeSet (bicycleH1 r)` (`r ≠ 0`, `0 < ε₁`), control authority
`L_g h₂(z) ≠ 0` holds iff either `v ≠ 0` or the heading is not orthogonal to the obstacle
line of sight `(x - x_d) cos θ + (y - y_d) sin θ ≠ 0`. -/
theorem lieDerivMap_bicycleG_bicycleH2_ne_zero_of_mem_safeSet {r : ℝ} (hr : r ≠ 0)
    (M c₁ : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) {z : BicycleState} (hz : z ∈ safeSet (bicycleH1 r)) :
    lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) z ≠ 0 ↔
      z 2 ≠ 0 ∨ (z 0 - z 4) * Real.cos (z 3) + (z 1 - z 5) * Real.sin (z 3) ≠ 0 := by
  have hmem : r ^ 2 ≤ (z 0 - z 4) ^ 2 + (z 1 - z 5) ^ 2 := by
    have h0 := mem_safeSet_iff.mp hz
    rw [bicycleH1_apply] at h0
    linarith
  have hne : ¬ (z 0 = z 4 ∧ z 1 = z 5) := by
    rintro ⟨hx, hy⟩
    rw [hx, hy] at hmem
    nlinarith [sq_pos_iff.mpr hr]
  rw [ne_eq, lieDerivMap_bicycleG_bicycleH2_eq_zero_iff r M c₁ hε₁ z]
  tauto

end BicycleModel

end Papers.arxiv_2412_03678
