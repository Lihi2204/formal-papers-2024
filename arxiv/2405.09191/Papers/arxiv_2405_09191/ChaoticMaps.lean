module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Amaithi Rajan, Vetriselvi V,
   "QMedShield: A Novel Quantum Chaos-based Image Encryption Scheme for Secure Medical Image
   Storage in the Cloud", arXiv:2405.09191, https://arxiv.org/abs/2405.09191, DOI:
   https://doi.org/10.1080/09500340.2024.2436521. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chaotic Maps and Diffusion Key Extraction for QMedShield

Formalizes Section 3.2 (Chaotic Maps, `main.tex:148-227`) and Equations (9)–(11) of Section 4
Step 3 (`main.tex:341-351`) from `arXiv:2405.09191`:

1. **2D Hénon Chaotic Map** (Equations 1–2, `main.tex:155-162`):
   `x_{n+1} = 1 - α x_n² + y_n`, `y_{n+1} = β x_n`.
2. **Hybrid Logistic-Sine Chaotic Map** (Equation 3, `main.tex:176-180`):
   `x_{n+1} = r x_n (1 - x_n) + 4 r sin(π x_n / 4)`.
3. **3D Quantum Logistic Chaotic Map** (Equations 4–6, `main.tex:193-203`):
   complex 3D dissipative quantum logistic map with control parameter `η` and dissipation `γ`.
4. **Diffusion Byte Extraction** (Equations 9–11, `main.tex:343-351`):
   `K_w = floor(ε₁ w + ε₂) mod 256` mapped losslessly into `BitVec 8`.

## Main results

- `henonEquiv`, `hasFDerivAt_henonStep`, `det_henonJacobian`,
  `henonStep_exists_two_fixedPoints`: for `β ≠ 0` the Hénon map is a global polynomial
  bijection with constant Jacobian determinant `-β` (area-contracting for `β = 0.3`) and two
  distinct real fixed points for every `α > 0`.
- `hasDerivAt_hybridLogisticSine`, `hybridLogisticSine_zero_repelling`,
  `hybridLogisticSine_one_gt_one`: the hybrid logistic-sine map fixes `0` with repelling
  multiplier `r (1 + π) > 1` on `r ≥ 0.6`, and maps `1` outside `[0, 1]` on `[0.6, 1.2]`.
- `quantumLogisticStep_real_invariant`, `tendsto_quantumLogisticStep_snd_atTop`,
  `tendsto_quantumLogisticStep_thd_atTop`: the real subspace is invariant under the 3D quantum
  logistic map, and as dissipation `γ → +∞` the quantum correlation components `(y', z')` decay
  to `0`, recovering the classical logistic map on `y = 0`.
- `diffusionByte_int_cast`: Equations (9)–(11) yield exact unsigned bytes in `[0, 255]`.
-/

public section

namespace Papers.arxiv_2405_09191

open Filter Topology

/-! ### Section 3.2.1: 2D Hénon Chaotic Map (Equations 1–2, `main.tex:155-162`) -/

/-- One step of the 2D Hénon chaotic map (Equations 1–2, `main.tex:155-160`):
`(x, y) ↦ (1 - α x² + y, β x)`. -/
def henonStep (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - α * p.1 ^ 2 + p.2, β * p.1)

/-- `n`-th iterate of the 2D Hénon chaotic map starting from `p₀`. -/
def henonOrbit (α β : ℝ) (p₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (henonStep α β)^[n] p₀

/-- Explicit inverse step of the 2D Hénon map for `β ≠ 0`. -/
noncomputable def henonInvStep (α β : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 / β, q.1 - 1 + α * (q.2 / β) ^ 2)

/-- The 2D Hénon map is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_henonStep (α β : ℝ) : Continuous (henonStep α β) := by
  unfold henonStep
  fun_prop

/-- `henonInvStep` is a left inverse of `henonStep` whenever `β ≠ 0`. -/
theorem henonInvStep_henonStep (α β : ℝ) (hβ : β ≠ 0) (p : ℝ × ℝ) :
    henonInvStep α β (henonStep α β p) = p := by
  rcases p with ⟨x, y⟩
  simp only [henonInvStep, henonStep, Prod.mk.injEq]
  constructor
  · field_simp [hβ]
  · field_simp [hβ]
    ring

/-- `henonInvStep` is a right inverse of `henonStep` whenever `β ≠ 0`. -/
theorem henonStep_henonInvStep (α β : ℝ) (hβ : β ≠ 0) (q : ℝ × ℝ) :
    henonStep α β (henonInvStep α β q) = q := by
  rcases q with ⟨x, y⟩
  simp only [henonStep, henonInvStep, Prod.mk.injEq]
  constructor
  · ring
  · field_simp [hβ]

/-- For `β ≠ 0`, the 2D Hénon map is a global bijection on `ℝ × ℝ`. -/
noncomputable def henonEquiv (α β : ℝ) (hβ : β ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonStep α β
  invFun := henonInvStep α β
  left_inv := henonInvStep_henonStep α β hβ
  right_inv := henonStep_henonInvStep α β hβ

/-- Forward map of `henonEquiv`. -/
@[simp]
theorem henonEquiv_apply (α β : ℝ) (hβ : β ≠ 0) (p : ℝ × ℝ) :
    henonEquiv α β hβ p = henonStep α β p := by
  unfold henonEquiv
  rfl

/-- Inverse map of `henonEquiv`. -/
@[simp]
theorem henonEquiv_symm_apply (α β : ℝ) (hβ : β ≠ 0) (q : ℝ × ℝ) :
    (henonEquiv α β hβ).symm q = henonInvStep α β q := by
  unfold henonEquiv
  rfl

/-- Continuous linear map giving the Fréchet derivative of `henonStep α β` at `(x, y)`. -/
def henonFDeriv (α β x : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-2 * α * x) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (β • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Fréchet differentiability of the 2D Hénon map with explicit derivative `henonFDeriv`. -/
theorem hasFDerivAt_henonStep (α β : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (henonStep α β) (henonFDeriv α β p.1) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.1)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hmul := hfst.mul hfst
    have hder : p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      change p.1 * v.1 + p.1 * v.1 = (2 * p.1) * v.1
      ring
    rwa [hder] at hmul
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - α * q.1 ^ 2 + q.2)
      ((-2 * α * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsq' : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have heq : (fun q : ℝ × ℝ ↦ q.1 ^ 2) = (fun q : ℝ × ℝ ↦ q.1 * q.1) := by
        funext q; exact sq q.1
      rwa [heq]
    have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ α * q.1 ^ 2)
        (α • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hsq'.const_mul α
    have hsub := ((hasFDerivAt_const (1 : ℝ) p).sub hmul).add hsnd
    have hfn : (fun q : ℝ × ℝ ↦ 1 - α * q.1 ^ 2 + q.2) =
        ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun q ↦ α * q.1 ^ 2) + fun q ↦ q.2 := rfl
    have hder : 0 - α • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ContinuousLinearMap.snd ℝ ℝ ℝ =
        (-2 * α * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      change 0 - α * ((2 * p.1) * v.1) + v.2 = (-2 * α * p.1) * v.1 + v.2
      ring
    rw [hfn, ← hder]
    exact hsub
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ β * q.1)
      (β • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hfst.const_mul β
  exact h1.prodMk h2

/-- The `2 × 2` Jacobian matrix of the 2D Hénon map at `x`. -/
def henonJacobian (α β x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 * α * x
    | 0, 1 => 1
    | 1, 0 => β
    | 1, 1 => 0

/-- The Jacobian determinant of the 2D Hénon map is identically `-β` everywhere on `ℝ²`. -/
theorem det_henonJacobian (α β x : ℝ) : (henonJacobian α β x).det = -β := by
  simp [henonJacobian, Matrix.det_fin_two]

/-- At the paper's parameter value `β = 0.3` (`main.tex:162`), the Hénon map is strictly
area-contracting: `|det J| = 3 / 10 < 1`. -/
theorem abs_det_henonJacobian_default (x : ℝ) :
    |(henonJacobian (9 / 5) (3 / 10) x).det| < 1 := by
  rw [det_henonJacobian]
  norm_num

/-- Characterization of fixed points of the 2D Hénon map. -/
theorem henonStep_fixedPoint_iff (α β : ℝ) (p : ℝ × ℝ) :
    henonStep α β p = p ↔ p.2 = β * p.1 ∧ α * p.1 ^ 2 + (1 - β) * p.1 - 1 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [henonStep, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨hy.symm, ?_⟩
    linarith
  · rintro ⟨hy, hx⟩
    exact ⟨by linarith, hy.symm⟩

/-- For every `α > 0` (in particular the paper's `α = 1.8`, `β = 0.3`), the 2D Hénon map has
two distinct real fixed points. -/
theorem henonStep_exists_two_fixedPoints {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧ henonStep α β p₁ = p₁ ∧ henonStep α β p₂ = p₂ := by
  set Δ : ℝ := (1 - β) ^ 2 + 4 * α
  have hΔ : 0 < Δ := by positivity
  set s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  set x₁ : ℝ := (-(1 - β) + s) / (2 * α)
  set x₂ : ℝ := (-(1 - β) - s) / (2 * α)
  refine ⟨(x₁, β * x₁), (x₂, β * x₂), ?_, ?_, ?_⟩
  · intro heq
    have hx : x₁ = x₂ := congrArg Prod.fst heq
    have h2α : (2 * α : ℝ) ≠ 0 := by positivity
    have : -(1 - β) + s = -(1 - β) - s := by
      have := congrArg (fun t ↦ t * (2 * α)) hx
      simpa [x₁, x₂, div_mul_cancel₀ _ h2α] using this
    linarith
  · rw [henonStep_fixedPoint_iff]
    refine ⟨rfl, ?_⟩
    have hα_ne : α ≠ 0 := hα.ne'
    dsimp only [x₁]
    field_simp [hα_ne]
    nlinarith [hs_sq]
  · rw [henonStep_fixedPoint_iff]
    refine ⟨rfl, ?_⟩
    have hα_ne : α ≠ 0 := hα.ne'
    dsimp only [x₂]
    field_simp [hα_ne]
    nlinarith [hs_sq]

/-! ### Section 3.2.2: Hybrid Logistic-Sine Chaotic Map (Equation 3, `main.tex:176-180`) -/

/-- One step of the hybrid logistic-sine chaotic map (Equation 3, `main.tex:176-178`):
`x_{n+1} = r x_n (1 - x_n) + 4 r sin(π x_n / 4)`. -/
noncomputable def hybridLogisticSine (r x : ℝ) : ℝ :=
  r * x * (1 - x) + 4 * r * Real.sin (Real.pi * x / 4)

/-- `n`-th iterate of the hybrid logistic-sine chaotic map starting from `x₀`. -/
noncomputable def hybridLogisticSineOrbit (r x₀ : ℝ) (n : ℕ) : ℝ :=
  (hybridLogisticSine r)^[n] x₀

/-- The hybrid logistic-sine map is continuous. -/
@[fun_prop]
theorem continuous_hybridLogisticSine (r : ℝ) : Continuous (hybridLogisticSine r) := by
  unfold hybridLogisticSine
  fun_prop

/-- `0` is a fixed point of the hybrid logistic-sine map for every parameter `r`. -/
@[simp]
theorem hybridLogisticSine_zero (r : ℝ) : hybridLogisticSine r 0 = 0 := by
  simp [hybridLogisticSine]

/-- Explicit derivative of the hybrid logistic-sine map (Equation 3). -/
theorem hasDerivAt_hybridLogisticSine (r x : ℝ) :
    HasDerivAt (hybridLogisticSine r)
      (r * (1 - 2 * x) + r * Real.pi * Real.cos (Real.pi * x / 4)) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ r * t * (1 - t)) (r * (1 - 2 * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hder : (0 : ℝ) - 1 = -1 := by ring
      rwa [hder] at hsub
    have hmul := h1.mul h2
    have hder : r * (1 - x) + r * x * (-1) = r * (1 - 2 * x) := by ring
    rwa [hder] at hmul
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 4) (Real.pi / 4) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 4
  have hsin : HasDerivAt (fun t : ℝ ↦ 4 * r * Real.sin (Real.pi * t / 4))
      (r * Real.pi * Real.cos (Real.pi * x / 4)) x := by
    have hcomp := ((Real.hasDerivAt_sin (Real.pi * x / 4)).comp x harg).const_mul (4 * r)
    have hder : 4 * r * (Real.cos (Real.pi * x / 4) * (Real.pi / 4)) =
        r * Real.pi * Real.cos (Real.pi * x / 4) := by ring
    rwa [hder] at hcomp
  exact hpoly.add hsin

/-- Exact derivative of the hybrid logistic-sine map at the fixed point `0`. -/
theorem deriv_hybridLogisticSine_zero (r : ℝ) :
    deriv (hybridLogisticSine r) 0 = r * (1 + Real.pi) := by
  have h := (hasDerivAt_hybridLogisticSine r 0).deriv
  rw [h]
  simp only [mul_zero, sub_zero, mul_one, zero_div, Real.cos_zero]
  ring

/-- Across the paper's chaotic parameter regime `r ∈ [0.6, 1.2]` (`main.tex:180`), the fixed
point `0` of Equation 3 is strictly repelling: `|L_r'(0)| > 1`. -/
theorem hybridLogisticSine_zero_repelling {r : ℝ} (hr : (3 / 5 : ℝ) ≤ r) :
    1 < |deriv (hybridLogisticSine r) 0| := by
  rw [deriv_hybridLogisticSine_zero]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : 0 < r * (1 + Real.pi) := by nlinarith
  rw [abs_of_pos hpos]
  nlinarith

/-- At `x = 1`, Equation 3 evaluates to `2 √2 · r`, which strictly exceeds `1` throughout
the paper's parameter range `r ∈ [0.6, 1.2]` (so Equation 3 does not map `[0, 1]` into `[0, 1]`
without modular reduction). -/
theorem hybridLogisticSine_one_gt_one {r : ℝ} (hr : (3 / 5 : ℝ) ≤ r) :
    1 < hybridLogisticSine r 1 := by
  unfold hybridLogisticSine
  rw [mul_one, sub_self, mul_zero, zero_add, mul_one, Real.sin_pi_div_four]
  have h2 : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hval : 4 * r * (Real.sqrt 2 / 2) = 2 * Real.sqrt 2 * r := by ring
  rw [hval]
  nlinarith

/-! ### Section 3.2.3: 3D Quantum Logistic Chaotic Map (Equations 4–6, `main.tex:193-203`) -/

/-- One step of the 3D quantum logistic chaotic map on `ℂ × ℂ × ℂ`
(Equations 4–6, `main.tex:193-201`), where `η` is the control parameter and `γ` is the
dissipation parameter. -/
noncomputable def quantumLogisticStep (η γ : ℝ) (s : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let x := s.1
  let y := s.2.1
  let z := s.2.2
  let x' := (η : ℂ) * (x - ((‖x‖ ^ 2 : ℝ) : ℂ)) - (η : ℂ) * y
  let y' := -y * ((Real.exp (-2 * γ) : ℝ) : ℂ) +
    ((Real.exp (-γ) : ℝ) : ℂ) * (η : ℂ) *
      ((2 - x - star x) * y - x * star z - star x * z)
  let z' := -z * ((Real.exp (-2 * γ) : ℝ) : ℂ) +
    ((Real.exp (-γ) : ℝ) : ℂ) * (η : ℂ) *
      (2 * (1 - star x) * z - 2 * x * y - x)
  (x', y', z')

/-- `n`-th iterate of the 3D quantum logistic chaotic map. -/
noncomputable def quantumLogisticOrbit (η γ : ℝ) (s₀ : ℂ × ℂ × ℂ) (n : ℕ) : ℂ × ℂ × ℂ :=
  (quantumLogisticStep η γ)^[n] s₀

/-- Real-valued reduction of the 3D quantum logistic map on the invariant real subspace `ℝ³`. -/
noncomputable def quantumLogisticRealStep (η γ : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := s.1
  let y := s.2.1
  let z := s.2.2
  let x' := η * (x - x ^ 2) - η * y
  let y' := -y * Real.exp (-2 * γ) + Real.exp (-γ) * η * (2 * (1 - x) * y - 2 * x * z)
  let z' := -z * Real.exp (-2 * γ) + Real.exp (-γ) * η * (2 * (1 - x) * z - 2 * x * y - x)
  (x', y', z')

/-- The 3D quantum logistic map is continuous on `ℂ³`. -/
@[fun_prop]
theorem continuous_quantumLogisticStep (η γ : ℝ) : Continuous (quantumLogisticStep η γ) := by
  unfold quantumLogisticStep
  fun_prop

/-- The origin `(0, 0, 0)` is a fixed point of the 3D quantum logistic map. -/
@[simp]
theorem quantumLogisticStep_zero (η γ : ℝ) :
    quantumLogisticStep η γ (0, 0, 0) = (0, 0, 0) := by
  simp [quantumLogisticStep]

/-- The real subspace `ℝ³ ⊂ ℂ³` is invariant under the 3D quantum logistic map (Equations 4–6),
where it reduces to `quantumLogisticRealStep`. -/
theorem quantumLogisticStep_real_invariant (η γ x y z : ℝ) :
    quantumLogisticStep η γ ((x : ℂ), (y : ℂ), (z : ℂ)) =
      let r := quantumLogisticRealStep η γ (x, y, z)
      ((r.1 : ℂ), (r.2.1 : ℂ), (r.2.2 : ℂ)) := by
  simp only [quantumLogisticStep, quantumLogisticRealStep, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.star_def, Complex.conj_ofReal, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- On the classical slice `y = 0` inside `ℝ³`, Equation (4) coincides with the classical 1D
logistic map `x ↦ η x (1 - x)`. -/
theorem quantumLogisticRealStep_fst_of_y_zero (η γ x z : ℝ) :
    (quantumLogisticRealStep η γ (x, 0, z)).1 = η * x * (1 - x) := by
  simp only [quantumLogisticRealStep]
  ring

private theorem tendsto_ofReal_exp_neg :
    Tendsto (fun γ : ℝ ↦ ((Real.exp (-γ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hexp1 : Tendsto (fun γ : ℝ ↦ Real.exp (-γ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hc : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  exact hc.comp hexp1

private theorem tendsto_ofReal_exp_neg_two :
    Tendsto (fun γ : ℝ ↦ ((Real.exp (-2 * γ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun γ : ℝ ↦ (2 : ℝ) * γ) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have hneg : Tendsto (fun γ : ℝ ↦ (-2 : ℝ) * γ) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hmul
    have heq : (fun γ : ℝ ↦ (-2 : ℝ) * γ) = (fun γ : ℝ ↦ -((2 : ℝ) * γ)) := by
      funext γ; ring
    rwa [heq]
  have hexp2 : Tendsto (fun γ : ℝ ↦ Real.exp (-2 * γ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hc : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  exact hc.comp hexp2

/-- In the high-dissipation limit `γ → +∞` (note `main.tex:203` sets `γ ∈ [6, +∞)`), the
second component `y_{n+1}` of Equation (5) tends to `0`. -/
theorem tendsto_quantumLogisticStep_snd_atTop (η : ℝ) (s : ℂ × ℂ × ℂ) :
    Tendsto (fun γ : ℝ ↦ (quantumLogisticStep η γ s).2.1) atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun γ : ℝ ↦ -s.2.1 * ((Real.exp (-2 * γ) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -s.2.1)).mul tendsto_ofReal_exp_neg_two
    rwa [mul_zero] at h
  set c : ℂ := (η : ℂ) * ((2 - s.1 - star s.1) * s.2.1 - s.1 * star s.2.2 - star s.1 * s.2.2)
  have hterm2 : Tendsto (fun γ : ℝ ↦ ((Real.exp (-γ) : ℝ) : ℂ) * c) atTop (𝓝 0) := by
    have h := tendsto_ofReal_exp_neg.mul (tendsto_const_nhds (x := c))
    rwa [zero_mul] at h
  have hadd := hterm1.add hterm2
  rw [add_zero] at hadd
  have hfn : (fun γ : ℝ ↦ (quantumLogisticStep η γ s).2.1) =
      (fun γ : ℝ ↦ -s.2.1 * ((Real.exp (-2 * γ) : ℝ) : ℂ) +
        ((Real.exp (-γ) : ℝ) : ℂ) * c) := by
    funext γ
    simp only [quantumLogisticStep, c, mul_assoc]
  rwa [hfn]

/-- In the high-dissipation limit `γ → +∞`, the third component `z_{n+1}` of Equation (6)
also tends to `0`. -/
theorem tendsto_quantumLogisticStep_thd_atTop (η : ℝ) (s : ℂ × ℂ × ℂ) :
    Tendsto (fun γ : ℝ ↦ (quantumLogisticStep η γ s).2.2) atTop (𝓝 0) := by
  have hterm1 : Tendsto (fun γ : ℝ ↦ -s.2.2 * ((Real.exp (-2 * γ) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -s.2.2)).mul tendsto_ofReal_exp_neg_two
    rwa [mul_zero] at h
  set c : ℂ := (η : ℂ) * (2 * (1 - star s.1) * s.2.2 - 2 * s.1 * s.2.1 - s.1)
  have hterm2 : Tendsto (fun γ : ℝ ↦ ((Real.exp (-γ) : ℝ) : ℂ) * c) atTop (𝓝 0) := by
    have h := tendsto_ofReal_exp_neg.mul (tendsto_const_nhds (x := c))
    rwa [zero_mul] at h
  have hadd := hterm1.add hterm2
  rw [add_zero] at hadd
  have hfn : (fun γ : ℝ ↦ (quantumLogisticStep η γ s).2.2) =
      (fun γ : ℝ ↦ -s.2.2 * ((Real.exp (-2 * γ) : ℝ) : ℂ) +
        ((Real.exp (-γ) : ℝ) : ℂ) * c) := by
    funext γ
    simp only [quantumLogisticStep, c, mul_assoc]
  rwa [hfn]

/-! ### Section 4, Step 3: Diffusion Key Byte Extraction (Equations 9–11, `main.tex:343-351`) -/

/-- Extracts an 8-bit diffusion key byte from a real chaotic sequence value `w` using large
primes `(ε₁, ε₂)` via Equations (9)–(11) (`main.tex:343-351`):
`K = floor(ε₁ w + ε₂) mod 256`. -/
noncomputable def diffusionByte (ε₁ ε₂ : ℕ) (w : ℝ) : BitVec 8 :=
  BitVec.ofNat 8 (Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) % 256).toNat

/-- Exact integer-value characterization of `diffusionByte`: no wrap-around or sign truncation
occurs because `n % 256 ∈ [0, 255]`. -/
theorem diffusionByte_toNat_int (ε₁ ε₂ : ℕ) (w : ℝ) :
    ((diffusionByte ε₁ ε₂ w).toNat : ℤ) = Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) % 256 := by
  set m : ℤ := Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) % 256
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by norm_num)
  have hm256 : m < 256 := Int.emod_lt_of_pos _ (by norm_num)
  have hnat_lt : m.toNat < 256 := by omega
  unfold diffusionByte
  have htoNat : (BitVec.ofNat 8 m.toNat).toNat = m.toNat := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnat_lt]
  rw [htoNat]
  omega

/-- Adding any integer multiple of `256` to `ε₂` leaves `diffusionByte` invariant. -/
theorem diffusionByte_add_mul_256 (ε₁ ε₂ k : ℕ) (w : ℝ) :
    diffusionByte ε₁ (ε₂ + 256 * k) w = diffusionByte ε₁ ε₂ w := by
  apply BitVec.eq_of_toNat_eq
  have h1 := diffusionByte_toNat_int ε₁ (ε₂ + 256 * k) w
  have h2 := diffusionByte_toNat_int ε₁ ε₂ w
  have hfloor : Int.floor ((ε₁ : ℝ) * w + ((ε₂ + 256 * k : ℕ) : ℝ)) =
      Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) + ((256 * k : ℕ) : ℤ) := by
    have hr : (ε₁ : ℝ) * w + ((ε₂ + 256 * k : ℕ) : ℝ) =
        ((ε₁ : ℝ) * w + (ε₂ : ℝ)) + ((256 * k : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hr, Int.floor_add_intCast]
  rw [hfloor] at h1
  have hmod : (Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) + ((256 * k : ℕ) : ℤ)) % 256 =
      Int.floor ((ε₁ : ℝ) * w + (ε₂ : ℝ)) % 256 := by
    have : ((256 * k : ℕ) : ℤ) = 256 * (k : ℤ) := by push_cast; ring
    rw [this, Int.add_mul_emod_self_left]
  omega

end Papers.arxiv_2405_09191
