module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.FLRWAndSchwarzschild

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Basic

/-!
# Symmetric Relativistic Diffusion in Nariai and Bertotti–Kasner Spacetimes

This module formalizes Section 4.3 (`\label{schdsit}`, `\label{BKreduced}`) of Basquens, Lasanta,
Mompó, Varo, and Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*):

1. **Nariai spacetime `M = ℝ × 𝕊¹ × 𝕊²` (`ds² = -dt² + Λ⁻¹ cosh²(√Λ t) dx² + Λ⁻¹ dΩ²`)**:
   - Coordinate Lie bracket `coordLieBracket2D` via `deriv` and Lie brackets of the `𝔰𝔩(2, ℝ)`
     Killing vector fields `κ_1, κ_2, κ_3` (`[κ_1, κ_2] = Λ κ_3`, `[κ_2, κ_3] = -κ_1`,
     `[κ_3, κ_1] = -κ_2`, `nariai_sl2_lie_brackets`).
   - Conserved quantities `C^{κ_1}, C^{κ_2}, C^{κ_3}` (`nariaiKillingConserved1`–`3`) and the
     quadratic identity
     `(C^{κ_1} - √Λ cos(x) tanh(√Λ t) C^{κ_3})² + (C^{κ_2} - √Λ sin(x) tanh(√Λ t) C^{κ_3})² =`
     `(v^t)²` (`nariai_killing_conserved_sq_identity`).
   - Complete lifts `κ^{ct}_1, κ^{ct}_2, κ^{ct}_3`, action on `p = C^{κ_3}` and the `2D` de Sitter
     kinetic norm via `deriv` (`nariai_completeLift_action`), and the chain-rule derivation
     `nariai_symmetric_fp_reduction` of the reduced `(t, p, ℓ)` Fokker–Planck PDE
     (`SatisfiesNariaiReducedFPOf`).
2. **Spherically symmetric vertical Laplacian remark**:
   - `sphericalRotationalVerticalLaplacian` for
     `ds² = g_{tt}(t, r) dt² + g_{rr}(t, r) dr² + R²(t, r) (dθ² + sin²θ dφ²)` and its
     specialization to exterior Schwarzschild (`\label{SchReducido}`).
3. **Bertotti–Kasner spacetime `M_{BK} = ℝ² × 𝕊²` (`ds²_{BK} = -dt² + e^{2√Λ t} dr² + Λ⁻¹ dΩ²`)**:
   - `𝔰𝔩(2, ℝ)` Killing fields `X_1, X_2, X_3`, their coordinate Lie brackets via `deriv`
     (`[X_1, X_2] = X_1`, `[X_2, X_3] = X_3`, `[X_1, X_3] = 2 Λ X_2`,
     `bertottiKasner_sl2_lie_brackets`), and the chain-rule derivation
     `bertottiKasner_symmetric_fp_reduction` of the reduced Fokker–Planck PDE `\label{BKreduced}`
     (`SatisfiesBertottiKasnerReducedFPOf`).

## Main declarations

* `Papers.«arxiv-2403.12270».coordLieBracket2D`,
  `Papers.«arxiv-2403.12270».nariai_sl2_lie_brackets`,
  `Papers.«arxiv-2403.12270».nariaiKillingConserved1`,
  `Papers.«arxiv-2403.12270».nariaiKillingConserved2`,
  `Papers.«arxiv-2403.12270».nariaiKillingConserved3`,
  `Papers.«arxiv-2403.12270».nariai_killing_conserved_sq_identity`,
  `Papers.«arxiv-2403.12270».nariai_completeLift_action`,
  `Papers.«arxiv-2403.12270».SatisfiesNariaiReducedFPOf`,
  `Papers.«arxiv-2403.12270».nariai_symmetric_fp_reduction`
* `Papers.«arxiv-2403.12270».sphericalRotationalVerticalLaplacian`,
  `Papers.«arxiv-2403.12270».sphericalRotationalVerticalLaplacian_schwarzschild`
* `Papers.«arxiv-2403.12270».bertottiKasner_sl2_lie_brackets`,
  `Papers.«arxiv-2403.12270».SatisfiesBertottiKasnerReducedFPOf`,
  `Papers.«arxiv-2403.12270».bertottiKasner_symmetric_fp_reduction`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 4.3):
  - Nariai `𝔰𝔩(2, ℝ)` Killing fields and brackets (lines 1040–1047): `coordLieBracket2D`,
    `nariai_sl2_lie_brackets`.
  - Conserved quantities `C^{κ_i}` and quadratic identity (lines 1052–1058):
    `nariaiKillingConserved1`–`3`, `nariai_killing_conserved_sq_identity`.
  - Complete lifts `κ^{ct}_i` and reduced `(t, p, ℓ)` FP PDE (lines 1068–1090):
    `nariai_completeLift_action`, `SatisfiesNariaiReducedFPOf`, `nariai_symmetric_fp_reduction`.
  - Spherically symmetric vertical Laplacian remark (lines 1095–1102):
    `sphericalRotationalVerticalLaplacian`, `sphericalRotationalVerticalLaplacian_schwarzschild`.
  - Bertotti–Kasner `𝔰𝔩(2)` Killing fields and reduced FP PDE `\label{BKreduced}`
    (lines 1106–1121): `bertottiKasner_sl2_lie_brackets`, `SatisfiesBertottiKasnerReducedFPOf`,
    `bertottiKasner_symmetric_fp_reduction`.

-/

public section

noncomputable section

open Topology
open scoped ContDiff

namespace Papers.arxiv_2403_12270

/-! ### 1. Nariai Spacetime (`M = ℝ × 𝕊¹ × 𝕊²`, `Λ > 0`) -/

section NariaiSpacetime

/-- Coordinate Lie bracket `[V₁, V₂]^a = V₁^b ∂_b V₂^a - V₂^b ∂_b V₁^a` of two `2D` vector
fields `V₁, V₂ : ℝ → ℝ → ℝ × ℝ` using actual `deriv` partial derivatives. -/
def coordLieBracket2D (V₁ V₂ : ℝ → ℝ → ℝ × ℝ) (t x : ℝ) : ℝ × ℝ :=
  ((V₁ t x).1 * deriv (fun s ↦ (V₂ s x).1) t + (V₁ t x).2 * deriv (fun y ↦ (V₂ t y).1) x -
      ((V₂ t x).1 * deriv (fun s ↦ (V₁ s x).1) t + (V₂ t x).2 * deriv (fun y ↦ (V₁ t y).1) x),
    (V₁ t x).1 * deriv (fun s ↦ (V₂ s x).2) t + (V₁ t x).2 * deriv (fun y ↦ (V₂ t y).2) x -
      ((V₂ t x).1 * deriv (fun s ↦ (V₁ s x).2) t + (V₂ t x).2 * deriv (fun y ↦ (V₁ t y).2) x))

/-- Nariai `𝔰𝔩(2, ℝ)` Killing vector field `κ_1 = sin(x) ∂_t + √Λ cos(x) tanh(√Λ t) ∂_x`
(Section 4.3, line 1040). -/
def nariaiKilling1 (Λ t x : ℝ) : ℝ × ℝ :=
  (Real.sin x, Real.sqrt Λ * Real.cos x * Real.tanh (Real.sqrt Λ * t))

/-- Nariai `𝔰𝔩(2, ℝ)` Killing vector field `κ_2 = -cos(x) ∂_t + √Λ sin(x) tanh(√Λ t) ∂_x`
(line 1041). -/
def nariaiKilling2 (Λ t x : ℝ) : ℝ × ℝ :=
  (-Real.cos x, Real.sqrt Λ * Real.sin x * Real.tanh (Real.sqrt Λ * t))

/-- Nariai `𝔰𝔩(2, ℝ)` Killing vector field `κ_3 = ∂_x` (line 1042). -/
def nariaiKilling3 (_Λ _t _x : ℝ) : ℝ × ℝ :=
  (0, 1)

/-- **Lie brackets of the Nariai `𝔰𝔩(2, ℝ)` Killing fields (Section 4.3, lines 1040–1046)**:
Computed directly via `coordLieBracket2D` (`deriv`), `[κ_1, κ_2] = Λ κ_3`, `[κ_2, κ_3] = -κ_1`,
and `[κ_3, κ_1] = -κ_2`. -/
theorem nariai_sl2_lie_brackets {Λ : ℝ} (hΛ : 0 < Λ) (t x : ℝ) :
    coordLieBracket2D (nariaiKilling1 Λ) (nariaiKilling2 Λ) t x =
        (Λ * (nariaiKilling3 Λ t x).1, Λ * (nariaiKilling3 Λ t x).2) ∧
      coordLieBracket2D (nariaiKilling2 Λ) (nariaiKilling3 Λ) t x =
        (-(nariaiKilling1 Λ t x).1, -(nariaiKilling1 Λ t x).2) ∧
      coordLieBracket2D (nariaiKilling3 Λ) (nariaiKilling1 Λ) t x =
        (-(nariaiKilling2 Λ t x).1, -(nariaiKilling2 Λ t x).2) := by
  let s := Real.sqrt Λ
  have hs2 : s ^ 2 = Λ := Real.sq_sqrt (le_of_lt hΛ)
  have hcosh_ne : Real.cosh (s * t) ≠ 0 := (Real.cosh_pos (s * t)).ne'
  have hdt_th : deriv (fun r ↦ Real.tanh (s * r)) t = s * (Real.cosh (s * t) ^ 2)⁻¹ := by
    have h1 : HasDerivAt (fun r ↦ Real.sinh (s * r) / Real.cosh (s * r))
        (((Real.cosh (s * t) * (s * 1)) * Real.cosh (s * t) -
          Real.sinh (s * t) * (Real.sinh (s * t) * (s * 1))) / Real.cosh (s * t) ^ 2) t :=
      ((Real.hasDerivAt_sinh (s * t)).comp t ((hasDerivAt_id t).const_mul s)).div
        ((Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id t).const_mul s)) hcosh_ne
    have hfun : (fun r ↦ Real.tanh (s * r)) = fun r ↦ Real.sinh (s * r) / Real.cosh (s * r) := by
      ext r; exact Real.tanh_eq_sinh_div_cosh _
    rw [hfun, h1.deriv]
    have hch : Real.cosh (s * t) ^ 2 - Real.sinh (s * t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    field_simp [hcosh_ne]
    linear_combination s * hch
  have hdiff_th : DifferentiableAt ℝ (fun r ↦ Real.tanh (s * r)) t := by
    have hfun : (fun r ↦ Real.tanh (s * r)) = fun r ↦ Real.sinh (s * r) / Real.cosh (s * r) := by
      ext r; exact Real.tanh_eq_sinh_div_cosh _
    rw [hfun]
    exact (((Real.hasDerivAt_sinh (s * t)).comp t ((hasDerivAt_id t).const_mul s)).div
      ((Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id t).const_mul s))
      hcosh_ne).differentiableAt
  have hk1_t_dt : deriv (fun r ↦ (nariaiKilling1 Λ r x).1) t = 0 := deriv_const t _
  have hk2_t_dt : deriv (fun r ↦ (nariaiKilling2 Λ r x).1) t = 0 := deriv_const t _
  have hk3_t_dt : deriv (fun r ↦ (nariaiKilling3 Λ r x).1) t = 0 := deriv_const t _
  have hk3_x_dt : deriv (fun r ↦ (nariaiKilling3 Λ r x).2) t = 0 := deriv_const t _
  have hk3_t_dx : deriv (fun y ↦ (nariaiKilling3 Λ t y).1) x = 0 := deriv_const x _
  have hk3_x_dx : deriv (fun y ↦ (nariaiKilling3 Λ t y).2) x = 0 := deriv_const x _
  have hk1_t_dx : deriv (fun y ↦ (nariaiKilling1 Λ t y).1) x = Real.cos x :=
    (Real.hasDerivAt_sin x).deriv
  have hk2_t_dx : deriv (fun y ↦ (nariaiKilling2 Λ t y).1) x = Real.sin x := by
    have h1 : HasDerivAt (fun y ↦ -Real.cos y) (- -Real.sin x) x :=
      (Real.hasDerivAt_cos x).neg
    have hfun : (fun y ↦ (nariaiKilling2 Λ t y).1) = fun y ↦ -Real.cos y := rfl
    rw [hfun, h1.deriv, neg_neg]
  have hk1_x_dt : deriv (fun r ↦ (nariaiKilling1 Λ r x).2) t =
      Λ * Real.cos x * (Real.cosh (s * t) ^ 2)⁻¹ := by
    change deriv (fun r ↦ (s * Real.cos x) * Real.tanh (s * r)) t = _
    rw [deriv_const_mul _ hdiff_th, hdt_th]
    calc s * Real.cos x * (s * (Real.cosh (s * t) ^ 2)⁻¹)
        = s ^ 2 * Real.cos x * (Real.cosh (s * t) ^ 2)⁻¹ := by ring
      _ = Λ * Real.cos x * (Real.cosh (s * t) ^ 2)⁻¹ := by rw [hs2]
  have hk2_x_dt : deriv (fun r ↦ (nariaiKilling2 Λ r x).2) t =
      Λ * Real.sin x * (Real.cosh (s * t) ^ 2)⁻¹ := by
    change deriv (fun r ↦ (s * Real.sin x) * Real.tanh (s * r)) t = _
    rw [deriv_const_mul _ hdiff_th, hdt_th]
    calc s * Real.sin x * (s * (Real.cosh (s * t) ^ 2)⁻¹)
        = s ^ 2 * Real.sin x * (Real.cosh (s * t) ^ 2)⁻¹ := by ring
      _ = Λ * Real.sin x * (Real.cosh (s * t) ^ 2)⁻¹ := by rw [hs2]
  have hk1_x_dx : deriv (fun y ↦ (nariaiKilling1 Λ t y).2) x =
      -s * Real.sin x * Real.tanh (s * t) := by
    have h1 : HasDerivAt (fun y ↦ s * Real.cos y * Real.tanh (s * t))
        ((s * -Real.sin x) * Real.tanh (s * t)) x :=
      (((Real.hasDerivAt_cos x).const_mul s).mul_const _)
    simp only [nariaiKilling1]; rw [h1.deriv]; ring
  have hk2_x_dx : deriv (fun y ↦ (nariaiKilling2 Λ t y).2) x =
      s * Real.cos x * Real.tanh (s * t) := by
    have h1 : HasDerivAt (fun y ↦ s * Real.sin y * Real.tanh (s * t))
        ((s * Real.cos x) * Real.tanh (s * t)) x :=
      (((Real.hasDerivAt_sin x).const_mul s).mul_const _)
    simp only [nariaiKilling2]; rw [h1.deriv]
  have hid : Real.tanh (s * t) ^ 2 + (Real.cosh (s * t) ^ 2)⁻¹ = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (s * t) ^ 2 - Real.sinh (s * t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    field_simp [hcosh_ne]
    linarith
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordLieBracket2D]
    rw [hk1_t_dt, hk2_t_dt, hk1_t_dx, hk2_t_dx, hk1_x_dt, hk2_x_dt, hk1_x_dx, hk2_x_dx]
    simp only [nariaiKilling1, nariaiKilling2, nariaiKilling3]
    ext
    · dsimp only; ring
    · dsimp only
      calc Real.sin x * (Λ * Real.sin x * (Real.cosh (s * t) ^ 2)⁻¹) +
              s * Real.cos x * Real.tanh (s * t) * (s * Real.cos x * Real.tanh (s * t)) -
              (-Real.cos x * (Λ * Real.cos x * (Real.cosh (s * t) ^ 2)⁻¹) +
                s * Real.sin x * Real.tanh (s * t) * (-s * Real.sin x * Real.tanh (s * t)))
          = Λ * (Real.sin x ^ 2 + Real.cos x ^ 2) * (Real.cosh (s * t) ^ 2)⁻¹ +
              s ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.tanh (s * t) ^ 2 := by ring
        _ = Λ * 1 * (Real.cosh (s * t) ^ 2)⁻¹ + Λ * 1 * Real.tanh (s * t) ^ 2 := by
              rw [htrig, hs2]
        _ = Λ * (Real.tanh (s * t) ^ 2 + (Real.cosh (s * t) ^ 2)⁻¹) := by ring
        _ = Λ * 1 := by rw [hid]
  · simp only [coordLieBracket2D]
    rw [hk2_t_dt, hk3_t_dt, hk2_t_dx, hk3_t_dx, hk2_x_dt, hk3_x_dt, hk2_x_dx, hk3_x_dx]
    simp only [nariaiKilling1, nariaiKilling2, nariaiKilling3]
    ext <;> dsimp only <;> ring
  · simp only [coordLieBracket2D]
    rw [hk3_t_dt, hk1_t_dt, hk3_t_dx, hk1_t_dx, hk3_x_dt, hk1_x_dt, hk3_x_dx, hk1_x_dx]
    simp only [nariaiKilling1, nariaiKilling2, nariaiKilling3]
    ext <;> dsimp only <;> ring

/-- Nariai `𝔰𝔩(2, ℝ)` Killing conserved quantity `C^{κ_1}` (Section 4.3, line 1052). -/
def nariaiKillingConserved1 (Λ t x vt vx : ℝ) : ℝ :=
  -Real.sin x * vt +
    (Real.cos x * Real.sinh (Real.sqrt Λ * t) * Real.cosh (Real.sqrt Λ * t) / Real.sqrt Λ) * vx

/-- Nariai `𝔰𝔩(2, ℝ)` Killing conserved quantity `C^{κ_2}` (line 1053). -/
def nariaiKillingConserved2 (Λ t x vt vx : ℝ) : ℝ :=
  Real.cos x * vt +
    (Real.sin x * Real.sinh (Real.sqrt Λ * t) * Real.cosh (Real.sqrt Λ * t) / Real.sqrt Λ) * vx

/-- Nariai `𝔰𝔩(2, ℝ)` Killing conserved quantity `C^{κ_3} = Λ⁻¹ cosh²(√Λ t) v^x` (line 1054). -/
def nariaiKillingConserved3 (Λ t vx : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt Λ * t) ^ 2 / Λ) * vx

/-- **Nariai quadratic Killing identity (Section 4.3, line 1058)**:
`(C^{κ_1} - √Λ cos(x) tanh(√Λ t) C^{κ_3})² + (C^{κ_2} - √Λ sin(x) tanh(√Λ t) C^{κ_3})² = (v^t)²`. -/
theorem nariai_killing_conserved_sq_identity {Λ : ℝ} (hΛ : 0 < Λ) (t x vt vx : ℝ) :
    (nariaiKillingConserved1 Λ t x vt vx -
        Real.sqrt Λ * Real.cos x * Real.tanh (Real.sqrt Λ * t) *
          nariaiKillingConserved3 Λ t vx) ^ 2 +
      (nariaiKillingConserved2 Λ t x vt vx -
        Real.sqrt Λ * Real.sin x * Real.tanh (Real.sqrt Λ * t) *
          nariaiKillingConserved3 Λ t vx) ^ 2 = vt ^ 2 := by
  have hs_ne : Real.sqrt Λ ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hs2 : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt (le_of_lt hΛ)
  have hcosh_ne : Real.cosh (Real.sqrt Λ * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hterm1 : nariaiKillingConserved1 Λ t x vt vx -
      Real.sqrt Λ * Real.cos x * Real.tanh (Real.sqrt Λ * t) *
        nariaiKillingConserved3 Λ t vx = -Real.sin x * vt := by
    simp only [nariaiKillingConserved1, nariaiKillingConserved3, Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hcosh_ne, hΛ.ne']
    rw [hs2]
    ring
  have hterm2 : nariaiKillingConserved2 Λ t x vt vx -
      Real.sqrt Λ * Real.sin x * Real.tanh (Real.sqrt Λ * t) *
        nariaiKillingConserved3 Λ t vx = Real.cos x * vt := by
    simp only [nariaiKillingConserved2, nariaiKillingConserved3, Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hcosh_ne, hΛ.ne']
    rw [hs2]
    ring
  rw [hterm1, hterm2]
  have htrig : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  calc (-Real.sin x * vt) ^ 2 + (Real.cos x * vt) ^ 2
      = (Real.sin x ^ 2 + Real.cos x ^ 2) * vt ^ 2 := by ring
    _ = 1 * vt ^ 2 := by rw [htrig]
    _ = vt ^ 2 := one_mul _

/-- Action of the Nariai complete lifts `κ^{\mathrm{ct}}_1, κ^{\mathrm{ct}}_2, κ^{\mathrm{ct}}_3`
(Section 4.3, lines 1068–1078) on `p = C^{κ_3}` (`κ^{\mathrm{ct}}_1(C^{κ_3}) = C^{κ_2}`,
`κ^{\mathrm{ct}}_2(C^{κ_3}) = -C^{κ_1}`, `κ^{\mathrm{ct}}_3(C^{κ_3}) = 0`) and invariance of the
`2D` de Sitter kinetic norm `-(v^t)² + Λ⁻¹ cosh²(√Λ t) (v^x)²` using actual `deriv` partial
derivatives. -/
theorem nariai_completeLift_action {Λ : ℝ} (hΛ : 0 < Λ) (t x vt vx : ℝ) :
    let s := Real.sqrt Λ
    let th := Real.tanh (s * t)
    let ch := Real.cosh (s * t)
    let k1_vt := vx * Real.cos x
    let k1_vx := s * (-vx * Real.sin x * th + s * Real.cos x * vt / ch ^ 2)
    let k2_vt := vx * Real.sin x
    let k2_vx := s * (vx * Real.cos x * th + s * Real.sin x * vt / ch ^ 2)
    let norm2D := fun r ut ux ↦ -ut ^ 2 + (Real.cosh (Real.sqrt Λ * r) ^ 2 / Λ) * ux ^ 2
    (Real.sin x * deriv (fun r ↦ nariaiKillingConserved3 Λ r vx) t +
        k1_vx * deriv (fun ux ↦ nariaiKillingConserved3 Λ t ux) vx =
      nariaiKillingConserved2 Λ t x vt vx) ∧
    (-Real.cos x * deriv (fun r ↦ nariaiKillingConserved3 Λ r vx) t +
        k2_vx * deriv (fun ux ↦ nariaiKillingConserved3 Λ t ux) vx =
      -nariaiKillingConserved1 Λ t x vt vx) ∧
    (Real.sin x * deriv (fun r ↦ norm2D r vt vx) t +
        k1_vt * deriv (fun ut ↦ norm2D t ut vx) vt +
        k1_vx * deriv (fun ux ↦ norm2D t vt ux) vx = 0) ∧
    (-Real.cos x * deriv (fun r ↦ norm2D r vt vx) t +
        k2_vt * deriv (fun ut ↦ norm2D t ut vx) vt +
        k2_vx * deriv (fun ux ↦ norm2D t vt ux) vx = 0) := by
  intro s th ch k1_vt k1_vx k2_vt k2_vx norm2D
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hs2 : s ^ 2 = Λ := Real.sq_sqrt (le_of_lt hΛ)
  have hch_ne : ch ≠ 0 := (Real.cosh_pos _).ne'
  have hch_der : HasDerivAt (fun r ↦ Real.cosh (s * r)) (Real.sinh (s * t) * (s * 1)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id t).const_mul s)
  have hch2_der : HasDerivAt (fun r ↦ Real.cosh (s * r) ^ 2)
      (2 * ch * (Real.sinh (s * t) * (s * 1))) t := by
    convert hch_der.pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; rfl
  have hdt_p : deriv (fun r ↦ nariaiKillingConserved3 Λ r vx) t =
      (2 * s * Real.sinh (s * t) * ch / Λ) * vx := by
    have h1 : HasDerivAt (fun r ↦ nariaiKillingConserved3 Λ r vx)
        (((2 * ch * (Real.sinh (s * t) * (s * 1))) / Λ) * vx) t := by
      unfold nariaiKillingConserved3
      exact ((hch2_der.div_const Λ).mul_const vx)
    rw [h1.deriv]; ring
  have hdvx_p : deriv (fun ux ↦ nariaiKillingConserved3 Λ t ux) vx = ch ^ 2 / Λ := by
    have h1 : HasDerivAt (fun ux ↦ nariaiKillingConserved3 Λ t ux) (ch ^ 2 / Λ * 1) vx := by
      unfold nariaiKillingConserved3
      exact (hasDerivAt_id vx).const_mul (ch ^ 2 / Λ)
    rw [h1.deriv]; ring
  have hdt_n : deriv (fun r ↦ norm2D r vt vx) t =
      (2 * s * Real.sinh (s * t) * ch / Λ) * vx ^ 2 := by
    have h1 : HasDerivAt (fun r ↦ norm2D r vt vx)
        (0 + ((2 * ch * (Real.sinh (s * t) * (s * 1))) / Λ) * vx ^ 2) t := by
      dsimp only [norm2D]
      exact (hasDerivAt_const t (-vt ^ 2)).add
        (((hch2_der.div_const Λ).mul_const (vx ^ 2)))
    rw [h1.deriv]; ring
  have hdvt_n : deriv (fun ut ↦ norm2D t ut vx) vt = -2 * vt := by
    have h1 : HasDerivAt (fun ut ↦ norm2D t ut vx) (-(2 * vt) + 0) vt := by
      dsimp only [norm2D]
      have hut : HasDerivAt (fun ut : ℝ ↦ ut ^ 2) (2 * vt) vt := by
        have hm : HasDerivAt (fun ut : ℝ ↦ ut * ut) (1 * vt + vt * 1) vt :=
          (hasDerivAt_id vt).mul (hasDerivAt_id vt)
        convert hm using 1
        · ext ut; ring
        · ring
      exact hut.neg.add (hasDerivAt_const vt _)
    rw [h1.deriv]; ring
  have hdvx_n : deriv (fun ux ↦ norm2D t vt ux) vx = 2 * ch ^ 2 / Λ * vx := by
    have h1 : HasDerivAt (fun ux ↦ norm2D t vt ux) (0 + (ch ^ 2 / Λ) * (2 * vx)) vx := by
      dsimp only [norm2D]
      have hux : HasDerivAt (fun ux : ℝ ↦ ux ^ 2) (2 * vx) vx := by
        have hm : HasDerivAt (fun ux : ℝ ↦ ux * ux) (1 * vx + vx * 1) vx :=
          (hasDerivAt_id vx).mul (hasDerivAt_id vx)
        convert hm using 1
        · ext ux; ring
        · ring
      exact (hasDerivAt_const vx (-vt ^ 2)).add (hux.const_mul (ch ^ 2 / Λ))
    rw [h1.deriv]; ring
  rw [hdt_p, hdvx_p, hdt_n, hdvt_n, hdvx_n]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [k1_vx, th, ch, s, nariaiKillingConserved2]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hch_ne, hΛ.ne']
    rw [hs2]
    ring
  · dsimp only [k2_vx, th, ch, s, nariaiKillingConserved1]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hch_ne, hΛ.ne']
    rw [hs2]
    ring
  · dsimp only [k1_vt, k1_vx, th, ch, s]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hch_ne, hΛ.ne']
    ring_nf
    rw [hs2]
    ring
  · dsimp only [k2_vt, k2_vx, th, ch, s]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hs_ne, hch_ne, hΛ.ne']
    ring_nf
    rw [hs2]
    ring

/-- Spherical angular momentum norm `ℓ = Λ⁻¹ √((v^θ)² + sin²θ (v^φ)²)` on Nariai and
Bertotti–Kasner (`R = Λ⁻¹/²`, so `R² = Λ⁻¹`, line 1083). -/
def deSitterSphereAngMom (Λ θ vθ vφ : ℝ) : ℝ :=
  Λ⁻¹ * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)

/-- Nariai mass-shell temporal velocity
`v^t = √(m² + Λ⁻¹ cosh²(√Λ t) (v^x)² + Λ⁻¹ ((v^θ)² + sin²θ (v^φ)²))` on `U^m M`. -/
def nariaiTimeVel (m Λ t θ vx vθ vφ : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + (Real.cosh (Real.sqrt Λ * t) ^ 2 / Λ) * vx ^ 2 +
    Λ⁻¹ * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2))

/-- Full Nariai geodesic spray `(L_m f)(t, x, θ, φ, vx, vθ, vφ)` on `U^m M` using actual `deriv`
partial derivatives (`L_m^{vx} = -2 √Λ tanh(√Λ t) v^t v^x`). -/
def nariaiGeodesicSprayOf (m Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t x θ φ vx vθ vφ : ℝ) : ℝ :=
  nariaiTimeVel m Λ t θ vx vθ vφ *
      (deriv (fun s ↦ f s x θ φ vx vθ vφ) t -
        2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * t) * vx *
          deriv (fun ux ↦ f t x θ φ ux vθ vφ) vx) +
    vx * deriv (fun y ↦ f t y θ φ vx vθ vφ) x +
    vθ * deriv (fun θ' ↦ f t x θ' φ vx vθ vφ) θ +
    vφ * deriv (fun φ' ↦ f t x θ φ' vx vθ vφ) φ +
    Real.sin θ * Real.cos θ * vφ ^ 2 * deriv (fun vθ' ↦ f t x θ φ vx vθ' vφ) vθ -
    2 * vθ * vφ * (Real.cos θ / Real.sin θ) * deriv (fun vφ' ↦ f t x θ φ vx vθ vφ') vφ

/-- Full Nariai vertical Laplacian `(Δ^{\mathrm{ver}}_m f)(t, x, θ, φ, vx, vθ, vφ)` on `U^m M`
(`h_{ab} = diag(Λ⁻¹ cosh²(√Λ t), Λ⁻¹, Λ⁻¹ sin²θ)`) using actual `deriv` partial derivatives. -/
def nariaiVerticalLaplacianOf (m Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t x θ φ vx vθ vφ : ℝ) : ℝ :=
  (Λ / Real.cosh (Real.sqrt Λ * t) ^ 2 + vx ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ w vθ vφ) u) vx +
    (Λ + vθ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ vx w vφ) u) vθ +
    (Λ / Real.sin θ ^ 2 + vφ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ vx vθ w) u) vφ +
    (2 * vx * vθ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ u w vφ) vθ) vx +
    (2 * vx * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ u vθ w) vφ) vx +
    (2 * vθ * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t x θ φ vx u w) vφ) vθ +
    (3 * vx / m ^ 2) * deriv (fun w ↦ f t x θ φ w vθ vφ) vx +
    (3 * vθ / m ^ 2) * deriv (fun w ↦ f t x θ φ vx w vφ) vθ +
    (3 * vφ / m ^ 2) * deriv (fun w ↦ f t x θ φ vx vθ w) vφ

/-- Full Nariai Fokker–Planck equation `L_m f = (σ² / 2) Δ^{\mathrm{ver}}_m f`. -/
def SatisfiesNariaiFokkerPlanckOf (m σ Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t x θ φ vx vθ vφ : ℝ), Real.sin θ ≠ 0 →
    nariaiGeodesicSprayOf m Λ f t x θ φ vx vθ vφ =
      (σ ^ 2 / 2) * nariaiVerticalLaplacianOf m Λ f t x θ φ vx vθ vφ

/-- Symmetry-reduced Nariai Fokker–Planck PDE in `(t, p, ℓ)` coordinates for
`(𝔰𝔩(2, ℝ) ⊕ 𝔰𝔬(3))`-reduced distributions `F(t, p, ℓ)` using actual `deriv` partial
derivatives (Section 4.3, lines 1087–1090). -/
def SatisfiesNariaiReducedFPOf (m σ Λ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t p l : ℝ), 0 < l →
    Real.sqrt (m ^ 2 + Λ * p ^ 2 / Real.cosh (Real.sqrt Λ * t) ^ 2 + Λ * l ^ 2) *
        deriv (fun s ↦ F s p l) t =
      (σ ^ 2 / 2) *
        ((1 / Λ + l ^ 2 / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F t p w) u) l +
          (1 / (Λ * l) + 3 * l / m ^ 2) * deriv (fun w ↦ F t p w) l +
          (Real.cosh (Real.sqrt Λ * t) ^ 2 / Λ + p ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ F t w l) u) p +
          (2 * l * p / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p +
          (3 * p / m ^ 2) * deriv (fun w ↦ F t w l) p)

private lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ (f y, g y)) (f', g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt.prodMk hg.hasFDerivAt using 1
  ext <;> simp

private lemma differentiable_partial_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (y : ℝ) :
    Differentiable ℝ (fun x ↦ deriv (fun y' ↦ G (x, y')) y) := by
  have heq : (fun x ↦ deriv (fun y' ↦ G (x, y')) y) =
      fun x ↦ fderiv ℝ G (x, y) ((0 : ℝ), (1 : ℝ)) := by
    ext x
    have h1 := (hG.differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_prodMk (hasDerivAt_const y x) (hasDerivAt_id y))
    exact h1.deriv
  rw [heq]
  exact (((hG.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
    (by decide)).comp (differentiable_id.prodMk (differentiable_const y))

/-- **Nariai symmetry reduction (Section 4.3, lines 1087–1090)**:
If an `(𝔰𝔩(2, ℝ) ⊕ 𝔰𝔬(3))`-reduced function `f(t, x, θ, φ, vx, vθ, vφ) = F(t, p, ℓ)` (`F` twice
continuously differentiable, `p = Λ⁻¹ cosh²(√Λ t) v^x`, `ℓ = Λ⁻¹ √((v^θ)² + sin²θ (v^φ)²)`)
solves the Nariai Fokker–Planck equation `SatisfiesNariaiFokkerPlanckOf m σ Λ f` (`Λ > 0`, `m > 0`),
then `F` solves the reduced `(t, p, ℓ)` PDE `SatisfiesNariaiReducedFPOf m σ Λ F`. -/
theorem nariai_symmetric_fp_reduction
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
    (hfp : SatisfiesNariaiFokkerPlanckOf m σ Λ
      (fun t _ θ _ vx vθ vφ ↦
        F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ vθ vφ))) :
    SatisfiesNariaiReducedFPOf m σ Λ F := by
  intro t p l hl_pos
  have hm_ne : m ≠ 0 := hm.ne'
  have hΛ_ne : Λ ≠ 0 := hΛ.ne'
  let s := Real.sqrt Λ
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hs2 : s ^ 2 = Λ := Real.sq_sqrt (le_of_lt hΛ)
  let ch := Real.cosh (s * t)
  have hch_ne : ch ≠ 0 := (Real.cosh_pos _).ne'
  let θ : ℝ := Real.pi / 2
  have hsin_θ : Real.sin θ = 1 := Real.sin_pi_div_two
  have hcos_θ : Real.cos θ = 0 := Real.cos_pi_div_two
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin_θ]; exact one_ne_zero
  let vx : ℝ := Λ * p / ch ^ 2
  let vθ : ℝ := Λ * l
  let vφ : ℝ := 0
  have hvθ_pos : 0 < vθ := mul_pos hΛ hl_pos
  have hp_eq : nariaiKillingConserved3 Λ t vx = p := by
    simp only [nariaiKillingConserved3, vx, ch, s]
    field_simp [hΛ_ne, hch_ne]
  have hl_eq : deSitterSphereAngMom Λ θ vθ vφ = l := by
    simp only [deSitterSphereAngMom, vθ, vφ, hsin_θ]
    norm_num
    rw [Real.sqrt_sq hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hΛ_ne]
  have hF_l : ∀ r p' : ℝ, ContDiff ℝ 2 (fun l' ↦ F r p' l') := fun r p' ↦
    hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hF_p : ∀ r l' : ℝ, ContDiff ℝ 2 (fun p' ↦ F r p' l') := fun r l' ↦
    hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hF_t_p : ∀ l' : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ F q.1 q.2 l') := fun l' ↦
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hF_p_l : ∀ r : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ F r q.1 q.2) := fun r ↦
    hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hdt :
      deriv (fun r ↦ F r (nariaiKillingConserved3 Λ r vx) (deSitterSphereAngMom Λ θ vθ vφ)) t =
        deriv (fun r ↦ F r p l) t +
          (2 * s * Real.sinh (s * t) * ch / Λ * vx) * deriv (fun p' ↦ F t p' l) p := by
    rw [hl_eq]
    have hp_der : HasDerivAt (fun r ↦ nariaiKillingConserved3 Λ r vx)
        (2 * s * Real.sinh (s * t) * ch / Λ * vx) t := by
      have hch_der : HasDerivAt (fun r ↦ Real.cosh (s * r)) (Real.sinh (s * t) * (s * 1)) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cosh (s * t)).comp t ((hasDerivAt_id t).const_mul s)
      have hch2_der : HasDerivAt (fun r ↦ Real.cosh (s * r) ^ 2)
          (2 * ch * (Real.sinh (s * t) * (s * 1))) t := by
        convert hch_der.pow 2 using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; rfl
      have h1 : HasDerivAt (fun r ↦ nariaiKillingConserved3 Λ r vx)
          (((2 * ch * (Real.sinh (s * t) * (s * 1))) / Λ) * vx) t := by
        unfold nariaiKillingConserved3
        exact ((hch2_der.div_const Λ).mul_const vx)
      convert h1 using 1; ring
    have hF_diff := ((hF_t_p l).differentiable (by decide) (t, p)).hasFDerivAt
    have hF_diff0 := ((hF_t_p l).differentiable (by decide)
      (t, nariaiKillingConserved3 Λ t vx)).hasFDerivAt
    have hcomp := hF_diff0.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) hp_der)
    rw [hp_eq] at hcomp
    have hcomp_d : deriv (fun r ↦ F r (nariaiKillingConserved3 Λ r vx) l) t =
        (fderiv ℝ (fun q ↦ F q.1 q.2 l) (t, p)) (1, 2 * s * Real.sinh (s * t) * ch / Λ * vx) := by
      simpa [Function.comp_def] using hcomp.deriv
    have h1 :=
      hF_diff.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t p))
    have h2 :=
      hF_diff.comp_hasDerivAt p (hasDerivAt_prodMk (hasDerivAt_const p t) (hasDerivAt_id p))
    have hsplit : ((1 : ℝ), 2 * s * Real.sinh (s * t) * ch / Λ * vx) =
        (1, (0 : ℝ)) + (2 * s * Real.sinh (s * t) * ch / Λ * vx) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hcomp_d, hsplit, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
    dsimp only [Function.comp_def, id_eq]
  have hdx : deriv (fun _ : ℝ ↦ F t (nariaiKillingConserved3 Λ t vx)
      (deSitterSphereAngMom Λ θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdφ : deriv (fun _ : ℝ ↦ F t (nariaiKillingConserved3 Λ t vx)
      (deSitterSphereAngMom Λ θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdθ : deriv (fun θ' ↦ F t (nariaiKillingConserved3 Λ t vx)
      (deSitterSphereAngMom Λ θ' vθ vφ)) θ = 0 := by
    rw [hp_eq]
    have hconst : (fun θ' ↦ deSitterSphereAngMom Λ θ' vθ vφ) = fun _ ↦ Λ⁻¹ * vθ := by
      ext θ'; simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hvθ_pos.le]
    have hL : HasDerivAt (fun θ' ↦ deSitterSphereAngMom Λ θ' vθ vφ) 0 θ := by
      rw [hconst]; exact hasDerivAt_const θ _
    have hcomp := ((hF_l t p).differentiable (by decide)
      (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp θ hL
    have hcd : deriv (fun θ' ↦ F t p (deSitterSphereAngMom Λ θ' vθ vφ)) θ =
        deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ vφ) * 0 := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hdvx :
      deriv (fun ux ↦ F t (nariaiKillingConserved3 Λ t ux) (deSitterSphereAngMom Λ θ vθ vφ)) vx =
        (ch ^ 2 / Λ) * deriv (fun p' ↦ F t p' l) p := by
    rw [hl_eq]
    have hp_der : HasDerivAt (fun ux ↦ nariaiKillingConserved3 Λ t ux) (ch ^ 2 / Λ) vx := by
      simpa [nariaiKillingConserved3, ch, s] using (hasDerivAt_id vx).const_mul (ch ^ 2 / Λ)
    have hcomp := ((hF_p t l).differentiable (by decide)
      (nariaiKillingConserved3 Λ t vx)).hasDerivAt.comp vx hp_der
    rw [hp_eq] at hcomp
    have hcd : deriv (fun ux ↦ F t (nariaiKillingConserved3 Λ t ux) l) vx =
        deriv (fun p' ↦ F t p' l) p * (ch ^ 2 / Λ) := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hd2vx :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t w)
          (deSitterSphereAngMom Λ θ vθ vφ)) u) vx =
        (ch ^ 4 / Λ ^ 2) * deriv (fun u ↦ deriv (fun p' ↦ F t p' l) u) p := by
    rw [hl_eq]
    have hcongr : (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t w) l) u) =
        fun u ↦ (ch ^ 2 / Λ) * deriv (fun p' ↦ F t p' l) (nariaiKillingConserved3 Λ t u) := by
      ext u
      have hp_der : HasDerivAt (fun w ↦ nariaiKillingConserved3 Λ t w) (ch ^ 2 / Λ) u := by
        simpa [nariaiKillingConserved3, ch, s] using (hasDerivAt_id u).const_mul (ch ^ 2 / Λ)
      have hcomp := ((hF_p t l).differentiable (by decide)
        (nariaiKillingConserved3 Λ t u)).hasDerivAt.comp u hp_der
      have hcd : deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t w) l) u =
          deriv (fun p' ↦ F t p' l) (nariaiKillingConserved3 Λ t u) * (ch ^ 2 / Λ) := by
        simpa [Function.comp_def] using hcomp.deriv
      rw [hcd]; ring
    rw [hcongr]
    have hdF_diff := ((hF_p t l).deriv' (n := 1)).differentiable (by decide)
    have hp_der : HasDerivAt (fun u ↦ nariaiKillingConserved3 Λ t u) (ch ^ 2 / Λ) vx := by
      simpa [nariaiKillingConserved3, ch, s] using (hasDerivAt_id vx).const_mul (ch ^ 2 / Λ)
    have hcomp := ((hdF_diff (nariaiKillingConserved3 Λ t vx)).hasDerivAt.comp
      vx hp_der).const_mul (ch ^ 2 / Λ)
    rw [hp_eq] at hcomp
    have hcd :
        deriv (fun u ↦ (ch ^ 2 / Λ) *
            deriv (fun p' ↦ F t p' l) (nariaiKillingConserved3 Λ t u)) vx =
          (ch ^ 2 / Λ) * (deriv (deriv fun p' ↦ F t p' l) p * (ch ^ 2 / Λ)) := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hdvθ : ∀ u : ℝ, 0 < u →
      deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx) (deSitterSphereAngMom Λ θ w vφ)) u =
        Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u) := by
    intro u hu
    rw [hp_eq]
    have hL : (fun w ↦ deSitterSphereAngMom Λ θ w vφ) =ᶠ[𝓝 u] fun w ↦ Λ⁻¹ * w := by
      filter_upwards [lt_mem_nhds hu] with w hw
      simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hw.le]
    have hcongr : (fun w ↦ F t p (deSitterSphereAngMom Λ θ w vφ)) =ᶠ[𝓝 u]
        fun w ↦ F t p (Λ⁻¹ * w) := hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
    rw [hcongr.deriv_eq]
    have h1 := ((hF_l t p).differentiable (by decide) (Λ⁻¹ * u)).hasDerivAt.comp
      u ((hasDerivAt_id u).const_mul Λ⁻¹)
    simpa [Function.comp_def, mul_comm] using h1.deriv
  have hd2vθ :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
          (deSitterSphereAngMom Λ θ w vφ)) u) vθ =
        (Λ⁻¹) ^ 2 * deriv (fun u ↦ deriv (fun l' ↦ F t p l') u) l := by
    have hcongr : (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
          (deSitterSphereAngMom Λ θ w vφ)) u) =ᶠ[𝓝 vθ]
        fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u) := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      exact hdvθ u hu
    rw [hcongr.deriv_eq]
    have hdF_diff := ((hF_l t p).deriv' (n := 1)).differentiable (by decide)
    have h1 := ((hdF_diff (Λ⁻¹ * vθ)).hasDerivAt.comp
      vθ ((hasDerivAt_id vθ).const_mul Λ⁻¹)).const_mul Λ⁻¹
    have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
    have h1d : deriv (fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u)) vθ =
        Λ⁻¹ * (deriv (deriv fun l' ↦ F t p l') (Λ⁻¹ * vθ) * (Λ⁻¹ * 1)) := by
      simpa [Function.comp_def] using h1.deriv
    rw [h1d, hlv]; ring
  have hdvφ :
      deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
        (deSitterSphereAngMom Λ θ vθ w)) vφ = 0 := by
    rw [hp_eq]
    have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
    have hsq0 : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
      have hadd :
          HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
            (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
        (hasDerivAt_const vφ (vθ ^ 2)).add
          (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
      convert hadd using 1; simp [vφ]
    have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w) 0 vφ := by
      simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
    have hcomp := ((hF_l t p).differentiable (by decide)
      (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
    simpa [Function.comp_def] using hcomp.deriv
  have hd2vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
          (deSitterSphereAngMom Λ θ vθ w)) u) vφ =
        (Λ⁻¹ ^ 2 / l) * deriv (fun l' ↦ F t p l') l := by
    rw [hp_eq]
    have hcongr : (fun u ↦ deriv (fun w ↦ F t p (deSitterSphereAngMom Λ θ vθ w)) u) =
        fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u) *
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) := by
      ext u
      have hpos : vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 ≠ 0 := by
        have : 0 < vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 := by positivity
        exact this.ne'
      have hsq : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
          (Real.sin θ ^ 2 * (2 * u)) u := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * u ^ (2 - 1) * 1)) u :=
          (hasDerivAt_const u (vθ ^ 2)).add (((hasDerivAt_id u).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp
      have hL : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w)
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) u := by
        unfold deSitterSphereAngMom
        have h1 := ((Real.hasDerivAt_sqrt hpos).comp u hsq).div_const Λ
        have hsqrt_ne : Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (by positivity)
        convert h1 using 1
        · ext w; dsimp only [Function.comp_def]; ring
        · field_simp [hsqrt_ne]
      have hcomp := ((hF_l t p).differentiable (by decide)
        (deSitterSphereAngMom Λ θ vθ u)).hasDerivAt.comp u hL
      exact hcomp.deriv
    rw [hcongr]
    have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
    have hsq0 : HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) 0 vφ := by
      have hadd :
          HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)
            (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
        (hasDerivAt_const vφ (vθ ^ 2)).add
          (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
      convert hadd using 1; simp [vφ]
    have hL0 : HasDerivAt (fun u ↦ deSitterSphereAngMom Λ θ vθ u) 0 vφ := by
      simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
    have hdF_diff := ((hF_l t p).deriv' (n := 1)).differentiable (by decide)
    have hfac1 : HasDerivAt
        (fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u)) 0 vφ := by
      simpa [Function.comp_def] using
        (hdF_diff (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
    have hdenom : HasDerivAt (fun u ↦ Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)) 0 vφ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp vφ hsq0
    have hquot : HasDerivAt
        (fun u ↦ Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))
        ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2) vφ :=
      ((hasDerivAt_id vφ).const_mul (Real.sin θ ^ 2)).div hdenom
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have hfac2 : HasDerivAt
        (fun u ↦ Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))
        (Λ⁻¹ * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) vφ :=
      hquot.const_mul Λ⁻¹
    have hprod := hfac1.mul hfac2
    have hprodd :
        deriv (fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u) *
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))) vφ =
        0 * (Λ⁻¹ * (Real.sin θ ^ 2 * vφ / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2))) +
          deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ vφ) *
            (Λ⁻¹ * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
                Real.sin θ ^ 2 * vφ * 0) /
              Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) := by
      simpa [Pi.mul_def] using hprod.deriv
    rw [hprodd, hl_eq]
    simp only [vφ, hsin_θ, sq, zero_mul, add_zero, sub_zero, mul_zero, zero_add,
      Real.sqrt_mul_self hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hΛ_ne, hl_pos.ne']
  have hdvx_vθ :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
          (deSitterSphereAngMom Λ θ w vφ)) vθ) vx =
        (ch ^ 2 / Λ) * Λ⁻¹ * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
            (deSitterSphereAngMom Λ θ w vφ)) vθ) =
          fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t (nariaiKillingConserved3 Λ t u) l') l := by
      ext u
      have hL : (fun w ↦ deSitterSphereAngMom Λ θ w vφ) =ᶠ[𝓝 vθ] fun w ↦ Λ⁻¹ * w := by
        filter_upwards [lt_mem_nhds hvθ_pos] with w hw
        simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hw.le]
      have hcongr' :
          (fun w ↦ F t (nariaiKillingConserved3 Λ t u) (deSitterSphereAngMom Λ θ w vφ)) =ᶠ[𝓝 vθ]
            fun w ↦ F t (nariaiKillingConserved3 Λ t u) (Λ⁻¹ * w) :=
        hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
      rw [hcongr'.deriv_eq]
      have h1 := ((hF_l t (nariaiKillingConserved3 Λ t u)).differentiable (by decide)
        (Λ⁻¹ * vθ)).hasDerivAt.comp vθ ((hasDerivAt_id vθ).const_mul Λ⁻¹)
      have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
      have h1d : deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u) (Λ⁻¹ * w)) vθ =
          deriv (fun l' ↦ F t (nariaiKillingConserved3 Λ t u) l') (Λ⁻¹ * vθ) * (Λ⁻¹ * 1) := by
        simpa [Function.comp_def] using h1.deriv
      rw [h1d, hlv]; ring
    have hdF_diff := differentiable_partial_snd (hF_p_l t) l
    have hp_der : HasDerivAt (fun u ↦ nariaiKillingConserved3 Λ t u) (ch ^ 2 / Λ) vx := by
      simpa [nariaiKillingConserved3, ch, s] using (hasDerivAt_id vx).const_mul (ch ^ 2 / Λ)
    have hcomp := (hdF_diff (nariaiKillingConserved3 Λ t vx)).hasDerivAt.comp vx hp_der
    rw [hp_eq] at hcomp
    have hcd : deriv (fun u ↦ deriv (fun l' ↦ F t (nariaiKillingConserved3 Λ t u) l') l) vx =
        deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p * (ch ^ 2 / Λ) := by
      simpa [Function.comp_def] using hcomp.deriv
    have hdiff_c : DifferentiableAt ℝ
        (fun u ↦ deriv (fun l' ↦ F t (nariaiKillingConserved3 Λ t u) l') l) vx :=
      hcomp.differentiableAt
    rw [hcongr, deriv_const_mul _ hdiff_c, hcd]; ring
  have hdvx_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
          (deSitterSphereAngMom Λ θ vθ w)) vφ) vx = 0 := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t u)
            (deSitterSphereAngMom Λ θ vθ w)) vφ) = fun _ ↦ 0 := by
      ext u
      have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
      have hsq0 : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
          (hasDerivAt_const vφ (vθ ^ 2)).add
            (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp [vφ]
      have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w) 0 vφ := by
        simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
      have hcomp :=
        ((hF_l t (nariaiKillingConserved3 Λ t u)).differentiable (by decide)
          (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr, deriv_const]
  have hdvθ_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (nariaiKillingConserved3 Λ t vx)
          (deSitterSphereAngMom Λ θ u w)) vφ) vθ = 0 := by
    rw [hp_eq]
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t p (deSitterSphereAngMom Λ θ u w)) vφ) =ᶠ[𝓝 vθ] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      have hpos0 : u ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hu.ne']
      have hsq0 : HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
        have hadd :
            HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
          (hasDerivAt_const vφ (u ^ 2)).add
            (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp [vφ]
      have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ u w) 0 vφ := by
        simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
      have hcomp := ((hF_l t p).differentiable (by decide)
        (deSitterSphereAngMom Λ θ u vφ)).hasDerivAt.comp vφ hL0
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr.deriv_eq, deriv_const]
  have hpe := hfp t 0 θ 0 vx vθ vφ hsin_ne
  simp only [nariaiGeodesicSprayOf, nariaiVerticalLaplacianOf,
    hdt, hdx, hdθ, hdvx, hd2vx, hdvθ vθ hvθ_pos, hd2vθ, hdvφ, hd2vφ,
    hdvx_vθ, hdvx_vφ, hdvθ_vφ] at hpe
  have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
  rw [hlv] at hpe
  have hvt_eq : nariaiTimeVel m Λ t θ vx vθ vφ =
      Real.sqrt (m ^ 2 + Λ * p ^ 2 / Real.cosh (Real.sqrt Λ * t) ^ 2 + Λ * l ^ 2) := by
    simp only [nariaiTimeVel, vx, vθ, vφ, hsin_θ, ch, s]
    congr 1
    field_simp [hΛ_ne, hch_ne]
    ring
  rw [hvt_eq] at hpe
  have hdrift_cancel :
      deriv (fun r ↦ F r p l) t +
          2 * s * Real.sinh (s * t) * ch / Λ * vx * deriv (fun p' ↦ F t p' l) p -
        2 * Real.sqrt Λ * Real.tanh (Real.sqrt Λ * t) * vx *
          (ch ^ 2 / Λ * deriv (fun p' ↦ F t p' l) p) =
      deriv (fun r ↦ F r p l) t := by
    dsimp only [s, ch]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hΛ_ne, hch_ne]
    ring
  rw [hdrift_cancel] at hpe
  simp only [vφ, hsin_θ, hcos_θ] at hpe
  dsimp only [vx, vθ, ch, s] at hpe
  convert hpe using 1 <;>
    · field_simp [hΛ_ne, hm_ne, hl_pos.ne', hch_ne]
      ring

end NariaiSpacetime

/-! ### 2. Spherically Symmetric Vertical Laplacian & Bertotti–Kasner Spacetime (Section 4.3) -/

section SphericalAndBertottiKasner

/-- Vertical Laplacian `Δ^{\mathrm{ver}}_m` acting on rotationally invariant functions
`F(t, r, v^r, ℓ)` for any spherically symmetric metric
`ds² = g_{tt}(t, r) dt² + g_{rr}(t, r) dr² + R²(t, r) (dθ² + sin²θ dφ²)` (Remark, line 1099). -/
def sphericalRotationalVerticalLaplacian (m g_rr R vr l : ℝ)
    (dlF dvrF d2lF d2vrF dlvrF : ℝ) : ℝ :=
  (R ^ 2 + l ^ 2 / m ^ 2) * d2lF +
    (R ^ 2 / l + 3 * l / m ^ 2) * dlF +
    (1 / g_rr + vr ^ 2 / m ^ 2) * d2vrF +
    (2 * l * vr / m ^ 2) * dlvrF +
    (3 * vr / m ^ 2) * dvrF

/-- Specializing `sphericalRotationalVerticalLaplacian` to `R = r` and `g_{rr} = (1 - r_s / r)⁻¹`
recovers the right-hand side of the exterior Schwarzschild reduced Fokker–Planck equation
`\label{SchReducido}` (line 1102). -/
theorem sphericalRotationalVerticalLaplacian_schwarzschild
    (m r_s r vr l dlF dvrF d2lF d2vrF dlvrF : ℝ) (hr : r ≠ 0) (hrs : r - r_s ≠ 0) :
    sphericalRotationalVerticalLaplacian m ((1 - r_s / r)⁻¹) r vr l dlF dvrF d2lF d2vrF dlvrF =
      (r ^ 2 + l ^ 2 / m ^ 2) * d2lF +
        (r ^ 2 / l + 3 * l / m ^ 2) * dlF +
        (1 - r_s / r + vr ^ 2 / m ^ 2) * d2vrF +
        (2 * l * vr / m ^ 2) * dlvrF +
        (3 * vr / m ^ 2) * dvrF := by
  have hgrr : ((1 - r_s / r)⁻¹)⁻¹ = (r - r_s) / r := by
    rw [inv_inv, one_sub_div hr]
  have hgrr' : 1 - r_s / r = (r - r_s) / r := one_sub_div hr
  have hnonzero : (r - r_s) / r ≠ 0 := div_ne_zero hrs hr
  simp only [sphericalRotationalVerticalLaplacian, one_div]
  rw [hgrr, hgrr']

/-- Bertotti–Kasner `𝔰𝔩(2, ℝ)` Killing vector field `X_1 = ∂_r` (Section 4.3, line 1110). -/
def bertottiKasnerKilling1 (_Λ _t _r : ℝ) : ℝ × ℝ :=
  (0, 1)

/-- Bertotti–Kasner `𝔰𝔩(2, ℝ)` Killing vector field `X_2 = -Λ⁻¹/² ∂_t + r ∂_r` (line 1111). -/
def bertottiKasnerKilling2 (Λ _t r : ℝ) : ℝ × ℝ :=
  (-(Real.sqrt Λ)⁻¹, r)

/-- Bertotti–Kasner `𝔰𝔩(2, ℝ)` Killing vector field
`X_3 = -2√Λ r ∂_t + (e^{-2√Λ t} + Λ r²) ∂_r` (line 1112). -/
def bertottiKasnerKilling3 (Λ t r : ℝ) : ℝ × ℝ :=
  (-2 * Real.sqrt Λ * r, Real.exp (-2 * Real.sqrt Λ * t) + Λ * r ^ 2)

/-- **Lie brackets of the Bertotti–Kasner `𝔰𝔩(2, ℝ)` Killing fields
(Section 4.3, lines 1110–1112)**:
Computed directly via `coordLieBracket2D` (`deriv`), `[X_1, X_2] = X_1`, `[X_2, X_3] = X_3`,
and `[X_1, X_3] = 2 Λ X_2`. -/
theorem bertottiKasner_sl2_lie_brackets {Λ : ℝ} (hΛ : 0 < Λ) (t r : ℝ) :
    coordLieBracket2D (bertottiKasnerKilling1 Λ) (bertottiKasnerKilling2 Λ) t r =
        bertottiKasnerKilling1 Λ t r ∧
      coordLieBracket2D (bertottiKasnerKilling2 Λ) (bertottiKasnerKilling3 Λ) t r =
        bertottiKasnerKilling3 Λ t r ∧
      coordLieBracket2D (bertottiKasnerKilling1 Λ) (bertottiKasnerKilling3 Λ) t r =
        (2 * Λ * (bertottiKasnerKilling2 Λ t r).1, 2 * Λ * (bertottiKasnerKilling2 Λ t r).2) := by
  let s := Real.sqrt Λ
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hΛ).ne'
  have hs2 : s ^ 2 = Λ := Real.sq_sqrt (le_of_lt hΛ)
  have hx1_t_dt : deriv (fun u ↦ (bertottiKasnerKilling1 Λ u r).1) t = 0 := deriv_const t _
  have hx1_r_dt : deriv (fun u ↦ (bertottiKasnerKilling1 Λ u r).2) t = 0 := deriv_const t _
  have hx1_t_dr : deriv (fun y ↦ (bertottiKasnerKilling1 Λ t y).1) r = 0 := deriv_const r _
  have hx1_r_dr : deriv (fun y ↦ (bertottiKasnerKilling1 Λ t y).2) r = 0 := deriv_const r _
  have hx2_t_dt : deriv (fun u ↦ (bertottiKasnerKilling2 Λ u r).1) t = 0 := deriv_const t _
  have hx2_r_dt : deriv (fun u ↦ (bertottiKasnerKilling2 Λ u r).2) t = 0 := deriv_const t _
  have hx2_t_dr : deriv (fun y ↦ (bertottiKasnerKilling2 Λ t y).1) r = 0 := deriv_const r _
  have hx2_r_dr : deriv (fun y ↦ (bertottiKasnerKilling2 Λ t y).2) r = 1 := deriv_id r
  have hx3_t_dt : deriv (fun u ↦ (bertottiKasnerKilling3 Λ u r).1) t = 0 := deriv_const t _
  have hx3_t_dr : deriv (fun y ↦ (bertottiKasnerKilling3 Λ t y).1) r = -2 * s := by
    have h1 : HasDerivAt (fun y ↦ -2 * s * y) (-2 * s * 1) r :=
      (hasDerivAt_id r).const_mul (-2 * s)
    simp only [bertottiKasnerKilling3]; rw [h1.deriv]; ring
  have hx3_r_dt : deriv (fun u ↦ (bertottiKasnerKilling3 Λ u r).2) t =
      -2 * s * Real.exp (-2 * s * t) := by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * s * u))
        (Real.exp (-2 * s * t) * (-2 * s * 1)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-2 * s * t)).comp t ((hasDerivAt_id t).const_mul (-2 * s))
    have h1 : HasDerivAt (fun u ↦ Real.exp (-2 * s * u) + Λ * r ^ 2)
        (Real.exp (-2 * s * t) * (-2 * s * 1) + 0) t :=
      hexp.add (hasDerivAt_const t (Λ * r ^ 2))
    simp only [bertottiKasnerKilling3]; rw [h1.deriv]; ring
  have hx3_r_dr : deriv (fun y ↦ (bertottiKasnerKilling3 Λ t y).2) r = 2 * Λ * r := by
    have h1 : HasDerivAt (fun y ↦ Real.exp (-2 * s * t) + Λ * y ^ 2)
        (0 + Λ * (2 * r)) r := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * r) r := by
        have hm : HasDerivAt (fun y : ℝ ↦ y * y) (1 * r + r * 1) r :=
          (hasDerivAt_id r).mul (hasDerivAt_id r)
        convert hm using 1
        · ext y; ring
        · ring
      exact (hasDerivAt_const r (Real.exp (-2 * s * t))).add (hsq.const_mul Λ)
    simp only [bertottiKasnerKilling3]; rw [h1.deriv]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordLieBracket2D]
    rw [hx1_t_dt, hx1_r_dt, hx1_t_dr, hx1_r_dr, hx2_t_dt, hx2_r_dt, hx2_t_dr, hx2_r_dr]
    simp only [bertottiKasnerKilling1, bertottiKasnerKilling2]
    ext <;> dsimp only <;> ring
  · simp only [coordLieBracket2D]
    rw [hx2_t_dt, hx2_r_dt, hx2_t_dr, hx2_r_dr, hx3_t_dt, hx3_r_dt, hx3_t_dr, hx3_r_dr]
    simp only [bertottiKasnerKilling2, bertottiKasnerKilling3]
    ext
    · dsimp only [s]; ring
    · dsimp only [s]
      rw [← hs2]
      field_simp [hs_ne]
      ring
  · simp only [coordLieBracket2D]
    rw [hx1_t_dt, hx1_r_dt, hx1_t_dr, hx1_r_dr, hx3_t_dt, hx3_r_dt, hx3_t_dr, hx3_r_dr]
    simp only [bertottiKasnerKilling1, bertottiKasnerKilling2, bertottiKasnerKilling3]
    ext
    · dsimp only
      have hLHS : 0 * 0 + 1 * (-2 * s) -
          (-2 * Real.sqrt Λ * r * 0 + (Real.exp (-2 * Real.sqrt Λ * t) + Λ * r ^ 2) * 0) =
            -2 * s := by ring
      rw [hLHS]
      change -2 * s = 2 * Λ * -s⁻¹
      field_simp [hs_ne]
      rw [hs2]
    · dsimp only; ring

/-- Bertotti–Kasner momentum coordinate `p = e^{2√Λ t} v^r` (Section 4.3, line 1121). -/
def bertottiKasnerMomentum (Λ t vr : ℝ) : ℝ :=
  Real.exp (2 * Real.sqrt Λ * t) * vr

/-- Bertotti–Kasner mass-shell temporal velocity
`v^t = √(m² + e^{2√Λ t} (v^r)² + Λ⁻¹ ((v^θ)² + sin²θ (v^φ)²))` on `U^m M_{BK}`. -/
def bertottiKasnerTimeVel (m Λ t θ vr vθ vφ : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + Real.exp (2 * Real.sqrt Λ * t) * vr ^ 2 +
    Λ⁻¹ * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2))

/-- Full Bertotti–Kasner geodesic spray `(L_m f)(t, r, θ, φ, vr, vθ, vφ)` on `U^m M_{BK}`
(`L_m^{vr} = -2√Λ v^t v^r`) using actual `deriv` partial derivatives. -/
def bertottiKasnerGeodesicSprayOf (m Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r θ φ vr vθ vφ : ℝ) : ℝ :=
  bertottiKasnerTimeVel m Λ t θ vr vθ vφ *
      (deriv (fun u ↦ f u r θ φ vr vθ vφ) t -
        2 * Real.sqrt Λ * vr * deriv (fun ur ↦ f t r θ φ ur vθ vφ) vr) +
    vr * deriv (fun r' ↦ f t r' θ φ vr vθ vφ) r +
    vθ * deriv (fun θ' ↦ f t r θ' φ vr vθ vφ) θ +
    vφ * deriv (fun φ' ↦ f t r θ φ' vr vθ vφ) φ +
    Real.sin θ * Real.cos θ * vφ ^ 2 * deriv (fun vθ' ↦ f t r θ φ vr vθ' vφ) vθ -
    2 * vθ * vφ * (Real.cos θ / Real.sin θ) * deriv (fun vφ' ↦ f t r θ φ vr vθ vφ') vφ

/-- Full Bertotti–Kasner vertical Laplacian `(Δ^{\mathrm{ver}}_m f)(t, r, θ, φ, vr, vθ, vφ)` on
`U^m M_{BK}` (`h_{ab} = diag(e^{2√Λ t}, Λ⁻¹, Λ⁻¹ sin²θ)`) using actual `deriv` partial
derivatives. -/
def bertottiKasnerVerticalLaplacianOf (m Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r θ φ vr vθ vφ : ℝ) : ℝ :=
  (Real.exp (-2 * Real.sqrt Λ * t) + vr ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ w vθ vφ) u) vr +
    (Λ + vθ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr w vφ) u) vθ +
    (Λ / Real.sin θ ^ 2 + vφ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr vθ w) u) vφ +
    (2 * vr * vθ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ u w vφ) vθ) vr +
    (2 * vr * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ u vθ w) vφ) vr +
    (2 * vθ * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr u w) vφ) vθ +
    (3 * vr / m ^ 2) * deriv (fun w ↦ f t r θ φ w vθ vφ) vr +
    (3 * vθ / m ^ 2) * deriv (fun w ↦ f t r θ φ vr w vφ) vθ +
    (3 * vφ / m ^ 2) * deriv (fun w ↦ f t r θ φ vr vθ w) vφ

/-- Full Bertotti–Kasner Fokker–Planck equation `L_m f = (σ² / 2) Δ^{\mathrm{ver}}_m f`. -/
def SatisfiesBertottiKasnerFokkerPlanckOf (m σ Λ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t r θ φ vr vθ vφ : ℝ), Real.sin θ ≠ 0 →
    bertottiKasnerGeodesicSprayOf m Λ f t r θ φ vr vθ vφ =
      (σ ^ 2 / 2) * bertottiKasnerVerticalLaplacianOf m Λ f t r θ φ vr vθ vφ

/-- Symmetry-reduced Bertotti–Kasner Fokker–Planck PDE `\label{BKreduced}` in `(t, p, ℓ)`
coordinates with `p = e^{2√Λ t} v^r` using actual `deriv` partial derivatives
(Section 4.3, lines 1116–1121). -/
def SatisfiesBertottiKasnerReducedFPOf (m σ Λ : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t p l : ℝ), 0 < l →
    Real.sqrt (m ^ 2 + Real.exp (-2 * Real.sqrt Λ * t) * p ^ 2 + Λ * l ^ 2) *
        deriv (fun u ↦ F u p l) t =
      (σ ^ 2 / 2) *
        ((1 / Λ + l ^ 2 / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F t p w) u) l +
          (1 / (Λ * l) + 3 * l / m ^ 2) * deriv (fun w ↦ F t p w) l +
          (Real.exp (2 * Real.sqrt Λ * t) + p ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ F t w l) u) p +
          (2 * l * p / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p +
          (3 * p / m ^ 2) * deriv (fun w ↦ F t w l) p)

/-- **Bertotti–Kasner symmetry reduction (`\label{BKreduced}`, Section 4.3, lines 1116–1121)**:
If an `(𝔰𝔩(2, ℝ) ⊕ 𝔰𝔬(3))`-reduced function `f(t, r, θ, φ, vr, vθ, vφ) = F(t, p, ℓ)` (`F` twice
continuously differentiable, `p = e^{2√Λ t} v^r`, `ℓ = Λ⁻¹ √((v^θ)² + sin²θ (v^φ)²)`) solves
the Bertotti–Kasner Fokker–Planck equation `SatisfiesBertottiKasnerFokkerPlanckOf m σ Λ f`
(`Λ > 0`, `m > 0`), then `F` solves the reduced PDE `\label{BKreduced}`
(`SatisfiesBertottiKasnerReducedFPOf m σ Λ F`). -/
theorem bertottiKasner_symmetric_fp_reduction
    {m σ Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
    (hfp : SatisfiesBertottiKasnerFokkerPlanckOf m σ Λ
      (fun t _ θ _ vr vθ vφ ↦
        F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ vθ vφ))) :
    SatisfiesBertottiKasnerReducedFPOf m σ Λ F := by
  intro t p l hl_pos
  have hm_ne : m ≠ 0 := hm.ne'
  have hΛ_ne : Λ ≠ 0 := hΛ.ne'
  let s := Real.sqrt Λ
  let ePos := Real.exp (2 * s * t)
  let eNeg := Real.exp (-2 * s * t)
  have hePos_ne : ePos ≠ 0 := Real.exp_ne_zero _
  have heNeg_ne : eNeg ≠ 0 := Real.exp_ne_zero _
  have heProd : ePos * eNeg = 1 := by
    dsimp only [ePos, eNeg]
    rw [← Real.exp_add]
    have : 2 * s * t + -2 * s * t = 0 := by ring
    rw [this, Real.exp_zero]
  let θ : ℝ := Real.pi / 2
  have hsin_θ : Real.sin θ = 1 := Real.sin_pi_div_two
  have hcos_θ : Real.cos θ = 0 := Real.cos_pi_div_two
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin_θ]; exact one_ne_zero
  let vr : ℝ := eNeg * p
  let vθ : ℝ := Λ * l
  let vφ : ℝ := 0
  have hvθ_pos : 0 < vθ := mul_pos hΛ hl_pos
  have hp_eq : bertottiKasnerMomentum Λ t vr = p := by
    simp only [bertottiKasnerMomentum, vr]
    change ePos * (eNeg * p) = p
    rw [← mul_assoc, heProd, one_mul]
  have hl_eq : deSitterSphereAngMom Λ θ vθ vφ = l := by
    simp only [deSitterSphereAngMom, vθ, vφ, hsin_θ]
    norm_num
    rw [Real.sqrt_sq hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hΛ_ne]
  have hF_l : ∀ u p' : ℝ, ContDiff ℝ 2 (fun l' ↦ F u p' l') := fun u p' ↦
    hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hF_p : ∀ u l' : ℝ, ContDiff ℝ 2 (fun p' ↦ F u p' l') := fun u l' ↦
    hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hF_t_p : ∀ l' : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ F q.1 q.2 l') := fun l' ↦
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hF_p_l : ∀ u : ℝ, ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ F u q.1 q.2) := fun u ↦
    hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hdt :
      deriv (fun u ↦ F u (bertottiKasnerMomentum Λ u vr) (deSitterSphereAngMom Λ θ vθ vφ)) t =
        deriv (fun u ↦ F u p l) t +
          (2 * s * ePos * vr) * deriv (fun p' ↦ F t p' l) p := by
    rw [hl_eq]
    have hp_der : HasDerivAt (fun u ↦ bertottiKasnerMomentum Λ u vr) (2 * s * ePos * vr) t := by
      have h1 : HasDerivAt (fun u ↦ bertottiKasnerMomentum Λ u vr)
          ((Real.exp (2 * s * t) * (2 * s * 1)) * vr) t := by
        unfold bertottiKasnerMomentum
        exact ((Real.hasDerivAt_exp (2 * s * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * s))).mul_const vr
      convert h1 using 1; ring
    have hF_diff := ((hF_t_p l).differentiable (by decide) (t, p)).hasFDerivAt
    have hF_diff0 := ((hF_t_p l).differentiable (by decide)
      (t, bertottiKasnerMomentum Λ t vr)).hasFDerivAt
    have hcomp := hF_diff0.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) hp_der)
    rw [hp_eq] at hcomp
    have hcomp_d : deriv (fun u ↦ F u (bertottiKasnerMomentum Λ u vr) l) t =
        (fderiv ℝ (fun q ↦ F q.1 q.2 l) (t, p)) (1, 2 * s * ePos * vr) := by
      simpa [Function.comp_def] using hcomp.deriv
    have h1 :=
      hF_diff.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t p))
    have h2 :=
      hF_diff.comp_hasDerivAt p (hasDerivAt_prodMk (hasDerivAt_const p t) (hasDerivAt_id p))
    have hsplit : ((1 : ℝ), 2 * s * ePos * vr) =
        (1, (0 : ℝ)) + (2 * s * ePos * vr) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hcomp_d, hsplit, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
    dsimp only [Function.comp_def, id_eq]
  have hdr : deriv (fun _ : ℝ ↦ F t (bertottiKasnerMomentum Λ t vr)
      (deSitterSphereAngMom Λ θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdφ : deriv (fun _ : ℝ ↦ F t (bertottiKasnerMomentum Λ t vr)
      (deSitterSphereAngMom Λ θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdθ : deriv (fun θ' ↦ F t (bertottiKasnerMomentum Λ t vr)
      (deSitterSphereAngMom Λ θ' vθ vφ)) θ = 0 := by
    rw [hp_eq]
    have hconst : (fun θ' ↦ deSitterSphereAngMom Λ θ' vθ vφ) = fun _ ↦ Λ⁻¹ * vθ := by
      ext θ'; simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hvθ_pos.le]
    have hL : HasDerivAt (fun θ' ↦ deSitterSphereAngMom Λ θ' vθ vφ) 0 θ := by
      rw [hconst]; exact hasDerivAt_const θ _
    have hcomp := ((hF_l t p).differentiable (by decide)
      (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp θ hL
    have hcd : deriv (fun θ' ↦ F t p (deSitterSphereAngMom Λ θ' vθ vφ)) θ =
        deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ vφ) * 0 := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hdvr :
      deriv (fun ur ↦ F t (bertottiKasnerMomentum Λ t ur) (deSitterSphereAngMom Λ θ vθ vφ)) vr =
        ePos * deriv (fun p' ↦ F t p' l) p := by
    rw [hl_eq]
    have hp_der : HasDerivAt (fun ur ↦ bertottiKasnerMomentum Λ t ur) ePos vr := by
      simpa [bertottiKasnerMomentum, ePos, s] using (hasDerivAt_id vr).const_mul ePos
    have hcomp := ((hF_p t l).differentiable (by decide)
      (bertottiKasnerMomentum Λ t vr)).hasDerivAt.comp vr hp_der
    rw [hp_eq] at hcomp
    have hcd : deriv (fun ur ↦ F t (bertottiKasnerMomentum Λ t ur) l) vr =
        deriv (fun p' ↦ F t p' l) p * ePos := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hd2vr :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t w)
          (deSitterSphereAngMom Λ θ vθ vφ)) u) vr =
        ePos ^ 2 * deriv (fun u ↦ deriv (fun p' ↦ F t p' l) u) p := by
    rw [hl_eq]
    have hcongr : (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t w) l) u) =
        fun u ↦ ePos * deriv (fun p' ↦ F t p' l) (bertottiKasnerMomentum Λ t u) := by
      ext u
      have hp_der : HasDerivAt (fun w ↦ bertottiKasnerMomentum Λ t w) ePos u := by
        simpa [bertottiKasnerMomentum, ePos, s] using (hasDerivAt_id u).const_mul ePos
      have hcomp := ((hF_p t l).differentiable (by decide)
        (bertottiKasnerMomentum Λ t u)).hasDerivAt.comp u hp_der
      have hcd : deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t w) l) u =
          deriv (fun p' ↦ F t p' l) (bertottiKasnerMomentum Λ t u) * ePos := by
        simpa [Function.comp_def] using hcomp.deriv
      rw [hcd]; ring
    rw [hcongr]
    have hdF_diff := ((hF_p t l).deriv' (n := 1)).differentiable (by decide)
    have hp_der : HasDerivAt (fun u ↦ bertottiKasnerMomentum Λ t u) ePos vr := by
      simpa [bertottiKasnerMomentum, ePos, s] using (hasDerivAt_id vr).const_mul ePos
    have hcomp := ((hdF_diff (bertottiKasnerMomentum Λ t vr)).hasDerivAt.comp
      vr hp_der).const_mul ePos
    rw [hp_eq] at hcomp
    have hcd : deriv (fun u ↦ ePos * deriv (fun p' ↦ F t p' l) (bertottiKasnerMomentum Λ t u)) vr =
        ePos * (deriv (deriv fun p' ↦ F t p' l) p * ePos) := by
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcd]; ring
  have hdvθ : ∀ u : ℝ, 0 < u →
      deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr) (deSitterSphereAngMom Λ θ w vφ)) u =
        Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u) := by
    intro u hu
    rw [hp_eq]
    have hL : (fun w ↦ deSitterSphereAngMom Λ θ w vφ) =ᶠ[𝓝 u] fun w ↦ Λ⁻¹ * w := by
      filter_upwards [lt_mem_nhds hu] with w hw
      simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hw.le]
    have hcongr : (fun w ↦ F t p (deSitterSphereAngMom Λ θ w vφ)) =ᶠ[𝓝 u]
        fun w ↦ F t p (Λ⁻¹ * w) := hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
    rw [hcongr.deriv_eq]
    have h1 := ((hF_l t p).differentiable (by decide) (Λ⁻¹ * u)).hasDerivAt.comp
      u ((hasDerivAt_id u).const_mul Λ⁻¹)
    simpa [Function.comp_def, mul_comm] using h1.deriv
  have hd2vθ :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
          (deSitterSphereAngMom Λ θ w vφ)) u) vθ =
        (Λ⁻¹) ^ 2 * deriv (fun u ↦ deriv (fun l' ↦ F t p l') u) l := by
    have hcongr : (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
          (deSitterSphereAngMom Λ θ w vφ)) u) =ᶠ[𝓝 vθ]
        fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u) := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      exact hdvθ u hu
    rw [hcongr.deriv_eq]
    have hdF_diff := ((hF_l t p).deriv' (n := 1)).differentiable (by decide)
    have h1 := ((hdF_diff (Λ⁻¹ * vθ)).hasDerivAt.comp
      vθ ((hasDerivAt_id vθ).const_mul Λ⁻¹)).const_mul Λ⁻¹
    have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
    have h1d : deriv (fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t p l') (Λ⁻¹ * u)) vθ =
        Λ⁻¹ * (deriv (deriv fun l' ↦ F t p l') (Λ⁻¹ * vθ) * (Λ⁻¹ * 1)) := by
      simpa [Function.comp_def] using h1.deriv
    rw [h1d, hlv]; ring
  have hdvφ :
      deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
        (deSitterSphereAngMom Λ θ vθ w)) vφ = 0 := by
    rw [hp_eq]
    have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
    have hsq0 : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
      have hadd :
          HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
            (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
        (hasDerivAt_const vφ (vθ ^ 2)).add
          (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
      convert hadd using 1; simp [vφ]
    have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w) 0 vφ := by
      simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
    have hcomp := ((hF_l t p).differentiable (by decide)
      (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
    simpa [Function.comp_def] using hcomp.deriv
  have hd2vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
          (deSitterSphereAngMom Λ θ vθ w)) u) vφ =
        (Λ⁻¹ ^ 2 / l) * deriv (fun l' ↦ F t p l') l := by
    rw [hp_eq]
    have hcongr : (fun u ↦ deriv (fun w ↦ F t p (deSitterSphereAngMom Λ θ vθ w)) u) =
        fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u) *
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) := by
      ext u
      have hpos : vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 ≠ 0 := by
        have : 0 < vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 := by positivity
        exact this.ne'
      have hsq : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
          (Real.sin θ ^ 2 * (2 * u)) u := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * u ^ (2 - 1) * 1)) u :=
          (hasDerivAt_const u (vθ ^ 2)).add (((hasDerivAt_id u).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp
      have hL : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w)
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) u := by
        unfold deSitterSphereAngMom
        have h1 := ((Real.hasDerivAt_sqrt hpos).comp u hsq).const_mul Λ⁻¹
        have hsqrt_ne : Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (by positivity)
        convert h1 using 1
        · rfl
        · field_simp [hsqrt_ne]
      have hcomp := ((hF_l t p).differentiable (by decide)
        (deSitterSphereAngMom Λ θ vθ u)).hasDerivAt.comp u hL
      exact hcomp.deriv
    rw [hcongr]
    have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
    have hsq0 : HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) 0 vφ := by
      have hadd :
          HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)
            (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
        (hasDerivAt_const vφ (vθ ^ 2)).add
          (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
      convert hadd using 1; simp [vφ]
    have hL0 : HasDerivAt (fun u ↦ deSitterSphereAngMom Λ θ vθ u) 0 vφ := by
      simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
    have hdF_diff := ((hF_l t p).deriv' (n := 1)).differentiable (by decide)
    have hfac1 : HasDerivAt
        (fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u)) 0 vφ := by
      simpa [Function.comp_def] using
        (hdF_diff (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
    have hdenom : HasDerivAt (fun u ↦ Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)) 0 vφ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp vφ hsq0
    have hquot : HasDerivAt
        (fun u ↦ Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))
        ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2) vφ :=
      ((hasDerivAt_id vφ).const_mul (Real.sin θ ^ 2)).div hdenom
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have hfac2 : HasDerivAt
        (fun u ↦ Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))
        (Λ⁻¹ * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) vφ :=
      hquot.const_mul Λ⁻¹
    have hprod := hfac1.mul hfac2
    have hprodd :
        deriv (fun u ↦ deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ u) *
          (Λ⁻¹ * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))) vφ =
        0 * (Λ⁻¹ * (Real.sin θ ^ 2 * vφ / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2))) +
          deriv (fun l' ↦ F t p l') (deSitterSphereAngMom Λ θ vθ vφ) *
            (Λ⁻¹ * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
                Real.sin θ ^ 2 * vφ * 0) /
              Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) := by
      simpa [Pi.mul_def] using hprod.deriv
    rw [hprodd, hl_eq]
    simp only [vφ, hsin_θ, sq, zero_mul, add_zero, sub_zero, mul_zero, zero_add,
      Real.sqrt_mul_self hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hΛ_ne, hl_pos.ne']
  have hdvr_vθ :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
          (deSitterSphereAngMom Λ θ w vφ)) vθ) vr =
        ePos * Λ⁻¹ * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
            (deSitterSphereAngMom Λ θ w vφ)) vθ) =
          fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t (bertottiKasnerMomentum Λ t u) l') l := by
      ext u
      have hL : (fun w ↦ deSitterSphereAngMom Λ θ w vφ) =ᶠ[𝓝 vθ] fun w ↦ Λ⁻¹ * w := by
        filter_upwards [lt_mem_nhds hvθ_pos] with w hw
        simp [deSitterSphereAngMom, vφ, Real.sqrt_sq hw.le]
      have hcongr' :
          (fun w ↦ F t (bertottiKasnerMomentum Λ t u) (deSitterSphereAngMom Λ θ w vφ)) =ᶠ[𝓝 vθ]
            fun w ↦ F t (bertottiKasnerMomentum Λ t u) (Λ⁻¹ * w) :=
        hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
      rw [hcongr'.deriv_eq]
      have h1 := ((hF_l t (bertottiKasnerMomentum Λ t u)).differentiable (by decide)
        (Λ⁻¹ * vθ)).hasDerivAt.comp vθ ((hasDerivAt_id vθ).const_mul Λ⁻¹)
      have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
      have h1d : deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u) (Λ⁻¹ * w)) vθ =
          deriv (fun l' ↦ F t (bertottiKasnerMomentum Λ t u) l') (Λ⁻¹ * vθ) * (Λ⁻¹ * 1) := by
        simpa [Function.comp_def] using h1.deriv
      rw [h1d, hlv]; ring
    have hdF_diff := differentiable_partial_snd (hF_p_l t) l
    have hp_der : HasDerivAt (fun u ↦ bertottiKasnerMomentum Λ t u) ePos vr := by
      simpa [bertottiKasnerMomentum, ePos, s] using (hasDerivAt_id vr).const_mul ePos
    have hcomp := (hdF_diff (bertottiKasnerMomentum Λ t vr)).hasDerivAt.comp vr hp_der
    rw [hp_eq] at hcomp
    have hcd : deriv (fun u ↦ deriv (fun l' ↦ F t (bertottiKasnerMomentum Λ t u) l') l) vr =
        deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p * ePos := by
      simpa [Function.comp_def] using hcomp.deriv
    have hcm :
        deriv (fun u ↦ Λ⁻¹ * deriv (fun l' ↦ F t (bertottiKasnerMomentum Λ t u) l') l) vr =
          Λ⁻¹ * deriv (fun u ↦ deriv (fun l' ↦ F t (bertottiKasnerMomentum Λ t u) l') l) vr := by
      simp
    rw [hcongr, hcm, hcd]
    ring
  have hdvr_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
          (deSitterSphereAngMom Λ θ vθ w)) vφ) vr = 0 := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t u)
            (deSitterSphereAngMom Λ θ vθ w)) vφ) = fun _ ↦ 0 := by
      ext u
      have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
      have hsq0 : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
          (hasDerivAt_const vφ (vθ ^ 2)).add
            (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp [vφ]
      have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ vθ w) 0 vφ := by
        simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
      have hcomp :=
        ((hF_l t (bertottiKasnerMomentum Λ t u)).differentiable (by decide)
          (deSitterSphereAngMom Λ θ vθ vφ)).hasDerivAt.comp vφ hL0
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr, deriv_const]
  have hdvθ_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F t (bertottiKasnerMomentum Λ t vr)
          (deSitterSphereAngMom Λ θ u w)) vφ) vθ = 0 := by
    rw [hp_eq]
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F t p (deSitterSphereAngMom Λ θ u w)) vφ) =ᶠ[𝓝 vθ] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      have hpos0 : u ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hu.ne']
      have hsq0 : HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
        have hadd :
            HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
          (hasDerivAt_const vφ (u ^ 2)).add
            (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp [vφ]
      have hL0 : HasDerivAt (fun w ↦ deSitterSphereAngMom Λ θ u w) 0 vφ := by
        simpa [deSitterSphereAngMom] using ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul Λ⁻¹
      have hcomp := ((hF_l t p).differentiable (by decide)
        (deSitterSphereAngMom Λ θ u vφ)).hasDerivAt.comp vφ hL0
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr.deriv_eq, deriv_const]
  have hpe := hfp t 0 θ 0 vr vθ vφ hsin_ne
  simp only [bertottiKasnerGeodesicSprayOf, bertottiKasnerVerticalLaplacianOf,
    hdt, hdr, hdθ, hdvr, hd2vr, hdvθ vθ hvθ_pos, hd2vθ, hdvφ, hd2vφ,
    hdvr_vθ, hdvr_vφ, hdvθ_vφ] at hpe
  have hlv : Λ⁻¹ * vθ = l := by dsimp only [vθ]; field_simp [hΛ_ne]
  rw [hlv] at hpe
  have hvt_eq : bertottiKasnerTimeVel m Λ t θ vr vθ vφ =
      Real.sqrt (m ^ 2 + Real.exp (-2 * Real.sqrt Λ * t) * p ^ 2 + Λ * l ^ 2) := by
    simp only [bertottiKasnerTimeVel, vr, vθ, vφ, hsin_θ]
    change Real.sqrt (m ^ 2 + ePos * (eNeg * p) ^ 2 + Λ⁻¹ * ((Λ * l) ^ 2 + 1 ^ 2 * 0 ^ 2)) =
      Real.sqrt (m ^ 2 + eNeg * p ^ 2 + Λ * l ^ 2)
    congr 1
    calc m ^ 2 + ePos * (eNeg * p) ^ 2 + Λ⁻¹ * ((Λ * l) ^ 2 + 1 ^ 2 * 0 ^ 2)
        = m ^ 2 + (ePos * eNeg) * eNeg * p ^ 2 + (Λ⁻¹ * Λ) * Λ * l ^ 2 := by ring
      _ = m ^ 2 + 1 * eNeg * p ^ 2 + 1 * Λ * l ^ 2 := by rw [heProd, inv_mul_cancel₀ hΛ_ne]
      _ = m ^ 2 + eNeg * p ^ 2 + Λ * l ^ 2 := by ring
  rw [hvt_eq] at hpe
  have hdrift_cancel :
      deriv (fun u ↦ F u p l) t + 2 * s * ePos * vr * deriv (fun p' ↦ F t p' l) p -
        2 * Real.sqrt Λ * vr * (ePos * deriv (fun p' ↦ F t p' l) p) =
      deriv (fun u ↦ F u p l) t := by
    dsimp only [s]; ring
  rw [hdrift_cancel] at hpe
  simp only [vφ, hsin_θ, hcos_θ] at hpe
  dsimp only [vr, vθ] at hpe
  have hpe' :
      Real.sqrt (m ^ 2 + eNeg * p ^ 2 + Λ * l ^ 2) * deriv (fun u ↦ F u p l) t =
        (σ ^ 2 / 2) *
          ((Real.exp (-2 * Real.sqrt Λ * t) + (eNeg * p) ^ 2 / m ^ 2) *
              (ePos ^ 2 * deriv (fun u ↦ deriv (fun p' ↦ F t p' l) u) p) +
            (Λ + (Λ * l) ^ 2 / m ^ 2) *
              ((Λ⁻¹) ^ 2 * deriv (fun u ↦ deriv (fun l' ↦ F t p l') u) l) +
            (Λ / 1 ^ 2 + 0 ^ 2 / m ^ 2) * ((Λ⁻¹ ^ 2 / l) * deriv (fun l' ↦ F t p l') l) +
            (2 * (eNeg * p) * (Λ * l) / m ^ 2) *
              (ePos * Λ⁻¹ * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p) +
            (3 * (eNeg * p) / m ^ 2) * (ePos * deriv (fun p' ↦ F t p' l) p) +
            (3 * (Λ * l) / m ^ 2) * (Λ⁻¹ * deriv (fun l' ↦ F t p l') l)) := by
    convert hpe using 2 <;> ring
  rw [hpe']
  dsimp only [ePos, eNeg, s]
  congr 1
  have he1 : Real.exp (-2 * Real.sqrt Λ * t) * Real.exp (2 * Real.sqrt Λ * t) ^ 2 =
      Real.exp (2 * Real.sqrt Λ * t) := by
    calc Real.exp (-2 * Real.sqrt Λ * t) * Real.exp (2 * Real.sqrt Λ * t) ^ 2
        = (Real.exp (2 * Real.sqrt Λ * t) * Real.exp (-2 * Real.sqrt Λ * t)) *
            Real.exp (2 * Real.sqrt Λ * t) := by ring
      _ = 1 * Real.exp (2 * Real.sqrt Λ * t) := by rw [heProd]
      _ = Real.exp (2 * Real.sqrt Λ * t) := one_mul _
  have he2 : Real.exp (-2 * Real.sqrt Λ * t) ^ 2 * Real.exp (2 * Real.sqrt Λ * t) ^ 2 = 1 := by
    calc Real.exp (-2 * Real.sqrt Λ * t) ^ 2 * Real.exp (2 * Real.sqrt Λ * t) ^ 2
        = (Real.exp (2 * Real.sqrt Λ * t) * Real.exp (-2 * Real.sqrt Λ * t)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [heProd]
      _ = 1 := one_pow 2
  have he3 : Real.exp (-2 * Real.sqrt Λ * t) * Real.exp (2 * Real.sqrt Λ * t) = 1 := by
    rw [mul_comm]; exact heProd
  have hl1 : Λ * (Λ⁻¹) ^ 2 = 1 / Λ := by field_simp [hΛ_ne]
  have hl2 : Λ ^ 2 * (Λ⁻¹) ^ 2 = 1 := by field_simp [hΛ_ne]
  have hl3 : Λ * (Λ⁻¹ ^ 2 / l) = 1 / (Λ * l) := by field_simp [hΛ_ne, hl_pos.ne']
  have hl4 : Λ * Λ⁻¹ = 1 := mul_inv_cancel₀ hΛ_ne
  linear_combination
    (deriv (fun u ↦ deriv (fun p' ↦ F t p' l) u) p) * he1 +
    (p ^ 2 / m ^ 2 * deriv (fun u ↦ deriv (fun p' ↦ F t p' l) u) p) * he2 +
    (2 * l * p / m ^ 2 * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p +
      3 * p / m ^ 2 * deriv (fun p' ↦ F t p' l) p) * he3 +
    (deriv (fun u ↦ deriv (fun l' ↦ F t p l') u) l) * hl1 +
    (l ^ 2 / m ^ 2 * deriv (fun u ↦ deriv (fun l' ↦ F t p l') u) l) * hl2 +
    (deriv (fun l' ↦ F t p l') l) * hl3 +
    (2 * Real.exp (-2 * Real.sqrt Λ * t) * Real.exp (2 * Real.sqrt Λ * t) *
      l * p / m ^ 2 * deriv (fun u ↦ deriv (fun w ↦ F t u w) l) p +
      3 * l / m ^ 2 * deriv (fun l' ↦ F t p l') l) * hl4

end SphericalAndBertottiKasner

end Papers.arxiv_2403_12270
