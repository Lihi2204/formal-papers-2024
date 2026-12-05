module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.OvalsAndTriangulation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FinCases

/-!
# Covals, Conics, and Poles at Infinity

Formalization of Section 3 ("Covals") of Petr Blaschke's *Coval description of the boundary of a
numerical range and the secondary values of a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.curvePedalCoord`,
  `Papers.arxiv_2410_03744.curveContrapedalCoord`:
  pedal and contrapedal coordinates along a plane curve `γ : ℝ → ℂ`, bridge to `pedalCoord`,
  and differential rules `p(a)^2 + p_c(a)^2 = r(a)^2` and
  `r(a) r'(a) = (1 / κ)(d/ds p(a)) = ∂p(a)/∂θ = p_c(a)`.
- `Papers.arxiv_2410_03744.IsCoval`, `Papers.arxiv_2410_03744.IsAlgebraicCoval`:
  coval and algebraic coval descriptions of curves.
- `Papers.arxiv_2410_03744.ellipse_pedal_equations`,
  `Papers.arxiv_2410_03744.ellipse_coval_of_curve`:
  the optical reflection law, Kepler pedal equation, and ellipse coval identity `p(a) p(b) = L^2`.
- `Papers.arxiv_2410_03744.tangentLine_isCoval`, `Papers.arxiv_2410_03744.cometCurve`:
  non-uniqueness of coval solutions via attached tangent lines ("comets").
- `Papers.arxiv_2410_03744.pedalCoord_slope`:
  slope parameterization, singular solutions (point, ellipse, cardioid), and regular line
  solutions.
- `Papers.arxiv_2410_03744.pedal_eq_of_oval_coval`:
  the bridge `f'(r^2) = g'(p)` from oval and coval equations to pedal equations, applied to the
  ellipse and cardioid.
- `Papers.arxiv_2410_03744.covalTriangDet_eq_zero`,
  `Papers.arxiv_2410_03744.covalCollinearTriangDet_eq_zero`:
  the $4 \times 4$ and collinear $3 \times 3$ coval triangulation determinants and pole-change
  examples.
- `Papers.arxiv_2410_03744.pedalCoordPole_tendsto_atInf`:
  directional poles at infinity and singular/regular solutions for the parabola and degenerate
  two-infinite-pole conic.

## Source correspondence

- `covalnumrange3rev.tex` §3 (`arXiv:2410.03744v1`): Definitions (L381–388), Remark
  `\label{diffrules}` (L389–407), Coval definitions (L415–423), Proposition
  `\label{ellipsecovalP}` (L426–460), short list of covals (L461–469), Remark
  `\label{remark10}` (L470–483), §3.1 Singular solutions (L484–598), Proposition
  `f'(r^2) = g'(p)` and examples (L600–671), §3.2 Principle of triangulation (L772–915), §3.3
  Poles at infinity (L916–993).

## Formalization Notes

- In §3.1 (L551–552), the expanded singular quadric prints `a₁ b₂ - a₂ b₂` in place of
  `a₁ b₂ - a₂ b₁` in both linear coefficients (`ellipse_singularQuadric_sign_disproof`).
- In §3.1 (L568), the line-solution pedal numerator prints `a₁ - α a₁ - β` instead of
  `a₂ - α a₁ - β` (`ellipse_lineSolution_pedalCoord_disproof`).
- In §3.1 (L587), the linear-in-`y'_x` coefficient of the cardioid differential equation prints
  `27 a^2` instead of `27 a^2 x` (`cardioid_slopeCubic_disproof`).
- In §3.3 (L983), the quadratic part of `Q^2 - 4 P R` prints `+2 cos φ sin φ x y` instead of
  `-2 cos φ sin φ x y` (`parabola_quadric_crossTerm_disproof`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix Filter
open scoped Topology

private theorem hasDerivAt_poly2 (A B C m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * t ^ 2 + B * t + C) (2 * A * m + B) m := by
  have ht2 := ((hasDerivAt_id' m).pow 2).const_mul A
  have h := (ht2.add ((hasDerivAt_id' m).const_mul B)).add_const C
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem hasDerivAt_poly3 (A B C D m : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * t ^ 3 + B * t ^ 2 + C * t + D) (3 * A * m ^ 2 + 2 * B * m + C) m :=
  by
  have ht3 := ((hasDerivAt_id' m).pow 3).const_mul A
  have ht2 := ((hasDerivAt_id' m).pow 2).const_mul B
  have h := ((ht3.add ht2).add ((hasDerivAt_id' m).const_mul C)).add_const D
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem quadratic_common_root_elim (A B C m : ℝ)
    (hf : A * m ^ 2 - B * m + C = 0) (hdf : 2 * A * m - B = 0) : B ^ 2 - 4 * A * C = 0 := by
  have hid : 4 * A * (A * m ^ 2 - B * m + C) = (2 * A * m - B) ^ 2 - (B ^ 2 - 4 * A * C) := by
    ring
  rw [hf, hdf] at hid
  linarith

private theorem complex_norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-! ### Curve Pedal and Contrapedal Coordinates and Differential Rules -/

/-- Pedal coordinate `p(a) = -(y - Im a) x' + (x - Re a) y'` along a curve `γ : ℝ → ℂ`. -/
def curvePedalCoord (γ : ℝ → ℂ) (a : ℂ) (s : ℝ) : ℝ :=
  -((γ s).im - a.im) * (deriv γ s).re + ((γ s).re - a.re) * (deriv γ s).im

theorem curvePedalCoord_def (γ : ℝ → ℂ) (a : ℂ) (s : ℝ) :
    curvePedalCoord γ a s =
      -((γ s).im - a.im) * (deriv γ s).re + ((γ s).re - a.re) * (deriv γ s).im := by rfl

@[simp]
theorem curvePedalCoord_zero (γ : ℝ → ℂ) (s : ℝ) :
    curvePedalCoord γ 0 s = -(γ s).im * (deriv γ s).re + (γ s).re * (deriv γ s).im := by
  simp [curvePedalCoord_def]

/-- Contrapedal coordinate `p_c(a) = (x - Re a) x' + (y - Im a) y'` along `γ : ℝ → ℂ`. -/
def curveContrapedalCoord (γ : ℝ → ℂ) (a : ℂ) (s : ℝ) : ℝ :=
  ((γ s).re - a.re) * (deriv γ s).re + ((γ s).im - a.im) * (deriv γ s).im

theorem curveContrapedalCoord_def (γ : ℝ → ℂ) (a : ℂ) (s : ℝ) :
    curveContrapedalCoord γ a s =
      ((γ s).re - a.re) * (deriv γ s).re + ((γ s).im - a.im) * (deriv γ s).im := by rfl

@[simp]
theorem curveContrapedalCoord_zero (γ : ℝ → ℂ) (s : ℝ) :
    curveContrapedalCoord γ 0 s = (γ s).re * (deriv γ s).re + (γ s).im * (deriv γ s).im := by
  simp [curveContrapedalCoord_def]

/-- Bridge between `curvePedalCoord` and `pedalCoord` at tangential angle `θ`. -/
theorem curvePedalCoord_eq_pedalCoord (γ : ℝ → ℂ) (a : ℂ) (s θ : ℝ)
    (hre : (deriv γ s).re = Real.cos θ) (him : (deriv γ s).im = Real.sin θ) :
    curvePedalCoord γ a s =
      pedalCoord ((γ s).re * Real.sin θ - (γ s).im * Real.cos θ) θ a := by
  rw [curvePedalCoord_def, pedalCoord_def, hre, him]; ring

/-- General Pythagorean identity `p(a)^2 + p_c(a)^2 = r(a)^2 ‖γ'(s)‖^2`. -/
theorem curvePedalCoord_sq_add_contrapedal_sq_mul (γ : ℝ → ℂ) (a : ℂ) (s : ℝ) :
    curvePedalCoord γ a s ^ 2 + curveContrapedalCoord γ a s ^ 2 =
      ovalDist (γ s) a ^ 2 * ‖deriv γ s‖ ^ 2 := by
  rw [curvePedalCoord_def, curveContrapedalCoord_def, ovalDist_sq, complex_norm_sq_eq]; ring

/-- Along a unit-speed curve (`‖γ'(s)‖ = 1`), `p(a)^2 + p_c(a)^2 = r(a)^2`. -/
theorem curvePedalCoord_sq_add_contrapedal_sq (γ : ℝ → ℂ) (a : ℂ) (s : ℝ)
    (hunit : ‖deriv γ s‖ = 1) :
    curvePedalCoord γ a s ^ 2 + curveContrapedalCoord γ a s ^ 2 = ovalDist (γ s) a ^ 2 := by
  rw [curvePedalCoord_sq_add_contrapedal_sq_mul, hunit, one_pow, mul_one]

/-- Derivative of `r(a)^2 / 2` along a curve `γ` with derivative `γ'` at `s`. -/
theorem deriv_ovalDist_sq_div_two {γ : ℝ → ℂ} {γ' : ℂ} {s : ℝ} (a : ℂ) (hγ : HasDerivAt γ γ' s) :
    HasDerivAt (fun t ↦ ovalDist (γ t) a ^ 2 / 2)
      (((γ s).re - a.re) * γ'.re + ((γ s).im - a.im) * γ'.im) s := by
  have hre : HasDerivAt (fun t ↦ (γ t).re - a.re) γ'.re s :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hγ).sub_const a.re
  have him : HasDerivAt (fun t ↦ (γ t).im - a.im) γ'.im s :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hγ).sub_const a.im
  have hsq : HasDerivAt (fun t ↦ ((γ t).re - a.re) ^ 2 + ((γ t).im - a.im) ^ 2)
      (2 * ((γ s).re - a.re) * γ'.re + 2 * ((γ s).im - a.im) * γ'.im) s :=
    (((hre.pow 2).add (him.pow 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun t ↦ (((γ t).re - a.re) ^ 2 + ((γ t).im - a.im) ^ 2) / 2)
      (((γ s).re - a.re) * γ'.re + ((γ s).im - a.im) * γ'.im) s :=
    ((hsq.div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact hdiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp only; rw [ovalDist_sq])

/-- Derivative of `r(a)` along `γ` at a point `γ s ≠ a`. -/
theorem hasDerivAt_ovalDist {γ : ℝ → ℂ} {γ' : ℂ} {s : ℝ} (a : ℂ)
    (hγ : HasDerivAt γ γ' s) (hne : γ s ≠ a) :
    HasDerivAt (fun t ↦ ovalDist (γ t) a)
      ((((γ s).re - a.re) * γ'.re + ((γ s).im - a.im) * γ'.im) / ovalDist (γ s) a) s := by
  have hsq : HasDerivAt (fun t ↦ ovalDist (γ t) a ^ 2)
      (2 * (((γ s).re - a.re) * γ'.re + ((γ s).im - a.im) * γ'.im)) s :=
    (((deriv_ovalDist_sq_div_two a hγ).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; ring)).congr_deriv (by ring)
  have hrpos : 0 < ovalDist (γ s) a := by
    rw [ovalDist_def]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsqrt := ((Real.hasDerivAt_sqrt (pow_ne_zero 2 hrpos.ne')).comp s hsq).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (Real.sqrt_sq (ovalDist_nonneg (γ t) a)).symm)
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq hrpos.le]
  field_simp [hrpos.ne']

/-- Differential rule `r(a) (d/ds r(a)) = p_c(a)` at `γ s ≠ a`. -/
theorem ovalDist_mul_deriv_ovalDist {γ : ℝ → ℂ} {s : ℝ} (a : ℂ)
    (hγ : DifferentiableAt ℝ γ s) (hne : γ s ≠ a) :
    ovalDist (γ s) a * deriv (fun t ↦ ovalDist (γ t) a) s = curveContrapedalCoord γ a s := by
  have hr0 : ovalDist (γ s) a ≠ 0 := by
    rw [ovalDist_def]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [(hasDerivAt_ovalDist a hγ.hasDerivAt hne).deriv, curveContrapedalCoord_def]
  field_simp [hr0]

/-- Angular derivative `∂p(a)/∂θ = p_c(a)` at fixed point `z` and tangential angle `θ`. -/
theorem hasDerivAt_pedalCoord_theta (z a : ℂ) (θ : ℝ) :
    HasDerivAt (fun t ↦ pedalCoord (z.re * Real.sin t - z.im * Real.cos t) t a)
      ((z.re - a.re) * Real.cos θ + (z.im - a.im) * Real.sin θ) θ := by
  have h1 := ((Real.hasDerivAt_sin θ).const_mul (z.re - a.re)).sub
    ((Real.hasDerivAt_cos θ).const_mul (z.im - a.im))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.sub_apply, pedalCoord_def]; ring

/-- `deriv` form of `hasDerivAt_pedalCoord_theta`. -/
theorem deriv_pedalCoord_theta (z a : ℂ) (θ : ℝ) :
    deriv (fun t ↦ pedalCoord (z.re * Real.sin t - z.im * Real.cos t) t a) θ =
      (z.re - a.re) * Real.cos θ + (z.im - a.im) * Real.sin θ :=
  (hasDerivAt_pedalCoord_theta z a θ).deriv

/-- Derivative `d/ds p(a) = κ p_c(a)` along an arc-length curve with tangential angle `θ`. -/
theorem hasDerivAt_curvePedalCoord {γ : ℝ → ℂ} {θ : ℝ → ℝ} {s κ : ℝ} (a : ℂ)
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ ⟨Real.cos (θ t), Real.sin (θ t)⟩ t)
    (hθ : HasDerivAt θ κ s) :
    HasDerivAt (fun t ↦ curvePedalCoord γ a t) (κ * curveContrapedalCoord γ a s) s := by
  have hγs := hγ.self_of_nhds
  have hre : HasDerivAt (fun t ↦ (γ t).re - a.re) (Real.cos (θ s)) s :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hγs).sub_const a.re).congr_deriv rfl
  have him : HasDerivAt (fun t ↦ -((γ t).im - a.im)) (-Real.sin (θ s)) s :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hγs).sub_const a.im).neg.congr_deriv rfl
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ s) * κ) s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ s) * κ) s :=
    (Real.hasDerivAt_sin (θ s)).comp s hθ
  refine ((him.mul hcos).add (hre.mul hsin)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [hγ] with t ht
    simp only [Pi.add_apply, Pi.mul_apply]; rw [curvePedalCoord_def, ht.deriv]
  · rw [curveContrapedalCoord_def, hγs.deriv]; ring

/-- Divided by curvature `κ ≠ 0`, `(d/ds p(a)) / κ = p_c(a)`. -/
theorem deriv_curvePedalCoord_div_curvature {γ : ℝ → ℂ} {θ : ℝ → ℝ} {s κ : ℝ} (a : ℂ)
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ ⟨Real.cos (θ t), Real.sin (θ t)⟩ t)
    (hθ : HasDerivAt θ κ s) (hκ : κ ≠ 0) :
    deriv (fun t ↦ curvePedalCoord γ a t) s / κ = curveContrapedalCoord γ a s := by
  rw [(hasDerivAt_curvePedalCoord a hγ hθ).deriv, mul_div_cancel_left₀ _ hκ]

/-! ### Covals and Elementary Conic Examples -/

/-- A curve `γ : ℝ → ℂ` on `I ⊆ ℝ` is a coval with poles `a : Fin m → ℂ` and relation
`f : (Fin m → ℝ) → ℝ` on `U` if `(p(a₀), …, p(a_{m-1})) ∈ U` and `f(p(a₀), …, p(a_{m-1})) = 0`
at all `s ∈ I`. -/
def IsCoval (γ : ℝ → ℂ) (I : Set ℝ) {m : ℕ} (a : Fin m → ℂ)
    (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ s ∈ I, (fun j ↦ curvePedalCoord γ (a j) s) ∈ U ∧ f (fun j ↦ curvePedalCoord γ (a j) s) = 0

theorem isCoval_def (γ : ℝ → ℂ) (I : Set ℝ) {m : ℕ} (a : Fin m → ℂ)
    (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) :
    IsCoval γ I a U f =
      (∀ s ∈ I, (fun j ↦ curvePedalCoord γ (a j) s) ∈ U ∧
        f (fun j ↦ curvePedalCoord γ (a j) s) = 0) := by rfl

@[simp]
theorem isCoval_iff {γ : ℝ → ℂ} {I : Set ℝ} {m : ℕ} {a : Fin m → ℂ}
    {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} :
    IsCoval γ I a U f ↔
      ∀ s ∈ I, (fun j ↦ curvePedalCoord γ (a j) s) ∈ U ∧
        f (fun j ↦ curvePedalCoord γ (a j) s) = 0 := by rfl

/-- An algebraic coval description using a nonzero multivariate polynomial `f`. -/
def IsAlgebraicCoval (γ : ℝ → ℂ) (I : Set ℝ) {m : ℕ} (a : Fin m → ℂ)
    (f : MvPolynomial (Fin m) ℝ) : Prop :=
  f ≠ 0 ∧ ∀ s ∈ I, MvPolynomial.eval (fun j ↦ curvePedalCoord γ (a j) s) f = 0

theorem isAlgebraicCoval_def (γ : ℝ → ℂ) (I : Set ℝ) {m : ℕ} (a : Fin m → ℂ)
    (f : MvPolynomial (Fin m) ℝ) :
    IsAlgebraicCoval γ I a f =
      (f ≠ 0 ∧ ∀ s ∈ I, MvPolynomial.eval (fun j ↦ curvePedalCoord γ (a j) s) f = 0) := by rfl

@[simp]
theorem isAlgebraicCoval_iff {γ : ℝ → ℂ} {I : Set ℝ} {m : ℕ} {a : Fin m → ℂ}
    {f : MvPolynomial (Fin m) ℝ} :
    IsAlgebraicCoval γ I a f ↔
      f ≠ 0 ∧ ∀ s ∈ I, MvPolynomial.eval (fun j ↦ curvePedalCoord γ (a j) s) f = 0 := by rfl

theorem IsAlgebraicCoval.to_isCoval {γ : ℝ → ℂ} {I : Set ℝ} {m : ℕ} {a : Fin m → ℂ}
    {f : MvPolynomial (Fin m) ℝ} (h : IsAlgebraicCoval γ I a f) :
    IsCoval γ I a Set.univ (fun u ↦ MvPolynomial.eval u f) :=
  fun s hs ↦ ⟨Set.mem_univ _, h.2 s hs⟩

private theorem ellipse_pedal_algebra {ra rb pa pb pca pcb M d L : ℝ}
    (hra : 0 < ra) (hrb : 0 < rb) (hd0 : 0 ≤ d) (hdM : d < M)
    (hell : ra + rb = M) (hLsq : 4 * L ^ 2 = M ^ 2 - d ^ 2)
    (hdab : d ^ 2 = (pca - pcb) ^ 2 + (pa - pb) ^ 2)
    (hpa_sq : pa ^ 2 + pca ^ 2 = ra ^ 2) (hpb_sq : pb ^ 2 + pcb ^ 2 = rb ^ 2)
    (horth : pca / ra + pcb / rb = 0) :
    pa ≠ 0 ∧ pb ≠ 0 ∧ pa / ra = pb / rb ∧ L ^ 2 / pa ^ 2 = M / ra - 1 ∧ pa * pb = L ^ 2 := by
  have hMpos : 0 < M := lt_of_le_of_lt hd0 hdM
  have hpc_ratio : pca / ra = -(pcb / rb) := eq_neg_of_add_eq_zero_left horth
  have h1 : (pa / ra) ^ 2 + (pca / ra) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hpa_sq, div_self (pow_ne_zero 2 hra.ne')]
  have h2 : (pb / rb) ^ 2 + (pcb / rb) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hpb_sq, div_self (pow_ne_zero 2 hrb.ne')]
  have hsq_ratio : (pa / ra) ^ 2 = (pb / rb) ^ 2 := by rw [hpc_ratio, neg_sq] at h1; linarith
  have hrefl : pa / ra = pb / rb := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_ratio with h | hneg
    · exact h
    · exfalso
      set lam := pa / ra; set mu := pca / ra
      have hd_eq : d ^ 2 = M ^ 2 := by
        rw [hdab, show pa = ra * lam by simp [lam, mul_div_cancel₀ _ hra.ne'],
          show pb = -rb * lam by rw [hneg]; field_simp [hrb.ne'],
          show pca = ra * mu by simp [mu, mul_div_cancel₀ _ hra.ne'],
          show pcb = -rb * mu by rw [hpc_ratio]; field_simp [hrb.ne']]
        calc ((ra * mu - -rb * mu) ^ 2 + (ra * lam - -rb * lam) ^ 2)
            = (ra + rb) ^ 2 * (lam ^ 2 + mu ^ 2) := by ring
          _ = M ^ 2 := by rw [hell, h1, mul_one]
      nlinarith
  set lam := pa / ra; set mu := pca / ra
  have hpa_l : pa = ra * lam := by simp [lam, mul_div_cancel₀ _ hra.ne']
  have hpb_l : pb = rb * lam := by rw [hrefl]; field_simp [hrb.ne']
  have hpca_m : pca = ra * mu := by simp [mu, mul_div_cancel₀ _ hra.ne']
  have hpcb_m : pcb = -rb * mu := by rw [hpc_ratio]; field_simp [hrb.ne']
  have hab_lam : d ^ 2 = M ^ 2 - 4 * ra * rb * lam ^ 2 := by
    have hmu : mu ^ 2 = 1 - lam ^ 2 := by linarith
    have hM2 : (ra - rb) ^ 2 = M ^ 2 - 4 * ra * rb := by rw [← hell]; ring
    rw [hdab, hpa_l, hpb_l, hpca_m, hpcb_m]
    calc (ra * mu - -rb * mu) ^ 2 + (ra * lam - rb * lam) ^ 2
        = (ra + rb) ^ 2 * mu ^ 2 + (ra - rb) ^ 2 * lam ^ 2 := by ring
      _ = M ^ 2 * (1 - lam ^ 2) + (M ^ 2 - 4 * ra * rb) * lam ^ 2 := by rw [hell, hmu, hM2]
      _ = M ^ 2 - 4 * ra * rb * lam ^ 2 := by ring
  have hprod : pa * pb = L ^ 2 := by
    have hL : L ^ 2 = ra * rb * lam ^ 2 := by linarith
    rw [hpa_l, hpb_l, hL]; ring
  have hLpos : 0 < L ^ 2 := by nlinarith
  have hpa_ne : pa ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith
  have hpb_ne : pb ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; linarith
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpa_l; exact hpa_ne hpa_l
  have hpedal : L ^ 2 / pa ^ 2 = M / ra - 1 := by
    rw [← hprod, hpa_l, hpb_l, show rb = M - ra by linarith]
    field_simp [hra.ne', hlam_ne]
  exact ⟨hpa_ne, hpb_ne, hrefl, hpedal, hprod⟩

/-- Pointwise ellipse proposition: for a point `z` on `r(a) + r(b) = M` (`M > ‖a - b‖`) and unit
tangent `v` orthogonal to `(z - a)/r(a) + (z - b)/r(b)`, we obtain `p(a)/r(a) = p(b)/r(b)`,
`L^2 / p(a)^2 = M / r(a) - 1`, and `p(a) p(b) = L^2`. -/
theorem ellipse_pedal_equations {z v a b : ℂ} {M : ℝ}
    (hM : ‖a - b‖ < M) (hv : ‖v‖ = 1) (hell : ovalDist z a + ovalDist z b = M)
    (horth :
      ((z.re - a.re) * v.re + (z.im - a.im) * v.im) / ovalDist z a +
      ((z.re - b.re) * v.re + (z.im - b.im) * v.im) / ovalDist z b = 0) :
    let L := Real.sqrt (M ^ 2 - ‖a - b‖ ^ 2) / 2
    let ra := ovalDist z a
    let rb := ovalDist z b
    let pa := -(z.im - a.im) * v.re + (z.re - a.re) * v.im
    let pb := -(z.im - b.im) * v.re + (z.re - b.re) * v.im
    0 < ra ∧ 0 < rb ∧ pa ≠ 0 ∧ pb ≠ 0 ∧
      pa / ra = pb / rb ∧ L ^ 2 / pa ^ 2 = M / ra - 1 ∧ pa * pb = L ^ 2 := by
  intro L ra rb pa pb
  have hra_pos : 0 < ra := lt_of_le_of_ne (ovalDist_nonneg z a) fun h0 ↦ by
    have hza : z = a := sub_eq_zero.mp (norm_eq_zero.mp (by rw [← ovalDist_def]; exact h0.symm))
    have hrb_eq : rb = ‖a - b‖ := by simp [rb, ovalDist_def, hza]
    linarith
  have hrb_pos : 0 < rb := lt_of_le_of_ne (ovalDist_nonneg z b) fun h0 ↦ by
    have hzb : z = b := sub_eq_zero.mp (norm_eq_zero.mp (by rw [← ovalDist_def]; exact h0.symm))
    have hra_eq : ra = ‖b - a‖ := by simp [ra, ovalDist_def, hzb]
    rw [norm_sub_rev] at hra_eq
    linarith
  set pca := (z.re - a.re) * v.re + (z.im - a.im) * v.im
  set pcb := (z.re - b.re) * v.re + (z.im - b.im) * v.im
  have hvsq : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h := complex_norm_sq_eq v; rw [hv, one_pow] at h; exact h.symm
  have hdab : ‖a - b‖ ^ 2 = (pca - pcb) ^ 2 + (pa - pb) ^ 2 := by
    have h1 := complex_norm_sq_eq (a - b)
    simp only [Complex.sub_re, Complex.sub_im] at h1
    have h2 : (pca - pcb) ^ 2 + (pa - pb) ^ 2 =
        ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
      dsimp [pca, pcb, pa, pb]; ring
    rw [h1, h2, hvsq, mul_one]
  have hpa_sq : pa ^ 2 + pca ^ 2 = ra ^ 2 := by
    have h := ovalDist_sq z a
    have h2 : pa ^ 2 + pca ^ 2 = ((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2) * (v.re ^ 2 + v.im ^ 2) :=
      by dsimp [pa, pca]; ring
    rw [h2, hvsq, mul_one, ← h]
  have hpb_sq : pb ^ 2 + pcb ^ 2 = rb ^ 2 := by
    have h := ovalDist_sq z b
    have h2 : pb ^ 2 + pcb ^ 2 = ((z.re - b.re) ^ 2 + (z.im - b.im) ^ 2) * (v.re ^ 2 + v.im ^ 2) :=
      by dsimp [pb, pcb]; ring
    rw [h2, hvsq, mul_one, ← h]
  have hLsq : 4 * L ^ 2 = M ^ 2 - ‖a - b‖ ^ 2 := by
    dsimp [L]; rw [div_pow, Real.sq_sqrt (by nlinarith [norm_nonneg (a - b)])]; ring
  obtain ⟨hpa, hpb, href, hped, hcov⟩ :=
    ellipse_pedal_algebra hra_pos hrb_pos (norm_nonneg _) hM hell hLsq hdab hpa_sq hpb_sq horth
  exact ⟨hra_pos, hrb_pos, hpa, hpb, href, hped, hcov⟩

/-- Curve corollary of `ellipse_pedal_equations`: any differentiable unit-speed curve `γ` tracing
points of `r(a) + r(b) = M` (`M > ‖a - b‖`) near `s` satisfies `p(a) p(b) = L^2` and
`L^2 / p(a)^2 = M / r(a) - 1`. -/
theorem ellipse_coval_of_curve {γ : ℝ → ℂ} {a b : ℂ} {M s : ℝ}
    (hM : ‖a - b‖ < M) (hγ : DifferentiableAt ℝ γ s) (hunit : ‖deriv γ s‖ = 1)
    (hell : ∀ᶠ t in 𝓝 s, ovalDist (γ t) a + ovalDist (γ t) b = M) :
    let L := Real.sqrt (M ^ 2 - ‖a - b‖ ^ 2) / 2
    curvePedalCoord γ a s * curvePedalCoord γ b s = L ^ 2 ∧
      L ^ 2 / curvePedalCoord γ a s ^ 2 = M / ovalDist (γ s) a - 1 := by
  intro L
  have hell_s := hell.self_of_nhds
  have hne_a : γ s ≠ a := fun h0 ↦ by
    have : ovalDist (γ s) a = 0 := by simp [h0]
    have : ovalDist (γ s) b = ‖a - b‖ := by simp [ovalDist_def, h0]
    linarith
  have hne_b : γ s ≠ b := fun h0 ↦ by
    have : ovalDist (γ s) b = 0 := by simp [h0]
    have hrb : ovalDist (γ s) a = ‖b - a‖ := by simp [ovalDist_def, h0]
    rw [norm_sub_rev] at hrb
    linarith
  have hd_sum := (hasDerivAt_ovalDist a hγ.hasDerivAt hne_a).add
    (hasDerivAt_ovalDist b hγ.hasDerivAt hne_b)
  have hsum_eq := (hd_sum.congr_of_eventuallyEq (hell.mono fun _ ht ↦ ht.symm)).unique
    (hasDerivAt_const s M)
  obtain ⟨_, _, _, _, _, hped, hcov⟩ := ellipse_pedal_equations hM hunit hell_s hsum_eq
  exact ⟨hcov, hped⟩

/-- Every line `t ↦ a + t • v` passing through `a` satisfies `p(a) = 0`. -/
theorem line_curvePedalCoord_eq_zero (a v : ℂ) (t : ℝ) :
    curvePedalCoord (fun u : ℝ ↦ a + u • v) a t = 0 := by
  have hd : HasDerivAt (fun u : ℝ ↦ a + u • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add a
  rw [curvePedalCoord_def, hd.deriv]
  simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  ring

/-- `pedalCoord p θ a = 0` iff `a` lies on the line `x sin θ - y cos θ = p`. -/
theorem pedalCoord_eq_zero_iff (p θ : ℝ) (a : ℂ) :
    pedalCoord p θ a = 0 ↔ a.re * Real.sin θ - a.im * Real.cos θ = p := by
  rw [pedalCoord_def]; constructor <;> intro h <;> linarith

/-- A circle `s ↦ a + R * exp (I * s / R)` (`R ≠ 0`) parameterized by arc length satisfies
`p(a) = R`. -/
theorem circle_curvePedalCoord_eq_radius (a : ℂ) {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    curvePedalCoord (fun u : ℝ ↦ a + (R : ℂ) * Complex.exp (Complex.I * ((u / R : ℝ) : ℂ))) a s =
      R := by
  have hu : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u / R : ℝ) : ℂ))
      (Complex.I * ((1 / R : ℝ) : ℂ)) s := by
    have h2 : HasDerivAt (fun u : ℝ ↦ ((u / R : ℝ) : ℂ)) ((1 / R : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).div_const R)
    simpa using h2.const_mul Complex.I
  have hcexp := (hu.cexp.const_mul (R : ℂ)).const_add a
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hderiv :
      deriv (fun u : ℝ ↦ a + (R : ℂ) * Complex.exp (Complex.I * ((u / R : ℝ) : ℂ))) s =
        Complex.I * Complex.exp (Complex.I * ((s / R : ℝ) : ℂ)) := by
    rw [hcexp.deriv]; push_cast; field_simp [hR']
  rw [curvePedalCoord_def, hderiv]
  set w := Complex.exp (Complex.I * ((s / R : ℝ) : ℂ))
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [show Complex.I * ((s / R : ℝ) : ℂ) = ((s / R : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I (s / R)
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h1 := complex_norm_sq_eq w; rw [hw, one_pow] at h1; exact h1.symm
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, zero_sub, zero_add, add_zero]
  calc -(a.im + R * w.im - a.im) * -w.im + (a.re + R * w.re - a.re) * w.re
      = R * (w.re ^ 2 + w.im ^ 2) := by ring
    _ = R := by rw [hwsq, mul_one]

/-- Equivalence `(p(a) - p(c))^2 = p(c)^2 - L^2 ↔ p(a) p(2c - a) = L^2` for `pedalCoord`. -/
theorem pedalCoord_ellipse_center_iff (p θ : ℝ) (a c : ℂ) (L : ℝ) :
    (pedalCoord p θ a - pedalCoord p θ c) ^ 2 = pedalCoord p θ c ^ 2 - L ^ 2 ↔
      pedalCoord p θ a * pedalCoord p θ (2 * c - a) = L ^ 2 := by
  simp only [pedalCoord_def, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
  constructor <;> intro h <;> nlinarith

/-- Same focus-and-center equivalence for `curvePedalCoord`. -/
theorem curvePedalCoord_ellipse_center_iff (γ : ℝ → ℂ) (s : ℝ) (a c : ℂ) (L : ℝ) :
    (curvePedalCoord γ a s - curvePedalCoord γ c s) ^ 2 =
        curvePedalCoord γ c s ^ 2 - L ^ 2 ↔
      curvePedalCoord γ a s * curvePedalCoord γ (2 * c - a) s = L ^ 2 := by
  simp only [curvePedalCoord_def, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
  constructor <;> intro h <;> nlinarith

/-! ### Comets and Non-Uniqueness of Coval Solutions -/

private theorem curvePedalCoord_tangentLine (z₀ v a : ℂ) (c t : ℝ) :
    curvePedalCoord (fun u : ℝ ↦ z₀ + (u - c) • v) a t =
      -(z₀.im - a.im) * v.re + (z₀.re - a.re) * v.im := by
  have hd : HasDerivAt (fun u : ℝ ↦ z₀ + (u - c) • v) v t := by
    simpa using (((hasDerivAt_id' t).sub_const c).smul_const v).const_add z₀
  rw [curvePedalCoord_def, hd.deriv]
  simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  ring

/-- Along any tangent line `t ↦ z₀ + t • v`, `curvePedalCoord` is constant in `t`. -/
theorem tangentLine_curvePedalCoord_const (z₀ v a : ℂ) (t : ℝ) :
    curvePedalCoord (fun u : ℝ ↦ z₀ + u • v) a t =
      -(z₀.im - a.im) * v.re + (z₀.re - a.re) * v.im := by
  simpa only [sub_zero] using curvePedalCoord_tangentLine z₀ v a 0 t

/-- Non-uniqueness of covals (Remark `remark10`): any tangent line attached at `s₀` to a solution
of `f(p(a₀), …, p(a_{m-1})) = 0` is itself a global coval solution on `ℝ`. -/
theorem tangentLine_isCoval (γ : ℝ → ℂ) (s₀ : ℝ) {m : ℕ} (a : Fin m → ℂ)
    (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ)
    (hs₀ : (fun j ↦ curvePedalCoord γ (a j) s₀) ∈ U ∧
      f (fun j ↦ curvePedalCoord γ (a j) s₀) = 0) :
    IsCoval (fun t : ℝ ↦ γ s₀ + (t - s₀) • deriv γ s₀) Set.univ a U f := by
  intro t _
  have hconst : ∀ j,
      curvePedalCoord (fun u : ℝ ↦ γ s₀ + (u - s₀) • deriv γ s₀) (a j) t =
        curvePedalCoord γ (a j) s₀ := fun j ↦ by
    rw [curvePedalCoord_tangentLine, curvePedalCoord_def]
  simp_rw [hconst]; exact hs₀

/-- Patchwork "comet" curve obtained by attaching the tangent ray at `s₀` to `γ`. -/
def cometCurve (γ : ℝ → ℂ) (s₀ : ℝ) (t : ℝ) : ℂ :=
  if t ≤ s₀ then γ t else γ s₀ + (t - s₀) • deriv γ s₀

theorem cometCurve_def (γ : ℝ → ℂ) (s₀ t : ℝ) :
    cometCurve γ s₀ t = if t ≤ s₀ then γ t else γ s₀ + (t - s₀) • deriv γ s₀ := by rfl

theorem cometCurve_apply_le (γ : ℝ → ℂ) {s₀ t : ℝ} (ht : t ≤ s₀) :
    cometCurve γ s₀ t = γ t := by rw [cometCurve_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem cometCurve_apply_gt (γ : ℝ → ℂ) {s₀ t : ℝ} (ht : s₀ < t) :
    cometCurve γ s₀ t = γ s₀ + (t - s₀) • deriv γ s₀ := by
  rw [cometCurve_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)

/-- The comet curve `cometCurve γ s₀` is differentiable at `s₀` with derivative `deriv γ s₀`. -/
theorem cometCurve_hasDerivAt_self {γ : ℝ → ℂ} {s₀ : ℝ} (hγ : DifferentiableAt ℝ γ s₀) :
    HasDerivAt (cometCurve γ s₀) (deriv γ s₀) s₀ := by
  have hleft : HasDerivWithinAt (cometCurve γ s₀) (deriv γ s₀) (Set.Iic s₀) s₀ :=
    hγ.hasDerivAt.hasDerivWithinAt.congr (fun _ ht ↦ cometCurve_apply_le γ ht)
      (cometCurve_apply_le γ le_rfl)
  have hline : HasDerivAt (fun u : ℝ ↦ γ s₀ + (u - s₀) • deriv γ s₀) (deriv γ s₀) s₀ := by
    simpa using (((hasDerivAt_id' s₀).sub_const s₀).smul_const (deriv γ s₀)).const_add (γ s₀)
  have hright : HasDerivWithinAt (cometCurve γ s₀) (deriv γ s₀) (Set.Ici s₀) s₀ :=
    hline.hasDerivWithinAt.congr (fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · rw [cometCurve_apply_le γ le_rfl, sub_self, zero_smul, add_zero]
      · exact cometCurve_apply_gt γ hlt)
      (by rw [cometCurve_apply_le γ le_rfl, sub_self, zero_smul, add_zero])
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hleft.union hright

/-- If `γ` is a coval on `I` and `s₀ ∈ I` with `γ` differentiable at `s₀`, then `cometCurve γ s₀`
is a coval on `(I ∩ Set.Iic s₀) ∪ Set.Ici s₀`. -/
theorem cometCurve_isCoval {γ : ℝ → ℂ} {I : Set ℝ} {s₀ : ℝ} {m : ℕ} (a : Fin m → ℂ)
    (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ)
    (hγ : DifferentiableAt ℝ γ s₀) (hs₀ : s₀ ∈ I) (hcoval : IsCoval γ I a U f) :
    IsCoval (cometCurve γ s₀) ((I ∩ Set.Iic s₀) ∪ Set.Ici s₀) a U f := by
  intro t ht
  rcases lt_trichotomy t s₀ with hlt | rfl | hgt
  · have htI : t ∈ I := ht.elim And.left fun hge ↦ absurd hge (not_le_of_gt hlt)
    have hev : cometCurve γ s₀ =ᶠ[𝓝 t] γ :=
      (eventually_le_nhds hlt).mono fun _ hu ↦ cometCurve_apply_le γ hu
    have hped : (fun j ↦ curvePedalCoord (cometCurve γ s₀) (a j) t) =
        (fun j ↦ curvePedalCoord γ (a j) t) := funext fun j ↦ by
      rw [curvePedalCoord_def, cometCurve_apply_le γ hlt.le, hev.deriv_eq, curvePedalCoord_def]
    simpa [hped] using hcoval t htI
  · have hderiv := (cometCurve_hasDerivAt_self hγ).deriv
    have hped : (fun j ↦ curvePedalCoord (cometCurve γ t) (a j) t) =
        (fun j ↦ curvePedalCoord γ (a j) t) := funext fun j ↦ by
      rw [curvePedalCoord_def, cometCurve_apply_le γ le_rfl, hderiv, curvePedalCoord_def]
    simpa [hped] using hcoval t hs₀
  · have hev : cometCurve γ s₀ =ᶠ[𝓝 t] (fun u : ℝ ↦ γ s₀ + (u - s₀) • deriv γ s₀) :=
      (eventually_gt_nhds hgt).mono fun _ hu ↦ cometCurve_apply_gt γ hu
    have hped : (fun j ↦ curvePedalCoord (cometCurve γ s₀) (a j) t) =
        (fun j ↦ curvePedalCoord γ (a j) s₀) := funext fun j ↦ by
      have htan := curvePedalCoord_tangentLine (γ s₀) (deriv γ s₀) (a j) s₀ t
      rw [curvePedalCoord_def] at htan
      rw [curvePedalCoord_def, cometCurve_apply_gt γ hgt, hev.deriv_eq, htan, curvePedalCoord_def]
    simpa [hped] using hcoval s₀ hs₀

/-! ### Slope Parameterization and Singular Solutions -/

/-- Slope-parameterized pedal coordinate `p(a) = ((x - a₁) m - (y - a₂)) / √(1 + m^2)`. -/
def pedalCoord_slope (a : ℂ) (x y m : ℝ) : ℝ :=
  ((x - a.re) * m - (y - a.im)) / Real.sqrt (1 + m ^ 2)

theorem pedalCoord_slope_def (a : ℂ) (x y m : ℝ) :
    pedalCoord_slope a x y m = ((x - a.re) * m - (y - a.im)) / Real.sqrt (1 + m ^ 2) := by rfl

/-- Bridge between `pedalCoord_slope` and `pedalCoord` when `m = sin θ / cos θ` and `cos θ > 0`. -/
theorem pedalCoord_slope_tan (a : ℂ) (x y θ : ℝ) (hcos : 0 < Real.cos θ) :
    pedalCoord_slope a x y (Real.sin θ / Real.cos θ) =
      pedalCoord (x * Real.sin θ - y * Real.cos θ) θ a := by
  have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = (1 / Real.cos θ) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hcos.ne']; linarith
  have hsqrt : Real.sqrt (1 + (Real.sin θ / Real.cos θ) ^ 2) = 1 / Real.cos θ := by
    rw [h1, Real.sqrt_sq (one_div_nonneg.mpr hcos.le)]
  rw [pedalCoord_slope_def, hsqrt, pedalCoord_def]
  field_simp [hcos.ne']; ring

/-- Derivative of `m ↦ pedalCoord_slope a x y m`. -/
theorem hasDerivAt_pedalCoord_slope (a : ℂ) (x y m : ℝ) :
    HasDerivAt (fun t ↦ pedalCoord_slope a x y t)
      (((x - a.re) + (y - a.im) * m) / ((1 + m ^ 2) * Real.sqrt (1 + m ^ 2))) m := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun t ↦ (x - a.re) * t - (y - a.im)) (x - a.re) m := by
    simpa using ((hasDerivAt_id' m).const_mul (x - a.re)).sub_const (y - a.im)
  have hden_in : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * m) m :=
    ((((hasDerivAt_id' m).pow 2).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hden := ((Real.hasDerivAt_sqrt hpos.ne').comp m hden_in).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine ((hnum.div hden hsqrt_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hpos.le
  simp only [Function.comp_apply]
  field_simp [hsqrt_pos.ne']
  rw [hsq]; ring

/-- Singular solution of `p(a) = 0`: vanishing of `p(a)` and `∂p(a)/∂m` forces `x + i y = a`. -/
theorem singularSolution_point_of_pedalCoord_eq_zero {a : ℂ} {x y m : ℝ}
    (h1 : pedalCoord_slope a x y m = 0)
    (h2 : deriv (fun t ↦ pedalCoord_slope a x y t) m = 0) :
    (⟨x, y⟩ : ℂ) = a := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr hpos
  have hden_pos : 0 < (1 + m ^ 2) * Real.sqrt (1 + m ^ 2) := mul_pos hpos hsqrt_pos
  rw [pedalCoord_slope_def, div_eq_zero_iff] at h1
  have hnum1 := h1.resolve_right hsqrt_pos.ne'
  rw [(hasDerivAt_pedalCoord_slope a x y m).deriv, div_eq_zero_iff] at h2
  have hnum2 := h2.resolve_right hden_pos.ne'
  have hsq : (x - a.re) ^ 2 + (y - a.im) ^ 2 =
      (x - a.re) * ((x - a.re) + (y - a.im) * m) -
        (y - a.im) * ((x - a.re) * m - (y - a.im)) := by ring
  rw [hnum1, hnum2] at hsq
  exact Complex.ext (by nlinarith) (by nlinarith)

/-- Differential equation polynomial for the ellipse coval `p(a) p(b) = L^2`. -/
def ellipseSlopePoly (a b : ℂ) (L x y m : ℝ) : ℝ :=
  ((x - a.re) * m - (y - a.im)) * ((x - b.re) * m - (y - b.im)) - L ^ 2 * (1 + m ^ 2)

theorem ellipseSlopePoly_def (a b : ℂ) (L x y m : ℝ) :
    ellipseSlopePoly a b L x y m =
      ((x - a.re) * m - (y - a.im)) * ((x - b.re) * m - (y - b.im)) - L ^ 2 * (1 + m ^ 2) := by rfl

/-- Bridge between `ellipseSlopePoly` and `pedalCoord_slope a * pedalCoord_slope b = L^2`. -/
theorem pedalCoord_slope_mul_eq_iff (a b : ℂ) (L x y m : ℝ) :
    pedalCoord_slope a x y m * pedalCoord_slope b x y m = L ^ 2 ↔
      ellipseSlopePoly a b L x y m = 0 := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  rw [pedalCoord_slope_def, pedalCoord_slope_def, ellipseSlopePoly_def,
    div_mul_div_comm, ← sq, Real.sq_sqrt hpos.le, div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Derivative of `m ↦ ellipseSlopePoly a b L x y m`. -/
theorem hasDerivAt_ellipseSlopePoly (a b : ℂ) (L x y m : ℝ) :
    HasDerivAt (fun t ↦ ellipseSlopePoly a b L x y t)
      (2 * m * ((x - a.re) * (x - b.re) - L ^ 2) -
        (x - a.re) * (y - b.im) - (x - b.re) * (y - a.im)) m := by
  have h := hasDerivAt_poly2 ((x - a.re) * (x - b.re) - L ^ 2)
    (-((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)))
    ((y - a.im) * (y - b.im) - L ^ 2) m
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  rw [ellipseSlopePoly_def]; ring

/-- Elimination of `m` from `ellipseSlopePoly` and its `m`-derivative yields the singular conic. -/
theorem ellipse_singularSolution_elimination {a b : ℂ} {L x y m : ℝ}
    (hf : ellipseSlopePoly a b L x y m = 0)
    (hdf : deriv (fun t ↦ ellipseSlopePoly a b L x y t) m = 0) :
    4 * ((x - a.re) * (x - b.re) - L ^ 2) * ((y - a.im) * (y - b.im) - L ^ 2) =
      ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)) ^ 2 := by
  rw [(hasDerivAt_ellipseSlopePoly a b L x y m).deriv] at hdf
  rw [ellipseSlopePoly_def] at hf
  have hq := quadratic_common_root_elim ((x - a.re) * (x - b.re) - L ^ 2)
    ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im))
    ((y - a.im) * (y - b.im) - L ^ 2) m (by linarith) (by linarith)
  linarith

/-- Corrected expanded singular quadric for the ellipse `p(a) p(b) = L^2` (using `a₁ b₂ - a₂ b₁`
instead of the paper's typo `a₁ b₂ - a₂ b₂`). -/
def ellipseSingularQuadric (a b : ℂ) (L x y : ℝ) : ℝ :=
  (4 * L ^ 2 + (a.im - b.im) ^ 2) * x ^ 2 -
    2 * (a.im - b.im) * (a.re - b.re) * x * y +
    (4 * L ^ 2 + (a.re - b.re) ^ 2) * y ^ 2 -
    2 * (2 * (a.re + b.re) * L ^ 2 - (a.im - b.im) * (a.re * b.im - a.im * b.re)) * x -
    2 * (2 * (a.im + b.im) * L ^ 2 + (a.re - b.re) * (a.re * b.im - a.im * b.re)) * y -
    4 * L ^ 4 + 4 * (a.re * b.re + a.im * b.im) * L ^ 2 + (a.re * b.im - a.im * b.re) ^ 2

theorem ellipseSingularQuadric_def (a b : ℂ) (L x y : ℝ) :
    ellipseSingularQuadric a b L x y =
      (4 * L ^ 2 + (a.im - b.im) ^ 2) * x ^ 2 -
        2 * (a.im - b.im) * (a.re - b.re) * x * y +
        (4 * L ^ 2 + (a.re - b.re) ^ 2) * y ^ 2 -
        2 * (2 * (a.re + b.re) * L ^ 2 - (a.im - b.im) * (a.re * b.im - a.im * b.re)) * x -
        2 * (2 * (a.im + b.im) * L ^ 2 + (a.re - b.re) * (a.re * b.im - a.im * b.re)) * y -
        4 * L ^ 4 + 4 * (a.re * b.re + a.im * b.im) * L ^ 2 + (a.re * b.im - a.im * b.re) ^ 2 :=
  by rfl

/-- Algebraic identity equating the discriminant elimination to `-ellipseSingularQuadric`. -/
theorem ellipse_singularSolution_quadric (a b : ℂ) (L x y : ℝ) :
    4 * ((x - a.re) * (x - b.re) - L ^ 2) * ((y - a.im) * (y - b.im) - L ^ 2) -
        ((x - a.re) * (y - b.im) + (x - b.re) * (y - a.im)) ^ 2 =
      -ellipseSingularQuadric a b L x y := by
  rw [ellipseSingularQuadric_def]; ring

/-- The quadratic discriminant `B_q^2 - 4 A_q C_q` of `ellipseSingularQuadric` is negative for
`L > 0`. -/
theorem ellipse_singularSolution_discriminant (a b : ℂ) {L : ℝ} (hL : 0 < L) :
    let Aq := 4 * L ^ 2 + (a.im - b.im) ^ 2
    let Bq := -2 * (a.im - b.im) * (a.re - b.re)
    let Cq := 4 * L ^ 2 + (a.re - b.re) ^ 2
    Bq ^ 2 - 4 * Aq * Cq = -16 * L ^ 2 * (4 * L ^ 2 + (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) ∧
      Bq ^ 2 - 4 * Aq * Cq < 0 := by
  intro Aq Bq Cq
  have heq :
      Bq ^ 2 - 4 * Aq * Cq = -16 * L ^ 2 * (4 * L ^ 2 + (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) :=
    by dsimp [Aq, Bq, Cq]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : 0 < 16 * L ^ 2 := by positivity
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im), sq_nonneg L]

/-- Disproof of the literal sign/index typo `a₁ b₂ - a₂ b₂` in the expanded quadric of §3.1. -/
theorem ellipse_singularQuadric_sign_disproof :
    ∃ a b : ℂ, ∃ L x y m : ℝ,
      0 < L ∧
      ellipseSlopePoly a b L x y m = 0 ∧
      deriv (fun t ↦ ellipseSlopePoly a b L x y t) m = 0 ∧
      (4 * L ^ 2 + (a.im - b.im) ^ 2) * x ^ 2 -
        2 * (a.im - b.im) * (a.re - b.re) * x * y +
        (4 * L ^ 2 + (a.re - b.re) ^ 2) * y ^ 2 -
        2 * (2 * (a.re + b.re) * L ^ 2 - (a.im - b.im) * (a.re * b.im - a.im * b.im)) * x -
        2 * (2 * (a.im + b.im) * L ^ 2 + (a.re - b.re) * (a.re * b.im - a.im * b.im)) * y -
        4 * L ^ 4 + 4 * (a.re * b.re + a.im * b.im) * L ^ 2 + (a.re * b.im - a.im * b.re) ^ 2 ≠
        0 := by
  refine ⟨3 * Complex.I, 5, 2, 1, 4, 0, by norm_num, ?_, ?_, ?_⟩
  · simp [ellipseSlopePoly_def]; norm_num
  · rw [(hasDerivAt_ellipseSlopePoly _ _ _ _ _ _).deriv]; simp; norm_num
  · simp; norm_num

/-- Corrected pedal coordinate along a line `y = α x + β`. -/
theorem lineSolution_pedalCoord_slope (a : ℂ) (x α β : ℝ) :
    pedalCoord_slope a x (α * x + β) α = (a.im - α * a.re - β) / Real.sqrt (1 + α ^ 2) := by
  rw [pedalCoord_slope_def]; congr 1; ring

/-- Disproof of the literal typo `a₁ - α a₁ - β` in the line-solution formula of §3.1. -/
theorem ellipse_lineSolution_pedalCoord_disproof :
    ∃ a : ℂ, ∃ x α β : ℝ,
      pedalCoord_slope a x (α * x + β) α ≠ (a.re - α * a.re - β) / Real.sqrt (1 + α ^ 2) := by
  refine ⟨Complex.I, 0, 0, 0, ?_⟩
  simp [pedalCoord_slope_def]

/-- Regular line solutions `y = α x + β` to `p(a) p(b) = L^2`. -/
theorem ellipse_lineSolution_iff (a b : ℂ) (L x α β : ℝ) :
    pedalCoord_slope a x (α * x + β) α * pedalCoord_slope b x (α * x + β) α = L ^ 2 ↔
      (a.re * b.re - L ^ 2) * α ^ 2 +
          ((a.re + b.re) * β - a.im * b.re - a.re * b.im) * α +
          (a.im - β) * (b.im - β) - L ^ 2 = 0 := by
  rw [lineSolution_pedalCoord_slope, lineSolution_pedalCoord_slope]
  have hpos : 0 < 1 + α ^ 2 := by positivity
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hpos.le, div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Differential equation polynomial for the cardioid coval `27 a^2 p = 4 p(a)^3` (`a : ℝ`). -/
def cardioidSlopePoly (a x y m : ℝ) : ℝ :=
  27 * a ^ 2 * (x * m - y) * (1 + m ^ 2) - 4 * ((x - a) * m - y) ^ 3

theorem cardioidSlopePoly_def (a x y m : ℝ) :
    cardioidSlopePoly a x y m =
      27 * a ^ 2 * (x * m - y) * (1 + m ^ 2) - 4 * ((x - a) * m - y) ^ 3 := by rfl

/-- Bridge from `27 a^2 p = 4 p(a)^3` in slope form to `cardioidSlopePoly a x y m = 0`. -/
theorem cardioid_pedalCoord_slope_iff (a x y m : ℝ) :
    27 * a ^ 2 * pedalCoord_slope 0 x y m = 4 * pedalCoord_slope (a : ℂ) x y m ^ 3 ↔
      cardioidSlopePoly a x y m = 0 := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hpos.le
  rw [pedalCoord_slope_def, pedalCoord_slope_def, cardioidSlopePoly_def]
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, Complex.ofReal_re, Complex.ofReal_im]
  rw [div_pow, show Real.sqrt (1 + m ^ 2) ^ 3 = (1 + m ^ 2) * Real.sqrt (1 + m ^ 2)
    by rw [pow_succ, hsq]]
  constructor
  · intro h
    have hmul := congrArg (· * ((1 + m ^ 2) * Real.sqrt (1 + m ^ 2))) h
    field_simp [hsqrt_pos.ne'] at hmul
    linear_combination hmul
  · intro h
    field_simp [hsqrt_pos.ne']
    linear_combination h

/-- Corrected expanded cubic form of `cardioidSlopePoly` (`27 * a^2 * x` linear coefficient). -/
theorem cardioidSlopePoly_eq (a x y m : ℝ) :
    cardioidSlopePoly a x y m =
      (4 * a - x) * (2 * x + a) ^ 2 * m ^ 3 -
        3 * y * (2 * x + a) * (5 * a - 2 * x) * m ^ 2 +
        (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x)) * m -
        (27 * a ^ 2 - 4 * y ^ 2) * y := by
  rw [cardioidSlopePoly_def]; ring

/-- Derivative of `m ↦ cardioidSlopePoly a x y m`. -/
theorem hasDerivAt_cardioidSlopePoly (a x y m : ℝ) :
    HasDerivAt (fun t ↦ cardioidSlopePoly a x y t)
      (3 * (4 * a - x) * (2 * x + a) ^ 2 * m ^ 2 -
        6 * y * (2 * x + a) * (5 * a - 2 * x) * m +
        (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x))) m := by
  have h := hasDerivAt_poly3 ((4 * a - x) * (2 * x + a) ^ 2)
    (-3 * y * (2 * x + a) * (5 * a - 2 * x))
    (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x)) (-(27 * a ^ 2 - 4 * y ^ 2) * y) m
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  rw [cardioidSlopePoly_eq]; ring

/-- Disproof of the literal missing `* x` typo on `27 a^2` in the cardioid equation of §3.1. -/
theorem cardioid_slopeCubic_disproof :
    ∃ a x y m : ℝ,
      cardioidSlopePoly a x y m = 0 ∧
      deriv (fun t ↦ cardioidSlopePoly a x y t) m = 0 ∧
      (4 * a - x) * (2 * x + a) ^ 2 * m ^ 3 -
        3 * y * (2 * x + a) * (5 * a - 2 * x) * m ^ 2 +
        (27 * a ^ 2 + 12 * y ^ 2 * (a - x)) * m -
        (27 * a ^ 2 - 4 * y ^ 2) * y ≠ 0 := by
  refine ⟨1, 0, 2, 1, ?_, ?_, ?_⟩
  · rw [cardioidSlopePoly_def]; norm_num
  · rw [(hasDerivAt_cardioidSlopePoly 1 0 2 1).deriv]; norm_num
  · norm_num

/-- Implicit cardioid polynomial `(x^2 + y^2)^2 - 4 a x (x^2 + y^2) - 4 a^2 y^2`. -/
def cardioidImplicitPoly (a x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) ^ 2 - 4 * a * x * (x ^ 2 + y ^ 2) - 4 * a ^ 2 * y ^ 2

theorem cardioidImplicitPoly_def (a x y : ℝ) :
    cardioidImplicitPoly a x y =
      (x ^ 2 + y ^ 2) ^ 2 - 4 * a * x * (x ^ 2 + y ^ 2) - 4 * a ^ 2 * y ^ 2 := by rfl

/-- Discriminant of the cubic `A m^3 + B m^2 + C m + D`. -/
def cubicDiscriminant (A B C D : ℝ) : ℝ :=
  B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D

theorem cubicDiscriminant_def (A B C D : ℝ) :
    cubicDiscriminant A B C D =
      B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D :=
  by rfl

private theorem cubic_common_root_discriminant_eq_zero (A B C D m : ℝ)
    (hf : A * m ^ 3 + B * m ^ 2 + C * m + D = 0)
    (hdf : 3 * A * m ^ 2 + 2 * B * m + C = 0) :
    cubicDiscriminant A B C D = 0 := by
  rw [cubicDiscriminant_def]
  by_cases hA : A = 0
  · subst hA
    have hcd := quadratic_common_root_elim B (-C) D m (by linarith) (by linarith)
    linear_combination B ^ 2 * hcd
  · set u := B ^ 2 - 3 * A * C; set v := B * C - 9 * A * D; set w := C ^ 2 - 3 * B * D
    have hr1 : B * m ^ 2 + 2 * C * m + 3 * D = 0 := by linear_combination 3 * hf - m * hdf
    have hr2 : 2 * u * m + v = 0 := by
      dsimp [u, v]; linear_combination B * hdf - 3 * A * hr1
    by_cases hu : u = 0
    · have hv : v = 0 := by rw [hu] at hr2; linarith
      have hid : v ^ 2 - 4 * u * w =
          -3 * (B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 +
            18 * A * B * C * D) := by dsimp [u, v, w]; ring
      rw [hu, hv] at hid; linarith
    · have hid : 3 * A * v ^ 2 - 4 * B * u * v + 4 * C * u ^ 2 =
          -9 * A * (B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 +
            18 * A * B * C * D) := by dsimp [u, v]; ring
      have hsub : 3 * A * v ^ 2 - 4 * B * u * v + 4 * C * u ^ 2 =
          4 * u ^ 2 * (3 * A * m ^ 2 + 2 * B * m + C) := by
        rw [show v = -2 * u * m by linarith]; ring
      rw [hdf, mul_zero] at hsub
      exact (mul_eq_zero.mp (by linarith : -9 * A * (B ^ 2 * C ^ 2 - 4 * A * C ^ 3 -
        4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D) = 0)).resolve_left (by simp [hA])

/-- Exact factorization of the discriminant of the cardioid slope cubic. -/
theorem cardioid_discriminant_eq (a x y : ℝ) :
    cubicDiscriminant ((4 * a - x) * (2 * x + a) ^ 2)
        (-3 * y * (2 * x + a) * (5 * a - 2 * x))
        (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x)) (-(27 * a ^ 2 - 4 * y ^ 2) * y) =
      78732 * a ^ 6 * (2 * x + a) ^ 2 * cardioidImplicitPoly a x y := by
  rw [cubicDiscriminant_def, cardioidImplicitPoly_def]; ring

/-- Every point on the cardioid makes the cubic discriminant vanish. -/
theorem cardioid_discriminant_eq_zero_of_cardioid {a x y : ℝ}
    (hcard : cardioidImplicitPoly a x y = 0) :
    cubicDiscriminant ((4 * a - x) * (2 * x + a) ^ 2)
        (-3 * y * (2 * x + a) * (5 * a - 2 * x))
        (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x)) (-(27 * a ^ 2 - 4 * y ^ 2) * y) = 0 := by
  rw [cardioid_discriminant_eq, hcard, mul_zero]

/-- Eliminating `m` from the cardioid slope cubic and its `m`-derivative yields the cardioid
implicit equation (`a ≠ 0`). -/
theorem cardioid_of_singularSolution {a x y m : ℝ} (ha : a ≠ 0)
    (hf : cardioidSlopePoly a x y m = 0)
    (hdf : deriv (fun t ↦ cardioidSlopePoly a x y t) m = 0) :
    cardioidImplicitPoly a x y = 0 := by
  rw [cardioidSlopePoly_eq] at hf
  rw [(hasDerivAt_cardioidSlopePoly a x y m).deriv] at hdf
  have hdisc := cubic_common_root_discriminant_eq_zero ((4 * a - x) * (2 * x + a) ^ 2)
    (-3 * y * (2 * x + a) * (5 * a - 2 * x)) (27 * a ^ 2 * x + 12 * y ^ 2 * (a - x))
    (-(27 * a ^ 2 - 4 * y ^ 2) * y) m (by linear_combination hf) (by linear_combination hdf)
  rw [cardioid_discriminant_eq] at hdisc
  have h2x : 2 * x + a ≠ 0 := fun h0 ↦ by
    have hx : x = -a / 2 := by linarith
    rw [h0] at hf hdf
    have hC0 : 27 * a ^ 2 * x + 12 * y ^ 2 * (a - x) = 0 := by linear_combination hdf
    have hD0 : (27 * a ^ 2 - 4 * y ^ 2) * y = 0 := by linear_combination -hf + m * hC0
    have hy2 : 4 * y ^ 2 = 3 * a ^ 2 := by
      rw [hx] at hC0
      linarith [(mul_eq_zero.mp (by linarith : 9 * a * (4 * y ^ 2 - 3 * a ^ 2) = 0)).resolve_left
        (by simp [ha])]
    have hy0 : y = 0 :=
      (mul_eq_zero.mp (by linear_combination hD0 + y * hy2 : 24 * a ^ 2 * y = 0)).resolve_left
        (by positivity)
    rw [hy0] at hy2
    exact ha (sq_eq_zero_iff.mp (by linarith))
  exact (mul_eq_zero.mp hdisc).resolve_left (by positivity)

/-! ### From Oval and Coval Equations to Pedal Equations (`f'(r^2) = g'(p)`) -/

/-- Proposition: if a curve satisfies both `r(a)^2 = f(r^2)` and `p(a) = g(p)` near `s` with
nonzero contrapedal coordinate `p_c(0)` and nonzero curvature `κ`, then `f'(r^2) = g'(p)`. -/
theorem pedal_eq_of_oval_coval {γ : ℝ → ℂ} {θ : ℝ → ℝ} {f g : ℝ → ℝ} {a : ℂ} {s κ f' g' : ℝ}
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ ⟨Real.cos (θ t), Real.sin (θ t)⟩ t) (hθ : HasDerivAt θ κ s)
    (hf : HasDerivAt f f' (ovalDist (γ s) 0 ^ 2)) (hg : HasDerivAt g g' (curvePedalCoord γ 0 s))
    (h_oval : ∀ᶠ t in 𝓝 s, ovalDist (γ t) a ^ 2 = f (ovalDist (γ t) 0 ^ 2))
    (h_coval : ∀ᶠ t in 𝓝 s, curvePedalCoord γ a t = g (curvePedalCoord γ 0 t))
    (hpc : curveContrapedalCoord γ 0 s ≠ 0) (hκ : κ ≠ 0) : f' = g' := by
  have hγs := hγ.self_of_nhds
  have hr_a2 : HasDerivAt (fun t ↦ ovalDist (γ t) a ^ 2) (2 * curveContrapedalCoord γ a s) s := by
    rw [curveContrapedalCoord_def, hγs.deriv]
    exact (((deriv_ovalDist_sq_div_two a hγs).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; ring)).congr_deriv (by ring)
  have hr_02 : HasDerivAt (fun t ↦ ovalDist (γ t) 0 ^ 2) (2 * curveContrapedalCoord γ 0 s) s := by
    rw [curveContrapedalCoord_def, hγs.deriv]
    exact (((deriv_ovalDist_sq_div_two 0 hγs).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only; ring)).congr_deriv (by ring)
  have heq_f := hr_a2.unique ((hf.comp s hr_02).congr_of_eventuallyEq h_oval)
  have heq_g := (hasDerivAt_curvePedalCoord a hγ hθ).unique
    ((hg.comp s (hasDerivAt_curvePedalCoord 0 hγ hθ)).congr_of_eventuallyEq h_coval)
  have hf_val : curveContrapedalCoord γ a s = f' * curveContrapedalCoord γ 0 s := by linarith
  have hg_val : curveContrapedalCoord γ a s = g' * curveContrapedalCoord γ 0 s :=
    mul_left_cancel₀ hκ (by linarith)
  exact mul_right_cancel₀ hpc (hf_val.symm.trans hg_val)

/-- Derivative of `x ↦ (M - √x)^2` for `x > 0`. -/
theorem hasDerivAt_ellipse_oval_fn (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (M - Real.sqrt t) ^ 2) (1 - M / Real.sqrt x) x := by
  have hpow := ((Real.hasDerivAt_sqrt hx.ne').const_sub M).pow 2
  refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hs0]; ring

/-- Derivative of `x ↦ L^2 / x` for `x ≠ 0`. -/
theorem hasDerivAt_ellipse_coval_fn (L : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ L ^ 2 / t) (-(L ^ 2 / x ^ 2)) x := by
  have h := (hasDerivAt_inv hx).const_mul (L ^ 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  dsimp only; rw [div_eq_mul_inv]

/-- Example: ellipse pedal equation `L^2 / p^2 = M / r - 1` deduced from `r + r(a) = M` and
`p p(a) = L^2`. -/
theorem ellipse_pedal_eq_of_oval_coval {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a : ℂ} {M L s κ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ ⟨Real.cos (θ t), Real.sin (θ t)⟩ t) (hθ : HasDerivAt θ κ s)
    (h_oval : ∀ᶠ t in 𝓝 s, ovalDist (γ t) 0 + ovalDist (γ t) a = M)
    (h_coval : ∀ᶠ t in 𝓝 s, curvePedalCoord γ 0 t * curvePedalCoord γ a t = L ^ 2)
    (hr0 : 0 < ovalDist (γ s) 0) (hp0 : curvePedalCoord γ 0 s ≠ 0)
    (hpc : curveContrapedalCoord γ 0 s ≠ 0) (hκ : κ ≠ 0) :
    L ^ 2 / curvePedalCoord γ 0 s ^ 2 = M / ovalDist (γ s) 0 - 1 := by
  have hr_ev : ∀ᶠ t in 𝓝 s, ovalDist (γ t) a ^ 2 = (M - Real.sqrt (ovalDist (γ t) 0 ^ 2)) ^ 2 :=
    h_oval.mono fun t ht ↦ by
      rw [Real.sqrt_sq (ovalDist_nonneg (γ t) 0), show ovalDist (γ t) a = M - ovalDist (γ t) 0
        from by linarith]
  have hp_ev_ne := (hasDerivAt_curvePedalCoord 0 hγ hθ).continuousAt.eventually_ne hp0
  have hp_ev : ∀ᶠ t in 𝓝 s, curvePedalCoord γ a t = L ^ 2 / curvePedalCoord γ 0 t := by
    filter_upwards [h_coval, hp_ev_ne] with t ht hne
    exact eq_div_of_mul_eq hne (by linarith)
  have heq := pedal_eq_of_oval_coval hγ hθ (hasDerivAt_ellipse_oval_fn M (pow_pos hr0 2))
    (hasDerivAt_ellipse_coval_fn L hp0) hr_ev hp_ev hpc hκ
  rw [Real.sqrt_sq hr0.le] at heq; linarith

/-- Equivalence between the implicit cardioid equation and its oval equation `r(a)^2 = 2 a r + a^2`
for `a > 0`. -/
theorem cardioid_cartesian_iff_oval {a : ℝ} (ha : 0 < a) (z : ℂ) :
    cardioidImplicitPoly a z.re z.im = 0 ↔
      ovalDist z (a : ℂ) ^ 2 = 2 * a * ovalDist z 0 + a ^ 2 := by
  rw [cardioidImplicitPoly_def, ovalDist_sq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  set r := ovalDist z 0
  have hr_nn : 0 ≤ r := ovalDist_nonneg z 0
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [ovalDist_sq]; simp
  rw [show (z.re - a) ^ 2 + z.im ^ 2 = r ^ 2 - 2 * a * z.re + a ^ 2 by rw [hr_sq]; ring]
  rw [show (z.re ^ 2 + z.im ^ 2) ^ 2 - 4 * a * z.re * (z.re ^ 2 + z.im ^ 2) -
      4 * a ^ 2 * z.im ^ 2 = (r ^ 2 - 2 * a * z.re) ^ 2 - (2 * a * r) ^ 2
    by rw [mul_pow, mul_pow, hr_sq]; ring]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith :
        (r ^ 2 - 2 * a * z.re - 2 * a * r) * (r ^ 2 - 2 * a * z.re + 2 * a * r) = 0) with h1 | h2
    · linarith
    · have hle : z.re ≤ r := by
        have hsq : z.re ^ 2 ≤ r ^ 2 := by rw [hr_sq]; linarith [sq_nonneg z.im]
        nlinarith [hr_nn]
      have hnonneg : 0 ≤ r - z.re := sub_nonneg.mpr hle
      have hr0 : r = 0 := by nlinarith
      have hre0 : z.re = 0 := by
        have : z.re ^ 2 + z.im ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
        nlinarith [sq_nonneg z.im]
      rw [hr0, hre0]; ring
  · intro h; rw [show r ^ 2 - 2 * a * z.re = 2 * a * r by linarith]; ring

/-- Derivative of `x ↦ 2 a √x + a^2` for `x > 0`. -/
theorem hasDerivAt_cardioid_oval_fn (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ 2 * a * Real.sqrt t + a ^ 2) (a / Real.sqrt x) x := by
  have h := ((Real.hasDerivAt_sqrt hx.ne').const_mul (2 * a)).add_const (a ^ 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hs0]

/-- Derivative of `x ↦ ((27 a^2 / 4) * x) ^ (1 / 3)` for `a ≠ 0`, `x > 0`. -/
theorem hasDerivAt_cardioid_coval_fn {a x : ℝ} (ha : a ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun t ↦ ((27 * a ^ 2 / 4) * t) ^ (1 / 3 : ℝ))
      ((9 * a ^ 2 / 4) * ((27 * a ^ 2 / 4) * x) ^ (-2 / 3 : ℝ)) x := by
  have hc : 0 < 27 * a ^ 2 / 4 := by positivity
  have hmul : HasDerivAt (fun t : ℝ ↦ (27 * a ^ 2 / 4) * t) (27 * a ^ 2 / 4) x := by
    simpa using (hasDerivAt_id' x).const_mul (27 * a ^ 2 / 4)
  have hrpow := ((Real.hasDerivAt_rpow_const (Or.inl (mul_pos hc hx).ne')
    (p := (1 / 3 : ℝ))).comp x hmul).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hrpow.congr_deriv ?_
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]; ring

/-- Simplifying `a / r = (9 a^2 / 4) * ((27 a^2 / 4) p)^(-2/3)` to `r^3 = 4 a p^2`. -/
theorem cardioid_pedal_eq_iff {a r p : ℝ} (ha : 0 < a) (hr : 0 < r) (hp : 0 < p) :
    a / r = (9 * a ^ 2 / 4) * ((27 * a ^ 2 / 4) * p) ^ (-2 / 3 : ℝ) ↔ r ^ 3 = 4 * a * p ^ 2 := by
  set u := (27 * a ^ 2 / 4) * p
  have hu : 0 < u := by positivity
  have hneg : u ^ (-2 / 3 : ℝ) = (u ^ (2 / 3 : ℝ))⁻¹ := by
    rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hu.le]
  have h23_pos : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
  have hcube : (u ^ (2 / 3 : ℝ)) ^ 3 = u ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hiff1 : a / r = (9 * a ^ 2 / 4) * u ^ (-2 / 3 : ℝ) ↔
      (a / r) * u ^ (2 / 3 : ℝ) = 9 * a ^ 2 / 4 := by
    rw [hneg]; constructor <;> intro h <;> [rw [h]; rw [← h]] <;> field_simp [h23_pos.ne']
  rw [hiff1]
  have hiff2 : (a / r) * u ^ (2 / 3 : ℝ) = 9 * a ^ 2 / 4 ↔
      ((a / r) * u ^ (2 / 3 : ℝ)) ^ 3 = (9 * a ^ 2 / 4) ^ 3 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).symm
  rw [hiff2, mul_pow, hcube, show (a / r) ^ 3 * u ^ 2 = (729 * a ^ 7 * p ^ 2) / (16 * r ^ 3)
      by dsimp [u]; field_simp [hr.ne']; ring,
    show (9 * a ^ 2 / 4 : ℝ) ^ 3 = (729 * a ^ 6) / 64 by ring,
    div_eq_div_iff (by positivity) (by norm_num)]
  have ha6 : 729 * a ^ 6 ≠ 0 := by positivity
  constructor
  · intro h; exact (mul_left_cancel₀ ha6 (by linarith : (729 * a ^ 6) * (4 * a * p ^ 2) =
      (729 * a ^ 6) * r ^ 3)).symm
  · intro h; calc 729 * a ^ 7 * p ^ 2 * 64 = (729 * a ^ 6) * (4 * a * p ^ 2) * 16 := by ring
      _ = (729 * a ^ 6) * r ^ 3 * 16 := by rw [h]
      _ = 729 * a ^ 6 * (16 * r ^ 3) := by ring

/-- Example: the cardioid pedal equation `r^3 = 4 a p^2` deduced from the cardioid oval and coval
equations via `pedal_eq_of_oval_coval`. -/
theorem cardioid_pedal_eq_of_oval_coval {γ : ℝ → ℂ} {θ : ℝ → ℝ} {a s κ : ℝ} (ha : 0 < a)
    (hγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ ⟨Real.cos (θ t), Real.sin (θ t)⟩ t) (hθ : HasDerivAt θ κ s)
    (h_oval : ∀ᶠ t in 𝓝 s, cardioidImplicitPoly a (γ t).re (γ t).im = 0)
    (h_coval : ∀ᶠ t in 𝓝 s,
      27 * a ^ 2 * curvePedalCoord γ 0 t = 4 * curvePedalCoord γ (a : ℂ) t ^ 3)
    (hr0 : 0 < ovalDist (γ s) 0) (hp0 : 0 < curvePedalCoord γ 0 s)
    (hpa_pos : 0 ≤ curvePedalCoord γ (a : ℂ) s)
    (hpc : curveContrapedalCoord γ 0 s ≠ 0) (hκ : κ ≠ 0) :
    ovalDist (γ s) 0 ^ 3 = 4 * a * curvePedalCoord γ 0 s ^ 2 := by
  have hr_ev : ∀ᶠ t in 𝓝 s,
      ovalDist (γ t) (a : ℂ) ^ 2 = 2 * a * Real.sqrt (ovalDist (γ t) 0 ^ 2) + a ^ 2 := by
    filter_upwards [h_oval] with t ht
    have hcard := (cardioid_cartesian_iff_oval ha (γ t)).mp ht
    rwa [Real.sqrt_sq (ovalDist_nonneg (γ t) 0)]
  have hp_ev_pos := (hasDerivAt_curvePedalCoord 0 hγ hθ).continuousAt.eventually (lt_mem_nhds hp0)
  have hpa_pos_s : 0 < curvePedalCoord γ (a : ℂ) s := by
    have hpos : 0 < 27 * a ^ 2 * curvePedalCoord γ 0 s := by positivity
    rw [h_coval.self_of_nhds] at hpos
    by_contra hle; push Not at hle; rw [le_antisymm hle hpa_pos] at hpos; norm_num at hpos
  have hpa_ev_pos := (hasDerivAt_curvePedalCoord (a : ℂ) hγ hθ).continuousAt.eventually
    (lt_mem_nhds hpa_pos_s)
  have hp_ev : ∀ᶠ t in 𝓝 s,
      curvePedalCoord γ (a : ℂ) t = ((27 * a ^ 2 / 4) * curvePedalCoord γ 0 t) ^ (1 / 3 : ℝ) := by
    filter_upwards [h_coval, hp_ev_pos, hpa_ev_pos] with t ht _ hpat
    rw [← show curvePedalCoord γ (a : ℂ) t ^ 3 = (27 * a ^ 2 / 4) * curvePedalCoord γ 0 t
        by linarith,
      ← Real.rpow_natCast (curvePedalCoord γ (a : ℂ) t) 3, ← Real.rpow_mul hpat.le]
    norm_num
  have heq := pedal_eq_of_oval_coval hγ hθ (hasDerivAt_cardioid_oval_fn a (pow_pos hr0 2))
    (hasDerivAt_cardioid_coval_fn ha.ne' hp0) hr_ev hp_ev hpc hκ
  rw [Real.sqrt_sq hr0.le] at heq
  exact (cardioid_pedal_eq_iff ha hr0 hp0).mp heq

/-! ### Coval Principle of Triangulation -/

/-- The $4 \times 4$ coval triangulation matrix. -/
def covalTriangMatrix (p θ : ℝ) (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![(pedalCoord p θ a : ℂ), (pedalCoord p θ b : ℂ),
      (pedalCoord p θ c : ℂ), (pedalCoord p θ d : ℂ)],
    ![1, 1, 1, 1], ![a, b, c, d], ![star a, star b, star c, star d]]

theorem covalTriangMatrix_def (p θ : ℝ) (a b c d : ℂ) :
    covalTriangMatrix p θ a b c d =
      ![![(pedalCoord p θ a : ℂ), (pedalCoord p θ b : ℂ),
          (pedalCoord p θ c : ℂ), (pedalCoord p θ d : ℂ)],
        ![1, 1, 1, 1], ![a, b, c, d], ![star a, star b, star c, star d]] := by rfl

/-- Proposition (`triangprincgen`): the $4 \times 4$ coval triangulation determinant vanishes
identically for all `p, θ : ℝ` and `a, b, c, d : ℂ`. -/
theorem covalTriangDet_eq_zero (p θ : ℝ) (a b c d : ℂ) :
    (covalTriangMatrix p θ a b c d).det = 0 := by
  let M := covalTriangMatrix p θ a b c d
  let c₁ : ℂ := -(p : ℂ)
  let c₂ : ℂ := -(Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I))
  let c₃ : ℂ := Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)
  have hpt : ∀ w : ℂ, (pedalCoord p θ w : ℂ) + c₁ + c₂ * w + c₃ * star w = 0 := fun w ↦ by
    rw [ofReal_pedalCoord_eq]; dsimp [c₁, c₂, c₃]; field_simp [Complex.I_ne_zero]; ring
  have hrow : (1 : ℂ) • M 0 + c₁ • M 1 + c₂ • M 2 + c₃ • M 3 = 0 := by
    ext j
    fin_cases j <;> simpa [M, covalTriangMatrix_def, add_assoc] using hpt _
  have hdep : ¬ LinearIndependent ℂ M := fun hli ↦ by
    have hsum : (∑ i : Fin 4, ![1, c₁, c₂, c₃] i • M i) = 0 := by
      rw [Fin.sum_univ_four]; simpa [add_assoc] using hrow
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, c₁, c₂, c₃] hsum 0
    norm_num at h0
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hdep

/-- The $3 \times 3$ coval triangulation matrix for collinear poles `a, b, c`. -/
def covalCollinearTriangMatrix (p θ : ℝ) (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(pedalCoord p θ a : ℂ), (pedalCoord p θ b : ℂ), (pedalCoord p θ c : ℂ)],
    ![1, 1, 1], ![a, b, c]]

theorem covalCollinearTriangMatrix_def (p θ : ℝ) (a b c : ℂ) :
    covalCollinearTriangMatrix p θ a b c =
      ![![(pedalCoord p θ a : ℂ), (pedalCoord p θ b : ℂ), (pedalCoord p θ c : ℂ)],
        ![1, 1, 1], ![a, b, c]] := by rfl

/-- Explicit determinant of `covalCollinearTriangMatrix`. -/
theorem det_covalCollinearTriangMatrix (p θ : ℝ) (a b c : ℂ) :
    (covalCollinearTriangMatrix p θ a b c).det =
      (pedalCoord p θ a : ℂ) * (c - b) + (pedalCoord p θ b : ℂ) * (a - c) +
        (pedalCoord p θ c : ℂ) * (b - a) := by
  rw [covalCollinearTriangMatrix_def]
  refine (Matrix.det_fin_three _).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- General collinearity form of Proposition (`triangprinc`): if `a, b, c` are collinear over `ℝ`,
the $3 \times 3$ triangulation determinant vanishes. -/
theorem covalCollinearTriangDet_eq_zero_of_collinear (p θ : ℝ) {a b c : ℂ}
    (hcol : Collinear ℝ ({a, b, c} : Set ℂ)) :
    (covalCollinearTriangMatrix p θ a b c).det = 0 := by
  rw [collinear_iff_of_mem (s := ({a, b, c} : Set ℂ)) (p₀ := a) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv b (by simp); obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hped : ∀ r : ℝ, (pedalCoord p θ (r • v +ᵥ a) : ℂ) =
      (pedalCoord p θ a : ℂ) + (r : ℂ) * ((Real.cos θ * v.im - Real.sin θ * v.re : ℝ) : ℂ) := by
    intro r
    have him : ((r • v +ᵥ a : ℂ)).im = a.im + r * v.im := by
      simp [vadd_eq_add, Complex.real_smul, add_comm]
    have hre : ((r • v +ᵥ a : ℂ)).re = a.re + r * v.re := by
      simp [vadd_eq_add, Complex.real_smul, add_comm]
    rw [pedalCoord_def, pedalCoord_def, him, hre]; push_cast; ring
  let M := covalCollinearTriangMatrix p θ a b c
  let k : ℂ := ((Real.cos θ * v.im - Real.sin θ * v.re : ℝ) : ℂ)
  let c₂ : ℂ := if v = 0 then 0 else -(k / v)
  let c₁ : ℂ := -(pedalCoord p θ a : ℂ) - c₂ * a
  have hpt : ∀ (q : ℂ) (r : ℝ), q = r • v +ᵥ a → (pedalCoord p θ q : ℂ) + c₁ + c₂ * q = 0 := by
    intro q r hq; rw [hq, hped r]
    by_cases hv0 : v = 0
    · simp [c₁, c₂, hv0]
    · simp only [vadd_eq_add, Complex.real_smul]
      dsimp [c₁, c₂, k]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv0 h))]
      field_simp [hv0]; ring
  have hrow : (1 : ℂ) • M 0 + c₁ • M 1 + c₂ • M 2 = 0 := by
    ext j; fin_cases j
    · simpa [M, covalCollinearTriangMatrix_def] using hpt a 0 (by simp)
    · simpa [M, covalCollinearTriangMatrix_def] using hpt b r₁ hr₁
    · simpa [M, covalCollinearTriangMatrix_def] using hpt c r₂ hr₂
  have hdep : ¬ LinearIndependent ℂ M := fun hli ↦ by
    have hsum : (∑ i : Fin 3, ![1, c₁, c₂] i • M i) = 0 := by
      rw [Fin.sum_univ_three]; simpa [add_assoc] using hrow
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, c₁, c₂] hsum 0
    norm_num at h0
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hdep

/-- Proposition (`triangprinc`): if `b = β a` and `c = γ a` for `β, γ : ℝ`, then the $3 \times 3$
coval triangulation determinant vanishes. -/
theorem covalCollinearTriangDet_eq_zero (p θ : ℝ) (a : ℂ) (β γ : ℝ) :
    (covalCollinearTriangMatrix p θ a ((β : ℂ) * a) ((γ : ℂ) * a)).det = 0 := by
  apply covalCollinearTriangDet_eq_zero_of_collinear
  rw [collinear_iff_of_mem (s := ({a, (β : ℂ) * a, (γ : ℂ) * a} : Set ℂ)) (p₀ := a) (by simp)]
  refine ⟨a, fun q hq ↦ ?_⟩
  rcases hq with rfl | hq | hq
  · exact ⟨0, by simp⟩
  · exact ⟨β - 1, by rw [hq]; simp only [vadd_eq_add, Complex.real_smul]; push_cast; ring⟩
  · have hq' : q = (γ : ℂ) * a := by simpa using hq
    exact ⟨γ - 1, by rw [hq']; simp only [vadd_eq_add, Complex.real_smul]; push_cast; ring⟩

/-- Example: changing poles from `±1` to center `0` and focus `1` in the ellipse coval. -/
theorem ellipse_center_focus_coval_of_foci (p θ L : ℝ) :
    pedalCoord p θ (-1) = 2 * p - pedalCoord p θ 1 ∧
      (pedalCoord p θ 1 * pedalCoord p θ (-1) = L ↔
        2 * p * pedalCoord p θ 1 - pedalCoord p θ 1 ^ 2 = L) := by
  have hdet' : (covalCollinearTriangMatrix p θ 1 (-1) 0).det = 0 := by
    simpa using covalCollinearTriangDet_eq_zero p θ 1 (-1) 0
  rw [det_covalCollinearTriangMatrix] at hdet'
  have hre := congrArg Complex.re hdet'
  simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.neg_re, pedalCoord_zero] at hre
  have hlin : pedalCoord p θ (-1) = 2 * p - pedalCoord p θ 1 := by linarith
  refine ⟨hlin, ?_⟩
  rw [hlin]; constructor <;> intro h <;> linarith

/-- Example: changing poles of `p(1) p(-1) = L` to the ellipse vertices `x₀ = -√(1 + L)` and
`x₁ = √(1 + L)`. -/
theorem ellipse_vertices_coval_of_foci (p θ : ℝ) {L : ℝ} (hL : -1 < L) :
    let x₀ := -Real.sqrt (1 + L); let x₁ := Real.sqrt (1 + L)
    pedalCoord p θ 1 =
        (pedalCoord p θ (x₀ : ℂ) * (x₁ - 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ - 1)) / (x₁ - x₀) ∧
      pedalCoord p θ (-1) =
        (pedalCoord p θ (x₀ : ℂ) * (x₁ + 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ + 1)) / (x₁ - x₀) ∧
      (pedalCoord p θ 1 * pedalCoord p θ (-1) = L ↔
        (pedalCoord p θ (x₀ : ℂ) + pedalCoord p θ (x₁ : ℂ)) ^ 2 * L +
          4 * pedalCoord p θ (x₀ : ℂ) * pedalCoord p θ (x₁ : ℂ) = 4 * L * (1 + L)) := by
  intro x₀ x₁
  have h1L : 0 < 1 + L := by linarith
  have hdiff : x₁ - x₀ = 2 * Real.sqrt (1 + L) := by dsimp [x₀, x₁]; ring
  have hdiff_ne : x₁ - x₀ ≠ 0 := by rw [hdiff]; positivity
  have hdet1 : (covalCollinearTriangMatrix p θ 1 (x₀ : ℂ) (x₁ : ℂ)).det = 0 := by
    simpa using covalCollinearTriangDet_eq_zero p θ 1 x₀ x₁
  have hdet2 : (covalCollinearTriangMatrix p θ (-1) (x₀ : ℂ) (x₁ : ℂ)).det = 0 := by
    simpa using covalCollinearTriangDet_eq_zero p θ (-1) (-x₀) (-x₁)
  rw [det_covalCollinearTriangMatrix] at hdet1 hdet2
  have hre1 := congrArg Complex.re hdet1; have hre2 := congrArg Complex.re hdet2
  simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.neg_re] at hre1 hre2
  have hp1 := eq_div_of_mul_eq hdiff_ne (by linarith : pedalCoord p θ 1 * (x₁ - x₀) =
    pedalCoord p θ (x₀ : ℂ) * (x₁ - 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ - 1))
  have hpm1 := eq_div_of_mul_eq hdiff_ne (by linarith : pedalCoord p θ (-1) * (x₁ - x₀) =
    pedalCoord p θ (x₀ : ℂ) * (x₁ + 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ + 1))
  refine ⟨hp1, hpm1, ?_⟩
  rw [hp1, hpm1, div_mul_div_comm, ← sq, div_eq_iff (pow_ne_zero 2 hdiff_ne)]
  have hx0sq : x₀ ^ 2 = 1 + L := by dsimp [x₀]; rw [neg_sq, Real.sq_sqrt h1L.le]
  have hx1sq : x₁ ^ 2 = 1 + L := by dsimp [x₁]; rw [Real.sq_sqrt h1L.le]
  have hx0x1 : x₀ * x₁ = -(1 + L) := by dsimp [x₀, x₁]; rw [neg_mul, ← sq, Real.sq_sqrt h1L.le]
  have hdiff_sq : (x₁ - x₀) ^ 2 = 4 * (1 + L) := by
    rw [hdiff, mul_pow, Real.sq_sqrt h1L.le]; norm_num
  have hstep :
      (pedalCoord p θ (x₀ : ℂ) * (x₁ - 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ - 1)) *
          (pedalCoord p θ (x₀ : ℂ) * (x₁ + 1) - pedalCoord p θ (x₁ : ℂ) * (x₀ + 1)) =
        pedalCoord p θ (x₀ : ℂ) ^ 2 * (x₁ ^ 2 - 1) +
          pedalCoord p θ (x₁ : ℂ) ^ 2 * (x₀ ^ 2 - 1) -
          pedalCoord p θ (x₀ : ℂ) * pedalCoord p θ (x₁ : ℂ) * (2 * (x₀ * x₁) - 2) := by ring
  rw [hstep, hx0sq, hx1sq, hx0x1, hdiff_sq]
  have hring :
      pedalCoord p θ (x₀ : ℂ) ^ 2 * (1 + L - 1) + pedalCoord p θ (x₁ : ℂ) ^ 2 * (1 + L - 1) -
          pedalCoord p θ (x₀ : ℂ) * pedalCoord p θ (x₁ : ℂ) * (2 * -(1 + L) - 2) =
        (pedalCoord p θ (x₀ : ℂ) + pedalCoord p θ (x₁ : ℂ)) ^ 2 * L +
          4 * pedalCoord p θ (x₀ : ℂ) * pedalCoord p θ (x₁ : ℂ) := by ring
  rw [hring]; constructor <;> intro h <;> linarith

/-- Any pole `d : ℂ` has `pedalCoord p θ d` expressible as a fixed real affine combination of
`p(a), p(b), p(c)` whenever `a, b, c` are non-collinear over `ℝ`. -/
theorem pedalCoord_affine_of_not_collinear {a b c : ℂ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) (d : ℂ) :
    ∃ α β γ : ℝ, α + β + γ = 1 ∧ ∀ p θ : ℝ,
      pedalCoord p θ d = α * pedalCoord p θ a + β * pedalCoord p θ b + γ * pedalCoord p θ c := by
  let Δ := tripleAreaDet a b c
  have hΔ : Δ ≠ 0 := by simpa [Δ, collinear_complex_iff_tripleAreaDet_eq_zero a b c] using hnc
  let β := ((d.re - a.re) * (c.im - a.im) - (d.im - a.im) * (c.re - a.re)) / Δ
  let γ := (-(d.re - a.re) * (b.im - a.im) + (d.im - a.im) * (b.re - a.re)) / Δ
  let α := 1 - β - γ
  have hd_re : d.re = α * a.re + β * b.re + γ * c.re := by
    dsimp [α, β, γ]; field_simp [hΔ]
    rw [show Δ = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im)
      from tripleAreaDet_def a b c]; ring
  have hd_im : d.im = α * a.im + β * b.im + γ * c.im := by
    dsimp [α, β, γ]; field_simp [hΔ]
    rw [show Δ = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im)
      from tripleAreaDet_def a b c]; ring
  refine ⟨α, β, γ, by ring, fun p θ ↦ ?_⟩
  rw [pedalCoord_def, pedalCoord_def, pedalCoord_def, pedalCoord_def, hd_re, hd_im]
  have hsum : α + β + γ = 1 := by ring
  nlinarith [hsum]

/-- Example: for non-collinear `a, b, c : ℂ`, `p(1) p(-1) = L` is a homogeneous quadratic in
`p(a), p(b), p(c)`. -/
theorem ellipse_threePole_coval_of_not_collinear {a b c : ℂ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) (L : ℝ) :
    ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ, ∀ p θ : ℝ,
      pedalCoord p θ 1 * pedalCoord p θ (-1) = L ↔
        a₁ * pedalCoord p θ a ^ 2 + a₂ * pedalCoord p θ b ^ 2 + a₃ * pedalCoord p θ c ^ 2 +
          a₄ * pedalCoord p θ a * pedalCoord p θ b +
          a₅ * pedalCoord p θ a * pedalCoord p θ c +
          a₆ * pedalCoord p θ b * pedalCoord p θ c = a₇ := by
  obtain ⟨α₁, β₁, γ₁, _, h1⟩ := pedalCoord_affine_of_not_collinear hnc 1
  obtain ⟨α₂, β₂, γ₂, _, h2⟩ := pedalCoord_affine_of_not_collinear hnc (-1)
  refine ⟨α₁ * α₂, β₁ * β₂, γ₁ * γ₂, α₁ * β₂ + α₂ * β₁, α₁ * γ₂ + α₂ * γ₁,
    β₁ * γ₂ + β₂ * γ₁, L, fun p θ ↦ ?_⟩
  rw [h1 p θ, h2 p θ]
  have hmul :
      (α₁ * pedalCoord p θ a + β₁ * pedalCoord p θ b + γ₁ * pedalCoord p θ c) *
          (α₂ * pedalCoord p θ a + β₂ * pedalCoord p θ b + γ₂ * pedalCoord p θ c) =
        α₁ * α₂ * pedalCoord p θ a ^ 2 + β₁ * β₂ * pedalCoord p θ b ^ 2 +
          γ₁ * γ₂ * pedalCoord p θ c ^ 2 +
          (α₁ * β₂ + α₂ * β₁) * pedalCoord p θ a * pedalCoord p θ b +
          (α₁ * γ₂ + α₂ * γ₁) * pedalCoord p θ a * pedalCoord p θ c +
          (β₁ * γ₂ + β₂ * γ₁) * pedalCoord p θ b * pedalCoord p θ c := by ring
  rw [hmul]

/-! ### Poles at Infinity -/

/-- Directional pole at infinity: `lim_{s → +∞} p(s z) / s = p(z ∞)`. -/
theorem pedalCoordPole_tendsto_atInf (p θ : ℝ) (z : ℂ) :
    Tendsto (fun s : ℝ ↦ pedalCoord p θ ((s : ℂ) * z) / s)
      atTop (nhds (pedalCoordPole p θ (.atInf z))) := by
  have hev : (fun s : ℝ ↦ pedalCoord p θ ((s : ℂ) * z) / s) =ᶠ[atTop]
      (fun s : ℝ ↦ p / s + pedalCoordPole p θ (.atInf z)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [pedalCoord_def, pedalCoordPole_atInf]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero]
    field_simp [hs.ne']; ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_id.const_div_atTop p).add_const (pedalCoordPole p θ (.atInf z))

/-- Real homogeneity of `pedalCoordPole p θ (.atInf ·)`. -/
theorem pedalCoordPole_atInf_smul (p θ c : ℝ) (z : ℂ) :
    pedalCoordPole p θ (.atInf ((c : ℂ) * z)) = c * pedalCoordPole p θ (.atInf z) := by
  rw [pedalCoordPole_atInf, pedalCoordPole_atInf]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]; ring

/-- Normalization of a pole at infinity by its modulus `‖z‖`. -/
theorem pedalCoordPole_atInf_norm_smul (p θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    pedalCoordPole p θ (.atInf z) = ‖z‖ * pedalCoordPole p θ (.atInf (z / (‖z‖ : ℂ))) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h := pedalCoordPole_atInf_smul p θ ‖z‖ (z / (‖z‖ : ℂ))
  rwa [mul_div_cancel₀ z hnorm] at h

/-- Value of `p(e^{iφ} ∞) = sin(φ - θ)`. -/
theorem pedalCoordPole_atInf_exp (p θ φ : ℝ) :
    pedalCoordPole p θ (.atInf (Complex.exp (Complex.I * (φ : ℂ)))) = Real.sin (φ - θ) := by
  rw [pedalCoordPole_atInf, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, sub_zero]
  rw [Real.sin_sub]; ring

/-- Differential equation polynomial for the parabola `p(a) p(e^{iφ} ∞) = L`. -/
def parabolaSlopePoly (a : ℂ) (φ L x y m : ℝ) : ℝ :=
  ((x - a.re) * m - (y - a.im)) * (Real.sin φ - Real.cos φ * m) - L * (1 + m ^ 2)

theorem parabolaSlopePoly_def (a : ℂ) (φ L x y m : ℝ) :
    parabolaSlopePoly a φ L x y m =
      ((x - a.re) * m - (y - a.im)) * (Real.sin φ - Real.cos φ * m) - L * (1 + m ^ 2) := by rfl

/-- Quadratic-in-`m` expansion `-(P m^2 - Q m + R)` of `parabolaSlopePoly`. -/
theorem parabolaSlopePoly_eq (a : ℂ) (φ L x y m : ℝ) :
    let P := L + Real.cos φ * (x - a.re)
    let Q := Real.cos φ * (y - a.im) + Real.sin φ * (x - a.re)
    let R := L + Real.sin φ * (y - a.im)
    parabolaSlopePoly a φ L x y m = -(m ^ 2 * P - m * Q + R) := by
  rw [parabolaSlopePoly_def]; ring

/-- Derivative of `m ↦ parabolaSlopePoly a φ L x y m`. -/
theorem hasDerivAt_parabolaSlopePoly (a : ℂ) (φ L x y m : ℝ) :
    let P := L + Real.cos φ * (x - a.re)
    let Q := Real.cos φ * (y - a.im) + Real.sin φ * (x - a.re)
    HasDerivAt (fun t ↦ parabolaSlopePoly a φ L x y t) (-(2 * m * P - Q)) m := by
  intro P Q
  have h := hasDerivAt_poly2 (-P) Q (-(L + Real.sin φ * (y - a.im))) m
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
  rw [parabolaSlopePoly_eq]; ring

/-- Eliminating `m` from the parabola slope equation gives `Q^2 - 4 P R = 0`. -/
theorem parabola_singularSolution_elimination {a : ℂ} {φ L x y m : ℝ}
    (hf : parabolaSlopePoly a φ L x y m = 0)
    (hdf : deriv (fun t ↦ parabolaSlopePoly a φ L x y t) m = 0) :
    let P := L + Real.cos φ * (x - a.re)
    let Q := Real.cos φ * (y - a.im) + Real.sin φ * (x - a.re)
    let R := L + Real.sin φ * (y - a.im)
    Q ^ 2 - 4 * P * R = 0 := by
  intro P Q R
  rw [parabolaSlopePoly_eq] at hf
  rw [(hasDerivAt_parabolaSlopePoly a φ L x y m).deriv] at hdf
  exact quadratic_common_root_elim P Q R m (by linarith) (by linarith)

/-- Exact form of `Q^2 - 4 P R` and vanishing discriminant of its quadratic part. -/
theorem parabola_discriminant_eq (a : ℂ) (φ L x y : ℝ) :
    let P := L + Real.cos φ * (x - a.re)
    let Q := Real.cos φ * (y - a.im) + Real.sin φ * (x - a.re)
    let R := L + Real.sin φ * (y - a.im)
    Q ^ 2 - 4 * P * R =
      (Real.cos φ * (y - a.im) - Real.sin φ * (x - a.re)) ^ 2 -
        4 * L * (L + Real.cos φ * (x - a.re) + Real.sin φ * (y - a.im)) ∧
      (-2 * Real.cos φ * Real.sin φ) ^ 2 - 4 * (Real.sin φ ^ 2) * (Real.cos φ ^ 2) = 0 :=
  ⟨by ring, by ring⟩

/-- Disproof of the literal `+2 cos φ sin φ x y` sign typo in the parabola equation of §3.3. -/
theorem parabola_quadric_crossTerm_disproof :
    ∃ φ x y : ℝ,
      let P := Real.cos φ * x; let Q := Real.cos φ * y + Real.sin φ * x; let R := Real.sin φ * y
      Q ^ 2 - 4 * P * R ≠
        Real.cos φ ^ 2 * y ^ 2 + 2 * Real.cos φ * Real.sin φ * x * y + Real.sin φ ^ 2 * x ^ 2 := by
  refine ⟨Real.pi / 4, 1, 1, ?_⟩
  intro P Q R
  have h1 : Q ^ 2 - 4 * P * R = (Real.cos (Real.pi / 4) - Real.sin (Real.pi / 4)) ^ 2 := by
    dsimp [P, Q, R]; ring
  have h2 : Real.cos (Real.pi / 4) ^ 2 * 1 ^ 2 +
      2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) * 1 * 1 +
      Real.sin (Real.pi / 4) ^ 2 * 1 ^ 2 =
      (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) ^ 2 := by ring
  rw [h1, h2, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_self, zero_pow (by decide)]
  positivity

/-- `pedalCoordPole p θ (.atInf z)` is independent of `p`. -/
theorem pedalCoordPole_atInf_indep_p (p₁ p₂ θ : ℝ) (z : ℂ) :
    pedalCoordPole p₁ θ (.atInf z) = pedalCoordPole p₂ θ (.atInf z) := by
  rw [pedalCoordPole_atInf, pedalCoordPole_atInf]

/-- Evaluation of `p(e^{iα} ∞) p(e^{iβ} ∞)` in terms of `sin(α - θ) sin(β - θ)`. -/
theorem twoInfPoles_eq (p θ α β : ℝ) :
    pedalCoordPole p θ (.atInf (Complex.exp (Complex.I * (α : ℂ)))) *
        pedalCoordPole p θ (.atInf (Complex.exp (Complex.I * (β : ℂ)))) =
      Real.sin (α - θ) * Real.sin (β - θ) := by
  rw [pedalCoordPole_atInf_exp, pedalCoordPole_atInf_exp]

/-- Example: every line with tangential angle `θ` satisfying `sin(α - θ) sin(β - θ) = L` solves
`p(e^{iα} ∞) p(e^{iβ} ∞) = L` identically at all points `z₀ + t • ⟨cos θ, sin θ⟩`. -/
theorem twoInfPoles_line_solutions (z₀ : ℂ) {α β θ L : ℝ}
    (hθ : Real.sin (α - θ) * Real.sin (β - θ) = L) (t : ℝ) :
    let γ := fun u : ℝ ↦ z₀ + u • (⟨Real.cos θ, Real.sin θ⟩ : ℂ)
    let p := curvePedalCoord γ 0 t
    pedalCoordPole p θ (.atInf (Complex.exp (Complex.I * (α : ℂ)))) *
        pedalCoordPole p θ (.atInf (Complex.exp (Complex.I * (β : ℂ)))) = L := by
  intro γ p; rw [twoInfPoles_eq, hθ]

/-- In slope form, `p(e^{iα} ∞) p(e^{iβ} ∞) = L` is independent of `(x, y)` and has common
root with its `m`-derivative only when `1 - (cos(α - β) - 2L)^2 = 0`. -/
theorem twoInfPoles_slope_indep_xy (α β L m : ℝ) :
    let f := fun u : ℝ ↦ (Real.sin α - Real.cos α * u) * (Real.sin β - Real.cos β * u) -
      L * (1 + u ^ 2)
    f m = (Real.cos α * Real.cos β - L) * m ^ 2 - Real.sin (α + β) * m +
        (Real.sin α * Real.sin β - L) ∧
      (f m = 0 ∧ deriv f m = 0 → 1 - (Real.cos (α - β) - 2 * L) ^ 2 = 0) := by
  intro f
  have hfeq : ∀ u : ℝ, f u = (Real.cos α * Real.cos β - L) * u ^ 2 - Real.sin (α + β) * u +
      (Real.sin α * Real.sin β - L) := fun u ↦ by dsimp [f]; rw [Real.sin_add]; ring
  refine ⟨hfeq m, ?_⟩
  rintro ⟨hm, hdm⟩
  have hder : HasDerivAt f (2 * (Real.cos α * Real.cos β - L) * m - Real.sin (α + β)) m := by
    have h := hasDerivAt_poly2 (Real.cos α * Real.cos β - L) (-Real.sin (α + β))
      (Real.sin α * Real.sin β - L) m
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv (by ring)
    dsimp only; rw [hfeq u]; ring
  rw [hder.deriv] at hdm; rw [hfeq m] at hm
  set A := Real.cos α * Real.cos β - L
  set B := Real.sin (α + β)
  set C := Real.sin α * Real.sin β - L
  have hdisc := quadratic_common_root_elim A B C m hm hdm
  have h12 : (Real.sin α ^ 2 + Real.cos α ^ 2) * (Real.sin β ^ 2 + Real.cos β ^ 2) = 1 := by
    rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, mul_one]
  have htrig : B ^ 2 - 4 * A * C =
      (Real.sin α ^ 2 + Real.cos α ^ 2) * (Real.sin β ^ 2 + Real.cos β ^ 2) -
        (Real.cos (α - β) - 2 * L) ^ 2 := by
    dsimp [A, B, C]; rw [Real.sin_add, Real.cos_sub]; ring
  rw [h12] at htrig; linarith

end Papers.arxiv_2410_03744
