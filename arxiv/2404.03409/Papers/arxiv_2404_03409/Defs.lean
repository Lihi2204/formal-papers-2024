module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Euclidean Carrier, Point-to-Circle Distance, and Bistable Polar/Cartesian ODE

This module formalizes the foundational notation, planar Euclidean carrier, point-to-circle
distance, and polar-to-Cartesian ODE correspondence from Sections I and II of Yuzhen Qin, Ahmed
El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, *"Analytical
Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`), building on
canonical class-$\mathcal{KL}$ (`ODE.IsClassKL`) and global ODE solution predicates from
`PaperLib.Analysis.ODE.{CompactExit,ControlBarrier}`:

1. **Planar Euclidean carrier and column-vector constructor** (`planarCol`, `planarRot90`):
   $\mathrm{col}(x, y) \in \mathbb{R}^2$ modeled on `EuclideanSpace ℝ (Fin 2)` with its $L^2$ norm,
   inner product, and $90^\circ$ counterclockwise rotation operator.
2. **Exact point-to-circle distance** (`infDist_circle_eq_abs_norm_sub_sqrt`):
   closed-form point-to-set distance $\mathrm{dist}(z, \{w : \|w\|^2 = R\}) = |\|z\| - \sqrt{R}|$.
3. **Individual neuronal population bistable system and polar coordinates** (`radialGain`,
   `bistableVectorField`, `radialRHS`, `polarToCartesian`): the Cartesian ODE system `\eqref{main}`,
   the polar amplitude/phase system `\eqref{dyna_r}`, and the two-way derivative correspondence
   between polar and Cartesian trajectories.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `planarCol`, `norm_sq_eq_add_sq`, `norm_eq_sqrt_add_sq`, `inner_eq_mul_add_mul`, `planarRot90`
* `infDist_circle_eq_abs_norm_sub_sqrt`
* `radialGain`, `bistableVectorField`, `radialRHS`, `polarToCartesian`
* `hasDerivAt_polarToCartesian_of_radial_ode`, `hasDerivWithinAt_polarToCartesian_of_radial_ode`,
  `hasDerivAt_norm_sq_of_bistable_ode`, `hasDerivWithinAt_norm_sq_of_bistable_ode`,
  `hasDerivAt_norm_of_bistable_ode`, `hasDerivWithinAt_norm_of_bistable_ode`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section I, Notation (line 118): `planarCol`, `infDist_circle_eq_abs_norm_sub_sqrt` (with
  class $\mathcal{KL}$ imported as `ODE.IsClassKL`).
* Section II, Equation `\eqref{main}` (lines 124–130): `radialGain`, `bistableVectorField`.
* Section II, Equation `\eqref{dyna_r}` (lines 135–141): `radialRHS`, `polarToCartesian`,
  `hasDerivAt_polarToCartesian_of_radial_ode`, `hasDerivAt_norm_sq_of_bistable_ode`,
  `hasDerivAt_norm_of_bistable_ode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Planar Euclidean Carrier `EuclideanSpace ℝ (Fin 2)` and $\mathrm{col}(x, y)$ -/

/-- Planar column vector $\mathrm{col}(x, y) = [x, y]^\top \in \mathbb{R}^2$ in the Euclidean space
`EuclideanSpace ℝ (Fin 2)`. -/
def planarCol (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Defining equality for `planarCol`. -/
theorem planarCol_def (x y : ℝ) : planarCol x y = !₂[x, y] := rfl

@[simp, grind =]
theorem planarCol_zero (x y : ℝ) : planarCol x y 0 = x := rfl

@[simp, grind =]
theorem planarCol_one (x y : ℝ) : planarCol x y 1 = y := rfl

/-- The column vector $\mathrm{col}(0, 0)$ is the origin of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem planarCol_zero_zero : planarCol 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Every vector `z : EuclideanSpace ℝ (Fin 2)` equals `planarCol (z 0) (z 1)`. -/
theorem planarCol_eta (z : EuclideanSpace ℝ (Fin 2)) : planarCol (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

/-- Two planar column vectors are equal if and only if both coordinates agree. -/
@[simp]
theorem planarCol_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarCol x₁ y₁ = planarCol x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
      by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Coordinatewise addition for `planarCol`. -/
theorem planarCol_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarCol (x₁ + x₂) (y₁ + y₂) = planarCol x₁ y₁ + planarCol x₂ y₂ := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction for `planarCol`. -/
theorem planarCol_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarCol (x₁ - x₂) (y₁ - y₂) = planarCol x₁ y₁ - planarCol x₂ y₂ := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation for `planarCol`. -/
theorem planarCol_neg (x y : ℝ) : planarCol (-x) (-y) = -planarCol x y := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication for `planarCol`. -/
theorem planarCol_smul (c x y : ℝ) : planarCol (c * x) (c * y) = c • planarCol x y := by
  ext i
  fin_cases i <;> rfl

/-- Standard basis decomposition `planarCol x y = x • planarCol 1 0 + y • planarCol 0 1`. -/
theorem planarCol_eq_smul_add_smul (x y : ℝ) :
    planarCol x y = x • planarCol 1 0 + y • planarCol 0 1 := by
  ext i
  fin_cases i <;> simp

/-- The squared Euclidean norm of `z : EuclideanSpace ℝ (Fin 2)` is `z 0 ^ 2 + z 1 ^ 2`. -/
theorem norm_sq_eq_add_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Euclidean norm of `z : EuclideanSpace ℝ (Fin 2)` is `√(z 0 ^ 2 + z 1 ^ 2)`. -/
theorem norm_eq_sqrt_add_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_eq_add_sq]

/-- The squared Euclidean norm of `planarCol x y` is `x ^ 2 + y ^ 2`. -/
theorem norm_planarCol_sq (x y : ℝ) : ‖planarCol x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_add_sq, planarCol_zero, planarCol_one]

/-- The Euclidean norm of `planarCol x y` is `√(x ^ 2 + y ^ 2)`. -/
@[simp]
theorem norm_planarCol (x y : ℝ) : ‖planarCol x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [norm_eq_sqrt_add_sq, planarCol_zero, planarCol_one]

/-- The real inner product on `EuclideanSpace ℝ (Fin 2)` is `z 0 * w 0 + z 1 * w 1`. -/
theorem inner_eq_mul_add_mul (z w : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The real inner product of `planarCol x₁ y₁` and `planarCol x₂ y₂` is `x₁ * x₂ + y₁ * y₂`. -/
@[simp]
theorem inner_planarCol (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarCol x₁ y₁, planarCol x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_mul_add_mul]
  simp

/-- The $90^\circ$ counterclockwise rotation operator $z \mapsto \mathrm{col}(-z_1, z_0)$ on
`EuclideanSpace ℝ (Fin 2)` as a continuous linear map. -/
noncomputable def planarRot90 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ planarCol (-z 1) (z 0)
      map_add' := fun z w ↦ by
        rw [← planarCol_add, planarCol_ext_iff]
        simp only [PiLp.add_apply, neg_add, and_self]
      map_smul' := fun c z ↦ by
        ext i
        fin_cases i <;> simp [PiLp.smul_apply] }
    1
    (fun z ↦ by
      change ‖planarCol (-z 1) (z 0)‖ ≤ 1 * ‖z‖
      rw [one_mul, norm_planarCol, norm_eq_sqrt_add_sq]
      exact le_of_eq (congr_arg Real.sqrt (by ring)))

/-- Defining equality for `planarRot90`. -/
theorem planarRot90_def (z : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 z = planarCol (-z 1) (z 0) := rfl

@[simp]
theorem planarRot90_apply_zero (z : EuclideanSpace ℝ (Fin 2)) : planarRot90 z 0 = -z 1 := rfl

@[simp]
theorem planarRot90_apply_one (z : EuclideanSpace ℝ (Fin 2)) : planarRot90 z 1 = z 0 := rfl

@[simp]
theorem planarRot90_planarCol (x y : ℝ) : planarRot90 (planarCol x y) = planarCol (-y) x := rfl

/-- Every vector `z : EuclideanSpace ℝ (Fin 2)` is orthogonal to `planarRot90 z`. -/
@[simp]
theorem inner_self_planarRot90 (z : EuclideanSpace ℝ (Fin 2)) : ⟪z, planarRot90 z⟫_ℝ = 0 := by
  rw [inner_eq_mul_add_mul, planarRot90_apply_zero, planarRot90_apply_one]
  ring

/-- `planarRot90 z` is orthogonal to `z`. -/
@[simp]
theorem inner_planarRot90_self (z : EuclideanSpace ℝ (Fin 2)) : ⟪planarRot90 z, z⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_planarRot90]

/-- `planarRot90` preserves the squared Euclidean norm. -/
theorem norm_planarRot90_sq (z : EuclideanSpace ℝ (Fin 2)) : ‖planarRot90 z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [planarRot90_def, norm_planarCol_sq, norm_sq_eq_add_sq]
  ring

/-- `planarRot90` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_planarRot90 (z : EuclideanSpace ℝ (Fin 2)) : ‖planarRot90 z‖ = ‖z‖ := by
  rw [planarRot90_def, norm_planarCol, norm_eq_sqrt_add_sq]
  exact congr_arg Real.sqrt (by ring)

/-- If `x` and `y` have derivative `x'` and `y'` at `t`, then `s ↦ planarCol (x s) (y s)` has
derivative `planarCol x' y'` at `t`. -/
theorem hasDerivAt_planarCol {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ planarCol (x s) (y s)) (planarCol x' y') t := by
  have heq : (fun s ↦ planarCol (x s) (y s)) =
      fun s ↦ x s • planarCol 1 0 + y s • planarCol 0 1 := by
    ext s i
    rw [← planarCol_eq_smul_add_smul]
  rw [heq, planarCol_eq_smul_add_smul x' y']
  exact (hx.smul_const (planarCol 1 0)).add (hy.smul_const (planarCol 0 1))

/-- If `x` and `y` have derivative `x'` and `y'` within `s` at `t`, then
`u ↦ planarCol (x u) (y u)` has derivative `planarCol x' y'` within `s` at `t`. -/
theorem hasDerivWithinAt_planarCol {x y : ℝ → ℝ} {x' y' : ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u ↦ planarCol (x u) (y u)) (planarCol x' y') s t := by
  have heq : (fun u ↦ planarCol (x u) (y u)) =
      fun u ↦ x u • planarCol 1 0 + y u • planarCol 0 1 := by
    ext u i
    rw [← planarCol_eq_smul_add_smul]
  rw [heq, planarCol_eq_smul_add_smul x' y']
  exact (hx.smul_const (planarCol 1 0)).add (hy.smul_const (planarCol 0 1))

/-! ## 2. Point-to-Set Distance to Limit Cycles -/

/-- The point-to-set distance from `z : EuclideanSpace ℝ (Fin 2)` to the circle
`{w | ‖w‖ ^ 2 = R}` of radius `√R` (`R > 0`) is `|‖z‖ - √R|`. -/
theorem infDist_circle_eq_abs_norm_sub_sqrt {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist z {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ ^ 2 = R} = |‖z‖ - √R| := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | ‖w‖ ^ 2 = R}
  have hw₀_mem : planarCol √R 0 ∈ S := by
    simp [S, Real.sq_sqrt hR.le]
  have hS_ne : S.Nonempty := ⟨planarCol √R 0, hw₀_mem⟩
  have hnorm_of_mem : ∀ w ∈ S, ‖w‖ = √R := fun w hw ↦ by
    rw [← Real.sqrt_sq (norm_nonneg w), hw]
  apply le_antisymm
  · by_cases hz : z = 0
    · subst hz
      calc Metric.infDist 0 S ≤ dist 0 (planarCol √R 0) :=
            Metric.infDist_le_dist_of_mem hw₀_mem
        _ = |‖(0 : EuclideanSpace ℝ (Fin 2))‖ - √R| := by
            rw [dist_zero_left, norm_zero, zero_sub, abs_neg, hnorm_of_mem _ hw₀_mem,
              abs_of_nonneg (Real.sqrt_nonneg R)]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let w : EuclideanSpace ℝ (Fin 2) := (√R / ‖z‖) • z
      have hw_mem : w ∈ S := by
        change ‖(√R / ‖z‖) • z‖ ^ 2 = R
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg R) hzn.le),
          div_mul_cancel₀ _ hzn.ne', Real.sq_sqrt hR.le]
      have hdist : dist z w = |‖z‖ - √R| := by
        have hsub : z - w = (1 - √R / ‖z‖) • z := by
          dsimp [w]
          rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
        calc |1 - √R / ‖z‖| * ‖z‖
            = |1 - √R / ‖z‖| * |‖z‖| := by rw [abs_of_pos hzn]
          _ = |(1 - √R / ‖z‖) * ‖z‖| := (abs_mul _ _).symm
          _ = |‖z‖ - √R| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hzn.ne']
      exact (Metric.infDist_le_dist_of_mem hw_mem).trans_eq hdist
  · refine (Metric.le_infDist hS_ne).mpr fun w hw ↦ ?_
    rw [← hnorm_of_mem w hw, dist_eq_norm]
    exact abs_norm_sub_norm_le z w

/-! ## 3. Individual Neuronal Population Bistable System and Polar System -/

/-- The scalar radial gain function $f(\eta) = \sigma + 2 a b \eta - b \eta^2$ appearing in the
planar bistable oscillator system and its polar amplitude equation. -/
def radialGain (a b σ η : ℝ) : ℝ := σ + 2 * a * b * η - b * η ^ 2

/-- Defining equality for `radialGain`. -/
theorem radialGain_def (a b σ η : ℝ) :
    radialGain a b σ η = σ + 2 * a * b * η - b * η ^ 2 := rfl

@[simp]
theorem radialGain_zero (a b σ : ℝ) : radialGain a b σ 0 = σ := by
  simp [radialGain]

/-- Completing-the-square identity $f(\eta) = \sigma + a^2 b - b (\eta - a)^2$ for
`radialGain`. -/
theorem radialGain_eq_complete_sq (a b σ η : ℝ) :
    radialGain a b σ η = σ + a ^ 2 * b - b * (η - a) ^ 2 := by
  unfold radialGain
  ring

/-- When `b > 0`, `radialGain a b σ` is strictly increasing on `(-∞, a]`. -/
theorem strictMonoOn_radialGain_Iic {a b : ℝ} (hb : 0 < b) (σ : ℝ) :
    StrictMonoOn (radialGain a b σ) (Iic a) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have hdiff : radialGain a b σ η₂ - radialGain a b σ η₁ =
      b * (η₂ - η₁) * ((a - η₁) + (a - η₂)) := by
    unfold radialGain
    ring
  have hpos : 0 < radialGain a b σ η₂ - radialGain a b σ η₁ := by
    rw [hdiff]
    have h1 : 0 < η₂ - η₁ := sub_pos.mpr hlt
    have h2 : 0 < (a - η₁) + (a - η₂) := by linarith [mem_Iic.mp hη₁, mem_Iic.mp hη₂]
    positivity
  linarith

/-- When `b ≥ 0`, `radialGain a b σ` is monotone increasing on `(-∞, a]`. -/
theorem monotoneOn_radialGain_Iic {a b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    MonotoneOn (radialGain a b σ) (Iic a) := by
  intro η₁ hη₁ η₂ hη₂ hle
  have hdiff : radialGain a b σ η₂ - radialGain a b σ η₁ =
      b * (η₂ - η₁) * ((a - η₁) + (a - η₂)) := by
    unfold radialGain
    ring
  have hnonneg : 0 ≤ radialGain a b σ η₂ - radialGain a b σ η₁ := by
    rw [hdiff]
    have h1 : 0 ≤ η₂ - η₁ := sub_nonneg.mpr hle
    have h2 : 0 ≤ (a - η₁) + (a - η₂) := by linarith [mem_Iic.mp hη₁, mem_Iic.mp hη₂]
    positivity
  linarith

/-- When `b > 0`, `radialGain a b σ` is strictly decreasing on `[a, ∞)`. -/
theorem strictAntiOn_radialGain_Ici {a b : ℝ} (hb : 0 < b) (σ : ℝ) :
    StrictAntiOn (radialGain a b σ) (Ici a) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have hdiff : radialGain a b σ η₁ - radialGain a b σ η₂ =
      b * (η₂ - η₁) * ((η₁ - a) + (η₂ - a)) := by
    unfold radialGain
    ring
  have hpos : 0 < radialGain a b σ η₁ - radialGain a b σ η₂ := by
    rw [hdiff]
    have h1 : 0 < η₂ - η₁ := sub_pos.mpr hlt
    have h2 : 0 < (η₁ - a) + (η₂ - a) := by linarith [mem_Ici.mp hη₁, mem_Ici.mp hη₂]
    positivity
  linarith

/-- The vector field of the individual neuronal population bistable oscillator on
`EuclideanSpace ℝ (Fin 2)`:
$$\dot{x} = -\omega y + x (\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2),$$
$$\dot{y} = \omega x + y (\sigma + 2 a b (x^2 + y^2) - b (x^2 + y^2)^2).$$ -/
def bistableVectorField (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarCol
    (-ω * z 1 + z 0 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2))
    (ω * z 0 + z 1 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2))

/-- Defining equality for `bistableVectorField`. -/
theorem bistableVectorField_def (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b σ z =
      planarCol
        (-ω * z 1 + z 0 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2))
        (ω * z 0 + z 1 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2)) :=
  rfl

@[simp, grind =]
theorem bistableVectorField_apply_zero (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b σ z 0 =
      -ω * z 1 + z 0 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2) :=
  rfl

@[simp, grind =]
theorem bistableVectorField_apply_one (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b σ z 1 =
      ω * z 0 + z 1 * (σ + 2 * a * b * (z 0 ^ 2 + z 1 ^ 2) - b * (z 0 ^ 2 + z 1 ^ 2) ^ 2) :=
  rfl

/-- The origin `0` is an equilibrium of `bistableVectorField ω a b σ` for all parameters. -/
@[simp]
theorem bistableVectorField_zero (ω a b σ : ℝ) : bistableVectorField ω a b σ 0 = 0 := by
  ext i
  fin_cases i <;> simp [bistableVectorField]

/-- Decomposition of `bistableVectorField` into an orthogonal rotational component
`ω • planarRot90 z` and a radial component `radialGain a b σ (‖z‖ ^ 2) • z`. -/
theorem bistableVectorField_eq_rot_add_radialGain (ω a b σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b σ z =
      ω • planarRot90 z + radialGain a b σ (‖z‖ ^ 2) • z := by
  ext i
  fin_cases i <;>
  · simp [bistableVectorField, radialGain, norm_sq_eq_add_sq, PiLp.add_apply, PiLp.smul_apply]
    ring

/-- Odd symmetry `bistableVectorField ω a b σ (-z) = -bistableVectorField ω a b σ z`. -/
theorem bistableVectorField_neg (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bistableVectorField ω a b σ (-z) = -bistableVectorField ω a b σ z := by
  rw [bistableVectorField_eq_rot_add_radialGain, bistableVectorField_eq_rot_add_radialGain,
    map_neg, smul_neg, norm_neg, smul_neg, neg_add]

/-- The inner product `⟪z, bistableVectorField ω a b σ z⟫_ℝ` equals
`‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2)`, eliminating the rotational frequency `ω`. -/
@[simp]
theorem inner_self_bistableVectorField (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, bistableVectorField ω a b σ z⟫_ℝ = ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) := by
  rw [bistableVectorField_eq_rot_add_radialGain, inner_add_right, inner_smul_right,
    inner_self_planarRot90, mul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
    mul_comm]

/-- The inner product `⟪bistableVectorField ω a b σ z, z⟫_ℝ` equals
`‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2)`. -/
@[simp]
theorem inner_bistableVectorField_self (ω a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪bistableVectorField ω a b σ z, z⟫_ℝ = ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) := by
  rw [real_inner_comm, inner_self_bistableVectorField]

/-- Right-hand side of the polar radial ODE: $\dot{r} = r (\sigma + 2 a b r^2 - b r^4)$. -/
def radialRHS (a b σ r : ℝ) : ℝ := r * (σ + 2 * a * b * r ^ 2 - b * r ^ 4)

/-- Defining equality for `radialRHS`. -/
theorem radialRHS_def (a b σ r : ℝ) :
    radialRHS a b σ r = r * (σ + 2 * a * b * r ^ 2 - b * r ^ 4) := rfl

@[simp]
theorem radialRHS_zero (a b σ : ℝ) : radialRHS a b σ 0 = 0 := by
  simp [radialRHS]

/-- Factorization `radialRHS a b σ r = r * radialGain a b σ (r ^ 2)`. -/
theorem radialRHS_eq_mul_radialGain (a b σ r : ℝ) :
    radialRHS a b σ r = r * radialGain a b σ (r ^ 2) := by
  unfold radialRHS radialGain
  ring

/-- Polar-to-Cartesian map $(r, \theta) \mapsto \mathrm{col}(r \cos\theta, r \sin\theta)$ into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarToCartesian (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarCol (r * Real.cos θ) (r * Real.sin θ)

/-- Defining equality for `polarToCartesian`. -/
theorem polarToCartesian_def (r θ : ℝ) :
    polarToCartesian r θ = planarCol (r * Real.cos θ) (r * Real.sin θ) := rfl

@[simp]
theorem polarToCartesian_apply_zero (r θ : ℝ) :
    polarToCartesian r θ 0 = r * Real.cos θ := rfl

@[simp]
theorem polarToCartesian_apply_one (r θ : ℝ) :
    polarToCartesian r θ 1 = r * Real.sin θ := rfl

@[simp]
theorem polarToCartesian_zero_left (θ : ℝ) : polarToCartesian 0 θ = 0 := by
  simp [polarToCartesian]

/-- The squared Euclidean norm of `polarToCartesian r θ` is `r ^ 2`. -/
theorem norm_polarToCartesian_sq (r θ : ℝ) : ‖polarToCartesian r θ‖ ^ 2 = r ^ 2 := by
  rw [polarToCartesian_def, norm_planarCol_sq]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The Euclidean norm of `polarToCartesian r θ` is `|r|`. -/
@[simp]
theorem norm_polarToCartesian (r θ : ℝ) : ‖polarToCartesian r θ‖ = |r| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_polarToCartesian_sq, Real.sqrt_sq_eq_abs]

/-- For `r ≥ 0`, the Euclidean norm of `polarToCartesian r θ` is `r`. -/
theorem norm_polarToCartesian_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarToCartesian r θ‖ = r := by
  rw [norm_polarToCartesian, abs_of_nonneg hr]

/-- **Polar-to-Cartesian ODE correspondence (`HasDerivAt`)**: if $(r(t), \theta(t))$ satisfies
the polar system $\dot{r} = r(\sigma + 2 a b r^2 - b r^4)$, $\dot{\theta} = \omega$ at `t`, then
$z(t) = \mathrm{col}(r(t)\cos\theta(t), r(t)\sin\theta(t))$ satisfies the planar bistable system
`bistableVectorField ω a b σ` at `t`. -/
theorem hasDerivAt_polarToCartesian_of_radial_ode {a b σ ω : ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (radialRHS a b σ (r t)) t) (hθ : HasDerivAt θ ω t) :
    HasDerivAt (fun s ↦ polarToCartesian (r s) (θ s))
      (bistableVectorField ω a b σ (polarToCartesian (r t) (θ t))) t := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * ω) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * ω) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  have hx := hr.mul hcos
  have hy := hr.mul hsin
  have hsq : (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2 = r t ^ 2 := by
    calc (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2
        = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = r t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine (hasDerivAt_planarCol hx hy).congr_deriv ?_
  rw [bistableVectorField_def, planarCol_ext_iff]
  simp only [polarToCartesian_apply_zero, polarToCartesian_apply_one, hsq, radialRHS_def]
  constructor <;> ring

/-- **Polar-to-Cartesian ODE correspondence (`HasDerivWithinAt`)**: if $(r(t), \theta(t))$
satisfies the polar system within `s` at `t`, then $u \mapsto \mathrm{polarToCartesian}(r(u),
\theta(u))$ satisfies the planar bistable system `bistableVectorField ω a b σ` within `s` at `t`. -/
theorem hasDerivWithinAt_polarToCartesian_of_radial_ode {a b σ ω : ℝ} {r θ : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hr : HasDerivWithinAt r (radialRHS a b σ (r t)) s t)
    (hθ : HasDerivWithinAt θ ω s t) :
    HasDerivWithinAt (fun u ↦ polarToCartesian (r u) (θ u))
      (bistableVectorField ω a b σ (polarToCartesian (r t) (θ t))) s t := by
  have hcos : HasDerivWithinAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ t) * ω) s t :=
    (Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθ
  have hsin : HasDerivWithinAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ t) * ω) s t :=
    (Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθ
  have hx := hr.mul hcos
  have hy := hr.mul hsin
  have hsq : (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2 = r t ^ 2 := by
    calc (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2
        = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = r t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine (hasDerivWithinAt_planarCol hx hy).congr_deriv ?_
  rw [bistableVectorField_def, planarCol_ext_iff]
  simp only [polarToCartesian_apply_zero, polarToCartesian_apply_one, hsq, radialRHS_def]
  constructor <;> ring

/-- **Cartesian-to-radial squared-norm derivative (`HasDerivAt`)**: along any trajectory `z`
satisfying $\dot{z}(t) = \mathrm{bistableVectorField}(\omega, a, b, \sigma, z(t))$, the squared
Euclidean norm $s \mapsto \|z(s)\|^2$ has derivative $2 \|z(t)\|^2 f(\|z(t)\|^2)$ at `t`. -/
theorem hasDerivAt_norm_sq_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (bistableVectorField ω a b σ (z t)) t) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2)
      (2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) t := by
  have hsq : HasDerivAt (fun s ↦ ‖z s‖ ^ 2)
      (⟪z t, bistableVectorField ω a b σ (z t)⟫_ℝ +
        ⟪bistableVectorField ω a b σ (z t), z t⟫_ℝ) t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivAt.inner ℝ hz hz
  refine hsq.congr_deriv ?_
  rw [inner_self_bistableVectorField, inner_bistableVectorField_self]
  ring

/-- **Cartesian-to-radial squared-norm derivative (`HasDerivWithinAt`)**: along any trajectory `z`
satisfying $\dot{z}(t) = \mathrm{bistableVectorField}(\omega, a, b, \sigma, z(t))$ within `s` at
`t`, the squared Euclidean norm $u \mapsto \|z(u)\|^2$ has derivative
$2 \|z(t)\|^2 f(\|z(t)\|^2)$ within `s` at `t`. -/
theorem hasDerivWithinAt_norm_sq_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bistableVectorField ω a b σ (z t)) s t) :
    HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
      (2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) s t := by
  have hsq : HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
      (⟪z t, bistableVectorField ω a b σ (z t)⟫_ℝ +
        ⟪bistableVectorField ω a b σ (z t), z t⟫_ℝ) s t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hz hz
  refine hsq.congr_deriv ?_
  rw [inner_self_bistableVectorField, inner_bistableVectorField_self]
  ring

/-- **Cartesian-to-radial norm derivative (`HasDerivAt`)**: along any trajectory `z` satisfying
$\dot{z}(t) = \mathrm{bistableVectorField}(\omega, a, b, \sigma, z(t))$ with $z(t) \ne 0$, the
radial amplitude $r(s) = \|z(s)\|$ satisfies $\dot{r}(t) = \mathrm{radialRHS}(a, b, \sigma,
\|z(t)\|)$. -/
theorem hasDerivAt_norm_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (bistableVectorField ω a b σ (z t)) t) (hne : z t ≠ 0) :
    HasDerivAt (fun s ↦ ‖z s‖) (radialRHS a b σ ‖z t‖) t := by
  have hzn : 0 < ‖z t‖ := norm_pos_iff.mpr hne
  have hsq := (hasDerivAt_norm_sq_of_bistable_ode hz).sqrt (sq_pos_of_pos hzn).ne'
  have heq : (fun s ↦ √(‖z s‖ ^ 2)) = fun s ↦ ‖z s‖ := by
    ext s
    exact Real.sqrt_sq (norm_nonneg (z s))
  rw [heq] at hsq
  refine hsq.congr_deriv ?_
  rw [Real.sqrt_sq hzn.le, radialRHS_eq_mul_radialGain]
  have hne' : ‖z t‖ ≠ 0 := hzn.ne'
  field_simp [hne']

/-- **Cartesian-to-radial norm derivative (`HasDerivWithinAt`)**: along any trajectory `z`
satisfying $\dot{z}(t) = \mathrm{bistableVectorField}(\omega, a, b, \sigma, z(t))$ within `s` at
`t` with $z(t) \ne 0$, the radial amplitude $r(u) = \|z(u)\|$ has derivative
$\mathrm{radialRHS}(a, b, \sigma, \|z(t)\|)$ within `s` at `t`. -/
theorem hasDerivWithinAt_norm_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bistableVectorField ω a b σ (z t)) s t) (hne : z t ≠ 0) :
    HasDerivWithinAt (fun u ↦ ‖z u‖) (radialRHS a b σ ‖z t‖) s t := by
  have hzn : 0 < ‖z t‖ := norm_pos_iff.mpr hne
  have hsq := (hasDerivWithinAt_norm_sq_of_bistable_ode hz).sqrt (sq_pos_of_pos hzn).ne'
  have heq : (fun u ↦ √(‖z u‖ ^ 2)) = fun u ↦ ‖z u‖ := by
    ext u
    exact Real.sqrt_sq (norm_nonneg (z u))
  rw [heq] at hsq
  refine hsq.congr_deriv ?_
  rw [Real.sqrt_sq hzn.le, radialRHS_eq_mul_radialGain]
  have hne' : ‖z t‖ ≠ 0 := hzn.ne'
  field_simp [hne']

end Papers.arxiv_2404_03409
