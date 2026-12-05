module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19494.FrenetReductions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classification of Dual Curves with Constant Curvature and Constant Torsion

Formalizes Section 6 ("Curves with constant curvature and torsion", lines 601–678 of
`curves-dual-space.tex`) of Rafael López, *Differential geometry of curves in dual space*
(`arXiv:2411.19494v1`), proved under standard Lean axioms:

1. **Helix parameter inversion**: `helixRadiusOfCurvTorsion` and `helixPitchOfCurvTorsion` invert
   $(r, h) \mapsto (r / m^2, h / m^2)$ with $m = \sqrt{r^2 + h^2}$.
2. **Explicit constant-invariant dual curve family**: `constInvariantsDualBeta` and
   `constInvariantsDualCurve` parametrize all dual curves in $\mathbb{D}^3$ with constant dual
   curvature $\kappa = k_1 + \varepsilon k_2$ ($k_1 > 0$) and constant dual torsion
   $\tau = \tau_1 + \varepsilon \tau_2$.
3. **Classification of constant-invariant dual curves**:
   `const_dualCurvature_dualTorsion_classification` and `const_dualCurvature_dualTorsion_iff` show
   that every $C^3$ arc-length dual curve on an open interval with constant dual curvature
   $k_1 + \varepsilon k_2$ ($k_1 > 0$) and constant dual torsion $\tau_1 + \varepsilon \tau_2$ is
   congruent via a proper dual rigid motion to `constInvariantsDualCurve`.
4. **Specializations to real curvature with pure dual or real torsion**:
   `const_real_dualCurvature_pure_dualTorsion_classification` ($\kappa = 1/r > 0$,
   $\tau = \varepsilon \tau_2$) and `const_real_dualCurvature_real_dualTorsion_classification`
   together with `planar_constInvariantsDualBeta_of_real_invariants` ($\kappa = k_1 > 0$,
   $\tau = \tau_1 \in \mathbb{R}$, proving that the dual part $\beta$ is planar).

## Main declarations

- `Papers.arxiv_2411_19494.helixRadiusOfCurvTorsion`,
  `Papers.arxiv_2411_19494.helixPitchOfCurvTorsion`.
- `Papers.arxiv_2411_19494.constInvariantsDualBeta`,
  `Papers.arxiv_2411_19494.constInvariantsDualCurve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_constInvariantsDualCurve`,
  `Papers.arxiv_2411_19494.dualCurvature_constInvariantsDualCurve`,
  `Papers.arxiv_2411_19494.dualTorsion_constInvariantsDualCurve`.
- `Papers.arxiv_2411_19494.const_dualCurvature_dualTorsion_classification`,
  `Papers.arxiv_2411_19494.const_dualCurvature_dualTorsion_iff`.
- `Papers.arxiv_2411_19494.const_real_dualCurvature_pure_dualTorsion_classification`,
  `Papers.arxiv_2411_19494.const_real_dualCurvature_real_dualTorsion_classification`,
  `Papers.arxiv_2411_19494.planar_constInvariantsDualBeta_of_real_invariants`.

## Source correspondence

- Section 6 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 608–671):
  `helixRadiusOfCurvTorsion` and `helixPitchOfCurvTorsion` (`\eqref{rh}`),
  `const_dualCurvature_dualTorsion_classification`,
  `const_real_dualCurvature_pure_dualTorsion_classification`,
  `const_real_dualCurvature_real_dualTorsion_classification` and
  `planar_constInvariantsDualBeta_of_real_invariants`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Helix Radius and Pitch Parameter Inversion -/

/-- Radius $r = k_1 / (k_1^2 + \tau_1^2)$ of a circular helix of curvature $k_1$ and torsion
$\tau_1$. -/
noncomputable def helixRadiusOfCurvTorsion (k₁ τ₁ : ℝ) : ℝ := k₁ / (k₁ ^ 2 + τ₁ ^ 2)

/-- Pitch parameter $h = \tau_1 / (k_1^2 + \tau_1^2)$ of a circular helix of curvature $k_1$ and
torsion $\tau_1$. -/
noncomputable def helixPitchOfCurvTorsion (k₁ τ₁ : ℝ) : ℝ := τ₁ / (k₁ ^ 2 + τ₁ ^ 2)

lemma helixRadiusOfCurvTorsion_def (k₁ τ₁ : ℝ) :
    helixRadiusOfCurvTorsion k₁ τ₁ = k₁ / (k₁ ^ 2 + τ₁ ^ 2) := by rfl

lemma helixPitchOfCurvTorsion_def (k₁ τ₁ : ℝ) :
    helixPitchOfCurvTorsion k₁ τ₁ = τ₁ / (k₁ ^ 2 + τ₁ ^ 2) := by rfl

theorem helixRadiusOfCurvTorsion_pos {k₁ : ℝ} (hk₁ : 0 < k₁) (τ₁ : ℝ) :
    0 < helixRadiusOfCurvTorsion k₁ τ₁ := by
  rw [helixRadiusOfCurvTorsion_def]; positivity

theorem helixRadiusOfCurvTorsion_sq_add_pitch_sq {k₁ τ₁ : ℝ} (hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0) :
    helixRadiusOfCurvTorsion k₁ τ₁ ^ 2 + helixPitchOfCurvTorsion k₁ τ₁ ^ 2 =
      (k₁ ^ 2 + τ₁ ^ 2)⁻¹ := by
  rw [helixRadiusOfCurvTorsion_def, helixPitchOfCurvTorsion_def]
  field_simp [hkt]

theorem helixRadiusOfCurvTorsion_div_sq_eq {k₁ τ₁ : ℝ} (hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0) :
    helixRadiusOfCurvTorsion k₁ τ₁ /
      √(helixRadiusOfCurvTorsion k₁ τ₁ ^ 2 + helixPitchOfCurvTorsion k₁ τ₁ ^ 2) ^ 2 = k₁ := by
  have hnonneg : 0 ≤ helixRadiusOfCurvTorsion k₁ τ₁ ^ 2 + helixPitchOfCurvTorsion k₁ τ₁ ^ 2 :=
    by positivity
  rw [Real.sq_sqrt hnonneg, helixRadiusOfCurvTorsion_sq_add_pitch_sq hkt,
    helixRadiusOfCurvTorsion_def]
  field_simp [hkt]

theorem helixPitchOfCurvTorsion_div_sq_eq {k₁ τ₁ : ℝ} (hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0) :
    helixPitchOfCurvTorsion k₁ τ₁ /
      √(helixRadiusOfCurvTorsion k₁ τ₁ ^ 2 + helixPitchOfCurvTorsion k₁ τ₁ ^ 2) ^ 2 = τ₁ := by
  have hnonneg : 0 ≤ helixRadiusOfCurvTorsion k₁ τ₁ ^ 2 + helixPitchOfCurvTorsion k₁ τ₁ ^ 2 :=
    by positivity
  rw [Real.sq_sqrt hnonneg, helixRadiusOfCurvTorsion_sq_add_pitch_sq hkt,
    helixPitchOfCurvTorsion_def]
  field_simp [hkt]

theorem helixRadiusOfCurvTorsion_of_div_sq {r : ℝ} (hr : 0 < r) (h : ℝ) :
    helixRadiusOfCurvTorsion (r / √(r ^ 2 + h ^ 2) ^ 2) (h / √(r ^ 2 + h ^ 2) ^ 2) = r := by
  have hd : 0 < r ^ 2 + h ^ 2 := by positivity
  rw [Real.sq_sqrt hd.le, helixRadiusOfCurvTorsion_def]
  field_simp [hd.ne']

theorem helixPitchOfCurvTorsion_of_div_sq {r : ℝ} (hr : 0 < r) (h : ℝ) :
    helixPitchOfCurvTorsion (r / √(r ^ 2 + h ^ 2) ^ 2) (h / √(r ^ 2 + h ^ 2) ^ 2) = h := by
  have hd : 0 < r ^ 2 + h ^ 2 := by positivity
  rw [Real.sq_sqrt hd.le, helixPitchOfCurvTorsion_def]
  field_simp [hd.ne']

/-! ### 2. Frenet Frame of the Canonical Circular Helix -/

private lemma hasDerivAt_vec3 {f₁ f₂ f₃ : ℝ → ℝ} {f₁' f₂' f₃' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) (h₃ : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![f₁', f₂', f₃']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂', f₃'] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂', f₃'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma contDiff_vec3 {k : WithTop ℕ∞} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) (h₃ : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 3))) := by
  rw [contDiff_piLp]; intro i; fin_cases i <;> assumption

private lemma hasDerivAt_cos_div (m s : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (u / m)) (-(Real.sin (s / m) * (1 / m))) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (s / m)).comp s ((hasDerivAt_id' s).div_const m)

private lemma hasDerivAt_sin_div (m s : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (u / m)) (Real.cos (s / m) * (1 / m)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (s / m)).comp s ((hasDerivAt_id' s).div_const m)

/-- First derivative of the canonical circular helix `helixAlpha r h`. -/
theorem deriv_helixAlpha (r h s : ℝ) :
    deriv (helixAlpha r h) s =
      toLp 2
        ![-(r / √(r ^ 2 + h ^ 2)) * Real.sin (s / √(r ^ 2 + h ^ 2)),
          (r / √(r ^ 2 + h ^ 2)) * Real.cos (s / √(r ^ 2 + h ^ 2)),
          h / √(r ^ 2 + h ^ 2)] := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have h0 : HasDerivAt (fun u ↦ r * Real.cos (u / m)) (-(r / m) * Real.sin (s / m)) s :=
    ((hasDerivAt_cos_div m s).const_mul r).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ r * Real.sin (u / m)) ((r / m) * Real.cos (s / m)) s :=
    ((hasDerivAt_sin_div m s).const_mul r).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ h * u / m) (h / m) s :=
    (((hasDerivAt_id' s).const_mul h).div_const m).congr_deriv (by ring)
  rw [funext (helixAlpha_def r h)]
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

private lemma deriv2_helixAlpha (r h s : ℝ) :
    deriv (deriv (helixAlpha r h)) s =
      toLp 2
        ![-(r / √(r ^ 2 + h ^ 2) ^ 2) * Real.cos (s / √(r ^ 2 + h ^ 2)),
          -(r / √(r ^ 2 + h ^ 2) ^ 2) * Real.sin (s / √(r ^ 2 + h ^ 2)),
          0] := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have h0 : HasDerivAt (fun u ↦ -(r / m) * Real.sin (u / m))
      (-(r / m ^ 2) * Real.cos (s / m)) s :=
    ((hasDerivAt_sin_div m s).const_mul (-(r / m))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ (r / m) * Real.cos (u / m))
      (-(r / m ^ 2) * Real.sin (s / m)) s :=
    ((hasDerivAt_cos_div m s).const_mul (r / m)).congr_deriv (by ring)
  rw [funext (deriv_helixAlpha r h)]
  exact (hasDerivAt_vec3 h0 h1 (hasDerivAt_const s (h / m))).deriv

/-- Principal normal vector of `helixAlpha r h` for $r > 0$. -/
theorem principalNormal_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    principalNormal (helixAlpha r h) s =
      toLp 2 ![-Real.cos (s / √(r ^ 2 + h ^ 2)), -Real.sin (s / √(r ^ 2 + h ^ 2)), 0] := by
  have hm_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm_sq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hunit : ∀ᶠ u in 𝓝 s, ‖deriv (helixAlpha r h) u‖ = 1 :=
    Filter.eventually_of_mem univ_mem fun u _ ↦ norm_deriv_helixAlpha hr h u
  have hκ_eq : ‖deriv (deriv (helixAlpha r h)) s‖ = r / √(r ^ 2 + h ^ 2) ^ 2 := by
    rw [← frenetCurvature_of_unitSpeed ((contDiff_helixAlpha hr h).contDiffAt) hunit,
      frenetCurvature_helixAlpha hr, hm_sq]
  rw [principalNormal_def,
    curveNormalAccel_of_unitSpeed ((contDiff_helixAlpha hr h).contDiffAt) hunit,
    hκ_eq, deriv2_helixAlpha]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hr.ne', hm_ne]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [hr.ne', hm_ne]
  · simp

/-- Binormal vector of `helixAlpha r h` for $r > 0$. -/
theorem curveBinormal_helixAlpha {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    curveBinormal (helixAlpha r h) s =
      toLp 2
        ![(h / √(r ^ 2 + h ^ 2)) * Real.sin (s / √(r ^ 2 + h ^ 2)),
          -(h / √(r ^ 2 + h ^ 2)) * Real.cos (s / √(r ^ 2 + h ^ 2)),
          r / √(r ^ 2 + h ^ 2)] := by
  rw [curveBinormal_eq_cross3, curveTangent_def, norm_deriv_helixAlpha hr h s, inv_one, one_smul,
    deriv_helixAlpha, principalNormal_helixAlpha hr]
  ext i
  fin_cases i
  · simp [cross3_apply_zero]
  · simp [cross3_apply_one]
  · simp [cross3_apply_two]
    have hsc := Real.sin_sq_add_cos_sq (s / √(r ^ 2 + h ^ 2))
    linear_combination (r / √(r ^ 2 + h ^ 2)) * hsc

/-! ### 3. Explicit Constant-Curvature, Constant-Torsion Dual Curve Family -/

/-- Dual part $\beta(s) \in \mathbb{R}^3$ of the explicit family of dual curves with constant dual
curvature and constant dual torsion. -/
noncomputable def constInvariantsDualBeta (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let m : ℝ := √(r ^ 2 + h ^ 2)
  let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
  let B : ℝ := r * s * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
  Real.cos (s / m) • toLp 2 ![-A, B / m, -c₃ * r * m] +
    Real.sin (s / m) • toLp 2 ![-B / m, -A, c₂ * r] +
    s • toLp 2 ![c₃ * h, -c₂ * h / m, (r / m) * (r * τ₂ - h * k₂)] + q₀

lemma constInvariantsDualBeta_def (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ s =
      let m : ℝ := √(r ^ 2 + h ^ 2)
      let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
      let B : ℝ := r * s * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
      Real.cos (s / m) • toLp 2 ![-A, B / m, -c₃ * r * m] +
        Real.sin (s / m) • toLp 2 ![-B / m, -A, c₂ * r] +
        s • toLp 2 ![c₃ * h, -c₂ * h / m, (r / m) * (r * τ₂ - h * k₂)] + q₀ := by rfl

/-- Explicit family of dual space curves $\gamma(s) = \alpha(s) + \varepsilon\beta(s)$ in
$\mathbb{D}^3$ having constant dual curvature $r / m^2 + \varepsilon k_2$ and constant dual torsion
$h / m^2 + \varepsilon \tau_2$. -/
noncomputable def constInvariantsDualCurve (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : DualSpace 3 :=
  dualVec (helixAlpha r h s) (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ s)

lemma constInvariantsDualCurve_def (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀ s =
      dualVec (helixAlpha r h s) (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ s) := by rfl

@[simp] theorem realPartCurve_constInvariantsDualCurve (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) :
    realPartCurve (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) = helixAlpha r h := by
  funext s; rw [realPartCurve_def, constInvariantsDualCurve_def, realPartVec_dualVec]

@[simp] theorem dualPartCurve_constInvariantsDualCurve (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) :
    dualPartCurve (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) =
      constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ := by
  funext s; rw [dualPartCurve_def, constInvariantsDualCurve_def, dualPartVec_dualVec]

private lemma constInvariantsDualBeta_eq_vec3 (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
    let B : ℝ := r * s * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
    constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ s =
      toLp 2
        ![Real.cos (s / m) * (-A) + Real.sin (s / m) * (-B / m) + s * (c₃ * h) + q₀.ofLp 0,
          Real.cos (s / m) * (B / m) + Real.sin (s / m) * (-A) + s * (-c₂ * h / m) + q₀.ofLp 1,
          Real.cos (s / m) * (-c₃ * r * m) + Real.sin (s / m) * (c₂ * r) +
            s * ((r / m) * (r * τ₂ - h * k₂)) + q₀.ofLp 2] := by
  ext i; fin_cases i <;> simp [constInvariantsDualBeta_def]

theorem contDiff_constInvariantsDualBeta (r h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
  let B : ℝ → ℝ := fun s ↦ r * s * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
  have hcos : ContDiff ℝ n (fun s ↦ Real.cos (s / m)) :=
    Real.contDiff_cos.comp (contDiff_id.div_const m)
  have hsin : ContDiff ℝ n (fun s ↦ Real.sin (s / m)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const m)
  have hB : ContDiff ℝ n B :=
    ((contDiff_const.mul contDiff_id).mul contDiff_const).add contDiff_const
  rw [funext (constInvariantsDualBeta_eq_vec3 r h k₂ τ₂ c₁ c₂ c₃ q₀)]
  refine contDiff_vec3 ?_ ?_ ?_
  · exact (((hcos.mul contDiff_const).add (hsin.mul (hB.neg.div_const m))).add
      (contDiff_id.mul contDiff_const)).add contDiff_const
  · exact (((hcos.mul (hB.div_const m)).add (hsin.mul contDiff_const)).add
      (contDiff_id.mul contDiff_const)).add contDiff_const
  · exact (((hcos.mul contDiff_const).add (hsin.mul contDiff_const)).add
      (contDiff_id.mul contDiff_const)).add contDiff_const

theorem contDiff_constInvariantsDualCurve {r : ℝ} (hr : 0 < r) (h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) := by
  rw [funext (constInvariantsDualCurve_def r h k₂ τ₂ c₁ c₂ c₃ q₀), contDiff_dualVec_iff]
  exact ⟨contDiff_helixAlpha hr h, contDiff_constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀⟩

/-- Principal-normal coordinate $x_0(s) = \langle \beta'(s), N_\alpha(s)\rangle$ for the explicit
constant-invariant family. -/
noncomputable def constInvariantsNormalCoord (r h k₂ τ₂ c₁ c₂ c₃ s : ℝ) : ℝ :=
  let m : ℝ := √(r ^ 2 + h ^ 2)
  (r * (r * k₂ + h * τ₂) / m ^ 2) * s - c₃ * h * Real.cos (s / m) +
    (c₂ * h / m) * Real.sin (s / m) + c₃ * h + c₁

/-- Binormal coordinate $y_0(s) = \langle \beta'(s), B_\alpha(s)\rangle$ for the explicit
constant-invariant family. -/
noncomputable def constInvariantsBinormalCoord (r h k₂ τ₂ c₂ c₃ s : ℝ) : ℝ :=
  let m : ℝ := √(r ^ 2 + h ^ 2)
  (r * τ₂ - h * k₂) + c₂ * Real.cos (s / m) + m * c₃ * Real.sin (s / m)

private lemma deriv_constInvariantsDualBeta {r : ℝ} (hr : 0 < r) (h k₂ τ₂ c₁ c₂ c₃ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
    let B : ℝ := r * s * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
    deriv (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀) s =
      toLp 2
        ![((A - r * (r * k₂ + h * τ₂)) / m) * Real.sin (s / m) -
            (B / m ^ 2) * Real.cos (s / m) + c₃ * h,
          -((A - r * (r * k₂ + h * τ₂)) / m) * Real.cos (s / m) -
            (B / m ^ 2) * Real.sin (s / m) - c₂ * h / m,
          c₃ * r * Real.sin (s / m) + (c₂ * r / m) * Real.cos (s / m) +
            (r / m) * (r * τ₂ - h * k₂)] := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  let A : ℝ := (r ^ 2 - h ^ 2) * k₂ + 2 * r * h * τ₂
  let B : ℝ → ℝ := fun u ↦ r * u * (r * k₂ + h * τ₂) + m ^ 2 * (c₃ * h + c₁)
  have hB_has : ∀ u, HasDerivAt B (r * (r * k₂ + h * τ₂)) u := fun u ↦
    ((((hasDerivAt_id' u).const_mul r).mul_const (r * k₂ + h * τ₂)).add_const
      (m ^ 2 * (c₃ * h + c₁))).congr_deriv (by ring)
  have h0 : HasDerivAt
      (fun u ↦ Real.cos (u / m) * (-A) + Real.sin (u / m) * (-B u / m) + u * (c₃ * h) + q₀.ofLp 0)
      (((A - r * (r * k₂ + h * τ₂)) / m) * Real.sin (s / m) -
        (B s / m ^ 2) * Real.cos (s / m) + c₃ * h) s := by
    have hd := ((((hasDerivAt_cos_div m s).mul_const (-A)).add
      ((hasDerivAt_sin_div m s).mul ((hB_has s).neg.div_const m))).add
      ((hasDerivAt_id' s).mul_const (c₃ * h))).add_const (q₀.ofLp 0)
    refine hd.congr_deriv ?_
    dsimp only [Pi.neg_apply]; field_simp [hm_pos.ne']; ring
  have h1 : HasDerivAt
      (fun u ↦ Real.cos (u / m) * (B u / m) + Real.sin (u / m) * (-A) +
        u * (-c₂ * h / m) + q₀.ofLp 1)
      (-((A - r * (r * k₂ + h * τ₂)) / m) * Real.cos (s / m) -
        (B s / m ^ 2) * Real.sin (s / m) - c₂ * h / m) s := by
    have hd := ((((hasDerivAt_cos_div m s).mul ((hB_has s).div_const m)).add
      ((hasDerivAt_sin_div m s).mul_const (-A))).add
      ((hasDerivAt_id' s).mul_const (-c₂ * h / m))).add_const (q₀.ofLp 1)
    refine hd.congr_deriv ?_
    field_simp [hm_pos.ne']; ring
  have h2 : HasDerivAt
      (fun u ↦ Real.cos (u / m) * (-c₃ * r * m) + Real.sin (u / m) * (c₂ * r) +
        u * ((r / m) * (r * τ₂ - h * k₂)) + q₀.ofLp 2)
      (c₃ * r * Real.sin (s / m) + (c₂ * r / m) * Real.cos (s / m) +
        (r / m) * (r * τ₂ - h * k₂)) s := by
    have hd := ((((hasDerivAt_cos_div m s).mul_const (-c₃ * r * m)).add
      ((hasDerivAt_sin_div m s).mul_const (c₂ * r))).add
      ((hasDerivAt_id' s).mul_const ((r / m) * (r * τ₂ - h * k₂)))).add_const (q₀.ofLp 2)
    refine hd.congr_deriv ?_
    field_simp [hm_pos.ne']
  rw [funext (constInvariantsDualBeta_eq_vec3 r h k₂ τ₂ c₁ c₂ c₃ q₀)]
  exact (hasDerivAt_vec3 h0 h1 h2).deriv

/-- Normal-plane decomposition $\beta'(s) = x_0(s) N_\alpha(s) + y_0(s) B_\alpha(s)$ for the
explicit constant-invariant family. -/
theorem deriv_constInvariantsDualBeta_eq_normal_binormal {r : ℝ} (hr : 0 < r)
    (h k₂ τ₂ c₁ c₂ c₃ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    deriv (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀) s =
      constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃ s • principalNormal (helixAlpha r h) s +
        constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃ s • curveBinormal (helixAlpha r h) s := by
  have hm_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsc := Real.sin_sq_add_cos_sq (s / √(r ^ 2 + h ^ 2))
  rw [deriv_constInvariantsDualBeta hr, principalNormal_helixAlpha hr, curveBinormal_helixAlpha hr]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, constInvariantsNormalCoord, constInvariantsBinormalCoord]
    field_simp [hm_ne]
    linear_combination -(h * √(r ^ 2 + h ^ 2) ^ 2 * c₃) * hsc
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, constInvariantsNormalCoord,
      constInvariantsBinormalCoord]
    field_simp [hm_ne]
    linear_combination (h * √(r ^ 2 + h ^ 2) * c₂) * hsc
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val, constInvariantsNormalCoord, constInvariantsBinormalCoord]
    field_simp [hm_ne]; ring

/-- Every member of `constInvariantsDualCurve` is an arc-length dual curve on $\mathbb{R}$. -/
theorem isArcLengthDualCurveOn_constInvariantsDualCurve {r : ℝ} (hr : 0 < r)
    (h k₂ τ₂ c₁ c₂ c₃ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) :
    IsArcLengthDualCurveOn (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) Set.univ := by
  rw [isArcLengthDualCurveOn_iff isOpen_univ, realPartCurve_constInvariantsDualCurve,
    dualPartCurve_constInvariantsDualCurve]
  refine ⟨(contDiff_constInvariantsDualCurve hr h k₂ τ₂ c₁ c₂ c₃ q₀ (n := 1)).contDiffOn,
    fun s _ ↦ ⟨norm_deriv_helixAlpha hr h s, ?_⟩⟩
  rw [deriv_constInvariantsDualBeta_eq_normal_binormal hr, inner_add_right,
    real_inner_smul_right, real_inner_smul_right,
    ← show curveTangent (helixAlpha r h) s = deriv (helixAlpha r h) s by
      rw [curveTangent_def, norm_deriv_helixAlpha hr h s, inv_one, one_smul],
    inner_curveTangent_principalNormal, inner_curveTangent_curveBinormal,
    mul_zero, mul_zero, add_zero]

private lemma contDiff_constInvariantsNormalCoord (r h k₂ τ₂ c₁ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hcos : ContDiff ℝ n (fun s ↦ Real.cos (s / m)) :=
    Real.contDiff_cos.comp (contDiff_id.div_const m)
  have hsin : ContDiff ℝ n (fun s ↦ Real.sin (s / m)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const m)
  unfold constInvariantsNormalCoord
  exact (((((contDiff_const.mul contDiff_id).sub (contDiff_const.mul hcos)).add
    (contDiff_const.mul hsin)).add contDiff_const).add contDiff_const)

private lemma contDiff_constInvariantsBinormalCoord (r h k₂ τ₂ c₂ c₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hcos : ContDiff ℝ n (fun s ↦ Real.cos (s / m)) :=
    Real.contDiff_cos.comp (contDiff_id.div_const m)
  have hsin : ContDiff ℝ n (fun s ↦ Real.sin (s / m)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const m)
  unfold constInvariantsBinormalCoord
  exact ((contDiff_const.add (contDiff_const.mul hcos)).add (contDiff_const.mul hsin))

private lemma deriv_constInvariantsNormalCoord (r h k₂ τ₂ c₁ c₂ c₃ s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    deriv (constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃) s =
      r * (r * k₂ + h * τ₂) / m ^ 2 + (c₃ * h / m) * Real.sin (s / m) +
        (c₂ * h / m ^ 2) * Real.cos (s / m) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hd : HasDerivAt (constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃)
      (r * (r * k₂ + h * τ₂) / m ^ 2 + (c₃ * h / m) * Real.sin (s / m) +
        (c₂ * h / m ^ 2) * Real.cos (s / m)) s := by
    have h0 := (((((hasDerivAt_id' s).const_mul (r * (r * k₂ + h * τ₂) / m ^ 2)).sub
      ((hasDerivAt_cos_div m s).const_mul (c₃ * h))).add
      ((hasDerivAt_sin_div m s).const_mul (c₂ * h / m))).add_const (c₃ * h)).add_const c₁
    exact h0.congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_constInvariantsBinormalCoord {r : ℝ} (hr : 0 < r) (h k₂ τ₂ c₂ c₃ s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    deriv (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃) s =
      -(c₂ / m) * Real.sin (s / m) + c₃ * Real.cos (s / m) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hm_ne : m ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd : HasDerivAt (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃)
      (-(c₂ / m) * Real.sin (s / m) + c₃ * Real.cos (s / m)) s := by
    have h0 := (((hasDerivAt_cos_div m s).const_mul c₂).const_add (r * τ₂ - h * k₂)).add
      ((hasDerivAt_sin_div m s).const_mul (m * c₃))
    refine h0.congr_deriv ?_
    field_simp [hm_ne]
  exact hd.deriv

private lemma deriv2_constInvariantsBinormalCoord {r : ℝ} (hr : 0 < r) (h k₂ τ₂ c₂ c₃ s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    deriv (deriv (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃)) s =
      -(c₂ / m ^ 2) * Real.cos (s / m) - (c₃ / m) * Real.sin (s / m) := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  rw [funext (deriv_constInvariantsBinormalCoord hr h k₂ τ₂ c₂ c₃)]
  have hd : HasDerivAt (fun u ↦ -(c₂ / m) * Real.sin (u / m) + c₃ * Real.cos (u / m))
      (-(c₂ / m ^ 2) * Real.cos (s / m) - (c₃ / m) * Real.sin (s / m)) s := by
    have h0 := ((hasDerivAt_sin_div m s).const_mul (-(c₂ / m))).add
      ((hasDerivAt_cos_div m s).const_mul c₃)
    exact h0.congr_deriv (by ring)
  exact hd.deriv

private lemma constInvariants_normal_binormal_ode_ids {r : ℝ} (hr : 0 < r)
    (h k₂ τ₂ c₁ c₂ c₃ s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    let x := constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃
    let y := constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃
    deriv x s - y s * (h / m ^ 2) = k₂ ∧
      deriv (deriv y) s + (h / m ^ 2) * deriv x s + (r / m ^ 2) ^ 2 * y s =
        (r / m ^ 2) * τ₂ := by
  have hm_ne : √(r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hm_sq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hx' := deriv_constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃ s
  have hy'' := deriv2_constInvariantsBinormalCoord hr h k₂ τ₂ c₂ c₃ s
  dsimp only at hx' hy''
  constructor
  · rw [hx']
    simp only [constInvariantsBinormalCoord]
    field_simp [hm_ne]
    simp only [hm_sq]; ring
  · rw [hy'', hx']
    simp only [constInvariantsBinormalCoord]
    field_simp [hm_ne]
    simp only [hm_sq]; ring

/-- Every curve in `constInvariantsDualCurve` has constant dual curvature
$r / m^2 + \varepsilon k_2$. -/
theorem dualCurvature_constInvariantsDualCurve {r : ℝ} (hr : 0 < r)
    (h k₂ τ₂ c₁ c₂ c₃ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    dualCurvature (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) s =
      TrivSqZeroExt.inl (r / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr k₂ := by
  have hm_sq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hκ_pos : ∀ u ∈ (Set.univ : Set ℝ), 0 < frenetCurvature (helixAlpha r h) u := fun u _ ↦ by
    rw [frenetCurvature_helixAlpha hr]; positivity
  have hτ_cd : ContDiffOn ℝ 1 (frenetTorsion (helixAlpha r h)) Set.univ := by
    rw [show frenetTorsion (helixAlpha r h) = fun _ ↦ h / (r ^ 2 + h ^ 2) from
      funext (frenetTorsion_helixAlpha hr h)]
    exact contDiffOn_const
  obtain ⟨hcurv, -, -⟩ := dualInvariants_of_normal_binormal_ode isOpen_univ
    (contDiff_helixAlpha hr h).contDiffOn (fun u _ ↦ norm_deriv_helixAlpha hr h u)
    hκ_pos hτ_cd (contDiff_constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀).contDiffOn
    (contDiff_constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃).contDiffOn
    (contDiff_constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃).contDiffOn
    (fun u _ ↦ deriv_constInvariantsDualBeta_eq_normal_binormal hr h k₂ τ₂ c₁ c₂ c₃ q₀ u)
    (Set.mem_univ s)
  have hode := (constInvariants_normal_binormal_ode_ids hr h k₂ τ₂ c₁ c₂ c₃ s).1
  rw [funext (constInvariantsDualCurve_def r h k₂ τ₂ c₁ c₂ c₃ q₀), hcurv,
    frenetCurvature_helixAlpha hr, frenetTorsion_helixAlpha hr, hm_sq]
  rw [hm_sq] at hode
  rw [hode]

/-- Every curve in `constInvariantsDualCurve` has constant dual torsion
$h / m^2 + \varepsilon \tau_2$. -/
theorem dualTorsion_constInvariantsDualCurve {r : ℝ} (hr : 0 < r)
    (h k₂ τ₂ c₁ c₂ c₃ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    dualTorsion (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) s =
      TrivSqZeroExt.inl (h / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr τ₂ := by
  have hm_sq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hκ_pos : ∀ u ∈ (Set.univ : Set ℝ), 0 < frenetCurvature (helixAlpha r h) u := fun u _ ↦ by
    rw [frenetCurvature_helixAlpha hr]; positivity
  have hτ_cd : ContDiffOn ℝ 1 (frenetTorsion (helixAlpha r h)) Set.univ := by
    rw [show frenetTorsion (helixAlpha r h) = fun _ ↦ h / (r ^ 2 + h ^ 2) from
      funext (frenetTorsion_helixAlpha hr h)]
    exact contDiffOn_const
  obtain ⟨-, hfst, hsnd⟩ := dualInvariants_of_normal_binormal_ode isOpen_univ
    (contDiff_helixAlpha hr h).contDiffOn (fun u _ ↦ norm_deriv_helixAlpha hr h u)
    hκ_pos hτ_cd (contDiff_constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀).contDiffOn
    (contDiff_constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃).contDiffOn
    (contDiff_constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃).contDiffOn
    (fun u _ ↦ deriv_constInvariantsDualBeta_eq_normal_binormal hr h k₂ τ₂ c₁ c₂ c₃ q₀ u)
    (Set.mem_univ s)
  have hκ_const : deriv (frenetCurvature (helixAlpha r h)) s = 0 := by
    rw [show frenetCurvature (helixAlpha r h) = fun _ ↦ r / (r ^ 2 + h ^ 2) from
      funext (frenetCurvature_helixAlpha hr h), deriv_const]
  have hτ_const : deriv (frenetTorsion (helixAlpha r h)) s = 0 := by
    rw [show frenetTorsion (helixAlpha r h) = fun _ ↦ h / (r ^ 2 + h ^ 2) from
      funext (frenetTorsion_helixAlpha hr h), deriv_const]
  rw [frenetCurvature_helixAlpha hr, frenetTorsion_helixAlpha hr, hκ_const, hτ_const] at hsnd
  rw [frenetTorsion_helixAlpha hr] at hfst
  have hode := (constInvariants_normal_binormal_ode_ids hr h k₂ τ₂ c₁ c₂ c₃ s).2
  rw [hm_sq] at hode
  have hd : 0 < r ^ 2 + h ^ 2 := by positivity
  have hκ_ne : r / (r ^ 2 + h ^ 2) ≠ 0 := by positivity
  have hsnd_eq : (dualTorsion (constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀) s).snd = τ₂ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hκ_ne)
    rw [funext (constInvariantsDualCurve_def r h k₂ τ₂ c₁ c₂ c₃ q₀), hsnd]
    calc r / (r ^ 2 + h ^ 2) * deriv (deriv (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃)) s +
          r / (r ^ 2 + h ^ 2) *
            (h / (r ^ 2 + h ^ 2) * deriv (constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃) s +
              constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃ s * 0) -
          0 * (h / (r ^ 2 + h ^ 2) * constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃ s +
            deriv (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃) s) +
          (r / (r ^ 2 + h ^ 2)) ^ 3 * constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃ s
        = (r / (r ^ 2 + h ^ 2)) *
            (deriv (deriv (constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃)) s +
              (h / (r ^ 2 + h ^ 2)) * deriv (constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃) s +
              (r / (r ^ 2 + h ^ 2)) ^ 2 * constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃ s) := by
          ring
      _ = (r / (r ^ 2 + h ^ 2)) * ((r / (r ^ 2 + h ^ 2)) * τ₂) := by rw [hode]
      _ = (r / (r ^ 2 + h ^ 2)) ^ 2 * τ₂ := by ring
  ext
  · rw [funext (constInvariantsDualCurve_def r h k₂ τ₂ c₁ c₂ c₃ q₀), hfst, hm_sq]; simp
  · rw [hsnd_eq]; simp

/-! ### 4. Classification Theorem for Constant Dual Curvature and Torsion -/

private lemma det_symm_eq_one_of_det_eq_one
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hdet : Q.toLinearMap.det = 1) : Q.symm.toLinearMap.det = 1 := by
  have hcomp : Q.toLinearMap.comp Q.symm.toLinearMap = LinearMap.id := by
    ext x; simp
  have hmul := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, hdet, one_mul] at hmul
  exact hmul

private lemma realPart_eq_rigidMotion_helixAlpha_on_interval
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ τ₁ τ₂ : ℝ)
    (hκ : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl k₁ + TrivSqZeroExt.inr k₂)
    (hτ : ∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inl τ₁ + TrivSqZeroExt.inr τ₂) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ : EuclideanSpace ℝ (Fin 3)),
      Q.toLinearMap.det = 1 ∧
        ∀ s ∈ I, realPartCurve γ s =
          Q (helixAlpha (helixRadiusOfCurvTorsion k₁ τ₁)
            (helixPitchOfCurvTorsion k₁ τ₁) s) + p₀ := by
  have hI_open : IsOpen I := hI.isOpen
  let r : ℝ := helixRadiusOfCurvTorsion k₁ τ₁
  let h : ℝ := helixPitchOfCurvTorsion k₁ τ₁
  let α₀ := helixAlpha r h
  let α := realPartCurve γ
  have hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0 := by positivity
  have hr : 0 < r := helixRadiusOfCurvTorsion_pos hk₁ τ₁
  have hα3 : ContDiffOn ℝ 3 α I := contDiffOn_realPartCurve hγ
  have hspd : ∀ s ∈ I, ‖deriv α s‖ = 1 := fun s hs ↦
    (((isArcLengthDualCurveOn_iff hI_open).mp harc).2 s hs).1
  have hκ_α : ∀ s ∈ I, frenetCurvature α s = k₁ := fun s hs ↦ by
    have hfst := fst_dualCurvature hI_open (hγ.of_le (by norm_num)) harc hs
    rw [hκ s hs] at hfst; simpa using hfst.symm
  have hτ_α : ∀ s ∈ I, frenetTorsion α s = τ₁ := fun s hs ↦ by
    have hκ_pos : 0 < frenetCurvature α s := by rw [hκ_α s hs]; exact hk₁
    have hdt := dualTorsion_eq_frenet hI_open hγ harc hs hκ_pos
    have hfst := congrArg TrivSqZeroExt.fst hdt
    rw [hτ s hs] at hfst; simpa using hfst.symm
  have hκ_α₀ : ∀ s : ℝ, frenetCurvature α₀ s = k₁ := fun s ↦ by
    rw [frenetCurvature_helixAlpha hr, ← Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + h ^ 2)]
    exact helixRadiusOfCurvTorsion_div_sq_eq hkt
  have hτ_α₀ : ∀ s : ℝ, frenetTorsion α₀ s = τ₁ := fun s ↦ by
    rw [frenetTorsion_helixAlpha hr, ← Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + h ^ 2)]
    exact helixPitchOfCurvTorsion_div_sq_eq hkt
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  obtain ⟨a₀, b₀, _, hs₀_ab₀, _, hab₀_sub⟩ := openInterval_exists_Ioo_subset hI hs₀ hs₀
  obtain ⟨⟨Q, p₀⟩, ⟨hdet, heq₀⟩, _⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_ab₀
    (contDiff_helixAlpha hr h).contDiffOn (hα3.mono hab₀_sub)
    (fun s _ ↦ norm_deriv_helixAlpha hr h s) (fun s hs ↦ hspd s (hab₀_sub hs))
    (fun s _ ↦ by rw [hκ_α₀ s]; exact hk₁)
    (fun s hs ↦ by rw [hκ_α₀ s, hκ_α s (hab₀_sub hs)])
    (fun s hs ↦ by rw [hτ_α₀ s, hτ_α s (hab₀_sub hs)])
  refine ⟨Q, p₀, hdet, fun s hs ↦ ?_⟩
  obtain ⟨a, b, _, hs₀_ab, hs_ab, hab_sub⟩ := openInterval_exists_Ioo_subset hI hs₀ hs
  obtain ⟨⟨Q', p₀'⟩, ⟨hdet', heq'⟩, _⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_ab
    (contDiff_helixAlpha hr h).contDiffOn (hα3.mono hab_sub)
    (fun u _ ↦ norm_deriv_helixAlpha hr h u) (fun u hu ↦ hspd u (hab_sub hu))
    (fun u _ ↦ by rw [hκ_α₀ u]; exact hk₁)
    (fun u hu ↦ by rw [hκ_α₀ u, hκ_α u (hab_sub hu)])
    (fun u hu ↦ by rw [hτ_α₀ u, hτ_α u (hab_sub hu)])
  let c : ℝ := max a a₀
  let d : ℝ := min b b₀
  have hs₀_cd : s₀ ∈ Ioo c d := ⟨max_lt hs₀_ab.1 hs₀_ab₀.1, lt_min hs₀_ab.2 hs₀_ab₀.2⟩
  have hcd_ab : Ioo c d ⊆ Ioo a b := fun u hu ↦
    ⟨lt_of_le_of_lt (le_max_left a a₀) hu.1, lt_of_lt_of_le hu.2 (min_le_left b b₀)⟩
  have hcd_ab₀ : Ioo c d ⊆ Ioo a₀ b₀ := fun u hu ↦
    ⟨lt_of_le_of_lt (le_max_right a a₀) hu.1, lt_of_lt_of_le hu.2 (min_le_right b b₀)⟩
  obtain ⟨_, _, huniq_cd⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀_cd
    (contDiff_helixAlpha hr h).contDiffOn (hα3.mono (hcd_ab.trans hab_sub))
    (fun u _ ↦ norm_deriv_helixAlpha hr h u) (fun u hu ↦ hspd u (hab_sub (hcd_ab hu)))
    (fun u _ ↦ by rw [hκ_α₀ u]; exact hk₁)
    (fun u hu ↦ by rw [hκ_α₀ u, hκ_α u (hab_sub (hcd_ab hu))])
    (fun u hu ↦ by rw [hτ_α₀ u, hτ_α u (hab_sub (hcd_ab hu))])
  have hp_eq : (Q', p₀') = (Q, p₀) :=
    (huniq_cd (Q', p₀') ⟨hdet', fun u hu ↦ heq' u (hcd_ab hu)⟩).trans
      (huniq_cd (Q, p₀) ⟨hdet, fun u hu ↦ heq₀ u (hcd_ab₀ hu)⟩).symm
  have hQ_eq : Q' = Q := (Prod.ext_iff.mp hp_eq).1
  have hp₀_eq : p₀' = p₀ := (Prod.ext_iff.mp hp_eq).2
  rw [← hQ_eq, ← hp₀_eq]
  exact heq' s hs_ab

private lemma linear_ode_second_order_uniqueness {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {e : ℝ → ℝ} (he : ContDiffOn ℝ 2 e I) {m : ℝ} (hm : 0 < m)
    (hode : ∀ s ∈ I, deriv (deriv e) s + (1 / m ^ 2) * e s = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (he₀ : e s₀ = 0) (he'₀ : deriv e s₀ = 0) :
    ∀ s ∈ I, e s = 0 := by
  let E : ℝ → ℝ := fun s ↦ e s ^ 2 + m ^ 2 * deriv e s ^ 2
  have hI_open : IsOpen I := hI.isOpen
  have he1 : ContDiffOn ℝ 1 (deriv e) I :=
    he.deriv_of_isOpen hI_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hE_deriv : ∀ s ∈ I, HasDerivAt E 0 s := fun s hs ↦ by
    have hd1 : DifferentiableAt ℝ e s :=
      ((he.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hI_open.mem_nhds hs)
    have hd2 : DifferentiableAt ℝ (deriv e) s :=
      (he1.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hs)
    have hE := (hd1.hasDerivAt.pow 2).add ((hd2.hasDerivAt.pow 2).const_mul (m ^ 2))
    refine hE.congr_deriv ?_
    have hode_s : deriv (deriv e) s = -(1 / m ^ 2) * e s := by linarith [hode s hs]
    change 2 * e s ^ 1 * deriv e s + m ^ 2 * (2 * deriv e s ^ 1 * deriv (deriv e) s) = 0
    rw [pow_one, pow_one, hode_s]
    field_simp [hm.ne']; ring
  intro s hs
  have hEs := openInterval_eq_of_hasDerivAt_zero hI hE_deriv hs hs₀
  have hE₀ : E s₀ = 0 := by simp [E, he₀, he'₀]
  rw [hE₀] at hEs
  have hsq : e s ^ 2 = 0 := by
    nlinarith [sq_nonneg (e s), sq_nonneg (deriv e s), sq_nonneg m]
  exact sq_eq_zero_iff.mp hsq

private lemma canonical_helix_dual_classification
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {r : ℝ} (hr : 0 < r) (h k₂ τ₂ : ℝ)
    (hreal : ∀ s ∈ I, realPartCurve γ s = helixAlpha r h s)
    (hκ : ∀ s ∈ I, dualCurvature γ s =
      TrivSqZeroExt.inl (r / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr k₂)
    (hτ : ∀ s ∈ I, dualTorsion γ s =
      TrivSqZeroExt.inl (h / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr τ₂) :
    ∃ (q₀ : EuclideanSpace ℝ (Fin 3)) (c₁ c₂ c₃ : ℝ),
      ∀ s ∈ I, γ s = constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ q₀ s := by
  have hI_open : IsOpen I := hI.isOpen
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have hm_sq : √(r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  let α₀ := helixAlpha r h
  let β := dualPartCurve γ
  have hα_ev : ∀ s ∈ I, realPartCurve γ =ᶠ[𝓝 s] α₀ := fun s hs ↦
    Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hreal
  have hN_eq : ∀ s ∈ I, principalNormal (realPartCurve γ) s = principalNormal α₀ s := fun s hs ↦ by
    have hev := hα_ev s hs
    simp only [principalNormal_def, curveNormalAccel_def, hev.deriv_eq, hev.deriv.deriv_eq]
  have hB_eq : ∀ s ∈ I, curveBinormal (realPartCurve γ) s = curveBinormal α₀ s := fun s hs ↦ by
    have hev := hα_ev s hs
    simp only [curveBinormal_eq_cross3, curveTangent_def, hev.deriv_eq, hN_eq s hs]
  have hκ_pos_all : ∀ s ∈ I, 0 < frenetCurvature (realPartCurve γ) s := fun s hs ↦ by
    have hev := hα_ev s hs
    rw [show frenetCurvature (realPartCurve γ) s = frenetCurvature α₀ s by
      simp only [frenetCurvature_def, curveNormalAccel_def, hev.deriv_eq, hev.deriv.deriv_eq],
      frenetCurvature_helixAlpha hr]
    positivity
  have hτ_cd : ContDiffOn ℝ 1 (frenetTorsion (realPartCurve γ)) I := by
    have hcongr : EqOn (frenetTorsion (realPartCurve γ)) (fun _ ↦ h / (r ^ 2 + h ^ 2)) I :=
      fun s hs ↦ by
        have hev := hα_ev s hs
        have hB_ev : curveBinormal (realPartCurve γ) =ᶠ[𝓝 s] curveBinormal α₀ :=
          Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hB_eq
        rw [show frenetTorsion (realPartCurve γ) s = frenetTorsion α₀ s by
          simp only [frenetTorsion_def, hev.deriv_eq, hB_ev.deriv_eq, hN_eq s hs],
          frenetTorsion_helixAlpha hr]
    exact contDiffOn_const.congr hcongr
  obtain ⟨hx_raw, hy_raw⟩ := contDiffOn_normal_binormal_coords hI_open hγ harc hκ_pos_all hτ_cd
  let x : ℝ → ℝ := fun s ↦ ⟪deriv β s, principalNormal α₀ s⟫
  let y : ℝ → ℝ := fun s ↦ ⟪deriv β s, curveBinormal α₀ s⟫
  have hx_cd : ContDiffOn ℝ 1 x I := hx_raw.congr fun s hs ↦ by simp [x, β, hN_eq s hs]
  have hy_cd : ContDiffOn ℝ 2 y I := hy_raw.congr fun s hs ↦ by simp [y, β, hB_eq s hs]
  have hode_β : ∀ s ∈ I, deriv β s = x s • principalNormal α₀ s + y s • curveBinormal α₀ s :=
    fun s hs ↦ by
      have h := deriv_dualPart_eq_normal_binormal hI_open harc hs (hκ_pos_all s hs)
      rwa [hN_eq s hs, hB_eq s hs] at h
  have hκ_α₀ : ∀ u ∈ I, 0 < frenetCurvature α₀ u := fun u _ ↦ by
    rw [frenetCurvature_helixAlpha hr]; positivity
  have hτ_α₀ : ContDiffOn ℝ 1 (frenetTorsion α₀) I := by
    rw [show frenetTorsion α₀ = fun _ ↦ h / (r ^ 2 + h ^ 2) from
      funext (frenetTorsion_helixAlpha hr h)]
    exact contDiffOn_const
  have hγ_congr : ∀ s ∈ I, dualCurvature (fun u ↦ dualVec (α₀ u) (β u)) s = dualCurvature γ s ∧
      dualTorsion (fun u ↦ dualVec (α₀ u) (β u)) s = dualTorsion γ s := fun s hs ↦ by
    have hev : (fun u ↦ dualVec (α₀ u) (β u)) =ᶠ[𝓝 s] γ := by
      filter_upwards [hI_open.mem_nhds hs] with u hu
      change dualVec (helixAlpha r h u) (β u) = γ u
      rw [← hreal u hu, dualVec_realPartCurve_dualPartCurve]
    have hN_ev : dualNormal (fun u ↦ dualVec (α₀ u) (β u)) =ᶠ[𝓝 s] dualNormal γ := by
      filter_upwards [hI_open.mem_nhds hs] with u hu
      have hevu : (fun w ↦ dualVec (α₀ w) (β w)) =ᶠ[𝓝 u] γ := by
        filter_upwards [hI_open.mem_nhds hu] with w hw
        change dualVec (helixAlpha r h w) (β w) = γ w
        rw [← hreal w hw, dualVec_realPartCurve_dualPartCurve]
      simp only [dualNormal_def, dualCurvature_def, hevu.deriv.deriv_eq]
    refine ⟨by simp only [dualCurvature_def, hev.deriv.deriv_eq], ?_⟩
    simp only [dualTorsion_def, dualBinormal_def, dualTangent_def, hev.deriv_eq, hN_ev.self_of_nhds,
      hN_ev.deriv_eq]
  have hx_ode : ∀ s ∈ I, deriv x s = k₂ + (h / m ^ 2) * y s := fun s hs ↦ by
    obtain ⟨hcurv, -, -⟩ := dualInvariants_of_normal_binormal_ode hI_open
      (contDiff_helixAlpha hr h).contDiffOn (fun u _ ↦ norm_deriv_helixAlpha hr h u)
      hκ_α₀ hτ_α₀ ((contDiffOn_dualPartCurve hγ).of_le (by norm_num)) hx_cd hy_cd hode_β hs
    rw [(hγ_congr s hs).1, hκ s hs, frenetCurvature_helixAlpha hr,
      frenetTorsion_helixAlpha hr, hm_sq] at hcurv
    have hsnd := congrArg TrivSqZeroExt.snd hcurv
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add] at hsnd
    dsimp only [m]
    rw [hm_sq]
    linarith
  have hy_ode : ∀ s ∈ I, deriv (deriv y) s + (1 / m ^ 2) * y s = (r * τ₂ - h * k₂) / m ^ 2 :=
    fun s hs ↦ by
      obtain ⟨-, -, hsnd⟩ := dualInvariants_of_normal_binormal_ode hI_open
        (contDiff_helixAlpha hr h).contDiffOn (fun u _ ↦ norm_deriv_helixAlpha hr h u)
        hκ_α₀ hτ_α₀ ((contDiffOn_dualPartCurve hγ).of_le (by norm_num)) hx_cd hy_cd hode_β hs
      have hκ_c : deriv (frenetCurvature α₀) s = 0 := by
        rw [show frenetCurvature α₀ = fun _ ↦ r / (r ^ 2 + h ^ 2) from
          funext (frenetCurvature_helixAlpha hr h), deriv_const]
      have hτ_c : deriv (frenetTorsion α₀) s = 0 := by
        rw [show frenetTorsion α₀ = fun _ ↦ h / (r ^ 2 + h ^ 2) from
          funext (frenetTorsion_helixAlpha hr h), deriv_const]
      rw [(hγ_congr s hs).2, hτ s hs, frenetCurvature_helixAlpha hr, frenetTorsion_helixAlpha hr,
        hκ_c, hτ_c, hx_ode s hs, hm_sq] at hsnd
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add] at hsnd
      have hd : 0 < r ^ 2 + h ^ 2 := by positivity
      have hκ_ne : r / (r ^ 2 + h ^ 2) ≠ 0 := by positivity
      have hcancel : deriv (deriv y) s +
          (h / (r ^ 2 + h ^ 2) * (k₂ + h / (r ^ 2 + h ^ 2) * y s) + x s * 0) +
          (r / (r ^ 2 + h ^ 2)) ^ 2 * y s = (r / (r ^ 2 + h ^ 2)) * τ₂ := by
        apply mul_left_cancel₀ hκ_ne
        calc r / (r ^ 2 + h ^ 2) *
              (deriv (deriv y) s +
                (h / (r ^ 2 + h ^ 2) * (k₂ + h / (r ^ 2 + h ^ 2) * y s) + x s * 0) +
                (r / (r ^ 2 + h ^ 2)) ^ 2 * y s)
            = (r / (r ^ 2 + h ^ 2)) ^ 2 * τ₂ := by linarith [hsnd]
          _ = r / (r ^ 2 + h ^ 2) * ((r / (r ^ 2 + h ^ 2)) * τ₂) := by ring
      dsimp only [m]
      rw [hm_sq]
      field_simp [hd.ne'] at hcancel ⊢
      apply mul_left_cancel₀ hd.ne'
      linear_combination hcancel
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  let C : ℝ := Real.cos (s₀ / m)
  let S : ℝ := Real.sin (s₀ / m)
  let Δ : ℝ := y s₀ - (r * τ₂ - h * k₂)
  let D : ℝ := deriv y s₀
  let c₂ : ℝ := Δ * C - m * D * S
  let c₃ : ℝ := (Δ * S + m * D * C) / m
  let c₁ : ℝ := x s₀ - ((r * (r * k₂ + h * τ₂) / m ^ 2) * s₀ - c₃ * h * C +
    (c₂ * h / m) * S + c₃ * h)
  let x₀ := constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃
  let y₀ := constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃
  have hsc₀ : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq (s₀ / m)
  have hy₀_s₀ : y₀ s₀ = y s₀ := by
    change (r * τ₂ - h * k₂) + c₂ * C + m * c₃ * S = y s₀
    dsimp [c₂, c₃, Δ]; field_simp [hm_pos.ne']
    linear_combination (y s₀ - (r * τ₂ - h * k₂)) * hsc₀
  have hy'₀_s₀ : deriv y₀ s₀ = deriv y s₀ := by
    have h := deriv_constInvariantsBinormalCoord hr h k₂ τ₂ c₂ c₃ s₀
    change deriv y₀ s₀ = -(c₂ / m) * S + c₃ * C at h
    rw [h]; dsimp [c₂, c₃, D]; field_simp [hm_pos.ne']
    linear_combination (m * deriv y s₀) * hsc₀
  have hx₀_s₀ : x₀ s₀ = x s₀ := by
    change (r * (r * k₂ + h * τ₂) / m ^ 2) * s₀ - c₃ * h * C +
      (c₂ * h / m) * S + c₃ * h + c₁ = x s₀
    dsimp [c₁]; ring
  have hy_eq : ∀ s ∈ I, y s = y₀ s := fun s hs ↦ by
    have he_ode : ∀ u ∈ I, deriv (deriv (fun t ↦ y t - y₀ t)) u +
        (1 / m ^ 2) * (y u - y₀ u) = 0 := fun u hu ↦ by
      have hy_diff2 : ContDiffOn ℝ 2 y I := hy_cd
      have hy₀_diff2 : ContDiffOn ℝ 2 y₀ I :=
        (contDiff_constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃).contDiffOn
      have hd1 : deriv (fun t ↦ y t - y₀ t) =ᶠ[𝓝 u] fun t ↦ deriv y t - deriv y₀ t := by
        filter_upwards [hI_open.mem_nhds hu] with w hw
        exact (((hy_diff2.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
          (hI_open.mem_nhds hw)).hasDerivAt.sub
          (((hy₀_diff2.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
            (hI_open.mem_nhds hw)).hasDerivAt |>.deriv
      have hd2 : deriv (deriv (fun t ↦ y t - y₀ t)) u =
          deriv (deriv y) u - deriv (deriv y₀) u := by
        rw [hd1.deriv_eq]
        exact (((hy_diff2.deriv_of_isOpen hI_open (by norm_num)).differentiableOn
          one_ne_zero).differentiableAt (hI_open.mem_nhds hu)).hasDerivAt.sub
          (((hy₀_diff2.deriv_of_isOpen hI_open (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (hI_open.mem_nhds hu)).hasDerivAt |>.deriv
      have hy₀_ode : deriv (deriv y₀) u + (1 / m ^ 2) * y₀ u = (r * τ₂ - h * k₂) / m ^ 2 := by
        rw [deriv2_constInvariantsBinormalCoord hr]
        simp only [y₀, constInvariantsBinormalCoord, m]
        field_simp [hm_pos.ne']; ring
      rw [hd2]; linarith [hy_ode u hu, hy₀_ode]
    have he'_s₀ : deriv (fun t ↦ y t - y₀ t) s₀ = 0 := by
      have hy_s₀ :=
        (((hy_cd.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
          (hI_open.mem_nhds hs₀)).hasDerivAt
      have hy₀_s₀_has :=
        ((contDiff_constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃ (n := 1)).differentiable
          one_ne_zero s₀).hasDerivAt
      exact ((hy_s₀.sub hy₀_s₀_has).congr_deriv (by rw [hy'₀_s₀, sub_self])).deriv
    have hzero := linear_ode_second_order_uniqueness hI
      (hy_cd.sub (contDiff_constInvariantsBinormalCoord r h k₂ τ₂ c₂ c₃).contDiffOn) hm_pos
      he_ode hs₀ (sub_eq_zero.mpr hy₀_s₀.symm) he'_s₀ s hs
    exact sub_eq_zero.mp hzero
  have hx_eq : ∀ s ∈ I, x s = x₀ s := fun s hs ↦ by
    have hdiff_zero : ∀ u ∈ I, HasDerivAt (fun t ↦ x t - x₀ t) 0 u := fun u hu ↦ by
      have hx_u : DifferentiableAt ℝ x u :=
        (hx_cd.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hu)
      have hx₀_u : DifferentiableAt ℝ x₀ u :=
        (contDiff_constInvariantsNormalCoord r h k₂ τ₂ c₁ c₂ c₃ (n := 1)).differentiable
          one_ne_zero u
      have hx₀_ode : deriv x₀ u = k₂ + (h / m ^ 2) * y₀ u := by
        have h1 := (constInvariants_normal_binormal_ode_ids hr h k₂ τ₂ c₁ c₂ c₃ u).1
        change deriv x₀ u - y₀ u * (h / m ^ 2) = k₂ at h1
        linarith
      refine (hx_u.hasDerivAt.sub hx₀_u.hasDerivAt).congr_deriv ?_
      rw [hx_ode u hu, hx₀_ode, hy_eq u hu, sub_self]
    have h0 := openInterval_eq_of_hasDerivAt_zero hI hdiff_zero hs hs₀
    rw [show x s₀ - x₀ s₀ = 0 from sub_eq_zero.mpr hx₀_s₀.symm] at h0
    exact sub_eq_zero.mp h0
  let β₀ := constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ 0
  have hβ_diff_zero : ∀ u ∈ I, HasDerivAt (fun t ↦ β t - β₀ t) 0 u := fun u hu ↦ by
    have hβ_u : DifferentiableAt ℝ β u :=
      (((contDiffOn_dualPartCurve hγ).of_le (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hI_open.mem_nhds hu)
    have hβ₀_u : DifferentiableAt ℝ β₀ u :=
      (contDiff_constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ 0 (n := 1)).differentiable
        one_ne_zero u
    refine (hβ_u.hasDerivAt.sub hβ₀_u.hasDerivAt).congr_deriv ?_
    rw [hode_β u hu, deriv_constInvariantsDualBeta_eq_normal_binormal hr, hx_eq u hu, hy_eq u hu]
    exact sub_self _
  let q₀ : EuclideanSpace ℝ (Fin 3) := β s₀ - β₀ s₀
  refine ⟨q₀, c₁, c₂, c₃, fun s hs ↦ ?_⟩
  have hβ_s : β s = β₀ s + q₀ := by
    have h0 := openInterval_eq_of_hasDerivAt_zero hI hβ_diff_zero hs hs₀
    dsimp [q₀]; rw [← h0]; abel
  have hβ_add : β₀ s + q₀ = constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀ s := by
    simp [β₀, constInvariantsDualBeta_def, add_assoc]
  rw [← dualVec_realPartCurve_dualPartCurve γ s, hreal s hs]
  change dualVec (α₀ s) (β s) = _
  rw [hβ_s, hβ_add, constInvariantsDualCurve_def]

/-- **Classification of dual curves with constant curvature and constant torsion**: every $C^3$
arc-length dual curve $\gamma : \mathbb{R} \to \mathbb{D}^3$ on an open interval $I$ having constant
dual curvature $k_1 + \varepsilon k_2$ ($k_1 > 0$) and constant dual torsion
$\tau_1 + \varepsilon \tau_2$ is properly rigid-motion congruent on $I$ to a member of
`constInvariantsDualCurve`. -/
theorem const_dualCurvature_dualTorsion_classification
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ τ₁ τ₂ : ℝ)
    (hκ : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl k₁ + TrivSqZeroExt.inr k₂)
    (hτ : ∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inl τ₁ + TrivSqZeroExt.inr τ₂) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ q₀ : EuclideanSpace ℝ (Fin 3)) (c₁ c₂ c₃ : ℝ),
      Q.toLinearMap.det = 1 ∧
        ∀ s ∈ I, γ s =
          dualRigidMotion Q p₀ q₀
            (constInvariantsDualCurve
              (helixRadiusOfCurvTorsion k₁ τ₁)
              (helixPitchOfCurvTorsion k₁ τ₁) k₂ τ₂ c₁ c₂ c₃ 0) s := by
  let r : ℝ := helixRadiusOfCurvTorsion k₁ τ₁
  let h : ℝ := helixPitchOfCurvTorsion k₁ τ₁
  have hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0 := by positivity
  have hr : 0 < r := helixRadiusOfCurvTorsion_pos hk₁ τ₁
  obtain ⟨Q, p₀, hdet, hreal⟩ :=
    realPart_eq_rigidMotion_helixAlpha_on_interval hI hγ harc hk₁ k₂ τ₁ τ₂ hκ hτ
  have hdet_symm : Q.symm.toLinearMap.det = 1 := det_symm_eq_one_of_det_eq_one hdet
  let γ1 : ℝ → DualSpace 3 := dualRigidMotion Q.symm (-Q.symm p₀) 0 γ
  have hγ1_3 : ContDiffOn ℝ 3 γ1 I := contDiffOn_dualRigidMotion Q.symm (-Q.symm p₀) 0 hγ
  have harc1 : IsArcLengthDualCurveOn γ1 I :=
    isArcLengthDualCurveOn_dualRigidMotion Q.symm (-Q.symm p₀) 0 harc
  have hreal1 : ∀ s ∈ I, realPartCurve γ1 s = helixAlpha r h s := fun s hs ↦ by
    simp [γ1, realPartCurve_dualRigidMotion, hreal s hs, r, h]
  have hκ_eq : r / √(r ^ 2 + h ^ 2) ^ 2 = k₁ := helixRadiusOfCurvTorsion_div_sq_eq hkt
  have hτ_eq : h / √(r ^ 2 + h ^ 2) ^ 2 = τ₁ := helixPitchOfCurvTorsion_div_sq_eq hkt
  have hκ1 : ∀ s ∈ I, dualCurvature γ1 s =
      TrivSqZeroExt.inl (r / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr k₂ := fun s hs ↦ by
    rw [dualCurvature_dualRigidMotion, hκ s hs, hκ_eq]
  have hτ1 : ∀ s ∈ I, dualTorsion γ1 s =
      TrivSqZeroExt.inl (h / √(r ^ 2 + h ^ 2) ^ 2) + TrivSqZeroExt.inr τ₂ := fun s hs ↦ by
    rw [dualTorsion_dualRigidMotion hdet_symm, hτ s hs, hτ_eq]
  obtain ⟨q₀', c₁, c₂, c₃, hγ1_eq⟩ :=
    canonical_helix_dual_classification hI hγ1_3 harc1 hr h k₂ τ₂ hreal1 hκ1 hτ1
  refine ⟨Q, p₀, Q q₀', c₁, c₂, c₃, hdet, fun s hs ↦ ?_⟩
  have hpt := hγ1_eq s hs
  have hreal_pt := congrArg realPartVec hpt
  have hdual_pt := congrArg dualPartVec hpt
  simp only [γ1, dualRigidMotion_def, realPartVec_dualVec, dualPartVec_dualVec,
    constInvariantsDualCurve_def, add_zero] at hreal_pt hdual_pt
  have hdual_β : constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ q₀' s =
      constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ 0 s + q₀' := by
    simp [constInvariantsDualBeta_def, add_assoc]
  rw [hdual_β] at hdual_pt
  have hdual_γ : dualPartCurve γ s =
      Q (constInvariantsDualBeta r h k₂ τ₂ c₁ c₂ c₃ 0 s) + Q q₀' := by
    have hq := congrArg Q hdual_pt
    simpa [map_add] using hq
  rw [← dualVec_realPartCurve_dualPartCurve γ s, hreal s hs, hdual_γ, dualRigidMotion_def,
    realPartCurve_constInvariantsDualCurve, dualPartCurve_constInvariantsDualCurve]

/-- Bidirectional characterization of $C^3$ arc-length dual curves with constant dual curvature
($k_1 > 0$) and constant dual torsion on an open interval $I$. -/
theorem const_dualCurvature_dualTorsion_iff
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ τ₁ τ₂ : ℝ) :
    ((∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl k₁ + TrivSqZeroExt.inr k₂) ∧
      (∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inl τ₁ + TrivSqZeroExt.inr τ₂)) ↔
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ q₀ : EuclideanSpace ℝ (Fin 3)) (c₁ c₂ c₃ : ℝ),
      Q.toLinearMap.det = 1 ∧
        ∀ s ∈ I, γ s =
          dualRigidMotion Q p₀ q₀
            (constInvariantsDualCurve
              (helixRadiusOfCurvTorsion k₁ τ₁)
              (helixPitchOfCurvTorsion k₁ τ₁) k₂ τ₂ c₁ c₂ c₃ 0) s := by
  have hI_open : IsOpen I := hI.isOpen
  constructor
  · rintro ⟨hκ, hτ⟩
    exact const_dualCurvature_dualTorsion_classification hI hγ harc hk₁ k₂ τ₁ τ₂ hκ hτ
  · rintro ⟨Q, p₀, q₀, c₁, c₂, c₃, hdet, hcongr⟩
    let r := helixRadiusOfCurvTorsion k₁ τ₁
    let h := helixPitchOfCurvTorsion k₁ τ₁
    let γ₀ := constInvariantsDualCurve r h k₂ τ₂ c₁ c₂ c₃ 0
    have hkt : k₁ ^ 2 + τ₁ ^ 2 ≠ 0 := by positivity
    have hr : 0 < r := helixRadiusOfCurvTorsion_pos hk₁ τ₁
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hev : γ =ᶠ[𝓝 s] dualRigidMotion Q p₀ q₀ γ₀ :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hcongr
      rw [show dualCurvature γ s = dualCurvature (dualRigidMotion Q p₀ q₀ γ₀) s by
        simp only [dualCurvature_def, hev.deriv.deriv_eq],
        dualCurvature_dualRigidMotion, dualCurvature_constInvariantsDualCurve hr,
        helixRadiusOfCurvTorsion_div_sq_eq hkt]
    · have hev : γ =ᶠ[𝓝 s] dualRigidMotion Q p₀ q₀ γ₀ :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) hcongr
      have hN_ev : dualNormal γ =ᶠ[𝓝 s] dualNormal (dualRigidMotion Q p₀ q₀ γ₀) := by
        filter_upwards [hI_open.mem_nhds hs] with u hu
        have hevu : γ =ᶠ[𝓝 u] dualRigidMotion Q p₀ q₀ γ₀ :=
          Filter.eventuallyEq_of_mem (hI_open.mem_nhds hu) hcongr
        simp only [dualNormal_def, dualCurvature_def, hevu.deriv.deriv_eq]
      rw [show dualTorsion γ s = dualTorsion (dualRigidMotion Q p₀ q₀ γ₀) s by
        simp only [dualTorsion_def, dualBinormal_def, dualTangent_def, hev.deriv_eq,
          hN_ev.self_of_nhds, hN_ev.deriv_eq],
        dualTorsion_dualRigidMotion hdet, dualTorsion_constInvariantsDualCurve hr,
        helixPitchOfCurvTorsion_div_sq_eq hkt]

/-! ### 5. Real Constant Curvature with Pure Dual or Real Torsion -/

/-- Simplified formula for `constInvariantsDualBeta` when $k_2 = 0$ and $\tau_1 = 0$ ($h = 0$). -/
theorem constInvariantsDualBeta_cor52_eq {r : ℝ} (hr : 0 < r) (τ₂ c₁ c₂ c₃ s : ℝ) :
    constInvariantsDualBeta r 0 0 τ₂ c₁ c₂ c₃ 0 s =
      Real.cos (s / r) • toLp 2 ![0, c₁ * r, -c₃ * r ^ 2] +
        Real.sin (s / r) • toLp 2 ![-c₁ * r, 0, c₂ * r] +
        s • toLp 2 ![0, 0, r * τ₂] := by
  have hm : √(r ^ 2 + (0 : ℝ) ^ 2) = r := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
  rw [constInvariantsDualBeta_def]
  dsimp only
  rw [hm]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, PiLp.zero_apply]
    field_simp [hr.ne']; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply]
    field_simp [hr.ne']; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val, PiLp.zero_apply]
    field_simp [hr.ne']; ring

/-- Classification of dual curves with constant real curvature $\kappa = 1/r > 0$ and constant
pure dual torsion $\tau = \varepsilon\tau_2$. -/
theorem const_real_dualCurvature_pure_dualTorsion_classification
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {r : ℝ} (hr : 0 < r) (τ₂ : ℝ)
    (hκ : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl (1 / r))
    (hτ : ∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inr τ₂) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ q₀ : EuclideanSpace ℝ (Fin 3)) (c₁ c₂ c₃ : ℝ),
      Q.toLinearMap.det = 1 ∧
        ∀ s ∈ I, γ s =
          dualRigidMotion Q p₀ q₀
            (fun u ↦ dualVec (toLp 2 ![r * Real.cos (u / r), r * Real.sin (u / r), 0])
              (Real.cos (u / r) • toLp 2 ![0, c₁ * r, -c₃ * r ^ 2] +
                Real.sin (u / r) • toLp 2 ![-c₁ * r, 0, c₂ * r] +
                u • toLp 2 ![0, 0, r * τ₂])) s := by
  have hk₁ : 0 < 1 / r := one_div_pos.mpr hr
  have hr_eq : helixRadiusOfCurvTorsion (1 / r) 0 = r := by
    rw [helixRadiusOfCurvTorsion_def]; field_simp [hr.ne']; ring
  have hh_eq : helixPitchOfCurvTorsion (1 / r) 0 = 0 := by
    simp [helixPitchOfCurvTorsion_def]
  obtain ⟨Q, p₀, q₀, c₁, c₂, c₃, hdet, hcongr⟩ :=
    const_dualCurvature_dualTorsion_classification hI hγ harc hk₁ 0 0 τ₂
      (fun s hs ↦ by rw [hκ s hs]; simp)
      (fun s hs ↦ by rw [hτ s hs]; simp)
  refine ⟨Q, p₀, q₀, c₁, c₂, c₃, hdet, fun s hs ↦ ?_⟩
  rw [hcongr s hs]
  congr 1
  funext u
  rw [constInvariantsDualCurve_def, hr_eq, hh_eq,
    constInvariantsDualBeta_cor52_eq hr τ₂ c₁ c₂ c₃ u]
  congr 1
  ext i; fin_cases i <;> simp [helixAlpha_def, Real.sqrt_sq hr.le]

/-- Simplified formula for `constInvariantsDualBeta` when $k_2 = 0$ and $\tau_2 = 0$. -/
theorem constInvariantsDualBeta_cor53_eq (r h c₁ c₂ c₃ s : ℝ) :
    let m : ℝ := √(r ^ 2 + h ^ 2)
    constInvariantsDualBeta r h 0 0 c₁ c₂ c₃ 0 s =
      Real.cos (s / m) • toLp 2 ![0, m * (c₁ + c₃ * h), -c₃ * r * m] +
        Real.sin (s / m) • toLp 2 ![-m * (c₁ + c₃ * h), 0, c₂ * r] +
        s • toLp 2 ![c₃ * h, -c₂ * h / m, 0] := by
  let m : ℝ := √(r ^ 2 + h ^ 2)
  rw [constInvariantsDualBeta_def]
  dsimp only
  ext i
  fin_cases i
  · by_cases hm : m = 0
    · simp [m, hm]
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, PiLp.zero_apply]
      dsimp only [m] at hm; field_simp [hm]; ring
  · by_cases hm : m = 0
    · simp [m, hm]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply]
      dsimp only [m] at hm; field_simp [hm]; ring
  · simp

/-- Classification of dual curves with constant real curvature $\kappa = k_1 > 0$ and constant real
torsion $\tau = \tau_1 \in \mathbb{R}$. -/
theorem const_real_dualCurvature_real_dualTorsion_classification
    {γ : ℝ → DualSpace 3} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hγ : ContDiffOn ℝ 3 γ I) (harc : IsArcLengthDualCurveOn γ I)
    {k₁ : ℝ} (hk₁ : 0 < k₁) (τ₁ : ℝ)
    (hκ : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl k₁)
    (hτ : ∀ s ∈ I, dualTorsion γ s = TrivSqZeroExt.inl τ₁) :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p₀ q₀ : EuclideanSpace ℝ (Fin 3)) (c₁ c₂ c₃ : ℝ),
      Q.toLinearMap.det = 1 ∧
        ∀ s ∈ I, γ s =
          dualRigidMotion Q p₀ q₀
            (constInvariantsDualCurve
              (helixRadiusOfCurvTorsion k₁ τ₁)
              (helixPitchOfCurvTorsion k₁ τ₁) 0 0 c₁ c₂ c₃ 0) s :=
  const_dualCurvature_dualTorsion_classification hI hγ harc hk₁ 0 τ₁ 0
    (fun s hs ↦ by rw [hκ s hs]; simp)
    (fun s hs ↦ by rw [hτ s hs]; simp)

private lemma tripleProduct3_eq_zero_of_inner_eq_zero
    {u v w n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (hu : ⟪u, n⟫ = 0) (hv : ⟪v, n⟫ = 0) (hw : ⟪w, n⟫ = 0) :
    tripleProduct3 u v w = 0 := by
  by_contra hD
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin 3),
      ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    ring
  rw [hinner] at hu hv hw
  have h0 : n.ofLp 0 * tripleProduct3 u v w = 0 := by
    rw [tripleProduct3_def, hinner, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination
      (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) * hu -
      (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1) * hv +
      (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) * hw
  have h1 : n.ofLp 1 * tripleProduct3 u v w = 0 := by
    rw [tripleProduct3_def, hinner, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination
      -(v.ofLp 0 * w.ofLp 2 - v.ofLp 2 * w.ofLp 0) * hu +
      (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0) * hv -
      (u.ofLp 0 * v.ofLp 2 - u.ofLp 2 * v.ofLp 0) * hw
  have h2 : n.ofLp 2 * tripleProduct3 u v w = 0 := by
    rw [tripleProduct3_def, hinner, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    linear_combination
      (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0) * hu -
      (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) * hv +
      (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * hw
  apply hn
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right hD
  · exact (mul_eq_zero.mp h1).resolve_right hD
  · exact (mul_eq_zero.mp h2).resolve_right hD

private lemma hasDerivAt_inner_const {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t)
    (n : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun u ↦ ⟪f u, n⟫) ⟪f', n⟫ t := by
  simpa using hf.inner ℝ (hasDerivAt_const t n)

/-- When $k_2 = 0$ and $\tau_2 = 0$, the dual part $\beta$ of `constInvariantsDualCurve` is
planar: it lies in a fixed affine plane of $\mathbb{R}^3$ (witnessed both by a unit normal vector
and by `n`) and satisfies $\det(\beta', \beta'', \beta''') = 0$ everywhere. -/
theorem planar_constInvariantsDualBeta_of_real_invariants
    {r : ℝ} (hr : 0 < r) (h c₁ c₂ c₃ : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) :
    let β := constInvariantsDualBeta r h 0 0 c₁ c₂ c₃ q₀
    let m := √(r ^ 2 + h ^ 2)
    let n : EuclideanSpace ℝ (Fin 3) := toLp 2 ![c₂, c₃ * m, m * (c₁ + c₃ * h) / r]
    (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s : ℝ, ⟪β s - β 0, u⟫ = 0) ∧
      (∀ s : ℝ, ⟪β s - β 0, n⟫ = 0) ∧
      ∀ s : ℝ,
        tripleProduct3 (deriv β s) (deriv (deriv β) s) (deriv (deriv (deriv β)) s) = 0 := by
  let β := constInvariantsDualBeta r h 0 0 c₁ c₂ c₃ q₀
  let m : ℝ := √(r ^ 2 + h ^ 2)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  let n : EuclideanSpace ℝ (Fin 3) := toLp 2 ![c₂, c₃ * m, m * (c₁ + c₃ * h) / r]
  have horth_q : ∀ s : ℝ, ⟪β s - q₀, n⟫ = 0 := fun s ↦ by
    have hβ_eq : β s - q₀ = constInvariantsDualBeta r h 0 0 c₁ c₂ c₃ 0 s := by
      ext i; fin_cases i <;> simp [β, constInvariantsDualBeta_def]
    rw [hβ_eq, constInvariantsDualBeta_cor53_eq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three]
    dsimp only [n, m]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hr.ne', hm_pos.ne']
    ring
  have horth : ∀ s : ℝ, ⟪β s - β 0, n⟫ = 0 := fun s ↦ by
    have hsub : β s - β 0 = (β s - q₀) - (β 0 - q₀) := by abel
    rw [hsub, inner_sub_left, horth_q s, horth_q 0, sub_self]
  by_cases hn : n = 0
  · have hc₂ : c₂ = 0 := by
      simpa [n] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hn
    have hc₃ : c₃ = 0 := by
      have h1 : c₃ * m = 0 := by
        simpa [n] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hn
      exact (mul_eq_zero.mp h1).resolve_right hm_pos.ne'
    have hc₁ : c₁ = 0 := by
      have h2 : m * (c₁ + c₃ * h) / r = 0 := by
        simpa [n] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hn
      rw [hc₃] at h2
      have h3 : m * c₁ = 0 := by
        have := congrArg (· * r) h2
        field_simp [hr.ne'] at this; linarith
      exact (mul_eq_zero.mp h3).resolve_left hm_pos.ne'
    have hβ_const : β = fun _ ↦ q₀ := funext fun u ↦ by
      have h0 := constInvariantsDualBeta_cor53_eq r h 0 0 0 u
      dsimp only at h0
      have hq : β u = constInvariantsDualBeta r h 0 0 0 0 0 0 u + q₀ := by
        ext i; fin_cases i <;> simp [β, constInvariantsDualBeta_def, hc₁, hc₂, hc₃]
      rw [hq, h0]; ext i; fin_cases i <;> simp
    have hu_ex : ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s : ℝ, ⟪β s - β 0, u⟫ = 0 := by
      refine ⟨toLp 2 ![0, 0, 1], ?_, fun s ↦ by simp [hβ_const]⟩
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    refine ⟨hu_ex, horth, fun s ↦ ?_⟩
    change tripleProduct3 (deriv β s) (deriv (deriv β) s) (deriv (deriv (deriv β)) s) = 0
    rw [hβ_const, deriv_const, tripleProduct3_zero_left]
  · have hu_ex : ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ s : ℝ, ⟪β s - β 0, u⟫ = 0 := by
      refine ⟨‖n‖⁻¹ • n, ?_, fun s ↦ by rw [real_inner_smul_right, horth s, mul_zero]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg n)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    refine ⟨hu_ex, horth, fun s ↦ ?_⟩
    have hβ_cd : ContDiff ℝ 3 β := contDiff_constInvariantsDualBeta r h 0 0 c₁ c₂ c₃ q₀
    have h0_fn : (fun t ↦ ⟪β t - β 0, n⟫) = fun _ ↦ (0 : ℝ) := funext horth
    have h1_fn : (fun t ↦ ⟪deriv β t, n⟫) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      have hd := ((hβ_cd.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) h0_fn
      rw [(hasDerivAt_inner_const (hd.sub_const (β 0)) n).deriv, deriv_const] at h
      exact h
    have h2_fn : (fun t ↦ ⟪deriv (deriv β) t, n⟫) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      have hd1 : Differentiable ℝ (deriv β) :=
        (hβ_cd.deriv' (n := 2)).differentiable (by norm_num)
      have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) h1_fn
      rw [(hasDerivAt_inner_const (hd1 t).hasDerivAt n).deriv, deriv_const] at h
      exact h
    have hd3 : ⟪deriv (deriv (deriv β)) s, n⟫ = 0 := by
      have hd2 : Differentiable ℝ (deriv (deriv β)) :=
        ((hβ_cd.deriv' (n := 2)).deriv' (n := 1)).differentiable one_ne_zero
      have h := congrArg (fun f : ℝ → ℝ ↦ deriv f s) h2_fn
      rw [(hasDerivAt_inner_const (hd2 s).hasDerivAt n).deriv, deriv_const] at h
      exact h
    exact tripleProduct3_eq_zero_of_inner_eq_zero hn
      (congrFun h1_fn s) (congrFun h2_fn s) hd3

end Papers.arxiv_2411_19494
