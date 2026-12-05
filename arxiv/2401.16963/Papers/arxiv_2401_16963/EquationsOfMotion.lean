module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Gunsaulus, Carl De Vries, William
   Brown, Youngro Lee, Madhusudan Vijayakumar, Ossama Abdelkhalik, "Sub-Optimal Fast Fourier
   Series Approximation for Initial Trajectory Design", arXiv:2401.16963,
   https://arxiv.org/abs/2401.16963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Equations of Motion and Combined Residual (`arXiv:2401.16963`, Section 3)

Formalization under standard Lean axioms of Section 3 of `main.tex`
(Gunsaulus et al., *Sub-Optimal Fast Fourier Series Approximation for Initial Trajectory Design*,
`arXiv:2401.16963v1`). We treat both pointwise kinematic variables and genuine time-differentiable
planar trajectories $(r, \theta)$ in the local vertical local horizontal (LVLH) frame, connecting
the polar equations of motion directly to two-dimensional Newtonian central-body dynamics.

## Main declarations

- `polarToCartesian`, `lvlhRadialUnit`, `lvlhTransverseUnit`, `polarToCartesian_hasDerivAt`,
  `polarToCartesian_secondDeriv`, `cartesianTwoBody_iff_polarEOM`,
  `polarToCartesian_radial_component`, `polarToCartesian_transverse_component`:
  planar polar coordinate map, orthonormal LVLH frame, first and second time derivatives, and
  equivalence with Cartesian two-body Newtonian mechanics.
- `radialEOM`, `radialEOM_iff`, `polarAngleEOM`, `polarAngleEOM_iff`, `IsPolarEOMSolutionOn`,
  `specificAngularMomentum_deriv`, `isPolarEOMSolutionOn_circularKepler`:
  pointwise and trajectory-level polar equations of motion, specific angular momentum rate, and the
  unthrusted circular Kepler orbit benchmark.
- `steeringFromFlightPath`, `tan_steeringFromFlightPath`, `sin_steeringFromFlightPath`,
  `cos_steeringFromFlightPath`, `IsLVLHCollinear`, `IsTangentialSteering`,
  `tan_eq_div_iff_isLVLHCollinear`, `isTangentialSteering_iff_isLVLHCollinear`,
  `isLVLHCollinear_iff_exists_smul`, `isTangentialSteering_arctan_steering`:
  steering-angle / flight-path-angle kinematics (`n = 0` prograde, `n = 1` retrograde), literal
  tangent equation, and singularity-free LVLH collinearity.
- `thrustAccelFormula`, `combinedEOMResidual`, `trajectoryEOMResidual`,
  `combinedEOMResidual_eq_zero_of_polarEOM`, `combinedEOMResidual_eq_zero_of_polarEOM_lvlh`,
  `exists_polarEOM_of_combinedEOMResidual_eq_zero`,
  `exists_nonneg_thrust_polarEOM_of_combinedEOMResidual_eq_zero`,
  `combinedEOMResidual_eq_zero_iff_exists_polarEOM`, `tangential_positive_thrust_witness`,
  `trajectoryEOMResidual_eq_zero_iff_exists_polarEOM`:
  algebraic elimination, forward derivation, positive-thrust witness, and converse reconstruction
  of `(T_a, α)` on `r ≠ 0` and `θDot ≠ 0`.
- `polarAngleEOM_radial_indeterminate`, `combinedEOMResidual_eq_zero_of_thetaDot_thetaDDot_zero`,
  `exists_radial_solutions_cos_eq_zero`:
  indeterminacy of the thrust acceleration formula and failure of `(T_a, α)` reconstruction on
  purely radial trajectories (`θDot = 0`, `cos α = 0`).

## Source correspondence

From `main.tex` (Section 3, lines 75–113):
- `\label{eq:r_eom}`: `radialEOM` (and `IsPolarEOMSolutionOn`, `cartesianTwoBody_iff_polarEOM`).
- `\label{eq:theta_eom}`: `polarAngleEOM` (and `IsPolarEOMSolutionOn`,
  `specificAngularMomentum_deriv`).
- `\label{eq:steering_fpa}`: `steeringFromFlightPath`, `sin_steeringFromFlightPath_zero`,
  `cos_steeringFromFlightPath_zero`, `sin_steeringFromFlightPath_one`,
  `cos_steeringFromFlightPath_one`.
- `\label{eq:fpa}`: `tan_steeringFromFlightPath`, `IsTangentialSteering`, `IsLVLHCollinear`.
- `\label{eq:ta}`: `thrustAccelFormula`, `eq_thrustAccelFormula_of_polarAngleEOM`.
- `\label{eq:combined_eom}`: `combinedEOMResidual`, `trajectoryEOMResidual`,
  `combinedEOMResidual_eq_zero_of_polarEOM`, `combinedEOMResidual_eq_zero_iff_exists_polarEOM`,
  `trajectoryEOMResidual_eq_zero_iff_exists_polarEOM`.
-/

public section

namespace Papers.arxiv_2401_16963

open Filter
open scoped Topology

/-! ### Planar Polar Coordinates and LVLH Frame -/

section PolarLVLH

/-- Planar Cartesian position `(r cos θ, r sin θ)` corresponding to polar coordinates `(r, θ)`. -/
noncomputable def polarToCartesian (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

/-- Unfolding lemma for `polarToCartesian`. -/
lemma polarToCartesian_def (r θ : ℝ) :
    polarToCartesian r θ = (r * Real.cos θ, r * Real.sin θ) := by
  rfl

/-- Radial unit vector `e_r(θ) = (cos θ, sin θ)` of the LVLH frame at polar angle `θ`. -/
noncomputable def lvlhRadialUnit (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

/-- Unfolding lemma for `lvlhRadialUnit`. -/
lemma lvlhRadialUnit_def (θ : ℝ) : lvlhRadialUnit θ = (Real.cos θ, Real.sin θ) := by
  rfl

/-- Transverse (local horizontal) unit vector `e_θ(θ) = (-sin θ, cos θ)` of the LVLH frame. -/
noncomputable def lvlhTransverseUnit (θ : ℝ) : ℝ × ℝ :=
  (-Real.sin θ, Real.cos θ)

/-- Unfolding lemma for `lvlhTransverseUnit`. -/
lemma lvlhTransverseUnit_def (θ : ℝ) : lvlhTransverseUnit θ = (-Real.sin θ, Real.cos θ) := by
  rfl

/-- The LVLH radial unit vector has unit Euclidean squared norm. -/
@[simp, grind =]
lemma lvlhRadialUnit_normSq (θ : ℝ) :
    (lvlhRadialUnit θ).1 ^ 2 + (lvlhRadialUnit θ).2 ^ 2 = 1 := by
  simp only [lvlhRadialUnit_def]
  exact Real.cos_sq_add_sin_sq θ

/-- The LVLH transverse unit vector has unit Euclidean squared norm. -/
@[simp, grind =]
lemma lvlhTransverseUnit_normSq (θ : ℝ) :
    (lvlhTransverseUnit θ).1 ^ 2 + (lvlhTransverseUnit θ).2 ^ 2 = 1 := by
  simp only [lvlhTransverseUnit_def, neg_sq]
  exact Real.sin_sq_add_cos_sq θ

/-- The LVLH radial and transverse unit vectors are orthogonal. -/
@[simp, grind =]
lemma lvlh_orthogonal (θ : ℝ) :
    (lvlhRadialUnit θ).1 * (lvlhTransverseUnit θ).1 +
      (lvlhRadialUnit θ).2 * (lvlhTransverseUnit θ).2 = 0 := by
  simp only [lvlhRadialUnit_def, lvlhTransverseUnit_def]
  ring

/-- Equality of linear combinations in the orthonormal LVLH basis `(e_r(θ), e_θ(θ))` holds iff the
radial and transverse coefficients agree. -/
lemma lvlh_basis_eq_iff (θ a₁ b₁ a₂ b₂ : ℝ) :
    a₁ • lvlhRadialUnit θ + b₁ • lvlhTransverseUnit θ =
      a₂ • lvlhRadialUnit θ + b₂ • lvlhTransverseUnit θ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      lvlhRadialUnit_def, lvlhTransverseUnit_def] at h1 h2
    have hcos_sin := Real.cos_sq_add_sin_sq θ
    constructor
    · linear_combination Real.cos θ * h1 + Real.sin θ * h2 - (a₁ - a₂) * hcos_sin
    · linear_combination -Real.sin θ * h1 + Real.cos θ * h2 - (b₁ - b₂) * hcos_sin
  · rintro ⟨rfl, rfl⟩
    rfl

end PolarLVLH

/-! ### Polar Equations of Motion -/

section PolarEOM

/-- Pointwise radial two-body equation of motion in polar coordinates with gravitational parameter
`μ`, thrust acceleration `T_a`, and steering angle `α` measured from the local horizontal. -/
def radialEOM (μ r rDDot θDot T_a α : ℝ) : Prop :=
  rDDot - r * θDot ^ 2 + μ / r ^ 2 = T_a * Real.sin α

/-- Unfolding lemma for `radialEOM`. -/
lemma radialEOM_def (μ r rDDot θDot T_a α : ℝ) :
    radialEOM μ r rDDot θDot T_a α ↔ rDDot - r * θDot ^ 2 + μ / r ^ 2 = T_a * Real.sin α := by
  rfl

/-- Characterization of `radialEOM` as an equality. -/
@[simp, grind =]
lemma radialEOM_iff (μ r rDDot θDot T_a α : ℝ) :
    radialEOM μ r rDDot θDot T_a α ↔ rDDot - r * θDot ^ 2 + μ / r ^ 2 = T_a * Real.sin α := by
  rfl

/-- Pointwise transverse (polar angle) equation of motion in polar coordinates with thrust
acceleration `T_a` and steering angle `α` measured from the local horizontal. -/
def polarAngleEOM (r rDot θDot θDDot T_a α : ℝ) : Prop :=
  2 * rDot * θDot + r * θDDot = T_a * Real.cos α

/-- Unfolding lemma for `polarAngleEOM`. -/
lemma polarAngleEOM_def (r rDot θDot θDDot T_a α : ℝ) :
    polarAngleEOM r rDot θDot θDDot T_a α ↔ 2 * rDot * θDot + r * θDDot = T_a * Real.cos α := by
  rfl

/-- Characterization of `polarAngleEOM` as an equality. -/
@[simp, grind =]
lemma polarAngleEOM_iff (r rDot θDot θDDot T_a α : ℝ) :
    polarAngleEOM r rDot θDot θDDot T_a α ↔ 2 * rDot * θDot + r * θDDot = T_a * Real.cos α := by
  rfl

/-- Negating thrust acceleration and shifting the steering angle by `π` preserves `radialEOM`. -/
lemma radialEOM_neg_thrust_add_pi (μ r rDDot θDot T_a α : ℝ) :
    radialEOM μ r rDDot θDot (-T_a) (α + Real.pi) ↔ radialEOM μ r rDDot θDot T_a α := by
  simp only [radialEOM_def, Real.sin_add_pi]
  constructor <;> intro h <;> linarith

/-- Negating thrust acceleration and shifting the steering angle by `π` preserves
`polarAngleEOM`. -/
lemma polarAngleEOM_neg_thrust_add_pi (r rDot θDot θDDot T_a α : ℝ) :
    polarAngleEOM r rDot θDot θDDot (-T_a) (α + Real.pi) ↔
      polarAngleEOM r rDot θDot θDDot T_a α := by
  simp only [polarAngleEOM_def, Real.cos_add_pi]
  constructor <;> intro h <;> linarith

/-- Trajectory-level solution predicate for the controlled two-dimensional polar two-body
equations of motion on a time set `s : Set ℝ`, requiring nonvanishing radius `r t ≠ 0`, twice
differentiability of `r` and `θ`, and both polar EOM identities at every `t ∈ s`. -/
def IsPolarEOMSolutionOn (μ : ℝ) (r θ T_a α : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    r t ≠ 0 ∧
      DifferentiableAt ℝ r t ∧
      DifferentiableAt ℝ (deriv r) t ∧
      DifferentiableAt ℝ θ t ∧
      DifferentiableAt ℝ (deriv θ) t ∧
      radialEOM μ (r t) (deriv (deriv r) t) (deriv θ t) (T_a t) (α t) ∧
      polarAngleEOM (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) (T_a t) (α t)

/-- Unfolding lemma for `IsPolarEOMSolutionOn`. -/
lemma isPolarEOMSolutionOn_def (μ : ℝ) (r θ T_a α : ℝ → ℝ) (s : Set ℝ) :
    IsPolarEOMSolutionOn μ r θ T_a α s ↔
      ∀ t ∈ s,
        r t ≠ 0 ∧
          DifferentiableAt ℝ r t ∧
          DifferentiableAt ℝ (deriv r) t ∧
          DifferentiableAt ℝ θ t ∧
          DifferentiableAt ℝ (deriv θ) t ∧
          radialEOM μ (r t) (deriv (deriv r) t) (deriv θ t) (T_a t) (α t) ∧
          polarAngleEOM (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) (T_a t) (α t) :=
  Iff.rfl

/-- Restriction of a polar EOM solution to a subset of times. -/
lemma isPolarEOMSolutionOn_mono {μ : ℝ} {r θ T_a α : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (hs : s₁ ⊆ s₂) (h : IsPolarEOMSolutionOn μ r θ T_a α s₂) :
    IsPolarEOMSolutionOn μ r θ T_a α s₁ :=
  fun t ht ↦ h t (hs ht)

/-- Helper: if `f` has derivative `f'` on a neighborhood of `t` and `f'` has derivative `f''` at
`t`, then `deriv f t = f' t`, `DifferentiableAt ℝ f t`, `DifferentiableAt ℝ (deriv f) t`, and
`deriv (deriv f) t = f''`. -/
private lemma deriv_secondDeriv_of_nhd {f f' : ℝ → ℝ} {t f'' : ℝ}
    (hf1 : ∀ᶠ u in 𝓝 t, HasDerivAt f (f' u) u) (hf2 : HasDerivAt f' f'' t) :
    DifferentiableAt ℝ f t ∧
      DifferentiableAt ℝ (deriv f) t ∧
      deriv f t = f' t ∧
      deriv (deriv f) t = f'' := by
  have hdt : HasDerivAt f (f' t) t := hf1.self_of_nhds
  have hev : deriv f =ᶠ[𝓝 t] f' := hf1.mono fun _ hu ↦ hu.deriv
  have hd2 : HasDerivAt (deriv f) f'' t := hf2.congr_of_eventuallyEq hev
  exact ⟨hdt.differentiableAt, hd2.differentiableAt, hdt.deriv, hd2.deriv⟩

/-- Sufficient condition for `IsPolarEOMSolutionOn` using explicit first and second derivative
functions defined on neighborhoods of points in `s`. -/
lemma isPolarEOMSolutionOn_of_hasDerivAt {μ : ℝ} {r r' r'' θ θ' θ'' T_a α : ℝ → ℝ}
    {s : Set ℝ}
    (hr0 : ∀ t ∈ s, r t ≠ 0)
    (hr1 : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, HasDerivAt r (r' u) u)
    (hr2 : ∀ t ∈ s, HasDerivAt r' (r'' t) t)
    (hθ1 : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, HasDerivAt θ (θ' u) u)
    (hθ2 : ∀ t ∈ s, HasDerivAt θ' (θ'' t) t)
    (hrEOM : ∀ t ∈ s, radialEOM μ (r t) (r'' t) (θ' t) (T_a t) (α t))
    (hθEOM : ∀ t ∈ s, polarAngleEOM (r t) (r' t) (θ' t) (θ'' t) (T_a t) (α t)) :
    IsPolarEOMSolutionOn μ r θ T_a α s := by
  intro t ht
  obtain ⟨hdr, hdr', er', er''⟩ := deriv_secondDeriv_of_nhd (hr1 t ht) (hr2 t ht)
  obtain ⟨hdθ, hdθ', eθ', eθ''⟩ := deriv_secondDeriv_of_nhd (hθ1 t ht) (hθ2 t ht)
  refine ⟨hr0 t ht, hdr, hdr', hdθ, hdθ', ?_, ?_⟩
  · simpa only [er'', eθ'] using hrEOM t ht
  · simpa only [er', eθ', eθ''] using hθEOM t ht

/-- Adding a constant angle offset `θ₀` to `θ` preserves `IsPolarEOMSolutionOn`. -/
lemma isPolarEOMSolutionOn_add_const_theta {μ : ℝ} {r θ T_a α : ℝ → ℝ} {s : Set ℝ}
    (θ₀ : ℝ) (h : IsPolarEOMSolutionOn μ r θ T_a α s) :
    IsPolarEOMSolutionOn μ r (fun t ↦ θ t + θ₀) T_a α s := by
  intro t ht
  obtain ⟨hr0, hdr, hdr', hdθ, hdθ', hrEOM, hθEOM⟩ := h t ht
  have hd_shift : DifferentiableAt ℝ (fun u ↦ θ u + θ₀) t := hdθ.add_const θ₀
  have heq_deriv : deriv (fun u ↦ θ u + θ₀) = deriv θ := by
    ext u
    exact deriv_add_const θ₀
  refine ⟨hr0, hdr, hdr', hd_shift, ?_, ?_, ?_⟩
  · rw [heq_deriv]
    exact hdθ'
  · simpa only [heq_deriv] using hrEOM
  · simpa only [heq_deriv] using hθEOM

/-- First time derivative of a planar curve in polar coordinates expressed in the LVLH frame. -/
lemma polarToCartesian_hasDerivAt {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun u ↦ polarToCartesian (r u) (θ u))
      (deriv r t • lvlhRadialUnit (θ t) +
        (r t * deriv θ t) • lvlhTransverseUnit (θ t)) t := by
  have hcos : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt
  have hsin : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt
  have hfst := hr.hasDerivAt.fun_mul hcos
  have hsnd := hr.hasDerivAt.fun_mul hsin
  have hprod := hfst.prodMk hsnd
  simp only [polarToCartesian_def]
  convert hprod using 1
  ext <;> (simp [lvlhRadialUnit_def, lvlhTransverseUnit_def]; ring)

/-- Second time derivative of a planar curve in polar coordinates expressed in the LVLH frame. -/
lemma polarToCartesian_secondDeriv {r θ : ℝ → ℝ} {t : ℝ}
    (hr_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ r u)
    (hθ_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ θ u)
    (hr2 : DifferentiableAt ℝ (deriv r) t)
    (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    deriv (deriv (fun u ↦ polarToCartesian (r u) (θ u))) t =
      (deriv (deriv r) t - r t * deriv θ t ^ 2) • lvlhRadialUnit (θ t) +
        (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) • lvlhTransverseUnit (θ t) := by
  have hr1 : DifferentiableAt ℝ r t := hr_nhd.self_of_nhds
  have hθ1 : DifferentiableAt ℝ θ t := hθ_nhd.self_of_nhds
  have hev : deriv (fun u ↦ polarToCartesian (r u) (θ u)) =ᶠ[𝓝 t]
      fun u ↦ (deriv r u * Real.cos (θ u) - r u * deriv θ u * Real.sin (θ u),
        deriv r u * Real.sin (θ u) + r u * deriv θ u * Real.cos (θ u)) := by
    filter_upwards [hr_nhd, hθ_nhd] with u hu_r hu_θ
    rw [(polarToCartesian_hasDerivAt hu_r hu_θ).deriv]
    ext <;> simp [lvlhRadialUnit_def, lvlhTransverseUnit_def, mul_assoc, sub_eq_add_neg]
  have hcos : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ1.hasDerivAt
  have hsin : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ1.hasDerivAt
  have h1a := hr2.hasDerivAt.fun_mul hcos
  have h1b := (hr1.hasDerivAt.fun_mul hθ2.hasDerivAt).fun_mul hsin
  have h2a := hr2.hasDerivAt.fun_mul hsin
  have h2b := (hr1.hasDerivAt.fun_mul hθ2.hasDerivAt).fun_mul hcos
  have hvel := ((h1a.fun_sub h1b).prodMk (h2a.fun_add h2b)).congr_of_eventuallyEq hev
  rw [hvel.deriv]
  ext <;> (simp [lvlhRadialUnit_def, lvlhTransverseUnit_def]; ring)

/-- Helper: Cartesian two-body LHS decomposed in the LVLH frame `(e_r, e_θ)` when `0 < r t`. -/
private lemma cartesianTwoBody_lhs_eq {μ : ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr_pos : 0 < r t)
    (hr_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ r u)
    (hθ_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ θ u)
    (hr2 : DifferentiableAt ℝ (deriv r) t)
    (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    deriv (deriv (fun u ↦ polarToCartesian (r u) (θ u))) t +
        (μ / (Real.sqrt ((polarToCartesian (r t) (θ t)).1 ^ 2 +
          (polarToCartesian (r t) (θ t)).2 ^ 2)) ^ 3) • polarToCartesian (r t) (θ t) =
      (deriv (deriv r) t - r t * deriv θ t ^ 2 + μ / r t ^ 2) • lvlhRadialUnit (θ t) +
        (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) • lvlhTransverseUnit (θ t) := by
  have hnorm_sq :
      (polarToCartesian (r t) (θ t)).1 ^ 2 + (polarToCartesian (r t) (θ t)).2 ^ 2 = r t ^ 2 := by
    simp only [polarToCartesian_def]
    calc
      (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2
          = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = r t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hsqrt :
      Real.sqrt ((polarToCartesian (r t) (θ t)).1 ^ 2 +
        (polarToCartesian (r t) (θ t)).2 ^ 2) = r t := by
    rw [hnorm_sq, Real.sqrt_sq hr_pos.le]
  have hpos_vec : polarToCartesian (r t) (θ t) = r t • lvlhRadialUnit (θ t) := by
    ext <;> simp [polarToCartesian_def, lvlhRadialUnit_def]
  have hgrav :
      (μ / r t ^ 3) • (r t • lvlhRadialUnit (θ t)) =
        (μ / r t ^ 2) • lvlhRadialUnit (θ t) := by
    rw [smul_smul]
    congr 1
    have hr_ne : r t ≠ 0 := hr_pos.ne'
    field_simp
  rw [polarToCartesian_secondDeriv hr_nhd hθ_nhd hr2 hθ2, hsqrt, hpos_vec, hgrav]
  ext <;> (simp; ring)

/-- Equivalence between the 2D Cartesian Newtonian two-body equation with LVLH thrust and the pair
of polar equations of motion (`radialEOM` and `polarAngleEOM`) at any time with `0 < r t`. -/
theorem cartesianTwoBody_iff_polarEOM {μ T_a α : ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr_pos : 0 < r t)
    (hr_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ r u)
    (hθ_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ θ u)
    (hr2 : DifferentiableAt ℝ (deriv r) t)
    (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    deriv (deriv (fun u ↦ polarToCartesian (r u) (θ u))) t +
        (μ / (Real.sqrt ((polarToCartesian (r t) (θ t)).1 ^ 2 +
          (polarToCartesian (r t) (θ t)).2 ^ 2)) ^ 3) • polarToCartesian (r t) (θ t) =
        (T_a * Real.sin α) • lvlhRadialUnit (θ t) +
          (T_a * Real.cos α) • lvlhTransverseUnit (θ t) ↔
      radialEOM μ (r t) (deriv (deriv r) t) (deriv θ t) T_a α ∧
        polarAngleEOM (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) T_a α := by
  rw [cartesianTwoBody_lhs_eq hr_pos hr_nhd hθ_nhd hr2 hθ2, lvlh_basis_eq_iff,
    radialEOM_def, polarAngleEOM_def]

/-- The radial LVLH component of `x'' + (μ / ‖x‖^3) x` equals `r'' - r θ'^2 + μ / r^2` whenever
`0 < r t`. -/
lemma polarToCartesian_radial_component {μ : ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr_pos : 0 < r t)
    (hr_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ r u)
    (hθ_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ θ u)
    (hr2 : DifferentiableAt ℝ (deriv r) t)
    (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    let x := fun u ↦ polarToCartesian (r u) (θ u)
    let lhs := deriv (deriv x) t +
      (μ / (Real.sqrt ((x t).1 ^ 2 + (x t).2 ^ 2)) ^ 3) • x t
    lhs.1 * (lvlhRadialUnit (θ t)).1 + lhs.2 * (lvlhRadialUnit (θ t)).2 =
      deriv (deriv r) t - r t * deriv θ t ^ 2 + μ / r t ^ 2 := by
  intro x lhs
  have hlhs : lhs =
      (deriv (deriv r) t - r t * deriv θ t ^ 2 + μ / r t ^ 2) • lvlhRadialUnit (θ t) +
        (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) • lvlhTransverseUnit (θ t) :=
    cartesianTwoBody_lhs_eq hr_pos hr_nhd hθ_nhd hr2 hθ2
  rw [hlhs]
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    lvlhRadialUnit_def, lvlhTransverseUnit_def]
  linear_combination (deriv (deriv r) t - r t * deriv θ t ^ 2 + μ / r t ^ 2) * hcs

/-- The transverse LVLH component of `x'' + (μ / ‖x‖^3) x` equals `2 r' θ' + r θ''` whenever
`0 < r t`. -/
lemma polarToCartesian_transverse_component {μ : ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr_pos : 0 < r t)
    (hr_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ r u)
    (hθ_nhd : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ θ u)
    (hr2 : DifferentiableAt ℝ (deriv r) t)
    (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    let x := fun u ↦ polarToCartesian (r u) (θ u)
    let lhs := deriv (deriv x) t +
      (μ / (Real.sqrt ((x t).1 ^ 2 + (x t).2 ^ 2)) ^ 3) • x t
    lhs.1 * (lvlhTransverseUnit (θ t)).1 + lhs.2 * (lvlhTransverseUnit (θ t)).2 =
      2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t := by
  intro x lhs
  have hlhs : lhs =
      (deriv (deriv r) t - r t * deriv θ t ^ 2 + μ / r t ^ 2) • lvlhRadialUnit (θ t) +
        (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) • lvlhTransverseUnit (θ t) :=
    cartesianTwoBody_lhs_eq hr_pos hr_nhd hθ_nhd hr2 hθ2
  rw [hlhs]
  have hcs := Real.cos_sq_add_sin_sq (θ t)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    lvlhRadialUnit_def, lvlhTransverseUnit_def]
  linear_combination (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) * hcs

/-- Time derivative of the specific angular momentum `h(t) = r(t)^2 * θ'(t)`. -/
lemma specificAngularMomentum_deriv {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ2 : DifferentiableAt ℝ (deriv θ) t) :
    deriv (fun u ↦ r u ^ 2 * deriv θ u) t =
      r t * (2 * deriv r t * deriv θ t + r t * deriv (deriv θ) t) := by
  have hsq := hr.hasDerivAt.fun_pow 2
  have hmul := hsq.fun_mul hθ2.hasDerivAt
  rw [hmul.deriv]
  ring

/-- Along a polar EOM solution, the rate of change of specific angular momentum equals
`r(t) * T_a(t) * cos(α(t))`. -/
theorem specificAngularMomentum_deriv_of_isPolarEOMSolutionOn {μ : ℝ} {r θ T_a α : ℝ → ℝ}
    {s : Set ℝ} (hsol : IsPolarEOMSolutionOn μ r θ T_a α s) {t : ℝ} (ht : t ∈ s) :
    deriv (fun u ↦ r u ^ 2 * deriv θ u) t = r t * (T_a t * Real.cos (α t)) := by
  obtain ⟨_, hdr, _, _, hdθ', _, hθEOM⟩ := hsol t ht
  rw [specificAngularMomentum_deriv hdr hdθ', (polarAngleEOM_def _ _ _ _ _ _).mp hθEOM]

/-- An unthrusted circular Kepler orbit of radius `r₀ > 0` with angular rate `√(μ / r₀^3)` is a
solution to the polar equations of motion on all of `ℝ` (for arbitrary steering angle `α`). -/
theorem isPolarEOMSolutionOn_circularKepler {μ r₀ : ℝ} (hμ : 0 ≤ μ) (hr₀ : 0 < r₀)
    (θ₀ : ℝ) (α : ℝ → ℝ) :
    IsPolarEOMSolutionOn μ (fun _ ↦ r₀) (fun t ↦ θ₀ + Real.sqrt (μ / r₀ ^ 3) * t)
      (fun _ ↦ 0) α Set.univ := by
  let ω : ℝ := Real.sqrt (μ / r₀ ^ 3)
  refine isPolarEOMSolutionOn_of_hasDerivAt (r' := fun _ ↦ 0) (r'' := fun _ ↦ 0)
    (θ' := fun _ ↦ ω) (θ'' := fun _ ↦ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact hr₀.ne'
  · intro t _; exact Filter.Eventually.of_forall fun u ↦ hasDerivAt_const u r₀
  · intro t _; exact hasDerivAt_const t 0
  · intro t _
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hsum := (hasDerivAt_const u θ₀).fun_add (hasDerivAt_const_mul ω (x := u))
    simpa only [zero_add] using hsum
  · intro t _; exact hasDerivAt_const t ω
  · intro t _
    rw [radialEOM_def]
    have hω_sq : ω ^ 2 = μ / r₀ ^ 3 := Real.sq_sqrt (by positivity)
    rw [hω_sq]
    have hr_ne : r₀ ≠ 0 := hr₀.ne'
    field_simp
    ring
  · intro t _
    rw [polarAngleEOM_def]
    ring

end PolarEOM

/-! ### Steering Angle, Flight Path Angle, and LVLH Tangentiality -/

section SteeringAndFlightPath

/-- Steering angle `α = γ + π * n` determined by flight path angle `γ` and integer direction index
`n` (`n = 0` along the flight path, `n = 1` opposite to the flight path). -/
noncomputable def steeringFromFlightPath (γ : ℝ) (n : ℤ) : ℝ :=
  γ + Real.pi * (n : ℝ)

/-- Unfolding lemma for `steeringFromFlightPath`. -/
lemma steeringFromFlightPath_def (γ : ℝ) (n : ℤ) :
    steeringFromFlightPath γ n = γ + Real.pi * (n : ℝ) := by
  rfl

/-- At `n = 0`, the steering angle equals the flight path angle. -/
@[simp, grind =]
lemma steeringFromFlightPath_zero (γ : ℝ) : steeringFromFlightPath γ 0 = γ := by
  simp [steeringFromFlightPath_def]

/-- At `n = 1`, the steering angle equals `γ + π`. -/
lemma steeringFromFlightPath_one (γ : ℝ) : steeringFromFlightPath γ 1 = γ + Real.pi := by
  simp [steeringFromFlightPath_def]

/-- Sine of `steeringFromFlightPath γ n` scales `sin γ` by `(-1) ^ n`. -/
@[simp, grind =]
lemma sin_steeringFromFlightPath (γ : ℝ) (n : ℤ) :
    Real.sin (steeringFromFlightPath γ n) = (-1 : ℝ) ^ n * Real.sin γ := by
  rw [steeringFromFlightPath_def, Real.sin_add, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi,
    Real.cos_int_mul_pi]
  ring

/-- Cosine of `steeringFromFlightPath γ n` scales `cos γ` by `(-1) ^ n`. -/
@[simp, grind =]
lemma cos_steeringFromFlightPath (γ : ℝ) (n : ℤ) :
    Real.cos (steeringFromFlightPath γ n) = (-1 : ℝ) ^ n * Real.cos γ := by
  rw [steeringFromFlightPath_def, Real.cos_add, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi,
    Real.cos_int_mul_pi]
  ring

/-- Tangent of `steeringFromFlightPath γ n` agrees with `tan γ` for all `n : ℤ`. -/
@[simp, grind =]
lemma tan_steeringFromFlightPath (γ : ℝ) (n : ℤ) :
    Real.tan (steeringFromFlightPath γ n) = Real.tan γ := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, sin_steeringFromFlightPath,
    cos_steeringFromFlightPath]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  field_simp

/-- At `n = 0`, `sin (steeringFromFlightPath γ 0) = sin γ`. -/
lemma sin_steeringFromFlightPath_zero (γ : ℝ) :
    Real.sin (steeringFromFlightPath γ 0) = Real.sin γ := by
  simp

/-- At `n = 0`, `cos (steeringFromFlightPath γ 0) = cos γ`. -/
lemma cos_steeringFromFlightPath_zero (γ : ℝ) :
    Real.cos (steeringFromFlightPath γ 0) = Real.cos γ := by
  simp

/-- At `n = 1`, `sin (steeringFromFlightPath γ 1) = -sin γ` (retrograde direction). -/
lemma sin_steeringFromFlightPath_one (γ : ℝ) :
    Real.sin (steeringFromFlightPath γ 1) = -Real.sin γ := by
  simp

/-- At `n = 1`, `cos (steeringFromFlightPath γ 1) = -cos γ` (retrograde direction). -/
lemma cos_steeringFromFlightPath_one (γ : ℝ) :
    Real.cos (steeringFromFlightPath γ 1) = -Real.cos γ := by
  simp

/-- At `n = 0`, the LVLH thrust direction `(cos α, sin α)` equals the flight path direction
`(cos γ, sin γ)`. -/
lemma lvlhThrustDir_steeringFromFlightPath_zero (γ : ℝ) :
    (Real.cos (steeringFromFlightPath γ 0), Real.sin (steeringFromFlightPath γ 0)) =
      (Real.cos γ, Real.sin γ) := by
  simp

/-- At `n = 1`, the LVLH thrust direction `(cos α, sin α)` is opposite to the flight path
direction `(cos γ, sin γ)`. -/
lemma lvlhThrustDir_steeringFromFlightPath_one (γ : ℝ) :
    (Real.cos (steeringFromFlightPath γ 1), Real.sin (steeringFromFlightPath γ 1)) =
      -(Real.cos γ, Real.sin γ) := by
  ext <;> simp

/-- Singularity-free LVLH tangential steering condition: the LVLH velocity vector `(r θ', r')` is
collinear with the thrust direction `(cos α, sin α)`, i.e., `r θ' sin α = r' cos α`. -/
def IsLVLHCollinear (r rDot θDot α : ℝ) : Prop :=
  r * θDot * Real.sin α = rDot * Real.cos α

/-- Unfolding lemma for `IsLVLHCollinear`. -/
lemma isLVLHCollinear_def (r rDot θDot α : ℝ) :
    IsLVLHCollinear r rDot θDot α ↔ r * θDot * Real.sin α = rDot * Real.cos α :=
  Iff.rfl

/-- Unconditional geometric characterization of `IsLVLHCollinear`: the LVLH velocity `(r θ', r')`
is a scalar multiple of the thrust direction `(cos α, sin α)`. -/
lemma isLVLHCollinear_iff_exists_smul (r rDot θDot α : ℝ) :
    IsLVLHCollinear r rDot θDot α ↔
      ∃ c : ℝ, (r * θDot, rDot) = (c * Real.cos α, c * Real.sin α) := by
  constructor
  · intro h
    refine ⟨r * θDot * Real.cos α + rDot * Real.sin α, Prod.ext ?_ ?_⟩
    · have hcs := Real.cos_sq_add_sin_sq α
      calc
        r * θDot = r * θDot * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hcs, mul_one]
        _ = r * θDot * Real.cos α ^ 2 + (r * θDot * Real.sin α) * Real.sin α := by ring
        _ = r * θDot * Real.cos α ^ 2 + (rDot * Real.cos α) * Real.sin α := by
            rw [isLVLHCollinear_def] at h; rw [h]
        _ = (r * θDot * Real.cos α + rDot * Real.sin α) * Real.cos α := by ring
    · have hcs := Real.cos_sq_add_sin_sq α
      calc
        rDot = rDot * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hcs, mul_one]
        _ = (rDot * Real.cos α) * Real.cos α + rDot * Real.sin α ^ 2 := by ring
        _ = (r * θDot * Real.sin α) * Real.cos α + rDot * Real.sin α ^ 2 := by
            rw [isLVLHCollinear_def] at h; rw [h]
        _ = (r * θDot * Real.cos α + rDot * Real.sin α) * Real.sin α := by ring
  · rintro ⟨c, hc⟩
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    dsimp at h1 h2
    rw [isLVLHCollinear_def, h1, h2]
    ring

/-- Shifting steering angle `α` by any integer multiple of `π` preserves `IsLVLHCollinear`. -/
@[simp, grind =]
lemma isLVLHCollinear_steeringFromFlightPath (r rDot θDot γ : ℝ) (n : ℤ) :
    IsLVLHCollinear r rDot θDot (steeringFromFlightPath γ n) ↔
      IsLVLHCollinear r rDot θDot γ := by
  simp only [isLVLHCollinear_def, sin_steeringFromFlightPath, cos_steeringFromFlightPath]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
  constructor <;> intro h
  · apply mul_left_cancel₀ hpow
    linarith [h]
  · calc
      r * θDot * ((-1 : ℝ) ^ n * Real.sin γ) = (-1 : ℝ) ^ n * (r * θDot * Real.sin γ) := by ring
      _ = (-1 : ℝ) ^ n * (rDot * Real.cos γ) := by rw [h]
      _ = rDot * ((-1 : ℝ) ^ n * Real.cos γ) := by ring

/-- Guarded literal tangent form of tangential steering: `r ≠ 0`, `θDot ≠ 0`, `cos α ≠ 0`, and
`tan α = rDot / (r * θDot)`. -/
def IsTangentialSteering (r rDot θDot α : ℝ) : Prop :=
  r ≠ 0 ∧ θDot ≠ 0 ∧ Real.cos α ≠ 0 ∧ Real.tan α = rDot / (r * θDot)

/-- Unfolding lemma for `IsTangentialSteering`. -/
lemma isTangentialSteering_def (r rDot θDot α : ℝ) :
    IsTangentialSteering r rDot θDot α ↔
      r ≠ 0 ∧ θDot ≠ 0 ∧ Real.cos α ≠ 0 ∧ Real.tan α = rDot / (r * θDot) :=
  Iff.rfl

/-- Tangential steering implies LVLH collinearity. -/
lemma isLVLHCollinear_of_isTangentialSteering {r rDot θDot α : ℝ}
    (h : IsTangentialSteering r rDot θDot α) : IsLVLHCollinear r rDot θDot α := by
  obtain ⟨hr, hθ, hcos, htan⟩ := (isTangentialSteering_def _ _ _ _).mp h
  rw [isLVLHCollinear_def]
  rw [Real.tan_eq_sin_div_cos] at htan
  have hrθ : r * θDot ≠ 0 := mul_ne_zero hr hθ
  field_simp at htan
  linarith [htan]

/-- Literal tangent-ratio characterization of LVLH collinearity under `r ≠ 0`, `θDot ≠ 0`, and
`cos α ≠ 0`. -/
lemma tan_eq_div_iff_isLVLHCollinear {r rDot θDot α : ℝ}
    (hr : r ≠ 0) (hθ : θDot ≠ 0) (hcos : Real.cos α ≠ 0) :
    Real.tan α = rDot / (r * θDot) ↔ IsLVLHCollinear r rDot θDot α := by
  rw [isLVLHCollinear_def, Real.tan_eq_sin_div_cos]
  have hrθ : r * θDot ≠ 0 := mul_ne_zero hr hθ
  constructor <;> intro h
  · field_simp at h
    linarith [h]
  · field_simp
    linarith [h]

/-- Under non-degeneracy (`r ≠ 0`, `θDot ≠ 0`, `cos α ≠ 0`), `IsTangentialSteering` is equivalent to
the literal tangent ratio equality and to LVLH collinearity. -/
lemma isTangentialSteering_iff_isLVLHCollinear {r rDot θDot α : ℝ}
    (hr : r ≠ 0) (hθ : θDot ≠ 0) (hcos : Real.cos α ≠ 0) :
    IsTangentialSteering r rDot θDot α ↔ IsLVLHCollinear r rDot θDot α := by
  rw [isTangentialSteering_def, ← tan_eq_div_iff_isLVLHCollinear hr hθ hcos]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨hr, hθ, hcos, h⟩⟩

/-- For any `r ≠ 0` and `θDot ≠ 0`, choosing `α = arctan (rDot / (r * θDot)) + π * n` yields
`IsTangentialSteering r rDot θDot α`. -/
lemma isTangentialSteering_arctan_steering {r rDot θDot : ℝ} (hr : r ≠ 0) (hθ : θDot ≠ 0)
    (n : ℤ) :
    IsTangentialSteering r rDot θDot
      (steeringFromFlightPath (Real.arctan (rDot / (r * θDot))) n) := by
  refine (isTangentialSteering_def _ _ _ _).mpr ⟨hr, hθ, ?_, ?_⟩
  · rw [cos_steeringFromFlightPath]
    have hcos_pos : 0 < Real.cos (Real.arctan (rDot / (r * θDot))) :=
      Real.cos_pos_of_mem_Ioo
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    exact mul_ne_zero (zpow_ne_zero n (by norm_num)) hcos_pos.ne'
  · rw [tan_steeringFromFlightPath, Real.tan_arctan]

end SteeringAndFlightPath

/-! ### Thrust Acceleration Formula and Combined Single Equation of Motion -/

section CombinedEOM

/-- Thrust acceleration formula `T_a = (2 r' θ' + r θ'') / cos α` solved from the transverse polar
equation of motion. -/
noncomputable def thrustAccelFormula (r rDot θDot θDDot α : ℝ) : ℝ :=
  (2 * rDot * θDot + r * θDDot) / Real.cos α

/-- Unfolding lemma for `thrustAccelFormula`. -/
lemma thrustAccelFormula_def (r rDot θDot θDDot α : ℝ) :
    thrustAccelFormula r rDot θDot θDDot α = (2 * rDot * θDot + r * θDDot) / Real.cos α := by
  rfl

/-- If `polarAngleEOM` holds and `cos α ≠ 0`, then `T_a` equals `thrustAccelFormula`. -/
lemma eq_thrustAccelFormula_of_polarAngleEOM {r rDot θDot θDDot T_a α : ℝ}
    (hθEOM : polarAngleEOM r rDot θDot θDDot T_a α) (hcos : Real.cos α ≠ 0) :
    T_a = thrustAccelFormula r rDot θDot θDDot α := by
  rw [polarAngleEOM_def] at hθEOM
  rw [thrustAccelFormula_def, eq_div_iff hcos]
  exact hθEOM.symm

/-- Whenever `cos α ≠ 0`, substituting `thrustAccelFormula` satisfies `polarAngleEOM`. -/
lemma polarAngleEOM_thrustAccelFormula {r rDot θDot θDDot α : ℝ} (hcos : Real.cos α ≠ 0) :
    polarAngleEOM r rDot θDot θDDot (thrustAccelFormula r rDot θDot θDDot α) α := by
  rw [polarAngleEOM_def, thrustAccelFormula_def, div_mul_cancel₀ _ hcos]

/-- Shifting steering angle `γ` by `π * n` multiplies `thrustAccelFormula` by `(-1) ^ n`. -/
@[simp, grind =]
lemma thrustAccelFormula_steeringFromFlightPath (r rDot θDot θDDot γ : ℝ) (n : ℤ) :
    thrustAccelFormula r rDot θDot θDDot (steeringFromFlightPath γ n) =
      (-1 : ℝ) ^ n * thrustAccelFormula r rDot θDot θDDot γ := by
  simp only [thrustAccelFormula_def, cos_steeringFromFlightPath]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have : (n + n : ℤ) = 2 * n := by ring
    rw [this, zpow_mul]
    norm_num
  by_cases hcos : Real.cos γ = 0
  · simp [hcos]
  · have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := zpow_ne_zero n (by norm_num)
    have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [sq]; exact hpow
    field_simp
    rw [hsq, mul_one]

/-- Pointwise combined single equation-of-motion residual
`F = r^2 (θ' r'' - r' θ'') + θ' (μ - 2 r r'^2) - (r θ')^3`. -/
def combinedEOMResidual (μ r rDot rDDot θDot θDDot : ℝ) : ℝ :=
  r ^ 2 * (θDot * rDDot - rDot * θDDot) + θDot * (μ - 2 * r * rDot ^ 2) - (r * θDot) ^ 3

/-- Unfolding lemma for `combinedEOMResidual`. -/
lemma combinedEOMResidual_def (μ r rDot rDDot θDot θDDot : ℝ) :
    combinedEOMResidual μ r rDot rDDot θDot θDDot =
      r ^ 2 * (θDot * rDDot - rDot * θDDot) + θDot * (μ - 2 * r * rDot ^ 2) -
        (r * θDot) ^ 3 := by
  rfl

/-- Fundamental algebraic identity relating `combinedEOMResidual` to the radial and transverse
polar EOM left-hand sides when `r ≠ 0`. -/
lemma combinedEOMResidual_eq_polar_combo {μ r rDot rDDot θDot θDDot : ℝ} (hr : r ≠ 0) :
    combinedEOMResidual μ r rDot rDDot θDot θDDot =
      r ^ 2 * θDot * (rDDot - r * θDot ^ 2 + μ / r ^ 2) -
        r * rDot * (2 * rDot * θDot + r * θDDot) := by
  rw [combinedEOMResidual_def]
  field_simp
  ring

/-- Forward elimination (singularity-free LVLH form): if `r ≠ 0`, both polar EOM equations hold,
and `IsLVLHCollinear r rDot θDot α`, then `combinedEOMResidual` vanishes. -/
theorem combinedEOMResidual_eq_zero_of_polarEOM_lvlh {μ r rDot rDDot θDot θDDot T_a α : ℝ}
    (hr : r ≠ 0)
    (hrEOM : radialEOM μ r rDDot θDot T_a α)
    (hθEOM : polarAngleEOM r rDot θDot θDDot T_a α)
    (hcol : IsLVLHCollinear r rDot θDot α) :
    combinedEOMResidual μ r rDot rDDot θDot θDDot = 0 := by
  rw [combinedEOMResidual_eq_polar_combo hr, (radialEOM_def _ _ _ _ _ _).mp hrEOM,
    (polarAngleEOM_def _ _ _ _ _ _).mp hθEOM]
  rw [isLVLHCollinear_def] at hcol
  calc
    r ^ 2 * θDot * (T_a * Real.sin α) - r * rDot * (T_a * Real.cos α)
        = r * T_a * (r * θDot * Real.sin α - rDot * Real.cos α) := by ring
    _ = 0 := by rw [hcol, sub_self, mul_zero]

/-- Forward elimination (literal tangent-ratio form): under `r ≠ 0`, `θDot ≠ 0`, `cos α ≠ 0`,
`radialEOM`, `polarAngleEOM`, and `tan α = rDot / (r * θDot)`, `T_a` equals `thrustAccelFormula`
and `combinedEOMResidual` vanishes. -/
theorem combinedEOMResidual_eq_zero_of_polarEOM {μ r rDot rDDot θDot θDDot T_a α : ℝ}
    (hr : r ≠ 0) (hθ : θDot ≠ 0) (hcos : Real.cos α ≠ 0)
    (hrEOM : radialEOM μ r rDDot θDot T_a α)
    (hθEOM : polarAngleEOM r rDot θDot θDDot T_a α)
    (htan : Real.tan α = rDot / (r * θDot)) :
    T_a = thrustAccelFormula r rDot θDot θDDot α ∧
      combinedEOMResidual μ r rDot rDDot θDot θDDot = 0 := by
  have htang : IsTangentialSteering r rDot θDot α :=
    (isTangentialSteering_def _ _ _ _).mpr ⟨hr, hθ, hcos, htan⟩
  exact ⟨eq_thrustAccelFormula_of_polarAngleEOM hθEOM hcos,
    combinedEOMResidual_eq_zero_of_polarEOM_lvlh hr hrEOM hθEOM
      (isLVLHCollinear_of_isTangentialSteering htang)⟩

/-- Constructive converse reconstruction for any integer direction index `n : ℤ`: when `r ≠ 0`,
`θDot ≠ 0`, and `combinedEOMResidual = 0`, setting `α = arctan (rDot / (r * θDot)) + π * n` and
`T_a = thrustAccelFormula r rDot θDot θDDot α` satisfies `IsTangentialSteering`, `radialEOM`, and
`polarAngleEOM`. -/
theorem exists_polarEOM_of_combinedEOMResidual_eq_zero {μ r rDot rDDot θDot θDDot : ℝ}
    (hr : r ≠ 0) (hθ : θDot ≠ 0)
    (hF : combinedEOMResidual μ r rDot rDDot θDot θDDot = 0) (n : ℤ) :
    let γ := Real.arctan (rDot / (r * θDot))
    let α := steeringFromFlightPath γ n
    let T_a := thrustAccelFormula r rDot θDot θDDot α
    IsTangentialSteering r rDot θDot α ∧
      radialEOM μ r rDDot θDot T_a α ∧
      polarAngleEOM r rDot θDot θDDot T_a α := by
  intro γ α T_a
  have htang : IsTangentialSteering r rDot θDot α := isTangentialSteering_arctan_steering hr hθ n
  obtain ⟨_, _, hcos, htan⟩ := (isTangentialSteering_def _ _ _ _).mp htang
  have hθEOM : polarAngleEOM r rDot θDot θDDot T_a α := polarAngleEOM_thrustAccelFormula hcos
  refine ⟨htang, ?_, hθEOM⟩
  rw [radialEOM_def]
  have hcombo := combinedEOMResidual_eq_polar_combo (μ := μ) (r := r) (rDot := rDot)
    (rDDot := rDDot) (θDot := θDot) (θDDot := θDDot) hr
  rw [hF] at hcombo
  have hsin_eq : T_a * Real.sin α = (2 * rDot * θDot + r * θDDot) * (rDot / (r * θDot)) := by
    have h1 : T_a * Real.cos α = 2 * rDot * θDot + r * θDDot :=
      ((polarAngleEOM_def _ _ _ _ _ _).mp hθEOM).symm
    rw [Real.tan_eq_sin_div_cos] at htan
    calc
      T_a * Real.sin α = (T_a * Real.cos α) * (Real.sin α / Real.cos α) := by field_simp
      _ = (2 * rDot * θDot + r * θDDot) * (rDot / (r * θDot)) := by rw [h1, htan]
  rw [hsin_eq]
  have hrθ_ne : r * θDot ≠ 0 := mul_ne_zero hr hθ
  have hmul_zero : r ^ 2 * θDot * (rDDot - r * θDot ^ 2 + μ / r ^ 2) -
      r * rDot * (2 * rDot * θDot + r * θDDot) = 0 := hcombo.symm
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hr) hθ)
  calc
    r ^ 2 * θDot * (rDDot - r * θDot ^ 2 + μ / r ^ 2)
        = r * rDot * (2 * rDot * θDot + r * θDDot) := sub_eq_zero.mp hmul_zero
    _ = r ^ 2 * θDot * ((2 * rDot * θDot + r * θDDot) * (rDot / (r * θDot))) := by
        field_simp

/-- Constructive nonnegative-thrust reconstruction (`T_a ≥ 0` with `n ∈ {0, 1}`): when `r ≠ 0`,
`θDot ≠ 0`, and `combinedEOMResidual = 0`, there exist `n ∈ ({0, 1} : Set ℤ)` and `T_a ≥ 0`
satisfying `IsTangentialSteering`, `radialEOM`, `polarAngleEOM`, and `thrustAccelFormula`. -/
theorem exists_nonneg_thrust_polarEOM_of_combinedEOMResidual_eq_zero
    {μ r rDot rDDot θDot θDDot : ℝ} (hr : r ≠ 0) (hθ : θDot ≠ 0)
    (hF : combinedEOMResidual μ r rDot rDDot θDot θDDot = 0) :
    ∃ (n : ℤ) (T_a : ℝ),
      (n = 0 ∨ n = 1) ∧ 0 ≤ T_a ∧
        let α := steeringFromFlightPath (Real.arctan (rDot / (r * θDot))) n
        IsTangentialSteering r rDot θDot α ∧
          radialEOM μ r rDDot θDot T_a α ∧
          polarAngleEOM r rDot θDot θDDot T_a α ∧
          T_a = thrustAccelFormula r rDot θDot θDDot α := by
  let γ := Real.arctan (rDot / (r * θDot))
  let T₀ := thrustAccelFormula r rDot θDot θDDot (steeringFromFlightPath γ 0)
  by_cases hT : 0 ≤ T₀
  · obtain ⟨htang, hrEOM, hθEOM⟩ := exists_polarEOM_of_combinedEOMResidual_eq_zero hr hθ hF 0
    exact ⟨0, T₀, Or.inl rfl, hT, htang, hrEOM, hθEOM, rfl⟩
  · obtain ⟨htang, hrEOM, hθEOM⟩ := exists_polarEOM_of_combinedEOMResidual_eq_zero hr hθ hF 1
    let T₁ := thrustAccelFormula r rDot θDot θDDot (steeringFromFlightPath γ 1)
    have hT₁_eq : T₁ = -T₀ := by
      dsimp [T₁, T₀]
      simp [thrustAccelFormula_steeringFromFlightPath]
    have hT₁_nonneg : 0 ≤ T₁ := by
      rw [hT₁_eq]
      linarith [not_le.mp hT]
    exact ⟨1, T₁, Or.inr rfl, hT₁_nonneg, htang, hrEOM, hθEOM, rfl⟩

/-- Exact pointwise equivalence between `combinedEOMResidual = 0` and existence of `(T_a, α)`
solving `radialEOM`, `polarAngleEOM`, and `IsTangentialSteering`, under `r ≠ 0` and `θDot ≠ 0`. -/
theorem combinedEOMResidual_eq_zero_iff_exists_polarEOM {μ r rDot rDDot θDot θDDot : ℝ}
    (hr : r ≠ 0) (hθ : θDot ≠ 0) :
    combinedEOMResidual μ r rDot rDDot θDot θDDot = 0 ↔
      ∃ T_a α : ℝ,
        IsTangentialSteering r rDot θDot α ∧
          radialEOM μ r rDDot θDot T_a α ∧
          polarAngleEOM r rDot θDot θDDot T_a α := by
  constructor
  · intro hF
    obtain ⟨htang, hrEOM, hθEOM⟩ := exists_polarEOM_of_combinedEOMResidual_eq_zero hr hθ hF 0
    exact ⟨_, _, htang, hrEOM, hθEOM⟩
  · rintro ⟨T_a, α, htang, hrEOM, hθEOM⟩
    exact combinedEOMResidual_eq_zero_of_polarEOM_lvlh hr hrEOM hθEOM
      (isLVLHCollinear_of_isTangentialSteering htang)

/-- Non-degenerate positive-thrust tangential witness (`μ = 4`, `r = 1`, `r' = 1`, `r'' = 0`,
`θ' = 1`, `θ'' = 1`, `α = π / 4`, `T_a = 3 √2`) satisfying `IsTangentialSteering`, `radialEOM`,
`polarAngleEOM`, `T_a = thrustAccelFormula`, and `combinedEOMResidual = 0`. -/
theorem tangential_positive_thrust_witness :
    let α : ℝ := Real.pi / 4
    let T_a : ℝ := 3 * Real.sqrt 2
    0 < T_a ∧
      IsTangentialSteering 1 1 1 α ∧
      radialEOM 4 1 0 1 T_a α ∧
      polarAngleEOM 1 1 1 1 T_a α ∧
      T_a = thrustAccelFormula 1 1 1 1 α ∧
      combinedEOMResidual 4 1 1 0 1 1 = 0 := by
  intro α T_a
  have hcos : Real.cos α ≠ 0 := by
    dsimp [α]
    rw [Real.cos_pi_div_four]
    positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by dsimp [T_a]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · refine (isTangentialSteering_def _ _ _ _).mpr ⟨one_ne_zero, one_ne_zero, hcos, ?_⟩
    dsimp [α]
    rw [Real.tan_pi_div_four]
    norm_num
  · rw [radialEOM_def]
    dsimp [T_a, α]
    rw [Real.sin_pi_div_four]
    nlinarith [hsq2]
  · rw [polarAngleEOM_def]
    dsimp [T_a, α]
    rw [Real.cos_pi_div_four]
    nlinarith [hsq2]
  · rw [thrustAccelFormula_def]
    dsimp [T_a, α]
    rw [Real.cos_pi_div_four]
    have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hsq2]
  · rw [combinedEOMResidual_def]
    norm_num

/-- Trajectory-level combined equation-of-motion residual evaluated on `r, θ : ℝ → ℝ` at time
`t : ℝ`. -/
noncomputable def trajectoryEOMResidual (μ : ℝ) (r θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  combinedEOMResidual μ (r t) (deriv r t) (deriv (deriv r) t) (deriv θ t) (deriv (deriv θ) t)

/-- Unfolding lemma for `trajectoryEOMResidual`. -/
lemma trajectoryEOMResidual_def (μ : ℝ) (r θ : ℝ → ℝ) (t : ℝ) :
    trajectoryEOMResidual μ r θ t =
      combinedEOMResidual μ (r t) (deriv r t) (deriv (deriv r) t)
        (deriv θ t) (deriv (deriv θ) t) := by
  rfl

/-- Evaluation of `trajectoryEOMResidual` via explicit neighborhood derivatives `r', r'', θ', θ''`.
-/
lemma trajectoryEOMResidual_eq_of_hasDerivAt {μ : ℝ} {r r' θ θ' : ℝ → ℝ} {t r'' θ'' : ℝ}
    (hr1 : ∀ᶠ u in 𝓝 t, HasDerivAt r (r' u) u) (hr2 : HasDerivAt r' r'' t)
    (hθ1 : ∀ᶠ u in 𝓝 t, HasDerivAt θ (θ' u) u) (hθ2 : HasDerivAt θ' θ'' t) :
    trajectoryEOMResidual μ r θ t =
      combinedEOMResidual μ (r t) (r' t) r'' (θ' t) θ'' := by
  obtain ⟨_, _, er', er''⟩ := deriv_secondDeriv_of_nhd hr1 hr2
  obtain ⟨_, _, eθ', eθ''⟩ := deriv_secondDeriv_of_nhd hθ1 hθ2
  rw [trajectoryEOMResidual_def, er', er'', eθ', eθ'']

/-- Adding a constant offset `θ₀` to `θ` preserves `trajectoryEOMResidual`. -/
lemma trajectoryEOMResidual_add_const_theta (μ : ℝ) (r θ : ℝ → ℝ) (θ₀ t : ℝ) :
    trajectoryEOMResidual μ r (fun u ↦ θ u + θ₀) t = trajectoryEOMResidual μ r θ t := by
  have heq : deriv (fun u ↦ θ u + θ₀) = deriv θ := by
    ext u
    exact deriv_add_const θ₀
  simp only [trajectoryEOMResidual_def, heq]

/-- The unthrusted circular Kepler orbit makes `trajectoryEOMResidual` identically zero on `ℝ`. -/
theorem trajectoryEOMResidual_circularKepler {μ r₀ : ℝ} (hμ : 0 ≤ μ) (hr₀ : 0 < r₀)
    (θ₀ t : ℝ) :
    trajectoryEOMResidual μ (fun _ ↦ r₀) (fun u ↦ θ₀ + Real.sqrt (μ / r₀ ^ 3) * u) t = 0 := by
  let ω : ℝ := Real.sqrt (μ / r₀ ^ 3)
  have h1 : ∀ᶠ u in 𝓝 t, HasDerivAt (fun _ : ℝ ↦ r₀) 0 u :=
    Filter.Eventually.of_forall fun u ↦ hasDerivAt_const u r₀
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h3 : ∀ᶠ u in 𝓝 t, HasDerivAt (fun v ↦ θ₀ + ω * v) ω u :=
    Filter.Eventually.of_forall fun u ↦ by
      have hsum := (hasDerivAt_const u θ₀).fun_add (hasDerivAt_const_mul ω (x := u))
      simpa only [zero_add] using hsum
  have h4 : HasDerivAt (fun _ : ℝ ↦ ω) 0 t := hasDerivAt_const t ω
  rw [trajectoryEOMResidual_eq_of_hasDerivAt h1 h2 h3 h4, combinedEOMResidual_def]
  have hω_sq : ω ^ 2 = μ / r₀ ^ 3 := Real.sq_sqrt (by positivity)
  have hr_ne : r₀ ≠ 0 := hr₀.ne'
  calc
    r₀ ^ 2 * (ω * 0 - 0 * 0) + ω * (μ - 2 * r₀ * 0 ^ 2) - (r₀ * ω) ^ 3
        = ω * (μ - r₀ ^ 3 * ω ^ 2) := by ring
    _ = ω * (μ - r₀ ^ 3 * (μ / r₀ ^ 3)) := by rw [hω_sq]
    _ = 0 := by field_simp; ring

/-- Along any polar EOM solution with LVLH tangential steering, `trajectoryEOMResidual` vanishes
on `s`. -/
theorem trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn {μ : ℝ} {r θ T_a α : ℝ → ℝ}
    {s : Set ℝ} (hsol : IsPolarEOMSolutionOn μ r θ T_a α s)
    (hcol : ∀ t ∈ s, IsLVLHCollinear (r t) (deriv r t) (deriv θ t) (α t)) :
    ∀ t ∈ s, trajectoryEOMResidual μ r θ t = 0 := by
  intro t ht
  obtain ⟨hr0, _, _, _, _, hrEOM, hθEOM⟩ := hsol t ht
  exact combinedEOMResidual_eq_zero_of_polarEOM_lvlh hr0 hrEOM hθEOM (hcol t ht)

/-- Along any polar EOM solution with `IsTangentialSteering`, `T_a` equals `thrustAccelFormula`
and `trajectoryEOMResidual` vanishes on `s`. -/
theorem trajectoryEOMResidual_eq_zero_and_thrust_of_isPolarEOMSolutionOn {μ : ℝ}
    {r θ T_a α : ℝ → ℝ} {s : Set ℝ} (hsol : IsPolarEOMSolutionOn μ r θ T_a α s)
    (htang : ∀ t ∈ s, IsTangentialSteering (r t) (deriv r t) (deriv θ t) (α t)) :
    ∀ t ∈ s,
      T_a t = thrustAccelFormula (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) (α t) ∧
        trajectoryEOMResidual μ r θ t = 0 := by
  intro t ht
  obtain ⟨hr0, _, _, _, _, hrEOM, hθEOM⟩ := hsol t ht
  obtain ⟨_, _, hcos, htan⟩ := (isTangentialSteering_def _ _ _ _).mp (htang t ht)
  exact ⟨eq_thrustAccelFormula_of_polarAngleEOM hθEOM hcos,
    combinedEOMResidual_eq_zero_of_polarEOM_lvlh hr0 hrEOM hθEOM
      (isLVLHCollinear_of_isTangentialSteering (htang t ht))⟩

/-- Trajectory-level reconstruction of `(T_a, α)` from a twice-differentiable curve `(r, θ)` with
`r t ≠ 0`, `θ'(t) ≠ 0`, and `trajectoryEOMResidual = 0` on `s`. -/
theorem exists_isPolarEOMSolutionOn_of_trajectoryEOMResidual_eq_zero {μ : ℝ} {r θ : ℝ → ℝ}
    {s : Set ℝ}
    (hreg : ∀ t ∈ s,
      r t ≠ 0 ∧ deriv θ t ≠ 0 ∧
        DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (deriv θ) t)
    (hF : ∀ t ∈ s, trajectoryEOMResidual μ r θ t = 0) :
    let α : ℝ → ℝ := fun t ↦ Real.arctan (deriv r t / (r t * deriv θ t))
    let T_a : ℝ → ℝ := fun t ↦
      thrustAccelFormula (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) (α t)
    IsPolarEOMSolutionOn μ r θ T_a α s ∧
      ∀ t ∈ s, IsTangentialSteering (r t) (deriv r t) (deriv θ t) (α t) := by
  intro α T_a
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hr0, hθ0, hdr, hdr', hdθ, hdθ'⟩ := hreg t ht
    obtain ⟨_, hrEOM, hθEOM⟩ :=
      exists_polarEOM_of_combinedEOMResidual_eq_zero hr0 hθ0 (hF t ht) 0
    simp only [steeringFromFlightPath_zero] at hrEOM hθEOM
    exact ⟨hr0, hdr, hdr', hdθ, hdθ', hrEOM, hθEOM⟩
  · intro t ht
    obtain ⟨hr0, hθ0, _, _, _, _⟩ := hreg t ht
    simpa only [steeringFromFlightPath_zero] using
      isTangentialSteering_arctan_steering (rDot := deriv r t) hr0 hθ0 0

/-- Trajectory-level nonnegative-thrust reconstruction (`T_a t ≥ 0` and direction `n t ∈ {0, 1}`)
from `trajectoryEOMResidual = 0` on `s`. -/
theorem exists_nonneg_thrust_isPolarEOMSolutionOn_of_trajectoryEOMResidual_eq_zero
    {μ : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hreg : ∀ t ∈ s,
      r t ≠ 0 ∧ deriv θ t ≠ 0 ∧
        DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (deriv θ) t)
    (hF : ∀ t ∈ s, trajectoryEOMResidual μ r θ t = 0) :
    ∃ (n : ℝ → ℤ) (T_a : ℝ → ℝ),
      (∀ t ∈ s, (n t = 0 ∨ n t = 1) ∧ 0 ≤ T_a t) ∧
        let α := fun t ↦ steeringFromFlightPath (Real.arctan (deriv r t / (r t * deriv θ t))) (n t)
        IsPolarEOMSolutionOn μ r θ T_a α s ∧
          ∀ t ∈ s, IsTangentialSteering (r t) (deriv r t) (deriv θ t) (α t) := by
  classical
  have hpt : ∀ t : ℝ, ∃ p : ℤ × ℝ,
      t ∈ s →
        (p.1 = 0 ∨ p.1 = 1) ∧ 0 ≤ p.2 ∧
          let αt := steeringFromFlightPath (Real.arctan (deriv r t / (r t * deriv θ t))) p.1
          IsTangentialSteering (r t) (deriv r t) (deriv θ t) αt ∧
            radialEOM μ (r t) (deriv (deriv r) t) (deriv θ t) p.2 αt ∧
            polarAngleEOM (r t) (deriv r t) (deriv θ t) (deriv (deriv θ) t) p.2 αt := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨hr0, hθ0, _, _, _, _⟩ := hreg t ht
      obtain ⟨nt, Tt, hn, hT, htang, hrEOM, hθEOM, _⟩ :=
        exists_nonneg_thrust_polarEOM_of_combinedEOMResidual_eq_zero hr0 hθ0 (hF t ht)
      exact ⟨(nt, Tt), fun _ ↦ ⟨hn, hT, htang, hrEOM, hθEOM⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h ht⟩
  choose p hp using hpt
  refine ⟨fun t ↦ (p t).1, fun t ↦ (p t).2, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hn, hT, _⟩ := hp t ht
    exact ⟨hn, hT⟩
  · intro t ht
    obtain ⟨hr0, _, hdr, hdr', hdθ, hdθ'⟩ := hreg t ht
    obtain ⟨_, _, _, hrEOM, hθEOM⟩ := hp t ht
    exact ⟨hr0, hdr, hdr', hdθ, hdθ', hrEOM, hθEOM⟩
  · intro t ht
    obtain ⟨_, _, htang, _, _⟩ := hp t ht
    exact htang

/-- Exact trajectory-level equivalence between `trajectoryEOMResidual = 0` on `s` and existence
of `(T_a, α)` solving `IsPolarEOMSolutionOn` with `IsTangentialSteering`, provided `r t ≠ 0` and
`θ'(t) ≠ 0` on `s`. -/
theorem trajectoryEOMResidual_eq_zero_iff_exists_polarEOM {μ : ℝ} {r θ : ℝ → ℝ} {s : Set ℝ}
    (hreg : ∀ t ∈ s,
      r t ≠ 0 ∧ deriv θ t ≠ 0 ∧
        DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t ∧
        DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (deriv θ) t) :
    (∀ t ∈ s, trajectoryEOMResidual μ r θ t = 0) ↔
      ∃ T_a α : ℝ → ℝ,
        IsPolarEOMSolutionOn μ r θ T_a α s ∧
          ∀ t ∈ s, IsTangentialSteering (r t) (deriv r t) (deriv θ t) (α t) := by
  constructor
  · intro hF
    obtain ⟨hsol, htang⟩ := exists_isPolarEOMSolutionOn_of_trajectoryEOMResidual_eq_zero hreg hF
    exact ⟨_, _, hsol, htang⟩
  · rintro ⟨T_a, α, hsol, htang⟩
    exact trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn hsol fun t ht ↦
      isLVLHCollinear_of_isTangentialSteering (htang t ht)

end CombinedEOM

/-! ### Singularity on Purely Radial Motion (`cos α = 0`, `θDot = 0`) -/

section RadialSingularity

/-- On purely radial kinematics (`θDot = 0`, `θDDot = 0`) with `cos α = 0`, both the transverse
equation `polarAngleEOM` and LVLH tangentiality `IsLVLHCollinear` hold for every thrust
acceleration `T_a : ℝ`, so `T_a` is indeterminate from the transverse equation. -/
lemma polarAngleEOM_radial_indeterminate {r rDot θDot θDDot α : ℝ}
    (hθ : θDot = 0) (hθ' : θDDot = 0) (hcos : Real.cos α = 0) (T_a : ℝ) :
    polarAngleEOM r rDot θDot θDDot T_a α ∧ IsLVLHCollinear r rDot θDot α := by
  rw [polarAngleEOM_def, isLVLHCollinear_def, hθ, hθ', hcos]
  constructor <;> ring

/-- Whenever `θDot = 0` and `θDDot = 0`, the combined residual `combinedEOMResidual` vanishes
identically for all `μ, r, rDot, rDDot : ℝ`. -/
lemma combinedEOMResidual_eq_zero_of_thetaDot_thetaDDot_zero {μ r rDot rDDot θDot θDDot : ℝ}
    (hθ : θDot = 0) (hθ' : θDDot = 0) :
    combinedEOMResidual μ r rDot rDDot θDot θDDot = 0 := by
  rw [combinedEOMResidual_def, hθ, hθ']
  ring

/-- Explicit counterexample showing non-recoverability of `T_a` and failure of the
combined-residual equivalence without `θDot ≠ 0` and `cos α ≠ 0`: for any `μ > 0`, `r₀ > 0`, and
`v₀ > 0`, there exist two smooth trajectories `(r₁, θ)` and `(r₂, θ)` on `[0, ∞)` sharing the
same initial state `(r₀, v₀, 0, 0)` and radial steering `α ≡ π / 2`, both satisfying positive
radius, positive thrust, `IsPolarEOMSolutionOn`, `IsLVLHCollinear`, and
`trajectoryEOMResidual = 0` everywhere on `[0, ∞)`, with vanishing denominators `cos (α t) = 0` and
`r_i t * deriv θ t = 0`, yet distinct initial thrust accelerations `T₁ 0 ≠ T₂ 0`. -/
theorem exists_radial_solutions_cos_eq_zero {μ r₀ v₀ : ℝ}
    (hμ : 0 < μ) (hr₀ : 0 < r₀) (hv₀ : 0 < v₀) :
    ∃ (r₁ r₂ θ T₁ T₂ α : ℝ → ℝ),
      r₁ 0 = r₀ ∧ r₂ 0 = r₀ ∧ deriv r₁ 0 = v₀ ∧ deriv r₂ 0 = v₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        0 < r₁ t ∧ 0 < r₂ t ∧ 0 < T₁ t ∧ 0 < T₂ t ∧
          Real.cos (α t) = 0 ∧ r₁ t * deriv θ t = 0 ∧ r₂ t * deriv θ t = 0 ∧
          IsLVLHCollinear (r₁ t) (deriv r₁ t) (deriv θ t) (α t) ∧
          IsLVLHCollinear (r₂ t) (deriv r₂ t) (deriv θ t) (α t) ∧
          trajectoryEOMResidual μ r₁ θ t = 0 ∧
          trajectoryEOMResidual μ r₂ θ t = 0) ∧
      IsPolarEOMSolutionOn μ r₁ θ T₁ α (Set.Ici 0) ∧
      IsPolarEOMSolutionOn μ r₂ θ T₂ α (Set.Ici 0) ∧
      T₁ 0 ≠ T₂ 0 := by
  let r₁ : ℝ → ℝ := fun t ↦ r₀ + v₀ * t
  let r₂ : ℝ → ℝ := fun t ↦ r₀ + v₀ * t + (1 / 2 : ℝ) * t ^ 2
  let θ : ℝ → ℝ := fun _ ↦ 0
  let α : ℝ → ℝ := fun _ ↦ Real.pi / 2
  let T₁ : ℝ → ℝ := fun t ↦ μ / r₁ t ^ 2
  let T₂ : ℝ → ℝ := fun t ↦ 1 + μ / r₂ t ^ 2
  have hr₁_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < r₁ t := by
    intro t ht
    dsimp [r₁]
    have ht0 : 0 ≤ t := ht
    nlinarith
  have hr₂_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < r₂ t := by
    intro t ht
    dsimp [r₂]
    have ht0 : 0 ≤ t := ht
    have hsq : 0 ≤ (1 / 2 : ℝ) * t ^ 2 := by positivity
    nlinarith
  have hr₁_deriv : ∀ u : ℝ, HasDerivAt r₁ v₀ u := by
    intro u
    have hsum := (hasDerivAt_const u r₀).fun_add (hasDerivAt_const_mul v₀ (x := u))
    simpa only [zero_add] using hsum
  have hr₂_deriv : ∀ u : ℝ, HasDerivAt r₂ (v₀ + u) u := by
    intro u
    have hlin := (hasDerivAt_const u r₀).fun_add (hasDerivAt_const_mul v₀ (x := u))
    have hp : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa [Nat.add_sub_cancel] using (hasDerivAt_id' u).fun_pow 2
    have hsq : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) u u := by
      convert hp.const_mul (1 / 2 : ℝ) using 1
      ring
    have hsum := hlin.fun_add hsq
    simpa only [zero_add] using hsum
  have hθ_deriv : ∀ u : ℝ, HasDerivAt θ 0 u := fun u ↦ hasDerivAt_const u 0
  have hsol₁ : IsPolarEOMSolutionOn μ r₁ θ T₁ α (Set.Ici 0) := by
    refine isPolarEOMSolutionOn_of_hasDerivAt (r' := fun _ ↦ v₀) (r'' := fun _ ↦ 0)
      (θ' := fun _ ↦ 0) (θ'' := fun _ ↦ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact (hr₁_pos t ht).ne'
    · intro t _; exact Filter.Eventually.of_forall hr₁_deriv
    · intro t _; exact hasDerivAt_const t v₀
    · intro t _; exact Filter.Eventually.of_forall hθ_deriv
    · intro t _; exact hasDerivAt_const t 0
    · intro t _; rw [radialEOM_def]; dsimp [T₁, α]; rw [Real.sin_pi_div_two]; ring
    · intro t _; rw [polarAngleEOM_def]; dsimp [α]; rw [Real.cos_pi_div_two]; ring
  have hsol₂ : IsPolarEOMSolutionOn μ r₂ θ T₂ α (Set.Ici 0) := by
    refine isPolarEOMSolutionOn_of_hasDerivAt (r' := fun u ↦ v₀ + u) (r'' := fun _ ↦ 1)
      (θ' := fun _ ↦ 0) (θ'' := fun _ ↦ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact (hr₂_pos t ht).ne'
    · intro t _; exact Filter.Eventually.of_forall hr₂_deriv
    · intro t _
      have hsum := (hasDerivAt_const t v₀).fun_add (hasDerivAt_id' t)
      simpa only [zero_add] using hsum
    · intro t _; exact Filter.Eventually.of_forall hθ_deriv
    · intro t _; exact hasDerivAt_const t 0
    · intro t _; rw [radialEOM_def]; dsimp [T₂, α]; rw [Real.sin_pi_div_two]; ring
    · intro t _; rw [polarAngleEOM_def]; dsimp [α]; rw [Real.cos_pi_div_two]; ring
  refine ⟨r₁, r₂, θ, T₁, T₂, α, ?_, ?_, ?_, ?_, ?_, hsol₁, hsol₂, ?_⟩
  · simp [r₁]
  · simp [r₂]
  · exact (hr₁_deriv 0).deriv
  · simpa only [add_zero] using (hr₂_deriv 0).deriv
  · intro t ht
    have hθ'_eq : deriv θ t = 0 := (hθ_deriv t).deriv
    have hcol₁ : IsLVLHCollinear (r₁ t) (deriv r₁ t) (deriv θ t) (α t) := by
      rw [isLVLHCollinear_def, hθ'_eq]
      dsimp [α]
      rw [Real.cos_pi_div_two]
      ring
    have hcol₂ : IsLVLHCollinear (r₂ t) (deriv r₂ t) (deriv θ t) (α t) := by
      rw [isLVLHCollinear_def, hθ'_eq]
      dsimp [α]
      rw [Real.cos_pi_div_two]
      ring
    refine ⟨hr₁_pos t ht, hr₂_pos t ht, ?_, ?_, ?_, ?_, ?_, hcol₁, hcol₂, ?_, ?_⟩
    · exact div_pos hμ (sq_pos_of_pos (hr₁_pos t ht))
    · have h2 : 0 < μ / r₂ t ^ 2 := div_pos hμ (sq_pos_of_pos (hr₂_pos t ht))
      dsimp [T₂]
      linarith
    · simp [α]
    · simp [hθ'_eq]
    · simp [hθ'_eq]
    · exact trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn hsol₁
        (fun u _ ↦ by
          rw [isLVLHCollinear_def, (hθ_deriv u).deriv]
          dsimp [α]
          rw [Real.cos_pi_div_two]
          ring) t ht
    · exact trajectoryEOMResidual_eq_zero_of_isPolarEOMSolutionOn hsol₂
        (fun u _ ↦ by
          rw [isLVLHCollinear_def, (hθ_deriv u).deriv]
          dsimp [α]
          rw [Real.cos_pi_div_two]
          ring) t ht
  · dsimp [T₁, T₂, r₁, r₂]
    simp

end RadialSingularity

end Papers.arxiv_2401_16963
