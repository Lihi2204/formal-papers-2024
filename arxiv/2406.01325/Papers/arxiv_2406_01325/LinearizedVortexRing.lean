module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei V. Talalov, "The system of the
   vortex-like structures: the viewpoint on a turbulence modelling", arXiv:2406.01325 (v1),
   https://arxiv.org/abs/2406.01325, DOI: https://doi.org/10.1016/j.chaos.2024.115097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01325.FilamentGeometry
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic

/-!
# Linearized Circular Vortex Ring Oscillations and Canonical Mode Hamiltonian

This module formalizes the classical linearization of small transverse perturbations around a
circular vortex ring from Sergei V. Talalov, *"The system of the vortex-like structures: the
viewpoint on a turbulence modelling"* (`arXiv:2406.01325v1`):

1. **Exact translating-rotating circular vortex ring** `r₀(τ, ξ)`, its local orthonormal moving
   frame `{e_ρ, j₀, e_z}`, verification that `r₀` solves the extended local induction equation
   with axial core flow `B`, and the additional radial-increment variable `ΔR = √(R² - R₀²)`.
2. **Transverse tangent perturbations** `j_p = j_ρ e_ρ + j_z e_z`, the complex perturbation field
   `𝔍 = j_ρ + i j_z`, and the linearized PDE `∂_τ 𝔍 = -i ∂_ξ² 𝔍 - (i/2)(𝔍 - conj 𝔍)`.
3. **Normal-mode dispersion and conjugate coupling** `ω_n = n √(n² - 1)` and
   `c_n = 2 [n √(n² - 1) - n² + 1/2]`, proving involutivity `c_{-n} c_n = 1` and verifying that
   every coupled `(n, -n)` mode solves the linearized ring PDE.
4. **Linearized mode Hamiltonian and canonical complex Poisson bracket**, proving that
   `{H₀, 𝔧_{-n}} = -(i / t₀) ω_n 𝔧_{-n}` and `{𝔧_{-n}, H₀} = (i / t₀) ω_n 𝔧_{-n}` generate the
   harmonic evolution `𝔧_{-n}(τ) = 𝔧_{-n} exp(i ω_n τ)` under `t = t₀ τ`.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_01325

open scoped RealInnerProductSpace

/-! ### 1. Exact Translating-Rotating Circular Vortex Ring Solution -/

/-- Exact translating-rotating circular vortex ring solution `r₀(τ, ξ)` of the extended local
induction equation: a circle of radius `R` centered at `q + (0, 0, R A τ)` rotating with phase
`ξ + φ₀ + β τ`. -/
def circularVortexRing (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ A β τ ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  q + R • WithLp.toLp 2
    ![Real.cos (ξ + φ₀ + β * τ), Real.sin (ξ + φ₀ + β * τ), A * τ]

theorem circularVortexRing_def (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ A β τ ξ : ℝ) :
    circularVortexRing q R φ₀ A β τ ξ =
      q + R • WithLp.toLp 2
        ![Real.cos (ξ + φ₀ + β * τ), Real.sin (ξ + φ₀ + β * τ), A * τ] := by
  exact circularVortexRing.eq_def q R φ₀ A β τ ξ

@[simp]
theorem circularVortexRing_apply_zero (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ A β τ ξ : ℝ) :
    circularVortexRing q R φ₀ A β τ ξ 0 = q 0 + R * Real.cos (ξ + φ₀ + β * τ) := by
  simp [circularVortexRing]

@[simp]
theorem circularVortexRing_apply_one (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ A β τ ξ : ℝ) :
    circularVortexRing q R φ₀ A β τ ξ 1 = q 1 + R * Real.sin (ξ + φ₀ + β * τ) := by
  simp [circularVortexRing]

@[simp]
theorem circularVortexRing_apply_two (q : EuclideanSpace ℝ (Fin 3)) (R φ₀ A β τ ξ : ℝ) :
    circularVortexRing q R φ₀ A β τ ξ 2 = q 2 + R * (A * τ) := by
  simp [circularVortexRing]

/-- Unit tangent vector field `j₀(τ, ξ) = (-sin(ξ + φ₀ + β τ), cos(ξ + φ₀ + β τ), 0)` along the
circular vortex ring. -/
def circularRingTangent (φ₀ β τ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin (ξ + φ₀ + β * τ), Real.cos (ξ + φ₀ + β * τ), 0]

theorem circularRingTangent_def (φ₀ β τ ξ : ℝ) :
    circularRingTangent φ₀ β τ ξ =
      WithLp.toLp 2 ![-Real.sin (ξ + φ₀ + β * τ), Real.cos (ξ + φ₀ + β * τ), 0] := by
  exact circularRingTangent.eq_def φ₀ β τ ξ

@[simp]
theorem circularRingTangent_apply_zero (φ₀ β τ ξ : ℝ) :
    circularRingTangent φ₀ β τ ξ 0 = -Real.sin (ξ + φ₀ + β * τ) := by
  simp [circularRingTangent]

@[simp]
theorem circularRingTangent_apply_one (φ₀ β τ ξ : ℝ) :
    circularRingTangent φ₀ β τ ξ 1 = Real.cos (ξ + φ₀ + β * τ) := by
  simp [circularRingTangent]

@[simp]
theorem circularRingTangent_apply_two (φ₀ β τ ξ : ℝ) :
    circularRingTangent φ₀ β τ ξ 2 = 0 := by
  simp [circularRingTangent]

/-- Unit radial vector field `e_ρ(τ, ξ) = (cos(ξ + φ₀ + β τ), sin(ξ + φ₀ + β τ), 0)` in the
plane of the circular vortex ring. -/
def circularRingRadial (φ₀ β τ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (ξ + φ₀ + β * τ), Real.sin (ξ + φ₀ + β * τ), 0]

theorem circularRingRadial_def (φ₀ β τ ξ : ℝ) :
    circularRingRadial φ₀ β τ ξ =
      WithLp.toLp 2 ![Real.cos (ξ + φ₀ + β * τ), Real.sin (ξ + φ₀ + β * τ), 0] := by
  exact circularRingRadial.eq_def φ₀ β τ ξ

@[simp]
theorem circularRingRadial_apply_zero (φ₀ β τ ξ : ℝ) :
    circularRingRadial φ₀ β τ ξ 0 = Real.cos (ξ + φ₀ + β * τ) := by
  simp [circularRingRadial]

@[simp]
theorem circularRingRadial_apply_one (φ₀ β τ ξ : ℝ) :
    circularRingRadial φ₀ β τ ξ 1 = Real.sin (ξ + φ₀ + β * τ) := by
  simp [circularRingRadial]

@[simp]
theorem circularRingRadial_apply_two (φ₀ β τ ξ : ℝ) :
    circularRingRadial φ₀ β τ ξ 2 = 0 := by
  simp [circularRingRadial]

/-- Constant unit axial binormal vector `e_z = (0, 0, 1)` orthogonal to the ring plane. -/
def circularRingBinormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem circularRingBinormal_def :
    circularRingBinormal = WithLp.toLp 2 ![0, 0, 1] := by
  exact circularRingBinormal.eq_def

@[simp]
theorem circularRingBinormal_apply_zero : circularRingBinormal 0 = 0 := by
  simp [circularRingBinormal]

@[simp]
theorem circularRingBinormal_apply_one : circularRingBinormal 1 = 0 := by
  simp [circularRingBinormal]

@[simp]
theorem circularRingBinormal_apply_two : circularRingBinormal 2 = 1 := by
  simp [circularRingBinormal]

/-- `2π`-periodicity of the circular ring tangent field `j₀(τ, ξ + 2π) = j₀(τ, ξ)`. -/
theorem circularRingTangent_periodic (φ₀ β τ ξ : ℝ) :
    circularRingTangent φ₀ β τ (ξ + 2 * Real.pi) = circularRingTangent φ₀ β τ ξ := by
  ext i
  have harg : ξ + 2 * Real.pi + φ₀ + β * τ = (ξ + φ₀ + β * τ) + 2 * Real.pi := by ring
  fin_cases i <;> simp [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Unit-norm property `‖e_ρ‖ = 1` of the radial frame vector. -/
theorem norm_circularRingRadial (φ₀ β τ ξ : ℝ) :
    ‖circularRingRadial φ₀ β τ ξ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, circularRingRadial_apply_zero,
    circularRingRadial_apply_one, circularRingRadial_apply_two]
  have htrig := Real.cos_sq_add_sin_sq (ξ + φ₀ + β * τ)
  linarith

/-- Unit-norm property `‖j₀‖ = 1` of the circular ring tangent vector. -/
theorem norm_circularRingTangent (φ₀ β τ ξ : ℝ) :
    ‖circularRingTangent φ₀ β τ ξ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, circularRingTangent_apply_zero,
    circularRingTangent_apply_one, circularRingTangent_apply_two, neg_sq]
  have htrig := Real.sin_sq_add_cos_sq (ξ + φ₀ + β * τ)
  linarith

/-- Unit-norm property `‖e_z‖ = 1` of the axial binormal vector. -/
theorem norm_circularRingBinormal : ‖circularRingBinormal‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- Orthogonality `⟪e_ρ, j₀⟫ = 0` of the radial and tangent frame vectors. -/
theorem inner_circularRingRadial_tangent (φ₀ β τ ξ : ℝ) :
    ⟪circularRingRadial φ₀ β τ ξ, circularRingTangent φ₀ β τ ξ⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    circularRingRadial_apply_zero, circularRingRadial_apply_one, circularRingRadial_apply_two,
    circularRingTangent_apply_zero, circularRingTangent_apply_one, circularRingTangent_apply_two]
  ring

/-- Orthogonality `⟪e_ρ, e_z⟫ = 0` of the radial and axial binormal frame vectors. -/
theorem inner_circularRingRadial_binormal (φ₀ β τ ξ : ℝ) :
    ⟪circularRingRadial φ₀ β τ ξ, circularRingBinormal⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- Orthogonality `⟪j₀, e_z⟫ = 0` of the tangent and axial binormal frame vectors. -/
theorem inner_circularRingTangent_binormal (φ₀ β τ ξ : ℝ) :
    ⟪circularRingTangent φ₀ β τ ξ, circularRingBinormal⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

private theorem vec3_eq_sum_single_ring (w : EuclideanSpace ℝ (Fin 3)) :
    w =
      (WithLp.ofLp w 0) • EuclideanSpace.single 0 1 +
        (WithLp.ofLp w 1) • EuclideanSpace.single 1 1 +
        (WithLp.ofLp w 2) • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_vec3_of_coords {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v₀ v₁ v₂ x : ℝ}
    (h₀ : HasDerivAt (fun t ↦ f t 0) v₀ x)
    (h₁ : HasDerivAt (fun t ↦ f t 1) v₁ x)
    (h₂ : HasDerivAt (fun t ↦ f t 2) v₂ x) :
    HasDerivAt f (WithLp.toLp 2 ![v₀, v₁, v₂]) x := by
  have hsum := ((h₀.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h₂.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hval :
      v₀ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v₁ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        v₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
        WithLp.toLp 2 ![v₀, v₁, v₂] := by
    ext i
    fin_cases i <;> simp
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ vec3_eq_sum_single_ring (f t))

private theorem hasDerivAt_const_add_mul (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + b * u) b x :=
  ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).congr_deriv (by ring)

private theorem hasDerivAt_cos_add_mul (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (a + b * u)) (-b * Real.sin (a + b * x)) x := by
  have hcos : HasDerivAt Real.cos (-Real.sin (a + b * x)) (a + b * x) :=
    Real.hasDerivAt_cos (a + b * x)
  exact (hcos.scomp x (hasDerivAt_const_add_mul a b x)).congr_deriv
    (show b • -Real.sin (a + b * x) = -b * Real.sin (a + b * x) by simp [smul_eq_mul])

private theorem hasDerivAt_sin_add_mul (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (a + b * u)) (b * Real.cos (a + b * x)) x := by
  have hsin : HasDerivAt Real.sin (Real.cos (a + b * x)) (a + b * x) :=
    Real.hasDerivAt_sin (a + b * x)
  exact (hsin.scomp x (hasDerivAt_const_add_mul a b x)).congr_deriv
    (show b • Real.cos (a + b * x) = b * Real.cos (a + b * x) by simp [smul_eq_mul])

/-- Exact solution theorem: for any `R > 0` and parameters `A, B ∈ ℝ`, the physical-coordinate
circular vortex ring `r_phys(t*, s) = r₀(t* / R², s / R)` with angular frequency `β = B / (2 R)`
solves the extended local induction equation `SolvesExtendedLIE A B`. Along the circle `r₀`, the
core-flow combination reduces via
`∂_ξ³ r₀ + (3/2) ‖∂_ξ² r₀‖² ∂_ξ r₀ = (-1 + 3/2) ∂_ξ r₀ = (1/2) ∂_ξ r₀`, giving the exact
angular velocity `β = B / (2 R)`. -/
theorem circularVortexRing_solves_extendedLIE (q : EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 < R) (φ₀ A B : ℝ) :
    let r_phys : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t s ↦ circularVortexRing q R φ₀ A (B / (2 * R)) (t / R ^ 2) (s / R)
    SolvesExtendedLIE A B r_phys := by
  dsimp only
  have hR_ne : R ≠ 0 := hR.ne'
  rw [solvesExtendedLIE_def]
  intro t s
  let β : ℝ := B / (2 * R)
  let θ : ℝ → ℝ → ℝ := fun t' s' ↦ s' / R + φ₀ + β * (t' / R ^ 2)
  have hrt_hd : HasDerivAt (fun t' ↦ circularVortexRing q R φ₀ A β (t' / R ^ 2) (s / R))
      (WithLp.toLp 2
        ![-R * Real.sin (θ t s) * (β / R ^ 2), R * Real.cos (θ t s) * (β / R ^ 2),
          R * (A * (1 / R ^ 2))]) t := by
    refine hasDerivAt_vec3_of_coords ?_ ?_ ?_
    · have h0 : (fun u ↦ circularVortexRing q R φ₀ A β (u / R ^ 2) (s / R) 0) =
          fun u ↦ q 0 + R * Real.cos ((s / R + φ₀) + (β / R ^ 2) * u) := by
        funext u; simp only [circularVortexRing_apply_zero]; congr 2; ring
      rw [h0]
      refine ((hasDerivAt_cos_add_mul (s / R + φ₀) (β / R ^ 2) t).const_mul R
        |>.const_add (q 0)).congr_deriv ?_
      have harg : s / R + φ₀ + (β / R ^ 2) * t = θ t s := by simp only [θ]; ring
      rw [harg]; ring
    · have h1 : (fun u ↦ circularVortexRing q R φ₀ A β (u / R ^ 2) (s / R) 1) =
          fun u ↦ q 1 + R * Real.sin ((s / R + φ₀) + (β / R ^ 2) * u) := by
        funext u; simp only [circularVortexRing_apply_one]; congr 2; ring
      rw [h1]
      refine ((hasDerivAt_sin_add_mul (s / R + φ₀) (β / R ^ 2) t).const_mul R
        |>.const_add (q 1)).congr_deriv ?_
      have harg : s / R + φ₀ + (β / R ^ 2) * t = θ t s := by simp only [θ]; ring
      rw [harg]; ring
    · have h2 : (fun u ↦ circularVortexRing q R φ₀ A β (u / R ^ 2) (s / R) 2) =
          fun u ↦ q 2 + (R * (A * (1 / R ^ 2))) * u := by
        funext u; simp only [circularVortexRing_apply_two]; ring
      rw [h2]
      exact hasDerivAt_const_add_mul (q 2) (R * (A * (1 / R ^ 2))) t
  have hrt : deriv (fun t' ↦ circularVortexRing q R φ₀ A β (t' / R ^ 2) (s / R)) t =
      WithLp.toLp 2
        ![-R * Real.sin (θ t s) * (β / R ^ 2), R * Real.cos (θ t s) * (β / R ^ 2),
          R * (A * (1 / R ^ 2))] := hrt_hd.deriv
  have hrs_hd : ∀ s', HasDerivAt (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R))
      (WithLp.toLp 2 ![-Real.sin (θ t s'), Real.cos (θ t s'), 0]) s' := by
    intro s'
    refine hasDerivAt_vec3_of_coords ?_ ?_ ?_
    · have h0 : (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R) 0) =
          fun u ↦ q 0 + R * Real.cos ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u; simp only [circularVortexRing_apply_zero]; congr 2; ring
      rw [h0]
      refine ((hasDerivAt_cos_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s').const_mul R
        |>.const_add (q 0)).congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s' = θ t s' := by simp only [θ]; ring
      rw [harg]; field_simp [hR_ne]
    · have h1 : (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R) 1) =
          fun u ↦ q 1 + R * Real.sin ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u; simp only [circularVortexRing_apply_one]; congr 2; ring
      rw [h1]
      refine ((hasDerivAt_sin_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s').const_mul R
        |>.const_add (q 1)).congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s' = θ t s' := by simp only [θ]; ring
      rw [harg]; field_simp [hR_ne]
    · have h2 : (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R) 2) =
          fun _ ↦ q 2 + R * (A * (t / R ^ 2)) := by
        funext u; simp only [circularVortexRing_apply_two]
      rw [h2]
      exact hasDerivAt_const s' _
  have hrs_fun :
      (fun s' ↦ deriv (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R)) s') =
        fun s' ↦ WithLp.toLp 2 ![-Real.sin (θ t s'), Real.cos (θ t s'), 0] :=
    funext fun s' ↦ (hrs_hd s').deriv
  have hrss_hd : ∀ s', HasDerivAt
      (fun u ↦ deriv (fun v ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (v / R)) u)
      (WithLp.toLp 2 ![-(1 / R) * Real.cos (θ t s'), -(1 / R) * Real.sin (θ t s'), 0]) s' := by
    intro s'
    rw [hrs_fun]
    refine hasDerivAt_vec3_of_coords ?_ ?_ ?_
    · have h0 : (fun u ↦ (WithLp.toLp 2 ![-Real.sin (θ t u), Real.cos (θ t u), 0] :
          EuclideanSpace ℝ (Fin 3)) 0) =
          fun u ↦ -Real.sin ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u; simp only [Matrix.cons_val_zero]; congr 1; simp only [θ]; ring
      rw [h0]
      refine ((hasDerivAt_sin_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s').neg).congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s' = θ t s' := by simp only [θ]; ring
      rw [harg]; ring
    · have h1 : (fun u ↦ (WithLp.toLp 2 ![-Real.sin (θ t u), Real.cos (θ t u), 0] :
          EuclideanSpace ℝ (Fin 3)) 1) =
          fun u ↦ Real.cos ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 1; simp only [θ]; ring
      rw [h1]
      refine (hasDerivAt_cos_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s').congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s' = θ t s' := by simp only [θ]; ring
      rw [harg]
    · exact hasDerivAt_const s' 0
  have hrss_fun :
      (fun s' ↦ iteratedDeriv 2 (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R)) s') =
        fun s' ↦ WithLp.toLp 2
          ![-(1 / R) * Real.cos (θ t s'), -(1 / R) * Real.sin (θ t s'), 0] := by
    funext s'
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hrss_hd s').deriv
  have hrsss_hd : HasDerivAt
      (fun s' ↦ iteratedDeriv 2 (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R)) s')
      (WithLp.toLp 2 ![(1 / R ^ 2) * Real.sin (θ t s), -(1 / R ^ 2) * Real.cos (θ t s), 0]) s := by
    rw [hrss_fun]
    refine hasDerivAt_vec3_of_coords ?_ ?_ ?_
    · have h0 : (fun u ↦ (WithLp.toLp 2
          ![-(1 / R) * Real.cos (θ t u), -(1 / R) * Real.sin (θ t u), 0] :
          EuclideanSpace ℝ (Fin 3)) 0) =
          fun u ↦ -(1 / R) * Real.cos ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u; simp only [Matrix.cons_val_zero]; congr 2; simp only [θ]; ring
      rw [h0]
      refine ((hasDerivAt_cos_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s).const_mul
        (-(1 / R))).congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s = θ t s := by simp only [θ]; ring
      rw [harg]; ring
    · have h1 : (fun u ↦ (WithLp.toLp 2
          ![-(1 / R) * Real.cos (θ t u), -(1 / R) * Real.sin (θ t u), 0] :
          EuclideanSpace ℝ (Fin 3)) 1) =
          fun u ↦ -(1 / R) * Real.sin ((φ₀ + β * (t / R ^ 2)) + (1 / R) * u) := by
        funext u
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; congr 2; simp only [θ]; ring
      rw [h1]
      refine ((hasDerivAt_sin_add_mul (φ₀ + β * (t / R ^ 2)) (1 / R) s).const_mul
        (-(1 / R))).congr_deriv ?_
      have harg : φ₀ + β * (t / R ^ 2) + (1 / R) * s = θ t s := by simp only [θ]; ring
      rw [harg]; ring
    · exact hasDerivAt_const s 0
  have hrsss_val :
      iteratedDeriv 3 (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R)) s =
        WithLp.toLp 2 ![(1 / R ^ 2) * Real.sin (θ t s), -(1 / R ^ 2) * Real.cos (θ t s), 0] := by
    rw [iteratedDeriv_succ]
    exact hrsss_hd.deriv
  have hrs_val := congrFun hrs_fun s
  have hrss_val := congrFun hrss_fun s
  have hnorm_sq :
      ‖iteratedDeriv 2 (fun u ↦ circularVortexRing q R φ₀ A β (t / R ^ 2) (u / R)) s‖ ^ 2 =
        1 / R ^ 2 := by
    rw [hrss_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    have htrig := Real.cos_sq_add_sin_sq (θ t s)
    calc
      (-(1 / R) * Real.cos (θ t s)) ^ 2 + (-(1 / R) * Real.sin (θ t s)) ^ 2 + 0 ^ 2
        = (1 / R ^ 2) * (Real.cos (θ t s) ^ 2 + Real.sin (θ t s) ^ 2) := by ring
      _ = 1 / R ^ 2 := by rw [htrig, mul_one]
  refine ⟨hrt_hd.differentiableAt, (hrs_hd s).differentiableAt, (hrss_hd s).differentiableAt,
    hrsss_hd.differentiableAt, ?_⟩
  rw [hrt, hnorm_sq, hrs_val, hrss_val, hrsss_val]
  ext i
  match i with
  | 0 =>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, one_div, Fin.isValue,
      Matrix.cons_val_zero, smul_add, PiLp.add_apply, PiLp.smul_apply, crossVec3_apply_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_neg, zero_mul, neg_zero, sub_self,
      smul_eq_mul, zero_add, β]
    field_simp [hR_ne]
    ring
  | 1 =>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, one_div, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_add, PiLp.add_apply, PiLp.smul_apply,
      crossVec3_apply_one, Matrix.cons_val, mul_neg, zero_mul, neg_zero, mul_zero, sub_self,
      smul_eq_mul, zero_add, β]
    field_simp [hR_ne]
    ring
  | 2 =>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, one_div, Fin.isValue,
      Matrix.cons_val, smul_add, PiLp.add_apply, PiLp.smul_apply, crossVec3_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, neg_neg, sub_neg_eq_add, smul_eq_mul,
      mul_zero, add_zero, β]
    have htrig := Real.sin_sq_add_cos_sq (θ t s)
    calc
      R * (A * (R ^ 2)⁻¹)
        = (A / R) * (Real.sin (θ t s) ^ 2 + Real.cos (θ t s) ^ 2) := by
          rw [htrig, mul_one]; field_simp [hR_ne]
      _ = _ := by field_simp [hR_ne]

/-- Unit-radius specialization (`R = 1`): `circularVortexRing q 1 φ₀ A (B / 2)` directly solves
`SolvesExtendedLIE A B`. -/
theorem circularVortexRing_unit_solves_extendedLIE (q : EuclideanSpace ℝ (Fin 3)) (φ₀ A B : ℝ) :
    SolvesExtendedLIE A B (circularVortexRing q 1 φ₀ A (B / 2)) := by
  have h := circularVortexRing_solves_extendedLIE q zero_lt_one φ₀ A B
  simpa [div_one, one_pow, mul_one] using h

/-- Radial increment variable `ΔR = √(R² - R₀²)` parametrizing circular rings of radius `R ≥ R₀`
relative to the microscopic cluster scale `R₀`. -/
def ringRadialIncrement (R R₀ : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 - R₀ ^ 2)

theorem ringRadialIncrement_def (R R₀ : ℝ) :
    ringRadialIncrement R R₀ = Real.sqrt (R ^ 2 - R₀ ^ 2) := by
  exact ringRadialIncrement.eq_def R R₀

/-- Ring azimuthal phase `φ(τ) = φ₀ + β τ`. -/
def ringPhase (φ₀ β τ : ℝ) : ℝ :=
  φ₀ + β * τ

theorem ringPhase_def (φ₀ β τ : ℝ) :
    ringPhase φ₀ β τ = φ₀ + β * τ := by
  exact ringPhase.eq_def φ₀ β τ

/-- Pythagorean identity `ΔR² + R₀² = R²` for `0 ≤ R₀ ≤ R`. -/
theorem ringRadialIncrement_sq_add {R R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R) :
    ringRadialIncrement R R₀ ^ 2 + R₀ ^ 2 = R ^ 2 := by
  have hnonneg : 0 ≤ R ^ 2 - R₀ ^ 2 := by nlinarith
  rw [ringRadialIncrement_def, Real.sq_sqrt hnonneg]
  ring

/-! ### 2. Transverse Perturbation and Complex Linearized Ring PDE -/

/-- Transverse tangent perturbation `j_p(τ, ξ) = j_ρ e_ρ(τ, ξ) + j_z e_z`. -/
def transversePerturbation (φ₀ β τ ξ jρ jz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  jρ • circularRingRadial φ₀ β τ ξ + jz • circularRingBinormal

theorem transversePerturbation_def (φ₀ β τ ξ jρ jz : ℝ) :
    transversePerturbation φ₀ β τ ξ jρ jz =
      jρ • circularRingRadial φ₀ β τ ξ + jz • circularRingBinormal := by
  exact transversePerturbation.eq_def φ₀ β τ ξ jρ jz

/-- Orthogonality `j_p(τ, ξ) · j₀(τ, ξ) = 0` of any transverse perturbation to the unperturbed
circular ring tangent vector. -/
theorem inner_transversePerturbation_tangent (φ₀ β τ ξ jρ jz : ℝ) :
    ⟪transversePerturbation φ₀ β τ ξ jρ jz, circularRingTangent φ₀ β τ ξ⟫ = 0 := by
  rw [transversePerturbation_def, inner_add_left, inner_smul_left, inner_smul_left,
    inner_circularRingRadial_tangent, real_inner_comm, inner_circularRingTangent_binormal]
  simp

/-- Complex-valued transverse perturbation field `𝔍(τ, ξ) = j_ρ(τ, ξ) + i j_z(τ, ξ)`. -/
def complexPerturbationField (jρ jz : ℝ → ℝ → ℝ) (τ ξ : ℝ) : ℂ :=
  (jρ τ ξ : ℂ) + Complex.I * (jz τ ξ : ℂ)

theorem complexPerturbationField_def (jρ jz : ℝ → ℝ → ℝ) (τ ξ : ℝ) :
    complexPerturbationField jρ jz τ ξ = (jρ τ ξ : ℂ) + Complex.I * (jz τ ξ : ℂ) := by
  exact complexPerturbationField.eq_def jρ jz τ ξ

/-- Linearized evolution equation for small transverse perturbations of a circular vortex filament
under the local induction equation (`A = 1`):
`∂_τ 𝔍 = -i ∂_ξ² 𝔍 - (i / 2)(𝔍 - conj 𝔍)`. -/
def SolvesLinearizedRingEq (J : ℝ → ℝ → ℂ) : Prop :=
  ∀ τ ξ : ℝ,
    DifferentiableAt ℝ (fun τ' ↦ J τ' ξ) τ ∧
    DifferentiableAt ℝ (fun ξ' ↦ J τ ξ') ξ ∧
    DifferentiableAt ℝ (deriv (fun ξ' ↦ J τ ξ')) ξ ∧
    deriv (fun τ' ↦ J τ' ξ) τ =
      -Complex.I * iteratedDeriv 2 (fun ξ' ↦ J τ ξ') ξ -
        (Complex.I / 2) * (J τ ξ - starRingEnd ℂ (J τ ξ))

theorem solvesLinearizedRingEq_def (J : ℝ → ℝ → ℂ) :
    SolvesLinearizedRingEq J =
      (∀ τ ξ : ℝ,
        DifferentiableAt ℝ (fun τ' ↦ J τ' ξ) τ ∧
        DifferentiableAt ℝ (fun ξ' ↦ J τ ξ') ξ ∧
        DifferentiableAt ℝ (deriv (fun ξ' ↦ J τ ξ')) ξ ∧
        deriv (fun τ' ↦ J τ' ξ) τ =
          -Complex.I * iteratedDeriv 2 (fun ξ' ↦ J τ ξ') ξ -
            (Complex.I / 2) * (J τ ξ - starRingEnd ℂ (J τ ξ))) := by
  exact SolvesLinearizedRingEq.eq_def J

/-! ### 3. Normal-Mode Dispersion and Coupled-Mode Solution -/

/-- Normal-mode oscillation frequency `ω_n = n √(n² - 1)` for mode index `n : ℤ`. -/
def ringModeFrequency (n : ℤ) : ℝ :=
  (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1)

theorem ringModeFrequency_def (n : ℤ) :
    ringModeFrequency n = (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1) := by
  exact ringModeFrequency.eq_def n

/-- Conjugate mode-coupling factor `c_n = 2 [n √(n² - 1) - n² + 1/2]` relating `conj 𝔍_{-n}` to
`𝔍_n` in the coupled normal-mode expansion. -/
def ringModeCouplingCoeff (n : ℤ) : ℝ :=
  2 * (ringModeFrequency n - (n : ℝ) ^ 2 + 1 / 2)

theorem ringModeCouplingCoeff_def (n : ℤ) :
    ringModeCouplingCoeff n = 2 * (ringModeFrequency n - (n : ℝ) ^ 2 + 1 / 2) := by
  exact ringModeCouplingCoeff.eq_def n

/-- Exact coupled `(n, -n)` normal-mode solution of the linearized circular vortex ring equation
with mode amplitude `jn : ℂ` (or `c_n jn` for conjugate-free real-amplitude modes):
`𝔍(τ, ξ) = jn exp(i (n ξ + ω_n τ)) + c_n conj jn exp(-i (n ξ + ω_n τ))`. -/
def ringCoupledNormalMode (n : ℤ) (jn : ℂ) (τ ξ : ℝ) : ℂ :=
  jn * Complex.exp (Complex.I * ((n : ℂ) * (ξ : ℂ) + (ringModeFrequency n : ℂ) * (τ : ℂ))) +
    (ringModeCouplingCoeff n : ℂ) * starRingEnd ℂ jn *
      Complex.exp (Complex.I * (-((n : ℂ) * (ξ : ℂ) + (ringModeFrequency n : ℂ) * (τ : ℂ))))

theorem ringCoupledNormalMode_def (n : ℤ) (jn : ℂ) (τ ξ : ℝ) :
    ringCoupledNormalMode n jn τ ξ =
      jn * Complex.exp (Complex.I * ((n : ℂ) * (ξ : ℂ) + (ringModeFrequency n : ℂ) * (τ : ℂ))) +
        (ringModeCouplingCoeff n : ℂ) * starRingEnd ℂ jn *
          Complex.exp
            (Complex.I * (-((n : ℂ) * (ξ : ℂ) + (ringModeFrequency n : ℂ) * (τ : ℂ)))) := by
  exact ringCoupledNormalMode.eq_def n jn τ ξ

private theorem one_le_sq_real_of_one_le_abs {n : ℤ} (hn : 1 ≤ |n|) :
    (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  nlinarith [sq_abs (n : ℝ)]

/-- Dispersion identities `ω_n² = n² (n² - 1)` and `(n² - 1/2)² - ω_n² = 1/4` for `1 ≤ |n|`. -/
theorem ringModeFrequency_sq {n : ℤ} (hn : 1 ≤ |n|) :
    ringModeFrequency n ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) ∧
      ((n : ℝ) ^ 2 - 1 / 2) ^ 2 - ringModeFrequency n ^ 2 = 1 / 4 := by
  have h1 : 0 ≤ (n : ℝ) ^ 2 - 1 := sub_nonneg.mpr (one_le_sq_real_of_one_le_abs hn)
  have hsq : ringModeFrequency n ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
    rw [ringModeFrequency_def, mul_pow, Real.sq_sqrt h1]
  refine ⟨hsq, ?_⟩
  rw [hsq]
  ring

/-- Odd parity `ω_{-n} = -ω_n` of the normal-mode frequency. -/
theorem ringModeFrequency_neg (n : ℤ) :
    ringModeFrequency (-n) = -ringModeFrequency n := by
  simp [ringModeFrequency_def]

/-- Involutivity `c_{-n} c_n = 1` of the conjugate mode-coupling factor for `1 ≤ |n|`, ensuring
consistency of `conj 𝔍_{-n} = c_n 𝔍_n` under `n ↦ -n` and complex conjugation. -/
theorem ringModeCouplingCoeff_involution {n : ℤ} (hn : 1 ≤ |n|) :
    ringModeCouplingCoeff (-n) * ringModeCouplingCoeff n = 1 := by
  have hdisp := (ringModeFrequency_sq hn).2
  rw [ringModeCouplingCoeff_def, ringModeCouplingCoeff_def, ringModeFrequency_neg, Int.cast_neg,
    neg_sq]
  linarith [show 2 * (-ringModeFrequency n - (n : ℝ) ^ 2 + 1 / 2) *
      (2 * (ringModeFrequency n - (n : ℝ) ^ 2 + 1 / 2)) =
      4 * (((n : ℝ) ^ 2 - 1 / 2) ^ 2 - ringModeFrequency n ^ 2) by ring]

private theorem hasDerivAt_exp_I_add_mul (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (((a + b * u : ℝ) : ℂ))))
      (Complex.I * (b : ℂ) * Complex.exp (Complex.I * (((a + b * x : ℝ) : ℂ)))) x := by
  have harg : HasDerivAt (fun u : ℝ ↦ Complex.I * (((a + b * u : ℝ) : ℂ)))
      (Complex.I * (b : ℂ)) x :=
    (((hasDerivAt_const_add_mul a b x).ofReal_comp).const_mul Complex.I).congr_deriv (by ring)
  exact ((Complex.hasDerivAt_exp _).comp x harg).congr_deriv (by ring)

private theorem hasDerivAt_exp_neg_I_add_mul (a b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (-(((a + b * u : ℝ) : ℂ)))))
      (-Complex.I * (b : ℂ) * Complex.exp (Complex.I * (-(((a + b * x : ℝ) : ℂ))))) x := by
  have harg : HasDerivAt (fun u : ℝ ↦ Complex.I * (-(((a + b * u : ℝ) : ℂ))))
      (-Complex.I * (b : ℂ)) x :=
    ((((hasDerivAt_const_add_mul a b x).ofReal_comp).neg).const_mul Complex.I).congr_deriv
      (by ring)
  exact ((Complex.hasDerivAt_exp _).comp x harg).congr_deriv (by ring)

/-- Normal-mode verification theorem: for every integer mode `n : ℤ` with `1 ≤ |n|` and every
complex amplitude `jn : ℂ`, `ringCoupledNormalMode n jn` solves `SolvesLinearizedRingEq`. -/
theorem ringCoupledNormalMode_solves_linearizedRingEq {n : ℤ} (hn : 1 ≤ |n|) (jn : ℂ) :
    SolvesLinearizedRingEq (ringCoupledNormalMode n jn) := by
  rw [solvesLinearizedRingEq_def]
  intro τ ξ
  let ω : ℝ := ringModeFrequency n
  let c : ℝ := ringModeCouplingCoeff n
  let θ : ℝ → ℝ → ℝ := fun τ' ξ' ↦ (n : ℝ) * ξ' + ω * τ'
  let Ep : ℝ → ℝ → ℂ := fun τ' ξ' ↦ Complex.exp (Complex.I * (θ τ' ξ' : ℂ))
  let Em : ℝ → ℝ → ℂ := fun τ' ξ' ↦ Complex.exp (Complex.I * (-(θ τ' ξ' : ℂ)))
  have hmode_eq : ∀ τ' ξ',
      ringCoupledNormalMode n jn τ' ξ' = jn * Ep τ' ξ' + (c : ℂ) * starRingEnd ℂ jn * Em τ' ξ' := by
    intro τ' ξ'
    simp [ringCoupledNormalMode_def, Ep, Em, θ, ω, c]
  have hEp_t : ∀ τ' ξ', HasDerivAt (fun u ↦ Ep u ξ') (Complex.I * (ω : ℂ) * Ep τ' ξ') τ' :=
    fun τ' ξ' ↦ hasDerivAt_exp_I_add_mul ((n : ℝ) * ξ') ω τ'
  have hEm_t : ∀ τ' ξ', HasDerivAt (fun u ↦ Em u ξ') (-Complex.I * (ω : ℂ) * Em τ' ξ') τ' :=
    fun τ' ξ' ↦ hasDerivAt_exp_neg_I_add_mul ((n : ℝ) * ξ') ω τ'
  have hEp_s : ∀ τ' ξ', HasDerivAt (fun u ↦ Ep τ' u) (Complex.I * (n : ℂ) * Ep τ' ξ') ξ' := by
    intro τ' ξ'
    have hfun : (fun u ↦ Ep τ' u) =
        fun u ↦ Complex.exp (Complex.I * (((ω * τ' + (n : ℝ) * u : ℝ) : ℂ))) := by
      funext u; simp only [Ep, θ]; congr 3; ring
    have harg : (Complex.I * ((n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((ω * τ' + (n : ℝ) * ξ' : ℝ) : ℂ)))) =
        Complex.I * (n : ℂ) * Ep τ' ξ' := by
      simp only [Ep, θ, Complex.ofReal_intCast]; congr 3; ring
    rw [hfun, ← harg]
    exact hasDerivAt_exp_I_add_mul (ω * τ') (n : ℝ) ξ'
  have hEm_s : ∀ τ' ξ', HasDerivAt (fun u ↦ Em τ' u) (-Complex.I * (n : ℂ) * Em τ' ξ') ξ' := by
    intro τ' ξ'
    have hfun : (fun u ↦ Em τ' u) =
        fun u ↦ Complex.exp (Complex.I * (-(((ω * τ' + (n : ℝ) * u : ℝ) : ℂ)))) := by
      funext u; simp only [Em, θ]; congr 4; ring
    have harg : (-Complex.I * ((n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-(((ω * τ' + (n : ℝ) * ξ' : ℝ) : ℂ))))) =
        -Complex.I * (n : ℂ) * Em τ' ξ' := by
      simp only [Em, θ, Complex.ofReal_intCast]; congr 4; ring
    rw [hfun, ← harg]
    exact hasDerivAt_exp_neg_I_add_mul (ω * τ') (n : ℝ) ξ'
  have hlhs_hd : HasDerivAt (fun τ' ↦ ringCoupledNormalMode n jn τ' ξ)
      (jn * (Complex.I * (ω : ℂ) * Ep τ ξ) +
        (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (ω : ℂ) * Em τ ξ)) τ := by
    have hfun : (fun τ' ↦ ringCoupledNormalMode n jn τ' ξ) =
        fun τ' ↦ jn * Ep τ' ξ + (c : ℂ) * starRingEnd ℂ jn * Em τ' ξ :=
      funext fun τ' ↦ hmode_eq τ' ξ
    rw [hfun]
    exact ((hEp_t τ ξ).const_mul jn).add ((hEm_t τ ξ).const_mul ((c : ℂ) * starRingEnd ℂ jn))
  have hlhs :
      deriv (fun τ' ↦ ringCoupledNormalMode n jn τ' ξ) τ =
        jn * (Complex.I * (ω : ℂ) * Ep τ ξ) +
          (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (ω : ℂ) * Em τ ξ) := hlhs_hd.deriv
  have hderiv1_hd : ∀ ξ', HasDerivAt (fun u ↦ ringCoupledNormalMode n jn τ u)
      (jn * (Complex.I * (n : ℂ) * Ep τ ξ') +
        (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (n : ℂ) * Em τ ξ')) ξ' := by
    intro ξ'
    have hfun : (fun u ↦ ringCoupledNormalMode n jn τ u) =
        fun u ↦ jn * Ep τ u + (c : ℂ) * starRingEnd ℂ jn * Em τ u :=
      funext fun u ↦ hmode_eq τ u
    rw [hfun]
    exact ((hEp_s τ ξ').const_mul jn).add ((hEm_s τ ξ').const_mul ((c : ℂ) * starRingEnd ℂ jn))
  have hderiv1 :
      (fun ξ' ↦ deriv (fun u ↦ ringCoupledNormalMode n jn τ u) ξ') =
        fun ξ' ↦
          jn * (Complex.I * (n : ℂ) * Ep τ ξ') +
            (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (n : ℂ) * Em τ ξ') :=
    funext fun ξ' ↦ (hderiv1_hd ξ').deriv
  have hrhs2_hd : HasDerivAt
      (fun ξ' ↦ deriv (fun u ↦ ringCoupledNormalMode n jn τ u) ξ')
      (jn * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * Ep τ ξ)) +
        (c : ℂ) * starRingEnd ℂ jn *
          (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ) * Em τ ξ))) ξ := by
    rw [hderiv1]
    exact ((hEp_s τ ξ).const_mul (Complex.I * (n : ℂ))).const_mul jn |>.add
      (((hEm_s τ ξ).const_mul (-Complex.I * (n : ℂ))).const_mul
        ((c : ℂ) * starRingEnd ℂ jn))
  have hrhs2 :
      iteratedDeriv 2 (fun ξ' ↦ ringCoupledNormalMode n jn τ ξ') ξ =
        jn * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * Ep τ ξ)) +
          (c : ℂ) * starRingEnd ℂ jn *
            (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ) * Em τ ξ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hrhs2_hd.deriv
  have hconj_Ep : starRingEnd ℂ (Ep τ ξ) = Em τ ξ := by
    simp only [Ep, Em, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hconj_Em : starRingEnd ℂ (Em τ ξ) = Ep τ ξ := by
    simp only [Ep, Em, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hconj_mode :
      starRingEnd ℂ (ringCoupledNormalMode n jn τ ξ) =
        starRingEnd ℂ jn * Em τ ξ + (c : ℂ) * jn * Ep τ ξ := by
    rw [hmode_eq]
    simp only [map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, hconj_Ep, hconj_Em]
  have hdisp := (ringModeFrequency_sq hn).2
  have hc_rel : (c : ℂ) = 2 * ((ω : ℂ) - (n : ℂ) ^ 2 + 1 / 2) := by
    have hr : c = 2 * (ω - (n : ℝ) ^ 2 + 1 / 2) := ringModeCouplingCoeff_def n
    have hcr := congrArg Complex.ofReal hr
    simpa [ω, c] using hcr
  have hdisp_c : ((n : ℂ) ^ 2 - 1 / 2) ^ 2 - (ω : ℂ) ^ 2 = 1 / 4 := by
    have hcr := congrArg Complex.ofReal hdisp
    simpa [ω] using hcr
  refine ⟨hlhs_hd.differentiableAt, (hderiv1_hd ξ).differentiableAt, hrhs2_hd.differentiableAt, ?_⟩
  rw [hlhs, hrhs2, hconj_mode, hmode_eq]
  have hcoeff_p :
      Complex.I * (ω : ℂ) =
        -Complex.I * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ))) -
          (Complex.I / 2) * (1 - (c : ℂ)) := by
    rw [hc_rel]
    linear_combination (Complex.I * (n : ℂ) ^ 2) * Complex.I_sq
  have hII : Complex.I * Complex.I = -1 := by
    rw [← sq, Complex.I_sq]
  have hcoeff_m :
      (c : ℂ) * (-Complex.I * (ω : ℂ)) =
        -Complex.I * ((c : ℂ) * (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ)))) -
          (Complex.I / 2) * ((c : ℂ) - 1) := by
    have hneg : (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ))) = -(n : ℂ) ^ 2 := by
      calc
        -Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ))
          = (Complex.I * Complex.I) * (n : ℂ) ^ 2 := by ring
        _ = -(n : ℂ) ^ 2 := by rw [hII]; ring
    rw [hneg, hc_rel]
    linear_combination (2 * Complex.I) * hdisp_c
  calc
    jn * (Complex.I * (ω : ℂ) * Ep τ ξ) +
        (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (ω : ℂ) * Em τ ξ)
      = (Complex.I * (ω : ℂ)) * (jn * Ep τ ξ) +
          ((c : ℂ) * (-Complex.I * (ω : ℂ))) * (starRingEnd ℂ jn * Em τ ξ) := by ring
    _ = (-Complex.I * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ))) -
          (Complex.I / 2) * (1 - (c : ℂ))) * (jn * Ep τ ξ) +
        (-Complex.I * ((c : ℂ) * (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ)))) -
          (Complex.I / 2) * ((c : ℂ) - 1)) * (starRingEnd ℂ jn * Em τ ξ) := by
        rw [hcoeff_p, hcoeff_m]
    _ = -Complex.I *
          (jn * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * Ep τ ξ)) +
            (c : ℂ) * starRingEnd ℂ jn * (-Complex.I * (n : ℂ) * (-Complex.I * (n : ℂ) * Em τ ξ))) -
        (Complex.I / 2) *
          (jn * Ep τ ξ + (c : ℂ) * starRingEnd ℂ jn * Em τ ξ -
            (starRingEnd ℂ jn * Em τ ξ + (c : ℂ) * jn * Ep τ ξ)) := by ring

/-! ### 4. Linearized Hamiltonian and Canonical Complex Poisson Bracket -/

/-- Linearized Hamiltonian `H₀(p; 𝔧) = ‖p‖² / (2 m₀) + ℰ₀ ∑_{n=2}^K |𝔧_{-n}|² n √(n² - 1)`. -/
def linearizedRingHamiltonian (m₀ E₀ : ℝ) (K : ℕ) (p : EuclideanSpace ℝ (Fin 3))
    (j_neg : ℕ → ℂ) : ℝ :=
  ‖p‖ ^ 2 / (2 * m₀) +
    E₀ * ∑ n ∈ Finset.Icc 2 K, Complex.normSq (j_neg n) * ringModeFrequency (n : ℤ)

theorem linearizedRingHamiltonian_def (m₀ E₀ : ℝ) (K : ℕ) (p : EuclideanSpace ℝ (Fin 3))
    (j_neg : ℕ → ℂ) :
    linearizedRingHamiltonian m₀ E₀ K p j_neg =
      ‖p‖ ^ 2 / (2 * m₀) +
        E₀ * ∑ n ∈ Finset.Icc 2 K, Complex.normSq (j_neg n) * ringModeFrequency (n : ℤ) := by
  exact linearizedRingHamiltonian.eq_def m₀ E₀ K p j_neg

/-- Directional derivative of `linearizedRingHamiltonian` along a single complex mode variation
`j_neg + t * δ_m v`, identifying its Wirtinger derivatives `∂H₀/∂𝔧_{-m}` and
`∂H₀/∂\overline{𝔧_{-m}}` for every `m ∈ Finset.Icc 1 K` (including `m = 1` where `ω_1 = 0`). -/
theorem linearizedRingHamiltonian_hasDerivAt_mode (m₀ E₀ : ℝ) {K m : ℕ}
    (hm : m ∈ Finset.Icc 1 K) (p : EuclideanSpace ℝ (Fin 3)) (j_neg : ℕ → ℂ) (v : ℂ) :
    let dHj : ℂ := (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * starRingEnd ℂ (j_neg m)
    let dHjBar : ℂ := (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m
    HasDerivAt
      (fun t : ℝ ↦
        linearizedRingHamiltonian m₀ E₀ K p
          (fun k ↦ j_neg k + if k = m then (t : ℂ) * v else 0))
      ((v * dHj + starRingEnd ℂ v * dHjBar).re) 0 := by
  dsimp only
  have hfreq1 : ringModeFrequency (1 : ℤ) = 0 := by simp [ringModeFrequency]
  have hdiff_id : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hdiff_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have hquad : ∀ t : ℝ,
      Complex.normSq (j_neg m + (t : ℂ) * v) =
        Complex.normSq (j_neg m) +
          2 * (v * starRingEnd ℂ (j_neg m)).re * t +
          Complex.normSq v * t ^ 2 := by
    intro t
    have hre : (j_neg m * starRingEnd ℂ ((t : ℂ) * v)).re =
        t * (v * starRingEnd ℂ (j_neg m)).re := by
      simp only [map_mul, Complex.conj_ofReal]
      have hcomm : j_neg m * ((t : ℂ) * starRingEnd ℂ v) =
          (t : ℂ) * starRingEnd ℂ (v * starRingEnd ℂ (j_neg m)) := by
        simp only [map_mul, starRingEnd_self_apply]; ring
      rw [hcomm, Complex.re_ofReal_mul, Complex.conj_re]
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal]
    linarith
  have hre_id :
      (v * ((E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * starRingEnd ℂ (j_neg m)) +
        starRingEnd ℂ v * ((E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m)).re =
        E₀ * ringModeFrequency (m : ℤ) * (2 * (v * starRingEnd ℂ (j_neg m)).re) := by
    have h1 :
        v * ((E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * starRingEnd ℂ (j_neg m)) =
          ((E₀ * ringModeFrequency (m : ℤ) : ℝ) : ℂ) * (v * starRingEnd ℂ (j_neg m)) := by
      push_cast; ring
    have h2 :
        starRingEnd ℂ v * ((E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m) =
          ((E₀ * ringModeFrequency (m : ℤ) : ℝ) : ℂ) *
            starRingEnd ℂ (v * starRingEnd ℂ (j_neg m)) := by
      simp only [map_mul, starRingEnd_self_apply]; push_cast; ring
    rw [Complex.add_re, h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  by_cases hm2 : m ∈ Finset.Icc 2 K
  · have hsum_eq : ∀ t : ℝ,
        linearizedRingHamiltonian m₀ E₀ K p
          (fun k ↦ j_neg k + if k = m then (t : ℂ) * v else 0) =
          ‖p‖ ^ 2 / (2 * m₀) +
            E₀ * ((∑ k ∈ (Finset.Icc 2 K).erase m,
                Complex.normSq (j_neg k) * ringModeFrequency (k : ℤ)) +
              (Complex.normSq (j_neg m) +
                2 * (v * starRingEnd ℂ (j_neg m)).re * t +
                Complex.normSq v * t ^ 2) * ringModeFrequency (m : ℤ)) := by
      intro t
      rw [linearizedRingHamiltonian_def, ← Finset.add_sum_erase _ _ hm2]
      have hfilt :
          (∑ k ∈ (Finset.Icc 2 K).erase m,
            Complex.normSq (j_neg k + if k = m then (t : ℂ) * v else 0) *
              ringModeFrequency (k : ℤ)) =
            ∑ k ∈ (Finset.Icc 2 K).erase m,
              Complex.normSq (j_neg k) * ringModeFrequency (k : ℤ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≠ m := Finset.ne_of_mem_erase hk
        simp [hkm]
      rw [hfilt]
      simp only [↓reduceIte, hquad t]
      ring
    simp_rw [hsum_eq]
    have hd_q : HasDerivAt
        (fun t : ℝ ↦
          Complex.normSq (j_neg m) + 2 * (v * starRingEnd ℂ (j_neg m)).re * t +
            Complex.normSq v * t ^ 2)
        (2 * (v * starRingEnd ℂ (j_neg m)).re) 0 := by
      have hd1 := (hasDerivAt_const (0 : ℝ) (Complex.normSq (j_neg m))).add
        (hdiff_id.const_mul (2 * (v * starRingEnd ℂ (j_neg m)).re))
      have hd2 := hd1.add (hdiff_sq.const_mul (Complex.normSq v))
      exact hd2.congr_deriv (by simp)
    have hd_full :=
      ((hasDerivAt_const (0 : ℝ) (‖p‖ ^ 2 / (2 * m₀))).add
        (((hasDerivAt_const (0 : ℝ)
          (∑ k ∈ (Finset.Icc 2 K).erase m,
            Complex.normSq (j_neg k) * ringModeFrequency (k : ℤ))).add
          (hd_q.mul_const (ringModeFrequency (m : ℤ)))).const_mul E₀))
    refine hd_full.congr_deriv ?_
    rw [hre_id]
    ring
  · have hm1 : m = 1 := by
      rcases Finset.mem_Icc.mp hm with ⟨h1, hK⟩
      by_contra hne
      exact hm2 (Finset.mem_Icc.mpr ⟨by omega, hK⟩)
    subst hm1
    have hconst : ∀ t : ℝ,
        linearizedRingHamiltonian m₀ E₀ K p
          (fun k ↦ j_neg k + if k = 1 then (t : ℂ) * v else 0) =
          linearizedRingHamiltonian m₀ E₀ K p j_neg := by
      intro t
      rw [linearizedRingHamiltonian_def, linearizedRingHamiltonian_def]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k ≠ 1 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      simp [hk1]
    simp_rw [hconst]
    simp only [Nat.cast_one, hfreq1, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      Complex.zero_re]
    exact hasDerivAt_const (0 : ℝ) (linearizedRingHamiltonian m₀ E₀ K p j_neg)

/-- Canonical complex Poisson bracket `{F, G} = (i / (m₀ R₀ v₀)) ∑_{n=1}^K (∂F/∂𝔧_{-n} ·
∂G/∂\overline{𝔧_{-n}} - ∂F/∂\overline{𝔧_{-n}} · ∂G/∂𝔧_{-n})` induced by
`{𝔧_m, \overline{𝔧_n}} = (i / (m₀ R₀ v₀)) δ_{mn}` for `m, n = -1, -2, ...`. -/
def linearizedComplexPoissonBracket (m₀ R₀ v₀ : ℝ) (K : ℕ)
    (dFj dFjBar dGj dGjBar : ℕ → ℂ) : ℂ :=
  (Complex.I / ((m₀ * R₀ * v₀ : ℝ) : ℂ)) *
    ∑ n ∈ Finset.Icc 1 K, (dFj n * dGjBar n - dFjBar n * dGj n)

theorem linearizedComplexPoissonBracket_def (m₀ R₀ v₀ : ℝ) (K : ℕ)
    (dFj dFjBar dGj dGjBar : ℕ → ℂ) :
    linearizedComplexPoissonBracket m₀ R₀ v₀ K dFj dFjBar dGj dGjBar =
      (Complex.I / ((m₀ * R₀ * v₀ : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 K, (dFj n * dGjBar n - dFjBar n * dGj n) := by
  exact linearizedComplexPoissonBracket.eq_def m₀ R₀ v₀ K dFj dFjBar dGj dGjBar

/-- Canonical mode-evolution theorem: for any mode `n ∈ Finset.Icc 1 K` and positive
dimensional constants `m₀, ϱ₀, v₀ > 0` with `R₀ = scaleRadius m₀ ϱ₀`, `t₀ = scaleTime m₀ ϱ₀ v₀`,
and `E₀ = scaleEnergy m₀ v₀`, substituting the full Wirtinger gradients of
`linearizedRingHamiltonian` (verified by `linearizedRingHamiltonian_hasDerivAt_mode`) and
`𝔧_{-n}` into `linearizedComplexPoissonBracket` yields `{H₀, 𝔧_{-n}} = -(i / t₀) ω_n 𝔧_{-n}`
(equivalently `{𝔧_{-n}, H₀} = (i / t₀) ω_n 𝔧_{-n}`, generating `𝔧_{-n}(τ) = 𝔧_{-n} exp(i ω_n τ)`
under `t = t₀ τ`). -/
theorem linearizedHamiltonian_mode_flow {m₀ ϱ₀ v₀ : ℝ}
    (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀)
    {K n : ℕ} (hn : n ∈ Finset.Icc 1 K) (j_neg : ℕ → ℂ) :
    let R₀ : ℝ := scaleRadius m₀ ϱ₀
    let t₀ : ℝ := scaleTime m₀ ϱ₀ v₀
    let E₀ : ℝ := scaleEnergy m₀ v₀
    let dHj : ℕ → ℂ := fun m ↦
      (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * starRingEnd ℂ (j_neg m)
    let dHjBar : ℕ → ℂ := fun m ↦
      (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m
    let djm : ℕ → ℂ := fun m ↦ if m = n then 1 else 0
    let djmBar : ℕ → ℂ := fun _ ↦ 0
    linearizedComplexPoissonBracket m₀ R₀ v₀ K dHj dHjBar djm djmBar =
      -(Complex.I / (t₀ : ℂ)) * (ringModeFrequency (n : ℤ) : ℂ) * j_neg n := by
  dsimp only
  rw [linearizedComplexPoissonBracket_def]
  have hsum :
      (∑ m ∈ Finset.Icc 1 K,
        (((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) *
            starRingEnd ℂ (j_neg m)) * 0 -
          ((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m) *
            (if m = n then (1 : ℂ) else 0))) =
        -((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (n : ℤ) : ℂ) * j_neg n) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [hmn]
    · intro hnot
      exact False.elim (hnot hn)
  rw [hsum]
  have hscale :
      (scaleEnergy m₀ v₀ : ℂ) / ((m₀ * scaleRadius m₀ ϱ₀ * v₀ : ℝ) : ℂ) =
        1 / (scaleTime m₀ ϱ₀ v₀ : ℂ) := by
    have hr := scaleEnergy_div_action hm hϱ hv
    exact_mod_cast hr
  calc
    (Complex.I / ((m₀ * scaleRadius m₀ ϱ₀ * v₀ : ℝ) : ℂ)) *
        -((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (n : ℤ) : ℂ) * j_neg n)
      = -Complex.I * ((scaleEnergy m₀ v₀ : ℂ) / ((m₀ * scaleRadius m₀ ϱ₀ * v₀ : ℝ) : ℂ)) *
          (ringModeFrequency (n : ℤ) : ℂ) * j_neg n := by ring
    _ = -Complex.I * (1 / (scaleTime m₀ ϱ₀ v₀ : ℂ)) *
          (ringModeFrequency (n : ℤ) : ℂ) * j_neg n := by rw [hscale]
    _ = -(Complex.I / (scaleTime m₀ ϱ₀ v₀ : ℂ)) *
          (ringModeFrequency (n : ℤ) : ℂ) * j_neg n := by ring

/-- Antisymmetric coordinate-first bracket `{𝔧_{-n}, H₀} = (i / t₀) ω_n 𝔧_{-n}`, matching
`∂_t 𝔧_{-n}(t / t₀)` for `𝔧_{-n}(τ) = 𝔧_{-n} exp(i ω_n τ)`. -/
theorem linearizedHamiltonian_coord_bracket {m₀ ϱ₀ v₀ : ℝ}
    (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀)
    {K n : ℕ} (hn : n ∈ Finset.Icc 1 K) (j_neg : ℕ → ℂ) :
    let R₀ : ℝ := scaleRadius m₀ ϱ₀
    let t₀ : ℝ := scaleTime m₀ ϱ₀ v₀
    let E₀ : ℝ := scaleEnergy m₀ v₀
    let dHj : ℕ → ℂ := fun m ↦
      (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * starRingEnd ℂ (j_neg m)
    let dHjBar : ℕ → ℂ := fun m ↦
      (E₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m
    let djm : ℕ → ℂ := fun m ↦ if m = n then 1 else 0
    let djmBar : ℕ → ℂ := fun _ ↦ 0
    linearizedComplexPoissonBracket m₀ R₀ v₀ K djm djmBar dHj dHjBar =
      (Complex.I / (t₀ : ℂ)) * (ringModeFrequency (n : ℤ) : ℂ) * j_neg n := by
  dsimp only
  have hflow := linearizedHamiltonian_mode_flow hm hϱ hv hn j_neg
  dsimp only at hflow
  rw [linearizedComplexPoissonBracket_def] at hflow ⊢
  have hanti :
      (∑ m ∈ Finset.Icc 1 K,
        ((if m = n then (1 : ℂ) else 0) *
            ((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m) -
          0 *
            ((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) *
              starRingEnd ℂ (j_neg m)))) =
        -∑ m ∈ Finset.Icc 1 K,
          (((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) *
              starRingEnd ℂ (j_neg m)) * 0 -
            ((scaleEnergy m₀ v₀ : ℂ) * (ringModeFrequency (m : ℤ) : ℂ) * j_neg m) *
              (if m = n then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hanti, mul_neg, hflow]
  ring

end Papers.arxiv_2406_01325

end
