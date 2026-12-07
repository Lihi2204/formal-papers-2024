module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_07954.SemiInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservative Semi-Inverse Extensions, Non-Unique Moduli, Stream Potentials, and Weighted Fields

This module formalizes in Lean under standard Lean axioms the analytical extensions of the
semi-inverse method and displacement representations in Section 8 of Gimperlein, Grinfeld, Knops,
and Slemrod (`arXiv:2409.07954v2`): conservative potential displacement fields and the general
semi-inverse equilibrium theorem, distinct families of nonhomogeneous Lamé moduli sharing the same
singular displacement at the origin, the planar stream-function / Helmholtz representation and
logarithmic point-defect homogeneous Navier solution, and scalar-weighted circle tangent fields.

## Main declarations

* `Papers.arxiv_2409_07954.isConservativeField`,
  `Papers.arxiv_2409_07954.inverseLameMu`, `Papers.arxiv_2409_07954.inverseLameLambda`,
  `Papers.arxiv_2409_07954.general_semiInverse_equilibrium`,
  `Papers.arxiv_2409_07954.conservative_semiInverse_equilibrium`:
  conservative planar vector fields `u = ∇Φ`, irrotationality `u_{1,2} = u_{2,1}` and Hessian strain
  representation `e_{αβ} = Φ_{,αβ}`, inverse Hooke Lamé parameter formulas, and the general
  semi-inverse theorem proving `C^1` smoothness of `(λ, μ)`, Hooke's law, zero-body-force
  equilibrium, and the inhomogeneous Navier equations from the Airy compatibility PDE.
* `Papers.arxiv_2409_07954.semiInverse_distinct_parameters_and_stresses`,
  `Papers.arxiv_2409_07954.semiInverse_distinct_solutions_omegaDomain`:
  pointwise distinctness of `(semiInverseLambda k, semiInverseMu k)` and
  `airyStress (realAiryChi k)` across `k₁ ≠ k₂` on `omegaDomain R`, while realizing the exact same
  `adDisplacement` and its circle-dependent origin limits `(0, c)`.
* `Papers.arxiv_2409_07954.streamDisplacement`, `Papers.arxiv_2409_07954.planarHelmholtz`,
  `Papers.arxiv_2409_07954.logPotential`,
  `Papers.arxiv_2409_07954.streamDisplacement_logPotential_equil`:
  isochoric stream-function vector fields `(ϖ ∂₂ ψ, -ϖ ∂₁ ψ)`, planar Helmholtz representation,
  recoveries of `unitTangent` and `circleDisplacement`, and the logarithmic point-defect field
  (`ϖ = 2`, `log(x₁² + x₂²)`) solving the homogeneous isotropic Navier equations on `{0}ᶜ`.
* `Papers.arxiv_2409_07954.weightedCircleDisplacement`,
  `Papers.arxiv_2409_07954.weightedAdDisplacement`:
  scalar-weighted tangent displacement fields `(w(x) x₂, w(x) (c - x₁))` and `w(x) • adDisplacement`
  agreeing on every punctured circle `circleSet c \ {(0, 0)}` and reducing at `w = 1` to
  `circleDisplacement` and `adDisplacement`.

## Source correspondence

* Section 8 (`\label{concl}`, Remarks 5–8, lines 1589–1616 of `main.tex` in `arXiv:2409.07954v2`):
  Remark 5 (semi-inverse method for conservative plane vector fields), Remark 6 (distinct solutions
  of the Airy compatibility equation yielding distinct nonhomogeneous Lamé parameters and stresses
  with identical displacement behaviour at the origin), Remark 7 (`\eqref{u1gen}`–`\eqref{u2gen}`,
  stream-function / Helmholtz decomposition and logarithmic point-defect equilibrium), and Remark 8
  (`\eqref{u11}`–`\eqref{u22}`, scalar-weighted tangent vector fields).

## Formalization Notes

None in Section 8, Remarks 5–8.
-/

public section
noncomputable section

open Filter Set
open scoped Real Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Conservative Displacement Fields and General Semi-Inverse Equilibrium (Remark 5) -/

/-- A planar displacement field `u` is conservative on `U` if `u = (∂₁ Φ, ∂₂ Φ)` on `U` for some
`C^2` scalar potential `Φ`. -/
def isConservativeField (u : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ U ∧ ∀ x ∈ U, u x = (partialDeriv 0 Φ x, partialDeriv 1 Φ x)

theorem isConservativeField_def (u : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    isConservativeField u U ↔
      ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, u x = (partialDeriv 0 Φ x, partialDeriv 1 Φ x) := by rfl

@[simp, grind =] theorem isConservativeField_iff (u : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    isConservativeField u U ↔
      ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, u x = (partialDeriv 0 Φ x, partialDeriv 1 Φ x) := by rfl

/-- For any `C^2` scalar potential `Φ` on an open set `U` and `u = ∇Φ` on `U`, `u` is irrotational
(`u_{1,2} = u_{2,1}`) and its infinitesimal strain tensor `linearStrain u` coincides with the
second-derivative Hessian of `Φ`. -/
theorem grad_curl_and_linearStrain_eq_hessian {Φ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hu : ∀ y ∈ U, u y = (partialDeriv 0 Φ y, partialDeriv 1 Φ y)) (hx : x ∈ U) :
    partialDeriv 1 (Prod.fst ∘ u) x = partialDeriv 0 (Prod.snd ∘ u) x ∧
      ∀ α β : Fin 2, linearStrain u x α β = partialDeriv₂nd α β Φ x := by
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hΦ_at : ContDiffAt ℝ 2 Φ x := hΦ.contDiffAt hnhds
  have hev0 : (Prod.fst ∘ u) =ᶠ[𝓝 x] partialDeriv 0 Φ := by
    filter_upwards [hnhds] with y hy
    exact congrArg Prod.fst (hu y hy)
  have hev1 : (Prod.snd ∘ u) =ᶠ[𝓝 x] partialDeriv 1 Φ := by
    filter_upwards [hnhds] with y hy
    exact congrArg Prod.snd (hu y hy)
  have hcurl : partialDeriv 1 (Prod.fst ∘ u) x = partialDeriv 0 (Prod.snd ∘ u) x := by
    rw [partialDeriv_congr_of_eventuallyEq hev0 1, partialDeriv_congr_of_eventuallyEq hev1 0,
      ← partialDeriv₂nd_def, ← partialDeriv₂nd_def, partialDeriv₂nd_comm hΦ_at]
  refine ⟨hcurl, fun α β ↦ ?_⟩
  have hev_vec : ∀ γ : Fin 2, (vecComp γ ∘ u) =ᶠ[𝓝 x] partialDeriv γ Φ := fun γ ↦ by
    fin_cases γ
    · change (vecComp 0 ∘ u) =ᶠ[𝓝 x] partialDeriv 0 Φ
      simpa only [vecComp_zero] using hev0
    · change (vecComp 1 ∘ u) =ᶠ[𝓝 x] partialDeriv 1 Φ
      simpa only [vecComp_one] using hev1
  rw [linearStrain_apply, partialDeriv_congr_of_eventuallyEq (hev_vec α) β,
    partialDeriv_congr_of_eventuallyEq (hev_vec β) α, ← partialDeriv₂nd_def,
    ← partialDeriv₂nd_def, partialDeriv₂nd_symm hΦ_at β α]
  ring

/-- Every conservative field `u` on an open set `U` satisfies `u_{1,2} = u_{2,1}` and admits a
`C^2` potential whose Hessian equals `linearStrain u` throughout `U`. -/
theorem partialDeriv_comm_of_isConservativeField {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hcons : isConservativeField u U) :
    (∀ x ∈ U, partialDeriv 1 (Prod.fst ∘ u) x = partialDeriv 0 (Prod.snd ∘ u) x) ∧
      ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, ∀ α β : Fin 2, linearStrain u x α β = partialDeriv₂nd α β Φ x := by
  rcases hcons with ⟨Φ, hΦ, hu⟩
  refine ⟨fun x hx ↦ (grad_curl_and_linearStrain_eq_hessian hU hΦ hu hx).1, Φ, hΦ,
    fun x hx α β ↦ (grad_curl_and_linearStrain_eq_hessian hU hΦ hu hx).2 α β⟩

/-- Inverse semi-inverse shear modulus `μ(x) = χ_{,12}(x) / (2 e_{12}(x))` reconstructed from a
displacement field `u` and an Airy stress potential `χ`. -/
def inverseLameMu (u : ℝ × ℝ → ℝ × ℝ) (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialDeriv₂nd 0 1 χ x / (2 * linearStrain u x 0 1)

theorem inverseLameMu_def (u : ℝ × ℝ → ℝ × ℝ) (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    inverseLameMu u χ x = partialDeriv₂nd 0 1 χ x / (2 * linearStrain u x 0 1) := by rfl

/-- Inverse semi-inverse first Lamé parameter
`λ(x) = (-χ_{,11}(x) e_{11}(x) + χ_{,22}(x) e_{22}(x)) / (e_{11}(x)² - e_{22}(x)²)` reconstructed
from a displacement field `u` and an Airy stress potential `χ`. -/
def inverseLameLambda (u : ℝ × ℝ → ℝ × ℝ) (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (-partialDeriv₂nd 0 0 χ x * linearStrain u x 0 0 +
      partialDeriv₂nd 1 1 χ x * linearStrain u x 1 1) /
    (linearStrain u x 0 0 ^ 2 - linearStrain u x 1 1 ^ 2)

theorem inverseLameLambda_def (u : ℝ × ℝ → ℝ × ℝ) (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    inverseLameLambda u χ x =
      (-partialDeriv₂nd 0 0 χ x * linearStrain u x 0 0 +
          partialDeriv₂nd 1 1 χ x * linearStrain u x 1 1) /
        (linearStrain u x 0 0 ^ 2 - linearStrain u x 1 1 ^ 2) := by rfl

/-- General semi-inverse equilibrium theorem: for any `C^2` displacement `u` and `C^3` Airy stress
potential `χ` on an open set `U` satisfying `e_{12} ≠ 0`, `e_{11}² ≠ e_{22}²`, and the Airy
compatibility PDE `χ_{,11} - χ_{,22} - Λ_e χ_{,12} = 0` on `U`, the reconstructed Lamé fields
`inverseLameLambda u χ` and `inverseLameMu u χ` are `C^1` on `U`, satisfy Hooke's law
`isotropicDisplacementStress = airyStress χ`, and place `u` in zero-body-force equilibrium (solving
the inhomogeneous Navier PDEs) throughout `U`. -/
theorem general_semiInverse_equilibrium {u : ℝ × ℝ → ℝ × ℝ} {χ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hχ : ContDiffOn ℝ 3 χ U)
    (he01 : ∀ x ∈ U, linearStrain u x 0 1 ≠ 0)
    (he_sq : ∀ x ∈ U, linearStrain u x 0 0 ^ 2 ≠ linearStrain u x 1 1 ^ 2)
    (hpde : ∀ x ∈ U, partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x -
      strainRatioLambda (linearStrain u) x * partialDeriv₂nd 0 1 χ x = 0) :
    ContDiffOn ℝ 1 (inverseLameLambda u χ) U ∧
      ContDiffOn ℝ 1 (inverseLameMu u χ) U ∧
      (∀ x ∈ U, isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u x =
        airyStress χ x) ∧
      IsInEquilibrium
        (isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u) U ∧
      (∀ x ∈ U, ∀ α : Fin 2,
        navierOperator (inverseLameLambda u χ) (inverseLameMu u χ) u x α = 0) := by
  have he_cd : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun x ↦ linearStrain u x i j) U := fun i j ↦ by
    have h1 : ContDiffOn ℝ 1 (partialDeriv j (vecComp i ∘ u)) U :=
      contDiffOn_partialDeriv_of_isOpen (contDiffOn_vecComp_comp hu i) hU (by norm_num) j
    have h2 : ContDiffOn ℝ 1 (partialDeriv i (vecComp j ∘ u)) U :=
      contDiffOn_partialDeriv_of_isOpen (contDiffOn_vecComp_comp hu j) hU (by norm_num) i
    simpa only [linearStrain_apply] using (h1.add h2).div_const 2
  have hχ_cd : ∀ γ δ : Fin 2, ContDiffOn ℝ 1 (partialDeriv₂nd γ δ χ) U := fun γ δ ↦ by
    have h1 : ContDiffOn ℝ 2 (partialDeriv γ χ) U :=
      contDiffOn_partialDeriv_of_isOpen hχ hU (by norm_num) γ
    rw [show partialDeriv₂nd γ δ χ = partialDeriv δ (partialDeriv γ χ) from
      funext (partialDeriv₂nd_def γ δ χ)]
    exact contDiffOn_partialDeriv_of_isOpen h1 hU (by norm_num) δ
  have hmu_cd : ContDiffOn ℝ 1 (inverseLameMu u χ) U :=
    (hχ_cd 0 1).div (contDiffOn_const.mul (he_cd 0 1))
      fun x hx ↦ mul_ne_zero two_ne_zero (he01 x hx)
  have hlam_cd : ContDiffOn ℝ 1 (inverseLameLambda u χ) U :=
    (((hχ_cd 0 0).neg.mul (he_cd 0 0)).add ((hχ_cd 1 1).mul (he_cd 1 1))).div
      (((he_cd 0 0).pow 2).sub ((he_cd 1 1).pow 2))
      fun x hx ↦ sub_ne_zero.mpr (he_sq x hx)
  have hhooke : ∀ x ∈ U,
      isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u x =
        airyStress χ x := fun x hx ↦ by
    have h01 := he01 x hx
    have hcompat : (airyStress χ x 0 0 - airyStress χ x 1 1) * linearStrain u x 0 1 =
        airyStress χ x 0 1 * (linearStrain u x 0 0 - linearStrain u x 1 1) := by
      have hp' : (partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x -
          (linearStrain u x 0 0 - linearStrain u x 1 1) / linearStrain u x 0 1 *
            partialDeriv₂nd 0 1 χ x) * linearStrain u x 0 1 = 0 := by
        rw [← strainRatioLambda_def, hpde x hx, zero_mul]
      have hp'' : (partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x) * linearStrain u x 0 1 -
          (linearStrain u x 0 0 - linearStrain u x 1 1) * partialDeriv₂nd 0 1 χ x = 0 := by
        rwa [sub_mul, mul_right_comm, div_mul_cancel₀ _ h01] at hp'
      simp only [airyStress_zero_zero, airyStress_one_one, airyStress_zero_one]
      linarith
    rw [isotropicDisplacementStress_apply]
    exact isotropicStress_eq_of_lame_formulas (linearStrain_isSymm u x) (airyStress_isSymm χ x)
      h01 (sub_ne_zero.mpr (he_sq x hx)) hcompat
      (by rw [inverseLameMu_def, airyStress_zero_one])
      (by rw [inverseLameLambda_def, airyStress_one_one, airyStress_zero_zero]; ring)
  have hequil : IsInEquilibrium
      (isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u) U := by
    rw [isInEquilibrium_iff]
    intro x hx
    have hev : ∀ α β : Fin 2,
        (fun y ↦ isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u y α β)
          =ᶠ[𝓝 x] (fun y ↦ airyStress χ y α β) := fun α β ↦ by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hhooke y hy]
    have hdiv : stressDiv
        (isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u) x =
        stressDiv (airyStress χ) x := by
      ext
      · simp only [stressDiv_fst, partialDeriv_congr_of_eventuallyEq (hev 0 0) 0,
          partialDeriv_congr_of_eventuallyEq (hev 0 1) 1]
      · simp only [stressDiv_snd, partialDeriv_congr_of_eventuallyEq (hev 1 0) 0,
          partialDeriv_congr_of_eventuallyEq (hev 1 1) 1]
    rw [hdiv]
    exact (isInEquilibrium_iff _ _).mp (isInEquilibrium_airyStress hU hχ) x hx
  exact ⟨hlam_cd, hmu_cd, hhooke, hequil,
    (isInEquilibrium_isotropicDisplacementStress_iff hU hlam_cd hmu_cd hu).mp hequil⟩

/-- Conservative-potential specialization of the semi-inverse method: for any `C^3` scalar potential
`Φ` and `C^3` Airy function `χ` on an open set `U` with `Φ_{,12} ≠ 0`, `Φ_{,11}² ≠ Φ_{,22}²`, and
`χ_{,11} - χ_{,22} - ((Φ_{,11} - Φ_{,22}) / Φ_{,12}) χ_{,12} = 0` on `U`, the gradient field
`u = (∂₁ Φ, ∂₂ Φ)` is conservative on `U` and satisfies Hooke's law and zero-body-force equilibrium
with Lamé fields `inverseLameLambda u χ` and `inverseLameMu u χ`. -/
theorem conservative_semiInverse_equilibrium {Φ χ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 3 Φ U) (hχ : ContDiffOn ℝ 3 χ U)
    (hΦ01 : ∀ x ∈ U, partialDeriv₂nd 0 1 Φ x ≠ 0)
    (hΦ_sq : ∀ x ∈ U, partialDeriv₂nd 0 0 Φ x ^ 2 ≠ partialDeriv₂nd 1 1 Φ x ^ 2)
    (hpde : ∀ x ∈ U, partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x -
      ((partialDeriv₂nd 0 0 Φ x - partialDeriv₂nd 1 1 Φ x) / partialDeriv₂nd 0 1 Φ x) *
        partialDeriv₂nd 0 1 χ x = 0) :
    let u : ℝ × ℝ → ℝ × ℝ := fun x ↦ (partialDeriv 0 Φ x, partialDeriv 1 Φ x)
    isConservativeField u U ∧
      (∀ x ∈ U, isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u x =
        airyStress χ x) ∧
      IsInEquilibrium
        (isotropicDisplacementStress (inverseLameLambda u χ) (inverseLameMu u χ) u) U := by
  intro u
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le (by norm_num)
  have hu_cd : ContDiffOn ℝ 2 u U :=
    (contDiffOn_partialDeriv_of_isOpen hΦ hU (by norm_num) 0).prodMk
      (contDiffOn_partialDeriv_of_isOpen hΦ hU (by norm_num) 1)
  have hcons : isConservativeField u U := ⟨Φ, hΦ2, fun _ _ ↦ rfl⟩
  have hhess : ∀ x ∈ U, ∀ α β : Fin 2, linearStrain u x α β = partialDeriv₂nd α β Φ x :=
    fun x hx ↦ (grad_curl_and_linearStrain_eq_hessian hU hΦ2 (fun _ _ ↦ rfl) hx).2
  have he01 : ∀ x ∈ U, linearStrain u x 0 1 ≠ 0 := fun x hx ↦ by
    rw [hhess x hx 0 1]; exact hΦ01 x hx
  have he_sq : ∀ x ∈ U, linearStrain u x 0 0 ^ 2 ≠ linearStrain u x 1 1 ^ 2 := fun x hx ↦ by
    rw [hhess x hx 0 0, hhess x hx 1 1]; exact hΦ_sq x hx
  have hpde' : ∀ x ∈ U, partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x -
      strainRatioLambda (linearStrain u) x * partialDeriv₂nd 0 1 χ x = 0 := fun x hx ↦ by
    rw [strainRatioLambda_def, hhess x hx 0 0, hhess x hx 1 1, hhess x hx 0 1]
    exact hpde x hx
  rcases general_semiInverse_equilibrium hU hu_cd hχ he01 he_sq hpde' with
    ⟨_, _, hhooke, hequil, _⟩
  exact ⟨hcons, hhooke, hequil⟩

/-! ### 2. Distinct Nonhomogeneous Moduli with Shared Origin Displacement (Remark 6) -/

/-- Pointwise distinctness on `{x | 0 < x₁}` across distinct Airy parameters `k₁ ≠ k₂`: at every
point in the open right half-plane, `semiInverseMu`, `semiInverseLambda`, and
`airyStress (realAiryChi k)` take distinct values for `k₁` and `k₂`. -/
theorem semiInverse_distinct_parameters_and_stresses {k₁ k₂ : ℝ} (hk : k₁ ≠ k₂) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) :
    semiInverseMu k₁ x ≠ semiInverseMu k₂ x ∧
      semiInverseLambda k₁ x ≠ semiInverseLambda k₂ x ∧
      airyStress (realAiryChi k₁) x ≠ airyStress (realAiryChi k₂) x := by
  have hr2 : x.1 ^ 2 + x.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx₁) (sq_nonneg x.2)).ne'
  have hden2 : (x.1 ^ 2 + x.2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr2
  have hmu_ne : semiInverseMu k₁ x ≠ semiInverseMu k₂ x := by
    intro hmu
    rw [semiInverseMu_def, semiInverseMu_def, div_eq_div_iff hden2 hden2] at hmu
    have hsub : 4 * (k₁ - k₂) * x.1 ^ 2 * (x.1 ^ 2 + x.2 ^ 2) ^ 2 = 0 := by linarith
    have hnz : 4 * (k₁ - k₂) * x.1 ^ 2 * (x.1 ^ 2 + x.2 ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk))
        (pow_ne_zero 2 hx₁.ne')) hden2
    exact hnz hsub
  have hlam_ne : semiInverseLambda k₁ x ≠ semiInverseLambda k₂ x := by
    intro hlam
    rw [semiInverseLambda_def, semiInverseLambda_def] at hlam
    exact hmu_ne (by linarith)
  refine ⟨hmu_ne, hlam_ne, fun hσ ↦ ?_⟩
  rcases eq_or_ne x.2 0 with hx₂ | hx₂
  · have h01 := congr_fun (congr_fun hσ 0) 1
    rw [airyStress_realAiryChi_zero_one_cartesian k₁ hx₁.ne',
      airyStress_realAiryChi_zero_one_cartesian k₂ hx₁.ne',
      div_eq_div_iff hden2 hden2, hx₂] at h01
    have hdiff : 2 * (k₁ - k₂) * x.1 ^ 2 * (x.1 ^ 2 + 0 ^ 2) ^ 2 = 0 := by linarith
    have hx14 : (x.1 ^ 2 + 0 ^ 2) ^ 2 ≠ 0 := by rw [ hx₂] at hden2; exact hden2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hk))
      (pow_ne_zero 2 hx₁.ne')) hx14 hdiff
  · have h00 := congr_fun (congr_fun hσ 0) 0
    rw [airyStress_realAiryChi_zero_zero_cartesian k₁ hx₁.ne',
      airyStress_realAiryChi_zero_zero_cartesian k₂ hx₁.ne'] at h00
    have h00_eq : 4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k₁) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 =
        4 * x.1 * x.2 * (x.1 ^ 2 + x.2 ^ 2 + k₂) / (x.1 ^ 2 + x.2 ^ 2) ^ 2 := by linarith
    rw [div_eq_div_iff hden2 hden2] at h00_eq
    have hdiff : 4 * x.1 * x.2 * (k₁ - k₂) * (x.1 ^ 2 + x.2 ^ 2) ^ 2 = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx₁.ne') hx₂)
      (sub_ne_zero.mpr hk)) hden2 hdiff

/-- Distinct Airy parameters `k₁ ≠ k₂` generate everywhere-distinct nonhomogeneous Lamé parameter
pairs and equilibrium stresses on `omegaDomain R` (`1 < R`), while sharing the identical prescribed
displacement `adDisplacement`, its circle-dependent limits `(0, c)` at the origin, and the absence
of a two-dimensional limit at `(0, 0)`. -/
theorem semiInverse_distinct_solutions_omegaDomain {R k₁ k₂ : ℝ} (hR : 1 < R) (hk : k₁ ≠ k₂) :
    (∀ x ∈ omegaDomain R,
      semiInverseMu k₁ x ≠ semiInverseMu k₂ x ∧
        semiInverseLambda k₁ x ≠ semiInverseLambda k₂ x ∧
        airyStress (realAiryChi k₁) x ≠ airyStress (realAiryChi k₂) x) ∧
      IsInEquilibrium
        (isotropicDisplacementStress (semiInverseLambda k₁) (semiInverseMu k₁) adDisplacement)
        (omegaDomain R) ∧
      IsInEquilibrium
        (isotropicDisplacementStress (semiInverseLambda k₂) (semiInverseMu k₂) adDisplacement)
        (omegaDomain R) ∧
      (∀ c ∈ Set.Icc 1 R,
        Tendsto adDisplacement (nhdsWithin (0, 0) (circleSet c \ {(0, 0)})) (nhds (0, c))) ∧
      ¬ ∃ w : ℝ × ℝ, Tendsto adDisplacement (nhdsWithin (0, 0) (omegaDomain R)) (nhds w) :=
  ⟨fun _ hx ↦ semiInverse_distinct_parameters_and_stresses hk
      (fst_pos_of_mem_lensRegion zero_lt_one hR hx),
    isInEquilibrium_semiInverse_adDisplacement_omegaDomain k₁ hR,
    isInEquilibrium_semiInverse_adDisplacement_omegaDomain k₂ hR,
    fun _ hc ↦ tendsto_adDisplacement_circleSet (zero_lt_one.trans_le hc.1),
    not_exists_tendsto_adDisplacement_omegaDomain hR⟩

/-! ### 3. Stream-Function / Helmholtz Representation, Point Defect, and Weighted Field
(Remarks 7 & 8) -/

/-- Planar stream-function vector field `(ϖ ∂₂ ψ, -ϖ ∂₁ ψ)`. -/
def streamDisplacement (ϖ : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (ϖ * partialDeriv 1 ψ x, -ϖ * partialDeriv 0 ψ x)

theorem streamDisplacement_def (ϖ : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    streamDisplacement ϖ ψ x = (ϖ * partialDeriv 1 ψ x, -ϖ * partialDeriv 0 ψ x) := by rfl

@[simp, grind =] theorem streamDisplacement_fst (ϖ : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (streamDisplacement ϖ ψ x).1 = ϖ * partialDeriv 1 ψ x := by rfl

@[simp, grind =] theorem streamDisplacement_snd (ϖ : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (streamDisplacement ϖ ψ x).2 = -ϖ * partialDeriv 0 ψ x := by rfl

/-- Isochoricity of `streamDisplacement`: for any `C^2` scalar potential `ψ` on an open set `U`
and `x ∈ U`, both the planar divergence and volumetric dilatation vanish identically. -/
theorem planarDiv_streamDisplacement (ϖ : ℝ) {ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ 2 ψ U) (hx : x ∈ U) :
    planarDiv (streamDisplacement ϖ ψ) x = 0 ∧ dilatation (streamDisplacement ϖ ψ) x = 0 := by
  have hψ_at : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hU.mem_nhds hx)
  have h1 : partialDeriv 0 (Prod.fst ∘ streamDisplacement ϖ ψ) x =
      ϖ * partialDeriv₂nd 1 0 ψ x := by
    have hfun : (Prod.fst ∘ streamDisplacement ϖ ψ) = fun y ↦ ϖ * partialDeriv 1 ψ y := by
      ext y; exact streamDisplacement_fst ϖ ψ y
    rw [hfun, partialDeriv_const_mul, partialDeriv₂nd_def]
  have h2 : partialDeriv 1 (Prod.snd ∘ streamDisplacement ϖ ψ) x =
      -ϖ * partialDeriv₂nd 0 1 ψ x := by
    have hfun : (Prod.snd ∘ streamDisplacement ϖ ψ) = fun y ↦ -ϖ * partialDeriv 0 ψ y := by
      ext y; exact streamDisplacement_snd ϖ ψ y
    rw [hfun, partialDeriv_const_mul, partialDeriv₂nd_def]
  have hdiv : planarDiv (streamDisplacement ϖ ψ) x = 0 := by
    rw [planarDiv_def, h1, h2, partialDeriv₂nd_comm hψ_at]; ring
  exact ⟨hdiv, (dilatation_eq_planarDiv _ x).trans hdiv⟩

/-- Planar Helmholtz representation `∇Ψ + ∇ × (0, 0, χ₃)` combining an irrotational gradient
part and an isochoric stream part. -/
def planarHelmholtz (Ψ χ₃ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (partialDeriv 0 Ψ x, partialDeriv 1 Ψ x) + streamDisplacement 1 χ₃ x

theorem planarHelmholtz_def (Ψ χ₃ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarHelmholtz Ψ χ₃ x =
      (partialDeriv 0 Ψ x, partialDeriv 1 Ψ x) + streamDisplacement 1 χ₃ x := by rfl

/-- Setting `Ψ = 0` and `χ₃ = ϖ ψ` in `planarHelmholtz` recovers `streamDisplacement ϖ ψ`. -/
@[simp] theorem planarHelmholtz_zero_scalar (ϖ : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    planarHelmholtz (fun _ ↦ 0) (fun y ↦ ϖ * ψ y) x = streamDisplacement ϖ ψ x := by
  ext
  · simp [planarHelmholtz_def, streamDisplacement_def]
  · simp [planarHelmholtz_def, streamDisplacement_def]

/-- Pointwise orthogonality between `∇Ψ` and the level-set tangent `streamDisplacement 1 Ψ`. -/
theorem grad_dot_streamDisplacement (Ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialDeriv 0 Ψ x * (streamDisplacement 1 Ψ x).1 +
      partialDeriv 1 Ψ x * (streamDisplacement 1 Ψ x).2 = 0 := by
  simp [streamDisplacement_def]; ring

/-- Stream-function recovery of `unitTangent c` via `ϖ = c / 2` and `ψ = circlePsi c` (`c ≠ 0`). -/
theorem streamDisplacement_circlePsi_eq_unitTangent {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    streamDisplacement (c / 2) (circlePsi c) x = unitTangent c x := by
  ext
  · rw [streamDisplacement_fst, ← unitTangent_fst_eq_partialDeriv_circlePsi hc x]
  · rw [streamDisplacement_snd, unitTangent_snd_eq_neg_partialDeriv_circlePsi hc x]

/-- Stream-function recovery of `circleDisplacement c` via `ϖ = c² / 2` and `ψ = circlePsi c`
(`c ≠ 0`). -/
theorem streamDisplacement_circlePsi_eq_circleDisplacement {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    streamDisplacement (c ^ 2 / 2) (circlePsi c) x = circleDisplacement c x := by
  ext
  · rw [streamDisplacement_fst, partialDeriv_one_circlePsi hc, circleDisplacement_fst]
    field_simp [hc]
  · rw [streamDisplacement_snd, partialDeriv_zero_circlePsi hc, circleDisplacement_snd]
    field_simp [hc]; ring

/-- Logarithmic scalar potential `log(x₁² + x₂²)` generating a point-defect equilibrium displacement
field when paired with `ϖ = 2`. -/
def logPotential (x : ℝ × ℝ) : ℝ := Real.log (x.1 ^ 2 + x.2 ^ 2)

theorem logPotential_def (x : ℝ × ℝ) : logPotential x = Real.log (x.1 ^ 2 + x.2 ^ 2) := by rfl

private theorem normSq_pos_of_ne {x : ℝ × ℝ} (hx : x ≠ (0, 0)) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra hle; push Not at hle
  exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
    (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))

/-- Explicit evaluation of `streamDisplacement 2 logPotential x` away from `(0, 0)`. -/
theorem streamDisplacement_logPotential {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    streamDisplacement 2 logPotential x =
      (4 * x.2 / (x.1 ^ 2 + x.2 ^ 2), -4 * x.1 / (x.1 ^ 2 + x.2 ^ 2)) := by
  have hnorm : 0 < x.1 ^ 2 + x.2 ^ 2 := normSq_pos_of_ne hx
  have hf : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hlog : DifferentiableAt ℝ Real.log (x.1 ^ 2 + x.2 ^ 2) :=
    Real.differentiableAt_log hnorm.ne'
  have hfun : logPotential = Real.log ∘ fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2 := rfl
  have h0 : partialDeriv 0 logPotential x = 2 * x.1 / (x.1 ^ 2 + x.2 ^ 2) := by
    rw [hfun, partialDeriv_comp_real hlog hf 0, Real.deriv_log,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 0,
      partialDeriv_pow differentiable_fst.differentiableAt 2 0,
      partialDeriv_pow differentiable_snd.differentiableAt 2 0,
      partialDeriv_zero_fst, partialDeriv_zero_snd, smul_eq_mul]
    field_simp [hnorm.ne']; ring
  have h1 : partialDeriv 1 logPotential x = 2 * x.2 / (x.1 ^ 2 + x.2 ^ 2) := by
    rw [hfun, partialDeriv_comp_real hlog hf 1, Real.deriv_log,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 1,
      partialDeriv_pow differentiable_fst.differentiableAt 2 1,
      partialDeriv_pow differentiable_snd.differentiableAt 2 1,
      partialDeriv_one_fst, partialDeriv_one_snd, smul_eq_mul]
    field_simp [hnorm.ne']; ring
  ext
  · rw [streamDisplacement_fst, h1]; ring
  · rw [streamDisplacement_snd, h0]; ring

/-- Pointwise smoothness (`C^n`) of `streamDisplacement 2 logPotential` on `{0}ᶜ`. -/
theorem contDiffOn_streamDisplacement_logPotential {n : ℕ∞ω} :
    ContDiffOn ℝ n (streamDisplacement 2 logPotential) ({((0, 0) : ℝ × ℝ)}ᶜ) := by
  have hcd_rhs : ContDiffOn ℝ n
      (fun y : ℝ × ℝ ↦ (4 * y.2 / (y.1 ^ 2 + y.2 ^ 2), -4 * y.1 / (y.1 ^ 2 + y.2 ^ 2)))
      ({((0, 0) : ℝ × ℝ)}ᶜ) := by
    have hden : ContDiffOn ℝ n (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) ({((0, 0) : ℝ × ℝ)}ᶜ) :=
      (contDiffOn_fst.pow 2).add (contDiffOn_snd.pow 2)
    have hden_ne : ∀ y : ℝ × ℝ, y ∈ ({((0, 0) : ℝ × ℝ)}ᶜ) → y.1 ^ 2 + y.2 ^ 2 ≠ 0 :=
      fun y hy ↦ (normSq_pos_of_ne (mem_compl_singleton_iff.mp hy)).ne'
    exact ((contDiffOn_const.mul contDiffOn_snd).div hden hden_ne).prodMk
      ((contDiffOn_const.mul contDiffOn_fst).div hden hden_ne)
  exact hcd_rhs.congr fun y hy ↦ streamDisplacement_logPotential (mem_compl_singleton_iff.mp hy)

private theorem partialDeriv_streamLog_firstOrder {y : ℝ × ℝ} (hy : y ≠ (0, 0)) :
    partialDeriv 0 (Prod.fst ∘ streamDisplacement 2 logPotential) y =
        -8 * y.1 * y.2 / (y.1 ^ 2 + y.2 ^ 2) ^ 2 ∧
      partialDeriv 1 (Prod.fst ∘ streamDisplacement 2 logPotential) y =
        4 * (y.1 ^ 2 - y.2 ^ 2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 ∧
      partialDeriv 0 (Prod.snd ∘ streamDisplacement 2 logPotential) y =
        4 * (y.1 ^ 2 - y.2 ^ 2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 ∧
      partialDeriv 1 (Prod.snd ∘ streamDisplacement 2 logPotential) y =
        8 * y.1 * y.2 / (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
  have hU : IsOpen ({((0, 0) : ℝ × ℝ)}ᶜ) := isClosed_singleton.isOpen_compl
  have hnhds : ({((0, 0) : ℝ × ℝ)}ᶜ) ∈ 𝓝 y := hU.mem_nhds (mem_compl_singleton_iff.mpr hy)
  have hyn : y.1 ^ 2 + y.2 ^ 2 ≠ 0 := (normSq_pos_of_ne hy).ne'
  have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) y :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hev1 : (Prod.fst ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 y]
      fun z : ℝ × ℝ ↦ 4 * z.2 / (z.1 ^ 2 + z.2 ^ 2) := by
    filter_upwards [hnhds] with z hz
    exact congrArg Prod.fst (streamDisplacement_logPotential (mem_compl_singleton_iff.mp hz))
  have hev2 : (Prod.snd ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 y]
      fun z : ℝ × ℝ ↦ -4 * z.1 / (z.1 ^ 2 + z.2 ^ 2) := by
    filter_upwards [hnhds] with z hz
    exact congrArg Prod.snd (streamDisplacement_logPotential (mem_compl_singleton_iff.mp hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialDeriv_congr_of_eventuallyEq hev1 0,
      partialDeriv_div (differentiable_snd.differentiableAt.const_mul 4) hden hyn 0,
      partialDeriv_const_mul, partialDeriv_zero_snd,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 0,
      partialDeriv_pow differentiable_fst.differentiableAt 2 0,
      partialDeriv_pow differentiable_snd.differentiableAt 2 0,
      partialDeriv_zero_fst, partialDeriv_zero_snd]
    field_simp [hyn]; ring
  · rw [partialDeriv_congr_of_eventuallyEq hev1 1,
      partialDeriv_div (differentiable_snd.differentiableAt.const_mul 4) hden hyn 1,
      partialDeriv_const_mul, partialDeriv_one_snd,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 1,
      partialDeriv_pow differentiable_fst.differentiableAt 2 1,
      partialDeriv_pow differentiable_snd.differentiableAt 2 1,
      partialDeriv_one_fst, partialDeriv_one_snd]
    field_simp [hyn]; ring
  · rw [partialDeriv_congr_of_eventuallyEq hev2 0,
      partialDeriv_div (differentiable_fst.differentiableAt.const_mul (-4)) hden hyn 0,
      partialDeriv_const_mul, partialDeriv_zero_fst,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 0,
      partialDeriv_pow differentiable_fst.differentiableAt 2 0,
      partialDeriv_pow differentiable_snd.differentiableAt 2 0,
      partialDeriv_zero_fst, partialDeriv_zero_snd]
    field_simp [hyn]; ring
  · rw [partialDeriv_congr_of_eventuallyEq hev2 1,
      partialDeriv_div (differentiable_fst.differentiableAt.const_mul (-4)) hden hyn 1,
      partialDeriv_const_mul, partialDeriv_one_fst,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) 1,
      partialDeriv_pow differentiable_fst.differentiableAt 2 1,
      partialDeriv_pow differentiable_snd.differentiableAt 2 1,
      partialDeriv_one_fst, partialDeriv_one_snd]
    field_simp [hyn]; ring

private theorem planarLaplacian_streamLog_comp {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    (partialDeriv₂nd 0 0 (Prod.fst ∘ streamDisplacement 2 logPotential) x +
        partialDeriv₂nd 1 1 (Prod.fst ∘ streamDisplacement 2 logPotential) x = 0) ∧
      (partialDeriv₂nd 0 0 (Prod.snd ∘ streamDisplacement 2 logPotential) x +
        partialDeriv₂nd 1 1 (Prod.snd ∘ streamDisplacement 2 logPotential) x = 0) := by
  have hU : IsOpen ({((0, 0) : ℝ × ℝ)}ᶜ) := isClosed_singleton.isOpen_compl
  have hnhds : ({((0, 0) : ℝ × ℝ)}ᶜ) ∈ 𝓝 x := hU.mem_nhds (mem_compl_singleton_iff.mpr hx)
  have hnorm : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := (normSq_pos_of_ne hx).ne'
  have hden : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) x :=
    (differentiable_fst.differentiableAt.fun_pow 2).add
      (differentiable_snd.differentiableAt.fun_pow 2)
  have hden2 : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) ^ 2) x := hden.fun_pow 2
  have hden2_ne : (x.1 ^ 2 + x.2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  have hf_sq : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ 4 * (y.1 ^ 2 - y.2 ^ 2)) x :=
    ((differentiable_fst.differentiableAt.fun_pow 2).sub
      (differentiable_snd.differentiableAt.fun_pow 2)).const_mul 4
  have hxy : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 * y.2) x :=
    differentiable_fst.differentiableAt.mul differentiable_snd.differentiableAt
  have hder_sq : ∀ i : Fin 2, partialDeriv i (fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) ^ 2) x =
      2 * (x.1 ^ 2 + x.2 ^ 2) * (2 * x.1 * partialDeriv i Prod.fst x +
        2 * x.2 * partialDeriv i Prod.snd x) := fun i ↦ by
    rw [partialDeriv_pow hden 2 i,
      partialDeriv_add (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) i,
      partialDeriv_pow differentiable_fst.differentiableAt 2 i,
      partialDeriv_pow differentiable_snd.differentiableAt 2 i]
    ring
  have hder_diffsq : ∀ i : Fin 2,
      partialDeriv i (fun y : ℝ × ℝ ↦ 4 * (y.1 ^ 2 - y.2 ^ 2)) x =
        4 * (2 * x.1 * partialDeriv i Prod.fst x - 2 * x.2 * partialDeriv i Prod.snd x) :=
    fun i ↦ by
    rw [partialDeriv_const_mul,
      partialDeriv_sub (differentiable_fst.differentiableAt.fun_pow 2)
        (differentiable_snd.differentiableAt.fun_pow 2) i,
      partialDeriv_pow differentiable_fst.differentiableAt 2 i,
      partialDeriv_pow differentiable_snd.differentiableAt 2 i]
    ring
  have hder_cxy : ∀ c : ℝ, ∀ i : Fin 2,
      partialDeriv i (fun y : ℝ × ℝ ↦ c * (y.1 * y.2)) x =
        c * (partialDeriv i Prod.fst x * x.2 + x.1 * partialDeriv i Prod.snd x) := fun c i ↦ by
    rw [partialDeriv_const_mul,
      partialDeriv_mul differentiable_fst.differentiableAt differentiable_snd.differentiableAt i]
  have hf1_0 : partialDeriv 0 (Prod.fst ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ (-8) * (y.1 * y.2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
    filter_upwards [hnhds] with y hy
    simpa [mul_assoc] using (partialDeriv_streamLog_firstOrder (mem_compl_singleton_iff.mp hy)).1
  have hf1_1 : partialDeriv 1 (Prod.fst ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ 4 * (y.1 ^ 2 - y.2 ^ 2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
    filter_upwards [hnhds] with y hy
    exact (partialDeriv_streamLog_firstOrder (mem_compl_singleton_iff.mp hy)).2.1
  have hf2_0 : partialDeriv 0 (Prod.snd ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ 4 * (y.1 ^ 2 - y.2 ^ 2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
    filter_upwards [hnhds] with y hy
    exact (partialDeriv_streamLog_firstOrder (mem_compl_singleton_iff.mp hy)).2.2.1
  have hf2_1 : partialDeriv 1 (Prod.snd ∘ streamDisplacement 2 logPotential) =ᶠ[𝓝 x]
      fun y : ℝ × ℝ ↦ 8 * (y.1 * y.2) / (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by
    filter_upwards [hnhds] with y hy
    have h := (partialDeriv_streamLog_firstOrder (mem_compl_singleton_iff.mp hy)).2.2.2
    simpa [mul_assoc] using h
  constructor
  · rw [partialDeriv₂nd_def, partialDeriv₂nd_def,
      partialDeriv_congr_of_eventuallyEq hf1_0 0, partialDeriv_congr_of_eventuallyEq hf1_1 1,
      partialDeriv_div (hxy.const_mul (-8)) hden2 hden2_ne 0,
      partialDeriv_div hf_sq hden2 hden2_ne 1,
      hder_cxy (-8) 0, hder_sq 0, hder_diffsq 1, hder_sq 1,
      partialDeriv_zero_fst, partialDeriv_zero_snd, partialDeriv_one_fst, partialDeriv_one_snd]
    field_simp [hnorm]; ring
  · rw [partialDeriv₂nd_def, partialDeriv₂nd_def,
      partialDeriv_congr_of_eventuallyEq hf2_0 0, partialDeriv_congr_of_eventuallyEq hf2_1 1,
      partialDeriv_div hf_sq hden2 hden2_ne 0,
      partialDeriv_div (hxy.const_mul 8) hden2 hden2_ne 1,
      hder_diffsq 0, hder_sq 0, hder_cxy 8 1, hder_sq 1,
      partialDeriv_zero_fst, partialDeriv_zero_snd, partialDeriv_one_fst, partialDeriv_one_snd]
    field_simp [hnorm]; ring

/-- Vanishing dilatation and homogeneous Navier equilibrium of the logarithmic point-defect field
`streamDisplacement 2 logPotential` for every `lam₀`, `mu₀`, `x ≠ (0, 0)`, and `α : Fin 2`. -/
theorem streamDisplacement_logPotential_equil (lam₀ mu₀ : ℝ) {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    dilatation (streamDisplacement 2 logPotential) x = 0 ∧
      ∀ α : Fin 2, homogNavierOperator lam₀ mu₀ (streamDisplacement 2 logPotential) x α = 0 := by
  have hU : IsOpen ({((0, 0) : ℝ × ℝ)}ᶜ) := isClosed_singleton.isOpen_compl
  have hmem : x ∈ ({((0, 0) : ℝ × ℝ)}ᶜ) := mem_compl_singleton_iff.mpr hx
  have hnhds : ({((0, 0) : ℝ × ℝ)}ᶜ) ∈ 𝓝 x := hU.mem_nhds hmem
  have hdil_eq : ∀ y ∈ ({((0, 0) : ℝ × ℝ)}ᶜ),
      planarDiv (streamDisplacement 2 logPotential) y = 0 := fun y hy ↦ by
    have hfo := partialDeriv_streamLog_firstOrder (mem_compl_singleton_iff.mp hy)
    rw [planarDiv_def, hfo.1, hfo.2.2.2]; ring
  have hdil : dilatation (streamDisplacement 2 logPotential) x = 0 :=
    (dilatation_eq_planarDiv _ x).trans (hdil_eq x hmem)
  have hcu : ContDiffOn ℝ 2 (streamDisplacement 2 logPotential) ({((0, 0) : ℝ × ℝ)}ᶜ) :=
    contDiffOn_streamDisplacement_logPotential
  have hcu1 : ContDiffAt ℝ 2 (Prod.fst ∘ streamDisplacement 2 logPotential) x := by
    simpa only [vecComp_zero] using contDiffAt_vecComp_comp (hcu.contDiffAt hnhds) 0
  have hcu2 : ContDiffAt ℝ 2 (Prod.snd ∘ streamDisplacement 2 logPotential) x := by
    simpa only [vecComp_one] using contDiffAt_vecComp_comp (hcu.contDiffAt hnhds) 1
  have hdiv_zero : ∀ α : Fin 2,
      partialDeriv₂nd 0 α (Prod.fst ∘ streamDisplacement 2 logPotential) x +
        partialDeriv₂nd 1 α (Prod.snd ∘ streamDisplacement 2 logPotential) x = 0 := fun α ↦ by
    have hev_div : (fun y ↦ partialDeriv 0 (Prod.fst ∘ streamDisplacement 2 logPotential) y +
        partialDeriv 1 (Prod.snd ∘ streamDisplacement 2 logPotential) y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hnhds] with y hy
      rw [← planarDiv_def, hdil_eq y hy]
    have hd0 : DifferentiableAt ℝ
        (partialDeriv 0 (Prod.fst ∘ streamDisplacement 2 logPotential)) x :=
      (contDiffAt_partialDeriv hcu1 (m := 1) (by norm_num) 0).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ
        (partialDeriv 1 (Prod.snd ∘ streamDisplacement 2 logPotential)) x :=
      (contDiffAt_partialDeriv hcu2 (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
    have h0 : partialDeriv α (fun _ : ℝ × ℝ ↦ (0 : ℝ)) x = 0 := partialDeriv_const α 0 x
    rw [← partialDeriv_congr_of_eventuallyEq hev_div α, partialDeriv_add hd0 hd1 α] at h0
    simpa only [← partialDeriv₂nd_def] using h0
  obtain ⟨hlap1, hlap2⟩ := planarLaplacian_streamLog_comp hx
  refine ⟨hdil, fun α ↦ ?_⟩
  fin_cases α
  · change homogNavierOperator lam₀ mu₀ (streamDisplacement 2 logPotential) x 0 = 0
    rw [homogNavierOperator_def, vecComp_zero, hlap1, hdiv_zero 0]; ring
  · change homogNavierOperator lam₀ mu₀ (streamDisplacement 2 logPotential) x 1 = 0
    rw [homogNavierOperator_def, vecComp_one, hlap2, hdiv_zero 1]; ring

/-- Weighted single-circle displacement field `c w(x) t(x) = (w(x) x₂, w(x) (c - x₁))`. -/
def weightedCircleDisplacement (w : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (w x * x.2, w x * (c - x.1))

theorem weightedCircleDisplacement_def (w : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    weightedCircleDisplacement w c x = (w x * x.2, w x * (c - x.1)) := by rfl

@[simp, grind =] theorem weightedCircleDisplacement_fst (w : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    (weightedCircleDisplacement w c x).1 = w x * x.2 := by rfl

@[simp, grind =] theorem weightedCircleDisplacement_snd (w : ℝ × ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) :
    (weightedCircleDisplacement w c x).2 = w x * (c - x.1) := by rfl

/-- Weighted Artstein–Dafermos displacement field `w(x) • adDisplacement x`. -/
def weightedAdDisplacement (w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  w x • adDisplacement x

theorem weightedAdDisplacement_def (w : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    weightedAdDisplacement w x = w x • adDisplacement x := by rfl

/-- Tangent scaling identity `weightedCircleDisplacement w c x = (c * w x) • unitTangent c x`
for `c ≠ 0`. -/
theorem weightedCircleDisplacement_eq_smul_unitTangent (w : ℝ × ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : ℝ × ℝ) :
    weightedCircleDisplacement w c x = (c * w x) • unitTangent c x := by
  ext
  · simp only [weightedCircleDisplacement_fst, Prod.smul_fst, unitTangent_fst, smul_eq_mul]
    field_simp [hc]
  · simp only [weightedCircleDisplacement_snd, Prod.smul_snd, unitTangent_snd, smul_eq_mul]
    field_simp [hc]

/-- Agreement of `weightedCircleDisplacement w c` and `weightedAdDisplacement w` along
`circleSet c \ {(0, 0)}` (`c ≠ 0`). -/
theorem weightedCircleDisplacement_eq_weightedAdDisplacement (w : ℝ × ℝ → ℝ) {c : ℝ}
    (hc : c ≠ 0) {x : ℝ × ℝ} (hx : x ∈ circleSet c \ {(0, 0)}) :
    weightedCircleDisplacement w c x = weightedAdDisplacement w x := by
  rw [weightedAdDisplacement_def, adDisplacement_eq_circleDisplacement hc hx]
  ext <;> simp [weightedCircleDisplacement_def, circleDisplacement_def]

@[simp, grind =] theorem weightedCircleDisplacement_one_apply (c : ℝ) (x : ℝ × ℝ) :
    weightedCircleDisplacement (fun _ ↦ 1) c x = circleDisplacement c x := by
  ext <;> simp [weightedCircleDisplacement_def, circleDisplacement_def]

@[simp, grind =] theorem weightedAdDisplacement_one_apply (x : ℝ × ℝ) :
    weightedAdDisplacement (fun _ ↦ 1) x = adDisplacement x := by
  ext <;> simp [weightedAdDisplacement_def, adDisplacement_def]

/-- Constant-weight `w = 1` specialization recovering `circleDisplacement c` and
`adDisplacement`. -/
theorem weighted_one_eq (c : ℝ) :
    weightedCircleDisplacement (fun _ ↦ 1) c = circleDisplacement c ∧
      weightedAdDisplacement (fun _ ↦ 1) = adDisplacement :=
  ⟨funext (weightedCircleDisplacement_one_apply c), funext weightedAdDisplacement_one_apply⟩

end Papers.arxiv_2409_07954

end
