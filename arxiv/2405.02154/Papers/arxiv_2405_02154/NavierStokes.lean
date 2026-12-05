module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v1), https://arxiv.org/abs/2405.02154v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import PaperLib.Analysis.PDE.PlanarVorticity.StreamTransport
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2405_02154.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# 2D Incompressible Navier–Stokes Vorticity Benchmark (`arXiv:2405.02154v1`, Appendix B.9)

Formalization of the 2D incompressible Navier–Stokes vorticity equation benchmark (`NS`) from
Appendix B.9 (`main.tex`, lines 1883–1901) of Roussel Desmond
Nzoyem, David A. W. Barton, and Tom Deakin, *"Neural Context Flows for Meta-Learning of Dynamical
Systems"* (`arXiv:2405.02154v1`), under standard Lean axioms:

- **Continuous vorticity–streamfunction PDE (`IsVorticityTransport2D`)**:
  equivalence with `PlanarVorticity.planarMaterialDeriv`, derivation of vorticity transport from
  `TauCeti.PDE.IsClassicalNavierStokesOn` (`isVorticityTransport2D_of_isClassicalNavierStokesOn`),
  converse pressure-elimination curl residual (`PlanarVorticity.curlStreamVel`,
  `scalarCurl2D_navierStokes_residual_eq_zero_of_isVorticityTransport2D`), and global
  unsteady Taylor–Green vortex instantiation (`isVorticityTransport2D_taylorGreen`).
- **Discrete periodic `G × G` (`32 × 32`) vorticity–streamfunction semi-discretization**:
  streamfunction-velocity operator `discreteCurlStreamVel`, exact discrete incompressibility
  (`discreteDiv_discreteCurlStreamVel_eq_zero`), discrete Poisson relation
  (`discreteVorticity_discreteCurlStreamVel_eq_periodicLaplacian2D` via
  `Matrix.periodicLaplacian2D`), zero spatial integral of vorticity, advection–diffusion vector
  field `navierStokesVorticityField`, five-point stencil expansion, circulation conservation
  (`sum_navierStokesVorticityField_curlStreamVel`), `C^∞` regularity in state `ω` and viscosity
  context `c`, and exact first-order Taylor invariance wrt `ν`.
- **Appendix B.9 grid and viscosity configurations**:
  `nsGridSize := 32`, `nsTimeHorizon := 10`, `nsStepSize := 1`, `nsTrainViscosities`,
  `nsAdaptViscosities`, and concrete nontrivial discrete `32 × 32` + continuous Taylor–Green
  witnesses (`exists_nontrivial_ns32_witness`).

## Main declarations

- `IsVorticityTransport2D`, `isVorticityTransport2D_iff_planarMaterialDeriv`,
  `isVorticityTransport2D_of_isClassicalNavierStokesOn`,
  `scalarCurl2D_navierStokes_residual_eq_zero_of_isVorticityTransport2D`,
  `isVorticityTransport2D_taylorGreen`.
- `discreteCurlStreamVel`, `discreteDiv`, `discreteVorticity`,
  `discreteDiv_discreteCurlStreamVel_eq_zero`,
  `discreteVorticity_discreteCurlStreamVel_eq_periodicLaplacian2D`, `sum_discreteVorticity_eq_zero`.
- `discreteAdvection`, `sum_discreteAdvection_eq_zero_of_discreteDiv_eq_zero`,
  `navierStokesVorticityField`, `navierStokesVorticityField_stencil`,
  `navierStokesVorticityField_const`, `sum_navierStokesVorticityField_of_discreteDiv_eq_zero`,
  `sum_navierStokesVorticityField_curlStreamVel`, `contDiff_navierStokesVorticityField_fst`,
  `contDiff_navierStokesVorticityField_snd`, `taylor1_navierStokesVorticityField_snd`.
- `nsGridSize`, `nsTimeHorizon`, `nsStepSize`, `nsTrainViscosities`, `nsAdaptViscosities`,
  `nsTrainViscosities_pos`, `nsAdaptViscosities_pos`, `exists_nontrivial_ns32_witness`.

## Source correspondence

- Appendix B.9 (`subsec:ns` / `main.tex`, lines 1883–1901):
  `∂_t ω = -v · ∇ω + ν Δω + f`, `∇·v = 0`, `ω = ∇ × v` on a `32 × 32` periodic spatial grid over
  `t ∈ [0, 10]` (`Δt = 1`) with meta-training viscosities
  `{8e-4, 9e-4, 1.0e-3, 1.1e-3, 1.2e-3}` and adaptation viscosities
  `{8.5e-4, 9.5e-4, 1.05e-3, 1.15e-3}`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2405_02154

open Filter Laplacian Matrix PaperLib.PlanarVorticity Set TauCeti.PDE
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Continuous 2D incompressible Navier–Stokes vorticity equation -/

/-- Classical 2D incompressible vorticity transport formulation:
`∂_t ω = -v · ∇ω + ν Δω + fω`, `∇ · v = 0`, `ω = ∇ × v` on `I × Ω`. -/
def IsVorticityTransport2D (ν : ℝ) (fω : ℝ × Euc 2 → ℝ) (I : Set ℝ) (Ω : Set (Euc 2))
    (v : ℝ × Euc 2 → Euc 2) (ω : ℝ × Euc 2 → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun y ↦ v (t, y)) Ω ∧
      IsClassicalDivergenceFreeOn Ω (fun y ↦ v (t, y)) ∧
      ContDiffOn ℝ 2 (fun y ↦ ω (t, y)) Ω ∧
      ∀ x ∈ Ω,
        ω (t, x) = scalarCurl2D (fun y ↦ v (t, y)) x ∧
          DifferentiableAt ℝ (fun s ↦ ω (s, x)) t ∧
          deriv (fun s ↦ ω (s, x)) t =
            -⟪v (t, x), gradient (fun y ↦ ω (t, y)) x⟫_ℝ +
              ν * Δ (fun y ↦ ω (t, y)) x + fω (t, x)

/-- Definitional equality for `IsVorticityTransport2D`. -/
theorem isVorticityTransport2D_def (ν : ℝ) (fω : ℝ × Euc 2 → ℝ) (I : Set ℝ) (Ω : Set (Euc 2))
    (v : ℝ × Euc 2 → Euc 2) (ω : ℝ × Euc 2 → ℝ) :
    IsVorticityTransport2D ν fω I Ω v ω =
      (∀ t ∈ I,
        ContDiffOn ℝ 2 (fun y ↦ v (t, y)) Ω ∧
          IsClassicalDivergenceFreeOn Ω (fun y ↦ v (t, y)) ∧
          ContDiffOn ℝ 2 (fun y ↦ ω (t, y)) Ω ∧
          ∀ x ∈ Ω,
            ω (t, x) = scalarCurl2D (fun y ↦ v (t, y)) x ∧
              DifferentiableAt ℝ (fun s ↦ ω (s, x)) t ∧
              deriv (fun s ↦ ω (s, x)) t =
                -⟪v (t, x), gradient (fun y ↦ ω (t, y)) x⟫_ℝ +
                  ν * Δ (fun y ↦ ω (t, y)) x + fω (t, x)) := by rfl

/-- Characterization of `IsVorticityTransport2D`. -/
@[simp, grind =] theorem isVorticityTransport2D_iff {ν : ℝ} {fω : ℝ × Euc 2 → ℝ}
    {I : Set ℝ} {Ω : Set (Euc 2)} {v : ℝ × Euc 2 → Euc 2} {ω : ℝ × Euc 2 → ℝ} :
    IsVorticityTransport2D ν fω I Ω v ω ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun y ↦ v (t, y)) Ω ∧
          IsClassicalDivergenceFreeOn Ω (fun y ↦ v (t, y)) ∧
          ContDiffOn ℝ 2 (fun y ↦ ω (t, y)) Ω ∧
          ∀ x ∈ Ω,
            ω (t, x) = scalarCurl2D (fun y ↦ v (t, y)) x ∧
              DifferentiableAt ℝ (fun s ↦ ω (s, x)) t ∧
              deriv (fun s ↦ ω (s, x)) t =
                -⟪v (t, x), gradient (fun y ↦ ω (t, y)) x⟫_ℝ +
                  ν * Δ (fun y ↦ ω (t, y)) x + fω (t, x) := by rfl

/-- Pointwise equivalence between `∂_t ω = -v · ∇ω + ν Δω + fω` and the material-derivative
form `PlanarVorticity.planarMaterialDeriv v ω (t, x) = ν Δω + fω`. -/
theorem isVorticityTransport2D_iff_planarMaterialDeriv {ν : ℝ} {fω : ℝ × Euc 2 → ℝ}
    {I : Set ℝ} {Ω : Set (Euc 2)} {v : ℝ × Euc 2 → Euc 2} {ω : ℝ × Euc 2 → ℝ} :
    IsVorticityTransport2D ν fω I Ω v ω ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun y ↦ v (t, y)) Ω ∧
          IsClassicalDivergenceFreeOn Ω (fun y ↦ v (t, y)) ∧
          ContDiffOn ℝ 2 (fun y ↦ ω (t, y)) Ω ∧
          ∀ x ∈ Ω,
            ω (t, x) = scalarCurl2D (fun y ↦ v (t, y)) x ∧
              DifferentiableAt ℝ (fun s ↦ ω (s, x)) t ∧
              planarMaterialDeriv v ω (t, x) = ν * Δ (fun y ↦ ω (t, y)) x + fω (t, x) := by
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
  rw [planarMaterialDeriv_apply]; constructor <;> intro h <;> linarith

private lemma contDiffAt_scalarCurl2D_of_contDiffAt_three {u : Euc 2 → Euc 2} {x : Euc 2}
    (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 (scalarCurl2D u) x := by
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have hc0 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp x
      (hfd.clm_apply contDiffAt_const)
  have hc1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x
      (hfd.clm_apply contDiffAt_const)
  have hfun : scalarCurl2D u =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ u y (EuclideanSpace.single 1 1) 0 :=
    funext (scalarCurl2D_def u)
  rw [hfun]
  convert hc0.sub hc1

private lemma differentiableAt_time_scalarCurl2D {v : ℝ × Euc 2 → Euc 2} {t : ℝ} {x : Euc 2}
    (hv : ContDiffAt ℝ 2 v (t, x)) :
    DifferentiableAt ℝ (fun s ↦ scalarCurl2D (fun y ↦ v (s, y)) x) t := by
  have hv_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v (s, x) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually (hv.eventually (by norm_num))).mono
      fun s hs ↦ hs.differentiableAt (by norm_num)
  have hcomp : ∀ (i k : Fin 2), DifferentiableAt ℝ
      (fun s ↦ fderiv ℝ (fun y ↦ v (s, y)) x (EuclideanSpace.single i 1) k) t := fun i k ↦ by
    have hev : (fun s ↦ fderiv ℝ (fun y ↦ v (s, y)) x (EuclideanSpace.single i 1) k) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ v (s, x) ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) k :=
      hv_ev.mono fun s hs ↦ by
        have hpair : HasFDerivAt (fun y : Euc 2 ↦ (s, y))
            (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) x :=
          (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
        have hcmp : HasFDerivAt (fun y : Euc 2 ↦ v (s, y))
            ((fderiv ℝ v (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))) x :=
          hs.hasFDerivAt.comp x hpair
        dsimp only
        rw [hcmp.fderiv]
        rfl
    rw [hev.differentiableAt_iff]
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ v) (t, x) := hv.fderiv_right (m := 1) (by norm_num)
    have h1 : DifferentiableAt ℝ
        (fun q : ℝ × Euc 2 ↦ fderiv ℝ v q ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) (t, x) :=
      (hfd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have hdiff_s : DifferentiableAt ℝ
        ((fun q : ℝ × Euc 2 ↦ fderiv ℝ v q ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) ∘
          fun s : ℝ ↦ (s, x)) t :=
      h1.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp t hdiff_s
  have hfun : (fun s ↦ scalarCurl2D (fun y ↦ v (s, y)) x) =
      fun s ↦ fderiv ℝ (fun y ↦ v (s, y)) x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ (fun y ↦ v (s, y)) x (EuclideanSpace.single 1 1) 0 :=
    funext fun s ↦ scalarCurl2D_def _ x
  rw [hfun]
  convert (hcomp 0 1).sub (hcomp 1 0)

/-- Any sufficiently regular classical solution `(v, p)` of the 2D incompressible Navier–Stokes
equations (`TauCeti.PDE.IsClassicalNavierStokesOn`) produces a vorticity field `ω = scalarCurl2D v`
satisfying `IsVorticityTransport2D` with vorticity forcing `fω = scalarCurl2D f`. -/
theorem isVorticityTransport2D_of_isClassicalNavierStokesOn {ν : ℝ}
    {f : ℝ × Euc 2 → Euc 2} {I : Set ℝ} {Ω : Set (Euc 2)}
    {v : ℝ × Euc 2 → Euc 2} {p : ℝ × Euc 2 → ℝ}
    (hΩ : IsOpen Ω) (hns : IsClassicalNavierStokesOn ν f I Ω v p)
    (hv_space : ∀ t ∈ I, ContDiffOn ℝ 3 (fun y ↦ v (t, y)) Ω)
    (hp_space : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ p (t, y)) Ω)
    (hv_joint : ∀ t ∈ I, ∀ x ∈ Ω, ContDiffAt ℝ 2 v (t, x))
    (hf_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ f (t, y)) x) :
    IsVorticityTransport2D ν (fun q ↦ scalarCurl2D (fun y ↦ f (q.1, y)) q.2) I Ω v
      (fun q ↦ scalarCurl2D (fun y ↦ v (q.1, y)) q.2) := by
  rw [isVorticityTransport2D_iff_planarMaterialDeriv]
  intro t ht
  refine ⟨(hns t ht).1, (hns t ht).2.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (contDiffAt_scalarCurl2D_of_contDiffAt_three
      ((hv_space t ht).contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt
  · refine ⟨rfl, differentiableAt_time_scalarCurl2D (hv_joint t ht x hx), ?_⟩
    exact vorticity_transport_2d_of_isClassicalNavierStokesOn hΩ hns ht hx (hv_space t ht)
      ((hp_space t ht).contDiffAt (hΩ.mem_nhds hx)) (hv_joint t ht x hx) (hf_diff t ht x hx)

/-- Converse streamfunction compatibility: when velocity `v = PlanarVorticity.curlStreamVel φ` and
vorticity `ω = scalarCurl2D v` satisfy `IsVorticityTransport2D ν (scalarCurl2D f) I Ω v ω`, the
scalar curl of the Navier–Stokes velocity momentum residual vanishes identically. -/
theorem scalarCurl2D_navierStokes_residual_eq_zero_of_isVorticityTransport2D {ν : ℝ}
    {f : ℝ × Euc 2 → Euc 2} {φ ω : ℝ × Euc 2 → ℝ} {v : ℝ × Euc 2 → Euc 2}
    {I : Set ℝ} {Ω : Set (Euc 2)}
    (hv_stream : v = fun q ↦ curlStreamVel (fun y ↦ φ (q.1, y)) q.2)
    (hvt : IsVorticityTransport2D ν (fun q ↦ scalarCurl2D (fun y ↦ f (q.1, y)) q.2) I Ω v ω)
    {t : ℝ} (ht : t ∈ I) {x : Euc 2} (hx : x ∈ Ω)
    (hφ_space : ContDiffAt ℝ 2 (fun y ↦ φ (t, y)) x)
    (hv_space : ContDiffAt ℝ 3 (fun y ↦ v (t, y)) x)
    (hv_joint : ContDiffAt ℝ 2 v (t, x))
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f (t, y)) x)
    (hω_eq : ∀ q, scalarCurl2D (fun y ↦ v (q.1, y)) q.2 = ω q) :
    scalarCurl2D (fun y ↦ deriv (fun s ↦ v (s, y)) t +
      directionalConvection (fun z ↦ v (t, z)) (fun z ↦ v (t, z)) y -
      ν • Δ (fun z ↦ v (t, z)) y - f (t, y)) x = 0 := by
  have hpm := ((isVorticityTransport2D_iff_planarMaterialDeriv.mp hvt t ht).2.2.2 x hx).2.2
  exact scalarCurl2D_navierStokes_residual_eq_zero_of_vorticity_transport hv_stream hω_eq
    hφ_space hv_space hv_joint hf_diff hpm

/-- Global 2D incompressible Navier–Stokes vorticity witness: for every viscosity `ν : ℝ`,
`(PlanarVorticity.taylorGreenVel ν, PlanarVorticity.taylorGreenVorticity ν)` satisfies
`IsVorticityTransport2D ν 0 Set.univ Set.univ` with streamfunction Poisson relation
`Δ (taylorGreenStream ν (t, ·)) = -taylorGreenVorticity ν (t, ·)`. -/
theorem isVorticityTransport2D_taylorGreen (ν : ℝ) :
    IsVorticityTransport2D ν 0 Set.univ Set.univ (taylorGreenVel ν) (taylorGreenVorticity ν) ∧
      (∀ t x, Δ (fun y ↦ taylorGreenStream ν (t, y)) x = -taylorGreenVorticity ν (t, x)) := by
  have hvort_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun y : Euc 2 ↦ taylorGreenVorticity ν (t, y)) :=
    fun t ↦ by
    have h0 : ContDiff ℝ 2 (fun y : Euc 2 ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun y : Euc 2 ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hfun : (fun y : Euc 2 ↦ taylorGreenVorticity ν (t, y)) =
        fun y ↦ 2 * Real.exp (-2 * ν * t) * Real.cos (y 0) * Real.cos (y 1) :=
      funext fun y ↦ taylorGreenVorticity_apply ν (t, y)
    rw [hfun]
    exact (contDiff_const.mul (Real.contDiff_cos.comp h0)).mul (Real.contDiff_cos.comp h1)
  have hvort_diff : ∀ t : ℝ, ∀ x : Euc 2,
      DifferentiableAt ℝ (fun s ↦ taylorGreenVorticity ν (s, x)) t := fun t x ↦ by
    have hfun : (fun s ↦ taylorGreenVorticity ν (s, x)) =
        fun s ↦ (2 * Real.cos (x 0) * Real.cos (x 1)) * Real.exp (-2 * ν * s) := by
      ext s; rw [taylorGreenVorticity_apply]; ring
    rw [hfun]
    exact (((differentiableAt_id.const_mul (-2 * ν)).exp).const_mul _)
  refine ⟨?_, fun t x ↦ (taylorGreen_laplacian_stream_eq_neg_vorticity ν t x).1⟩
  rw [isVorticityTransport2D_iff_planarMaterialDeriv]
  intro t ht
  have hns := taylorGreen_isClassicalNavierStokesOn ν t ht
  refine ⟨hns.1, hns.2.1, (hvort_cd t).contDiffOn, fun x _ ↦ ⟨?_, hvort_diff t x, ?_⟩⟩
  · exact (taylorGreen_laplacian_stream_eq_neg_vorticity ν t x).2.symm
  · simpa using taylorGreen_satisfies_vorticity_transport ν t x

/-! ### Discrete periodic `G × G` vorticity–streamfunction semi-discretization -/

/-- Discrete periodic streamfunction–velocity reconstruction `v = (∂_y⁻ ψ, -∂_x⁻ ψ)` on
`ZMod G × ZMod G`. -/
def discreteCurlStreamVel (G : ℕ) [NeZero G] (ψ : ZMod G × ZMod G → ℝ)
    (p : ZMod G × ZMod G) : Euc 2 :=
  WithLp.toLp 2 ![(periodicBackwardDiffY G *ᵥ ψ) p, -(periodicBackwardDiffX G *ᵥ ψ) p]

/-- Definitional equality for `discreteCurlStreamVel`. -/
theorem discreteCurlStreamVel_def (G : ℕ) [NeZero G] (ψ : ZMod G × ZMod G → ℝ) :
    discreteCurlStreamVel G ψ = fun p ↦
      WithLp.toLp 2 ![(periodicBackwardDiffY G *ᵥ ψ) p, -(periodicBackwardDiffX G *ᵥ ψ) p] := by
  rfl

/-- First velocity component `discreteCurlStreamVel G ψ p 0 = (periodicBackwardDiffY G *ᵥ ψ) p`. -/
@[simp, grind =] theorem discreteCurlStreamVel_apply_zero (G : ℕ) [NeZero G]
    (ψ : ZMod G × ZMod G → ℝ) (p : ZMod G × ZMod G) :
    discreteCurlStreamVel G ψ p 0 = (periodicBackwardDiffY G *ᵥ ψ) p := by rfl

/-- Second velocity component
`discreteCurlStreamVel G ψ p 1 = -(periodicBackwardDiffX G *ᵥ ψ) p`. -/
@[simp, grind =] theorem discreteCurlStreamVel_apply_one (G : ℕ) [NeZero G]
    (ψ : ZMod G × ZMod G → ℝ) (p : ZMod G × ZMod G) :
    discreteCurlStreamVel G ψ p 1 = -(periodicBackwardDiffX G *ᵥ ψ) p := by rfl

/-- Constant streamfunctions induce zero discrete velocity. -/
@[simp] theorem discreteCurlStreamVel_const (G : ℕ) [NeZero G] (c : ℝ) :
    discreteCurlStreamVel G (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩ k
  fin_cases k
  · simp [periodicBackwardDiffY_mulVec]
  · simp [periodicBackwardDiffX_mulVec]

/-- Discrete periodic backward divergence `∂_x⁻ v₀ + ∂_y⁻ v₁` on `ZMod G × ZMod G`. -/
def discreteDiv (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (p : ZMod G × ZMod G) : ℝ :=
  (periodicBackwardDiffX G *ᵥ fun q ↦ v q 0) p + (periodicBackwardDiffY G *ᵥ fun q ↦ v q 1) p

/-- Definitional equality for `discreteDiv`. -/
theorem discreteDiv_def (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2) :
    discreteDiv G v = fun p ↦
      (periodicBackwardDiffX G *ᵥ fun q ↦ v q 0) p +
        (periodicBackwardDiffY G *ᵥ fun q ↦ v q 1) p := by rfl

/-- Entrywise formula for `discreteDiv`. -/
@[simp, grind =] theorem discreteDiv_apply (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (p : ZMod G × ZMod G) :
    discreteDiv G v p =
      (periodicBackwardDiffX G *ᵥ fun q ↦ v q 0) p +
        (periodicBackwardDiffY G *ᵥ fun q ↦ v q 1) p := by rfl

/-- Spatially constant velocity fields have zero discrete divergence. -/
@[simp] theorem discreteDiv_const (G : ℕ) [NeZero G] (v₀ : Euc 2) :
    discreteDiv G (fun _ ↦ v₀) = 0 := by
  ext ⟨i, j⟩
  simp [periodicBackwardDiffX_mulVec, periodicBackwardDiffY_mulVec]

/-- Discrete periodic forward vorticity `∂_x⁺ v₁ - ∂_y⁺ v₀` on `ZMod G × ZMod G`. -/
def discreteVorticity (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (p : ZMod G × ZMod G) : ℝ :=
  (periodicDiffX G *ᵥ fun q ↦ v q 1) p - (periodicDiffY G *ᵥ fun q ↦ v q 0) p

/-- Definitional equality for `discreteVorticity`. -/
theorem discreteVorticity_def (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2) :
    discreteVorticity G v = fun p ↦
      (periodicDiffX G *ᵥ fun q ↦ v q 1) p - (periodicDiffY G *ᵥ fun q ↦ v q 0) p := by rfl

/-- Entrywise formula for `discreteVorticity`. -/
@[simp, grind =] theorem discreteVorticity_apply (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (p : ZMod G × ZMod G) :
    discreteVorticity G v p =
      (periodicDiffX G *ᵥ fun q ↦ v q 1) p - (periodicDiffY G *ᵥ fun q ↦ v q 0) p := by rfl

/-- Spatially constant velocity fields have zero discrete vorticity. -/
@[simp] theorem discreteVorticity_const (G : ℕ) [NeZero G] (v₀ : Euc 2) :
    discreteVorticity G (fun _ ↦ v₀) = 0 := by
  ext ⟨i, j⟩
  simp [periodicDiffX_mulVec, periodicDiffY_mulVec]

/-- Exact discrete incompressibility `∇_h · (discreteCurlStreamVel G ψ) = 0` for every periodic
streamfunction `ψ : ZMod G × ZMod G → ℝ`. -/
@[simp] theorem discreteDiv_discreteCurlStreamVel_eq_zero (G : ℕ) [NeZero G]
    (ψ : ZMod G × ZMod G → ℝ) :
    discreteDiv G (discreteCurlStreamVel G ψ) = 0 := by
  ext p
  have hv0 : (fun q ↦ discreteCurlStreamVel G ψ q 0) = periodicBackwardDiffY G *ᵥ ψ := by
    ext q; rfl
  have hv1 : (fun q ↦ discreteCurlStreamVel G ψ q 1) = -(periodicBackwardDiffX G *ᵥ ψ) := by
    ext q; rfl
  simp only [discreteDiv_apply, Pi.zero_apply, hv0, hv1, mulVec_neg, mulVec_mulVec,
    periodicBackwardDiffX_mul_periodicBackwardDiffY_comm]
  simp

/-- Discrete streamfunction–vorticity Poisson identity:
`discreteVorticity G (discreteCurlStreamVel G ψ) = periodicLaplacian2D G *ᵥ ψ`
(matching `ω = -Δ_h ψ` since `periodicLaplacian2D G` is positive semidefinite `-Δ_h`). -/
theorem discreteVorticity_discreteCurlStreamVel_eq_periodicLaplacian2D (G : ℕ) [NeZero G]
    (ψ : ZMod G × ZMod G → ℝ) :
    discreteVorticity G (discreteCurlStreamVel G ψ) = periodicLaplacian2D G *ᵥ ψ := by
  ext p
  have hv0 : (fun q ↦ discreteCurlStreamVel G ψ q 0) = periodicBackwardDiffY G *ᵥ ψ := by
    ext q; rfl
  have hv1 : (fun q ↦ discreteCurlStreamVel G ψ q 1) = -(periodicBackwardDiffX G *ᵥ ψ) := by
    ext q; rfl
  rw [discreteVorticity_apply, hv0, hv1, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
    periodicDiffX_mul_periodicBackwardDiffX_comm, periodicDiffY_mul_periodicBackwardDiffY_comm,
    periodicLaplacian2D_eq_neg_backward_forward, neg_mulVec, add_mulVec]
  simp only [Pi.neg_apply, Pi.add_apply]
  ring

/-- Total spatial vorticity on a periodic grid sums to `0` (`∑ p, discreteVorticity G v p = 0`). -/
theorem sum_discreteVorticity_eq_zero (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2) :
    ∑ p : ZMod G × ZMod G, discreteVorticity G v p = 0 := by
  simp only [discreteVorticity_apply, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hx : ∑ i : ZMod G, ∑ j : ZMod G, (periodicDiffX G *ᵥ fun q ↦ v q 1) (i, j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [periodicDiffX_mulVec, Finset.sum_sub_distrib]
    have hsh : (∑ j : ZMod G, (v (i, j + 1)).ofLp 1) = ∑ j : ZMod G, (v (i, j)).ofLp 1 :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod G)) _ _ fun _ ↦ rfl
    rw [hsh, sub_self]
  have hy : ∑ i : ZMod G, ∑ j : ZMod G, (periodicDiffY G *ᵥ fun q ↦ v q 0) (i, j) = 0 := by
    simp_rw [periodicDiffY_mulVec, Finset.sum_sub_distrib]
    have hsh : (∑ i : ZMod G, ∑ j : ZMod G, (v (i + 1, j)).ofLp 0) =
        ∑ i : ZMod G, ∑ j : ZMod G, (v (i, j)).ofLp 0 :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod G)) _ _ fun _ ↦ rfl
    rw [hsh, sub_self]
  rw [hx, hy, sub_zero]

/-- Discrete forward-difference advection `v · ∇_h⁺ ω` on `ZMod G × ZMod G`. -/
def discreteAdvection (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (ω : ZMod G × ZMod G → ℝ) (p : ZMod G × ZMod G) : ℝ :=
  v p 0 * (periodicDiffX G *ᵥ ω) p + v p 1 * (periodicDiffY G *ᵥ ω) p

/-- Definitional equality for `discreteAdvection`. -/
theorem discreteAdvection_def (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (ω : ZMod G × ZMod G → ℝ) :
    discreteAdvection G v ω = fun p ↦
      v p 0 * (periodicDiffX G *ᵥ ω) p + v p 1 * (periodicDiffY G *ᵥ ω) p := by rfl

/-- Entrywise formula for `discreteAdvection`. -/
@[simp, grind =] theorem discreteAdvection_apply (G : ℕ) [NeZero G] (v : ZMod G × ZMod G → Euc 2)
    (ω : ZMod G × ZMod G → ℝ) (p : ZMod G × ZMod G) :
    discreteAdvection G v ω p =
      v p 0 * (periodicDiffX G *ᵥ ω) p + v p 1 * (periodicDiffY G *ᵥ ω) p := by rfl

/-- Constant vorticity fields suffer zero advection. -/
@[simp] theorem discreteAdvection_const_right (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (ω₀ : ℝ) :
    discreteAdvection G v (fun _ ↦ ω₀) = 0 := by
  ext ⟨i, j⟩
  simp [periodicDiffX_mulVec, periodicDiffY_mulVec]

/-- Discrete integration-by-parts identity:
`∑ p, discreteAdvection G v ω p = -(discreteDiv G v ⬝ᵥ ω)`, so whenever `discreteDiv G v = 0` the
advection sum vanishes identically. -/
theorem sum_discreteAdvection_eq_neg_dotProduct_discreteDiv (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (ω : ZMod G × ZMod G → ℝ) :
    ∑ p : ZMod G × ZMod G, discreteAdvection G v ω p = -(discreteDiv G v ⬝ᵥ ω) := by
  have hx : dotProduct (fun q ↦ v q 0) (periodicDiffX G *ᵥ ω) =
      -(dotProduct (periodicBackwardDiffX G *ᵥ fun q ↦ v q 0) ω) := by
    rw [dotProduct_mulVec, periodicBackwardDiffX_eq_neg_transpose, neg_mulVec, neg_dotProduct,
      mulVec_transpose, neg_neg]
  have hy : dotProduct (fun q ↦ v q 1) (periodicDiffY G *ᵥ ω) =
      -(dotProduct (periodicBackwardDiffY G *ᵥ fun q ↦ v q 1) ω) := by
    rw [dotProduct_mulVec, periodicBackwardDiffY_eq_neg_transpose, neg_mulVec, neg_dotProduct,
      mulVec_transpose, neg_neg]
  have hsum : ∑ p : ZMod G × ZMod G, discreteAdvection G v ω p =
      dotProduct (fun q ↦ v q 0) (periodicDiffX G *ᵥ ω) +
        dotProduct (fun q ↦ v q 1) (periodicDiffY G *ᵥ ω) := by
    simp only [discreteAdvection_apply, dotProduct, Finset.sum_add_distrib]
  rw [hsum, hx, hy, discreteDiv_def]
  simp only [dotProduct, add_mul, Finset.sum_add_distrib]
  ring

/-- Vanishing spatial advection sum `∑ p, discreteAdvection G v ω p = 0` for any discretely
divergence-free velocity field (`discreteDiv G v = 0`). -/
theorem sum_discreteAdvection_eq_zero_of_discreteDiv_eq_zero (G : ℕ) [NeZero G]
    {v : ZMod G × ZMod G → Euc 2} (hdiv : discreteDiv G v = 0) (ω : ZMod G × ZMod G → ℝ) :
    ∑ p : ZMod G × ZMod G, discreteAdvection G v ω p = 0 := by
  rw [sum_discreteAdvection_eq_neg_dotProduct_discreteDiv, hdiv, zero_dotProduct, neg_zero]

/-- Semi-discretized 2D periodic Navier–Stokes vorticity PDE vector field on `ZMod G × ZMod G`,
`∂_t ω = -v · ∇_h⁺ ω + ν Δ_h ω + f`, where `c 0 = ν` and `Δ_h ω = -(periodicLaplacian2D G *ᵥ ω)`. -/
def navierStokesVorticityField (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ)
    (ω : ZMod G × ZMod G → ℝ) (c : Euc 1) (p : ZMod G × ZMod G) : ℝ :=
  -(discreteAdvection G v ω p) + c 0 * (-(periodicLaplacian2D G *ᵥ ω) p) + f p

/-- Definitional equality for `navierStokesVorticityField`. -/
theorem navierStokesVorticityField_def (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ) :
    navierStokesVorticityField G v f = fun ω c p ↦
      -(discreteAdvection G v ω p) + c 0 * (-(periodicLaplacian2D G *ᵥ ω) p) + f p := by rfl

/-- Entrywise formula for `navierStokesVorticityField`. -/
@[simp, grind =] theorem navierStokesVorticityField_apply (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ)
    (ω : ZMod G × ZMod G → ℝ) (c : Euc 1) (p : ZMod G × ZMod G) :
    navierStokesVorticityField G v f ω c p =
      -(discreteAdvection G v ω p) + c 0 * (-(periodicLaplacian2D G *ᵥ ω) p) + f p := by rfl

/-- Explicit finite-difference stencil expansion of `navierStokesVorticityField` at `(i, j)`. -/
theorem navierStokesVorticityField_stencil (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ)
    (ω : ZMod G × ZMod G → ℝ) (c : Euc 1) (i j : ZMod G) :
    navierStokesVorticityField G v f ω c (i, j) =
      -(v (i, j) 0 * (ω (i, j + 1) - ω (i, j)) + v (i, j) 1 * (ω (i + 1, j) - ω (i, j))) +
        c 0 * (ω (i, j + 1) + ω (i, j - 1) + ω (i + 1, j) + ω (i - 1, j) - 4 * ω (i, j)) +
        f (i, j) := by
  simp only [navierStokesVorticityField_apply, discreteAdvection_apply, periodicDiffX_mulVec,
    periodicDiffY_mulVec, periodicLaplacian2D_mulVec]
  ring

/-- Spatially constant vorticity fields evolve solely by the external vorticity forcing `f`. -/
@[simp] theorem navierStokesVorticityField_const (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ) (ω₀ : ℝ) (c : Euc 1) :
    navierStokesVorticityField G v f (fun _ ↦ ω₀) c = f := by
  ext p
  rw [navierStokesVorticityField_apply, discreteAdvection_const_right, Pi.zero_apply, neg_zero,
    zero_add]
  simp

/-- Discrete circulation / total-vorticity balance for any discretely divergence-free velocity:
`∑ p, ∂_t ω(p) = ∑ p, f(p)` (and `0` when unforced). -/
theorem sum_navierStokesVorticityField_of_discreteDiv_eq_zero (G : ℕ) [NeZero G]
    {v : ZMod G × ZMod G → Euc 2} (hdiv : discreteDiv G v = 0) (f : ZMod G × ZMod G → ℝ)
    (ω : ZMod G × ZMod G → ℝ) (c : Euc 1) :
    ∑ p : ZMod G × ZMod G, navierStokesVorticityField G v f ω c p =
      ∑ p : ZMod G × ZMod G, f p := by
  simp only [navierStokesVorticityField_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, sum_discreteAdvection_eq_zero_of_discreteDiv_eq_zero G hdiv ω,
    sum_periodicLaplacian2D_mulVec, neg_zero, mul_zero, zero_add]

/-- Specialization of discrete total-vorticity conservation to `v = discreteCurlStreamVel G ψ`. -/
theorem sum_navierStokesVorticityField_curlStreamVel (G : ℕ) [NeZero G]
    (ψ f ω : ZMod G × ZMod G → ℝ) (c : Euc 1) :
    ∑ p : ZMod G × ZMod G, navierStokesVorticityField G (discreteCurlStreamVel G ψ) f ω c p =
      ∑ p : ZMod G × ZMod G, f p :=
  sum_navierStokesVorticityField_of_discreteDiv_eq_zero G
    (discreteDiv_discreteCurlStreamVel_eq_zero G ψ) f ω c

/-- Smoothness (`C^∞`) of `navierStokesVorticityField G v f · c` with respect to vorticity `ω`. -/
theorem contDiff_navierStokesVorticityField_fst (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f : ZMod G × ZMod G → ℝ) (c : Euc 1) :
    ContDiff ℝ ⊤ (fun ω : ZMod G × ZMod G → ℝ ↦ navierStokesVorticityField G v f ω c) := by
  rw [contDiff_pi]
  intro ⟨i, j⟩
  simp_rw [navierStokesVorticityField_stencil]
  exact (((((contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) (i, j + 1)).sub
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i, j)))).add
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) (i + 1, j)).sub
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i, j))))).neg).add
    (contDiff_const.mul (((((contDiff_apply ℝ (fun _ ↦ ℝ) (i, j + 1)).add
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i, j - 1))).add
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i + 1, j))).add
      (contDiff_apply ℝ (fun _ ↦ ℝ) (i - 1, j))).sub
      (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) (i, j)))))).add contDiff_const)

/-- Smoothness (`C^∞`) of `navierStokesVorticityField G v f ω` with respect to viscosity `c`. -/
theorem contDiff_navierStokesVorticityField_snd (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f ω : ZMod G × ZMod G → ℝ) :
    ContDiff ℝ ⊤ (navierStokesVorticityField G v f ω) := by
  rw [contDiff_pi]
  intro p
  simp_rw [navierStokesVorticityField_apply]
  exact (contDiff_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.mul contDiff_const)).add contDiff_const

/-- Exactness of first-order Taylor expansion of `navierStokesVorticityField` wrt viscosity `c`
due to affine dependence on `ν = c 0`. -/
theorem taylor1_navierStokesVorticityField_snd (G : ℕ) [NeZero G]
    (v : ZMod G × ZMod G → Euc 2) (f ω : ZMod G × ZMod G → ℝ) (c_e c_j : Euc 1) :
    navierStokesVorticityField G v f ω c_j +
        fderiv ℝ (navierStokesVorticityField G v f ω) c_j (c_e - c_j) =
      navierStokesVorticityField G v f ω c_e := by
  let a : ZMod G × ZMod G → ℝ := fun p ↦ -(discreteAdvection G v ω p) + f p
  let L : Euc 1 →L[ℝ] (ZMod G × ZMod G → ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (fun p ↦ -(periodicLaplacian2D G *ᵥ ω) p)
  have haff : ∀ c : Euc 1, navierStokesVorticityField G v f ω c = a + L c := fun c ↦ by
    ext p
    simp only [navierStokesVorticityField_apply, Pi.add_apply, a, L,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hd : HasFDerivAt (navierStokesVorticityField G v f ω) L c_j := by
    rw [funext haff]
    have h0 := (hasFDerivAt_const a c_j).add L.hasFDerivAt
    rwa [zero_add] at h0
  rw [hd.fderiv, haff c_j, haff c_e, map_sub]
  abel

/-! ### Appendix B.9 `32 × 32` configuration, viscosity grids, and joint non-vacuity witness -/

/-- Spatial grid dimension `G = 32` (`32 × 32`) of the Appendix B.9 Navier–Stokes benchmark. -/
abbrev nsGridSize : ℕ := 32

/-- Time horizon `T = 10` (`t ∈ [0, 10]`) of the Appendix B.9 Navier–Stokes benchmark. -/
def nsTimeHorizon : ℝ := 10

/-- Time-step size `Δt = 1` of the Appendix B.9 Navier–Stokes benchmark. -/
def nsStepSize : ℝ := 1

/-- Five meta-training viscosities `{8e-4, 9e-4, 1.0e-3, 1.1e-3, 1.2e-3}` (`main.tex:1900`). -/
def nsTrainViscosities : Fin 5 → ℝ := ![8e-4, 9e-4, 1.0e-3, 1.1e-3, 1.2e-3]

/-- Four adaptation viscosities `{8.5e-4, 9.5e-4, 1.05e-3, 1.15e-3}` (`main.tex:1900`). -/
def nsAdaptViscosities : Fin 4 → ℝ := ![8.5e-4, 9.5e-4, 1.05e-3, 1.15e-3]

/-- Every Appendix B.9 meta-training viscosity is strictly positive. -/
theorem nsTrainViscosities_pos (e : Fin 5) : 0 < nsTrainViscosities e := by
  fin_cases e <;> norm_num [nsTrainViscosities]

/-- Every Appendix B.9 adaptation viscosity is strictly positive. -/
theorem nsAdaptViscosities_pos (a : Fin 4) : 0 < nsAdaptViscosities a := by
  fin_cases a <;> norm_num [nsAdaptViscosities]

/-- Joint non-vacuity witness for Appendix B.9 Navier–Stokes on the `32 × 32` periodic grid and in
continuous 2D planar flow across every training/adaptation viscosity:
1. A nontrivial periodic streamfunction `ψ₀` on `ZMod 32 × ZMod 32` generates a nonzero,
   discretely divergence-free velocity `v₀ = discreteCurlStreamVel 32 ψ₀` with nonzero Poisson
   vorticity `ω₀ = discreteVorticity 32 v₀ = periodicLaplacian2D 32 *ᵥ ψ₀`, nonzero unforced
   semi-discrete vector field `navierStokesVorticityField 32 v₀ 0 ω₀ c`, and exact zero spatial
   vorticity sum for every viscosity in `nsTrainViscosities` and `nsAdaptViscosities`.
2. In continuous `ℝ²`, `taylorGreenVel ν` and `taylorGreenVorticity ν` satisfy
   `IsVorticityTransport2D ν 0 univ univ` and `IsClassicalNavierStokesOn ν 0 univ univ` with
   `taylorGreenVorticity ν (0, 0) = 2 ≠ 0` for every viscosity in `nsTrainViscosities` and
   `nsAdaptViscosities`. -/
theorem exists_nontrivial_ns32_witness :
    ∃ (ψ₀ : ZMod nsGridSize × ZMod nsGridSize → ℝ),
      let v₀ := discreteCurlStreamVel nsGridSize ψ₀
      let ω₀ := discreteVorticity nsGridSize v₀
      v₀ ≠ 0 ∧
        discreteDiv nsGridSize v₀ = 0 ∧
        ω₀ = periodicLaplacian2D nsGridSize *ᵥ ψ₀ ∧
        ω₀ (0, 0) = 4 ∧
        (∀ ν ∈ Set.range nsTrainViscosities ∪ Set.range nsAdaptViscosities,
          0 < ν ∧
          navierStokesVorticityField nsGridSize v₀ 0 ω₀ (WithLp.toLp 2 ![ν]) ≠ 0 ∧
          (∑ p : ZMod nsGridSize × ZMod nsGridSize,
            navierStokesVorticityField nsGridSize v₀ 0 ω₀ (WithLp.toLp 2 ![ν]) p = 0) ∧
          IsVorticityTransport2D ν 0 Set.univ Set.univ
            (taylorGreenVel ν) (taylorGreenVorticity ν) ∧
          IsClassicalNavierStokesOn ν 0 Set.univ Set.univ
            (taylorGreenVel ν) (taylorGreenPressure ν) ∧
          taylorGreenVorticity ν (0, 0) = 2) := by
  let ψ₀ : ZMod nsGridSize × ZMod nsGridSize → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  let v₀ := discreteCurlStreamVel nsGridSize ψ₀
  let ω₀ := discreteVorticity nsGridSize v₀
  have hv0_ne : v₀ ≠ 0 := by
    intro h
    have h0 : v₀ (0, 0) 1 = 0 := by simp [h]
    have hval : v₀ (0, 0) 1 = -1 := by
      simp [v₀, discreteCurlStreamVel_apply_one, periodicBackwardDiffX_mulVec, ψ₀,
        show ((0 : ZMod 32), (-1 : ZMod 32)) ≠ (0, 0) by decide]
    linarith
  have hω0_eq : ω₀ = periodicLaplacian2D nsGridSize *ᵥ ψ₀ :=
    discreteVorticity_discreteCurlStreamVel_eq_periodicLaplacian2D nsGridSize ψ₀
  have hω0_00 : ω₀ (0, 0) = 4 := by
    rw [hω0_eq, periodicLaplacian2D_mulVec]
    simp [ψ₀,
      show ((0 : ZMod 32), (1 : ZMod 32)) ≠ (0, 0) by decide,
      show ((0 : ZMod 32), (-1 : ZMod 32)) ≠ (0, 0) by decide,
      show ((1 : ZMod 32), (0 : ZMod 32)) ≠ (0, 0) by decide,
      show ((-1 : ZMod 32), (0 : ZMod 32)) ≠ (0, 0) by decide]
  have hfield_ne : ∀ ν : ℝ, 0 < ν →
      navierStokesVorticityField nsGridSize v₀ 0 ω₀ (WithLp.toLp 2 ![ν]) ≠ 0 := fun ν hν h ↦ by
    have h00 := congrFun h (0, 0)
    have hv00_0 : v₀ (0, 0) 0 = 1 := by
      simp [v₀, discreteCurlStreamVel_apply_zero, periodicBackwardDiffY_mulVec, ψ₀,
        show ((-1 : ZMod 32), (0 : ZMod 32)) ≠ (0, 0) by decide]
    have hv00_1 : v₀ (0, 0) 1 = -1 := by
      simp [v₀, discreteCurlStreamVel_apply_one, periodicBackwardDiffX_mulVec, ψ₀,
        show ((0 : ZMod 32), (-1 : ZMod 32)) ≠ (0, 0) by decide]
    have hω0_01 : ω₀ (0, 1) = -1 := by
      rw [hω0_eq, periodicLaplacian2D_mulVec]
      dsimp only [ψ₀]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      norm_num
    have hω0_10 : ω₀ (1, 0) = -1 := by
      rw [hω0_eq, periodicLaplacian2D_mulVec]
      dsimp only [ψ₀]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)]
      norm_num
    have hω0_m10 : ω₀ (-1, 0) = -1 := by
      rw [hω0_eq, periodicLaplacian2D_mulVec]
      dsimp only [ψ₀]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_right (by decide)]
      norm_num
    have hω0_0m1 : ω₀ (0, -1) = -1 := by
      rw [hω0_eq, periodicLaplacian2D_mulVec]
      dsimp only [ψ₀]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      norm_num
    rw [navierStokesVorticityField_stencil] at h00
    simp only [Pi.zero_apply, Matrix.cons_val_zero, zero_add, zero_sub, hv00_0, hv00_1,
      hω0_00, hω0_01, hω0_10, hω0_m10, hω0_0m1, add_zero] at h00
    linarith
  refine ⟨ψ₀, hv0_ne, discreteDiv_discreteCurlStreamVel_eq_zero nsGridSize ψ₀, hω0_eq, hω0_00, ?_⟩
  rintro ν (⟨e, rfl⟩ | ⟨a, rfl⟩)
  · have hν_pos := nsTrainViscosities_pos e
    exact ⟨hν_pos, hfield_ne _ hν_pos, by
      simpa [ω₀] using sum_navierStokesVorticityField_curlStreamVel nsGridSize ψ₀ 0 ω₀
        (WithLp.toLp 2 ![nsTrainViscosities e]),
      (isVorticityTransport2D_taylorGreen _).1,
      taylorGreen_isClassicalNavierStokesOn _,
      taylorGreenVorticity_zero_zero _⟩
  · have hν_pos := nsAdaptViscosities_pos a
    exact ⟨hν_pos, hfield_ne _ hν_pos, by
      simpa [ω₀] using sum_navierStokesVorticityField_curlStreamVel nsGridSize ψ₀ 0 ω₀
        (WithLp.toLp 2 ![nsAdaptViscosities a]),
      (isVorticityTransport2D_taylorGreen _).1,
      taylorGreen_isClassicalNavierStokesOn _,
      taylorGreenVorticity_zero_zero _⟩

end Papers.arxiv_2405_02154
end
