module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v1), https://arxiv.org/abs/2402.14267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dually Flat Information Geometry and Bregman Divergence

This module formalizes the differential-geometric and statistical-mechanical foundations of
dually flat manifolds of equilibrium states (`arXiv:2402.14267v1`, Section 2):

- **Hessian metric and conjugate connections**: given a smooth strictly convex potential `φ` on an
  open convex domain `Ω` in a real Banach space `E`, we define the Hessian Riemannian metric
  `hessMetric φ θ u v = fderiv ℝ (fderiv ℝ φ) θ u v`, the primal flat connection `primalConn`,
  and the dual connection `dualConn`, proving the dual-connection compatibility identity
  `X[g(Y, Z)] = g(∇_X Y, Z) + g(Y, ∇*_X Z)` and the coincidence `∇ = ∇*` (Levi-Civita connection)
  when the cubic form vanishes.
- **Legendre transform and Bregman divergence**: using `bregmanDivergence` from
  `PaperLib.Analysis.FormalizedPaper.BregmanDivergence`, we define the conjugate potential
  `legendrePot φ θ = fderiv ℝ φ θ θ - φ θ`, prove domain-restricted nonnegativity, strict
  positivity off the diagonal `p ≠ q`, and Legendre-dual symmetry `D_φ(p ‖ q) = D_ψ(Dφ q ‖ Dφ p)`.
- **Amari–Chentsov cubic tensor**: we define `amariChentsov φ θ u v w = -(∇*_u g)(v, w)` and prove
  its third-derivative representation `D³φ(θ)(u, v, w)` as well as its dual representation
  `-D³ψ(η)(u, v, w)` along a Legendre diffeomorphism.
- **General Gibbs exponential families**: for any measurable space `𝒳` with base measure `μ`,
  carrier density `a`, and observable `T : 𝒳 → Fin q → ℝ` (reusing `ProbabilityTheory.logPartition`,
  `expFamilyMeasure`, `expFamilyMeanParam`, `expFamilyCovMatrix` from
  `PaperLib.Statistics.ExponentialFamily.Basic`), we prove equality of the Legendre negentropy
  `gibbsNegEntropy μ a T Ω` with relative Shannon entropy and `InformationTheory.klDiv`, smooth
  Legendre inversion under `IsMinimalExpFamily`, and `D_{-S}(θ₁ ‖ θ₂) = D_ψ(η₂ ‖ η₁) = D_KL`.

## Main declarations

- `Papers.arxiv_2402_14267.hessMetric`, `Papers.arxiv_2402_14267.hessMetric_symm`:
  Hessian Riemannian metric tensor and its symmetry.
- `Papers.arxiv_2402_14267.primalConn`, `Papers.arxiv_2402_14267.dualConn`,
  `Papers.arxiv_2402_14267.dirDerivMetric`,
  `Papers.arxiv_2402_14267.dual_connection_compatibility`:
  primal and dual connections satisfying `X[g(Y, Z)] = g(∇_X Y, Z) + g(Y, ∇*_X Z)`.
- `Papers.arxiv_2402_14267.legendrePot`,
  `Papers.arxiv_2402_14267.bregmanDivergence_nonneg`,
  `Papers.arxiv_2402_14267.bregmanDivergence_eq_zero_iff`,
  `Papers.arxiv_2402_14267.bregmanDivergence_legendre_dual`:
  Legendre transform and domain-`Ω` Bregman divergence properties.
- `Papers.arxiv_2402_14267.amariChentsov`,
  `Papers.arxiv_2402_14267.amariChentsov_eq_thirdFDeriv`,
  `Papers.arxiv_2402_14267.amariChentsovDual`:
  Amari–Chentsov tensor `C = -∇* g` in primal and dual potentials.
- `Papers.arxiv_2402_14267.gibbsNegEntropy`,
  `Papers.arxiv_2402_14267.hasFDerivAt_gibbsNegEntropy`,
  `Papers.arxiv_2402_14267.expFamily_legendre_eq_neg_entropy`,
  `Papers.arxiv_2402_14267.expFamily_legendre_eq_klDiv`,
  `Papers.arxiv_2402_14267.expFamily_bregmanDivergence_eq_klDiv`,
  `Papers.arxiv_2402_14267.bregmanDivergence_gibbsNegEntropy_eq_klDiv`,
  `Papers.arxiv_2402_14267.gaussianLoc_gibbs_witness`:
  general-measure Gibbs exponential family identities and continuous non-vacuity witness.

## Source correspondence

- `drafta.tex` (`arXiv:2402.14267v1`, Section 2 `\label{sec:DG}`):
  - `\label{eq:dfe}`: `dual_connection_compatibility`.
  - `\label{eq:Gibbs}`: `expFamilyMeasure_tilted_eq`, `expFamily_legendre_eq_klDiv`.
  - `\label{eq:phi}`: `ProbabilityTheory.hasFDerivAt_logPartition`, `gibbsNegEntropy`,
    `hasFDerivAt_gibbsNegEntropy`, `expFamily_legendre_eq_neg_entropy`.
  - `\label{eq:D}`: `bregmanDivergence_nonneg`, `bregmanDivergence_eq_zero_iff`,
    `bregmanDivergence_legendre_dual`, `expFamily_bregmanDivergence_eq_klDiv`,
    `bregmanDivergence_gibbsNegEntropy_eq_klDiv`.
  - Section 5 `\label{sec:GR}` (`C := -\nabla^* g` and
    `C^{ijk} = -\partial^i\partial^j\partial^k\psi`):
    `amariChentsov`, `amariChentsov_eq_thirdFDeriv`, `amariChentsovDual`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2402_14267

section HessianDualGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian metric tensor `g_θ(u, v) = D²φ(θ)(u, v)` induced by a potential `φ : E → ℝ` at
`θ : E`. -/
noncomputable def hessMetric (φ : E → ℝ) (θ u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) θ u v

/-- Definitional unfolding of `hessMetric`. -/
theorem hessMetric_def (φ : E → ℝ) (θ u v : E) :
    hessMetric φ θ u v = fderiv ℝ (fderiv ℝ φ) θ u v := by rw [hessMetric]

/-- Symmetry of the Hessian metric `g_θ(u, v) = g_θ(v, u)` at any `C²` point of `φ`. -/
theorem hessMetric_symm {φ : E → ℝ} {θ : E} (hφ : ContDiffAt ℝ 2 φ θ) (u v : E) :
    hessMetric φ θ u v = hessMetric φ θ v u :=
  (hφ.isSymmSndFDerivAt (by norm_num)).eq u v

/-- The primal flat connection `∇_X Y` in affine `θ`-coordinates, where the Christoffel symbols
vanish: `(∇_X Y)(θ) = DY(θ)(X(θ))`. -/
noncomputable def primalConn (X Y : E → E) (θ : E) : E :=
  fderiv ℝ Y θ (X θ)

/-- Definitional unfolding of `primalConn`. -/
theorem primalConn_def (X Y : E → E) (θ : E) :
    primalConn X Y θ = fderiv ℝ Y θ (X θ) := by rw [primalConn]

/-- The third Fréchet directional derivative `D³φ(θ)(u, v, w)` of `φ` at `θ`. -/
noncomputable def thirdFDeriv (φ : E → ℝ) (θ u v w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ u v w

/-- Definitional unfolding of `thirdFDeriv`. -/
theorem thirdFDeriv_def (φ : E → ℝ) (θ u v w : E) :
    thirdFDeriv φ θ u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ u v w := by rw [thirdFDeriv]

/-- Directional derivative `X[g(Y, Z)](θ)` of the metric pairing `g(Y, Z)` along a vector field `X`
for a `C³` potential `φ` and `C¹` vector fields `Y, Z`. -/
noncomputable def dirDerivMetric (φ : E → ℝ) (X Y Z : E → E) (θ : E) : ℝ :=
  thirdFDeriv φ θ (X θ) (Y θ) (Z θ) +
    hessMetric φ θ (primalConn X Y θ) (Z θ) +
    hessMetric φ θ (Y θ) (primalConn X Z θ)

/-- Definitional unfolding of `dirDerivMetric`. -/
theorem dirDerivMetric_def (φ : E → ℝ) (X Y Z : E → E) (θ : E) :
    dirDerivMetric φ X Y Z θ =
      thirdFDeriv φ θ (X θ) (Y θ) (Z θ) +
        hessMetric φ θ (primalConn X Y θ) (Z θ) +
        hessMetric φ θ (Y θ) (primalConn X Z θ) := by rw [dirDerivMetric]

/-- `dirDerivMetric φ X Y Z θ` equals the Fréchet derivative of `p ↦ hessMetric φ p (Y p) (Z p)`
in direction `X θ` when `φ` is `C³` and `Y, Z` are differentiable at `θ`. -/
theorem hasFDerivAt_hessMetric_pair {φ : E → ℝ} {Y Z : E → E} {θ : E}
    (hφ : ContDiffAt ℝ 3 φ θ) (hY : DifferentiableAt ℝ Y θ) (hZ : DifferentiableAt ℝ Z θ) :
    HasFDerivAt (fun p ↦ hessMetric φ p (Y p) (Z p))
      ((((fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ).flip (Y θ) +
        (fderiv ℝ (fderiv ℝ φ) θ).comp (fderiv ℝ Y θ)).flip (Z θ)) +
        (fderiv ℝ (fderiv ℝ φ) θ (Y θ)).comp (fderiv ℝ Z θ)) θ := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) θ := by
    have hcd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) θ := by
      have : (3 : WithTop ℕ∞) = 1 + 2 := by norm_num
      rw [this] at hφ
      exact (hφ.fderiv_right (by norm_num)).fderiv_right le_rfl
    exact hcd.differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun p ↦ fderiv ℝ (fderiv ℝ φ) p (Y p))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ).flip (Y θ) +
        (fderiv ℝ (fderiv ℝ φ) θ).comp (fderiv ℝ Y θ)) θ :=
    (HasFDerivAt.clm_apply hd2.hasFDerivAt hY.hasFDerivAt).congr_fderiv (add_comm _ _)
  exact (HasFDerivAt.clm_apply h1 hZ.hasFDerivAt).congr_fderiv (add_comm _ _)

/-- Dual connection `∇*_X Y` induced by a nondegenerate metric inverse `gInv θ : (E →L[ℝ] ℝ) → E`
satisfying `g_θ(gInv θ α, v) = α v`: in `θ`-coordinates,
`(∇*_X Y)(θ) = (∇_X Y)(θ) + gInv θ (D³φ(θ)(X θ, Y θ, ·))`. -/
noncomputable def dualConn (φ : E → ℝ) (gInv : E → (E →L[ℝ] ℝ) → E)
    (X Y : E → E) (θ : E) : E :=
  primalConn X Y θ + gInv θ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Y θ))

/-- Definitional unfolding of `dualConn`. -/
theorem dualConn_def (φ : E → ℝ) (gInv : E → (E →L[ℝ] ℝ) → E)
    (X Y : E → E) (θ : E) :
    dualConn φ gInv X Y θ =
      primalConn X Y θ + gInv θ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Y θ)) := by
  rw [dualConn]

/-- **Dual connection compatibility identity** (`arXiv:2402.14267v1`, Eq. `(2)`):
`X[g(Y, Z)] = g(∇_X Y, Z) + g(Y, ∇*_X Z)`. -/
theorem dual_connection_compatibility {φ : E → ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {θ : E} (hφ : ContDiffAt ℝ 3 φ θ)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ θ (gInv θ α) v = α v)
    (X Y Z : E → E) :
    dirDerivMetric φ X Y Z θ =
      hessMetric φ θ (primalConn X Y θ) (Z θ) +
        hessMetric φ θ (Y θ) (dualConn φ gInv X Z θ) := by
  have hφ2 : ContDiffAt ℝ 2 φ θ := hφ.of_le (by norm_num)
  have hadd : hessMetric φ θ (Y θ) (dualConn φ gInv X Z θ) =
      hessMetric φ θ (Y θ) (primalConn X Z θ) +
        hessMetric φ θ (Y θ) (gInv θ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Z θ))) := by
    simp only [dualConn_def, hessMetric_def, map_add]
  have hsym1 : hessMetric φ θ (Y θ) (gInv θ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Z θ))) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Z θ) (Y θ) := by
    rw [hessMetric_symm hφ2, hgInv]
  have hsym3 : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) (Z θ) (Y θ) =
      thirdFDeriv φ θ (X θ) (Y θ) (Z θ) := by
    have hnhds : ∀ᶠ p in 𝓝 θ, IsSymmSndFDerivAt ℝ φ p := by
      have hopen : ∀ᶠ p in 𝓝 θ, ContDiffAt ℝ 2 φ p := hφ2.eventually (by norm_num)
      exact hopen.mono fun p hp ↦ hp.isSymmSndFDerivAt (by norm_num)
    have hev : (fun p ↦ fderiv ℝ (fderiv ℝ φ) p (Z θ) (Y θ)) =ᶠ[𝓝 θ]
        (fun p ↦ fderiv ℝ (fderiv ℝ φ) p (Y θ) (Z θ)) :=
      hnhds.mono fun p hp ↦ hp.eq (Z θ) (Y θ)
    have hfd_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (X θ)) hev.fderiv_eq
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) θ := by
      have hcd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ φ)) θ := by
        have : (3 : WithTop ℕ∞) = 1 + 2 := by norm_num
        rw [this] at hφ
        exact (hφ.fderiv_right (by norm_num)).fderiv_right le_rfl
      exact hcd.differentiableAt (by norm_num)
    have hL : ∀ u v : E, fderiv ℝ (fun p ↦ fderiv ℝ (fderiv ℝ φ) p u v) θ (X θ) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ (X θ) u v := by
      intro u v
      have h1 := (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const u θ)).clm_apply
        (hasFDerivAt_const v θ)
      rw [h1.fderiv]
      simp
    rw [hL (Z θ) (Y θ), hL (Y θ) (Z θ)] at hfd_eq
    simpa [thirdFDeriv_def] using hfd_eq
  rw [dirDerivMetric_def, hadd, hsym1, hsym3]
  ring

/-- When the third derivative of `φ` vanishes at `θ` (quadratic potential), the primal and dual
connections coincide (`∇ = ∇*`) and are metric-compatible (Levi-Civita connection of `g`). -/
theorem primalConn_eq_dualConn_of_thirdFDeriv_eq_zero {φ : E → ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {θ : E} (h0 : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ = 0) (hgInv0 : gInv θ 0 = 0)
    (X Y : E → E) :
    primalConn X Y θ = dualConn φ gInv X Y θ := by
  simp [dualConn_def, h0, hgInv0]

/-- **Amari–Chentsov cubic tensor** `C := -∇* g` (`arXiv:2402.14267v1`, Section 5):
`C_θ(u, v, w) = -((∇*_u g)(v, w))`. -/
noncomputable def amariChentsov (φ : E → ℝ) (gInv : E → (E →L[ℝ] ℝ) → E)
    (θ u v w : E) : ℝ :=
  -(dirDerivMetric φ (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) θ -
    hessMetric φ θ (dualConn φ gInv (fun _ ↦ u) (fun _ ↦ v) θ) w -
    hessMetric φ θ v (dualConn φ gInv (fun _ ↦ u) (fun _ ↦ w) θ))

/-- Definitional unfolding of `amariChentsov`. -/
theorem amariChentsov_def (φ : E → ℝ) (gInv : E → (E →L[ℝ] ℝ) → E)
    (θ u v w : E) :
    amariChentsov φ gInv θ u v w =
      -(dirDerivMetric φ (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) θ -
        hessMetric φ θ (dualConn φ gInv (fun _ ↦ u) (fun _ ↦ v) θ) w -
        hessMetric φ θ v (dualConn φ gInv (fun _ ↦ u) (fun _ ↦ w) θ)) := by
  rw [amariChentsov]

/-- In primal `θ`-coordinates, the Amari–Chentsov tensor `C = -∇* g` equals `D³φ(θ)(u, v, w)`. -/
theorem amariChentsov_eq_thirdFDeriv {φ : E → ℝ} {gInv : E → (E →L[ℝ] ℝ) → E}
    {θ : E} (hφ : ContDiffAt ℝ 3 φ θ)
    (hgInv : ∀ (α : E →L[ℝ] ℝ) (v : E), hessMetric φ θ (gInv θ α) v = α v)
    (u v w : E) :
    amariChentsov φ gInv θ u v w = thirdFDeriv φ θ u v w := by
  have hcomp := dual_connection_compatibility hφ hgInv (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w)
  have hd : hessMetric φ θ (dualConn φ gInv (fun _ ↦ u) (fun _ ↦ v) θ) w =
      hessMetric φ θ (primalConn (fun _ ↦ u) (fun _ ↦ v) θ) w +
        thirdFDeriv φ θ u v w := by
    rw [dualConn_def, hessMetric_def, map_add, add_apply]
    change hessMetric φ θ (primalConn (fun _ ↦ u) (fun _ ↦ v) θ) w +
      hessMetric φ θ (gInv θ (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) θ u v)) w = _
    rw [hgInv]
    rfl
  rw [amariChentsov_def, hcomp, hd]
  ring

/-- In dual `η`-coordinates with conjugate potential `ψ` (`C^{ijk} = -∂^i ∂^j ∂^k ψ`,
Sec. 5, `drafta.tex:527`), evaluating `-D³ψ(η)(u, v, w)` recovers the dual Amari–Chentsov form. -/
noncomputable def amariChentsovDual (ψ : E → ℝ) (η u v w : E) : ℝ :=
  -thirdFDeriv ψ η u v w

/-- Definitional unfolding of `amariChentsovDual`. -/
theorem amariChentsovDual_def (ψ : E → ℝ) (η u v w : E) :
    amariChentsovDual ψ η u v w = -thirdFDeriv ψ η u v w := by
  rw [amariChentsovDual]

end HessianDualGeometry

section BregmanLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Legendre transform `ψ(η(θ)) = ⟨θ, η(θ)⟩ - φ(θ)`
(`arXiv:2402.14267v1`, Eq. `(5)`, `drafta.tex:203–210`). -/
noncomputable def legendrePot (φ : E → ℝ) (θ : E) : ℝ :=
  fderiv ℝ φ θ θ - φ θ

/-- Definitional unfolding of `legendrePot`. -/
theorem legendrePot_def (φ : E → ℝ) (θ : E) :
    legendrePot φ θ = fderiv ℝ φ θ θ - φ θ := by rw [legendrePot]

/-- Legendre-potential form of `bregmanDivergence`:
`D_φ(p ‖ q) = φ(p) + ψ(q) - Dφ(q)(p)` (`arXiv:2402.14267v1`, Eq. `(6)`). -/
theorem bregmanDivergence_eq_add_legendrePot (φ : E → ℝ) (p q : E) :
    bregmanDivergence φ p q = φ p + legendrePot φ q - fderiv ℝ φ q p := by
  rw [bregmanDivergence_def, legendrePot_def, map_sub]
  ring

/-- **Nonnegativity of Bregman divergence** for a convex differentiable potential `φ` on a
convex set `Ω`. -/
theorem bregmanDivergence_nonneg {φ : E → ℝ} {Ω : Set E} (hconv : ConvexOn ℝ Ω φ)
    {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) (hdiff : DifferentiableAt ℝ φ q) :
    0 ≤ bregmanDivergence φ p q := by
  rw [bregmanDivergence_def]
  have hd0 : HasDerivAt (fun t : ℝ ↦ φ (q + t • (p - q))) (fderiv ℝ φ q (p - q)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ q + t • (p - q)) (p - q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p - q)).const_add q
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using hdiff.hasFDerivAt) hline
  have hsl_pos : Tendsto (fun t : ℝ ↦ (φ (q + t • (p - q)) - φ q) / t)
      (𝓝[>] 0) (𝓝 (fderiv ℝ φ q (p - q))) := by
    have h1 := hd0.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx))
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ (q + t • (p - q)) - φ q) / t ≤ φ p - φ q := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : q + t • (p - q) = (1 - t) • q + t • p := by module
    have hc := hconv.2 hq hp (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hcomb] at hc
    simp only [smul_eq_mul] at hc
    rw [div_le_iff₀ ht.1]
    linarith
  have hle : fderiv ℝ φ q (p - q) ≤ φ p - φ q :=
    le_of_tendsto hsl_pos hev_pos
  linarith

/-- **Strict positivity of Bregman divergence** (`D(p ‖ q) > 0` for `p ≠ q`) for a strictly convex
differentiable potential `φ` on a convex set `Ω`. -/
theorem bregmanDivergence_pos_of_ne {φ : E → ℝ} {Ω : Set E} (hconv : StrictConvexOn ℝ Ω φ)
    {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) (hpq : p ≠ q) (hdiff : DifferentiableAt ℝ φ q) :
    0 < bregmanDivergence φ p q := by
  let m : E := (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p
  have hm_mem : m ∈ Ω := hconv.1 hq hp (by norm_num) (by norm_num) (by norm_num)
  have hstrict : φ m < (1 / 2 : ℝ) * φ q + (1 / 2 : ℝ) * φ p :=
    hconv.2 hq hp hpq.symm (by norm_num) (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ bregmanDivergence φ m q :=
    bregmanDivergence_nonneg hconv.convexOn hm_mem hq hdiff
  rw [bregmanDivergence_def] at hnonneg ⊢
  have hm_sub : m - q = (1 / 2 : ℝ) • (p - q) := by
    dsimp [m]; module
  rw [hm_sub, map_smul, smul_eq_mul] at hnonneg
  linarith

/-- **Identity of indiscernibles for Bregman divergence** (`arXiv:2402.14267v1`, Section 2):
`D(p ‖ q) = 0 ↔ p = q`. -/
theorem bregmanDivergence_eq_zero_iff {φ : E → ℝ} {Ω : Set E} (hconv : StrictConvexOn ℝ Ω φ)
    {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) (hdiff : DifferentiableAt ℝ φ q) :
    bregmanDivergence φ p q = 0 ↔ p = q := by
  constructor
  · intro h0
    by_contra hpq
    exact (bregmanDivergence_pos_of_ne hconv hp hq hpq hdiff).ne' h0
  · rintro rfl
    exact bregmanDivergence_self φ p

/-- **Legendre-dual symmetry of Bregman divergence** (`arXiv:2402.14267v1`, Eq. `(6)`):
if `ψ` is the Legendre dual of `φ` at `p, q` (`φ x + ψ (Dφ x) = Dφ x (x)`) and
`Dψ (Dφ p) (Dφ q - Dφ p) = (Dφ q - Dφ p) p`, then `D_φ(p ‖ q) = D_ψ(Dφ q ‖ Dφ p)`. -/
theorem bregmanDivergence_legendre_dual {φ : E → ℝ} {ψ : (E →L[ℝ] ℝ) → ℝ} {p q : E}
    (hp : φ p + ψ (fderiv ℝ φ p) = fderiv ℝ φ p p)
    (hq : φ q + ψ (fderiv ℝ φ q) = fderiv ℝ φ q q)
    (hdψ : fderiv ℝ ψ (fderiv ℝ φ p) (fderiv ℝ φ q - fderiv ℝ φ p) =
      (fderiv ℝ φ q - fderiv ℝ φ p) p) :
    bregmanDivergence φ p q = bregmanDivergence ψ (fderiv ℝ φ q) (fderiv ℝ φ p) := by
  rw [bregmanDivergence_def, bregmanDivergence_def, hdψ]
  simp only [sub_apply, map_sub]
  linarith

/-- Coordinate-space **Legendre-dual symmetry of Bregman divergence** on `Fin n → ℝ`
(`arXiv:2402.14267v1`, Eq. `(6)`). -/
theorem bregmanDivergence_legendre_dual_fin {n : ℕ} {φ ψ : (Fin n → ℝ) → ℝ}
    {p q ηp ηq : Fin n → ℝ}
    (hdφ_q : HasFDerivAt φ
      (∑ j : Fin n, ηq j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) q)
    (hdψ_p : HasFDerivAt ψ
      (∑ j : Fin n, p j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) ηp)
    (hp : φ p + ψ ηp = ∑ j : Fin n, ηp j * p j)
    (hq : φ q + ψ ηq = ∑ j : Fin n, ηq j * q j) :
    bregmanDivergence φ p q = bregmanDivergence ψ ηq ηp := by
  rw [bregmanDivergence_def, bregmanDivergence_def, hdφ_q.fderiv, hdψ_p.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, p x * ηq x = ∑ x : Fin n, ηq x * p x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ x : Fin n, p x * ηp x = ∑ x : Fin n, ηp x * p x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

end BregmanLegendre

section GibbsExponentialFamily

open ProbabilityTheory

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}

private lemma integral_exp_sub_expFamilyMeasure {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ naturalParamDomain μ a T)
    (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    Integrable (fun x ↦ Real.exp (∑ j : Fin q, (η₁ j - η₂ j) * T x j))
        (expFamilyMeasure μ a T η₂) ∧
      ∫ x, Real.exp (∑ j : Fin q, (η₁ j - η₂ j) * T x j) ∂expFamilyMeasure μ a T η₂ =
        partitionFn μ a T η₁ / partitionFn μ a T η₂ := by
  have h_eq : (fun x ↦ expFamilyPDFReal μ a T η₂ x *
      Real.exp (∑ j : Fin q, (η₁ j - η₂ j) * T x j)) =
      fun x ↦ (partitionFn μ a T η₂)⁻¹ * expFamilyIntegrand a T η₁ x := by
    funext x
    have hsum : (∑ j : Fin q, η₂ j * T x j) + ∑ j : Fin q, (η₁ j - η₂ j) * T x j =
        ∑ j : Fin q, η₁ j * T x j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [expFamilyPDFReal_eq_div hη₂ x, expFamilyIntegrand_apply, expFamilyIntegrand_apply,
      div_eq_inv_mul, mul_assoc, mul_assoc (a x), ← Real.exp_add, hsum]
  constructor
  · rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT η₂, h_eq]
    exact hη₁.1.const_mul _
  · rw [integral_expFamilyMeasure_eq ha_meas ha_nn hT η₂, h_eq, integral_const_mul,
      ← partitionFn_def, inv_mul_eq_div]

/-- An exponential-family measure `expFamilyMeasure μ a T η₁` is the exponential tilt of
`expFamilyMeasure μ a T η₂` by `x ↦ ∑ j, (η₁ j - η₂ j) * T x j` (`arXiv:2402.14267v1`,
Eq. `(4)`). -/
theorem expFamilyMeasure_tilted_eq {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ naturalParamDomain μ a T) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    expFamilyMeasure μ a T η₁ =
      (expFamilyMeasure μ a T η₂).tilted (fun x ↦ ∑ j : Fin q, (η₁ j - η₂ j) * T x j) := by
  let g : 𝒳 → ℝ := fun x ↦ ∑ j : Fin q, (η₁ j - η₂ j) * T x j
  have hP₂_tilted := MeasureTheory.tilted_eq_withDensity_nnreal (expFamilyMeasure μ a T η₂) g
  have hint := (integral_exp_sub_expFamilyMeasure ha_meas ha_nn hT hη₁ hη₂).2
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η₂ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_expFamilyPDFReal μ ha_meas hT η₂)
  have hm2 : Measurable (fun x ↦ ENNReal.ofReal
      (Real.exp (g x) / ∫ y, Real.exp (g y) ∂expFamilyMeasure μ a T η₂)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hT))).div_const _)
  have hP₂_ofReal : (expFamilyMeasure μ a T η₂).tilted g =
      (expFamilyMeasure μ a T η₂).withDensity (fun x ↦ ENNReal.ofReal
        (Real.exp (g x) / ∫ y, Real.exp (g y) ∂expFamilyMeasure μ a T η₂)) := by
    rw [hP₂_tilted]; congr 1; funext x; exact (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hwd : (expFamilyMeasure μ a T η₂).withDensity (fun x ↦ ENNReal.ofReal
        (Real.exp (g x) / ∫ y, Real.exp (g y) ∂expFamilyMeasure μ a T η₂)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η₂ x) *
        ENNReal.ofReal (Real.exp (g x) / ∫ y, Real.exp (g y) ∂expFamilyMeasure μ a T η₂)) := by
    conv_lhs => rw [expFamilyMeasure_def]
    exact (withDensity_mul μ hm1 hm2).symm
  rw [hP₂_ofReal, hwd, expFamilyMeasure_def]
  congr 1; funext x
  rw [hint, ← ENNReal.ofReal_mul (expFamilyPDFReal_nonneg μ T η₂ (ha_nn x))]
  congr 1
  rw [expFamilyPDFReal_eq_div hη₁ x, expFamilyPDFReal_eq_div hη₂ x, expFamilyIntegrand_apply,
    expFamilyIntegrand_apply]
  have hsum : (∑ j : Fin q, η₂ j * T x j) + g x = ∑ j : Fin q, η₁ j * T x j := by
    dsimp [g]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ₁ : partitionFn μ a T η₁ ≠ 0 := hη₁.2.ne'
  have hZ₂ : partitionFn μ a T η₂ ≠ 0 := hη₂.2.ne'
  calc a x * Real.exp (∑ j : Fin q, η₁ j * T x j) / partitionFn μ a T η₁
      = (a x * (Real.exp (∑ j : Fin q, η₂ j * T x j) * Real.exp (g x))) /
          partitionFn μ a T η₁ := by rw [← Real.exp_add, hsum]
    _ = a x * Real.exp (∑ j : Fin q, η₂ j * T x j) / partitionFn μ a T η₂ *
          (Real.exp (g x) / (partitionFn μ a T η₁ / partitionFn μ a T η₂)) := by
        field_simp [hZ₁, hZ₂]

/-- Almost-everywhere formula for the log-likelihood ratio `MeasureTheory.llr` between two
exponential-family measures. -/
theorem llr_expFamilyMeasure_ae {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ naturalParamDomain μ a T) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    MeasureTheory.llr (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂) =ᵐ[
      expFamilyMeasure μ a T η₁]
      fun x ↦ (∑ j : Fin q, (η₁ j - η₂ j) * T x j) -
        (logPartition μ a T η₁ - logPartition μ a T η₂) := by
  let g : 𝒳 → ℝ := fun x ↦ ∑ j : Fin q, (η₁ j - η₂ j) * T x j
  have hprob₂ := isProbabilityMeasure_expFamilyMeasure ha_nn hη₂
  have htilted := expFamilyMeasure_tilted_eq ha_meas ha_nn hT hη₁ hη₂
  have hac : expFamilyMeasure μ a T η₁ ≪ expFamilyMeasure μ a T η₂ := by
    rw [htilted]; exact MeasureTheory.tilted_absolutelyContinuous _ g
  have hg_meas : AEMeasurable g (expFamilyMeasure μ a T η₂) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp hT)).aemeasurable
  have hg_int := (integral_exp_sub_expFamilyMeasure ha_meas ha_nn hT hη₁ hη₂)
  have hllr := MeasureTheory.llr_tilted_left (Measure.AbsolutelyContinuous.rfl (μ :=
    expFamilyMeasure μ a T η₂)) hg_int.1 hg_meas
  have hself := MeasureTheory.llr_self (expFamilyMeasure μ a T η₂)
  rw [← htilted] at hllr
  filter_upwards [hac.ae_le hllr, hac.ae_le hself] with x hx h0
  rw [hx, h0, Pi.zero_apply, add_zero, hg_int.2, Real.log_div hη₁.2.ne' hη₂.2.ne',
    logPartition_apply, logPartition_apply]

/-- Integrability of `MeasureTheory.llr` for `expFamilyMeasure` on open parameter domains. -/
theorem integrable_llr_expFamilyMeasure {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    Integrable (MeasureTheory.llr (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂))
      (expFamilyMeasure μ a T η₁) := by
  have hprob₁ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₁)
  have hsum : Integrable (fun x ↦ (∑ j : Fin q, (η₁ j - η₂ j) * T x j) -
      (logPartition μ a T η₁ - logPartition μ a T η₂)) (expFamilyMeasure μ a T η₁) :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη₁ j).const_mul _).sub
      (integrable_const _)
  exact hsum.congr (llr_expFamilyMeasure_ae ha_meas ha_nn hT (hΩ_sub hη₁) hη₂).symm

/-- Finiteness of `InformationTheory.klDiv` between exponential-family measures. -/
theorem expFamily_klDiv_ne_top {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    InformationTheory.klDiv (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂) ≠ ⊤ := by
  have hac : expFamilyMeasure μ a T η₁ ≪ expFamilyMeasure μ a T η₂ := by
    rw [expFamilyMeasure_tilted_eq ha_meas ha_nn hT (hΩ_sub hη₁) hη₂]
    exact MeasureTheory.tilted_absolutelyContinuous _ _
  exact InformationTheory.klDiv_ne_top hac
    (integrable_llr_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂)

/-- Explicit formula for `(InformationTheory.klDiv P₁ P₂).toReal` of exponential families. -/
theorem expFamily_klDiv_eq {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    (InformationTheory.klDiv (expFamilyMeasure μ a T η₁)
        (expFamilyMeasure μ a T η₂)).toReal =
      logPartition μ a T η₂ - logPartition μ a T η₁ -
        ∑ j : Fin q, expFamilyMeanParam μ a T η₁ j * (η₂ j - η₁ j) := by
  have hprob₁ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₁)
  have hprob₂ := isProbabilityMeasure_expFamilyMeasure ha_nn hη₂
  have hac : expFamilyMeasure μ a T η₁ ≪ expFamilyMeasure μ a T η₂ := by
    rw [expFamilyMeasure_tilted_eq ha_meas ha_nn hT (hΩ_sub hη₁) hη₂]
    exact MeasureTheory.tilted_absolutelyContinuous _ _
  have heq_univ : expFamilyMeasure μ a T η₁ Set.univ = expFamilyMeasure μ a T η₂ Set.univ := by
    simp [measure_univ]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac heq_univ,
    integral_congr_ae (llr_expFamilyMeasure_ae ha_meas ha_nn hT (hΩ_sub hη₁) hη₂)]
  have hint_sum : Integrable (fun x ↦ ∑ j : Fin q, (η₁ j - η₂ j) * T x j)
      (expFamilyMeasure μ a T η₁) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη₁ j).const_mul _
  rw [integral_sub hint_sum (integrable_const _),
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη₁ j).const_mul _,
    integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    ← expFamilyMeanParam_apply]
  have hsum : ∑ j : Fin q, (η₁ j - η₂ j) * expFamilyMeanParam μ a T η₁ j =
      -(∑ j : Fin q, expFamilyMeanParam μ a T η₁ j * (η₂ j - η₁ j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- **Bregman divergence of `logPartition` equals `InformationTheory.klDiv.toReal`**
(`arXiv:2402.14267v1`, Eq. `(6)`). -/
theorem expFamily_bregmanDivergence_eq_klDiv {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    bregmanDivergence (logPartition μ a T) η₂ η₁ =
      (InformationTheory.klDiv (expFamilyMeasure μ a T η₁)
        (expFamilyMeasure μ a T η₂)).toReal := by
  rw [(hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη₁).bregmanDivergence_eq,
    expFamily_klDiv_eq ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]

/-- `ℝ≥0∞` equality between `ENNReal.ofReal (bregmanDivergence (logPartition μ a T) η₂ η₁)` and
`InformationTheory.klDiv (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂)`. -/
theorem expFamily_bregmanDivergence_eq_klDiv_ennreal {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ naturalParamDomain μ a T) :
    ENNReal.ofReal (bregmanDivergence (logPartition μ a T) η₂ η₁) =
      InformationTheory.klDiv (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂) := by
  rw [expFamily_bregmanDivergence_eq_klDiv ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂,
    ENNReal.ofReal_toReal (expFamily_klDiv_ne_top ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂)]

/-- **Legendre potential of a Gibbs exponential family equals negative relative Shannon entropy**
(`arXiv:2402.14267v1`, Eq. `(5)`), expressed as `∫ log (p_η / a) ∂P_η`. -/
theorem expFamily_legendre_eq_neg_entropy {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    (∑ j : Fin q, η j * expFamilyMeanParam μ a T η j) - logPartition μ a T η =
      ∫ x, Real.log (expFamilyPDFReal μ a T η x / a x) ∂expFamilyMeasure μ a T η := by
  have hprob := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  have ha0 : expFamilyMeasure μ a T η {x | a x = 0} = 0 := by
    have hm : MeasurableSet {x : 𝒳 | a x = 0} := ha_meas (measurableSet_singleton 0)
    rw [expFamilyMeasure_def, withDensity_apply _ hm]
    refine (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp
      (measurable_expFamilyPDFReal μ ha_meas hT η)).aemeasurable).mpr ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    simp [expFamilyPDFReal_apply, hx]
  have ha_ae : ∀ᵐ x ∂expFamilyMeasure μ a T η, a x ≠ 0 := ae_iff.mpr (by simpa using ha0)
  have hae_log : (fun x ↦ Real.log (expFamilyPDFReal μ a T η x / a x)) =ᵐ[
      expFamilyMeasure μ a T η] fun x ↦ (∑ j : Fin q, η j * T x j) - logPartition μ a T η := by
    filter_upwards [ha_ae] with x hx
    rw [expFamilyPDFReal_apply, mul_div_cancel_left₀ _ hx, Real.log_exp]
  rw [integral_congr_ae hae_log]
  have hint_sum : Integrable (fun x ↦ ∑ j : Fin q, η j * T x j) (expFamilyMeasure μ a T η) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _
  rw [integral_sub hint_sum (integrable_const _),
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _,
    integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    ← expFamilyMeanParam_apply]

/-- Base-measure integral form `∫ p_η(x) log (p_η(x) / a(x)) dμ(x)` of Eq. `(5)`. -/
theorem expFamily_legendre_eq_neg_entropy_integral {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) :
    (∑ j : Fin q, η j * expFamilyMeanParam μ a T η j) - logPartition μ a T η =
      ∫ x, expFamilyPDFReal μ a T η x * Real.log (expFamilyPDFReal μ a T η x / a x) ∂μ := by
  rw [expFamily_legendre_eq_neg_entropy ha_meas ha_nn hT hΩ hΩ_sub hη,
    integral_expFamilyMeasure_eq ha_meas ha_nn hT η]

/-- When `a` defines a normalized base probability measure
`ν₀ = μ.withDensity (ENNReal.ofReal ∘ a)`, the Legendre transform `∑ η_j θ^j - ψ(η)` equals
`(InformationTheory.klDiv P_η ν₀).toReal` (`arXiv:2402.14267v1`, Eqs. `(3)` and `(5)`). -/
theorem expFamily_legendre_eq_klDiv {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) (ha_int : Integrable a μ) (ha_one : ∫ x, a x ∂μ = 1)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    let ν₀ : Measure 𝒳 := μ.withDensity (fun x ↦ ENNReal.ofReal (a x))
    (∑ j : Fin q, η j * expFamilyMeanParam μ a T η j) - logPartition μ a T η =
      (InformationTheory.klDiv (expFamilyMeasure μ a T η) ν₀).toReal := by
  intro ν₀
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all _ ha_nn), ha_one, ENNReal.ofReal_one]
  let g : 𝒳 → ℝ := fun x ↦ ∑ j : Fin q, η j * T x j
  have hg_int_base : Integrable (fun x ↦ Real.exp (g x)) ν₀ := by
    dsimp only [ν₀]
    change Integrable (fun x ↦ Real.exp (g x)) (μ.withDensity (ENNReal.ofReal ∘ a))
    rw [integrable_withDensity_iff (ENNReal.measurable_ofReal.comp ha_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hΩ_sub hη).1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Function.comp_apply, ENNReal.toReal_ofReal (ha_nn x), mul_comm]; rfl
  have hint_exp : ∫ x, Real.exp (g x) ∂ν₀ = partitionFn μ a T η := by
    dsimp only [ν₀]
    change (∫ x, Real.exp (g x) ∂μ.withDensity (ENNReal.ofReal ∘ a)) = partitionFn μ a T η
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp ha_meas)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), partitionFn_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Function.comp_apply, ENNReal.toReal_ofReal (ha_nn x), smul_eq_mul]; rfl)
  have htilted : expFamilyMeasure μ a T η = ν₀.tilted g := by
    have h1 := MeasureTheory.tilted_eq_withDensity_nnreal ν₀ g
    have hm1 : Measurable (fun x ↦ ENNReal.ofReal (a x)) := ENNReal.measurable_ofReal.comp ha_meas
    have hm2 : Measurable (fun x ↦
        ENNReal.ofReal (Real.exp (g x) / ∫ y, Real.exp (g y) ∂ν₀)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp hT))).div_const _)
    have h1_ofReal : ν₀.tilted g =
        ν₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x) / ∫ y, Real.exp (g y) ∂ν₀)) := by
      rw [h1]; congr 1; funext x; exact (ENNReal.ofReal_eq_coe_nnreal _).symm
    have hwd : ν₀.withDensity (fun x ↦
          ENNReal.ofReal (Real.exp (g x) / ∫ y, Real.exp (g y) ∂ν₀)) =
        μ.withDensity (fun x ↦ ENNReal.ofReal (a x) *
          ENNReal.ofReal (Real.exp (g x) / ∫ y, Real.exp (g y) ∂ν₀)) :=
      (withDensity_mul μ hm1 hm2).symm
    rw [h1_ofReal, hwd, expFamilyMeasure_def]; congr 1; funext x
    rw [← ENNReal.ofReal_mul (ha_nn x), hint_exp, expFamilyPDFReal_eq_div (hΩ_sub hη) x,
      expFamilyIntegrand_apply, mul_div_assoc']
  have hac : expFamilyMeasure μ a T η ≪ ν₀ := by
    rw [htilted]; exact MeasureTheory.tilted_absolutelyContinuous _ g
  have hprob := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  have hllr := MeasureTheory.llr_tilted_left (Measure.AbsolutelyContinuous.rfl (μ := ν₀))
    hg_int_base (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp hT)).aemeasurable
  have hself := MeasureTheory.llr_self ν₀
  rw [← htilted] at hllr
  have hae_llr : MeasureTheory.llr (expFamilyMeasure μ a T η) ν₀ =ᵐ[expFamilyMeasure μ a T η]
      fun x ↦ g x - logPartition μ a T η := by
    filter_upwards [hac.ae_le hllr, hac.ae_le hself] with x hx h0
    rw [hx, h0, Pi.zero_apply, add_zero, hint_exp, logPartition_apply]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp [measure_univ]),
    integral_congr_ae hae_llr]
  have hint_sum : Integrable g (expFamilyMeasure μ a T η) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _
  rw [integral_sub hint_sum (integrable_const _),
    integral_finsetSum Finset.univ fun j _ ↦
      (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _,
    integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul,
    ← expFamilyMeanParam_apply]

/-- Finite-state specialization of `expFamily_bregmanDivergence_eq_klDiv` to
`InformationTheory.discreteKLDiv`. -/
theorem expFamily_bregmanDivergence_eq_discreteKLDiv {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {w : ι → ℝ} (hw : ∀ x, 0 < w x)
    (F : ι → Fin q → ℝ) (η₁ η₂ : Fin q → ℝ) :
    bregmanDivergence (logPartition Measure.count w F) η₂ η₁ =
      InformationTheory.discreteKLDiv (expFamilyPDFReal Measure.count w F η₁)
        (expFamilyPDFReal Measure.count w F η₂) := by
  have h_dom : ∀ η : Fin q → ℝ, η ∈ naturalParamDomain Measure.count w F := fun η ↦ by
    refine ⟨Integrable.of_finite, ?_⟩
    rw [partitionFn_apply, integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact Finset.sum_pos (fun x _ ↦ mul_pos (hw x) (Real.exp_pos _)) Finset.univ_nonempty
  have ha_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  rw [expFamily_bregmanDivergence_eq_klDiv (measurable_of_countable w) ha_nn
    (measurable_of_countable F) isOpen_univ (fun η _ ↦ h_dom η) (mem_univ η₁) (h_dom η₂)]
  have hprob₁ := isProbabilityMeasure_expFamilyMeasure ha_nn (h_dom η₁)
  have hprob₂ := isProbabilityMeasure_expFamilyMeasure ha_nn (h_dom η₂)
  have hac : expFamilyMeasure Measure.count w F η₁ ≪ expFamilyMeasure Measure.count w F η₂ := by
    rw [expFamilyMeasure_tilted_eq (measurable_of_countable w) ha_nn (measurable_of_countable F)
      (h_dom η₁) (h_dom η₂)]
    exact MeasureTheory.tilted_absolutelyContinuous _ _
  have hllr_eq := llr_expFamilyMeasure_ae (measurable_of_countable w) ha_nn
    (measurable_of_countable F) (h_dom η₁) (h_dom η₂)
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp [measure_univ]),
    integral_congr_ae hllr_eq, integral_expFamilyMeasure_eq (measurable_of_countable w) ha_nn
      (measurable_of_countable F) η₁,
    integral_fintype Integrable.of_finite, InformationTheory.discreteKLDiv_eq_sum]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp1 : 0 < expFamilyPDFReal Measure.count w F η₁ x := mul_pos (hw x) (Real.exp_pos _)
  have hp2 : 0 < expFamilyPDFReal Measure.count w F η₂ x := mul_pos (hw x) (Real.exp_pos _)
  rw [Real.log_div hp1.ne' hp2.ne', expFamilyPDFReal_apply, expFamilyPDFReal_apply,
    Real.log_mul (hw x).ne' (Real.exp_ne_zero _), Real.log_mul (hw x).ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  congr 1; simp only [sub_mul, Finset.sum_sub_distrib]; ring

/-! ### Legendre-dual negentropy `-S(θ)` and inverse function theorem for minimal families -/

/-- The Gibbs negative-entropy potential `φ(θ) = -S(θ) = sup_{η ∈ Ω} (⟨η, θ⟩ - ψ(η))` on
expectation space `Fin q → ℝ` (`arXiv:2402.14267v1`, Eqs. `(5)`–`(6)`). -/
noncomputable def gibbsNegEntropy (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (Ω : Set (Fin q → ℝ)) (θ : Fin q → ℝ) : ℝ :=
  sSup (expFamilyLogLik μ a T θ '' Ω)

/-- Definitional unfolding of `gibbsNegEntropy`. -/
theorem gibbsNegEntropy_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (Ω : Set (Fin q → ℝ)) (θ : Fin q → ℝ) :
    gibbsNegEntropy μ a T Ω θ = sSup (expFamilyLogLik μ a T θ '' Ω) := by rw [gibbsNegEntropy]

/-- Evaluation of `gibbsNegEntropy` at a realized mean parameter `expFamilyMeanParam μ a T η`
(`η ∈ Ω`): `φ(θ) = ∑_j η_j θ_j - ψ(η)`. -/
theorem gibbsNegEntropy_apply_meanParam {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) :
    gibbsNegEntropy μ a T Ω (expFamilyMeanParam μ a T η) =
      (∑ j : Fin q, η j * expFamilyMeanParam μ a T η j) - logPartition μ a T η := by
  have hmax : IsMaxOn (expFamilyLogLik μ a T (expFamilyMeanParam μ a T η)) Ω η :=
    (isMaxOn_expFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub _ hη).mpr rfl
  have hgr : IsGreatest (expFamilyLogLik μ a T (expFamilyMeanParam μ a T η) '' Ω)
      (expFamilyLogLik μ a T (expFamilyMeanParam μ a T η) η) :=
    ⟨mem_image_of_mem _ hη, fun _ ⟨_, hη', h⟩ ↦ h ▸ hmax hη'⟩
  simpa only [gibbsNegEntropy_def, expFamilyLogLik_apply] using hgr.csSup_eq

private def cornerEtaLocal (η₀ : Fin q → ℝ) (δ : ℝ) (s : Finset (Fin q)) : Fin q → ℝ :=
  fun j ↦ η₀ j + if j ∈ s then δ else -δ

omit [MeasurableSpace 𝒳] in
private lemma cornerEtaLocal_mem {Ω : Set (Fin q → ℝ)} {η : Fin q → ℝ} {r δ : ℝ}
    (hball : Metric.ball η r ⊆ Ω) (hδ : 0 ≤ δ) (h2 : 2 * δ < r) (s : Finset (Fin q)) :
    cornerEtaLocal η δ s ∈ Ω := by
  have hnorm : ‖cornerEtaLocal η δ s - η‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ]; intro j
    simp only [cornerEtaLocal, Pi.sub_apply, add_sub_cancel_left]; split_ifs <;>
      simp [abs_of_nonneg hδ]
  exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_lt (by linarith))

omit [MeasurableSpace 𝒳] in
private lemma expFamilyIntegrand_le_cornerEtaLocal {a : 𝒳 → ℝ} (ha_nn : ∀ x, 0 ≤ a x)
    (T : 𝒳 → Fin q → ℝ) {η₀ η : Fin q → ℝ} {δ : ℝ} (hη : ‖η - η₀‖ ≤ δ) (x : 𝒳) :
    expFamilyIntegrand a T η x ≤ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
      expFamilyIntegrand a T (cornerEtaLocal η₀ δ s) x := by
  have hcoord : ∀ j : Fin q,
      Real.exp ((η j - η₀ j) * T x j) ≤ Real.exp (δ * T x j) + Real.exp (-δ * T x j) := by
    intro j; have hj : |η j - η₀ j| ≤ δ := (norm_le_pi_norm (η - η₀) j).trans hη
    rcases le_total 0 (T x j) with ht | ht
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hj) ht),
        Real.exp_pos (-δ * T x j)]
    · have hneg : -(η j - η₀ j) ≤ δ := (neg_le_abs _).trans hj
      linarith [Real.exp_le_exp.mpr (by nlinarith : (η j - η₀ j) * T x j ≤ -δ * T x j),
        Real.exp_pos (δ * T x j)]
  have hprod : Real.exp (∑ j : Fin q, (η j - η₀ j) * T x j) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
        Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) := by
    rw [Real.exp_sum]
    calc ∏ j : Fin q, Real.exp ((η j - η₀ j) * T x j)
        ≤ ∏ j : Fin q, (Real.exp (δ * T x j) + Real.exp (-δ * T x j)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun j _ ↦ hcoord j)
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            (∏ j ∈ s, Real.exp (δ * T x j)) * (∏ j ∈ Finset.univ \ s, Real.exp (-δ * T x j)) :=
          Finset.prod_add (fun j ↦ Real.exp (δ * T x j)) (fun j ↦ Real.exp (-δ * T x j)) _
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1
          rw [← Finset.sum_sdiff (Finset.mem_powerset.mp hs), add_comm]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2])
            (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
  calc expFamilyIntegrand a T η x
      = expFamilyIntegrand a T η₀ x * Real.exp (∑ j : Fin q, (η j - η₀ j) * T x j) := by
        simp only [expFamilyIntegrand_apply, mul_assoc, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ expFamilyIntegrand a T η₀ x * ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
          Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) :=
        mul_le_mul_of_nonneg_left hprod (expFamilyIntegrand_nonneg (ha_nn x))
    _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
          expFamilyIntegrand a T (cornerEtaLocal η₀ δ s) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [expFamilyIntegrand_apply, cornerEtaLocal, mul_assoc, ← Real.exp_add,
          ← Finset.sum_add_distrib]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuity of the covariance matrix `η' ↦ expFamilyCovMatrix μ a T η' i j` on any open
parameter domain `Ω ⊆ naturalParamDomain μ a T`. -/
theorem continuousAt_expFamilyCovMatrix {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (i j : Fin q) :
    ContinuousAt (fun η' ↦ expFamilyCovMatrix μ a T η' i j) η := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ η hη
  set δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ < r := by dsimp [δ]; linarith
  let F : (Fin q → ℝ) → 𝒳 → ℝ := fun η' x ↦ expFamilyIntegrand a T η' x * (T x i * T x j)
  let bound : 𝒳 → ℝ := fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
    (|T x i| ^ 2 + |T x j| ^ 2) * expFamilyIntegrand a T (cornerEtaLocal η δ s) x
  have hF_meas : ∀ᶠ η' in 𝓝 η, AEStronglyMeasurable (F η') μ := Eventually.of_forall fun η' ↦
    ((measurable_expFamilyIntegrand ha_meas hT η').mul
      (((measurable_pi_apply i).comp hT).mul
        ((measurable_pi_apply j).comp hT))).aestronglyMeasurable
  have h_bound : ∀ᶠ η' in 𝓝 η, ∀ᵐ x ∂μ, ‖F η' x‖ ≤ bound x := by
    filter_upwards [Metric.ball_mem_nhds η hδ] with η' hη'
    refine ae_of_all _ fun x ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hη'
    have hsq : |T x i| * |T x j| ≤ |T x i| ^ 2 + |T x j| ^ 2 := by
      rcases le_total |T x i| |T x j| with h | h <;>
        nlinarith [sq_nonneg |T x i|, sq_nonneg |T x j|]
    calc ‖F η' x‖ = expFamilyIntegrand a T η' x * (|T x i| * |T x j|) := by
          simp only [F, norm_mul, Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x)),
            Real.norm_eq_abs]
      _ ≤ (∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            expFamilyIntegrand a T (cornerEtaLocal η δ s) x) * (|T x i| ^ 2 + |T x j| ^ 2) :=
          mul_le_mul (expFamilyIntegrand_le_cornerEtaLocal ha_nn T hη'.le x) hsq (by positivity)
            (Finset.sum_nonneg fun s _ ↦ expFamilyIntegrand_nonneg (ha_nn x))
      _ = bound x := by
          dsimp [bound]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hbound_int : Integrable bound μ := by
    refine integrable_finsetSum _ fun s _ ↦ ?_
    have hs : cornerEtaLocal η δ s ∈ Ω := cornerEtaLocal_mem hball hδ.le h2δ s
    simp_rw [add_mul]
    exact (integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hs i 2).add
      (integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hs j 2)
  have hF_cont : ∀ᵐ x ∂μ, ContinuousAt (fun η' ↦ F η' x) η := ae_of_all _ fun x ↦ by
    dsimp [F]
    have hexp : Continuous (fun η' : Fin q → ℝ ↦
        a x * Real.exp (∑ k : Fin q, η' k * T x k)) := by fun_prop
    exact (hexp.mul continuous_const).continuousAt
  have h_num_cont : ContinuousAt (fun η' ↦ ∫ x, F η' x ∂μ) η :=
    continuousAt_of_dominated hF_meas h_bound hbound_int hF_cont
  have hZ_cont : ContinuousAt (partitionFn μ a T) η :=
    (hasFDerivAt_partitionFn ha_meas ha_nn hT hΩ hΩ_sub hη).continuousAt
  have hm_cont : ∀ k, ContinuousAt (fun η' ↦ expFamilyMeanParam μ a T η' k) η := fun k ↦
    (hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη k).continuousAt
  have h_prod_cont : ContinuousAt (fun η' ↦ (partitionFn μ a T η')⁻¹ * ∫ x, F η' x ∂μ -
      expFamilyMeanParam μ a T η' i * expFamilyMeanParam μ a T η' j) η :=
    ((hZ_cont.inv₀ (hΩ_sub hη).2.ne').mul h_num_cont).sub ((hm_cont i).mul (hm_cont j))
  refine h_prod_cont.congr ?_
  filter_upwards [hΩ.mem_nhds hη] with η' hη'
  rw [expFamilyCovMatrix_eq_integral_mul_sub ha_meas ha_nn hT hΩ hΩ_sub hη' i j,
    integral_expFamilyMeasure_eq_div ha_meas ha_nn hT (hΩ_sub hη')]

private lemma continuousAt_sum_finset {α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {ι : Type*}
    (s : Finset ι) (f : ι → α → M) {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi, Pi.add_def] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Strict Fréchet differentiability of the mean parameter map `expFamilyMeanParam μ a T` on any
open parameter domain `Ω ⊆ naturalParamDomain μ a T`. -/
theorem hasStrictFDerivAt_expFamilyMeanParam {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasStrictFDerivAt (expFamilyMeanParam μ a T)
      (ContinuousLinearMap.pi fun j ↦ ∑ i : Fin q, expFamilyCovMatrix μ a T η i j •
        (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ)) η := by
  let L : (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := fun η' ↦
    ∑ j : Fin q, ∑ i : Fin q, expFamilyCovMatrix μ a T η' i j •
      ((ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).smulRight (Pi.single j 1))
  have hL_eq_pi : ∀ η', L η' = ContinuousLinearMap.pi fun j ↦
      ∑ i : Fin q, expFamilyCovMatrix μ a T η' i j •
        (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ) := fun η' ↦ by
    ext v k
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply]
    simp [Pi.single_apply]
  have hL_cont : ContinuousAt L η :=
    continuousAt_sum_finset Finset.univ _ fun j _ ↦
      continuousAt_sum_finset Finset.univ _ fun i _ ↦
        (continuousAt_expFamilyCovMatrix ha_meas ha_nn hT hΩ hΩ_sub hη i j).smul
          continuousAt_const
  have hL_eq : fderiv ℝ (expFamilyMeanParam μ a T) =ᶠ[𝓝 η] L := by
    filter_upwards [hΩ.mem_nhds hη] with η' hη'
    rw [(hasFDerivAt_pi.mpr fun j ↦
      hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη' j).fderiv, hL_eq_pi]
  have hfd_cont : ContinuousAt (fderiv ℝ (expFamilyMeanParam μ a T)) η :=
    hL_cont.congr hL_eq.symm
  have hstr := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.mono (hΩ.mem_nhds hη) fun η' hη' ↦
      (hasFDerivAt_pi.mpr fun j ↦
        hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub
          hη' j).differentiableAt.hasFDerivAt)
    hfd_cont
  have hfd_at : HasFDerivAt (expFamilyMeanParam μ a T) (L η) η :=
    (hasFDerivAt_pi.mpr fun j ↦
      hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη j).congr_fderiv
        (hL_eq_pi η).symm
  rwa [hfd_at.fderiv, hL_eq_pi] at hstr

/-- **Fréchet differentiability of the Legendre negentropy potential `gibbsNegEntropy` (`-S(θ)`)**
via the Inverse Function Theorem on minimal exponential families (`arXiv:2402.14267v1`, Eq. `(5)`):
at any realized mean parameter `θ = expFamilyMeanParam μ a T η` (`η ∈ Ω`), `D(-S)(θ) = η`. -/
theorem hasFDerivAt_gibbsNegEntropy {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasFDerivAt (gibbsNegEntropy μ a T Ω)
      (∑ j : Fin q, η j • (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ))
      (expFamilyMeanParam μ a T η) := by
  let L : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := ContinuousLinearMap.pi fun j ↦
    ∑ i : Fin q, expFamilyCovMatrix μ a T η i j •
      (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ)
  have hL_inj : Function.Injective L := by
    intro y₁ y₂ hy
    refine sub_eq_zero.mp ?_
    by_contra hy0
    have hLy : L (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
    have hpos := posDef_expFamilyCovMatrix_of_minimal ha_meas ha_nn hT hΩ hΩ_sub hmin hη hy0
    have hsum0 : ∑ i : Fin q, ∑ j : Fin q,
        (y₁ - y₂) i * expFamilyCovMatrix μ a T η i j * (y₁ - y₂) j = 0 := by
      have hquad : ∀ j : Fin q,
          ∑ i : Fin q, (y₁ - y₂) i * expFamilyCovMatrix μ a T η i j = L (y₁ - y₂) j := fun j ↦ by
        simp only [L, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have := congrArg (fun f : Fin q → ℝ ↦ f j * (y₁ - y₂) j) hLy
        simpa [← hquad j, Finset.sum_mul] using this
    linarith
  let Leq : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ) :=
    (LinearEquiv.ofBijective (L : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ))
      ⟨hL_inj, L.toLinearMap.surjective_of_injective hL_inj⟩).toContinuousLinearEquiv
  have hstrict :
      HasStrictFDerivAt (expFamilyMeanParam μ a T) (Leq : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) η :=
    hasStrictFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη
  let θ := expFamilyMeanParam μ a T η
  let g : (Fin q → ℝ) → (Fin q → ℝ) := hstrict.localInverse (expFamilyMeanParam μ a T) Leq η
  have hg_diff : HasFDerivAt g (Leq.symm : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) θ :=
    hstrict.to_localInverse.hasFDerivAt
  have hg_θ : g θ = η := hstrict.localInverse_apply_image
  have h_mem_nhds : ∀ᶠ θ' in 𝓝 θ, g θ' ∈ Ω ∧ expFamilyMeanParam μ a T (g θ') = θ' :=
    (hstrict.localInverse_tendsto.eventually_mem (hΩ.mem_nhds hη)).and
      hstrict.eventually_right_inverse
  have h_ev : (fun θ' ↦ (∑ j : Fin q, g θ' j * θ' j) - logPartition μ a T (g θ')) =ᶠ[𝓝 θ]
      gibbsNegEntropy μ a T Ω := by
    filter_upwards [h_mem_nhds] with θ' ⟨hg_mem, hinv⟩
    calc (∑ j : Fin q, g θ' j * θ' j) - logPartition μ a T (g θ')
        = (∑ j : Fin q, g θ' j * expFamilyMeanParam μ a T (g θ') j) -
            logPartition μ a T (g θ') := by simp only [hinv]
      _ = gibbsNegEntropy μ a T Ω (expFamilyMeanParam μ a T (g θ')) :=
          (gibbsNegEntropy_apply_meanParam ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hg_mem).symm
      _ = gibbsNegEntropy μ a T Ω θ' := by rw [hinv]
  have hg_coord : ∀ j : Fin q, HasFDerivAt (fun θ' ↦ g θ' j)
      ((ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ).comp
        (Leq.symm : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ))) θ := fun j ↦
    (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp θ hg_diff
  have h_prod_diff : HasFDerivAt (fun θ' ↦ ∑ j : Fin q, g θ' j * θ' j)
      (∑ j : Fin q, (g θ j • (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ) +
        θ j • ((ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ).comp
          (Leq.symm : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ))))) θ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hmul := (hg_coord j).mul
      (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ).hasFDerivAt
    refine hmul.congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have hA_diff : HasFDerivAt (fun θ' ↦ logPartition μ a T (g θ'))
      ((∑ j : Fin q, expFamilyMeanParam μ a T η j •
        (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ)).comp
        (Leq.symm : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ))) θ := by
    have hA : HasFDerivAt (logPartition μ a T)
        (∑ j : Fin q, expFamilyMeanParam μ a T η j •
          (ContinuousLinearMap.proj j : (Fin q → ℝ) →L[ℝ] ℝ)) (g θ) := by
      rw [hg_θ]
      exact hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη
    exact hA.comp θ hg_diff
  refine ((h_prod_diff.sub hA_diff).congr_of_eventuallyEq h_ev.symm).congr_fderiv ?_
  ext v
  simp only [sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hg_θ, Finset.sum_add_distrib]
  change ∑ j : Fin q, η j * v j + ∑ j : Fin q, θ j * (Leq.symm v j) -
      ∑ j : Fin q, θ j * (Leq.symm v j) = ∑ j : Fin q, η j * v j
  ring

/-- **Bregman divergence of `gibbsNegEntropy` equals Bregman divergence of `logPartition`**
(`arXiv:2402.14267v1`, Eq. `(6)`):
`D_{-S}(θ₁ ‖ θ₂) = D_ψ(η₂ ‖ η₁)`. -/
theorem bregmanDivergence_gibbsNegEntropy_eq_bregmanDivergence_logPartition
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) :
    bregmanDivergence (gibbsNegEntropy μ a T Ω)
        (expFamilyMeanParam μ a T η₁) (expFamilyMeanParam μ a T η₂) =
      bregmanDivergence (logPartition μ a T) η₂ η₁ :=
  bregmanDivergence_legendre_dual_fin
    (hasFDerivAt_gibbsNegEntropy ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hmin hη₂)
    (hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη₁)
    (by rw [gibbsNegEntropy_apply_meanParam ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hη₁]; ring)
    (by rw [gibbsNegEntropy_apply_meanParam ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hη₂]; ring)

/-- **Bregman divergence of `gibbsNegEntropy` (`-S`) equals `InformationTheory.klDiv.toReal`**
(`arXiv:2402.14267v1`, Eq. `(6)`):
`D_{-S}(θ₁ ‖ θ₂) = D_KL(P_{η₁} ‖ P_{η₂})`. -/
theorem bregmanDivergence_gibbsNegEntropy_eq_klDiv {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) :
    bregmanDivergence (gibbsNegEntropy μ a T Ω)
        (expFamilyMeanParam μ a T η₁) (expFamilyMeanParam μ a T η₂) =
      (InformationTheory.klDiv (expFamilyMeasure μ a T η₁)
        (expFamilyMeasure μ a T η₂)).toReal := by
  rw [bregmanDivergence_gibbsNegEntropy_eq_bregmanDivergence_logPartition
      ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hmin hη₁ hη₂,
    expFamily_bregmanDivergence_eq_klDiv ha_meas ha_nn hT hΩ hΩ_sub hη₁ (hΩ_sub hη₂)]

/-- `ℝ≥0∞` equality between `ENNReal.ofReal (D_{-S}(θ₁ ‖ θ₂))` and `InformationTheory.klDiv`. -/
theorem bregmanDivergence_gibbsNegEntropy_eq_klDiv_ennreal {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) :
    ENNReal.ofReal (bregmanDivergence (gibbsNegEntropy μ a T Ω)
        (expFamilyMeanParam μ a T η₁) (expFamilyMeanParam μ a T η₂)) =
      InformationTheory.klDiv (expFamilyMeasure μ a T η₁) (expFamilyMeasure μ a T η₂) := by
  rw [bregmanDivergence_gibbsNegEntropy_eq_klDiv ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hmin hη₁ hη₂,
    ENNReal.ofReal_toReal (expFamily_klDiv_ne_top ha_meas ha_nn hT hΩ hΩ_sub hη₁ (hΩ_sub hη₂))]

/-- Continuous non-vacuity witness on the 1D Gaussian location exponential family
(`ProbabilityTheory.gaussianLocCarrier`, `gaussianLocStat`) over Lebesgue measure `volume`:
`D_{-S}(0 ‖ 1) = D_ψ(1 ‖ 0) = D_KL(𝒩(0, 1) ‖ 𝒩(1, 1)) = 1 / 2 > 0`. -/
theorem gaussianLoc_gibbs_witness :
    let φ := gibbsNegEntropy volume gaussianLocCarrier gaussianLocStat Set.univ
    bregmanDivergence φ (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) = 1 / 2 ∧
      (InformationTheory.klDiv (gaussianReal (0 : ℝ) 1) (gaussianReal (1 : ℝ) 1)).toReal =
        1 / 2 ∧
      InformationTheory.klDiv (gaussianReal (0 : ℝ) 1) (gaussianReal (1 : ℝ) 1) =
        ENNReal.ofReal (1 / 2 : ℝ) := by
  have ha_meas : Measurable gaussianLocCarrier :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have ha_nn : ∀ x, 0 ≤ gaussianLocCarrier x := fun x ↦ by
    rw [gaussianLocCarrier_apply]; positivity
  have hT_meas : Measurable gaussianLocStat := Measurable.of_eval fun _ ↦ measurable_id
  have hΩ_sub : (Set.univ : Set (Fin 1 → ℝ)) ⊆
      naturalParamDomain volume gaussianLocCarrier gaussianLocStat := by
    rw [naturalParamDomain_gaussianLoc]
  let η₁ : Fin 1 → ℝ := fun _ ↦ 0
  let η₂ : Fin 1 → ℝ := fun _ ↦ 1
  have hm₁ : expFamilyMeanParam volume gaussianLocCarrier gaussianLocStat η₁ = fun _ ↦ 0 :=
    funext fun j ↦ expFamilyMeanParam_gaussianLoc η₁ j
  have hm₂ : expFamilyMeanParam volume gaussianLocCarrier gaussianLocStat η₂ = fun _ ↦ 1 :=
    funext fun j ↦ expFamilyMeanParam_gaussianLoc η₂ j
  have hψ_breg : bregmanDivergence (logPartition volume gaussianLocCarrier gaussianLocStat)
      η₂ η₁ = 1 / 2 := by
    rw [(hasFDerivAt_logPartition ha_meas ha_nn hT_meas isOpen_univ hΩ_sub
      (mem_univ η₁)).bregmanDivergence_eq, logPartition_gaussianLoc, logPartition_gaussianLoc]
    simp only [η₁, η₂, expFamilyMeanParam_gaussianLoc, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
      sub_zero]
    norm_num
  have h1 := bregmanDivergence_gibbsNegEntropy_eq_klDiv ha_meas ha_nn hT_meas isOpen_univ
    convex_univ hΩ_sub isMinimalExpFamily_gaussianLoc (mem_univ η₁) (mem_univ η₂)
  have h2 := bregmanDivergence_gibbsNegEntropy_eq_bregmanDivergence_logPartition ha_meas ha_nn
    hT_meas isOpen_univ convex_univ hΩ_sub isMinimalExpFamily_gaussianLoc
    (mem_univ η₁) (mem_univ η₂)
  have h3 := bregmanDivergence_gibbsNegEntropy_eq_klDiv_ennreal ha_meas ha_nn hT_meas isOpen_univ
    convex_univ hΩ_sub isMinimalExpFamily_gaussianLoc (mem_univ η₁) (mem_univ η₂)
  rw [hm₁, hm₂] at h1 h2 h3
  rw [expFamilyMeasure_gaussianLoc η₁, expFamilyMeasure_gaussianLoc η₂] at h1 h3
  rw [hψ_breg] at h2
  exact ⟨h2, h1.symm.trans h2, h3.symm.trans (congrArg ENNReal.ofReal h2)⟩

end GibbsExponentialFamily

end Papers.arxiv_2402_14267
