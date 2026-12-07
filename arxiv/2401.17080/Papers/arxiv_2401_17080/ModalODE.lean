module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_17080.Background
public import Papers.arxiv_2401_17080.SpectralParams

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Galbrun Operator, Vector Spherical Harmonics, Modal ODEs, and Liouville Conjugation

Formalizes the 3D time-harmonic Galbrun operator, the vector spherical harmonic (VSH) basis and
tangential projection, the original and conjugated (Schrödinger) modal ODEs, the Liouville
conjugation theorem, the Dirichlet boundary value problem conjugation, the Wronskian and Abel's
identity, and the outgoing modal Green's kernel gluing formula of Ha Pham, Florian Faucher,
Damien Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's tensors and
absorbing boundary conditions for Galbrun's equation in radial symmetry* (`arXiv:2401.17080v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_17080.grad3`, `div3`, `dirDeriv3`, `dirDerivVec3`,
  `SolarBackground.galbrunOp`, `SolarBackground.galbrunOp_add`, `SolarBackground.galbrunOp_smul`:
  3D differential operators and linearity of the time-harmonic Galbrun operator
  $R_{\mathrm{S}}^2 \boldsymbol{\mathcal{L}}$.
- `Papers.arxiv_2401_17080.eR`, `eTheta`, `ePhi`, `vshP`, `vshB`, `vshC`, `tangentialProj`:
  Orthonormal spherical frame, vector spherical harmonics, pointwise radial-tangential
  orthogonality, and tangential projection $\mathrm{P}_\parallel$.
- `Papers.arxiv_2401_17080.SolarBackground.qHat1`, `qHat2`, `qHat3`, `qTilde1`, `qTilde2`,
  `qTilde3`, `Lorigin`, `LoriginStd`, `Lorigin_eq_LoriginStd`, `Lconjug`, `modalRhs`, `modalB`,
  `modalC`: Original and Schrödinger modal ODE operators and VSH modal system.
- `Papers.arxiv_2401_17080.SolarBackground.Lorigin_mul_liouville`,
  `Lorigin_eq_iff_Lconjug_eq`, `Lorigin_mul_liouvilleFactor_of_pos`, `conjugRatio`,
  `dirichletBVP_conjugation`: Liouville conjugation theorem and Dirichlet BVP correspondence.
- `Papers.arxiv_2401_17080.indicialExp`, `wronskian`, `SolarBackground.deriv_wronskian_Lorigin`,
  `heaviside`, `SolarBackground.modalGreenPlus`: Indicial exponents, Wronskian, Abel's identity,
  and the outgoing modal Green's kernel gluing representation.

## Source correspondence

- `sections/1.intro_v2.tex`: Equation `main_eqn_Galbrun`.
- `sections/3.forward.tex`: Equations `vec_sph_har::def`, `origodesys`, `origmodalODErhs`,
  `coeffq::def`, `conjmodalODErhs`, `notation_modalop`, `oldcoeffs`, `G+_phitdphi:def`,
  `calW+::def`, and the tangential projection $\mathrm{P}_\parallel$.
- `sections/4.numerics_01.tex`: Equation `eq:numeric:conjug-original_dirichlet` and the scaling
  factor $\mathcal{K}(r, r_{\max})$.

## Formalization Notes

1. In `sections/3.forward.tex` (the $\ell = 0$ line after Eq. `coeffq::def`), the source prints
   $r^2 \hat{q}_3 = -k_0^2 + \phi_0''/c_0^2 + 2/r^2 + 2(\alpha_{\gamma p_0}/r - \alpha_{p_0}/
   (\gamma r))$ with a spurious factor $r^2$ on the left-hand side; setting $\ell = 0$ in
   Eq. `tqell::def` gives $\hat{q}_3$ directly without $r^2$, used in `SolarBackground.qHat3`.
2. In `sections/3.forward.tex` (Eq. `conjmodalODErhs`), the right-hand side is printed with a
   minus sign $-\frac{\mathsf{F}_\ell}{\mathfrak{I}_\ell \mathsf{F}_0} \mathfrak{f}_\ell^m$;
   since both $\tilde{q}_1 = -\mathsf{F}_0/\mathsf{F}_\ell$ and
   $\mathcal{L}_{\mathrm{cjg}} = -\partial_r^2 + V_\ell$ carry a minus sign, the exact sign is
   $+\frac{\mathsf{F}_\ell}{\mathfrak{I}_\ell \mathsf{F}_0} \mathfrak{f}_\ell^m$, established
   in `SolarBackground.Lorigin_eq_iff_Lconjug_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_17080

open scoped Real Topology

/-! ### 3D differential operators and time-harmonic Galbrun operator -/

/-- Standard basis vector $e_i$ of $\mathbb{R}^3$. -/
def stdBasis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

theorem stdBasis3_def (i : Fin 3) : stdBasis3 i = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := rfl

/-- Complex 3D gradient $\nabla f(x)$ of a scalar field $f : \mathbb{R}^3 \to \mathbb{C}$. -/
def grad3 (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ fderiv ℝ f x (stdBasis3 i)

theorem grad3_def (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    grad3 f x = WithLp.toLp 2 fun i : Fin 3 ↦ fderiv ℝ f x (stdBasis3 i) := rfl

/-- Complex 3D divergence $\nabla \cdot \mathbf{v}(x)$ of a vector field
$\mathbf{v} : \mathbb{R}^3 \to \mathbb{C}^3$. -/
def div3 (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin 3, (fderiv ℝ v x (stdBasis3 i)) i

theorem div3_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    div3 v x = ∑ i : Fin 3, (fderiv ℝ v x (stdBasis3 i)) i := rfl

/-- Complex 3D directional derivative $(\boldsymbol{\xi} \cdot \nabla) f(x)$ of a scalar field
$f : \mathbb{R}^3 \to \mathbb{C}$ along a complex vector field $\boldsymbol{\xi}$. -/
def dirDeriv3 (ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ i : Fin 3, ξ x i * fderiv ℝ f x (stdBasis3 i)

theorem dirDeriv3_def (ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    dirDeriv3 ξ f x = ∑ i : Fin 3, ξ x i * fderiv ℝ f x (stdBasis3 i) := rfl

/-- Complex 3D directional derivative $(\boldsymbol{\xi} \cdot \nabla) \mathbf{v}(x)$ of a vector
field $\mathbf{v} : \mathbb{R}^3 \to \mathbb{C}^3$ along $\boldsymbol{\xi}$. -/
def dirDerivVec3 (ξ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ∑ i : Fin 3, ξ x i • fderiv ℝ v x (stdBasis3 i)

theorem dirDerivVec3_def (ξ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    dirDerivVec3 ξ v x = ∑ i : Fin 3, ξ x i • fderiv ℝ v x (stdBasis3 i) := rfl

theorem grad3_congr_nhds {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : f₁ =ᶠ[nhds x] f₂) : grad3 f₁ x = grad3 f₂ x := by
  rw [grad3_def, grad3_def, h.fderiv_eq]

theorem grad3_add {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    grad3 (fun y ↦ f₁ y + f₂ y) x = grad3 f₁ x + grad3 f₂ x := by
  ext i; simp only [grad3_def, PiLp.add_apply, WithLp.ofLp_toLp]; rw [fderiv_fun_add h₁ h₂]; rfl

theorem grad3_smul {f : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (c : ℂ) (hf : DifferentiableAt ℝ f x) :
    grad3 (fun y ↦ c * f y) x = c • grad3 f x := by
  ext i; simp only [grad3_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  have hL : HasFDerivAt (fun y ↦ c • f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_smul c
  simpa only [smul_apply, smul_eq_mul] using congrArg (fun L ↦ L (stdBasis3 i)) hL.fderiv

theorem div3_congr_nhds {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : v₁ =ᶠ[nhds x] v₂) : div3 v₁ x = div3 v₂ x := by
  rw [div3_def, div3_def, h.fderiv_eq]

theorem div3_add {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : DifferentiableAt ℝ v₁ x) (h₂ : DifferentiableAt ℝ v₂ x) :
    div3 (fun y ↦ v₁ y + v₂ y) x = div3 v₁ x + div3 v₂ x := by
  rw [div3_def, div3_def, div3_def, fderiv_fun_add h₁ h₂, ← Finset.sum_add_distrib]; rfl

theorem div3_smul {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (c : ℂ) (hv : DifferentiableAt ℝ v x) :
    div3 (fun y ↦ c • v y) x = c * div3 v x := by
  have hL : HasFDerivAt (fun y ↦ c • v y) (c • fderiv ℝ v x) x := hv.hasFDerivAt.const_smul c
  rw [div3_def, div3_def, Finset.mul_sum, hL.fderiv]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

theorem dirDeriv3_add_left {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} :
    dirDeriv3 (fun y ↦ ξ₁ y + ξ₂ y) f x = dirDeriv3 ξ₁ f x + dirDeriv3 ξ₂ f x := by
  rw [dirDeriv3_def, dirDeriv3_def, dirDeriv3_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]

theorem dirDeriv3_smul_left {ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)} (c : ℂ) :
    dirDeriv3 (fun y ↦ c • ξ y) f x = c * dirDeriv3 ξ f x := by
  rw [dirDeriv3_def, dirDeriv3_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]

theorem dirDerivVec3_add_left {ξ₁ ξ₂ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} :
    dirDerivVec3 (fun y ↦ ξ₁ y + ξ₂ y) v x = dirDerivVec3 ξ₁ v x + dirDerivVec3 ξ₂ v x := by
  rw [dirDerivVec3_def, dirDerivVec3_def, dirDerivVec3_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_smul]

theorem dirDerivVec3_smul_left {ξ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (c : ℂ) :
    dirDerivVec3 (fun y ↦ c • ξ y) v x = c • dirDerivVec3 ξ v x := by
  rw [dirDerivVec3_def, dirDerivVec3_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_smul]

private theorem eventually_diff_of_contDiffAt2 {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
    hy.differentiableAt one_ne_zero

private theorem differentiableAt_div3_of_contDiffAt
    {ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hξ : ContDiffAt ℝ 2 ξ x) : DifferentiableAt ℝ (div3 ξ) x := by
  have hf := (hξ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 3, (fderiv ℝ ξ y (stdBasis3 i)) i) x
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3)) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj i).restrictScalars ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin 3)) (stdBasis3 i))
  exact ev.differentiableAt.comp x hf

namespace SolarBackground

variable (B : SolarBackground)

/-- Radial gravitational potential gradient $\nabla \phi_0(\mathbf{x}) =
\phi_0'(\|\mathbf{x}\|) \frac{\mathbf{x}}{\|\mathbf{x}\|}$. -/
def gradPhi0 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  ((B.phi0Deriv ‖x‖ / ‖x‖ : ℝ) : ℂ) • WithLp.toLp 2 fun i : Fin 3 ↦ (x i : ℂ)

theorem gradPhi0_def (x : EuclideanSpace ℝ (Fin 3)) :
    B.gradPhi0 x =
      ((B.phi0Deriv ‖x‖ / ‖x‖ : ℝ) : ℂ) • WithLp.toLp 2 fun i : Fin 3 ↦ (x i : ℂ) := rfl

/-- Scaled 3D time-harmonic Galbrun operator $R_{\mathrm{S}}^2 \boldsymbol{\mathcal{L}}
\boldsymbol{\xi}$ on the radial background `B`. -/
def galbrunOp (ω : ℝ) (ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  (-((B.rho0 ‖x‖ : ℂ) * ((B.Rsun ^ 2 : ℝ) : ℂ) * B.sigmaSq ω ‖x‖)) • ξ x -
    grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ y) x +
    div3 ξ x • grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ)) x -
    grad3 (fun y ↦ dirDeriv3 ξ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x +
    dirDerivVec3 ξ (grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ))) x +
    (B.rho0 ‖x‖ : ℂ) • dirDerivVec3 ξ B.gradPhi0 x

theorem galbrunOp_def (ω : ℝ) (ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    B.galbrunOp ω ξ x =
      (-((B.rho0 ‖x‖ : ℂ) * ((B.Rsun ^ 2 : ℝ) : ℂ) * B.sigmaSq ω ‖x‖)) • ξ x -
        grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ y) x +
        div3 ξ x • grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ)) x -
        grad3 (fun y ↦ dirDeriv3 ξ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x +
        dirDerivVec3 ξ (grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ))) x +
        (B.rho0 ‖x‖ : ℂ) • dirDerivVec3 ξ B.gradPhi0 x := rfl

private theorem contDiffAt_p0_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (B.p0 ‖y‖ : ℂ)) x := by
  have hp : ContDiffAt ℝ 2 B.p0 ‖x‖ :=
    (B.contDiff_p0.of_le (by norm_num)).contDiffAt (Ici_mem_nhds (norm_pos_iff.mpr hx))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hp.comp x (contDiffAt_norm ℝ hx))

private theorem differentiableAt_gamma_p0_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x :=
    (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  exact Complex.ofRealCLM.differentiableAt.comp x
    (((B.differentiableAt_gamma hpos).fun_mul (B.differentiableAt_p0 hpos)).comp x hnorm)

private theorem differentiableAt_dirDeriv3_p0
    {ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hξ : ContDiffAt ℝ 2 ξ x) :
    DifferentiableAt ℝ (fun y ↦ dirDeriv3 ξ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x := by
  have hξd := hξ.differentiableAt (by norm_num)
  have hfd := ((B.contDiffAt_p0_norm hx).fderiv_right (by norm_num)).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 3,
    ξ y i * fderiv ℝ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y (stdBasis3 i)) x
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  let p : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  let ev : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (stdBasis3 i)
  exact (p.differentiableAt.comp x hξd).fun_mul (ev.differentiableAt.comp x hfd)

/-- Additivity of the 3D time-harmonic Galbrun operator for $C^2$ fields away from the origin. -/
theorem galbrunOp_add (ω : ℝ) {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h₁ : ContDiffAt ℝ 2 ξ₁ x) (h₂ : ContDiffAt ℝ 2 ξ₂ x) :
    B.galbrunOp ω (fun y ↦ ξ₁ y + ξ₂ y) x = B.galbrunOp ω ξ₁ x + B.galbrunOp ω ξ₂ x := by
  have hdiv_ev : (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (fun z ↦ ξ₁ z + ξ₂ z) y)
      =ᶠ[nhds x] fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ₁ y +
        ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ₂ y := by
    filter_upwards [eventually_diff_of_contDiffAt2 h₁,
      eventually_diff_of_contDiffAt2 h₂] with y hy1 hy2
    rw [div3_add hy1 hy2, mul_add]
  have hgp := B.differentiableAt_gamma_p0_norm hx
  have hg1 : grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (fun z ↦ ξ₁ z + ξ₂ z) y) x =
      grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ₁ y) x +
        grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ₂ y) x := by
    rw [grad3_congr_nhds hdiv_ev]
    exact grad3_add (hgp.fun_mul (differentiableAt_div3_of_contDiffAt h₁))
      (hgp.fun_mul (differentiableAt_div3_of_contDiffAt h₂))
  have hg2 : grad3 (fun y ↦ dirDeriv3 (fun z ↦ ξ₁ z + ξ₂ z) (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x =
      grad3 (fun y ↦ dirDeriv3 ξ₁ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x +
        grad3 (fun y ↦ dirDeriv3 ξ₂ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x := by
    rw [grad3_congr_nhds (Filter.Eventually.of_forall fun _ ↦ dirDeriv3_add_left)]
    exact grad3_add (B.differentiableAt_dirDeriv3_p0 hx h₁)
      (B.differentiableAt_dirDeriv3_p0 hx h₂)
  rw [galbrunOp_def, galbrunOp_def, galbrunOp_def, hg1, hg2,
    div3_add (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)),
    dirDerivVec3_add_left, dirDerivVec3_add_left, smul_add, add_smul, smul_add]
  abel

/-- Complex homogeneity of the 3D Galbrun operator for $C^2$ fields away from the origin. -/
theorem galbrunOp_smul (ω : ℝ) (c : ℂ) {ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hξ : ContDiffAt ℝ 2 ξ x) :
    B.galbrunOp ω (fun y ↦ c • ξ y) x = c • B.galbrunOp ω ξ x := by
  have hdiv_ev : (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (fun z ↦ c • ξ z) y)
      =ᶠ[nhds x] fun y ↦ c * (((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ y) := by
    filter_upwards [eventually_diff_of_contDiffAt2 hξ] with y hy
    rw [div3_smul c hy]; ring
  have hg1 : grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (fun z ↦ c • ξ z) y) x =
      c • grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ y) x := by
    rw [grad3_congr_nhds hdiv_ev]
    exact grad3_smul c ((B.differentiableAt_gamma_p0_norm hx).fun_mul
      (differentiableAt_div3_of_contDiffAt hξ))
  have hg2 : grad3 (fun y ↦ dirDeriv3 (fun z ↦ c • ξ z) (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x =
      c • grad3 (fun y ↦ dirDeriv3 ξ (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x := by
    rw [grad3_congr_nhds (Filter.Eventually.of_forall fun _ ↦ dirDeriv3_smul_left c)]
    exact grad3_smul c (B.differentiableAt_dirDeriv3_p0 hx hξ)
  rw [galbrunOp_def, galbrunOp_def, hg1, hg2,
    div3_smul c (hξ.differentiableAt (by norm_num)),
    dirDerivVec3_smul_left, dirDerivVec3_smul_left]
  simp only [smul_add, smul_sub, smul_smul, mul_comm]

end SolarBackground

/-! ### Orthonormal spherical frame, vector spherical harmonics, and tangential projection -/

private theorem vec3_zero (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 0 = a := rfl
private theorem vec3_one (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 1 = b := rfl
private theorem vec3_two (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 2 = c := rfl

private theorem ext_fin3 {u v : EuclideanSpace ℂ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem inner_toLp3_real (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℂ (WithLp.toLp 2 ![(a₁ : ℂ), (b₁ : ℂ), (c₁ : ℂ)] : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 ![(a₂ : ℂ), (b₂ : ℂ), (c₂ : ℂ)] : EuclideanSpace ℂ (Fin 3)) =
      ((a₁ * a₂ + b₁ * b₂ + c₁ * c₂ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

/-- Radial unit vector $\mathbf{e}_r(\theta, \phi)$ at colatitude $\theta$ and azimuth $\phi$. -/
def eR (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((Real.sin θ * Real.cos φ : ℝ) : ℂ), ((Real.sin θ * Real.sin φ : ℝ) : ℂ),
    ((Real.cos θ : ℝ) : ℂ)]

theorem eR_def (θ φ : ℝ) : eR θ φ = WithLp.toLp 2 ![((Real.sin θ * Real.cos φ : ℝ) : ℂ),
    ((Real.sin θ * Real.sin φ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)] := rfl

/-- Polar unit vector $\mathbf{e}_\theta(\theta, \phi)$ at colatitude $\theta$ and azimuth
$\phi$. -/
def eTheta (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((Real.cos θ * Real.cos φ : ℝ) : ℂ), ((Real.cos θ * Real.sin φ : ℝ) : ℂ),
    ((-Real.sin θ : ℝ) : ℂ)]

theorem eTheta_def (θ φ : ℝ) : eTheta θ φ = WithLp.toLp 2 ![((Real.cos θ * Real.cos φ : ℝ) : ℂ),
    ((Real.cos θ * Real.sin φ : ℝ) : ℂ), ((-Real.sin θ : ℝ) : ℂ)] := rfl

/-- Azimuthal unit vector $\mathbf{e}_\phi(\theta, \phi) = (-\sin\phi, \cos\phi, 0)$. -/
def ePhi (_θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((-Real.sin φ : ℝ) : ℂ), ((Real.cos φ : ℝ) : ℂ), 0]

theorem ePhi_def (θ φ : ℝ) :
    ePhi θ φ = WithLp.toLp 2 ![((-Real.sin φ : ℝ) : ℂ), ((Real.cos φ : ℝ) : ℂ), 0] := rfl

/-- Algebraic cross product $\mathbf{u} \times \mathbf{v}$ on $\mathbb{C}^3$. -/
def cross3 (u v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross3_def (u v : EuclideanSpace ℂ (Fin 3)) : cross3 u v =
    WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := rfl

theorem cross3_add_right (u v w : EuclideanSpace ℂ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [cross3_def, PiLp.add_apply, WithLp.ofLp_toLp, vec3_zero, vec3_one,
      vec3_two] <;> ring

theorem cross3_smul_right (u v : EuclideanSpace ℂ (Fin 3)) (c : ℂ) :
    cross3 u (c • v) = c • cross3 u v := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [cross3_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, vec3_zero, vec3_one,
      vec3_two] <;> ring

theorem inner_eR_eR (θ φ : ℝ) : inner ℂ (eR θ φ) (eR θ φ) = 1 := by
  rw [eR_def, inner_toLp3_real]; norm_cast
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

theorem inner_eTheta_eTheta (θ φ : ℝ) : inner ℂ (eTheta θ φ) (eTheta θ φ) = 1 := by
  rw [eTheta_def, inner_toLp3_real]; norm_cast
  linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

theorem inner_ePhi_ePhi (θ φ : ℝ) : inner ℂ (ePhi θ φ) (ePhi θ φ) = 1 := by
  rw [ePhi_def, ← Complex.ofReal_zero, inner_toLp3_real]; norm_cast
  linear_combination Real.sin_sq_add_cos_sq φ

theorem inner_eR_eTheta (θ φ : ℝ) : inner ℂ (eR θ φ) (eTheta θ φ) = 0 := by
  rw [eR_def, eTheta_def, inner_toLp3_real]; norm_cast
  linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq φ

theorem inner_eR_ePhi (θ φ : ℝ) : inner ℂ (eR θ φ) (ePhi θ φ) = 0 := by
  rw [eR_def, ePhi_def, ← Complex.ofReal_zero, inner_toLp3_real]; norm_cast; ring

theorem inner_eTheta_ePhi (θ φ : ℝ) : inner ℂ (eTheta θ φ) (ePhi θ φ) = 0 := by
  rw [eTheta_def, ePhi_def, ← Complex.ofReal_zero, inner_toLp3_real]; norm_cast; ring

theorem cross3_eR_eTheta (θ φ : ℝ) : cross3 (eR θ φ) (eTheta θ φ) = ePhi θ φ := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [cross3_def, eR_def, eTheta_def, ePhi_def, WithLp.ofLp_toLp, vec3_zero, vec3_one,
      vec3_two] <;> norm_cast
  · linear_combination -Real.sin φ * Real.sin_sq_add_cos_sq θ
  · linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  · ring

theorem cross3_eR_ePhi (θ φ : ℝ) : cross3 (eR θ φ) (ePhi θ φ) = -eTheta θ φ := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [cross3_def, eR_def, eTheta_def, ePhi_def, PiLp.neg_apply, WithLp.ofLp_toLp,
      vec3_zero, vec3_one, vec3_two] <;> norm_cast
  · ring
  · ring
  · linear_combination Real.sin θ * Real.sin_sq_add_cos_sq φ

/-- Tangential surface gradient $\nabla_{\mathbb{S}^2} Y_\ell^m(\theta, \phi)$ at colatitude
$\theta$ and azimuth $\phi$ (passing azimuth first and colatitude second to
`SphericalHarmonic.sphericalHarmonic`). -/
def surfGradSphHarm (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  deriv (fun t : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ t) θ • eTheta θ φ +
    (((1 / Real.sin θ : ℝ) : ℂ) *
      deriv (fun p : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m p θ) φ) • ePhi θ φ

theorem surfGradSphHarm_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    surfGradSphHarm ℓ m θ φ =
      deriv (fun t : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ t) θ • eTheta θ φ +
        (((1 / Real.sin θ : ℝ) : ℂ) *
          deriv (fun p : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m p θ) φ) • ePhi θ φ := rfl

/-- Radial vector spherical harmonic $\mathbf{P}_\ell^m(\theta, \phi) =
Y_\ell^m(\theta, \phi) \mathbf{e}_r(\theta, \phi)$. -/
def vshP (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  SphericalHarmonic.sphericalHarmonic ℓ m φ θ • eR θ φ

theorem vshP_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    vshP ℓ m θ φ = SphericalHarmonic.sphericalHarmonic ℓ m φ θ • eR θ φ := rfl

/-- Poloidal vector spherical harmonic $\mathbf{B}_\ell^m(\theta, \phi) =
\frac{1}{\sqrt{\ell(\ell+1)}} \nabla_{\mathbb{S}^2} Y_\ell^m(\theta, \phi)$. -/
def vshB (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  ((1 / Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) • surfGradSphHarm ℓ m θ φ

theorem vshB_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : vshB ℓ m θ φ =
    ((1 / Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) • surfGradSphHarm ℓ m θ φ := rfl

/-- Toroidal vector spherical harmonic $\mathbf{C}_\ell^m(\theta, \phi) =
-\frac{1}{\sqrt{\ell(\ell+1)}} (\mathbf{e}_r \times \nabla_{\mathbb{S}^2} Y_\ell^m)$. -/
def vshC (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : EuclideanSpace ℂ (Fin 3) :=
  -(((1 / Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) •
    cross3 (eR θ φ) (surfGradSphHarm ℓ m θ φ))

theorem vshC_def (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : vshC ℓ m θ φ =
    -(((1 / Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) •
      cross3 (eR θ φ) (surfGradSphHarm ℓ m θ φ)) := rfl

/-- Explicit spherical-frame expansion of $\mathbf{C}_\ell^m(\theta, \phi)$. -/
theorem vshC_eq (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    vshC ℓ m θ φ =
      -(((1 / Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) •
        ((-(((1 / Real.sin θ : ℝ) : ℂ) *
            deriv (fun p : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m p θ) φ)) • eTheta θ φ +
          deriv (fun t : ℝ ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ t) θ • ePhi θ φ)) := by
  rw [vshC_def, surfGradSphHarm_def, cross3_add_right, cross3_smul_right, cross3_smul_right,
    cross3_eR_eTheta, cross3_eR_ePhi]; congr 2; rw [smul_neg, ← neg_smul, add_comm]

theorem inner_eR_surfGradSphHarm (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    inner ℂ (eR θ φ) (surfGradSphHarm ℓ m θ φ) = 0 := by
  rw [surfGradSphHarm_def, inner_add_right, inner_smul_right, inner_smul_right,
    inner_eR_eTheta, inner_eR_ePhi]; simp

theorem inner_eR_vshB (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : inner ℂ (eR θ φ) (vshB ℓ m θ φ) = 0 := by
  rw [vshB_def, inner_smul_right, inner_eR_surfGradSphHarm, mul_zero]

theorem inner_eR_vshC (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : inner ℂ (eR θ φ) (vshC ℓ m θ φ) = 0 := by
  rw [vshC_eq, inner_neg_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_eR_eTheta, inner_eR_ePhi]; simp

/-- Pointwise orthogonality of radial and poloidal vector spherical harmonics. -/
theorem inner_vshP_vshB (ℓ ℓ' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    inner ℂ (vshP ℓ m θ φ) (vshB ℓ' m' θ φ) = 0 := by
  rw [vshP_def, inner_smul_left, inner_eR_vshB, mul_zero]

/-- Pointwise orthogonality of radial and toroidal vector spherical harmonics. -/
theorem inner_vshP_vshC (ℓ ℓ' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    inner ℂ (vshP ℓ m θ φ) (vshC ℓ' m' θ φ) = 0 := by
  rw [vshP_def, inner_smul_left, inner_eR_vshC, mul_zero]

/-- Tangential projection $\mathrm{P}_\parallel \mathbf{v} =
\mathbf{v} - \langle \mathbf{u}, \mathbf{v} \rangle \mathbf{u}$ orthogonal to a unit radial
vector $\mathbf{u}$. -/
def tangentialProj (u v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  v - inner ℂ u v • u

theorem tangentialProj_def (u v : EuclideanSpace ℂ (Fin 3)) :
    tangentialProj u v = v - inner ℂ u v • u := rfl

theorem tangentialProj_add (u v w : EuclideanSpace ℂ (Fin 3)) :
    tangentialProj u (v + w) = tangentialProj u v + tangentialProj u w := by
  rw [tangentialProj_def, tangentialProj_def, tangentialProj_def, inner_add_right, add_smul]; abel

theorem tangentialProj_smul (u v : EuclideanSpace ℂ (Fin 3)) (c : ℂ) :
    tangentialProj u (c • v) = c • tangentialProj u v := by
  rw [tangentialProj_def, tangentialProj_def, inner_smul_right, smul_sub, smul_smul]

theorem tangentialProj_idem {u : EuclideanSpace ℂ (Fin 3)} (hu : inner ℂ u u = 1)
    (v : EuclideanSpace ℂ (Fin 3)) :
    tangentialProj u (tangentialProj u v) = tangentialProj u v := by
  rw [tangentialProj_def, tangentialProj_def, inner_sub_right, inner_smul_right, hu, mul_one,
    sub_self, zero_smul, sub_zero]

theorem tangentialProj_eR_vshP (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    tangentialProj (eR θ φ) (vshP ℓ m θ φ) = 0 := by
  rw [tangentialProj_def, vshP_def, inner_smul_right, inner_eR_eR, mul_one, sub_self]

theorem tangentialProj_eR_vshB (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    tangentialProj (eR θ φ) (vshB ℓ m θ φ) = vshB ℓ m θ φ := by
  rw [tangentialProj_def, inner_eR_vshB, zero_smul, sub_zero]

theorem tangentialProj_eR_vshC (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    tangentialProj (eR θ φ) (vshC ℓ m θ φ) = vshC ℓ m θ φ := by
  rw [tangentialProj_def, inner_eR_vshC, zero_smul, sub_zero]

/-! ### Modal ODE operators `Lorigin`, `LoriginStd`, `Lconjug` and VSH modal system -/

namespace SolarBackground

variable (B : SolarBackground)

/-- Leading $(r\partial_r)^2$ coefficient $\hat{q}_1(r; \omega, \ell)$ of the original modal ODE.
-/
def qHat1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then -(1 / (r : ℂ) ^ 2) else -(B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r))

theorem qHat1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.qHat1 ω ℓ r =
      if ℓ = 0 then -(1 / (r : ℂ) ^ 2) else -(B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r)) := rfl

@[simp] theorem qHat1_zero (ω r : ℝ) : B.qHat1 ω 0 r = -(1 / (r : ℂ) ^ 2) := by simp [qHat1_def]

theorem qHat1_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qHat1 ω ℓ r = -(B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r)) := by
  simp [qHat1_def, Nat.ne_of_gt hℓ]

/-- First-order $(r\partial_r)$ coefficient $\hat{q}_2(r; \omega, \ell)$ of the original modal
ODE. -/
def qHat2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) / (r : ℂ) - 1 / (r : ℂ) ^ 2
  else ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
      (B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r)) +
    ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / ((r : ℂ) * B.Fell ω ℓ r ^ 2))

theorem qHat2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) : B.qHat2 ω ℓ r =
    if ℓ = 0 then (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) / (r : ℂ) - 1 / (r : ℂ) ^ 2
    else ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
        (B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r)) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / ((r : ℂ) * B.Fell ω ℓ r ^ 2)) := rfl

@[simp] theorem qHat2_zero (ω r : ℝ) :
    B.qHat2 ω 0 r =
      (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) / (r : ℂ) - 1 / (r : ℂ) ^ 2 := by
  simp [qHat2_def]

theorem qHat2_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qHat2 ω ℓ r =
      ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
          (B.F0 ω r / ((r : ℂ) ^ 2 * B.Fell ω ℓ r)) +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / ((r : ℂ) * B.Fell ω ℓ r ^ 2)) := by
  simp [qHat2_def, Nat.ne_of_gt hℓ]

/-- Radial-mode ($\ell = 0$) zero-order coefficient of the original modal ODE. -/
def qHat3Base (ω r : ℝ) : ℂ :=
  -B.k0Sq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ) + 2 / (r : ℂ) ^ 2 +
    2 * ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) / (r : ℂ) -
      (invScaleHeight B.p0 r : ℂ) / ((B.gamma r : ℂ) * (r : ℂ)))

theorem qHat3Base_def (ω r : ℝ) : B.qHat3Base ω r =
    -B.k0Sq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ) + 2 / (r : ℂ) ^ 2 +
      2 * ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) / (r : ℂ) -
        (invScaleHeight B.p0 r : ℂ) / ((B.gamma r : ℂ) * (r : ℂ))) := rfl

/-- Zero-order coefficient $\hat{q}_3(r; \omega, \ell)$ of the original modal ODE. -/
def qHat3 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then B.qHat3Base ω r
  else B.qHat3Base ω r * (B.F0 ω r / B.Fell ω ℓ r) +
    (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) +
    ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.Fell ω ℓ r

theorem qHat3_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) : B.qHat3 ω ℓ r =
    if ℓ = 0 then B.qHat3Base ω r
    else B.qHat3Base ω r * (B.F0 ω r / B.Fell ω ℓ r) +
      (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.Fell ω ℓ r := rfl

@[simp] theorem qHat3_zero (ω r : ℝ) : B.qHat3 ω 0 r = B.qHat3Base ω r := by simp [qHat3_def]

theorem qHat3_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) : B.qHat3 ω ℓ r =
    B.qHat3Base ω r * (B.F0 ω r / B.Fell ω ℓ r) +
      (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.Fell ω ℓ r := by
  simp [qHat3_def, Nat.ne_of_gt hℓ]

/-- Standard-form second-derivative coefficient $\tilde{q}_1(r; \omega, \ell)$. -/
def qTilde1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then -1 else -(B.F0 ω r / B.Fell ω ℓ r)

theorem qTilde1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.qTilde1 ω ℓ r = if ℓ = 0 then -1 else -(B.F0 ω r / B.Fell ω ℓ r) := rfl

@[simp] theorem qTilde1_zero (ω r : ℝ) : B.qTilde1 ω 0 r = -1 := by simp [qTilde1_def]

theorem qTilde1_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qTilde1 ω ℓ r = -(B.F0 ω r / B.Fell ω ℓ r) := by simp [qTilde1_def, Nat.ne_of_gt hℓ]

theorem qTilde1_eq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hF0 : B.F0 ω r ≠ 0) :
    B.qTilde1 ω ℓ r = -(B.F0 ω r / B.Fell ω ℓ r) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp [qTilde1_zero, B.Fell_zero, div_self hF0]
  · exact B.qTilde1_of_pos ω (Nat.pos_of_ne_zero hℓ) r

/-- Standard-form first-derivative coefficient $\tilde{q}_2(r; \omega, \ell)$. -/
def qTilde2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)
  else ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)) *
      (B.F0 ω r / B.Fell ω ℓ r) +
    ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2)

theorem qTilde2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) : B.qTilde2 ω ℓ r =
    if ℓ = 0 then (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)
    else ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)) *
        (B.F0 ω r / B.Fell ω ℓ r) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) := rfl

@[simp] theorem qTilde2_zero (ω r : ℝ) : B.qTilde2 ω 0 r =
    (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ) := by simp [qTilde2_def]

theorem qTilde2_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) : B.qTilde2 ω ℓ r =
    ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)) *
        (B.F0 ω r / B.Fell ω ℓ r) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) := by
  simp [qTilde2_def, Nat.ne_of_gt hℓ]

theorem qTilde2_eq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hF0 : B.F0 ω r ≠ 0) : B.qTilde2 ω ℓ r =
    ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 2 / (r : ℂ)) *
        (B.F0 ω r / B.Fell ω ℓ r) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp [qTilde2_zero, B.Fell_zero, div_self hF0]
  · exact B.qTilde2_of_pos ω (Nat.pos_of_ne_zero hℓ) r

/-- Standard-form zero-order coefficient $\tilde{q}_3 = \hat{q}_3$. -/
def qTilde3 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ := B.qHat3 ω ℓ r

theorem qTilde3_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) : B.qTilde3 ω ℓ r = B.qHat3 ω ℓ r := rfl

theorem qTilde3_eq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hF0 : B.F0 ω r ≠ 0) : B.qTilde3 ω ℓ r =
    B.qHat3Base ω r * (B.F0 ω r / B.Fell ω ℓ r) +
      (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.Fell ω ℓ r := by
  rw [qTilde3_def]
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp [qHat3_zero, B.Fell_zero, div_self hF0]
  · exact B.qHat3_of_pos ω (Nat.pos_of_ne_zero hℓ) r

/-- Original modal ODE operator
$\mathfrak{L}_\ell a = \hat{q}_1 (r\partial_r)^2 a + \hat{q}_2 (r\partial_r) a + \hat{q}_3 a$. -/
def Lorigin (ω : ℝ) (ℓ : ℕ) (a : ℝ → ℂ) (r : ℝ) : ℂ :=
  B.qHat1 ω ℓ r * ((r : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ) * deriv a t) r) +
    B.qHat2 ω ℓ r * ((r : ℂ) * deriv a r) + B.qHat3 ω ℓ r * a r

theorem Lorigin_def (ω : ℝ) (ℓ : ℕ) (a : ℝ → ℂ) (r : ℝ) : B.Lorigin ω ℓ a r =
    B.qHat1 ω ℓ r * ((r : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ) * deriv a t) r) +
      B.qHat2 ω ℓ r * ((r : ℂ) * deriv a r) + B.qHat3 ω ℓ r * a r := rfl

theorem Lorigin_congr_nhds (ω : ℝ) (ℓ : ℕ) {a₁ a₂ : ℝ → ℂ} {r : ℝ} (h : a₁ =ᶠ[nhds r] a₂) :
    B.Lorigin ω ℓ a₁ r = B.Lorigin ω ℓ a₂ r := by
  have hmul : (fun t : ℝ ↦ (t : ℂ) * deriv a₁ t) =ᶠ[nhds r] fun t : ℝ ↦ (t : ℂ) * deriv a₂ t :=
    h.deriv.mono fun _ ht ↦ by dsimp only; rw [ht]
  rw [Lorigin_def, Lorigin_def, hmul.deriv_eq, h.deriv_eq, h.eq_of_nhds]

theorem Lorigin_const_mul (ω : ℝ) (ℓ : ℕ) (c : ℂ) (a : ℝ → ℂ) (r : ℝ) :
    B.Lorigin ω ℓ (fun t ↦ c * a t) r = c * B.Lorigin ω ℓ a r := by
  have h1 : (fun t : ℝ ↦ (t : ℂ) * deriv (fun s ↦ c * a s) t) =
      fun t : ℝ ↦ c * ((t : ℂ) * deriv a t) := by ext t; rw [deriv_const_mul_field]; ring
  rw [Lorigin_def, Lorigin_def, h1, deriv_const_mul_field, deriv_const_mul_field]; ring

/-- Standard second-order form of the original modal ODE operator:
$\tilde{q}_1 a'' + \tilde{q}_2 a' + \tilde{q}_3 a$. -/
def LoriginStd (ω : ℝ) (ℓ : ℕ) (a : ℝ → ℂ) (r : ℝ) : ℂ :=
  B.qTilde1 ω ℓ r * deriv (deriv a) r + B.qTilde2 ω ℓ r * deriv a r + B.qTilde3 ω ℓ r * a r

theorem LoriginStd_def (ω : ℝ) (ℓ : ℕ) (a : ℝ → ℂ) (r : ℝ) : B.LoriginStd ω ℓ a r =
    B.qTilde1 ω ℓ r * deriv (deriv a) r + B.qTilde2 ω ℓ r * deriv a r +
      B.qTilde3 ω ℓ r * a r := rfl

/-- Equivalence of `Lorigin` and `LoriginStd` for all $\ell \ge 0$ at $r > 0$. -/
theorem Lorigin_eq_LoriginStd (ω : ℝ) (ℓ : ℕ) {a : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha' : DifferentiableAt ℝ (deriv a) r) : B.Lorigin ω ℓ a r = B.LoriginStd ω ℓ a r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * deriv a t)
      (1 * deriv a r + (r : ℂ) * deriv (deriv a) r) r :=
    (Complex.ofRealCLM.hasDerivAt).mul ha'.hasDerivAt
  rw [Lorigin_def, LoriginStd_def, hmul.deriv, qTilde3_def]
  by_cases hℓ : ℓ = 0
  · subst hℓ; rw [qHat1_zero, qHat2_zero, qTilde1_zero, qTilde2_zero]; field_simp [hr0]; ring
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    rw [B.qHat1_of_pos ω hℓp, B.qHat2_of_pos ω hℓp, B.qTilde1_of_pos ω hℓp,
      B.qTilde2_of_pos ω hℓp]
    by_cases hFell : B.Fell ω ℓ r = 0
    · simp [hFell]
    · field_simp [hr0, hFell]; ring

/-- Conjugated (Schrödinger) modal ODE operator $\mathcal{L}_\ell u = -u'' + V_\ell(r) u$. -/
def Lconjug (ω : ℝ) (ℓ : ℕ) (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv u) r + B.potentialV ω ℓ r * u r

theorem Lconjug_def (ω : ℝ) (ℓ : ℕ) (u : ℝ → ℂ) (r : ℝ) :
    B.Lconjug ω ℓ u r = -deriv (deriv u) r + B.potentialV ω ℓ r * u r := rfl

theorem Lconjug_congr_nhds (ω : ℝ) (ℓ : ℕ) {u₁ u₂ : ℝ → ℂ} {r : ℝ} (h : u₁ =ᶠ[nhds r] u₂) :
    B.Lconjug ω ℓ u₁ r = B.Lconjug ω ℓ u₂ r := by
  rw [Lconjug_def, Lconjug_def, h.deriv.deriv_eq, h.eq_of_nhds]

theorem Lconjug_const_mul (ω : ℝ) (ℓ : ℕ) (c : ℂ) (u : ℝ → ℂ) (r : ℝ) :
    B.Lconjug ω ℓ (fun t ↦ c * u t) r = c * B.Lconjug ω ℓ u r := by
  have hd : deriv (fun t ↦ c * u t) = fun t ↦ c * deriv u t :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [Lconjug_def, Lconjug_def, hd, deriv_const_mul_field]; ring

/-- Right-hand side $\mathfrak{f}_\ell^m(r)$ of the original modal ODE. -/
def modalRhs (ω : ℝ) (ℓ : ℕ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((B.Rsun ^ 2 : ℝ) : ℂ) *
    (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        ((r : ℂ) * (invScaleHeight B.p0 r / B.gamma r : ℂ) -
          (r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) * g r /
        (B.Fell ω ℓ r * ((B.gamma r * B.p0 r : ℝ) : ℂ)) +
      (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / (r : ℂ)) *
        deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t /
          (B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ))) r +
      f r / ((B.gamma r * B.p0 r : ℝ) : ℂ))

theorem modalRhs_def (ω : ℝ) (ℓ : ℕ) (f g : ℝ → ℂ) (r : ℝ) : B.modalRhs ω ℓ f g r =
    ((B.Rsun ^ 2 : ℝ) : ℂ) *
      (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
          ((r : ℂ) * (invScaleHeight B.p0 r / B.gamma r : ℂ) -
            (r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) * g r /
          (B.Fell ω ℓ r * ((B.gamma r * B.p0 r : ℝ) : ℂ)) +
        (((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) / (r : ℂ)) *
          deriv (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t /
            (B.Fell ω ℓ t * ((B.gamma t * B.p0 t : ℝ) : ℂ))) r +
        f r / ((B.gamma r * B.p0 r : ℝ) : ℂ)) := rfl

@[simp] theorem modalRhs_zero (ω : ℝ) (f g : ℝ → ℂ) (r : ℝ) : B.modalRhs ω 0 f g r =
    ((B.Rsun ^ 2 : ℝ) : ℂ) * (f r / ((B.gamma r * B.p0 r : ℝ) : ℂ)) := by simp [modalRhs_def]

/-- Poloidal displacement coefficient $b_\ell^m(r)$ in terms of $a_\ell^m$ and $g_\ell^m$. -/
def modalB (ω : ℝ) (ℓ : ℕ) (a g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
      (-((r : ℂ) / B.Fell ω ℓ r) * deriv a r -
        ((2 / r - invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
          ((r : ℂ) / B.Fell ω ℓ r) * a r) -
    ((r : ℂ) ^ 2 / B.Fell ω ℓ r) * (((B.Rsun ^ 2 / (B.gamma r * B.p0 r) : ℝ) : ℂ) * g r)

theorem modalB_def (ω : ℝ) (ℓ : ℕ) (a g : ℝ → ℂ) (r : ℝ) : B.modalB ω ℓ a g r =
    ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (-((r : ℂ) / B.Fell ω ℓ r) * deriv a r -
          ((2 / r - invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
            ((r : ℂ) / B.Fell ω ℓ r) * a r) -
      ((r : ℂ) ^ 2 / B.Fell ω ℓ r) * (((B.Rsun ^ 2 / (B.gamma r * B.p0 r) : ℝ) : ℂ) * g r) := rfl

theorem modalB_div_sqrt (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (a g : ℝ → ℂ) (r : ℝ) :
    B.modalB ω ℓ a g r / ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) =
      -((r : ℂ) / B.Fell ω ℓ r) * deriv a r -
        ((2 / r - invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) *
          ((r : ℂ) / B.Fell ω ℓ r) * a r -
        ((r : ℂ) ^ 2 / B.Fell ω ℓ r) * (((B.Rsun ^ 2 / (B.gamma r * B.p0 r) : ℝ) : ℂ) *
          (g r / ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ))) := by
  have hsqrt : ((Real.sqrt ((ℓ * (ℓ + 1) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos hℓ (Nat.succ_pos ℓ)))))
  rw [modalB_def]; field_simp [hsqrt]

/-- Toroidal displacement coefficient $c_\ell^m(r)$. -/
def modalC (ω : ℝ) (h : ℝ → ℂ) (r : ℝ) : ℂ :=
  -(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / (((B.rho0 r * B.c0 r ^ 2 : ℝ) : ℂ) * B.F0 ω r))) * h r

theorem modalC_def (ω : ℝ) (h : ℝ → ℂ) (r : ℝ) : B.modalC ω h r =
    -(((B.Rsun ^ 2 : ℝ) : ℂ) *
      ((r : ℂ) ^ 2 / (((B.rho0 r * B.c0 r ^ 2 : ℝ) : ℂ) * B.F0 ω r))) * h r := rfl

theorem modalC_eq_frakF (ω : ℝ) (h : ℝ → ℂ) (r : ℝ) :
    B.modalC ω h r = -(((B.Rsun ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2 / B.frakF ω r)) * h r := by
  rw [modalC_def, B.frakF_def, mul_comm (B.rho0 r) (B.c0 r ^ 2)]

/-! ### Background regularity and Liouville conjugation theorem -/

private theorem contDiffAt_div_complex {f g : ℝ → ℂ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) (hg0 : g r ≠ 0) :
    ContDiffAt ℝ 2 (fun t ↦ f t / g t) r := by
  have hinv : ContDiffAt ℝ 2 (fun t ↦ (g t)⁻¹) r :=
    ((contDiffAt_inv (𝕜 := ℂ) hg0).restrict_scalars ℝ).comp r hg
  simpa only [div_eq_mul_inv] using hf.mul hinv

private theorem contDiffOn_phi0Deriv : ContDiffOn ℝ 2 B.phi0Deriv (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ B.phi0Deriv (Set.Ioi 0) :=
    fun _ ht ↦ (B.differentiableAt_phi0Deriv ht).differentiableWithinAt
  have hρ : ContDiffOn ℝ 2 B.rho0 (Set.Ioi 0) := B.contDiff_rho0.mono Set.Ioi_subset_Ici_self
  have hinv : ContDiffOn ℝ 2 (fun t : ℝ ↦ (2 : ℝ) / t) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun _ ht ↦ ne_of_gt ht
  have hd_eq : Set.EqOn (deriv B.phi0Deriv)
      (fun t ↦ 4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 t - (2 / t) * B.phi0Deriv t)
      (Set.Ioi 0) := fun _ ht ↦ B.deriv_phi0Deriv ht
  have h1 : ContDiffOn ℝ 1 B.phi0Deriv (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff, by simp, ((contDiffOn_const.mul (hρ.of_le (by norm_num))).sub
      ((hinv.of_le (by norm_num)).mul (contDiffOn_zero.mpr hdiff.continuousOn))).congr hd_eq⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff, by simp, ((contDiffOn_const.mul (hρ.of_le (by norm_num))).sub
    ((hinv.of_le (by norm_num)).mul h1)).congr hd_eq⟩

private theorem contDiffAt_Ehe {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 B.Ehe r := by
  have hp3 : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
  have hsh_p0 : ContDiffAt ℝ 2 (invScaleHeight B.p0) r := by
    have hsh : invScaleHeight B.p0 = fun t ↦ -(deriv B.p0 t) / B.p0 t :=
      funext fun t ↦ invScaleHeight_def B.p0 t
    rw [hsh]
    exact (hp3.derivWithin (by norm_num)).neg.div (hp3.of_le (by norm_num))
      (ne_of_gt (B.p0_pos r (le_of_lt hr)))
  have hfun : B.Ehe = fun t ↦ B.phi0Deriv t / B.c0 t ^ 2 - invScaleHeight B.p0 t / B.gamma t := by
    ext t; rw [B.Ehe_def, hydrostaticDeviation_def, B.phi0Deriv_def]
  rw [hfun]
  exact ((B.contDiffOn_phi0Deriv.contDiffAt (Ioi_mem_nhds hr)).div
      (B.contDiffOn_c0_sq.contDiffAt (Ici_mem_nhds hr))
      (pow_ne_zero 2 (ne_of_gt (B.c0_pos r (le_of_lt hr))))).sub
    (hsh_p0.div (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr))
      (ne_of_gt (B.gamma_pos (le_of_lt hr))))

theorem contDiffAt_F0 (ω : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (B.F0 ω) r := by
  have hσ : ContDiffAt ℝ 2 (B.sigmaSq ω) r := by
    have hfun : B.sigmaSq ω = fun t ↦
        ((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma ω t : ℂ) :=
      funext fun t ↦ B.sigmaSq_def ω t
    rw [hfun]
    exact contDiffAt_const.add (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r
      ((B.contDiff_Gamma ω).contDiffAt (Ici_mem_nhds hr))))
  have hk0 : ContDiffAt ℝ 2 (B.k0Sq ω) r := by
    have hfun : B.k0Sq ω = fun t ↦
        ((B.Rsun ^ 2 : ℝ) : ℂ) * (B.sigmaSq ω t / ((B.c0 t ^ 2 : ℝ) : ℂ)) :=
      funext fun t ↦ B.k0Sq_def ω t
    rw [hfun]
    exact contDiffAt_const.mul (contDiffAt_div_complex hσ
      (Complex.ofRealCLM.contDiff.contDiffAt.comp r
        (B.contDiffOn_c0_sq.contDiffAt (Ici_mem_nhds hr)))
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (B.c0_pos r (le_of_lt hr))))))
  have hfun : B.F0 ω = fun t ↦ B.k0Sq ω t * (t : ℂ) ^ 2 - (t : ℂ) * (B.Ehe t : ℂ) :=
    funext fun t ↦ B.F0_def ω t
  rw [hfun]
  have hid : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  exact (hk0.mul (hid.pow 2)).sub
    (hid.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r (B.contDiffAt_Ehe hr)))

theorem contDiffAt_Fell (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (B.Fell ω ℓ) r := by
  have hfun : B.Fell ω ℓ = fun t ↦ B.F0 ω t - ((ℓ * (ℓ + 1) : ℕ) : ℂ) :=
    funext fun t ↦ B.Fell_eq_F0_sub ω ℓ t
  rw [hfun]; exact (B.contDiffAt_F0 ω hr).sub contDiffAt_const

theorem differentiableAt_invScaleHeight_gamma_p0 {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r := by
  have hgp : ContDiffAt ℝ 2 (fun t ↦ B.gamma t * B.p0 t) r :=
    (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr)).mul
      ((B.contDiff_p0.of_le (by norm_num)).contDiffAt (Ici_mem_nhds hr))
  have hsh : invScaleHeight (fun t ↦ B.gamma t * B.p0 t) =
      fun t ↦ -(deriv (fun s ↦ B.gamma s * B.p0 s) t) / (B.gamma t * B.p0 t) :=
    funext fun t ↦ invScaleHeight_def (fun s ↦ B.gamma s * B.p0 s) t
  rw [hsh]
  exact ((hgp.derivWithin (by norm_num)).differentiableAt one_ne_zero).neg.div
    (hgp.differentiableAt (by norm_num))
    (mul_ne_zero (ne_of_gt (B.gamma_pos (le_of_lt hr))) (ne_of_gt (B.p0_pos r (le_of_lt hr))))

theorem differentiableAt_frakT (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) :
    DifferentiableAt ℝ (B.frakT ω ℓ) r := by
  have hF0c := B.contDiffAt_F0 ω hr
  have hfun : B.frakT ω ℓ = fun t ↦ deriv (B.F0 ω) t / (B.Fell ω ℓ t * B.F0 ω t) :=
    funext fun t ↦ B.frakT_def ω ℓ t
  rw [hfun]
  exact ((hF0c.derivWithin (by norm_num)).differentiableAt one_ne_zero).div
    (((B.contDiffAt_Fell ω ℓ hr).differentiableAt (by norm_num)).mul
      (hF0c.differentiableAt (by norm_num))) (mul_ne_zero hFell hF0)

private theorem contDiffAt_cpow_const_real {g : ℝ → ℂ} {r : ℝ} {c : ℂ}
    (hg : ContDiffAt ℝ 2 g r) (h0 : g r ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (fun t ↦ g t ^ c) r := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (Complex.log z * c)) (g r) :=
    ((analyticAt_clog h0).mul analyticAt_const).cexp
  have hcd : ContDiffAt ℂ 2 (fun z : ℂ ↦ z ^ c) (g r) := by
    refine (han.contDiffAt.of_le le_top).congr_of_eventuallyEq ?_
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds h0] with z hz
    exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz) c
  exact (hcd.restrict_scalars ℝ).comp r hg

private theorem hasDerivAt_cpow_half_real {g : ℝ → ℂ} {g' : ℂ} {r : ℝ}
    (hg : HasDerivAt g g' r) (h0 : g r ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ ↦ g t ^ ((1 : ℂ) / 2))
      (((1 : ℂ) / 2) * g r ^ (((1 : ℂ) / 2) - 1) * g') r := by
  have hc := (Complex.hasStrictDerivAt_cpow_const (c := (1 : ℂ) / 2) h0).hasDerivAt
  have hf : HasFDerivAt (fun z : ℂ ↦ z ^ ((1 : ℂ) / 2))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (((1 : ℂ) / 2) * g r ^ (((1 : ℂ) / 2) - 1))).restrictScalars ℝ) (g r) :=
    hc.hasFDerivAt.restrictScalars ℝ
  exact (hf.comp_hasDerivAt r hg).congr_deriv (by
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, mul_comm])

private theorem cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ ((1 : ℂ) / 2) ≠ 0 := by
  intro h
  have hsq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
  rw [h, zero_pow two_ne_zero] at hsq; exact hz hsq.symm

theorem liouvilleFactor_ne_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) : B.liouvilleFactor ω ℓ r ≠ 0 := by
  rw [B.liouvilleFactor_def]
  have hden : ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := B.c0_pos r (le_of_lt hr); have := B.rho0_pos r (le_of_lt hr); positivity
  exact mul_ne_zero (one_div_ne_zero hden)
    (div_ne_zero (cpow_half_ne_zero hFell) (cpow_half_ne_zero hF0))

theorem Fell_mem_slitPlane_of_pos {ω r : ℝ} (ℓ : ℕ) (hω : 0 < ω) (hr : 0 < r)
    (hΓ : 0 < B.Gamma ω r) : B.Fell ω ℓ r ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (B.Fell_im_pos (ℓ := ℓ) hω hr hΓ)))

theorem F0_mem_slitPlane_of_pos {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r)
    (hΓ : 0 < B.Gamma ω r) : B.F0 ω r ∈ Complex.slitPlane := by
  simpa [B.Fell_zero] using B.Fell_mem_slitPlane_of_pos 0 hω hr hΓ

theorem contDiffAt_liouvilleFactor (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ∈ Complex.slitPlane) (hFell : B.Fell ω ℓ r ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (B.liouvilleFactor ω ℓ) r := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have hsqrt : ContDiffAt ℝ 2 (fun t ↦ Real.sqrt (B.rho0 t)) r :=
    (Real.contDiffAt_sqrt (ne_of_gt (B.rho0_pos r hr0))).comp r
      (B.contDiff_rho0.contDiffAt (Ici_mem_nhds hr))
  have hden : ContDiffAt ℝ 2 (fun t ↦ ((t * B.c0 t * Real.sqrt (B.rho0 t) : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r
      ((contDiffAt_id.mul (B.contDiffOn_c0.contDiffAt (Ici_mem_nhds hr))).mul hsqrt)
  have hden0 : ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := B.c0_pos r hr0; have := B.rho0_pos r hr0; positivity
  have hfun : B.liouvilleFactor ω ℓ = fun t ↦
      (1 / ((t * B.c0 t * Real.sqrt (B.rho0 t) : ℝ) : ℂ)) *
        (B.Fell ω ℓ t ^ ((1 : ℂ) / 2) / B.F0 ω t ^ ((1 : ℂ) / 2)) :=
    funext fun t ↦ B.liouvilleFactor_def ω ℓ t
  rw [hfun]
  exact (contDiffAt_div_complex contDiffAt_const hden hden0).mul
    (contDiffAt_div_complex (contDiffAt_cpow_const_real (B.contDiffAt_Fell ω ℓ hr) hFell)
      (contDiffAt_cpow_const_real (B.contDiffAt_F0 ω hr) hF0)
      (cpow_half_ne_zero (Complex.slitPlane_ne_zero hF0)))

/-- Exact logarithmic derivative of the Liouville factor $\mathfrak{I}_\ell(r)$. -/
theorem deriv_liouvilleFactor_div (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ∈ Complex.slitPlane) (hFell : B.Fell ω ℓ r ∈ Complex.slitPlane) :
    deriv (B.liouvilleFactor ω ℓ) r / B.liouvilleFactor ω ℓ r =
      -(1 / (r : ℂ)) + ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℝ) : ℂ) / 2 +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakT ω ℓ r / 2 := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have hF0_ne : B.F0 ω r ≠ 0 := Complex.slitPlane_ne_zero hF0
  have hFell_ne : B.Fell ω ℓ r ≠ 0 := Complex.slitPlane_ne_zero hFell
  have hgp_pos : 0 < B.gamma r * B.p0 r := mul_pos (B.gamma_pos hr0) (B.p0_pos r hr0)
  have hsgp_ne : Real.sqrt (B.gamma r * B.p0 r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgp_pos)
  have hgp_eq : (fun t ↦ t * B.c0 t * Real.sqrt (B.rho0 t)) =ᶠ[nhds r]
      fun t ↦ t * Real.sqrt (B.gamma t * B.p0 t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [mul_assoc, ← Real.sqrt_sq (le_of_lt (B.c0_pos t (le_of_lt ht))),
      ← Real.sqrt_mul (sq_nonneg (B.c0 t)), B.adiabatic t (le_of_lt ht)]
  have hden_r_ne : r * Real.sqrt (B.gamma r * B.p0 r) ≠ 0 := mul_ne_zero (ne_of_gt hr) hsgp_ne
  have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (B.gamma t * B.p0 t))
      (deriv (fun t ↦ B.gamma t * B.p0 t) r / (2 * Real.sqrt (B.gamma r * B.p0 r))) r :=
    ((Real.hasDerivAt_sqrt (ne_of_gt hgp_pos)).comp r
      (((B.differentiableAt_gamma hr).fun_mul (B.differentiableAt_p0 hr)).hasDerivAt)).congr_deriv
      (by field_simp [hsgp_ne])
  have hden_real : HasDerivAt (fun t ↦ t * Real.sqrt (B.gamma t * B.p0 t))
      (Real.sqrt (B.gamma r * B.p0 r) +
        r * deriv (fun t ↦ B.gamma t * B.p0 t) r / (2 * Real.sqrt (B.gamma r * B.p0 r))) r :=
    ((hasDerivAt_id r).fun_mul hsqrt_d).congr_deriv (by simp only [id_eq]; ring)
  set A : ℝ → ℂ := fun t ↦ (((t * Real.sqrt (B.gamma t * B.p0 t))⁻¹ : ℝ) : ℂ)
  set A' : ℂ := ((-(Real.sqrt (B.gamma r * B.p0 r) +
      r * deriv (fun t ↦ B.gamma t * B.p0 t) r / (2 * Real.sqrt (B.gamma r * B.p0 r))) /
    (r * Real.sqrt (B.gamma r * B.p0 r)) ^ 2 : ℝ) : ℂ)
  have hA : HasDerivAt A A' r := (hden_real.fun_inv hden_r_ne).ofReal_comp
  have hA_ne : A r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hden_r_ne)
  have hA_log : A' / A r =
      -(1 / (r : ℂ)) + ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℝ) : ℂ) / 2 := by
    rw [invScaleHeight_def]
    have hreal : (-(Real.sqrt (B.gamma r * B.p0 r) +
          r * deriv (fun t ↦ B.gamma t * B.p0 t) r / (2 * Real.sqrt (B.gamma r * B.p0 r))) /
        (r * Real.sqrt (B.gamma r * B.p0 r)) ^ 2) / (r * Real.sqrt (B.gamma r * B.p0 r))⁻¹ =
        -(1 / r) + (-(deriv (fun t ↦ B.gamma t * B.p0 t) r) / (B.gamma r * B.p0 r)) / 2 := by
      have hsq : Real.sqrt (B.gamma r * B.p0 r) ^ 2 = B.gamma r * B.p0 r :=
        Real.sq_sqrt (le_of_lt hgp_pos)
      field_simp [ne_of_gt hr, hsgp_ne, ne_of_gt (B.gamma_pos hr0), ne_of_gt (B.p0_pos r hr0)]
      rw [hsq]; ring
    simpa [A, A', Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg] using
      congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  have hF0_d : HasDerivAt (B.F0 ω) (deriv (B.F0 ω) r) r :=
    ((B.contDiffAt_F0 ω hr).differentiableAt (by norm_num)).hasDerivAt
  have hFell_d : HasDerivAt (B.Fell ω ℓ) (deriv (B.F0 ω) r) r := by
    have hfun : B.Fell ω ℓ = fun t ↦ B.F0 ω t - ((ℓ * (ℓ + 1) : ℕ) : ℂ) :=
      funext fun t ↦ B.Fell_eq_F0_sub ω ℓ t
    rw [hfun]; exact hF0_d.sub_const _
  set Bf : ℝ → ℂ := fun t ↦ B.Fell ω ℓ t ^ ((1 : ℂ) / 2)
  set Cf : ℝ → ℂ := fun t ↦ B.F0 ω t ^ ((1 : ℂ) / 2)
  have hBne : Bf r ≠ 0 := cpow_half_ne_zero hFell_ne
  have hCne : Cf r ≠ 0 := cpow_half_ne_zero hF0_ne
  have hBC := (hasDerivAt_cpow_half_real hFell_d hFell).fun_div
    (hasDerivAt_cpow_half_real hF0_d hF0) hCne
  have hI_ev : B.liouvilleFactor ω ℓ =ᶠ[nhds r] fun t ↦ A t * (Bf t / Cf t) := by
    filter_upwards [hgp_eq] with t ht
    rw [B.liouvilleFactor_def, ht]; simp [A, Bf, Cf, one_div]
  have hI_d := (hA.fun_mul hBC).congr_of_eventuallyEq hI_ev
  rw [hI_d.deriv, hI_ev.eq_of_nhds, B.frakT_def]
  have hsplit : (A' * (Bf r / Cf r) + A r * (((1 : ℂ) / 2 * B.Fell ω ℓ r ^ (((1 : ℂ) / 2) - 1) *
        deriv (B.F0 ω) r * Cf r - Bf r * ((1 : ℂ) / 2 * B.F0 ω r ^ (((1 : ℂ) / 2) - 1) *
        deriv (B.F0 ω) r)) / Cf r ^ 2)) / (A r * (Bf r / Cf r)) =
      A' / A r + ((1 : ℂ) / 2 * (B.Fell ω ℓ r ^ (((1 : ℂ) / 2) - 1) / Bf r) * deriv (B.F0 ω) r -
        (1 : ℂ) / 2 * (B.F0 ω r ^ (((1 : ℂ) / 2) - 1) / Cf r) * deriv (B.F0 ω) r) := by
    field_simp [hA_ne, hBne, hCne]
  rw [hsplit, hA_log]
  have hcpow_r (z : ℂ) (hz : z ≠ 0) : z ^ (((1 : ℂ) / 2) - 1) / z ^ ((1 : ℂ) / 2) = z⁻¹ := by
    rw [← Complex.cpow_sub _ _ hz]; norm_num [Complex.cpow_neg_one]
  dsimp only [Bf, Cf]
  rw [hcpow_r _ hFell_ne, hcpow_r _ hF0_ne]
  congr 1; field_simp [hF0_ne, hFell_ne]; rw [B.Fell_eq_F0_sub]; ring

/-- General Liouville conjugation theorem: for any nonvanishing twice-differentiable factor
$I : \mathbb{R} \to \mathbb{C}$ satisfying the logarithmic-derivative identity of
$\mathfrak{I}_\ell$ near $r > 0$,
$\mathfrak{L}_\ell (I u)(r) = \frac{\mathsf{F}_0(r)}{\mathsf{F}_\ell(r)} I(r)
\mathcal{L}_\ell u(r)$. -/
theorem Lorigin_mul_liouville (ω : ℝ) (ℓ : ℕ) {I u : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) (hI0 : I r ≠ 0)
    (hI_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ I t)
    (hI'_diff : DifferentiableAt ℝ (deriv I) r)
    (hI_log : (fun t ↦ deriv I t / I t) =ᶠ[nhds r]
      fun t ↦ -(1 / (t : ℂ)) + ((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t : ℝ) : ℂ) / 2 +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakT ω ℓ t / 2)
    (hu_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ u t)
    (hu'_diff : DifferentiableAt ℝ (deriv u) r) :
    B.Lorigin ω ℓ (fun t ↦ I t * u t) r =
      (B.F0 ω r / B.Fell ω ℓ r) * I r * B.Lconjug ω ℓ u r := by
  have hI_diff := hI_ev.self_of_nhds
  have hu_diff := hu_ev.self_of_nhds
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hγ_ne : (B.gamma r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (B.gamma_pos (le_of_lt hr)))
  set L : ℝ → ℂ := fun t ↦
    -(1 / (t : ℂ)) + ((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t : ℝ) : ℂ) / 2 +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakT ω ℓ t / 2
  have hI'_eq : deriv I r = L r * I r := (div_eq_iff hI0).mp hI_log.eq_of_nhds
  have hI''_eq : deriv (deriv I) r = (deriv L r + L r ^ 2) * I r := by
    have hLd : deriv L r = (deriv (deriv I) r * I r - deriv I r ^ 2) / I r ^ 2 := by
      rw [← hI_log.deriv_eq, deriv_fun_div hI'_diff hI_diff hI0]; ring
    rw [hLd, hI'_eq]; field_simp [hI0]; ring
  have hL_deriv_val : deriv L r =
      1 / (r : ℂ) ^ 2 +
        ((deriv (invScaleHeight (fun s ↦ B.gamma s * B.p0 s)) r : ℝ) : ℂ) / 2 +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.frakT ω ℓ) r / 2 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -((1 : ℂ) / (t : ℂ))) (1 / (r : ℂ) ^ 2) r := by
      have hreal : HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (1 / r ^ 2) r := by
        simpa [one_div, neg_div] using (hasDerivAt_inv (ne_of_gt hr)).fun_neg
      exact (hreal.ofReal_comp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [one_div])).congr_deriv (by push_cast; rfl)
    have h2 :=
      ((B.differentiableAt_invScaleHeight_gamma_p0 hr).hasDerivAt.ofReal_comp).div_const 2
    have h3 := (((B.differentiableAt_frakT ω ℓ hr hF0 hFell).hasDerivAt).const_mul
      ((ℓ * (ℓ + 1) : ℕ) : ℂ)).div_const 2
    exact ((h1.fun_add h2).fun_add h3).deriv
  have hev_d :
      deriv (fun t ↦ I t * u t) =ᶠ[nhds r] fun t ↦ deriv I t * u t + I t * deriv u t := by
    filter_upwards [hI_ev, hu_ev] with t hIt hut; exact deriv_fun_mul hIt hut
  have hd_mul : HasDerivAt (deriv (fun t ↦ I t * u t))
      (deriv (deriv I) r * u r + 2 * deriv I r * deriv u r + I r * deriv (deriv u) r) r :=
    (((hI'_diff.hasDerivAt.fun_mul hu_diff.hasDerivAt).fun_add
      (hI_diff.hasDerivAt.fun_mul hu'_diff.hasDerivAt)).congr_of_eventuallyEq hev_d).congr_deriv
      (by ring)
  rw [B.Lorigin_eq_LoriginStd ω ℓ hr hd_mul.differentiableAt, B.LoriginStd_def, hd_mul.deriv,
    hev_d.eq_of_nhds, hI''_eq, hI'_eq, B.Lconjug_def]
  have hpot :
      L r ^ 2 - deriv L r + (B.Fell ω ℓ r / B.F0 ω r) * B.qTilde3 ω ℓ r = B.potentialV ω ℓ r := by
    rw [hL_deriv_val, B.qTilde3_eq ω ℓ hF0, B.qHat3Base_def]
    by_cases hℓ : ℓ = 0
    · subst hℓ
      rw [B.potentialV_zero, B.potentialV0_eq_scattering ω hr, B.ksfSq_def, B.etaCoeff_def,
        B.Fell_zero]
      simp only [L, zero_mul, Nat.cast_zero, zero_div, add_zero, div_self hF0, one_mul]
      push_cast; field_simp [hr_ne, hγ_ne]; ring
    · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
      rw [B.potentialV_of_pos ω hℓp, B.potentialV0_eq_scattering ω hr, B.horizWavenumberSq_def,
        B.ksfSq_def, B.etaCoeff_def, B.frakT_def]
      have hk0 : B.k0Sq ω r * (r : ℂ) ^ 2 = B.F0 ω r + (r : ℂ) * (B.Ehe r : ℂ) := by
        rw [B.F0_def]; ring
      have hratio :
          1 + ((r : ℂ) * (B.Ehe r : ℂ) - (r : ℂ) ^ 2 * (B.kBuoyancySq r : ℂ)) / B.F0 ω r =
          (r : ℂ) ^ 2 * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) / B.F0 ω r := by
        field_simp [hF0]; linear_combination -hk0
      rw [hratio]; dsimp only [L]; rw [B.frakT_def]
      push_cast; field_simp [hr_ne, hγ_ne, hF0, hFell]; ring
  rw [B.qTilde1_eq ω ℓ hF0, B.qTilde2_eq ω ℓ hF0]
  have hcoeff1 :
      (-(B.F0 ω r / B.Fell ω ℓ r)) * (2 * L r) +
        (((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) r : ℂ) - 2 / (r : ℂ)) *
            (B.F0 ω r / B.Fell ω ℓ r) +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2)) = 0 := by
    dsimp only [L]; rw [B.frakT_def]; field_simp [hr_ne, hF0, hFell]; ring
  have hcoeff0 :
      (-(B.F0 ω r / B.Fell ω ℓ r)) * (deriv L r + L r ^ 2) +
        (((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) r : ℂ) - 2 / (r : ℂ)) *
            (B.F0 ω r / B.Fell ω ℓ r) +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2)) * L r +
        B.qTilde3 ω ℓ r =
      (B.F0 ω r / B.Fell ω ℓ r) * B.potentialV ω ℓ r := by
    rw [← hpot]
    have hq2 :
        ((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) r : ℂ) - 2 / (r : ℂ)) *
            (B.F0 ω r / B.Fell ω ℓ r) +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2) =
        2 * (B.F0 ω r / B.Fell ω ℓ r) * L r := by linear_combination hcoeff1
    rw [hq2]; field_simp [hF0, hFell]; ring
  linear_combination I r * deriv u r * hcoeff1 + I r * u r * hcoeff0

/-- Exact equivalence between $\mathfrak{L}_\ell(I u) = \mathrm{rhs}$ and
$\mathcal{L}_\ell u = +\frac{\mathsf{F}_\ell}{I \mathsf{F}_0} \mathrm{rhs}$. -/
theorem Lorigin_eq_iff_Lconjug_eq (ω : ℝ) (ℓ : ℕ) {I u : ℝ → ℂ} {r : ℝ} {rhs : ℂ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) (hI0 : I r ≠ 0)
    (hI_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ I t)
    (hI'_diff : DifferentiableAt ℝ (deriv I) r)
    (hI_log : (fun t ↦ deriv I t / I t) =ᶠ[nhds r]
      fun t ↦ -(1 / (t : ℂ)) + ((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t : ℝ) : ℂ) / 2 +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakT ω ℓ t / 2)
    (hu_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ u t)
    (hu'_diff : DifferentiableAt ℝ (deriv u) r) :
    B.Lorigin ω ℓ (fun t ↦ I t * u t) r = rhs ↔
      B.Lconjug ω ℓ u r = (B.Fell ω ℓ r / (I r * B.F0 ω r)) * rhs := by
  rw [B.Lorigin_mul_liouville ω ℓ hr hF0 hFell hI0 hI_ev hI'_diff hI_log hu_ev hu'_diff]
  constructor
  · intro h; rw [← h]; field_simp [hF0, hFell, hI0]
  · intro h; rw [h]; field_simp [hF0, hFell, hI0]

/-- Liouville conjugation specialized to `B.liouvilleFactor ω ℓ` on the complex slit plane. -/
theorem Lorigin_mul_liouvilleFactor (ω : ℝ) (ℓ : ℕ) {u : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ∈ Complex.slitPlane) (hFell : B.Fell ω ℓ r ∈ Complex.slitPlane)
    (hu_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ u t)
    (hu'_diff : DifferentiableAt ℝ (deriv u) r) :
    B.Lorigin ω ℓ (fun t ↦ B.liouvilleFactor ω ℓ t * u t) r =
      (B.F0 ω r / B.Fell ω ℓ r) * B.liouvilleFactor ω ℓ r * B.Lconjug ω ℓ u r := by
  have hF0_ne := Complex.slitPlane_ne_zero hF0
  have hFell_ne := Complex.slitPlane_ne_zero hFell
  have hI_cd := B.contDiffAt_liouvilleFactor ω ℓ hr hF0 hFell
  have hI_log : (fun t ↦ deriv (B.liouvilleFactor ω ℓ) t / B.liouvilleFactor ω ℓ t) =ᶠ[nhds r]
      fun t ↦ -(1 / (t : ℂ)) + ((invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t : ℝ) : ℂ) / 2 +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * B.frakT ω ℓ t / 2 := by
    filter_upwards [Ioi_mem_nhds hr,
      (B.contDiffAt_F0 ω hr).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hF0),
      (B.contDiffAt_Fell ω ℓ hr).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hFell)] with t ht ht0 htl
    exact B.deriv_liouvilleFactor_div ω ℓ ht ht0 htl
  exact B.Lorigin_mul_liouville ω ℓ hr hF0_ne hFell_ne
    (B.liouvilleFactor_ne_zero ω ℓ hr hF0_ne hFell_ne)
    (eventually_diff_of_contDiffAt2 hI_cd)
    ((hI_cd.derivWithin (by norm_num)).differentiableAt one_ne_zero) hI_log hu_ev hu'_diff

/-- Liouville conjugation for `B.liouvilleFactor ω ℓ` under $\omega > 0$ and
$\Gamma(\omega, r) > 0$. -/
theorem Lorigin_mul_liouvilleFactor_of_pos {ω r : ℝ} (ℓ : ℕ) {u : ℝ → ℂ}
    (hω : 0 < ω) (hr : 0 < r) (hΓ : 0 < B.Gamma ω r)
    (hu_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ u t)
    (hu'_diff : DifferentiableAt ℝ (deriv u) r) :
    B.Lorigin ω ℓ (fun t ↦ B.liouvilleFactor ω ℓ t * u t) r =
      (B.F0 ω r / B.Fell ω ℓ r) * B.liouvilleFactor ω ℓ r * B.Lconjug ω ℓ u r :=
  B.Lorigin_mul_liouvilleFactor ω ℓ hr (B.F0_mem_slitPlane_of_pos hω hr hΓ)
    (B.Fell_mem_slitPlane_of_pos ℓ hω hr hΓ) hu_ev hu'_diff

/-- Equivalence between original and conjugated modal ODEs for `B.liouvilleFactor ω ℓ` under
$\omega > 0$ and $\Gamma(\omega, r) > 0$. -/
theorem Lorigin_eq_iff_Lconjug_eq_of_pos {ω r : ℝ} (ℓ : ℕ) {u : ℝ → ℂ} {rhs : ℂ}
    (hω : 0 < ω) (hr : 0 < r) (hΓ : 0 < B.Gamma ω r)
    (hu_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ u t)
    (hu'_diff : DifferentiableAt ℝ (deriv u) r) :
    B.Lorigin ω ℓ (fun t ↦ B.liouvilleFactor ω ℓ t * u t) r = rhs ↔
      B.Lconjug ω ℓ u r = (B.Fell ω ℓ r / (B.liouvilleFactor ω ℓ r * B.F0 ω r)) * rhs := by
  have hF0_ne := B.F0_ne_zero_of_pos hω hr hΓ
  have hFell_ne := B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hr hΓ
  have hI_ne := B.liouvilleFactor_ne_zero ω ℓ hr hF0_ne hFell_ne
  rw [B.Lorigin_mul_liouvilleFactor_of_pos ℓ hω hr hΓ hu_ev hu'_diff]
  constructor
  · intro h; rw [← h]; field_simp [hF0_ne, hFell_ne, hI_ne]
  · intro h; rw [h]; field_simp [hF0_ne, hFell_ne, hI_ne]

/-! ### Dirichlet boundary value problem conjugation -/

/-- Normalized Liouville scaling factor
$\mathcal{K}(r, r_{\max}) = \mathfrak{I}_\ell(r_{\max}) / \mathfrak{I}_\ell(r)$. -/
def conjugRatio (ω : ℝ) (ℓ : ℕ) (r rmax : ℝ) : ℂ :=
  B.liouvilleFactor ω ℓ rmax / B.liouvilleFactor ω ℓ r

theorem conjugRatio_def (ω : ℝ) (ℓ : ℕ) (r rmax : ℝ) :
    B.conjugRatio ω ℓ r rmax = B.liouvilleFactor ω ℓ rmax / B.liouvilleFactor ω ℓ r := rfl

theorem conjugRatio_self (ω : ℝ) (ℓ : ℕ) {rmax : ℝ} (hI : B.liouvilleFactor ω ℓ rmax ≠ 0) :
    B.conjugRatio ω ℓ rmax rmax = 1 := by
  rw [conjugRatio_def, div_self hI]

/-- Dirichlet BVP conjugation: if $w_{\mathrm{org}}$ solves $\mathfrak{L}_\ell w_{\mathrm{org}} =
0$ on $(0, r_{\max})$ with $w_{\mathrm{org}}(r_{\max}) = 1$, then
$w_{\mathrm{cjg}}(r) := \mathcal{K}(r, r_{\max}) w_{\mathrm{org}}(r)$ solves
$\mathcal{L}_\ell w_{\mathrm{cjg}} = 0$ on $(0, r_{\max})$ with
$w_{\mathrm{cjg}}(r_{\max}) = 1$. -/
theorem dirichletBVP_conjugation {ω rmax : ℝ} (ℓ : ℕ) {w_org : ℝ → ℂ}
    (hω : 0 < ω) (hrmax : 0 < rmax) (hΓ : ∀ r ∈ Set.Ioc 0 rmax, 0 < B.Gamma ω r)
    (hw_diff : ∀ r ∈ Set.Ioo 0 rmax,
      DifferentiableAt ℝ w_org r ∧ DifferentiableAt ℝ (deriv w_org) r)
    (hw_ode : ∀ r ∈ Set.Ioo 0 rmax, B.Lorigin ω ℓ w_org r = 0)
    (hw_bc : w_org rmax = 1) :
    (∀ r ∈ Set.Ioo 0 rmax,
      B.Lconjug ω ℓ (fun t ↦ B.conjugRatio ω ℓ t rmax * w_org t) r = 0) ∧
      B.conjugRatio ω ℓ rmax rmax * w_org rmax = 1 := by
  set w_cjg : ℝ → ℂ := fun t ↦ B.conjugRatio ω ℓ t rmax * w_org t
  have hI_rmax : B.liouvilleFactor ω ℓ rmax ≠ 0 := by
    have hΓm := hΓ rmax ⟨hrmax, le_rfl⟩
    exact B.liouvilleFactor_ne_zero ω ℓ hrmax (B.F0_ne_zero_of_pos hω hrmax hΓm)
      (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrmax hΓm)
  refine ⟨?_, by rw [B.conjugRatio_self ω ℓ hI_rmax, hw_bc, mul_one]⟩
  intro r hr
  have hΓr : 0 < B.Gamma ω r := hΓ r ⟨hr.1, le_of_lt hr.2⟩
  have hI_cd := B.contDiffAt_liouvilleFactor ω ℓ hr.1 (B.F0_mem_slitPlane_of_pos hω hr.1 hΓr)
    (B.Fell_mem_slitPlane_of_pos ℓ hω hr.1 hΓr)
  have hI_ne := B.liouvilleFactor_ne_zero ω ℓ hr.1 (B.F0_ne_zero_of_pos hω hr.1 hΓr)
    (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hr.1 hΓr)
  have hK_cd : ContDiffAt ℝ 2 (fun t ↦ B.conjugRatio ω ℓ t rmax) r := by
    have hfun : (fun t ↦ B.conjugRatio ω ℓ t rmax) =
        fun t ↦ B.liouvilleFactor ω ℓ rmax / B.liouvilleFactor ω ℓ t :=
      funext fun t ↦ B.conjugRatio_def ω ℓ t rmax
    rw [hfun]; exact contDiffAt_div_complex contDiffAt_const hI_cd hI_ne
  have hK_ev := eventually_diff_of_contDiffAt2 hK_cd
  have hw_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ w_org t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht; exact (hw_diff t ht).1
  have hwc_ev : ∀ᶠ t in nhds r, DifferentiableAt ℝ w_cjg t := by
    filter_upwards [hK_ev, hw_ev] with t hKt hwt; exact hKt.fun_mul hwt
  have hwc'_diff : DifferentiableAt ℝ (deriv w_cjg) r := by
    have hev : deriv w_cjg =ᶠ[nhds r] fun t ↦
        deriv (fun s ↦ B.conjugRatio ω ℓ s rmax) t * w_org t +
          B.conjugRatio ω ℓ t rmax * deriv w_org t := by
      filter_upwards [hK_ev, hw_ev] with t hKt hwt; exact deriv_fun_mul hKt hwt
    exact ((((hK_cd.derivWithin (by norm_num)).differentiableAt one_ne_zero).fun_mul
      (hw_diff r hr).1).fun_add
      ((hK_cd.differentiableAt (by norm_num)).fun_mul (hw_diff r hr).2)).congr_of_eventuallyEq hev
  have hprod_eq : (fun t ↦ B.liouvilleFactor ω ℓ t * w_cjg t) =ᶠ[nhds r]
      fun t ↦ B.liouvilleFactor ω ℓ rmax * w_org t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    have hΓt := hΓ t ⟨ht.1, le_of_lt ht.2⟩
    have hIt := B.liouvilleFactor_ne_zero ω ℓ ht.1 (B.F0_ne_zero_of_pos hω ht.1 hΓt)
      (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω ht.1 hΓt)
    dsimp only [w_cjg]; rw [B.conjugRatio_def]; field_simp [hIt]
  have hLorig : B.Lorigin ω ℓ (fun t ↦ B.liouvilleFactor ω ℓ t * w_cjg t) r = 0 := by
    rw [B.Lorigin_congr_nhds ω ℓ hprod_eq, B.Lorigin_const_mul, hw_ode r hr, mul_zero]
  simpa [mul_zero] using
    (B.Lorigin_eq_iff_Lconjug_eq_of_pos ℓ hω hr.1 hΓr hwc_ev hwc'_diff).mp hLorig

end SolarBackground

/-! ### Indicial exponents, Wronskian, Abel's identity, and outgoing modal Green's kernel -/

/-- Indicial exponent $\lambda_\ell^+$ prescribing regularity at the origin:
$\lambda_0^+ = 1$ and $\lambda_\ell^+ = \ell - 1$ for $\ell > 0$. -/
def indicialExp (ℓ : ℕ) : ℤ := if ℓ = 0 then 1 else (ℓ : ℤ) - 1

theorem indicialExp_def (ℓ : ℕ) : indicialExp ℓ = if ℓ = 0 then 1 else (ℓ : ℤ) - 1 := rfl
@[simp] theorem indicialExp_zero : indicialExp 0 = 1 := by simp [indicialExp_def]

theorem indicialExp_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : indicialExp ℓ = (ℓ : ℤ) - 1 := by
  simp [indicialExp_def, Nat.ne_of_gt hℓ]

theorem indicialExp_nonneg (ℓ : ℕ) : 0 ≤ indicialExp ℓ := by
  rw [indicialExp_def]; split_ifs with h <;> omega

/-- Wronskian $\mathcal{W}\{u, v\}(s) = u(s) v'(s) - u'(s) v(s)$. -/
def wronskian (u v : ℝ → ℂ) (s : ℝ) : ℂ := u s * deriv v s - deriv u s * v s

theorem wronskian_def (u v : ℝ → ℂ) (s : ℝ) :
    wronskian u v s = u s * deriv v s - deriv u s * v s := rfl

theorem wronskian_antisymm (u v : ℝ → ℂ) (s : ℝ) : wronskian v u s = -wronskian u v s := by
  rw [wronskian_def, wronskian_def]; ring

@[simp] theorem wronskian_self (u : ℝ → ℂ) (s : ℝ) : wronskian u u s = 0 := by
  rw [wronskian_def]; ring

theorem wronskian_smul_left (c : ℂ) (u v : ℝ → ℂ) (s : ℝ) :
    wronskian (fun t ↦ c * u t) v s = c * wronskian u v s := by
  rw [wronskian_def, wronskian_def, deriv_const_mul_field]; ring

theorem wronskian_smul_right (c : ℂ) (u v : ℝ → ℂ) (s : ℝ) :
    wronskian u (fun t ↦ c * v t) s = c * wronskian u v s := by
  rw [wronskian_def, wronskian_def, deriv_const_mul_field]; ring

/-- Multiplicative gauge scaling $\mathcal{W}\{I u, I v\}(s) = I(s)^2 \mathcal{W}\{u, v\}(s)$. -/
theorem wronskian_mul_scale {I u v : ℝ → ℂ} {s : ℝ}
    (hI : DifferentiableAt ℝ I s) (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    wronskian (fun t ↦ I t * u t) (fun t ↦ I t * v t) s = I s ^ 2 * wronskian u v s := by
  rw [wronskian_def, wronskian_def, deriv_fun_mul hI hv, deriv_fun_mul hI hu]; ring

/-- Derivative of the Wronskian: $\mathcal{W}\{u, v\}'(s) = u(s) v''(s) - u''(s) v(s)$. -/
theorem deriv_wronskian {u v : ℝ → ℂ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hu' : DifferentiableAt ℝ (deriv u) s)
    (hv : DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) s) :
    deriv (wronskian u v) s = u s * deriv (deriv v) s - deriv (deriv u) s * v s := by
  have hfun : wronskian u v = fun t ↦ u t * deriv v t - deriv u t * v t :=
    funext fun t ↦ wronskian_def u v t
  rw [hfun, ((hu.hasDerivAt.fun_mul hv'.hasDerivAt).fun_sub
    (hu'.hasDerivAt.fun_mul hv.hasDerivAt)).deriv]
  ring

namespace SolarBackground

variable (B : SolarBackground)

/-- Abel's identity for $\mathfrak{L}_\ell$: for homogeneous solutions $\phi_1, \phi_2$ at $s > 0$
with $\tilde{q}_1(s) \ne 0$,
$\mathcal{W}\{\phi_1, \phi_2\}'(s) = -(\tilde{q}_2(s)/\tilde{q}_1(s))
\mathcal{W}\{\phi_1, \phi_2\}(s)$. -/
theorem deriv_wronskian_Lorigin (ω : ℝ) (ℓ : ℕ) {ϕ₁ ϕ₂ : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : DifferentiableAt ℝ ϕ₁ s) (h1' : DifferentiableAt ℝ (deriv ϕ₁) s)
    (h2 : DifferentiableAt ℝ ϕ₂ s) (h2' : DifferentiableAt ℝ (deriv ϕ₂) s)
    (hode1 : B.Lorigin ω ℓ ϕ₁ s = 0) (hode2 : B.Lorigin ω ℓ ϕ₂ s = 0)
    (hq1 : B.qTilde1 ω ℓ s ≠ 0) :
    deriv (wronskian ϕ₁ ϕ₂) s = -(B.qTilde2 ω ℓ s / B.qTilde1 ω ℓ s) * wronskian ϕ₁ ϕ₂ s := by
  rw [B.Lorigin_eq_LoriginStd ω ℓ hs h1', B.LoriginStd_def] at hode1
  rw [B.Lorigin_eq_LoriginStd ω ℓ hs h2', B.LoriginStd_def] at hode2
  rw [deriv_wronskian h1 h1' h2 h2', wronskian_def]
  have hcomb : B.qTilde1 ω ℓ s * (ϕ₁ s * deriv (deriv ϕ₂) s - deriv (deriv ϕ₁) s * ϕ₂ s) =
      -B.qTilde2 ω ℓ s * (ϕ₁ s * deriv ϕ₂ s - deriv ϕ₁ s * ϕ₂ s) := by
    linear_combination ϕ₁ s * hode2 - ϕ₂ s * hode1
  field_simp [hq1]; linear_combination hcomb

/-- Constancy of the Wronskian for homogeneous solutions of $\mathcal{L}_\ell u = 0$. -/
theorem deriv_wronskian_Lconjug (ω : ℝ) (ℓ : ℕ) {u₁ u₂ : ℝ → ℂ} {s : ℝ}
    (h1 : DifferentiableAt ℝ u₁ s) (h1' : DifferentiableAt ℝ (deriv u₁) s)
    (h2 : DifferentiableAt ℝ u₂ s) (h2' : DifferentiableAt ℝ (deriv u₂) s)
    (hode1 : B.Lconjug ω ℓ u₁ s = 0) (hode2 : B.Lconjug ω ℓ u₂ s = 0) :
    deriv (wronskian u₁ u₂) s = 0 := by
  rw [B.Lconjug_def] at hode1 hode2
  rw [deriv_wronskian h1 h1' h2 h2']
  linear_combination u₂ s * hode1 - u₁ s * hode2

end SolarBackground

/-- Symmetric complex-valued Heaviside step function $\mathrm{H}(x) = 1$ for $x > 0$, $1/2$ for
$x = 0$, and $0$ for $x < 0$, satisfying $\mathrm{H}(x) + \mathrm{H}(-x) = 1$ so glued Green's
kernels are continuous across the diagonal $r = s$. -/
def heaviside (x : ℝ) : ℂ := if 0 < x then 1 else if x = 0 then 1 / 2 else 0

theorem heaviside_def (x : ℝ) :
    heaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := rfl

@[simp] theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp] theorem heaviside_zero : heaviside 0 = 1 / 2 := by
  simp [heaviside_def]

@[simp] theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, not_lt.mpr hx.le, ne_of_lt hx]

namespace SolarBackground

variable (B : SolarBackground)

/-- Gluing representation of the outgoing modal Green's kernel
$G_\ell^+(r, s) = \frac{\mathrm{H}(s - r)\phi_\ell(r)\phi_\ell^+(s) +
\mathrm{H}(r - s)\phi_\ell(s)\phi_\ell^+(r)}{\tilde{q}_1(s)
\mathcal{W}\{\phi_\ell, \phi_\ell^+\}(s)}$. -/
def modalGreenPlus (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) : ℂ :=
  (heaviside (s - r) * ϕ r * ϕPlus s + heaviside (r - s) * ϕ s * ϕPlus r) /
    (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)

theorem modalGreenPlus_def (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) (r s : ℝ) :
    B.modalGreenPlus ω ℓ ϕ ϕPlus r s =
      (heaviside (s - r) * ϕ r * ϕPlus s + heaviside (r - s) * ϕ s * ϕPlus r) /
        (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := rfl

theorem modalGreenPlus_of_lt (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hrs : r < s) :
    B.modalGreenPlus ω ℓ ϕ ϕPlus r s =
      ϕ r * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := by
  rw [modalGreenPlus_def, heaviside_of_pos (sub_pos.mpr hrs),
    heaviside_of_neg (sub_neg.mpr hrs)]; ring

theorem modalGreenPlus_of_gt (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hsr : s < r) :
    B.modalGreenPlus ω ℓ ϕ ϕPlus r s =
      ϕ s * ϕPlus r / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := by
  rw [modalGreenPlus_def, heaviside_of_neg (sub_neg.mpr hsr),
    heaviside_of_pos (sub_pos.mpr hsr)]; ring

/-- Scale invariance of $G_\ell^+$ under nonzero constant rescalings of $\phi_\ell$ and
$\phi_\ell^+$. -/
theorem modalGreenPlus_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : ℝ) :
    B.modalGreenPlus ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r s =
      B.modalGreenPlus ω ℓ ϕ ϕPlus r s := by
  rw [modalGreenPlus_def, modalGreenPlus_def, wronskian_smul_left, wronskian_smul_right]
  have hnum : heaviside (s - r) * (c₁ * ϕ r) * (c₂ * ϕPlus s) +
      heaviside (r - s) * (c₁ * ϕ s) * (c₂ * ϕPlus r) =
      (c₁ * c₂) * (heaviside (s - r) * ϕ r * ϕPlus s + heaviside (r - s) * ϕ s * ϕPlus r) := by
    ring
  have hden : B.qTilde1 ω ℓ s * (c₁ * (c₂ * wronskian ϕ ϕPlus s)) =
      (c₁ * c₂) * (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hc₁ hc₂)]

/-- Off the diagonal $r \ne s$, the glued outgoing modal Green's kernel solves
$\mathfrak{L}_\ell G_\ell^+(\cdot, s)(r) = 0$. -/
theorem Lorigin_modalGreenPlus_of_ne (ω : ℝ) (ℓ : ℕ) {ϕ ϕPlus : ℝ → ℂ} {r s : ℝ} (hne : r ≠ s)
    (hϕ : B.Lorigin ω ℓ ϕ r = 0) (hϕPlus : B.Lorigin ω ℓ ϕPlus r = 0) :
    B.Lorigin ω ℓ (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) r = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) =ᶠ[nhds r]
        fun t ↦ (ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) * ϕ t := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [B.modalGreenPlus_of_lt ω ℓ ϕ ϕPlus ht]; ring
    rw [B.Lorigin_congr_nhds ω ℓ hev, B.Lorigin_const_mul, hϕ, mul_zero]
  · have hev : (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) =ᶠ[nhds r]
        fun t ↦ (ϕ s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) * ϕPlus t := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [B.modalGreenPlus_of_gt ω ℓ ϕ ϕPlus ht]; ring
    rw [B.Lorigin_congr_nhds ω ℓ hev, B.Lorigin_const_mul, hϕPlus, mul_zero]

theorem deriv_modalGreenPlus_of_lt (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hrs : r < s) :
    deriv (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) r =
      deriv ϕ r * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := by
  have hev : (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) =ᶠ[nhds r]
      fun t ↦ (ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) * ϕ t := by
    filter_upwards [Iio_mem_nhds hrs] with t ht
    rw [B.modalGreenPlus_of_lt ω ℓ ϕ ϕPlus ht]; ring
  rw [hev.deriv_eq, deriv_const_mul_field]; ring

theorem deriv_modalGreenPlus_of_gt (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {r s : ℝ} (hsr : s < r) :
    deriv (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) r =
      ϕ s * deriv ϕPlus r / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) := by
  have hev : (fun t ↦ B.modalGreenPlus ω ℓ ϕ ϕPlus t s) =ᶠ[nhds r]
      fun t ↦ (ϕ s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s)) * ϕPlus t := by
    filter_upwards [Ioi_mem_nhds hsr] with t ht
    rw [B.modalGreenPlus_of_gt ω ℓ ϕ ϕPlus ht]; ring
  rw [hev.deriv_eq, deriv_const_mul_field]; ring

/-- Fundamental Green's function derivative jump across the diagonal $r = s$:
$[\partial_r G_\ell^+(r, s)]_{r=s^-}^{r=s^+} = 1 / \tilde{q}_1(s)$. -/
theorem modalGreenPlus_deriv_jump (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {s : ℝ}
    (hW : wronskian ϕ ϕPlus s ≠ 0) :
    ϕ s * deriv ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) -
        deriv ϕ s * ϕPlus s / (B.qTilde1 ω ℓ s * wronskian ϕ ϕPlus s) =
      1 / B.qTilde1 ω ℓ s := by
  rw [← sub_div, ← wronskian_def]
  by_cases hq : B.qTilde1 ω ℓ s = 0
  · simp [hq]
  · field_simp [hq, hW]

end SolarBackground

end Papers.arxiv_2401_17080
