module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v2),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Model, Fokker–Planck Operators, and Hermite Eigenfunctions

Formalizes the mathematical model, Green–Kubo effective diffusion integral, Fokker–Planck
operators, and rescaled probabilists' Hermite eigenfunction basis from Section 2 (`sec:math`) of
Ziluo Zhang, Shurui Yuan, and Shigeyuki Komura, *Field Theory of Active Brownian Particles with
Dry Friction* (`arXiv:2406.03817v2`).

## Main declarations

- `regularizedDir`, `tendsto_regularizedDir`, and `tendsto_regularizedDir_nhdsNE`: the regularized
  dry-friction unit direction $\mathbf{v}/\|\mathbf{v}\| =
  \lim_{\boldsymbol{\epsilon} \to \mathbf{0}} \mathbf{v}/\|\mathbf{v} + \boldsymbol{\epsilon}\|$
  on $\mathbb{R}^2$ and its 1D counterparts `regularizedSign`, `tendsto_regularizedSign`, and
  `tendsto_regularizedSign_nhdsNE`.
- `selfPropulsionVec`, `abpFokkerPlanckOp`, and `freeVelocityFokkerPlanckOp1D`: the self-propulsion
  velocity $\mathbf{w}_\theta = w[\cos\theta, \sin\theta]^{\mathsf{T}}$, the 2D active Brownian
  particle Fokker–Planck operator, and the 1D free velocity Fokker–Planck operator $\mathcal{L}_0$.
- `greenKuboDiffusion` and `isolatedAbpDiffusion`: the Green–Kubo effective diffusion integral and
  the zero-dry-friction limit $D_0 = D + w^2 / (2 D_{\mathrm{r}})$.
- `hermiteRightEigenfn` and `hermiteLeftEigenfn`: the rescaled probabilists' Hermite basis
  functions $u_n(v) = \mathrm{e}^{-v^2/(2\Omega^2)} \mathrm{He}_n(v/\Omega)$ and
  $\tilde{u}_n(v) = (\sqrt{2\pi}\,n!)^{-1} \mathrm{He}_n(v/\Omega)$.
- `integral_hermiteRightEigenfn_mul_hermiteLeftEigenfn`: bi-orthogonality
  $\int_{-\infty}^{\infty} u_n(v)\tilde{u}_m(v)\,\mathrm{d}v = \Omega\,\delta_{n,m}$
  for $\Omega > 0$.
- `freeVelocityFokkerPlanckOp1D_hermiteRightEigenfn`: the eigenvalue identity
  $\mathcal{L}_0 u_n = -\gamma n u_n$ when $\Omega^2 = D\gamma$.

## Source correspondence

- `eq:Green_Kubo` (`main.tex:583`): `greenKuboDiffusion`
- `eq:Langevin_general` (`main.tex:604`): `regularizedDir`, `selfPropulsionVec`,
  `tendsto_regularizedDir`, `tendsto_regularizedDir_nhdsNE`
- `eq:FPE_1` (`main.tex:614`) and `eq:ABP_fpe` (`main.tex:1012`): `abpFokkerPlanckOp`
- `eq:effe_D_iso_ABP` (`main.tex:619`): `isolatedAbpDiffusion`
- `eq:hermite_def` (`main.tex:634`): `hermiteRightEigenfn`, `hermiteLeftEigenfn`
- `eq:ortho_relation` (`main.tex:645`): `integral_hermiteRightEigenfn_mul_hermiteLeftEigenfn`
- Eigenfunction equation (`main.tex:650`): `hermite_eigen_eq` and
  `freeVelocityFokkerPlanckOp1D_hermiteRightEigenfn`

## Formalization notes

- In `main.tex:615` (`eq:FPE_1`), the self-propulsion drift term is written
  $-\mathbf{w}_\theta \cdot \nabla_{\mathbf{v}}$ without the factor $\gamma$ from
  `eq:Langevin_general` (`main.tex:606`), while `main.tex:1013` (`eq:ABP_fpe`) prints the
  velocity diffusion term as $D\gamma^2\nabla_{\mathbf{v}}$ without the Laplacian exponent `^2`;
  `main.tex:1013` and `main.tex:1027` (`eq:ABP_operator`) include $-\gamma \mathbf{w}_\theta
  \cdot \nabla_{\mathbf{v}}$, and `main.tex:615` and `main.tex:1025` have
  $D\gamma^2\Delta_{\mathbf{v}}$, both of which `abpFokkerPlanckOp` uses.
- In `main.tex:650`, the eigenfunction equation writes $\Omega \partial_v^2 u_n(v) +
  \partial_v[v u_n(v)] = -n u_n(v)$ with $\Omega$ rather than $\Omega^2$; `hermite_eigen_eq`
  states the identity with $\Omega^2$, and `source_eq8_counterexample` exhibits $\Omega = 2,
  n = 2, v = 0$ where the linear-$\Omega$ form fails.
-/

public section

namespace Papers.arxiv_2406_03817

open MeasureTheory Polynomial Real Filter Topology

/-- Regularized dry-friction unit vector $\mathbf{v} / \|\mathbf{v}\|$ on $\mathbb{R}^2$, equal to
$\mathbf{0}$ at $\mathbf{v} = \mathbf{0}$ and $\|\mathbf{v}\|^{-1} \mathbf{v}$ for
$\mathbf{v} \ne \mathbf{0}$. -/
noncomputable def regularizedDir (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then 0 else (‖v‖)⁻¹ • v

@[simp]
theorem regularizedDir_zero : regularizedDir 0 = 0 := by
  simp [regularizedDir]

theorem regularizedDir_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    regularizedDir v = (‖v‖)⁻¹ • v := by
  simp [regularizedDir, hv]

@[simp]
theorem norm_regularizedDir_of_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖regularizedDir v‖ = 1 := by
  rw [regularizedDir_of_ne_zero hv, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem norm_regularizedDir_le_one (v : EuclideanSpace ℝ (Fin 2)) : ‖regularizedDir v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [norm_regularizedDir_of_ne_zero hv]

/-- Radial regularization limit: for every nonzero direction $\mathbf{u} \ne \mathbf{0}$ on
$\mathbb{R}^2$, $\lim_{\epsilon \to 0^+} \mathbf{v} / \|\mathbf{v} + \epsilon\mathbf{u}\| =
\mathrm{regularizedDir}(\mathbf{v})$. -/
theorem tendsto_regularizedDir (v u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ => (‖v + ε • u‖)⁻¹ • v) (𝓝[>] 0) (𝓝 (regularizedDir v)) := by
  by_cases hv : v = 0
  · subst hv
    have hcongr :
        (fun ε : ℝ => (‖(0 : EuclideanSpace ℝ (Fin 2)) + ε • u‖)⁻¹ •
          (0 : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have _ : ‖(0 : EuclideanSpace ℝ (Fin 2)) + ε • u‖ ≠ 0 := by
        rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact mul_ne_zero (ne_of_gt hε) (norm_ne_zero_iff.mpr hu)
      simp
    rw [regularizedDir_zero]
    exact tendsto_const_nhds.congr' hcongr.symm
  · rw [regularizedDir_of_ne_zero hv]
    have h0 : v + (0 : ℝ) • u ≠ 0 := by simpa using hv
    have hcont_norm : Continuous (fun ε : ℝ => ‖v + ε • u‖) :=
      (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hat : ContinuousAt (fun ε : ℝ => (‖v + ε • u‖)⁻¹ • v) 0 :=
      (hcont_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul continuousAt_const
    have hlim : Tendsto (fun ε : ℝ => (‖v + ε • u‖)⁻¹ • v) (𝓝 (0 : ℝ)) (𝓝 ((‖v‖)⁻¹ • v)) := by
      simpa using hat.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Full multivariate punctured regularization limit (`main.tex:600`):
$\lim_{\boldsymbol{\epsilon} \to \mathbf{0}} \mathbf{v} / \|\mathbf{v} + \boldsymbol{\epsilon}\| =
\mathrm{regularizedDir}(\mathbf{v})$ on $\mathbb{R}^2$. -/
theorem tendsto_regularizedDir_nhdsNE (v : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ε : EuclideanSpace ℝ (Fin 2) => (‖v + ε‖)⁻¹ • v)
      (𝓝[≠] 0) (𝓝 (regularizedDir v)) := by
  by_cases hv : v = 0
  · subst hv
    simp only [smul_zero, regularizedDir_zero]
    exact tendsto_const_nhds
  · rw [regularizedDir_of_ne_zero hv]
    have h0 : v + (0 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simpa using hv
    have hcont_norm : Continuous (fun ε : EuclideanSpace ℝ (Fin 2) => ‖v + ε‖) :=
      (continuous_const.add continuous_id).norm
    have hat : ContinuousAt (fun ε : EuclideanSpace ℝ (Fin 2) => (‖v + ε‖)⁻¹ • v) 0 :=
      (hcont_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul continuousAt_const
    have hlim :
        Tendsto (fun ε : EuclideanSpace ℝ (Fin 2) => (‖v + ε‖)⁻¹ • v)
          (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) (𝓝 ((‖v‖)⁻¹ • v)) := by
      simpa using hat.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

/-- One-dimensional regularized dry-friction sign function
$\lim_{\epsilon \to 0^+} v / |v + \epsilon|$, equal to $0$ at $v = 0$ and $v / |v|$ for
$v \ne 0$. -/
noncomputable def regularizedSign (v : ℝ) : ℝ :=
  if v = 0 then 0 else v / |v|

@[simp]
theorem regularizedSign_zero : regularizedSign 0 = 0 := by
  simp [regularizedSign]

theorem regularizedSign_of_pos {v : ℝ} (hv : 0 < v) : regularizedSign v = 1 := by
  simp [regularizedSign, hv.ne', abs_of_pos hv]

theorem regularizedSign_of_neg {v : ℝ} (hv : v < 0) : regularizedSign v = -1 := by
  simp [regularizedSign, hv.ne, abs_of_neg hv]

theorem regularizedSign_eq_ite (v : ℝ) :
    regularizedSign v = if 0 < v then 1 else if v < 0 then -1 else 0 := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [regularizedSign_of_neg hv, ite_eq_right (not_lt_of_gt hv), ite_eq_left hv]
  · simp
  · rw [regularizedSign_of_pos hv, ite_eq_left hv]

/-- One-dimensional radial limit $\lim_{\epsilon \to 0^+} v / |v + \epsilon| =
\mathrm{regularizedSign}(v)$. -/
theorem tendsto_regularizedSign (v : ℝ) :
    Tendsto (fun ε : ℝ => v / |v + ε|) (𝓝[>] 0) (𝓝 (regularizedSign v)) := by
  by_cases hv : v = 0
  · subst hv
    simp only [zero_div, regularizedSign_zero]
    exact tendsto_const_nhds
  · simp only [regularizedSign, hv, ↓reduceIte]
    have hcont_abs : Continuous (fun ε : ℝ => |v + ε|) :=
      (continuous_const.add continuous_id).abs
    have hat : ContinuousAt (fun ε : ℝ => v / |v + ε|) 0 :=
      continuousAt_const.div hcont_abs.continuousAt (by simp [hv])
    have hlim : Tendsto (fun ε : ℝ => v / |v + ε|) (𝓝 (0 : ℝ)) (𝓝 (v / |v|)) := by
      simpa using hat.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Two-sided punctured regularization limit (`main.tex:697`):
$\lim_{\epsilon \to 0} v / |v + \epsilon| = \mathrm{regularizedSign}(v)$. -/
theorem tendsto_regularizedSign_nhdsNE (v : ℝ) :
    Tendsto (fun ε : ℝ => v / |v + ε|) (𝓝[≠] 0) (𝓝 (regularizedSign v)) := by
  by_cases hv : v = 0
  · subst hv
    simp only [zero_div, regularizedSign_zero]
    exact tendsto_const_nhds
  · simp only [regularizedSign, hv, ↓reduceIte]
    have hcont_abs : Continuous (fun ε : ℝ => |v + ε|) :=
      (continuous_const.add continuous_id).abs
    have hat : ContinuousAt (fun ε : ℝ => v / |v + ε|) 0 :=
      continuousAt_const.div hcont_abs.continuousAt (by simp [hv])
    have hlim : Tendsto (fun ε : ℝ => v / |v + ε|) (𝓝 (0 : ℝ)) (𝓝 (v / |v|)) := by
      simpa using hat.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

/-- Self-propulsion velocity vector $\mathbf{w}_\theta = w [\cos\theta, \sin\theta]^{\mathsf{T}}$
in $\mathbb{R}^2$. -/
noncomputable def selfPropulsionVec (w θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w * Real.cos θ, w * Real.sin θ]

@[simp]
theorem selfPropulsionVec_apply_zero (w θ : ℝ) :
    selfPropulsionVec w θ 0 = w * Real.cos θ := by
  simp [selfPropulsionVec]

@[simp]
theorem selfPropulsionVec_apply_one (w θ : ℝ) :
    selfPropulsionVec w θ 1 = w * Real.sin θ := by
  simp [selfPropulsionVec]

/-- The Euclidean norm of $\mathbf{w}_\theta = w[\cos\theta, \sin\theta]^{\mathsf{T}}$
equals $|w|$. -/
theorem norm_selfPropulsionVec (w θ : ℝ) : ‖selfPropulsionVec w θ‖ = |w| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [selfPropulsionVec_apply_zero, selfPropulsionVec_apply_one, Real.norm_eq_abs, sq_abs]
  have hid : (w * Real.cos θ) ^ 2 + (w * Real.sin θ) ^ 2 = w ^ 2 := by
    calc (w * Real.cos θ) ^ 2 + (w * Real.sin θ) ^ 2
        = w ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = w ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = w ^ 2 := mul_one _
  rw [hid, Real.sqrt_sq_eq_abs]

/-- One-dimensional free Ornstein–Uhlenbeck velocity Fokker–Planck operator
$(\mathcal{L}_0 f)(v) = D \gamma^2 f''(v) + \gamma (v f(v))'$. -/
noncomputable def freeVelocityFokkerPlanckOp1D (D γ : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  D * γ ^ 2 * deriv (deriv f) v + γ * deriv (fun x => x * f x) v

theorem freeVelocityFokkerPlanckOp1D_def (D γ : ℝ) (f : ℝ → ℝ) :
    freeVelocityFokkerPlanckOp1D D γ f =
      fun v => D * γ ^ 2 * deriv (deriv f) v + γ * deriv (fun x => x * f x) v := by
  ext v; simp [freeVelocityFokkerPlanckOp1D]

/-- On differentiable functions with `0 ≤ D`, the free velocity Fokker–Planck operator expands as
$(\mathcal{L}_0 f)(v) = D\gamma^2 f''(v) + \gamma v f'(v) + \gamma f(v)$, matching the formal
adjoint of the Ornstein–Uhlenbeck generator plus the drift divergence $\gamma$. -/
theorem freeVelocityFokkerPlanckOp1D_eq_ornsteinUhlenbeckGenerator_add {D : ℝ} (hD : 0 ≤ D)
    (γ : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v : ℝ) :
    freeVelocityFokkerPlanckOp1D D γ f v =
      ProbabilityTheory.ornsteinUhlenbeckGenerator (-γ) 0 (Real.sqrt (2 * D * γ ^ 2)) f v +
        γ * f v := by
  have hsq : Real.sqrt (2 * D * γ ^ 2) ^ 2 = 2 * D * γ ^ 2 :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hD) (sq_nonneg γ))
  have hmul : HasDerivAt (fun x : ℝ => x * f x) (1 * f v + v * deriv f v) v :=
    (hasDerivAt_id v).mul (hf v).hasDerivAt
  rw [freeVelocityFokkerPlanckOp1D, ProbabilityTheory.ornsteinUhlenbeckGenerator_apply, hsq,
    hmul.deriv]
  ring

/-- Two-dimensional active Brownian particle Fokker–Planck operator
$\mathcal{L} P(\mathbf{v}, \theta) = D\gamma^2 \Delta_{\mathbf{v}} P +
\gamma \nabla_{\mathbf{v}} \cdot (\mathbf{v} P) +
\mu \nabla_{\mathbf{v}} \cdot ((\mathbf{v}/\|\mathbf{v}\|) P) -
\gamma \mathbf{w}_\theta \cdot \nabla_{\mathbf{v}} P + D_{\mathrm{r}} \partial_\theta^2 P$. -/
noncomputable def abpFokkerPlanckOp (D γ μ w Dr : ℝ)
    (P : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let lapV :=
    deriv (fun s : ℝ => deriv (fun t : ℝ => P (v + (t + s) • e0) θ) 0) 0 +
      deriv (fun s : ℝ => deriv (fun t : ℝ => P (v + (t + s) • e1) θ) 0) 0
  let divLinear :=
    deriv (fun t : ℝ => (v (0 : Fin 2) + t) * P (v + t • e0) θ) 0 +
      deriv (fun t : ℝ => (v (1 : Fin 2) + t) * P (v + t • e1) θ) 0
  let divDry :=
    deriv (fun t : ℝ => regularizedDir (v + t • e0) (0 : Fin 2) * P (v + t • e0) θ) 0 +
      deriv (fun t : ℝ => regularizedDir (v + t • e1) (1 : Fin 2) * P (v + t • e1) θ) 0
  let driftActive :=
    selfPropulsionVec w θ (0 : Fin 2) * deriv (fun t : ℝ => P (v + t • e0) θ) 0 +
      selfPropulsionVec w θ (1 : Fin 2) * deriv (fun t : ℝ => P (v + t • e1) θ) 0
  let rotDiff := deriv (deriv (fun φ : ℝ => P v φ)) θ
  D * γ ^ 2 * lapV + γ * divLinear + μ * divDry - γ * driftActive + Dr * rotDiff

theorem abpFokkerPlanckOp_def (D γ μ w Dr : ℝ)
    (P : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    abpFokkerPlanckOp D γ μ w Dr P v θ =
      D * γ ^ 2 *
          (deriv (fun s : ℝ => deriv (fun t : ℝ => P (v + (t + s) • !₂[1, 0]) θ) 0) 0 +
            deriv (fun s : ℝ => deriv (fun t : ℝ => P (v + (t + s) • !₂[0, 1]) θ) 0) 0) +
        γ *
          (deriv (fun t : ℝ => (v (0 : Fin 2) + t) * P (v + t • !₂[1, 0]) θ) 0 +
            deriv (fun t : ℝ => (v (1 : Fin 2) + t) * P (v + t • !₂[0, 1]) θ) 0) +
        μ *
          (deriv (fun t : ℝ => regularizedDir (v + t • !₂[1, 0]) (0 : Fin 2) *
              P (v + t • !₂[1, 0]) θ) 0 +
            deriv (fun t : ℝ => regularizedDir (v + t • !₂[0, 1]) (1 : Fin 2) *
              P (v + t • !₂[0, 1]) θ) 0) -
        γ *
          (selfPropulsionVec w θ (0 : Fin 2) *
              deriv (fun t : ℝ => P (v + t • !₂[1, 0]) θ) 0 +
            selfPropulsionVec w θ (1 : Fin 2) *
              deriv (fun t : ℝ => P (v + t • !₂[0, 1]) θ) 0) +
        Dr * deriv (deriv (fun φ : ℝ => P v φ)) θ := by
  rfl

/-- Green–Kubo effective diffusion coefficient $D_{\mathrm{eff}} = \frac{1}{d} \int_0^\infty
\langle \mathbf{v}(t) \cdot \mathbf{v}(0) \rangle \, \mathrm{d}t$. -/
noncomputable def greenKuboDiffusion (d : ℝ) (corr : ℝ → ℝ) : ℝ :=
  (1 / d) * ∫ t in Set.Ioi (0 : ℝ), corr t

theorem greenKuboDiffusion_def (d : ℝ) (corr : ℝ → ℝ) :
    greenKuboDiffusion d corr = (1 / d) * ∫ t in Set.Ioi (0 : ℝ), corr t := by
  simp [greenKuboDiffusion]

/-- Zero-dry-friction effective diffusion coefficient $D_0 = D + w^2 / (2 D_{\mathrm{r}})$ of an
isolated two-dimensional active Brownian particle. -/
noncomputable def isolatedAbpDiffusion (D w Dr : ℝ) : ℝ :=
  D + w ^ 2 / (2 * Dr)

theorem isolatedAbpDiffusion_def (D w Dr : ℝ) :
    isolatedAbpDiffusion D w Dr = D + w ^ 2 / (2 * Dr) := by
  simp [isolatedAbpDiffusion]

@[simp]
theorem isolatedAbpDiffusion_zero_speed (D Dr : ℝ) :
    isolatedAbpDiffusion D 0 Dr = D := by
  simp [isolatedAbpDiffusion]

/-- Right eigenfunction $u_n(v) = \exp(-v^2 / (2\Omega^2)) \mathrm{He}_n(v / \Omega)$ of the
one-dimensional free Fokker–Planck operator. -/
noncomputable def hermiteRightEigenfn (Ω : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-(v ^ 2 / (2 * Ω ^ 2))) * aeval (v / Ω) (hermite n)

/-- Left dual eigenfunction $\tilde{u}_n(v) = (\sqrt{2\pi}\,n!)^{-1} \mathrm{He}_n(v / \Omega)$
bi-orthogonal to `hermiteRightEigenfn`. -/
noncomputable def hermiteLeftEigenfn (Ω : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * (n.factorial : ℝ))) * aeval (v / Ω) (hermite n)

theorem hermiteRightEigenfn_def (Ω : ℝ) (n : ℕ) :
    hermiteRightEigenfn Ω n = fun v =>
      Real.exp (-(v ^ 2 / (2 * Ω ^ 2))) * aeval (v / Ω) (hermite n) := by
  ext v; simp [hermiteRightEigenfn]

theorem hermiteLeftEigenfn_def (Ω : ℝ) (n : ℕ) :
    hermiteLeftEigenfn Ω n = fun v =>
      (1 / (Real.sqrt (2 * Real.pi) * (n.factorial : ℝ))) * aeval (v / Ω) (hermite n) := by
  ext v; simp [hermiteLeftEigenfn]

@[simp]
theorem hermiteRightEigenfn_zero_order (Ω v : ℝ) :
    hermiteRightEigenfn Ω 0 v = Real.exp (-(v ^ 2 / (2 * Ω ^ 2))) := by
  simp [hermiteRightEigenfn]

@[simp]
theorem hermiteLeftEigenfn_zero_order (Ω v : ℝ) :
    hermiteLeftEigenfn Ω 0 v = 1 / Real.sqrt (2 * Real.pi) := by
  simp [hermiteLeftEigenfn]

/-- Unscaled Rodrigues derivative identity
$\frac{\mathrm{d}}{\mathrm{d}x}\bigl(\mathrm{e}^{-x^2/2} \mathrm{He}_n(x)\bigr) =
-\mathrm{e}^{-x^2/2} \mathrm{He}_{n+1}(x)$. -/
theorem hasDerivAt_exp_mul_hermite (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)) * aeval y (hermite n))
      (-(Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)))) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    convert (hsq.div_const 2).neg using 1
    ring
  have hprod := h1.exp.mul ((hermite n).hasDerivAt_aeval x)
  convert hprod using 1
  have hrec : derivative (hermite n) = X * hermite n - hermite (n + 1) := by
    rw [hermite_succ n]; ring
  rw [hrec, map_sub, map_mul, aeval_X]
  ring

/-- Derivative of the rescaled right eigenfunction:
$\frac{\mathrm{d}}{\mathrm{d}v} u_n(v) = -\Omega^{-1} u_{n+1}(v)$ for $\Omega \ne 0$. -/
theorem hasDerivAt_hermiteRightEigenfn {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) (v : ℝ) :
    HasDerivAt (hermiteRightEigenfn Ω n) (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) v) v := by
  have hlin : HasDerivAt (fun y : ℝ => y / Ω) Ω⁻¹ v := by
    simpa using (hasDerivAt_id v).div_const Ω
  have hcomp := (hasDerivAt_exp_mul_hermite n (v / Ω)).comp v hlin
  have heq : ((fun y : ℝ => Real.exp (-(y ^ 2 / 2)) * aeval y (hermite n)) ∘
      fun y : ℝ => y / Ω) = hermiteRightEigenfn Ω n := by
    ext y
    simp only [Function.comp_apply, hermiteRightEigenfn]
    congr 2
    field_simp [hΩ]
  rw [heq] at hcomp
  convert hcomp using 1
  simp only [hermiteRightEigenfn]
  have hsq : -((v / Ω) ^ 2 / 2) = -(v ^ 2 / (2 * Ω ^ 2)) := by field_simp [hΩ]
  rw [hsq]
  ring

theorem deriv_hermiteRightEigenfn {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) (v : ℝ) :
    deriv (hermiteRightEigenfn Ω n) v = -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) v :=
  (hasDerivAt_hermiteRightEigenfn hΩ n v).deriv

theorem differentiable_hermiteRightEigenfn {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) :
    Differentiable ℝ (hermiteRightEigenfn Ω n) :=
  fun v => (hasDerivAt_hermiteRightEigenfn hΩ n v).differentiableAt

/-- Derivative of the rescaled left eigenfunction:
$\frac{\mathrm{d}}{\mathrm{d}v} \tilde{u}_{n+1}(v) = \Omega^{-1} \tilde{u}_n(v)$
for $\Omega \ne 0$. -/
theorem hasDerivAt_hermiteLeftEigenfn_succ {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) (v : ℝ) :
    HasDerivAt (hermiteLeftEigenfn Ω (n + 1)) (Ω⁻¹ * hermiteLeftEigenfn Ω n v) v := by
  have hlin : HasDerivAt (fun y : ℝ => y / Ω) Ω⁻¹ v := by
    simpa using (hasDerivAt_id v).div_const Ω
  have hpoly : HasDerivAt ((fun y : ℝ => aeval y (hermite (n + 1))) ∘ fun y : ℝ => y / Ω)
      (aeval (v / Ω) (derivative (hermite (n + 1))) * Ω⁻¹) v :=
    ((hermite (n + 1)).hasDerivAt_aeval (v / Ω)).comp v hlin
  have hscaled := hpoly.const_mul (1 / (Real.sqrt (2 * Real.pi) * ((n + 1).factorial : ℝ)))
  have heq : (fun y : ℝ => (1 / (Real.sqrt (2 * Real.pi) * ((n + 1).factorial : ℝ))) *
      ((fun z : ℝ => aeval z (hermite (n + 1))) ∘ fun z : ℝ => z / Ω) y) =
      hermiteLeftEigenfn Ω (n + 1) := by
    ext y; simp [hermiteLeftEigenfn]
  rw [heq] at hscaled
  convert hscaled using 1
  simp only [hermiteLeftEigenfn, Polynomial.derivative_hermite_succ, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add,
    map_natCast, map_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hΩ, hn1]

theorem deriv_hermiteLeftEigenfn_succ {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) (v : ℝ) :
    deriv (hermiteLeftEigenfn Ω (n + 1)) v = Ω⁻¹ * hermiteLeftEigenfn Ω n v :=
  (hasDerivAt_hermiteLeftEigenfn_succ hΩ n v).deriv

theorem differentiable_hermiteLeftEigenfn {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) :
    Differentiable ℝ (hermiteLeftEigenfn Ω n) := by
  cases n with
  | zero =>
    have : hermiteLeftEigenfn Ω 0 = fun _ => 1 / Real.sqrt (2 * Real.pi) := by
      ext v; simp
    rw [this]; exact differentiable_const _
  | succ n =>
    exact fun v => (hasDerivAt_hermiteLeftEigenfn_succ hΩ n v).differentiableAt

/-- Integrability of the product $u_n(v)\tilde{u}_m(v)$ on $\mathbb{R}$ for $\Omega > 0$. -/
theorem integrable_hermiteRightEigenfn_mul_hermiteLeftEigenfn {Ω : ℝ} (hΩ : 0 < Ω) (n m : ℕ) :
    Integrable (fun v : ℝ => hermiteRightEigenfn Ω n v * hermiteLeftEigenfn Ω m v) := by
  have hbase : Integrable (fun x : ℝ => aeval x (hermite n * hermite m) *
      Real.exp (-(x ^ 2 / 2))) :=
    TauCeti.integrable_aeval_mul_gaussian (hermite n * hermite m)
  have hscaled := hbase.comp_div hΩ.ne'
  refine (hscaled.const_mul (1 / (Real.sqrt (2 * Real.pi) * (m.factorial : ℝ)))).congr
    (Filter.Eventually.of_forall fun v => ?_)
  simp only [hermiteRightEigenfn, hermiteLeftEigenfn, map_mul]
  have hsq : -((v / Ω) ^ 2 / 2) = -(v ^ 2 / (2 * Ω ^ 2)) := by field_simp [hΩ.ne']
  rw [hsq]
  ring

/-- Bi-orthogonality of the rescaled Hermite eigenfunctions:
$\int_{-\infty}^{\infty} u_n(v)\,\tilde{u}_m(v)\,\mathrm{d}v = \Omega\,\delta_{n,m}$
for all $\Omega > 0$ and $n, m \in \mathbb{N}$. -/
theorem integral_hermiteRightEigenfn_mul_hermiteLeftEigenfn {Ω : ℝ} (hΩ : 0 < Ω) (n m : ℕ) :
    (∫ v : ℝ, hermiteRightEigenfn Ω n v * hermiteLeftEigenfn Ω m v) =
      if n = m then Ω else 0 := by
  have hrew : (fun v : ℝ => hermiteRightEigenfn Ω n v * hermiteLeftEigenfn Ω m v) =
      fun v : ℝ => (1 / (Real.sqrt (2 * Real.pi) * (m.factorial : ℝ))) *
        (aeval (v / Ω) (hermite n) * aeval (v / Ω) (hermite m) *
          Real.exp (-((v / Ω) ^ 2 / 2))) := by
    ext v
    simp only [hermiteRightEigenfn, hermiteLeftEigenfn]
    have hsq : -(v ^ 2 / (2 * Ω ^ 2)) = -((v / Ω) ^ 2 / 2) := by field_simp [hΩ.ne']
    rw [hsq]
    ring
  rw [hrew, integral_const_mul, Measure.integral_comp_div
    (fun x : ℝ => aeval x (hermite n) * aeval x (hermite m) * Real.exp (-(x ^ 2 / 2))) Ω,
    TauCeti.integral_hermite_mul_hermite_mul_gaussian n m, abs_of_pos hΩ]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  split_ifs with hnm
  · subst hnm
    simp only [smul_eq_mul]
    field_simp [hpi, hfac]
  · simp

/-- Rescaled Hermite differential eigen-equation:
$\Omega^2 \partial_v^2 u_n(v) + \partial_v [v u_n(v)] = -n\,u_n(v)$ for all $\Omega \ne 0$. -/
theorem hermite_eigen_eq {Ω : ℝ} (hΩ : Ω ≠ 0) (n : ℕ) (v : ℝ) :
    Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω n)) v +
      deriv (fun x => x * hermiteRightEigenfn Ω n x) v =
      -(n : ℝ) * hermiteRightEigenfn Ω n v := by
  have hd1 : deriv (hermiteRightEigenfn Ω n) =
      fun x => -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) x := by
    ext x; exact deriv_hermiteRightEigenfn hΩ n x
  have hd2 : deriv (deriv (hermiteRightEigenfn Ω n)) v =
      Ω⁻¹ ^ 2 * hermiteRightEigenfn Ω (n + 2) v := by
    rw [hd1, deriv_const_mul _ (differentiable_hermiteRightEigenfn hΩ (n + 1) v),
      deriv_hermiteRightEigenfn hΩ (n + 1) v]
    ring
  have hmul : HasDerivAt (fun x : ℝ => x * hermiteRightEigenfn Ω n x)
      (1 * hermiteRightEigenfn Ω n v + v * (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) v)) v :=
    (hasDerivAt_id v).mul (hasDerivAt_hermiteRightEigenfn hΩ n v)
  rw [hd2, hmul.deriv]
  simp only [hermiteRightEigenfn, Polynomial.hermite_add_two, map_sub, map_mul, aeval_X,
    nsmul_eq_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
  field_simp [hΩ]
  ring

/-- Eigenfunction theorem for the 1D free velocity Fokker–Planck operator: when $\Omega^2 = D\gamma$
and $\Omega \ne 0$, $\mathcal{L}_0 u_n(v) = -\gamma n\,u_n(v)$. -/
theorem freeVelocityFokkerPlanckOp1D_hermiteRightEigenfn {D γ Ω : ℝ} (hΩ : Ω ≠ 0)
    (hΩsq : Ω ^ 2 = D * γ) (n : ℕ) (v : ℝ) :
    freeVelocityFokkerPlanckOp1D D γ (hermiteRightEigenfn Ω n) v =
      -(γ * (n : ℝ)) * hermiteRightEigenfn Ω n v := by
  rw [freeVelocityFokkerPlanckOp1D]
  have h1 : D * γ ^ 2 = γ * Ω ^ 2 := by
    calc D * γ ^ 2 = γ * (D * γ) := by ring
      _ = γ * Ω ^ 2 := by rw [hΩsq]
  rw [h1, mul_assoc, ← mul_add, hermite_eigen_eq hΩ n v]
  ring

/-- Discrepancy witness for `main.tex:650`: replacing $\Omega^2$ by $\Omega$ in the second-order
term of the Hermite eigen-equation fails at $\Omega = 2$, $n = 2$, $v = 0$ (LHS equals $1/2$,
whereas $-2 u_2(0) = 2$). -/
theorem source_eq8_counterexample :
    let Ω : ℝ := 2
    Ω * deriv (deriv (hermiteRightEigenfn Ω 2)) 0 +
      deriv (fun x => x * hermiteRightEigenfn Ω 2 x) 0 ≠
      -(2 : ℝ) * hermiteRightEigenfn Ω 2 0 := by
  intro Ω
  have hΩ : Ω ≠ 0 := by norm_num [Ω]
  have hd1 : deriv (hermiteRightEigenfn Ω 2) =
      fun x => -Ω⁻¹ * hermiteRightEigenfn Ω 3 x := by
    ext x; exact deriv_hermiteRightEigenfn hΩ 2 x
  have hd2 : deriv (deriv (hermiteRightEigenfn Ω 2)) 0 =
      Ω⁻¹ ^ 2 * hermiteRightEigenfn Ω 4 0 := by
    rw [hd1, deriv_const_mul _ (differentiable_hermiteRightEigenfn hΩ 3 0),
      deriv_hermiteRightEigenfn hΩ 3 0]
    ring
  have hmul : HasDerivAt (fun x : ℝ => x * hermiteRightEigenfn Ω 2 x)
      (1 * hermiteRightEigenfn Ω 2 0 + 0 * (-Ω⁻¹ * hermiteRightEigenfn Ω 3 0)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_hermiteRightEigenfn hΩ 2 0)
  rw [hd2, hmul.deriv]
  have he2 : hermiteRightEigenfn Ω 2 0 = -1 := by
    simp [hermiteRightEigenfn]
  have he4 : hermiteRightEigenfn Ω 4 0 = 3 := by
    simp [hermiteRightEigenfn]
    norm_num
  rw [he2, he4]
  norm_num [Ω]

private theorem abpFokkerPlanckOp_zero_friction_hermite_sep {D γ w Dr Ω : ℝ} (hΩ : Ω ≠ 0)
    (hΩsq : Ω ^ 2 = D * γ) (n m : ℕ) {h : ℝ → ℝ}
    (hh1 : Differentiable ℝ h) (θ : ℝ) (hh2 : DifferentiableAt ℝ (deriv h) θ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    abpFokkerPlanckOp D γ 0 w Dr
        (fun u φ => hermiteRightEigenfn Ω n (u 0) * hermiteRightEigenfn Ω m (u 1) * h φ) v θ =
      -(γ * ((n : ℝ) + m)) *
          (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * h θ) +
        (γ * w / Ω) *
          (Real.cos θ * hermiteRightEigenfn Ω (n + 1) (v 0) * hermiteRightEigenfn Ω m (v 1) +
            Real.sin θ * hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω (m + 1) (v 1)) *
          h θ +
        Dr * (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) *
          deriv (deriv h) θ := by
  have h1 : D * γ ^ 2 = γ * Ω ^ 2 := by
    calc D * γ ^ 2 = γ * (D * γ) := by ring
      _ = γ * Ω ^ 2 := by rw [hΩsq]
  have hd2_n : deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) =
      Ω⁻¹ ^ 2 * hermiteRightEigenfn Ω (n + 2) (v 0) := by
    have hd1 : deriv (hermiteRightEigenfn Ω n) =
        fun x => -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) x := by
      ext x; exact deriv_hermiteRightEigenfn hΩ n x
    rw [hd1, deriv_const_mul _ (differentiable_hermiteRightEigenfn hΩ (n + 1) (v 0)),
      deriv_hermiteRightEigenfn hΩ (n + 1) (v 0)]
    ring
  have hd2_m : deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) =
      Ω⁻¹ ^ 2 * hermiteRightEigenfn Ω (m + 2) (v 1) := by
    have hd1 : deriv (hermiteRightEigenfn Ω m) =
        fun x => -Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) x := by
      ext x; exact deriv_hermiteRightEigenfn hΩ m x
    rw [hd1, deriv_const_mul _ (differentiable_hermiteRightEigenfn hΩ (m + 1) (v 1)),
      deriv_hermiteRightEigenfn hΩ (m + 1) (v 1)]
    ring
  have hlap0 :
      deriv (fun s : ℝ => deriv (fun t : ℝ =>
        hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ) 0) 0 =
        deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) *
          (hermiteRightEigenfn Ω m (v 1) * h θ) := by
    have hinner : ∀ s : ℝ,
        deriv (fun t : ℝ =>
          hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ) 0 =
          (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0 + s)) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) := by
      intro s
      have hcoord :
          (fun t : ℝ =>
            hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
              hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
              h θ) =
          fun t : ℝ =>
            hermiteRightEigenfn Ω n (v 0 + s + t) *
              (hermiteRightEigenfn Ω m (v 1) * h θ) := by
        ext t
        simp [add_assoc]
        ring_nf
      rw [hcoord]
      have harg : HasDerivAt (fun t : ℝ => v 0 + s + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (v 0 + s)
      have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ n (v 0 + s + 0)).comp 0 harg
      simpa using (hcomp.mul_const (hermiteRightEigenfn Ω m (v 1) * h θ)).deriv
    simp_rw [hinner]
    have harg : HasDerivAt (fun s : ℝ => v 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 0)
    have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ (n + 1) (v 0 + 0)).comp 0 harg
    have hfull :
        deriv (fun s : ℝ => -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0 + s) *
            (hermiteRightEigenfn Ω m (v 1) * h θ)) 0 =
          -Ω⁻¹ * (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1 + 1) (v 0 + 0) * 1) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) := by
      simpa [Function.comp_def] using
        ((hcomp.const_mul (-Ω⁻¹)).mul_const (hermiteRightEigenfn Ω m (v 1) * h θ)).deriv
    rw [add_zero] at hfull
    rw [hfull, hd2_n]
    ring
  have hlap1 :
      deriv (fun s : ℝ => deriv (fun t : ℝ =>
        hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ) 0) 0 =
        deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) *
          (hermiteRightEigenfn Ω n (v 0) * h θ) := by
    have hinner : ∀ s : ℝ,
        deriv (fun t : ℝ =>
          hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ) 0 =
          (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1 + s)) *
            (hermiteRightEigenfn Ω n (v 0) * h θ) := by
      intro s
      have hcoord :
          (fun t : ℝ =>
            hermiteRightEigenfn Ω n ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
              hermiteRightEigenfn Ω m ((v + (t + s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
              h θ) =
          fun t : ℝ =>
            hermiteRightEigenfn Ω m (v 1 + s + t) *
              (hermiteRightEigenfn Ω n (v 0) * h θ) := by
        ext t
        simp [add_assoc]
        ring_nf
      rw [hcoord]
      have harg : HasDerivAt (fun t : ℝ => v 1 + s + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (v 1 + s)
      have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ m (v 1 + s + 0)).comp 0 harg
      simpa using (hcomp.mul_const (hermiteRightEigenfn Ω n (v 0) * h θ)).deriv
    simp_rw [hinner]
    have harg : HasDerivAt (fun s : ℝ => v 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 1)
    have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ (m + 1) (v 1 + 0)).comp 0 harg
    have hfull :
        deriv (fun s : ℝ => -Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1 + s) *
            (hermiteRightEigenfn Ω n (v 0) * h θ)) 0 =
          -Ω⁻¹ * (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1 + 1) (v 1 + 0) * 1) *
            (hermiteRightEigenfn Ω n (v 0) * h θ) := by
      simpa [Function.comp_def] using
        ((hcomp.const_mul (-Ω⁻¹)).mul_const (hermiteRightEigenfn Ω n (v 0) * h θ)).deriv
    rw [add_zero] at hfull
    rw [hfull, hd2_m]
    ring
  have hdiv0 :
      deriv (fun t : ℝ => (v 0 + t) *
        (hermiteRightEigenfn Ω n ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ)) 0 =
        deriv (fun x => x * hermiteRightEigenfn Ω n x) (v 0) *
          (hermiteRightEigenfn Ω m (v 1) * h θ) := by
    have hcoord :
        (fun t : ℝ => (v 0 + t) *
          (hermiteRightEigenfn Ω n ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ)) =
        fun t : ℝ => ((v 0 + t) * hermiteRightEigenfn Ω n (v 0 + t)) *
          (hermiteRightEigenfn Ω m (v 1) * h θ) := by
      ext t
      simp
      ring
    rw [hcoord]
    have harg : HasDerivAt (fun t : ℝ => v 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 0)
    have hf : HasDerivAt (fun t : ℝ => hermiteRightEigenfn Ω n (v 0 + t))
        (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0)) 0 := by
      simpa [Function.comp_def] using
        (hasDerivAt_hermiteRightEigenfn hΩ n (v 0 + 0)).comp 0 harg
    have hprod :
        deriv (fun t : ℝ => ((v 0 + t) * hermiteRightEigenfn Ω n (v 0 + t)) *
          (hermiteRightEigenfn Ω m (v 1) * h θ)) 0 =
          (1 * hermiteRightEigenfn Ω n (v 0 + 0) +
            (v 0 + 0) * (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0))) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) := by
      simpa using ((harg.mul hf).mul_const (hermiteRightEigenfn Ω m (v 1) * h θ)).deriv
    have hmul : HasDerivAt (fun x : ℝ => x * hermiteRightEigenfn Ω n x)
        (1 * hermiteRightEigenfn Ω n (v 0) +
          v 0 * (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0))) (v 0) :=
      (hasDerivAt_id (v 0)).mul (hasDerivAt_hermiteRightEigenfn hΩ n (v 0))
    rw [hprod, hmul.deriv]
    simp
  have hdiv1 :
      deriv (fun t : ℝ => (v 1 + t) *
        (hermiteRightEigenfn Ω n ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ)) 0 =
        deriv (fun y => y * hermiteRightEigenfn Ω m y) (v 1) *
          (hermiteRightEigenfn Ω n (v 0) * h θ) := by
    have hcoord :
        (fun t : ℝ => (v 1 + t) *
          (hermiteRightEigenfn Ω n ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ)) =
        fun t : ℝ => ((v 1 + t) * hermiteRightEigenfn Ω m (v 1 + t)) *
          (hermiteRightEigenfn Ω n (v 0) * h θ) := by
      ext t
      simp
      ring
    rw [hcoord]
    have harg : HasDerivAt (fun t : ℝ => v 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 1)
    have hf : HasDerivAt (fun t : ℝ => hermiteRightEigenfn Ω m (v 1 + t))
        (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1)) 0 := by
      simpa [Function.comp_def] using
        (hasDerivAt_hermiteRightEigenfn hΩ m (v 1 + 0)).comp 0 harg
    have hprod :
        deriv (fun t : ℝ => ((v 1 + t) * hermiteRightEigenfn Ω m (v 1 + t)) *
          (hermiteRightEigenfn Ω n (v 0) * h θ)) 0 =
          (1 * hermiteRightEigenfn Ω m (v 1 + 0) +
            (v 1 + 0) * (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1))) *
            (hermiteRightEigenfn Ω n (v 0) * h θ) := by
      simpa using ((harg.mul hf).mul_const (hermiteRightEigenfn Ω n (v 0) * h θ)).deriv
    have hmul : HasDerivAt (fun y : ℝ => y * hermiteRightEigenfn Ω m y)
        (1 * hermiteRightEigenfn Ω m (v 1) +
          v 1 * (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1))) (v 1) :=
      (hasDerivAt_id (v 1)).mul (hasDerivAt_hermiteRightEigenfn hΩ m (v 1))
    rw [hprod, hmul.deriv]
    simp
  have hd0 :
      deriv (fun t : ℝ =>
        hermiteRightEigenfn Ω n ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ) 0 =
        (-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0)) *
          (hermiteRightEigenfn Ω m (v 1) * h θ) := by
    have hcoord :
        (fun t : ℝ =>
          hermiteRightEigenfn Ω n ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ) =
        fun t : ℝ =>
          hermiteRightEigenfn Ω n (v 0 + t) * (hermiteRightEigenfn Ω m (v 1) * h θ) := by
      ext t
      simp
      ring
    rw [hcoord]
    have harg : HasDerivAt (fun t : ℝ => v 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 0)
    have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ n (v 0 + 0)).comp 0 harg
    simpa using (hcomp.mul_const (hermiteRightEigenfn Ω m (v 1) * h θ)).deriv
  have hd1 :
      deriv (fun t : ℝ =>
        hermiteRightEigenfn Ω n ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
          hermiteRightEigenfn Ω m ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
          h θ) 0 =
        (-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1)) *
          (hermiteRightEigenfn Ω n (v 0) * h θ) := by
    have hcoord :
        (fun t : ℝ =>
          hermiteRightEigenfn Ω n ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
            hermiteRightEigenfn Ω m ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) *
            h θ) =
        fun t : ℝ =>
          hermiteRightEigenfn Ω m (v 1 + t) * (hermiteRightEigenfn Ω n (v 0) * h θ) := by
      ext t
      simp
      ring
    rw [hcoord]
    have harg : HasDerivAt (fun t : ℝ => v 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (v 1)
    have hcomp := (hasDerivAt_hermiteRightEigenfn hΩ m (v 1 + 0)).comp 0 harg
    simpa using (hcomp.mul_const (hermiteRightEigenfn Ω n (v 0) * h θ)).deriv
  have hrot :
      deriv (deriv (fun φ : ℝ =>
        hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * h φ)) θ =
        (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) * deriv (deriv h) θ := by
    have hfn :
        (fun φ : ℝ => hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * h φ) =
        fun φ : ℝ => (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) * h φ := by
      ext φ; ring
    have hd_const :
        deriv (fun φ : ℝ =>
          (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) * h φ) =
        fun φ : ℝ =>
          (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) * deriv h φ := by
      ext φ
      exact deriv_const_mul _ (hh1 φ)
    rw [hfn, hd_const, deriv_const_mul _ hh2]
  rw [abpFokkerPlanckOp_def, hlap0, hlap1, hdiv0, hdiv1, hd0, hd1, hrot]
  have heig_n := hermite_eigen_eq hΩ n (v 0)
  have heig_m := hermite_eigen_eq hΩ m (v 1)
  have hcomb :
      D * γ ^ 2 *
          (deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) +
            deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) +
        γ *
          (deriv (fun x => x * hermiteRightEigenfn Ω n x) (v 0) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) +
            deriv (fun y => y * hermiteRightEigenfn Ω m y) (v 1) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) =
        γ * ((Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) +
            deriv (fun x => x * hermiteRightEigenfn Ω n x) (v 0)) *
              (hermiteRightEigenfn Ω m (v 1) * h θ) +
          (Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) +
            deriv (fun y => y * hermiteRightEigenfn Ω m y) (v 1)) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) := by
    rw [h1]; ring
  have hsplit :
      D * γ ^ 2 *
          (deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) +
            deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) +
        γ *
          (deriv (fun x => x * hermiteRightEigenfn Ω n x) (v 0) *
            (hermiteRightEigenfn Ω m (v 1) * h θ) +
            deriv (fun y => y * hermiteRightEigenfn Ω m y) (v 1) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) +
        0 *
          (deriv (fun t : ℝ =>
              regularizedDir (v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2) *
                (hermiteRightEigenfn Ω n
                    ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0) *
                  hermiteRightEigenfn Ω m
                    ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 1) * h θ)) 0 +
            deriv (fun t : ℝ =>
              regularizedDir (v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (1 : Fin 2) *
                (hermiteRightEigenfn Ω n
                    ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 0) *
                  hermiteRightEigenfn Ω m
                    ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) 1) * h θ)) 0) -
        γ *
          (selfPropulsionVec w θ (0 : Fin 2) *
              ((-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0)) *
                (hermiteRightEigenfn Ω m (v 1) * h θ)) +
            selfPropulsionVec w θ (1 : Fin 2) *
              ((-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1)) *
                (hermiteRightEigenfn Ω n (v 0) * h θ))) +
        Dr * ((hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) *
          deriv (deriv h) θ) =
      γ * ((Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω n)) (v 0) +
            deriv (fun x => x * hermiteRightEigenfn Ω n x) (v 0)) *
              (hermiteRightEigenfn Ω m (v 1) * h θ) +
          (Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω m)) (v 1) +
            deriv (fun y => y * hermiteRightEigenfn Ω m y) (v 1)) *
              (hermiteRightEigenfn Ω n (v 0) * h θ)) -
        γ *
          (selfPropulsionVec w θ (0 : Fin 2) *
              ((-Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) (v 0)) *
                (hermiteRightEigenfn Ω m (v 1) * h θ)) +
            selfPropulsionVec w θ (1 : Fin 2) *
              ((-Ω⁻¹ * hermiteRightEigenfn Ω (m + 1) (v 1)) *
                (hermiteRightEigenfn Ω n (v 0) * h θ))) +
        Dr * ((hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1)) *
          deriv (deriv h) θ) := by
    rw [zero_mul, add_zero, hcomb]
  rw [hsplit, heig_n, heig_m]
  simp only [selfPropulsionVec_apply_zero, selfPropulsionVec_apply_one]
  field_simp [hΩ]
  ring

/-- Evaluation of the zero-dry-friction 2D ABP Fokker–Planck operator `abpFokkerPlanckOp` on a
separable Hermite–cosine mode $u_n(v_1) u_m(v_2) \cos(\alpha\theta)$ when $\Omega^2 = D\gamma$
and $\Omega \ne 0$. -/
theorem abpFokkerPlanckOp_hermite_cos {D γ w Dr Ω : ℝ} (hΩ : Ω ≠ 0) (hΩsq : Ω ^ 2 = D * γ)
    (n m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    abpFokkerPlanckOp D γ 0 w Dr
        (fun u φ => hermiteRightEigenfn Ω n (u 0) * hermiteRightEigenfn Ω m (u 1) *
          Real.cos (α * φ)) v θ =
      -(γ * ((n : ℝ) + m) + Dr * α ^ 2) *
          (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * Real.cos (α * θ)) +
        (γ * w / Ω) *
          (Real.cos θ * hermiteRightEigenfn Ω (n + 1) (v 0) * hermiteRightEigenfn Ω m (v 1) +
            Real.sin θ * hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω (m + 1) (v 1)) *
          Real.cos (α * θ) := by
  have hh1 : Differentiable ℝ (fun φ : ℝ => Real.cos (α * φ)) :=
    Real.differentiable_cos.comp (differentiable_id.const_mul α)
  have hd1 : deriv (fun φ : ℝ => Real.cos (α * φ)) = fun φ : ℝ => -α * Real.sin (α * φ) := by
    ext φ
    have hd : HasDerivAt (fun φ : ℝ => Real.cos (α * φ)) (-Real.sin (α * φ) * α) φ :=
      (Real.hasDerivAt_cos (α * φ)).comp φ (by simpa using (hasDerivAt_id φ).const_mul α)
    rw [hd.deriv]; ring
  have hd2 : deriv (deriv (fun φ : ℝ => Real.cos (α * φ))) θ = -α ^ 2 * Real.cos (α * θ) := by
    rw [hd1]
    have hd : HasDerivAt (fun φ : ℝ => -α * Real.sin (α * φ))
        (-α * (Real.cos (α * θ) * α)) θ :=
      ((Real.hasDerivAt_sin (α * θ)).comp θ (by
        simpa using (hasDerivAt_id θ).const_mul α)).const_mul (-α)
    rw [hd.deriv]; ring
  have hh2 : DifferentiableAt ℝ (deriv (fun φ : ℝ => Real.cos (α * φ))) θ := by
    rw [hd1]
    exact (Real.differentiable_sin.comp (differentiable_id.const_mul α) θ).const_mul (-α)
  rw [abpFokkerPlanckOp_zero_friction_hermite_sep hΩ hΩsq n m hh1 θ hh2 v, hd2]
  ring

/-- Eigenmode identity for the zero-dry-friction, zero-propulsion 2D ABP Fokker–Planck operator
`abpFokkerPlanckOp`:
$\mathcal{L}\bigl(u_n(v_1) u_m(v_2) \cos(\alpha\theta)\bigr) =
-(\gamma(n + m) + D_{\mathrm{r}}\alpha^2)\,u_n(v_1) u_m(v_2) \cos(\alpha\theta)$
for $\Omega^2 = D\gamma$ and $\Omega \ne 0$. -/
theorem abpFokkerPlanckOp_free_hermite_cos {D γ Dr Ω : ℝ} (hΩ : Ω ≠ 0) (hΩsq : Ω ^ 2 = D * γ)
    (n m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    abpFokkerPlanckOp D γ 0 0 Dr
        (fun u φ => hermiteRightEigenfn Ω n (u 0) * hermiteRightEigenfn Ω m (u 1) *
          Real.cos (α * φ)) v θ =
      -(γ * ((n : ℝ) + m) + Dr * α ^ 2) *
        (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * Real.cos (α * θ)) := by
  rw [abpFokkerPlanckOp_hermite_cos hΩ hΩsq n m α v θ]
  ring

/-- Eigenmode identity for the zero-dry-friction, zero-propulsion 2D ABP Fokker–Planck operator
`abpFokkerPlanckOp` on sine angular modes:
$\mathcal{L}\bigl(u_n(v_1) u_m(v_2) \sin(\alpha\theta)\bigr) =
-(\gamma(n + m) + D_{\mathrm{r}}\alpha^2)\,u_n(v_1) u_m(v_2) \sin(\alpha\theta)$
for $\Omega^2 = D\gamma$ and $\Omega \ne 0$. -/
theorem abpFokkerPlanckOp_free_hermite_sin {D γ Dr Ω : ℝ} (hΩ : Ω ≠ 0) (hΩsq : Ω ^ 2 = D * γ)
    (n m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    abpFokkerPlanckOp D γ 0 0 Dr
        (fun u φ => hermiteRightEigenfn Ω n (u 0) * hermiteRightEigenfn Ω m (u 1) *
          Real.sin (α * φ)) v θ =
      -(γ * ((n : ℝ) + m) + Dr * α ^ 2) *
        (hermiteRightEigenfn Ω n (v 0) * hermiteRightEigenfn Ω m (v 1) * Real.sin (α * θ)) := by
  have hh1 : Differentiable ℝ (fun φ : ℝ => Real.sin (α * φ)) :=
    Real.differentiable_sin.comp (differentiable_id.const_mul α)
  have hd1 : deriv (fun φ : ℝ => Real.sin (α * φ)) = fun φ : ℝ => α * Real.cos (α * φ) := by
    ext φ
    have hd : HasDerivAt (fun φ : ℝ => Real.sin (α * φ)) (Real.cos (α * φ) * α) φ :=
      (Real.hasDerivAt_sin (α * φ)).comp φ (by simpa using (hasDerivAt_id φ).const_mul α)
    rw [hd.deriv]; ring
  have hd2 : deriv (deriv (fun φ : ℝ => Real.sin (α * φ))) θ = -α ^ 2 * Real.sin (α * θ) := by
    rw [hd1]
    have hd : HasDerivAt (fun φ : ℝ => α * Real.cos (α * φ))
        (α * (-Real.sin (α * θ) * α)) θ :=
      ((Real.hasDerivAt_cos (α * θ)).comp θ (by
        simpa using (hasDerivAt_id θ).const_mul α)).const_mul α
    rw [hd.deriv]; ring
  have hh2 : DifferentiableAt ℝ (deriv (fun φ : ℝ => Real.sin (α * φ))) θ := by
    rw [hd1]
    exact (Real.differentiable_cos.comp (differentiable_id.const_mul α) θ).const_mul α
  rw [abpFokkerPlanckOp_zero_friction_hermite_sep hΩ hΩsq n m hh1 θ hh2 v, hd2]
  ring

end Papers.arxiv_2406_03817

end
