module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stjepan Salatovic, Sebastian Krumscheid,
   Florian Wittemann, Luise Kärger, "Reliable Uncertainty Quantification for Fiber Orientation
   in Composite Molding Processes using Multilevel Polynomial Surrogates", arXiv:2412.08459
   (v1), https://arxiv.org/abs/2412.08459. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08459.Defs
public import Papers.arxiv_2412_08459.FiberOrientation
public import Papers.arxiv_2412_08459.GlobalBounds
public import Papers.arxiv_2412_08459.SurrogateStats

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# End-to-End Composite Molding UQ Pipeline and Intended-Domain Witnesses

Couples Cross-WLF rheology, truncated Hagen-Poiseuille velocity gradients, Jeffery shape factors,
and closed-form quadratic-closure Folgar-Tucker orientation evolution to fixed-point, multilevel,
and channel-wide surrogate error bounds, with physical parameter instantiations and a joint
non-vacuity witness formalized from `arXiv:2412.08459v1` under standard Lean axioms.

## Source correspondence

* `sec:exp_1`, `eq:FOM`, `eq:response_surface`, `sec:exp_2` (`arXiv:2412.08459v1` Sec. 4):
  coupled process response surfaces and end-to-end UQ reliability theorems.
* `apx:params`, `tbl:basf`, `tbl:params` (`arXiv:2412.08459v1` App. E): physical parameter
  witnesses for Ultramid B3EG6 and channel/FOM configurations.

See `README.md#formalization-notes` for global quantile and partial-evaluation repairs.
-/

public section

namespace Papers.arxiv_2412_08459

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology

/-! ### Coupled Molding Velocity Gradient, Shape Factor, and Response Surfaces -/

section ChannelFlow

variable (N : ℕ) (P h w η : ℝ)

/-- Closed-form horizontal derivative `∂_x v_N(x, y)` of the `N`-mode Hagen-Poiseuille sum. -/
noncomputable def hagenPoiseuilleTruncDerivX (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
    ((-(channelWaveNumber h i / oddModeIndex i ^ 3) * (Real.sinh (channelWaveNumber h i *
      (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2)))) *
      Real.sin (channelWaveNumber h i * y))

theorem hagenPoiseuilleTruncDerivX_def :
    hagenPoiseuilleTruncDerivX N P h w η = fun x y : ℝ ↦
      ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
        ((-(channelWaveNumber h i / oddModeIndex i ^ 3) * (Real.sinh (channelWaveNumber h i *
          (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2)))) *
          Real.sin (channelWaveNumber h i * y)) := by rfl

@[simp] theorem hagenPoiseuilleTruncDerivX_apply (x y : ℝ) :
    hagenPoiseuilleTruncDerivX N P h w η x y =
      ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
        ((-(channelWaveNumber h i / oddModeIndex i ^ 3) * (Real.sinh (channelWaveNumber h i *
          (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2)))) *
          Real.sin (channelWaveNumber h i * y)) := by rfl

/-- Closed-form vertical derivative `∂_y v_N(x, y)` of the `N`-mode Hagen-Poiseuille sum. -/
noncomputable def hagenPoiseuilleTruncDerivY (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
    ((channelWaveNumber h i / oddModeIndex i ^ 3) * (1 - Real.cosh (channelWaveNumber h i *
      (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2))) *
      Real.cos (channelWaveNumber h i * y))

theorem hagenPoiseuilleTruncDerivY_def :
    hagenPoiseuilleTruncDerivY N P h w η = fun x y : ℝ ↦
      ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
        ((channelWaveNumber h i / oddModeIndex i ^ 3) * (1 - Real.cosh (channelWaveNumber h i *
          (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2))) *
          Real.cos (channelWaveNumber h i * y)) := by rfl

@[simp] theorem hagenPoiseuilleTruncDerivY_apply (x y : ℝ) :
    hagenPoiseuilleTruncDerivY N P h w η x y =
      ∑ i ∈ Finset.range N, (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
        ((channelWaveNumber h i / oddModeIndex i ^ 3) * (1 - Real.cosh (channelWaveNumber h i *
          (x - w / 2)) / Real.cosh (channelWaveNumber h i * (w / 2))) *
          Real.cos (channelWaveNumber h i * y)) := by rfl

/-- Exact horizontal derivative of the `N`-mode Hagen-Poiseuille channel velocity. -/
theorem hasDerivAt_hagenPoiseuilleTrunc_fst (x y : ℝ) :
    HasDerivAt (fun u ↦ hagenPoiseuilleTrunc N P h w η u y)
      (hagenPoiseuilleTruncDerivX N P h w η x y) x := by
  simp_rw [hagenPoiseuilleTrunc_apply, hagenPoiseuilleTerm_apply,
    hagenPoiseuilleTruncDerivX_apply]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasDerivAt (fun u ↦ channelWaveNumber h i * (u - w / 2))
      (channelWaveNumber h i) x := by
    simpa using ((hasDerivAt_id x).sub_const (w / 2)).const_mul (channelWaveNumber h i)
  have hfrac := ((hasDerivAt_const x (1 : ℝ)).sub
    (((Real.hasDerivAt_cosh _).comp x hlin).div_const
      (Real.cosh (channelWaveNumber h i * (w / 2))))).const_mul (1 / oddModeIndex i ^ 3)
  exact ((hfrac.mul_const (Real.sin (channelWaveNumber h i * y))).const_mul
    (4 * P * h ^ 2 / (η * Real.pi ^ 3))).congr_deriv (by ring)

/-- Exact vertical derivative of the `N`-mode Hagen-Poiseuille channel velocity. -/
theorem hasDerivAt_hagenPoiseuilleTrunc_snd (x y : ℝ) :
    HasDerivAt (fun u ↦ hagenPoiseuilleTrunc N P h w η x u)
      (hagenPoiseuilleTruncDerivY N P h w η x y) y := by
  simp_rw [hagenPoiseuilleTrunc_apply, hagenPoiseuilleTerm_apply,
    hagenPoiseuilleTruncDerivY_apply]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasDerivAt (fun u ↦ channelWaveNumber h i * u) (channelWaveNumber h i) y := by
    simpa using (hasDerivAt_id y).const_mul (channelWaveNumber h i)
  exact ((((Real.hasDerivAt_sin _).comp y hlin).const_mul ((1 / oddModeIndex i ^ 3) *
    (1 - Real.cosh (channelWaveNumber h i * (x - w / 2)) /
      Real.cosh (channelWaveNumber h i * (w / 2))))).const_mul
    (4 * P * h ^ 2 / (η * Real.pi ^ 3))).congr_deriv (by ring)

/-- Channel velocity gradient matrix induced by partial derivatives of `hagenPoiseuilleTrunc`. -/
noncomputable def channelVelocityGradientTrunc (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  channelVelocityGradient (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η u y) x)
    (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η x u) y)

theorem channelVelocityGradientTrunc_def : channelVelocityGradientTrunc N P h w η =
    fun x y : ℝ ↦ channelVelocityGradient
      (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η u y) x)
      (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η x u) y) := by rfl

@[simp] theorem channelVelocityGradientTrunc_apply (x y : ℝ) (r c : Fin 3) :
    channelVelocityGradientTrunc N P h w η x y r c = channelVelocityGradient
      (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η u y) x)
      (deriv (fun u ↦ hagenPoiseuilleTrunc N P h w η x u) y) r c := by rfl

/-- Closed-form series evaluation of `channelVelocityGradientTrunc`. -/
theorem channelVelocityGradientTrunc_eq (x y : ℝ) :
    channelVelocityGradientTrunc N P h w η x y = channelVelocityGradient
      (hagenPoiseuilleTruncDerivX N P h w η x y)
      (hagenPoiseuilleTruncDerivY N P h w η x y) := by
  rw [channelVelocityGradientTrunc_def]; dsimp only
  rw [(hasDerivAt_hagenPoiseuilleTrunc_fst N P h w η x y).deriv,
    (hasDerivAt_hagenPoiseuilleTrunc_snd N P h w η x y).deriv]

end ChannelFlow

/-- Particle shape factor `ξ(L_f) = (r_f^2 - 1)/(r_f^2 + 1)` with `r_f = g(L_f / D_f)`. -/
noncomputable def moldingShapeFactor (Df : ℝ) (g : ℝ → ℝ) (Lf : ℝ) : ℝ :=
  particleShapeFactor (g (Lf / Df))

theorem moldingShapeFactor_def (Df : ℝ) (g : ℝ → ℝ) :
    moldingShapeFactor Df g = fun Lf : ℝ ↦ particleShapeFactor (g (Lf / Df)) := by rfl

@[simp] theorem moldingShapeFactor_apply (Df : ℝ) (g : ℝ → ℝ) (Lf : ℝ) :
    moldingShapeFactor Df g Lf = particleShapeFactor (g (Lf / Df)) := by rfl

/-- For positive equivalent aspect ratios, `moldingShapeFactor` lies in `(-1, 1)`. -/
theorem moldingShapeFactor_mem_Ioo {Df : ℝ} (g : ℝ → ℝ) {Lf : ℝ} (hg : 0 < g (Lf / Df)) :
    moldingShapeFactor Df g Lf ∈ Ioo (-1 : ℝ) 1 := by
  rw [moldingShapeFactor_apply]; exact particleShapeFactor_mem_Ioo hg

/-- For slender fibers (`r_f > 1`), `moldingShapeFactor` lies in `(0, 1)`. -/
theorem moldingShapeFactor_mem_Ioo_zero_one {Df : ℝ} (g : ℝ → ℝ) {Lf : ℝ}
    (hg : 1 < g (Lf / Df)) : moldingShapeFactor Df g Lf ∈ Ioo (0 : ℝ) 1 := by
  rw [moldingShapeFactor_apply]; exact particleShapeFactor_mem_Ioo_zero_one hg

section MoldingModel

variable (N : ℕ) (P h w D A₁ A₂ Tstar tauStar gammaDot n Df : ℝ) (g : ℝ → ℝ)

/-- Coupled Cross-WLF and Hagen-Poiseuille molding velocity gradient `L(T, x, y)`. -/
noncomputable def moldingVelocityGradient (T x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  channelVelocityGradientTrunc N P h w (crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T) x y

theorem moldingVelocityGradient_def :
    moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n = fun T x y : ℝ ↦
      channelVelocityGradientTrunc N P h w
        (crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T) x y := by rfl

@[simp] theorem moldingVelocityGradient_apply (T x y : ℝ) (r c : Fin 3) :
    moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n T x y r c =
      channelVelocityGradientTrunc N P h w
        (crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T) x y r c := by rfl

/-- Closed-form quadratic-closure Folgar-Tucker orientation tensor trajectory starting at the
isotropic tensor `(1 / 3) I` for molding realization `ω = (T, L_f)`. -/
noncomputable def moldingFteOrientation (CI x y t : ℝ) (ω : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fteAnalyticalSol (moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n ω.1 x y)
    isotropicTensor (moldingShapeFactor Df g ω.2) CI 1 t

theorem moldingFteOrientation_def (CI x y t : ℝ) :
    moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y t =
      fun ω : ℝ × ℝ ↦ fteAnalyticalSol
        (moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n ω.1 x y)
        isotropicTensor (moldingShapeFactor Df g ω.2) CI 1 t := by rfl

@[simp] theorem moldingFteOrientation_apply (CI x y t : ℝ) (ω : ℝ × ℝ) (r c : Fin 3) :
    moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y t ω r c =
      fteAnalyticalSol (moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n ω.1 x y)
        isotropicTensor (moldingShapeFactor Df g ω.2) CI 1 t r c := by rfl

/-- Fixed-point composite molding fractional-anisotropy response surface `Q(ω)`. -/
noncomputable def moldingFteResponse (CI x₀ y₀ tEnd : ℝ) (ω : ℝ × ℝ) : ℝ :=
  fractionalAnisotropy
    (moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd ω)

theorem moldingFteResponse_def (CI x₀ y₀ tEnd : ℝ) :
    moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd =
      fun ω : ℝ × ℝ ↦ fractionalAnisotropy (moldingFteOrientation N P h w D A₁ A₂ Tstar
        tauStar gammaDot n Df g CI x₀ y₀ tEnd ω) := by rfl

@[simp] theorem moldingFteResponse_apply (CI x₀ y₀ tEnd : ℝ) (ω : ℝ × ℝ) :
    moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd ω =
      fractionalAnisotropy (moldingFteOrientation N P h w D A₁ A₂ Tstar
        tauStar gammaDot n Df g CI x₀ y₀ tEnd ω) := by rfl

/-- Parameter-augmented channel-wide fractional-anisotropy response surface `Q(ω, (x, y))`. -/
noncomputable def moldingChannelResponse (CI tEnd : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI p.2.1 p.2.2 tEnd p.1

theorem moldingChannelResponse_def (CI tEnd : ℝ) :
    moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df
        g CI p.2.1 p.2.2 tEnd p.1 := by rfl

@[simp] theorem moldingChannelResponse_apply (CI tEnd : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd p =
      moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI
        p.2.1 p.2.2 tEnd p.1 := by rfl

/-! ### Physical Admissibility, ODE Satisfaction, Range, and Measurability -/

/-- For all `CI ≥ 0` and `t ≥ 0`, the coupled molding FTE trajectory stays in `S_+`. -/
theorem isOrientationTensor_moldingFteOrientation {CI t : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ t)
    (x y : ℝ) (ω : ℝ × ℝ) :
    IsOrientationTensor
      (moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y t ω) :=
  isOrientationTensor_fteAnalyticalSol_quadratic _ isOrientationTensor_isotropicTensor _ hCI ht

/-- The coupled molding FTE trajectory solves the quadratic-closure Folgar-Tucker ODE at all
`t ≥ 0` when `CI ≥ 0`. -/
theorem hasDerivAt_moldingFteOrientation {CI t : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ t)
    (x y : ℝ) (ω : ℝ × ℝ) :
    HasDerivAt
      (fun s ↦ moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y s ω)
      (fteRHS (moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n ω.1 x y)
        (moldingShapeFactor Df g ω.2) CI
        (hybridClosure 1
          (moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y t ω))
        (moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x y t ω)) t := by
  have hiso := isOrientationTensor_isotropicTensor
  have htr := (trace_matCol_exp_fteGeneratorM_quadratic_pos
    (moldingVelocityGradient N P h w D A₁ A₂ Tstar tauStar gammaDot n ω.1 x y)
    hiso (moldingShapeFactor Df g ω.2) hCI ht).ne'
  simpa only [moldingFteOrientation_def] using hasDerivAt_fteAnalyticalSol _
    (isOrientationTensor_iff _ |>.mp hiso).1 (moldingShapeFactor Df g ω.2) CI 1 t htr

/-- Unconditional `[0, 1]` range of the fixed-point molding FTE response surface. -/
theorem moldingFteResponse_mem_Icc {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd)
    (x₀ y₀ : ℝ) (ω : ℝ × ℝ) :
    moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd ω ∈
      Icc (0 : ℝ) 1 :=
  fractionalAnisotropy_mem_Icc
    (isOrientationTensor_moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g
      hCI ht x₀ y₀ ω)

/-- Unconditional `[0, 1]` range of the channel-wide molding FTE response surface. -/
theorem moldingChannelResponse_mem_Icc {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd p ∈
      Icc (0 : ℝ) 1 :=
  moldingFteResponse_mem_Icc N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hCI ht p.2.1 p.2.2 p.1

private noncomputable def fteAnisotropyOfGrad (CI tEnd : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  let A := fteAnalyticalSol (channelVelocityGradient q.1 q.2.1) isotropicTensor q.2.2 CI 1 tEnd
  Real.sqrt ((3 / 2 : ℝ) * ((A * A).trace - 1 / 3) / (A * A).trace)

private lemma continuous_fteAnisotropyOfGrad {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd) :
    Continuous (fteAnisotropyOfGrad CI tEnd) := by
  let k {α : Type} [TopologicalSpace α] (a : α) : Continuous fun _ : ℝ × ℝ × ℝ ↦ a :=
    continuous_const
  have hL : Continuous fun q : ℝ × ℝ × ℝ ↦ channelVelocityGradient q.1 q.2.1 :=
    continuous_matrix fun i j ↦ by
      simp only [channelVelocityGradient_apply]; split_ifs <;> fun_prop
  have hD : Continuous fun q : ℝ × ℝ × ℝ ↦
      rateOfDeformation (channelVelocityGradient q.1 q.2.1) := by
    simp only [rateOfDeformation_def]; exact (k (1 / 2 : ℝ)).smul (hL.add hL.matrix_transpose)
  have hW : Continuous fun q : ℝ × ℝ × ℝ ↦
      vorticityTensor (channelVelocityGradient q.1 q.2.1) := by
    simp only [vorticityTensor_def]; exact (k (1 / 2 : ℝ)).smul (hL.sub hL.matrix_transpose)
  have hγ : Continuous fun q : ℝ × ℝ × ℝ ↦
      shearRate (rateOfDeformation (channelVelocityGradient q.1 q.2.1)) := by
    simp only [shearRate_def]
    exact Real.continuous_sqrt.comp ((k (2 : ℝ)).mul (hD.matrix_mul hD).matrix_trace)
  have hmix : Continuous fun q : ℝ × ℝ × ℝ ↦
      mixedFlowTensor (channelVelocityGradient q.1 q.2.1) q.2.2 := by
    simp only [mixedFlowTensor_def]; exact hW.add (continuous_snd.snd.smul hD)
  have hkron (A B : ℝ × ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hA : Continuous A)
      (hB : Continuous B) : Continuous fun q ↦ kron9 (A q) (B q) :=
    continuous_matrix fun p r ↦ by
      simp only [kron9_apply]; exact (hA.matrix_elem _ _).mul (hB.matrix_elem _ _)
  have hM : Continuous fun q : ℝ × ℝ × ℝ ↦
      tEnd • fteGeneratorM (channelVelocityGradient q.1 q.2.1) q.2.2 CI 1 := by
    simp only [fteGeneratorM_def, sub_self, mul_zero, zero_smul, sub_zero]
    exact (k tEnd).smul (((hkron _ _ (k 1) hmix).add (hkron _ _ hmix (k 1))).add
      (((k (2 * CI)).mul hγ).smul (k (outer9 traceVec9 traceVec9 - (3 : ℝ) • 1))))
  have hexp : Continuous fun q : ℝ × ℝ × ℝ ↦
      NormedSpace.exp (tEnd • fteGeneratorM (channelVelocityGradient q.1 q.2.1) q.2.2 CI 1) := by
    open scoped Matrix.Norms.Operator in
    let : NormedAlgebra ℚ (Matrix (Fin 9) (Fin 9) ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_continuous.comp hM
  have hY : Continuous fun q : ℝ × ℝ × ℝ ↦
      matCol ((NormedSpace.exp (tEnd • fteGeneratorM (channelVelocityGradient q.1 q.2.1)
        q.2.2 CI 1)).mulVec (vecCol isotropicTensor)) :=
    continuous_matrix fun i j ↦ by
      simp only [matCol_apply]
      exact (continuous_apply (fin3ProdEquivFin9 (i, j))).comp
        (hexp.matrix_mulVec (k (vecCol isotropicTensor)))
  have hA : Continuous fun q : ℝ × ℝ × ℝ ↦
      fteAnalyticalSol (channelVelocityGradient q.1 q.2.1) isotropicTensor q.2.2 CI 1 tEnd := by
    simp only [fteAnalyticalSol_def, traceNormalize_def]
    exact (hY.matrix_trace.inv₀ fun q ↦ (trace_matCol_exp_fteGeneratorM_quadratic_pos _
      isOrientationTensor_isotropicTensor _ hCI ht).ne').smul hY
  have hAA := (hA.matrix_mul hA).matrix_trace
  refine Real.continuous_sqrt.comp (((k (3 / 2 : ℝ)).mul (hAA.sub continuous_const)).div hAA
    fun q ↦ ?_)
  have hfa := (isOrientationTensor_iff _).mp (isOrientationTensor_fteAnalyticalSol_quadratic
    (channelVelocityGradient q.1 q.2.1) isOrientationTensor_isotropicTensor q.2.2 hCI ht)
  exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3)
    (one_third_le_trace_mul_self hfa.1 hfa.2.2)).ne'

/-- Measurability of the channel-wide molding FTE response surface `Q(ω, (x, y))` for `CI ≥ 0`,
`tEnd ≥ 0`, and measurable aspect-ratio map `g`. -/
theorem measurable_moldingChannelResponse (hg : Measurable g) {CI tEnd : ℝ}
    (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd) :
    Measurable
      (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd) := by
  let η := crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n
  have hη : Measurable η := by
    simp_rw [η, crossWlfViscosity_def, zeroShearViscosity_apply]
    have hη₀ : Measurable fun T : ℝ ↦ D * Real.exp (-(A₁ * (T - Tstar)) / (A₂ + (T - Tstar))) :=
      measurable_const.mul (Real.measurable_exp.comp (by fun_prop))
    exact hη₀.div (measurable_const.add (((hη₀.mul_const _).div_const _).pow_const _))
  have hvx : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      hagenPoiseuilleTruncDerivX N P h w (η p.1.1) p.2.1 p.2.2 := by
    simp_rw [hagenPoiseuilleTruncDerivX_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ (measurable_const.div
      ((hη.comp (measurable_fst.comp measurable_fst)).mul_const _)).mul
      (Continuous.measurable (by fun_prop))
  have hvy : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      hagenPoiseuilleTruncDerivY N P h w (η p.1.1) p.2.1 p.2.2 := by
    simp_rw [hagenPoiseuilleTruncDerivY_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ (measurable_const.div
      ((hη.comp (measurable_fst.comp measurable_fst)).mul_const _)).mul
      (Continuous.measurable (by fun_prop))
  have hxi : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ moldingShapeFactor Df g p.1.2 := by
    simp only [moldingShapeFactor_apply, particleShapeFactor_apply]
    have hrf : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ g (p.1.2 / Df) :=
      hg.comp ((measurable_snd.comp measurable_fst).div_const Df)
    exact ((hrf.pow_const 2).sub_const 1).div ((hrf.pow_const 2).add_const 1)
  have heq : moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd =
      fun p ↦ fteAnisotropyOfGrad CI tEnd (hagenPoiseuilleTruncDerivX N P h w (η p.1.1)
        p.2.1 p.2.2, hagenPoiseuilleTruncDerivY N P h w (η p.1.1) p.2.1 p.2.2,
        moldingShapeFactor Df g p.1.2) := by
    ext p
    have hor := isOrientationTensor_moldingFteOrientation N P h w D A₁ A₂ Tstar tauStar
      gammaDot n Df g hCI ht p.2.1 p.2.2 p.1
    have hfa := (isOrientationTensor_iff _).mp hor
    rw [moldingChannelResponse_apply, moldingFteResponse_apply,
      ← Real.sqrt_sq (fractionalAnisotropy_mem_Icc hor).1, fractionalAnisotropy_sq hfa.1 hfa.2.2,
      moldingFteOrientation_def, fteAnisotropyOfGrad]
    dsimp only
    rw [moldingVelocityGradient_def]; dsimp only
    rw [channelVelocityGradientTrunc_eq]
  rw [heq]
  exact (continuous_fteAnisotropyOfGrad hCI ht).measurable.comp (hvx.prodMk (hvy.prodMk hxi))

/-- Measurability of the fixed-point molding FTE response surface `Q(ω)`. -/
theorem measurable_moldingFteResponse (hg : Measurable g) {CI tEnd : ℝ} (hCI : 0 ≤ CI)
    (ht : 0 ≤ tEnd) (x₀ y₀ : ℝ) :
    Measurable
      (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd) :=
  (measurable_moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht).comp
    (measurable_id.prodMk (measurable_const (a := (x₀, y₀))))

private lemma memLp_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (hmem : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hmem x).1]; exact (hmem x).2)

/-- Square-integrability of the fixed-point molding FTE response on any probability space. -/
theorem memLp_moldingFteResponse (hg : Measurable g) {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd)
    (x₀ y₀ : ℝ) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] :
    MemLp (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd) 2 μ :=
  memLp_of_mem_Icc
    (measurable_moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht x₀ y₀)
    (moldingFteResponse_mem_Icc N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hCI ht x₀ y₀)

/-- Square-integrability of the channel-wide molding FTE response on any probability space. -/
theorem memLp_moldingChannelResponse (hg : Measurable g) {CI tEnd : ℝ} (hCI : 0 ≤ CI)
    (ht : 0 ≤ tEnd) {μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} [IsProbabilityMeasure μ] :
    MemLp (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd) 2 μ :=
  memLp_of_mem_Icc
    (measurable_moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht)
    (moldingChannelResponse_mem_Icc N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hCI ht)

/-! ### End-to-End Local, Multilevel, and Channel-Wide Surrogate UQ Theorems -/

/-- Bundled fixed-point surrogate UQ reliability theorem combining exact analytical moments of an
orthonormal expansion with expectation, standard deviation, uniform CDF, and quantile error
bounds under `l2Norm (Q - Qhat) μ ≤ ε`. -/
theorem localSurrogateUQ_reliability {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq ι] {Λ : Finset ι} {B : ι → Ω → ℝ} {z₀ : ι}
    (hz₀ : z₀ ∈ Λ) (hB : ∀ lam ∈ Λ, MemLp (B lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ ω, B lam ω * B xi ω ∂μ = if lam = xi then 1 else 0)
    (hB₀ : ∀ᵐ ω ∂μ, B z₀ ω = 1) (q : ι → ℝ) {Q : Ω → ℝ} (hQ : MemLp Q 2 μ) {ε : ℝ}
    (hε : l2Norm (Q - orthoSurrogateEval Λ B q) μ ≤ ε) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {fQ : ℝ → ℝ} (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤)
    (hfQ_pos : ∀ qv ∈ uIcc (rvQuantile Q μ p) (rvQuantile (orthoSurrogateEval Λ B q) μ p),
      0 < fQ qv) :
    (∫ ω, orthoSurrogateEval Λ B q ω ∂μ = q z₀ ∧
      variance (orthoSurrogateEval Λ B q) μ = ∑ lam ∈ Λ.erase z₀, (q lam) ^ 2) ∧
    |∫ ω, Q ω ∂μ - q z₀| ≤ ε ∧
    |stdDev Q μ - Real.sqrt (∑ lam ∈ Λ.erase z₀, (q lam) ^ 2)| ≤ ε ∧
    cdfSupDist Q (orthoSurrogateEval Λ B q) μ ≤ 3 * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) ∧
    ∃ qv ∈ uIcc (rvQuantile Q μ p) (rvQuantile (orthoSurrogateEval Λ B q) μ p),
      |rvQuantile Q μ p - rvQuantile (orthoSurrogateEval Λ B q) μ p| ≤
        3 * (fQ qv)⁻¹ * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) := by
  let Qhat : Ω → ℝ := orthoSurrogateEval Λ B q
  have hQhat : MemLp Qhat 2 μ := memLp_orthoSurrogateEval hB q
  have hmean_hat := integral_orthoSurrogateEval hB hortho hz₀ hB₀ q
  have hstd_hat := stdDev_orthoSurrogateEval hB hortho hz₀ hB₀ q
  have hac : μ.map Q ≪ volume := by rw [hmap]; exact withDensity_absolutelyContinuous volume _
  refine ⟨⟨hmean_hat, variance_orthoSurrogateEval hB hortho hz₀ hB₀ q⟩, ?_, ?_,
    cdfSupDist_le_of_l2Norm_le hQ.aemeasurable hac hfin (hQ.sub hQhat) hε,
    exists_mem_uIcc_rvQuantile_sub_le_of_l2Norm_le hQ.aemeasurable hQhat.aemeasurable hp hmap
      hfQ_int hfQ_nn hfin (hQ.sub hQhat) hε hfQ_pos⟩
  · rw [← hmean_hat]; exact abs_integral_sub_le_of_l2Norm_le hQ hQhat hε
  · rw [← hstd_hat]; exact abs_stdDev_sub_le_of_l2Norm_le hQ hQhat hε

/-- Multilevel-surrogate corollary deducing full statistical error control from the telescoping
bias and level-projection error sum. -/
theorem localSurrogateUQ_reliability_of_multilevel {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι] {Λ : Finset ι} {B : ι → Ω → ℝ}
    {z₀ : ι} (hz₀ : z₀ ∈ Λ) (hB : ∀ lam ∈ Λ, MemLp (B lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ ω, B lam ω * B xi ω ∂μ = if lam = xi then 1 else 0)
    (hB₀ : ∀ᵐ ω ∂μ, B z₀ ω = 1) (q : ι → ℝ) {Q : Ω → ℝ} (hQ : MemLp Q 2 μ)
    (L : ℕ) (projOp : ℕ → (Ω → ℝ) → Ω → ℝ) (Q_lvl : ℕ → Ω → ℝ)
    (hml_eq : multilevelSurrogate L projOp Q_lvl = orthoSurrogateEval Λ B q)
    (hbias : MemLp (Q - Q_lvl L) 2 μ) (h0 : MemLp (Q_lvl 0 - projOp L (Q_lvl 0)) 2 μ)
    (hlvl : ∀ l ∈ Finset.Icc 1 L,
      MemLp ((Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) 2 μ) {ε : ℝ}
    (hε : l2Norm (Q - Q_lvl L) μ + l2Norm (Q_lvl 0 - projOp L (Q_lvl 0)) μ +
        ∑ l ∈ Finset.Icc 1 L,
          l2Norm ((Q_lvl l - Q_lvl (l - 1)) - projOp (L - l) (Q_lvl l - Q_lvl (l - 1))) μ ≤ ε)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {fQ : ℝ → ℝ}
    (hmap : μ.map Q = volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map Q) ≠ ⊤)
    (hfQ_pos : ∀ qv ∈ uIcc (rvQuantile Q μ p) (rvQuantile (orthoSurrogateEval Λ B q) μ p),
      0 < fQ qv) :
    (∫ ω, orthoSurrogateEval Λ B q ω ∂μ = q z₀ ∧
      variance (orthoSurrogateEval Λ B q) μ = ∑ lam ∈ Λ.erase z₀, (q lam) ^ 2) ∧
    |∫ ω, Q ω ∂μ - q z₀| ≤ ε ∧
    |stdDev Q μ - Real.sqrt (∑ lam ∈ Λ.erase z₀, (q lam) ^ 2)| ≤ ε ∧
    cdfSupDist Q (orthoSurrogateEval Λ B q) μ ≤ 3 * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) ∧
    ∃ qv ∈ uIcc (rvQuantile Q μ p) (rvQuantile (orthoSurrogateEval Λ B q) μ p),
      |rvQuantile Q μ p - rvQuantile (orthoSurrogateEval Λ B q) μ p| ≤
        3 * (fQ qv)⁻¹ * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) :=
  localSurrogateUQ_reliability hz₀ hB hortho hB₀ q hQ
    (by
      rw [← hml_eq]
      exact (l2Norm_sub_multilevelSurrogate_le L projOp Q Q_lvl hbias h0 hlvl).trans hε)
    hp hmap hfQ_int hfQ_nn hfin hfQ_pos

/-- End-to-end fixed-point composite molding FTE surrogate UQ reliability theorem. -/
theorem moldingFteSurrogateUQ_reliability {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hg : Measurable g) {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd) (x₀ y₀ : ℝ)
    {ι : Type*} [DecidableEq ι] {Λ : Finset ι} {B : ι → (ℝ × ℝ) → ℝ} {z₀ : ι}
    (hz₀ : z₀ ∈ Λ) (hB : ∀ lam ∈ Λ, MemLp (B lam) 2 μ)
    (hortho : ∀ lam ∈ Λ, ∀ xi ∈ Λ, ∫ ω, B lam ω * B xi ω ∂μ = if lam = xi then 1 else 0)
    (hB₀ : ∀ᵐ ω ∂μ, B z₀ ω = 1) (q : ι → ℝ) {ε : ℝ}
    (hε : l2Norm (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI
        x₀ y₀ tEnd - orthoSurrogateEval Λ B q) μ ≤ ε)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {fQ : ℝ → ℝ}
    (hmap : μ.map
        (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd) =
      volume.withDensity fun t ↦ ENNReal.ofReal (fQ t))
    (hfQ_int : Integrable fQ volume) (hfQ_nn : ∀ t, 0 ≤ fQ t)
    (hfin : densityEssSup (μ.map
      (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd)) ≠ ⊤)
    (hfQ_pos : ∀ qv ∈ uIcc
        (rvQuantile (moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI
          x₀ y₀ tEnd) μ p)
        (rvQuantile (orthoSurrogateEval Λ B q) μ p),
      0 < fQ qv) :
    let Q := moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI x₀ y₀ tEnd
    let Qhat := orthoSurrogateEval Λ B q
    (∫ ω, Qhat ω ∂μ = q z₀ ∧ variance Qhat μ = ∑ lam ∈ Λ.erase z₀, (q lam) ^ 2) ∧
    |∫ ω, Q ω ∂μ - q z₀| ≤ ε ∧
    |stdDev Q μ - Real.sqrt (∑ lam ∈ Λ.erase z₀, (q lam) ^ 2)| ≤ ε ∧
    cdfSupDist Q Qhat μ ≤ 3 * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) ∧
    ∃ qv ∈ uIcc (rvQuantile Q μ p) (rvQuantile Qhat μ p),
      |rvQuantile Q μ p - rvQuantile Qhat μ p| ≤
        3 * (fQ qv)⁻¹ * (densityMax (μ.map Q) * ε) ^ (2 / 3 : ℝ) :=
  localSurrogateUQ_reliability hz₀ hB hortho hB₀ q
    (memLp_moldingFteResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht x₀ y₀)
    hε hp hmap hfQ_int hfQ_nn hfin hfQ_pos

/-- Bundled channel-wide global surrogate UQ reliability theorem simultaneously bounding global
`L^2(μ_x)` errors for expectation, standard deviation, supremum CDF discrepancy, and repaired
conditional `p`-quantiles under `l2Norm (Q - Qhat) (μ_ω.prod μ_x) ≤ ε`. -/
theorem globalSurrogateUQ_reliability {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    {μ_ω : Measure Ω} [IsProbabilityMeasure μ_ω] {μ_x : Measure Χ} [IsProbabilityMeasure μ_x]
    {Q Qhat : Ω × Χ → ℝ} (hQm : Measurable Q) (hQhatm : Measurable Qhat)
    (hQ : MemLp Q 2 (μ_ω.prod μ_x)) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) {ε : ℝ}
    (hε : l2Norm (Q - Qhat) (μ_ω.prod μ_x) ≤ ε)
    (hac : (μ_ω.prod μ_x).map Q ≪ volume) (hfin : densityEssSup ((μ_ω.prod μ_x).map Q) ≠ ⊤)
    {p c M : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hM : 0 ≤ M) (fQx : Χ → ℝ → ℝ)
    (hmap_x : ∀ x : Χ,
      μ_ω.map (fun ω ↦ Q (ω, x)) = volume.withDensity fun t ↦ ENNReal.ofReal (fQx x t))
    (hfQx_int : ∀ x : Χ, Integrable (fQx x) volume) (hfQx_nn : ∀ x t, 0 ≤ fQx x t)
    (hfQx_le : ∀ x t, fQx x t ≤ M)
    (hfQx_ge : ∀ x : Χ, ∀ qv ∈ uIcc (paramQuantile Q μ_ω p x) (paramQuantile Qhat μ_ω p x),
      c ≤ fQx x qv) :
    l2Norm (paramMean Q μ_ω - paramMean Qhat μ_ω) μ_x ≤ ε ∧
    l2Norm (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x ≤ ε ∧
    sSup (range fun z : ℝ ↦ (l2Norm (paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) μ_x) ^ 2) ≤
      27 * (densityMax ((μ_ω.prod μ_x).map Q) * ε) ^ (2 / 3 : ℝ) ∧
    l2Norm (paramQuantile Q μ_ω p - paramQuantile Qhat μ_ω p) μ_x ≤
      3 * c⁻¹ * (M * ε) ^ (2 / 3 : ℝ) := by
  have hdiff : MemLp (Q - Qhat) 2 (μ_ω.prod μ_x) := hQ.sub hQhat
  have hl2 : 0 ≤ l2Norm (Q - Qhat) (μ_ω.prod μ_x) := l2Norm_nonneg _ _
  refine ⟨(l2Norm_paramMean_sub_le hQ hQhat).trans hε,
    (l2Norm_paramStdDev_sub_le hQ hQhat).trans hε, ?_, ?_⟩
  · refine (sSup_l2Norm_paramCdf_sub_sq_le_twentyseven hQ.aemeasurable hac hfin hdiff).trans ?_
    have hD := densityMax_nonneg ((μ_ω.prod μ_x).map Q)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hD hl2)
      (mul_le_mul_of_nonneg_left hε hD) (by norm_num)) (by norm_num)
  · refine (l2Norm_paramQuantile_sub_le_of_pdf_ge hp hc hM hQm hQhatm hdiff fQx hmap_x
      hfQx_int hfQx_nn hfQx_le hfQx_ge).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hM hl2)
      (mul_le_mul_of_nonneg_left hε hM) (by norm_num)) (by positivity)

/-- End-to-end channel-wide molding FTE global surrogate UQ reliability theorem. -/
theorem moldingChannelSurrogateUQ_reliability
    {μ_ω : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ_ω]
    {μ_x : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ_x] (hg : Measurable g)
    {CI tEnd : ℝ} (hCI : 0 ≤ CI) (ht : 0 ≤ tEnd) {Qhat : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hQhatm : Measurable Qhat) (hQhat : MemLp Qhat 2 (μ_ω.prod μ_x)) {ε : ℝ}
    (hε : l2Norm (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI
        tEnd - Qhat) (μ_ω.prod μ_x) ≤ ε)
    (hac : (μ_ω.prod μ_x).map
      (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd) ≪ volume)
    (hfin : densityEssSup ((μ_ω.prod μ_x).map
      (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd)) ≠ ⊤)
    {p c M : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hM : 0 ≤ M) (fQx : (ℝ × ℝ) → ℝ → ℝ)
    (hmap_x : ∀ x : ℝ × ℝ,
      μ_ω.map (fun ω ↦ moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g
        CI tEnd (ω, x)) = volume.withDensity fun t ↦ ENNReal.ofReal (fQx x t))
    (hfQx_int : ∀ x : ℝ × ℝ, Integrable (fQx x) volume) (hfQx_nn : ∀ x t, 0 ≤ fQx x t)
    (hfQx_le : ∀ x t, fQx x t ≤ M)
    (hfQx_ge : ∀ x : ℝ × ℝ, ∀ qv ∈ uIcc
        (paramQuantile (moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g
          CI tEnd) μ_ω p x)
        (paramQuantile Qhat μ_ω p x), c ≤ fQx x qv) :
    let Q := moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g CI tEnd
    l2Norm (paramMean Q μ_ω - paramMean Qhat μ_ω) μ_x ≤ ε ∧
    l2Norm (paramStdDev Q μ_ω - paramStdDev Qhat μ_ω) μ_x ≤ ε ∧
    sSup (range fun z : ℝ ↦ (l2Norm (paramCdf Q μ_ω z - paramCdf Qhat μ_ω z) μ_x) ^ 2) ≤
      27 * (densityMax ((μ_ω.prod μ_x).map Q) * ε) ^ (2 / 3 : ℝ) ∧
    l2Norm (paramQuantile Q μ_ω p - paramQuantile Qhat μ_ω p) μ_x ≤
      3 * c⁻¹ * (M * ε) ^ (2 / 3 : ℝ) :=
  globalSurrogateUQ_reliability
    (measurable_moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht)
    hQhatm
    (memLp_moldingChannelResponse N P h w D A₁ A₂ Tstar tauStar gammaDot n Df g hg hCI ht)
    hQhat hε hac hfin hp hc hM fQx hmap_x hfQx_int hfQx_nn hfQx_le hfQx_ge

end MoldingModel

/-- Strict partial-evaluation norm bound and unit verification ratio at interior coordinates
when a residual `errDiff` agrees `a.e.` with a finite nonzero Legendre expansion. -/
theorem globalSurrogateUQ_partialEval_cube {d : ℕ} {I : Finset (Fin d)} (hI : I.Nonempty)
    (Λ : Finset (Fin d → ℕ)) (cDiff : (Fin d → ℕ) → ℝ)
    (hnonzero : ∃ lam ∈ Λ, cDiff lam ≠ 0) {errDiff : (Fin d → ℝ) → ℝ}
    {xI : {i : Fin d // i ∈ I} → ℝ} (hxI : ∀ i, xI i ∈ Ioo (0 : ℝ) 1)
    (hae_full : errDiff =ᵐ[unitCubeMeasure d] orthoSurrogateEval Λ tensorLegendreBasis cDiff)
    (hae_slice : partialEval I errDiff xI =ᵐ[complCubeMeasure d I]
      partialEval I (orthoSurrogateEval Λ tensorLegendreBasis cDiff) xI) :
    (l2Norm (partialEval I errDiff xI) (complCubeMeasure d I)) ^ 2 <
      partialEvalC1 I xI * (partialEvalC2Fin I Λ cDiff +
        (l2Norm errDiff (unitCubeMeasure d)) ^ 2) ∧
    Real.sqrt ((l2Norm (partialEval I errDiff xI) (complCubeMeasure d I)) ^ 2 /
      (partialEvalC1 I xI * (partialEvalC2Fin I Λ cDiff +
        (l2Norm errDiff (unitCubeMeasure d)) ^ 2))) < 1 := by
  have h1 : l2Norm (partialEval I errDiff xI) (complCubeMeasure d I) =
      l2Norm (partialEval I (orthoSurrogateEval Λ tensorLegendreBasis cDiff) xI)
        (complCubeMeasure d I) := by
    rw [l2Norm_apply, l2Norm_apply, eLpNorm_congr_ae hae_slice]
  have h2 : l2Norm errDiff (unitCubeMeasure d) =
      l2Norm (orthoSurrogateEval Λ tensorLegendreBasis cDiff) (unitCubeMeasure d) := by
    rw [l2Norm_apply, l2Norm_apply, eLpNorm_congr_ae hae_full]
  have hlt := l2Norm_partialEval_sq_lt_fin hI Λ cDiff hxI hnonzero
  rw [← h1, ← h2] at hlt
  have hden_pos : 0 < partialEvalC1 I xI * (partialEvalC2Fin I Λ cDiff +
      (l2Norm errDiff (unitCubeMeasure d)) ^ 2) := lt_of_le_of_lt (sq_nonneg _) hlt
  refine ⟨hlt, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hden_pos]; exact hlt

/-! ### Physical BASF Ultramid B3EG6 Reference Parameters and Orientation Witnesses -/

/-- Reference BASF Ultramid B3EG6 zero-shear viscosity scale `D` (Pa·s). -/
def ultramidD : ℝ := 2066350000000000
/-- Reference BASF Ultramid B3EG6 WLF parameter `A₁`. -/
noncomputable def ultramidA1 : ℝ := 3607 / 100
/-- Reference BASF Ultramid B3EG6 WLF temperature offset `A₂` (K). -/
noncomputable def ultramidA2 : ℝ := 516 / 10
/-- Reference BASF Ultramid B3EG6 glass transition temperature `T^*` (K). -/
noncomputable def ultramidTstar : ℝ := 32315 / 100
/-- Reference BASF Ultramid B3EG6 critical shear stress `τ^*` (Pa). -/
def ultramidTauStar : ℝ := 123991
/-- Reference shear rate `γ̇ = 1` (`1/s`). -/
def ultramidGammaDot : ℝ := 1
/-- Reference Cross-WLF power-law index `n`. -/
noncomputable def ultramidN : ℝ := 3267 / 10000

/-- Positivity of the Cross-WLF viscosity for BASF Ultramid B3EG6 at `T = 565` K. -/
theorem ultramid_crossWlfViscosity_pos :
    0 < crossWlfViscosity ultramidD ultramidA1 ultramidA2 ultramidTstar
      ultramidTauStar ultramidGammaDot ultramidN 565 :=
  crossWlfViscosity_pos (by dsimp [ultramidD]; norm_num)
    (by dsimp [ultramidGammaDot]; norm_num) (by dsimp [ultramidTauStar]; norm_num)
    ultramidA1 ultramidA2 ultramidTstar ultramidN 565

/-- Physical admissibility, unit-interval fractional anisotropy, and slender shape-factor witness
at the reference channel point `(2, 1/10)`, `w = 5`, `h = 2`, `P = 10`, `CI = 1/100`,
`tEnd = 300`, `T = 565`, `L_f = 38/100`, `D_f = 15/1000`. -/
theorem table3_moldingFteOrientation_admissible :
    IsOrientationTensor
      (moldingFteOrientation 10 10 2 5 ultramidD ultramidA1 ultramidA2 ultramidTstar
        ultramidTauStar ultramidGammaDot ultramidN (15 / 1000) id (1 / 100) 2 (1 / 10) 300
        (565, 38 / 100)) ∧
    moldingFteResponse 10 10 2 5 ultramidD ultramidA1 ultramidA2 ultramidTstar
      ultramidTauStar ultramidGammaDot ultramidN (15 / 1000) id (1 / 100) 2 (1 / 10) 300
      (565, 38 / 100) ∈ Icc (0 : ℝ) 1 ∧
    moldingShapeFactor (15 / 1000) id (38 / 100) ∈ Ioo (0 : ℝ) 1 :=
  ⟨isOrientationTensor_moldingFteOrientation _ _ _ _ _ _ _ _ _ _ _ _ id
      (by norm_num) (by norm_num) _ _ _,
    moldingFteResponse_mem_Icc _ _ _ _ _ _ _ _ _ _ _ _ id (by norm_num) (by norm_num) _ _ _,
    moldingShapeFactor_mem_Ioo_zero_one id (by norm_num)⟩

/-- Concrete strictly anisotropic orientation tensor witness `diag(3/5, 3/10, 1/10) ∈ S_+`
satisfying `0 < F(A) < 1`, strictly separating interior states from isotropic `0` and
unidirectional `1`. -/
theorem strictlyAnisotropic_orientation_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3 / 5, 3 / 10, 1 / 10]
    IsOrientationTensor A ∧ 0 < fractionalAnisotropy A ∧ fractionalAnisotropy A < 1 := by
  intro A
  have hsym : A.IsSymm := Matrix.isSymm_diagonal _
  have hpsd : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v ↦ by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring_nf; positivity
  have htr : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_three]; norm_num
  have horient : IsOrientationTensor A := (isOrientationTensor_iff A).mpr ⟨hsym, hpsd, htr⟩
  have hne : A ≠ isotropicTensor := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, isotropicTensor_apply] at h00; norm_num at h00
  have hmem := fractionalAnisotropy_mem_Icc horient
  have htr2 : (A * A).trace = 23 / 50 := by
    simp [A, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  exact ⟨horient, lt_of_le_of_ne hmem.1 (Ne.symm (mt (fractionalAnisotropy_eq_zero_iff horient).mp
    hne)), (sq_lt_sq₀ hmem.1 zero_le_one).mp
    (by rw [fractionalAnisotropy_sq hsym htr, htr2]; norm_num)⟩

/-! ### Joint Statistical, Global UQ, and Partial-Evaluation Non-Vacuity Witness -/

/-- Measure-preserving equivalence between `(Fin 1 → ℝ) × (Fin 1 → ℝ)` and `Fin 2 → ℝ`. -/
noncomputable def prodToFin2 : (Fin 1 → ℝ) × (Fin 1 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  ((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm

@[simp] theorem prodToFin2_symm_fst (z : Fin 2 → ℝ) : (prodToFin2.symm z).1 0 = z 0 := by rfl
@[simp] theorem prodToFin2_symm_snd (z : Fin 2 → ℝ) : (prodToFin2.symm z).2 0 = z 1 := by rfl

private lemma unitInterval_eq_uniformMeasure :
    (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma isProb_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  rw [unitInterval_eq_uniformMeasure]; infer_instance

private lemma measurePreserving_prodToFin2 :
    MeasurePreserving prodToFin2 ((unitCubeMeasure 1).prod (unitCubeMeasure 1))
      (unitCubeMeasure 2) := by
  have := isProb_unitInterval
  rw [unitCubeMeasure_def, unitCubeMeasure_def]
  exact (measurePreserving_piFinTwo
    (fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).symm.comp
    ((measurePreserving_funUnique ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      (Fin 1)).prod (measurePreserving_funUnique _ (Fin 1)))

/-- Non-constant bounded 2D response surface `Q : (Fin 1 → ℝ) × (Fin 1 → ℝ) → [0, 1]`. -/
noncomputable def witnessQ (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  1 / 4 + 1 / 2 * (projIcc 0 1 zero_le_one (p.1 0) : ℝ) +
    1 / 1000 * (projIcc 0 1 zero_le_one (p.2 0) : ℝ) ^ 2
theorem witnessQ_def : witnessQ = fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ 1 / 4 +
    1 / 2 * (projIcc 0 1 zero_le_one (p.1 0) : ℝ) +
    1 / 1000 * (projIcc 0 1 zero_le_one (p.2 0) : ℝ) ^ 2 := by rfl
@[simp] theorem witnessQ_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : witnessQ p = 1 / 4 +
    1 / 2 * (projIcc 0 1 zero_le_one (p.1 0) : ℝ) +
    1 / 1000 * (projIcc 0 1 zero_le_one (p.2 0) : ℝ) ^ 2 := by rfl

/-- Tensorized orthonormal shifted Legendre basis transported to `(Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
noncomputable def witnessBasis (lam : Fin 2 → ℕ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  tensorLegendreBasis lam (prodToFin2 p)
theorem witnessBasis_def (lam : Fin 2 → ℕ) :
    witnessBasis lam = fun p ↦ tensorLegendreBasis lam (prodToFin2 p) := by rfl
@[simp] theorem witnessBasis_apply (lam : Fin 2 → ℕ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    witnessBasis lam p = tensorLegendreBasis lam (prodToFin2 p) := by rfl

/-- Degree-1 multi-index set for the witness polynomial surrogate. -/
def witnessIndexSet : Finset (Fin 2 → ℕ) := {![0, 0], ![1, 0], ![0, 1]}
theorem witnessIndexSet_def :
    witnessIndexSet = ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) := by rfl

/-- Orthonormal Legendre coefficients for the degree-1 witness surrogate. -/
noncomputable def witnessCoeffs (lam : Fin 2 → ℕ) : ℝ :=
  if lam = ![0, 0] then 1501 / 3000 else if lam = ![1, 0] then 1 / (4 * Real.sqrt 3) else 0
theorem witnessCoeffs_def : witnessCoeffs = fun lam : Fin 2 → ℕ ↦
    if lam = ![0, 0] then 1501 / 3000 else
      if lam = ![1, 0] then 1 / (4 * Real.sqrt 3) else 0 := by rfl
@[simp] theorem witnessCoeffs_apply (lam : Fin 2 → ℕ) : witnessCoeffs lam =
    if lam = ![0, 0] then 1501 / 3000 else
      if lam = ![1, 0] then 1 / (4 * Real.sqrt 3) else 0 := by rfl

/-- Degree-1 orthonormal Legendre surrogate `Qhat` on `(Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
noncomputable def witnessQhat (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  orthoSurrogateEval witnessIndexSet witnessBasis witnessCoeffs p
theorem witnessQhat_def :
    witnessQhat = orthoSurrogateEval witnessIndexSet witnessBasis witnessCoeffs := by rfl
@[simp] theorem witnessQhat_apply (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    witnessQhat p = orthoSurrogateEval witnessIndexSet witnessBasis witnessCoeffs p := by rfl

/-- Uniform conditional density of `witnessQ (·, x)` under `unitCubeMeasure 1`. -/
noncomputable def witnessCondDensity (x : Fin 1 → ℝ) (t : ℝ) : ℝ :=
  if 1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 < t ∧
      t ≤ 3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 then 2 else 0
theorem witnessCondDensity_def : witnessCondDensity = fun (x : Fin 1 → ℝ) (t : ℝ) ↦
    if 1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 < t ∧
        t ≤ 3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 then 2 else 0 := by
  rfl
@[simp] theorem witnessCondDensity_apply (x : Fin 1 → ℝ) (t : ℝ) :
    witnessCondDensity x t =
      if 1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 < t ∧
          t ≤ 3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 then 2 else 0 := by
  rfl

/-- Marginal density `f_Q(t) = ∫ f_{Q(·, x)}(t) dμ_x` of `witnessQ` on `unitCubeMeasure`. -/
noncomputable def witnessMargDensity (t : ℝ) : ℝ :=
  ∫ x, witnessCondDensity x t ∂unitCubeMeasure 1
theorem witnessMargDensity_def : witnessMargDensity = fun t : ℝ ↦
    ∫ x, witnessCondDensity x t ∂unitCubeMeasure 1 := by rfl
@[simp] theorem witnessMargDensity_apply (t : ℝ) :
    witnessMargDensity t = ∫ x, witnessCondDensity x t ∂unitCubeMeasure 1 := by rfl

private lemma shiftedLegendreOrthonormal_one_eq (t : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 1 t = Real.sqrt 3 * (2 * t - 1) := by
  simp only [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one,
    Polynomial.eval_X, Nat.cast_one]; norm_num

private lemma shiftedLegendreOrthonormal_two_eq (t : ℝ) :
    Polynomial.shiftedLegendreOrthonormal 2 t = Real.sqrt 5 * (6 * t ^ 2 - 6 * t + 1) := by
  simp only [Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_ofNat]; norm_num; ring

private lemma witnessQhat_eq (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    witnessQhat p = 1 / 4 + 1 / 3000 + 1 / 2 * p.1 0 := by
  rw [witnessQhat_apply, orthoSurrogateEval_apply, witnessIndexSet_def]
  have h01 : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
  have h02 : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
  have h12 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp only [witnessCoeffs_apply, ↓reduceIte, h01.symm, h02.symm, h12.symm, zero_mul, add_zero,
    witnessBasis_apply, tensorLegendreBasis_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.shiftedLegendreOrthonormal_zero,
    shiftedLegendreOrthonormal_one_eq]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  change (1501 / 3000 : ℝ) * (1 * 1) +
    1 / (4 * Real.sqrt 3) * (Real.sqrt 3 * (2 * p.1 0 - 1) * 1) = _
  field_simp [h3]; ring

private lemma witnessShift_mem_Icc (x : Fin 1 → ℝ) :
    1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 ∈ Icc (0 : ℝ) (1 / 1000) := by
  have hx := (projIcc 0 1 zero_le_one (x 0)).2
  exact ⟨by positivity, by nlinarith [hx.1, hx.2]⟩

private lemma witnessQ_mem_Icc (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : witnessQ p ∈ Icc (0 : ℝ) 1 := by
  have h1 := (projIcc 0 1 zero_le_one (p.1 0)).2
  have hs := witnessShift_mem_Icc p.2
  rw [witnessQ_apply]; exact ⟨by linarith [h1.1, hs.1], by linarith [h1.2, hs.2]⟩

private lemma measurable_projCoord :
    Measurable fun x : Fin 1 → ℝ ↦ (projIcc 0 1 zero_le_one (x 0) : ℝ) :=
  continuous_subtype_val.measurable.comp (continuous_projIcc.measurable.comp
    (continuous_apply 0).measurable)

private lemma measurable_witnessQ : Measurable witnessQ := by
  rw [witnessQ_def]
  exact (measurable_const.add (measurable_const.mul (measurable_projCoord.comp
    measurable_fst))).add (measurable_const.mul ((measurable_projCoord.comp
    measurable_snd).pow_const 2))

private lemma measurable_witnessQhat : Measurable witnessQhat := by
  rw [show witnessQhat = fun p ↦ 1 / 4 + 1 / 3000 + 1 / 2 * p.1 0 from funext witnessQhat_eq]
  exact measurable_const.add (measurable_const.mul ((continuous_apply 0).measurable.comp
    (measurable_fst (α := Fin 1 → ℝ) (β := Fin 1 → ℝ))))

private lemma ae_mem_Icc_unitCube {d : ℕ} (i : Fin d) :
    ∀ᵐ w : Fin d → ℝ ∂unitCubeMeasure d, w i ∈ Icc (0 : ℝ) 1 := by
  have := isProb_unitInterval; rw [unitCubeMeasure_def]
  exact (measurePreserving_eval _ i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

private lemma ae_mem_Icc_complCube {d : ℕ} (I : Finset (Fin d)) (j : {i : Fin d // i ∉ I}) :
    ∀ᵐ y : {i : Fin d // i ∉ I} → ℝ ∂complCubeMeasure d I, y j ∈ Icc (0 : ℝ) 1 := by
  have := isProb_unitInterval; rw [complCubeMeasure_def]
  exact (measurePreserving_eval _ j).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

private lemma map_unitCube1_coord :
    (unitCubeMeasure 1).map (fun w : Fin 1 → ℝ ↦ w 0) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have := isProb_unitInterval; rw [unitCubeMeasure_def, ← unitInterval_eq_uniformMeasure]
  exact (measurePreserving_eval
    (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Icc 0 1)) 0).map_eq

private lemma witnessCondDensity_eq_uniformPDFReal (x : Fin 1 → ℝ) (t : ℝ) :
    witnessCondDensity x t = TauCeti.Probability.uniformPDFReal
      (1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2)
      (3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2) t := by
  rw [witnessCondDensity_apply]
  by_cases ht : 1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 < t ∧
      t ≤ 3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, TauCeti.Probability.uniformPDFReal_of_mem ht]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, TauCeti.Probability.uniformPDFReal_of_notMem ht]

private lemma map_witnessQ_slice_unif (x : Fin 1 → ℝ) :
    (unitCubeMeasure 1).map (fun w ↦ witnessQ (w, x)) =
      TauCeti.Probability.uniformMeasure
        (1 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2)
        (3 / 4 + 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2) := by
  let s : ℝ := 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2
  have hae : (fun w : Fin 1 → ℝ ↦ witnessQ (w, x)) =ᵐ[unitCubeMeasure 1]
      fun w ↦ (1 / 4 + s) + 1 / 2 * w 0 := by
    filter_upwards [ae_mem_Icc_unitCube (d := 1) 0] with w hw
    rw [witnessQ_apply, projIcc_of_mem zero_le_one hw]; dsimp only [s]; ring
  have heq : (fun w : Fin 1 → ℝ ↦ (1 / 4 + s) + 1 / 2 * w 0) =
      (fun u : ℝ ↦ (1 / 4 + s) + ((3 / 4 + s) - (1 / 4 + s)) * u) ∘
        fun w : Fin 1 → ℝ ↦ w 0 := by ext w; dsimp only [Function.comp_apply]; ring
  rw [Measure.map_congr hae, heq, ← Measure.map_map (by fun_prop) (continuous_apply 0).measurable,
    map_unitCube1_coord,
    TauCeti.Probability.map_uniformMeasure_affine (by dsimp only [s]; linarith)]

private lemma map_witnessQ_slice (x : Fin 1 → ℝ) :
    (unitCubeMeasure 1).map (fun w ↦ witnessQ (w, x)) =
      volume.withDensity fun t ↦ ENNReal.ofReal (witnessCondDensity x t) := by
  rw [map_witnessQ_slice_unif x, TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1; ext t
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
    witnessCondDensity_eq_uniformPDFReal]

private lemma map_witnessQhat_slice (x : Fin 1 → ℝ) :
    (unitCubeMeasure 1).map (fun w ↦ witnessQhat (w, x)) =
      TauCeti.Probability.uniformMeasure (1 / 4 + 1 / 3000) (3 / 4 + 1 / 3000) := by
  have heq : (fun w : Fin 1 → ℝ ↦ witnessQhat (w, x)) =
      (fun u : ℝ ↦ (1 / 4 + 1 / 3000) + ((3 / 4 + 1 / 3000) - (1 / 4 + 1 / 3000)) * u) ∘
        fun w : Fin 1 → ℝ ↦ w 0 := by ext w; rw [Function.comp_apply, witnessQhat_eq]; ring
  rw [heq, ← Measure.map_map (by fun_prop) (continuous_apply 0).measurable, map_unitCube1_coord,
    TauCeti.Probability.map_uniformMeasure_affine (by norm_num)]

private lemma quantile_uniformMeasure {a b p : ℝ} (hab : a < b) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure a b).quantile p = a + (b - a) * p := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hc : ∀ z ∈ Ioo a b, cdf (TauCeti.Probability.uniformMeasure a b) z = (z - a) / (b - a) :=
    fun z hz ↦ by simp [TauCeti.Probability.cdf_uniformMeasure hab,
      not_le.mpr hz.1, not_le.mpr hz.2]
  set q := a + (b - a) * p
  have hq : q ∈ Ioo a b := ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
  have hcdf : cdf (TauCeti.Probability.uniformMeasure a b) q = p := by
    rw [hc q hq]; dsimp only [q]; field_simp [hsub.ne']; ring
  refine le_antisymm ((Measure.quantile_le_iff _ hp.1 hp.2).mpr hcdf.ge) (not_lt.mp fun hlt ↦ ?_)
  let y := (max a ((TauCeti.Probability.uniformMeasure a b).quantile p) + q) / 2
  have hle := le_max_left a ((TauCeti.Probability.uniformMeasure a b).quantile p)
  have hre := le_max_right a ((TauCeti.Probability.uniformMeasure a b).quantile p)
  have hml := max_lt hq.1 hlt
  have hy_mem : y ∈ Ioo a b := by
    dsimp only [y]; exact ⟨by linarith [hle, hq.1], by linarith [hml, hq.2]⟩
  have hcdf_lt : cdf (TauCeti.Probability.uniformMeasure a b) y < p := by
    rw [hc y hy_mem, div_lt_iff₀ hsub]; dsimp only [y]; dsimp only [q] at hml; linarith
  exact absurd ((Measure.lt_quantile_iff _ hp.1 hp.2).mpr hcdf_lt)
    (not_lt_of_gt (by dsimp only [y]; linarith [hre]))

private lemma measurable_witnessCondDensity :
    Measurable fun q : (Fin 1 → ℝ) × ℝ ↦ witnessCondDensity q.1 q.2 := by
  simp_rw [witnessCondDensity_apply]
  have hs : Measurable fun x : Fin 1 → ℝ ↦
      (1 / 1000 : ℝ) * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2 :=
    measurable_const.mul (measurable_projCoord.pow_const 2)
  exact measurable_const.ite ((measurableSet_lt (measurable_const.add (hs.comp measurable_fst))
    measurable_snd).inter (measurableSet_le measurable_snd
    (measurable_const.add (hs.comp measurable_fst)))) measurable_const

private lemma witnessCondDensity_bounds (x : Fin 1 → ℝ) (t : ℝ) :
    0 ≤ witnessCondDensity x t ∧ witnessCondDensity x t ≤ 2 := by
  rw [witnessCondDensity_apply]; split_ifs <;> norm_num

private lemma integrable_witnessCondDensity (t : ℝ) :
    Integrable (fun x ↦ witnessCondDensity x t) (unitCubeMeasure 1) :=
  Integrable.of_bound (measurable_witnessCondDensity.comp
    (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable 2
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (witnessCondDensity_bounds x t).1]
      exact (witnessCondDensity_bounds x t).2)

private lemma map_witnessQ_prod :
    ((unitCubeMeasure 1).prod (unitCubeMeasure 1)).map witnessQ =
      volume.withDensity fun t ↦ ENNReal.ofReal (witnessMargDensity t) := by
  ext s hs
  rw [Measure.map_apply measurable_witnessQ hs, Measure.prod_apply_symm (measurable_witnessQ hs),
    withDensity_apply _ hs]
  have hslice : ∀ x : Fin 1 → ℝ, (unitCubeMeasure 1)
      ((fun w : Fin 1 → ℝ ↦ (w, x)) ⁻¹' (witnessQ ⁻¹' s)) =
        ∫⁻ t in s, ENNReal.ofReal (witnessCondDensity x t) ∂volume := fun x ↦ by
    have hm_x : Measurable fun w : Fin 1 → ℝ ↦ witnessQ (w, x) :=
      measurable_witnessQ.comp (measurable_id.prodMk measurable_const)
    rw [show (fun w : Fin 1 → ℝ ↦ (w, x)) ⁻¹' (witnessQ ⁻¹' s) =
        (fun w ↦ witnessQ (w, x)) ⁻¹' s from rfl, ← Measure.map_apply hm_x hs,
      map_witnessQ_slice x, withDensity_apply _ hs]
  simp_rw [hslice]
  rw [lintegral_lintegral_swap (f := fun x t ↦ ENNReal.ofReal (witnessCondDensity x t))
    (ENNReal.measurable_ofReal.comp measurable_witnessCondDensity).aemeasurable]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  rw [witnessMargDensity_apply, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_witnessCondDensity t)
    (Eventually.of_forall fun x ↦ (witnessCondDensity_bounds x t).1)]

private lemma witnessMargDensity_props :
    Integrable witnessMargDensity volume ∧ (∀ t, 0 ≤ witnessMargDensity t) ∧
    (∀ t, witnessMargDensity t ≤ 2) ∧
    (∀ t ∈ Icc (252 / 1000 : ℝ) (750 / 1000), witnessMargDensity t = 2) := by
  have hnn : ∀ t, 0 ≤ witnessMargDensity t := fun t ↦
    integral_nonneg fun x ↦ (witnessCondDensity_bounds x t).1
  have hle : ∀ t, witnessMargDensity t ≤ 2 := fun t ↦
    (integral_mono (integrable_witnessCondDensity t) (integrable_const 2) fun x ↦
      (witnessCondDensity_bounds x t).2).trans_eq (by simp)
  have hmid : ∀ t ∈ Icc (252 / 1000 : ℝ) (750 / 1000), witnessMargDensity t = 2 := fun t ht ↦ by
    have heq : (fun x : Fin 1 → ℝ ↦ witnessCondDensity x t) = fun _ ↦ 2 := by
      ext x; have hsb := witnessShift_mem_Icc x
      rw [witnessCondDensity_apply]
      exact ite_eq_left_iff.mpr fun h ↦
        absurd ⟨by linarith [ht.1, hsb.2], by linarith [ht.2, hsb.1]⟩ h
    rw [witnessMargDensity_apply, heq, integral_const]; simp
  have hm : StronglyMeasurable witnessMargDensity :=
    StronglyMeasurable.integral_prod_right (f := fun t x ↦ witnessCondDensity x t)
      (measurable_witnessCondDensity.comp measurable_swap).stronglyMeasurable
  exact ⟨TauCeti.Probability.integrable_of_eq_withDensity map_witnessQ_prod hm.aemeasurable
    (Eventually.of_forall hnn), hnn, hle, hmid⟩

private lemma rvCdf_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (a b : ℝ) (himp : ∀ᵐ ω ∂μ, X ω ≤ a → Y ω ≤ b) : rvCdf X μ a ≤ rvCdf Y μ b := by
  have hint (Z : Ω → ℝ) (hZ : Measurable Z) (r : ℝ) :
      Integrable (fun ω ↦ (Iic r).indicator (1 : ℝ → ℝ) (Z ω)) μ :=
    Integrable.of_bound ((measurable_const.indicator measurableSet_Iic).comp
      hZ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by by_cases h : Z ω ≤ r <;> simp [h])
  rw [rvCdf_eq_integral_indicator hX.aemeasurable, rvCdf_eq_integral_indicator hY.aemeasurable]
  refine integral_mono_ae (hint X hX a) (hint Y hY b) ?_
  filter_upwards [himp] with ω hω
  by_cases h : X ω ≤ a
  · rw [indicator_of_mem (mem_Iic.mpr h), indicator_of_mem (mem_Iic.mpr (hω h))]; exact le_rfl
  · rw [indicator_of_notMem (mt mem_Iic.mp h)]; exact indicator_nonneg (fun _ _ ↦ by norm_num) _

/-- Unified intended-domain non-vacuity witness demonstrating that all hypotheses (and resulting
conclusions) of the local UQ pipeline, the repaired global UQ pipeline, and the finite-polynomial
partial evaluation bound hold simultaneously on a single non-degenerate 2D response surface
`(witnessQ, witnessQhat)` over `unitCubeMeasure` at `p = 99 / 100` with `c = 2`, `M = 2`. -/
theorem joint_uq_nonvacuity_witness :
    let μ_ω := unitCubeMeasure 1
    let μ_x := unitCubeMeasure 1
    let μ := μ_ω.prod μ_x
    let p : ℝ := 99 / 100
    let c : ℝ := 2
    let M : ℝ := 2
    let ε : ℝ := 1 / 1000
    let I : Finset (Fin 2) := {1}
    let xI : {i : Fin 2 // i ∈ I} → ℝ := fun _ ↦ 1 / 2
    let Λdiff : Finset (Fin 2 → ℕ) := {![0, 1], ![0, 2]}
    let cDiff : (Fin 2 → ℕ) → ℝ := fun lam ↦
      if lam = ![0, 1] then 1 / (2000 * Real.sqrt 3)
      else if lam = ![0, 2] then 1 / (6000 * Real.sqrt 5) else 0
    (∀ wp, witnessQ wp ∈ Icc (0 : ℝ) 1) ∧ witnessQ ≠ witnessQhat ∧ p ∈ Ioo (0 : ℝ) 1 ∧
    0 < stdDev witnessQ μ ∧ 0 < stdDev witnessQhat μ ∧
    0 < l2Norm (witnessQ - witnessQhat) μ ∧ l2Norm (witnessQ - witnessQhat) μ ≤ ε ∧
    (∫ wp, witnessQhat wp ∂μ = witnessCoeffs ![0, 0] ∧
      variance witnessQhat μ = ∑ lam ∈ witnessIndexSet.erase ![0, 0], (witnessCoeffs lam) ^ 2) ∧
    |∫ wp, witnessQ wp ∂μ - witnessCoeffs ![0, 0]| ≤ ε ∧
    |stdDev witnessQ μ -
      Real.sqrt (∑ lam ∈ witnessIndexSet.erase ![0, 0], (witnessCoeffs lam) ^ 2)| ≤ ε ∧
    cdfSupDist witnessQ witnessQhat μ ≤ 3 * (densityMax (μ.map witnessQ) * ε) ^ (2 / 3 : ℝ) ∧
    (∃ qv ∈ uIcc (rvQuantile witnessQ μ p) (rvQuantile witnessQhat μ p),
      |rvQuantile witnessQ μ p - rvQuantile witnessQhat μ p| ≤
        3 * (witnessMargDensity qv)⁻¹ * (densityMax (μ.map witnessQ) * ε) ^ (2 / 3 : ℝ)) ∧
    l2Norm (paramMean witnessQ μ_ω - paramMean witnessQhat μ_ω) μ_x ≤ ε ∧
    l2Norm (paramStdDev witnessQ μ_ω - paramStdDev witnessQhat μ_ω) μ_x ≤ ε ∧
    sSup (range fun z : ℝ ↦
      (l2Norm (paramCdf witnessQ μ_ω z - paramCdf witnessQhat μ_ω z) μ_x) ^ 2) ≤
      27 * (densityMax (μ.map witnessQ) * ε) ^ (2 / 3 : ℝ) ∧
    l2Norm (paramQuantile witnessQ μ_ω p - paramQuantile witnessQhat μ_ω p) μ_x ≤
      3 * c⁻¹ * (M * ε) ^ (2 / 3 : ℝ) ∧
    ((l2Norm (partialEval I (fun z ↦ witnessQ (prodToFin2.symm z) -
        witnessQhat (prodToFin2.symm z)) xI) (complCubeMeasure 2 I)) ^ 2 <
      partialEvalC1 I xI * (partialEvalC2Fin I Λdiff cDiff +
        (l2Norm (fun z ↦ witnessQ (prodToFin2.symm z) -
          witnessQhat (prodToFin2.symm z)) (unitCubeMeasure 2)) ^ 2)) := by
  intro μ_ω μ_x μ p c M ε I xI Λdiff cDiff
  have hQ_mem : MemLp witnessQ 2 μ := memLp_of_mem_Icc measurable_witnessQ witnessQ_mem_Icc
  have hQhat_mem : MemLp witnessQhat 2 μ := MemLp.of_bound
    measurable_witnessQhat.aestronglyMeasurable 1 (by
      filter_upwards [measurePreserving_prodToFin2.quasiMeasurePreserving.ae
        (ae_mem_Icc_unitCube (d := 2) 0)] with wp hw
      change wp.1 0 ∈ Icc (0 : ℝ) 1 at hw
      rw [witnessQhat_eq, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hcube_mem (lam : Fin 2 → ℕ) : MemLp (tensorLegendreBasis lam) 2 (unitCubeMeasure 2) := by
    have hcont : Continuous (tensorLegendreBasis lam) := by
      rw [tensorLegendreBasis_def]
      exact continuous_finsetProd Finset.univ fun i _ ↦
        (Polynomial.continuous_shiftedLegendreOrthonormal (lam i)).comp (continuous_apply i)
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (∏ i : Fin 2, Real.sqrt (2 * (lam i : ℝ) + 1)) ?_
    filter_upwards [ae_mem_Icc_unitCube (d := 2) 0, ae_mem_Icc_unitCube (d := 2) 1] with z h0 h1
    rw [tensorLegendreBasis_apply, Real.norm_eq_abs, Finset.abs_prod, Fin.prod_univ_two,
      Fin.prod_univ_two]
    exact mul_le_mul (Polynomial.abs_shiftedLegendreOrthonormal_le _ h0)
      (Polynomial.abs_shiftedLegendreOrthonormal_le _ h1) (abs_nonneg _) (by positivity)
  have hB : ∀ lam, MemLp (witnessBasis lam) 2 μ := fun lam ↦ by
    rw [witnessBasis_def]
    exact (hcube_mem lam).comp_measurePreserving measurePreserving_prodToFin2
  have hortho : ∀ lam xi, ∫ wp, witnessBasis lam wp * witnessBasis xi wp ∂μ =
      if lam = xi then 1 else 0 := fun lam xi ↦ by
    simp only [witnessBasis_apply]
    rw [measurePreserving_prodToFin2.integral_comp'
      (fun z ↦ tensorLegendreBasis lam z * tensorLegendreBasis xi z)]
    exact integral_tensorLegendreBasis_mul lam xi
  have hB₀ : ∀ᵐ wp ∂μ, witnessBasis ![0, 0] wp = 1 := Eventually.of_forall fun wp ↦ by
    simp [witnessBasis_apply, tensorLegendreBasis_apply,
      Polynomial.shiftedLegendreOrthonormal_zero]
  have hdiff_alg : ∀ z : Fin 2 → ℝ, z 0 ∈ Icc (0 : ℝ) 1 → z 1 ∈ Icc (0 : ℝ) 1 →
      witnessQ (prodToFin2.symm z) - witnessQhat (prodToFin2.symm z) =
        orthoSurrogateEval Λdiff tensorLegendreBasis cDiff z := fun z h0 h1 ↦ by
    rw [witnessQ_apply, witnessQhat_eq, prodToFin2_symm_fst, prodToFin2_symm_snd,
      projIcc_of_mem zero_le_one h0, projIcc_of_mem zero_le_one h1, orthoSurrogateEval_apply]
    have hne12 : (![0, 1] : Fin 2 → ℕ) ≠ ![0, 2] := by decide
    rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    simp only [cDiff, ↓reduceIte, hne12.symm, tensorLegendreBasis_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.shiftedLegendreOrthonormal_zero,
      shiftedLegendreOrthonormal_one_eq, shiftedLegendreOrthonormal_two_eq, one_mul]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h3, h5]; ring
  have hae_z2 : ∀ᵐ z ∂unitCubeMeasure 2, z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 :=
    (ae_mem_Icc_unitCube (d := 2) 0).and (ae_mem_Icc_unitCube (d := 2) 1)
  have hae_wp : ∀ᵐ wp ∂μ, wp.1 0 ∈ Icc (0 : ℝ) 1 ∧ wp.2 0 ∈ Icc (0 : ℝ) 1 :=
    measurePreserving_prodToFin2.quasiMeasurePreserving.ae hae_z2
  have hae_full : (fun z ↦ witnessQ (prodToFin2.symm z) - witnessQhat (prodToFin2.symm z)) =ᵐ[
      unitCubeMeasure 2] orthoSurrogateEval Λdiff tensorLegendreBasis cDiff := by
    filter_upwards [hae_z2] with z hz; exact hdiff_alg z hz.1 hz.2
  have hae_diff_wp : (witnessQ - witnessQhat) =ᵐ[μ]
      orthoSurrogateEval Λdiff witnessBasis cDiff := by
    filter_upwards [hae_wp] with wp hwp
    simpa [Pi.sub_apply, orthoSurrogateEval_apply, witnessBasis_apply] using
      hdiff_alg (prodToFin2 wp) hwp.1 hwp.2
  have hnorm_sq : (l2Norm (witnessQ - witnessQhat) μ) ^ 2 =
      (1 / (2000 * Real.sqrt 3)) ^ 2 + (1 / (6000 * Real.sqrt 5)) ^ 2 := by
    rw [show l2Norm (witnessQ - witnessQhat) μ =
        l2Norm (orthoSurrogateEval Λdiff witnessBasis cDiff) μ
      by rw [l2Norm_apply, l2Norm_apply, eLpNorm_congr_ae hae_diff_wp],
      l2Norm_orthoSurrogateEval_sq (fun lam _ ↦ hB lam) (fun lam _ xi _ ↦ hortho lam xi)]
    have hne12 : (![0, 1] : Fin 2 → ℕ) ≠ ![0, 2] := by decide
    rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]; simp [cDiff, hne12.symm]
  have hnorm_pos : 0 < l2Norm (witnessQ - witnessQhat) μ :=
    lt_of_le_of_ne (l2Norm_nonneg _ _) fun h ↦ by
      have hsq : 0 < (l2Norm (witnessQ - witnessQhat) μ) ^ 2 := by rw [hnorm_sq]; positivity
      rw [← h] at hsq; norm_num at hsq
  have hnorm_le : l2Norm (witnessQ - witnessQhat) μ ≤ ε := by
    have hsq_le : (l2Norm (witnessQ - witnessQhat) μ) ^ 2 ≤ ε ^ 2 := by
      rw [hnorm_sq, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]; dsimp only [ε]; norm_num
    nlinarith [l2Norm_nonneg (witnessQ - witnessQhat) μ, show (0 : ℝ) ≤ ε by norm_num]
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmap_prod := map_witnessQ_prod
  obtain ⟨hwm_int, hwm_nn, hwm_le, hwm_mid⟩ := witnessMargDensity_props
  have hfin : densityEssSup (μ.map witnessQ) ≠ ⊤ := by
    rw [hmap_prod]
    exact (lt_of_le_of_lt (densityEssSup_withDensity_ofReal_le (Eventually.of_forall hwm_le))
      ENNReal.ofReal_lt_top).ne
  have hm_fst : Measurable fun wp : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ wp.1 0 :=
    (continuous_apply 0).measurable.comp (measurable_fst (α := Fin 1 → ℝ) (β := Fin 1 → ℝ))
  have hcoord_cdf : ∀ r ∈ Ioo (0 : ℝ) 1, rvCdf (fun wp : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ wp.1 0) μ r =
      r := fun r hr ↦ by
    have heq : (fun wp : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ wp.1 0) =
        (fun w : Fin 1 → ℝ ↦ w 0) ∘ Prod.fst := rfl
    have hm_w : Measurable fun w : Fin 1 → ℝ ↦ w 0 := (continuous_apply 0).measurable
    rw [rvCdf_apply, heq, ← Measure.map_map hm_w measurable_fst, measurePreserving_fst.map_eq,
      map_unitCube1_coord, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    simp [not_le.mpr hr.1, not_le.mpr hr.2]
  have hprobQ : IsProbabilityMeasure (μ.map witnessQ) :=
    (Measure.isProbabilityMeasure_map_iff measurable_witnessQ.aemeasurable).mpr inferInstance
  have hq_lo : 744 / 1000 < rvQuantile witnessQ μ p := by
    rw [rvQuantile_apply]; refine (Measure.lt_quantile_iff _ hp_mem.1 hp_mem.2).mpr ?_
    rw [← rvCdf_apply]
    refine (rvCdf_le_of_ae_imp measurable_witnessQ hm_fst
      (744 / 1000) (988 / 1000) ?_).trans_lt ?_
    · filter_upwards [hae_wp] with wp hwp hq
      rw [witnessQ_apply, projIcc_of_mem zero_le_one hwp.1] at hq
      linarith [(witnessShift_mem_Icc wp.2).1]
    · rw [hcoord_cdf (988 / 1000) (by norm_num)]; norm_num
  have hq_hi : rvQuantile witnessQ μ p ≤ 746 / 1000 := by
    rw [rvQuantile_apply]; refine (Measure.quantile_le_iff _ hp_mem.1 hp_mem.2).mpr ?_
    rw [← rvCdf_apply]; refine (hcoord_cdf (99 / 100) (by norm_num)).symm.le.trans
      (rvCdf_le_of_ae_imp hm_fst measurable_witnessQ (99 / 100) (746 / 1000) ?_)
    filter_upwards [hae_wp] with wp hwp hw
    rw [witnessQ_apply, projIcc_of_mem zero_le_one hwp.1]
    linarith [(witnessShift_mem_Icc wp.2).2]
  have hmap_Qhat : μ.map witnessQhat =
      TauCeti.Probability.uniformMeasure (1 / 4 + 1 / 3000) (3 / 4 + 1 / 3000) := by
    have heq : witnessQhat = (fun w : Fin 1 → ℝ ↦ witnessQhat (w, 0)) ∘ Prod.fst := by
      ext wp; simp only [Function.comp_apply, witnessQhat_eq]
    have hm_w : Measurable fun w : Fin 1 → ℝ ↦ witnessQhat (w, 0) :=
      measurable_witnessQhat.comp (measurable_id.prodMk measurable_const)
    rw [heq, ← Measure.map_map hm_w measurable_fst, measurePreserving_fst.map_eq,
      map_witnessQhat_slice]
  have hqhat_eq : rvQuantile witnessQhat μ p = 2236 / 3000 := by
    rw [rvQuantile_apply, hmap_Qhat, quantile_uniformMeasure (by norm_num) hp_mem]
    dsimp only [p]; norm_num
  have hfQ_pos : ∀ qv ∈ uIcc (rvQuantile witnessQ μ p) (rvQuantile witnessQhat μ p),
      0 < witnessMargDensity qv := fun qv hqv ↦ by
    rw [hwm_mid qv (uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by rw [hqhat_eq]; norm_num, by rw [hqhat_eq]; norm_num⟩ hqv)]; norm_num
  have hloc := localSurrogateUQ_reliability (by simp [witnessIndexSet_def])
    (fun lam _ ↦ hB lam) (fun lam _ xi _ ↦ hortho lam xi) hB₀ witnessCoeffs hQ_mem (ε := ε)
    (by rw [← witnessQhat_def]; exact hnorm_le) hp_mem hmap_prod hwm_int hwm_nn hfin hfQ_pos
  have hsum_eq : ∑ lam ∈ witnessIndexSet.erase ![0, 0], (witnessCoeffs lam) ^ 2 = 1 / 48 := by
    have h01 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
    have h00a : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
    have h00b : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
    rw [witnessIndexSet_def, Finset.erase_insert (by simp [h00a, h00b]),
      Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    simp only [witnessCoeffs_apply, h00a.symm, h00b.symm, ↓reduceIte]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hstdQ_pos : 0 < stdDev witnessQ μ := by
    have hlo : (1 / 10 : ℝ) < Real.sqrt (1 / 48) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have herr := hloc.2.2.1; rw [hsum_eq] at herr; dsimp only [ε] at herr
    linarith [(abs_le.mp herr).1]
  have hstdQhat_pos : 0 < stdDev witnessQhat μ := by
    rw [witnessQhat_def, stdDev_orthoSurrogateEval (fun lam _ ↦ hB lam)
      (fun lam _ xi _ ↦ hortho lam xi) (by simp [witnessIndexSet_def]) hB₀ witnessCoeffs,
      hsum_eq, Real.sqrt_pos]; norm_num
  have hac : μ.map witnessQ ≪ volume := by
    rw [hmap_prod]; exact withDensity_absolutelyContinuous volume _
  have hfQx_int : ∀ x : Fin 1 → ℝ, Integrable (witnessCondDensity x) volume := fun x ↦
    TauCeti.Probability.integrable_of_eq_withDensity (map_witnessQ_slice x)
      (measurable_witnessCondDensity.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Eventually.of_forall fun t ↦ (witnessCondDensity_bounds x t).1)
  have hfQx_ge : ∀ x : Fin 1 → ℝ, ∀ qv ∈ uIcc (paramQuantile witnessQ μ_ω p x)
      (paramQuantile witnessQhat μ_ω p x), c ≤ witnessCondDensity x qv := fun x qv hqv ↦ by
    let s : ℝ := 1 / 1000 * (projIcc 0 1 zero_le_one (x 0) : ℝ) ^ 2
    have hsb : s ∈ Icc (0 : ℝ) (1 / 1000) := witnessShift_mem_Icc x
    have hqx : paramQuantile witnessQ μ_ω p x = 745 / 1000 + s := by
      rw [paramQuantile_apply, rvQuantile_apply, map_witnessQ_slice_unif x,
        quantile_uniformMeasure (by linarith) hp_mem]; dsimp only [p]; ring
    have hqhx : paramQuantile witnessQhat μ_ω p x = 2236 / 3000 := by
      rw [paramQuantile_apply, rvQuantile_apply, map_witnessQhat_slice x,
        quantile_uniformMeasure (by norm_num) hp_mem]; dsimp only [p]; norm_num
    have h1 : 1 / 4 + s < paramQuantile witnessQ μ_ω p x ∧
        paramQuantile witnessQ μ_ω p x ≤ 3 / 4 + s := by rw [hqx]; constructor <;> linarith
    have h2 : 1 / 4 + s < paramQuantile witnessQhat μ_ω p x ∧
        paramQuantile witnessQhat μ_ω p x ≤ 3 / 4 + s := by
      rw [hqhx]; constructor <;> linarith [hsb.1, hsb.2]
    dsimp only [c]; rw [witnessCondDensity_apply]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd
      ⟨lt_of_lt_of_le (lt_min h1.1 h2.1) hqv.1, le_trans hqv.2 (max_le h1.2 h2.2)⟩ h).ge
  have hglob := globalSurrogateUQ_reliability measurable_witnessQ measurable_witnessQhat hQ_mem
    hQhat_mem hnorm_le hac hfin hp_mem (by norm_num : (0 : ℝ) < c) (by norm_num : (0 : ℝ) ≤ M)
    witnessCondDensity map_witnessQ_slice hfQx_int (fun x t ↦ (witnessCondDensity_bounds x t).1)
    (fun x t ↦ (witnessCondDensity_bounds x t).2) hfQx_ge
  have hae_slice : partialEval I (fun z ↦ witnessQ (prodToFin2.symm z) -
        witnessQhat (prodToFin2.symm z)) xI =ᵐ[complCubeMeasure 2 I]
      partialEval I (orthoSurrogateEval Λdiff tensorLegendreBasis cDiff) xI := by
    filter_upwards [ae_mem_Icc_complCube I ⟨0, by simp [I]⟩] with y hy
    rw [partialEval_apply, partialEval_apply]; refine hdiff_alg (spliceCoords I xI y) ?_ ?_
    · rw [spliceCoords_apply_of_notMem I xI y (by simp [I])]; exact hy
    · rw [spliceCoords_apply_of_mem I xI y (by simp [I])]; dsimp only [xI]; norm_num
  have hpe := (globalSurrogateUQ_partialEval_cube (I := I) ⟨1, by simp [I]⟩ Λdiff cDiff
    ⟨![0, 1], by simp [Λdiff], by simp [cDiff]⟩
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) hae_full hae_slice).1
  refine ⟨witnessQ_mem_Icc, fun h ↦ ?_, hp_mem, hstdQ_pos, hstdQhat_pos, hnorm_pos, hnorm_le,
    ?_, hloc.2.1, hloc.2.2.1, ?_, ?_, hglob.1, hglob.2.1, hglob.2.2.1, hglob.2.2.2, hpe⟩
  · have hv := congr_fun h (fun _ ↦ 0, fun _ ↦ 1)
    rw [witnessQ_apply, witnessQhat_eq,
      projIcc_of_mem zero_le_one (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1),
      projIcc_of_mem zero_le_one (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)] at hv
    norm_num at hv
  · simpa only [← witnessQhat_def] using hloc.1
  · simpa only [← witnessQhat_def] using hloc.2.2.2.1
  · simpa only [← witnessQhat_def] using hloc.2.2.2.2

end Papers.arxiv_2412_08459
