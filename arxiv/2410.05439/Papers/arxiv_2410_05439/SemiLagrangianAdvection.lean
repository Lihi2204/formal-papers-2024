module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05439.SphereBarycentric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Semi-Lagrangian Advection on the Sphere via Barycentric Interpolation

This module formalizes Section 5 of Michael Chiwere and Grady B. Wright, *Barycentric interpolation
formulas for the sphere and the disk* (`arXiv:2410.05439`,
`paper.tex`, lines 1700–1840):

1. **Tracer transport equation**:
   Invariance of a scalar tracer field $q$ along Lagrangian characteristic curves of a tangent
   velocity field $\mathbf{u}$ on $S^2$ (`advection_constant_along_characteristic`).
2. **Algorithm 1**:
   One-step and multi-step semi-Lagrangian advection (`slaStep`, `slaIterate`,
   `slaContinuousInterpolant`) combining backward trajectory departure points with spherical
   barycentric interpolation (`SphereBarycentric.sphereBarycentricEval`), together with constant
   preservation (`slaStep_const`, `slaIterate_const`), stationary exactness
   (`slaStep_of_departure_eq_node`), linearity (`slaStep_add`, `slaStep_smul`), and BMC
   symmetry preservation (`isBMC_slaContinuousInterpolant`).
3. **Nair--Lauritzen deformational flow and bell initial conditions**:
   Deformational velocity field (`deformationalFlowLonVel`, `deformationalFlowLatVel`), half-period
   vanishing of the deformational term at $t = T / 2$ (`deformationalFlowLonVel_half_period`,
   `deformationalFlowLatVel_half_period`), time-reversal reflection symmetry
   (`deformationalFlow_time_reversal`), spherical great-circle cosine distance
   (`sphericalCosDist`, `sphericalCosDist_mem_Icc`), cosine bells initial condition
   (`cosineBellsIC`), and $C^\infty$ Gaussian bells initial condition (`gaussianBellsIC`,
   `contDiff_gaussianBellsIC`).

## Main declarations

* `Papers.arxiv_2410_05439.SemiLagrangianAdvection.advection_constant_along_characteristic`:
  constancy of tracer fields with vanishing material derivative along characteristics.
* `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaStep`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaIterate`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaContinuousInterpolant`:
  Algorithm 1.
* `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaStep_const`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaIterate_const`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.slaStep_of_departure_eq_node`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.isBMC_slaContinuousInterpolant`.
* `Papers.arxiv_2410_05439.SemiLagrangianAdvection.deformationalFlowLonVel`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.deformationalFlowLatVel`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.deformationalFlowLonVel_half_period`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.deformationalFlowLatVel_half_period`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.deformationalFlow_time_reversal`.
* `Papers.arxiv_2410_05439.SemiLagrangianAdvection.sphericalCosDist`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.sphericalCosDist_mem_Icc`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.cosineBellsIC`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.gaussianBellsIC`,
  `Papers.arxiv_2410_05439.SemiLagrangianAdvection.contDiff_gaussianBellsIC`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:application}`, and Section 5.1
  Results (lines 1700–1840).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_05439.SemiLagrangianAdvection

open DoubleFourierSphere SphereBarycentric

/-! ### 1. Tracer Transport Equation Along Characteristic Trajectories -/

section AdvectionEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any Lagrangian characteristic curve $t \mapsto \gamma(t)$ on which the material
derivative $\frac{D q}{D t} = \frac{d}{dt} q(\gamma(t), t)$ vanishes, the transported tracer
quantity $q(\gamma(t), t)$ remains constant in time. -/
theorem advection_constant_along_characteristic
    (q : EuclideanSpace ℝ (Fin 3) → ℝ → E) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hmat : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ q (γ s) s) 0 t) (t : ℝ) :
    q (γ t) t = q (γ 0) 0 :=
  is_const_of_fderiv_eq_zero (fun s ↦ (hmat s).differentiableAt)
    (fun s ↦ by simp [(hmat s).hasFDerivAt.fderiv]) t 0

end AdvectionEquation

/-! ### 2. Algorithm 1: Semi-Lagrangian Advection with Barycentric Interpolation -/

section AlgorithmOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One time step of Algorithm 1: given grid tracer samples `q` at time `t`
on a spherical tensor-product grid `(kind, n, m)` and a backward departure-point map
`departure t Δt φ θ` tracing `(φ, θ)` from `t + Δt` back to `t`, evaluate the spherical
barycentric interpolant `sphereBarycentricEval kind q` at each grid node's departure point. -/
noncomputable def slaStep (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (t Δt : ℝ)
    (q : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin (2 * m)) : E :=
  let dep := departure t Δt (sphLonNode kind m k) (sphLatNode kind n j)
  sphereBarycentricEval kind q dep.1 dep.2

/-- Definitional unfolding of `slaStep`. -/
theorem slaStep_def (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (t Δt : ℝ)
    (q : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin (2 * m)) :
    slaStep kind departure t Δt q j k =
      let dep := departure t Δt (sphLonNode kind m k) (sphLatNode kind n j)
      sphereBarycentricEval kind q dep.1 dep.2 :=
  rfl

/-- Multi-step time-stepping loop of Algorithm 1: advances grid tracer
values `q₀` by `steps` uniform time steps of size `Δt` starting at `t = 0`. -/
noncomputable def slaIterate (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) :
    ℕ → (Fin n → Fin (2 * m) → E) → (Fin n → Fin (2 * m) → E)
  | 0, q₀ => q₀
  | step + 1, q₀ =>
      slaStep kind departure ((step : ℝ) * Δt) Δt (slaIterate kind departure Δt step q₀)

/-- Definitional base case of `slaIterate`. -/
@[simp, grind =]
theorem slaIterate_zero (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (q₀ : Fin n → Fin (2 * m) → E) :
    slaIterate kind departure Δt 0 q₀ = q₀ :=
  rfl

/-- Definitional successor step of `slaIterate`. -/
@[simp, grind =]
theorem slaIterate_succ (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ)
    (q₀ : Fin n → Fin (2 * m) → E) :
    slaIterate kind departure Δt (step + 1) q₀ =
      slaStep kind departure ((step : ℝ) * Δt) Δt (slaIterate kind departure Δt step q₀) :=
  rfl

/-- Continuous spherical barycentric field reconstructed from the `step`-th SLA grid iterate. -/
noncomputable def slaContinuousInterpolant (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ)
    (q₀ : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : E :=
  sphereBarycentricEval kind (slaIterate kind departure Δt step q₀) φ θ

/-- Definitional unfolding of `slaContinuousInterpolant`. -/
theorem slaContinuousInterpolant_def (kind : SphericalGridKind) {n m : ℕ}
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ)
    (q₀ : Fin n → Fin (2 * m) → E) (φ θ : ℝ) :
    slaContinuousInterpolant kind departure Δt step q₀ φ θ =
      sphereBarycentricEval kind (slaIterate kind departure Δt step q₀) φ θ :=
  rfl

/-- Exact constant-tracer preservation for a single step of Algorithm 1. -/
theorem slaStep_const (kind : SphericalGridKind) {n m : ℕ} (hm : 1 ≤ m)
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (t Δt : ℝ) (c : E) :
    slaStep kind departure t Δt (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) =
      fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c := by
  ext j k
  exact sphereBarycentricEval_const kind hm hn c _ _

/-- Exact constant-tracer preservation across any number of time steps in Algorithm 1. -/
theorem slaIterate_const (kind : SphericalGridKind) {n m : ℕ} (hm : 1 ≤ m)
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ) (c : E) :
    slaIterate kind departure Δt step (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) =
      fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c := by
  induction step with
  | zero => rfl
  | succ s ih =>
      rw [slaIterate_succ, ih, slaStep_const kind hm hn]

/-- When a grid node's departure point coincides with the node itself (for instance under zero
velocity or $\Delta t = 0$), `slaStep` reproduces the grid value exactly. -/
theorem slaStep_of_departure_eq_node (kind : SphericalGridKind) {n m : ℕ} (hm : 1 ≤ m)
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True)
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (t Δt : ℝ)
    (q : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin (2 * m))
    (hdep : departure t Δt (sphLonNode kind m k) (sphLatNode kind n j) =
      (sphLonNode kind m k, sphLatNode kind n j))
    (hpole : kind = .eq → Real.sin (sphLatNode kind n j) = 0 →
      ∀ i : Fin (2 * m), q j i = q j k) :
    slaStep kind departure t Δt q j k = q j k := by
  rw [slaStep_def]
  dsimp only
  rw [hdep]
  exact sphereBarycentricEval_grid_node kind hm hn q j k hpole

/-- At every time step `step`, the reconstructed SLA tracer field satisfies BMC symmetry. -/
theorem isBMC_slaContinuousInterpolant (kind : SphericalGridKind) {n m : ℕ} (hm : 1 ≤ m)
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ)
    (q₀ : Fin n → Fin (2 * m) → E) :
    IsBMC Real.pi Real.pi (slaContinuousInterpolant kind departure Δt step q₀) :=
  isBMC_sphereBarycentricEval kind hm hn _

/-- On the EQ grid, if pole departure points map to constant polar values across longitudes at
step `step + 1`, then the reconstructed SLA field satisfies BMC-I symmetry. -/
theorem isBMCI_slaContinuousInterpolant_eq_succ {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (departure : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (Δt : ℝ) (step : ℕ)
    (q₀ : Fin n → Fin (2 * m) → E) {β γ : E}
    (hnorth : ∀ k : Fin (2 * m),
      slaStep .eq departure ((step : ℝ) * Δt) Δt
        (slaIterate .eq departure Δt step q₀) ⟨0, by omega⟩ k = β)
    (hsouth : ∀ k : Fin (2 * m),
      slaStep .eq departure ((step : ℝ) * Δt) Δt
        (slaIterate .eq departure Δt step q₀) ⟨n - 1, by omega⟩ k = γ) :
    IsBMCI Real.pi Real.pi (slaContinuousInterpolant .eq departure Δt (step + 1) q₀) :=
  isBMCI_sphereBarycentricEval_eq hm hn _ hnorth hsouth

end AlgorithmOne

/-! ### 3. Nair--Lauritzen Deformational Flow and Bell Initial Conditions -/

section DeformationalFlowTest

/-- Longitude velocity component $u(\lambda, \theta, t)$ of the Nair--Lauritzen deformational flow
test case (`\label{sec:application}`, lines 1744–1745). -/
noncomputable def deformationalFlowLonVel (T lam th t : ℝ) : ℝ :=
  (10 / T) * Real.cos (Real.pi * t / T) *
      Real.sin (lam - 2 * Real.pi * t / T) ^ 2 * Real.sin (2 * th) +
    (2 * Real.pi / T) * Real.cos th

/-- Definitional unfolding of `deformationalFlowLonVel`. -/
theorem deformationalFlowLonVel_def (T lam th t : ℝ) :
    deformationalFlowLonVel T lam th t =
      (10 / T) * Real.cos (Real.pi * t / T) *
          Real.sin (lam - 2 * Real.pi * t / T) ^ 2 * Real.sin (2 * th) +
        (2 * Real.pi / T) * Real.cos th :=
  rfl

/-- Latitude velocity component $v(\lambda, \theta, t)$ of the Nair--Lauritzen deformational flow
test case (`\label{sec:application}`, lines 1744–1745). -/
noncomputable def deformationalFlowLatVel (T lam th t : ℝ) : ℝ :=
  (10 / T) * Real.cos (Real.pi * t / T) *
    Real.sin (2 * lam - 2 * Real.pi * t / T) * Real.cos th

/-- Definitional unfolding of `deformationalFlowLatVel`. -/
theorem deformationalFlowLatVel_def (T lam th t : ℝ) :
    deformationalFlowLatVel T lam th t =
      (10 / T) * Real.cos (Real.pi * t / T) *
        Real.sin (2 * lam - 2 * Real.pi * t / T) * Real.cos th :=
  rfl

/-- At the half-period $t = T / 2$ ($T \ne 0$, e.g. $T = 5$, $t = 2.5$), the deformational cosine
factor vanishes so $u(\lambda, \theta, T/2) = \frac{2\pi}{T}\cos\theta$. -/
theorem deformationalFlowLonVel_half_period {T : ℝ} (hT : T ≠ 0) (lam th : ℝ) :
    deformationalFlowLonVel T lam th (T / 2) = (2 * Real.pi / T) * Real.cos th := by
  rw [deformationalFlowLonVel_def]
  have harg : Real.pi * (T / 2) / T = Real.pi / 2 := by field_simp
  rw [harg, Real.cos_pi_div_two]
  ring

/-- At the half-period $t = T / 2$ ($T \ne 0$), the latitude velocity vanishes identically:
$v(\lambda, \theta, T/2) = 0$. -/
theorem deformationalFlowLatVel_half_period {T : ℝ} (hT : T ≠ 0) (lam th : ℝ) :
    deformationalFlowLatVel T lam th (T / 2) = 0 := by
  rw [deformationalFlowLatVel_def]
  have harg : Real.pi * (T / 2) / T = Real.pi / 2 := by field_simp
  rw [harg, Real.cos_pi_div_two]
  ring

/-- Time-reversal symmetry of the deformational flow around $t = T / 2$: under $t \mapsto T - t$,
the cosine modulation reverses sign ($\cos(\pi(T - t)/T) = -\cos(\pi t / T)$). -/
theorem deformationalFlow_time_reversal {T : ℝ} (hT : T ≠ 0) (lam th t : ℝ) :
    deformationalFlowLonVel T (lam + 2 * Real.pi * (T - t) / T) th (T - t) -
        (2 * Real.pi / T) * Real.cos th =
      -(deformationalFlowLonVel T (lam + 2 * Real.pi * t / T) th t -
          (2 * Real.pi / T) * Real.cos th) ∧
    deformationalFlowLatVel T (lam + Real.pi * (T - t) / T) th (T - t) =
      -deformationalFlowLatVel T (lam + Real.pi * t / T) th t := by
  have hcos : Real.cos (Real.pi * (T - t) / T) = -Real.cos (Real.pi * t / T) := by
    have hsplit : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by field_simp
    rw [hsplit, Real.cos_pi_sub]
  have ha1 : lam + 2 * Real.pi * (T - t) / T - 2 * Real.pi * (T - t) / T = lam := by ring
  have ha2 : lam + 2 * Real.pi * t / T - 2 * Real.pi * t / T = lam := by ring
  have hb1 : 2 * (lam + Real.pi * (T - t) / T) - 2 * Real.pi * (T - t) / T = 2 * lam := by ring
  have hb2 : 2 * (lam + Real.pi * t / T) - 2 * Real.pi * t / T = 2 * lam := by ring
  refine ⟨?_, ?_⟩
  · simp only [deformationalFlowLonVel_def, ha1, ha2, hcos]
    ring
  · simp only [deformationalFlowLatVel_def, hb1, hb2, hcos]
    ring

/-- Spherical cosine distance $r_i(\lambda, \theta) = \cos\theta\cos\theta_i +
\cos(\lambda - \lambda_i)\sin\theta\sin\theta_i$ between $(\lambda, \theta)$ and center
$(\lambda_i, \theta_i)$ (`\label{sec:application}`, line 1777). -/
noncomputable def sphericalCosDist (lam₀ th₀ lam th : ℝ) : ℝ :=
  Real.cos th * Real.cos th₀ + Real.cos (lam - lam₀) * Real.sin th * Real.sin th₀

/-- Definitional unfolding of `sphericalCosDist`. -/
theorem sphericalCosDist_def (lam₀ th₀ lam th : ℝ) :
    sphericalCosDist lam₀ th₀ lam th =
      Real.cos th * Real.cos th₀ + Real.cos (lam - lam₀) * Real.sin th * Real.sin th₀ :=
  rfl

/-- `sphericalCosDist lam₀ th₀ lam th` equals the Euclidean inner product of the unit sphere
points `sphPoint lam₀ th₀` and `sphPoint lam th`. -/
theorem sphericalCosDist_eq_inner (lam₀ th₀ lam th : ℝ) :
    sphericalCosDist lam₀ th₀ lam th = inner ℝ (sphPoint lam₀ th₀) (sphPoint lam th) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, sphPoint_apply_zero, sphPoint_apply_one, sphPoint_apply_two,
    sphericalCosDist_def, Real.cos_sub]
  ring

/-- Cauchy--Schwarz bound on $S^2$: `sphericalCosDist lam₀ th₀ lam th ∈ [-1, 1]` for all angles,
ensuring `Real.arccos (sphericalCosDist lam₀ th₀ lam th)` is always in-domain. -/
theorem sphericalCosDist_mem_Icc (lam₀ th₀ lam th : ℝ) :
    sphericalCosDist lam₀ th₀ lam th ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [sphericalCosDist_eq_inner]
  have habs : |inner ℝ (sphPoint lam₀ th₀) (sphPoint lam th)| ≤ 1 := by
    calc
      |inner ℝ (sphPoint lam₀ th₀) (sphPoint lam th)|
          ≤ ‖sphPoint lam₀ th₀‖ * ‖sphPoint lam th‖ := abs_real_inner_le_norm _ _
      _ = 1 * 1 := by rw [norm_sphPoint, norm_sphPoint]
      _ = 1 := mul_one 1
  exact abs_le.mp habs

/-- Single cosine bell profile $q_i(\lambda, \theta)$ centered at $(\lambda_i, \theta_i)$
(`paper.tex`, lines 1768–1773). -/
noncomputable def cosineBellComponent (lam₀ th₀ lam th : ℝ) : ℝ :=
  if Real.arccos (sphericalCosDist lam₀ th₀ lam th) < (1 / 2 : ℝ) then
    (1 / 2 : ℝ) * (1 + Real.cos (2 * Real.pi * Real.arccos (sphericalCosDist lam₀ th₀ lam th)))
  else 0

/-- Definitional unfolding of `cosineBellComponent`. -/
theorem cosineBellComponent_def (lam₀ th₀ lam th : ℝ) :
    cosineBellComponent lam₀ th₀ lam th =
      if Real.arccos (sphericalCosDist lam₀ th₀ lam th) < (1 / 2 : ℝ) then
        (1 / 2 : ℝ) * (1 + Real.cos (2 * Real.pi * Real.arccos (sphericalCosDist lam₀ th₀ lam th)))
      else 0 :=
  rfl

/-- Each cosine bell component satisfies $0 \le q_i(\lambda, \theta) \le 1$. -/
theorem cosineBellComponent_mem_Icc (lam₀ th₀ lam th : ℝ) :
    cosineBellComponent lam₀ th₀ lam th ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cosineBellComponent_def]
  split_ifs with hlt
  · have hc1 : -1 ≤ Real.cos (2 * Real.pi * Real.arccos (sphericalCosDist lam₀ th₀ lam th)) :=
      Real.neg_one_le_cos _
    have hc2 : Real.cos (2 * Real.pi * Real.arccos (sphericalCosDist lam₀ th₀ lam th)) ≤ 1 :=
      Real.cos_le_one _
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Cosine bells initial condition $q(\lambda, \theta, 0) = 0.1 + 0.9(q_1(\lambda, \theta) +
q_2(\lambda, \theta))$ with bell centers $(\pi/6, 0)$ and $(-\pi/6, 0)$
(`paper.tex`, lines 1765–1777). -/
noncomputable def cosineBellsIC (lam th : ℝ) : ℝ :=
  (1 / 10 : ℝ) +
    (9 / 10 : ℝ) *
      (cosineBellComponent (Real.pi / 6) 0 lam th +
        cosineBellComponent (-Real.pi / 6) 0 lam th)

/-- Definitional unfolding of `cosineBellsIC`. -/
theorem cosineBellsIC_def (lam th : ℝ) :
    cosineBellsIC lam th =
      (1 / 10 : ℝ) +
        (9 / 10 : ℝ) *
          (cosineBellComponent (Real.pi / 6) 0 lam th +
            cosineBellComponent (-Real.pi / 6) 0 lam th) :=
  rfl

/-- Lower bound `0.1 ≤ cosineBellsIC lam th` everywhere on the sphere. -/
theorem cosineBellsIC_ge_one_tenth (lam th : ℝ) : (1 / 10 : ℝ) ≤ cosineBellsIC lam th := by
  have h1 := (cosineBellComponent_mem_Icc (Real.pi / 6) 0 lam th).1
  have h2 := (cosineBellComponent_mem_Icc (-Real.pi / 6) 0 lam th).1
  rw [cosineBellsIC_def]
  linarith

/-- Gaussian bells initial condition $q(\lambda, \theta, 0) = 0.95\bigl(e^{-10(1 - r_1)} +
e^{-10(1 - r_2)}\bigr)$ with bell centers $(\pi/6, 0)$ and $(-\pi/6, 0)$
(`paper.tex`, lines 1774–1777). -/
noncomputable def gaussianBellsIC (lam th : ℝ) : ℝ :=
  (19 / 20 : ℝ) *
    (Real.exp (-10 * (1 - sphericalCosDist (Real.pi / 6) 0 lam th)) +
      Real.exp (-10 * (1 - sphericalCosDist (-Real.pi / 6) 0 lam th)))

/-- Definitional unfolding of `gaussianBellsIC`. -/
theorem gaussianBellsIC_def (lam th : ℝ) :
    gaussianBellsIC lam th =
      (19 / 20 : ℝ) *
        (Real.exp (-10 * (1 - sphericalCosDist (Real.pi / 6) 0 lam th)) +
          Real.exp (-10 * (1 - sphericalCosDist (-Real.pi / 6) 0 lam th))) :=
  rfl

/-- Strict positivity and upper bound `0 < gaussianBellsIC lam th ≤ 1.9` everywhere. -/
theorem gaussianBellsIC_mem_Ioc (lam th : ℝ) :
    gaussianBellsIC lam th ∈ Set.Ioc (0 : ℝ) (19 / 10 : ℝ) := by
  have hr1 := (sphericalCosDist_mem_Icc (Real.pi / 6) 0 lam th).2
  have hr2 := (sphericalCosDist_mem_Icc (-Real.pi / 6) 0 lam th).2
  have he1_pos : 0 < Real.exp (-10 * (1 - sphericalCosDist (Real.pi / 6) 0 lam th)) :=
    Real.exp_pos _
  have he2_pos : 0 < Real.exp (-10 * (1 - sphericalCosDist (-Real.pi / 6) 0 lam th)) :=
    Real.exp_pos _
  have he1_le : Real.exp (-10 * (1 - sphericalCosDist (Real.pi / 6) 0 lam th)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have he2_le : Real.exp (-10 * (1 - sphericalCosDist (-Real.pi / 6) 0 lam th)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rw [gaussianBellsIC_def]
  exact ⟨by positivity, by linarith⟩

/-- Smooth (`ContDiff ℝ ⊤`) regularity of the Gaussian bells initial condition
(`\label{sec:application}`, line 1777: $C^\infty(S^2)$ initial condition). -/
theorem contDiff_gaussianBellsIC :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ gaussianBellsIC p.1 p.2) := by
  have hdist : ∀ lam₀ th₀ : ℝ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ sphericalCosDist lam₀ th₀ p.1 p.2) := by
    intro lam₀ th₀
    simp only [sphericalCosDist_def]
    exact (Real.contDiff_cos.comp contDiff_snd).mul contDiff_const |>.add <|
      ((Real.contDiff_cos.comp (contDiff_fst.sub contDiff_const)).mul
        (Real.contDiff_sin.comp contDiff_snd)).mul contDiff_const
  simp only [gaussianBellsIC_def]
  exact contDiff_const.mul <|
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub (hdist (Real.pi / 6) 0)))).add
      (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_const.sub (hdist (-Real.pi / 6) 0))))

end DeformationalFlowTest

end Papers.arxiv_2410_05439.SemiLagrangianAdvection
