module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Fan, Xiaoliang Li, Shuoguo Zhang,
   Xiangyu Hu, Nikolaus A. Adams, "Analysis of the particle relaxation method for generating
   uniform particle distributions in smoothed particle hydrodynamics", arXiv:2403.00623,
   https://arxiv.org/abs/2403.00623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Basic
public import Papers.arxiv_2403_00623.OptimizationFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Particle Relaxation Dynamics, Interior Gradient Equivalence, and Energy Dissipation

This module formalizes Section 2, Section 3.1, Section 3.3, Section 6,
and Appendix A of Fan, Li, Zhang, Hu, and Adams
(`arXiv:2403.00623v1`):

1. **Pairwise SPH forces and time-step equivalence**:
   `sphRepulsiveForce`, `unitMassRepulsiveForce`, `sphRepulsiveForce_eq_unitMassRepulsiveForce`,
   `maxParticleNorm`, `acousticTimeStep`, `accelerationStep`, `pseudoForceStep`,
   `maxStepDisplacement_pseudoForceStep`, `accelerationStep_eq_pseudoForceStep`, and
   `cfl_equivalence_constant` ($c = 1 / 32 \leftrightarrow \Delta t = \frac{1}{4}\sqrt{h /
   \max_i \|\mathbf{F}_i\|}$).
2. **Smoothed domain volume fraction bounds**:
   `smoothedIndicatorFraction`, `smoothedIndicatorFraction_bounds`,
   `smoothedIndicatorFraction_eq_one_iff`, and `smoothedIndicatorFraction_eq_zero_iff`.
3. **Interior energy gradient and dissipation**:
   `interiorDiscreteTotalError`, `discreteTotalError_eq_interior_of_interior`,
   `hasGradientAt_interiorDiscreteTotalError_coord`, `gradient_interiorDiscreteTotalError_coord`,
   `neg_gradient_interiorDiscreteTotalError_eq_smul_force`, `pseudoForceStep_scale_invariant`,
   `hasDerivAt_interiorDiscreteTotalError_along_trajectory`,
   `deriv_interiorDiscreteTotalError_along_gradient`, and `deriv_interiorDiscreteTotalError_nonpos`.
4. **Comparison with damped inertial SPH relaxation**:
   `litvinovAcceleration`, `litvinovPositionStep`, `litvinovVelocityStep`,
   `litvinovPositionStep_zero_vel`, `litvinovAcceleration_eq_unitMassRepulsiveForce_of_zero_vel`,
   `litvinovAcceleration_eq_unitMassRepulsiveForce_of_zero_visc`, and
   `litvinov_equilibrium_iff_gradient_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open PaperLib
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2403_00623

/-! ### 1. Pairwise SPH repulsive force and pseudo-force time stepping -/

/-- General pairwise SPH repulsive force
$\mathbf{F}_i = \frac{2}{m_i} \sum_{j \ne i} p_0 V_i V_j W'(\|\mathbf{x}_i - \mathbf{x}_j\|)
\mathbf{e}(\mathbf{x}_i, \mathbf{x}_j)$ from Eq. (2) of `arXiv:2403.00623v1`. -/
noncomputable def sphRepulsiveForce {d N : ℕ} (W : ℝ → ℝ) (m V : Fin N → ℝ) (p₀ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (2 / m i) • ∑ j ∈ Finset.univ.erase i,
    (p₀ * V i * V j * deriv W ‖x i - x j‖) • RadialBasis.unitPairDir (x i) (x j)

/-- Simplified pairwise repulsive force
$\mathbf{F}_i = 2 \sum_{j \ne i} W'(\|\mathbf{x}_i - \mathbf{x}_j\|)
\mathbf{e}(\mathbf{x}_i, \mathbf{x}_j) v_0^2$ when $m_i = 1$, $p_0 = 1$, and $V_i = v_0$. -/
noncomputable def unitMassRepulsiveForce {d N : ℕ} (W : ℝ → ℝ) (v₀ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
    (deriv W ‖x i - x j‖ * v₀ ^ 2) • RadialBasis.unitPairDir (x i) (x j)

/-- Specialization of `sphRepulsiveForce` to $m_i = 1$, $p_0 = 1$, and uniform volumes
$V_i = v_0$. -/
theorem sphRepulsiveForce_eq_unitMassRepulsiveForce {d N : ℕ} (W : ℝ → ℝ) (v₀ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sphRepulsiveForce W (fun _ ↦ 1) (fun _ ↦ v₀) 1 x i =
      unitMassRepulsiveForce W v₀ x i := by
  simp only [sphRepulsiveForce, unitMassRepulsiveForce, div_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Maximum vector norm $\max_{1 \le i \le N} \|\mathbf{v}_i\|$ across $N \ge 1$ particles. -/
noncomputable def maxParticleNorm {d N : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖v i‖

/-- Each particle vector norm is bounded above by `maxParticleNorm`. -/
theorem norm_le_maxParticleNorm {d N : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖v i‖ ≤ maxParticleNorm v :=
  Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ i)

/-- Nonnegativity of `maxParticleNorm`. -/
theorem maxParticleNorm_nonneg {d N : ℕ} [NeZero N]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxParticleNorm v :=
  (norm_nonneg (v 0)).trans (norm_le_maxParticleNorm v 0)

/-- Positive homogeneity $\max_i \|c \mathbf{v}_i\| = c \max_i \|\mathbf{v}_i\|$ for $c \ge 0$. -/
theorem maxParticleNorm_smul {d N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    maxParticleNorm (fun i ↦ c • v i) = c * maxParticleNorm v := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_le_maxParticleNorm v i) hc
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖v i‖)
    calc
      c * maxParticleNorm v = c * ‖v i₀‖ := by rw [maxParticleNorm, hi₀]
      _ = ‖c • v i₀‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ maxParticleNorm (fun i ↦ c • v i) := norm_le_maxParticleNorm (fun i ↦ c • v i) i₀

/-- Acoustic pseudo-time step $\Delta T = c h / \max_i \|\mathbf{U}_i\|$ from Section 2 of
`arXiv:2403.00623v1`. -/
noncomputable def acousticTimeStep {d N : ℕ} [NeZero N] (c h : ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * h / maxParticleNorm U

/-- Zero-reset acceleration position update
$\mathbf{r}_i^{n+1} = \mathbf{r}_i^n + \frac{1}{2} \mathbf{F}_i^n \Delta t^2$
from Eq.. -/
noncomputable def accelerationStep {d N : ℕ}
    (x F : Fin N → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  x i + ((1 / 2 : ℝ) * dt ^ 2) • F i

/-- Pseudo-force position update
$\mathbf{r}_i^{n+1} = \mathbf{r}_i^n + \mathbf{U}_i^n \Delta T$ from Eq.. -/
noncomputable def pseudoForceStep {d N : ℕ} [NeZero N] (c h : ℝ)
    (x U : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  x i + acousticTimeStep c h U • U i

/-- Step-size control identity $\|\Delta \mathbf{r}\|_{2,\infty} = c h$ from
Eq.. -/
theorem maxStepDisplacement_pseudoForceStep {d N : ℕ} [NeZero N] {c h : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (x U : Fin N → EuclideanSpace ℝ (Fin d))
    (hU : 0 < maxParticleNorm U) :
    maxParticleNorm (fun i ↦ pseudoForceStep c h x U i - x i) = c * h := by
  have hdt : 0 ≤ acousticTimeStep c h U := div_nonneg (mul_nonneg hc hh) hU.le
  have hdiff : (fun i ↦ pseudoForceStep c h x U i - x i) =
      fun i ↦ acousticTimeStep c h U • U i := by
    ext i; simp [pseudoForceStep]
  rw [hdiff, maxParticleNorm_smul hdt, acousticTimeStep, div_mul_cancel₀ _ hU.ne']

/-- Exact equivalence between the acceleration update and the
pseudo-force update whenever $\mathbf{U}_i = \alpha \mathbf{F}_i$ with
$\alpha > 0$ and $c = \Delta t^2 \max_i \|\mathbf{F}_i\| / (2 h)$. -/
theorem accelerationStep_eq_pseudoForceStep {d N : ℕ} [NeZero N] {α h dt : ℝ}
    (hα : 0 < α) (hh : 0 < h) (x F U : Fin N → EuclideanSpace ℝ (Fin d))
    (hU : ∀ i : Fin N, U i = α • F i) (hF : 0 < maxParticleNorm F) (i : Fin N) :
    accelerationStep x F dt i =
      pseudoForceStep (dt ^ 2 * maxParticleNorm F / (2 * h)) h x U i := by
  have hnorm : maxParticleNorm U = α * maxParticleNorm F := by
    rw [show U = fun j ↦ α • F j from funext hU, maxParticleNorm_smul hα.le]
  have hcoeff :
      acousticTimeStep (dt ^ 2 * maxParticleNorm F / (2 * h)) h U * α = (1 / 2 : ℝ) * dt ^ 2 := by
    rw [acousticTimeStep, hnorm]
    field_simp [hh.ne', hF.ne', hα.ne']
  rw [accelerationStep, pseudoForceStep, hU i, smul_smul, hcoeff]

/-- Critical CFL correspondence $c = 1 / 32$ for
$\Delta t = \frac{1}{4}\sqrt{h / \max_i \|\mathbf{F}_i\|}$ in Section 2 of
`arXiv:2403.00623v1`. -/
theorem cfl_equivalence_constant {d N : ℕ} [NeZero N] {h dt : ℝ}
    (hh : 0 < h) (F : Fin N → EuclideanSpace ℝ (Fin d)) (hF : 0 < maxParticleNorm F)
    (hdt : dt = (1 / 4 : ℝ) * Real.sqrt (h / maxParticleNorm F)) :
    dt ^ 2 * maxParticleNorm F / (2 * h) = 1 / 32 := by
  rw [hdt, mul_pow, Real.sq_sqrt (div_nonneg hh.le hF.le)]
  field_simp [hh.ne', hF.ne']
  norm_num

/-! ### 2. Smoothed domain volume fraction bounds -/

/-- Smoothed domain volume fraction $\int_D W(\|\mathbf{x} - \mathbf{x}'\|)\,d\mathbf{x}'$ from
Eq. of `arXiv:2403.00623v1`. -/
noncomputable def smoothedIndicatorFraction {d : ℕ} (W : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.domainVolumeFraction W D x

/-- Unit-interval bounds $0 \le \int_D W(\|\mathbf{x} - \mathbf{x}'\|)\,d\mathbf{x}' \le 1$ on any
measurable domain $D \subseteq \mathbb{R}^d$. -/
theorem smoothedIndicatorFraction_bounds {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothedIndicatorFraction W D x ∧ smoothedIndicatorFraction W D x ≤ 1 :=
  ⟨RadialBasis.domainVolumeFraction_nonneg (h := h) D x,
    RadialBasis.domainVolumeFraction_le_one (h := h) hD x⟩

/-- Interior saturation characterization $\int_D W(\|\mathbf{x} - \mathbf{x}'\|)\,d\mathbf{x}' = 1
\iff B(\mathbf{x}, h) \subseteq D$ on closed sets. -/
theorem smoothedIndicatorFraction_eq_one_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsClosed D)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedIndicatorFraction W D x = 1 ↔ Metric.ball x h ⊆ D :=
  RadialBasis.domainVolumeFraction_eq_one_iff (h := h) hD x

/-- Exterior vanishing characterization $\int_D W(\|\mathbf{x} - \mathbf{x}'\|)\,d\mathbf{x}' = 0
\iff B(\mathbf{x}, h) \cap D = \emptyset$ on regular-closed sets. -/
theorem smoothedIndicatorFraction_eq_zero_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsClosed D) (hreg : closure (interior D) = D)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedIndicatorFraction W D x = 0 ↔ Metric.ball x h ∩ D = ∅ :=
  RadialBasis.domainVolumeFraction_eq_zero_iff (h := h) hD hreg x

/-! ### 3. Interior discrete total error, exact Euclidean gradient, and dissipation -/

/-- Interior discrete total error functional
$E_{\mathrm{int}}(\mathbf{x}) = \sum_{i, j} W(\|\mathbf{x}_i - \mathbf{x}_j\|) v_0 \tilde{v} -
\mathcal{V}$ from Section 3.3 of `arXiv:2403.00623v1`. -/
noncomputable def interiorDiscreteTotalError {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde V : ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, W ‖x i - x j‖ * v₀ * vtilde) - V

/-- In the deep interior $\phi(\mathbf{x}_i) \le -h$ for all $i$, `discreteTotalError` reduces
identically to `interiorDiscreteTotalError`. -/
theorem discreteTotalError_eq_interior_of_interior {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i : Fin N, φ (x i) ≤ -h) (v₀ vtilde V : ℝ) :
    discreteTotalError h W φ x v₀ vtilde V =
      interiorDiscreteTotalError W x v₀ vtilde V := by
  have hb := boundaryErrorTerm_eq_zero_of_interior (h := h) (W := W) hint vtilde
  calc
    discreteTotalError h W φ x v₀ vtilde V =
        interiorDiscreteTotalError W x v₀ vtilde V + boundaryErrorTerm h W φ x vtilde := rfl
    _ = interiorDiscreteTotalError W x v₀ vtilde V := by rw [hb, add_zero]

private lemma hasGradientAt_const' {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    HasGradientAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const c x

private lemma hasGradientAt_add' {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ x : EuclideanSpace ℝ (Fin d)}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun z ↦ f₁ z + f₂ z) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf₁).add (hasGradientAt_iff_hasFDerivAt.mp hf₂)

private lemma hasGradientAt_sub_const' {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f g x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z - c) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact (hasGradientAt_iff_hasFDerivAt.mp hf).sub_const c

private lemma hasGradientAt_mul_const' {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g x : EuclideanSpace ℝ (Fin d)} (hf : HasGradientAt f g x) (c : ℝ) :
    HasGradientAt (fun z ↦ f z * c) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).mul_const c

private lemma hasGradientAt_sum' {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    (hf : ∀ k ∈ s, HasGradientAt (f k) (g k) y) :
    HasGradientAt (fun z ↦ ∑ k ∈ s, f k z) (∑ k ∈ s, g k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const' y (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasGradientAt_add' (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasGradientAt_comp_hasDerivAt' {d : ℕ}
    {l : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hl : HasGradientAt l g (f t)) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ l (f s)) ⟪g, f'⟫ t := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp hl).comp_hasDerivAt t hf
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h1

private lemma hasDerivAt_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k) t) :
    HasDerivAt (fun r ↦ ∑ k ∈ s, f k r) (∑ k ∈ s, f' k) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) using 1

private lemma hasGradientAt_pairTerm {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i p q : Fin N) (v₀ vtilde : ℝ) :
    HasGradientAt
      (fun z ↦ W ‖Function.update x i z p - Function.update x i z q‖ * v₀ * vtilde)
      (if p = i ∧ q ≠ i then
        -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
      else if p ≠ i ∧ q = i then
        -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p))
      else 0)
      (x i) := by
  by_cases hp : p = i <;> by_cases hq : q = i
  · rw [hp, hq]
    simp only [Function.update_self, sub_self, norm_zero, ne_eq, not_true_eq_false,
      and_false, false_and, ↓reduceIte]
    exact hasGradientAt_const' (x i) (W 0 * v₀ * vtilde)
  · rw [hp]
    simp only [Function.update_self, Function.update_of_ne hq, hq, ne_eq, not_false_eq_true,
      and_self, ↓reduceIte]
    have h1 := hasGradientAt_mul_const'
      (RadialBasis.hasGradientAt_norm_sub (h := h) (W := W) (x q) (x i)) (v₀ * vtilde)
    have hfun : (fun z ↦ W ‖z - x q‖ * (v₀ * vtilde)) =
        fun z ↦ W ‖z - x q‖ * v₀ * vtilde := funext fun z ↦ by ring
    have hvec : (v₀ * vtilde) • (-deriv W ‖x i - x q‖ • RadialBasis.unitPairDir (x i) (x q)) =
        -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q)) := by
      rw [neg_smul, smul_neg, smul_smul]; congr 1; ring_nf
    rwa [hfun, hvec] at h1
  · rw [hq]
    simp only [Function.update_self, Function.update_of_ne hp, hp, ne_eq, not_false_eq_true,
      false_and, and_self, ↓reduceIte]
    have h1 := hasGradientAt_mul_const'
      (RadialBasis.hasGradientAt_sub_norm (h := h) (W := W) (x p) (x i)) (v₀ * vtilde)
    have hfun : (fun z ↦ W ‖x p - z‖ * (v₀ * vtilde)) =
        fun z ↦ W ‖x p - z‖ * v₀ * vtilde := funext fun z ↦ by ring
    have hvec : (v₀ * vtilde) • (deriv W ‖x p - x i‖ • RadialBasis.unitPairDir (x p) (x i)) =
        -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p)) := by
      rw [norm_sub_rev (x p) (x i), RadialBasis.unitPairDir_symm (x p) (x i),
        smul_neg, neg_neg, smul_smul]; congr 1; ring_nf
    rwa [hfun, hvec] at h1
  · simp only [Function.update_of_ne hp, Function.update_of_ne hq, hp, hq,
      and_false, false_and, ↓reduceIte]
    exact hasGradientAt_const' (x i) (W ‖x p - x q‖ * v₀ * vtilde)

/-- Exact coordinatewise Euclidean gradient of the interior discrete total error
$\nabla_{\mathbf{x}_i} E_{\mathrm{int}}(\mathbf{x}) = -2 \sum_{j \ne i}
W'(\|\mathbf{x}_i - \mathbf{x}_j\|) v_0 \tilde{v}\, \mathbf{e}(\mathbf{x}_i, \mathbf{x}_j)$
from Eq. of `arXiv:2403.00623v1`. -/
theorem hasGradientAt_interiorDiscreteTotalError_coord {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (v₀ vtilde V : ℝ) :
    HasGradientAt
      (fun z ↦ interiorDiscreteTotalError W (Function.update x i z) v₀ vtilde V)
      (-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)))
      (x i) := by
  have hdouble := hasGradientAt_sum' (Finset.univ : Finset (Fin N))
    (fun p z ↦ ∑ q : Fin N,
      W ‖Function.update x i z p - Function.update x i z q‖ * v₀ * vtilde)
    (fun p ↦ ∑ q : Fin N,
      if p = i ∧ q ≠ i then
        -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
      else if p ≠ i ∧ q = i then
        -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p))
      else 0)
    (x i)
    (fun p _ ↦ hasGradientAt_sum' (Finset.univ : Finset (Fin N)) _ _ (x i)
      fun q _ ↦ hasGradientAt_pairTerm (h := h) x i p q v₀ vtilde)
  have hsub := hasGradientAt_sub_const' hdouble V
  have hgrad_sum :
      (∑ p : Fin N, ∑ q : Fin N,
        if p = i ∧ q ≠ i then
          -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
        else if p ≠ i ∧ q = i then
          -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p))
        else 0) =
      -((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag :
        (∑ q : Fin N,
          if i = i ∧ q ≠ i then
            -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
          else if i ≠ i ∧ q = i then
            -((deriv W ‖x i - x i‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x i))
          else 0) =
        -∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_add]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    have hoff :
        (∑ p ∈ Finset.univ.erase i, ∑ q : Fin N,
          if p = i ∧ q ≠ i then
            -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
          else if p ≠ i ∧ q = i then
            -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p))
          else 0) =
        -∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ i := (Finset.mem_erase.mp hp).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have htail :
          (∑ q ∈ Finset.univ.erase i,
            if p = i ∧ q ≠ i then
              -((deriv W ‖x i - x q‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x q))
            else if p ≠ i ∧ q = i then
              -((deriv W ‖x i - x p‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x p))
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        simp [hne, (Finset.mem_erase.mp hq).1]
      rw [htail, add_zero]; simp [hne]
    rw [hdiag, hoff, two_smul, neg_add]
  simpa only [interiorDiscreteTotalError, hgrad_sum] using hsub

/-- Explicit `gradient` value of `interiorDiscreteTotalError` in coordinate $i$. -/
theorem gradient_interiorDiscreteTotalError_coord {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (v₀ vtilde V : ℝ) :
    gradient (fun z ↦ interiorDiscreteTotalError W (Function.update x i z) v₀ vtilde V) (x i) =
      -((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j)) :=
  (hasGradientAt_interiorDiscreteTotalError_coord (h := h) x i v₀ vtilde V).gradient

/-- Positive scalar proportionality $-\nabla_{\mathbf{x}_i} E_{\mathrm{int}}(\mathbf{x}) =
(\tilde{v} / v_0) \mathbf{F}_i$ between the negative interior error gradient and the unit-mass
SPH repulsive force whenever $v_0 \ne 0$. -/
theorem neg_gradient_interiorDiscreteTotalError_eq_smul_force {d N : ℕ}
    (W : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (vtilde : ℝ) :
    (2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
      (deriv W ‖x i - x j‖ * v₀ * vtilde) • RadialBasis.unitPairDir (x i) (x j) =
    (vtilde / v₀) • unitMassRepulsiveForce W v₀ x i := by
  rw [unitMassRepulsiveForce, smul_comm (vtilde / v₀) (2 : ℝ)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]
  refine congrArg (fun c : ℝ ↦ c • RadialBasis.unitPairDir (x i) (x j)) ?_
  field_simp [hv₀]

/-- Positive rescaling invariance of the acoustic pseudo-force update:
replacing $\tilde{v}$ by $v_0$ scales $\mathbf{U}_i$ by a positive constant and leaves
$\mathbf{r}_i^{n+1}$ unchanged. -/
theorem pseudoForceStep_scale_invariant {d N : ℕ} [NeZero N] (c h : ℝ)
    (x U : Fin N → EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    pseudoForceStep c h x (fun i ↦ s • U i) = pseudoForceStep c h x U := by
  refine funext fun i ↦ ?_
  simp only [pseudoForceStep, acousticTimeStep, maxParticleNorm_smul hs.le]
  rw [smul_smul]
  refine congrArg (fun r : ℝ ↦ x i + r • U i) ?_
  field_simp [hs.ne']

/-- Time derivative $\frac{d}{dt} E_{\mathrm{int}}(\mathbf{x}(t)) = \sum_{i=1}^N
\langle \nabla_{\mathbf{x}_i} E_{\mathrm{int}}(\mathbf{x}(t)), \mathbf{v}_i \rangle$ along a
differentiable particle trajectory. -/
theorem hasDerivAt_interiorDiscreteTotalError_along_trajectory {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v i) t)
    (v₀ vtilde V : ℝ) :
    HasDerivAt (fun s ↦ interiorDiscreteTotalError W (x s) v₀ vtilde V)
      (∑ i : Fin N,
        ⟪-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
            RadialBasis.unitPairDir (x t i) (x t j)), v i⟫)
      t := by
  have hpair : ∀ p q : Fin N,
      HasDerivAt (fun s ↦ W ‖x s p - x s q‖ * v₀ * vtilde)
        (⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
          v p - v q⟫ * (v₀ * vtilde)) t := by
    intro p q
    have hgrad0 :
        HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) ↦ W ‖u‖)
          (-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q))
          (x t p - x t q) := by
      have hraw := RadialBasis.hasGradientAt_norm_sub (d := d) (h := h) (W := W)
        (0 : EuclideanSpace ℝ (Fin d)) (x t p - x t q)
      have hdir : RadialBasis.unitPairDir (x t p - x t q) 0 =
          RadialBasis.unitPairDir (x t p) (x t q) := by
        simp [RadialBasis.unitPairDir_def, norm_sub_rev]
      simpa only [sub_zero, hdir] using hraw
    have hdiff : HasDerivAt (fun s ↦ x s p - x s q) (v p - v q) t := by
      convert (hx p).sub (hx q) using 1
    have hmul := (hasGradientAt_comp_hasDerivAt' hgrad0 hdiff).mul_const (v₀ * vtilde)
    have hfun : (fun s ↦ W ‖x s p - x s q‖ * (v₀ * vtilde)) =
        fun s ↦ W ‖x s p - x s q‖ * v₀ * vtilde := funext fun s ↦ by ring
    rwa [hfun] at hmul
  have hsum := hasDerivAt_sum' (Finset.univ : Finset (Fin N))
    (fun p s ↦ ∑ q : Fin N, W ‖x s p - x s q‖ * v₀ * vtilde)
    (fun p ↦ ∑ q : Fin N,
      ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
        v p - v q⟫ * (v₀ * vtilde))
    t
    (fun p _ ↦ hasDerivAt_sum' (Finset.univ : Finset (Fin N)) _ _ t fun q _ ↦ hpair p q)
  have hsub := hsum.sub_const V
  have hlin :
      (∑ p : Fin N, ∑ q : Fin N,
        ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
          v p - v q⟫ * (v₀ * vtilde)) =
      ∑ i : Fin N,
        ⟪-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
            RadialBasis.unitPairDir (x t i) (x t j)), v i⟫ := by
    have hsplit :
        (∑ p : Fin N, ∑ q : Fin N,
          ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
            v p - v q⟫ * (v₀ * vtilde)) =
        (∑ p : Fin N, ∑ q : Fin N,
          ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
            v p⟫ * (v₀ * vtilde)) -
        (∑ p : Fin N, ∑ q : Fin N,
          ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
            v q⟫ * (v₀ * vtilde)) := by
      simp_rw [inner_sub_right, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun p q ↦
        ⟪-deriv W ‖x t p - x t q‖ • RadialBasis.unitPairDir (x t p) (x t q),
          v q⟫ * (v₀ * vtilde)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrhs :
        -⟪(2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
            RadialBasis.unitPairDir (x t i) (x t j), v i⟫ =
        -∑ j ∈ Finset.univ.erase i,
          (2 : ℝ) * ⟪(deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
            RadialBasis.unitPairDir (x t i) (x t j), v i⟫ := by
      rw [inner_smul_left, sum_inner, Finset.mul_sum]; simp
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      inner_neg_left, hrhs]
    simp only [RadialBasis.unitPairDir_self, smul_zero, inner_zero_left, zero_mul, sub_self,
      zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (x t j) (x t i), RadialBasis.unitPairDir_symm (x t j) (x t i),
      smul_neg, smul_neg, inner_neg_left, inner_neg_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; ring
  rw [hlin] at hsub; exact hsub

/-- Exact quadratic dissipation identity $\frac{d}{dt} E_{\mathrm{int}}(\mathbf{x}(t)) =
-\mu \sum_{i=1}^N \|\nabla_{\mathbf{x}_i} E_{\mathrm{int}}(\mathbf{x}(t))\|^2$ along a
negative-gradient trajectory $\dot{\mathbf{x}}_i = -\mu \nabla_{\mathbf{x}_i} E_{\mathrm{int}}$. -/
theorem deriv_interiorDiscreteTotalError_along_gradient {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (t μ v₀ vtilde V : ℝ)
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v i) t)
    (hv : ∀ i : Fin N, v i =
      -μ • (-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
          RadialBasis.unitPairDir (x t i) (x t j)))) :
    deriv (fun s ↦ interiorDiscreteTotalError W (x s) v₀ vtilde V) t =
      -μ * ∑ i : Fin N,
        ‖-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
          (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
            RadialBasis.unitPairDir (x t i) (x t j))‖ ^ 2 := by
  rw [(hasDerivAt_interiorDiscreteTotalError_along_trajectory (h := h) x v t hx v₀ vtilde V).deriv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv i, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Monotone energy dissipation $\frac{d}{dt} E_{\mathrm{int}}(\mathbf{x}(t)) \le 0$ along any
negative-gradient trajectory with step-rate $\mu \ge 0$. -/
theorem deriv_interiorDiscreteTotalError_nonpos {d N : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W]
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (t μ v₀ vtilde V : ℝ)
    (hμ : 0 ≤ μ)
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v i) t)
    (hv : ∀ i : Fin N, v i =
      -μ • (-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
          RadialBasis.unitPairDir (x t i) (x t j)))) :
    deriv (fun s ↦ interiorDiscreteTotalError W (x s) v₀ vtilde V) t ≤ 0 := by
  rw [deriv_interiorDiscreteTotalError_along_gradient (h := h) x v t μ v₀ vtilde V hx hv]
  have hsum : 0 ≤ ∑ i : Fin N,
      ‖-((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x t i - x t j‖ * v₀ * vtilde) •
          RadialBasis.unitPairDir (x t i) (x t j))‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

/-! ### 4. Comparison with damped inertial SPH relaxation -/

/-- Damped inertial SPH acceleration $\mathbf{a}_i$ with viscosity $\mu$ from Litvinov et al.
(Eq. of `arXiv:2403.00623v1`). -/
noncomputable def litvinovAcceleration {d N : ℕ} (W : ℝ → ℝ) (v₀ μ : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
    (deriv W ‖x i - x j‖ * v₀ ^ 2) • RadialBasis.unitPairDir (x i) (x j) +
  ∑ j ∈ Finset.univ.erase i,
    (μ * deriv W ‖x i - x j‖ * v₀ ^ 2 / ‖x i - x j‖) • (u i - u j)

/-- Inertial position update $\mathbf{r}_i^{n+1} = \mathbf{r}_i^n + \mathbf{u}_i^n \Delta t +
\frac{1}{2} \mathbf{a}_i^n \Delta t^2$ from Eq.. -/
noncomputable def litvinovPositionStep {d N : ℕ}
    (x u a : Fin N → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  x i + dt • u i + ((1 / 2 : ℝ) * dt ^ 2) • a i

/-- Velocity update $\mathbf{u}_i^{n+1} = \mathbf{u}_i^n + \mathbf{a}_i^n \Delta t$ from
Eq.. -/
noncomputable def litvinovVelocityStep {d N : ℕ}
    (u a : Fin N → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  u i + dt • a i

/-- At zero particle velocity $\mathbf{u} = 0$, the inertial position step reduces to
`accelerationStep`. -/
theorem litvinovPositionStep_zero_vel {d N : ℕ}
    (x a : Fin N → EuclideanSpace ℝ (Fin d)) (dt : ℝ) (i : Fin N) :
    litvinovPositionStep x 0 a dt i = accelerationStep x a dt i := by
  simp [litvinovPositionStep, accelerationStep]

/-- At zero particle velocity $\mathbf{u} = 0$, `litvinovAcceleration` coincides with
`unitMassRepulsiveForce`. -/
theorem litvinovAcceleration_eq_unitMassRepulsiveForce_of_zero_vel {d N : ℕ}
    (W : ℝ → ℝ) (v₀ μ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    litvinovAcceleration W v₀ μ x 0 i = unitMassRepulsiveForce W v₀ x i := by
  simp [litvinovAcceleration, unitMassRepulsiveForce]

/-- At zero viscosity $\mu = 0$, `litvinovAcceleration` coincides with `unitMassRepulsiveForce`. -/
theorem litvinovAcceleration_eq_unitMassRepulsiveForce_of_zero_visc {d N : ℕ}
    (W : ℝ → ℝ) (v₀ : ℝ) (x u : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    litvinovAcceleration W v₀ 0 x u i = unitMassRepulsiveForce W v₀ x i := by
  simp [litvinovAcceleration, unitMassRepulsiveForce]

/-- Stationary equilibrium equivalence ($\mathbf{u} = 0$): for $v_0 \ne 0$ and $\tilde{v} \ne 0$,
zero Litvinov acceleration is equivalent to vanishing of the interior error gradient. -/
theorem litvinov_equilibrium_iff_gradient_zero {d N : ℕ}
    (W : ℝ → ℝ) {v₀ vtilde : ℝ} (hv₀ : v₀ ≠ 0) (hvtilde : vtilde ≠ 0) (μ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    litvinovAcceleration W v₀ μ x 0 i = 0 ↔
      -((2 : ℝ) • ∑ j ∈ Finset.univ.erase i,
        (deriv W ‖x i - x j‖ * v₀ * vtilde) •
          RadialBasis.unitPairDir (x i) (x j)) = 0 := by
  have hratio : vtilde / v₀ ≠ 0 := div_ne_zero hvtilde hv₀
  rw [litvinovAcceleration_eq_unitMassRepulsiveForce_of_zero_vel,
    neg_gradient_interiorDiscreteTotalError_eq_smul_force W x i hv₀ vtilde,
    neg_eq_zero, smul_eq_zero]
  simp [hratio]

end Papers.arxiv_2403_00623

end
