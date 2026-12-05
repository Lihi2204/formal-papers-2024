module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyuan Zhou, Roland R. Netz, Benjamin A.
   Dalton, "Rapid state-recrossing kinetics in non-Markovian systems", arXiv:2403.06604 (v1),
   https://arxiv.org/abs/2403.06604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Core Definitions and Potential/Kernel API for Non-Markovian State-Recrossing Kinetics

This module defines the core physical quantities, kernels, potentials, step functions,
multi-exponential passage-time densities, and Grote–Hynes characteristic polynomial for
Zhou, Netz, and Dalton, *"Rapid state-recrossing kinetics in non-Markovian systems"*
(`arXiv:2403.06604v1`).

## Main declarations

* `Papers.«arxiv-2403.06604».expMemoryKernel`: single-component exponential friction memory kernel
  `\Gamma(t) = (\gamma / \tau_\Gamma) \exp(-t / \tau_\Gamma)` with total friction
  `\int_0^\infty \Gamma(t)\,dt = \gamma` and Laplace transform `\gamma / (1 + s \tau_\Gamma)`.
* `Papers.«arxiv-2403.06604».bistablePotential`: symmetric bistable quartic free-energy surface
  `U(x) = U_0 ((x / L)^2 - 1)^2` with minima at `x = \pm L` and barrier height `U_0` at `x = 0`.
* `Papers.«arxiv-2403.06604».inertiaTime`, `Papers.«arxiv-2403.06604».diffusionTime`: inertial
  timescale `\tau_{\mathrm{m}} = m / \gamma` and diffusive timescale
  `\tau_{\mathrm{D}} = \gamma L^2 / (k_{\mathrm{B}} T)`.
* `Papers.«arxiv-2403.06604».embeddingPotential`: extended two-variable harmonic-bath potential
  `V(x, y) = U(x) + (\gamma / (2 \tau_\Gamma)) (y - x)^2` used in the Markovian embedding.
* `Papers.«arxiv-2403.06604».heavisideStep`: Heaviside step function `H(u) = 1` for `0 \le u` and
  `0` for `u < 0`.
* `Papers.«arxiv-2403.06604».expSeriesFfp`, `Papers.«arxiv-2403.06604».expSeriesAfp`: normalized
  multi-exponential series densities `P_{\mathrm{ffp}}(\tau)` and `P_{\mathrm{afp}}(\tau)`.
* `Papers.«arxiv-2403.06604».groteHynesPoly`, `Papers.«arxiv-2403.06604».groteHynesTime`:
  Grote–Hynes reactive-frequency cubic and predicted barrier-crossing time `\tau_{\mathrm{GH}}`.

## Source correspondence

* Section *Results* (`Article.tex:75-135`):
  `expMemoryKernel`, `bistablePotential`, `inertiaTime`, `diffusionTime`, `expSeriesFfp`
  (Eq. `Exp_ffp`), `expSeriesAfp` (Eq. `Exp_afp`), `groteHynesPoly`, and `groteHynesTime`.
* Appendix A (`Article.tex:184-191`):
  `embeddingPotential` (`V(x, y)` in Eq. `ME`).
* Appendix B (`Article.tex:215-222`):
  `heavisideStep` (Eq. `It_G`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2403_06604

/-! ### Exponential Memory Kernel and Timescales -/

/-- Single-component exponential friction memory kernel
`\Gamma(t) = (\gamma / \tau_\Gamma) \exp(-t / \tau_\Gamma)` with total friction `\gamma` and
bath relaxation time `\tau_\Gamma`. -/
noncomputable def expMemoryKernel (γ τΓ t : ℝ) : ℝ :=
  (γ / τΓ) * Real.exp (-t / τΓ)

/-- Function-level unfolding of `expMemoryKernel`. -/
theorem expMemoryKernel_def (γ τΓ : ℝ) :
    expMemoryKernel γ τΓ = fun t ↦ (γ / τΓ) * Real.exp (-t / τΓ) := by rfl

/-- Pointwise evaluation of `expMemoryKernel`. -/
@[simp, grind =]
theorem expMemoryKernel_apply (γ τΓ t : ℝ) :
    expMemoryKernel γ τΓ t = (γ / τΓ) * Real.exp (-t / τΓ) := by rfl

/-- Nonnegativity of `expMemoryKernel` when `0 \le \gamma` and `0 < \tau_\Gamma`. -/
theorem expMemoryKernel_nonneg {γ τΓ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τΓ) (t : ℝ) :
    0 ≤ expMemoryKernel γ τΓ t := by
  rw [expMemoryKernel_apply]
  exact mul_nonneg (div_nonneg hγ hτ.le) (Real.exp_pos _).le

/-- Positivity of `expMemoryKernel` when `0 < \gamma` and `0 < \tau_\Gamma`. -/
theorem expMemoryKernel_pos {γ τΓ : ℝ} (hγ : 0 < γ) (hτ : 0 < τΓ) (t : ℝ) :
    0 < expMemoryKernel γ τΓ t := by
  rw [expMemoryKernel_apply]
  exact mul_pos (div_pos hγ hτ) (Real.exp_pos _)

/-- The total friction `\int_0^\infty \Gamma(t)\,dt` of the single-component exponential kernel
equals `\gamma` for every `\tau_\Gamma > 0`. -/
theorem integral_expMemoryKernel_Ioi (γ : ℝ) {τΓ : ℝ} (hτ : 0 < τΓ) :
    ∫ t in Ioi (0 : ℝ), expMemoryKernel γ τΓ t = γ := by
  have hfun : (fun t ↦ expMemoryKernel γ τΓ t) =
      fun t ↦ (γ / τΓ) * (t ^ (0 : ℕ) * Real.exp (-(τΓ⁻¹ * t))) := by
    ext t
    rw [expMemoryKernel_apply, pow_zero, one_mul]
    congr 2
    ring
  rw [hfun, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (inv_pos.mpr hτ)]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_div, inv_inv]
  field_simp [hτ.ne']

/-- The Laplace transform `\int_0^\infty e^{-s t} \Gamma(t)\,dt` of the single-component
exponential kernel equals `\gamma / (1 + s \tau_\Gamma)` for `0 < \tau_\Gamma` and
`0 < 1 + s \tau_\Gamma`. -/
theorem laplace_expMemoryKernel_Ioi (γ : ℝ) {τΓ s : ℝ} (hτ : 0 < τΓ) (hs : 0 < 1 + s * τΓ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * expMemoryKernel γ τΓ t = γ / (1 + s * τΓ) := by
  have ha : 0 < s + τΓ⁻¹ := by
    have h1 : (1 + s * τΓ) / τΓ = s + τΓ⁻¹ := by
      field_simp [hτ.ne']
      ring
    rw [← h1]
    exact div_pos hs hτ
  have hfun : (fun t ↦ Real.exp (-s * t) * expMemoryKernel γ τΓ t) =
      fun t ↦ (γ / τΓ) * (t ^ (0 : ℕ) * Real.exp (-((s + τΓ⁻¹) * t))) := by
    ext t
    rw [expMemoryKernel_apply, pow_zero, one_mul]
    calc
      Real.exp (-s * t) * ((γ / τΓ) * Real.exp (-t / τΓ))
          = (γ / τΓ) * (Real.exp (-s * t) * Real.exp (-t / τΓ)) := by ring
      _ = (γ / τΓ) * Real.exp (-s * t + -t / τΓ) := by rw [← Real.exp_add]
      _ = (γ / τΓ) * Real.exp (-((s + τΓ⁻¹) * t)) := by
          congr 2
          field_simp [hτ.ne']
          ring
  rw [hfun, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 ha]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_div]
  field_simp [hτ.ne', hs.ne']
  ring

/-- Inertial relaxation timescale `\tau_{\mathrm{m}} = m / \gamma`. -/
noncomputable def inertiaTime (m γ : ℝ) : ℝ :=
  m / γ

/-- Unfolding of `inertiaTime`. -/
theorem inertiaTime_def : inertiaTime = fun m γ ↦ m / γ := by rfl

/-- Evaluation of `inertiaTime`. -/
@[simp, grind =]
theorem inertiaTime_apply (m γ : ℝ) : inertiaTime m γ = m / γ := by rfl

/-- Diffusive timescale `\tau_{\mathrm{D}} = \gamma L^2 / (k_{\mathrm{B}} T)`. -/
noncomputable def diffusionTime (γ L kBT : ℝ) : ℝ :=
  γ * L ^ 2 / kBT

/-- Unfolding of `diffusionTime`. -/
theorem diffusionTime_def : diffusionTime = fun γ L kBT ↦ γ * L ^ 2 / kBT := by rfl

/-- Evaluation of `diffusionTime`. -/
@[simp, grind =]
theorem diffusionTime_apply (γ L kBT : ℝ) : diffusionTime γ L kBT = γ * L ^ 2 / kBT := by rfl

/-! ### Bistable Quartic Potential and Markovian Embedding Potential -/

/-- Symmetric bistable quartic free-energy potential `U(x) = U_0 ((x / L)^2 - 1)^2` with minima
at `x = \pm L` and barrier height `U_0` at `x = 0`. -/
noncomputable def bistablePotential (U₀ L x : ℝ) : ℝ :=
  U₀ * ((x / L) ^ 2 - 1) ^ 2

/-- Function-level unfolding of `bistablePotential`. -/
theorem bistablePotential_def (U₀ L : ℝ) :
    bistablePotential U₀ L = fun x ↦ U₀ * ((x / L) ^ 2 - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `bistablePotential`. -/
@[simp, grind =]
theorem bistablePotential_apply (U₀ L x : ℝ) :
    bistablePotential U₀ L x = U₀ * ((x / L) ^ 2 - 1) ^ 2 := by rfl

/-- Nonnegativity of `bistablePotential` when `0 \le U_0`. -/
theorem bistablePotential_nonneg {U₀ : ℝ} (hU : 0 ≤ U₀) (L x : ℝ) :
    0 ≤ bistablePotential U₀ L x := by
  rw [bistablePotential_apply]
  exact mul_nonneg hU (sq_nonneg _)

/-- At the barrier top `x = 0`, `U(0) = U_0`. -/
theorem bistablePotential_zero (U₀ L : ℝ) :
    bistablePotential U₀ L 0 = U₀ := by
  simp [bistablePotential_apply]

/-- At the right well minimum `x = L` (`L \ne 0`), `U(L) = 0`. -/
theorem bistablePotential_pos_min (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    bistablePotential U₀ L L = 0 := by
  simp [bistablePotential_apply, div_self hL]

/-- At the left well minimum `x = -L` (`L \ne 0`), `U(-L) = 0`. -/
theorem bistablePotential_neg_min (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    bistablePotential U₀ L (-L) = 0 := by
  simp [bistablePotential_apply, neg_div, div_self hL]

/-- Spatial derivative `U'(x) = (4 U_0 / L^2) x ((x / L)^2 - 1)` of `bistablePotential`. -/
theorem hasDerivAt_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    HasDerivAt (bistablePotential U₀ L) ((4 * U₀ / L ^ 2) * x * ((x / L) ^ 2 - 1)) x := by
  rw [bistablePotential_def]
  have h1 : HasDerivAt (fun t ↦ t / L) (1 / L) x := (hasDerivAt_id x).div_const L
  have h2 : HasDerivAt (fun t ↦ (t / L) ^ 2 - 1) (2 * (x / L) * (1 / L)) x := by
    simpa [pow_one] using (h1.pow 2).sub_const (1 : ℝ)
  have h3 : HasDerivAt (fun t ↦ U₀ * ((t / L) ^ 2 - 1) ^ 2)
      (U₀ * (2 * ((x / L) ^ 2 - 1) * (2 * (x / L) * (1 / L)))) x :=
    ((h2.pow 2).const_mul U₀).congr_deriv (by ring)
  refine h3.congr_deriv ?_
  field_simp [hL]
  ring

/-- Second spatial derivative `U''(x) = (4 U_0 / L^2) (3 (x / L)^2 - 1)` of `bistablePotential`. -/
theorem hasDerivAt_deriv_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ (4 * U₀ / L ^ 2) * t * ((t / L) ^ 2 - 1))
      ((4 * U₀ / L ^ 2) * (3 * (x / L) ^ 2 - 1)) x := by
  have h1 : HasDerivAt (fun t ↦ t / L) (1 / L) x := (hasDerivAt_id x).div_const L
  have h2 : HasDerivAt (fun t ↦ (t / L) ^ 2 - 1) (2 * (x / L) * (1 / L)) x := by
    simpa [pow_one] using (h1.pow 2).sub_const (1 : ℝ)
  have h3 : HasDerivAt (fun t ↦ ((4 * U₀ / L ^ 2) * t) * ((t / L) ^ 2 - 1))
      (((4 * U₀ / L ^ 2) * 1) * ((x / L) ^ 2 - 1) +
        ((4 * U₀ / L ^ 2) * x) * (2 * (x / L) * (1 / L))) x :=
    ((hasDerivAt_id x).const_mul (4 * U₀ / L ^ 2)).mul h2
  refine h3.congr_deriv ?_
  field_simp [hL]
  ring

/-- First spatial derivative `deriv (bistablePotential U₀ L) x = (4 U_0 / L^2) x ((x / L)^2 - 1)`
for `L \ne 0`. -/
theorem deriv_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    deriv (bistablePotential U₀ L) x = (4 * U₀ / L ^ 2) * x * ((x / L) ^ 2 - 1) :=
  (hasDerivAt_bistablePotential U₀ hL x).deriv

/-- Second spatial derivative
`deriv (deriv (bistablePotential U₀ L)) x = (4 U_0 / L^2) (3 (x / L)^2 - 1)` for `L \ne 0`. -/
theorem secondDeriv_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    deriv (deriv (bistablePotential U₀ L)) x = (4 * U₀ / L ^ 2) * (3 * (x / L) ^ 2 - 1) := by
  have hfun : deriv (bistablePotential U₀ L) =
      fun t ↦ (4 * U₀ / L ^ 2) * t * ((t / L) ^ 2 - 1) := by
    ext t
    exact deriv_bistablePotential U₀ hL t
  rw [hfun]
  exact (hasDerivAt_deriv_bistablePotential U₀ hL x).deriv

/-- Barrier-top curvature `U''(0) = -4 U_0 / L^2` at `x = 0` (`L \ne 0`). -/
theorem barrierCurvature_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    deriv (deriv (bistablePotential U₀ L)) 0 = -(4 * U₀ / L ^ 2) := by
  rw [secondDeriv_bistablePotential U₀ hL 0]
  ring

/-- Well-bottom curvature `U''(L) = 8 U_0 / L^2` at `x = L` (`L \ne 0`). -/
theorem wellCurvature_bistablePotential (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    deriv (deriv (bistablePotential U₀ L)) L = 8 * U₀ / L ^ 2 := by
  rw [secondDeriv_bistablePotential U₀ hL L, div_self hL]
  ring

/-- Extended two-coordinate potential `V(x, y) = U(x) + (\gamma / (2 \tau_\Gamma)) (y - x)^2`
coupling the system coordinate `x` to the Markovian bath mode `y` (Appendix A, Eq. `ME`). -/
noncomputable def embeddingPotential (U₀ L γ τΓ x y : ℝ) : ℝ :=
  bistablePotential U₀ L x + (γ / (2 * τΓ)) * (y - x) ^ 2

/-- Unfolding of `embeddingPotential`. -/
theorem embeddingPotential_def (U₀ L γ τΓ : ℝ) :
    embeddingPotential U₀ L γ τΓ =
      fun x y ↦ bistablePotential U₀ L x + (γ / (2 * τΓ)) * (y - x) ^ 2 := by rfl

/-- Evaluation of `embeddingPotential`. -/
@[simp, grind =]
theorem embeddingPotential_apply (U₀ L γ τΓ x y : ℝ) :
    embeddingPotential U₀ L γ τΓ x y =
      bistablePotential U₀ L x + (γ / (2 * τΓ)) * (y - x) ^ 2 := by rfl

/-- Partial derivative `\partial_x V(x, y) = U'(x) - (\gamma / \tau_\Gamma) (y - x)` for
`\tau_\Gamma \ne 0`. -/
theorem hasDerivAt_embeddingPotential_fst (U₀ : ℝ) {L : ℝ} (hL : L ≠ 0)
    (γ : ℝ) {τΓ : ℝ} (hτ : τΓ ≠ 0) (x y : ℝ) :
    HasDerivAt (fun x' ↦ embeddingPotential U₀ L γ τΓ x' y)
      ((4 * U₀ / L ^ 2) * x * ((x / L) ^ 2 - 1) - (γ / τΓ) * (y - x)) x := by
  have h1 := hasDerivAt_bistablePotential U₀ hL x
  have h2 : HasDerivAt (fun x' ↦ y - x') (-1) x := (hasDerivAt_id x).const_sub y
  have h3 : HasDerivAt (fun x' ↦ (γ / (2 * τΓ)) * (y - x') ^ 2)
      ((γ / (2 * τΓ)) * (2 * (y - x) ^ 1 * (-1))) x :=
    (h2.pow 2).const_mul (γ / (2 * τΓ))
  refine (h1.add h3).congr_deriv ?_
  field_simp [hτ]
  ring

/-- Partial derivative `\partial_y V(x, y) = (\gamma / \tau_\Gamma) (y - x)` for
`\tau_\Gamma \ne 0`. -/
theorem hasDerivAt_embeddingPotential_snd (U₀ L γ : ℝ) {τΓ : ℝ} (hτ : τΓ ≠ 0) (x y : ℝ) :
    HasDerivAt (fun y' ↦ embeddingPotential U₀ L γ τΓ x y') ((γ / τΓ) * (y - x)) y := by
  have h1 : HasDerivAt (fun y' ↦ y' - x) 1 y := (hasDerivAt_id y).sub_const x
  have h2 : HasDerivAt (fun y' ↦ (γ / (2 * τΓ)) * (y' - x) ^ 2)
      ((γ / (2 * τΓ)) * (2 * (y - x) ^ 1 * 1)) y :=
    (h1.pow 2).const_mul (γ / (2 * τΓ))
  refine (h2.const_add (bistablePotential U₀ L x)).congr_deriv ?_
  field_simp [hτ]

/-! ### Heaviside Step Function and Multi-Exponential Series -/

/-- Heaviside step function `H(u) = 0` for `u < 0` and `H(u) = 1` for `0 \le u`
(Appendix B, Eq. `It_G`). -/
noncomputable def heavisideStep (u : ℝ) : ℝ :=
  if u < 0 then 0 else 1

/-- Function-level unfolding of `heavisideStep`. -/
theorem heavisideStep_def : heavisideStep = fun u ↦ if u < 0 then 0 else 1 := by rfl

/-- Evaluation of `heavisideStep`. -/
@[simp, grind =]
theorem heavisideStep_apply (u : ℝ) : heavisideStep u = if u < 0 then 0 else 1 := by rfl

/-- `heavisideStep u = 0` when `u < 0`. -/
theorem heavisideStep_of_neg {u : ℝ} (hu : u < 0) : heavisideStep u = 0 := by
  rw [heavisideStep_apply]
  split_ifs
  rfl

/-- `heavisideStep u = 1` when `0 \le u`. -/
theorem heavisideStep_of_nonneg {u : ℝ} (hu : 0 ≤ u) : heavisideStep u = 1 := by
  rw [heavisideStep_apply]
  split_ifs with h
  · exact absurd h (not_lt.mpr hu)
  · rfl

/-- `0 \le heavisideStep u` for all `u \in \mathbb{R}`. -/
theorem heavisideStep_nonneg (u : ℝ) : 0 ≤ heavisideStep u := by
  rw [heavisideStep_apply]
  split_ifs <;> norm_num

/-- `heavisideStep u \le 1` for all `u \in \mathbb{R}`. -/
theorem heavisideStep_le_one (u : ℝ) : heavisideStep u ≤ 1 := by
  rw [heavisideStep_apply]
  split_ifs <;> norm_num

/-- Normalized `N`-component exponential series density for first-to-first passage times
`P_{\mathrm{ffp}}(\tau) = (\sum_n \alpha_n e^{-\tau / \tau^{\mathrm{exp}}_n}) /
(\sum_n \alpha_n \tau^{\mathrm{exp}}_n)` (Eq. `Exp_ffp`). -/
noncomputable def expSeriesFfp {N : ℕ} (α τExp : Fin N → ℝ) (τ : ℝ) : ℝ :=
  (∑ n : Fin N, α n * Real.exp (-τ / τExp n)) / (∑ n : Fin N, α n * τExp n)

/-- Function-level unfolding of `expSeriesFfp`. -/
theorem expSeriesFfp_def {N : ℕ} (α τExp : Fin N → ℝ) :
    expSeriesFfp α τExp =
      fun τ ↦ (∑ n : Fin N, α n * Real.exp (-τ / τExp n)) /
        (∑ n : Fin N, α n * τExp n) := by rfl

/-- Pointwise evaluation of `expSeriesFfp`. -/
@[simp, grind =]
theorem expSeriesFfp_apply {N : ℕ} (α τExp : Fin N → ℝ) (τ : ℝ) :
    expSeriesFfp α τExp τ =
      (∑ n : Fin N, α n * Real.exp (-τ / τExp n)) /
        (∑ n : Fin N, α n * τExp n) := by rfl

/-- Normalized `N`-component exponential series density for all-to-first passage times
`P_{\mathrm{afp}}(\tau) = (\sum_n \alpha_n \tau^{\mathrm{exp}}_n e^{-\tau / \tau^{\mathrm{exp}}_n})
/ (\sum_n \alpha_n (\tau^{\mathrm{exp}}_n)^2)` (Eq. `Exp_afp`). -/
noncomputable def expSeriesAfp {N : ℕ} (α τExp : Fin N → ℝ) (τ : ℝ) : ℝ :=
  (∑ n : Fin N, α n * τExp n * Real.exp (-τ / τExp n)) / (∑ n : Fin N, α n * τExp n ^ 2)

/-- Function-level unfolding of `expSeriesAfp`. -/
theorem expSeriesAfp_def {N : ℕ} (α τExp : Fin N → ℝ) :
    expSeriesAfp α τExp = fun τ ↦
      (∑ n : Fin N, α n * τExp n * Real.exp (-τ / τExp n)) /
        (∑ n : Fin N, α n * τExp n ^ 2) := by rfl

/-- Pointwise evaluation of `expSeriesAfp`. -/
@[simp, grind =]
theorem expSeriesAfp_apply {N : ℕ} (α τExp : Fin N → ℝ) (τ : ℝ) :
    expSeriesAfp α τExp τ =
      (∑ n : Fin N, α n * τExp n * Real.exp (-τ / τExp n)) /
        (∑ n : Fin N, α n * τExp n ^ 2) := by rfl

/-! ### Grote–Hynes Characteristic Cubic and Barrier-Crossing Time -/

/-- Grote–Hynes characteristic cubic polynomial
`P_{\mathrm{GH}}(\lambda) = \tau_\Gamma \tau_{\mathrm{m}} \lambda^3 + \tau_{\mathrm{m}} \lambda^2
+ (1 - \tau_\Gamma \tau_{\mathrm{m}} \omega_{\mathrm{b}}^2) \lambda
- \tau_{\mathrm{m}} \omega_{\mathrm{b}}^2`, whose unique positive root `\lambda_{\mathrm{GH}} > 0`
solves `\lambda^2 + \lambda \hat{\Gamma}(\lambda)/m = \omega_{\mathrm{b}}^2` for a single-component
exponential memory kernel. -/
noncomputable def groteHynesPoly (τΓ τm ωb lam : ℝ) : ℝ :=
  τΓ * τm * lam ^ 3 + τm * lam ^ 2 + (1 - τΓ * τm * ωb ^ 2) * lam - τm * ωb ^ 2

/-- Function-level unfolding of `groteHynesPoly`. -/
theorem groteHynesPoly_def (τΓ τm ωb : ℝ) :
    groteHynesPoly τΓ τm ωb = fun lam ↦
      τΓ * τm * lam ^ 3 + τm * lam ^ 2 +
        (1 - τΓ * τm * ωb ^ 2) * lam - τm * ωb ^ 2 := by rfl

/-- Pointwise evaluation of `groteHynesPoly`. -/
@[simp, grind =]
theorem groteHynesPoly_apply (τΓ τm ωb lam : ℝ) :
    groteHynesPoly τΓ τm ωb lam =
      τΓ * τm * lam ^ 3 + τm * lam ^ 2 +
        (1 - τΓ * τm * ωb ^ 2) * lam - τm * ωb ^ 2 := by rfl

/-- Grote–Hynes predicted barrier-crossing reaction time
`\tau_{\mathrm{GH}} = (2\pi / \omega_0) (\omega_{\mathrm{b}} / \lambda_{\mathrm{GH}})
\exp(U_0 / (k_{\mathrm{B}} T))` (Fig. `Fig_3` and Section *Results*). -/
noncomputable def groteHynesTime (ω₀ ωb lam U₀ kBT : ℝ) : ℝ :=
  (2 * Real.pi / ω₀) * (ωb / lam) * Real.exp (U₀ / kBT)

/-- Unfolding of `groteHynesTime`. -/
theorem groteHynesTime_def :
    groteHynesTime = fun ω₀ ωb lam U₀ kBT ↦
      (2 * Real.pi / ω₀) * (ωb / lam) * Real.exp (U₀ / kBT) := by rfl

/-- Evaluation of `groteHynesTime`. -/
@[simp, grind =]
theorem groteHynesTime_apply (ω₀ ωb lam U₀ kBT : ℝ) :
    groteHynesTime ω₀ ωb lam U₀ kBT =
      (2 * Real.pi / ω₀) * (ωb / lam) * Real.exp (U₀ / kBT) := by rfl

end Papers.arxiv_2403_06604
