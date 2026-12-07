module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Gugat, "New Lyapunov functions for systems with source terms", arXiv:2410.00671v1,
https://arxiv.org/abs/2410.00671. Original paper copyright (c) 2024 Martin Gugat, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Quasilinear 2×2 Diagonal Hyperbolic Balance Law Systems

This module formalizes the $2 \times 2$ diagonal quasilinear hyperbolic balance law system with
linear boundary feedback controls and weighted quadratic Lyapunov functionals from Sections 7--8
(`main.tex:1655-2559`) of Martin Gugat, *New Lyapunov functions for systems with source terms*
(`arXiv:2410.00671v1`), together with exact time differentiation, integration by parts, coercivity
bounds, exponential Grönwall decay, and monotonicity on $[0, T]$.

## Main declarations

- **Classical solutions and speed bounds**:
  - `HyperbolicBalance.IsClassicalQuasilinearSol`,
    `HyperbolicBalance.isClassicalQuasilinearSol_def`,
    `HyperbolicBalance.isClassicalQuasilinearSol_iff`,
    `HyperbolicBalance.isClassicalQuasilinearSol_zero`,
    `HyperbolicBalance.isClassicalQuasilinearSol_exp_witness`.
  - `HyperbolicBalance.HasQuasilinearSpeedBounds`,
    `HyperbolicBalance.hasQuasilinearSpeedBounds_def`,
    `HyperbolicBalance.hasQuasilinearSpeedBounds_iff`,
    `HyperbolicBalance.hasQuasilinearSpeedBounds_of_contDiffOn`,
    `HyperbolicBalance.hasQuasilinearSpeedBounds_of_const`.
- **Source-term bounds**:
  - `HyperbolicBalance.HasLinearSourceUpperBound`,
    `HyperbolicBalance.hasLinearSourceUpperBound_def`,
    `HyperbolicBalance.hasLinearSourceUpperBound_iff`,
    `HyperbolicBalance.hasLinearSourceUpperBound_zero`.
  - `HyperbolicBalance.HasDestabilizingSourceLowerBound`,
    `HyperbolicBalance.hasDestabilizingSourceLowerBound_def`,
    `HyperbolicBalance.hasDestabilizingSourceLowerBound_iff`,
    `HyperbolicBalance.hasDestabilizingSourceLowerBound_linear`.
- **Weighted Lyapunov functional, coercivity, differentiation, Grönwall decay, and monotonicity**:
  - `HyperbolicBalance.quasilinearLyapunov`, `HyperbolicBalance.quasilinearLyapunov_def`,
    `HyperbolicBalance.quasilinearLyapunov_apply`,
    `HyperbolicBalance.quasilinearEnergyL2`, `HyperbolicBalance.quasilinearEnergyL2_def`,
    `HyperbolicBalance.quasilinearEnergyL2_apply`,
    `HyperbolicBalance.quasilinearLyapunov_const_one`,
    `HyperbolicBalance.quasilinearEnergyL2_nonneg`,
    `HyperbolicBalance.quasilinearLyapunov_nonneg`,
    `HyperbolicBalance.quasilinearLyapunov_le_of_le`,
    `HyperbolicBalance.le_quasilinearLyapunov_of_le`,
    `HyperbolicBalance.quasilinearEnergyL2_le_of_le`,
    `HyperbolicBalance.hasDerivWithinAt_quasilinearLyapunov`,
    `HyperbolicBalance.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`,
    `HyperbolicBalance.monotoneOn_Icc_of_hasDerivWithinAt_nonneg`.

## Source correspondence

- `main.tex`, Sections 7--8 (`main.tex:1655-2559`):
  - Eqs. (17)--(19) (`main.tex:1671,1703,1708`):
    `HyperbolicBalance.IsClassicalQuasilinearSol`.
  - Eqs. (20)--(21) (`main.tex:1722,1727`):
    `HyperbolicBalance.HasQuasilinearSpeedBounds`.
  - Eq. (22) (`main.tex:1739`): `HyperbolicBalance.HasLinearSourceUpperBound`.
  - Eq. (30) (`main.tex:2176`): `HyperbolicBalance.HasDestabilizingSourceLowerBound`.
  - Eq. (23) (`main.tex:1747`) and the Lyapunov differentiation / integration-by-parts identity:
    `HyperbolicBalance.quasilinearLyapunov`, `HyperbolicBalance.quasilinearEnergyL2`,
    `HyperbolicBalance.hasDerivWithinAt_quasilinearLyapunov`,
    `HyperbolicBalance.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`,
    `HyperbolicBalance.monotoneOn_Icc_of_hasDerivWithinAt_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. Classical Solutions of the Quasilinear 2×2 Balance Law System -/

section SystemDefinition

/-- Classical $C^1$ solution on $[0, T] \times [0, L]$ of the $2 \times 2$ diagonal quasilinear
hyperbolic balance law system
$$\partial_t \delta_+ + \lambda_+(\delta_+, \delta_-) \partial_x \delta_+
  = G_+(\delta_+, \delta_-),$$
$$\partial_t \delta_- + \lambda_-(\delta_+, \delta_-) \partial_x \delta_-
  = G_-(\delta_+, \delta_-)$$
with linear boundary feedback controls $\delta_+(t, 0) = k_0 \delta_-(t, 0)$ and
$\delta_-(t, L) = k_L \delta_+(t, L)$. -/
def IsClassicalQuasilinearSol (L T : ℝ) (lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ)
    (k₀ kL : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) : Prop :=
  (0 < L ∧ 0 ≤ T) ∧
    ContDiffOn ℝ 1 (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) ∧
    ContDiffOn ℝ 1 (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun s ↦ δPlus s x)
        (-lamPlus (δPlus t x) (δMinus t x) *
            derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x +
          GPlus (δPlus t x) (δMinus t x))
        (Icc 0 T) t ∧
      HasDerivWithinAt (fun s ↦ δMinus s x)
        (-lamMinus (δPlus t x) (δMinus t x) *
            derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x +
          GMinus (δPlus t x) (δMinus t x))
        (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, δPlus t 0 = k₀ * δMinus t 0 ∧ δMinus t L = kL * δPlus t L)

/-- Defining equality for `HyperbolicBalance.IsClassicalQuasilinearSol`. -/
theorem isClassicalQuasilinearSol_def (L T : ℝ) (lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ)
    (k₀ kL : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) :
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus =
      ((0 < L ∧ 0 ≤ T) ∧
        ContDiffOn ℝ 1 (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) ∧
        ContDiffOn ℝ 1 (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          HasDerivWithinAt (fun s ↦ δPlus s x)
            (-lamPlus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x +
              GPlus (δPlus t x) (δMinus t x))
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun s ↦ δMinus s x)
            (-lamMinus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x +
              GMinus (δPlus t x) (δMinus t x))
            (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, δPlus t 0 = k₀ * δMinus t 0 ∧ δMinus t L = kL * δPlus t L)) :=
  by rw [IsClassicalQuasilinearSol]

/-- Unfolding characterization of `HyperbolicBalance.IsClassicalQuasilinearSol`. -/
@[simp, grind =]
theorem isClassicalQuasilinearSol_iff {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ}
    {k₀ kL : ℝ} {δPlus δMinus : ℝ → ℝ → ℝ} :
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus ↔
      (0 < L ∧ 0 ≤ T) ∧
        ContDiffOn ℝ 1 (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) ∧
        ContDiffOn ℝ 1 (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          HasDerivWithinAt (fun s ↦ δPlus s x)
            (-lamPlus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x +
              GPlus (δPlus t x) (δMinus t x))
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun s ↦ δMinus s x)
            (-lamMinus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x +
              GMinus (δPlus t x) (δMinus t x))
            (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, δPlus t 0 = k₀ * δMinus t 0 ∧ δMinus t L = kL * δPlus t L) :=
  by rw [isClassicalQuasilinearSol_def]

section Projections

variable {L T : ℝ} {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ}
  {k₀ kL : ℝ} {δPlus δMinus : ℝ → ℝ → ℝ}

/-- Strict positivity of the spatial domain length `L`. -/
theorem IsClassicalQuasilinearSol.pos_L
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    0 < L :=
  h.1.1

/-- Nonnegativity of the time horizon `T`. -/
theorem IsClassicalQuasilinearSol.nonneg_T
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    0 ≤ T :=
  h.1.2

/-- Joint $C^1$ regularity of $\delta_+$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.contDiffOn_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    ContDiffOn ℝ 1 (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) :=
  h.2.1

/-- Joint $C^1$ regularity of $\delta_-$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.contDiffOn_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    ContDiffOn ℝ 1 (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) :=
  h.2.2.1

/-- Pointwise PDE identity for $\delta_+$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.pde_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun s ↦ δPlus s x)
      (-lamPlus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x +
        GPlus (δPlus t x) (δMinus t x))
      (Icc 0 T) t :=
  (h.2.2.2.1 t ht x hx).1

/-- Pointwise PDE identity for $\delta_-$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.pde_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun s ↦ δMinus s x)
      (-lamMinus (δPlus t x) (δMinus t x) * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x +
        GMinus (δPlus t x) (δMinus t x))
      (Icc 0 T) t :=
  (h.2.2.2.1 t ht x hx).2

/-- Boundary feedback condition $\delta_+(t, 0) = k_0 \delta_-(t, 0)$ at $x = 0$. -/
theorem IsClassicalQuasilinearSol.bc_zero
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : δPlus t 0 = k₀ * δMinus t 0 :=
  (h.2.2.2.2 t ht).1

/-- Boundary feedback condition $\delta_-(t, L) = k_L \delta_+(t, L)$ at $x = L$. -/
theorem IsClassicalQuasilinearSol.bc_L
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : δMinus t L = kL * δPlus t L :=
  (h.2.2.2.2 t ht).2

/-- Joint continuity of $\delta_+$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    ContinuousOn (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L) :=
  h.contDiffOn_plus.continuousOn

/-- Joint continuity of $\delta_-$ on $[0, T] \times [0, L]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus) :
    ContinuousOn (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L) :=
  h.contDiffOn_minus.continuousOn

private lemma contDiffOn_slice_snd {δ : ℝ → ℝ → ℝ} {T L t : ℝ}
    (hδ : ContDiffOn ℝ 1 (Function.uncurry δ) (Icc 0 T ×ˢ Icc 0 L)) (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ 1 (fun y ↦ δ t y) (Icc 0 L) := by
  have hmap : MapsTo (fun y ↦ (t, y)) (Icc 0 L) (Icc 0 T ×ˢ Icc 0 L) :=
    fun _ hy ↦ ⟨ht, hy⟩
  have hprod : ContDiff ℝ 1 (fun y : ℝ ↦ (t, y)) := contDiff_const.prodMk contDiff_id
  exact hδ.comp hprod.contDiffOn hmap

/-- Spatial slice $x \mapsto \delta_+(t, x)$ is $C^1$ on $[0, L]$ for each $t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.contDiffOn_slice_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffOn ℝ 1 (fun y ↦ δPlus t y) (Icc 0 L) :=
  contDiffOn_slice_snd h.contDiffOn_plus ht

/-- Spatial slice $x \mapsto \delta_-(t, x)$ is $C^1$ on $[0, L]$ for each $t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.contDiffOn_slice_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffOn ℝ 1 (fun y ↦ δMinus t y) (Icc 0 L) :=
  contDiffOn_slice_snd h.contDiffOn_minus ht

/-- Spatial slice $x \mapsto \delta_+(t, x)$ is continuous on $[0, L]$ for each $t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_slice_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun y ↦ δPlus t y) (Icc 0 L) :=
  (h.contDiffOn_slice_plus ht).continuousOn

/-- Spatial slice $x \mapsto \delta_-(t, x)$ is continuous on $[0, L]$ for each $t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_slice_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (fun y ↦ δMinus t y) (Icc 0 L) :=
  (h.contDiffOn_slice_minus ht).continuousOn

/-- Spatial derivative $x \mapsto \partial_x \delta_+(t, x)$ is continuous on $[0, L]$ for each
$t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_derivWithin_plus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x) (Icc 0 L) :=
  (h.contDiffOn_slice_plus ht).continuousOn_derivWithin (uniqueDiffOn_Icc h.pos_L) le_rfl

/-- Spatial derivative $x \mapsto \partial_x \delta_-(t, x)$ is continuous on $[0, L]$ for each
$t \in [0, T]$. -/
theorem IsClassicalQuasilinearSol.continuousOn_derivWithin_minus
    (h : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun x ↦ derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x) (Icc 0 L) :=
  (h.contDiffOn_slice_minus ht).continuousOn_derivWithin (uniqueDiffOn_Icc h.pos_L) le_rfl

end Projections

/-- The identically zero state `(0, 0)` is a classical quasilinear solution whenever `GPlus 0 0 = 0`
and `GMinus 0 0 = 0`. -/
theorem isClassicalQuasilinearSol_zero {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ) (k₀ kL : ℝ)
    (hGPlus : GPlus 0 0 = 0) (hGMinus : GMinus 0 0 = 0) :
    IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨⟨hL, hT⟩, contDiffOn_const, contDiffOn_const, fun t _ x _ ↦ ?_, fun _ _ ↦ ?_⟩
  · have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 T) t :=
      hasDerivWithinAt_const t (Icc 0 T) 0
    have hdx : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 L) x = 0 := by
      rw [derivWithin_fun_const, Pi.zero_apply]
    refine ⟨?_, ?_⟩
    · simpa [hdx, hGPlus] using hd
    · simpa [hdx, hGMinus] using hd
  · simp

/-- Explicit nontrivial decaying classical solution witness `(exp (-t + x / 2), exp (-t - x / 2))`
for unit characteristic speeds `(1, -1)` and linear damping `GPlus u v = -(1 / 2) u`,
`GMinus u v = -(1 / 2) v`, with boundary gains `k₀ = 1` and `kL = exp (-L)`. -/
theorem isClassicalQuasilinearSol_exp_witness {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    IsClassicalQuasilinearSol L T (fun _ _ ↦ 1) (fun _ _ ↦ -1)
      (fun u _ ↦ -(1 / 2 : ℝ) * u) (fun _ v ↦ -(1 / 2 : ℝ) * v) 1 (Real.exp (-L))
      (fun t x ↦ Real.exp (-t + x / 2)) (fun t x ↦ Real.exp (-t - x / 2)) := by
  have hc1 : ContDiff ℝ 1 (Function.uncurry fun t x : ℝ ↦ Real.exp (-t + x / 2)) :=
    Real.contDiff_exp.comp (contDiff_fst.neg.add (contDiff_snd.div_const 2))
  have hc2 : ContDiff ℝ 1 (Function.uncurry fun t x : ℝ ↦ Real.exp (-t - x / 2)) :=
    Real.contDiff_exp.comp (contDiff_fst.neg.sub (contDiff_snd.div_const 2))
  refine ⟨⟨hL, hT⟩, hc1.contDiffOn, hc2.contDiffOn, fun t _ x hx ↦ ?_, fun t _ ↦ ?_⟩
  · have hdt1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s + x / 2))
        ((-1 : ℝ) * Real.exp (-t + x / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s + x / 2) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).neg.add_const (x / 2)
      simpa [mul_comm] using hlin.exp
    have hdt2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s - x / 2))
        ((-1 : ℝ) * Real.exp (-t - x / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s - x / 2) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).neg.sub_const (x / 2)
      simpa [mul_comm] using hlin.exp
    have hdx1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-t + y / 2))
        ((1 / 2 : ℝ) * Real.exp (-t + x / 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -t + y / 2) (1 / 2 : ℝ) x := by
        simpa [div_eq_mul_inv] using HasDerivAt.const_add (-t) ((hasDerivAt_id x).div_const 2)
      simpa [mul_comm] using hlin.exp
    have hdx2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-t - y / 2))
        (-(1 / 2 : ℝ) * Real.exp (-t - x / 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -t - y / 2) (-(1 / 2 : ℝ)) x := by
        simpa [div_eq_mul_inv] using HasDerivAt.const_sub (-t) ((hasDerivAt_id x).div_const 2)
      simpa [mul_comm] using hlin.exp
    have hux : UniqueDiffWithinAt ℝ (Icc 0 L) x := uniqueDiffOn_Icc hL x hx
    rw [hdx1.hasDerivWithinAt.derivWithin hux, hdx2.hasDerivWithinAt.derivWithin hux]
    refine ⟨?_, ?_⟩
    · exact hdt1.hasDerivWithinAt.congr_deriv (by ring)
    · exact hdt2.hasDerivWithinAt.congr_deriv (by ring)
  · refine ⟨by simp, ?_⟩
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)

end SystemDefinition

/-! ### 2. Characteristic Speed Bounds and Spatial Gradient Assumption -/

section SpeedBounds

/-- Uniform hyperbolicity speed bounds Eq. (21) and spatial gradient bound
Eq. (20) (`main.tex:1722-1737`) for the characteristic speeds $\lambda_+(\delta)$ and
$\lambda_-(\delta)$ on $[0, T] \times [0, L]$. -/
def HasQuasilinearSpeedBounds (L T c d ε₀ : ℝ) (lamPlus lamMinus : ℝ → ℝ → ℝ)
    (δPlus δMinus : ℝ → ℝ → ℝ) : Prop :=
  (0 < c ∧ c ≤ d ∧ 0 ≤ ε₀) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      (c ≤ lamPlus (δPlus t x) (δMinus t x) ∧ lamPlus (δPlus t x) (δMinus t x) ≤ d) ∧
      (-d ≤ lamMinus (δPlus t x) (δMinus t x) ∧ lamMinus (δPlus t x) (δMinus t x) ≤ -c)) ∧
    (∀ t ∈ Icc 0 T,
      ContinuousOn (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
      ContinuousOn (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
      ∀ x ∈ Icc 0 L,
        (HasDerivWithinAt (fun y ↦ lamPlus (δPlus t y) (δMinus t y))
          (derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) (Icc 0 L) x ∧
          |derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀) ∧
        (HasDerivWithinAt (fun y ↦ lamMinus (δPlus t y) (δMinus t y))
          (derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) (Icc 0 L) x ∧
          |derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀))

/-- Defining equality for `HyperbolicBalance.HasQuasilinearSpeedBounds`. -/
theorem hasQuasilinearSpeedBounds_def (L T c d ε₀ : ℝ) (lamPlus lamMinus : ℝ → ℝ → ℝ)
    (δPlus δMinus : ℝ → ℝ → ℝ) :
    HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus =
      ((0 < c ∧ c ≤ d ∧ 0 ≤ ε₀) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          (c ≤ lamPlus (δPlus t x) (δMinus t x) ∧ lamPlus (δPlus t x) (δMinus t x) ≤ d) ∧
          (-d ≤ lamMinus (δPlus t x) (δMinus t x) ∧ lamMinus (δPlus t x) (δMinus t x) ≤ -c)) ∧
        (∀ t ∈ Icc 0 T,
          ContinuousOn (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
          ContinuousOn (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
          ∀ x ∈ Icc 0 L,
            (HasDerivWithinAt (fun y ↦ lamPlus (δPlus t y) (δMinus t y))
              (derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
              (Icc 0 L) x ∧
              |derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀) ∧
            (HasDerivWithinAt (fun y ↦ lamMinus (δPlus t y) (δMinus t y))
              (derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
              (Icc 0 L) x ∧
              |derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀))) :=
  by rw [HasQuasilinearSpeedBounds]

/-- Unfolding characterization of `HyperbolicBalance.HasQuasilinearSpeedBounds`. -/
@[simp, grind =]
theorem hasQuasilinearSpeedBounds_iff {L T c d ε₀ : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} :
    HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus ↔
      (0 < c ∧ c ≤ d ∧ 0 ≤ ε₀) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          (c ≤ lamPlus (δPlus t x) (δMinus t x) ∧ lamPlus (δPlus t x) (δMinus t x) ≤ d) ∧
          (-d ≤ lamMinus (δPlus t x) (δMinus t x) ∧ lamMinus (δPlus t x) (δMinus t x) ≤ -c)) ∧
        (∀ t ∈ Icc 0 T,
          ContinuousOn (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
          ContinuousOn (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) ∧
          ∀ x ∈ Icc 0 L,
            (HasDerivWithinAt (fun y ↦ lamPlus (δPlus t y) (δMinus t y))
              (derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
              (Icc 0 L) x ∧
              |derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀) ∧
            (HasDerivWithinAt (fun y ↦ lamMinus (δPlus t y) (δMinus t y))
              (derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
              (Icc 0 L) x ∧
              |derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀)) :=
  by rw [hasQuasilinearSpeedBounds_def]

section SpeedProjections

variable {L T c d ε₀ : ℝ} {lamPlus lamMinus : ℝ → ℝ → ℝ} {δPlus δMinus : ℝ → ℝ → ℝ}

/-- Strict positivity of the lower speed bound `c`. -/
theorem HasQuasilinearSpeedBounds.pos_c
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus) : 0 < c :=
  h.1.1

/-- Ordering `c ≤ d` of the characteristic speed bounds. -/
theorem HasQuasilinearSpeedBounds.c_le_d
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus) : c ≤ d :=
  h.1.2.1

/-- Nonnegativity of the spatial gradient bound `ε₀`. -/
theorem HasQuasilinearSpeedBounds.nonneg_eps
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus) : 0 ≤ ε₀ :=
  h.1.2.2

/-- Two-sided bounds `c ≤ λ₊(δ(t, x)) ≤ d` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.lamPlus_bounds
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    c ≤ lamPlus (δPlus t x) (δMinus t x) ∧ lamPlus (δPlus t x) (δMinus t x) ≤ d :=
  (h.2.1 t ht x hx).1

/-- Two-sided bounds `-d ≤ λ₋(δ(t, x)) ≤ -c` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.lamMinus_bounds
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    -d ≤ lamMinus (δPlus t x) (δMinus t x) ∧ lamMinus (δPlus t x) (δMinus t x) ≤ -c :=
  (h.2.1 t ht x hx).2

/-- Strict positivity `0 < λ₊(δ(t, x))` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.pos_lamPlus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 < lamPlus (δPlus t x) (δMinus t x) :=
  h.pos_c.trans_le (h.lamPlus_bounds ht hx).1

/-- Strict negativity `λ₋(δ(t, x)) < 0` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.neg_lamMinus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    lamMinus (δPlus t x) (δMinus t x) < 0 :=
  (h.lamMinus_bounds ht hx).2.trans_lt (neg_lt_zero.mpr h.pos_c)

/-- Lower bound `c ≤ -λ₋(δ(t, x))` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.c_le_neg_lamMinus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    c ≤ -lamMinus (δPlus t x) (δMinus t x) :=
  le_neg.mpr (h.lamMinus_bounds ht hx).2

/-- Upper bound `-λ₋(δ(t, x)) ≤ d` on `[0, T] × [0, L]`. -/
theorem HasQuasilinearSpeedBounds.neg_lamMinus_le_d
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    -lamMinus (δPlus t x) (δMinus t x) ≤ d :=
  neg_le.mpr (h.lamMinus_bounds ht hx).1

/-- Spatial continuity of `y ↦ λ₊(δ₊(t, y), δ₋(t, y))` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.continuousOn_lamPlus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) :=
  (h.2.2 t ht).1

/-- Spatial continuity of `y ↦ λ₋(δ₊(t, y), δ₋(t, y))` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.continuousOn_lamMinus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) :=
  (h.2.2 t ht).2.1

/-- Spatial differentiability within `[0, L]` of `y ↦ λ₊(δ₊(t, y), δ₋(t, y))`. -/
theorem HasQuasilinearSpeedBounds.hasDerivWithinAt_lamPlus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ lamPlus (δPlus t y) (δMinus t y))
      (derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) (Icc 0 L) x :=
  ((h.2.2 t ht).2.2 x hx).1.1

/-- Spatial gradient bound `|∂ₓ(λ₊(δ(t, x)))| ≤ ε₀` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.abs_derivWithin_lamPlus_le
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀ :=
  ((h.2.2 t ht).2.2 x hx).1.2

/-- Spatial differentiability within `[0, L]` of `y ↦ λ₋(δ₊(t, y), δ₋(t, y))`. -/
theorem HasQuasilinearSpeedBounds.hasDerivWithinAt_lamMinus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (fun y ↦ lamMinus (δPlus t y) (δMinus t y))
      (derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) (Icc 0 L) x :=
  ((h.2.2 t ht).2.2 x hx).2.1

/-- Spatial gradient bound `|∂ₓ(λ₋(δ(t, x)))| ≤ ε₀` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.abs_derivWithin_lamMinus_le
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀ :=
  ((h.2.2 t ht).2.2 x hx).2.2

private lemma intervalIntegrable_derivWithin_Icc_of_bound {g : ℝ → ℝ} {L B : ℝ}
    (hL : 0 ≤ L) (hbound : ∀ x ∈ Icc 0 L, |derivWithin g (Icc 0 L) x| ≤ B) :
    IntervalIntegrable (derivWithin g (Icc 0 L)) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  have hneL : ∀ᵐ x : ℝ ∂volume, x ≠ L := by simp [ae_iff, measure_singleton]
  have hae : derivWithin g (Icc 0 L) =ᵐ[volume.restrict (Ioc 0 L)] deriv g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hneL] with x hx hne
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hne))
  have hmeas : AEStronglyMeasurable (derivWithin g (Icc 0 L)) (volume.restrict (Ioc 0 L)) :=
    (aestronglyMeasurable_deriv g _).congr hae.symm
  refine Integrable.mono' (integrableOn_const (C := B) measure_Ioc_lt_top.ne eNorm_ne_top)
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [Real.norm_eq_abs] using hbound x (Ioc_subset_Icc_self hx)

/-- Interval integrability of `x ↦ ∂ₓ(λ₊(δ(t, x)))` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.intervalIntegrable_derivWithin_lamPlus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
      volume 0 L :=
  intervalIntegrable_derivWithin_Icc_of_bound hL fun _ hx ↦ h.abs_derivWithin_lamPlus_le ht hx

/-- Interval integrability of `x ↦ ∂ₓ(λ₋(δ(t, x)))` on `[0, L]`. -/
theorem HasQuasilinearSpeedBounds.intervalIntegrable_derivWithin_lamMinus
    (h : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable
      (fun x ↦ derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x)
      volume 0 L :=
  intervalIntegrable_derivWithin_Icc_of_bound hL fun _ hx ↦ h.abs_derivWithin_lamMinus_le ht hx

end SpeedProjections

/-- Convenient constructor for `HasQuasilinearSpeedBounds` when `λ₊, λ₋` are $C^1$ on a set
`S ⊆ ℝ × ℝ` containing the solution trajectory `(δ₊(t, x), δ₋(t, x))` on `[0, T] × [0, L]`. -/
theorem hasQuasilinearSpeedBounds_of_contDiffOn {L T c d ε₀ : ℝ}
    {lamPlus lamMinus : ℝ → ℝ → ℝ} {δPlus δMinus : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hc : 0 < c) (hcd : c ≤ d) (hε : 0 ≤ ε₀)
    (hδPlus : ContDiffOn ℝ 1 (Function.uncurry δPlus) (Icc 0 T ×ˢ Icc 0 L))
    (hδMinus : ContDiffOn ℝ 1 (Function.uncurry δMinus) (Icc 0 T ×ˢ Icc 0 L))
    (hlamPlus : ContDiffOn ℝ 1 (Function.uncurry lamPlus) S)
    (hlamMinus : ContDiffOn ℝ 1 (Function.uncurry lamMinus) S)
    (hmaps : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, (δPlus t x, δMinus t x) ∈ S)
    (hbnd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      (c ≤ lamPlus (δPlus t x) (δMinus t x) ∧ lamPlus (δPlus t x) (δMinus t x) ≤ d) ∧
      (-d ≤ lamMinus (δPlus t x) (δMinus t x) ∧ lamMinus (δPlus t x) (δMinus t x) ≤ -c))
    (hgrad : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      |derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀ ∧
      |derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x| ≤ ε₀) :
    HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus := by
  refine ⟨⟨hc, hcd, hε⟩, hbnd, fun t ht ↦ ?_⟩
  have hγ : ContDiffOn ℝ 1 (fun y ↦ (δPlus t y, δMinus t y)) (Icc 0 L) :=
    (contDiffOn_slice_snd hδPlus ht).prodMk (contDiffOn_slice_snd hδMinus ht)
  have hcompPlus : ContDiffOn ℝ 1 (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) :=
    hlamPlus.comp hγ fun y hy ↦ hmaps t ht y hy
  have hcompMinus : ContDiffOn ℝ 1 (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) :=
    hlamMinus.comp hγ fun y hy ↦ hmaps t ht y hy
  refine ⟨hcompPlus.continuousOn, hcompMinus.continuousOn, fun x hx ↦ ?_⟩
  exact ⟨⟨(hcompPlus.differentiableOn one_ne_zero x hx).hasDerivWithinAt, (hgrad t ht x hx).1⟩,
    ⟨(hcompMinus.differentiableOn one_ne_zero x hx).hasDerivWithinAt, (hgrad t ht x hx).2⟩⟩

/-- Constructor for `HasQuasilinearSpeedBounds` in the case of constant characteristic speeds
`λ₊(u, v) = lamPlus₀` and `λ₋(u, v) = lamMinus₀`. -/
theorem hasQuasilinearSpeedBounds_of_const {L T c d ε₀ lamPlus₀ lamMinus₀ : ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} (hc : 0 < c) (hcd : c ≤ d) (hε : 0 ≤ ε₀)
    (hplus : c ≤ lamPlus₀ ∧ lamPlus₀ ≤ d) (hminus : -d ≤ lamMinus₀ ∧ lamMinus₀ ≤ -c) :
    HasQuasilinearSpeedBounds L T c d ε₀ (fun _ _ ↦ lamPlus₀) (fun _ _ ↦ lamMinus₀)
      δPlus δMinus := by
  refine ⟨⟨hc, hcd, hε⟩, fun _ _ _ _ ↦ ⟨hplus, hminus⟩, fun _ _ ↦ ?_⟩
  refine ⟨continuousOn_const, continuousOn_const, fun x _ ↦ ?_⟩
  have hconst : ∀ (a : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ a) (derivWithin (fun _ : ℝ ↦ a) (Icc 0 L) x) (Icc 0 L) x ∧
        |derivWithin (fun _ : ℝ ↦ a) (Icc 0 L) x| ≤ ε₀ := fun a ↦ by
    have hzero : derivWithin (fun _ : ℝ ↦ a) (Icc 0 L) x = 0 := by
      rw [derivWithin_fun_const, Pi.zero_apply]
    have hd : HasDerivWithinAt (fun _ : ℝ ↦ a) 0 (Icc 0 L) x :=
      hasDerivWithinAt_const x (Icc 0 L) a
    exact ⟨hd.congr_deriv hzero.symm, by simpa [hzero] using hε⟩
  exact ⟨hconst lamPlus₀, hconst lamMinus₀⟩

end SpeedBounds

/-! ### 3. Source-Term Upper and Destabilizing Lower Bounds -/

section SourceBounds

/-- Linear upper growth bound Eq. (22) (`main.tex:1739`) on the source terms:
$|G_\pm(u, v)| \le M (|u| + |v|)$ with $M \ge 0$. -/
def HasLinearSourceUpperBound (M : ℝ) (GPlus GMinus : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ M ∧ ∀ u v, |GPlus u v| ≤ M * (|u| + |v|) ∧ |GMinus u v| ≤ M * (|u| + |v|)

/-- Defining equality for `HyperbolicBalance.HasLinearSourceUpperBound`. -/
theorem hasLinearSourceUpperBound_def (M : ℝ) (GPlus GMinus : ℝ → ℝ → ℝ) :
    HasLinearSourceUpperBound M GPlus GMinus =
      (0 ≤ M ∧ ∀ u v, |GPlus u v| ≤ M * (|u| + |v|) ∧ |GMinus u v| ≤ M * (|u| + |v|)) :=
  by rw [HasLinearSourceUpperBound]

/-- Unfolding characterization of `HyperbolicBalance.HasLinearSourceUpperBound`. -/
@[simp, grind =]
theorem hasLinearSourceUpperBound_iff {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ} :
    HasLinearSourceUpperBound M GPlus GMinus ↔
      0 ≤ M ∧ ∀ u v, |GPlus u v| ≤ M * (|u| + |v|) ∧ |GMinus u v| ≤ M * (|u| + |v|) :=
  by rw [hasLinearSourceUpperBound_def]

/-- Nonnegativity of the source bound constant `M`. -/
theorem HasLinearSourceUpperBound.nonneg {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasLinearSourceUpperBound M GPlus GMinus) : 0 ≤ M :=
  h.1

/-- Pointwise bound on `|GPlus u v|`. -/
theorem HasLinearSourceUpperBound.abs_GPlus_le {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasLinearSourceUpperBound M GPlus GMinus) (u v : ℝ) :
    |GPlus u v| ≤ M * (|u| + |v|) :=
  (h.2 u v).1

/-- Pointwise bound on `|GMinus u v|`. -/
theorem HasLinearSourceUpperBound.abs_GMinus_le {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasLinearSourceUpperBound M GPlus GMinus) (u v : ℝ) :
    |GMinus u v| ≤ M * (|u| + |v|) :=
  (h.2 u v).2

/-- Quadratic coupling inequality $u\, G_+(u, v) \le M (\tfrac{3}{2} u^2 + \tfrac{1}{2} v^2)$. -/
theorem HasLinearSourceUpperBound.mul_GPlus_le {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasLinearSourceUpperBound M GPlus GMinus) (u v : ℝ) :
    u * GPlus u v ≤ M * ((3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * v ^ 2) := by
  have h1 : u * GPlus u v ≤ |u| * |GPlus u v| := (le_abs_self _).trans (abs_mul u (GPlus u v)).le
  have h2 : |u| * |GPlus u v| ≤ |u| * (M * (|u| + |v|)) :=
    mul_le_mul_of_nonneg_left (h.abs_GPlus_le u v) (abs_nonneg u)
  have h3 : |u| * |v| ≤ (1 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have h4 : M * (|u| * |u| + |u| * |v|) ≤ M * ((3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * v ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ h.nonneg
    nlinarith [sq_abs u]
  linarith [show |u| * (M * (|u| + |v|)) = M * (|u| * |u| + |u| * |v|) by ring]

/-- Quadratic coupling inequality $v\, G_-(u, v) \le M (\tfrac{1}{2} u^2 + \tfrac{3}{2} v^2)$. -/
theorem HasLinearSourceUpperBound.mul_GMinus_le {M : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasLinearSourceUpperBound M GPlus GMinus) (u v : ℝ) :
    v * GMinus u v ≤ M * ((1 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * v ^ 2) := by
  have h1 : v * GMinus u v ≤ |v| * |GMinus u v| := (le_abs_self _).trans (abs_mul v (GMinus u v)).le
  have h2 : |v| * |GMinus u v| ≤ |v| * (M * (|u| + |v|)) :=
    mul_le_mul_of_nonneg_left (h.abs_GMinus_le u v) (abs_nonneg v)
  have h3 : |v| * |u| ≤ (1 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have h4 : M * (|v| * |u| + |v| * |v|) ≤ M * ((1 / 2 : ℝ) * u ^ 2 + (3 / 2 : ℝ) * v ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ h.nonneg
    nlinarith [sq_abs v]
  linarith [show |v| * (M * (|u| + |v|)) = M * (|v| * |u| + |v| * |v|) by ring]

/-- Zero source terms satisfy `HasLinearSourceUpperBound M` for any `M ≥ 0`. -/
theorem hasLinearSourceUpperBound_zero {M : ℝ} (hM : 0 ≤ M) :
    HasLinearSourceUpperBound M (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨hM, fun u v ↦ ⟨by simpa using mul_nonneg hM (add_nonneg (abs_nonneg u) (abs_nonneg v)),
    by simpa using mul_nonneg hM (add_nonneg (abs_nonneg u) (abs_nonneg v))⟩⟩

/-- Destabilizing source lower bound Eq. (30) (`main.tex:2176`):
$u\, G_+(u, v) \ge N u^2$ and $v\, G_-(u, v) \ge N v^2$. -/
def HasDestabilizingSourceLowerBound (N : ℝ) (GPlus GMinus : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v, N * u ^ 2 ≤ u * GPlus u v ∧ N * v ^ 2 ≤ v * GMinus u v

/-- Defining equality for `HyperbolicBalance.HasDestabilizingSourceLowerBound`. -/
theorem hasDestabilizingSourceLowerBound_def (N : ℝ) (GPlus GMinus : ℝ → ℝ → ℝ) :
    HasDestabilizingSourceLowerBound N GPlus GMinus =
      (∀ u v, N * u ^ 2 ≤ u * GPlus u v ∧ N * v ^ 2 ≤ v * GMinus u v) :=
  by rw [HasDestabilizingSourceLowerBound]

/-- Unfolding characterization of `HyperbolicBalance.HasDestabilizingSourceLowerBound`. -/
@[simp, grind =]
theorem hasDestabilizingSourceLowerBound_iff {N : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ} :
    HasDestabilizingSourceLowerBound N GPlus GMinus ↔
      ∀ u v, N * u ^ 2 ≤ u * GPlus u v ∧ N * v ^ 2 ≤ v * GMinus u v :=
  by rw [hasDestabilizingSourceLowerBound_def]

/-- Lower bound `N * u ^ 2 ≤ u * GPlus u v`. -/
theorem HasDestabilizingSourceLowerBound.le_mul_GPlus {N : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasDestabilizingSourceLowerBound N GPlus GMinus) (u v : ℝ) :
    N * u ^ 2 ≤ u * GPlus u v :=
  (h u v).1

/-- Lower bound `N * v ^ 2 ≤ v * GMinus u v`. -/
theorem HasDestabilizingSourceLowerBound.le_mul_GMinus {N : ℝ} {GPlus GMinus : ℝ → ℝ → ℝ}
    (h : HasDestabilizingSourceLowerBound N GPlus GMinus) (u v : ℝ) :
    N * v ^ 2 ≤ v * GMinus u v :=
  (h u v).2

/-- Linear diagonal destabilizing sources `(u, _) ↦ N * u`, `(_, v) ↦ N * v` satisfy
`HasDestabilizingSourceLowerBound N`. -/
theorem hasDestabilizingSourceLowerBound_linear (N : ℝ) :
    HasDestabilizingSourceLowerBound N (fun u _ ↦ N * u) (fun _ v ↦ N * v) :=
  fun u v ↦ ⟨by ring_nf; exact le_rfl, by ring_nf; exact le_rfl⟩

end SourceBounds

/-! ### 4. Weighted Lyapunov Functional, Coercivity, Differentiation, Grönwall, and Monotonicity -/

section LyapunovAndCalculus

/-- Weighted quadratic Lyapunov functional Eq. (23) (`main.tex:1747`):
$$\mathcal{E}(t) = \frac{1}{2} \int_0^L
  \bigl(w_+(x)\,\delta_+(t, x)^2 + w_-(x)\,\delta_-(t, x)^2\bigr)\,dx.$$ -/
@[expose]
noncomputable def quasilinearLyapunov (L : ℝ) (wPlus wMinus : ℝ → ℝ)
    (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2

/-- Function-level unfolding of `HyperbolicBalance.quasilinearLyapunov`. -/
theorem quasilinearLyapunov_def (L : ℝ) (wPlus wMinus : ℝ → ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) :
    quasilinearLyapunov L wPlus wMinus δPlus δMinus = fun t ↦
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2 :=
  by funext t; rw [quasilinearLyapunov]

/-- Pointwise evaluation of `HyperbolicBalance.quasilinearLyapunov`. -/
@[simp, grind =]
theorem quasilinearLyapunov_apply (L : ℝ) (wPlus wMinus : ℝ → ℝ) (δPlus δMinus : ℝ → ℝ → ℝ)
    (t : ℝ) :
    quasilinearLyapunov L wPlus wMinus δPlus δMinus t =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
        wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2 :=
  by rw [quasilinearLyapunov]

/-- Unweighted squared $L^2(0, L)$ norm of $(\delta_+(t, \cdot), \delta_-(t, \cdot))$. -/
noncomputable def quasilinearEnergyL2 (L : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (δPlus t x) ^ 2 + (δMinus t x) ^ 2

/-- Function-level unfolding of `HyperbolicBalance.quasilinearEnergyL2`. -/
theorem quasilinearEnergyL2_def (L : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) :
    quasilinearEnergyL2 L δPlus δMinus =
      fun t ↦ ∫ x in (0 : ℝ)..L, (δPlus t x) ^ 2 + (δMinus t x) ^ 2 :=
  by funext t; rw [quasilinearEnergyL2]

/-- Pointwise evaluation of `HyperbolicBalance.quasilinearEnergyL2`. -/
@[simp, grind =]
theorem quasilinearEnergyL2_apply (L : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    quasilinearEnergyL2 L δPlus δMinus t =
      ∫ x in (0 : ℝ)..L, (δPlus t x) ^ 2 + (δMinus t x) ^ 2 :=
  by rw [quasilinearEnergyL2]

/-- With unit weights `wPlus ≡ 1, wMinus ≡ 1`, `quasilinearLyapunov` equals half the $L^2$
energy. -/
theorem quasilinearLyapunov_const_one (L : ℝ) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    quasilinearLyapunov L (fun _ ↦ 1) (fun _ ↦ 1) δPlus δMinus t =
      (1 / 2 : ℝ) * quasilinearEnergyL2 L δPlus δMinus t := by
  simp [quasilinearLyapunov_apply, quasilinearEnergyL2_apply]

/-- Nonnegativity of `quasilinearEnergyL2` for `0 ≤ L`. -/
theorem quasilinearEnergyL2_nonneg {L : ℝ} (hL : 0 ≤ L) (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ quasilinearEnergyL2 L δPlus δMinus t := by
  rw [quasilinearEnergyL2_apply]
  exact intervalIntegral.integral_nonneg hL fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity of `quasilinearLyapunov` when `0 ≤ L` and the weights are nonnegative on
`[0, L]`. -/
theorem quasilinearLyapunov_nonneg {L : ℝ} (hL : 0 ≤ L) {wPlus wMinus : ℝ → ℝ}
    (hwPlus : ∀ x ∈ Icc 0 L, 0 ≤ wPlus x) (hwMinus : ∀ x ∈ Icc 0 L, 0 ≤ wMinus x)
    (δPlus δMinus : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ quasilinearLyapunov L wPlus wMinus δPlus δMinus t := by
  rw [quasilinearLyapunov_apply]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL fun x hx ↦ ?_)
  exact add_nonneg (mul_nonneg (hwPlus x hx) (sq_nonneg _))
    (mul_nonneg (hwMinus x hx) (sq_nonneg _))

/-- Upper norm-equivalence bound `quasilinearLyapunov ≤ (M_w / 2) * quasilinearEnergyL2` when
`wPlus, wMinus ≤ M_w` on `[0, L]`. -/
theorem quasilinearLyapunov_le_of_le {L M_w : ℝ} {wPlus wMinus : ℝ → ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {t : ℝ} (hL : 0 ≤ L)
    (hwPlus_cont : ContinuousOn wPlus (Icc 0 L)) (hwMinus_cont : ContinuousOn wMinus (Icc 0 L))
    (hδPlus_cont : ContinuousOn (δPlus t) (Icc 0 L))
    (hδMinus_cont : ContinuousOn (δMinus t) (Icc 0 L))
    (hwPlus : ∀ x ∈ Icc 0 L, wPlus x ≤ M_w) (hwMinus : ∀ x ∈ Icc 0 L, wMinus x ≤ M_w) :
    quasilinearLyapunov L wPlus wMinus δPlus δMinus t ≤
      (M_w / 2) * quasilinearEnergyL2 L δPlus δMinus t := by
  rw [quasilinearLyapunov_apply, quasilinearEnergyL2_apply]
  have hint1 : IntervalIntegrable
      (fun x ↦ wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2) volume 0 L :=
    ((hwPlus_cont.mul (hδPlus_cont.pow 2)).add
      (hwMinus_cont.mul (hδMinus_cont.pow 2))).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable (fun x ↦ M_w * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2))
      volume 0 L :=
    (continuousOn_const.mul
      ((hδPlus_cont.pow 2).add (hδMinus_cont.pow 2))).intervalIntegrable_of_Icc hL
  have hmono : (∫ x in (0 : ℝ)..L, wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2) ≤
      ∫ x in (0 : ℝ)..L, M_w * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2) := by
    refine intervalIntegral.integral_mono_on hL hint1 hint2 fun x hx ↦ ?_
    calc wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2
        ≤ M_w * (δPlus t x) ^ 2 + M_w * (δMinus t x) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (hwPlus x hx) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (hwMinus x hx) (sq_nonneg _))
      _ = M_w * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2) := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Lower coercivity bound `(m / 2) * quasilinearEnergyL2 ≤ quasilinearLyapunov` when
`m ≤ wPlus, wMinus` on `[0, L]`. -/
theorem le_quasilinearLyapunov_of_le {L m : ℝ} {wPlus wMinus : ℝ → ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {t : ℝ} (hL : 0 ≤ L)
    (hwPlus_cont : ContinuousOn wPlus (Icc 0 L)) (hwMinus_cont : ContinuousOn wMinus (Icc 0 L))
    (hδPlus_cont : ContinuousOn (δPlus t) (Icc 0 L))
    (hδMinus_cont : ContinuousOn (δMinus t) (Icc 0 L))
    (hwPlus : ∀ x ∈ Icc 0 L, m ≤ wPlus x) (hwMinus : ∀ x ∈ Icc 0 L, m ≤ wMinus x) :
    (m / 2) * quasilinearEnergyL2 L δPlus δMinus t ≤
      quasilinearLyapunov L wPlus wMinus δPlus δMinus t := by
  rw [quasilinearLyapunov_apply, quasilinearEnergyL2_apply]
  have hint1 : IntervalIntegrable (fun x ↦ m * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2))
      volume 0 L :=
    (continuousOn_const.mul
      ((hδPlus_cont.pow 2).add (hδMinus_cont.pow 2))).intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable
      (fun x ↦ wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2) volume 0 L :=
    ((hwPlus_cont.mul (hδPlus_cont.pow 2)).add
      (hwMinus_cont.mul (hδMinus_cont.pow 2))).intervalIntegrable_of_Icc hL
  have hmono : (∫ x in (0 : ℝ)..L, m * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2)) ≤
      ∫ x in (0 : ℝ)..L, wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2 := by
    refine intervalIntegral.integral_mono_on hL hint1 hint2 fun x hx ↦ ?_
    calc m * ((δPlus t x) ^ 2 + (δMinus t x) ^ 2)
        = m * (δPlus t x) ^ 2 + m * (δMinus t x) ^ 2 := by ring
      _ ≤ wPlus x * (δPlus t x) ^ 2 + wMinus x * (δMinus t x) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (hwPlus x hx) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (hwMinus x hx) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Lower coercivity bound rewritten as `quasilinearEnergyL2 ≤ (2 / m) * quasilinearLyapunov` when
`0 < m ≤ wPlus, wMinus` on `[0, L]`. -/
theorem quasilinearEnergyL2_le_of_le {L m : ℝ} {wPlus wMinus : ℝ → ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} {t : ℝ} (hL : 0 ≤ L) (hm : 0 < m)
    (hwPlus_cont : ContinuousOn wPlus (Icc 0 L)) (hwMinus_cont : ContinuousOn wMinus (Icc 0 L))
    (hδPlus_cont : ContinuousOn (δPlus t) (Icc 0 L))
    (hδMinus_cont : ContinuousOn (δMinus t) (Icc 0 L))
    (hwPlus : ∀ x ∈ Icc 0 L, m ≤ wPlus x) (hwMinus : ∀ x ∈ Icc 0 L, m ≤ wMinus x) :
    quasilinearEnergyL2 L δPlus δMinus t ≤
      (2 / m) * quasilinearLyapunov L wPlus wMinus δPlus δMinus t := by
  have hlo := le_quasilinearLyapunov_of_le hL hwPlus_cont hwMinus_cont hδPlus_cont hδMinus_cont
    hwPlus hwMinus
  have hmul : (2 / m) * ((m / 2) * quasilinearEnergyL2 L δPlus δMinus t) ≤
      (2 / m) * quasilinearLyapunov L wPlus wMinus δPlus δMinus t :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have hcancel : (2 / m) * (m / 2) = 1 := by field_simp [hm.ne']
  simpa only [← mul_assoc, hcancel, one_mul] using hmul

private lemma continuousOn_timeDeriv_of_contDiffOn {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {δ δ_t : ℝ → ℝ → ℝ} (hδ : ContDiffOn ℝ 1 (Function.uncurry δ) (Icc 0 T ×ˢ Icc 0 L))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun s ↦ δ s x) (δ_t t x) (Icc 0 T) t) :
    ContinuousOn (Function.uncurry δ_t) (Icc 0 T ×ˢ Icc 0 L) := by
  have hK_uniq : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc 0 L) :=
    (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hL)
  have hfderiv : ContinuousOn
      (fun p : ℝ × ℝ ↦ (fderivWithin ℝ (Function.uncurry δ) (Icc 0 T ×ˢ Icc 0 L) p) (1, 0))
      (Icc 0 T ×ˢ Icc 0 L) := by
    have hcont := hδ.continuousOn_fderivWithin hK_uniq le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hcont
  refine hfderiv.congr fun p hp ↦ ?_
  rcases p with ⟨t, x⟩
  have ht : t ∈ Icc 0 T := hp.1
  have hx : x ∈ Icc 0 L := hp.2
  have hhasf : HasFDerivWithinAt (Function.uncurry δ)
      (fderivWithin ℝ (Function.uncurry δ) (Icc 0 T ×ˢ Icc 0 L) (t, x))
      (Icc 0 T ×ˢ Icc 0 L) (t, x) :=
    (hδ.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : ℝ)) (Icc 0 T) t :=
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun s : ℝ ↦ δ s x)
      ((fderivWithin ℝ (Function.uncurry δ) (Icc 0 T ×ˢ Icc 0 L) (t, x)) (1, 0)) (Icc 0 T) t :=
    hhasf.comp_hasDerivWithinAt_of_eq t hline (fun _ hs ↦ ⟨hs, hx⟩) rfl
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  exact (hderiv t ht x hx).derivWithin huniq |>.symm.trans (hcomp.derivWithin huniq)

private lemma hasDerivWithinAt_intervalIntegral_Icc {L T : ℝ} (hL : 0 < L)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 L))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc 0 T ×ˢ Icc 0 L))
    (hF_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s ↦ F s x) (F' t x) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..L, F s x) (∫ x in (0 : ℝ)..L, F' t x)
      (Icc 0 T) t := by
  have hK_comp : IsCompact (Icc 0 T ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
  have hlip : ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 T, |F s x - F t x| ≤ C * |s - t| := by
    intro x hx s hs
    have hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ F u x) (F' r x) (Icc 0 T) r :=
      fun r hr ↦ hF_deriv r hr x hx
    have hbd : ∀ r ∈ Icc 0 T, ‖F' r x‖ ≤ C := fun r hr ↦ hC (r, x) ⟨hr, hx⟩
    simpa [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using
      (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd ht hs
  have hslice_cont : ∀ s ∈ Icc 0 T, ContinuousOn (fun x ↦ F s x) (Icc 0 L) := fun s hs ↦
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hs, hx⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIoc_eq : ∀ s ∈ Icc 0 T, (∫ x in (0 : ℝ)..L, F s x) = ∫ x in Ioc 0 L, F s x :=
    fun s _ ↦ intervalIntegral.integral_of_le hL.le
  have hF'_Ioc : (∫ x in (0 : ℝ)..L, F' t x) = ∫ x in Ioc 0 L, F' t x :=
    intervalIntegral.integral_of_le hL.le
  rw [hF'_Ioc]
  have hslope_eq : ∀ s ∈ Icc 0 T \ {t},
      slope (fun u ↦ ∫ x in (0 : ℝ)..L, F u x) t s =
        ∫ x in Ioc 0 L, (s - t)⁻¹ * (F s x - F t x) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := hs.1
    have hFs_int : IntegrableOn (fun x ↦ F s x) (Ioc 0 L) volume :=
      (hslice_cont s hsT).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hFt_int : IntegrableOn (fun x ↦ F t x) (Ioc 0 L) volume :=
      (hslice_cont t ht).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [slope_def_field, hIoc_eq s hsT, hIoc_eq t ht, ← integral_sub hFs_int hFt_int,
      div_eq_inv_mul, ← smul_eq_mul, ← integral_smul]
    simp only [smul_eq_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 L))
    (F := fun s x ↦ (s - t)⁻¹ * (F s x - F t x)) (f := fun x ↦ F' t x) (bound := fun _ ↦ C)
    (l := 𝓝[Icc 0 T \ {t}] t) ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((continuousOn_const.mul ((hslice_cont s hs.1).sub (hslice_cont t ht))).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs.2)
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    calc |s - t|⁻¹ * |F s x - F t x|
        ≤ |s - t|⁻¹ * (C * |s - t|) :=
          mul_le_mul_of_nonneg_left (hlip x (Ioc_subset_Icc_self hx) s hs.1) (by positivity)
      _ = C := by field_simp [hne]
  · exact integrableOn_const (C := C) measure_Ioc_lt_top.ne eNorm_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hF_deriv t ht x (Ioc_subset_Icc_self hx))
    refine hd.congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul, mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hslope_eq s hs).symm

/-- Exact time derivative and spatial integration-by-parts identity for the weighted Lyapunov
functional `quasilinearLyapunov` along any classical quasilinear solution satisfying
`HasQuasilinearSpeedBounds` on `[0, T]` (`0 < T`). -/
theorem hasDerivWithinAt_quasilinearLyapunov {L T c d ε₀ k₀ kL : ℝ}
    {lamPlus lamMinus GPlus GMinus : ℝ → ℝ → ℝ} {wPlus wMinus : ℝ → ℝ}
    {δPlus δMinus : ℝ → ℝ → ℝ} (hT : 0 < T) (hwPlus : ContDiff ℝ 1 wPlus)
    (hwMinus : ContDiff ℝ 1 wMinus)
    (hsol : IsClassicalQuasilinearSol L T lamPlus lamMinus GPlus GMinus k₀ kL δPlus δMinus)
    (hspd : HasQuasilinearSpeedBounds L T c d ε₀ lamPlus lamMinus δPlus δMinus)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (quasilinearLyapunov L wPlus wMinus δPlus δMinus)
      ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L,
        ((deriv wPlus x * lamPlus (δPlus t x) (δMinus t x) +
          wPlus x * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
            (δPlus t x) ^ 2 +
         (deriv wMinus x * lamMinus (δPlus t x) (δMinus t x) +
          wMinus x * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
            (δMinus t x) ^ 2)) +
       (∫ x in (0 : ℝ)..L,
        (δPlus t x * GPlus (δPlus t x) (δMinus t x) * wPlus x +
         δMinus t x * GMinus (δPlus t x) (δMinus t x) * wMinus x)) +
       (1 / 2 : ℝ) * (wPlus 0 * lamPlus (δPlus t 0) (δMinus t 0) * k₀ ^ 2 * (δMinus t 0) ^ 2 +
        wMinus 0 * lamMinus (δPlus t 0) (δMinus t 0) * (δMinus t 0) ^ 2 -
        wPlus L * lamPlus (δPlus t L) (δMinus t L) * (δPlus t L) ^ 2 -
        wMinus L * lamMinus (δPlus t L) (δMinus t L) * kL ^ 2 * (δPlus t L) ^ 2))
      (Icc 0 T) t := by
  have hL : 0 < L := hsol.pos_L
  let dtPlus : ℝ → ℝ → ℝ := fun s x ↦
    -lamPlus (δPlus s x) (δMinus s x) * derivWithin (fun y ↦ δPlus s y) (Icc 0 L) x +
      GPlus (δPlus s x) (δMinus s x)
  let dtMinus : ℝ → ℝ → ℝ := fun s x ↦
    -lamMinus (δPlus s x) (δMinus s x) * derivWithin (fun y ↦ δMinus s y) (Icc 0 L) x +
      GMinus (δPlus s x) (δMinus s x)
  have hdtPlus_cont : ContinuousOn (Function.uncurry dtPlus) (Icc 0 T ×ˢ Icc 0 L) :=
    continuousOn_timeDeriv_of_contDiffOn hL hT hsol.contDiffOn_plus
      fun s hs x hx ↦ hsol.pde_plus hs hx
  have hdtMinus_cont : ContinuousOn (Function.uncurry dtMinus) (Icc 0 T ×ˢ Icc 0 L) :=
    continuousOn_timeDeriv_of_contDiffOn hL hT hsol.contDiffOn_minus
      fun s hs x hx ↦ hsol.pde_minus hs hx
  let F : ℝ → ℝ → ℝ := fun s x ↦ wPlus x * (δPlus s x) ^ 2 + wMinus x * (δMinus s x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    2 * wPlus x * δPlus s x * dtPlus s x + 2 * wMinus x * δMinus s x * dtMinus s x
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 L) := by
    have hwPlus_c : ContinuousOn (fun p : ℝ × ℝ ↦ wPlus p.2) (Icc 0 T ×ˢ Icc 0 L) :=
      (hwPlus.continuous.comp continuous_snd).continuousOn
    have hwMinus_c : ContinuousOn (fun p : ℝ × ℝ ↦ wMinus p.2) (Icc 0 T ×ˢ Icc 0 L) :=
      (hwMinus.continuous.comp continuous_snd).continuousOn
    exact (hwPlus_c.mul (hsol.continuousOn_plus.pow 2)).add
      (hwMinus_c.mul (hsol.continuousOn_minus.pow 2))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc 0 T ×ˢ Icc 0 L) := by
    have hwPlus_c : ContinuousOn (fun p : ℝ × ℝ ↦ wPlus p.2) (Icc 0 T ×ˢ Icc 0 L) :=
      (hwPlus.continuous.comp continuous_snd).continuousOn
    have hwMinus_c : ContinuousOn (fun p : ℝ × ℝ ↦ wMinus p.2) (Icc 0 T ×ˢ Icc 0 L) :=
      (hwMinus.continuous.comp continuous_snd).continuousOn
    exact (((continuousOn_const.mul hwPlus_c).mul hsol.continuousOn_plus).mul hdtPlus_cont).add
      (((continuousOn_const.mul hwMinus_c).mul hsol.continuousOn_minus).mul hdtMinus_cont)
  have hF_deriv : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (fun r ↦ F r x) (F' s x) (Icc 0 T) s := by
    intro s hs x hx
    have h1 := ((hsol.pde_plus hs hx).pow 2).const_mul (wPlus x)
    have h2 := ((hsol.pde_minus hs hx).pow 2).const_mul (wMinus x)
    convert h1.add h2 using 1
    simp only [F']
    ring
  have htime : HasDerivWithinAt (quasilinearLyapunov L wPlus wMinus δPlus δMinus)
      ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F' t x) (Icc 0 T) t := by
    simpa only [quasilinearLyapunov_def] using
      (hasDerivWithinAt_intervalIntegral_Icc hL hF_cont hF'_cont hF_deriv ht).const_mul
        (1 / 2 : ℝ)
  let αPlus : ℝ → ℝ := fun x ↦ lamPlus (δPlus t x) (δMinus t x)
  let αMinus : ℝ → ℝ := fun x ↦ lamMinus (δPlus t x) (δMinus t x)
  let uPlus : ℝ → ℝ := fun x ↦ wPlus x * αPlus x
  let uMinus : ℝ → ℝ := fun x ↦ wMinus x * αMinus x
  let uPlus' : ℝ → ℝ := fun x ↦ deriv wPlus x * αPlus x + wPlus x * derivWithin αPlus (Icc 0 L) x
  let uMinus' : ℝ → ℝ :=
    fun x ↦ deriv wMinus x * αMinus x + wMinus x * derivWithin αMinus (Icc 0 L) x
  let vPlus : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (δPlus t x) ^ 2
  let vMinus : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (δMinus t x) ^ 2
  let vPlus' : ℝ → ℝ := fun x ↦ δPlus t x * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x
  let vMinus' : ℝ → ℝ := fun x ↦ δMinus t x * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x
  have hIcc_eq : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL.le
  have huPlus_deriv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivWithinAt uPlus (uPlus' x) (uIcc (0 : ℝ) L) x := by
    intro x hx
    rw [hIcc_eq] at hx ⊢
    exact (hwPlus.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.mul
      (hspd.hasDerivWithinAt_lamPlus ht hx)
  have huMinus_deriv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivWithinAt uMinus (uMinus' x) (uIcc (0 : ℝ) L) x := by
    intro x hx
    rw [hIcc_eq] at hx ⊢
    exact (hwMinus.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.mul
      (hspd.hasDerivWithinAt_lamMinus ht hx)
  have hvPlus_deriv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivWithinAt vPlus (vPlus' x) (uIcc (0 : ℝ) L) x := by
    intro x hx
    rw [hIcc_eq] at hx ⊢
    have hδd := ((hsol.contDiffOn_slice_plus ht).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    convert (hδd.pow 2).const_mul (1 / 2 : ℝ) using 1
    simp only [vPlus']
    ring
  have hvMinus_deriv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivWithinAt vMinus (vMinus' x) (uIcc (0 : ℝ) L) x := by
    intro x hx
    rw [hIcc_eq] at hx ⊢
    have hδd :=
      ((hsol.contDiffOn_slice_minus ht).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    convert (hδd.pow 2).const_mul (1 / 2 : ℝ) using 1
    simp only [vMinus']
    ring
  have huPlus'_int : IntervalIntegrable uPlus' volume 0 L := by
    have h1 : IntervalIntegrable (fun x ↦ deriv wPlus x * αPlus x) volume 0 L :=
      ((hwPlus.continuous_deriv le_rfl).continuousOn.mul
        (hspd.continuousOn_lamPlus ht)).intervalIntegrable_of_Icc hL.le
    have h2 : IntervalIntegrable (fun x ↦ wPlus x * derivWithin αPlus (Icc 0 L) x) volume 0 L :=
      (hspd.intervalIntegrable_derivWithin_lamPlus hL.le ht).continuousOn_mul
        hwPlus.continuous.continuousOn
    exact h1.add h2
  have huMinus'_int : IntervalIntegrable uMinus' volume 0 L := by
    have h1 : IntervalIntegrable (fun x ↦ deriv wMinus x * αMinus x) volume 0 L :=
      ((hwMinus.continuous_deriv le_rfl).continuousOn.mul
        (hspd.continuousOn_lamMinus ht)).intervalIntegrable_of_Icc hL.le
    have h2 : IntervalIntegrable (fun x ↦ wMinus x * derivWithin αMinus (Icc 0 L) x) volume 0 L :=
      (hspd.intervalIntegrable_derivWithin_lamMinus hL.le ht).continuousOn_mul
        hwMinus.continuous.continuousOn
    exact h1.add h2
  have hvPlus'_int : IntervalIntegrable vPlus' volume 0 L :=
    ((hsol.continuousOn_slice_plus ht).mul
      (hsol.continuousOn_derivWithin_plus ht)).intervalIntegrable_of_Icc hL.le
  have hvMinus'_int : IntervalIntegrable vMinus' volume 0 L :=
    ((hsol.continuousOn_slice_minus ht).mul
      (hsol.continuousOn_derivWithin_minus ht)).intervalIntegrable_of_Icc hL.le
  have hibpPlus := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    huPlus_deriv hvPlus_deriv huPlus'_int hvPlus'_int
  have hibpMinus := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    huMinus_deriv hvMinus_deriv huMinus'_int hvMinus'_int
  have huPlus_cont : ContinuousOn uPlus (Icc 0 L) :=
    hwPlus.continuous.continuousOn.mul (hspd.continuousOn_lamPlus ht)
  have huMinus_cont : ContinuousOn uMinus (Icc 0 L) :=
    hwMinus.continuous.continuousOn.mul (hspd.continuousOn_lamMinus ht)
  have huvPlus_int : IntervalIntegrable (fun x ↦ uPlus x * vPlus' x) volume 0 L :=
    hvPlus'_int.continuousOn_mul (hIcc_eq.symm ▸ huPlus_cont)
  have huvMinus_int : IntervalIntegrable (fun x ↦ uMinus x * vMinus' x) volume 0 L :=
    hvMinus'_int.continuousOn_mul (hIcc_eq.symm ▸ huMinus_cont)
  have hGPlus_cont : ContinuousOn (fun x ↦ GPlus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
    have hdt_slice : ContinuousOn (fun x ↦ dtPlus t x) (Icc 0 L) :=
      hdtPlus_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩
    have hcont : ContinuousOn
        (fun x ↦ dtPlus t x + αPlus x * derivWithin (fun y ↦ δPlus t y) (Icc 0 L) x) (Icc 0 L) :=
      hdt_slice.add ((hspd.continuousOn_lamPlus ht).mul (hsol.continuousOn_derivWithin_plus ht))
    refine hcont.congr fun x _ ↦ ?_
    simp only [dtPlus, αPlus]
    ring
  have hGMinus_cont : ContinuousOn (fun x ↦ GMinus (δPlus t x) (δMinus t x)) (Icc 0 L) := by
    have hdt_slice : ContinuousOn (fun x ↦ dtMinus t x) (Icc 0 L) :=
      hdtMinus_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩
    have hcont : ContinuousOn
        (fun x ↦ dtMinus t x + αMinus x * derivWithin (fun y ↦ δMinus t y) (Icc 0 L) x)
        (Icc 0 L) :=
      hdt_slice.add ((hspd.continuousOn_lamMinus ht).mul (hsol.continuousOn_derivWithin_minus ht))
    refine hcont.congr fun x _ ↦ ?_
    simp only [dtMinus, αMinus]
    ring
  have hgPlus_int : IntervalIntegrable
      (fun x ↦ δPlus t x * GPlus (δPlus t x) (δMinus t x) * wPlus x) volume 0 L :=
    (((hsol.continuousOn_slice_plus ht).mul hGPlus_cont).mul
      hwPlus.continuous.continuousOn).intervalIntegrable_of_Icc hL.le
  have hgMinus_int : IntervalIntegrable
      (fun x ↦ δMinus t x * GMinus (δPlus t x) (δMinus t x) * wMinus x) volume 0 L :=
    (((hsol.continuousOn_slice_minus ht).mul hGMinus_cont).mul
      hwMinus.continuous.continuousOn).intervalIntegrable_of_Icc hL.le
  have hvPlus_cont : ContinuousOn vPlus (Icc 0 L) :=
    continuousOn_const.mul ((hsol.continuousOn_slice_plus ht).pow 2)
  have hvMinus_cont : ContinuousOn vMinus (Icc 0 L) :=
    continuousOn_const.mul ((hsol.continuousOn_slice_minus ht).pow 2)
  have huv'Plus_int : IntervalIntegrable (fun x ↦ uPlus' x * vPlus x) volume 0 L :=
    huPlus'_int.mul_continuousOn (hIcc_eq.symm ▸ hvPlus_cont)
  have huv'Minus_int : IntervalIntegrable (fun x ↦ uMinus' x * vMinus x) volume 0 L :=
    huMinus'_int.mul_continuousOn (hIcc_eq.symm ▸ hvMinus_cont)
  have huvPlus_neg_int : IntervalIntegrable (fun x ↦ -(uPlus x * vPlus' x)) volume 0 L :=
    huvPlus_int.neg
  have huvMinus_neg_int : IntervalIntegrable (fun x ↦ -(uMinus x * vMinus' x)) volume 0 L :=
    huvMinus_int.neg
  refine htime.congr_deriv ?_
  have hF'_rewrite : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, F' t x =
      ∫ x in (0 : ℝ)..L,
        ((-(uPlus x * vPlus' x) + -(uMinus x * vMinus' x)) +
          (δPlus t x * GPlus (δPlus t x) (δMinus t x) * wPlus x +
           δMinus t x * GMinus (δPlus t x) (δMinus t x) * wMinus x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [F', dtPlus, dtMinus, uPlus, uMinus, vPlus', vMinus', αPlus, αMinus]
    ring
  rw [hF'_rewrite,
    intervalIntegral.integral_add (huvPlus_neg_int.add huvMinus_neg_int)
      (hgPlus_int.add hgMinus_int),
    intervalIntegral.integral_add huvPlus_neg_int huvMinus_neg_int,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg, hibpPlus, hibpMinus]
  have huv'_rewrite : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
      ((deriv wPlus x * lamPlus (δPlus t x) (δMinus t x) +
        wPlus x * derivWithin (fun y ↦ lamPlus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
          (δPlus t x) ^ 2 +
       (deriv wMinus x * lamMinus (δPlus t x) (δMinus t x) +
        wMinus x * derivWithin (fun y ↦ lamMinus (δPlus t y) (δMinus t y)) (Icc 0 L) x) *
          (δMinus t x) ^ 2) =
      (∫ x in (0 : ℝ)..L, uPlus' x * vPlus x) + ∫ x in (0 : ℝ)..L, uMinus' x * vMinus x := by
    rw [← intervalIntegral.integral_add huv'Plus_int huv'Minus_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [uPlus', uMinus', vPlus, vMinus, αPlus, αMinus]
    ring
  rw [huv'_rewrite]
  have hbc0 : δPlus t 0 = k₀ * δMinus t 0 := hsol.bc_zero ht
  have hbcL : δMinus t L = kL * δPlus t L := hsol.bc_L ht
  simp only [uPlus, uMinus, vPlus, vMinus, αPlus, αMinus, hbc0, hbcL]
  ring

/-- Exponential Grönwall comparison on `[0, T]`: if `f` has derivative `f'` within `[0, T]` at
every `t ∈ [0, T]` and `f' t ≤ -γ * f t`, then `f t ≤ f 0 * exp (-γ * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc {f f' : ℝ → ℝ} {γ T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc 0 T, f' t ≤ -γ * f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t ≤ f 0 * Real.exp (-γ * t) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (γ * s)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    fun s hs ↦ (hf s hs).continuousWithinAt.mul (by fun_prop)
  have hg_deriv : ∀ s ∈ interior (Icc 0 T),
      HasDerivWithinAt g ((f' s + γ * f s) * Real.exp (γ * s)) (interior (Icc 0 T)) s := by
    intro s hs
    have hsIcc : s ∈ Icc 0 T := interior_subset hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s := by
      have hmul : HasDerivAt (fun r : ℝ ↦ γ * r) γ s := by
        simpa using (hasDerivAt_id s).const_mul γ
      simpa [mul_comm] using hmul.exp
    convert ((hf s hsIcc).mono interior_subset).mul hexp.hasDerivWithinAt using 1
    ring
  have hg_anti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s (interior_subset hs)])
        (Real.exp_pos _).le
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgt : g t ≤ g 0 := hg_anti h0 ht ht.1
  have hmul : g t * Real.exp (-γ * t) ≤ g 0 * Real.exp (-γ * t) :=
    mul_le_mul_of_nonneg_right hgt (Real.exp_pos _).le
  have hexp_cancel : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  simpa only [g, mul_zero, Real.exp_zero, mul_one, mul_assoc, hexp_cancel] using hmul

/-- Nondecreasing monotonicity on `[0, T]` from nonnegative derivative `f' ≥ 0` within `[0, T]`. -/
theorem monotoneOn_Icc_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ f' t) :
    MonotoneOn f (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ hnn t (interior_subset ht)

end LyapunovAndCalculus

end HyperbolicBalance

end arxiv_2410_00671

end Papers
