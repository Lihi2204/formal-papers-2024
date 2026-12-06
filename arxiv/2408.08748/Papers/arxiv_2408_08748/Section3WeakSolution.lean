module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3RegularityEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3 (Part III): Theorem 3.1, Weak Solutions, Hopf–Cole Reduction, BLN & Oleinik Conditions

This module completes Section 3 (`main.tex`, lines 655–838) of K. D. Joseph and P. A. Dinesh
(`arXiv:2408.08748`):

1. **Explicit variational representation**:
   `variationalSlope`, `variationalVelocity`, `variationalStress`, level-set invariance, and
   almost-everywhere agreement with `(x - y)/t` vs. `x/(t - τ_2)` across all minimizer selections.
2. **Hopf–Cole transformation and viscous weak-limit passage (Eq. (3.18), lines 734–798)**:
   Exact reduction of viscous Burgers and parabolic elastodynamics (3.1) to the heat equation with
   Robin boundary condition, and weak-limit passage under bounded a.e. convergence.
3. **Distributional weak solution of system (1.1)**
   (`variational_isWeakLevelSetElastodynamicsSolution`):
   - Proved via Lipschitz integration by parts, Clairaut mixed-partial symmetry, Fubini, and
     Rademacher Hamilton–Jacobi calculus (with initial traces, entropy/BLN conditions, and
     `theorem_3_1_levelSet_ibvp` in `Section3TracesEntropy.lean`, and Section 3 counterexamples
     in `Section3ErrataWitnesses.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff

/-! ### 3.7 Variational fields `(p, u, σ)` -/

theorem measurableSet_quarterPlane : MeasurableSet quarterPlane :=
  ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).measurableSet

/-- Active variational slope `p(x, t) = ∂_x U(x, t)` (Eq. (3.13), `main.tex`,
lines 671–677, 762–768). -/
@[expose] def variationalSlope (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun z ↦ variationalPotential k j u₀ u_b z t) x

theorem variationalSlope_def (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    variationalSlope k j u₀ u_b x t = deriv (fun z ↦ variationalPotential k j u₀ u_b z t) x :=
  rfl

/-- Explicit level-set velocity `u(x, t) = p(x, t) + (-1)^{j+1} k` (Eq. (3.14), `main.tex`,
line 680). -/
@[expose] def variationalVelocity (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  variationalSlope k j u₀ u_b x t + (-1 : ℝ) ^ (j + 1) * k

theorem variationalVelocity_def (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    variationalVelocity k j u₀ u_b x t =
      variationalSlope k j u₀ u_b x t + (-1 : ℝ) ^ (j + 1) * k :=
  rfl

/-- Explicit level-set stress `σ(x, t) = (-1)^{j+1} k (p(x, t) + (-1)^{j+1} k) + c`
(Eq. (3.14), `main.tex`, line 681). -/
@[expose] def variationalStress (k c : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  levelSetStress k c j (variationalVelocity k j u₀ u_b x t)

theorem variationalStress_def (k c : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    variationalStress k c j u₀ u_b x t =
      levelSetStress k c j (variationalVelocity k j u₀ u_b x t) :=
  rfl

theorem variationalStress_eq (k c : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    variationalStress k c j u₀ u_b x t =
      (-1 : ℝ) ^ (j + 1) * k * (variationalSlope k j u₀ u_b x t + (-1 : ℝ) ^ (j + 1) * k) + c :=
  rfl

theorem shiftedBurgersVel_variationalVelocity (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    shiftedBurgersVel k j (variationalVelocity k j u₀ u_b x t) =
      variationalSlope k j u₀ u_b x t := by
  simp only [shiftedBurgersVel_def, variationalVelocity, add_sub_cancel_right]

/-- `(variationalVelocity, variationalStress)` lies identically on the `c`-level set of the `j`-th
Riemann invariant. -/
theorem riemannInvariantJ_variational (k c : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) :
    riemannInvariantJ k j (variationalVelocity k j u₀ u_b x t)
      (variationalStress k c j u₀ u_b x t) = c :=
  (riemannInvariantJ_eq_iff_levelSetStress k c j _ _).mpr rfl

/-- **Repaired formula (3.13)/(3.19) (`main.tex`, lines 671–683, 762–769)**: at almost every
`(x, t) ∈ quarterPlane`, `U` is Fréchet differentiable and for EVERY minimizer `y ≥ 0` of `U(x, t)`
and EVERY minimizer `(τ_1, τ_2)` of `B(x, y, t)`, both piecewise splits `A ≤ B` and `A < B` agree
with `variationalSlope k j u₀ u_b x t` (using the exit time `τ_2`, repairing the swapped index
`t_1`/`τ_1` in `main.tex`). -/
theorem variationalSlope_eq_formula_ae {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) p ∧
      ∀ y ≥ 0, ∀ τ₁ τ₂,
        combinedAction k j u_b p.1 y p.2 + initialPotential k j u₀ y =
          variationalPotential k j u₀ u_b p.1 p.2 →
        (τ₁, τ₂) ∈ admissibleBoundaryTimes y p.2 →
        boundaryPathAction k j u_b p.1 y p.2 τ₁ τ₂ = boundaryMinAction k j u_b p.1 y p.2 →
        variationalSlope k j u₀ u_b p.1 p.2 =
          (if interiorAction p.1 y p.2 ≤ boundaryMinAction k j u_b p.1 y p.2
            then (p.1 - y) / p.2 else p.1 / (p.2 - τ₂)) ∧
        variationalSlope k j u₀ u_b p.1 p.2 =
          (if interiorAction p.1 y p.2 < boundaryMinAction k j u_b p.1 y p.2
            then (p.1 - y) / p.2 else p.1 / (p.2 - τ₂)) := by
  filter_upwards [ae_differentiableAt_variationalPotential hu₀ hub] with ⟨x, t⟩ hdiff ⟨hx, ht⟩
  have hd := hdiff ⟨hx, ht⟩
  have henv := variationalPotential_envelope_calculus hu₀ hub hx ht hd
  refine ⟨hd, fun y hy τ₁ τ₂ hEq hp hBeq ↦ ?_⟩
  unfold variationalSlope
  constructor
  · split_ifs with hAB
    · exact (henv.1 y hy hEq hAB).1
    · exact (henv.2.1 y hy τ₁ τ₂ hEq (le_of_not_ge hAB) hp hBeq).1
  · split_ifs with hAB
    · exact (henv.1 y hy hEq hAB.le).1
    · exact (henv.2.1 y hy τ₁ τ₂ hEq (le_of_not_gt hAB) hp hBeq).1

/-! ### 3.8 Hopf–Cole transformation and viscous weak-limit passage -/

/-- Hopf–Cole transformed Burgers velocity `v^ε(x, t) = -2 ε w^ε_x(x, t) / w^ε(x, t)` (`main.tex`,
lines 735–736, 755). -/
@[expose] def hopfColeVelocity (ε : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * ε * deriv (fun z ↦ w z t) x / w x t

theorem hopfColeVelocity_def (ε : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    hopfColeVelocity ε w x t = -2 * ε * deriv (fun z ↦ w z t) x / w x t :=
  rfl

/-- Viscous level-set velocity `u^ε(x, t) = -2 ε w^ε_x(x, t) / w^ε(x, t) + (-1)^{j+1} k`
(Eq. (3.18), `main.tex`, line 755). -/
@[expose] def viscousLevelSetVelocity (ε k : ℝ) (j : ℕ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  hopfColeVelocity ε w x t + (-1 : ℝ) ^ (j + 1) * k

theorem viscousLevelSetVelocity_def (ε k : ℝ) (j : ℕ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscousLevelSetVelocity ε k j w x t =
      hopfColeVelocity ε w x t + (-1 : ℝ) ^ (j + 1) * k :=
  rfl

/-- Viscous level-set stress `σ^ε(x, t) = (-1)^{j+1} k u^ε(x, t) + c` (Eq. (3.18), `main.tex`,
line 756). -/
@[expose] def viscousLevelSetStress (ε k c : ℝ) (j : ℕ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  levelSetStress k c j (viscousLevelSetVelocity ε k j w x t)

theorem viscousLevelSetStress_def (ε k c : ℝ) (j : ℕ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    viscousLevelSetStress ε k c j w x t =
      levelSetStress k c j (viscousLevelSetVelocity ε k j w x t) :=
  rfl

/-- Equivalence between the linear Robin boundary condition
`2 ε w_x(0, t) + (u_b(t) - (-1)^{j+1} k) w(0, t) = 0` (`main.tex`, line 749) and the Dirichlet
boundary condition `u^ε(0, t) = u_b(t)` (Eq. (3.16), line 706) whenever `w(0, t) ≠ 0`. -/
theorem viscousLevelSetVelocity_robinBC_iff {ε k : ℝ} (j : ℕ)
    {w : ℝ → ℝ → ℝ} {u_b : ℝ → ℝ} {t : ℝ} (hw : w 0 t ≠ 0) :
    2 * ε * deriv (fun z ↦ w z t) 0 + (u_b t - (-1 : ℝ) ^ (j + 1) * k) * w 0 t = 0 ↔
      viscousLevelSetVelocity ε k j w 0 t = u_b t := by
  unfold viscousLevelSetVelocity hopfColeVelocity
  constructor <;> intro h
  · have hdiv : -2 * ε * deriv (fun z ↦ w z t) 0 / w 0 t = u_b t - (-1 : ℝ) ^ (j + 1) * k := by
      rw [div_eq_iff hw]
      linarith
    linarith
  · have hdiv : -2 * ε * deriv (fun z ↦ w z t) 0 / w 0 t = u_b t - (-1 : ℝ) ^ (j + 1) * k := by
      linarith
    have hmul := (div_eq_iff hw).mp hdiv
    linarith

/-- Helper lemma: mixed partial symmetry `∂_x ∂_t Φ = ∂_t ∂_x Φ` for `C^2` functions on an open
domain `Ω ⊆ ℝ × ℝ`. -/
theorem mixed_partials_symm_of_contDiffAt {Φ : ℝ × ℝ → ℝ} {x t : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (x, t)) :
    HasDerivAt (fun z ↦ deriv (fun s ↦ Φ (z, s)) t)
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (1, 0) (0, 1)) x ∧
    HasDerivAt (fun s ↦ deriv (fun z ↦ Φ (z, s)) x)
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (0, 1) (1, 0)) t ∧
    deriv (fun z ↦ deriv (fun s ↦ Φ (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ Φ (z, s)) x) t := by
  obtain ⟨U, hU_nhds, hU_c2⟩ := hΦ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hxt_V⟩ := mem_nhds_iff.mp hU_nhds
  have hdf_at : ContDiffAt ℝ 1 (fderiv ℝ Φ) (x, t) :=
    hΦ.fderiv_right (m := 1) (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (x, t) :=
    hdf_at.differentiableAt one_ne_zero
  have hev_z : (fun z ↦ deriv (fun s ↦ Φ (z, s)) t) =ᶠ[𝓝 x]
      fun z ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ Φ (z, t)) := by
    have hmem : {z : ℝ | (z, t) ∈ V} ∈ 𝓝 x :=
      (hV_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt_V
    filter_upwards [hmem] with z hz
    have hdΦ : DifferentiableAt ℝ Φ (z, t) :=
      ((hU_c2.mono hVU (z, t) hz).contDiffAt (hV_open.mem_nhds hz)).differentiableAt two_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (z, s)) t hdΦ.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))
    exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t).deriv
  have hev_s : (fun s ↦ deriv (fun z ↦ Φ (z, s)) x) =ᶠ[𝓝 t]
      fun s ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ Φ (x, s)) := by
    have hmem : {s : ℝ | (x, s) ∈ V} ∈ 𝓝 t :=
      (hV_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxt_V
    filter_upwards [hmem] with s hs
    have hdΦ : DifferentiableAt ℝ Φ (x, s) :=
      ((hU_c2.mono hVU (x, s) hs).contDiffAt (hV_open.mem_nhds hs)).differentiableAt two_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, s)) x hdΦ.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x s))
    exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x).deriv
  have h1_raw := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
    hdf_diff.hasFDerivAt).comp_hasDerivAt (f := fun z ↦ (z, t)) x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
  have h1 : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ (z, s)) t)
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (1, 0) (0, 1)) x :=
    (by simpa [Function.comp_def] using h1_raw : HasDerivAt _ _ x).congr_of_eventuallyEq hev_z
  have h2_raw := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
    hdf_diff.hasFDerivAt).comp_hasDerivAt (f := fun s ↦ (x, s)) t
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
  have h2 : HasDerivAt (fun s ↦ deriv (fun z ↦ Φ (z, s)) x)
      (fderiv ℝ (fderiv ℝ Φ) (x, t) (0, 1) (1, 0)) t :=
    (by simpa [Function.comp_def] using h2_raw : HasDerivAt _ _ t).congr_of_eventuallyEq hev_s
  have hsymm := (hΦ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  exact ⟨h1, h2, by rw [h1.deriv, h2.deriv, hsymm]⟩

/-- **Hopf–Cole reduction (Eq. (3.18), `main.tex`, lines 734–759)**: if `w` is `C^3` and
strictly positive on an open set `Ω ⊆ ℝ × ℝ` and solves the linear heat equation `w_t = ε w_{xx}` on
`Ω`, then `hopfColeVelocity ε w` solves viscous Burgers `v_t + v v_x = ε v_{xx}` on `Ω` and
`(viscousLevelSetVelocity, viscousLevelSetStress)` solves the parabolic elastodynamics system (3.1)
on `Ω`. -/
theorem hopfCole_heat_to_viscousBurgers_and_parabolic {ε k c : ℝ} {j : ℕ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {w : ℝ → ℝ → ℝ}
    (hw_c3 : ContDiffOn ℝ 3 (Function.uncurry w) Ω)
    (hw_pos : ∀ x t, (x, t) ∈ Ω → 0 < w x t)
    (hheat : ∀ x t, (x, t) ∈ Ω →
      deriv (fun s ↦ w x s) t = ε * deriv (fun z ↦ deriv (fun r ↦ w r t) z) x) :
    IsViscousBurgersSolution ε Ω (hopfColeVelocity ε w) ∧
    IsParabolicElastodynamicsSolution ε k Ω
      (viscousLevelSetVelocity ε k j w) (viscousLevelSetStress ε k c j w) := by
  have hv : IsViscousBurgersSolution ε Ω (hopfColeVelocity ε w) := by
    intro x t hxt
    have hc3_at : ContDiffAt ℝ 3 (Function.uncurry w) (x, t) :=
      (hw_c3 (x, t) hxt).contDiffAt (hΩ.mem_nhds hxt)
    -- Smoothness of spatial slices `z ↦ w z t` up to order 3 near `x`
    have hx_c3 : ContDiffAt ℝ 3 (fun z ↦ w z t) x :=
      hc3_at.comp x (contDiff_id.prodMk contDiff_const).contDiffAt
    have hx_c2_wx : ContDiffAt ℝ 2 (fun z ↦ deriv (fun r ↦ w r t) z) x :=
      hx_c3.derivWithin (m := 2) (by norm_num)
    have hx_c1_wxx : ContDiffAt ℝ 1 (fun z ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) z) x :=
      hx_c2_wx.derivWithin (m := 1) (by norm_num)
    have hw_ne : ∀ᶠ z in 𝓝 x, w z t ≠ 0 := by
      have hmem : {z : ℝ | (z, t) ∈ Ω} ∈ 𝓝 x :=
        (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
      filter_upwards [hmem] with z hz
      exact (hw_pos z t hz).ne'
    have hw0_ne : w x t ≠ 0 := (hw_pos x t hxt).ne'
    have hd_w : HasDerivAt (fun z ↦ w z t) (deriv (fun z ↦ w z t) x) x :=
      (hx_c3.differentiableAt (by norm_num)).hasDerivAt
    have hd_wx : HasDerivAt (fun z ↦ deriv (fun r ↦ w r t) z)
        (deriv (fun y ↦ deriv (fun r ↦ w r t) y) x) x :=
      (hx_c2_wx.differentiableAt two_ne_zero).hasDerivAt
    have hd_wxx : HasDerivAt (fun z ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) z)
        (deriv (fun u ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) u) x) x :=
      (hx_c1_wxx.differentiableAt one_ne_zero).hasDerivAt
    -- Time derivatives `w_t` and `(w_x)_t = (w_t)_x = ε w_{xxx}`
    have ht_w : DifferentiableAt ℝ (fun s ↦ w x s) t :=
      (hc3_at.comp t (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by norm_num)
    have hmixed := mixed_partials_symm_of_contDiffAt (hc3_at.of_le (by norm_num))
    have hwt_x_eq : (fun z ↦ deriv (fun s ↦ w z s) t) =ᶠ[𝓝 x]
        fun z ↦ ε * deriv (fun y ↦ deriv (fun r ↦ w r t) y) z := by
      have hmem : {z : ℝ | (z, t) ∈ Ω} ∈ 𝓝 x :=
        (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
      filter_upwards [hmem] with z hz
      exact hheat z t hz
    have hd_wt_x : HasDerivAt (fun z ↦ deriv (fun s ↦ w z s) t)
        (ε * deriv (fun u ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) u) x) x :=
      (hd_wxx.const_mul ε).congr_of_eventuallyEq hwt_x_eq
    have hd_wx_t : HasDerivAt (fun s ↦ deriv (fun z ↦ w z s) x)
        (ε * deriv (fun u ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) u) x) t := by
      have hval : fderiv ℝ (fderiv ℝ (Function.uncurry w)) (x, t) (0, 1) (1, 0) =
          ε * deriv (fun u ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) u) x := by
        dsimp only [Function.uncurry] at hmixed
        rw [← hmixed.2.1.deriv, ← hmixed.2.2, hd_wt_x.deriv]
      simpa [Function.uncurry, hval] using hmixed.2.1
    -- Differentiate `v = -2 ε w_x / w` in `t`, `x`, and `xx`
    set W := w x t
    set Wx := deriv (fun z ↦ w z t) x
    set Wxx := deriv (fun y ↦ deriv (fun r ↦ w r t) y) x
    set Wxxx := deriv (fun u ↦ deriv (fun y ↦ deriv (fun r ↦ w r t) y) u) x
    have hd_vt : HasDerivAt (fun s ↦ hopfColeVelocity ε w x s)
        ((-2 * ε * (ε * Wxxx) * W - (-2 * ε * Wx) * (ε * Wxx)) / W ^ 2) t := by
      unfold hopfColeVelocity
      have hnum : HasDerivAt (fun s ↦ -2 * ε * deriv (fun z ↦ w z s) x)
          (-2 * ε * (ε * Wxxx)) t := hd_wx_t.const_mul (-2 * ε)
      have hden : HasDerivAt (fun s ↦ w x s) (ε * Wxx) t := by
        rw [← hheat x t hxt]
        exact ht_w.hasDerivAt
      exact hnum.fun_div hden hw0_ne
    have hvx_ev : (fun z ↦ deriv (fun y ↦ hopfColeVelocity ε w y t) z) =ᶠ[𝓝 x]
        fun z ↦ (-2 * ε * deriv (fun y ↦ deriv (fun r ↦ w r t) y) z * w z t -
          (-2 * ε * deriv (fun r ↦ w r t) z) * deriv (fun r ↦ w r t) z) / (w z t) ^ 2 := by
      have hmem : {z : ℝ | (z, t) ∈ Ω} ∈ 𝓝 x :=
        (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxt
      filter_upwards [hmem] with z hz
      have hzc3 : ContDiffAt ℝ 3 (fun r ↦ w r t) z :=
        ((hw_c3 (z, t) hz).contDiffAt (hΩ.mem_nhds hz)).comp z
          (contDiff_id.prodMk contDiff_const).contDiffAt
      have hzw : HasDerivAt (fun r ↦ w r t) (deriv (fun r ↦ w r t) z) z :=
        (hzc3.differentiableAt (by norm_num)).hasDerivAt
      have hzwx : HasDerivAt (fun y ↦ deriv (fun r ↦ w r t) y)
          (deriv (fun y ↦ deriv (fun r ↦ w r t) y) z) z :=
        ((hzc3.derivWithin (m := 2) (by norm_num)).differentiableAt two_ne_zero).hasDerivAt
      exact ((hzwx.const_mul (-2 * ε)).fun_div hzw (hw_pos z t hz).ne').deriv
    have hd_vx : HasDerivAt (fun z ↦ hopfColeVelocity ε w z t)
        ((-2 * ε * Wxx * W - (-2 * ε * Wx) * Wx) / W ^ 2) x :=
      ((hd_wx.const_mul (-2 * ε)).fun_div hd_w hw0_ne)
    have hd_vxx : HasDerivAt (fun z ↦ deriv (fun y ↦ hopfColeVelocity ε w y t) z)
        (((-2 * ε * Wxxx * W + -2 * ε * Wxx * Wx -
            (-2 * ε * Wxx * Wx + -2 * ε * Wx * Wxx)) * W ^ 2 -
          (-2 * ε * Wxx * W - (-2 * ε * Wx) * Wx) * (2 * W * Wx)) / (W ^ 2) ^ 2) x := by
      have h1 : HasDerivAt
          (fun z ↦ -2 * ε * deriv (fun y ↦ deriv (fun r ↦ w r t) y) z * w z t)
          (-2 * ε * Wxxx * W + -2 * ε * Wxx * Wx) x :=
        (hd_wxx.const_mul (-2 * ε)).fun_mul hd_w
      have h2 : HasDerivAt
          (fun z ↦ (-2 * ε * deriv (fun r ↦ w r t) z) * deriv (fun r ↦ w r t) z)
          (-2 * ε * Wxx * Wx + -2 * ε * Wx * Wxx) x :=
        (hd_wx.const_mul (-2 * ε)).fun_mul hd_wx
      have hden2 : HasDerivAt (fun z ↦ (w z t) ^ 2) (2 * W * Wx) x := by
        have hc := (hasDerivAt_pow 2 W).comp x hd_w
        convert (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x) using 1
      exact ((h1.fun_sub h2).fun_div hden2 (pow_ne_zero 2 hw0_ne)).congr_of_eventuallyEq hvx_ev
    refine ⟨hd_vt.differentiableAt, hd_vx.differentiableAt, hd_vxx.differentiableAt, ?_⟩
    rw [hd_vt.deriv, hd_vx.deriv, hd_vxx.deriv]
    have hhc_val : hopfColeVelocity ε w x t = -2 * ε * Wx / W := rfl
    rw [hhc_val]
    have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 hw0_ne
    have hW4 : (W ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hW2
    field_simp [hw0_ne, hW2, hW4]
    ring
  refine ⟨hv, ?_⟩
  have heq_u : (fun x t ↦ shiftedBurgersVel k j (viscousLevelSetVelocity ε k j w x t)) =
      hopfColeVelocity ε w := by
    ext x t
    simp only [shiftedBurgersVel_def, viscousLevelSetVelocity, add_sub_cancel_right]
  exact (isParabolicElastodynamicsSolution_levelSet_iff ε k c j hΩ
    (u := viscousLevelSetVelocity ε k j w)).mpr (heq_u.symm ▸ hv)

/-! ### 3.9 Distributional weak solution of system (1.1) (`main.tex`, lines 684–688, 771–798) -/

/-- Admissible `C^2` test function compactly supported in the open quarter plane `x > 0, t > 0`
(`main.tex`, line 790). -/
@[expose] def IsQuarterPlaneTestFunction (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ quarterPlane

/-- Concrete smooth tensor-product bump function centered at `(2, 2) ∈ quarterPlane` built from
`Real.smoothTransition`, supported in `[1, 3] × [1, 3] ⊆ quarterPlane` and equal to `1` at `(2, 2)`.
-/
@[expose] def quarterPlaneTestBump (p : ℝ × ℝ) : ℝ :=
  (Real.smoothTransition (p.1 - 1) * Real.smoothTransition (3 - p.1)) *
    (Real.smoothTransition (p.2 - 1) * Real.smoothTransition (3 - p.2))

/-- `quarterPlaneTestBump` is a concrete non-trivial witness for `IsQuarterPlaneTestFunction`
(`quarterPlaneTestBump (2, 2) = 1 > 0`). -/
theorem isQuarterPlaneTestFunction_quarterPlaneTestBump :
    IsQuarterPlaneTestFunction quarterPlaneTestBump ∧ quarterPlaneTestBump (2, 2) = 1 := by
  have h1d_zero : ∀ z : ℝ, z ∉ Icc (1 : ℝ) 3 →
      Real.smoothTransition (z - 1) * Real.smoothTransition (3 - z) = 0 := by
    intro z hz
    by_cases h1 : z ≤ 1
    · rw [Real.smoothTransition.zero_of_nonpos (x := z - 1) (by linarith), zero_mul]
    · have h3 : 3 ≤ z := by
        by_contra hlt
        exact hz ⟨by linarith, by linarith⟩
      rw [Real.smoothTransition.zero_of_nonpos (x := 3 - z) (by linarith), mul_zero]
  have hsupp : Function.support quarterPlaneTestBump ⊆ Icc (1 : ℝ) 3 ×ˢ Icc (1 : ℝ) 3 := by
    intro p hp
    rw [Function.mem_support] at hp
    refine ⟨?_, ?_⟩
    · by_contra h1
      apply hp
      dsimp only [quarterPlaneTestBump]
      rw [h1d_zero p.1 h1, zero_mul]
    · by_contra h2
      apply hp
      dsimp only [quarterPlaneTestBump]
      rw [h1d_zero p.2 h2, mul_zero]
  have htsupp : tsupport quarterPlaneTestBump ⊆ Icc (1 : ℝ) 3 ×ˢ Icc (1 : ℝ) 3 :=
    closure_minimal hsupp (isClosed_Icc.prod isClosed_Icc)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold quarterPlaneTestBump
    exact ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst))).mul
      ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)))
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc) hsupp
  · intro p hp
    obtain ⟨h1, h2⟩ := htsupp hp
    exact ⟨by linarith [h1.1], by linarith [h2.1]⟩
  · dsimp only [quarterPlaneTestBump]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have h32 : (3 : ℝ) - 2 = 1 := by norm_num
    rw [h21, h32, Real.smoothTransition.one]
    ring

/-- Distributional weak solution `(u, σ)` of the elastodynamics system (1.1) on the `c`-level set
of the `j`-th Riemann invariant (`main.tex`, lines 684–687, 771–798), with explicit `#3132`
`IntegrableOn` guards on `quarterPlane` for every test function `φ`:
1. `σ(x, t) + (-1)^j k u(x, t) = c` on `quarterPlane`;
2. weak conservation law `∫∫ (u φ_t + (u^2 / 2 - σ) φ_x) dx dt = 0` for the first equation of (1.1);
3. weak Burgers form `∫∫ (u φ_t + (u^2 / 2 - (-1)^{j+1} k u) φ_x) dx dt = 0` (`main.tex`, line 796);
4. weak second equation `∫∫ (σ φ_t + ((σ - c) u / 2 - k^2 u) φ_x) dx dt = 0` on the level set. -/
@[expose] def IsWeakLevelSetElastodynamicsSolution (k c : ℝ) (j : ℕ) (u σ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ t > 0, riemannInvariantJ k j (u x t) (σ x t) = c) ∧
  ∀ φ : ℝ × ℝ → ℝ, IsQuarterPlaneTestFunction φ →
    let φt := fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2
    let φx := fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, p.2)) p.1
    IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * φt p +
      (u p.1 p.2 ^ 2 / 2 - σ p.1 p.2) * φx p) quarterPlane volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * φt p +
      (u p.1 p.2 ^ 2 / 2 - (-1 : ℝ) ^ (j + 1) * k * u p.1 p.2) * φx p) quarterPlane volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ σ p.1 p.2 * φt p +
      ((σ p.1 p.2 - c) * u p.1 p.2 / 2 - k ^ 2 * u p.1 p.2) * φx p) quarterPlane volume ∧
    (∫ p in quarterPlane, (u p.1 p.2 * φt p +
      (u p.1 p.2 ^ 2 / 2 - σ p.1 p.2) * φx p)) = 0 ∧
    (∫ p in quarterPlane, (u p.1 p.2 * φt p +
      (u p.1 p.2 ^ 2 / 2 - (-1 : ℝ) ^ (j + 1) * k * u p.1 p.2) * φx p)) = 0 ∧
    (∫ p in quarterPlane, (σ p.1 p.2 * φt p +
      ((σ p.1 p.2 - c) * u p.1 p.2 / 2 - k ^ 2 * u p.1 p.2) * φx p)) = 0

/-- Compact support of `φ` inside `quarterPlane` is contained in a strictly positive closed box
`[a, b] × [t_1, t_2] ⊂ quarterPlane` with `φ` and its partial derivatives vanishing at the box
boundaries. -/
theorem exists_positive_box_of_testFunction {φ : ℝ × ℝ → ℝ} (hφ : IsQuarterPlaneTestFunction φ) :
    ∃ a b t₁ t₂ : ℝ, 0 < a ∧ a < b ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      tsupport φ ⊆ Ioo a b ×ˢ Ioo t₁ t₂ := by
  obtain ⟨_, hcomp, hsub⟩ := hφ
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 2, 1, 2, zero_lt_one, by norm_num, zero_lt_one, by norm_num, ?_⟩
    rw [hemp]
    exact empty_subset _
  · obtain ⟨p_xlo, hp_xlo, hxlo⟩ := hcomp.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨p_xhi, hp_xhi, hxhi⟩ := hcomp.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨p_tlo, hp_tlo, htlo⟩ := hcomp.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨p_thi, hp_thi, hthi⟩ := hcomp.exists_isMaxOn hne continuous_snd.continuousOn
    have hx0 : 0 < p_xlo.1 := (hsub hp_xlo).1
    have ht0 : 0 < p_tlo.2 := (hsub hp_tlo).2
    have hxb : p_xlo.1 ≤ p_xhi.1 := hxlo hp_xhi
    have htb : p_tlo.2 ≤ p_thi.2 := htlo hp_thi
    refine ⟨p_xlo.1 / 2, p_xhi.1 + 1, p_tlo.2 / 2, p_thi.2 + 1,
      by positivity, by linarith, by positivity, by linarith, ?_⟩
    rw [isMinOn_iff] at hxlo htlo
    rw [isMaxOn_iff] at hxhi hthi
    intro p hp
    exact ⟨⟨by linarith [hxlo p hp], by linarith [hxhi p hp]⟩,
      ⟨by linarith [htlo p hp], by linarith [hthi p hp]⟩⟩

/-- For any `φ` satisfying `IsQuarterPlaneTestFunction φ`, the partial derivatives `φ_x` and `φ_t`
vanish outside `tsupport φ` and have zero integral over `quarterPlane`. -/
theorem setIntegral_partials_eq_zero_of_testFunction {φ : ℝ × ℝ → ℝ}
    (hφ : IsQuarterPlaneTestFunction φ) :
    let φt := fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2
    let φx := fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, p.2)) p.1
    IntegrableOn φt quarterPlane volume ∧
    IntegrableOn φx quarterPlane volume ∧
    (∫ p in quarterPlane, φt p) = 0 ∧
    (∫ p in quarterPlane, φx p) = 0 := by
  obtain ⟨a, b, t₁, t₂, ha, hab, ht₁, ht₁₂, hbox⟩ := exists_positive_box_of_testFunction hφ
  obtain ⟨hc2, _, _⟩ := hφ
  set φt := fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  set φx := fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, p.2)) p.1
  have hdf : ContDiff ℝ 1 (fderiv ℝ φ) := hc2.fderiv_right (m := 1) (by norm_num)
  have hφt_eq : φt = fun p ↦ fderiv ℝ φ p (0, 1) := by
    ext ⟨x, t⟩
    have hd : DifferentiableAt ℝ φ (x, t) := hc2.contDiffAt.differentiableAt two_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x, s)) t hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
    exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t).deriv
  have hφx_eq : φx = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext ⟨x, t⟩
    have hd : DifferentiableAt ℝ φ (x, t) := hc2.contDiffAt.differentiableAt two_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, t)) x hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
    exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x).deriv
  have hφt_cont : Continuous φt := by
    rw [hφt_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hdf.continuous
  have hφx_cont : Continuous φx := by
    rw [hφx_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hdf.continuous
  have hzero_out : ∀ p ∉ Ioo a b ×ˢ Ioo t₁ t₂, φ p = 0 ∧ φt p = 0 ∧ φx p = 0 := by
    intro p hp
    have hnot : p ∉ tsupport φ := fun h ↦ hp (hbox h)
    have hzero_nhds : φ =ᶠ[𝓝 p] 0 := by
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      exact hnot
    have hf0 : fderiv ℝ φ p = 0 := by
      have hd0 : HasFDerivAt φ (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
        (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hzero_nhds
      exact hd0.fderiv
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      by rw [hφt_eq]; simp [hf0],
      by rw [hφx_eq]; simp [hf0]⟩
  let R := Ioo a b ×ˢ Ioo t₁ t₂
  have hR_sub : R ⊆ quarterPlane := by
    rintro ⟨x, t⟩ ⟨⟨hx1, _⟩, ⟨ht_1, _⟩⟩
    exact ⟨lt_trans ha hx1, lt_trans ht₁ ht_1⟩
  have hR_compact : IsCompact (Icc a b ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  have hφt_supp : Function.support φt ⊆ Icc a b ×ˢ Icc t₁ t₂ := by
    intro p hp
    by_contra hnot
    have hnot_open : p ∉ R := fun h ↦ hnot ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    exact hp (hzero_out p hnot_open).2.1
  have hφx_supp : Function.support φx ⊆ Icc a b ×ˢ Icc t₁ t₂ := by
    intro p hp
    by_contra hnot
    have hnot_open : p ∉ R := fun h ↦ hnot ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    exact hp (hzero_out p hnot_open).2.2
  have hφt_int : Integrable φt volume :=
    hφt_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hR_compact hφt_supp)
  have hφx_int : Integrable φx volume :=
    hφx_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hR_compact hφx_supp)
  refine ⟨hφt_int.integrableOn, hφx_int.integrableOn, ?_, ?_⟩
  · have heqR : (∫ p in quarterPlane, φt p) = ∫ p in Ioc a b ×ˢ Ioc t₁ t₂, φt p := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quarterPlane
        (fun p ⟨⟨hx1, _⟩, ⟨ht_1, _⟩⟩ ↦ ⟨lt_trans ha hx1, lt_trans ht₁ ht_1⟩)
        (fun p ⟨_, hp_not⟩ ↦ ?_)
      have hp_not_R : p ∉ R := fun h ↦
        hp_not ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩
      exact (hzero_out p hp_not_R).2.1
    rw [heqR, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod _ hφt_int.integrableOn]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x _ ↦ ?_)
    rw [← intervalIntegral.integral_of_le ht₁₂.le]
    have hd_s : ∀ s ∈ uIcc t₁ t₂, HasDerivAt (fun r ↦ φ (x, r)) (φt (x, s)) s := by
      intro s _
      have hd : DifferentiableAt ℝ φ (x, s) := hc2.contDiffAt.differentiableAt two_ne_zero
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (x, r)) s hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id' s))
      have hc' : HasDerivAt (fun r ↦ φ (x, r)) (fderiv ℝ φ (x, s) (0, 1)) s := by
        simpa [Function.comp_def] using hc
      rwa [hφt_eq]
    have hint_s : IntervalIntegrable (fun s ↦ φt (x, s)) volume t₁ t₂ :=
      (hφt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t₁ t₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hint_s]
    have h0_1 : φ (x, t₁) = 0 :=
      (hzero_out (x, t₁) (fun h ↦ (lt_irrefl t₁ h.2.1))).1
    have h0_2 : φ (x, t₂) = 0 :=
      (hzero_out (x, t₂) (fun h ↦ (lt_irrefl t₂ h.2.2))).1
    rw [h0_1, h0_2, sub_self]
  · have heqR : (∫ p in quarterPlane, φx p) = ∫ p in Ioc a b ×ˢ Ioc t₁ t₂, φx p := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quarterPlane
        (fun p ⟨⟨hx1, _⟩, ⟨ht_1, _⟩⟩ ↦ ⟨lt_trans ha hx1, lt_trans ht₁ ht_1⟩)
        (fun p ⟨_, hp_not⟩ ↦ ?_)
      have hp_not_R : p ∉ R := fun h ↦
        hp_not ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩
      exact (hzero_out p hp_not_R).2.2
    rw [heqR, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← setIntegral_prod_swap,
      setIntegral_prod (fun z ↦ φx z.swap)
        ((hφx_int.integrableOn :
          IntegrableOn φx (Ioc a b ×ˢ Ioc t₁ t₂) (volume.prod volume)).swap)]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun t _ ↦ ?_)
    simp only [Prod.swap_prod_mk]
    rw [← intervalIntegral.integral_of_le hab.le]
    have hd_z : ∀ z ∈ uIcc a b, HasDerivAt (fun r ↦ φ (r, t)) (φx (z, t)) z := by
      intro z _
      have hd : DifferentiableAt ℝ φ (z, t) := hc2.contDiffAt.differentiableAt two_ne_zero
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, t)) z hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))
      have hc' : HasDerivAt (fun r ↦ φ (r, t)) (fderiv ℝ φ (z, t) (1, 0)) z := by
        simpa [Function.comp_def] using hc
      rwa [hφx_eq]
    have hint_z : IntervalIntegrable (fun z ↦ φx (z, t)) volume a b :=
      (hφx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_z hint_z]
    have h0_1 : φ (a, t) = 0 :=
      (hzero_out (a, t) (fun h ↦ (lt_irrefl a h.1.1))).1
    have h0_2 : φ (b, t) = 0 :=
      (hzero_out (b, t) (fun h ↦ (lt_irrefl b h.1.2))).1
    rw [h0_1, h0_2, sub_self]

/-- Helper equivalence (`main.tex`, lines 772–783): if `p : ℝ → ℝ → ℝ` is bounded on finite-horizon
strips, `AEStronglyMeasurable` on `quarterPlane`, and solves weak inviscid Burgers
`∫∫ (p φ_t + (p^2 / 2) φ_x) = 0` for every `IsQuarterPlaneTestFunction φ`, then
`u = p + (-1)^{j+1} k` and `σ = levelSetStress k c j u` satisfy
`IsWeakLevelSetElastodynamicsSolution k c j u σ`. -/
theorem isWeakLevelSetElastodynamicsSolution_of_weakBurgers {k c : ℝ} {j : ℕ}
    {p : ℝ → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry p) (volume.restrict quarterPlane))
    (hp_bdd : ∀ T > 0, ∃ K_p ≥ 0, ∀ x > 0, ∀ t ∈ Ioc 0 T, |p x t| ≤ K_p)
    (hp_weak : ∀ φ : ℝ × ℝ → ℝ, IsQuarterPlaneTestFunction φ →
      (∫ q in quarterPlane, (p q.1 q.2 * deriv (fun s ↦ φ (q.1, s)) q.2 +
        (p q.1 q.2 ^ 2 / 2) * deriv (fun z ↦ φ (z, q.2)) q.1)) = 0) :
    let u := fun x t ↦ p x t + (-1 : ℝ) ^ (j + 1) * k
    let σ := fun x t ↦ levelSetStress k c j (u x t)
    IsWeakLevelSetElastodynamicsSolution k c j u σ := by
  set s := (-1 : ℝ) ^ (j + 1)
  set u := fun x t ↦ p x t + s * k
  set σ := fun x t ↦ levelSetStress k c j (u x t)
  refine ⟨fun x _ t _ ↦ (riemannInvariantJ_eq_iff_levelSetStress k c j _ _).mpr rfl, ?_⟩
  intro φ hφ
  obtain ⟨a, b, t₁, t₂, ha, hab, ht₁, ht₁₂, hbox⟩ := exists_positive_box_of_testFunction hφ
  obtain ⟨hφt_int, hφx_int, hφt_zero, hφx_zero⟩ := setIntegral_partials_eq_zero_of_testFunction hφ
  obtain ⟨K_p, hKp0, hKp⟩ := hp_bdd t₂ (lt_trans ht₁ ht₁₂)
  set φt := fun q : ℝ × ℝ ↦ deriv (fun r ↦ φ (q.1, r)) q.2
  set φx := fun q : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, q.2)) q.1
  have hzero_out : ∀ q ∈ quarterPlane, q ∉ Ioo a b ×ˢ Ioo t₁ t₂ → φt q = 0 ∧ φx q = 0 := by
    intro q _ hnotR
    have hnot : q ∉ tsupport φ := fun h ↦ hnotR (hbox h)
    have hzero_nhds : φ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ φ q = 0 :=
      ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hzero_nhds).fderiv
    have hd : DifferentiableAt ℝ φ q := hφ.1.contDiffAt.differentiableAt two_ne_zero
    have ht_d := (HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (q.1, r)) q.2 hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)))
    have hx_d := (HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, q.2)) q.1 hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)))
    exact ⟨by
      change deriv (fun r ↦ φ (q.1, r)) q.2 = 0
      rw [(by simpa [Function.comp_def] using ht_d : HasDerivAt _ _ q.2).deriv, hf0]
      simp,
      by
      change deriv (fun z ↦ φ (z, q.2)) q.1 = 0
      rw [(by simpa [Function.comp_def] using hx_d : HasDerivAt _ _ q.1).deriv, hf0]
      simp⟩
  --Integrability of `p * φt` and `p^2 / 2 * φx` on `quarterPlane`
  have hpφt_int : IntegrableOn (fun q : ℝ × ℝ ↦ p q.1 q.2 * φt q) quarterPlane volume := by
    refine Integrable.mono' (hφt_int.norm.const_mul K_p)
      (hp_meas.mul hφt_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with q hq
    by_cases hR : q ∈ Ioo a b ×ˢ Ioo t₁ t₂
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (hKp q.1 hq.1 q.2 ⟨hq.2, hR.2.2.le⟩) (norm_nonneg (φt q))
    · rw [(hzero_out q hq hR).1, mul_zero, norm_zero]
      linarith
  have hp2φx_int : IntegrableOn (fun q : ℝ × ℝ ↦ p q.1 q.2 ^ 2 / 2 * φx q) quarterPlane volume := by
    have hp2_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ p q.1 q.2 ^ 2 / 2)
        (volume.restrict quarterPlane) :=
      (((hp_meas.pow 2).mul_const (2⁻¹ : ℝ)).congr
        (ae_of_all _ fun q ↦ (div_eq_mul_inv (p q.1 q.2 ^ 2) 2).symm))
    refine Integrable.mono' (hφx_int.norm.const_mul (K_p ^ 2 / 2))
      (hp2_meas.mul hφx_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with q hq
    by_cases hR : q ∈ Ioo a b ×ˢ Ioo t₁ t₂
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p q.1 q.2 ^ 2 / 2)]
      have hp_le := hKp q.1 hq.1 q.2 ⟨hq.2, hR.2.2.le⟩
      have hsq : p q.1 q.2 ^ 2 / 2 ≤ K_p ^ 2 / 2 := by
        have := sq_le_sq.mpr (by rwa [abs_of_nonneg hKp0] : |p q.1 q.2| ≤ |K_p|)
        linarith
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg (φx q))
    · rw [(hzero_out q hq hR).2, mul_zero, norm_zero]
      linarith
  -- Express all three integrands as linear combinations of `p φt + (p^2/2) φx`, `φt`, and `φx`
  have hs2 : s ^ 2 = 1 := sign_pow_succ_sq_eq_one j
  have hid2 : ∀ q : ℝ × ℝ,
      u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q =
        (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q) +
        (s * k) * φt q + (-k ^ 2 / 2) * φx q := by
    intro q
    dsimp only [u]
    calc
      (p q.1 q.2 + s * k) * φt q +
          ((p q.1 q.2 + s * k) ^ 2 / 2 - s * k * (p q.1 q.2 + s * k)) * φx q
          = (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q) +
            (s * k) * φt q + (-s ^ 2 * k ^ 2 / 2) * φx q := by ring
      _ = (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q) +
            (s * k) * φt q + (-k ^ 2 / 2) * φx q := by rw [hs2]; ring
  have hid1 : ∀ q : ℝ × ℝ,
      u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - σ q.1 q.2) * φx q =
        (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q) - c * φx q := by
    intro q
    dsimp only [σ, levelSetStress_def]
    ring
  have hid3 : ∀ q : ℝ × ℝ,
      σ q.1 q.2 * φt q + ((σ q.1 q.2 - c) * u q.1 q.2 / 2 - k ^ 2 * u q.1 q.2) * φx q =
        (s * k) * (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q) +
        c * φt q := by
    intro q
    dsimp only [σ, levelSetStress_def]
    calc
      (s * k * u q.1 q.2 + c) * φt q +
          ((s * k * u q.1 q.2 + c - c) * u q.1 q.2 / 2 - k ^ 2 * u q.1 q.2) * φx q
          = (s * k) * (u q.1 q.2 * φt q + u q.1 q.2 ^ 2 / 2 * φx q) -
            s ^ 2 * k ^ 2 * u q.1 q.2 * φx q + c * φt q := by rw [hs2]; ring
      _ = (s * k) * (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q) +
            c * φt q := by ring
  have hbase_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q) quarterPlane volume :=
    hpφt_int.add hp2φx_int
  have hint2 : IntegrableOn
      (fun q : ℝ × ℝ ↦ u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q)
      quarterPlane volume := by
    rw [funext hid2]
    exact (hbase_int.add (hφt_int.const_mul (s * k))).add (hφx_int.const_mul (-k ^ 2 / 2))
  have hint1 : IntegrableOn
      (fun q : ℝ × ℝ ↦ u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - σ q.1 q.2) * φx q)
      quarterPlane volume := by
    rw [funext hid1]
    exact hint2.sub (hφx_int.const_mul c)
  have hint3 : IntegrableOn
      (fun q : ℝ × ℝ ↦ σ q.1 q.2 * φt q +
        ((σ q.1 q.2 - c) * u q.1 q.2 / 2 - k ^ 2 * u q.1 q.2) * φx q)
      quarterPlane volume := by
    -- note `q.2` in `u q.1 q.2`
    exact (by
      rw [funext hid3]
      exact (hint2.const_mul (s * k)).add (hφt_int.const_mul c))
  have hval2 : (∫ q in quarterPlane,
      (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q)) = 0 := by
    rw [funext hid2,
      integral_add (f := fun q : ℝ × ℝ ↦
        (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q) + (s * k) * φt q)
        (g := fun q : ℝ × ℝ ↦ (-k ^ 2 / 2) * φx q)
        (Integrable.add hbase_int (hφt_int.const_mul (s * k)))
        (hφx_int.const_mul (-k ^ 2 / 2)),
      integral_add (f := fun q : ℝ × ℝ ↦ p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q)
        (g := fun q : ℝ × ℝ ↦ (s * k) * φt q)
        hbase_int (hφt_int.const_mul (s * k)),
      integral_const_mul, integral_const_mul, hp_weak φ hφ, hφt_zero, hφx_zero]
    ring
  have hval1 : (∫ q in quarterPlane,
      (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - σ q.1 q.2) * φx q)) = 0 := by
    rw [funext hid1,
      integral_sub (f := fun q : ℝ × ℝ ↦
        u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q)
        (g := fun q : ℝ × ℝ ↦ c * φx q)
        hint2 (hφx_int.const_mul c),
      integral_const_mul, hval2, hφx_zero]
    ring
  have hval3 : (∫ q in quarterPlane,
      (σ q.1 q.2 * φt q + ((σ q.1 q.2 - c) * u q.1 q.2 / 2 - k ^ 2 * u q.1 q.2) * φx q)) = 0 := by
    rw [funext hid3,
      integral_add (f := fun q : ℝ × ℝ ↦
        (s * k) * (u q.1 q.2 * φt q + (u q.1 q.2 ^ 2 / 2 - s * k * u q.1 q.2) * φx q))
        (g := fun q : ℝ × ℝ ↦ c * φt q)
        (hint2.const_mul (s * k)) (hφt_int.const_mul c),
      integral_const_mul, integral_const_mul, hval2, hφt_zero]
    ring
  exact ⟨hint1, hint2, hint3, hval1, hval2, hval3⟩

/-- **Weak-limit passage via Dominated Convergence (`main.tex`, lines 784–798)**: if uniformly
bounded viscous approximations `u_n` (`|u_n| ≤ M` on `quarterPlane`, with `ε_n → 0`) satisfy the
viscous weak identity
`-(∫∫ (u_n φ_t + (u_n^2 / 2 - (-1)^{j+1} k u_n) φ_x)) = ε_n ∫∫ u_n φ_{xx}`
and converge almost everywhere on `quarterPlane` to `u`, then `u` satisfies the inviscid weak
identity `∫∫ (u φ_t + (u^2 / 2 - (-1)^{j+1} k u) φ_x) = 0`. -/
theorem weak_limit_passage_dominated_convergence {k M : ℝ} (hM : 0 ≤ M) {j : ℕ}
    {εSeq : ℕ → ℝ} (hε : Tendsto εSeq atTop (𝓝 0))
    {uSeq : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (Function.uncurry (uSeq n))
      (volume.restrict quarterPlane))
    (hbdd : ∀ n x t, (x, t) ∈ quarterPlane → |uSeq n x t| ≤ M)
    (hconv : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict quarterPlane),
      Tendsto (fun n ↦ uSeq n p.1 p.2) atTop (𝓝 (u p.1 p.2)))
    {φ : ℝ × ℝ → ℝ} (hφ : IsQuarterPlaneTestFunction φ)
    (hvisc : ∀ n,
      -(∫ p in quarterPlane,
          (uSeq n p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
            (uSeq n p.1 p.2 ^ 2 / 2 - (-1 : ℝ) ^ (j + 1) * k * uSeq n p.1 p.2) *
              deriv (fun z ↦ φ (z, p.2)) p.1)) =
        εSeq n * ∫ p in quarterPlane,
          uSeq n p.1 p.2 * deriv (fun y ↦ deriv (fun z ↦ φ (z, p.2)) y) p.1) :
    (∫ p in quarterPlane,
      (u p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
        (u p.1 p.2 ^ 2 / 2 - (-1 : ℝ) ^ (j + 1) * k * u p.1 p.2) *
          deriv (fun z ↦ φ (z, p.2)) p.1)) = 0 := by
  obtain ⟨a, b, t₁, t₂, ha, _, ht₁, _, hbox⟩ := exists_positive_box_of_testFunction hφ
  obtain ⟨hφt_int, hφx_int, _, _⟩ := setIntegral_partials_eq_zero_of_testFunction hφ
  set φt := fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  set φx := fun p : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, p.2)) p.1
  set φxx := fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ φ (z, p.2)) y) p.1
  set s := (-1 : ℝ) ^ (j + 1)
  let boundL : ℝ × ℝ → ℝ := fun p ↦
    M * |φt p| + (M ^ 2 / 2 + |k| * M) * |φx p|
  have hboundL_int : IntegrableOn boundL quarterPlane volume :=
    (hφt_int.norm.const_mul M).add (hφx_int.norm.const_mul (M ^ 2 / 2 + |k| * M))
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    uSeq n p.1 p.2 * φt p + (uSeq n p.1 p.2 ^ 2 / 2 - s * k * uSeq n p.1 p.2) * φx p
  let Flim : ℝ × ℝ → ℝ := fun p ↦
    u p.1 p.2 * φt p + (u p.1 p.2 ^ 2 / 2 - s * k * u p.1 p.2) * φx p
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict quarterPlane) := fun n ↦ by
    have hu2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ uSeq n p.1 p.2 ^ 2 / 2)
        (volume.restrict quarterPlane) :=
      (((hmeas n).pow 2).mul_const (2⁻¹ : ℝ)).congr
        (ae_of_all _ fun p ↦ (div_eq_mul_inv (uSeq n p.1 p.2 ^ 2) 2).symm)
    exact ((hmeas n).mul hφt_int.aestronglyMeasurable).add
      ((hu2.sub ((hmeas n).const_mul (s * k))).mul hφx_int.aestronglyMeasurable)
  have hF_dom : ∀ n, ∀ᵐ p ∂(volume.restrict quarterPlane), ‖F n p‖ ≤ boundL p := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
    have hu_le : |uSeq n p.1 p.2| ≤ M := hbdd n p.1 p.2 hp
    have hu2_le : uSeq n p.1 p.2 ^ 2 / 2 ≤ M ^ 2 / 2 := by
      have hsq := sq_le_sq.mpr (by rwa [abs_of_nonneg hM] : |uSeq n p.1 p.2| ≤ |M|)
      linarith
    have hsk : |s * k * uSeq n p.1 p.2| ≤ |k| * M := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg k)
    have hflux : |uSeq n p.1 p.2 ^ 2 / 2 - s * k * uSeq n p.1 p.2| ≤ M ^ 2 / 2 + |k| * M := by
      have htri := abs_sub (uSeq n p.1 p.2 ^ 2 / 2) (s * k * uSeq n p.1 p.2)
      rw [abs_of_nonneg (by positivity : 0 ≤ uSeq n p.1 p.2 ^ 2 / 2)] at htri
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [F, boundL]
    calc
      |uSeq n p.1 p.2 * φt p + (uSeq n p.1 p.2 ^ 2 / 2 - s * k * uSeq n p.1 p.2) * φx p|
          ≤ |uSeq n p.1 p.2 * φt p| +
            |(uSeq n p.1 p.2 ^ 2 / 2 - s * k * uSeq n p.1 p.2) * φx p| := abs_add_le _ _
      _ = |uSeq n p.1 p.2| * |φt p| +
            |uSeq n p.1 p.2 ^ 2 / 2 - s * k * uSeq n p.1 p.2| * |φx p| := by
            rw [abs_mul, abs_mul]
      _ ≤ M * |φt p| + (M ^ 2 / 2 + |k| * M) * |φx p| := add_le_add
            (mul_le_mul_of_nonneg_right hu_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hflux (abs_nonneg _))
  have hF_tendsto : ∀ᵐ p ∂(volume.restrict quarterPlane),
      Tendsto (fun n ↦ F n p) atTop (𝓝 (Flim p)) := by
    filter_upwards [hconv] with p hp
    dsimp only [F, Flim]
    exact (hp.mul_const (φt p)).add
      ((((hp.pow 2).div_const 2).sub (hp.const_mul (s * k))).mul_const (φx p))
  have hLHS := tendsto_integral_of_dominated_convergence boundL hF_meas hboundL_int hF_dom
    hF_tendsto
  -- Bound the RHS `ε_n ∫ u_n φ_{xx} → 0`
  have hφxx_cont : Continuous φxx := by
    have hdf2 : Continuous (iteratedFDeriv ℝ 2 φ) :=
      hφ.1.continuous_iteratedFDeriv le_rfl
    have hφxx_eq : φxx = fun p ↦ iteratedFDeriv ℝ 2 φ p ![(1, 0), (1, 0)] := by
      ext ⟨x, t⟩
      have hdf_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) (x, t) :=
        (hφ.1.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt one_ne_zero
      have h1 : (fun y ↦ deriv (fun z ↦ φ (z, t)) y) =
          fun y ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ (y, t)) := by
        ext y
        have hd : DifferentiableAt ℝ φ (y, t) := hφ.1.contDiffAt.differentiableAt two_ne_zero
        have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, t)) y hd.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y t))
        exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ y).deriv
      have hd2 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
        hdf_fderiv.hasFDerivAt).comp_hasDerivAt (f := fun y ↦ (y, t)) x
          (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
      change deriv (fun y ↦ deriv (fun z ↦ φ (z, t)) y) x = _
      rw [h1, (by simpa [Function.comp_def] using hd2 : HasDerivAt _ _ x).deriv,
        iteratedFDeriv_two_apply]
      rfl
    rw [hφxx_eq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ) ℝ
      ![(1, 0), (1, 0)]).continuous.comp hdf2
  have hφxx_supp : Function.support φxx ⊆ Icc a b ×ˢ Icc t₁ t₂ := by
    intro p hp
    by_contra hnot
    have hnotR : p ∉ Ioo a b ×ˢ Ioo t₁ t₂ := fun h ↦
      hnot ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    have hnot_ts : p ∉ tsupport φ := fun h ↦ hnotR (hbox h)
    have hzero_nhds : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
    have hz_slice : (fun z ↦ φ (z, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hzero_nhds
    have hderiv1_zero : (fun y ↦ deriv (fun z ↦ φ (z, p.2)) y) =ᶠ[𝓝 p.1] 0 := by
      obtain ⟨V, hV_nhds, hV_open, hp1_V⟩ := mem_nhds_iff.mp hz_slice
      filter_upwards [hV_open.mem_nhds hp1_V] with y hy
      have hy_ev : (fun z ↦ φ (z, p.2)) =ᶠ[𝓝 y] 0 :=
        Filter.mem_of_superset (hV_open.mem_nhds hy) hV_nhds
      exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hy_ev).deriv
    exact hp ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq hderiv1_zero).deriv
  have hφxx_int : IntegrableOn φxx quarterPlane volume :=
    (hφxx_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc) hφxx_supp)).integrableOn
  set C_xx := M * ∫ p in quarterPlane, ‖φxx p‖
  have hRHS : Tendsto (fun n ↦ εSeq n * ∫ p in quarterPlane, uSeq n p.1 p.2 * φxx p)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ |εSeq n| * C_xx) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ p in quarterPlane, uSeq n p.1 p.2 * φxx p‖
            ≤ ∫ p in quarterPlane, ‖uSeq n p.1 p.2 * φxx p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in quarterPlane, M * ‖φxx p‖ := by
              refine integral_mono_ae
                (((hmeas n).mul hφxx_int.aestronglyMeasurable).norm |> fun hm ↦ ?_)
                (hφxx_int.norm.const_mul M) ?_
              · refine Integrable.mono' (hφxx_int.norm.const_mul M) hm ?_
                filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
                rw [norm_norm, norm_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hbdd n p.1 p.2 hp) (norm_nonneg _)
              · filter_upwards [ae_restrict_mem measurableSet_quarterPlane] with p hp
                rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hbdd n p.1 p.2 hp) (norm_nonneg _)
        _ = C_xx := integral_const_mul M _
    · simpa using hε.abs.mul_const C_xx
  have hnegLHS : Tendsto (fun n ↦ -(∫ p in quarterPlane, F n p)) atTop
      (𝓝 (-(∫ p in quarterPlane, Flim p))) := hLHS.neg
  have hneg_zero : -(∫ p in quarterPlane, Flim p) = 0 :=
    tendsto_nhds_unique hnegLHS (hRHS.congr (fun n ↦ (hvisc n).symm))
  linarith

/-- **Weak-solution theorem for `(variationalVelocity, variationalStress)` (`main.tex`,
lines 684–687, 771–798)**: for any bounded measurable `u_0` and continuous `u_b`, the variational
pair `(u, σ)` is a distributional weak solution of system (1.1) on the `c`-level set of the `j`-th
Riemann invariant. -/
theorem variational_isWeakLevelSetElastodynamicsSolution {k c M₀ : ℝ} {j : ℕ}
    {u₀ u_b : ℝ → ℝ} (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    IsWeakLevelSetElastodynamicsSolution k c j
      (variationalVelocity k j u₀ u_b) (variationalStress k c j u₀ u_b) := by
  set U := variationalPotential k j u₀ u_b
  set p := variationalSlope k j u₀ u_b
  -- 1. Measurability of `p(x, t) = ∂_x U(x, t)` on `quarterPlane`
  have hU_cont : ContinuousOn (Function.uncurry U) quarterPlane :=
    (locallyLipschitzOn_variationalPotential hu₀ hub).continuousOn
  have hp_meas : AEStronglyMeasurable (Function.uncurry p) (volume.restrict quarterPlane) := by
    -- Extend `U` continuously off `quarterPlane` on each compact exhaustion or via difference
    -- quotients on `quarterPlane`
    let dq : ℕ → ℝ × ℝ → ℝ := fun n q ↦
      ((n : ℝ) + 1) * (U (q.1 + ((n : ℝ) + 1)⁻¹) q.2 - U q.1 q.2)
    have hdq_meas : ∀ n, AEStronglyMeasurable (dq n) (volume.restrict quarterPlane) := by
      intro n
      have hc : ContinuousOn (dq n) quarterPlane := by
        refine continuousOn_const.fun_mul ((hU_cont.comp
          ((continuousOn_fst.fun_add continuousOn_const).prodMk continuousOn_snd) ?_).fun_sub
          hU_cont)
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨by positivity, ht⟩
      exact hc.aestronglyMeasurable measurableSet_quarterPlane
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas ?_
    rw [ae_restrict_iff' measurableSet_quarterPlane]
    filter_upwards [ae_differentiableAt_variationalPotential (k := k) (j := j) hu₀ hub]
      with ⟨x, t⟩ hdiff ⟨hx, ht⟩
    have hd := hdiff ⟨hx, ht⟩
    have hUx : HasDerivAt (fun z ↦ U z t) (p x t) x := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, t)) x hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
      exact (hc : HasDerivAt (fun z ↦ U z t)
        ((fderiv ℝ (Function.uncurry U) (x, t)) (1, 0)) x).differentiableAt.hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hUx
    have hseq : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall (fun n ↦ ?_)⟩
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
        simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hinv
      · simp only [mem_compl_iff, mem_singleton_iff]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hcomp := hslope.comp hseq
    refine hcomp.congr (fun n ↦ ?_)
    dsimp only [dq, Function.comp_def, Function.uncurry]
    rw [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
  -- 2. Uniform bound `|p x t| ≤ K` on `{0 < x, 0 < t ≤ T}`
  have hp_bdd : ∀ T > 0, ∃ K_p ≥ 0, ∀ x > 0, ∀ t ∈ Ioc 0 T, |p x t| ≤ K_p := by
    intro T hT
    obtain ⟨K, hK⟩ := lipschitzOnWith_variationalPotential_strip (k := k) (j := j) hu₀ hub hT
    refine ⟨(K : ℝ), K.coe_nonneg, fun x hx t ⟨ht0, htT⟩ ↦ ?_⟩
    have hlip_x : LipschitzOnWith K (fun z ↦ U z t) (Ioi 0) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro z₁ hz₁ z₂ hz₂
      have h := hK.dist_le_mul (z₁, t) ⟨hz₁, ht0, htT⟩ (z₂, t) ⟨hz₂, ht0, htT⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
      exact h
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitzOn (Ioi_mem_nhds hx) hlip_x
  -- 3. Weak inviscid Burgers equation via Lipschitz IBP + Clairaut + Fubini + envelope HJ
  refine isWeakLevelSetElastodynamicsSolution_of_weakBurgers hp_meas hp_bdd ?_
  intro φ hφ
  obtain ⟨a, b, t₁, t₂, ha, hab, ht₁, ht₁₂, hbox⟩ := exists_positive_box_of_testFunction hφ
  obtain ⟨K, hK⟩ := lipschitzOnWith_variationalPotential_strip (k := k) (j := j)
    hu₀ hub (T := t₂) (lt_trans ht₁ ht₁₂)
  set φt := fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ (q.1, s)) q.2
  set φx := fun q : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, q.2)) q.1
  have hdf : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.1.fderiv_right (m := 1) (by norm_num)
  have hφt_c1 : ContDiff ℝ 1 φt := by
    have heq : φt = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ φ q) := by
      ext ⟨x, t⟩
      have hd : DifferentiableAt ℝ φ (x, t) := hφ.1.contDiffAt.differentiableAt two_ne_zero
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x, s)) t hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
      exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ t).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hdf
  have hφx_c1 : ContDiff ℝ 1 φx := by
    have heq : φx = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ q) := by
      ext ⟨x, t⟩
      have hd : DifferentiableAt ℝ φ (x, t) := hφ.1.contDiffAt.differentiableAt two_ne_zero
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, t)) x hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x t))
      exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hdf
  have hzero_out : ∀ q ∉ Ioo a b ×ˢ Ioo t₁ t₂, φt q = 0 ∧ φx q = 0 := by
    intro q hnotR
    have hnot : q ∉ tsupport φ := fun h ↦ hnotR (hbox h)
    have hzero_nhds : φ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ φ q = 0 :=
      ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hzero_nhds).fderiv
    have hd : DifferentiableAt ℝ φ q := hφ.1.contDiffAt.differentiableAt two_ne_zero
    have ht_d := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (q.1, r)) q.2 hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))
    have hx_d := HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, q.2)) q.1 hd.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2))
    exact ⟨by
      change deriv (fun r ↦ φ (q.1, r)) q.2 = 0
      rw [(by simpa [Function.comp_def] using ht_d : HasDerivAt _ _ q.2).deriv, hf0]; simp,
      by
      change deriv (fun z ↦ φ (z, q.2)) q.1 = 0
      rw [(by simpa [Function.comp_def] using hx_d : HasDerivAt _ _ q.1).deriv, hf0]; simp⟩
  -- Restrict integral from `quarterPlane` to box `B := Ioc a b ×ˢ Ioc t₁ t₂`
  let B := Ioc a b ×ˢ Ioc t₁ t₂
  have hB_sub : B ⊆ quarterPlane := fun q ⟨hq1, hq2⟩ ↦ ⟨lt_trans ha hq1.1, lt_trans ht₁ hq2.1⟩
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  -- Measurability & integrability on `B` of `U_x * φ_t`, `U_t * φ_x`, `(U_x^2 / 2) * φ_x`
  set Ut := fun x t ↦ deriv (fun s ↦ U x s) t
  have hUt_meas : AEStronglyMeasurable (Function.uncurry Ut) (volume.restrict quarterPlane) := by
    let dqt : ℕ → ℝ × ℝ → ℝ := fun n q ↦
      ((n : ℝ) + 1) * (U q.1 (q.2 + ((n : ℝ) + 1)⁻¹) - U q.1 q.2)
    have hdq_m : ∀ n, AEStronglyMeasurable (dqt n) (volume.restrict quarterPlane) := by
      intro n
      have hc : ContinuousOn (dqt n) quarterPlane := by
        refine continuousOn_const.fun_mul ((hU_cont.comp
          (continuousOn_fst.prodMk (continuousOn_snd.fun_add continuousOn_const)) ?_).fun_sub
          hU_cont)
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨hx, by positivity⟩
      exact hc.aestronglyMeasurable measurableSet_quarterPlane
    refine aestronglyMeasurable_of_tendsto_ae atTop hdq_m ?_
    rw [ae_restrict_iff' measurableSet_quarterPlane]
    filter_upwards [ae_differentiableAt_variationalPotential (k := k) (j := j) hu₀ hub]
      with ⟨x, t⟩ hdiff ⟨hx, ht⟩
    have hd := hdiff ⟨hx, ht⟩
    have hUt_d : HasDerivAt (fun s ↦ U x s) (Ut x t) t := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x, s)) t hd.hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
      exact (hc : HasDerivAt (fun s ↦ U x s)
        ((fderiv ℝ (Function.uncurry U) (x, t)) (0, 1)) t).differentiableAt.hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hUt_d
    have hseq : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall (fun n ↦ ?_)⟩
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop
        simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hinv
      · simp only [mem_compl_iff, mem_singleton_iff]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    refine (hslope.comp hseq).congr (fun n ↦ ?_)
    dsimp only [dqt, Function.comp_def, Function.uncurry]
    rw [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
  -- Using `Ut + p^2 / 2 = 0` a.e. on `quarterPlane`, rewrite `(p^2 / 2) * φx = -Ut * φx` a.e.
  have hae_hj : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict quarterPlane),
      p q.1 q.2 ^ 2 / 2 * φx q = -Ut q.1 q.2 * φx q := by
    rw [ae_restrict_iff' measurableSet_quarterPlane]
    filter_upwards [ae_differentiableAt_variationalPotential (k := k) (j := j) hu₀ hub]
      with ⟨x, t⟩ hdiff ⟨hx, ht⟩
    have henv := (variationalPotential_envelope_calculus (k := k) (j := j)
      hu₀ hub hx ht (hdiff ⟨hx, ht⟩)).2.2
    dsimp only [Ut, p, variationalSlope, U] at henv ⊢
    have h1 : (deriv (fun z ↦ variationalPotential k j u₀ u_b z t) x) ^ 2 / 2 =
        -deriv (fun s ↦ variationalPotential k j u₀ u_b x s) t := by linarith
    rw [h1]
  have hB_fin : volume B < ⊤ := by
    dsimp only [B]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hKbox : IsCompact (Icc a b ×ˢ Icc t₁ t₂) :=
    (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := t₁) (b := t₂))
  obtain ⟨M_t, hMt⟩ := hKbox.exists_bound_of_continuousOn
    (f := φt) hφt_c1.continuous.continuousOn
  obtain ⟨M_x, hMx⟩ := hKbox.exists_bound_of_continuousOn
    (f := φx) hφx_c1.continuous.continuousOn
  have hconst_B : ∀ C : ℝ, IntegrableOn (fun _ : ℝ × ℝ ↦ C) B volume :=
    fun _ ↦ integrableOn_const (hs := hB_fin.ne) (hC := ENNReal.coe_ne_top)
  have hpφt_B : IntegrableOn (fun q : ℝ × ℝ ↦ p q.1 q.2 * φt q) B volume := by
    refine Integrable.mono' (hconst_B ((K : ℝ) * (|M_t| + 1)))
      ((hp_meas.mono_set hB_sub).mul hφt_c1.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hB_meas] with ⟨x, t⟩ ⟨⟨hx1, hx2⟩, ⟨ht_1, ht_2⟩⟩
    rw [norm_mul]
    have hp_b : ‖p x t‖ ≤ (K : ℝ) := by
      have hlip_x : LipschitzOnWith K (fun z ↦ U z t) (Ioi 0) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro z₁ hz₁ z₂ hz₂
        have h := hK.dist_le_mul (z₁, t) ⟨hz₁, lt_trans ht₁ ht_1, ht_2⟩
          (z₂, t) ⟨hz₂, lt_trans ht₁ ht_1, ht_2⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
        exact h
      exact norm_deriv_le_of_lipschitzOn (Ioi_mem_nhds (lt_trans ha hx1)) hlip_x
    have hφ_b : ‖φt (x, t)‖ ≤ |M_t| + 1 :=
      le_trans (hMt (x, t) ⟨⟨hx1.le, hx2⟩, ⟨ht_1.le, ht_2⟩⟩)
        (by linarith [le_abs_self M_t])
    exact mul_le_mul hp_b hφ_b (norm_nonneg _) K.coe_nonneg
  have hUtφx_B : IntegrableOn (fun q : ℝ × ℝ ↦ Ut q.1 q.2 * φx q) B volume := by
    refine Integrable.mono' (hconst_B ((K : ℝ) * (|M_x| + 1)))
      ((hUt_meas.mono_set hB_sub).mul hφx_c1.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hB_meas] with ⟨x, t⟩ ⟨⟨hx1, hx2⟩, ⟨ht_1, ht_2⟩⟩
    rw [norm_mul]
    by_cases hteq : t = t₂
    · rw [hteq, (hzero_out (x, t₂) (fun h ↦ lt_irrefl t₂ h.2.2)).2, norm_zero, mul_zero]
      positivity
    · have hUt_b : ‖Ut x t‖ ≤ (K : ℝ) := by
        have hlip_t : LipschitzOnWith K (fun s ↦ U x s) (Ioo 0 t₂) := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro s₁ hs₁ s₂ hs₂
          have h := hK.dist_le_mul (x, s₁) ⟨lt_trans ha hx1, hs₁.1, hs₁.2.le⟩
            (x, s₂) ⟨lt_trans ha hx1, hs₂.1, hs₂.2.le⟩
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
          exact h
        exact norm_deriv_le_of_lipschitzOn
          (Ioo_mem_nhds (lt_trans ht₁ ht_1) (lt_of_le_of_ne ht_2 hteq)) hlip_t
      have hφ_b : ‖φx (x, t)‖ ≤ |M_x| + 1 :=
        le_trans (hMx (x, t) ⟨⟨hx1.le, hx2⟩, ⟨ht_1.le, ht_2⟩⟩)
          (by linarith [le_abs_self M_x])
      exact mul_le_mul hUt_b hφ_b (norm_nonneg _) K.coe_nonneg
  -- Restrict from `quarterPlane` to `B`
  have hrest : (∫ q in quarterPlane, (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q)) =
      ∫ q in B, (p q.1 q.2 * φt q - Ut q.1 q.2 * φx q) := by
    have h1 : (∫ q in quarterPlane, (p q.1 q.2 * φt q + p q.1 q.2 ^ 2 / 2 * φx q)) =
        ∫ q in quarterPlane, (p q.1 q.2 * φt q - Ut q.1 q.2 * φx q) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_hj] with q hq
      rw [hq]
      ring
    rw [h1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quarterPlane hB_sub
      (fun q ⟨_, hq_notB⟩ ↦ ?_)
    have hnotR : q ∉ Ioo a b ×ˢ Ioo t₁ t₂ := fun h ↦
      hq_notB ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩
    obtain ⟨h0t, h0x⟩ := hzero_out q hnotR
    rw [h0t, h0x, mul_zero, mul_zero, sub_self]
  rw [hrest, integral_sub hpφt_B hUtφx_B]
  -- Evaluate `∫_B p * φt` by swapping `(x, t) ↔ (t, x)` and integrating by parts in `x`
  have hibp_x : (∫ q in B, p q.1 q.2 * φt q) =
      -(∫ t in Ioc t₁ t₂, ∫ x in a..b, U x t * deriv (fun z ↦ φt (z, t)) x) := by
    dsimp only [B]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← setIntegral_prod_swap,
      setIntegral_prod (fun z ↦ p z.swap.1 z.swap.2 * φt z.swap)
        ((hpφt_B : IntegrableOn (fun q : ℝ × ℝ ↦ p q.1 q.2 * φt q)
          (Ioc a b ×ˢ Ioc t₁ t₂) (volume.prod volume)).swap)]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht_mem ↦ ?_)
    simp only [Prod.swap_prod_mk]
    rw [← intervalIntegral.integral_of_le hab.le]
    have hU_ac : AbsolutelyContinuousOnInterval (fun x ↦ U x t) a b := by
      refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
      rw [uIcc_of_le hab.le, lipschitzOnWith_iff_dist_le_mul]
      intro z₁ hz₁ z₂ hz₂
      have h := hK.dist_le_mul (z₁, t) ⟨lt_of_lt_of_le ha hz₁.1, lt_trans ht₁ ht_mem.1, ht_mem.2⟩
        (z₂, t) ⟨lt_of_lt_of_le ha hz₂.1, lt_trans ht₁ ht_mem.1, ht_mem.2⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
      exact h
    have hφt_ac : AbsolutelyContinuousOnInterval (fun x ↦ φt (x, t)) a b :=
      (hφt_c1.comp (contDiff_id.prodMk contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hU_ac hφt_ac
    have h0a : φt (a, t) = 0 := (hzero_out (a, t) (fun h ↦ lt_irrefl a h.1.1)).1
    have h0b : φt (b, t) = 0 := (hzero_out (b, t) (fun h ↦ lt_irrefl b h.1.2)).1
    rw [h0a, h0b, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    dsimp only [p, variationalSlope]
    linarith
  -- Evaluate `∫_B Ut * φx` via Fubini and integrating by parts in `t`
  have hibp_t : (∫ q in B, Ut q.1 q.2 * φx q) =
      -(∫ x in Ioc a b, ∫ t in t₁..t₂, U x t * deriv (fun s ↦ φx (x, s)) t) := by
    dsimp only [B]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod _ hUtφx_B, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx_mem ↦ ?_)
    rw [← intervalIntegral.integral_of_le ht₁₂.le]
    have hU_ac : AbsolutelyContinuousOnInterval (fun t ↦ U x t) t₁ t₂ := by
      refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
      rw [uIcc_of_le ht₁₂.le, lipschitzOnWith_iff_dist_le_mul]
      intro s₁ hs₁ s₂ hs₂
      have h := hK.dist_le_mul (x, s₁) ⟨lt_trans ha hx_mem.1, lt_of_lt_of_le ht₁ hs₁.1, hs₁.2⟩
        (x, s₂) ⟨lt_trans ha hx_mem.1, lt_of_lt_of_le ht₁ hs₂.1, hs₂.2⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      exact h
    have hφx_ac : AbsolutelyContinuousOnInterval (fun t ↦ φx (x, t)) t₁ t₂ :=
      (hφx_c1.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hU_ac hφx_ac
    have h0_1 : φx (x, t₁) = 0 := (hzero_out (x, t₁) (fun h ↦ lt_irrefl t₁ h.2.1)).2
    have h0_2 : φx (x, t₂) = 0 := (hzero_out (x, t₂) (fun h ↦ lt_irrefl t₂ h.2.2)).2
    rw [h0_1, h0_2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    dsimp only [Ut]
    linarith
  -- Clairaut symmetry `∂_x φ_t = ∂_t φ_x` and Fubini on the continuous integrand `U * ∂_x φ_t`
  have hclairaut : ∀ x t : ℝ, deriv (fun z ↦ φt (z, t)) x = deriv (fun s ↦ φx (x, s)) t :=
    fun x t ↦ (mixed_partials_symm_of_contDiffAt hφ.1.contDiffAt).2.2
  have hmixed_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1)
      (Icc a b ×ˢ Icc t₁ t₂) := by
    have hU_box : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ Icc t₁ t₂) :=
      hU_cont.mono (fun q ⟨hq1, hq2⟩ ↦ ⟨lt_of_lt_of_le ha hq1.1, lt_of_lt_of_le ht₁ hq2.1⟩)
    have hxt_eq : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ φt (z, q.2)) q.1) =
        fun q ↦ iteratedFDeriv ℝ 2 φ q ![(1, 0), (0, 1)] := by
      ext ⟨x, t⟩
      have hm := (mixed_partials_symm_of_contDiffAt (hφ.1.contDiffAt (x := (x, t)))).1.deriv
      rw [hm, iteratedFDeriv_two_apply]
      rfl
    have heq_prod :
        (fun q : ℝ × ℝ ↦ U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1) =
          fun q : ℝ × ℝ ↦
            Function.uncurry U q * iteratedFDeriv ℝ 2 φ q ![(1, 0), (0, 1)] := by
      ext ⟨x, t⟩
      exact congrArg (U x t * ·) (congrFun hxt_eq (x, t))
    rw [heq_prod]
    exact hU_box.fun_mul
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ) ℝ
        ![(1, 0), (0, 1)]).continuous.comp
        (hφ.1.continuous_iteratedFDeriv le_rfl)).continuousOn)
  have hbox_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1) B volume :=
    (hmixed_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap_box :
      (∫ t in Ioc t₁ t₂, ∫ x in a..b, U x t * deriv (fun z ↦ φt (z, t)) x) =
      (∫ x in Ioc a b, ∫ t in t₁..t₂, U x t * deriv (fun s ↦ φx (x, s)) t) := by
    have hlhs : (∫ t in Ioc t₁ t₂, ∫ x in a..b, U x t * deriv (fun z ↦ φt (z, t)) x) =
        ∫ q in B, U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1 := by
      dsimp only [B]
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← setIntegral_prod_swap,
        setIntegral_prod
          (fun z ↦ U z.swap.1 z.swap.2 * deriv (fun z_1 ↦ φt (z_1, z.swap.2)) z.swap.1)
          ((hbox_int : IntegrableOn
            (fun q : ℝ × ℝ ↦ U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1)
            (Ioc a b ×ˢ Ioc t₁ t₂) (volume.prod volume)).swap)]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ ?_)
      simp only [Prod.swap_prod_mk, intervalIntegral.integral_of_le hab.le]
    have hrhs : (∫ x in Ioc a b, ∫ t in t₁..t₂, U x t * deriv (fun s ↦ φx (x, s)) t) =
        ∫ q in B, U q.1 q.2 * deriv (fun z ↦ φt (z, q.2)) q.1 := by
      dsimp only [B]
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        setIntegral_prod _ hbox_int]
      refine setIntegral_congr_fun measurableSet_Ioc (fun x _ ↦ ?_)
      rw [intervalIntegral.integral_of_le ht₁₂.le]
      refine setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ ?_)
      rw [hclairaut]
    rw [hlhs, hrhs]
  rw [hibp_x, hibp_t, hswap_box, sub_self]

end Papers.arxiv_2408_08748
