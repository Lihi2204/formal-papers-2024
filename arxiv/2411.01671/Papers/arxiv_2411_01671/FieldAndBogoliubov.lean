module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.Variational.NullLagrangian
public import PaperLib.Geometry.RobertsonWalker.Ricci
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_01671.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Conformally Coupled Scalar Field and Bogoliubov Dynamics in Flat FLRW Spacetime

Formalization of the 4-dimensional spatially flat FLRW spacetime geometry, conformal-to-cosmic
time Ricci scalar transformation, conformally coupled scalar field Lagrangian and Fourier-mode
equations, adiabatic Bogoliubov ODE equivalence, Wronskian norm-squared invariant, second-order
real/imaginary Bogoliubov ODE system for `α_k`, and stabilized nonrelativistic energy-density
comparison from `arXiv:2411.01671v1`.

## Main declarations

* FLRW geometry & Ricci scalar: `flrwSpacetimeMetric`, `isLorentzianMetric_flrwSpacetimeMetric`,
  `scalarCurvature_flrwSpacetimeMetric`, `conformalTimeRicciScalar`,
  `ricciScalar_cosmic_eq_conformal`, `scalarCurvature_flrwSpacetimeMetric_conformal`.
* Conformal scalar Lagrangian & mode ODE: `conformalScalarLagrangian`, `rescaledScalarLagrangian`,
  `conformalRescalingPotential`, `conformalScalarLagrangian_eq_rescaled_sub_totalDeriv`,
  `rescaledModeLagrangian`, `conformalModeChiLagrangian`, `eulerLagrange1D_rescaledModeLagrangian`,
  `eulerLagrange1D_conformalModeChiLagrangian`, `conformalModeOp_eq_rescaledModeOp_div`,
  `conformalModeEq_iff_rescaledModeEq`.
* Adiabatic modes & Bogoliubov dynamics: `adiabaticModePlus`, `adiabaticModeMinus`,
  `hasDerivAt_adiabaticModePlus`, `hasDerivAt_adiabaticModeMinus`, `bogoliubov_ode_iff`,
  `modeEq_of_bogoliubov`, `bogoliubov_normSq_hasDerivAt_zero`, `bogoliubov_normSq_const`,
  `bogoliubov_normSq_invariant`, `bogoliubov_normSq_invariant_on`,
  `secondOrderBogoliubov_alpha_eq`, `secondOrderBogoliubov_re_im`.
* Energy density comparison: `producedEnergyDensity`, `nonrelEnergyDensityApprox`,
  `nonrelEnergyDensityApprox_le_producedEnergyDensity`.

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Sections II and IV.A:
  - Eqs. `(3)`–`(9)` (`main.tex:169-202`),
  - Eqs. `(10)`–`(14)` (`main.tex:205-237`),
  - Eqs. `(93a)`–`(93b)` (`main.tex:948-971`).

## Formalization notes

* Eq. `(13)` (`main.tex:222-230`) prints exponential signs `e^{-2i ...}` in `α̇_k` and `e^{+2i ...}`
  in `β̇_k`, which are opposite to the `+2i / -2i` signs derived directly from Eqs. `(10)`–`(12)`
  and used in Eqs. `(93a)`–`(93b)` (`main.tex:948-971`). Here `bogoliubov_ode_iff` and
  `secondOrderBogoliubov_*` formalize the consistent `+2i / -2i` system, while
  `bogoliubov_normSq_hasDerivAt_zero` applies to general real phase `θ` (covering both signs).
-/

@[expose] public section

namespace Papers.arxiv_2411_01671

open Complex Filter MeasureTheory Set TopologicalSpace Topology intervalIntegral
open scoped Manifold

/-! ### Private Calculus Helpers -/

private lemma contDiffAt_deriv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f t) :
    ContDiffAt ℝ n (deriv f) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact (((ContinuousLinearMap.apply ℝ F (1 : ℝ)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma hasDerivAt_deriv_of_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ (2 : ℕ) f t) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_succ (n := 1) hf).differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

/-! ### 1. Four-Dimensional Flat FLRW Spacetime and Ricci Scalar -/

section FLRWSpacetime

/-- Four-dimensional spatially flat FLRW Lorentzian warped-product metric `-dt² + a(t)² dx²` on
`U × EuclideanSpace ℝ (Fin 3)` for an open time interval `U` and smooth positive scale factor
`a : U → ℝ`. -/
noncomputable def flrwSpacetimeMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) a) (ha_pos : ∀ t : U, 0 < a t) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := U × EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.Manifold.grwWarpedMetric U a ha ha_pos
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)

/-- Propositional unfolding of `flrwSpacetimeMetric`. -/
lemma flrwSpacetimeMetric_def (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) a) (ha_pos : ∀ t : U, 0 < a t) :
    flrwSpacetimeMetric U a ha ha_pos =
      TauCeti.Manifold.grwWarpedMetric U a ha ha_pos
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) := rfl

/-- Pointwise evaluation of `flrwSpacetimeMetric`. -/
@[simp, grind =]
lemma flrwSpacetimeMetric_apply (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    flrwSpacetimeMetric U a ha ha_pos p u v =
      -(NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
            (TauCeti.Manifold.tangentSpaceProdEquiv p v).1)) +
        a p.1 ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p u).2)
            (NormedSpace.fromTangentSpace p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  rw [flrwSpacetimeMetric_def, TauCeti.Manifold.grwWarpedMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  rfl

/-- Every `flrwSpacetimeMetric` is a smooth Lorentzian metric of spatial dimension `3`. -/
theorem isLorentzianMetric_flrwSpacetimeMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) a) (ha_pos : ∀ t : U, 0 < a t) :
    TauCeti.Manifold.IsLorentzianMetric 3 (flrwSpacetimeMetric U a ha ha_pos) := by
  rw [flrwSpacetimeMetric_def]
  simpa only [finrank_euclideanSpace_fin] using
    TauCeti.Manifold.isLorentzianMetric_grwWarpedMetric U a ha ha_pos
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)

/-- Scalar curvature of the 4-dimensional flat FLRW spacetime metric:
`R(t, x) = 6 * (a''(t) / a(t)) + 6 * (a'(t) / a(t)) ^ 2`. -/
theorem scalarCurvature_flrwSpacetimeMetric (U : Opens ℝ) (a : U → ℝ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) a) (ha_pos : ∀ t : U, 0 < a t)
    (p : U × EuclideanSpace ℝ (Fin 3)) :
    (flrwSpacetimeMetric U a ha ha_pos).scalarCurvature
        (flrwSpacetimeMetric U a ha ha_pos).leviCivitaConnection p =
      6 * (TauCeti.Manifold.timeDeriv U (TauCeti.Manifold.timeDeriv U a) p.1 / a p.1) +
        6 * (TauCeti.Manifold.timeDeriv U a p.1 / a p.1) ^ 2 := by
  let gE := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := (⊤ : ℕ∞)) le_top
  have hscalE :
      gE.toNondegenerateMetric.scalarCurvature
        gE.toNondegenerateMetric.leviCivitaConnection p.2 = 0 := by
    rw [TauCeti.Manifold.scalarCurvature_toNondegenerateMetric_eq_of_inner_eq gE
      (fun y u v ↦ by rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]; rfl) p.2]
    exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space p.2
  rw [flrwSpacetimeMetric_def, TauCeti.Manifold.scalarCurvature_grwWarpedMetric, hscalE,
    finrank_euclideanSpace_fin]
  ring

/-- Ricci scalar expression `6 * a'' / a ^ 3` in conformal time `η` for a spatially flat FLRW
spacetime. -/
noncomputable def conformalTimeRicciScalar (a a'' : ℝ) : ℝ := 6 * a'' / a ^ 3

/-- Function-level unfolding of `conformalTimeRicciScalar`. -/
lemma conformalTimeRicciScalar_def : conformalTimeRicciScalar = fun a a'' ↦ 6 * a'' / a ^ 3 := rfl

/-- Pointwise evaluation of `conformalTimeRicciScalar`. -/
@[simp, grind =]
lemma conformalTimeRicciScalar_apply (a a'' : ℝ) :
    conformalTimeRicciScalar a a'' = 6 * a'' / a ^ 3 := rfl

/-- Conformal-to-cosmic time Ricci scalar identity: when `dt / dη = aConf` and
`aCosm (t s) = aConf s` on a neighborhood of `η` with `aCosm` twice continuously differentiable
at `t η` and `aConf η ≠ 0`, the cosmic-time FLRW scalar curvature
`6 * (aCosm'' / aCosm + (aCosm' / aCosm) ^ 2)` equals `6 * aConf'' / aConf ^ 3`. -/
theorem ricciScalar_cosmic_eq_conformal {aCosm aConf t : ℝ → ℝ} {η : ℝ}
    (haCosm : ContDiffAt ℝ (2 : ℕ) aCosm (t η))
    (ht : ∀ᶠ s in 𝓝 η, HasDerivAt t (aConf s) s)
    (hcomp : ∀ᶠ s in 𝓝 η, aCosm (t s) = aConf s) (haConf_ne : aConf η ≠ 0) :
    6 * (iteratedDeriv 2 aCosm (t η) / aCosm (t η) +
        (deriv aCosm (t η) / aCosm (t η)) ^ 2) =
      conformalTimeRicciScalar (aConf η) (iteratedDeriv 2 aConf η) := by
  have ht_cont : ContinuousAt t η := ht.self_of_nhds.continuousAt
  have haCosm_ev : ∀ᶠ u in 𝓝 (t η), ContDiffAt ℝ (2 : ℕ) aCosm u := haCosm.eventually (by decide)
  have hcomp_eq : (fun s ↦ aCosm (t s)) =ᶠ[𝓝 η] aConf := hcomp
  have hderiv_ev : deriv aConf =ᶠ[𝓝 η] fun s ↦ deriv aCosm (t s) * aConf s := by
    filter_upwards [ht, eventually_eventually_nhds.mpr hcomp_eq,
      ht_cont.eventually haCosm_ev] with s hts hcs_eq hcs
    have hcs' : aConf =ᶠ[𝓝 s] fun x ↦ aCosm (t x) := EventuallyEq.symm hcs_eq
    exact (((hcs.differentiableAt (by decide)).hasDerivAt.comp s hts).congr_of_eventuallyEq
      hcs').deriv
  have haConf1 : HasDerivAt aConf (deriv aCosm (t η) * aConf η) η :=
    (((haCosm.differentiableAt (by decide)).hasDerivAt).comp η ht.self_of_nhds
      ).congr_of_eventuallyEq hcomp_eq.symm
  have hd_comp : HasDerivAt (fun s ↦ deriv aCosm (t s) * aConf s)
      ((iteratedDeriv 2 aCosm (t η) * aConf η) * aConf η +
        deriv aCosm (t η) * (deriv aCosm (t η) * aConf η)) η :=
    ((hasDerivAt_deriv_of_two haCosm).comp η ht.self_of_nhds).mul haConf1
  have haConf2 : iteratedDeriv 2 aConf η =
      (iteratedDeriv 2 aCosm (t η) * aConf η) * aConf η +
        deriv aCosm (t η) * (deriv aCosm (t η) * aConf η) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hd_comp.deriv]
  rw [conformalTimeRicciScalar_apply, haConf2, hcomp_eq.eq_of_nhds]
  field_simp [haConf_ne]

/-- Bridge from the 4D FLRW manifold scalar curvature `scalarCurvature_flrwSpacetimeMetric` to
the conformal-time Ricci scalar `conformalTimeRicciScalar`. -/
theorem scalarCurvature_flrwSpacetimeMetric_conformal (U : Opens ℝ) {aCosmExt aConf t : ℝ → ℝ}
    (haCosm : ContDiff ℝ (⊤ : ℕ∞) aCosmExt) (ha_pos : ∀ u : U, 0 < aCosmExt u.1)
    {η : ℝ} (ht_mem : t η ∈ U) (ht : ∀ᶠ s in 𝓝 η, HasDerivAt t (aConf s) s)
    (hcomp : ∀ᶠ s in 𝓝 η, aCosmExt (t s) = aConf s) (haConf_ne : aConf η ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞) (aCosmExt ∘ Subtype.val : U → ℝ) :=
      haCosm.contMDiff.comp contMDiff_subtype_val
    (flrwSpacetimeMetric U (aCosmExt ∘ Subtype.val) ha ha_pos).scalarCurvature
        (flrwSpacetimeMetric U (aCosmExt ∘ Subtype.val) ha ha_pos).leviCivitaConnection
        (⟨t η, ht_mem⟩, x) =
      conformalTimeRicciScalar (aConf η) (iteratedDeriv 2 aConf η) := by
  intro ha
  have htd1 : TauCeti.Manifold.timeDeriv U (aCosmExt ∘ Subtype.val) =
      deriv aCosmExt ∘ Subtype.val := funext fun u ↦
    TauCeti.Manifold.timeDeriv_comp_subtypeVal U (haCosm.differentiable (by simp) u.1)
  have htd2 : TauCeti.Manifold.timeDeriv U
      (TauCeti.Manifold.timeDeriv U (aCosmExt ∘ Subtype.val)) ⟨t η, ht_mem⟩ =
      iteratedDeriv 2 aCosmExt (t η) := by
    rw [htd1, TauCeti.Manifold.timeDeriv_comp_subtypeVal U
      ((contDiffAt_deriv_of_succ (n := 1) (haCosm.contDiffAt.of_le (by simp))).differentiableAt
        one_ne_zero), iteratedDeriv_succ, iteratedDeriv_one]
  rw [scalarCurvature_flrwSpacetimeMetric, htd2, htd1]
  change 6 * (iteratedDeriv 2 aCosmExt (t η) / aCosmExt (t η)) +
      6 * (deriv aCosmExt (t η) / aCosmExt (t η)) ^ 2 = _
  rw [show 6 * (iteratedDeriv 2 aCosmExt (t η) / aCosmExt (t η)) +
      6 * (deriv aCosmExt (t η) / aCosmExt (t η)) ^ 2 =
      6 * (iteratedDeriv 2 aCosmExt (t η) / aCosmExt (t η) +
        (deriv aCosmExt (t η) / aCosmExt (t η)) ^ 2) by ring]
  exact ricciScalar_cosmic_eq_conformal (haCosm.contDiffAt.of_le (by simp)) ht hcomp haConf_ne

end FLRWSpacetime

/-! ### 2. Conformally Coupled Scalar Field Lagrangian and Mode ODE -/

section ConformalLagrangianAndModes

/-- Conformally coupled massive scalar field Lagrangian density in conformal time `η`:
`(a² / 2) * (φ'² - gradSq - a² * (mχ² + (1 / 6) * (6 * a'' / a³)) * φ²)`. -/
noncomputable def conformalScalarLagrangian (a a'' φ φ' gradSq mχ : ℝ) : ℝ :=
  a ^ 2 / 2 * (φ' ^ 2 - gradSq -
    a ^ 2 * (mχ ^ 2 + conformalCoupling * conformalTimeRicciScalar a a'') * φ ^ 2)

/-- Function-level unfolding of `conformalScalarLagrangian`. -/
lemma conformalScalarLagrangian_def :
    conformalScalarLagrangian = fun a a'' φ φ' gradSq mχ ↦ a ^ 2 / 2 * (φ' ^ 2 - gradSq -
      a ^ 2 * (mχ ^ 2 + conformalCoupling * conformalTimeRicciScalar a a'') * φ ^ 2) := rfl

/-- Pointwise evaluation of `conformalScalarLagrangian`. -/
@[simp, grind =]
lemma conformalScalarLagrangian_apply (a a'' φ φ' gradSq mχ : ℝ) :
    conformalScalarLagrangian a a'' φ φ' gradSq mχ = a ^ 2 / 2 * (φ' ^ 2 - gradSq -
      a ^ 2 * (mχ ^ 2 + conformalCoupling * conformalTimeRicciScalar a a'') * φ ^ 2) := rfl

/-- Rescaled canonical scalar field Lagrangian density `(1 / 2) * (χ'² - gradSq - a² * mχ² * χ²)`
for `χ = a * φ`. -/
noncomputable def rescaledScalarLagrangian (a χ χ' gradSq mχ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (χ' ^ 2 - gradSq - a ^ 2 * mχ ^ 2 * χ ^ 2)

/-- Function-level unfolding of `rescaledScalarLagrangian`. -/
lemma rescaledScalarLagrangian_def : rescaledScalarLagrangian = fun a χ χ' gradSq mχ ↦
    (1 / 2 : ℝ) * (χ' ^ 2 - gradSq - a ^ 2 * mχ ^ 2 * χ ^ 2) := rfl

/-- Pointwise evaluation of `rescaledScalarLagrangian`. -/
@[simp, grind =]
lemma rescaledScalarLagrangian_apply (a χ χ' gradSq mχ : ℝ) :
    rescaledScalarLagrangian a χ χ' gradSq mχ =
      (1 / 2 : ℝ) * (χ' ^ 2 - gradSq - a ^ 2 * mχ ^ 2 * χ ^ 2) := rfl

/-- Total-derivative gauge potential `Φ(q, η) = (1 / 2) * q² * (a'(η) / a(η))` relating the
conformally coupled scalar Lagrangian in `φ = χ / a` to the rescaled `χ` Lagrangian. -/
noncomputable def conformalRescalingPotential (a : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun (q, η) ↦ (1 / 2 : ℝ) * q ^ 2 * (deriv a η / a η)

/-- Function-level unfolding of `conformalRescalingPotential`. -/
lemma conformalRescalingPotential_def (a : ℝ → ℝ) :
    conformalRescalingPotential a = fun (q, η) ↦ (1 / 2 : ℝ) * q ^ 2 * (deriv a η / a η) := rfl

/-- Pointwise evaluation of `conformalRescalingPotential`. -/
@[simp, grind =]
lemma conformalRescalingPotential_apply (a : ℝ → ℝ) (q η : ℝ) :
    conformalRescalingPotential a (q, η) = (1 / 2 : ℝ) * q ^ 2 * (deriv a η / a η) := rfl

/-- Algebraic total-derivative identity relating `conformalScalarLagrangian` under the field
rescaling `φ = χ / a`, `gradPhiSq = gradChiSq / a²` to `rescaledScalarLagrangian` minus
`d/dη ((1 / 2) * χ² * a' / a)`. -/
theorem conformalScalarLagrangian_eq_rescaled_sub_totalDeriv {a : ℝ} (ha : a ≠ 0)
    (a' a'' χ χ' gradChiSq mχ : ℝ) :
    conformalScalarLagrangian a a'' (χ / a) ((χ' * a - χ * a') / a ^ 2)
        (gradChiSq / a ^ 2) mχ =
      rescaledScalarLagrangian a χ χ' gradChiSq mχ -
        (χ * (a' / a) * χ' + (1 / 2 : ℝ) * χ ^ 2 * ((a'' * a - a' ^ 2) / a ^ 2)) := by
  simp only [conformalScalarLagrangian_apply, rescaledScalarLagrangian_apply,
    conformalCoupling_apply, conformalTimeRicciScalar_apply]
  field_simp [ha]
  ring

/-- `TauCeti.totalTimeDeriv` of `conformalRescalingPotential a` evaluates to the exact
total-derivative correction `χ * (a' / a) * χ' + (1 / 2) * χ² * ((a'' a - a'²) / a²)`. -/
theorem totalTimeDeriv_conformalRescalingPotential {a : ℝ → ℝ} {η : ℝ}
    (ha : ContDiffAt ℝ (2 : ℕ) a η) (ha_ne : a η ≠ 0) (χ' χ : ℝ) :
    TauCeti.totalTimeDeriv (conformalRescalingPotential a) χ' χ η =
      χ * (deriv a η / a η) * χ' +
        (1 / 2 : ℝ) * χ ^ 2 * ((iteratedDeriv 2 a η * a η - deriv a η ^ 2) / a η ^ 2) := by
  have h1 : HasDerivAt (fun q ↦ conformalRescalingPotential a (q, η))
      (χ * (deriv a η / a η)) χ := by
    simpa [conformalRescalingPotential_apply, pow_one, mul_assoc] using
      ((hasDerivAt_pow 2 χ).const_mul (1 / 2 : ℝ)).mul_const (deriv a η / a η)
  have h2 : HasDerivAt (fun s ↦ conformalRescalingPotential a (χ, s))
      ((1 / 2 : ℝ) * χ ^ 2 * ((iteratedDeriv 2 a η * a η - deriv a η ^ 2) / a η ^ 2)) η := by
    simpa [conformalRescalingPotential_apply] using
      (((hasDerivAt_deriv_of_two ha).fun_div (ha.differentiableAt (by decide)).hasDerivAt
        ha_ne).const_mul ((1 / 2 : ℝ) * χ ^ 2)).congr_deriv (by ring)
  rw [TauCeti.totalTimeDeriv_def, partialFst_def, partialSnd_def, h1.deriv, h2.deriv]

/-- One-dimensional Fourier-mode Lagrangian for the rescaled mode `χ_k`. -/
noncomputable def rescaledModeLagrangian (k mχ : ℝ) (a : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, η) ↦ rescaledScalarLagrangian (a η) q v (k ^ 2 * q ^ 2) mχ

/-- Function-level unfolding of `rescaledModeLagrangian`. -/
lemma rescaledModeLagrangian_def (k mχ : ℝ) (a : ℝ → ℝ) :
    rescaledModeLagrangian k mχ a =
      fun (v, q, η) ↦ rescaledScalarLagrangian (a η) q v (k ^ 2 * q ^ 2) mχ := rfl

/-- Pointwise evaluation of `rescaledModeLagrangian`. -/
@[simp, grind =]
lemma rescaledModeLagrangian_apply (k mχ : ℝ) (a : ℝ → ℝ) (v q η : ℝ) :
    rescaledModeLagrangian k mχ a (v, q, η) =
      rescaledScalarLagrangian (a η) q v (k ^ 2 * q ^ 2) mχ := rfl

/-- Pulled-back one-dimensional Fourier-mode Lagrangian in `(χ', χ, η)` obtained from
`conformalScalarLagrangian` under `φ = χ / a`. -/
noncomputable def conformalModeChiLagrangian (k mχ : ℝ) (a : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, η) ↦
    conformalScalarLagrangian (a η) (iteratedDeriv 2 a η) (q / a η)
      ((v * a η - q * deriv a η) / a η ^ 2) (k ^ 2 * q ^ 2 / a η ^ 2) mχ

/-- Function-level unfolding of `conformalModeChiLagrangian`. -/
lemma conformalModeChiLagrangian_def (k mχ : ℝ) (a : ℝ → ℝ) :
    conformalModeChiLagrangian k mχ a =
      fun (v, q, η) ↦
        conformalScalarLagrangian (a η) (iteratedDeriv 2 a η) (q / a η)
          ((v * a η - q * deriv a η) / a η ^ 2) (k ^ 2 * q ^ 2 / a η ^ 2) mχ := rfl

/-- Pointwise evaluation of `conformalModeChiLagrangian`. -/
@[simp, grind =]
lemma conformalModeChiLagrangian_apply (k mχ : ℝ) (a : ℝ → ℝ) (v q η : ℝ) :
    conformalModeChiLagrangian k mχ a (v, q, η) =
      conformalScalarLagrangian (a η) (iteratedDeriv 2 a η) (q / a η)
        ((v * a η - q * deriv a η) / a η ^ 2) (k ^ 2 * q ^ 2 / a η ^ 2) mχ := rfl

private lemma lagrangianMomentum_rescaledMode (k mχ : ℝ) (a χ : ℝ → ℝ) :
    TauCeti.lagrangianMomentum (rescaledModeLagrangian k mχ a) χ = deriv χ := by
  funext s
  rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
  have hsq : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w ^ 2 - k ^ 2 * χ s ^ 2 -
      a s ^ 2 * mχ ^ 2 * χ s ^ 2)) (deriv χ s) (deriv χ s) := by
    simpa [pow_one] using ((((hasDerivAt_pow 2 (deriv χ s)).sub_const
      (k ^ 2 * χ s ^ 2)).sub_const (a s ^ 2 * mχ ^ 2 * χ s ^ 2)).const_mul (1 / 2 : ℝ))
  exact (hsq.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    simp only [rescaledModeLagrangian, rescaledScalarLagrangian_apply])).deriv

/-- `TauCeti.eulerLagrange1D` applied to `rescaledModeLagrangian` equals the harmonic mode
operator `χ'' + ω_k² χ`. -/
theorem eulerLagrange1D_rescaledModeLagrangian {k mχ : ℝ} {a χ : ℝ → ℝ} {η : ℝ} :
    TauCeti.eulerLagrange1D (rescaledModeLagrangian k mχ a) χ η =
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun s ↦ modeFreq k mχ a s ^ 2) χ η := by
  have hp : TauCeti.lagrangianPosDeriv (rescaledModeLagrangian k mχ a) (deriv χ η) (χ η) η =
      -(modeFreq k mχ a η ^ 2) * χ η := by
    rw [TauCeti.lagrangianPosDeriv_def]
    have hsq : HasDerivAt (fun q : ℝ ↦ (1 / 2 : ℝ) * (deriv χ η ^ 2 -
        modeFreq k mχ a η ^ 2 * q ^ 2)) (-(modeFreq k mχ a η ^ 2) * χ η) (χ η) :=
      ((((hasDerivAt_pow 2 (χ η)).const_mul (modeFreq k mχ a η ^ 2)).const_sub
        (deriv χ η ^ 2)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
    exact (hsq.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp only [rescaledModeLagrangian, rescaledScalarLagrangian_apply]
      rw [modeFreq_sq]
      ring)).deriv
  rw [TauCeti.eulerLagrange1D_def, lagrangianMomentum_rescaledMode, hp,
    ODE.secondOrderLinearOp_apply, iteratedDeriv_succ, iteratedDeriv_one]
  simp

/-- By `TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero`, the pulled-back conformal-time
Lagrangian `conformalModeChiLagrangian` yields the exact same Euler–Lagrange equation
`χ'' + ω_k² χ = 0` as `rescaledModeLagrangian` on any `C³` nonvanishing scale factor region. -/
theorem eulerLagrange1D_conformalModeChiLagrangian {I : Set ℝ} (hI : IsOpen I)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ (3 : ℕ) a I) (ha_ne : ∀ s ∈ I, a s ≠ 0)
    {χ : ℝ → ℝ} {η : ℝ} (hη : η ∈ I) (hχ : ContDiffAt ℝ (2 : ℕ) χ η) (k mχ : ℝ) :
    TauCeti.eulerLagrange1D (conformalModeChiLagrangian k mχ a) χ η =
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun s ↦ modeFreq k mχ a s ^ 2) χ η := by
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hI
  have hη_mem : (χ η, η) ∈ Ω := ⟨trivial, hη⟩
  have hda : ContDiffOn ℝ 2 (deriv a) I := fun s hs ↦
    (contDiffAt_deriv_of_succ (n := 2) ((ha s hs).contDiffAt (hI.mem_nhds hs))).contDiffWithinAt
  have hΦ : ContDiffOn ℝ 2 (conformalRescalingPotential a) Ω :=
    (contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul
      ((hda.div (ha.of_le (by norm_num)) ha_ne).comp contDiffOn_snd fun _ hp ↦ hp.2)
  let L₁ : ℝ × ℝ × ℝ → ℝ := rescaledModeLagrangian k mχ a
  let L₂ : ℝ × ℝ × ℝ → ℝ :=
    fun (v, q, s) ↦ TauCeti.totalTimeDeriv (conformalRescalingPotential a) v q s
  have heq : EqOn (conformalModeChiLagrangian k mχ a) (fun p ↦ L₁ p - L₂ p) (Set.univ ×ˢ Ω) := by
    rintro ⟨v, q, s⟩ ⟨_, _, hs⟩
    have ha_s : ContDiffAt ℝ (2 : ℕ) a s :=
      ((ha s hs).contDiffAt (hI.mem_nhds hs)).of_le (by norm_num)
    rw [conformalModeChiLagrangian,
      conformalScalarLagrangian_eq_rescaled_sub_totalDeriv (ha_ne s hs),
      ← totalTimeDeriv_conformalRescalingPotential ha_s (ha_ne s hs)]
    rfl
  have hcongr : TauCeti.eulerLagrange1D (conformalModeChiLagrangian k mχ a) χ η =
      TauCeti.eulerLagrange1D (fun p ↦ L₁ p - L₂ p) χ η :=
    TauCeti.eulerLagrange1D_congrOn_open (isOpen_univ.prod hΩ) heq (hχ.of_le one_le_two)
      ⟨trivial, hη_mem⟩
  have hmom_ev : TauCeti.lagrangianMomentum (fun p ↦ L₁ p - L₂ p) χ =ᶠ[𝓝 η]
      fun s ↦ TauCeti.lagrangianMomentum L₁ χ s - TauCeti.lagrangianMomentum L₂ χ s := by
    filter_upwards [hI.mem_nhds hη] with s _
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianMomentum_def,
      TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def,
      TauCeti.lagrangianVelDeriv_def, TauCeti.lagrangianVelDeriv_def]
    have hd1 : DifferentiableAt ℝ (fun w ↦ L₁ (w, χ s, s)) (deriv χ s) :=
      ((((differentiableAt_fun_id.fun_pow 2).sub_const (k ^ 2 * χ s ^ 2)).sub_const
        (a s ^ 2 * mχ ^ 2 * χ s ^ 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp only [L₁, rescaledModeLagrangian,
          rescaledScalarLagrangian_apply])
    have hd2 : DifferentiableAt ℝ (fun w ↦ L₂ (w, χ s, s)) (deriv χ s) :=
      ((differentiableAt_fun_id.const_mul (partialFst (conformalRescalingPotential a) (χ s, s))
        ).add_const (partialSnd (conformalRescalingPotential a) (χ s, s))
        ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
          simp [L₂, TauCeti.totalTimeDeriv_def, mul_comm])
    exact deriv_fun_sub hd1 hd2
  have hmom1_diff : DifferentiableAt ℝ (TauCeti.lagrangianMomentum L₁ χ) η := by
    rw [lagrangianMomentum_rescaledMode]
    exact (contDiffAt_deriv_of_succ (n := 1) hχ).differentiableAt one_ne_zero
  have hmom2_diff : DifferentiableAt ℝ (TauCeti.lagrangianMomentum L₂ χ) η := by
    have hm2 : TauCeti.lagrangianMomentum L₂ χ =
        fun s ↦ partialFst (conformalRescalingPotential a) (χ s, s) :=
      funext fun s ↦ TauCeti.lagrangianMomentum_totalTimeDeriv (conformalRescalingPotential a) χ s
    rw [hm2]
    have hg : DifferentiableAt ℝ (partialFst (conformalRescalingPotential a)) (χ η, η) :=
      ((hΦ.partialFst hΩ).contDiffAt (hΩ.mem_nhds hη_mem)).differentiableAt one_ne_zero
    have hmap : DifferentiableAt ℝ (fun x : ℝ ↦ (χ x, x)) η :=
      (hχ.differentiableAt (by decide)).prodMk differentiableAt_fun_id
    exact DifferentiableAt.comp (f := fun x : ℝ ↦ (χ x, x)) η hg hmap
  have hpos1_diff : DifferentiableAt ℝ (fun q ↦ L₁ (deriv χ η, q, η)) (χ η) :=
    ((((differentiableAt_fun_id.fun_pow 2).const_mul (modeFreq k mχ a η ^ 2)).const_sub
      (deriv χ η ^ 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp only [L₁, rescaledModeLagrangian, rescaledScalarLagrangian_apply]
        rw [modeFreq_sq]
        ring)
  have hpos2_diff : DifferentiableAt ℝ (fun q ↦ L₂ (deriv χ η, q, η)) (χ η) :=
    ((((hΦ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hη_mem).mul_const (deriv χ η)).add
      ((hΦ.partialSnd hΩ).differentiableAt_fst hΩ le_rfl hη_mem)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [L₂, TauCeti.totalTimeDeriv_def])
  have hsplit : TauCeti.eulerLagrange1D (fun p ↦ L₁ p - L₂ p) χ η =
      TauCeti.eulerLagrange1D L₁ χ η - TauCeti.eulerLagrange1D L₂ χ η := by
    rw [TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def,
      hmom_ev.deriv_eq, deriv_fun_sub hmom1_diff hmom2_diff, TauCeti.lagrangianPosDeriv_def,
      TauCeti.lagrangianPosDeriv_def, TauCeti.lagrangianPosDeriv_def,
      deriv_fun_sub hpos1_diff hpos2_diff]
    ring
  rw [hcongr, hsplit, TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero hΩ hΦ hχ hη_mem, sub_zero]
  exact eulerLagrange1D_rescaledModeLagrangian

/-- Exact pointwise differential operator identity relating the conformal-time Klein–Gordon mode
operator for `φ = χ / a` to the rescaled harmonic mode operator `χ'' + ω_k² χ`. -/
theorem conformalModeOp_eq_rescaledModeOp_div {a χ : ℝ → ℝ} {η : ℝ}
    (ha : ContDiffAt ℝ (2 : ℕ) a η) (hχ : ContDiffAt ℝ (2 : ℕ) χ η) (ha_ne : a η ≠ 0)
    (k mχ : ℝ) :
    let φ := fun s ↦ χ s / a s
    iteratedDeriv 2 φ η + 2 * (deriv a η / a η) * deriv φ η +
        (k ^ 2 + a η ^ 2 * (mχ ^ 2 + iteratedDeriv 2 a η / a η ^ 3)) * φ η =
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun s ↦ modeFreq k mχ a s ^ 2) χ η / a η := by
  intro φ
  have hφ_deriv_ev : deriv φ =ᶠ[𝓝 η]
      fun s ↦ (deriv χ s * a s - χ s * deriv a s) / a s ^ 2 := by
    filter_upwards [ha.eventually (by decide), hχ.eventually (by decide),
      ha.continuousAt.eventually_ne ha_ne] with s has hχs hne
    exact (((hχs : ContDiffAt ℝ (2 : ℕ) χ s).differentiableAt (by decide)).hasDerivAt.fun_div
      ((has : ContDiffAt ℝ (2 : ℕ) a s).differentiableAt (by decide)).hasDerivAt hne).deriv
  have hnum : HasDerivAt (fun s ↦ deriv χ s * a s - χ s * deriv a s)
      (iteratedDeriv 2 χ η * a η + deriv χ η * deriv a η -
        (deriv χ η * deriv a η + χ η * iteratedDeriv 2 a η)) η :=
    ((hasDerivAt_deriv_of_two hχ).mul (ha.differentiableAt (by decide)).hasDerivAt).sub
      ((hχ.differentiableAt (by decide)).hasDerivAt.mul (hasDerivAt_deriv_of_two ha))
  have hden : HasDerivAt (fun s ↦ a s ^ 2) (2 * a η ^ 1 * deriv a η) η :=
    (hasDerivAt_pow 2 (a η)).comp η (ha.differentiableAt (by decide)).hasDerivAt
  have hφ2 : iteratedDeriv 2 φ η =
      ((iteratedDeriv 2 χ η * a η - χ η * iteratedDeriv 2 a η) * a η ^ 2 -
        (deriv χ η * a η - χ η * deriv a η) * (2 * a η * deriv a η)) / (a η ^ 2) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hφ_deriv_ev.deriv_eq]
    convert (hnum.fun_div hden (pow_ne_zero 2 ha_ne)).deriv using 2
    ring
  rw [hφ2, hφ_deriv_ev.self_of_nhds, ODE.secondOrderLinearOp_apply, Pi.zero_apply, modeFreq_sq]
  dsimp only [φ]
  field_simp [ha_ne]
  ring

/-- Mode equation equivalence: for `C²` functions `a, χ` at `η` with `a η ≠ 0`, `φ = χ / a`
solves `φ'' + 2 (a' / a) φ' + (k² + a² (mχ² + a'' / a³)) φ = 0` at `η` iff `χ` solves
`χ'' + ω_k² χ = 0` at `η`. -/
theorem conformalModeEq_iff_rescaledModeEq {a χ : ℝ → ℝ} {η : ℝ}
    (ha : ContDiffAt ℝ (2 : ℕ) a η) (hχ : ContDiffAt ℝ (2 : ℕ) χ η) (ha_ne : a η ≠ 0)
    (k mχ : ℝ) :
    let φ := fun s ↦ χ s / a s
    iteratedDeriv 2 φ η + 2 * (deriv a η / a η) * deriv φ η +
        (k ^ 2 + a η ^ 2 * (mχ ^ 2 + iteratedDeriv 2 a η / a η ^ 3)) * φ η = 0 ↔
      ODE.secondOrderLinearOp (fun _ ↦ 1) 0 (fun s ↦ modeFreq k mχ a s ^ 2) χ η = 0 := by
  dsimp only
  rw [conformalModeOp_eq_rescaledModeOp_div ha hχ ha_ne k mχ, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right ha_ne, fun h ↦ Or.inl h⟩

end ConformalLagrangianAndModes

/-! ### 3. Adiabatic Modes, Bogoliubov ODE System, and Wronskian Invariant -/

section AdiabaticAndBogoliubov

/-- Positive-frequency adiabatic mode `φ_+(η) = exp (-i ∫_{η_i}^η ω(τ) dτ) / √(2 ω(η))`. -/
noncomputable def adiabaticModePlus (ω : ℝ → ℝ) (ηi η : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η))

/-- Negative-frequency adiabatic mode `φ_-(η) = exp (+i ∫_{η_i}^η ω(τ) dτ) / √(2 ω(η))`. -/
noncomputable def adiabaticModeMinus (ω : ℝ → ℝ) (ηi η : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η))

/-- Function-level unfolding of `adiabaticModePlus`. -/
lemma adiabaticModePlus_def (ω : ℝ → ℝ) (ηi : ℝ) : adiabaticModePlus ω ηi =
    fun η ↦ Complex.exp (-Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η)) := rfl

/-- Pointwise evaluation of `adiabaticModePlus`. -/
@[simp, grind =]
lemma adiabaticModePlus_apply (ω : ℝ → ℝ) (ηi η : ℝ) : adiabaticModePlus ω ηi η =
    Complex.exp (-Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η)) := rfl

/-- Function-level unfolding of `adiabaticModeMinus`. -/
lemma adiabaticModeMinus_def (ω : ℝ → ℝ) (ηi : ℝ) : adiabaticModeMinus ω ηi =
    fun η ↦ Complex.exp (Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η)) := rfl

/-- Pointwise evaluation of `adiabaticModeMinus`. -/
@[simp, grind =]
lemma adiabaticModeMinus_apply (ω : ℝ → ℝ) (ηi η : ℝ) : adiabaticModeMinus ω ηi η =
    Complex.exp (Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η)) := rfl

/-- Nonvanishing of `adiabaticModePlus` whenever `0 < ω η`. -/
lemma adiabaticModePlus_ne_zero {ω : ℝ → ℝ} {ηi η : ℝ} (hω : 0 < ω η) :
    adiabaticModePlus ω ηi η ≠ 0 := by
  rw [adiabaticModePlus_apply]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Nonvanishing of `adiabaticModeMinus` whenever `0 < ω η`. -/
lemma adiabaticModeMinus_ne_zero {ω : ℝ → ℝ} {ηi η : ℝ} (hω : 0 < ω η) :
    adiabaticModeMinus ω ηi η ≠ 0 := by
  rw [adiabaticModeMinus_apply]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Ratio `φ_-(η) / φ_+(η) = exp (2 i ∫_{η_i}^η ω(τ) dτ)` whenever `0 < ω η`. -/
lemma adiabaticModeMinus_div_adiabaticModePlus {ω : ℝ → ℝ} {ηi η : ℝ} (hω : 0 < ω η) :
    adiabaticModeMinus ω ηi η / adiabaticModePlus ω ηi η =
      Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) := by
  have hsq : (↑(Real.sqrt (2 * ω η)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [adiabaticModeMinus_apply, adiabaticModePlus_apply, div_div_div_cancel_right₀ hsq,
    ← Complex.exp_sub]
  congr 1; ring

/-- Ratio `φ_+(η) / φ_-(η) = exp (-2 i ∫_{η_i}^η ω(τ) dτ)` whenever `0 < ω η`. -/
lemma adiabaticModePlus_div_adiabaticModeMinus {ω : ℝ → ℝ} {ηi η : ℝ} (hω : 0 < ω η) :
    adiabaticModePlus ω ηi η / adiabaticModeMinus ω ηi η =
      Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) := by
  have hsq : (↑(Real.sqrt (2 * ω η)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [adiabaticModePlus_apply, adiabaticModeMinus_apply, div_div_div_cancel_right₀ hsq,
    ← Complex.exp_sub]
  congr 1; ring

private lemma hasDerivAt_adiabaticMode (σ : ℝ) {ω : ℝ → ℝ} {ηi η ω' : ℝ}
    (hω_cont : Continuous ω) (hω_pos : 0 < ω η) (hω' : HasDerivAt ω ω' η) :
    HasDerivAt (fun s ↦ Complex.exp (↑σ * Complex.I * ↑(∫ τ in ηi..s, ω τ)) /
        ↑(Real.sqrt (2 * ω s)))
      ((↑σ * Complex.I * ↑(ω η) - ↑(ω' / (2 * ω η))) *
        (Complex.exp (↑σ * Complex.I * ↑(∫ τ in ηi..η, ω τ)) / ↑(Real.sqrt (2 * ω η)))) η := by
  have hθ : HasDerivAt (fun s ↦ ∫ τ in ηi..s, ω τ) (ω η) η :=
    intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable ηi η)
      (hω_cont.stronglyMeasurableAtFilter volume (𝓝 η)) hω_cont.continuousAt
  have hnum := (hθ.ofReal_comp.const_mul (↑σ * Complex.I)).cexp
  have hden : HasDerivAt (fun s ↦ (Real.sqrt (2 * ω s) : ℂ))
      ↑((2 * ω') / (2 * Real.sqrt (2 * ω η))) η :=
    ((hω'.const_mul 2).sqrt (by positivity)).ofReal_comp
  have hC_ne : (↑(Real.sqrt (2 * ω η)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (↑(Real.sqrt (2 * ω η)) : ℂ) ^ 2 = ↑(2 * ω η) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hω_ne : (↑(ω η) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  refine (hnum.div hden hC_ne).congr_deriv ?_
  push_cast
  field_simp [hC_ne, hω_ne]
  rw [show (↑(Real.sqrt (2 * ω η)) : ℂ) ^ 2 = ↑(2 * ω η) from hsq2]
  push_cast; ring

/-- Derivative of `adiabaticModePlus`:
`φ_+'(η) = (-i ω(η) - ω'(η) / (2 ω(η))) * φ_+(η)`. -/
theorem hasDerivAt_adiabaticModePlus {ω : ℝ → ℝ} {ηi η ω' : ℝ}
    (hω_cont : Continuous ω) (hω_pos : 0 < ω η) (hω' : HasDerivAt ω ω' η) :
    HasDerivAt (adiabaticModePlus ω ηi)
      ((-Complex.I * ↑(ω η) - ↑(ω' / (2 * ω η))) * adiabaticModePlus ω ηi η) η := by
  simpa [adiabaticModePlus_def] using hasDerivAt_adiabaticMode (-1) hω_cont hω_pos hω'

/-- Derivative of `adiabaticModeMinus`:
`φ_-'(η) = (i ω(η) - ω'(η) / (2 ω(η))) * φ_-(η)`. -/
theorem hasDerivAt_adiabaticModeMinus {ω : ℝ → ℝ} {ηi η ω' : ℝ}
    (hω_cont : Continuous ω) (hω_pos : 0 < ω η) (hω' : HasDerivAt ω ω' η) :
    HasDerivAt (adiabaticModeMinus ω ηi)
      ((Complex.I * ↑(ω η) - ↑(ω' / (2 * ω η))) * adiabaticModeMinus ω ηi η) η := by
  simpa [adiabaticModeMinus_def] using hasDerivAt_adiabaticMode 1 hω_cont hω_pos hω'

/-- **Bogoliubov ODE equivalence** under the adiabatic expansion
`χ(s) = α(s) φ_+(s) + β(s) φ_-(s)` and first-derivative condition
`χ'(s) = -i ω(s) (α(s) φ_+(s) - β(s) φ_-(s))`: `χ''(η) + ω(η)² χ(η) = 0` holds if and only
if `α'(η) = (ω'(η) / (2 ω(η))) exp(+2i ∫ ω) β(η)` and
`β'(η) = (ω'(η) / (2 ω(η))) exp(-2i ∫ ω) α(η)`. -/
theorem bogoliubov_ode_iff {ω : ℝ → ℝ} {ηi η ω' : ℝ} {χ α β : ℝ → ℂ} {α' β' : ℂ}
    (hω_cont : Continuous ω) (hω_pos : 0 < ω η) (hω' : HasDerivAt ω ω' η)
    (hα : HasDerivAt α α' η) (hβ : HasDerivAt β β' η)
    (h10 : ∀ᶠ s in 𝓝 η,
      χ s = α s * adiabaticModePlus ω ηi s + β s * adiabaticModeMinus ω ηi s)
    (h12 : ∀ᶠ s in 𝓝 η,
      HasDerivAt χ (-Complex.I * ↑(ω s) *
        (α s * adiabaticModePlus ω ηi s - β s * adiabaticModeMinus ω ηi s)) s) :
    iteratedDeriv 2 χ η + (ω η : ℂ) ^ 2 * χ η = 0 ↔
      α' = ↑(ω' / (2 * ω η)) * Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η ∧
      β' = ↑(ω' / (2 * ω η)) * Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * α η := by
  set φp := adiabaticModePlus ω ηi η
  set φm := adiabaticModeMinus ω ηi η
  have hφp_d := hasDerivAt_adiabaticModePlus (ηi := ηi) hω_cont hω_pos hω'
  have hφm_d := hasDerivAt_adiabaticModeMinus (ηi := ηi) hω_cont hω_pos hω'
  have hgauge : α' * φp + β' * φm = ↑(ω' / (2 * ω η)) * (α η * φp + β η * φm) := by
    have hχ1 := ((hα.mul hφp_d).add (hβ.mul hφm_d)).congr_of_eventuallyEq h10
    linear_combination hχ1.unique h12.self_of_nhds
  have hdiff_rhs := (hω'.ofReal_comp.const_mul (-Complex.I)).fun_mul
    ((hα.fun_mul hφp_d).fun_sub (hβ.fun_mul hφm_d))
  have hmode_id : iteratedDeriv 2 χ η + (ω η : ℂ) ^ 2 * χ η =
      -Complex.I * ↑(ω η) *
        (α' * φp - β' * φm + ↑(ω' / (2 * ω η)) * (α η * φp - β η * φm)) := by
    have hdχ_ev : deriv χ =ᶠ[𝓝 η] fun s ↦ -Complex.I * ↑(ω s) *
        (α s * adiabaticModePlus ω ηi s - β s * adiabaticModeMinus ω ηi s) :=
      h12.mono fun _ hs ↦ hs.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdχ_ev.deriv_eq, hdiff_rhs.deriv,
      h10.self_of_nhds]
    have hω_ne : (↑(ω η) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    push_cast; field_simp [hω_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hIω_ne : -Complex.I * (↑(ω η) : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω_pos.ne')
  have hφp_ne : φp ≠ 0 := adiabaticModePlus_ne_zero hω_pos
  have hφm_ne : φm ≠ 0 := adiabaticModeMinus_ne_zero hω_pos
  have hratio_mp : Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * φp = φm := by
    rw [← adiabaticModeMinus_div_adiabaticModePlus hω_pos, div_mul_cancel₀ _ hφp_ne]
  have hratio_pm : Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * φm = φp := by
    rw [← adiabaticModePlus_div_adiabaticModeMinus hω_pos, div_mul_cancel₀ _ hφm_ne]
  rw [hmode_id, mul_eq_zero, or_iff_right hIω_ne]
  constructor
  · intro hmode
    refine ⟨mul_right_cancel₀ hφp_ne ?_, mul_right_cancel₀ hφm_ne ?_⟩
    · calc α' * φp = ↑(ω' / (2 * ω η)) * β η * φm := by linear_combination (hgauge + hmode) / 2
        _ = (↑(ω' / (2 * ω η)) * Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * β η) *
            φp := by rw [← hratio_mp]; ring
    · calc β' * φm = ↑(ω' / (2 * ω η)) * α η * φp := by linear_combination (hgauge - hmode) / 2
        _ = (↑(ω' / (2 * ω η)) * Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..η, ω τ)) * α η) *
            φm := by rw [← hratio_pm]; ring
  · rintro ⟨hαeq, hβeq⟩
    rw [hαeq, hβeq]
    linear_combination ↑(ω' / (2 * ω η)) * β η * hratio_mp -
      ↑(ω' / (2 * ω η)) * α η * hratio_pm

/-- Converse on an open neighborhood: any `(α, β)` solving the `+2i / -2i` Bogoliubov ODEs
automatically makes `χ = α φ_+ + β φ_-` satisfy the first-derivative condition and the mode
equation `χ'' + ω² χ = 0`. -/
theorem modeEq_of_bogoliubov {ω : ℝ → ℝ} {ηi η : ℝ} {χ α β : ℝ → ℂ}
    (hω_cont : Continuous ω) (hω_pos : 0 < ω η)
    (hω' : ∀ᶠ s in 𝓝 η, HasDerivAt ω (deriv ω s) s)
    (h10 : ∀ᶠ s in 𝓝 η,
      χ s = α s * adiabaticModePlus ω ηi s + β s * adiabaticModeMinus ω ηi s)
    (hα : ∀ᶠ s in 𝓝 η, HasDerivAt α
      (↑(deriv ω s / (2 * ω s)) *
        Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..s, ω τ)) * β s) s)
    (hβ : ∀ᶠ s in 𝓝 η, HasDerivAt β
      (↑(deriv ω s / (2 * ω s)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..s, ω τ)) * α s) s) :
    iteratedDeriv 2 χ η + (ω η : ℂ) ^ 2 * χ η = 0 := by
  have h10_eq : (fun s ↦ χ s) =ᶠ[𝓝 η]
      fun s ↦ α s * adiabaticModePlus ω ηi s + β s * adiabaticModeMinus ω ηi s := h10
  have h12 : ∀ᶠ s in 𝓝 η, HasDerivAt χ (-Complex.I * ↑(ω s) *
      (α s * adiabaticModePlus ω ηi s - β s * adiabaticModeMinus ω ηi s)) s := by
    filter_upwards [eventually_eventually_nhds.mpr h10_eq,
      hω_cont.continuousAt.eventually (Ioi_mem_nhds hω_pos), hω', hα, hβ] with
      s hs10 hspos hsω hsα hsβ
    have hφp := hasDerivAt_adiabaticModePlus (ηi := ηi) hω_cont hspos hsω
    have hφm := hasDerivAt_adiabaticModeMinus (ηi := ηi) hω_cont hspos hsω
    refine ((hsα.mul hφp).add (hsβ.mul hφm)).congr_of_eventuallyEq hs10 |>.congr_deriv ?_
    have hmp : Complex.exp (2 * Complex.I * ↑(∫ τ in ηi..s, ω τ)) * adiabaticModePlus ω ηi s =
        adiabaticModeMinus ω ηi s := by
      rw [← adiabaticModeMinus_div_adiabaticModePlus hspos,
        div_mul_cancel₀ _ (adiabaticModePlus_ne_zero hspos)]
    have hpm : Complex.exp (-2 * Complex.I * ↑(∫ τ in ηi..s, ω τ)) * adiabaticModeMinus ω ηi s =
        adiabaticModePlus ω ηi s := by
      rw [← adiabaticModePlus_div_adiabaticModeMinus hspos,
        div_mul_cancel₀ _ (adiabaticModeMinus_ne_zero hspos)]
    linear_combination ↑(deriv ω s / (2 * ω s)) * β s * hmp +
      ↑(deriv ω s / (2 * ω s)) * α s * hpm
  exact (bogoliubov_ode_iff hω_cont hω_pos hω'.self_of_nhds hα.self_of_nhds hβ.self_of_nhds
    h10 h12).mpr ⟨rfl, rfl⟩

/-- Wronskian derivative vanishing: for any `α, β : ℝ → ℂ` solving
`α'(t) = r * exp (I * θ) * β(t)` and `β'(t) = r * exp (-I * θ) * α(t)` with real `r, θ`
(covering both sign conventions `θ ↦ 2 * θ` and `θ ↦ -2 * θ`), `t ↦ ‖α t‖² - ‖β t‖²` has
derivative `0` at `t`. -/
theorem bogoliubov_normSq_hasDerivAt_zero {α β : ℝ → ℂ} {r θ t : ℝ}
    (hα : HasDerivAt α (↑r * Complex.exp (Complex.I * ↑θ) * β t) t)
    (hβ : HasDerivAt β (↑r * Complex.exp (-Complex.I * ↑θ) * α t) t) :
    HasDerivAt (fun s ↦ ‖α s‖ ^ 2 - ‖β s‖ ^ 2) 0 t := by
  have hsq : ∀ (z : ℝ → ℂ), (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re ^ 2 + (z s).im ^ 2 := by
    intro z; funext s; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hA : HasDerivAt (fun s ↦ ‖α s‖ ^ 2)
      (2 * (α t).re * (↑r * Complex.exp (Complex.I * ↑θ) * β t).re +
        2 * (α t).im * (↑r * Complex.exp (Complex.I * ↑θ) * β t).im) t := by
    rw [hsq α]
    exact (((hasDerivAt_re_comp hα).pow 2).add ((hasDerivAt_im_comp hα).pow 2)).congr_deriv
      (by norm_num)
  have hB : HasDerivAt (fun s ↦ ‖β s‖ ^ 2)
      (2 * (β t).re * (↑r * Complex.exp (-Complex.I * ↑θ) * α t).re +
        2 * (β t).im * (↑r * Complex.exp (-Complex.I * ↑θ) * α t).im) t := by
    rw [hsq β]
    exact (((hasDerivAt_re_comp hβ).pow 2).add ((hasDerivAt_im_comp hβ).pow 2)).congr_deriv
      (by norm_num)
  refine (hA.sub hB).congr_deriv ?_
  have he1 : Complex.exp (Complex.I * ↑θ) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-Complex.I * ↑θ) = ↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I := by
    rw [show -Complex.I * ↑θ = ↑(-θ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [he1, he2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Constancy of `‖α t‖² - ‖β t‖²` along global solutions of the Bogoliubov system on `ℝ`. -/
theorem bogoliubov_normSq_const {α β : ℝ → ℂ} {r θ : ℝ → ℝ}
    (hα : ∀ t, HasDerivAt α (↑(r t) * Complex.exp (Complex.I * ↑(θ t)) * β t) t)
    (hβ : ∀ t, HasDerivAt β (↑(r t) * Complex.exp (-Complex.I * ↑(θ t)) * α t) t)
    (t t_i : ℝ) : ‖α t‖ ^ 2 - ‖β t‖ ^ 2 = ‖α t_i‖ ^ 2 - ‖β t_i‖ ^ 2 := by
  have hd : ∀ s, HasDerivAt (fun τ ↦ ‖α τ‖ ^ 2 - ‖β τ‖ ^ 2) 0 s :=
    fun s ↦ bogoliubov_normSq_hasDerivAt_zero (hα s) (hβ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t t_i

/-- Wronskian normalization invariant `‖α t‖² - ‖β t‖² = 1` on `ℝ` for Bogoliubov coefficients
satisfying `α t_i = 1`, `β t_i = 0`. -/
theorem bogoliubov_normSq_invariant {α β : ℝ → ℂ} {r θ : ℝ → ℝ} {t_i : ℝ}
    (hα : ∀ t, HasDerivAt α (↑(r t) * Complex.exp (Complex.I * ↑(θ t)) * β t) t)
    (hβ : ∀ t, HasDerivAt β (↑(r t) * Complex.exp (-Complex.I * ↑(θ t)) * α t) t)
    (hαi : α t_i = 1) (hβi : β t_i = 0) (t : ℝ) : ‖α t‖ ^ 2 - ‖β t‖ ^ 2 = 1 := by
  rw [bogoliubov_normSq_const hα hβ t t_i, hαi, hβi]; norm_num

/-- Open-preconnected domain version of the Wronskian normalization invariant
`‖α t‖² - ‖β t‖² = 1`. -/
theorem bogoliubov_normSq_invariant_on {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {α β : ℝ → ℂ} {r θ : ℝ → ℝ} {t_i t : ℝ} (ht_i : t_i ∈ s) (ht : t ∈ s)
    (hα : ∀ τ ∈ s, HasDerivAt α (↑(r τ) * Complex.exp (Complex.I * ↑(θ τ)) * β τ) τ)
    (hβ : ∀ τ ∈ s, HasDerivAt β (↑(r τ) * Complex.exp (-Complex.I * ↑(θ τ)) * α τ) τ)
    (hαi : α t_i = 1) (hβi : β t_i = 0) : ‖α t‖ ^ 2 - ‖β t‖ ^ 2 = 1 := by
  have hd : ∀ τ ∈ s, HasDerivAt (fun u ↦ ‖α u‖ ^ 2 - ‖β u‖ ^ 2) 0 τ :=
    fun τ hτ ↦ bogoliubov_normSq_hasDerivAt_zero (hα τ hτ) (hβ τ hτ)
  have hconst := hs.is_const_of_deriv_eq_zero hsc
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht ht_i
  rw [hconst, hαi, hβi]; norm_num

private lemma hasDerivAt_bogoliubovRate {a : ℝ → ℝ} {k mχ t : ℝ}
    (ha_pos : ∀ s, 0 < a s) (ha_c2 : ContDiffAt ℝ (2 : ℕ) a t) (hmχ : mχ ≠ 0)
    (hH_ne : deriv a t / a t ≠ 0) :
    let ω := modeFreq k mχ a
    let H := fun s ↦ deriv a s / a s
    let r := fun s ↦ deriv ω s / (2 * ω s)
    r t = H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2) ∧
      HasDerivAt r (r t * ((deriv H t * ω t ^ 2 + 2 * H t ^ 2 * k ^ 2) / (H t * ω t ^ 2))) t := by
  intro ω H r
  have hω_pos : ∀ s, 0 < ω s := fun s ↦ modeFreq_pos (Or.inr ⟨hmχ, (ha_pos s).ne'⟩)
  let rAlg : ℝ → ℝ := fun s ↦ mχ ^ 2 * a s ^ 2 * H s / (2 * (k ^ 2 + mχ ^ 2 * a s ^ 2))
  have hr_eq_ev : r =ᶠ[𝓝 t] rAlg := by
    filter_upwards [ha_c2.eventually (by decide)] with s has
    have hda := ((has : ContDiffAt ℝ (2 : ℕ) a s).differentiableAt (by decide)).hasDerivAt
    have hrad : HasDerivAt (fun u ↦ k ^ 2 + mχ ^ 2 * a u ^ 2)
        (2 * mχ ^ 2 * a s * deriv a s) s :=
      (((hda.pow 2).const_mul (mχ ^ 2)).const_add (k ^ 2)).congr_deriv (by norm_num; ring)
    have hrad_ne : k ^ 2 + mχ ^ 2 * a s ^ 2 ≠ 0 := by
      rw [← modeFreq_sq]; exact (sq_pos_of_pos (hω_pos s)).ne'
    have hωd : HasDerivAt ω (2 * mχ ^ 2 * a s * deriv a s / (2 * ω s)) s := by
      have h := (hrad.sqrt hrad_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (modeFreq_apply k mχ a y).symm)
      rwa [← modeFreq_apply k mχ a s] at h
    have hωne : ω s ≠ 0 := (hω_pos s).ne'
    have hane : a s ≠ 0 := (ha_pos s).ne'
    dsimp only [r, rAlg, H]
    rw [hωd.deriv]
    simp only [ω, ← modeFreq_sq k mχ a s]
    field_simp [hωne, hane]
  have ha1 : HasDerivAt a (H t * a t) t :=
    ((ha_c2.differentiableAt (by decide)).hasDerivAt).congr_deriv
      (by simp only [H]; field_simp [(ha_pos t).ne'])
  have hH1 : HasDerivAt H (deriv H t) t :=
    (((contDiffAt_deriv_of_succ (n := 1) ha_c2).div (ha_c2.of_le one_le_two)
      (ha_pos t).ne').differentiableAt one_ne_zero).hasDerivAt
  have hr_num : HasDerivAt (fun s ↦ mχ ^ 2 * a s ^ 2 * H s)
      (2 * mχ ^ 2 * a t * (H t * a t) * H t + mχ ^ 2 * a t ^ 2 * deriv H t) t :=
    (((ha1.fun_pow 2).const_mul (mχ ^ 2)).fun_mul hH1).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hr_den : HasDerivAt (fun s ↦ 2 * (k ^ 2 + mχ ^ 2 * a s ^ 2))
      (4 * mχ ^ 2 * a t * (H t * a t)) t :=
    ((((ha1.fun_pow 2).const_mul (mχ ^ 2)).const_add (k ^ 2)).const_mul 2).congr_deriv (by ring)
  have hωsq : k ^ 2 + mχ ^ 2 * a t ^ 2 = ω t ^ 2 := (modeFreq_sq k mχ a t).symm
  have hr_den_ne : 2 * (k ^ 2 + mχ ^ 2 * a t ^ 2) ≠ 0 := by
    rw [hωsq]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hω_pos t).ne')
  have hr_val : r t = H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2) := by
    rw [hr_eq_ev.self_of_nhds]
    dsimp only [rAlg]
    rw [hωsq, show ω t ^ 2 - k ^ 2 = mχ ^ 2 * a t ^ 2 by linarith]; ring
  refine ⟨hr_val, ((hr_num.fun_div hr_den hr_den_ne).congr_of_eventuallyEq hr_eq_ev).congr_deriv ?_⟩
  rw [hr_eq_ev.self_of_nhds]
  dsimp only [rAlg]
  have hωne : ω t ≠ 0 := (hω_pos t).ne'
  have hHt_ne : H t ≠ 0 := hH_ne
  rw [hωsq]
  field_simp [hHt_ne, hωne]
  rw [show k ^ 2 = ω t ^ 2 - mχ ^ 2 * a t ^ 2 by linarith]
  ring

/-- Second-order complex Bogoliubov ODE for `α_k(t)` in cosmic time:
from the `+2i / -2i` cosmic-time Bogoliubov system with `ω_k = modeFreq k mχ a`, `H = a' / a ≠ 0`,
`mχ ≠ 0`, and `a > 0`, we obtain
`α''_k = ((H' ω_k² + 2 H² k²) / (H ω_k²) + 2i ω_k / a) α'_k + (H (ω_k² - k²) / (2 ω_k²))² α_k`. -/
theorem secondOrderBogoliubov_alpha_eq {a : ℝ → ℝ} {k mχ t_i t : ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ s, 0 < a s)
    (ha_c2 : ContDiffAt ℝ (2 : ℕ) a t) (hmχ : mχ ≠ 0)
    (hH_ne : deriv a t / a t ≠ 0) {α β : ℝ → ℂ}
    (hα : ∀ᶠ s in 𝓝 t, HasDerivAt α
      (↑(deriv (modeFreq k mχ a) s / (2 * modeFreq k mχ a s)) *
        Complex.exp (2 * Complex.I * ↑(∫ τ in t_i..s, modeFreq k mχ a τ / a τ)) * β s) s)
    (hβ : HasDerivAt β
      (↑(deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in t_i..t, modeFreq k mχ a τ / a τ)) * α t) t) :
    let ω := modeFreq k mχ a
    let H := fun s ↦ deriv a s / a s
    iteratedDeriv 2 α t =
      (Complex.ofReal ((deriv H t * ω t ^ 2 + 2 * H t ^ 2 * k ^ 2) / (H t * ω t ^ 2)) +
          2 * Complex.I * Complex.ofReal (ω t / a t)) * deriv α t +
        Complex.ofReal ((H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2) * α t := by
  intro ω H
  have hω_cont : Continuous ω := (continuous_const.add (continuous_const.mul (ha_cont.pow 2))).sqrt
  have hdiv_cont : Continuous (fun τ ↦ ω τ / a τ) := hω_cont.div ha_cont fun τ ↦ (ha_pos τ).ne'
  obtain ⟨hr_val, hr_deriv⟩ := hasDerivAt_bogoliubovRate (k := k) ha_pos ha_c2 hmχ hH_ne
  let r : ℝ → ℝ := fun s ↦ deriv ω s / (2 * ω s)
  have hθ : HasDerivAt (fun s ↦ ∫ τ in t_i..s, ω τ / a τ) (ω t / a t) t :=
    intervalIntegral.integral_hasDerivAt_right (hdiv_cont.intervalIntegrable t_i t)
      (hdiv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hdiv_cont.continuousAt
  have hE := (hθ.ofReal_comp.const_mul (2 * Complex.I)).cexp
  have hdα_ev : deriv α =ᶠ[𝓝 t] fun s ↦ Complex.ofReal (r s) *
      Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..s, ω τ / a τ)) * β s :=
    hα.mono fun _ hs ↦ hs.deriv
  have hdα_deriv := (hr_deriv.ofReal_comp.fun_mul hE).fun_mul hβ
  have hα2 : iteratedDeriv 2 α t =
      (Complex.ofReal (r t * ((deriv H t * ω t ^ 2 + 2 * H t ^ 2 * k ^ 2) / (H t * ω t ^ 2))) *
          Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) +
        Complex.ofReal (r t) *
          (Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) *
            (2 * Complex.I * Complex.ofReal (ω t / a t)))) * β t +
        Complex.ofReal (r t) *
          Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) *
          (Complex.ofReal (r t) *
            Complex.exp (-2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) * α t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdα_ev.deriv_eq]
    exact hdα_deriv.deriv
  have hexp_cancel :
      Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) *
        Complex.exp (-2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) = 1 := by
    rw [← Complex.exp_add, show 2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ) +
      -2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ) = 0 by ring, Complex.exp_zero]
  have hr_t : r t = H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2) := hr_val
  rw [hα2, hdα_ev.self_of_nhds]
  dsimp only
  rw [hr_t]
  simp only [Complex.ofReal_mul]
  have h1 : Complex.ofReal (H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) *
        Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) *
      (Complex.ofReal (H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) *
        Complex.exp (-2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) * α t) =
      Complex.ofReal ((H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2) * α t := by
    calc _ = Complex.ofReal (H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2 *
          (Complex.exp (2 * Complex.I * Complex.ofReal (∫ τ in t_i..t, ω τ / a τ)) *
            Complex.exp (-2 * Complex.I *
              Complex.ofReal (∫ τ in t_i..t, ω τ / a τ))) * α t := by
          ring
      _ = Complex.ofReal ((H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2) * α t := by
          rw [hexp_cancel, mul_one, Complex.ofReal_pow]
  rw [h1]
  ring

/-- Real and imaginary parts of the second-order Bogoliubov ODE for `α_k`:
`Re(α''_k) = ((H' ω_k² + 2 H² k²) / (H ω_k²)) Re(α'_k) - 2 (ω_k / a) Im(α'_k) +`
`(H (ω_k² - k²) / (2 ω_k²))² Re(α_k)`, and
`Im(α''_k) = ((H' ω_k² + 2 H² k²) / (H ω_k²)) Im(α'_k) + 2 (ω_k / a) Re(α'_k) +`
`(H (ω_k² - k²) / (2 ω_k²))² Im(α_k)`. -/
theorem secondOrderBogoliubov_re_im {a : ℝ → ℝ} {k mχ t_i t : ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ s, 0 < a s)
    (ha_c2 : ContDiffAt ℝ (2 : ℕ) a t) (hmχ : mχ ≠ 0)
    (hH_ne : deriv a t / a t ≠ 0) {α β : ℝ → ℂ}
    (hα : ∀ᶠ s in 𝓝 t, HasDerivAt α
      (↑(deriv (modeFreq k mχ a) s / (2 * modeFreq k mχ a s)) *
        Complex.exp (2 * Complex.I * ↑(∫ τ in t_i..s, modeFreq k mχ a τ / a τ)) * β s) s)
    (hβ : HasDerivAt β
      (↑(deriv (modeFreq k mχ a) t / (2 * modeFreq k mχ a t)) *
        Complex.exp (-2 * Complex.I * ↑(∫ τ in t_i..t, modeFreq k mχ a τ / a τ)) * α t) t) :
    let ω := modeFreq k mχ a
    let H := fun s ↦ deriv a s / a s
    let α_re : ℝ → ℝ := fun s ↦ (α s).re
    let α_im : ℝ → ℝ := fun s ↦ (α s).im
    iteratedDeriv 2 α_re t =
        deriv α_re t * ((deriv H t * ω t ^ 2 + 2 * H t ^ 2 * k ^ 2) / (H t * ω t ^ 2)) -
          2 * deriv α_im t * (ω t / a t) +
          α_re t * (H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2 ∧
      iteratedDeriv 2 α_im t =
        deriv α_im t * ((deriv H t * ω t ^ 2 + 2 * H t ^ 2 * k ^ 2) / (H t * ω t ^ 2)) +
          2 * deriv α_re t * (ω t / a t) +
          α_im t * (H t * (ω t ^ 2 - k ^ 2) / (2 * ω t ^ 2)) ^ 2 := by
  intro ω H α_re α_im
  have heq := secondOrderBogoliubov_alpha_eq ha_cont ha_pos ha_c2 hmχ hH_ne hα hβ
  have hω_cont : Continuous ω := (continuous_const.add (continuous_const.mul (ha_cont.pow 2))).sqrt
  have hdiv_cont : Continuous (fun τ ↦ ω τ / a τ) := hω_cont.div ha_cont fun τ ↦ (ha_pos τ).ne'
  obtain ⟨_, hr_deriv⟩ := hasDerivAt_bogoliubovRate (k := k) ha_pos ha_c2 hmχ hH_ne
  have hθ : HasDerivAt (fun s ↦ ∫ τ in t_i..s, ω τ / a τ) (ω t / a t) t :=
    intervalIntegral.integral_hasDerivAt_right (hdiv_cont.intervalIntegrable t_i t)
      (hdiv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hdiv_cont.continuousAt
  have hE := (hθ.ofReal_comp.const_mul (2 * Complex.I)).cexp
  have hd_α_diff : DifferentiableAt ℝ (deriv α) t :=
    DifferentiableAt.congr_of_eventuallyEq
      ((hr_deriv.ofReal_comp.differentiableAt.mul hE.differentiableAt).mul hβ.differentiableAt)
      (hα.mono fun _ hs ↦ hs.deriv)
  have hre_ev : deriv α_re =ᶠ[𝓝 t] fun s ↦ (deriv α s).re :=
    hα.mono fun _ hs ↦ by
      simpa [α_re] using (hasDerivAt_re_comp hs.differentiableAt.hasDerivAt).deriv
  have him_ev : deriv α_im =ᶠ[𝓝 t] fun s ↦ (deriv α s).im :=
    hα.mono fun _ hs ↦ by
      simpa [α_im] using (hasDerivAt_im_comp hs.differentiableAt.hasDerivAt).deriv
  have hd2_re : iteratedDeriv 2 α_re t = (iteratedDeriv 2 α t).re := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hre_ev.deriv_eq,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_re_comp hd_α_diff.hasDerivAt).deriv
  have hd2_im : iteratedDeriv 2 α_im t = (iteratedDeriv 2 α t).im := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, him_ev.deriv_eq,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_im_comp hd_α_diff.hasDerivAt).deriv
  rw [hd2_re, hd2_im, hre_ev.self_of_nhds, him_ev.self_of_nhds, heq]
  have hω_ne : modeFreq k mχ a t ≠ 0 :=
    (modeFreq_pos (Or.inr ⟨hmχ, (ha_pos t).ne'⟩)).ne'
  have ha_ne : a t ≠ 0 := (ha_pos t).ne'
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  dsimp only [H, ω, α_re, α_im]
  constructor <;> · field_simp [hH_ne, hω_ne, ha_ne]; ring

end AdiabaticAndBogoliubov

/-! ### 4. Stabilized Energy Density Comparison -/

section EnergyDensity

/-- Stabilized energy density of gravitationally produced `χ`-particles at time `t`:
`(1 / (2 π² a(t)⁴)) * ∫ k in (0, ∞), k² ω_k(t) |β_k|² dk`. -/
noncomputable def producedEnergyDensity (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) (betaSq : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2 * a t ^ 4)) *
    ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * modeFreq k mχ a t * betaSq k

/-- Function-level unfolding of `producedEnergyDensity`. -/
lemma producedEnergyDensity_def (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    producedEnergyDensity mχ a t = fun betaSq ↦ (1 / (2 * Real.pi ^ 2 * a t ^ 4)) *
      ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * modeFreq k mχ a t * betaSq k := rfl

/-- Pointwise evaluation of `producedEnergyDensity`. -/
@[simp, grind =]
lemma producedEnergyDensity_apply (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) (betaSq : ℝ → ℝ) :
    producedEnergyDensity mχ a t betaSq = (1 / (2 * Real.pi ^ 2 * a t ^ 4)) *
      ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * modeFreq k mχ a t * betaSq k := rfl

/-- Nonrelativistic approximation `(mχ / (2 π² a(t)³)) * ∫ k in (0, ∞), k² |β_k|² dk` to the
stabilized energy density of produced massive particles. -/
noncomputable def nonrelEnergyDensityApprox (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ)
    (betaSq : ℝ → ℝ) : ℝ :=
  (mχ / (2 * Real.pi ^ 2 * a t ^ 3)) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * betaSq k

/-- Function-level unfolding of `nonrelEnergyDensityApprox`. -/
lemma nonrelEnergyDensityApprox_def (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    nonrelEnergyDensityApprox mχ a t = fun betaSq ↦
      (mχ / (2 * Real.pi ^ 2 * a t ^ 3)) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * betaSq k := rfl

/-- Pointwise evaluation of `nonrelEnergyDensityApprox`. -/
@[simp, grind =]
lemma nonrelEnergyDensityApprox_apply (mχ : ℝ) (a : ℝ → ℝ) (t : ℝ) (betaSq : ℝ → ℝ) :
    nonrelEnergyDensityApprox mχ a t betaSq =
      (mχ / (2 * Real.pi ^ 2 * a t ^ 3)) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * betaSq k := rfl

/-- Nonnegativity of `producedEnergyDensity` when `0 ≤ betaSq k` on `(0, ∞)`. -/
lemma producedEnergyDensity_nonneg {mχ : ℝ} {a : ℝ → ℝ} {t : ℝ} {betaSq : ℝ → ℝ}
    (hbeta : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ betaSq k) :
    0 ≤ producedEnergyDensity mχ a t betaSq := by
  rw [producedEnergyDensity_apply]
  refine mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi ?_)
  exact fun k hk ↦ mul_nonneg (mul_nonneg (sq_nonneg k) (modeFreq_nonneg k mχ a t)) (hbeta k hk)

/-- Nonnegativity of `nonrelEnergyDensityApprox` when `0 ≤ mχ`, `0 ≤ a t`, and `0 ≤ betaSq k` on
`(0, ∞)`. -/
lemma nonrelEnergyDensityApprox_nonneg {mχ : ℝ} {a : ℝ → ℝ} {t : ℝ} {betaSq : ℝ → ℝ}
    (hmχ : 0 ≤ mχ) (ha : 0 ≤ a t) (hbeta : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ betaSq k) :
    0 ≤ nonrelEnergyDensityApprox mχ a t betaSq := by
  rw [nonrelEnergyDensityApprox_apply]
  refine mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi ?_)
  exact fun k hk ↦ mul_nonneg (sq_nonneg k) (hbeta k hk)

/-- Energy density comparison: since `mχ * a(t) ≤ ω_k(t)` for `mχ ≥ 0` and `a(t) > 0`, the
nonrelativistic approximation is always bounded above by the exact produced particle energy
density. -/
theorem nonrelEnergyDensityApprox_le_producedEnergyDensity {mχ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    {betaSq : ℝ → ℝ} (hmχ : 0 ≤ mχ) (ha : 0 < a t)
    (hbeta : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ betaSq k)
    (hint_nr : IntegrableOn (fun k ↦ k ^ 2 * betaSq k) (Set.Ioi 0))
    (hint_rel : IntegrableOn (fun k ↦ k ^ 2 * modeFreq k mχ a t * betaSq k) (Set.Ioi 0)) :
    nonrelEnergyDensityApprox mχ a t betaSq ≤ producedEnergyDensity mχ a t betaSq := by
  rw [nonrelEnergyDensityApprox_apply, producedEnergyDensity_apply]
  have hfreq : ∀ k ∈ Set.Ioi (0 : ℝ),
      mχ * a t * (k ^ 2 * betaSq k) ≤ k ^ 2 * modeFreq k mχ a t * betaSq k := by
    intro k hk
    have hle : mχ * a t ≤ modeFreq k mχ a t := by
      simpa [abs_of_nonneg (mul_nonneg hmχ ha.le)] using abs_mass_mul_le_modeFreq k mχ a t
    calc mχ * a t * (k ^ 2 * betaSq k) = k ^ 2 * (mχ * a t) * betaSq k := by ring
      _ ≤ k ^ 2 * modeFreq k mχ a t * betaSq k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg k)) (hbeta k hk)
  have hmono := MeasureTheory.setIntegral_mono_on (hint_nr.const_mul (mχ * a t)) hint_rel
    measurableSet_Ioi hfreq
  rw [MeasureTheory.integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2 * a t ^ 4))
  have hane : a t ≠ 0 := ha.ne'
  calc (mχ / (2 * Real.pi ^ 2 * a t ^ 3)) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * betaSq k
      = (1 / (2 * Real.pi ^ 2 * a t ^ 4)) *
          ((mχ * a t) * ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * betaSq k) := by field_simp [hane]
    _ ≤ (1 / (2 * Real.pi ^ 2 * a t ^ 4)) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ 2 * modeFreq k mχ a t * betaSq k := hmul

end EnergyDensity

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `ricciScalar_cosmic_eq_conformal` on flat 4D de Sitter spacetime
`aCosm(t) = exp(t)` with conformal time coordinate `t(η) = -log(-η)` and `aConf(η) = -1 / η` at
`η = -1`, where both sides equal `12`. -/
theorem deSitter_flrw_conformal_witness :
    let aCosm : ℝ → ℝ := Real.exp
    let aConf : ℝ → ℝ := fun η ↦ -η⁻¹
    let t : ℝ → ℝ := fun η ↦ -Real.log (-η)
    6 * (iteratedDeriv 2 aCosm (t (-1)) / aCosm (t (-1)) +
        (deriv aCosm (t (-1)) / aCosm (t (-1))) ^ 2) =
      conformalTimeRicciScalar (aConf (-1)) (iteratedDeriv 2 aConf (-1)) ∧
    conformalTimeRicciScalar (aConf (-1)) (iteratedDeriv 2 aConf (-1)) = 12 := by
  dsimp only
  have hlt : ∀ᶠ s in 𝓝 (-1 : ℝ), s < 0 := isOpen_Iio.mem_nhds (by norm_num)
  have ht : ∀ᶠ s in 𝓝 (-1 : ℝ), HasDerivAt (fun η ↦ -Real.log (-η)) (-s⁻¹) s := by
    filter_upwards [hlt] with s hs
    have h2 : HasDerivAt (fun η ↦ Real.log (-η)) ((-s)⁻¹ * (-1)) s :=
      (Real.hasDerivAt_log (neg_ne_zero.mpr hs.ne)).comp s (hasDerivAt_id s).neg
    exact h2.neg.congr_deriv (by field_simp [hs.ne])
  have hcomp : ∀ᶠ s in 𝓝 (-1 : ℝ), Real.exp (-Real.log (-s)) = -s⁻¹ := by
    filter_upwards [hlt] with s hs
    rw [Real.exp_neg, Real.exp_log (neg_pos.mpr hs), inv_neg]
  have h1 := ricciScalar_cosmic_eq_conformal (aCosm := Real.exp) (aConf := fun η ↦ -η⁻¹)
    (t := fun η ↦ -Real.log (-η)) (η := -1) Real.contDiff_exp.contDiffAt ht hcomp (by norm_num)
  have hd1 : deriv (fun η : ℝ ↦ -η⁻¹) =ᶠ[𝓝 (-1 : ℝ)] fun η ↦ η ^ (-2 : ℤ) := by
    filter_upwards [hlt] with s hs
    rw [show deriv (fun η : ℝ ↦ -η⁻¹) s = -(-(s ^ 2)⁻¹) from (hasDerivAt_inv hs.ne).neg.deriv,
      neg_neg, zpow_neg, zpow_two, sq]
  have hd2 : iteratedDeriv 2 (fun η : ℝ ↦ -η⁻¹) (-1) = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
      (hasDerivAt_zpow (-2) (-1) (Or.inl (by norm_num))).deriv]
    norm_num
  refine ⟨h1, ?_⟩
  rw [conformalTimeRicciScalar_apply, hd2]
  norm_num

/-- Non-vacuity witness for the Wronskian invariant `‖α t‖² - ‖β t‖² = 1` using
`α(t) = cosh(t)`, `β(t) = sinh(t)` (`r = 1`, `θ = 0`, nontrivial `β(1) ≠ 0`). -/
theorem bogoliubov_cosh_sinh_normSq_witness (t : ℝ) :
    let α : ℝ → ℂ := fun s ↦ ↑(Real.cosh s)
    let β : ℝ → ℂ := fun s ↦ ↑(Real.sinh s)
    ‖α t‖ ^ 2 - ‖β t‖ ^ 2 = 1 ∧ β 1 ≠ 0 := by
  dsimp only
  have hα : ∀ s, HasDerivAt (fun u : ℝ ↦ (Real.cosh u : ℂ))
      (↑(1 : ℝ) * Complex.exp (Complex.I * ↑(0 : ℝ)) * ↑(Real.sinh s)) s := fun s ↦
    (Real.hasDerivAt_cosh s).ofReal_comp.congr_deriv (by simp)
  have hβ : ∀ s, HasDerivAt (fun u : ℝ ↦ (Real.sinh u : ℂ))
      (↑(1 : ℝ) * Complex.exp (-Complex.I * ↑(0 : ℝ)) * ↑(Real.cosh s)) s := fun s ↦
    (Real.hasDerivAt_sinh s).ofReal_comp.congr_deriv (by simp)
  refine ⟨bogoliubov_normSq_invariant (r := fun _ ↦ 1) (θ := fun _ ↦ 0) hα hβ
    (t_i := 0) (by simp) (by simp) t, ?_⟩
  simp only [ne_eq, Complex.ofReal_eq_zero]
  exact Real.sinh_ne_zero.mpr one_ne_zero

end Witnesses

end Papers.arxiv_2411_01671
