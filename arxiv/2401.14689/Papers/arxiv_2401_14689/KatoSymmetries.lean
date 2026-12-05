module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.StokesOperators
public import Papers.arxiv_2401_14689.UnperturbedResolvent
public import Papers.arxiv_2401_14689.UnperturbedSpectrum
public import Papers.arxiv_2401_14689.KatoProjection
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Circle.ContinuousMap

/-!
# Symplectic and Reversibility Symmetries and Kato's Perturbation Lemma

Skew-Hamiltonian symmetry (`W_c(P f, g) = W_c(f, P g)`) and reversibility commutativity
(`ρ̄ P = P ρ̄`) of the Dunford–Riesz spectral projector `P(μ, ε)` and Kato similarity
transformation `U(μ, ε)`, together with Lemma `lem:Kato1` of Berti–Maspero–Ventura
(`arXiv:2401.14689`, `PD7.tex`): two-sided real and complex
analyticity for even `p ≥ 2` (`μ̄_p = 1/4 ∉ ℤ`) and one-sided real-analytic extensions on
`[0, δ₀) × (-ε₀, ε₀)` and `(-δ₀, 0] × (-ε₀, ε₀)` for odd `p ≥ 3` (`μ̄_p = 0`), proved under
standard Lean axioms.

## Formalization notes

In `PD7.tex` Lemma `lem:Kato1`, two-sided analyticity on `B_{δ₀}(μ̄_p) × B_{ε₀}(0)` is stated
for all `p ≥ 2`. At odd `p ≥ 3` (`μ̄_p = 0`), `|D + μ|` is only piecewise affine across `μ = 0`;
`kato_lemma_right` and `kato_lemma_left` establish the sharp one-sided real-analytic extensions
via `LOpC_right` and `LOpC_left`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Topology ComplexConjugate Interval Real

/-! ### 1. Skew-Hamiltonian and reversibility symmetries of `L_{μ,ε}`, `P`, and `U` -/

/-- Skew-symmetry of `L_{μ,ε}` with respect to `sympForm`: `W_c(L u, v) = -W_c(u, L v)`. -/
theorem sympForm_LOp (S : StokesWaveFamily) (μ ε : ℝ) (u v : YSpace) :
    sympForm (LOp S μ ε u) (inclYX v) = -sympForm (inclYX u) (LOp S μ ε v) := by
  rw [LOp_def, sympForm_def, ContinuousLinearMap.comp_apply, cJX_apply_cJX,
    sesqForm_neg_left, sesqForm_BOp, sympForm_def, ContinuousLinearMap.comp_apply,
    sesqForm_cJX_cJX]

private theorem resolvent_apply_eq_inclYX {S : StokesWaveFamily} {μ ε : ℝ} {z : ℂ}
    (hz : z ∈ (LUnbounded S μ ε).resolventSet) (f : XSpace) :
    ∃ u : YSpace, (LUnbounded S μ ε).resolvent z f = inclYX u ∧
      z • inclYX u - LOp S μ ε u = f := by
  have hzS := (LinearPMap.mem_resolventSet_iff.1 hz).choose_spec
  obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ ε _).1 (hzS.mem_domain f)
  have hfz : z • inclYX u - LOp S μ ε u = f := by
    have h1 := hzS.smul_sub_apply f
    rwa [show (⟨_, _⟩ : (LUnbounded S μ ε).domain) =
      ⟨inclYX u, (mem_domain_LUnbounded S μ ε _).2 ⟨u, rfl⟩⟩ from Subtype.ext hu.symm,
      LUnbounded_apply, ← hu] at h1
  exact ⟨u, by rw [LinearPMap.resolvent_eq_of_isResolventAt hzS]; exact hu.symm, hfz⟩

/-- Skew-symmetry of the resolvent of `L_{μ,ε}` under `z ↦ -star z`. -/
theorem sympForm_resolvent (S : StokesWaveFamily) (μ ε : ℝ) {z : ℂ}
    (hz : z ∈ (LUnbounded S μ ε).resolventSet)
    (hz' : -star z ∈ (LUnbounded S μ ε).resolventSet) (f g : XSpace) :
    sympForm ((LUnbounded S μ ε).resolvent z f) g =
      -sympForm f ((LUnbounded S μ ε).resolvent (-star z) g) := by
  obtain ⟨u, hru, hfz⟩ := resolvent_apply_eq_inclYX hz f
  obtain ⟨v, hrv, hgz⟩ := resolvent_apply_eq_inclYX hz' g
  rw [hru, hrv, ← hfz, ← hgz, sub_eq_add_neg, sub_eq_add_neg]
  simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
    star_neg, star_star]
  simp only [sympForm_def, map_neg, sesqForm_neg_left, sesqForm_neg_right]
  simp only [← sympForm_def, sympForm_LOp]; ring

/-- Anticommutation of `revRhoX` with the resolvent under `z ↦ -star z`. -/
theorem revRhoX_resolvent (S : StokesWaveFamily) (μ ε : ℝ) {z : ℂ}
    (hz : z ∈ (LUnbounded S μ ε).resolventSet)
    (hz' : -star z ∈ (LUnbounded S μ ε).resolventSet) (f : XSpace) :
    revRhoX ((LUnbounded S μ ε).resolvent z f) =
      -(LUnbounded S μ ε).resolvent (-star z) (revRhoX f) := by
  obtain ⟨u, hru, hfz⟩ := resolvent_apply_eq_inclYX hz f
  have hzS' := (LinearPMap.mem_resolventSet_iff.1 hz').choose_spec
  have hrev : (-star z) • inclYX (-revRhoY u) - LOp S μ ε (-revRhoY u) = revRhoX f := by
    rw [map_neg, map_neg, inclYX_revRhoY, LOp_revRhoY, smul_neg, neg_smul, neg_neg,
      sub_neg_eq_add, ← hfz, map_sub, revRhoX_smul]; abel
  have hres := hzS'.apply_smul_sub
    ⟨inclYX (-revRhoY u), (mem_domain_LUnbounded S μ ε _).2 ⟨-revRhoY u, rfl⟩⟩
  rw [LUnbounded_apply, hrev] at hres
  have hres_val : (LUnbounded S μ ε).resolvent (-star z) (revRhoX f) = inclYX (-revRhoY u) := by
    rw [LinearPMap.resolvent_eq_of_isResolventAt hzS']; exact hres
  rw [hres_val, map_neg, inclYX_revRhoY, neg_neg, hru]

private theorem neg_star_circleMap_imag (ω r₀ θ : ℝ) :
    -star (circleMap (I * (ω : ℂ)) r₀ θ) = circleMap (I * (ω : ℂ)) r₀ (Real.pi - θ) := by
  simp only [circleMap, star_add, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  rw [show (θ : ℂ) * -I = -(θ * I) by ring, Complex.exp_neg]; ring

private theorem circleIntegral_pi_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℝ → E) (hper : Function.Periodic F (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, F (Real.pi - θ)) = ∫ θ in (0 : ℝ)..2 * Real.pi, F θ := by
  rw [intervalIntegral.integral_comp_sub_left F Real.pi]
  simpa [sub_self, show Real.pi - 2 * Real.pi = -Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] using hper.intervalIntegral_add_eq (-Real.pi) 0

private theorem star_deriv_circleMap_imag (ω r₀ θ : ℝ) :
    star (deriv (circleMap (I * (ω : ℂ)) r₀) θ) =
      deriv (circleMap (I * (ω : ℂ)) r₀) (Real.pi - θ) := by
  have h0 := neg_star_circleMap_imag 0 r₀ θ
  simp only [circleMap, Complex.ofReal_zero, mul_zero, zero_add] at h0
  rw [deriv_circleMap, deriv_circleMap, circleMap, circleMap, zero_add, zero_add, star_mul,
    Complex.star_def, Complex.conj_I, ← Complex.star_def]
  linear_combination I * h0

private theorem katoPX_apply_circleIntegral (S : StokesWaveFamily) {p : ℕ} {r₀ μ ε : ℝ}
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (f : XSpace) :
    katoPX S p r₀ μ ε f = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap (I * (omegaStar p : ℂ)) r₀) θ •
        inclYX (perturbedResXY_op (LOp S μ ε) (muBar p)
          (circleMap (I * (omegaStar p : ℂ)) r₀ θ) f) := by
  let L : (XSpace →L[ℂ] YSpace) →L[ℂ] XSpace :=
    inclYX.comp (ContinuousLinearMap.apply ℂ YSpace f)
  have hcont : ContinuousOn (perturbedResXY_op (LOp S μ ε) (muBar p))
      (Cycle.trace (circleCycle (I * (omegaStar p : ℂ)) r₀)) := by
    rw [Cycle.trace_circleCycle]; exact continuousOn_perturbedResXY_op (LOp S μ ε) hsph hunit
  have hcomm := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) L
  rw [katoPX_def, katoP_X_op_def, ContinuousLinearMap.comp_apply, katoP_XY_op_def, smul_apply,
    map_smul, ← Cycle.integral_circleCycle]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • L (Cycle.integral _ _) = _
  rw [← hcomm, Cycle.integral_circleCycle, circleIntegral]; rfl

private theorem intervalIntegrable_circleMap_R (S : StokesWaveFamily) {p : ℕ} {r₀ μ ε : ℝ}
    (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (f : XSpace) :
    IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap (I * (omegaStar p : ℂ)) r₀) θ •
        inclYX (perturbedResXY_op (LOp S μ ε) (muBar p)
          (circleMap (I * (omegaStar p : ℂ)) r₀ θ) f)) volume 0 (2 * Real.pi) :=
  (((continuous_circleMap 0 r₀).mul continuous_const |>.congr fun θ ↦
      (deriv_circleMap _ r₀ θ).symm).smul
    (inclYX.continuous.comp ((ContinuousLinearMap.apply ℂ YSpace f).continuous.comp
      ((continuousOn_perturbedResXY_op (LOp S μ ε) hsph hunit).comp_continuous
        (continuous_circleMap _ r₀) fun θ ↦ by simp [abs_of_pos hr₀])))).intervalIntegrable
    0 (2 * Real.pi)

/-- Skew-Hamiltonian symmetry of `P(μ, ε)` on `X` (`\label{lem:Kato1}`). -/
theorem sympForm_katoPX (S : StokesWaveFamily) (p : ℕ) {r₀ μ ε : ℝ} (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (f g : XSpace) :
    sympForm (katoPX S p r₀ μ ε f) g = sympForm f (katoPX S p r₀ μ ε g) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  let R (z : ℂ) : XSpace →L[ℂ] XSpace :=
    inclYX.comp (perturbedResXY_op (LOp S μ ε) (muBar p) z)
  have hresSet := sphere_subset_resolventSet_LUnbounded S hsph hunit
  let φL : XSpace →L[ℂ] ℂ := (innerSL ℂ g).comp cJX
  let ψ : XSpace →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((innerSL ℂ (cJX f)).restrictScalars ℝ)
  have hφL (x : XSpace) : φL x = sympForm x g := by simp [φL, sympForm_def, sesqForm_def]
  have hψ (x : XSpace) : ψ x = sympForm f x := by
    simp [ψ, sympForm_def, sesqForm_def, inner_conj_symm]
  have hψsmul (a : ℂ) (x : XSpace) : ψ (a • x) = star a * ψ x := by simp [ψ]
  have h2pi : star ((2 * Real.pi * I : ℂ)⁻¹) = -(2 * Real.pi * I : ℂ)⁻¹ := by simp
  have hlhs : sympForm (katoPX S p r₀ μ ε f) g = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap c r₀) θ * sympForm (R (circleMap c r₀ θ) f) g := by
    rw [← hφL, katoPX_apply_circleIntegral S hsph hunit f, φL.map_smul,
      ← φL.intervalIntegral_comp_comm (intervalIntegrable_circleMap_R S hr₀ hsph hunit f)]
    dsimp only [R, c]; simp [hφL, smul_eq_mul]
  have hrhs : sympForm f (katoPX S p r₀ μ ε g) = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        star (deriv (circleMap c r₀) θ) * sympForm f (R (circleMap c r₀ θ) g) := by
    rw [← hψ, katoPX_apply_circleIntegral S hsph hunit g, hψsmul, h2pi,
      ← ψ.intervalIntegral_comp_comm (intervalIntegrable_circleMap_R S hr₀ hsph hunit g)]
    dsimp only [R, c]; simp_rw [hψsmul, hψ]; rfl
  let F (u : ℝ) : ℂ :=
    deriv (circleMap c r₀) (Real.pi - u) * sympForm f (R (circleMap c r₀ u) g)
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    have h1 : deriv (circleMap c r₀) (Real.pi - (θ + 2 * Real.pi)) =
        deriv (circleMap c r₀) (Real.pi - θ) := by
      rw [deriv_circleMap, deriv_circleMap,
        show Real.pi - (θ + 2 * Real.pi) = Real.pi - θ - 2 * Real.pi by ring]
      simpa [sub_add_cancel] using congrArg (· * I)
        (periodic_circleMap 0 r₀ (Real.pi - θ - 2 * Real.pi)).symm
    dsimp only [F]; rw [h1, periodic_circleMap c r₀ θ]
  have hcongr (θ : ℝ) :
      deriv (circleMap c r₀) θ * sympForm (R (circleMap c r₀ θ) f) g = -F (Real.pi - θ) := by
    have hz1 : circleMap c r₀ θ ∈ sphere c |r₀| := by simp [abs_of_pos hr₀]
    have hz1' : circleMap c r₀ (Real.pi - θ) ∈ sphere c |r₀| := by simp [abs_of_pos hr₀]
    have hz2 : -star (circleMap c r₀ θ) = circleMap c r₀ (Real.pi - θ) :=
      neg_star_circleMap_imag (omegaStar p) r₀ θ
    have hsym := sympForm_resolvent S μ ε (hresSet hz1) (hz2 ▸ hresSet hz1') f g
    rw [resolvent_LUnbounded_eq S (hsph _ hz1) (hunit _ hz1), hz2,
      resolvent_LUnbounded_eq S (hsph _ hz1') (hunit _ hz1')] at hsym
    dsimp only [F, R]; rw [sub_sub_cancel, hsym, mul_neg]
  rw [hlhs, hrhs]; simp_rw [hcongr]
  rw [intervalIntegral.integral_neg, circleIntegral_pi_refl F hper]
  dsimp only [F, c]; simp_rw [← star_deriv_circleMap_imag (omegaStar p)]; ring

/-- Reversibility commutativity of `P(μ, ε)` on `X` (`\label{lem:Kato1}`). -/
theorem revRhoX_katoPX (S : StokesWaveFamily) (p : ℕ) {r₀ μ ε : ℝ} (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (f : XSpace) :
    revRhoX (katoPX S p r₀ μ ε f) = katoPX S p r₀ μ ε (revRhoX f) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  let R (z : ℂ) : XSpace →L[ℂ] XSpace :=
    inclYX.comp (perturbedResXY_op (LOp S μ ε) (muBar p) z)
  have hresSet := sphere_subset_resolventSet_LUnbounded S hsph hunit
  have h2pi : star ((2 * Real.pi * I : ℂ)⁻¹) = -(2 * Real.pi * I : ℂ)⁻¹ := by simp
  rw [katoPX_apply_circleIntegral S hsph hunit f,
    katoPX_apply_circleIntegral S hsph hunit (revRhoX f), revRhoX_smul, h2pi,
    ← revRhoX.intervalIntegral_comp_comm (intervalIntegrable_circleMap_R S hr₀ hsph hunit f),
    neg_smul, ← smul_neg]
  congr 1; rw [← intervalIntegral.integral_neg]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ deriv (circleMap c r₀) θ • R (circleMap c r₀ θ) (revRhoX f))
      (2 * Real.pi) := fun θ ↦ by
    simp only [deriv_circleMap, periodic_circleMap 0 r₀ θ, periodic_circleMap c r₀ θ]
  change _ = ∫ θ in (0 : ℝ)..2 * Real.pi,
    deriv (circleMap c r₀) θ • R (circleMap c r₀ θ) (revRhoX f)
  rw [← circleIntegral_pi_refl _ hper]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hz1 : circleMap c r₀ θ ∈ sphere c |r₀| := by simp [abs_of_pos hr₀]
  have hz1' : circleMap c r₀ (Real.pi - θ) ∈ sphere c |r₀| := by simp [abs_of_pos hr₀]
  have hz2 : -star (circleMap c r₀ θ) = circleMap c r₀ (Real.pi - θ) :=
    neg_star_circleMap_imag (omegaStar p) r₀ θ
  have hrev := revRhoX_resolvent S μ ε (hresSet hz1) (hz2 ▸ hresSet hz1') f
  rw [resolvent_LUnbounded_eq S (hsph _ hz1) (hunit _ hz1), hz2,
    resolvent_LUnbounded_eq S (hsph _ hz1') (hunit _ hz1')] at hrev
  simp only [ContinuousLinearMap.comp_apply] at hrev
  dsimp only [R, c]; simp only [ContinuousLinearMap.comp_apply]
  rw [revRhoX_smul, hrev, star_deriv_circleMap_imag, smul_neg, neg_neg]

/-- Skew-Hamiltonian symmetry of `P(μ, ε)` restricted to `Y` (`\label{lem:Kato1}`). -/
theorem sympForm_katoP (S : StokesWaveFamily) (p : ℕ) {r₀ μ ε : ℝ} (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (u v : YSpace) :
    sympForm (inclYX (katoP S p r₀ μ ε u)) (inclYX v) =
      sympForm (inclYX u) (inclYX (katoP S p r₀ μ ε v)) := by
  rw [inclYX_katoP, inclYX_katoP, sympForm_katoPX S p hr₀ hsph hunit]

/-- Reversibility commutativity of `P(μ, ε)` on `Y` (`\label{lem:Kato1}`). -/
theorem revRhoY_katoP (S : StokesWaveFamily) (p : ℕ) {r₀ μ ε : ℝ} (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ))
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1) (u : YSpace) :
    revRhoY (katoP S p r₀ μ ε u) = katoP S p r₀ μ ε (revRhoY u) :=
  inclYX_injective <| by
    rw [inclYX_revRhoY, inclYX_katoP, inclYX_katoP, inclYX_revRhoY,
      revRhoX_katoPX S p hr₀ hsph hunit]

private theorem sympForm_katoU_op {P P₀ : XSpace →L[ℂ] XSpace}
    (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀) (hnorm : ‖(P - P₀) ^ 2‖ < 1)
    (hsymP : ∀ f g, sympForm (P f) g = sympForm f (P g))
    (hsymP₀ : ∀ f g, sympForm (P₀ f) g = sympForm f (P₀ g)) (f g : XSpace) :
    sympForm (katoU_op P P₀ f) (katoU_op P P₀ g) = sympForm f g := by
  let D := (P - P₀) ^ 2; let S_op := katoS_op P P₀
  let A := P * P₀ + (1 - P) * (1 - P₀); let B := P₀ * P + (1 - P₀) * (1 - P)
  have hsymSub {M N : XSpace →L[ℂ] XSpace} (hM : ∀ x y, sympForm (M x) y = sympForm x (M y))
      (hN : ∀ x y, sympForm (N x) y = sympForm x (N y)) (x y : XSpace) :
      sympForm ((M - N) x) y = sympForm x ((M - N) y) := by
    rw [sub_apply, sub_apply, sub_eq_add_neg, sub_eq_add_neg, sympForm_add_left,
      sympForm_add_right]
    simp only [sympForm_def, map_neg, sesqForm_neg_left, sesqForm_neg_right]
    simp only [← sympForm_def, hM, hN]
  have hsymOne (x y : XSpace) : sympForm ((1 : XSpace →L[ℂ] XSpace) x) y = sympForm x y := rfl
  have hsymD (u v : XSpace) : sympForm (D u) v = sympForm u (D v) := by
    dsimp only [D]
    rw [sq, mul_apply_eq_comp, hsymSub hsymP hsymP₀, hsymSub hsymP hsymP₀, ← mul_apply_eq_comp]
  have hsymPow (n : ℕ) (u v : XSpace) : sympForm ((D ^ n) u) v = sympForm u ((D ^ n) v) := by
    induction n generalizing u v with
    | zero => simp
    | succ n ih =>
      nth_rw 1 [pow_succ']; rw [mul_apply_eq_comp, hsymD, ih, ← mul_apply_eq_comp, ← pow_succ]
  have hsymS (u v : XSpace) : sympForm (S_op u) v = sympForm u (S_op v) := by
    have hs := (summable_norm_invSqrtOneSub hnorm).of_norm
    let φL : (XSpace →L[ℂ] XSpace) →L[ℝ] ℂ := (((innerSL ℂ v).comp cJX).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ XSpace u).restrictScalars ℝ)
    let φR : (XSpace →L[ℂ] XSpace) →L[ℝ] ℂ :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((innerSL ℂ (cJX u)).restrictScalars ℝ)).comp
        ((ContinuousLinearMap.apply ℂ XSpace v).restrictScalars ℝ)
    have hφL (M : XSpace →L[ℂ] XSpace) : φL M = sympForm (M u) v := by
      simp [φL, sympForm_def, sesqForm_def]
    have hφR (M : XSpace →L[ℂ] XSpace) : φR M = sympForm u (M v) := by
      simp [φR, sympForm_def, sesqForm_def, inner_conj_symm]
    dsimp only [S_op]
    rw [katoS_op_def, invSqrtOneSub_def, ← hφL, ← hφR, φL.map_tsum hs, φR.map_tsum hs]
    exact tsum_congr fun n ↦ by
      rw [Complex.coe_smul, φL.map_smul, φR.map_smul, hφL, hφR, hsymPow n]
  have hsymA (u v : XSpace) : sympForm (A u) v = sympForm u (B v) := by
    simp only [A, B, add_apply, mul_apply_eq_comp, sympForm_add_left, sympForm_add_right]
    rw [hsymP, hsymP₀, hsymSub hsymOne hsymP, hsymSub hsymOne hsymP₀]
  calc sympForm (katoU_op P P₀ f) (katoU_op P P₀ g)
      = sympForm (S_op (A f)) (katoU_op P P₀ g) := by rw [katoU_op_def]; rfl
    _ = sympForm (A f) (S_op (katoU_op P P₀ g)) := hsymS _ _
    _ = sympForm f (B (S_op (katoU_op P P₀ g))) := hsymA _ _
    _ = sympForm f ((katoUInv_op P P₀ * katoU_op P P₀) g) := by rw [katoUInv_op_def]; rfl
    _ = sympForm f g := by rw [(katoU_op_mul_katoUInv_op hP hP₀ hnorm).2]; rfl

private theorem r0_pos {p : ℕ} {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) : 0 < r₀ :=
  ((isSpectralGapRadius_def p r₀).1 hr₀).1

private theorem hsph_of_gap {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ) := fun z hz ↦
  isSpectralGap_sphere hp hr₀ (by simpa [abs_of_pos (r0_pos hr₀)] using hz)

private theorem hunit_zero (S : StokesWaveFamily) (p : ℕ) (c : ℂ) (r : ℝ) :
    ∀ z ∈ sphere c r, ‖(LOp S (muBar p) 0 - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1 :=
  fun z _ ↦ by simp [LOp_zero]

/-- Symplectic invariance of `U_X(μ, ε)` on `X` (`\label{lem:Kato1}`). -/
theorem sympForm_katoUX (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1)
    (hnorm : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1) (f g : XSpace) :
    sympForm (katoUX S p r₀ μ ε f) (katoUX S p r₀ μ ε g) = sympForm f g := by
  have hsph := hsph_of_gap hp hr₀
  have hP : katoPX S p r₀ μ ε * katoPX S p r₀ μ ε = katoPX S p r₀ μ ε := by
    rw [katoPX_def]; exact katoP_X_op_mul_self (r0_pos hr₀) hsph hunit
  rw [katoUX_def]
  exact sympForm_katoU_op hP (katoPX_zero_mul_self S hp hr₀) hnorm
    (sympForm_katoPX S p (r0_pos hr₀) hsph hunit)
    (sympForm_katoPX S p (r0_pos hr₀) hsph (hunit_zero S p _ _)) f g

/-- Symplectic invariance of `U(μ, ε)` on `Y` (`\label{lem:Kato1}`). -/
theorem sympForm_katoU (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1)
    (hnormX : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1)
    (hnormY : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1) (u v : YSpace) :
    sympForm (inclYX (katoU S p r₀ μ ε u)) (inclYX (katoU S p r₀ μ ε v)) =
      sympForm (inclYX u) (inclYX v) := by
  rw [inclYX_katoU S p r₀ μ ε hnormY hnormX u, inclYX_katoU S p r₀ μ ε hnormY hnormX v]
  exact sympForm_katoUX S hp hr₀ hunit hnormX (inclYX u) (inclYX v)

private theorem revRho_katoU_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (ρ : E →L[ℝ] E) {P P₀ : E →L[ℂ] E} (hnorm : ‖(P - P₀) ^ 2‖ < 1)
    (hρP : ∀ x : E, ρ (P x) = P (ρ x)) (hρP₀ : ∀ x : E, ρ (P₀ x) = P₀ (ρ x)) (x : E) :
    ρ (katoU_op P P₀ x) = katoU_op P P₀ (ρ x) := by
  let D := (P - P₀) ^ 2
  have hρD (y : E) : ρ (D y) = D (ρ y) := by
    have hsub (w : E) : ρ ((P - P₀) w) = (P - P₀) (ρ w) := by simp [sub_apply, hρP, hρP₀]
    dsimp only [D]; rw [sq, mul_apply_eq_comp, hsub, hsub, ← mul_apply_eq_comp]
  have hρPow (n : ℕ) (y : E) : ρ ((D ^ n) y) = (D ^ n) (ρ y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih, hρD]
  have hρS (y : E) : ρ (katoS_op P P₀ y) = katoS_op P P₀ (ρ y) := by
    have hs := (summable_norm_invSqrtOneSub hnorm).of_norm
    have h1 := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E y)).tsum_eq
    have h2 := (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E (ρ y))).tsum_eq
    change ρ (ContinuousLinearMap.apply ℂ E y (katoS_op P P₀)) =
      ContinuousLinearMap.apply ℂ E (ρ y) (katoS_op P P₀)
    rw [katoS_op_def, invSqrtOneSub_def, ← h1, ← h2,
      ρ.map_tsum (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E y)).summable]
    exact tsum_congr fun n ↦ by
      simp only [ContinuousLinearMap.apply_apply, smul_apply, Complex.coe_smul, ρ.map_smul]
      exact congrArg ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) • ·) (hρPow n y)
  have hρA (y : E) :
      ρ ((P * P₀ + (1 - P) * (1 - P₀)) y) = (P * P₀ + (1 - P) * (1 - P₀)) (ρ y) := by
    simp only [add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_add, map_sub,
      hρP, hρP₀]
  rw [katoU_op_def, mul_apply_eq_comp, hρS, hρA]; rfl

/-- Reversibility commutativity of `U(μ, ε)` on `Y` (`\label{lem:Kato1}`). -/
theorem revRhoY_katoU (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1)
    (hnormY : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1) (u : YSpace) :
    revRhoY (katoU S p r₀ μ ε u) = katoU S p r₀ μ ε (revRhoY u) := by
  have hsph := hsph_of_gap hp hr₀; rw [katoU_def]
  exact revRho_katoU_op revRhoY hnormY (revRhoY_katoP S p (r0_pos hr₀) hsph hunit)
    (revRhoY_katoP S p (r0_pos hr₀) hsph (hunit_zero S p _ _)) u

/-- Reversibility commutativity of `U_X(μ, ε)` on `X` (`\label{lem:Kato1}`). -/
theorem revRhoX_katoUX (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1)
    (hnormX : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1) (f : XSpace) :
    revRhoX (katoUX S p r₀ μ ε f) = katoUX S p r₀ μ ε (revRhoX f) := by
  have hsph := hsph_of_gap hp hr₀; rw [katoUX_def]
  exact revRho_katoU_op revRhoX hnormX (revRhoX_katoPX S p (r0_pos hr₀) hsph hunit)
    (revRhoX_katoPX S p (r0_pos hr₀) hsph (hunit_zero S p _ _)) f

/-! ### 2. Spectral reduction properties and `lem:Kato1` (even and odd one-sided) -/

/-- Lipschitz bound `‖L_{μ,0} - L_{μ₀,0}‖ ≤ 4 |μ - μ₀|` valid for all `μ, μ₀ ∈ ℝ`. -/
theorem norm_L0_sub_le (μ μ₀ : ℝ) : ‖L0 μ - L0 μ₀‖ ≤ 4 * |μ - μ₀| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hcJX (x : XSpace) : ‖cJX x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    simpa only [← sesqForm_self_eq_norm_sq] using congrArg Complex.re (sesqForm_cJX_cJX x x)
  have hB : ‖B0 μ u - B0 μ₀ u‖ ≤ 4 * |μ - μ₀| * ‖u‖ := by
    refine CircleSobolev.norm_le_of_forall_le (a := u) (C := 4 * |μ - μ₀|) fun j ↦ ?_
    rw [CircleSobolev.weight_zero_left, one_mul, CircleSobolev.weight_def, Real.rpow_one]
    have hc0 : ‖(B0 μ u - B0 μ₀ u).coeff j 0‖ ≤ |μ - μ₀| * ‖u.coeff j 1‖ := by
      rw [CircleSobolev.coeff_sub, Pi.sub_apply, PiLp.sub_apply, coeff_B0_zero, coeff_B0_zero,
        show u.coeff j 0 - I * ((j : ℂ) + (μ : ℂ)) * u.coeff j 1 -
          (u.coeff j 0 - I * ((j : ℂ) + (μ₀ : ℂ)) * u.coeff j 1) =
          (-I * ((μ - μ₀ : ℝ) : ℂ)) * u.coeff j 1 by push_cast; ring,
        norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hc1 : ‖(B0 μ u - B0 μ₀ u).coeff j 1‖ ≤ |μ - μ₀| * (‖u.coeff j 0‖ + ‖u.coeff j 1‖) := by
      have habs : |(|(j : ℝ) + μ| - |(j : ℝ) + μ₀|)| ≤ |μ - μ₀| := by
        simpa [add_sub_add_left_eq_sub] using
          abs_abs_sub_abs_le_abs_sub ((j : ℝ) + μ) ((j : ℝ) + μ₀)
      rw [CircleSobolev.coeff_sub, Pi.sub_apply, PiLp.sub_apply, coeff_B0_one, coeff_B0_one,
        show I * ((j : ℂ) + (μ : ℂ)) * u.coeff j 0 + ((|(j : ℝ) + μ| : ℝ) : ℂ) * u.coeff j 1 -
          (I * ((j : ℂ) + (μ₀ : ℂ)) * u.coeff j 0 + ((|(j : ℝ) + μ₀| : ℝ) : ℂ) * u.coeff j 1) =
          (I * ((μ - μ₀ : ℝ) : ℂ)) * u.coeff j 0 +
          ((|(j : ℝ) + μ| - |(j : ℝ) + μ₀| : ℝ) : ℂ) * u.coeff j 1 by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) _
    have hsq : ‖(B0 μ u - B0 μ₀ u).coeff j‖ ^ 2 ≤ (4 * |μ - μ₀| * ‖u.coeff j‖) ^ 2 := by
      have hu_sq : ‖u.coeff j‖ ^ 2 = ‖u.coeff j 0‖ ^ 2 + ‖u.coeff j 1‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0sq := pow_le_pow_left₀ (norm_nonneg _) hc0 2
      have h1sq := pow_le_pow_left₀ (norm_nonneg _) hc1 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, mul_pow, hu_sq]
      nlinarith [sq_nonneg (|μ - μ₀| * (‖u.coeff j 0‖ - ‖u.coeff j 1‖)),
        sq_nonneg (|μ - μ₀| * ‖u.coeff j 0‖), sq_nonneg (|μ - μ₀| * ‖u.coeff j 1‖)]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [abs_nonneg (j : ℝ)])) (by positivity))
  have hL : (L0 μ - L0 μ₀) u = cJX (B0 μ u - B0 μ₀ u) := by simp [sub_apply, L0_def]
  rw [hL, hcJX]; exact hB

/-- Bundle of spectral, projector, symplectic, reversibility, and rank-2 properties of the Kato
reduction at `(μ, ε)` (`\label{lem:Kato1}`). -/
structure KatoSpectralAt (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : Prop where
  r₀_pos : 0 < r₀
  hsph : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
    ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ (muBar p) : ℂ)
  hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
    ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1
  hnormX : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1
  hnormY : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1
  sphere_resolvent : sphere (I * (omegaStar p : ℂ)) r₀ ⊆ (LUnbounded S μ ε).resolventSet
  katoPX_mul_self : katoPX S p r₀ μ ε * katoPX S p r₀ μ ε = katoPX S p r₀ μ ε
  katoP_mul_self : katoP S p r₀ μ ε * katoP S p r₀ μ ε = katoP S p r₀ μ ε
  katoPX_comm_LOp : ∀ u : YSpace,
    katoPX S p r₀ μ ε (LOp S μ ε u) = LOp S μ ε (katoP S p r₀ μ ε u)
  sympForm_katoPX : ∀ f g : XSpace,
    sympForm (katoPX S p r₀ μ ε f) g = sympForm f (katoPX S p r₀ μ ε g)
  sympForm_katoP : ∀ u v : YSpace,
    sympForm (inclYX (katoP S p r₀ μ ε u)) (inclYX v) =
      sympForm (inclYX u) (inclYX (katoP S p r₀ μ ε v))
  revRhoX_katoPX : ∀ f, revRhoX (katoPX S p r₀ μ ε f) = katoPX S p r₀ μ ε (revRhoX f)
  revRhoY_katoP : ∀ u, revRhoY (katoP S p r₀ μ ε u) = katoP S p r₀ μ ε (revRhoY u)
  isCompl_Y : IsCompl (LinearMap.range (katoP S p r₀ μ ε).toLinearMap)
    (LinearMap.ker (katoP S p r₀ μ ε).toLinearMap)
  invariant_LOp : ∀ u ∈ spectralSubspaceY S p r₀ μ ε,
    ∃ v ∈ spectralSubspaceY S p r₀ μ ε, LOp S μ ε u = inclYX v
  isSpectralCycle : (LUnbounded S μ ε).IsSpectralCycle
    ((LUnbounded S μ ε).spectrum ∩ ball (I * (omegaStar p : ℂ)) r₀)
    (circleCycle (I * (omegaStar p : ℂ)) r₀)
  finrank_Y : Module.finrank ℂ (spectralSubspaceY S p r₀ μ ε) = 2
  katoUX_inv : katoUX S p r₀ μ ε * katoUXInv S p r₀ μ ε = 1 ∧
    katoUXInv S p r₀ μ ε * katoUX S p r₀ μ ε = 1
  katoU_inv : katoU S p r₀ μ ε * katoUInv S p r₀ μ ε = 1 ∧
    katoUInv S p r₀ μ ε * katoU S p r₀ μ ε = 1
  katoU_conj_Y : katoU S p r₀ μ ε * katoP S p r₀ (muBar p) 0 =
    katoP S p r₀ μ ε * katoU S p r₀ μ ε
  katoU_image_Y : ⇑(katoU S p r₀ μ ε) '' (spectralSubspaceY S p r₀ (muBar p) 0 : Set YSpace) =
    (spectralSubspaceY S p r₀ μ ε : Set YSpace)
  sympForm_katoUX : ∀ f g : XSpace,
    sympForm (katoUX S p r₀ μ ε f) (katoUX S p r₀ μ ε g) = sympForm f g
  sympForm_katoU : ∀ u v : YSpace,
    sympForm (inclYX (katoU S p r₀ μ ε u)) (inclYX (katoU S p r₀ μ ε v)) =
      sympForm (inclYX u) (inclYX v)
  revRhoX_katoUX : ∀ f, revRhoX (katoUX S p r₀ μ ε f) = katoUX S p r₀ μ ε (revRhoX f)
  revRhoY_katoU : ∀ u, revRhoY (katoU S p r₀ μ ε u) = katoU S p r₀ μ ε (revRhoY u)

theorem KatoSpectralAt.katoPX_eq_rieszProjection {S : StokesWaveFamily} {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    katoPX S p r₀ μ ε =
      (LUnbounded S μ ε).rieszProjection (circleCycle (I * (omegaStar p : ℂ)) r₀) := by
  rw [katoPX_def, LUnbounded_eq_LUnboundedOf]; exact katoP_X_op_eq_rieszProjection h.hsph h.hunit

theorem KatoSpectralAt.katoPX_comm_LUnbounded {S : StokesWaveFamily} {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) (x : (LUnbounded S μ ε).domain) :
    katoPX S p r₀ μ ε (LUnbounded S μ ε x) =
      LUnbounded S μ ε ⟨katoPX S p r₀ μ ε (x : XSpace),
        (mem_domain_LUnbounded S μ ε _).2 ⟨katoPXY S p r₀ μ ε (x : XSpace),
          congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T (x : XSpace))
            (inclYX_comp_katoPXY S p r₀ μ ε)⟩⟩ := by
  obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ ε (x : XSpace)).1 x.2
  rw [show x = ⟨inclYX u, (mem_domain_LUnbounded S μ ε _).2 ⟨u, rfl⟩⟩ from Subtype.ext hu.symm,
    LUnbounded_apply, h.katoPX_comm_LOp u]
  have hcomp : katoPX S p r₀ μ ε (inclYX u) = inclYX (katoPXY S p r₀ μ ε (inclYX u)) :=
    congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T (inclYX u)) (inclYX_comp_katoPXY S p r₀ μ ε).symm
  rw [show (⟨katoPX S p r₀ μ ε (inclYX u), _⟩ : (LUnbounded S μ ε).domain) =
      ⟨inclYX (katoPXY S p r₀ μ ε (inclYX u)),
        (mem_domain_LUnbounded S μ ε _).2 ⟨_, rfl⟩⟩ from Subtype.ext hcomp,
    LUnbounded_apply, ← katoPXY_comp_inclYX S p r₀ μ ε, ContinuousLinearMap.comp_apply]

theorem KatoSpectralAt.spectrum_spectralPartOnRange {S : StokesWaveFamily} {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) :
    _root_.spectrum ℂ (LinearPMap.spectralPartOnRange h.isSpectralCycle) =
      (LUnbounded S μ ε).spectrum ∩ ball (I * (omegaStar p : ℂ)) r₀ :=
  LinearPMap.spectrum_spectralPartOnRange h.isSpectralCycle

theorem KatoSpectralAt.inclYX_katoU {S : StokesWaveFamily} {p : ℕ} {r₀ μ ε : ℝ}
    (h : KatoSpectralAt S p r₀ μ ε) (u : YSpace) :
    inclYX (katoU S p r₀ μ ε u) = katoUX S p r₀ μ ε (inclYX u) :=
  Papers.arxiv_2401_14689.inclYX_katoU S p r₀ μ ε h.hnormY h.hnormX u

/-- Construct `KatoSpectralAt S p r₀ μ ε` from the three small-norm Neumann bounds. -/
theorem katoSpectralAt_of_lt_one (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hunit : ∀ z ∈ sphere (I * (omegaStar p : ℂ)) |r₀|,
      ‖(LOp S μ ε - L0 (muBar p)).comp (R0_XY (muBar p) z)‖ < 1)
    (hnormX : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1)
    (hnormY : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1) :
    KatoSpectralAt S p r₀ μ ε := by
  have hr₀pos := r0_pos hr₀; have hsph := hsph_of_gap hp hr₀
  have hres : sphere (I * (omegaStar p : ℂ)) r₀ ⊆ (LUnbounded S μ ε).resolventSet := by
    simpa [abs_of_pos hr₀pos] using sphere_subset_resolventSet_LUnbounded S hsph hunit
  have hPX : katoPX S p r₀ μ ε * katoPX S p r₀ μ ε = katoPX S p r₀ μ ε :=
    katoPX_def S p r₀ μ ε ▸ katoP_X_op_mul_self hr₀pos hsph hunit
  have hPY : katoP S p r₀ μ ε * katoP S p r₀ μ ε = katoP S p r₀ μ ε :=
    katoP_def S p r₀ μ ε ▸ katoP_Y_op_mul_self hr₀pos hsph hunit
  have hPX₀ := katoPX_zero_mul_self S hp hr₀; have hPY₀ := katoP_zero_mul_self S hp hr₀
  have hcomm (u : YSpace) : katoPX S p r₀ μ ε (LOp S μ ε u) = LOp S μ ε (katoP S p r₀ μ ε u) := by
    have hc := katoP_X_op_apply_comm hsph hunit
      ⟨inclYX u, (mem_domain_LUnboundedOf (LOp S μ ε) _).2 ⟨u, rfl⟩⟩
    rw [show (⟨katoP_X_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ (inclYX u), _⟩ :
        (LUnboundedOf (LOp S μ ε)).domain) =
        ⟨inclYX (katoP_Y_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ u),
          (mem_domain_LUnboundedOf _ _).2 ⟨_, rfl⟩⟩ from
      Subtype.ext (inclYX_katoP_Y_op _ _ _ _ u).symm,
      LUnboundedOf_apply, LUnboundedOf_apply] at hc
    simpa only [katoPX_def, katoP_def] using hc
  have hinv : ∀ u ∈ spectralSubspaceY S p r₀ μ ε,
      ∃ v ∈ spectralSubspaceY S p r₀ μ ε, LOp S μ ε u = inclYX v := by
    intro u hu; rw [spectralSubspaceY_def] at hu; obtain ⟨w, rfl⟩ := hu
    let v : YSpace := katoPXY S p r₀ μ ε (LOp S μ ε (katoP S p r₀ μ ε w))
    have hin : inclYX v = katoPX S p r₀ μ ε (LOp S μ ε (katoP S p r₀ μ ε w)) :=
      congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T _) (inclYX_comp_katoPXY S p r₀ μ ε)
    refine ⟨v, spectralSubspaceY_def S p r₀ μ ε ▸ ⟨v, inclYX_injective ?_⟩, ?_⟩
    · change inclYX (katoP S p r₀ μ ε v) = inclYX v
      rw [inclYX_katoP, hin]; exact congrArg (fun M : XSpace →L[ℂ] XSpace ↦ M _) hPX
    · rw [hin, hcomm]
      exact congrArg (LOp S μ ε) (congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M w) hPY).symm
  exact
    { r₀_pos := hr₀pos, hsph, hunit, hnormX, hnormY, sphere_resolvent := hres
      katoPX_mul_self := hPX, katoP_mul_self := hPY, katoPX_comm_LOp := hcomm
      sympForm_katoPX := sympForm_katoPX S p hr₀pos hsph hunit
      sympForm_katoP := sympForm_katoP S p hr₀pos hsph hunit
      revRhoX_katoPX := revRhoX_katoPX S p hr₀pos hsph hunit
      revRhoY_katoP := revRhoY_katoP S p hr₀pos hsph hunit
      isCompl_Y := by rw [katoP_def]; exact isCompl_range_ker_katoP_Y_op hr₀pos hsph hunit
      invariant_LOp := hinv, isSpectralCycle := isSpectralCycle_circleCycle_of_sphere hr₀pos hres
      finrank_Y := finrank_spectralSubspaceY S hp hr₀ hPY hnormY
      katoUX_inv := katoUX_def S p r₀ μ ε ▸ katoUXInv_def S p r₀ μ ε ▸
        katoU_op_mul_katoUInv_op hPX hPX₀ hnormX
      katoU_inv := katoU_def S p r₀ μ ε ▸ katoUInv_def S p r₀ μ ε ▸
        katoU_op_mul_katoUInv_op hPY hPY₀ hnormY
      katoU_conj_Y := by rw [katoU_def]; exact (katoU_op_mul_right_eq_left_mul hPY hPY₀ hnormY).1
      katoU_image_Y := katoU_def S p r₀ μ ε ▸ spectralSubspaceY_def S p r₀ μ ε ▸
        spectralSubspaceY_def S p r₀ (muBar p) 0 ▸ katoU_op_image_range _ _ hPY hPY₀ hnormY
      sympForm_katoUX := sympForm_katoUX S hp hr₀ hunit hnormX
      sympForm_katoU := sympForm_katoU S hp hr₀ hunit hnormX hnormY
      revRhoX_katoUX := revRhoX_katoUX S hp hr₀ hunit hnormX
      revRhoY_katoU := revRhoY_katoU S hp hr₀ hunit hnormY }

private theorem analyticOnNhd_real_of_complex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℂ → ℂ → F} {c ρ : ℝ}
    (hf : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ f z.1 z.2) (Metric.ball ((c : ℂ), 0) ρ)) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ f (q.1 : ℂ) (q.2 : ℂ)) (Metric.ball (c, 0) ρ) :=
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  fun q hq ↦ (hf (emb q) (by
    simpa [emb, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Complex.dist_eq,
      ← Complex.ofReal_sub] using hq)).restrictScalars.fun_comp (emb.analyticAt q)

private theorem eventually_norm_sub_sq_lt_one {X R : Type*} [TopologicalSpace X] [NormedRing R]
    {f : X → R} {x₀ : X} {P₀ : R} (hf : ContinuousAt f x₀) (h0 : f x₀ = P₀) :
    ∀ᶠ x in 𝓝 x₀, ‖(f x - P₀) ^ 2‖ < 1 :=
  ((hf.sub (continuousAt_const (y := P₀))).pow 2).norm.eventually_lt
    (continuousAt_const (y := (1 : ℝ))) (by simp [h0])

/-- Analyticity and local reduction properties induced by a complexified operator family `LC`. -/
theorem kato_of_complexification (S : StokesWaveFamily) (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace))
    {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    ∃ ρ > (0 : ℝ),
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ katoP_XY LC p r₀ z.1 z.2)
        (Metric.ball ((muBar p : ℂ), 0) ρ) ∧
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ katoU_Y LC p r₀ z.1 z.2)
        (Metric.ball ((muBar p : ℂ), 0) ρ) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ katoP_XY LC p r₀ (q.1 : ℂ) (q.2 : ℂ))
        (Metric.ball (muBar p, 0) ρ) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ katoU_Y LC p r₀ (q.1 : ℂ) (q.2 : ℂ))
        (Metric.ball (muBar p, 0) ρ) ∧
      ∀ μ ε : ℝ, (μ, ε) ∈ Metric.ball (muBar p, 0) ρ → LC (μ : ℂ) (ε : ℂ) = LOp S μ ε →
        katoP_XY LC p r₀ (μ : ℂ) (ε : ℂ) = katoPXY S p r₀ μ ε ∧
        (katoP_XY LC p r₀ (μ : ℂ) (ε : ℂ)).comp inclYX = katoP S p r₀ μ ε ∧
        katoU_Y LC p r₀ (μ : ℂ) (ε : ℂ) = katoU S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  obtain ⟨δ, hδ, hunit_op, -⟩ := katoP_XY_op_eq_circleIntegralCLM (hsph_of_gap hp hr₀)
  have haPXY := analyticAt_katoP_XY hp hr₀ hLC hLC0
  have haPX := analyticAt_katoP_X hp hr₀ hLC hLC0
  have haPY := analyticAt_katoP_Y hp hr₀ hLC hLC0
  have haUY := analyticAt_katoU_Y hp hr₀ hLC hLC0
  have hev_L : ∀ᶠ z : ℂ × ℂ in 𝓝 ((muBar p : ℂ), 0), ‖LC z.1 z.2 - L0 (muBar p)‖ < δ :=
    (hLC.continuousAt.sub (continuousAt_const (y := L0 (muBar p)))).norm.eventually_lt
      (continuousAt_const (y := δ)) (by simp [hLC0, hδ])
  have hPX₀_eq : katoP_X LC p r₀ (muBar p : ℂ) 0 = katoPX S p r₀ (muBar p) 0 := by
    rw [katoP_X_def, katoPX_def, hLC0, LOp_zero]
  have hPY₀_eq : katoP_Y LC p r₀ (muBar p : ℂ) 0 = katoP S p r₀ (muBar p) 0 := by
    rw [katoP_Y_def, katoP_def, hLC0, LOp_zero]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (haPXY.eventually_analyticAt.and (haUY.eventually_analyticAt.and (hev_L.and
      ((eventually_norm_sub_sq_lt_one haPX.continuousAt hPX₀_eq).and
        (eventually_norm_sub_sq_lt_one haPY.continuousAt hPY₀_eq)))))
  let hanPXY : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ katoP_XY LC p r₀ z.1 z.2)
      (Metric.ball ((muBar p : ℂ), 0) ρ) := fun z hz ↦ (hball (Metric.mem_ball.1 hz)).1
  let hanUY : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ katoU_Y LC p r₀ z.1 z.2)
      (Metric.ball ((muBar p : ℂ), 0) ρ) := fun z hz ↦ (hball (Metric.mem_ball.1 hz)).2.1
  refine ⟨ρ, hρ, hanPXY, hanUY, analyticOnNhd_real_of_complex hanPXY,
    analyticOnNhd_real_of_complex hanUY, fun μ ε hmem heq ↦ ?_⟩
  obtain ⟨-, -, hL_lt, hPX_lt, hPY_lt⟩ := hball (show dist ((μ : ℂ), (ε : ℂ))
    ((muBar p : ℂ), 0) < ρ by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
      Complex.dist_eq, ← Complex.ofReal_sub] using hmem)
  have hPXY_eq : katoP_XY LC p r₀ (μ : ℂ) (ε : ℂ) = katoPXY S p r₀ μ ε := by
    simp [katoP_XY_def, katoPXY_def, heq]
  have hPY_eq : katoP_Y LC p r₀ (μ : ℂ) (ε : ℂ) = katoP S p r₀ μ ε := by
    simp [katoP_Y_def, katoP_def, heq]
  have hPX_eq : katoP_X LC p r₀ (μ : ℂ) (ε : ℂ) = katoPX S p r₀ μ ε := by
    simp [katoP_X_def, katoPX_def, heq]
  exact ⟨hPXY_eq, by rw [hPXY_eq, katoPXY_comp_inclYX], by rw [katoU_Y_def, katoU_def, hPY_eq,
    hPY₀_eq], katoSpectralAt_of_lt_one S hp hr₀
    (fun z hz ↦ by rw [← heq]; exact hunit_op _ hL_lt z hz)
    (by rwa [← hPX_eq]) (by rwa [← hPY_eq])⟩

/-- Kato's perturbation lemma (`lem:Kato1`) for even `p ≥ 2` (`μ̄_p = 1/4 ∉ ℤ`), yielding
two-sided complex-analytic and real-analytic extensions on `B_{δ₀}(μ̄_p) × B_{ε₀}(0)`. -/
theorem kato_lemma_even (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) (hev : Even p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∃ (P_C : ℂ → ℂ → (XSpace →L[ℂ] YSpace)) (U_C : ℂ → ℂ → (YSpace →L[ℂ] YSpace)),
        AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ P_C z.1 z.2)
          (Metric.ball ((muBar p : ℂ), 0) (min δ₀ ε₀)) ∧
        AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ U_C z.1 z.2)
          (Metric.ball ((muBar p : ℂ), 0) (min δ₀ ε₀)) ∧
        AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ P_C (q.1 : ℂ) (q.2 : ℂ))
          (Metric.ball (muBar p, 0) (min δ₀ ε₀)) ∧
        AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ U_C (q.1 : ℂ) (q.2 : ℂ))
          (Metric.ball (muBar p, 0) (min δ₀ ε₀)) ∧
        ∀ μ ε : ℝ, |μ - muBar p| < δ₀ → |ε| < ε₀ →
          P_C (μ : ℂ) (ε : ℂ) = katoPXY S p r₀ μ ε ∧
          (P_C (μ : ℂ) (ε : ℂ)).comp inclYX = katoP S p r₀ μ ε ∧
          U_C (μ : ℂ) (ε : ℂ) = katoU S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  have hnotInt : muBar p ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨n, hn⟩; simp only [muBar_def, hev, ↓reduceIte] at hn
    have h1 : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 * (n : ℝ)) = 1)
    omega
  obtain ⟨ρ, hρ, hP_C, hU_C, hP_R, hU_R, hpts⟩ := kato_of_complexification S
    (LOpC_of_notInt S (muBar p)) hp hr₀ (analyticAt_LOpC_of_notInt S (muBar p))
    (LOpC_of_notInt_self S (muBar p))
  obtain ⟨r₆, hr₆, heq_L⟩ := Metric.eventually_nhds_iff.1 (LOpC_of_notInt_eq_LOp S hnotInt)
  let δ₀ : ℝ := min ρ r₆
  have hd {μ ε : ℝ} (hμ : |μ - muBar p| < δ₀) (hε : |ε| < δ₀) :
      dist (μ, ε) (muBar p, 0) < δ₀ := by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using ⟨hμ, hε⟩
  refine ⟨δ₀, lt_min hρ hr₆, δ₀, lt_min hρ hr₆, katoP_XY (LOpC_of_notInt S (muBar p)) p r₀,
    katoU_Y (LOpC_of_notInt S (muBar p)) p r₀, hP_C.mono (Metric.ball_subset_ball (by simp [δ₀])),
    hU_C.mono (Metric.ball_subset_ball (by simp [δ₀])),
    hP_R.mono (Metric.ball_subset_ball (by simp [δ₀])),
    hU_R.mono (Metric.ball_subset_ball (by simp [δ₀])),
    fun μ ε hμ hε ↦ hpts μ ε ((hd hμ hε).trans_le (min_le_left _ _))
      (heq_L ((hd hμ hε).trans_le (min_le_right _ _)))⟩

private theorem kato_lemma_half (S : StokesWaveFamily) {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace))
    (haL : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) (0, 0)) (hL0 : LC 0 0 = L0 0)
    (T : Set ℝ) (heq_L : ∃ ε₁ > (0 : ℝ), ∀ μ ∈ T, ∀ ε : ℝ, |ε| < ε₁ →
      LC (μ : ℂ) (ε : ℂ) = LOp S μ ε) :
    ∃ ρ > (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ katoP_XY LC p r₀ (q.1 : ℂ) (q.2 : ℂ)) 0 ∧
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ katoU_Y LC p r₀ (q.1 : ℂ) (q.2 : ℂ)) 0 ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ katoP_XY LC p r₀ (q.1 : ℂ) (q.2 : ℂ)) (Metric.ball 0 ρ) ∧
      AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ katoU_Y LC p r₀ (q.1 : ℂ) (q.2 : ℂ)) (Metric.ball 0 ρ) ∧
      ∀ μ ε : ℝ, μ ∈ T → |μ| < ρ → |ε| < min ρ ε₁ →
        katoP_XY LC p r₀ (μ : ℂ) (ε : ℂ) = katoPXY S p r₀ μ ε ∧
        (katoP_XY LC p r₀ (μ : ℂ) (ε : ℂ)).comp inclYX = katoP S p r₀ μ ε ∧
        katoU_Y LC p r₀ (μ : ℂ) (ε : ℂ) = katoU S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  have hmu0 : muBar p = 0 := by simp [muBar_def, Nat.not_even_iff_odd.2 hodd]
  obtain ⟨ρ, hρ, -, -, hP_R, hU_R, hpts⟩ := kato_of_complexification S LC (by omega) hr₀
    (by rwa [hmu0, Complex.ofReal_zero]) (by rwa [hmu0, Complex.ofReal_zero])
  obtain ⟨ε₁, hε₁, heq⟩ := heq_L; rw [hmu0] at hP_R hU_R hpts
  refine ⟨ρ, hρ, ε₁, hε₁, hP_R 0 (Metric.mem_ball_self hρ), hU_R 0 (Metric.mem_ball_self hρ),
    hP_R, hU_R, fun μ ε hμT hμρ hε ↦ hpts μ ε (by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using
        ⟨hμρ, hε.trans_le (min_le_left _ _)⟩) (heq μ hμT ε (hε.trans_le (min_le_right _ _)))⟩

/-- Right-sided Kato lemma (`lem:Kato1`) for odd `p ≥ 3` (`μ̄_p = 0`): real-analytic extensions
around `(0, 0)` agreeing with `katoPXY`, `katoP`, `katoU` on `[0, δ₀) × (-ε₀, ε₀)`. -/
theorem kato_lemma_right (S : StokesWaveFamily) {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∃ (P_right : ℝ × ℝ → (XSpace →L[ℂ] YSpace)) (U_right : ℝ × ℝ → (YSpace →L[ℂ] YSpace)),
        AnalyticAt ℝ P_right 0 ∧ AnalyticAt ℝ U_right 0 ∧
        AnalyticOnNhd ℝ P_right (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℝ U_right (Metric.ball 0 ρ) ∧
        ∀ μ ε : ℝ, 0 ≤ μ → μ < δ₀ → |ε| < ε₀ →
          P_right (μ, ε) = katoPXY S p r₀ μ ε ∧
          (P_right (μ, ε)).comp inclYX = katoP S p r₀ μ ε ∧
          U_right (μ, ε) = katoU S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hP0, hU0, hPR, hUR, hpts⟩ := kato_lemma_half S hp hodd hr₀
    (LOpC_right S) (analyticAt_LOpC_right S) (LOpC_right_zero S) (Set.Icc 0 1)
    (LOpC_right_eq_LOp S)
  refine ⟨min ρ 1, lt_min hρ one_pos, min ρ ε₁, lt_min hρ hε₁, ρ, hρ, _, _, hP0, hU0, hPR, hUR,
    fun μ ε hμ0 hμd hεd ↦ hpts μ ε ⟨hμ0, hμd.le.trans (min_le_right _ _)⟩
      (by rw [abs_of_nonneg hμ0]; exact hμd.trans_le (min_le_left _ _)) hεd⟩

/-- Left-sided Kato lemma (`lem:Kato1`) for odd `p ≥ 3` (`μ̄_p = 0`): real-analytic extensions
around `(0, 0)` agreeing with `katoPXY`, `katoP`, `katoU` on `(-δ₀, 0] × (-ε₀, ε₀)`. -/
theorem kato_lemma_left (S : StokesWaveFamily) {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∃ (P_left : ℝ × ℝ → (XSpace →L[ℂ] YSpace)) (U_left : ℝ × ℝ → (YSpace →L[ℂ] YSpace)),
        AnalyticAt ℝ P_left 0 ∧ AnalyticAt ℝ U_left 0 ∧
        AnalyticOnNhd ℝ P_left (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℝ U_left (Metric.ball 0 ρ) ∧
        ∀ μ ε : ℝ, -δ₀ < μ → μ ≤ 0 → |ε| < ε₀ →
          P_left (μ, ε) = katoPXY S p r₀ μ ε ∧
          (P_left (μ, ε)).comp inclYX = katoP S p r₀ μ ε ∧
          U_left (μ, ε) = katoU S p r₀ μ ε ∧ KatoSpectralAt S p r₀ μ ε := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hP0, hU0, hPR, hUR, hpts⟩ := kato_lemma_half S hp hodd hr₀
    (LOpC_left S) (analyticAt_LOpC_left S) (LOpC_left_zero S) (Set.Icc (-1) 0)
    (LOpC_left_eq_LOp S)
  refine ⟨min ρ 1, lt_min hρ one_pos, min ρ ε₁, lt_min hρ hε₁, ρ, hρ, _, _, hP0, hU0, hPR, hUR,
    fun μ ε hμd hμ0 hεd ↦ hpts μ ε ⟨by linarith [min_le_right ρ 1], hμ0⟩
      (by rw [abs_of_nonpos hμ0]; linarith [min_le_left ρ 1]) hεd⟩

/-- For any `p ≥ 2`, `KatoSpectralAt S p r₀ μ 0` holds on a two-sided `μ`-neighborhood of
`μ̄_p` at `ε = 0`. -/
theorem katoSpectralAt_zero_nhds (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀) :
    ∃ δ > (0 : ℝ), ∀ μ : ℝ, |μ - muBar p| < δ → KatoSpectralAt S p r₀ μ 0 := by
  have hsph := hsph_of_gap hp hr₀
  obtain ⟨δ_op, hδ_op, hunit_op, -⟩ := katoP_XY_op_eq_circleIntegralCLM hsph
  have hcontL0 : ContinuousAt L0 (muBar p) := Metric.continuousAt_iff.2 fun η hη ↦ ⟨η / 4,
    by positivity, fun {μ} hμ ↦ by
      rw [Real.dist_eq] at hμ; rw [dist_eq_norm]; linarith [norm_L0_sub_le μ (muBar p)]⟩
  have hcontPX : ContinuousAt (fun μ : ℝ ↦ katoPX S p r₀ μ 0) (muBar p) :=
    ((analyticAt_katoP_X_op hsph).continuousAt.comp hcontL0).congr
      (Filter.Eventually.of_forall fun μ ↦ by simp [katoPX_def, LOp_zero])
  have hcontPY : ContinuousAt (fun μ : ℝ ↦ katoP S p r₀ μ 0) (muBar p) :=
    ((analyticAt_katoP_Y_op hsph).continuousAt.comp hcontL0).congr
      (Filter.Eventually.of_forall fun μ ↦ by simp [katoP_def, LOp_zero])
  have hevL : ∀ᶠ μ in 𝓝 (muBar p), ‖L0 μ - L0 (muBar p)‖ < δ_op :=
    (hcontL0.sub (continuousAt_const (y := L0 (muBar p)))).norm.eventually_lt
      (continuousAt_const (y := δ_op)) (by simp [hδ_op])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hevL.and
    ((eventually_norm_sub_sq_lt_one hcontPX (rfl : katoPX S p r₀ (muBar p) 0 = _)).and
      (eventually_norm_sub_sq_lt_one hcontPY (rfl : katoP S p r₀ (muBar p) 0 = _))))
  refine ⟨δ, hδ, fun μ hμ ↦ ?_⟩
  obtain ⟨hL, hX, hY⟩ := hball (by simpa [Real.dist_eq] using hμ)
  exact katoSpectralAt_of_lt_one S hp hr₀
    (fun z hz ↦ by rw [LOp_zero]; exact hunit_op (L0 μ) hL z hz) hX hY

end Papers.arxiv_2401_14689

end
