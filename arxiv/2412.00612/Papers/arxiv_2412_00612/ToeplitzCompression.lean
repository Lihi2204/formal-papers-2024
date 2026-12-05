/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2412_00612.RadialMeasures

/-!
# Radially-Weighted Bergman Spaces, Toeplitz Operators, and Radial Compressions

This module constructs the planar radial measure `dν(z) = μ(|z|) dz / (2π)` on `𝔻(0, R)`, the
orthonormal monomial basis `e_n(z) = z^n / √c_{2n+1}`, the closed subspace `ℋ_c ⊆ L²(𝔻(0, R), ν)`,
the Toeplitz operator `T_σ = P M_σ` (Definition 1.1), the finite-rank radial compression
`P_N T_σ P_N` (Definition 1.2) and its `(N + 1) × (N + 1)` matrix realization, and proves the
Averaging Theorem (Proposition 3.1).

## Main declarations

- `Papers.«arxiv-2412.00612».RadialMomentWeight.diskMeasure`: the planar measure
  `dν(z) = μ(|z|) dz / (2π)` on `𝔻(0, R)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.integral_diskMeasure_eq_polar`: polar coordinate
  disintegration of `diskMeasure`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.monomialLp`: the orthonormal sequence
  `e_n(z) = z^n / √c_{2n+1}` in `Lp ℂ 2 (diskMeasure w)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.weightedBergmanSpace`: the closed subspace `ℋ_c`
  spanned by `{e_n : n ∈ ℕ}` inside `Lp ℂ 2 (diskMeasure w)`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.toeplitzOp`: Toeplitz operator `T_σ = P M_σ`
  acting on `ℋ_c` (Definition 1.1).
- `Papers.«arxiv-2412.00612».RadialMomentWeight.compressedToeplitzOp`: radial compression
  `P_N T_σ P_N` onto `𝒦_N = span{e_0, …, e_N}` (Definition 1.2).
- `Papers.«arxiv-2412.00612».RadialMomentWeight.compressedToeplitzMatrix`: `(N + 1) × (N + 1)`
  matrix representation of `P_N T_σ P_N` in the orthonormal basis `{e_0, …, e_N}`.
- `Papers.«arxiv-2412.00612».RadialMomentWeight.tendsto_normalized_trace_compressedToeplitz`:
  Averaging Theorem (Proposition 3.1), `(N + 1)⁻¹ tr(P_N T_σ P_N) → ∫_0^{2π} σ̃(θ) dθ/(2π)`.

## Source correspondence

- `main.tex` (`arXiv:2412.00612`, Section 1: Definition 1.1,
  Definition 1.2; Section 3: Proposition 3.1).

## Formalization notes

- In the proof of Proposition 3.1 (`main.tex`, line 397), the intermediate display writes
  `μ(|z|) dz / π` instead of `μ(|z|) dz / (2π)` before simplifying to `∫_0^R σ̂(r) dμ_n(r)`;
  the theorem statement and final identity hold with `dν(z) = μ(|z|) dz / (2π)` as defined in
  Section 1 (`main.tex`, line 241).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Topology InnerProductSpace ComplexConjugate

open AddCircle Filter MeasureTheory Set

namespace Papers.arxiv_2412_00612

local instance instFactTwoPiPos' : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma polarEval_eq_polarCoord_symm (r θ : ℝ) :
    polarEval r (θ : AddCircle (2 * π)) = Complex.polarCoord.symm (r, θ) := by
  rw [polarEval_def]
  simp only [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp,
    Complex.polarCoord_symm_apply, div_self Real.two_pi_pos.ne', one_mul,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma norm_polarEval {r : ℝ} (hr : 0 ≤ r) (θ : AddCircle (2 * π)) :
    ‖polarEval r θ‖ = r := by
  rw [polarEval_def]
  simp [Circle.norm_coe, abs_of_nonneg hr]

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

/-! ### Planar Radial Measure `dν(z) = μ(|z|) dz / (2π)` -/

/-- Planar density `z ↦ μ(|z|) / (2π)` supported on the open punctured disc `0 < |z| < R`. -/
def diskDensity (z : ℂ) : ℝ := by
  classical
  exact if ‖z‖ ∈ radialSet w.radius then w.density ‖z‖ / (2 * π) else 0

lemma diskDensity_of_mem {z : ℂ} (hz : ‖z‖ ∈ radialSet w.radius) :
    w.diskDensity z = w.density ‖z‖ / (2 * π) := by
  classical
  unfold diskDensity
  exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim

lemma diskDensity_of_notMem {z : ℂ} (hz : ‖z‖ ∉ radialSet w.radius) :
    w.diskDensity z = 0 := by
  classical
  unfold diskDensity
  exact ite_eq_right_iff.mpr fun h ↦ (hz h).elim

/-- The planar radial measure `dν(z) = μ(|z|) dz / (2π)` on `𝔻(0, R)`. -/
def diskMeasure : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (w.diskDensity z)

lemma diskMeasure_def :
    w.diskMeasure = volume.withDensity fun z ↦ ENNReal.ofReal (w.diskDensity z) := rfl

lemma measurable_diskDensity : Measurable w.diskDensity := by
  unfold diskDensity
  exact Measurable.ite ((measurableSet_radialSet w.radius).preimage measurable_norm)
    ((w.measurable_density.comp measurable_norm).div_const _) measurable_const

lemma diskDensity_nonneg (z : ℂ) : 0 ≤ w.diskDensity z := by
  unfold diskDensity
  split_ifs with hz
  · exact div_nonneg (w.density_nonneg ‖z‖ hz) Real.two_pi_pos.le
  · exact le_rfl

lemma diskDensity_polarEval_of_mem {r : ℝ} (hr : r ∈ radialSet w.radius) (θ : AddCircle (2 * π)) :
    w.diskDensity (polarEval r θ) = w.density r / (2 * π) := by
  unfold diskDensity
  rw [norm_polarEval hr.1.le]
  simp [hr]

lemma diskDensity_polarEval_of_notMem {r : ℝ} (hr0 : 0 ≤ r) (hr : r ∉ radialSet w.radius)
    (θ : AddCircle (2 * π)) :
    w.diskDensity (polarEval r θ) = 0 := by
  unfold diskDensity
  rw [norm_polarEval hr0]
  simp [hr]

/-- Integrability criterion for `diskMeasure w` in polar coordinates. -/
lemma integrable_diskMeasure_of_polar {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf_meas : AEStronglyMeasurable f w.diskMeasure)
    (hf_polar : IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 * w.density p.1 / (2 * π)) * ‖f (Complex.polarCoord.symm p)‖)
      (radialSet w.radius ×ˢ Ioo (-π) π) volume) :
    Integrable f w.diskMeasure := by
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, diskMeasure]
  change ∫⁻ a : ℂ, ‖f a‖ₑ ∂(volume.withDensity (ENNReal.ofReal ∘ w.diskDensity)) < ∞
  rw [lintegral_withDensity_eq_lintegral_mul₀'
    (ENNReal.measurable_ofReal.comp w.measurable_diskDensity).aemeasurable
    hf_meas.eNorm]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hsub : radialSet w.radius ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have h_eq : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 * ((ENNReal.ofReal ∘ w.diskDensity) (Complex.polarCoord.symm p) *
        ‖f (Complex.polarCoord.symm p)‖ₑ) =
      (radialSet w.radius ×ˢ Ioo (-π) π).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 * w.density q.1 / (2 * π)) *
          ‖f (Complex.polarCoord.symm q)‖)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only [Function.comp_apply]
    have hp_eq : Complex.polarCoord.symm (r, θ) = polarEval r (θ : AddCircle (2 * π)) :=
      (polarEval_eq_polarCoord_symm r θ).symm
    by_cases hrmem : r ∈ radialSet w.radius
    · have hp_mem : (r, θ) ∈ radialSet w.radius ×ˢ Ioo (-π) π := ⟨hrmem, hθ⟩
      rw [hp_eq, w.diskDensity_polarEval_of_mem hrmem, indicator_of_mem hp_mem, ← hp_eq,
        ← ofReal_norm,
        ← ENNReal.ofReal_mul (div_nonneg (w.density_nonneg r hrmem) Real.two_pi_pos.le),
        ← ENNReal.ofReal_mul hr.le]
      congr 1
      ring
    · have hp_not : (r, θ) ∉ radialSet w.radius ×ˢ Ioo (-π) π := fun h ↦ hrmem h.1
      rw [hp_eq, w.diskDensity_polarEval_of_notMem hr.le hrmem, indicator_of_notMem hp_not,
        ENNReal.ofReal_zero, zero_mul, mul_zero]
  simp_rw [Pi.mul_apply, smul_eq_mul]
  refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet h_eq).trans_lt ?_
  rw [lintegral_indicator ((measurableSet_radialSet w.radius).prod measurableSet_Ioo),
    Measure.restrict_restrict_of_subset hsub, ← hasFiniteIntegral_iff_ofReal]
  · exact hf_polar.2
  · refine ae_restrict_of_forall_mem ((measurableSet_radialSet w.radius).prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    exact mul_nonneg (div_nonneg (mul_nonneg hr.1.le (w.density_nonneg r hr)) Real.two_pi_pos.le)
      (norm_nonneg _)

/-- Polar coordinate integration formula for `diskMeasure`:
`∫ z, f(z) dν(z) = ∫ r in (0, R), (r * μ(r)) • ∫ θ : AddCircle (2π), f(r e^{iθ}) dθ/(2π)`. -/
theorem integral_diskMeasure_eq_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Integrable f w.diskMeasure) :
    ∫ z : ℂ, f z ∂w.diskMeasure =
      ∫ r in radialSet w.radius, (r * w.density r) •
        ∫ θ : AddCircle (2 * π), f (polarEval r θ) ∂(haarAddCircle (T := 2 * π)) := by
  rw [diskMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z ↦ ENNReal.ofReal (w.diskDensity z))
    (ENNReal.measurable_ofReal.comp w.measurable_diskDensity)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← Complex.integral_comp_polarCoord_symm]
  have hmeas_prod : MeasurableSet (radialSet w.radius ×ˢ Ioo (-π) π) :=
    (measurableSet_radialSet w.radius).prod measurableSet_Ioo
  have hsub : radialSet w.radius ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hfun_eq : ∀ p ∈ Complex.polarCoord.target,
      p.1 • (ENNReal.ofReal (w.diskDensity (Complex.polarCoord.symm p))).toReal •
        f (Complex.polarCoord.symm p) =
      (radialSet w.radius ×ˢ Ioo (-π) π).indicator
        (fun q : ℝ × ℝ ↦ (q.1 * w.density q.1 / (2 * π)) • f (Complex.polarCoord.symm q)) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only
    have hp_eq : Complex.polarCoord.symm (r, θ) = polarEval r (θ : AddCircle (2 * π)) :=
      (polarEval_eq_polarCoord_symm r θ).symm
    by_cases hrmem : r ∈ radialSet w.radius
    · have hp_mem : (r, θ) ∈ radialSet w.radius ×ˢ Ioo (-π) π := ⟨hrmem, hθ⟩
      rw [hp_eq, w.diskDensity_polarEval_of_mem hrmem, indicator_of_mem hp_mem, ← hp_eq,
        ENNReal.toReal_ofReal (div_nonneg (w.density_nonneg r hrmem) Real.two_pi_pos.le),
        smul_smul]
      congr 1
      ring
    · have hp_not : (r, θ) ∉ radialSet w.radius ×ˢ Ioo (-π) π := fun h ↦ hrmem h.1
      rw [hp_eq, w.diskDensity_polarEval_of_notMem hr.le hrmem, indicator_of_notMem hp_not,
        ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul, smul_zero]
  refine (setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hfun_eq).trans ?_
  rw [integral_indicator hmeas_prod, Measure.restrict_restrict_of_subset hsub]
  have hint_vol : Integrable
      (fun z : ℂ ↦ (ENNReal.ofReal (w.diskDensity z)).toReal • f z) volume :=
    (integrable_withDensity_iff_integrable_smul'
      (ENNReal.measurable_ofReal.comp w.measurable_diskDensity)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hf
  have hint_target : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • (ENNReal.ofReal (w.diskDensity (Complex.polarCoord.symm p))).toReal •
        f (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume := by
    have hcomp := (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.mpr hint_vol
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
      ← polarCoord.symm_image_target_eq_source,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        polarCoord.open_target.measurableSet
        (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
        polarCoord.symm.injOn] at hcomp
    refine hcomp.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
    rfl
  have hint_prod : IntegrableOn
      (fun q : ℝ × ℝ ↦ (q.1 * w.density q.1 / (2 * π)) • f (Complex.polarCoord.symm q))
      (radialSet w.radius ×ˢ Ioo (-π) π) volume := by
    refine (hint_target.mono_set hsub).congr_fun (fun q hq ↦ ?_) hmeas_prod
    have h := hfun_eq q (hsub hq)
    rw [indicator_of_mem hq] at h
    exact h
  have hint_prod' : Integrable
      (fun q : ℝ × ℝ ↦ (q.1 * w.density q.1 / (2 * π)) • f (Complex.polarCoord.symm q))
      ((volume.restrict (radialSet w.radius)).prod (volume.restrict (Ioo (-π) π))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod _ hint_prod']
  refine setIntegral_congr_fun (measurableSet_radialSet w.radius) fun r hr ↦ ?_
  have hinner_eq : (∫ θ in Ioo (-π) π,
      (r * w.density r / (2 * π)) • f (Complex.polarCoord.symm (r, θ))) =
      (r * w.density r) •
        ∫ θ : AddCircle (2 * π), f (polarEval r θ) ∂(haarAddCircle (T := 2 * π)) := by
    rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : (∫ θ in (-π)..(-π + 2 * π), f (polarEval r (θ : AddCircle (2 * π)))) =
        ∫ θ : AddCircle (2 * π), f (polarEval r θ) :=
      AddCircle.intervalIntegral_preimage (2 * π) (-π) (fun θ ↦ f (polarEval r θ))
    have hpi : -π + 2 * π = π := by ring
    rw [hpi] at hper
    simp_rw [← polarEval_eq_polarCoord_symm]
    rw [hper, AddCircle.integral_haarAddCircle, smul_smul]
    congr 1
  exact hinner_eq

/-! ### Orthonormal Monomials and Radially-Weighted Bergman Space `ℋ_c` -/

/-- The normalized monomial `e_n(z) = z^n / √c_{2n+1}` on `ℂ`. -/
def monomialFun (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n / (Real.sqrt (w.moment (2 * n + 1)) : ℂ)

lemma monomialFun_apply (n : ℕ) (z : ℂ) :
    w.monomialFun n z = z ^ n / (Real.sqrt (w.moment (2 * n + 1)) : ℂ) := rfl

lemma measurable_monomialFun (n : ℕ) : Measurable (w.monomialFun n) :=
  (measurable_id.pow_const n).div_const _

lemma norm_monomialFun_sq (n : ℕ) (z : ℂ) :
    ‖w.monomialFun n z‖ ^ 2 = ‖z‖ ^ (2 * n) / w.moment (2 * n + 1) := by
  unfold monomialFun
  rw [norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, ← pow_mul, mul_comm n 2,
    Real.sq_sqrt (w.moment_pos _).le]

lemma integrable_norm_monomialFun_sq (n : ℕ) :
    Integrable (fun z : ℂ ↦ ‖w.monomialFun n z‖ ^ 2) w.diskMeasure := by
  simp_rw [w.norm_monomialFun_sq n]
  refine w.integrable_diskMeasure_of_polar
    ((measurable_norm.pow_const _).div_const _).aestronglyMeasurable ?_
  have h_eq : ∀ p : ℝ × ℝ, p ∈ radialSet w.radius ×ˢ Ioo (-π) π →
      (p.1 * w.density p.1 / (2 * π)) *
        ‖‖Complex.polarCoord.symm p‖ ^ (2 * n) / w.moment (2 * n + 1)‖ =
      ((2 * π)⁻¹ * (w.moment (2 * n + 1))⁻¹) * (p.1 ^ (2 * n + 1) * w.density p.1) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [← polarEval_eq_polarCoord_symm, norm_polarEval hr.1.le]
    rw [hnorm, Real.norm_of_nonneg (div_nonneg (pow_nonneg hr.1.le _) (w.moment_pos _).le)]
    have hpow : r ^ (2 * n + 1) = r * r ^ (2 * n) := by ring
    rw [hpow]
    ring
  rw [Measure.volume_eq_prod]
  have hint_r : IntegrableOn (fun r : ℝ ↦
      ((2 * π)⁻¹ * (w.moment (2 * n + 1))⁻¹) * (r ^ (2 * n + 1) * w.density r))
      (radialSet w.radius) volume :=
    (w.integrable_moment (2 * n + 1)).const_mul _
  have hint_th : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-π) π) volume := by
    rw [integrableOn_const_iff]
    exact Or.inr measure_Ioo_lt_top
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ ↦
        (((2 * π)⁻¹ * (w.moment (2 * n + 1))⁻¹) * (p.1 ^ (2 * n + 1) * w.density p.1)) * (1 : ℝ))
      (radialSet w.radius ×ˢ Ioo (-π) π) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.mul_prod hint_r hint_th
  refine hprod.congr_fun (fun p hp ↦ ?_)
    ((measurableSet_radialSet w.radius).prod measurableSet_Ioo)
  have h := h_eq p hp
  simpa using h.symm

lemma memLp_monomialFun (n : ℕ) : MemLp (w.monomialFun n) 2 w.diskMeasure := by
  rw [← memLp_norm_iff (w.measurable_monomialFun n).aestronglyMeasurable]
  exact (memLp_two_iff_integrable_sq (w.measurable_monomialFun n).norm.aestronglyMeasurable).mpr
    (w.integrable_norm_monomialFun_sq n)

/-- The normalized monomial `e_n(z) = z^n / √c_{2n+1}` as an element of `Lp ℂ 2 (diskMeasure w)`. -/
def monomialLp (n : ℕ) : Lp ℂ 2 w.diskMeasure :=
  (w.memLp_monomialFun n).toLp (w.monomialFun n)

lemma coeFn_monomialLp (n : ℕ) : w.monomialLp n =ᵐ[w.diskMeasure] w.monomialFun n :=
  MemLp.coeFn_toLp (w.memLp_monomialFun n)

/-- Inner product of normalized monomials `⟪e_j, e_l⟫ = δ_{j, l}`. -/
theorem inner_monomialLp (j l : ℕ) :
    ⟪w.monomialLp j, w.monomialLp l⟫_ℂ = if j = l then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun z : ℂ ↦ ⟪(w.monomialLp j) z, (w.monomialLp l) z⟫_ℂ) =ᵐ[w.diskMeasure]
      fun z : ℂ ↦ ⟪w.monomialFun j z, w.monomialFun l z⟫_ℂ := by
    filter_upwards [w.coeFn_monomialLp j, w.coeFn_monomialLp l] with z hzj hzl
    rw [hzj, hzl]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun z : ℂ ↦ ⟪w.monomialFun j z, w.monomialFun l z⟫_ℂ) w.diskMeasure := by
    have hnorm := (w.memLp_monomialFun l).norm.integrable_mul (w.memLp_monomialFun j).norm
    refine hnorm.mono'
      (((w.measurable_monomialFun l).mul
        (Complex.continuous_conj.measurable.comp
          (w.measurable_monomialFun j))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    simp [RCLike.inner_apply]
  rw [w.integral_diskMeasure_eq_polar hint]
  have h_eval : ∀ (r : ℝ), r ∈ radialSet w.radius → ∀ θ : AddCircle (2 * π),
      ⟪w.monomialFun j (polarEval r θ), w.monomialFun l (polarEval r θ)⟫_ℂ =
        (((r ^ (j + l) : ℝ) /
          (Real.sqrt (w.moment (2 * j + 1)) * Real.sqrt (w.moment (2 * l + 1))) : ℝ) : ℂ) *
        fourier ((l : ℤ) - (j : ℤ)) θ := by
    intro r hr θ
    have hconj_c : conj (AddCircle.toCircle θ : ℂ) = (AddCircle.toCircle θ : ℂ)⁻¹ := by
      have hmul : (AddCircle.toCircle θ : ℂ) * conj (AddCircle.toCircle θ : ℂ) = 1 := by
        rw [Complex.mul_conj, ← Complex.ofReal_one]
        congr 1
        exact Circle.normSq_coe (AddCircle.toCircle θ)
      have hne : (AddCircle.toCircle θ : ℂ) ≠ 0 := Circle.coe_ne_zero _
      exact (mul_eq_one_iff_eq_inv₀ hne).mp (by rw [mul_comm]; exact hmul)
    have hf : fourier ((l : ℤ) - (j : ℤ)) θ =
        (AddCircle.toCircle θ : ℂ) ^ l * (conj (AddCircle.toCircle θ : ℂ)) ^ j := by
      rw [fourier_apply, sub_eq_add_neg, add_zsmul, toCircle_add, Circle.coe_mul,
        natCast_zsmul, toCircle_nsmul, Circle.coe_pow,
        neg_smul, toCircle_neg, Circle.coe_inv, natCast_zsmul, toCircle_nsmul,
        Circle.coe_pow, ← inv_pow, hconj_c]
    rw [polarEval_def]
    simp only [monomialFun, RCLike.inner_apply, mul_pow, map_div₀, map_mul,
      map_pow, Complex.conj_ofReal]
    rw [hf]
    push_cast
    ring
  have h_radial : ∀ r ∈ radialSet w.radius,
      (r * w.density r) •
        (∫ θ : AddCircle (2 * π),
          ⟪w.monomialFun j (polarEval r θ), w.monomialFun l (polarEval r θ)⟫_ℂ
          ∂(haarAddCircle (T := 2 * π))) =
      if j = l then
        ((w.radialProbDensity j r : ℝ) : ℂ)
      else 0 := by
    intro r hr
    have hcongr : (∫ θ : AddCircle (2 * π),
        ⟪w.monomialFun j (polarEval r θ), w.monomialFun l (polarEval r θ)⟫_ℂ
        ∂(haarAddCircle (T := 2 * π))) =
        (((r ^ (j + l) : ℝ) /
          (Real.sqrt (w.moment (2 * j + 1)) * Real.sqrt (w.moment (2 * l + 1))) : ℝ) : ℂ) *
        ∫ θ : AddCircle (2 * π), fourier ((l : ℤ) - (j : ℤ)) θ
          ∂(haarAddCircle (T := 2 * π)) := by
      simp_rw [h_eval r hr]
      exact integral_const_mul _ _
    rw [hcongr]
    have hfour : (∫ θ : AddCircle (2 * π), fourier ((l : ℤ) - (j : ℤ)) θ
        ∂(haarAddCircle (T := 2 * π))) = if j = l then 1 else 0 := by
      by_cases hjl : j = l
      · subst hjl
        simp
      · rw [ite_eq_right]
        swap
        · exact hjl
        have hne : (l : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hjl)
        have horth := orthonormal_fourier (T := 2 * π)
        have h0 : ⟪fourierLp (T := 2 * π) 2 ((l : ℤ) - (j : ℤ)),
            fourierLp (T := 2 * π) 2 0⟫_ℂ = 0 := horth.2 hne
        rw [L2.inner_def] at h0
        have hae0 : (fun θ : AddCircle (2 * π) ↦
            ⟪(fourierLp (T := 2 * π) 2 ((l : ℤ) - (j : ℤ))) θ,
              (fourierLp (T := 2 * π) 2 0) θ⟫_ℂ) =ᵐ[haarAddCircle (T := 2 * π)]
            fun θ : AddCircle (2 * π) ↦ conj (fourier ((l : ℤ) - (j : ℤ)) θ) := by
          filter_upwards [coeFn_fourierLp (T := 2 * π) 2 ((l : ℤ) - (j : ℤ)),
            coeFn_fourierLp (T := 2 * π) 2 0] with θ h1 h2
          rw [h1, h2]
          simp [RCLike.inner_apply]
        rw [integral_congr_ae hae0] at h0
        have hconj_int := congr_arg (starRingEnd ℂ) h0
        rw [← integral_conj] at hconj_int
        simpa using hconj_int
    rw [hfour]
    split_ifs with hjl
    · subst hjl
      rw [mul_one, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      rw [radialProbDensity_def]
      have h2j : j + j = 2 * j := by ring
      rw [h2j, Real.mul_self_sqrt (w.moment_pos _).le]
      field_simp [(w.moment_pos _).ne']
      ring
    · simp
  rw [setIntegral_congr_fun (measurableSet_radialSet w.radius) h_radial]
  split_ifs with hjl
  · rw [integral_complex_ofReal, w.integral_radialProbDensity_eq_one j, Complex.ofReal_one]
  · simp

theorem orthonormal_monomialLp : Orthonormal ℂ w.monomialLp := by
  rw [orthonormal_iff_ite]
  intro j l
  simpa [eq_comm] using w.inner_monomialLp j l

/-- The radially-weighted Bergman space `ℋ_c` as the closed linear span of the orthonormal
monomials `{e_n : n ∈ ℕ}` inside `Lp ℂ 2 (diskMeasure w)`. -/
def weightedBergmanSpace : Submodule ℂ (Lp ℂ 2 w.diskMeasure) :=
  (Submodule.span ℂ (Set.range w.monomialLp)).topologicalClosure

instance instCompleteSpace_weightedBergmanSpace : CompleteSpace w.weightedBergmanSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Orthogonal projection `P : L²(𝔻(0, R), ν) → ℋ_c`. -/
def bergmanProj : Lp ℂ 2 w.diskMeasure →L[ℂ] Lp ℂ 2 w.diskMeasure :=
  w.weightedBergmanSpace.starProjection

lemma memLp_mul_of_bdd {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) (f : Lp ℂ 2 w.diskMeasure) :
    MemLp (fun z ↦ (σ z : ℂ) * f z) 2 w.diskMeasure := by
  have haes : AEStronglyMeasurable (fun z ↦ (σ z : ℂ) * f z) w.diskMeasure :=
    (Complex.measurable_ofReal.comp hσ_meas).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  rw [← memLp_norm_iff haes]
  refine (memLp_two_iff_integrable_sq haes.norm).mpr ?_
  have hint : Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) w.diskMeasure :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f).norm).mp
      ((memLp_norm_iff (Lp.aestronglyMeasurable f)).mpr (Lp.memLp f))
  refine (hint.const_mul ((max M 0) ^ 2)).mono' (haes.norm.pow 2)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs : |σ z| ≤ max M 0 := le_trans (hσ_bdd z) (le_max_left M 0)
  nlinarith [abs_nonneg (σ z), le_max_right M 0]

/-- Multiplication operator `M_σ : L²(𝔻(0, R), ν) → L²(𝔻(0, R), ν)` for a bounded measurable
symbol `σ : ℂ → ℝ`. -/
def multOp {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) :
    Lp ℂ 2 w.diskMeasure →L[ℂ] Lp ℂ 2 w.diskMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (w.memLp_mul_of_bdd hσ_meas hσ_bdd f).toLp (fun z ↦ (σ z : ℂ) * f z)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd (f + g)),
          MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd f),
          MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((w.memLp_mul_of_bdd hσ_meas hσ_bdd f).toLp (fun z ↦ (σ z : ℂ) * f z))
            ((w.memLp_mul_of_bdd hσ_meas hσ_bdd g).toLp (fun z ↦ (σ z : ℂ) * g z))]
          with z h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, mul_add, ← h2, ← h3]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd (c • f)),
          MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((w.memLp_mul_of_bdd hσ_meas hσ_bdd f).toLp (fun z ↦ (σ z : ℂ) * f z))]
          with z h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          mul_comm (σ z : ℂ) c, mul_assoc, ← h2] }
    (max M 0)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hmem := w.memLp_mul_of_bdd hσ_meas hσ_bdd f
      rw [Lp.norm_toLp _ hmem, Lp.norm_def]
      have h_le := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (g := (f : ℂ → ℂ)) (c := max M 0) hmem.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (le_trans (hσ_bdd z) (le_max_left M 0)) (norm_nonneg _)) 2
      have hfin : ENNReal.ofReal (max M 0) * eLpNorm f 2 w.diskMeasure ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have hreal := ENNReal.toReal_mono hfin h_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right M 0)] at hreal)

/-- Definition 1.1 of `arXiv:2412.00612`: the Toeplitz operator `T_σ = P M_σ : ℋ_c → ℋ_c`
with symbol `σ`. -/
def toeplitzOp {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) :
    w.weightedBergmanSpace →L[ℂ] w.weightedBergmanSpace :=
  w.weightedBergmanSpace.subtypeL.adjoint.comp
    ((w.bergmanProj.comp (w.multOp hσ_meas hσ_bdd)).comp w.weightedBergmanSpace.subtypeL)

/-- The `(N + 1)`-dimensional subspace `𝒦_N = span{e_0, …, e_N} ⊆ ℋ_c`. -/
def radialSubspace (N : ℕ) : Submodule ℂ (Lp ℂ 2 w.diskMeasure) :=
  Submodule.span ℂ (Set.range fun j : Fin (N + 1) ↦ w.monomialLp j)

instance instFiniteDimensional_radialSubspace (N : ℕ) :
    FiniteDimensional ℂ (w.radialSubspace N) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance instCompleteSpace_radialSubspace (N : ℕ) :
    CompleteSpace (w.radialSubspace N) :=
  FiniteDimensional.completeSpace ℂ (w.radialSubspace N)

lemma radialSubspace_le_weightedBergmanSpace (N : ℕ) :
    w.radialSubspace N ≤ w.weightedBergmanSpace := by
  refine le_trans (Submodule.span_mono ?_)
    (Submodule.le_topologicalClosure (Submodule.span ℂ (Set.range w.monomialLp)))
  rintro _ ⟨j, rfl⟩
  exact ⟨j, rfl⟩

/-- The `(N + 1)`-element orthonormal basis of `𝒦_N` formed by `{e_0, …, e_N}`. -/
def radialBasis (N : ℕ) : OrthonormalBasis (Fin (N + 1)) ℂ (w.radialSubspace N) :=
  OrthonormalBasis.mk
    (v := fun j : Fin (N + 1) ↦ ⟨w.monomialLp j, Submodule.subset_span ⟨j, rfl⟩⟩)
    (by
      rw [orthonormal_iff_ite]
      intro j l
      simpa [Submodule.coe_inner, Fin.val_inj] using w.inner_monomialLp j l)
    (by
      rintro ⟨x, hx⟩ -
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul c y _ ihy => exact Submodule.smul_mem _ c ihy)

@[simp]
lemma radialBasis_apply (N : ℕ) (i : Fin (N + 1)) :
    (w.radialBasis N i : Lp ℂ 2 w.diskMeasure) = w.monomialLp i := by
  simp [radialBasis]

/-- Orthogonal projection `P_N : L²(𝔻(0, R), ν) → 𝒦_N`. -/
def radialProj (N : ℕ) : Lp ℂ 2 w.diskMeasure →L[ℂ] Lp ℂ 2 w.diskMeasure :=
  (w.radialSubspace N).starProjection

/-- Definition 1.2 of `arXiv:2412.00612`: the radially-compressed Toeplitz operator
`P_N T_σ P_N` restricted to `𝒦_N`. -/
def compressedToeplitzOp {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) (N : ℕ) :
    w.radialSubspace N →L[ℂ] w.radialSubspace N :=
  (w.radialSubspace N).subtypeL.adjoint.comp
    (((w.radialProj N).comp (w.multOp hσ_meas hσ_bdd)).comp (w.radialSubspace N).subtypeL)

/-! ### `(N + 1) × (N + 1)` Matrix Realization and Proposition 3.1 (Averaging Theorem) -/

/-- The `(N + 1) × (N + 1)` matrix of the radially-compressed Toeplitz operator `P_N T_σ P_N` in
the orthonormal basis `{e_0, …, e_N}`, with `(j, l)` entry `⟪e_j, T_σ e_l⟫`. -/
def compressedToeplitzMatrix (σ : ℂ → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun j l : Fin (N + 1) ↦
    ∫ z : ℂ, (σ z : ℂ) * (w.monomialFun l z * star (w.monomialFun j z)) ∂w.diskMeasure

lemma compressedToeplitzMatrix_apply (σ : ℂ → ℝ) (N : ℕ) (j l : Fin (N + 1)) :
    (w.compressedToeplitzMatrix σ N) j l =
      ∫ z : ℂ, (σ z : ℂ) * (w.monomialFun l z * star (w.monomialFun j z)) ∂w.diskMeasure :=
  rfl

/-- Identification of `compressedToeplitzMatrix` with the inner products `⟪e_j, P_N T_σ P_N e_l⟫`
of `compressedToeplitzOp` in `radialBasis w N`. -/
theorem compressedToeplitzMatrix_eq_inner {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) (N : ℕ) (j l : Fin (N + 1)) :
    (w.compressedToeplitzMatrix σ N) j l =
      ⟪w.radialBasis N j, w.compressedToeplitzOp hσ_meas hσ_bdd N (w.radialBasis N l)⟫_ℂ := by
  have hinner_proj :
      ⟪w.radialBasis N j, w.compressedToeplitzOp hσ_meas hσ_bdd N (w.radialBasis N l)⟫_ℂ =
        ⟪w.monomialLp j, w.multOp hσ_meas hσ_bdd (w.monomialLp l)⟫_ℂ := by
    rw [compressedToeplitzOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      Submodule.coe_subtypeL, Submodule.coe_subtype, radialProj,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (w.radialBasis N j).2,
      w.radialBasis_apply N j, w.radialBasis_apply N l]
  rw [hinner_proj, L2.inner_def, compressedToeplitzMatrix_apply]
  refine integral_congr_ae ?_
  filter_upwards [w.coeFn_monomialLp j, w.coeFn_monomialLp l,
    MemLp.coeFn_toLp (w.memLp_mul_of_bdd hσ_meas hσ_bdd (w.monomialLp l))] with z hzj hzl hmult
  dsimp [multOp, LinearMap.mkContinuous_apply]
  rw [hmult, hzj, hzl]
  simp only [starRingEnd_apply]
  ring

/-- Diagonal entries of `compressedToeplitzMatrix` equal the radial probability expectation
`∫_0^R (∫_0^{2π} σ(r e^{iθ}) dθ/(2π)) dμ_n(r)`. -/
theorem compressedToeplitzMatrix_diag {σ : ℂ → ℝ} {M : ℝ} (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M) (N : ℕ) (j : Fin (N + 1)) :
    (w.compressedToeplitzMatrix σ N) j j =
      ∫ r : ℝ, (∫ θ : AddCircle (2 * π), (σ (polarEval r θ) : ℂ)
        ∂(haarAddCircle (T := 2 * π))) ∂(w.radialProbMeasure j) := by
  rw [compressedToeplitzMatrix_apply]
  have hae : (fun z : ℂ ↦ (σ z : ℂ) * (w.monomialFun j z * star (w.monomialFun j z))) =
      fun z : ℂ ↦ (σ z : ℂ) * ((‖w.monomialFun j z‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    congr 1
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hae]
  have hint : Integrable (fun z : ℂ ↦ (σ z : ℂ) * ((‖w.monomialFun j z‖ ^ 2 : ℝ) : ℂ))
      w.diskMeasure := by
    refine Integrable.bdd_mul (c := max M 0)
      (w.integrable_norm_monomialFun_sq j).ofReal
      (Complex.measurable_ofReal.comp hσ_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (hσ_bdd z) (le_max_left M 0)
  rw [w.integral_diskMeasure_eq_polar hint, w.integral_radialProbMeasure j]
  refine setIntegral_congr_fun (measurableSet_radialSet w.radius) fun r hr ↦ ?_
  have hinner : (∫ θ : AddCircle (2 * π),
      (σ (polarEval r θ) : ℂ) * ((‖w.monomialFun j (polarEval r θ)‖ ^ 2 : ℝ) : ℂ)
      ∂(haarAddCircle (T := 2 * π))) =
      ((r ^ (2 * (j : ℕ)) / w.moment (2 * (j : ℕ) + 1) : ℝ) : ℂ) *
      ∫ θ : AddCircle (2 * π), (σ (polarEval r θ) : ℂ) ∂(haarAddCircle (T := 2 * π)) := by
    have hconst : ∀ θ : AddCircle (2 * π),
        (σ (polarEval r θ) : ℂ) * ((‖w.monomialFun j (polarEval r θ)‖ ^ 2 : ℝ) : ℂ) =
          ((r ^ (2 * (j : ℕ)) / w.moment (2 * (j : ℕ) + 1) : ℝ) : ℂ) *
          (σ (polarEval r θ) : ℂ) := by
      intro θ
      rw [w.norm_monomialFun_sq j, norm_polarEval hr.1.le, mul_comm]
    simp_rw [hconst]
    exact integral_const_mul _ _
  rw [hinner, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [radialProbDensity_def]
  have hpow : r ^ (2 * (j : ℕ) + 1) = r * r ^ (2 * (j : ℕ)) := by ring
  rw [hpow]
  ring

/-- Proposition 3.1 (Averaging Theorem) of `arXiv:2412.00612`: if `σ : ℂ → ℝ` is bounded and
measurable on `𝔻(0, R)` with radial limit `σ̃`, then
`lim_{N → ∞} (N + 1)⁻¹ tr(P_N T_σ P_N) = ∫_0^{2π} σ̃(θ) dθ/(2π)`. -/
theorem tendsto_normalized_trace_compressedToeplitz
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσtilde_meas : Measurable σtilde)
    (hσ_bdd : ∀ z : ℂ, |σ z| ≤ M)
    (hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M)
    (hlim : HasRadialLimit w.radius σ σtilde) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • Matrix.trace (w.compressedToeplitzMatrix σ N))
      atTop
      (𝓝 (∫ θ : AddCircle (2 * π), (σtilde θ : ℂ) ∂(haarAddCircle (T := 2 * π)))) := by
  let σhat : ℝ → ℂ := fun r ↦
    ∫ θ : AddCircle (2 * π), (σ (polarEval r θ) : ℂ) ∂(haarAddCircle (T := 2 * π))
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hσtilde_bdd 0)
  have hpolar_meas : ∀ r : ℝ, Measurable (fun θ : AddCircle (2 * π) ↦ polarEval r θ) := fun r ↦
    measurable_const.mul (continuous_subtype_val.comp continuous_toCircle).measurable
  have hσhat_meas : Measurable σhat := by
    refine StronglyMeasurable.measurable ?_
    exact StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × AddCircle (2 * π) ↦ (σ (polarEval p.1 p.2) : ℂ))
      ((Complex.measurable_ofReal.comp
        (hσ_meas.comp ((measurable_fst.complex_ofReal).mul
          ((continuous_subtype_val.comp continuous_toCircle).measurable.comp measurable_snd))))
        |>.stronglyMeasurable)
  have hσhat_bdd : ∀ r ∈ radialSet w.radius, ‖σhat r‖ ≤ M := by
    intro r _
    calc
      ‖σhat r‖ ≤ ∫ θ : AddCircle (2 * π), ‖(σ (polarEval r θ) : ℂ)‖
          ∂(haarAddCircle (T := 2 * π)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * π), M ∂(haarAddCircle (T := 2 * π)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const M) (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hσ_bdd _
      _ = M := by simp
  have hσhat_lim : Tendsto σhat (radialFilter w.radius)
      (𝓝 (∫ θ : AddCircle (2 * π), (σtilde θ : ℂ) ∂(haarAddCircle (T := 2 * π)))) := by
    have hL1 := tendsto_angular_L1_diff_zero w.radius_pos hσ_meas hσtilde_meas
      (fun z _ ↦ hσ_bdd z) hσtilde_bdd hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ norm_nonneg _)
      (fun r ↦ ?_)
    have hint1 : Integrable (fun θ : AddCircle (2 * π) ↦ (σ (polarEval r θ) : ℂ))
        (haarAddCircle (T := 2 * π)) :=
      Integrable.of_bound
        (Complex.measurable_ofReal.comp (hσ_meas.comp (hpolar_meas r))).aestronglyMeasurable M
        (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hσ_bdd _)
    have hint2 : Integrable (fun θ : AddCircle (2 * π) ↦ (σtilde θ : ℂ))
        (haarAddCircle (T := 2 * π)) :=
      Integrable.of_bound (Complex.measurable_ofReal.comp hσtilde_meas).aestronglyMeasurable M
        (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hσtilde_bdd θ)
    dsimp [σhat]
    rw [← integral_sub hint1 hint2]
    calc
      ‖∫ θ : AddCircle (2 * π), ((σ (polarEval r θ) : ℂ) - (σtilde θ : ℂ))
          ∂(haarAddCircle (T := 2 * π))‖
          ≤ ∫ θ : AddCircle (2 * π), ‖(σ (polarEval r θ) : ℂ) - (σtilde θ : ℂ)‖
              ∂(haarAddCircle (T := 2 * π)) := norm_integral_le_integral_norm _
      _ = ∫ θ : AddCircle (2 * π), |σ (polarEval r θ) - σtilde θ|
              ∂(haarAddCircle (T := 2 * π)) := by
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hces := w.tendsto_cesaro_integral_radialProbMeasure
    hσhat_meas.aestronglyMeasurable hσhat_bdd hσhat_lim
  refine hces.congr fun N ↦ ?_
  congr 1
  simp only [Matrix.trace, Matrix.diag,
    w.compressedToeplitzMatrix_diag hσ_meas hσ_bdd N]
  rw [← Fin.sum_univ_eq_sum_range]

end RadialMomentWeight

end Papers.arxiv_2412_00612
