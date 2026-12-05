module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2410_20093.Defs
public import Papers.arxiv_2410_20093.HilbertFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cone-Supported Ultrahyperbolic Solutions and Distributional Cone Pairing

Theory under standard Lean axioms for Section 2 (first part) of Maxim N. Demchenko,
*Existence of a solution to the scattering problem for the ultrahyperbolic equation*,
`arXiv:2410.20093v1`:
* tempered-distribution cone pairing `coneTemperedDist`, Schwartz inverse spacetime Fourier
  isomorphism `spacetimeInvFourierSchwartz`, distributional cone-support vanishing
  (`coneFourierPairing_spacetimeInvFourierSchwartz_ultrahyperbolic`), Fubini representation
  (`integral_coneSolution_mul_schwartz`), and `C^∞` ultrahyperbolic solution property
  (`isSmoothUltrahyperbolicSolution_coneSolution`) under the pointwise cone bound.

## Main declarations

* `Papers.«arxiv-2410.20093».coneTemperedDist`, `spacetimeInvFourierSchwartz`,
  `ultrahyperbolicSchwartzOp`, `coneFourierPairing_spacetimeInvFourierSchwartz_ultrahyperbolic`,
  `integral_coneSolution_mul_schwartz`, `isSmoothUltrahyperbolicSolution_coneSolution`

## Source correspondence

Section 2 (distributional cone pairing, cone-solution formula, and PDE verification)
of `main.tex` (`arXiv:2410.20093v1`).

## Formalization notes

None in Section 2.
-/

public section

open Asymptotics Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real RealInnerProductSpace SchwartzMap

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "ℝ≥0∞" => ENNReal
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private instance instSFiniteComapSubtypeIoi :
    SFinite ((volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hmap : Measure.map (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
      ((volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]; rfl
  have hsf : SigmaFinite ((volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) :=
    SigmaFinite.of_map _ hemb.measurable.aemeasurable (by rw [hmap]; infer_instance)
  infer_instance

/-! ### Section 2 Radial Helpers and Spacetime Schwartz Inverse Fourier Transform -/

private lemma integrableOn_cone_rpow_Ioi {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (k ℓ : ℕ)
    (hkℓ : (((d + n : ℕ) : ℝ) / 2 - 1 + ε + (k : ℝ)) < (ℓ : ℝ)) :
    IntegrableOn
      (fun r : ℝ ↦ r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ)) * (1 + r) ^ (-(ℓ : ℝ)))
      (Set.Ioi 0) volume := by
  have ha : -1 < ((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ) := by
    have hdn : (2 : ℝ) ≤ ((d + n : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add hd hn
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcont : ContinuousOn
      (fun r : ℝ ↦ r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ)) * (1 + r) ^ (-(ℓ : ℝ)))
      (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).mul ?_).continuousWithinAt
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp_of_eq
      (continuousAt_const.add continuousAt_id) rfl
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine ⟨?_, ?_⟩
  · refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha).mono'
      ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r ⟨hr0, _⟩
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r)
        (by linarith [Nat.cast_nonneg (α := ℝ) ℓ] : -(ℓ : ℝ) ≤ 0)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) h1
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith :
        (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ)) - (ℓ : ℝ) < -1) zero_lt_one).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have h1 : (1 + r) ^ (-(ℓ : ℝ)) ≤ r ^ (-(ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    calc r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ)) * (1 + r) ^ (-(ℓ : ℝ))
        ≤ r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ)) * r ^ (-(ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)
      _ = r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (k : ℝ) - (ℓ : ℝ)) := by
          rw [← Real.rpow_add hr0, ← sub_eq_add_neg]

private noncomputable def spacetimeFlipDivTwoPiCLE (d n : ℕ) :
    (𝔼[d] × 𝔼[n]) ≃L[ℝ] (𝔼[d] × 𝔼[n]) :=
  (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')))).prodCongr
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))

@[simp] private lemma spacetimeFlipDivTwoPiCLE_apply (d n : ℕ) (ξη : 𝔼[d] × 𝔼[n]) :
    spacetimeFlipDivTwoPiCLE d n ξη =
      ((-(2 * Real.pi)⁻¹) • ξη.1, (2 * Real.pi)⁻¹ • ξη.2) := rfl

private noncomputable def spacetimeToL2CLE (d n : ℕ) :
    WithLp 2 (𝔼[d] × 𝔼[n]) ≃L[ℝ] (𝔼[d] × 𝔼[n]) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ 𝔼[d] 𝔼[n]

private noncomputable def spacetimeFlipDivTwoPiFromL2CLE (d n : ℕ) :
    (𝔼[d] × 𝔼[n]) ≃L[ℝ] WithLp 2 (𝔼[d] × 𝔼[n]) :=
  (spacetimeFlipDivTwoPiCLE d n).trans (spacetimeToL2CLE d n).symm

/-- The spacetime inverse Fourier transform `ψ̌` as a continuous linear map
`𝓢(ℝ^d × ℝ^n, ℂ) →L[ℂ] 𝓢(ℝ^d × ℝ^n, ℂ)`. -/
noncomputable def spacetimeInvFourierSchwartz (d n : ℕ) :
    𝓢(𝔼[d] × 𝔼[n], ℂ) →L[ℂ] 𝓢(𝔼[d] × 𝔼[n], ℂ) :=
  ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeFlipDivTwoPiFromL2CLE d n)).comp
      ((SchwartzMap.fourierTransformCLM ℂ).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToL2CLE d n))))

/-- Pointwise evaluation `spacetimeInvFourierSchwartz d n ψ ξη = spacetimeInvFourier ψ ξη`. -/
@[simp, grind =] theorem spacetimeInvFourierSchwartz_apply {d n : ℕ}
    (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) (ξη : 𝔼[d] × 𝔼[n]) :
    spacetimeInvFourierSchwartz d n ψ ξη = spacetimeInvFourier ψ ξη := by
  rw [spacetimeInvFourierSchwartz, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, smul_eq_mul, SchwartzMap.fourier_coe,
    Real.fourier_eq', spacetimeInvFourier_def]
  congr 1
  let e := (spacetimeToL2CLE d n).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := WithLp.volume_preserving_ofLp 𝔼[d] 𝔼[n]
  rw [← hmp.integral_comp']
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [e]
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    spacetimeFlipDivTwoPiFromL2CLE, ContinuousLinearEquiv.trans_apply, WithLp.prod_inner_apply]
  have he1 : ((spacetimeToL2CLE d n).toHomeomorph.toMeasurableEquiv z).1 = z.ofLp.1 := rfl
  have he2 : ((spacetimeToL2CLE d n).toHomeomorph.toMeasurableEquiv z).2 = z.ofLp.2 := rfl
  have he : ((spacetimeToL2CLE d n).toHomeomorph.toMeasurableEquiv z) =
      (spacetimeToL2CLE d n) z := rfl
  have hw1 : ((spacetimeToL2CLE d n).symm (spacetimeFlipDivTwoPiCLE d n ξη)).ofLp.1 =
      (-(2 * Real.pi)⁻¹) • ξη.1 := rfl
  have hw2 : ((spacetimeToL2CLE d n).symm (spacetimeFlipDivTwoPiCLE d n ξη)).ofLp.2 =
      (2 * Real.pi)⁻¹ • ξη.2 := rfl
  rw [he1, he2, he, hw1, hw2, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm ξη.1 z.ofLp.1, real_inner_comm ξη.2 z.ofLp.2]
  have hinner : -2 * Real.pi * ((-(2 * Real.pi)⁻¹) * ⟪ξη.1, z.ofLp.1⟫_ℝ +
      (2 * Real.pi)⁻¹ * ⟪ξη.2, z.ofLp.2⟫_ℝ) =
      ⟪ξη.1, z.ofLp.1⟫_ℝ - ⟪ξη.2, z.ofLp.2⟫_ℝ := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hpi]; ring
  rw [hinner, smul_eq_mul]
  congr 2; push_cast; ring

/-- Self-adjointness of `spacetimeInvFourier` against Schwartz test functions. -/
theorem integral_spacetimeInvFourier_mul {d n : ℕ} (φ ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    ∫ ξη : 𝔼[d] × 𝔼[n], φ ξη * spacetimeInvFourierSchwartz d n ψ ξη =
      ∫ xy : 𝔼[d] × 𝔼[n], spacetimeInvFourier φ xy * ψ xy := by
  let L : 𝔼[d] × 𝔼[n] → 𝔼[d] × 𝔼[n] → ℂ := fun xy ξη ↦
    ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
      Complex.exp (Complex.I * ((⟪xy.1, ξη.1⟫_ℝ - ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ)) * φ ξη * ψ xy
  have hint : Integrable (Function.uncurry L) (volume.prod volume) := by
    have hφ_int : Integrable (fun ξη : 𝔼[d] × 𝔼[n] ↦ ‖φ ξη‖)
        ((volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n])) :=
      (φ.integrable (μ := (volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n]))).norm
    have hψ_int : Integrable (fun xy : 𝔼[d] × 𝔼[n] ↦ ‖ψ xy‖)
        ((volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n])) :=
      (ψ.integrable (μ := (volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n]))).norm
    rw [← Measure.volume_eq_prod] at hφ_int hψ_int
    refine ((hψ_int.mul_prod hφ_int).const_mul ((2 * Real.pi) ^ (d + n))⁻¹).mono' ?_ ?_
    · have hc : Continuous (fun p : (𝔼[d] × 𝔼[n]) × (𝔼[d] × 𝔼[n]) ↦
          ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
            Complex.exp (Complex.I * ((⟪p.1.1, p.2.1⟫_ℝ - ⟪p.1.2, p.2.2⟫_ℝ : ℝ) : ℂ))) := by
        fun_prop
      exact (hc.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable.comp_snd).mul
        ψ.continuous.aestronglyMeasurable.comp_fst
    · filter_upwards with ⟨xy, ξη⟩
      dsimp only [Function.uncurry, L]
      have hexp : Complex.I * ((⟪xy.1, ξη.1⟫_ℝ - ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ) =
          ((⟪xy.1, ξη.1⟫_ℝ - ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ) * Complex.I := by ring
      have hpi : ‖((2 * Real.pi : ℂ) ^ (d + n))⁻¹‖ = ((2 * Real.pi) ^ (d + n))⁻¹ := by
        rw [norm_inv, norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          Complex.norm_of_nonneg Real.two_pi_pos.le]
      rw [norm_mul, norm_mul, norm_mul, hpi, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      have : ((2 * Real.pi) ^ (d + n))⁻¹ * ‖φ ξη‖ * ‖ψ xy‖ =
          ((2 * Real.pi) ^ (d + n))⁻¹ * (‖ψ xy‖ * ‖φ ξη‖) := by ring
      exact this.le
  calc (∫ ξη : 𝔼[d] × 𝔼[n], φ ξη * spacetimeInvFourierSchwartz d n ψ ξη)
      = ∫ ξη : 𝔼[d] × 𝔼[n], ∫ xy : 𝔼[d] × 𝔼[n], L xy ξη := by
        refine integral_congr_ae (.of_forall fun ξη ↦ ?_)
        dsimp only
        rw [spacetimeInvFourierSchwartz_apply, spacetimeInvFourier_def,
          ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun xy ↦ ?_)
        dsimp only [L]
        rw [real_inner_comm ξη.1 xy.1, real_inner_comm ξη.2 xy.2]
        ring
    _ = ∫ xy : 𝔼[d] × 𝔼[n], ∫ ξη : 𝔼[d] × 𝔼[n], L xy ξη :=
        (integral_integral_swap hint).symm
    _ = ∫ xy : 𝔼[d] × 𝔼[n], spacetimeInvFourier φ xy * ψ xy := by
        refine integral_congr_ae (.of_forall fun xy ↦ ?_)
        dsimp only
        rw [spacetimeInvFourier_def, ← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun ξη ↦ ?_)
        dsimp only [L]
        rw [real_inner_comm ξη.1 xy.1, real_inner_comm ξη.2 xy.2]
        ring

/-- The ultrahyperbolic differential operator `(Δ_y - Δ_x)` as a continuous linear operator on
`𝓢(ℝ^d × ℝ^n, ℂ)`. -/
noncomputable def ultrahyperbolicSchwartzOp (d n : ℕ) :
    𝓢(𝔼[d] × 𝔼[n], ℂ) →L[ℂ] 𝓢(𝔼[d] × 𝔼[n], ℂ) :=
  (∑ j : Fin n,
      (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          ((0 : 𝔼[d]), EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) ∘L
        lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          ((0 : 𝔼[d]), EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)))) -
    (∑ i : Fin d,
      (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ), (0 : 𝔼[n])) ∘L
        lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ), (0 : 𝔼[n]))))

/-- Pointwise evaluation `ultrahyperbolicSchwartzOp d n ψ xy = ultrahyperbolicOp ψ xy`. -/
@[simp, grind =] theorem ultrahyperbolicSchwartzOp_apply {d n : ℕ}
    (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) (xy : 𝔼[d] × 𝔼[n]) :
    ultrahyperbolicSchwartzOp d n ψ xy = ultrahyperbolicOp ψ xy := by
  simp only [ultrahyperbolicSchwartzOp, sub_apply, sum_apply,
    ultrahyperbolicOp_schwartz_eq_lineDerivOp]
  rfl

private lemma compL2_lineDerivOp {d n : ℕ} (f : 𝓢(𝔼[d] × 𝔼[n], ℂ)) (v : 𝔼[d] × 𝔼[n]) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToL2CLE d n)
        (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ) v f) =
      lineDerivOpCLM ℂ 𝓢(WithLp 2 (𝔼[d] × 𝔼[n]), ℂ) ((spacetimeToL2CLE d n).symm v)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToL2CLE d n) f) := by
  ext z
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply, lineDeriv, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Inverse Fourier multiplier identity for the ultrahyperbolic operator on `𝓢(ℝ^d × ℝ^n, ℂ)`:
`((Δ_y - Δ_x) ψ)̌(ξ, η) = (‖ξ‖² - ‖η‖²) ψ̌(ξ, η)`. -/
theorem spacetimeInvFourierSchwartz_ultrahyperbolic {d n : ℕ}
    (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) (ξη : 𝔼[d] × 𝔼[n]) :
    spacetimeInvFourierSchwartz d n (ultrahyperbolicSchwartzOp d n ψ) ξη =
      (((‖ξη.1‖ ^ 2 - ‖ξη.2‖ ^ 2 : ℝ) : ℂ)) * spacetimeInvFourierSchwartz d n ψ ξη := by
  have hld_v : ∀ (v : 𝔼[d] × 𝔼[n]) (f : 𝓢(𝔼[d] × 𝔼[n], ℂ)),
      spacetimeInvFourierSchwartz d n (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ) v f) ξη =
        ((2 * Real.pi : ℂ) * Complex.I *
          ((-(2 * Real.pi)⁻¹ * ⟪v.1, ξη.1⟫_ℝ + (2 * Real.pi)⁻¹ * ⟪v.2, ξη.2⟫_ℝ : ℝ) : ℂ)) *
          spacetimeInvFourierSchwartz d n f ξη := by
    intro v f
    let w : WithLp 2 (𝔼[d] × 𝔼[n]) := spacetimeFlipDivTwoPiFromL2CLE d n ξη
    let vL2 : WithLp 2 (𝔼[d] × 𝔼[n]) := (spacetimeToL2CLE d n).symm v
    let fL2 : 𝓢(WithLp 2 (𝔼[d] × 𝔼[n]), ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeToL2CLE d n) f
    have hf_step := congrArg
      (fun g : 𝓢(WithLp 2 (𝔼[d] × 𝔼[n]), ℂ) ↦ ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * g w)
      (SchwartzMap.fourier_lineDerivOp_eq fL2 vL2)
    have hinner : ⟪w, vL2⟫_ℝ =
        -(2 * Real.pi)⁻¹ * ⟪v.1, ξη.1⟫_ℝ + (2 * Real.pi)⁻¹ * ⟪v.2, ξη.2⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      have hw1 : w.ofLp.1 = (-(2 * Real.pi)⁻¹) • ξη.1 := rfl
      have hw2 : w.ofLp.2 = (2 * Real.pi)⁻¹ • ξη.2 := rfl
      have hv1 : vL2.ofLp.1 = v.1 := rfl
      have hv2 : vL2.ofLp.2 = v.2 := rfl
      rw [hw1, hw2, hv1, hv2, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm ξη.1 v.1, real_inner_comm ξη.2 v.2]
    have hLHS : spacetimeInvFourierSchwartz d n (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ) v f) ξη =
        ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * (𝓕 (∂_{vL2} fL2)) w := by
      rw [spacetimeInvFourierSchwartz, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, compL2_lineDerivOp,
        lineDerivOpCLM_apply, SchwartzMap.fourierTransformCLM_apply]
      rfl
    have hRHS : ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
          (((2 * Real.pi : ℂ) * Complex.I) •
            (SchwartzMap.smulLeftCLM ℂ fun x : WithLp 2 (𝔼[d] × 𝔼[n]) ↦ ⟪x, vL2⟫_ℝ) (𝓕 fL2)) w =
        ((2 * Real.pi : ℂ) * Complex.I *
          ((-(2 * Real.pi)⁻¹ * ⟪v.1, ξη.1⟫_ℝ + (2 * Real.pi)⁻¹ * ⟪v.2, ξη.2⟫_ℝ : ℝ) : ℂ)) *
          spacetimeInvFourierSchwartz d n f ξη := by
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), hinner,
        spacetimeInvFourierSchwartz, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.fourierTransformCLM_apply, Complex.real_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [w, fL2]
      ring
    rw [hLHS, hf_step, hRHS]
  have hld_x : ∀ (i : Fin d) (f : 𝓢(𝔼[d] × 𝔼[n], ℂ)),
      spacetimeInvFourierSchwartz d n
        (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ), (0 : 𝔼[n])) f) ξη =
      (-Complex.I * (ξη.1 i : ℂ)) * spacetimeInvFourierSchwartz d n f ξη := fun i f ↦ by
    rw [hld_v, inner_zero_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    congr 1; push_cast; field_simp [hpi]; ring
  have hld_y : ∀ (j : Fin n) (f : 𝓢(𝔼[d] × 𝔼[n], ℂ)),
      spacetimeInvFourierSchwartz d n
        (lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
          ((0 : 𝔼[d]), EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) f) ξη =
      (Complex.I * (ξη.2 j : ℂ)) * spacetimeInvFourierSchwartz d n f ξη := fun j f ↦ by
    rw [hld_v, inner_zero_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    congr 1; push_cast; field_simp [hpi]; ring
  rw [ultrahyperbolicSchwartzOp, sub_apply, map_sub, sum_apply, sum_apply,
    map_sum, map_sum, sub_apply, sum_apply, sum_apply]
  have hsum_y : ∑ j : Fin n,
      (spacetimeInvFourierSchwartz d n
        ((lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
            ((0 : 𝔼[d]), EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) ∘L
          lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
            ((0 : 𝔼[d]), EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ))) ψ)) ξη =
      -(‖ξη.2‖ ^ 2 : ℝ) * spacetimeInvFourierSchwartz d n ψ ξη := by
    have hsq : ∑ j : Fin n, (ξη.2 j : ℂ) ^ 2 = ((‖ξη.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      push_cast; rfl
    calc ∑ j : Fin n, _
        = ∑ j : Fin n, ((Complex.I * (ξη.2 j : ℂ)) *
            ((Complex.I * (ξη.2 j : ℂ)) * spacetimeInvFourierSchwartz d n ψ ξη)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ContinuousLinearMap.comp_apply, hld_y, hld_y]
      _ = -(∑ j : Fin n, (ξη.2 j : ℂ) ^ 2) * spacetimeInvFourierSchwartz d n ψ ξη := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc Complex.I * (ξη.2 j : ℂ) * Complex.I * (ξη.2 j : ℂ)
              = (Complex.I ^ 2) * (ξη.2 j : ℂ) ^ 2 := by ring
            _ = -((ξη.2 j : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = -(‖ξη.2‖ ^ 2 : ℝ) * spacetimeInvFourierSchwartz d n ψ ξη := by rw [hsq]
  have hsum_x : ∑ i : Fin d,
      (spacetimeInvFourierSchwartz d n
        ((lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
            (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ), (0 : 𝔼[n])) ∘L
          lineDerivOpCLM ℂ 𝓢(𝔼[d] × 𝔼[n], ℂ)
            (EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ), (0 : 𝔼[n]))) ψ)) ξη =
      -(‖ξη.1‖ ^ 2 : ℝ) * spacetimeInvFourierSchwartz d n ψ ξη := by
    have hsq : ∑ i : Fin d, (ξη.1 i : ℂ) ^ 2 = ((‖ξη.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      push_cast; rfl
    calc ∑ i : Fin d, _
        = ∑ i : Fin d, ((-Complex.I * (ξη.1 i : ℂ)) *
            ((-Complex.I * (ξη.1 i : ℂ)) * spacetimeInvFourierSchwartz d n ψ ξη)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ContinuousLinearMap.comp_apply, hld_x, hld_x]
      _ = -(∑ i : Fin d, (ξη.1 i : ℂ) ^ 2) * spacetimeInvFourierSchwartz d n ψ ξη := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc -Complex.I * (ξη.1 i : ℂ) * -Complex.I * (ξη.1 i : ℂ)
              = (Complex.I ^ 2) * (ξη.1 i : ℂ) ^ 2 := by ring
            _ = -((ξη.1 i : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = -(‖ξη.1‖ ^ 2 : ℝ) * spacetimeInvFourierSchwartz d n ψ ξη := by rw [hsq]
  rw [hsum_y, hsum_x]; push_cast; ring

/-! ### Section 2: Tempered Distribution `coneTemperedDist` and `C^∞` Cone Solutions -/

private lemma norm_sphere_val_one {m : ℕ} (ζ : 𝕊[m]) : ‖(ζ : 𝔼[m])‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ζ.2

private lemma norm_prod_cone_eq {d n : ℕ} (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖ = r := by
  rw [Prod.norm_def, norm_smul, norm_smul, norm_sphere_val_one, norm_sphere_val_one, mul_one,
    Real.norm_of_nonneg hr, max_self]

private lemma coneFourierPairing_integrable_of_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    {C_bd : ℝ} (hC_bd : ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C_bd * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) *
        (1 + r) ^ (-(((d + n) / 2 + 2 : ℕ) : ℝ)))
    (φ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    let M : ℕ := (d + n) / 2 + 2
    let I₀ : ℝ := ∫ r in Set.Ioi (0 : ℝ),
      r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))
    Integrable (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
      A p.1.1 p.1.2 p.2.1 * φ (p.2.1 • (p.1.1 : 𝔼[d]), p.2.1 • (p.1.2 : 𝔼[n])))
      (((volume : Measure 𝔼[d]).toSphere.prod (volume : Measure 𝔼[n]).toSphere).prod
        (volume.comap Subtype.val)) ∧
    Continuous (fun p : 𝕊[d] × 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A p.1 p.2 r * φ (r • (p.1 : 𝔼[d]), r • (p.2 : 𝔼[n]))) ∧
    (∀ ζ : 𝕊[d], Continuous (fun σ : 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))) ∧
    (∀ ζ σ, IntegrableOn (fun r : ℝ ↦ A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
      (Set.Ioi 0) volume) ∧
    (∀ ζ : 𝕊[d], Integrable (fun σ : 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
      (volume : Measure 𝔼[n]).toSphere) ∧
    Integrable (fun ζ : 𝕊[d] ↦ ∫ σ : 𝕊[n],
      (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
        ∂(volume : Measure 𝔼[n]).toSphere) (volume : Measure 𝔼[d]).toSphere ∧
    ‖coneFourierPairing A φ‖ ≤
      (volume : Measure 𝔼[d]).toSphere.real Set.univ *
        (volume : Measure 𝔼[n]).toSphere.real Set.univ *
        (max C_bd 0 * I₀) * SchwartzMap.seminorm ℂ 0 0 φ := by
  intro M I₀
  let μd : Measure 𝕊[d] := (volume : Measure 𝔼[d]).toSphere
  let μn : Measure 𝕊[n] := (volume : Measure 𝔼[n]).toSphere
  have hlt : (((d + n : ℕ) : ℝ) / 2 - 1 + ε + (0 : ℕ)) < (M : ℝ) := by
    have hdiv : (((d + n : ℕ) : ℝ) / 2) ≤ ((d + n) / 2 : ℕ) + 1 := by
      have : (d + n : ℕ) ≤ 2 * ((d + n) / 2) + 1 := by omega
      have hcast : ((d + n : ℕ) : ℝ) ≤ 2 * (((d + n) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hMcast : (M : ℝ) = (((d + n) / 2 : ℕ) : ℝ) + 2 := by
      dsimp only [M]; rw [Nat.cast_add]; norm_num
    have hzero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    linarith [hε2]
  have hint_dom : IntegrableOn
      (fun r : ℝ ↦ r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)))
      (Set.Ioi 0) volume := by
    simpa using integrableOn_cone_rpow_Ioi hd hn hε 0 M hlt
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (by linarith) _)
  let bound : ℝ → ℝ := fun r ↦
    (max C_bd 0 * SchwartzMap.seminorm ℂ 0 0 φ) *
      (r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume := hint_dom.const_mul _
  have hcont_joint : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
      A p.1.1 p.1.2 p.2.1 * φ (p.2.1 • (p.1.1 : 𝔼[d]), p.2.1 • (p.1.2 : 𝔼[n]))) := by
    have hcA : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ A p.1.1 p.1.2 p.2.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hA_joint).comp
        (Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨mem_univ _, p.2.2⟩)
    have hcφ : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        φ (p.2.1 • (p.1.1 : 𝔼[d]), p.2.1 • (p.1.2 : 𝔼[n]))) :=
      φ.continuous.comp
        (((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact hcA.mul hcφ
  have hdom_sub : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ bound r.1)
      (volume.comap Subtype.val) := by
    have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    change Integrable (bound ∘ Subtype.val) (volume.comap Subtype.val)
    rw [← hemb.integrable_map_iff, hemb.map_comap, Subtype.range_coe_subtype]
    exact hbound_int
  have hprod_int : Integrable (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
      A p.1.1 p.1.2 p.2.1 * φ (p.2.1 • (p.1.1 : 𝔼[d]), p.2.1 • (p.1.2 : 𝔼[n])))
      ((μd.prod μn).prod (volume.comap Subtype.val)) := by
    have hdom_prod : Integrable (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ bound p.2.1)
        ((μd.prod μn).prod (volume.comap Subtype.val)) :=
      (integrable_const (1 : ℝ) (μ := μd.prod μn)).mul_prod hdom_sub |>.congr
        (.of_forall fun _ ↦ by dsimp only; ring)
    refine hdom_prod.mono' hcont_joint.aestronglyMeasurable
      (.of_forall fun ⟨⟨ζ, σ⟩, r, (hr : 0 < r)⟩ ↦ ?_)
    rw [norm_mul]
    have hA_le : ‖A ζ σ r‖ ≤
        max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)) :=
      (hC_bd ζ σ r hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg (by linarith) _))
    calc ‖A ζ σ r‖ * ‖φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖
        ≤ (max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))) *
            SchwartzMap.seminorm ℂ 0 0 φ :=
          mul_le_mul hA_le (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (le_max_right C_bd 0) (Real.rpow_nonneg hr.le _))
              (Real.rpow_nonneg (by linarith) _))
      _ = bound r := by dsimp only [bound]; ring
  have hint_slice_r : ∀ ζ σ, IntegrableOn
      (fun r : ℝ ↦ A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) (Set.Ioi 0) volume := by
    intro ζ σ
    have hc : Continuous (fun r : Set.Ioi (0 : ℝ) ↦
        A ζ σ r.1 * φ (r.1 • (ζ : 𝔼[d]), r.1 • (σ : 𝔼[n]))) :=
      hcont_joint.comp ((continuous_const (y := (ζ, σ))).prodMk continuous_id)
    have hm : AEStronglyMeasurable
        (fun r : ℝ ↦ A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
        (volume.restrict (Set.Ioi 0)) := by
      have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ioi
      have hrng : Set.range (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) = Set.Ioi 0 :=
        Subtype.range_coe_subtype
      rw [← hrng, ← hemb.map_comap]
      exact hemb.aestronglyMeasurable_map_iff.mpr hc.aestronglyMeasurable
    refine hbound_int.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_mul]
    have hA_le : ‖A ζ σ r‖ ≤
        max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)) :=
      (hC_bd ζ σ r hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg (by linarith) _))
    calc ‖A ζ σ r‖ * ‖φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖
        ≤ (max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))) *
            SchwartzMap.seminorm ℂ 0 0 φ :=
          mul_le_mul hA_le (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (le_max_right C_bd 0) (Real.rpow_nonneg hr.le _))
              (Real.rpow_nonneg (by linarith) _))
      _ = bound r := by dsimp only [bound]; ring
  have hcont_p : Continuous (fun p : 𝕊[d] × 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A p.1 p.2 r * φ (r • (p.1 : 𝔼[d]), r • (p.2 : 𝔼[n]))) := by
    refine continuous_of_dominated (μ := volume.restrict (Set.Ioi 0)) (bound := bound)
      (fun p ↦ (hint_slice_r p.1 p.2).1) ?_ hbound_int ?_
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [norm_mul]
      have hA_le : ‖A p.1 p.2 r‖ ≤
          max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)) :=
        (hC_bd p.1 p.2 r hr).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg (by linarith) _))
      calc ‖A p.1 p.2 r‖ * ‖φ (r • (p.1 : 𝔼[d]), r • (p.2 : 𝔼[n]))‖
          ≤ (max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))) *
              SchwartzMap.seminorm ℂ 0 0 φ :=
            mul_le_mul hA_le (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (le_max_right C_bd 0) (Real.rpow_nonneg hr.le _))
                (Real.rpow_nonneg (by linarith) _))
        _ = bound r := by dsimp only [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact hcont_joint.comp
        (continuous_id.prodMk (continuous_const (y := (⟨r, hr⟩ : Set.Ioi (0 : ℝ)))))
  have hcont_σ : ∀ ζ : 𝕊[d], Continuous (fun σ : 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) := fun ζ ↦
    hcont_p.comp (continuous_const.prodMk continuous_id)
  have hint_σ : ∀ ζ : 𝕊[d], Integrable (fun σ : 𝕊[n] ↦
      ∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) μn :=
    fun ζ ↦ (hcont_σ ζ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_ζ : Integrable (fun ζ : 𝕊[d] ↦ ∫ σ : 𝕊[n],
      (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) ∂μn) μd := by
    have hcont_ζ : Continuous (fun ζ : 𝕊[d] ↦ ∫ σ : 𝕊[n],
        (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) ∂μn) := by
      refine continuous_of_dominated (μ := μn)
        (bound := fun _ ↦ max C_bd 0 * I₀ * SchwartzMap.seminorm ℂ 0 0 φ)
        (fun ζ ↦ (hint_σ ζ).1) ?_ (integrable_const _) ?_
      · intro ζ; filter_upwards with σ
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : (∫ r in Set.Ioi (0 : ℝ),
            ‖A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖) ≤
            ∫ r in Set.Ioi (0 : ℝ), bound r := by
          refine setIntegral_mono_on (hint_slice_r ζ σ).norm hbound_int measurableSet_Ioi
            fun r (hr : 0 < r) ↦ ?_
          rw [norm_mul]
          have hA_le : ‖A ζ σ r‖ ≤
              max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)) :=
            (hC_bd ζ σ r hr).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (Real.rpow_nonneg hr.le _))
              (Real.rpow_nonneg (by linarith) _))
          calc ‖A ζ σ r‖ * ‖φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖
              ≤ (max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))) *
                  SchwartzMap.seminorm ℂ 0 0 φ :=
                mul_le_mul hA_le (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (le_max_right C_bd 0) (Real.rpow_nonneg hr.le _))
                    (Real.rpow_nonneg (by linarith) _))
            _ = bound r := by dsimp only [bound]; ring
        refine hle.trans_eq ?_
        dsimp only [bound]; rw [integral_const_mul]; dsimp only [I₀]; ring
      · filter_upwards with σ
        exact hcont_p.comp (continuous_id.prodMk continuous_const)
    exact hcont_ζ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm_bd : ‖coneFourierPairing A φ‖ ≤
      μd.real Set.univ * μn.real Set.univ * (max C_bd 0 * I₀) * SchwartzMap.seminorm ℂ 0 0 φ := by
    rw [coneFourierPairing_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hinner_bd : ∀ ζ : 𝕊[d],
        ‖∫ σ : 𝕊[n], (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))) ∂μn‖ ≤
          μn.real Set.univ * (max C_bd 0 * I₀ * SchwartzMap.seminorm ℂ 0 0 φ) := fun ζ ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ σ : 𝕊[n],
          ‖∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖ ≤
            max C_bd 0 * I₀ * SchwartzMap.seminorm ℂ 0 0 φ := fun σ ↦ by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : (∫ r in Set.Ioi (0 : ℝ),
            ‖A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖) ≤
            ∫ r in Set.Ioi (0 : ℝ), bound r := by
          refine setIntegral_mono_on (hint_slice_r ζ σ).norm hbound_int measurableSet_Ioi
            fun r (hr : 0 < r) ↦ ?_
          rw [norm_mul]
          have hA_le : ‖A ζ σ r‖ ≤
              max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)) :=
            (hC_bd ζ σ r hr).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) (Real.rpow_nonneg hr.le _))
              (Real.rpow_nonneg (by linarith) _))
          calc ‖A ζ σ r‖ * ‖φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))‖
              ≤ (max C_bd 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))) *
                  SchwartzMap.seminorm ℂ 0 0 φ :=
                mul_le_mul hA_le (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (le_max_right C_bd 0) (Real.rpow_nonneg hr.le _))
                    (Real.rpow_nonneg (by linarith) _))
            _ = bound r := by dsimp only [bound]; ring
        refine hle.trans_eq ?_
        dsimp only [bound]; rw [integral_const_mul]; dsimp only [I₀]; ring
      refine (integral_mono (hint_σ ζ).norm (integrable_const _) hpt).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm]
    refine (integral_mono hint_ζ.norm (integrable_const _) hinner_bd).trans_eq ?_
    rw [integral_const, smul_eq_mul]; ring
  exact ⟨hprod_int, hcont_p, hcont_σ, hint_slice_r, hint_σ, hint_ζ, hnorm_bd⟩

/-- The tempered distribution `û ∈ 𝓢'(ℝ^d × ℝ^n, ℂ)` defined by `coneFourierPairing A`. -/
@[expose] noncomputable def coneTemperedDist {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) :
    𝓢'(𝔼[d] × 𝔼[n], ℂ) :=
  SchwartzMap.mkCLMtoNormedSpace (coneFourierPairing A)
    (fun φ₁ φ₂ ↦ by
      have hC_bd := Classical.choose_spec (hA_bound ((d + n) / 2 + 2))
      obtain ⟨_, _, _, hint_r₁, hint_σ₁, hint_ζ₁, _⟩ :=
        coneFourierPairing_integrable_of_bound hd hn hε hε2 hA_joint hC_bd φ₁
      obtain ⟨_, _, _, hint_r₂, hint_σ₂, hint_ζ₂, _⟩ :=
        coneFourierPairing_integrable_of_bound hd hn hε hε2 hA_joint hC_bd φ₂
      simp only [coneFourierPairing_def]
      rw [← integral_add hint_ζ₁ hint_ζ₂]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [← integral_add (hint_σ₁ ζ) (hint_σ₂ ζ)]
      refine integral_congr_ae (.of_forall fun σ ↦ ?_)
      dsimp only
      rw [← integral_add (hint_r₁ ζ σ) (hint_r₂ ζ σ)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp [mul_add])
    (fun c φ ↦ by
      simp only [coneFourierPairing_def, smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp [mul_left_comm])
    (by
      let M : ℕ := (d + n) / 2 + 2
      let C_bd := Classical.choose (hA_bound M)
      have hC_bd := Classical.choose_spec (hA_bound M)
      let I₀ : ℝ := ∫ r in Set.Ioi (0 : ℝ),
        r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ))
      have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) ↦
        mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (by linarith) _)
      let μd : Measure 𝕊[d] := (volume : Measure 𝔼[d]).toSphere
      let μn : Measure 𝕊[n] := (volume : Measure 𝔼[n]).toSphere
      let C_tot : ℝ := μd.real Set.univ * μn.real Set.univ * (max C_bd 0 * I₀)
      refine ⟨{(0, 0)}, C_tot, by positivity, fun φ ↦ ?_⟩
      obtain ⟨_, _, _, _, _, _, hbd⟩ :=
        coneFourierPairing_integrable_of_bound hd hn hε hε2 hA_joint hC_bd φ
      rw [Finset.sup_singleton]
      exact hbd)

/-- Pointwise evaluation `coneTemperedDist ... φ = coneFourierPairing A φ`. -/
@[simp, grind =] theorem coneTemperedDist_apply {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (φ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    coneTemperedDist hd hn hε hε2 hA_joint hA_bound φ = coneFourierPairing A φ := rfl

/-- Distributional ultrahyperbolic equation `⟨û, ((Δ_y - Δ_x) ψ)̌⟩ = 0` from cone support
`‖r ζ‖² - ‖r σ‖² = 0`. -/
theorem coneFourierPairing_spacetimeInvFourierSchwartz_ultrahyperbolic {d n : ℕ}
    (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    coneFourierPairing A
      (spacetimeInvFourierSchwartz d n (ultrahyperbolicSchwartzOp d n ψ)) = 0 := by
  rw [coneFourierPairing_def]
  have hzero : ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ),
      A ζ σ r *
          spacetimeInvFourierSchwartz d n (ultrahyperbolicSchwartzOp d n ψ)
            (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])) = 0 := by
    intro ζ σ r
    rw [spacetimeInvFourierSchwartz_ultrahyperbolic]
    have hnorm : ‖(r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])).1‖ ^ 2 -
        ‖(r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])).2‖ ^ 2 = 0 := by
      dsimp only
      rw [norm_smul, norm_smul, norm_sphere_val_one, norm_sphere_val_one, mul_one, sub_self]
    simp [hnorm]
  simp_rw [hzero, integral_zero]

private lemma hasFDerivAt_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (z : E) :
    HasFDerivAt (fun w ↦ Complex.exp (L w)) (Complex.exp (L z) • L) z := by
  have he := ((Complex.hasDerivAt_exp (L z)).hasFDerivAt.restrictScalars ℝ).comp z L.hasFDerivAt
  refine he.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

private lemma iteratedFDeriv_exp_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (k : ℕ) (z : E) (vs : Fin k → E) :
    iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w)) z vs =
      Complex.exp (L z) * ∏ i : Fin k, L (vs i) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun w ↦ Complex.exp (L w))) z :=
      (Complex.contDiff_exp.comp L.contDiff).differentiable_iteratedFDeriv
        (WithTop.natCast_lt_top k) z
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hcongr : (fun w ↦ iteratedFDeriv ℝ k (fun w' ↦ Complex.exp (L w')) w (Fin.tail vs)) =
        fun w ↦ Complex.exp (L w) * ∏ i : Fin k, L (Fin.tail vs i) :=
      funext fun w ↦ ih w (Fin.tail vs)
    rw [hcongr]
    have hd : HasFDerivAt
        (fun w ↦ Complex.exp (L w) * ∏ i : Fin k, L (Fin.tail vs i))
        ((∏ i : Fin k, L (Fin.tail vs i)) • (Complex.exp (L z) • L)) z :=
      ((hasFDerivAt_exp_clm L z).mul_const _).congr_fderiv (by
        ext u; simp [mul_comm])
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
    ring

/-- Smoothness `C^∞` and Fubini representation `⟨û, ψ̌⟩ = ∫ u ψ` for `u = coneSolution A`. -/
theorem contDiff_coneSolution_and_fubini {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) :
    ContDiff ℝ ∞ (coneSolution A) ∧
      (∀ xy : 𝔼[d] × 𝔼[n],
        ultrahyperbolicOp (coneSolution A) xy = 0) ∧
      ∀ ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ),
        coneFourierPairing A (spacetimeInvFourierSchwartz d n ψ) =
          ∫ xy : 𝔼[d] × 𝔼[n], coneSolution A xy * ψ xy := by
  let μd : Measure 𝕊[d] := (volume : Measure 𝔼[d]).toSphere
  let μn : Measure 𝕊[n] := (volume : Measure 𝔼[n]).toSphere
  let μp : Measure ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) :=
    (μd.prod μn).prod (volume.comap Subtype.val)
  let Φ : (𝔼[d] × 𝔼[n]) → ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) → ℂ := fun xy p ↦
    ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
      Complex.exp (Complex.I * (p.2.1 : ℂ) *
        ((⟪xy.1, (p.1.1 : 𝔼[d])⟫_ℝ - ⟪xy.2, (p.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
      A p.1.1 p.1.2 p.2.1
  let cNorm : ℝ := ((2 * Real.pi) ^ (d + n))⁻¹
  have hcNorm_eq : ‖((2 * Real.pi : ℂ) ^ (d + n))⁻¹‖ = cNorm := by
    rw [norm_inv, norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg Real.two_pi_pos.le]
  have hmom_bound : ∀ m : ℕ, ∃ B_m : ℝ, 0 ≤ B_m ∧
      Integrable (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖)) μp ∧
      (∀ p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ),
        cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖) ≤ B_m *
          (p.2.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) *
            (1 + p.2.1) ^ (-((((d + n) / 2 + m + 2) : ℕ) : ℝ)))) := by
    intro m
    let M : ℕ := (d + n) / 2 + m + 2
    obtain ⟨C, hC⟩ := hA_bound M
    have hlt : (((d + n : ℕ) : ℝ) / 2 - 1 + ε + (m : ℝ)) < (M : ℝ) := by
      have hdiv : (((d + n : ℕ) : ℝ) / 2) ≤ ((d + n) / 2 : ℕ) + 1 := by
        have : (d + n : ℕ) ≤ 2 * ((d + n) / 2) + 1 := by omega
        have hcast : ((d + n : ℕ) : ℝ) ≤ 2 * (((d + n) / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast this
        linarith
      have hMcast : (M : ℝ) = (((d + n) / 2 : ℕ) : ℝ) + (m : ℝ) + 2 := by
        dsimp only [M]; rw [Nat.cast_add, Nat.cast_add]; norm_num
      linarith
    have hint_r : IntegrableOn
        (fun r : ℝ ↦ r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) * (1 + r) ^ (-(M : ℝ)))
        (Set.Ioi 0) volume := integrableOn_cone_rpow_Ioi hd hn hε m M hlt
    let B_m : ℝ := cNorm * 2 ^ m * max C 0
    have hB_nn : 0 ≤ B_m := by positivity
    have hdom_sub : Integrable (fun r : Set.Ioi (0 : ℝ) ↦
        B_m * (r.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) * (1 + r.1) ^ (-(M : ℝ))))
        (volume.comap Subtype.val) := by
      let g_r : ℝ → ℝ := fun r ↦
        B_m * (r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) * (1 + r) ^ (-(M : ℝ)))
      change Integrable (g_r ∘ Subtype.val) (volume.comap Subtype.val)
      have hemb : MeasurableEmbedding (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ioi
      rw [← hemb.integrable_map_iff, hemb.map_comap, Subtype.range_coe_subtype]
      exact hint_r.const_mul B_m
    have hdom_prod : Integrable (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        B_m * (p.2.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) * (1 + p.2.1) ^ (-(M : ℝ))))
        μp :=
      (integrable_const (1 : ℝ) (μ := μd.prod μn)).mul_prod hdom_sub |>.congr
        (.of_forall fun _ ↦ by dsimp only; ring)
    have hc_A : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖)) := by
      have hcA : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ A p.1.1 p.1.2 p.2.1) :=
        (continuousOn_iff_continuous_domRestrict.mp hA_joint).comp
          (Continuous.subtype_mk
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
            fun p ↦ ⟨mem_univ _, p.2.2⟩)
      exact continuous_const.mul
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).pow m).mul
          hcA.norm)
    have hle : ∀ p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ),
        cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖) ≤
          B_m * (p.2.1 ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) *
            (1 + p.2.1) ^ (-(M : ℝ))) := fun ⟨⟨ζ, σ⟩, r, (hr : 0 < r)⟩ ↦ by
      have hA_le := (hC ζ σ r hr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg (by linarith) _))
      calc cNorm * ((2 * r) ^ m * ‖A ζ σ r‖)
          ≤ cNorm * ((2 ^ m * r ^ (m : ℝ)) *
              (max C 0 * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(M : ℝ)))) := by
            rw [mul_pow, Real.rpow_natCast]
            gcongr
        _ = B_m * ((r ^ (m : ℝ) * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε)) *
              (1 + r) ^ (-(M : ℝ))) := by dsimp only [B_m]; ring
        _ = B_m * (r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε + (m : ℝ)) * (1 + r) ^ (-(M : ℝ))) := by
            rw [← Real.rpow_add hr]; congr 2; ring
    refine ⟨B_m, hB_nn, ?_, hle⟩
    refine hdom_prod.mono' hc_A.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two p.2.2.le) _) (norm_nonneg _)))]
    exact hle p
  let p_ser : ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) → (𝔼[d] × 𝔼[n]) →
      FormalMultilinearSeries ℝ (𝔼[d] × 𝔼[n]) ℂ := fun p xy m ↦
    iteratedFDeriv ℝ m (fun xy' : 𝔼[d] × 𝔼[n] ↦ Φ xy' p) xy
  let L_phase : (𝕊[d] × 𝕊[n]) → (𝔼[d] × 𝔼[n]) →L[ℝ] ℂ := fun ⟨ζ, σ⟩ ↦
    ((Complex.I : ℂ) • Complex.ofRealCLM) ∘L
      (((innerSL ℝ (ζ : 𝔼[d])).comp (ContinuousLinearMap.fst ℝ 𝔼[d] 𝔼[n])) -
       ((innerSL ℝ (σ : 𝔼[n])).comp (ContinuousLinearMap.snd ℝ 𝔼[d] 𝔼[n])))
  have hL_norm : ∀ ζ σ, ‖L_phase (ζ, σ)‖ ≤ 2 := fun ζ σ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun ⟨u, v⟩ ↦ ?_
    dsimp only [L_phase]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hu : |⟪(ζ : 𝔼[d]), u⟫_ℝ| ≤ ‖(ζ : 𝔼[d])‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have hv : |⟪(σ : 𝔼[n]), v⟫_ℝ| ≤ ‖(σ : 𝔼[n])‖ * ‖v‖ := abs_real_inner_le_norm _ _
    rw [norm_sphere_val_one, one_mul] at hu hv
    calc |⟪(ζ : 𝔼[d]), u⟫_ℝ - ⟪(σ : 𝔼[n]), v⟫_ℝ|
        ≤ |⟪(ζ : 𝔼[d]), u⟫_ℝ| + |⟪(σ : 𝔼[n]), v⟫_ℝ| := abs_sub _ _
      _ ≤ ‖u‖ + ‖v‖ := add_le_add hu hv
      _ ≤ ‖(u, v)‖ + ‖(u, v)‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * ‖(u, v)‖ := by ring
  have hΦ_eq_exp : ∀ p xy, Φ xy p =
      (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) *
        Complex.exp ((p.2.1 : ℝ) • L_phase p.1 xy) := fun ⟨⟨ζ, σ⟩, r, _⟩ ⟨x, y⟩ ↦ by
    dsimp only [Φ, L_phase]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
    have h1 : ⟪x, (ζ : 𝔼[d])⟫_ℝ = ⟪(ζ : 𝔼[d]), x⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪y, (σ : 𝔼[n])⟫_ℝ = ⟪(σ : 𝔼[n]), y⟫_ℝ := real_inner_comm _ _
    rw [Complex.real_smul, h1, h2]
    have hexp : Complex.I * (r : ℂ) * ((⟪(ζ : 𝔼[d]), x⟫_ℝ - ⟪(σ : 𝔼[n]), y⟫_ℝ : ℝ) : ℂ) =
        (r : ℂ) * (Complex.I * ((⟪(ζ : 𝔼[d]), x⟫_ℝ - ⟪(σ : 𝔼[n]), y⟫_ℝ : ℝ) : ℂ)) := by ring
    rw [hexp]; ring
  have hΦ_smooth : ∀ p, ContDiff ℝ ∞ (fun xy : 𝔼[d] × 𝔼[n] ↦ Φ xy p) := fun p ↦ by
    have hfun : (fun xy : 𝔼[d] × 𝔼[n] ↦ Φ xy p) = fun xy ↦
        (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) *
          Complex.exp ((p.2.1 : ℝ) • L_phase p.1 xy) := funext (hΦ_eq_exp p)
    rw [hfun]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((ContinuousLinearMap.contDiff _).const_smul (p.2.1 : ℝ)))
  have hp_norm : ∀ (p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) (xy : 𝔼[d] × 𝔼[n]) (m : ℕ),
      ‖p_ser p xy m‖ ≤ cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖) := by
    intro p xy m
    dsimp only [p_ser]
    let g_exp : 𝔼[d] × 𝔼[n] → ℂ := fun xy' ↦
      Complex.exp (((p.2.1 : ℝ) • L_phase p.1) xy')
    have hfun : (fun xy' : 𝔼[d] × 𝔼[n] ↦ Φ xy' p) =
        (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) • g_exp := by
      funext xy'; rw [hΦ_eq_exp p, Pi.smul_apply, smul_eq_mul]; rfl
    have hg_norm : ‖g_exp xy‖ = 1 := by
      dsimp only [g_exp, L_phase]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
      rw [Complex.real_smul,
        show (p.2.1 : ℂ) * (Complex.I * ((⟪(p.1.1 : 𝔼[d]), xy.1⟫_ℝ -
          ⟪(p.1.2 : 𝔼[n]), xy.2⟫_ℝ : ℝ) : ℂ)) =
          ((p.2.1 * (⟪(p.1.1 : 𝔼[d]), xy.1⟫_ℝ -
            ⟪(p.1.2 : 𝔼[n]), xy.2⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hfun]
    have hg_smooth : ContDiff ℝ m g_exp :=
      (Complex.contDiff_exp.comp ((p.2.1 : ℝ) • L_phase p.1).contDiff).of_le (mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply hg_smooth.contDiffAt]
    have h_bnd_nn : 0 ≤ cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖) :=
      mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg (mul_nonneg zero_le_two p.2.2.le) _) (norm_nonneg _))
    refine ContinuousMultilinearMap.opNorm_le_bound h_bnd_nn fun vs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rw [iteratedFDeriv_exp_clm_apply ((p.2.1 : ℝ) • L_phase p.1) m xy vs]
    have hg_norm_exp : ‖Complex.exp (((p.2.1 : ℝ) • L_phase p.1) xy)‖ = 1 := hg_norm
    rw [norm_mul, norm_mul, norm_mul, hcNorm_eq, hg_norm_exp, one_mul, norm_prod]
    have hprod_le : (∏ i : Fin m, ‖((p.2.1 : ℝ) • L_phase p.1) (vs i)‖) ≤
        (2 * p.2.1) ^ m * ∏ i : Fin m, ‖vs i‖ := by
      calc (∏ i : Fin m, ‖((p.2.1 : ℝ) • L_phase p.1) (vs i)‖)
          ≤ ∏ i : Fin m, (p.2.1 * 2) * ‖vs i‖ := by
            gcongr with i
            rw [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg p.2.2.le, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((L_phase p.1).le_opNorm (vs i) |>.trans
                (mul_le_mul_of_nonneg_right (hL_norm p.1.1 p.1.2) (norm_nonneg _))) p.2.2.le
        _ = (2 * p.2.1) ^ m * ∏ i : Fin m, ‖vs i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring_nf
    calc cNorm * ‖A p.1.1 p.1.2 p.2.1‖ * ∏ i : Fin m, ‖((p.2.1 : ℝ) • L_phase p.1) (vs i)‖
        ≤ cNorm * ‖A p.1.1 p.1.2 p.2.1‖ * ((2 * p.2.1) ^ m * ∏ i : Fin m, ‖vs i‖) := by
          gcongr
      _ = cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖) * ∏ i : Fin m, ‖vs i‖ := by ring
  have hΦ_cont_xy : ∀ xy : 𝔼[d] × 𝔼[n],
      Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ Φ xy p) := fun xy ↦ by
    have hcA : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ A p.1.1 p.1.2 p.2.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hA_joint).comp
        (Continuous.subtype_mk (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨mem_univ _, p.2.2⟩)
    have hce : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        Complex.exp (Complex.I * (p.2.1 : ℂ) *
          ((⟪xy.1, (p.1.1 : 𝔼[d])⟫_ℝ - ⟪xy.2, (p.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ))) := by
      refine Complex.continuous_exp.comp ?_
      have h1 : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
          Complex.I * (p.2.1 : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp continuous_snd))
      have h2 : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
          ((⟪xy.1, (p.1.1 : 𝔼[d])⟫_ℝ - ⟪xy.2, (p.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((continuous_const.inner (continuous_subtype_val.comp
              (continuous_fst.comp continuous_fst))).sub
            (continuous_const.inner (continuous_subtype_val.comp
              (continuous_snd.comp continuous_fst)))))
      exact h1.mul h2
    exact (continuous_const.mul hce).mul hcA
  have hΦ_int : ∀ xy : 𝔼[d] × 𝔼[n], Integrable (fun p ↦ Φ xy p) μp := fun xy ↦ by
    obtain ⟨_, _, hm0, _⟩ := hmom_bound 0
    refine hm0.mono' (hΦ_cont_xy xy).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have h0 := hp_norm p xy 0
    dsimp only [p_ser] at h0
    rw [norm_iteratedFDeriv_zero] at h0
    simpa using h0
  have hcone_eq : ∀ xy : 𝔼[d] × 𝔼[n],
      coneSolution A xy = ∫ p, Φ xy p ∂μp := fun xy ↦ by
    have hΦ_swap_r : (∫ p, Φ xy p ∂μp) =
        ∫ r : Set.Ioi (0 : ℝ),
          (∫ a : 𝕊[d] × 𝕊[n], Φ xy (a, r) ∂(μd.prod μn)) ∂(volume.comap Subtype.val) :=
      integral_prod_symm (Φ xy) (hΦ_int xy)
    have hΦ_a_int : ∀ r : Set.Ioi (0 : ℝ),
        Integrable (fun a : 𝕊[d] × 𝕊[n] ↦ Φ xy (a, r)) (μd.prod μn) := fun r ↦
      ((hΦ_cont_xy xy).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [coneSolution_def, ← integral_subtype_comap measurableSet_Ioi,
      hΦ_swap_r, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    change ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
        ∫ ζ : 𝕊[d], ∫ σ : 𝕊[n],
          Complex.exp (Complex.I * (r.1 : ℂ) *
            ((⟪xy.1, (ζ : 𝔼[d])⟫_ℝ - ⟪xy.2, (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) * A ζ σ r.1 ∂μn ∂μd =
      ∫ a : 𝕊[d] × 𝕊[n], Φ xy (a, r) ∂(μd.prod μn)
    rw [integral_prod (fun a ↦ Φ xy (a, r)) (hΦ_a_int r), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    dsimp only [Φ]
    ring
  have hp_meas : ∀ (xy : 𝔼[d] × 𝔼[n]) (m : ℕ),
      AEStronglyMeasurable (fun p ↦ p_ser p xy m) μp := by
    intro xy m
    let g_exp_p : ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) → (𝔼[d] × 𝔼[n]) → ℂ := fun p xy' ↦
      Complex.exp (((p.2.1 : ℝ) • L_phase p.1) xy')
    have hc_A_fac : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) * g_exp_p p xy) := by
      refine (hΦ_cont_xy xy).congr fun ⟨⟨ζ, σ⟩, r, _⟩ ↦ ?_
      dsimp only [Φ, g_exp_p, L_phase]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
      rw [Complex.real_smul]
      have hexp' : Complex.I * (r : ℂ) *
          ((⟪xy.1, (ζ : 𝔼[d])⟫_ℝ - ⟪xy.2, (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) =
          (r : ℂ) * (Complex.I * ((⟪(ζ : 𝔼[d]), xy.1⟫_ℝ - ⟪(σ : 𝔼[n]), xy.2⟫_ℝ : ℝ) : ℂ)) := by
        rw [real_inner_comm xy.1 (ζ : 𝔼[d]), real_inner_comm xy.2 (σ : 𝔼[n])]; ring
      rw [hexp']; ring
    have hc_L : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        ((p.2.1 : ℝ) • L_phase p.1 : (𝔼[d] × 𝔼[n]) →L[ℝ] ℂ)) := by
      refine Continuous.smul (continuous_subtype_val.comp continuous_snd) ?_
      let L_b1 : 𝔼[d] →L[ℝ] ((𝔼[d] × 𝔼[n]) →L[ℝ] ℂ) :=
        (ContinuousLinearMap.compL ℝ (𝔼[d] × 𝔼[n]) ℝ ℂ ((Complex.I : ℂ) • Complex.ofRealCLM)) ∘L
          ((ContinuousLinearMap.compL ℝ (𝔼[d] × 𝔼[n]) 𝔼[d] ℝ).flip
            (ContinuousLinearMap.fst ℝ 𝔼[d] 𝔼[n]) ∘L (innerSL ℝ (E := 𝔼[d])))
      let L_b2 : 𝔼[n] →L[ℝ] ((𝔼[d] × 𝔼[n]) →L[ℝ] ℂ) :=
        (ContinuousLinearMap.compL ℝ (𝔼[d] × 𝔼[n]) ℝ ℂ ((Complex.I : ℂ) • Complex.ofRealCLM)) ∘L
          ((ContinuousLinearMap.compL ℝ (𝔼[d] × 𝔼[n]) 𝔼[n] ℝ).flip
            (ContinuousLinearMap.snd ℝ 𝔼[d] 𝔼[n]) ∘L (innerSL ℝ (E := 𝔼[n])))
      have hL_eq : (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦ L_phase p.1) =
          fun p ↦ L_b1 (p.1.1 : 𝔼[d]) - L_b2 (p.1.2 : 𝔼[n]) := by
        funext ⟨⟨ζ, σ⟩, _⟩
        refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
        simp only [L_phase, L_b1, L_b2, ContinuousLinearMap.comp_apply,
          sub_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', FunLike.coe_smul, Pi.smul_apply,
          Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
        rw [innerSL_apply_apply, innerSL_apply_apply]
        push_cast; ring
      rw [hL_eq]
      exact (L_b1.continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).sub
        (L_b2.continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    let prodL : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ (𝔼[d] × 𝔼[n] →L[ℝ] ℂ))
        (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ 𝔼[d] × 𝔼[n]) ℂ) :=
      ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).restrictScalars
        ℝ).compContinuousLinearMapLRight
    have hc_comp : Continuous (fun p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ) ↦
        ((((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) * g_exp_p p xy) •
          prodL (fun _ : Fin m ↦ ((p.2.1 : ℝ) • L_phase p.1))) :=
      hc_A_fac.smul (prodL.cont.comp (continuous_pi fun _ ↦ hc_L))
    have heq_p_ser : ∀ p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ),
        p_ser p xy m =
          ((((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) * g_exp_p p xy) •
            prodL (fun _ : Fin m ↦ ((p.2.1 : ℝ) • L_phase p.1)) := by
      intro p; ext vs
      dsimp only [p_ser]
      have hfun : (fun xy' : 𝔼[d] × 𝔼[n] ↦ Φ xy' p) =
          (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) • g_exp_p p := by
        funext xy'; rw [hΦ_eq_exp p, Pi.smul_apply, smul_eq_mul]; rfl
      have hg_smooth : ContDiff ℝ m (g_exp_p p) :=
        (Complex.contDiff_exp.comp ((p.2.1 : ℝ) • L_phase p.1).contDiff).of_le (mod_cast le_top)
      rw [hfun, iteratedFDeriv_const_smul_apply hg_smooth.contDiffAt,
        smul_apply, smul_eq_mul,
        iteratedFDeriv_exp_clm_apply ((p.2.1 : ℝ) • L_phase p.1) m xy vs]
      dsimp only [g_exp_p]
      simp only [prodL, ContinuousMultilinearMap.compContinuousLinearMapLRight_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.coe_restrictScalars,
        ContinuousMultilinearMap.mkPiAlgebra_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    exact (hc_comp.congr fun p ↦ (heq_p_ser p).symm).aestronglyMeasurable
  have htaylor : HasFTaylorSeriesUpToOn (∞ : WithTop ℕ∞) (fun xy ↦ ∫ p, Φ xy p ∂μp)
      (fun xy m ↦ ∫ p, p_ser p xy m ∂μp) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
      (bound := fun m p ↦ cNorm * ((2 * p.2.1) ^ m * ‖A p.1.1 p.1.2 p.2.1‖))
      (fun xy _ m _ ↦ hp_meas xy m) ?_ ?_ ?_
    · exact .of_forall fun p xy _ m _ ↦ hp_norm p xy m
    · intro m _
      obtain ⟨_, _, hm_int, _⟩ := hmom_bound m
      exact hm_int
    · exact .of_forall fun p ↦
        ((hΦ_smooth p).ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ
  have hcone_smooth : ContDiff ℝ ∞ (coneSolution A) := by
    rw [show coneSolution A = fun xy ↦ ∫ p, Φ xy p ∂μp from funext hcone_eq]
    exact contDiffOn_univ.mp htaylor.contDiffOn
  have hcone_pde : ∀ xy : 𝔼[d] × 𝔼[n], ultrahyperbolicOp (coneSolution A) xy = 0 := by
    intro xy
    have hdiff_2 : ContDiffAt ℝ 2 (coneSolution A) xy :=
      (hcone_smooth.contDiffAt).of_le (by norm_num)
    rw [ultrahyperbolicOp_eq_sum_lineDeriv hdiff_2]
    have h_it2 : ∀ (v : 𝔼[d] × 𝔼[n]),
        lineDeriv ℝ (fun pq ↦ lineDeriv ℝ (coneSolution A) pq v) xy v =
          ∫ p, (p_ser p xy 2) (fun _ ↦ v) ∂μp := by
      intro v
      have hid : (fun pq' ↦ ∫ p, Φ pq' p ∂μp) = coneSolution A := funext fun z ↦ (hcone_eq z).symm
      have h_eq : lineDeriv ℝ (fun pq ↦ lineDeriv ℝ (coneSolution A) pq v) xy v =
          iteratedFDeriv ℝ 2 (coneSolution A) xy (fun _ ↦ v) := by
        have hd1 : DifferentiableAt ℝ (fun pq ↦ fderiv ℝ (coneSolution A) pq v) xy := by
          have := (hcone_smooth.fderiv_right (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).differentiable
            (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
          exact ((this.clm_apply (differentiable_const v)).differentiableAt)
        have hev : (fun pq ↦ fderiv ℝ (coneSolution A) pq v) =ᶠ[𝓝 xy]
            fun pq ↦ lineDeriv ℝ (coneSolution A) pq v := by
          filter_upwards with pq
          exact ((hcone_smooth.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv.symm
        rw [← hev.lineDeriv_eq, hd1.lineDeriv_eq_fderiv]
        have hd_it1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (coneSolution A)) xy :=
          hcone_smooth.differentiable_iteratedFDeriv
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1)) xy
        have hstep := hd_it1.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 ↦ v)
        have hcongr : (fun pq ↦ iteratedFDeriv ℝ 1 (coneSolution A) pq
              (Fin.tail (fun _ : Fin 2 ↦ v))) =
            fun pq ↦ fderiv ℝ (coneSolution A) pq v := by
          funext pq
          rw [iteratedFDeriv_one_apply]
          rfl
        rw [hcongr] at hstep
        exact hstep.symm
      rw [h_eq]
      obtain ⟨_, _, hm2, _⟩ := hmom_bound 2
      have hp2_int : Integrable (fun p ↦ p_ser p xy 2) μp :=
        hm2.mono' (hp_meas xy 2) (.of_forall fun p ↦ hp_norm p xy 2)
      have h_ser2 : iteratedFDeriv ℝ 2 (coneSolution A) xy = ∫ p, p_ser p xy 2 ∂μp := by
        have ht_univ : HasFTaylorSeriesUpTo (∞ : WithTop ℕ∞) (fun pq' ↦ ∫ p, Φ pq' p ∂μp)
            (fun z m ↦ ∫ p, p_ser p z m ∂μp) :=
          hasFTaylorSeriesUpToOn_univ_iff.mp htaylor
        rw [hid] at ht_univ
        exact (ht_univ.eq_iteratedFDeriv (by simp) xy).symm
      rw [h_ser2, ContinuousMultilinearMap.integral_apply hp2_int]
    have h_p2 : ∀ (p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) (v : 𝔼[d] × 𝔼[n]),
        (p_ser p xy 2) (fun _ ↦ v) = Φ xy p * ((p.2.1 : ℝ) • L_phase p.1 v) ^ 2 := by
      intro p v
      dsimp only [p_ser]
      let g_exp : 𝔼[d] × 𝔼[n] → ℂ := fun xy' ↦
        Complex.exp (((p.2.1 : ℝ) • L_phase p.1) xy')
      have hfun : (fun xy' : 𝔼[d] × 𝔼[n] ↦ Φ xy' p) =
          (((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * A p.1.1 p.1.2 p.2.1) • g_exp := by
        funext xy'; rw [hΦ_eq_exp p, Pi.smul_apply, smul_eq_mul]; rfl
      have hg_smooth : ContDiff ℝ 2 g_exp :=
        (Complex.contDiff_exp.comp ((p.2.1 : ℝ) • L_phase p.1).contDiff).of_le (mod_cast le_top)
      rw [hfun, iteratedFDeriv_const_smul_apply hg_smooth.contDiffAt,
        smul_apply, smul_eq_mul,
        iteratedFDeriv_exp_clm_apply ((p.2.1 : ℝ) • L_phase p.1) 2 xy (fun _ ↦ v),
        Fin.prod_univ_two, hΦ_eq_exp]
      simp only [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
      ring
    have h2_int : ∀ v : 𝔼[d] × 𝔼[n], Integrable (fun p ↦ (p_ser p xy 2) (fun _ ↦ v)) μp := by
      obtain ⟨_, _, hm2, _⟩ := hmom_bound 2
      have hp2_int' : Integrable (fun p ↦ p_ser p xy 2) μp :=
        hm2.mono' (hp_meas xy 2) (.of_forall fun p ↦ hp_norm p xy 2)
      exact fun v ↦ (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ 𝔼[d] × 𝔼[n]) ℂ
        (fun _ ↦ v)).integrable_comp hp2_int'
    simp_rw [h_it2]
    rw [← integral_finsetSum _ (fun j _ ↦ h2_int _), ← integral_finsetSum _ (fun i _ ↦ h2_int _),
      ← integral_sub (integrable_finsetSum _ (fun j _ ↦ h2_int _))
        (integrable_finsetSum _ (fun i _ ↦ h2_int _))]
    have hzero_p : ∀ p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ),
        (∑ j : Fin n, (p_ser p xy 2) (fun _ ↦ ((0 : 𝔼[d]), EuclideanSpace.single j 1))) -
          (∑ i : Fin d, (p_ser p xy 2) (fun _ ↦ (EuclideanSpace.single i 1, (0 : 𝔼[n])))) = 0 := by
      intro ⟨⟨ζ, σ⟩, r, _⟩
      simp_rw [h_p2]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
      have hy_sum : ∑ j : Fin n,
          ((r : ℝ) • L_phase (ζ, σ) ((0 : 𝔼[d]), EuclideanSpace.single j 1)) ^ 2 =
          -(r : ℂ) ^ 2 * ((‖(σ : 𝔼[n])‖ ^ 2 : ℝ) : ℂ) := by
        have hterm : ∀ j : Fin n,
            ((r : ℝ) • L_phase (ζ, σ) ((0 : 𝔼[d]), EuclideanSpace.single j 1)) ^ 2 =
              -(r : ℂ) ^ 2 * (((σ : 𝔼[n]) j : ℂ) ^ 2) := fun j ↦ by
          dsimp only [L_phase]
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul,
            innerSL_apply_apply, inner_zero_right, zero_sub, EuclideanSpace.inner_single_right,
            starRingEnd_apply, star_trivial, one_mul, Complex.real_smul]
          calc ((r : ℂ) * (Complex.I * ((-((σ : 𝔼[n]) j) : ℝ) : ℂ))) ^ 2
              = (r : ℂ) ^ 2 * (Complex.I ^ 2) * (((σ : 𝔼[n]) j : ℂ) ^ 2) := by push_cast; ring
            _ = -(r : ℂ) ^ 2 * (((σ : 𝔼[n]) j : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; push_cast; rfl
      have hx_sum : ∑ i : Fin d,
          ((r : ℝ) • L_phase (ζ, σ) (EuclideanSpace.single i 1, (0 : 𝔼[n]))) ^ 2 =
          -(r : ℂ) ^ 2 * ((‖(ζ : 𝔼[d])‖ ^ 2 : ℝ) : ℂ) := by
        have hterm : ∀ i : Fin d,
            ((r : ℝ) • L_phase (ζ, σ) (EuclideanSpace.single i 1, (0 : 𝔼[n]))) ^ 2 =
              -(r : ℂ) ^ 2 * (((ζ : 𝔼[d]) i : ℂ) ^ 2) := fun i ↦ by
          dsimp only [L_phase]
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Pi.smul_apply, Pi.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul,
            innerSL_apply_apply, inner_zero_right, sub_zero, EuclideanSpace.inner_single_right,
            starRingEnd_apply, star_trivial, one_mul, Complex.real_smul]
          calc ((r : ℂ) * (Complex.I * (((ζ : 𝔼[d]) i : ℝ) : ℂ))) ^ 2
              = (r : ℂ) ^ 2 * (Complex.I ^ 2) * (((ζ : 𝔼[d]) i : ℂ) ^ 2) := by ring
            _ = -(r : ℂ) ^ 2 * (((ζ : 𝔼[d]) i : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; push_cast; rfl
      rw [hy_sum, hx_sum, norm_sphere_val_one, norm_sphere_val_one, one_pow]
      simp
    simp_rw [hzero_p, integral_zero]
  have hfubini : ∀ ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ),
      coneFourierPairing A (spacetimeInvFourierSchwartz d n ψ) =
        ∫ xy : 𝔼[d] × 𝔼[n], coneSolution A xy * ψ xy := by
    intro ψ
    let M : ℕ := (d + n) / 2 + 2
    obtain ⟨C_bd, hC_bd⟩ := hA_bound M
    let G : (𝔼[d] × 𝔼[n]) → ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) → ℂ := fun xy p ↦
      Φ xy p * ψ xy
    have hG_int : Integrable (Function.uncurry G) (volume.prod μp) := by
      obtain ⟨_, _, hm0, _⟩ := hmom_bound 0
      have hψ_int : Integrable (fun xy : 𝔼[d] × 𝔼[n] ↦ ‖ψ xy‖)
          ((volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n])) :=
        (ψ.integrable (μ := (volume : Measure 𝔼[d]).prod (volume : Measure 𝔼[n]))).norm
      rw [← Measure.volume_eq_prod] at hψ_int
      have hdom : Integrable (fun q : (𝔼[d] × 𝔼[n]) × ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) ↦
          ‖ψ q.1‖ * (cNorm * ((2 * q.2.2.1) ^ 0 * ‖A q.2.1.1 q.2.1.2 q.2.2.1‖)))
          (volume.prod μp) :=
        hψ_int.mul_prod hm0
      have hcont_G : Continuous (Function.uncurry G) := by
        have hcA : Continuous (fun q : (𝔼[d] × 𝔼[n]) × ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) ↦
            A q.2.1.1 q.2.1.2 q.2.2.1) :=
          (continuousOn_iff_continuous_domRestrict.mp hA_joint).comp
            (Continuous.subtype_mk
              ((continuous_fst.comp continuous_snd).prodMk
                (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
              fun q ↦ ⟨mem_univ _, q.2.2.2⟩)
        have hce : Continuous (fun q : (𝔼[d] × 𝔼[n]) × ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) ↦
            Complex.exp (Complex.I * (q.2.2.1 : ℂ) *
              ((⟪q.1.1, (q.2.1.1 : 𝔼[d])⟫_ℝ - ⟪q.1.2, (q.2.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ))) := by
          refine Complex.continuous_exp.comp ?_
          have h1 : Continuous (fun q : (𝔼[d] × 𝔼[n]) × ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) ↦
              Complex.I * (q.2.2.1 : ℂ)) :=
            continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
          have h2 : Continuous (fun q : (𝔼[d] × 𝔼[n]) × ((𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ)) ↦
              ((⟪q.1.1, (q.2.1.1 : 𝔼[d])⟫_ℝ - ⟪q.1.2, (q.2.1.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (((continuous_fst.comp continuous_fst).inner
                  (continuous_subtype_val.comp
                    (continuous_fst.comp (continuous_fst.comp continuous_snd)))).sub
                ((continuous_snd.comp continuous_fst).inner
                  (continuous_subtype_val.comp
                    (continuous_snd.comp (continuous_fst.comp continuous_snd)))))
          exact h1.mul h2
        exact ((continuous_const.mul hce).mul hcA).mul (ψ.continuous.comp continuous_fst)
      refine hdom.mono' hcont_G.aestronglyMeasurable (.of_forall fun ⟨xy, p⟩ ↦ ?_)
      dsimp only [Function.uncurry, G]
      rw [norm_mul, mul_comm ‖Φ xy p‖]
      have h0 := hp_norm p xy 0
      dsimp only [p_ser] at h0
      rw [norm_iteratedFDeriv_zero] at h0
      exact mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
    have hRHS_eq : (∫ xy : 𝔼[d] × 𝔼[n], coneSolution A xy * ψ xy) =
        ∫ xy : 𝔼[d] × 𝔼[n], (∫ p, G xy p ∂μp) := by
      refine integral_congr_ae (.of_forall fun xy ↦ ?_)
      dsimp only
      rw [hcone_eq xy, ← integral_mul_const]
    rw [hRHS_eq, integral_integral_swap hG_int]
    have h_inner_eq : ∀ p : (𝕊[d] × 𝕊[n]) × Set.Ioi (0 : ℝ),
        (∫ xy : 𝔼[d] × 𝔼[n], G xy p) =
          A p.1.1 p.1.2 p.2.1 *
            spacetimeInvFourierSchwartz d n ψ (p.2.1 • (p.1.1 : 𝔼[d]), p.2.1 • (p.1.2 : 𝔼[n])) := by
      rintro ⟨⟨ζ, σ⟩, r, _⟩
      rw [spacetimeInvFourierSchwartz_apply, spacetimeInvFourier_def, mul_left_comm,
        ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun xy ↦ ?_)
      dsimp only [G, Φ]
      rw [real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (ζ : 𝔼[d]) xy.1, real_inner_comm (σ : 𝔼[n]) xy.2]
      have hexp : Complex.I * (r : ℂ) * ((⟪(ζ : 𝔼[d]), xy.1⟫_ℝ - ⟪(σ : 𝔼[n]), xy.2⟫_ℝ : ℝ) : ℂ) =
          Complex.I * ((r * ⟪(ζ : 𝔼[d]), xy.1⟫_ℝ - r * ⟪(σ : 𝔼[n]), xy.2⟫_ℝ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]; ring
    simp_rw [h_inner_eq]
    obtain ⟨hpair_int, _, _, hint_r, hint_σ, hint_ζ, _⟩ :=
      coneFourierPairing_integrable_of_bound hd hn hε hε2 hA_joint hC_bd
        (spacetimeInvFourierSchwartz d n ψ)
    rw [integral_prod _ hpair_int, coneFourierPairing_def]
    have h_ab_int : Integrable (fun a : 𝕊[d] × 𝕊[n] ↦ ∫ r : Set.Ioi (0 : ℝ),
        A a.1 a.2 r.1 *
          spacetimeInvFourierSchwartz d n ψ (r.1 • (a.1 : 𝔼[d]), r.1 • (a.2 : 𝔼[n]))
        ∂(volume.comap Subtype.val)) (μd.prod μn) := hpair_int.integral_prod_left
    rw [integral_prod _ h_ab_int]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    exact (integral_subtype_comap measurableSet_Ioi fun r : ℝ ↦
      A ζ σ r * spacetimeInvFourierSchwartz d n ψ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n]))).symm
  exact ⟨hcone_smooth, hcone_pde, hfubini⟩

/-- Fubini pairing identity `⟨û, ψ̌⟩ = ∫ u ψ` for `u = coneSolution A`. -/
theorem integral_coneSolution_mul_schwartz {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ)))
    (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    coneFourierPairing A (spacetimeInvFourierSchwartz d n ψ) =
      ∫ xy : 𝔼[d] × 𝔼[n], coneSolution A xy * ψ xy :=
  (contDiff_coneSolution_and_fubini hd hn hε hε2 hA_joint hA_bound).2.2 ψ

/-- Every cone profile `A` satisfying the pointwise cone bound produces a `C^∞`-smooth
ultrahyperbolic solution `coneSolution A`. -/
theorem isSmoothUltrahyperbolicSolution_coneSolution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hA_joint : ContinuousOn (fun p : (𝕊[d] × 𝕊[n]) × ℝ ↦ A p.1.1 p.1.2 p.2)
      (Set.univ ×ˢ Set.Ioi 0))
    (hA_bound : ∀ ℓ : ℕ, ∃ C : ℝ, ∀ ζ σ, ∀ r : ℝ, 0 < r →
      ‖A ζ σ r‖ ≤ C * r ^ (((d + n : ℕ) : ℝ) / 2 - 2 + ε) * (1 + r) ^ (-(ℓ : ℝ))) :
    IsSmoothUltrahyperbolicSolution (coneSolution A) := by
  obtain ⟨hsm, hpde, _⟩ := contDiff_coneSolution_and_fubini hd hn hε hε2 hA_joint hA_bound
  exact (isSmoothUltrahyperbolicSolution_iff _).mpr ⟨hsm, fun x y ↦ hpde (x, y)⟩

end Papers.arxiv_2410_20093
