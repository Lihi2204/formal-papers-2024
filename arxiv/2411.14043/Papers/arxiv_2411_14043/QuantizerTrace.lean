module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.QuantizationMaps

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Trace-Class Quantizer Representation and Isometry for Cahill-Glauber Quantization

This module formalizes the dequantizer expectation formula `Tr (A ∘L Û_1(z)) = ⟨z | A | z⟩`,
the trace-class membership and unit-trace normalization `Tr D̂_s(z) = 1` of `quantizerOp s z`
for all `s < 0`, the Fubini representation `cgQuantize s f = ∫ f D̂_s(z)`, and the trace-class
isometry `(cgQuantize s f).operatorTrace = ∫ f` for arbitrary integrable `f` when `s < 0`,
verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal Topology

/-! ### 1. Dequantizer Rank-One and Expectation Formulas -/

/-- At `s = 1`, the dequantizer `Û_1(z) = D̂_{-1}(z)` equals the coherent-state projector
`|z⟩⟨z|` (`submission.tex:517`). -/
theorem dequantizerOp_one_eq_rankOne (z : ℂ) :
    dequantizerOp 1 z =
      InnerProductSpace.rankOne ℂ (SymmetricFock.coherentState z)
        (SymmetricFock.coherentState z) := by
  rw [dequantizerOp_apply]
  exact quantizerOp_neg_one_eq_rankOne z

/-- Dequantization expectation formula `Tr (A ∘L Û_1(z)) = ⟨z | A | z⟩`
(`submission.tex:262, 517`). -/
theorem operatorTrace_comp_dequantizerOp_one
    (A : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ) (z : ℂ) :
    (A ∘L dequantizerOp 1 z).operatorTrace =
      ⟪SymmetricFock.coherentState z, A (SymmetricFock.coherentState z)⟫_ℂ := by
  rw [dequantizerOp_one_eq_rankOne]
  have hcomp :
      A ∘L InnerProductSpace.rankOne ℂ (SymmetricFock.coherentState z)
          (SymmetricFock.coherentState z) =
        InnerProductSpace.rankOne ℂ (A (SymmetricFock.coherentState z))
          (SymmetricFock.coherentState z) := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne]

/-! ### 2. Trace-Class Membership and Unit Trace of `quantizerOp s z` (`s < 0`) -/

private lemma summable_norm_quantizerOp_zero_coeff {s : ℝ} (hs : s < 0) :
    Summable (fun n : ℕ ↦
      ‖(((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ)‖) := by
  have h1s : 0 < 1 - s := by linarith
  have habs : |-(1 + s) / (1 - s)| < 1 := by
    rw [abs_div, abs_of_pos h1s, div_lt_one h1s, abs_lt]
    constructor <;> linarith
  have hgeom := (summable_geometric_of_lt_one (abs_nonneg _) habs).mul_left (2 / (1 - s))
  refine hgeom.congr fun n ↦ ?_
  rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity), norm_pow,
    Real.norm_eq_abs]

private lemma tsum_quantizerOp_zero_coeff {s : ℝ} (hs : s < 0) :
    (∑' n : ℕ, (((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ)) = 1 := by
  have h1s : 0 < 1 - s := by linarith
  let r : ℝ := -(1 + s) / (1 - s)
  have habs : |r| < 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos h1s, div_lt_one h1s, abs_lt]
    constructor <;> linarith
  have hreal : (∑' n : ℕ, (2 / (1 - s)) * r ^ n) = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one habs]
    have h1mr : 1 - r = 2 / (1 - s) := by
      dsimp [r]
      field_simp [h1s.ne']
      ring
    rw [h1mr, ← div_eq_mul_inv, div_self (div_pos two_pos h1s).ne']
  have hcoe : (∑' n : ℕ, (((2 / (1 - s)) * r ^ n : ℝ) : ℂ)) =
      (((∑' n : ℕ, (2 / (1 - s)) * r ^ n : ℝ) : ℂ)) :=
    (Complex.ofReal_tsum (fun n : ℕ ↦ (2 / (1 - s)) * r ^ n)).symm
  rw [hcoe, hreal, Complex.ofReal_one]

/-- For every `s < 0` and `z : ℂ`, `quantizerOp s z` is trace-class. -/
theorem mem_traceClass_quantizerOp {s : ℝ} (hs : s < 0) (z : ℂ) :
    quantizerOp s z ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  have h0 : quantizerOp s 0 ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
    rw [quantizerOp_zero_eq_fockDiagOp hs, mem_traceClass_fockDiagOp_iff]
    simpa only [mkLInfty_apply] using summable_norm_quantizerOp_zero_coeff hs
  have hconj := mem_traceClass_conj_linearIsometryEquiv h0 (SymmetricFock.weylOp z)
  rwa [SymmetricFock.weylOp_symm, ← quantizerOp_conj_weylOp hs z] at hconj

/-- For every `s < 0` and `z : ℂ`, `quantizerOp s z` has unit trace (`submission.tex:267`). -/
theorem operatorTrace_quantizerOp {s : ℝ} (hs : s < 0) (z : ℂ) :
    (quantizerOp s z).operatorTrace = 1 := by
  have h0 : quantizerOp s 0 ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
    rw [quantizerOp_zero_eq_fockDiagOp hs, mem_traceClass_fockDiagOp_iff]
    simpa only [mkLInfty_apply] using summable_norm_quantizerOp_zero_coeff hs
  have htr := operatorTrace_conj_linearIsometryEquiv h0 (SymmetricFock.weylOp z)
  rw [SymmetricFock.weylOp_symm, ← quantizerOp_conj_weylOp hs z] at htr
  rw [htr, quantizerOp_zero_eq_fockDiagOp hs,
    operatorTrace_fockDiagOp (by simpa only [mkLInfty_apply] using
      summable_norm_quantizerOp_zero_coeff hs)]
  simpa only [mkLInfty_apply] using tsum_quantizerOp_zero_coeff hs

/-! ### 3. Fubini Representation and Trace-Class Isometry of `cgQuantize s` (`s < 0`) -/

/-- For `s < 0`, `cgSymbol s f` is integrable for any integrable function `f : ℝ × ℝ → ℝ`. -/
theorem integrable_cgSymbol_of_neg_of_integrable {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) : Integrable (cgSymbol s f) volume := by
  have hker : Integrable (fun ξ : ℂ ↦ ‖cgQuantizerKernel s 0 ξ‖) volume :=
    (integrable_cgQuantizerKernel hs 0).norm
  have hcont : Continuous (cgSymbol s f) := by
    have hfn : cgSymbol s f = fun ξ : ℂ ↦
        cplxFourier (fun qp ↦ (f qp : ℂ)) ξ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) :=
      funext (cgSymbol_apply s f)
    rw [hfn]
    exact (continuous_cplxFourier hf).mul (Complex.continuous_ofReal.comp (by fun_prop))
  refine (hker.const_mul (∫ qp : ℝ × ℝ, ‖f qp‖)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have hfc_norm : ‖cplxFourier (fun qp ↦ (f qp : ℂ)) ξ‖ ≤
      Real.pi⁻¹ * ∫ qp : ℝ × ℝ, ‖f qp‖ := by
    rw [cplxFourier_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    calc
      ‖∫ qp : ℝ × ℝ, (f qp : ℂ) * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖
          ≤ ∫ qp : ℝ × ℝ, ‖(f qp : ℂ) *
              Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ qp : ℝ × ℝ, ‖f qp‖ := by
          refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
          have hsymp : ‖Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre : (star ξ * phaseZ qp - ξ * star (phaseZ qp)).re = 0 := by simp
            rw [hre, Real.exp_zero]
          dsimp only
          rw [norm_mul, Complex.norm_real, hsymp, mul_one]
  have hk_norm : ‖cgQuantizerKernel s 0 ξ‖ = Real.pi⁻¹ * Real.exp ((s / 2) * ‖ξ‖ ^ 2) := by
    rw [cgQuantizerKernel_apply]
    simp only [star_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [cgSymbol_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hk_norm]
  calc
    ‖cplxFourier (fun qp ↦ (f qp : ℂ)) ξ‖ * Real.exp ((s / 2) * ‖ξ‖ ^ 2)
        ≤ (Real.pi⁻¹ * ∫ qp : ℝ × ℝ, ‖f qp‖) * Real.exp ((s / 2) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfc_norm (Real.exp_pos _).le
    _ = (∫ qp : ℝ × ℝ, ‖f qp‖) * (Real.pi⁻¹ * Real.exp ((s / 2) * ‖ξ‖ ^ 2)) := by ring

/-- Pointwise Fubini decomposition of `cgQuantize s f` into `quantizerOp s (phaseZ qp)`
for `s < 0` (`submission.tex:255, 597`). -/
theorem cgQuantize_eq_integral_quantizerOp {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (Ψ : SymmetricFock.SymFock ℂ) :
    cgQuantize s f Ψ = ∫ qp : ℝ × ℝ, (f qp : ℂ) • quantizerOp s (phaseZ qp) Ψ := by
  have hint := integrable_cgSymbol_of_neg_of_integrable hs hf
  rw [cgQuantize_apply hint]
  let K : ℂ × (ℝ × ℝ) → SymmetricFock.SymFock ℂ := fun p ↦
    ((f p.2 : ℂ) * cgQuantizerKernel s (phaseZ p.2) p.1) • SymmetricFock.weylOp p.1 Ψ
  have hK_int : Integrable K (volume.prod volume) := by
    have hker := (integrable_cgQuantizerKernel hs 0).norm
    have hdom : Integrable (fun p : ℂ × (ℝ × ℝ) ↦
        (‖cgQuantizerKernel s 0 p.1‖ * ‖Ψ‖) * ‖f p.2‖) (volume.prod volume) :=
      (hker.mul_const ‖Ψ‖).mul_prod hf.norm
    have hmeas : AEStronglyMeasurable K (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ℂ × (ℝ × ℝ) ↦ (f p.2 : ℂ))
          (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_snd
      have hm2 : Continuous (fun p : ℂ × (ℝ × ℝ) ↦
          cgQuantizerKernel s (phaseZ p.2) p.1 • SymmetricFock.weylOp p.1 Ψ) := by
        have hker_eq : (fun p : ℂ × (ℝ × ℝ) ↦ cgQuantizerKernel s (phaseZ p.2) p.1) =
            fun p : ℂ × (ℝ × ℝ) ↦ (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖p.1‖ ^ 2) : ℂ) *
              Complex.exp (-p.1 * star (phaseZ p.2) + star p.1 * phaseZ p.2) :=
          funext fun p ↦ cgQuantizerKernel_apply s (phaseZ p.2) p.1
        have hker_cont : Continuous
            (fun p : ℂ × (ℝ × ℝ) ↦ cgQuantizerKernel s (phaseZ p.2) p.1) := by
          rw [hker_eq]
          refine (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).mul
            (Complex.continuous_exp.comp ?_)
          exact ((continuous_fst.neg.mul (continuous_star.comp
            (continuous_phaseZ.comp continuous_snd))).add
            ((continuous_star.comp continuous_fst).mul (continuous_phaseZ.comp continuous_snd)))
        exact hker_cont.smul ((continuous_weylOp_apply Ψ).comp continuous_fst)
      have hK_eq : K = fun p ↦ (f p.2 : ℂ) •
          (cgQuantizerKernel s (phaseZ p.2) p.1 • SymmetricFock.weylOp p.1 Ψ) := by
        ext p; simp [K, mul_smul]
      rw [hK_eq]
      exact hm1.smul hm2.aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    have hkn : ‖cgQuantizerKernel s (phaseZ p.2) p.1‖ = ‖cgQuantizerKernel s 0 p.1‖ := by
      have hsymp1 : ‖Complex.exp (-p.1 * star (phaseZ p.2) + star p.1 * phaseZ p.2)‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-p.1 * star (phaseZ p.2) + star p.1 * phaseZ p.2).re = 0 := by simp
        rw [hre, Real.exp_zero]
      rw [cgQuantizerKernel_apply, cgQuantizerKernel_apply]
      simp only [star_zero, mul_zero, add_zero, Complex.exp_zero, mul_one, norm_mul, hsymp1]
    dsimp only [K]
    rw [norm_smul, norm_mul, Complex.norm_real, hkn, (SymmetricFock.weylOp p.1).norm_map]
    exact le_of_eq (by ring)
  have hL : (∫ ξ : ℂ, cgSymbol s f ξ • SymmetricFock.weylOp ξ Ψ) =
      ∫ ξ : ℂ, ∫ qp : ℝ × ℝ, K (ξ, qp) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hsym_eq : cgSymbol s f ξ • SymmetricFock.weylOp ξ Ψ =
        ∫ qp : ℝ × ℝ, K (ξ, qp) := by
      have hfun2 : (fun qp : ℝ × ℝ ↦ K (ξ, qp)) = fun qp ↦
          (((f qp : ℂ) * Complex.exp (star ξ * phaseZ qp - ξ * star (phaseZ qp))) *
            ((Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ))) •
            SymmetricFock.weylOp ξ Ψ := by
        funext qp
        have hexp : -ξ * star (phaseZ qp) + star ξ * phaseZ qp =
            star ξ * phaseZ qp - ξ * star (phaseZ qp) := by ring
        dsimp only [K]
        rw [cgQuantizerKernel_apply, hexp]
        refine congrArg (fun c : ℂ ↦ c • SymmetricFock.weylOp ξ Ψ) ?_
        ring
      rw [hfun2, integral_smul_const, integral_mul_const, cgSymbol_apply, cplxFourier_apply]
      refine congrArg (fun c : ℂ ↦ c • SymmetricFock.weylOp ξ Ψ) ?_
      ring
    exact hsym_eq
  have hR : (∫ qp : ℝ × ℝ, ∫ ξ : ℂ, K (ξ, qp)) =
      ∫ qp : ℝ × ℝ, (f qp : ℂ) • quantizerOp s (phaseZ qp) Ψ := by
    refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
    have hfun : (fun ξ : ℂ ↦ K (ξ, qp)) = fun ξ ↦
        (f qp : ℂ) • (cgQuantizerKernel s (phaseZ qp) ξ • SymmetricFock.weylOp ξ Ψ) := by
      ext ξ; simp [K, mul_smul]
    dsimp only
    rw [hfun, integral_smul, quantizerOp_apply hs]
  rw [hL, MeasureTheory.integral_integral_swap hK_int, hR]

/-- Complex-coordinate representation `cgQuantize s f Ψ = 2 • ∫ z, f(phaseZInv z) • D̂_s(z) Ψ`
for `s < 0` (`submission.tex:255, 597`). -/
theorem cgQuantize_eq_two_smul_integral_quantizerOp {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (Ψ : SymmetricFock.SymFock ℂ) :
    cgQuantize s f Ψ =
      (2 : ℝ) • ∫ z : ℂ, (f (phaseZInv z) : ℂ) • quantizerOp s z Ψ := by
  rw [cgQuantize_eq_integral_quantizerOp hs hf Ψ]
  have hfun : (fun qp : ℝ × ℝ ↦ (f qp : ℂ) • quantizerOp s (phaseZ qp) Ψ) =
      fun qp ↦ (f (phaseZInv (phaseZ qp)) : ℂ) • quantizerOp s (phaseZ qp) Ψ := by
    ext qp; rw [inv_phaseZ]
  rw [hfun]
  exact integral_comp_phaseZ (fun z : ℂ ↦ (f (phaseZInv z) : ℂ) • quantizerOp s z Ψ)

private abbrev TraceCarrier :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).Carrier

private def rankOneCarrier (u v : SymmetricFock.SymFock ℂ) : TraceCarrier :=
  ⟨InnerProductSpace.rankOne ℂ u v, ContinuousLinearMap.rankOne_mem_traceClass u v⟩

private lemma norm_rankOneCarrier (u v : SymmetricFock.SymFock ℂ) :
    ‖rankOneCarrier u v‖ = ‖u‖ * ‖v‖ := by
  have hof : ENNReal.ofReal ‖rankOneCarrier u v‖ = ENNReal.ofReal (‖u‖ * ‖v‖) := by
    rw [TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    change (InnerProductSpace.rankOne ℂ u v).nuclearENorm = ENNReal.ofReal (‖u‖ * ‖v‖)
    rw [ContinuousLinearMap.nuclearENorm_rankOne, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
      ← ENNReal.coe_mul, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    congr 1
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hof

private lemma continuous_weylRankOneCarrier (k : ℕ) :
    Continuous (fun z : ℂ ↦
      rankOneCarrier (SymmetricFock.weylOp z (fockKet k))
        (SymmetricFock.weylOp z (fockKet k))) := by
  let φ : ℂ → SymmetricFock.SymFock ℂ := fun z ↦ SymmetricFock.weylOp z (fockKet k)
  have hφ_cont : Continuous φ := continuous_weylOp_apply (fockKet k)
  have hφ_norm : ∀ z : ℂ, ‖φ z‖ = 1 := fun z ↦ by
    dsimp [φ]
    rw [(SymmetricFock.weylOp z).norm_map, norm_fockKet]
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuous_iff.mp hφ_cont z₀ (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hsub : rankOneCarrier (φ z) (φ z) - rankOneCarrier (φ z₀) (φ z₀) =
      rankOneCarrier (φ z - φ z₀) (φ z) + rankOneCarrier (φ z₀) (φ z - φ z₀) := by
    refine TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective ?_
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [rankOneCarrier, sub_apply, add_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, smul_sub, sub_smul]
    abel
  rw [dist_eq_norm, hsub]
  calc
    ‖rankOneCarrier (φ z - φ z₀) (φ z) + rankOneCarrier (φ z₀) (φ z - φ z₀)‖
        ≤ ‖rankOneCarrier (φ z - φ z₀) (φ z)‖ + ‖rankOneCarrier (φ z₀) (φ z - φ z₀)‖ :=
          norm_add_le _ _
    _ = ‖φ z - φ z₀‖ * ‖φ z‖ + ‖φ z₀‖ * ‖φ z - φ z₀‖ := by
          rw [norm_rankOneCarrier, norm_rankOneCarrier]
    _ = 2 * dist (φ z) (φ z₀) := by
          rw [hφ_norm z, hφ_norm z₀, mul_one, one_mul, dist_eq_norm]; ring
    _ < 2 * (ε / 2) := by exact mul_lt_mul_of_pos_left (hbd z hz) two_pos
    _ = ε := by ring

private lemma hasSum_quantizerOp_apply {s : ℝ} (hs : s < 0) (z : ℂ)
    (Ψ : SymmetricFock.SymFock ℂ) :
    HasSum (fun n : ℕ ↦
        ((((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ) *
          ⟪SymmetricFock.weylOp z (fockKet n), Ψ⟫_ℂ) •
          SymmetricFock.weylOp z (fockKet n))
      (quantizerOp s z Ψ) := by
  let d : ℕ → ℂ := fun n ↦ (((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ)
  let dSeq : ℓ^∞(ℕ, ℂ) := mkLInfty d (quantizerOp_zero_coeff_bound hs)
  let u : SymmetricFock.SymFock ℂ := fockDiagOp dSeq (SymmetricFock.weylOp (-z) Ψ)
  have hrep := fockBasis.hasSum_repr u
  have hmap := ContinuousLinearMap.hasSum
    ((SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap) hrep
  have hquant : (SymmetricFock.weylOp z) u = quantizerOp s z Ψ := by
    rw [quantizerOp_conj_weylOp hs z, quantizerOp_zero_eq_fockDiagOp hs]
    rfl
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hquant] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  dsimp only [u, dSeq, d]
  rw [map_smul, fockBasis_repr_fockDiagOp, mkLInfty_apply, fockBasis_repr_apply, fockBasis_apply,
    inner_weylOp_symm (-z) (fockKet n) Ψ, neg_neg]

private def quantizerOpCoeff (s : ℝ) (n : ℕ) : ℂ :=
  (((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ)

private def quantizerOpApprox (s : ℝ) (N : ℕ) (z : ℂ) : TraceCarrier :=
  ∑ k ∈ Finset.range N,
    quantizerOpCoeff s k •
      rankOneCarrier (SymmetricFock.weylOp z (fockKet k))
        (SymmetricFock.weylOp z (fockKet k))

private lemma continuous_quantizerOpApprox (s : ℝ) (N : ℕ) :
    Continuous (quantizerOpApprox s N) := by
  induction N with
  | zero =>
    have h0 : quantizerOpApprox s 0 = fun _ : ℂ ↦ (0 : TraceCarrier) := by
      funext z; simp [quantizerOpApprox]
    rw [h0]
    exact continuous_const
  | succ N ih =>
    have hstep : quantizerOpApprox s (N + 1) = fun z ↦ quantizerOpApprox s N z +
        quantizerOpCoeff s N • rankOneCarrier (SymmetricFock.weylOp z (fockKet N))
          (SymmetricFock.weylOp z (fockKet N)) := by
      funext z
      simp [quantizerOpApprox, Finset.sum_range_succ]
    rw [hstep]
    exact ih.add ((continuous_const (y := quantizerOpCoeff s N)).smul
      (continuous_weylRankOneCarrier N))

private lemma quantizerOpApprox_toContinuousLinearMap (s : ℝ) (N : ℕ) (z : ℂ) :
    (quantizerOpApprox s N z).toContinuousLinearMap =
      ∑ k ∈ Finset.range N, quantizerOpCoeff s k •
        InnerProductSpace.rankOne ℂ (SymmetricFock.weylOp z (fockKet k))
          (SymmetricFock.weylOp z (fockKet k)) := by
  induction N with
  | zero =>
    have h0 : quantizerOpApprox s 0 z = 0 := by simp [quantizerOpApprox]
    rw [h0, Finset.sum_range_zero]
    exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero
  | succ N ih =>
    have hstep : quantizerOpApprox s (N + 1) z = quantizerOpApprox s N z +
        quantizerOpCoeff s N • rankOneCarrier (SymmetricFock.weylOp z (fockKet N))
          (SymmetricFock.weylOp z (fockKet N)) := by
      simp [quantizerOpApprox, Finset.sum_range_succ]
    rw [hstep, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, ih, Finset.sum_range_succ]
    rfl

private lemma summable_nnnorm_quantizerOpCoeff_shift {s : ℝ} (hs : s < 0) (N : ℕ) :
    Summable (fun m : ℕ ↦ ‖quantizerOpCoeff s (m + N)‖₊) := by
  have hreal : Summable (fun m : ℕ ↦ ‖quantizerOpCoeff s (m + N)‖) :=
    ((hasSum_nat_add_iff' N).mpr (summable_norm_quantizerOp_zero_coeff hs).hasSum).summable
  exact NNReal.summable_coe.mp (by simpa only [coe_nnNorm] using hreal)

private lemma norm_quantizerOp_sub_approx_le {s : ℝ} (hs : s < 0) (N : ℕ) (z : ℂ) :
    ‖(⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩ : TraceCarrier) -
        quantizerOpApprox s N z‖ ≤
      ∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖ := by
  let Pz : TraceCarrier := ⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩
  let Qz : TraceCarrier := quantizerOpApprox s N z
  have hbound : ENNReal.ofReal ‖Pz - Qz‖ ≤
      ENNReal.ofReal (∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖) := by
    let f_z : ℕ → StrongDual ℂ (SymmetricFock.SymFock ℂ) := fun m ↦
      quantizerOpCoeff s (m + N) • innerSL ℂ (SymmetricFock.weylOp z (fockKet (m + N)))
    let y_z : ℕ → SymmetricFock.SymFock ℂ := fun m ↦
      SymmetricFock.weylOp z (fockKet (m + N))
    have hhas : ∀ Ψ : SymmetricFock.SymFock ℂ,
        HasSum (fun m : ℕ ↦ f_z m Ψ • y_z m)
          ((Pz.toContinuousLinearMap - Qz.toContinuousLinearMap) Ψ) := fun Ψ ↦ by
      have hfull := hasSum_quantizerOp_apply hs z Ψ
      have htail := (hasSum_nat_add_iff' N).mpr hfull
      have hsum_eq : (∑ k ∈ Finset.range N,
          (quantizerOpCoeff s k * ⟪SymmetricFock.weylOp z (fockKet k), Ψ⟫_ℂ) •
            SymmetricFock.weylOp z (fockKet k)) = Qz.toContinuousLinearMap Ψ := by
        dsimp [Qz]
        rw [quantizerOpApprox_toContinuousLinearMap, sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
      dsimp only [quantizerOpCoeff] at hsum_eq
      rw [hsum_eq] at htail
      refine htail.congr_fun fun m ↦ ?_
      dsimp only [f_z, y_z, quantizerOpCoeff]
      rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hle := TauCeti.nuclearGauge_le_tsum_of_hasSum hhas
    have hng : TauCeti.nuclearGauge ℂ (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)
        (Pz.toContinuousLinearMap - Qz.toContinuousLinearMap) ≤
        ENNReal.ofReal (∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖) := by
      refine hle.trans (le_of_eq ?_)
      have hterm : (fun m : ℕ ↦ ‖f_z m‖ₑ * ‖y_z m‖ₑ) =
          fun m : ℕ ↦ (‖quantizerOpCoeff s (m + N)‖₊ : ℝ≥0∞) := by
        funext m
        have hy1 : ‖y_z m‖ = 1 := by
          dsimp [y_z]; rw [(SymmetricFock.weylOp z).norm_map, norm_fockKet]
        have hf_norm : ‖f_z m‖ = ‖quantizerOpCoeff s (m + N)‖ := by
          dsimp [f_z]
          rw [norm_smul, innerSL_apply_norm, hy1, mul_one]
        have hf_en : ‖f_z m‖ₑ = (‖quantizerOpCoeff s (m + N)‖₊ : ℝ≥0∞) := by
          rw [eNorm_eq_nnNorm]
          congr 1
          exact NNReal.coe_injective (by simpa only [coe_nnNorm] using hf_norm)
        have hy_en : ‖y_z m‖ₑ = 1 := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]
          congr 1
          exact NNReal.coe_injective (by simpa only [coe_nnNorm, NNReal.coe_one] using hy1)
        rw [hf_en, hy_en, mul_one]
      have htsum_coe : (∑' m : ℕ, (‖quantizerOpCoeff s (m + N)‖₊ : ℝ≥0∞)) =
          ((∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖₊ : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_tsum (summable_nnnorm_quantizerOpCoeff_shift hs N)).symm
      rw [hterm, htsum_coe, ENNReal.ofReal_eq_coe_nnreal (tsum_nonneg fun _ ↦ norm_nonneg _)]
      congr 1
      refine NNReal.coe_injective ?_
      rw [NNReal.coe_tsum]
      simp only [coe_nnNorm, NNReal.coe_mk]
    rw [TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
    rwa [TauCeti.nuclearGauge_eq_operatorGauge_traceClass] at hng
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ norm_nonneg _)).mp hbound

private lemma continuous_quantizerOp_carrier {s : ℝ} (hs : s < 0) :
    Continuous (fun z : ℂ ↦
      (⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩ : TraceCarrier)) := by
  let P : ℂ → TraceCarrier := fun z ↦ ⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩
  have hunif : TendstoUniformly (quantizerOpApprox s) P atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦
          ((∑' m : ℕ, ‖quantizerOpCoeff s (m + N)‖₊ : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
        (NNReal.continuous_coe.tendsto 0).comp
          (NNReal.tendsto_sum_nat_add (fun n ↦ ‖quantizerOpCoeff s n‖₊))
      exact h1.congr fun N ↦ by rw [NNReal.coe_tsum]; rfl
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN z
    rw [dist_eq_norm]
    exact (norm_quantizerOp_sub_approx_le hs N z).trans_lt hN
  exact hunif.continuous (Frequently.of_forall (continuous_quantizerOpApprox s))

private lemma norm_quantizerOp_carrier_le {s : ℝ} (hs : s < 0) (z : ℂ) :
    ‖(⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩ : TraceCarrier)‖ ≤
      ‖(⟨quantizerOp s 0, mem_traceClass_quantizerOp hs 0⟩ : TraceCarrier)‖ := by
  have hof : ENNReal.ofReal
      ‖(⟨quantizerOp s z, mem_traceClass_quantizerOp hs z⟩ : TraceCarrier)‖ ≤
      ENNReal.ofReal
      ‖(⟨quantizerOp s 0, mem_traceClass_quantizerOp hs 0⟩ : TraceCarrier)‖ := by
    rw [TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge,
      TauCeti.OperatorGauge.Carrier.ofReal_norm_eq_gauge,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    change (quantizerOp s z).nuclearENorm ≤ (quantizerOp s 0).nuclearENorm
    rw [quantizerOp_conj_weylOp hs z]
    have hw1 :
        ‖(SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        coe_nnNorm, NNReal.coe_one]
      simp
    have hw2 :
        ‖(SymmetricFock.weylOp (-z)).toContinuousLinearEquiv.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        coe_nnNorm, NNReal.coe_one]
      simp
    calc
      ((SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap ∘L quantizerOp s 0 ∘L
          (SymmetricFock.weylOp (-z)).toContinuousLinearEquiv.toContinuousLinearMap).nuclearENorm
          ≤ ‖(SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap‖ₑ *
              (quantizerOp s 0).nuclearENorm *
              ‖(SymmetricFock.weylOp (-z)).toContinuousLinearEquiv.toContinuousLinearMap‖ₑ :=
            ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
      _ ≤ 1 * (quantizerOp s 0).nuclearENorm * 1 :=
            mul_le_mul' (mul_le_mul' hw1 le_rfl) hw2
      _ = (quantizerOp s 0).nuclearENorm := by simp
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hof

private lemma integrable_smul_quantizerOp_carrier {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun qp : ℝ × ℝ ↦
      (f qp : ℂ) • (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
        TraceCarrier)) volume := by
  let C : ℝ := ‖(⟨quantizerOp s 0, mem_traceClass_quantizerOp hs 0⟩ : TraceCarrier)‖
  have hmeas_c : AEStronglyMeasurable (fun qp : ℝ × ℝ ↦ (f qp : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hcont_p : Continuous (fun qp : ℝ × ℝ ↦
      (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ : TraceCarrier)) :=
    (continuous_quantizerOp_carrier hs).comp continuous_phaseZ
  refine (hf.norm.mul_const C).mono' (hmeas_c.smul hcont_p.aestronglyMeasurable)
    (Eventually.of_forall fun qp ↦ ?_)
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_quantizerOp_carrier_le hs (phaseZ qp)) (norm_nonneg _)

private def traceCarrierEvalCLM (Ψ : SymmetricFock.SymFock ℂ) :
    TraceCarrier →L[ℂ] SymmetricFock.SymFock ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.toContinuousLinearMap Ψ
      map_add' := fun S T ↦ by
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply]
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          smul_apply] }
    ‖Ψ‖
    (fun T ↦ by
      calc
        ‖T.toContinuousLinearMap Ψ‖ ≤ ‖T.toContinuousLinearMap‖ * ‖Ψ‖ :=
          T.toContinuousLinearMap.le_opNorm Ψ
        _ ≤ ‖T‖ * ‖Ψ‖ := mul_le_mul_of_nonneg_right T.norm_toContinuousLinearMap_le (norm_nonneg _)
        _ = ‖Ψ‖ * ‖T‖ := mul_comm _ _)

private theorem cgQuantize_eq_toContinuousLinearMap_integral_carrier {s : ℝ} (hs : s < 0)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    cgQuantize s f =
      (∫ qp : ℝ × ℝ, (f qp : ℂ) •
        (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
          TraceCarrier)).toContinuousLinearMap := by
  have hint_car := integrable_smul_quantizerOp_carrier hs hf
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  have hcomm := (traceCarrierEvalCLM Ψ).integral_comp_comm hint_car
  have hval : traceCarrierEvalCLM Ψ (∫ qp : ℝ × ℝ, (f qp : ℂ) •
        (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
          TraceCarrier)) =
      (∫ qp : ℝ × ℝ, (f qp : ℂ) •
        (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
          TraceCarrier)).toContinuousLinearMap Ψ := rfl
  rw [← hval, ← hcomm, cgQuantize_eq_integral_quantizerOp hs hf Ψ]
  refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
  change (f qp : ℂ) • quantizerOp s (phaseZ qp) Ψ =
    ((f qp : ℂ) • (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
      TraceCarrier)).toContinuousLinearMap Ψ
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply]

/-- For `s < 0` and any integrable `f : ℝ × ℝ → ℝ`, `cgQuantize s f` is trace-class
(`submission.tex:269`). -/
theorem mem_traceClass_cgQuantize_of_neg {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    cgQuantize s f ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  rw [cgQuantize_eq_toContinuousLinearMap_integral_carrier hs hf]
  exact TauCeti.OperatorGauge.Carrier.mem_finiteSubmodule _

/-- Trace-class isometry for `s < 0`: `(cgQuantize s f).operatorTrace = ∫ qp, f qp`
for any integrable `f : ℝ × ℝ → ℝ` (`submission.tex:269`). -/
theorem operatorTrace_cgQuantize_of_neg {s : ℝ} (hs : s < 0) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    (cgQuantize s f).operatorTrace = ((∫ qp : ℝ × ℝ, f qp : ℝ) : ℂ) := by
  have hint_car := integrable_smul_quantizerOp_carrier hs hf
  rw [cgQuantize_eq_toContinuousLinearMap_integral_carrier hs hf,
    ← TauCeti.traceClassTraceCLM_apply _,
    ← (TauCeti.traceClassTraceCLM ℂ (SymmetricFock.SymFock ℂ)).integral_comp_comm hint_car]
  have hcongr : (∫ qp : ℝ × ℝ,
      TauCeti.traceClassTraceCLM ℂ (SymmetricFock.SymFock ℂ) ((f qp : ℂ) •
        (⟨quantizerOp s (phaseZ qp), mem_traceClass_quantizerOp hs (phaseZ qp)⟩ :
          TraceCarrier))) =
      ∫ qp : ℝ × ℝ, (f qp : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun qp ↦ ?_)
    dsimp only
    rw [map_smul, TauCeti.traceClassTraceCLM_apply, smul_eq_mul,
      operatorTrace_quantizerOp hs (phaseZ qp), mul_one]
  rw [hcongr]
  have hcomm := Complex.ofRealCLM.integral_comp_comm hf
  simpa only [Complex.ofRealCLM_apply] using hcomm

end Papers.arxiv_2411_14043
