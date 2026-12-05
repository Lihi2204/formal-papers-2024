module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantia Yarahmadian, Maryam Rahmani,
   Michael Mazzola, "A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain
   Impulse Response from Band-limited Scattering Parameters with Applications", arXiv:2412.09633
   (v1), https://arxiv.org/abs/2412.09633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.Fourier.ContinuousWavelet.Basic
public import PaperLib.Analysis.Fourier.ContinuousWavelet.BoxOperator
public import PaperLib.Analysis.Fourier.ContinuousWavelet.Moyal
public import PaperLib.Analysis.Fourier.ContinuousWavelet.Reconstruction
public import PaperLib.Analysis.Fourier.ContinuousWavelet.TailBounds
public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.Fourier.PaleyWienerSampling
import PaperLib.Analysis.Gabor.Symmetry
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous Wavelet Transform, Scattering Parameters, and Spectral Reconstruction

Formalization of Sections 1–2 and Sections 4–5 (`Spara.png`, `loop2.png`, Eqs (1)–(19)) of
Yarahmadian, Rahmani, and Mazzola (*arXiv:2412.09633v1*) on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Statement discrepancies in Eqs (3), (12), (15)–(16), (19), and Sections 2.2/5.1
are repaired here and refuted by compiling counterexamples in
`Papers/arxiv_2412_09633/ErrataCounterexamples.lean` (see `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2412_09633

open MeasureTheory PaperLib Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ComplexOrder Matrix

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp

private lemma ofReal_sqrt_two_pi_mul_self :
    (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-! ### Section 1: Angular-Frequency Fourier Transform (Eqs (1), (8)) -/

section FourierConventions

/-- `angularFourier f ω = (2π)^{1/2} * bochnerFourier f ω`. -/
theorem angularFourier_eq_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (ω : ℝ) :
    angularFourier f ω = (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * bochnerFourier f ω := by
  rw [angularFourier_def, bochnerFourier_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
    show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one, one_mul]
  exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; congr 2; push_cast; ring)

/-- `(2π)⁻¹ * angularInvFourier F (t : ℂ) = (2π)^{-1/2} * bochnerFourierInv F t`. -/
theorem inv_two_pi_angularInvFourier_eq_inv_sqrt_two_pi_mul_bochnerFourierInv
    (F : ℝ → ℂ) (t : ℝ) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier F (t : ℂ) =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * bochnerFourierInv F t := by
  rw [angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv, ← mul_assoc,
    ← Complex.ofReal_mul, Real.sqrt_eq_rpow]
  congr 2
  rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
  norm_num

/-- For `f ∈ L¹(ℝ) ∩ L²(ℝ)`, `angularFourier f ∈ L²(ℝ)`. -/
theorem memLp_angularFourier_two {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) : MemLp (angularFourier f) 2 volume := by
  rw [show angularFourier f = fun ω ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    bochnerFourier f ω from funext (angularFourier_eq_sqrt_two_pi_mul_bochnerFourier f)]
  simpa only [smul_eq_mul] using (hf.memLp_bochnerFourier_two hf₂).const_mul _

/-- `angularFourier f ω = 𝓕 f ((2π)⁻¹ * ω)`. -/
theorem angularFourier_eq_fourier (f : ℝ → ℂ) (ω : ℝ) :
    angularFourier f ω = 𝓕 f ((2 * Real.pi)⁻¹ * ω) := by
  rw [MeasureTheory.angularFourier_eq_fourier, div_eq_inv_mul, mul_comm]

/-- **Eq (1) (Pointwise Inverse Fourier Reconstruction)**. -/
theorem angularInv_angularFourier_eq {f : ℝ → ℂ}
    (hf : Integrable f volume) (hF : Integrable (angularFourier f) volume)
    {t : ℝ} (ht : ContinuousAt f t) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier (angularFourier f) (t : ℂ) = f t := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_int : Integrable (𝓕 f) volume :=
    (show 𝓕 f = fun x : ℝ ↦ angularFourier f (2 * Real.pi * x) from funext fun x ↦ by
      rw [angularFourier_eq_fourier, inv_mul_cancel_left₀ hpi.ne']) ▸ hF.comp_mul_left' hpi.ne'
  have hchg := Measure.integral_comp_mul_left
    (fun k : ℝ ↦ angularFourier f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
    (2 * Real.pi)
  rw [abs_inv, abs_of_pos hpi, Complex.real_smul] at hchg
  have h1 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier (angularFourier f) (t : ℂ) =
      ∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (Complex.I * (t : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
    rw [angularInvFourier_def, ← hchg]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [angularFourier_eq_fourier, inv_mul_cancel_left₀ hpi.ne']
      congr 2; push_cast; ring)
  have hinv := hf.fourierInv_fourier_eq hF_int ht; rw [Real.fourierInv_eq'] at hinv
  rw [h1, ← hinv]; exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [mul_comm (𝓕 f ξ)]; congr 2
    simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring)

/-- **Eq (1) (Almost-everywhere $L^1 \cap L^2$ Inverse Fourier Reconstruction)**. -/
theorem angularInv_angularFourier_ae {f : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hF : Integrable (angularFourier f) volume) :
    (fun t : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      angularInvFourier (angularFourier f) (t : ℂ)) =ᵐ[volume] f := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbf_mem := hf.memLp_bochnerFourier_two hf₂
  have hbf_int : Integrable (bochnerFourier f) volume := by
    rw [show bochnerFourier f = fun ω ↦ (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      angularFourier f ω from funext fun ω ↦ by
        rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, ← mul_assoc,
          ← Complex.ofReal_mul, ← Real.rpow_add hpi, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
          Real.rpow_zero, Complex.ofReal_one, one_mul]]
    exact hF.const_mul _
  have hlhs : (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hbf_mem.toLp (bochnerFourier f)) =
      hf₂.toLp f := by
    rw [show hbf_mem.toLp (bochnerFourier f) = Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f) from
      Lp.ext (hbf_mem.coeFn_toLp.trans (hf.coeFn_bochnerPlancherelEquiv_toLp hf₂).symm),
      LinearIsometryEquiv.symm_apply_apply]
  have h2 := hbf_int.coeFn_bochnerPlancherelEquiv_symm_toLp hbf_mem; rw [hlhs] at h2
  filter_upwards [h2, hf₂.coeFn_toLp] with t ht1 ht2
  rw [inv_two_pi_angularInvFourier_eq_inv_sqrt_two_pi_mul_bochnerFourierInv, ← ht2, ht1]
  have hbf_inv : bochnerFourierInv (angularFourier f) t =
      (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * bochnerFourierInv (bochnerFourier f) t := by
    rw [bochnerFourierInv_def, bochnerFourierInv_def, Complex.real_smul, Complex.real_smul]
    have hpt : (fun ω : ℝ ↦ Complex.exp ((⟪ω, t⟫_ℝ : ℂ) * Complex.I) • angularFourier f ω) =
        fun ω : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          (Complex.exp ((⟪ω, t⟫_ℝ : ℂ) * Complex.I) • bochnerFourier f ω) := funext fun ω ↦ by
      simp only [smul_eq_mul, angularFourier_eq_sqrt_two_pi_mul_bochnerFourier]; ring
    rw [hpt, integral_smul]
    simp only [smul_eq_mul]; ring
  rw [hbf_inv, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi,
    show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- **Eq (8) (Parseval Identity)**. -/
theorem angularFourier_parseval {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₁₂ : MemLp f₁ 2 volume)
    (hf₂ : Integrable f₂ volume) (hf₂₂ : MemLp f₂ 2 volume) :
    (∫ t : ℝ, f₁ t * starRingEnd ℂ (f₂ t)) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, angularFourier f₁ ω * starRingEnd ℂ (angularFourier f₂ ω) := by
  have hL : (∫ t : ℝ, f₁ t * starRingEnd ℂ (f₂ t)) = ∫ t : ℝ, ⟪f₂ t, f₁ t⟫_ℂ :=
    integral_congr_ae (.of_forall fun t ↦ (RCLike.inner_apply _ _).symm)
  have hR : (∫ ω : ℝ, angularFourier f₁ ω * starRingEnd ℂ (angularFourier f₂ ω)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ ω : ℝ, ⟪bochnerFourier f₂ ω, bochnerFourier f₁ ω⟫_ℂ := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
      angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply, ← ofReal_sqrt_two_pi_mul_self]; ring
  rw [hL, ← hf₂.integral_inner_bochnerFourier_eq hf₂₂ hf₁ hf₁₂, hR, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    Complex.ofReal_one, one_mul]

end FourierConventions

/-! ### Section 2: $N$-Port Scattering Matrix and Impulse Responses (`Spara.png`) -/

section ScatteringMatrix

/-- Frequency-dependent $N$-port scattering matrix `S(ω)`. -/
@[expose] def scatteringMatrix {N : ℕ} (h : Fin N → Fin N → ℝ → ℂ) (ω : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ angularFourier (h i j) ω

theorem scatteringMatrix_def {N : ℕ} (h : Fin N → Fin N → ℝ → ℂ) (ω : ℝ) :
    scatteringMatrix h ω = Matrix.of fun i j ↦ angularFourier (h i j) ω := rfl

@[simp, grind =]
theorem scatteringMatrix_apply {N : ℕ} (h : Fin N → Fin N → ℝ → ℂ) (ω : ℝ) (i j : Fin N) :
    scatteringMatrix h ω i j = angularFourier (h i j) ω := rfl

/-- Unit-port excitation (`Spara.png`): `(S(ω) *ᵥ Pi.single j 1) i = S(ω) i j`. -/
theorem scatteringMatrix_mulVec_single {N : ℕ} (h : Fin N → Fin N → ℝ → ℂ) (ω : ℝ)
    (i j : Fin N) :
    (scatteringMatrix h ω *ᵥ Pi.single j (1 : ℂ)) i = scatteringMatrix h ω i j := by simp

/-- Port-by-port ratio formula (`Spara.png`). -/
theorem scatteringMatrix_eq_div_of_mulVec_single {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (a b : Fin N → ℂ) (j : Fin N) (ha : ∀ k, k ≠ j → a k = 0) (haj : a j ≠ 0)
    (hb : S *ᵥ a = b) (i : Fin N) : S i j = b i / a j := by
  rw [(congrFun hb i).symm, Matrix.mulVec, dotProduct, Finset.sum_eq_single j
    (fun k _ hk ↦ by rw [ha k hk, mul_zero]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  exact (mul_div_cancel_right₀ _ haj).symm

/-- Two-port scattering equations and port-ratio identities matching `Spara.png`. -/
theorem twoPort_scattering_formulas (S : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ)
    (hb : S *ᵥ a = b) :
    (b 0 = S 0 0 * a 0 + S 0 1 * a 1 ∧ b 1 = S 1 0 * a 0 + S 1 1 * a 1) ∧
    (a 1 = 0 → a 0 ≠ 0 → S 0 0 = b 0 / a 0 ∧ S 1 0 = b 1 / a 0) ∧
    (a 0 = 0 → a 1 ≠ 0 → S 0 1 = b 0 / a 1 ∧ S 1 1 = b 1 / a 1) := by
  have hdiv (j : Fin 2) (ha : ∀ k, k ≠ j → a k = 0) (haj : a j ≠ 0) (i : Fin 2) :
      S i j = b i / a j := scatteringMatrix_eq_div_of_mulVec_single S a b j ha haj hb i
  exact ⟨⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hb 0).symm,
    by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hb 1).symm⟩,
   fun h1 h0 ↦ ⟨hdiv 0 (fun k _ ↦ by fin_cases k <;> simp_all) h0 0,
    hdiv 0 (fun k _ ↦ by fin_cases k <;> simp_all) h0 1⟩,
   fun h0 h1 ↦ ⟨hdiv 1 (fun k _ ↦ by fin_cases k <;> simp_all) h1 0,
    hdiv 1 (fun k _ ↦ by fin_cases k <;> simp_all) h1 1⟩⟩

/-- Time-domain reconstruction of port `(i, j)` impulse response from `scatteringMatrix h · i j`. -/
theorem scatteringMatrix_timeDomain_reconstruct {N : ℕ} (h : Fin N → Fin N → ℝ → ℂ)
    (i j : Fin N) (hh : Integrable (h i j) volume)
    (hS : Integrable (fun ω : ℝ ↦ scatteringMatrix h ω i j) volume)
    {t : ℝ} (ht : ContinuousAt (h i j) t) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      angularInvFourier (fun ω : ℝ ↦ scatteringMatrix h ω i j) (t : ℂ) = h i j t :=
  angularInv_angularFourier_eq hh hS ht

end ScatteringMatrix

/-! ### Section 3: Causality, Non-Causal Windows, and Kramers–Kronig (Sec 2.1) -/

section CausalityAndKramersKronig

/-- Hypothetical causality truncation setting negative-time values (`t < 0`) to `0`. -/
@[expose] def causalTrunc (f : ℝ → ℂ) (t : ℝ) : ℂ := if 0 ≤ t then f t else 0

theorem causalTrunc_def (f : ℝ → ℂ) (t : ℝ) :
    causalTrunc f t = if 0 ≤ t then f t else 0 := rfl

@[simp, grind =]
theorem causalTrunc_apply (f : ℝ → ℂ) (t : ℝ) :
    causalTrunc f t = if 0 ≤ t then f t else 0 := rfl

/-- Negative-time truncation changes the spectrum whenever `f ∈ L¹ ∩ L²` is not a.e. causal. -/
theorem angularFourier_causalTrunc_ne_of_not_ae_causal {f : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hnoncausal : ¬ (∀ᵐ t ∂volume, t < 0 → f t = 0)) :
    angularFourier (causalTrunc f) ≠ angularFourier f := by
  intro heq
  have hmeas : AEStronglyMeasurable (causalTrunc f) volume :=
    (hf.aestronglyMeasurable.indicator (measurableSet_Ici (a := (0 : ℝ)))).congr
      (.of_forall fun t ↦ by by_cases ht : 0 ≤ t <;> simp [ht])
  have hle : ∀ t : ℝ, ‖causalTrunc f t‖ ≤ ‖f t‖ := fun t ↦ by by_cases ht : 0 ≤ t <;> simp [ht]
  have hct₁ := hf.mono hmeas (.of_forall hle); have hct₂ := hf₂.mono hmeas (.of_forall hle)
  have hbf : bochnerFourier (causalTrunc f) = bochnerFourier f := by
    ext ω; have hω := congrFun heq ω
    rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
      angularFourier_eq_sqrt_two_pi_mul_bochnerFourier] at hω
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (by positivity) _).ne') hω
  have hpl : Lp.bochnerPlancherelEquiv ℝ ℂ (hct₂.toLp (causalTrunc f)) =
      Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f) := by
    apply Lp.ext; filter_upwards [hct₁.coeFn_bochnerPlancherelEquiv_toLp hct₂,
      hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with ω h1 h2; rw [h1, h2, hbf]
  have hae : causalTrunc f =ᵐ[volume] f := by
    filter_upwards [hct₂.coeFn_toLp, hf₂.coeFn_toLp,
      Lp.ext_iff.mp ((Lp.bochnerPlancherelEquiv ℝ ℂ).injective hpl)] with t h1 h2 h3
    rw [← h1, ← h2, h3]
  apply hnoncausal; filter_upwards [hae] with t ht hneg
  simpa [causalTrunc_apply, not_le.mpr hneg] using ht.symm

/-- Symmetric Hann window of half-width `T`. -/
@[expose] def hannWindow (T t : ℝ) : ℝ :=
  if |t| ≤ T then (1 + Real.cos (Real.pi * t / T)) / 2 else 0

theorem hannWindow_def (T t : ℝ) :
    hannWindow T t = if |t| ≤ T then (1 + Real.cos (Real.pi * t / T)) / 2 else 0 := rfl

/-- Symmetric Bartlett (triangular) window of half-width `T`. -/
@[expose] def bartlettWindow (T t : ℝ) : ℝ := max 0 (1 - |t| / T)

theorem bartlettWindow_def (T t : ℝ) : bartlettWindow T t = max 0 (1 - |t| / T) := rfl

theorem hannWindow_even (T t : ℝ) : hannWindow T (-t) = hannWindow T t := by
  simp only [hannWindow_def, abs_neg, mul_neg, neg_div, Real.cos_neg]

theorem bartlettWindow_even (T t : ℝ) : bartlettWindow T (-t) = bartlettWindow T t := by
  simp only [bartlettWindow_def, abs_neg]

theorem continuous_hannWindow {T : ℝ} (hT : 0 < T) : Continuous (hannWindow T) := by
  change Continuous fun t ↦ if |t| ≤ T then (1 + Real.cos (Real.pi * t / T)) / 2 else 0
  refine continuous_if_le continuous_abs continuous_const ((continuous_const.add
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T))).div_const
    2).continuousOn continuousOn_const fun t ht ↦ ?_
  rcases abs_eq hT.le |>.mp ht with ht_eq | ht_eq
  · rw [ht_eq, show Real.pi * T / T = Real.pi by field_simp [hT.ne'], Real.cos_pi]; norm_num
  · rw [ht_eq, show Real.pi * (-T) / T = -Real.pi by field_simp [hT.ne'], Real.cos_neg,
      Real.cos_pi]; norm_num

theorem continuous_bartlettWindow (T : ℝ) : Continuous (bartlettWindow T) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const T))

theorem hasCompactSupport_hannWindow {T : ℝ} : HasCompactSupport (hannWindow T) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun t ht ↦ by
    by_contra hnot; have hnot' : ¬ |t| ≤ T := fun h ↦ hnot (abs_le.mp h)
    exact Function.mem_support.mp ht (by simp [hannWindow_def, hnot'])

theorem hasCompactSupport_bartlettWindow {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (bartlettWindow T) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun t ht ↦ by
    by_contra hnot
    have h1 : 1 < |t| / T := (one_lt_div hT).mpr (lt_of_not_ge fun h ↦ hnot (abs_le.mp h))
    exact Function.mem_support.mp ht
      (by simpa [bartlettWindow_def] using max_eq_left (by linarith : 1 - |t| / T ≤ 0))

/-- Symmetric Hamming window of half-width `T`. -/
@[expose] def hammingWindow (T t : ℝ) : ℝ :=
  if |t| ≤ T then 27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T) else 0

theorem hammingWindow_def (T t : ℝ) :
    hammingWindow T t =
      if |t| ≤ T then 27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T) else 0 := rfl

theorem hammingWindow_even (T t : ℝ) : hammingWindow T (-t) = hammingWindow T t := by
  simp only [hammingWindow_def, abs_neg, mul_neg, neg_div, Real.cos_neg]

/-- Any even continuous compactly supported window nonzero at `0` has positive energy on `t < 0`. -/
theorem neg_time_energy_pos_of_even_window {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) (hw_even : Function.Even w) (hw0 : w 0 ≠ 0) :
    0 < ∫ t in Set.Iio (0 : ℝ), w t ^ 2 := by
  have hint : Integrable (fun t : ℝ ↦ w t ^ 2) volume :=
    (hw_cont.pow 2).integrable_of_hasCompactSupport (hw_supp.comp_left (zero_pow two_ne_zero))
  have hsymm : ∫ t in Set.Iio (0 : ℝ), w t ^ 2 = ∫ t in Set.Ioi (0 : ℝ), w t ^ 2 := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ ↦ w t ^ 2) (Set.Ioi (0 : ℝ))
    rw [hpre] at hmp
    exact (setIntegral_congr_fun measurableSet_Iio fun t _ ↦ by simp [hw_even t]).trans hmp
  have huniv : ∫ t : ℝ, w t ^ 2 = 2 * ∫ t in Set.Iio (0 : ℝ), w t ^ 2 := by
    rw [← setIntegral_univ, ← Set.Iio_union_Ici,
      setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
        hint.integrableOn hint.integrableOn,
      integral_Ici_eq_integral_Ioi, ← hsymm, two_mul]
  have hpos : 0 < ∫ t : ℝ, w t ^ 2 :=
    (hw_cont.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hw_supp.comp_left (zero_pow two_ne_zero)) (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 hw0)
  linarith

/-- Hann window negative-time energy is strictly positive for `T > 0`. -/
theorem hannWindow_neg_time_energy_pos {T : ℝ} (hT : 0 < T) :
    0 < ∫ t in Set.Iio (0 : ℝ), hannWindow T t ^ 2 :=
  neg_time_energy_pos_of_even_window (continuous_hannWindow hT) hasCompactSupport_hannWindow
    (hannWindow_even T) (by simp [hannWindow_def, hT.le])

/-- Bartlett window negative-time energy is strictly positive for `T > 0`. -/
theorem bartlettWindow_neg_time_energy_pos {T : ℝ} (hT : 0 < T) :
    0 < ∫ t in Set.Iio (0 : ℝ), bartlettWindow T t ^ 2 :=
  neg_time_energy_pos_of_even_window (continuous_bartlettWindow T)
    (hasCompactSupport_bartlettWindow hT) (bartlettWindow_even T) (by simp [bartlettWindow_def])

/-- Hamming window negative-time energy is strictly positive for `T > 0`. -/
theorem hammingWindow_neg_time_energy_pos {T : ℝ} (hT : 0 < T) :
    0 < ∫ t in Set.Iio (0 : ℝ), hammingWindow T t ^ 2 := by
  have hint_all : Integrable (fun t : ℝ ↦ hammingWindow T t ^ 2) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T)) ^ 2)
        (Icc (-T) T) :=
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)))).pow
        2).continuousOn
    have hIcc : IntegrableOn (fun t : ℝ ↦ (27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T)) ^ 2)
        (Icc (-T) T) volume := hcont.integrableOn_Icc
    have heq : (fun t : ℝ ↦ hammingWindow T t ^ 2) =
        (Icc (-T) T).indicator (fun t ↦ (27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T)) ^ 2) := by
      ext t; by_cases ht : t ∈ Icc (-T) T
      · simp [indicator_of_mem ht, hammingWindow_def, abs_le.mpr ht]
      · have hnot : ¬ |t| ≤ T := fun h ↦ ht (abs_le.mp h)
        simp [indicator_of_notMem ht, hammingWindow_def, hnot]
    rw [heq]
    exact hIcc.integrable_indicator measurableSet_Icc
  have hsub : Ioo (-T / 2) 0 ⊆ Iio (0 : ℝ) := fun _ ht ↦ ht.2
  have hlo : ∀ t ∈ Ioo (-T / 2) 0, ((27 / 50 : ℝ) ^ 2) ≤ hammingWindow T t ^ 2 := by
    intro t ht
    have hmem : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcos : 0 ≤ Real.cos (Real.pi * t / T) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · rw [le_div_iff₀ hT]; nlinarith [Real.pi_pos, ht.1]
      · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
          ht.2.le) hT.le).trans (by positivity)
    simp only [hammingWindow_def, hmem, ↓reduceIte]
    have hge : (27 / 50 : ℝ) ≤ 27 / 50 + 23 / 50 * Real.cos (Real.pi * t / T) := by linarith
    exact pow_le_pow_left₀ (by norm_num) hge 2
  have hconst_pos : 0 < ∫ _t in Ioo (-T / 2) 0, ((27 / 50 : ℝ) ^ 2) := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    exact mul_pos (by linarith) (by positivity)
  refine hconst_pos.trans_le ?_
  calc ∫ _t in Ioo (-T / 2) 0, ((27 / 50 : ℝ) ^ 2)
      ≤ ∫ t in Ioo (-T / 2) 0, hammingWindow T t ^ 2 :=
        setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_all.integrableOn
          measurableSet_Ioo hlo
    _ ≤ ∫ t in Iio (0 : ℝ), hammingWindow T t ^ 2 :=
        setIntegral_mono_set hint_all.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
          hsub.eventuallySubset

/-- Multiplying a continuous spectrum `F` by a compactly supported frequency window `W` produces
strictly positive negative-time energy whenever `W ω₀ * F ω₀ ≠ 0`. -/
theorem neg_time_energy_pos_of_bandlimited_freq_window {W F : ℝ → ℂ}
    (hWF_cont : Continuous (fun ω ↦ W ω * F ω))
    (hWF_supp : HasCompactSupport (fun ω ↦ W ω * F ω))
    {ω₀ : ℝ} (hω₀ : W ω₀ * F ω₀ ≠ 0) :
    0 < ∫ t in Set.Iio (0 : ℝ),
      ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier (fun ω ↦ W ω * F ω) (t : ℂ)‖ ^ 2 := by
  let G : ℝ → ℂ := fun ω ↦ W ω * F ω
  let g : ℝ → ℂ := fun t : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier G (t : ℂ)
  have hG_int : Integrable G volume := hWF_cont.integrable_of_hasCompactSupport hWF_supp
  have hG_mem : MemLp G 2 volume := hWF_cont.memLp_of_hasCompactSupport hWF_supp
  obtain ⟨σ, _, hσ⟩ := hWF_supp.exists_pos_le_norm
  have hdiff : Differentiable ℂ (angularInvFourier G) := differentiable_angularInvFourier_of_support
    hG_int (.of_forall fun ω hω ↦ hσ ω (by simpa [Real.norm_eq_abs] using hω.le))
  obtain ⟨t₀, ht₀_neg, hgt₀⟩ : ∃ t < (0 : ℝ), g t ≠ 0 := by
    by_contra hall; push Not at hall
    let z : ℕ → ℂ := fun n ↦ ((-1 - ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have hlim : Tendsto z atTop (𝓝[≠] ((-1 : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))),
      .of_forall fun n heq ↦ by
        have hre := congrArg Complex.re heq; simp only [z, Complex.ofReal_re] at hre
        linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] ((-1 : ℝ) : ℂ), angularInvFourier G w = 0 := by
      refine hlim.frequently (.of_forall fun n ↦ ?_)
      have hg0 := hall (-1 - ((n + 1 : ℕ) : ℝ)⁻¹)
        (by linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity])
      dsimp only [g] at hg0
      exact (mul_eq_zero.mp hg0).resolve_left
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))
    have hzero : angularInvFourier G = 0 :=
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff).eq_of_frequently_eq
        analyticOnNhd_const hfreq
    have hbf0 : ∀ t : ℝ, bochnerFourierInv G t = 0 := fun t ↦ by
      have h1 := congrFun hzero (t : ℂ)
      rw [angularInvFourier_ofReal_eq_sqrt_two_pi_mul_bochnerFourierInv, Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hG0 : G =ᵐ[volume] 0 := by
      have h0_ae : ⇑((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hG_mem.toLp G)) =ᵐ[volume]
          ⇑((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (0 : Lp ℂ 2 volume)) := by
        rw [map_zero]; filter_upwards [hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_mem,
          Lp.coeFn_zero ℂ 2 volume] with t h1 h2; rw [h1, hbf0 t, h2, Pi.zero_apply]
      exact hG_mem.coeFn_toLp.symm.trans (by
        rw [(Lp.bochnerPlancherelEquiv ℝ ℂ).symm.injective (Lp.ext h0_ae)]
        exact Lp.coeFn_zero _ _ _)
    have hG0_res : G =ᵐ[volume.restrict univ] fun _ ↦ (0 : ℂ) := by
      rw [Measure.restrict_univ]; filter_upwards [hG0] with ω hω; exact hω
    exact hω₀ (Measure.eqOn_of_ae_eq hG0_res hWF_cont.continuousOn continuousOn_const
      (by rw [isOpen_univ.interior_eq]; exact subset_closure) (mem_univ ω₀))
  have hg_cont : Continuous g :=
    continuous_const.mul (hdiff.continuous.comp Complex.continuous_ofReal)
  have hg_mem : MemLp g 2 volume := by
    rw [show g = fun t : ℝ ↦ (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * bochnerFourierInv G t
      from funext (inv_two_pi_angularInvFourier_eq_inv_sqrt_two_pi_mul_bochnerFourierInv G)]
    simpa only [smul_eq_mul] using (hG_int.memLp_bochnerFourierInv_two hG_mem).const_mul _
  have hg_sq : IntegrableOn (fun t : ℝ ↦ ‖g t‖ ^ 2) (Iio 0) :=
    ((memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hg_sq]
  exact (((hg_cont.norm.pow 2).isOpen_support).inter isOpen_Iio).measure_pos volume
    ⟨t₀, Function.mem_support.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgt₀)), ht₀_neg⟩

/-- The real part of `angularFourier f` belongs to `L²(ℝ)` when `f ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem memLp_angularFourier_re {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    MemLp (fun ω : ℝ ↦ ((angularFourier f ω).re : ℂ)) 2 volume :=
  (Complex.ofRealCLM.comp Complex.reCLM).comp_memLp' (memLp_angularFourier_two hf hf₂)

/-- The imaginary part of `angularFourier f` belongs to `L²(ℝ)` when `f ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
theorem memLp_angularFourier_im {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    MemLp (fun ω : ℝ ↦ ((angularFourier f ω).im : ℂ)) 2 volume :=
  (Complex.ofRealCLM.comp Complex.imCLM).comp_memLp' (memLp_angularFourier_two hf hf₂)

private lemma rieszTransform_one_real_pres {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : Gabor.IsRealValuedLp g) :
    Gabor.IsRealValuedLp (TauCeti.rieszTransform ℂ (1 : ℝ) g) := by
  rw [Gabor.isRealValuedLp_iff_star_eq_self] at hg ⊢
  let h := TauCeti.rieszTransform ℂ (1 : ℝ) g
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change Lp.fourierTransformₗᵢ ℝ ℂ (star h) = Lp.fourierTransformₗᵢ ℝ ℂ h
  have hF_star : Lp.fourierTransformₗᵢ ℝ ℂ (star h) =
      Gabor.reflectLp (star (Lp.fourierTransformₗᵢ ℝ ℂ h)) := by
    have h1 := Gabor.star_fourierTransform (star h); rw [star_star] at h1
    have h2 := congrArg star h1; rw [star_star, Gabor.star_reflectLp] at h2; exact h2
  rw [hF_star]; conv_rhs => rw [← Gabor.reflectLp_reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ h)]
  congr 1; apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hgF : star (Lp.fourierTransformₗᵢ ℝ ℂ g) =
      Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ g) := by
    simpa [hg] using Gabor.star_fourierTransform g
  have hFh : Lp.fourierTransformₗᵢ ℝ ℂ h =
      TauCeti.rieszSymbolLp (1 : ℝ) • Lp.fourierTransformₗᵢ ℝ ℂ g :=
    TauCeti.fourier_rieszTransform 1 g
  filter_upwards [Lp.coeFn_star (Lp.fourierTransformₗᵢ ℝ ℂ h),
    Gabor.coeFn_reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ h),
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (Lp.fourierTransformₗᵢ ℝ ℂ g),
    hqmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
      (Lp.fourierTransformₗᵢ ℝ ℂ g)),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hqmp.ae_eq_comp (TauCeti.coeFn_rieszSymbolLp (1 : ℝ)),
    Lp.coeFn_star (Lp.fourierTransformₗᵢ ℝ ℂ g),
    show ⇑(star (Lp.fourierTransformₗᵢ ℝ ℂ g)) =ᵐ[volume]
      ⇑(Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ g)) from by rw [hgF],
    Gabor.coeFn_reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ g)] with ξ h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Function.comp_apply] at h4 h6
  rw [h1, Pi.star_apply, h2, Gabor.reflectFun_apply]
  change starRingEnd ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) ξ) =
    (Lp.fourierTransformₗᵢ ℝ ℂ h : ℝ → ℂ) (-ξ)
  rw [hFh, h3, h4]; simp only [smul_eq_mul, Pi.mul_apply, map_mul, h5, h6]
  have hFg_sym : starRingEnd ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) ξ) =
      (Lp.fourierTransformₗᵢ ℝ ℂ g : ℝ → ℂ) (-ξ) := by
    simpa [Pi.star_apply, Gabor.reflectFun_apply] using h7.symm.trans (h8.trans h9)
  have hsym : starRingEnd ℂ (TauCeti.rieszSymbol (1 : ℝ) ξ) =
      TauCeti.rieszSymbol (1 : ℝ) (-ξ) := by
    rw [TauCeti.rieszSymbol_apply, TauCeti.rieszSymbol_apply, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]; simp [neg_div]
  rw [hsym, hFg_sym]

/-- **General $L^2(\mathbb{R})$ Kramers–Kronig Theorem (Section 2.1, Eqs (2)–(3) corrected)**:
for any causal signal `f ∈ L¹(ℝ) ∩ L²(ℝ)`, `R₁ F_Lp = i • F_Lp`, `R₁ v_Lp = u_Lp` (Eq (2)),
and `R₁ u_Lp = -v_Lp` (corrected Eq (3) sign). -/
theorem kramersKronig_rieszTransform_of_causal {f : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hcausal : ∀ᵐ t ∂volume, t < 0 → f t = 0) :
    let F_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • (Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f))
    let u_Lp : Lp ℂ 2 (volume : Measure ℝ) := (memLp_angularFourier_re hf hf₂).toLp _
    let v_Lp : Lp ℂ 2 (volume : Measure ℝ) := (memLp_angularFourier_im hf hf₂).toLp _
    TauCeti.rieszTransform ℂ (1 : ℝ) F_Lp = Complex.I • F_Lp ∧
      TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp = u_Lp ∧
      TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp = -v_Lp := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let F_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
    (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • (Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f))
  have hF_coe : (⇑F_Lp : ℝ → ℂ) =ᵐ[volume] angularFourier f := by
    filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
        (Lp.bochnerPlancherelEquiv ℝ ℂ (hf₂.toLp f)),
      hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, angularFourier_eq_sqrt_two_pi_mul_bochnerFourier]
  have hF_fourier : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ F_Lp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * f (-(2 * Real.pi) * ξ) := by
    have heq : Lp.fourierTransformₗᵢ ℝ ℂ F_Lp = (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi) hpi.ne'
          (Gabor.reflectLp (hf₂.toLp f)) := by
      dsimp only [F_Lp]
      simp only [LinearIsometryEquiv.map_smul, Lp.bochnerPlancherelEquiv_def,
        LinearIsometryEquiv.trans_apply, Lp.fourierTransform_dilateLinearIsometryEquiv, inv_inv,
        Gabor.fourierTransform_fourierTransform_eq_reflectLp]
    rw [heq]
    have hq₁ := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hpi.ne'
    have hq₂ := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi) hpi.ne' (Gabor.reflectLp (hf₂.toLp f))),
      Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) hpi.ne' (Gabor.reflectLp (hf₂.toLp f)),
      hq₁.ae_eq_comp (Gabor.coeFn_reflectLp (hf₂.toLp f)),
      hq₁.ae_eq_comp (hq₂.ae_eq_comp hf₂.coeFn_toLp)] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    simp only [Function.comp_apply, Module.finrank_self ℝ, Nat.cast_one, abs_of_pos hpi,
      smul_eq_mul, Complex.real_smul, Gabor.reflectFun_apply] at h3 h4 ⊢
    rw [h3, h4, ← mul_assoc, ofReal_sqrt_two_pi_mul_self, neg_mul]
  have hR1F : TauCeti.rieszTransform ℂ (1 : ℝ) F_Lp = Complex.I • F_Lp := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    change 𝓕 (TauCeti.rieszTransform ℂ (1 : ℝ) F_Lp) =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.I • F_Lp)
    rw [TauCeti.fourier_rieszTransform, LinearIsometryEquiv.map_smul]; apply Lp.ext
    have hqmp :=
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (by linarith : -(2 * Real.pi) ≠ 0)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
        (Lp.fourierTransformₗᵢ ℝ ℂ F_Lp),
      Lp.coeFn_smul Complex.I (Lp.fourierTransformₗᵢ ℝ ℂ F_Lp),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hF_fourier, hqmp.ae hcausal, ae_ne_zero_real]
      with ξ h1 h2 h3 h4 h5 hξ0
    change (⇑(TauCeti.rieszSymbolLp (1 : ℝ) • 𝓕 F_Lp) : ℝ → ℂ) ξ =
      TauCeti.rieszSymbolLp (1 : ℝ) ξ • (⇑(Lp.fourierTransformₗᵢ ℝ ℂ F_Lp) : ℝ → ℂ) ξ at h1
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3, TauCeti.rieszSymbol_apply]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hξ0 with hneg | hpos
    · rw [abs_of_neg hneg, div_neg, div_self hneg.ne, Complex.ofReal_neg, Complex.ofReal_one,
        mul_neg_one, neg_neg]
    · have hf0 : f (-(2 * Real.pi) * ξ) = 0 :=
        h5 (by simpa [smul_eq_mul] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpi) hpos)
      rw [h4, hf0, mul_zero, mul_zero, mul_zero]
  have hu_mem := memLp_angularFourier_re hf hf₂
  have hv_mem := memLp_angularFourier_im hf hf₂
  let u_Lp : Lp ℂ 2 (volume : Measure ℝ) := hu_mem.toLp _
  let v_Lp : Lp ℂ 2 (volume : Measure ℝ) := hv_mem.toLp _
  have hu_real : Gabor.IsRealValuedLp u_Lp := by
    rw [Gabor.isRealValuedLp_iff]; filter_upwards [hu_mem.coeFn_toLp] with ω hω
    rw [hω, Complex.ofReal_im]
  have hv_real : Gabor.IsRealValuedLp v_Lp := by
    rw [Gabor.isRealValuedLp_iff]; filter_upwards [hv_mem.coeFn_toLp] with ω hω
    rw [hω, Complex.ofReal_im]
  have hF_split : F_Lp = u_Lp + Complex.I • v_Lp := by
    apply Lp.ext; filter_upwards [hF_coe, Lp.coeFn_add u_Lp (Complex.I • v_Lp),
      Lp.coeFn_smul Complex.I v_Lp, hu_mem.coeFn_toLp, hv_mem.coeFn_toLp] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hsplit_eq : TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp +
      Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp = -v_Lp + Complex.I • u_Lp := by
    calc TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp + Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp
        = TauCeti.rieszTransform ℂ (1 : ℝ) (u_Lp + Complex.I • v_Lp) := by rw [map_add, map_smul]
      _ = Complex.I • (u_Lp + Complex.I • v_Lp) := by rw [← hF_split, hR1F]
      _ = -v_Lp + Complex.I • u_Lp := by
          rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have hu_eq : TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp = -v_Lp := by
    apply Lp.ext
    filter_upwards [Lp.ext_iff.mp hsplit_eq,
      Lp.coeFn_add (TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp)
        (Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp),
      Lp.coeFn_smul Complex.I (TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp),
      Lp.coeFn_add (-v_Lp) (Complex.I • u_Lp), Lp.coeFn_neg v_Lp, Lp.coeFn_smul Complex.I u_Lp,
      Gabor.isRealValuedLp_iff.mp (rieszTransform_one_real_pres hu_real),
      Gabor.isRealValuedLp_iff.mp (rieszTransform_one_real_pres hv_real),
      Gabor.isRealValuedLp_iff.mp hu_real, Gabor.isRealValuedLp_iff.mp hv_real]
      with ω hpt h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, Pi.neg_apply,
      h5, Pi.smul_apply, smul_eq_mul] at hpt
    have hre := congrArg Complex.re hpt
    simp only [Complex.add_re, Complex.I_mul_re, Complex.neg_re, h7, neg_zero, add_zero, h8] at hre
    exact Complex.ext (by rw [h4, Pi.neg_apply, Complex.neg_re]; exact hre)
      (by rw [h6, h4, Pi.neg_apply, Complex.neg_im, h9, neg_zero])
  have hv_eq : TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp = u_Lp := by
    rw [hu_eq] at hsplit_eq
    simpa [smul_smul, Complex.I_mul_I] using congrArg (-Complex.I • ·) (add_left_cancel hsplit_eq)
  exact ⟨hR1F, hv_eq, hu_eq⟩

/-- Sign behavior of `Complex.hilbertTransformPV` on an even antitone smooth test function. -/
theorem hilbertTransformPV_even_odd_sign {u : ℝ → ℝ} (hsu : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (heven : Function.Even u)
    (hanti : AntitoneOn u (Ici (0 : ℝ))) (h0 : 0 < u 0) {s : ℝ} (hs : 0 < s) :
    0 < (Complex.hilbertTransformPV (fun x ↦ (u x : ℂ)) s).re ∧
      (Complex.hilbertTransformPV (fun x ↦ (u x : ℂ)) (-s)).re < 0 := by
  have hpos := Complex.hilbertTransformPV_re_pos_of_even_antitone hsu hu heven hanti h0 hs
  have hneg := Complex.hilbertTransformPV_even_neg (hsu.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hu) (fun x ↦ congrArg Complex.ofReal (heven x)) s
  dsimp only [Function.comp_def] at hneg
  exact ⟨hpos, by rw [hneg, Complex.neg_re, neg_lt_zero]; exact hpos⟩

/-- Concrete causal exponential signal `f₀(t) = exp(-t) 1_{t ≥ 0}`. -/
@[expose] def causalExpSignal (t : ℝ) : ℂ := if 0 ≤ t then (Real.exp (-t) : ℂ) else 0

theorem causalExpSignal_def (t : ℝ) :
    causalExpSignal t = if 0 ≤ t then (Real.exp (-t) : ℂ) else 0 := rfl

@[simp, grind =]
theorem causalExpSignal_apply (t : ℝ) :
    causalExpSignal t = if 0 ≤ t then (Real.exp (-t) : ℂ) else 0 := rfl

/-- Real part `u₀(ω) = (1 + ω²)^{-1}` of the causal exponential spectrum. -/
@[expose] def causalExpRealSpec (ω : ℝ) : ℝ := (1 + ω ^ 2)⁻¹

theorem causalExpRealSpec_def (ω : ℝ) : causalExpRealSpec ω = (1 + ω ^ 2)⁻¹ := rfl

/-- Imaginary part `v₀(ω) = -ω / (1 + ω²)` of the causal exponential spectrum. -/
@[expose] def causalExpImagSpec (ω : ℝ) : ℝ := -ω / (1 + ω ^ 2)

theorem causalExpImagSpec_def (ω : ℝ) : causalExpImagSpec ω = -ω / (1 + ω ^ 2) := rfl

theorem integrable_causalExpSignal : Integrable causalExpSignal volume := by
  have heq : causalExpSignal = (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [ht]
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact Complex.ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi 0)

theorem memLp_causalExpSignal : MemLp causalExpSignal 2 volume := by
  have hmeas := integrable_causalExpSignal.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine integrable_causalExpSignal.norm.mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]; by_cases ht : 0 ≤ t
  · simp only [causalExpSignal_apply, ht, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  · simp [ht]

/-- Exact spectrum `angularFourier causalExpSignal ω = (1 + iω)⁻¹`. -/
theorem angularFourier_causalExpSignal (ω : ℝ) :
    angularFourier causalExpSignal ω = (1 + Complex.I * (ω : ℂ))⁻¹ ∧
      (angularFourier causalExpSignal ω).re = causalExpRealSpec ω ∧
      (angularFourier causalExpSignal ω).im = causalExpImagSpec ω := by
  let c : ℂ := 1 + Complex.I * (ω : ℂ)
  have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [c] at this
  have h1 : angularFourier causalExpSignal ω =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-c * (t : ℂ)) := by
    rw [angularFourier_def]
    have heq : (fun t : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) *
          causalExpSignal t) =
        (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ))) := by
      ext t; by_cases ht : 0 ≤ t
      · simp only [causalExpSignal_apply, ht, ↓reduceIte, indicator_of_mem (mem_Ici.mpr ht),
          Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [c]; push_cast; ring
      · simp [ht]
    rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Complex.exp (-c * (t : ℂ)) / c)
        (Complex.exp (-c * (t : ℂ))) t := fun t _ ↦ by
    refine (((Complex.hasDerivAt_exp (-c * (t : ℂ))).comp t
      (by simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (-c))).neg.div_const c).congr_deriv
      (by simp [mul_div_cancel_right₀ _ hc_ne])
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ))) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).mono' (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; simp [Complex.norm_exp, c])
  have htend : Tendsto (fun t : ℝ ↦ -Complex.exp (-c * (t : ℂ)) / c) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hpt : (fun t : ℝ ↦ ‖-Complex.exp (-c * (t : ℂ)) / c‖) =
        fun t : ℝ ↦ Real.exp (-t) * ‖c‖⁻¹ := by
      ext t; rw [norm_div, norm_neg, Complex.norm_exp,
        show (-c * (t : ℂ)).re = -t by simp [c], div_eq_mul_inv]
    rw [hpt]; simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖c‖⁻¹)
  have hF : angularFourier causalExpSignal ω = c⁻¹ := by
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg] at hval
    rw [h1, hval, one_div]
  have hns : Complex.normSq c = 1 + ω ^ 2 := by simp [c, Complex.normSq_apply, sq]
  exact ⟨hF, by rw [hF, Complex.inv_re, hns]; simp [c, causalExpRealSpec_def],
    by rw [hF, Complex.inv_im, hns]; simp [c, causalExpImagSpec_def, neg_div]⟩

/-- Instantiation of `kramersKronig_rieszTransform_of_causal` on `causalExpSignal`. -/
theorem kramersKronig_rieszTransform_causalExpSignal :
    let u_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_angularFourier_re integrable_causalExpSignal memLp_causalExpSignal).toLp _
    let v_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_angularFourier_im integrable_causalExpSignal memLp_causalExpSignal).toLp _
    TauCeti.rieszTransform ℂ (1 : ℝ) v_Lp = u_Lp ∧
      TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp = -v_Lp :=
  let hkk := kramersKronig_rieszTransform_of_causal integrable_causalExpSignal
    memLp_causalExpSignal (.of_forall fun _ ht ↦ by simp [not_le.mpr ht])
  ⟨hkk.2.1, hkk.2.2⟩

end CausalityAndKramersKronig

/-! ### Section 4: Passivity and Operator-Norm Normalization (Sec 2.2) -/

section Passivity

/-- Energy passivity of an $N$-port scattering matrix `S`: `‖S a‖₂ ≤ ‖a‖₂` for all `a ∈ ℂ^N`. -/
@[expose] def IsPassiveScattering {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ a : EuclideanSpace ℂ (Fin N), ‖Matrix.toEuclideanLin S a‖ ≤ ‖a‖

@[simp] theorem isPassiveScattering_iff {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    IsPassiveScattering S ↔
      ∀ a : EuclideanSpace ℂ (Fin N), ‖Matrix.toEuclideanLin S a‖ ≤ ‖a‖ := Iff.rfl

private lemma quad_one_sub_conjTranspose_mul_self {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (a : EuclideanSpace ℂ (Fin N)) :
    star (WithLp.ofLp a) ⬝ᵥ ((1 - Sᴴ * S) *ᵥ WithLp.ofLp a) =
      ((‖a‖ ^ 2 - ‖Matrix.toEuclideanLin S a‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star (WithLp.ofLp a) ⬝ᵥ ((1 - Sᴴ * S) *ᵥ WithLp.ofLp a) =
      ⟪a, Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (1 - Sᴴ * S) a⟫_ℂ := by
    rw [Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [h1, map_sub, map_one, map_mul, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_sub_right, ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Matrix.toEuclideanCLM_apply]
  push_cast; rfl

/-- Energy passivity holds iff `I - Sᴴ S` is positive semidefinite. -/
theorem isPassiveScattering_iff_posSemidef {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    IsPassiveScattering S ↔ (1 - Sᴴ * S).PosSemidef := by
  rw [isPassiveScattering_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hpass ↦ ⟨Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self S),
      fun x ↦ ?_⟩, fun ⟨_, hpsd⟩ a ↦ ?_⟩
  · rw [quad_one_sub_conjTranspose_mul_self S (WithLp.toLp 2 x),
      show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm, Complex.real_le_real,
      sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpass (WithLp.toLp 2 x)) 2
  · have hquad := hpsd (WithLp.ofLp a)
    rw [quad_one_sub_conjTranspose_mul_self S a,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm, Complex.real_le_real,
      sub_nonneg] at hquad
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hquad

/-- Equivalence between `IsPassiveScattering S` and `‖Matrix.toEuclideanCLM S‖ ≤ 1`. -/
theorem isPassiveScattering_iff_opNorm_le_one {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    IsPassiveScattering S ↔ ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S‖ ≤ 1 := by
  refine ⟨fun h ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
    by simpa [Matrix.toEuclideanCLM_apply] using h a, fun h a ↦ ?_⟩
  calc ‖Matrix.toEuclideanLin S a‖
        = ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S a‖ := by rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S‖ * ‖a‖ :=
          (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S).le_opNorm a
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h (norm_nonneg a)
      _ = ‖a‖ := one_mul _

open scoped Matrix.Norms.L2Operator in
/-- **Positive spectral passivity theorem for normal matrices (Sec 2.2)**:
if `Sᴴ * S = S * Sᴴ` and every eigenvalue `μ` of `S` satisfies `‖μ‖ ≤ 1`, then
`IsPassiveScattering S`. -/
theorem isPassiveScattering_of_isStarNormal_of_eigenvalues_norm_le_one {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℂ} (hnorm : Sᴴ * S = S * Sᴴ)
    (heigs : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin S) μ → ‖μ‖ ≤ 1) :
    IsPassiveScattering S := by
  rw [isPassiveScattering_iff_opNorm_le_one]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (EuclideanSpace ℂ (Fin 0)) := inferInstance
    rw [show Matrix.toEuclideanCLM (n := Fin 0) (𝕜 := ℂ) S = 0 from Subsingleton.elim _ _,
      norm_zero]; exact zero_le_one
  · have : NeZero N := ⟨hN.ne'⟩
    have : IsStarNormal S := ⟨by rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, hnorm]⟩
    obtain ⟨μ, hμ_spec, hμ_norm⟩ := spectrum.exists_nnNorm_eq_spectralRadius S
    rw [IsStarNormal.spectralRadius_eq_nnNorm S, ENNReal.coe_inj] at hμ_norm
    have hμ_eig : Module.End.HasEigenvalue (Matrix.toEuclideanLin S) μ := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        ← ContinuousLinearMap.spectrum_eq,
        AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) S]
      exact hμ_spec
    rw [Matrix.l2_opNorm_toEuclideanCLM, show ‖S‖ = ‖μ‖ from (congrArg NNReal.toReal hμ_norm).symm]
    exact heigs μ hμ_eig

/-- Operator-norm passivity scaling `S / max ‖S‖_op 1` (without dividing by zero). -/
@[expose] def normalizePassiveScattering {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((max ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S‖ 1 : ℝ) : ℂ)⁻¹ • S

theorem normalizePassiveScattering_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) :
    normalizePassiveScattering S =
      ((max ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) S‖ 1 : ℝ) : ℂ)⁻¹ • S := rfl

theorem isPassiveScattering_normalizePassiveScattering {N : ℕ}
    (S : Matrix (Fin N) (Fin N) ℂ) :
    IsPassiveScattering (normalizePassiveScattering S) := by
  rw [isPassiveScattering_iff_opNorm_le_one, normalizePassiveScattering_def,
    map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_le_one₀ (by positivity)]
  exact le_max_left _ _

theorem normalizePassiveScattering_eq_self {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : IsPassiveScattering S) : normalizePassiveScattering S = S := by
  rw [isPassiveScattering_iff_opNorm_le_one] at hS
  simp [normalizePassiveScattering_def, max_eq_right hS]

end Passivity

/-! ### Section 5: Time-Delay Phase Factor and $L^2$ Invariance (Sec 2.3) -/

section TimeDelay

/-- Time-shift phase-factor identity for `bochnerFourier`. -/
theorem bochnerFourier_translate (f : ℝ → ℂ) (τ ω : ℝ) :
    bochnerFourier (fun t : ℝ ↦ f (t - τ)) ω =
      Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ)) * bochnerFourier f ω := by
  rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm]; congr 1
  have heq : (fun t : ℝ ↦ Complex.exp (-(ω * t : ℝ) * Complex.I) * f (t - τ)) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ)) *
        (Complex.exp (-(ω * (t - τ) : ℝ) * Complex.I) * f (t - τ)) := by
    ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ Complex.exp (-(ω * t : ℝ) * Complex.I) * f t) τ]

/-- Time-shift phase-factor identity for `angularFourier`. -/
theorem angularFourier_translate (f : ℝ → ℂ) (τ ω : ℝ) :
    angularFourier (fun t : ℝ ↦ f (t - τ)) ω =
      Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ)) * angularFourier f ω := by
  rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
    angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, bochnerFourier_translate]; ring

/-- Time-shift preserves $L^2(\mathbb{R})$ norm. -/
theorem eLpNorm_translate_two {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (τ : ℝ) :
    eLpNorm (fun t : ℝ ↦ f (t - τ)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right volume τ)

end TimeDelay

/-! ### Section 6: Wavelet–Fourier Diagram and Continuous Wavelet Theory (Secs 4–5) -/

section ContinuousWaveletTheory

/-- **Time-Frequency Localization Obstruction (Sec 5)**. -/
theorem eq_zero_of_compactSupport_time_and_fourier {f : ℝ → ℂ}
    (hf : Integrable f volume) (hsupp : HasCompactSupport f)
    (hband : ∃ Ω : ℝ, ∀ ω : ℝ, Ω < |ω| → angularFourier f ω = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨Ω, hΩ⟩ := hband
  refine ae_eq_zero_of_compactSupport_time_and_fourier hf hsupp ⟨Ω, fun ω hω ↦ ?_⟩
  have h1 := hΩ ω hω; rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier] at h1
  exact (mul_eq_zero.mp h1).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')

/-- Continuous pointwise form of the time-frequency obstruction (`f = 0`). -/
theorem eq_zero_of_continuous_compactSupport_time_and_fourier {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hsupp : HasCompactSupport f)
    (hband : ∃ Ω : ℝ, ∀ ω : ℝ, Ω < |ω| → angularFourier f ω = 0) : f = 0 := by
  have hae : f =ᵐ[volume.restrict univ] fun _ ↦ (0 : ℂ) := by
    rw [Measure.restrict_univ]
    exact eq_zero_of_compactSupport_time_and_fourier
      (hf_cont.integrable_of_hasCompactSupport hsupp) hsupp hband
  ext t; exact Measure.eqOn_of_ae_eq hae hf_cont.continuousOn continuousOn_const
    (by rw [isOpen_univ.interior_eq]; exact subset_closure) (mem_univ t)

/-- Eq (7) admissibility constant expressed in terms of `angularFourier`. -/
theorem waveletAdmissibilityConst_eq_inv_two_pi_mul_angularFourier (ψ : ℝ → ℂ) :
    waveletAdmissibilityConst ψ =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖angularFourier ψ ω‖ ^ 2 / |ω| :=
  MeasureTheory.waveletAdmissibilityConst_eq_inv_two_pi_mul_angularFourier ψ

/-- Concrete admissible wavelet witness `t ↦ (Real.bandlimitedTest t : ℂ)`. -/
theorem isAdmissibleWavelet_bandlimitedTest :
    IsAdmissibleWavelet (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) :=
  MeasureTheory.isAdmissibleWavelet_bandlimitedTest

/-- `Real.bandlimitedTest` is admissible yet lacks compact support in time. -/
theorem not_hasCompactSupport_bandlimitedTest :
    ¬ HasCompactSupport (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) := by
  intro hsupp
  let ψ : ℝ → ℂ := fun t ↦ (Real.bandlimitedTest t : ℂ)
  have hψ_cont : Continuous ψ :=
    Complex.continuous_ofReal.comp (Real.contDiff_bandlimitedTest (n := 0)).continuous
  have h0 : ψ = 0 := eq_zero_of_continuous_compactSupport_time_and_fourier hψ_cont hsupp
    ⟨1, fun ω hω ↦ by
      rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, bochnerFourier_bandlimitedTest,
        Real.bandlimitedTestHat_eq_zero_of_not_mem (fun h ↦ by linarith [h.2])]
      simp⟩
  have hpos := isAdmissibleWavelet_bandlimitedTest.pos_admissibilityConst
  rw [show (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) = 0 from h0,
    waveletAdmissibilityConst_def] at hpos
  simp at hpos

/-- The `WaFou` operator (`loop2.png`, Eq (18)):
`(2π)⁻¹ ∫ F(ω) √|a| exp(i b ω) conj(Ψ(a ω)) dω`. -/
@[expose] def waFouTransform (Ψ F : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ∫ ω : ℝ, F ω * (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
      starRingEnd ℂ (Ψ (a * ω))

theorem waFouTransform_def (Ψ F : ℝ → ℂ) (a b : ℝ) :
    waFouTransform Ψ F a b =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, F ω * (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
          starRingEnd ℂ (Ψ (a * ω)) := rfl

/-- **Eqs (9) & (18) (`WaFou` bridge)**: `cwt ψ f a b = waFouTransform Ψ F a b`. -/
theorem cwt_eq_angularFourier {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hψ₂ : MemLp ψ 2 volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    cwt ψ f a b = waFouTransform (angularFourier ψ) (angularFourier f) a b := by
  rw [cwt_eq_bochnerFourier hf hf₂ hψ hψ₂ ha b, waFouTransform_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
    angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
    show Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) =
      Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring]
  have hid : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Complex.ofReal_one]
  calc bochnerFourier f ω * (Real.sqrt |a| : ℂ) *
        Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ (bochnerFourier ψ (a * ω))
      = ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * _ := by rw [hid, one_mul]
    _ = ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
        _ := by rw [ofReal_sqrt_two_pi_mul_self]
    _ = _ := by ring

/-- Positive-scale bridge to `Gabor.waveletTransform` (note `(b, a)` argument order). -/
theorem cwt_eq_gabor_waveletTransform (ψ f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cwt ψ f a b = Gabor.waveletTransform ψ f b a :=
  MeasureTheory.cwt_eq_gabor_waveletTransform ψ f ha b

/-- **Theorem 1 (Eqs (10)–(11), Full $L^2(\mathbb{R})$ Calderón–Moyal Orthogonality)**:
for all `f, g ∈ L²(ℝ)` and any `L²`-admissible wavelet `ψ` (requiring no `L¹` hypotheses). -/
theorem cwtLp_moyal_orthogonality {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hadm : IsAdmissibleWaveletLp ψ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ a : ℝ, (∫ b : ℝ, cwtLp ψ f a b * starRingEnd ℂ (cwtLp ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConstLp ψ : ℝ) : ℂ) * ⟪g, f⟫_ℂ :=
  MeasureTheory.cwtLp_moyal_orthogonality hadm f g

/-- **Full $L^2(\mathbb{R})$ Calderón–Moyal Energy Identity** (requiring no `L¹` hypotheses). -/
theorem cwtLp_moyal_energy {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hadm : IsAdmissibleWaveletLp ψ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwtLp ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConstLp ψ) * ‖f‖ ^ 2 :=
  MeasureTheory.cwtLp_moyal_energy hadm f

/-- **Theorem 1 (Eqs (10)–(11), Function-Level Full-$L^2(\mathbb{R})$ Calderón–Moyal
Orthogonality)**: for all `f, g, ψ ∈ L²(ℝ)` with `IsAdmissibleWaveletLp (hψ₂.toLp ψ)`
(requiring no `L¹` hypotheses). -/
theorem cwt_moyal_orthogonality_memLp {f g ψ : ℝ → ℂ}
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (hψ₂ : MemLp ψ 2 volume)
    (hadm : IsAdmissibleWaveletLp (hψ₂.toLp ψ)) :
    ∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConstLp (hψ₂.toLp ψ) : ℝ) : ℂ) *
        ∫ t : ℝ, f t * starRingEnd ℂ (g t) :=
  MeasureTheory.cwt_moyal_orthogonality_memLp hf₂ hg₂ hψ₂ hadm

/-- **Function-Level Full-$L^2(\mathbb{R})$ Calderón–Moyal Energy Identity** (requiring no `L¹`
hypotheses). -/
theorem cwt_moyal_energy_memLp {f ψ : ℝ → ℂ}
    (hf₂ : MemLp f 2 volume) (hψ₂ : MemLp ψ 2 volume)
    (hadm : IsAdmissibleWaveletLp (hψ₂.toLp ψ)) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConstLp (hψ₂.toLp ψ)) * ∫ t : ℝ, ‖f t‖ ^ 2 :=
  MeasureTheory.cwt_moyal_energy_memLp hf₂ hψ₂ hadm

/-- **Theorem 1 ($L^1 \cap L^2$ form with pointwise `waveletAdmissibilityConst`)**. -/
theorem cwt_moyal_orthogonality {f g ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    ∫ a : ℝ, (∫ b : ℝ, cwt ψ f a b * starRingEnd ℂ (cwt ψ g a b)) / (a ^ 2 : ℂ) =
      ((2 * Real.pi * waveletAdmissibilityConst ψ : ℝ) : ℂ) *
        ∫ t : ℝ, f t * starRingEnd ℂ (g t) :=
  MeasureTheory.cwt_moyal_orthogonality hf hf₂ hg hg₂ hψ hadm

/-- **Calderón–Moyal energy identity ($L^1 \cap L^2$ form)**. -/
theorem cwt_moyal_energy {f ψ : ℝ → ℂ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ f a b‖ ^ 2) / a ^ 2 =
      (2 * Real.pi * waveletAdmissibilityConst ψ) * ∫ t : ℝ, ‖f t‖ ^ 2 :=
  MeasureTheory.cwt_moyal_energy hf hf₂ hψ hadm

/-- **Eq (13) (Box Scale-Translation Measure)**:
`∬_{A₁ ≤ |a| ≤ A₂, |b| ≤ B} a⁻² da db = 4 B (A₁⁻¹ - A₂⁻¹)` for `0 < A₁ ≤ A₂` and `0 ≤ B`. -/
theorem cwtBox_scale_trans_integral_eq {A₁ A₂ B : ℝ} (hA₁ : 0 < A₁) (hA₁₂ : A₁ ≤ A₂)
    (hB : 0 ≤ B) :
    ∫ p : ℝ × ℝ in {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B}, (p.1 ^ 2)⁻¹ =
      4 * B * (A₁⁻¹ - A₂⁻¹) := by
  have hset : {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B} =
      cwtScaleShell A₁ A₂ ×ˢ Set.Icc (-B) B := by
    ext p; simp only [mem_ofPred_eq, mem_prod, cwtScaleShell_def, mem_Icc, abs_le, and_assoc]
  have hshell : cwtScaleShell A₁ A₂ = Set.Icc (-A₂) (-A₁) ∪ Set.Icc A₁ A₂ := by
    ext a; simp only [cwtScaleShell_def, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (⟨_, h2⟩ | h)
      · linarith
      · exact h
    · rw [abs_of_neg ha]
      refine ⟨fun h ↦ Or.inl ⟨by linarith, by linarith⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith
  have hdisj : Disjoint (Set.Icc (-A₂) (-A₁)) (Set.Icc A₁ A₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hint_pos : IntegrableOn (fun a : ℝ ↦ (a ^ 2)⁻¹) (Set.Icc A₁ A₂) volume :=
    ((continuous_pow 2).continuousOn.inv₀ fun a (ha : a ∈ Set.Icc A₁ A₂) ↦
      pow_ne_zero 2 (hA₁.trans_le ha.1).ne').integrableOn_Icc
  have hint_neg : IntegrableOn (fun a : ℝ ↦ (a ^ 2)⁻¹) (Set.Icc (-A₂) (-A₁)) volume :=
    ((continuous_pow 2).continuousOn.inv₀ fun a (ha : a ∈ Set.Icc (-A₂) (-A₁)) ↦
      pow_ne_zero 2 (by linarith [ha.2])).integrableOn_Icc
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := fun x hx ↦
    ((hasDerivAt_inv hx).neg).congr_deriv (neg_neg _)
  have hI_pos : ∫ a in Set.Icc A₁ A₂, (a ^ 2)⁻¹ = A₁⁻¹ - A₂⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA₁₂,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (by
        rw [uIcc_of_le hA₁₂] at hx; linarith [hx.1]))
        (uIcc_of_le hA₁₂ ▸ hint_pos).intervalIntegrable]
    ring
  have hI_neg : ∫ a in Set.Icc (-A₂) (-A₁), (a ^ 2)⁻¹ = A₁⁻¹ - A₂⁻¹ := by
    have hle : -A₂ ≤ -A₁ := by linarith
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (by
        rw [uIcc_of_le hle] at hx; linarith [hx.2])) (uIcc_of_le hle ▸ hint_neg).intervalIntegrable]
    ring
  have hshell_int : ∫ a in cwtScaleShell A₁ A₂, (a ^ 2)⁻¹ = 2 * (A₁⁻¹ - A₂⁻¹) := by
    rw [hshell, setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos, hI_neg, hI_pos]
    ring
  have hB_int : ∫ _b in Set.Icc (-B) B, (1 : ℝ) = 2 * B := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]; ring
  rw [hset, Measure.volume_eq_prod]
  calc ∫ p : ℝ × ℝ in cwtScaleShell A₁ A₂ ×ˢ Set.Icc (-B) B, (p.1 ^ 2)⁻¹
        ∂(volume.prod volume)
      = ∫ p : ℝ × ℝ in cwtScaleShell A₁ A₂ ×ˢ Set.Icc (-B) B,
          (fun a : ℝ ↦ (a ^ 2)⁻¹) p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂(volume.prod volume) := by
        simp only [mul_one]
    _ = (∫ a in cwtScaleShell A₁ A₂, (a ^ 2)⁻¹) * ∫ _b in Set.Icc (-B) B, (1 : ℝ) :=
        setIntegral_prod_mul (fun a : ℝ ↦ (a ^ 2)⁻¹) (fun _ : ℝ ↦ (1 : ℝ))
          (cwtScaleShell A₁ A₂) (Set.Icc (-B) B)
    _ = 4 * B * (A₁⁻¹ - A₂⁻¹) := by rw [hshell_int, hB_int]; ring

/-- **Reconstruction Theorem (Eq (12) under corrected limit directions)**. -/
theorem reconstruction_tendsto {f ψ : ℝ → ℂ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    Filter.Tendsto
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ‖hf₂.toLp f - cwtTruncatedReconstruct ψ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ
        Filter.atBot ×ˢ Filter.atTop) (nhds 0) :=
  MeasureTheory.cwt_truncated_reconstruct_tendsto hf hf₂ hψ hadm

/-- **Corrected Explicit Box-Error Tail Bound (replacing Eqs (13)–(16))**. -/
theorem norm_sub_cwtBoxReconstruct_le {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea₀ Eb₀ Eω₀ : Set ℝ} (hEa₀_cpt : IsCompact Ea₀) (hEa₀_ne : ∀ a ∈ Ea₀, a ≠ 0)
    (hEb₀_cpt : IsCompact Eb₀) (hEω₀_cpt : IsCompact Eω₀) :
    ‖hf₂.toLp f - cwtBoxReconstruct ψ f Ea₀ Eb₀ Eω₀‖ ≤
      Real.sqrt ((waveletAdmissibilityConst ψ)⁻¹ *
        ∫ p in (Ea₀ ×ˢ univ)ᶜ, (|p.1| / p.1 ^ 2) *
          ‖bochnerFourier f p.2‖ ^ 2 * ‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 ∂(volume.prod volume)) +
      Real.sqrt (∫ ω in Eω₀ᶜ, ‖bochnerFourier f ω‖ ^ 2) +
      (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in Ea₀, (|a| * (a ^ 2)⁻¹ * ∫ t : ℝ, ‖ψ t‖) *
          Real.sqrt (∫ b in Eb₀ᶜ,
            ‖bochnerFourierInv (cwtTruncSpecKernel ψ f Eω₀ a) b‖ ^ 2) :=
  MeasureTheory.norm_sub_cwtBoxReconstruct_le hf hf₂ hψ hadm hEa₀_cpt hEa₀_ne hEb₀_cpt hEω₀_cpt

/-- **Remark 1 (Eq (17))**: `‖cwtLp ψ f a b‖ ≤ ‖f‖` when `‖ψ‖ = 1`. -/
theorem norm_cwtLp_le {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) : ‖cwtLp ψ f a b‖ ≤ ‖f‖ :=
  MeasureTheory.norm_cwtLp_le hψ f a b

/-- **Remark 2 (Eqs (18)–(19) corrected, `loop2.png`)**: frequency-truncated `WaFou` kernel
equivalence and `L²(ℝ)` inversion limit (restoring the `√|a|` factor omitted inside the
`ω`-integral in `RYM10.tex:293`; literal Eq (19) is refuted in `erratum_eq19_missing_sqrt_abs`,
see `ErrataCounterexamples.lean` and `README.md#formalization-notes`). -/
theorem wavelet_fourier_inversion_tendsto {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    (∀ a ≠ 0, ∀ b Ω₁ Ω₂ : ℝ,
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Set.Icc Ω₁ Ω₂, bochnerFourier f ω * (Real.sqrt |a| : ℂ) *
          Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ (bochnerFourier ψ (a * ω))) =
        ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ)) *
          waFouTransform (angularFourier ψ)
            ((Set.Icc Ω₁ Ω₂).indicator (angularFourier f)) a b) ∧
    Filter.Tendsto
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ‖hf₂.toLp f - cwtTruncatedReconstruct ψ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ
        Filter.atBot ×ˢ Filter.atTop) (nhds 0) := by
  refine ⟨fun a _ b Ω₁ Ω₂ ↦ ?_, reconstruction_tendsto hf hf₂ hψ hadm⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [waFouTransform_def]
  have hpt : (fun ω : ℝ ↦ (Set.Icc Ω₁ Ω₂).indicator (angularFourier f) ω *
        (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
        starRingEnd ℂ (angularFourier ψ (a * ω))) =
      (Set.Icc Ω₁ Ω₂).indicator (fun ω : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
        (bochnerFourier f ω * (Real.sqrt |a| : ℂ) *
          Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (a * ω)))) := by
    ext ω; by_cases hω : ω ∈ Set.Icc Ω₁ Ω₂
    · rw [indicator_of_mem hω, indicator_of_mem hω,
        angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
        angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
        show Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) =
          Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
        ← ofReal_sqrt_two_pi_mul_self]; ring
    · simp [hω]
  rw [hpt, integral_indicator measurableSet_Icc, integral_const_mul]
  have hmul : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpi.ne', Complex.ofReal_one]
  rw [← mul_assoc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ), hmul, one_mul]

/-- Commutativity of the `loop2.png` diagram: `WaFou ∘ Fourier = Wavelet`,
`inverse Fourier ∘ Fourier = id`, and `inverse Wavelet ∘ WaFou ∘ Fourier = id`. -/
theorem loop2_commutes {f ψ : ℝ → ℂ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ) :
    (∀ a ≠ 0, ∀ b : ℝ,
      waFouTransform (angularFourier ψ) (angularFourier f) a b = cwt ψ f a b) ∧
    (Integrable (angularFourier f) volume → ∀ t : ℝ, ContinuousAt f t →
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * angularInvFourier (angularFourier f) (t : ℂ) = f t) ∧
    Filter.Tendsto
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        ‖hf₂.toLp f - cwtTruncatedReconstruct ψ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ
        Filter.atBot ×ˢ Filter.atTop) (nhds 0) :=
  ⟨fun _ ha b ↦ (cwt_eq_angularFourier hf hf₂ hψ hadm.memLp_two ha b).symm,
   fun hF _ ht ↦ angularInv_angularFourier_eq hf hF ht,
   reconstruction_tendsto hf hf₂ hψ hadm⟩

end ContinuousWaveletTheory

end Papers.arxiv_2412_09633
