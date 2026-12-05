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
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2412_09633.ContinuousWaveletSpectrum
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import PaperLib.Analysis.FractionalCalculus.WeylFourier
import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier
import PaperLib.Analysis.Fourier.MeyerWavelet.Reconstruction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous-Theory Errata Counterexamples for `arXiv:2412.09633v1`

Formal counterexamples on genuine `Mathlib`, `TauCeti`, and `PaperLib` carriers verifying
continuous-domain discrepancies (Sections 2.1–5.3) in `README.md#formalization-notes`
against `RYM10.tex`:

1. **Section 2.1, Eq. (3) (`RYM10.tex:107–109`)**: missing minus sign in the Kramers–Kronig
   formula expressing `v(ω)` from `u(ω)` on causal `L¹(ℝ) ∩ L²(ℝ)` signals (`causalExpSignal`),
   verified both in `L²(ℝ)` via `TauCeti.rieszTransform ℂ 1` and pointwise via the Cauchy
   principal value `Complex.hilbertTransformPV`.
2. **Section 2.2 (`RYM10.tex:114`)**: non-normal reciprocal `2 × 2` scattering matrices can
   have every eigenvalue of modulus `< 1` (`‖μ‖ = 1/2 < 1`) yet violate energy passivity
   (`¬ IsPassiveScattering S`), and rescaling by the maximum eigenvalue modulus fails to restore
   passivity.
3. **Section 5.1 (`RYM10.tex:178`)**: admissibility (`0 < C_ψ < ∞`) neither implies nor is
   implied by compact support (`bartlettWindow 1` fails admissibility via `Ψ(0) ≠ 0`, whereas
   `Real.bandlimitedTest` is admissible without compact support).
4. **Section 5.3, Eq. (12) (`RYM10.tex:222–228`)**: literal limit directions `A₁ → +∞` and
   `Ω₁ → +∞, Ω₂ → -∞` collapse the truncated reconstruction operator to `0`, preventing
   convergence on any nonzero `L¹(ℝ) ∩ L²(ℝ)` signal (`Real.bandlimitedTest`).
5. **Section 5.3, Eqs. (15)–(16) (`RYM10.tex:249–268`)**: bounding the reconstruction error by the
   interior box integral rather than the complement tail integral fails at degenerate `B = 0`, on
   strictly positive non-degenerate boxes `(1, 2, B, -1, 1)` for small `B > 0`, and asymptotically
   where the full-plane limit of Eq. (16) equals `‖f‖_{L²} > 0`.
6. **Section 5.3, Remark 2, Eq. (19) (`RYM10.tex:290–295`)**: omitting `√|a|` inside the inner
   `ω`-integral while keeping `|a|^{-1/2}` outside yields a weight `|ω|^{1/2}` in frequency; on
   `f = bandlimitedWavelet` with `ψ(t) = bandlimitedWavelet (t / 16)`, the literal Eq. (19)
   integral at `t = 0` strictly exceeds `(3 / 2) * (f 0).re > (f 0).re`.

Discrete-algorithm and Section 9 errata counterexamples live in
`Papers.arxiv_2412_09633.AlgorithmErrataCounterexamples`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2412_09633

open Complex Filter MeasureTheory PaperLib Real Set Topology
open PaperLib.MeasureTheory (norm_bochnerFourier_le continuous_bochnerFourier)
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### 1. Section 2.1, Eq. (3): Kramers–Kronig Sign on `causalExpSignal` -/

private lemma integrable_inv_one_add_sq_causal :
    Integrable (fun ω : ℝ ↦ causalExpRealSpec ω) volume := by
  simpa only [causalExpRealSpec_def] using integrable_inv_one_add_sq

private lemma integrableOn_cauchy_causalExp {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ {ω' : ℝ | δ ≤ |1 - ω'|}) :
    IntegrableOn (fun ω' : ℝ ↦ causalExpRealSpec ω' / (1 - ω')) A volume := by
  have hcont : ContinuousOn (fun ω' : ℝ ↦ causalExpRealSpec ω' / (1 - ω')) A := by
    refine ContinuousOn.div ?_ (continuous_const.sub continuous_id).continuousOn
      fun ω' hω' ↦ sub_ne_zero.mpr (by
        intro heq; have hle : δ ≤ |1 - ω'| := hAsub hω'
        rw [← heq, sub_self, abs_zero] at hle; linarith)
    exact (continuous_const.add (continuous_pow 2)).continuousOn.inv₀
      fun ω' _ ↦ (by positivity : (0 : ℝ) < 1 + ω' ^ 2).ne'
  refine (integrable_inv_one_add_sq_causal.norm.const_mul δ⁻¹).integrableOn.mono'
    (hcont.aestronglyMeasurable hA) ?_
  filter_upwards [ae_restrict_mem hA] with ω' hω'
  have h1 : δ ≤ |1 - ω'| := hAsub hω'
  rw [Real.norm_eq_abs, abs_div, causalExpRealSpec_def,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + ω' ^ 2)), div_eq_inv_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + ω' ^ 2))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ h1) (by positivity)

private lemma integral_cauchy_causalExp_eq_folded {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|}, causalExpRealSpec ω' / (1 - ω')) =
      ∫ t in Ici δ, 4 / ((1 + (1 - t) ^ 2) * (1 + (1 + t) ^ 2)) := by
  have hset : {ω' : ℝ | δ ≤ |1 - ω'|} = Iic (1 - δ) ∪ Ici (1 + δ) := by
    ext ω'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Iic (1 - δ)) (Ici (1 + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    (integrableOn_cauchy_causalExp hδ measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx)
    (integrableOn_cauchy_causalExp hδ measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx)]
  have hL : (∫ ω' in Iic (1 - δ), causalExpRealSpec ω' / (1 - ω')) =
      ∫ t in Ici δ, causalExpRealSpec (1 - t) / t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ 1]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : 1 - t ∈ Iic (1 - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hR : (∫ ω' in Ici (1 + δ), causalExpRealSpec ω' / (1 - ω')) =
      ∫ t in Ici δ, -(causalExpRealSpec (1 + t) / t) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ 1]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : 1 + t ∈ Ici (1 + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hint_shift (f : ℝ → ℝ) (hf_int : Integrable f volume) :
      IntegrableOn (fun t : ℝ ↦ f t / t) (Ici δ) volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f t * t⁻¹) (volume.restrict (Ici δ)) :=
      (hf_int.aestronglyMeasurable.mul measurable_id.inv.aestronglyMeasurable).restrict
    refine (hf_int.norm.const_mul δ⁻¹).integrableOn.mono'
      (hmeas.congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : δ ≤ t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hδ.trans_le ht), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht) (abs_nonneg _)
  have hint1 : IntegrableOn (fun t : ℝ ↦ causalExpRealSpec (1 - t) / t) (Ici δ) volume :=
    hint_shift (fun t ↦ causalExpRealSpec (1 - t))
      (integrable_inv_one_add_sq_causal.comp_sub_left 1)
  have hint2 : IntegrableOn (fun t : ℝ ↦ -(causalExpRealSpec (1 + t) / t)) (Ici δ) volume :=
    (hint_shift (fun t ↦ causalExpRealSpec (1 + t))
      (integrable_inv_one_add_sq_causal.comp_add_left 1)).neg
  rw [hL, hR, ← integral_add hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : δ ≤ t) ↦ ?_
  have ht0 : t ≠ 0 := (hδ.trans_le ht).ne'
  have h1 : 0 < 1 + (1 - t) ^ 2 := by positivity
  have h2 : 0 < 1 + (1 + t) ^ 2 := by positivity
  simp only [causalExpRealSpec_def]
  field_simp [ht0, h1.ne', h2.ne']
  ring

/-- **Erratum 1a (Sec 2.1, Eq. (3), `RYM10.tex:107–109`)**: in `L²(ℝ)`, the causal exponential
signal `causalExpSignal` (`f₀(t) = e^{-t} 1_{t ≥ 0}`) satisfies `R₁ u_Lp = -v_Lp ≠ v_Lp`,
refuting the sign in Eq. (3). -/
theorem erratum_eq3_rieszTransform_causalExpSignal :
    let u_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_angularFourier_re integrable_causalExpSignal memLp_causalExpSignal).toLp _
    let v_Lp : Lp ℂ 2 (volume : Measure ℝ) :=
      (memLp_angularFourier_im integrable_causalExpSignal memLp_causalExpSignal).toLp _
    v_Lp ≠ 0 ∧
      TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp = -v_Lp ∧
      TauCeti.rieszTransform ℂ (1 : ℝ) u_Lp ≠ v_Lp := by
  intro u_Lp v_Lp
  have hv_mem := memLp_angularFourier_im integrable_causalExpSignal memLp_causalExpSignal
  have hv_nz : v_Lp ≠ 0 := by
    intro h0
    have hae : (fun ω : ℝ ↦ ((angularFourier causalExpSignal ω).im : ℂ)) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [hv_mem.coeFn_toLp, h0 ▸ Lp.coeFn_zero ℂ 2 volume] with ω h1 h2
      exact h1.symm.trans h2
    have hpt : (fun ω : ℝ ↦ ((angularFourier causalExpSignal ω).im : ℂ)) =
        fun ω : ℝ ↦ (causalExpImagSpec ω : ℂ) := funext fun ω ↦ by
      rw [(angularFourier_causalExpSignal ω).2.2]
    have hcont : Continuous (fun ω : ℝ ↦ (causalExpImagSpec ω : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_neg.div (continuous_const.add (continuous_pow 2))) fun ω ↦
          (by positivity : (0 : ℝ) < 1 + ω ^ 2).ne')
    have hres : (fun ω : ℝ ↦ (causalExpImagSpec ω : ℂ)) =ᵐ[volume.restrict univ]
        fun _ ↦ (0 : ℂ) := by
      rw [Measure.restrict_univ, ← hpt]; exact hae
    have hval := Measure.eqOn_of_ae_eq hres hcont.continuousOn continuousOn_const
      (by rw [isOpen_univ.interior_eq]; exact subset_closure) (mem_univ (1 : ℝ))
    have hre := congrArg Complex.re hval
    simp only [causalExpImagSpec_def, Complex.ofReal_re, Complex.zero_re] at hre
    norm_num at hre
  have hkk := kramersKronig_rieszTransform_causalExpSignal
  refine ⟨hv_nz, hkk.2, fun heq ↦ ?_⟩
  have hneg : -v_Lp = v_Lp := hkk.2.symm.trans heq
  have h2 : (2 : ℂ) • v_Lp = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm
  exact hv_nz ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **Erratum 1b (Sec 2.1, Eq. (3), `RYM10.tex:107–109`)**: pointwise at `ω = 1`, the Cauchy
principal value integral `π⁻¹ P ∫ u₀(ω') / (1 - ω') dω'` for `causalExpSignal` converges to a
strictly positive value, whereas `v₀(1) = -1/2 < 0`. -/
theorem erratum_eq3_hilbertTransformPV_causalExpRealSpec :
    let g : ℝ → ℝ := fun t ↦ 4 / ((1 + (1 - t) ^ 2) * (1 + (1 + t) ^ 2))
    IntegrableOn g (Ioi (0 : ℝ)) volume ∧
    0 < Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t ∧
    causalExpImagSpec 1 = -(1 / 2 : ℝ) ∧
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|},
          (causalExpRealSpec ω' : ℂ) / ((1 - ω' : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ))) ∧
    Complex.hilbertTransformPV (fun ω ↦ (causalExpRealSpec ω : ℂ)) 1 ≠
      (causalExpImagSpec 1 : ℂ) := by
  let g : ℝ → ℝ := fun t ↦ 4 / ((1 + (1 - t) ^ 2) * (1 + (1 + t) ^ 2))
  have hg_cont : Continuous g :=
    continuous_const.div
      ((continuous_const.add ((continuous_const.sub continuous_id).pow 2)).mul
        (continuous_const.add ((continuous_const.add continuous_id).pow 2)))
      fun _ ↦ by positivity
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have hdom : Integrable (fun t : ℝ ↦ 4 * (1 + (t - 1) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_sub_right 1).const_mul 4
    refine hdom.integrableOn.mono' hg_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have h1t : (1 : ℝ) ≤ 1 + (1 + t) ^ 2 := by linarith [sq_nonneg (1 + t)]
    have hsq : (1 - t) ^ 2 = (t - 1) ^ 2 := by ring
    have hden : 1 + (t - 1) ^ 2 ≤ (1 + (1 - t) ^ 2) * (1 + (1 + t) ^ 2) := by
      rw [hsq]; exact le_mul_of_one_le_right (by positivity) h1t
    dsimp only [g]
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by norm_num)
  have hg_pos : 0 < Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t := by
    refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ by positivity) hg_int]
    refine (hg_cont.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨1, ?_, one_pos⟩
    exact Function.mem_support.mpr (by dsimp only [g]; norm_num)
  have htend_real : Tendsto (fun δ : ℝ ↦ ∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|},
      causalExpRealSpec ω' / (1 - ω')) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator g t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hg_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
      exact (indicator_of_mem hδ.2.le g).symm
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ),
      integral_cauchy_causalExp_eq_folded hδ]
  have htend_c : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|},
        (causalExpRealSpec ω' : ℂ) / ((1 - ω' : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ))) := by
    have htend_ofReal : Tendsto
        (fun δ : ℝ ↦ ((Real.pi⁻¹ *
          ∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|}, causalExpRealSpec ω' / (1 - ω') : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul htend_real)
    refine htend_ofReal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hmeas : MeasurableSet {ω' : ℝ | δ ≤ |1 - ω'|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    have hint := integrableOn_cauchy_causalExp hδ hmeas (Subset.refl _)
    have hcast : (∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|},
          (causalExpRealSpec ω' : ℂ) / ((1 - ω' : ℝ) : ℂ)) =
        ((∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|}, causalExpRealSpec ω' / (1 - ω') : ℝ) : ℂ) := by
      have h1 := Complex.ofRealCLM.integral_comp_comm hint
      change _ = Complex.ofRealCLM (∫ ω' in {ω' : ℝ | δ ≤ |1 - ω'|},
        causalExpRealSpec ω' / (1 - ω'))
      rw [← h1]
      refine setIntegral_congr_fun hmeas fun ω' _ ↦ ?_
      simp [Complex.ofReal_div]
    rw [hcast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have hpv : Complex.hilbertTransformPV (fun ω ↦ (causalExpRealSpec ω : ℂ)) 1 =
      (((Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ)) := by
    rw [Complex.hilbertTransformPV_def]
    exact htend_c.limUnder_eq
  have him : causalExpImagSpec 1 = -(1 / 2 : ℝ) := by
    simp only [causalExpImagSpec_def]; norm_num
  refine ⟨hg_int, hg_pos, him, htend_c, fun heq ↦ ?_⟩
  have hre := congrArg Complex.re (hpv.symm.trans heq)
  simp only [Complex.ofReal_re, him] at hre
  linarith

/-! ### 2. Section 2.2: Non-Normal Scattering Matrix Passivity Counterexample -/

/-- Complex-symmetric `2 × 2` matrix `[[1/2 + i, 1], [1, 1/2 - i]]` whose sole eigenvalue is
`1/2` (`‖1/2‖ = 1/2 < 1`), yet whose operator norm on `ℂ²` is `3/2 > 1`. -/
def nonPassiveSymmetricMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (1 / 2 : ℂ) + Complex.I else (1 / 2 : ℂ) - Complex.I) else 1

private lemma nonPassiveSymmetricMatrix_sub_sq :
    (nonPassiveSymmetricMatrix - (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonPassiveSymmetricMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Erratum 2 (Sec 2.2, `RYM10.tex:114`)**: having all eigenvalues of modulus strictly less than
`1` (here every eigenvalue equals `1/2`, with `‖1/2‖ = 1/2 < 1`) does not imply passivity for
non-normal (even complex-symmetric reciprocal) scattering matrices, and dividing by the maximum
eigenvalue modulus (`1/2`) does not restore passivity. -/
theorem erratum_sec2_2_passivity :
    nonPassiveSymmetricMatrixᵀ = nonPassiveSymmetricMatrix ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin nonPassiveSymmetricMatrix) μ →
      μ = 1 / 2 ∧ ‖μ‖ < 1) ∧
    Module.End.HasEigenvalue (Matrix.toEuclideanLin nonPassiveSymmetricMatrix) (1 / 2) ∧
    ¬ IsPassiveScattering nonPassiveSymmetricMatrix ∧
    ¬ (1 - nonPassiveSymmetricMatrixᴴ * nonPassiveSymmetricMatrix).PosSemidef ∧
    ¬ IsPassiveScattering (((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)⁻¹ • nonPassiveSymmetricMatrix) := by
  have hT : nonPassiveSymmetricMatrixᵀ = nonPassiveSymmetricMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonPassiveSymmetricMatrix]
  have heig_only : ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toEuclideanLin nonPassiveSymmetricMatrix) μ →
      μ = 1 / 2 ∧ ‖μ‖ < 1 := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_apply : Matrix.toEuclideanLin nonPassiveSymmetricMatrix v = μ • v :=
      Module.End.mem_eigenspace_iff.mp hv.1
    have hv_ne : v ≠ 0 := hv.2
    let S' : Matrix (Fin 2) (Fin 2) ℂ :=
      nonPassiveSymmetricMatrix - (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hmul : S' *ᵥ WithLp.ofLp v = (μ - 1 / 2) • WithLp.ofLp v := by
      have hlin : nonPassiveSymmetricMatrix *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v :=
        congrArg WithLp.ofLp hv_apply
      simp only [S', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlin, sub_smul]
    have hmul2 : S' *ᵥ (S' *ᵥ WithLp.ofLp v) = ((μ - 1 / 2) ^ 2) • WithLp.ofLp v := by
      rw [hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
    have hzero : S' *ᵥ (S' *ᵥ WithLp.ofLp v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← sq, nonPassiveSymmetricMatrix_sub_sq, Matrix.zero_mulVec]
    have hsmul0 : ((μ - 1 / 2) ^ 2) • WithLp.ofLp v = 0 := hmul2.symm.trans hzero
    have hx_ne : WithLp.ofLp v ≠ 0 := fun h ↦ hv_ne (WithLp.ofLp_injective 2 (by simpa using h))
    have hsq0 : (μ - 1 / 2) ^ 2 = 0 := (smul_eq_zero.mp hsmul0).resolve_right hx_ne
    have hμeq : μ = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨hμeq, ?_⟩
    rw [hμeq]; norm_num
  have hhas : Module.End.HasEigenvalue (Matrix.toEuclideanLin nonPassiveSymmetricMatrix)
      (1 / 2) := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![Complex.I, 1]
    have hw_eig : w ∈ Module.End.eigenspace (Matrix.toEuclideanLin nonPassiveSymmetricMatrix)
        (1 / 2) := by
      rw [Module.End.mem_eigenspace_iff]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · simp [w, nonPassiveSymmetricMatrix, Matrix.vecHead, Matrix.vecTail]
        ring_nf; simp [Complex.I_sq]
      · simp [w, nonPassiveSymmetricMatrix, Matrix.vecHead, Matrix.vecTail]
    rw [hbot, Submodule.mem_bot] at hw_eig
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ WithLp.ofLp z 1) hw_eig
    simp [w] at h1
  let a : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have ha_norm : ‖a‖ = 1 := by
    have hsq : ‖a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a, Fin.sum_univ_two]
    nlinarith [norm_nonneg a]
  have hSa_norm_sq : ‖Matrix.toEuclideanLin nonPassiveSymmetricMatrix a‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hc0 : (nonPassiveSymmetricMatrix *ᵥ WithLp.ofLp a) 0 = (1 / 2 : ℂ) + Complex.I := by
      simp [nonPassiveSymmetricMatrix, a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hc1 : (nonPassiveSymmetricMatrix *ᵥ WithLp.ofLp a) 1 = 1 := by
      simp [nonPassiveSymmetricMatrix, a, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change ∑ i : Fin 2, ‖(nonPassiveSymmetricMatrix *ᵥ WithLp.ofLp a) i‖ ^ 2 = 9 / 4
    rw [Fin.sum_univ_two, hc0, hc1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  have hnot_pass : ¬ IsPassiveScattering nonPassiveSymmetricMatrix := by
    rw [isPassiveScattering_iff]
    intro hpass
    have hle := hpass a
    rw [ha_norm] at hle
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have hnot_psd : ¬ (1 - nonPassiveSymmetricMatrixᴴ * nonPassiveSymmetricMatrix).PosSemidef := by
    rwa [← isPassiveScattering_iff_posSemidef]
  have hnot_scaled :
      ¬ IsPassiveScattering (((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)⁻¹ • nonPassiveSymmetricMatrix) := by
    rw [isPassiveScattering_iff]
    intro hpass
    have hle := hpass a
    have hscale_norm : ‖((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
    have hvec : Matrix.toEuclideanLin
        (((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)⁻¹ • nonPassiveSymmetricMatrix) a =
        (((‖(1 / 2 : ℂ)‖ : ℝ) : ℂ)⁻¹) •
          Matrix.toEuclideanLin nonPassiveSymmetricMatrix a := by
      apply WithLp.ofLp_injective 2
      ext i
      simp
    rw [hvec, norm_smul, norm_inv, hscale_norm, ha_norm] at hle
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, hSa_norm_sq] at hsq
    norm_num at hsq
  exact ⟨hT, heig_only, hhas, hnot_pass, hnot_psd, hnot_scaled⟩

/-! ### 3. Section 5.1, Eq. (7): Admissibility vs. Compact Support -/

/-- **Erratum 3 (Sec 5.1, `RYM10.tex:178`)**: wavelet admissibility (`0 < C_ψ < ∞`) neither
implies nor is implied by compact support:
1. `bartlettWindow 1` is continuous, compactly supported, and nonzero in `L²(ℝ)`, yet fails
   admissibility (`Ψ(0) ≠ 0` by positivity of its integral);
2. `Real.bandlimitedTest` is admissible (`isAdmissibleWavelet_bandlimitedTest`) yet does not
   have compact support (`not_hasCompactSupport_bandlimitedTest`). -/
theorem erratum_sec5_1_admissible_vs_compactSupport :
    let ψ_cpt : ℝ → ℂ := fun t ↦ (bartlettWindow 1 t : ℂ)
    let ψ_adm : ℝ → ℂ := fun t ↦ (Real.bandlimitedTest t : ℂ)
    Continuous ψ_cpt ∧ HasCompactSupport ψ_cpt ∧ Integrable ψ_cpt volume ∧
      0 < ∫ t : ℝ, ‖ψ_cpt t‖ ^ 2 ∧ ¬ IsAdmissibleWavelet ψ_cpt ∧
      IsAdmissibleWavelet ψ_adm ∧ ¬ HasCompactSupport ψ_adm := by
  let ψ_cpt : ℝ → ℂ := fun t ↦ (bartlettWindow 1 t : ℂ)
  let ψ_adm : ℝ → ℂ := fun t ↦ (Real.bandlimitedTest t : ℂ)
  have hcont_real : Continuous (bartlettWindow 1) := continuous_bartlettWindow 1
  have hsupp_real : HasCompactSupport (bartlettWindow 1) := hasCompactSupport_bartlettWindow one_pos
  have hcont : Continuous ψ_cpt := Complex.continuous_ofReal.comp hcont_real
  have hsupp : HasCompactSupport ψ_cpt := hsupp_real.comp_left Complex.ofReal_zero
  have hint : Integrable ψ_cpt volume := hcont.integrable_of_hasCompactSupport hsupp
  have hnorm_sq : 0 < ∫ t : ℝ, ‖ψ_cpt t‖ ^ 2 := by
    have hsq_cont : Continuous (fun t : ℝ ↦ ‖ψ_cpt t‖ ^ 2) := hcont.norm.pow 2
    have hsq_supp : HasCompactSupport (fun t : ℝ ↦ ‖ψ_cpt t‖ ^ 2) :=
      hsupp.norm.comp_left (zero_pow two_ne_zero)
    exact hsq_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsq_supp
      (fun _ ↦ sq_nonneg _) (show ‖ψ_cpt 0‖ ^ 2 ≠ 0 by simp [ψ_cpt, bartlettWindow_def])
  have hnot_adm : ¬ IsAdmissibleWavelet ψ_cpt := by
    intro hadm
    have hbf0 : bochnerFourier ψ_cpt 0 = 0 := hadm.fourier_zero_eq_zero hint
    rw [bochnerFourier_def, Complex.real_smul, mul_eq_zero] at hbf0
    have hcoeff_ne : (((2 * Real.pi : ℝ) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hint_eq0 : (∫ t : ℝ, Complex.exp (-(0 * t : ℝ) * Complex.I) * ψ_cpt t) = 0 := by
      simpa using hbf0.resolve_left hcoeff_ne
    have hreal_pos : 0 < ∫ t : ℝ, bartlettWindow 1 t :=
      hcont_real.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp_real
        (fun t ↦ by simp [bartlettWindow_def])
        (show bartlettWindow 1 0 ≠ 0 by simp [bartlettWindow_def])
    have hint_real_eq0 : ∫ t : ℝ, bartlettWindow 1 t = 0 := by
      have h1 : (∫ t : ℝ, (bartlettWindow 1 t : ℂ)) = 0 := by
        simpa [ψ_cpt] using hint_eq0
      have h2 := Complex.ofRealCLM.integral_comp_comm
        (hcont_real.integrable_of_hasCompactSupport (μ := volume) hsupp_real)
      exact Complex.ofReal_eq_zero.mp (h2.symm.trans h1)
    linarith
  exact ⟨hcont, hsupp, hint, hnorm_sq, hnot_adm,
    isAdmissibleWavelet_bandlimitedTest, not_hasCompactSupport_bandlimitedTest⟩

/-! ### 4. Section 5.3, Eqs. (12) and (15)–(16): Limit Directions and Interior Box Bound -/

/-- Canonical `L¹(ℝ) ∩ L²(ℝ)` admissible wavelet and signal `(Real.bandlimitedTest · : ℂ)`. -/
@[expose] def bandlimitedWavelet (t : ℝ) : ℂ := (Real.bandlimitedTest t : ℂ)

theorem integrable_bandlimitedWavelet : Integrable bandlimitedWavelet volume := by
  have hcont : Continuous bandlimitedWavelet :=
    Complex.continuous_ofReal.comp (Real.contDiff_bandlimitedTest (n := 0)).continuous
  obtain ⟨C, hC_pos, hdec⟩ := Real.exists_bandlimitedTest_decay 2
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  have h1t_sq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    have habs : t ^ 2 = |t| ^ 2 := (sq_abs t).symm; nlinarith [abs_nonneg t]
  have hpow : (1 + |t|) ^ (-(2 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) h1t_sq
  rw [bandlimitedWavelet, Complex.norm_real, Real.norm_eq_abs]
  exact (hdec t).trans (mul_le_mul_of_nonneg_left hpow hC_pos.le)

theorem norm_toLp_bandlimitedWavelet_pos :
    0 < ‖isAdmissibleWavelet_bandlimitedTest.memLp_two.toLp bandlimitedWavelet‖ := by
  have hmem := isAdmissibleWavelet_bandlimitedTest.memLp_two
  rw [norm_pos_iff]
  intro h0
  have hae : bandlimitedWavelet =ᵐ[volume] 0 := by
    filter_upwards [hmem.coeFn_toLp, h0 ▸ Lp.coeFn_zero ℂ 2 volume] with t h1 h2
    exact h1.symm.trans h2
  have hbf0 : ∀ ω : ℝ, bochnerFourier bandlimitedWavelet ω = 0 := fun ω ↦ by
    rw [bochnerFourier_def, Complex.real_smul,
      integral_eq_zero_of_ae (hae.mono fun t ht ↦ by simp [ht]), mul_zero]
  have hpos := isAdmissibleWavelet_bandlimitedTest.pos_admissibilityConst
  change 0 < waveletAdmissibilityConst bandlimitedWavelet at hpos
  rw [waveletAdmissibilityConst_def] at hpos
  simp_rw [hbf0] at hpos
  simp at hpos

theorem cwtTruncatedReconstruct_eq_zero_of_lt_freq (ψ f : ℝ → ℂ) (A₁ A₂ B : ℝ)
    {Ω₁ Ω₂ : ℝ} (hΩ : Ω₂ < Ω₁) : cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂ = 0 := by
  rw [cwtTruncatedReconstruct_def]
  have hIcc : Set.Icc Ω₁ Ω₂ = ∅ := Set.Icc_eq_empty_of_lt hΩ
  simp [hIcc]

theorem cwtTruncatedReconstruct_eq_zero_of_lt_scale (ψ f : ℝ → ℂ) {A₁ A₂ : ℝ} (hA : A₂ < A₁)
    (B Ω₁ Ω₂ : ℝ) : cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂ = 0 := by
  rw [cwtTruncatedReconstruct_def]
  have hbox : {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B} = ∅ := by
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  simp [hbox]

/-- **Erratum 4 (Sec 5.3, Eq. (12), `RYM10.tex:222–228`)**: on `bandlimitedWavelet ∈ L¹ ∩ L²`,
the literal limit directions `Ω₁ → +∞, Ω₂ → -∞` and `A₁ → +∞` force
`cwtTruncatedReconstruct` to vanish identically, preventing convergence to `f` in `L²(ℝ)`. -/
theorem erratum_eq12_literal_limits :
    let fLp := isAdmissibleWavelet_bandlimitedTest.memLp_two.toLp bandlimitedWavelet
    ¬ Filter.Tendsto
        (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          ‖fLp - cwtTruncatedReconstruct bandlimitedWavelet bandlimitedWavelet
            q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖)
        (Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atBot)
        (nhds 0) ∧
    ∀ A₂ B Ω₁ Ω₂ : ℝ, ¬ Filter.Tendsto
      (fun A₁ : ℝ ↦
        ‖fLp - cwtTruncatedReconstruct bandlimitedWavelet bandlimitedWavelet A₁ A₂ B Ω₁ Ω₂‖)
      Filter.atTop (nhds 0) := by
  intro fLp
  have hpos := norm_toLp_bandlimitedWavelet_pos
  constructor
  · intro htend
    have hev : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ in
        Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atBot,
        ‖fLp - cwtTruncatedReconstruct bandlimitedWavelet bandlimitedWavelet
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2‖ = ‖fLp‖ := by
      have hω1 : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ in
          Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atBot,
          (1 : ℝ) < q.2.2.2.1 :=
        (tendsto_fst.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))).eventually
          (Filter.eventually_gt_atTop (1 : ℝ))
      have hω2 : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ in
          Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atBot,
          q.2.2.2.2 < (0 : ℝ) :=
        (tendsto_snd.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))).eventually
          (Filter.eventually_lt_atBot (0 : ℝ))
      filter_upwards [hω1, hω2] with q h1 h2
      rw [cwtTruncatedReconstruct_eq_zero_of_lt_freq _ _ _ _ _ (by linarith), sub_zero]
    have hconst : Filter.Tendsto (fun _ : ℝ × ℝ × ℝ × ℝ × ℝ ↦ ‖fLp‖)
        (Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atBot)
        (nhds 0) := htend.congr' hev
    have h0 : ‖fLp‖ = 0 :=
      tendsto_nhds_unique (f := fun _ : ℝ × ℝ × ℝ × ℝ × ℝ ↦ ‖fLp‖) tendsto_const_nhds hconst
    linarith
  · intro A₂ B Ω₁ Ω₂ htend
    have hev : ∀ᶠ A₁ : ℝ in Filter.atTop,
        ‖fLp - cwtTruncatedReconstruct bandlimitedWavelet bandlimitedWavelet
          A₁ A₂ B Ω₁ Ω₂‖ = ‖fLp‖ := by
      filter_upwards [Filter.eventually_gt_atTop A₂] with A₁ hA
      rw [cwtTruncatedReconstruct_eq_zero_of_lt_scale _ _ hA, sub_zero]
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ ‖fLp‖) Filter.atTop (nhds 0) := htend.congr' hev
    have h0 : ‖fLp‖ = 0 := tendsto_nhds_unique (f := fun _ : ℝ ↦ ‖fLp‖) tendsto_const_nhds hconst
    linarith

private lemma setIntegral_Icc_le_of_continuousOn {F : ℝ → ℝ → ℝ} {Ea : Set ℝ} {B M : ℝ}
    (hEa_cpt : IsCompact Ea) (hB : 0 ≤ B) (_hM : 0 ≤ M)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ea ×ˢ Set.Icc (-B) B))
    (hF_nn : ∀ a ∈ Ea, ∀ b ∈ Set.Icc (-B) B, 0 ≤ F a b)
    (hF_bd : ∀ a ∈ Ea, ∀ b ∈ Set.Icc (-B) B, F a b ≤ M) :
    ∫ a in Ea, ∫ b in Set.Icc (-B) B, F a b ≤
      volume.real Ea * (2 * B * M) := by
  have hint_b : ∀ a ∈ Ea, IntegrableOn (fun b : ℝ ↦ F a b) (Set.Icc (-B) B) volume := by
    intro a ha
    have hc : ContinuousOn (fun b : ℝ ↦ F a b) (Set.Icc (-B) B) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun b hb ↦ ⟨ha, hb⟩
    exact hc.integrableOn_Icc
  have hcont_a : ContinuousOn (fun a : ℝ ↦ ∫ b in Set.Icc (-B) B, F a b) Ea := by
    intro a₀ ha₀
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hint_b a ha).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      rw [Real.norm_of_nonneg (hF_nn a ha b hb)]
      exact hF_bd a ha b hb
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      have hcw : ContinuousWithinAt (fun p : ℝ × ℝ ↦ F p.1 p.2)
          (Ea ×ˢ Set.Icc (-B) B) (a₀, b) := hF_cont (a₀, b) ⟨ha₀, hb⟩
      have hmap : Tendsto (fun a : ℝ ↦ (a, b)) (nhdsWithin a₀ Ea)
          (nhdsWithin (a₀, b) (Ea ×ˢ Set.Icc (-B) B)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with a ha; exact ⟨ha, hb⟩⟩
      exact hcw.tendsto.comp hmap
  have hle_a : ∀ a ∈ Ea, ∫ b in Set.Icc (-B) B, F a b ≤ 2 * B * M := by
    intro a ha
    have hvol : volume.real (Set.Icc (-B) B) = 2 * B := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    calc ∫ b in Set.Icc (-B) B, F a b
        ≤ ∫ _b in Set.Icc (-B) B, M :=
          setIntegral_mono_on (hint_b a ha) (integrableOn_const (by simp)) measurableSet_Icc
            (hF_bd a ha)
      _ = 2 * B * M := by rw [setIntegral_const, smul_eq_mul, hvol]
  calc ∫ a in Ea, ∫ b in Set.Icc (-B) B, F a b
      ≤ ∫ _a in Ea, (2 * B * M) :=
        setIntegral_mono_on (hcont_a.integrableOn_compact hEa_cpt)
          (integrableOn_const hEa_cpt.measure_lt_top.ne) hEa_cpt.measurableSet hle_a
    _ = volume.real Ea * (2 * B * M) := by rw [setIntegral_const, smul_eq_mul]

/-- **Erratum 5 (Sec 5.3, Eqs. (15)–(16), `RYM10.tex:249–268`)**: bounding the error by the
interior box integral fails (a) at degenerate `B = 0`, (b) on a strictly non-degenerate box
`(1, 2, B, -1, 1)` with `B > 0` for both the truncated-frequency middle term and full-frequency
RHS of Eq. (16), and (c) asymptotically where the full-plane limit of Eq. (16)'s RHS equals
`‖f‖_{L²} > 0`. -/
theorem erratum_eq15_16_interior_vs_tail :
    let ψ := bandlimitedWavelet
    let fLp := isAdmissibleWavelet_bandlimitedTest.memLp_two.toLp ψ
    let midBound (A₁ A₂ B Ω₁ Ω₂ : ℝ) : ℝ :=
      Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in cwtScaleShell A₁ A₂,
          (∫ b in Set.Icc (-B) B,
            ‖waFouTransform (angularFourier ψ)
              ((Set.Icc Ω₁ Ω₂).indicator (angularFourier ψ)) a b‖ ^ 2) / a ^ 2)
    let rhsBound (A₁ A₂ B : ℝ) : ℝ :=
      Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        ∫ a in cwtScaleShell A₁ A₂, (∫ b in Set.Icc (-B) B, ‖cwt ψ ψ a b‖ ^ 2) / a ^ 2)
    (midBound (1 / 2) 2 0 (-1) 1 < ‖fLp - cwtTruncatedReconstruct ψ ψ (1 / 2) 2 0 (-1) 1‖ ∧
      rhsBound (1 / 2) 2 0 < ‖fLp - cwtTruncatedReconstruct ψ ψ (1 / 2) 2 0 (-1) 1‖) ∧
    (∃ B : ℝ, 0 < B ∧
      midBound 1 2 B (-1) 1 < ‖fLp - cwtTruncatedReconstruct ψ ψ 1 2 B (-1) 1‖ ∧
      rhsBound 1 2 B < ‖fLp - cwtTruncatedReconstruct ψ ψ 1 2 B (-1) 1‖) ∧
    Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
      ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ ψ a b‖ ^ 2) / a ^ 2) = ‖fLp‖ := by
  intro ψ fLp midBound rhsBound
  have hpos := norm_toLp_bandlimitedWavelet_pos
  have hadm := isAdmissibleWavelet_bandlimitedTest
  have hψ_int := integrable_bandlimitedWavelet
  have hCψ_pos : 0 < waveletAdmissibilityConst ψ := hadm.pos_admissibilityConst
  have h2piC_pos : 0 < 2 * Real.pi * waveletAdmissibilityConst ψ := by positivity
  have hbox0 : cwtTruncatedReconstruct ψ ψ (1 / 2) 2 0 (-1) 1 = 0 := by
    rw [cwtTruncatedReconstruct_def]
    have hsub : {p : ℝ × ℝ | (1 / 2 : ℝ) ≤ |p.1| ∧ |p.1| ≤ 2 ∧ |p.2| ≤ 0} ⊆
        univ ×ˢ ({0} : Set ℝ) := by
      rintro ⟨a, b⟩ ⟨_, _, hb⟩; exact ⟨mem_univ _, by simpa [abs_nonpos_iff] using hb⟩
    have hnull : (volume.prod volume)
        {p : ℝ × ℝ | (1 / 2 : ℝ) ≤ |p.1| ∧ |p.1| ≤ 2 ∧ |p.2| ≤ 0} = 0 :=
      measure_mono_null hsub (by rw [Measure.prod_prod, measure_singleton, mul_zero])
    exact setIntegral_measure_zero _ hnull
  have hmid0 : midBound (1 / 2) 2 0 (-1) 1 = 0 := by simp [midBound]
  have hrhs0 : rhsBound (1 / 2) 2 0 = 0 := by simp [rhsBound]
  have hpart_a : midBound (1 / 2) 2 0 (-1) 1 <
        ‖fLp - cwtTruncatedReconstruct ψ ψ (1 / 2) 2 0 (-1) 1‖ ∧
      rhsBound (1 / 2) 2 0 < ‖fLp - cwtTruncatedReconstruct ψ ψ (1 / 2) 2 0 (-1) 1‖ := by
    rw [hbox0, sub_zero, hmid0, hrhs0]; exact ⟨hpos, hpos⟩
  have hnorm_bf (ω : ℝ) : ‖bochnerFourier ψ ω‖ ≤
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖ := by
    simpa only [Module.finrank_self ℝ, Nat.cast_one] using norm_bochnerFourier_le ψ ω
  let M₀ : ℝ := ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖
  have hM₀_nonneg : 0 ≤ M₀ := by positivity
  let M_rec : ℝ := (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
    (2 * (M₀ * Real.sqrt 2 * M₀)) * ‖fLp‖
  have hM_rec_nonneg : 0 ≤ M_rec := by positivity
  have hvol_shell : volume.real (cwtScaleShell 1 2) ≤ 4 := by
    have hshell_sub : cwtScaleShell 1 2 ⊆ Set.Icc (-2 : ℝ) 2 := fun _ ha ↦ abs_le.mp ha.2
    have hm := measureReal_mono hshell_sub (by simp : volume (Set.Icc (-2 : ℝ) 2) ≠ ⊤)
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hm
    linarith
  have hrec_bd : ∀ {B : ℝ}, 0 < B →
      ‖cwtTruncatedReconstruct ψ ψ 1 2 B (-1) 1‖ ≤ (8 * M_rec) * B := by
    intro B hB
    rw [cwtTruncatedReconstruct_eq_cwtBoxReconstruct, cwtBoxReconstruct_def]
    let E : Set (ℝ × ℝ) := cwtScaleShell 1 2 ×ˢ Set.Icc (-B) B
    have hE_fin : (volume.prod volume) E < ⊤ :=
      ((isCompact_cwtScaleShell 1 2).prod isCompact_Icc).measure_lt_top
    have hpt : ∀ p ∈ E,
        ‖((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
            ∫ ω in Set.Icc (-1 : ℝ) 1,
              bochnerFourier ψ ω * (Real.sqrt |p.1| : ℂ) *
                Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
                starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
          ((p.1 ^ 2)⁻¹ • waveletAtomLp
            (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2)‖ ≤
          M_rec := by
      rintro ⟨a, b⟩ ⟨ha, _⟩
      simp only [cwtScaleShell_def, mem_ofPred_eq] at ha
      have ha_ne : a ≠ 0 := by intro h0; rw [h0, abs_zero] at ha; linarith
      have ha_sq : 1 ≤ a ^ 2 := by
        have : 1 ≤ |a| ^ 2 := one_le_pow₀ ha.1
        rwa [sq_abs] at this
      have hψLp_eq : (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) =
          fLp := by
        classical exact dite_eq_left hadm.memLp_two
      rw [norm_smul, norm_smul, hψLp_eq, norm_waveletAtomLp _ ha_ne b, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr h2piC_pos.le), Real.norm_eq_abs, abs_inv,
        abs_of_pos (by linarith : 0 < a ^ 2)]
      have hinner : ‖∫ ω in Set.Icc (-1 : ℝ) 1,
            bochnerFourier ψ ω * (Real.sqrt |a| : ℂ) *
              Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (a * ω))‖ ≤ 2 * (M₀ * Real.sqrt 2 * M₀) := by
        refine (norm_setIntegral_le_of_norm_le_const (C := M₀ * Real.sqrt 2 * M₀)
          measure_Icc_lt_top fun ω _ ↦ ?_).trans_eq ?_
        · have hexp : ‖Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I)‖ = 1 :=
            Complex.norm_exp_ofReal_mul_I _
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp, mul_one]
          have h1 := hnorm_bf ω
          have h2 : Real.sqrt |a| ≤ Real.sqrt 2 := Real.sqrt_le_sqrt ha.2
          have h3 := hnorm_bf (a * ω)
          exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) hM₀_nonneg) h3
            (norm_nonneg _) (by positivity)
        · rw [Real.volume_real_Icc_of_le (by norm_num)]; ring
      have ha_inv : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha_sq
      calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
            ‖∫ ω in Set.Icc (-1 : ℝ) 1,
              bochnerFourier ψ ω * (Real.sqrt |a| : ℂ) *
                Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
                starRingEnd ℂ (bochnerFourier ψ (a * ω))‖ * ((a ^ 2)⁻¹ * ‖fLp‖)
          ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
              (2 * (M₀ * Real.sqrt 2 * M₀)) * (1 * ‖fLp‖) := by gcongr
        _ = M_rec := by ring
    have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume.prod volume) hE_fin hpt
    have hvol_E : (volume.prod volume).real E ≤ 8 * B := by
      have hvol2 : volume.real (Set.Icc (-B) B) = 2 * B := by
        rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      change volume.real (cwtScaleShell 1 2) * volume.real (Set.Icc (-B) B) ≤ 8 * B
      rw [hvol2]
      nlinarith [measureReal_nonneg (μ := volume) (s := cwtScaleShell 1 2)]
    refine hnorm_le.trans ?_
    calc M_rec * (volume.prod volume).real E
        ≤ M_rec * (8 * B) := mul_le_mul_of_nonneg_left hvol_E hM_rec_nonneg
      _ = (8 * M_rec) * B := by ring
  let M_un : ℝ := ∫ t : ℝ, ‖ψ t‖
  have hM_un_nonneg : 0 ≤ M_un := integral_nonneg fun _ ↦ norm_nonneg _
  let K_w : ℝ := (2 * Real.pi)⁻¹ * (2 * (M_un * Real.sqrt 2 * M_un))
  have hK_w_nonneg : 0 ≤ K_w := by positivity
  have hmid_bd : ∀ {B : ℝ}, 0 < B →
      midBound 1 2 B (-1) 1 ≤ Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        (8 * K_w ^ 2) * B) := by
    intro B hB
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2piC_pos.le)
    let F_mid : ℝ → ℝ → ℝ := fun a b ↦
      ‖waFouTransform (angularFourier ψ)
        ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) a b‖ ^ 2 / a ^ 2
    have hnorm_un (ω : ℝ) : ‖angularFourier ψ ω‖ ≤ M_un := by
      rw [angularFourier_def]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
      dsimp only; rw [norm_mul, Complex.norm_exp]; simp
    have hwa_eq : ∀ a b : ℝ,
        waFouTransform (angularFourier ψ)
          ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) a b =
          ∫ ω in Set.Icc (-1 : ℝ) 1, bochnerFourier ψ ω * (Real.sqrt |a| : ℂ) *
            Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (a * ω)) := by
      intro a b
      rw [waFouTransform_def]
      have hsqpi : (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hpt : (fun ω : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ) ω *
            (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω))) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun ω : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
            (bochnerFourier ψ ω * (Real.sqrt |a| : ℂ) *
              Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (a * ω)))) := by
        ext ω; by_cases hω : ω ∈ Set.Icc (-1 : ℝ) 1
        · rw [indicator_of_mem hω, indicator_of_mem hω,
            angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
            angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
            show Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) =
              Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring, ← hsqpi]
          ring
        · simp [hω]
      rw [hpt, integral_indicator measurableSet_Icc, integral_const_mul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        Complex.ofReal_one, one_mul]
    have hwa_cont : Continuous (fun p : ℝ × ℝ ↦ waFouTransform (angularFourier ψ)
        ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ waFouTransform (angularFourier ψ)
          ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) p.1 p.2) =
          fun p : ℝ × ℝ ↦ ∫ ω in Set.Icc (-1 : ℝ) 1, bochnerFourier ψ ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)) from funext fun p ↦ hwa_eq p.1 p.2]
      exact continuous_setIntegral_bochnerFourier_mul hψ_int hψ_int isCompact_Icc
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F_mid p.1 p.2)
        (cwtScaleShell 1 2 ×ˢ Set.Icc (-B) B) :=
      ((hwa_cont.norm.pow 2).continuousOn).div ((continuous_fst.pow 2).continuousOn)
        fun p hp ↦ pow_ne_zero 2 (by intro h0; have := hp.1.1; rw [h0, abs_zero] at this; linarith)
    have hwa_bd : ∀ a ∈ cwtScaleShell 1 2, ∀ b : ℝ,
        ‖waFouTransform (angularFourier ψ)
          ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) a b‖ ≤ K_w := by
      intro a ha b
      rw [waFouTransform_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hind : ∫ ω : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ) ω *
            (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω)) =
          ∫ ω in Set.Icc (-1 : ℝ) 1, angularFourier ψ ω * (Real.sqrt |a| : ℂ) *
            Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω)) := by
        have hpt : (fun ω : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ) ω *
              (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
              starRingEnd ℂ (angularFourier ψ (a * ω))) =
            (Set.Icc (-1 : ℝ) 1).indicator (fun ω : ℝ ↦ angularFourier ψ ω *
              (Real.sqrt |a| : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
              starRingEnd ℂ (angularFourier ψ (a * ω))) := by
          ext ω; by_cases hω : ω ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hω]
        rw [hpt, integral_indicator measurableSet_Icc]
      rw [hind]
      refine (norm_setIntegral_le_of_norm_le_const (C := M_un * Real.sqrt 2 * M_un)
        measure_Icc_lt_top fun ω _ ↦ ?_).trans_eq ?_
      · have hexp1 : ‖Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp1, mul_one]
        have h1 := hnorm_un ω
        have h2 : Real.sqrt |a| ≤ Real.sqrt 2 := Real.sqrt_le_sqrt ha.2
        have h3 := hnorm_un (a * ω)
        exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) hM_un_nonneg) h3
          (norm_nonneg _) (by positivity)
      · rw [Real.volume_real_Icc_of_le (by norm_num)]; ring
    have hF_bd : ∀ a ∈ cwtScaleShell 1 2, ∀ b ∈ Set.Icc (-B) B, F_mid a b ≤ K_w ^ 2 := by
      intro a ha b _
      have ha_sq : 1 ≤ a ^ 2 := by
        have : 1 ≤ |a| ^ 2 := one_le_pow₀ ha.1
        rwa [sq_abs] at this
      exact (div_le_self (sq_nonneg _) ha_sq).trans (pow_le_pow_left₀ (norm_nonneg _)
        (hwa_bd a ha b) 2)
    have hint_eq : ∫ a in cwtScaleShell 1 2,
          (∫ b in Set.Icc (-B) B,
            ‖waFouTransform (angularFourier ψ)
              ((Set.Icc (-1 : ℝ) 1).indicator (angularFourier ψ)) a b‖ ^ 2) / a ^ 2 =
        ∫ a in cwtScaleShell 1 2, ∫ b in Set.Icc (-B) B, F_mid a b := by
      refine setIntegral_congr_fun (isCompact_cwtScaleShell 1 2).measurableSet fun a _ ↦ ?_
      rw [← integral_div]
    rw [hint_eq]
    refine (setIntegral_Icc_le_of_continuousOn (isCompact_cwtScaleShell 1 2) hB.le (sq_nonneg _)
      hF_cont (fun _ _ _ _ ↦ by dsimp only [F_mid]; positivity) hF_bd).trans ?_
    calc volume.real (cwtScaleShell 1 2) * (2 * B * K_w ^ 2)
        ≤ 4 * (2 * B * K_w ^ 2) := mul_le_mul_of_nonneg_right hvol_shell (by positivity)
      _ = 8 * K_w ^ 2 * B := by ring
  have hrhs_bd : ∀ {B : ℝ}, 0 < B →
      rhsBound 1 2 B ≤ Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        (8 * ‖fLp‖ ^ 4) * B) := by
    intro B hB
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2piC_pos.le)
    let F_rhs : ℝ → ℝ → ℝ := fun a b ↦ ‖cwt ψ ψ a b‖ ^ 2 / a ^ 2
    have hψ_mem : MemLp ψ 2 volume := hadm.memLp_two
    have hcwt_eq : ∀ p : ℝ × ℝ, cwt ψ ψ p.1 p.2 = ⟪waveletAtomLp fLp p.1 p.2, fLp⟫_ℂ := by
      intro p
      have h1 : cwtLp fLp fLp p.1 p.2 = cwt ψ ψ p.1 p.2 := cwtLp_toLp_eq_cwt hψ_mem hψ_mem p.1 p.2
      rw [← h1, cwtLp_apply]
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F_rhs p.1 p.2)
        (cwtScaleShell 1 2 ×ˢ Set.Icc (-B) B) := by
      have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ cwt ψ ψ p.1 p.2)
          (cwtScaleShell 1 2 ×ˢ Set.Icc (-B) B) := by
        rw [show (fun p : ℝ × ℝ ↦ cwt ψ ψ p.1 p.2) =
            fun p : ℝ × ℝ ↦ ⟪waveletAtomLp fLp p.1 p.2, fLp⟫_ℂ from funext hcwt_eq]
        exact (ContinuousOn.inner (continuousOn_waveletAtomLp fLp |>.mono fun p hp ↦ by
          intro h0; have := hp.1.1; rw [h0, abs_zero] at this; linarith) continuousOn_const)
      exact (hc1.norm.pow 2).div ((continuous_fst.pow 2).continuousOn)
        fun p hp ↦ pow_ne_zero 2 (by intro h0; have := hp.1.1; rw [h0, abs_zero] at this; linarith)
    have hF_bd : ∀ a ∈ cwtScaleShell 1 2, ∀ b ∈ Set.Icc (-B) B, F_rhs a b ≤ ‖fLp‖ ^ 4 := by
      intro a ha b _
      have ha_sq : 1 ≤ a ^ 2 := by
        have : 1 ≤ |a| ^ 2 := one_le_pow₀ ha.1
        rwa [sq_abs] at this
      have hcwt_le : ‖cwt ψ ψ a b‖ ≤ ‖fLp‖ ^ 2 := by
        rw [hcwt_eq (a, b), ← cwtLp_apply, sq]
        exact norm_cwtLp_le_mul fLp fLp a b
      have hpow4 : ‖cwt ψ ψ a b‖ ^ 2 ≤ ‖fLp‖ ^ 4 := by
        calc ‖cwt ψ ψ a b‖ ^ 2
            ≤ (‖fLp‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcwt_le 2
          _ = ‖fLp‖ ^ 4 := by ring
      exact (div_le_self (sq_nonneg _) ha_sq).trans hpow4
    have hint_eq : ∫ a in cwtScaleShell 1 2,
          (∫ b in Set.Icc (-B) B, ‖cwt ψ ψ a b‖ ^ 2) / a ^ 2 =
        ∫ a in cwtScaleShell 1 2, ∫ b in Set.Icc (-B) B, F_rhs a b := by
      refine setIntegral_congr_fun (isCompact_cwtScaleShell 1 2).measurableSet fun a _ ↦ ?_
      rw [← integral_div]
    rw [hint_eq]
    refine (setIntegral_Icc_le_of_continuousOn (isCompact_cwtScaleShell 1 2) hB.le (by positivity)
      hF_cont (fun _ _ _ _ ↦ by dsimp only [F_rhs]; positivity) hF_bd).trans ?_
    calc volume.real (cwtScaleShell 1 2) * (2 * B * ‖fLp‖ ^ 4)
        ≤ 4 * (2 * B * ‖fLp‖ ^ 4) := mul_le_mul_of_nonneg_right hvol_shell (by positivity)
      _ = 8 * ‖fLp‖ ^ 4 * B := by ring
  let B₀ : ℝ := min (‖fLp‖ / (2 * (8 * M_rec + 1)))
    (min ((‖fLp‖ / 4) ^ 2 / ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        (8 * K_w ^ 2 + 1)))
      ((‖fLp‖ / 4) ^ 2 / ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
        (8 * ‖fLp‖ ^ 4 + 1))))
  have hB₀_pos : 0 < B₀ := by positivity
  have hpart_b : ∃ B : ℝ, 0 < B ∧
      midBound 1 2 B (-1) 1 < ‖fLp - cwtTruncatedReconstruct ψ ψ 1 2 B (-1) 1‖ ∧
      rhsBound 1 2 B < ‖fLp - cwtTruncatedReconstruct ψ ψ 1 2 B (-1) 1‖ := by
    have hrec_half : ‖cwtTruncatedReconstruct ψ ψ 1 2 B₀ (-1) 1‖ ≤ ‖fLp‖ / 2 := by
      have hB1 : B₀ ≤ ‖fLp‖ / (2 * (8 * M_rec + 1)) := min_le_left _ _
      calc ‖cwtTruncatedReconstruct ψ ψ 1 2 B₀ (-1) 1‖
          ≤ (8 * M_rec) * B₀ := hrec_bd hB₀_pos
        _ ≤ (8 * M_rec + 1) * B₀ := by nlinarith
        _ ≤ (8 * M_rec + 1) * (‖fLp‖ / (2 * (8 * M_rec + 1))) :=
            mul_le_mul_of_nonneg_left hB1 (by positivity)
        _ = ‖fLp‖ / 2 := by field_simp [show 8 * M_rec + 1 ≠ 0 by positivity]
    have hlhs : ‖fLp‖ / 2 ≤ ‖fLp - cwtTruncatedReconstruct ψ ψ 1 2 B₀ (-1) 1‖ := by
      have htri := norm_sub_norm_le fLp (cwtTruncatedReconstruct ψ ψ 1 2 B₀ (-1) 1)
      linarith
    have hmid_lt : midBound 1 2 B₀ (-1) 1 ≤ ‖fLp‖ / 4 := by
      have hB2 : B₀ ≤ (‖fLp‖ / 4) ^ 2 /
          ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hsq : (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2) * B₀ ≤
          (‖fLp‖ / 4) ^ 2 := by
        calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2) * B₀
            ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2 + 1) * B₀ := by
              have hinv : 0 ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ := by positivity
              nlinarith
          _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2 + 1) *
                ((‖fLp‖ / 4) ^ 2 /
                  ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left hB2 (by positivity)
          _ = (‖fLp‖ / 4) ^ 2 := by
              field_simp [show (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
                (8 * K_w ^ 2 + 1) ≠ 0 by positivity]
      calc midBound 1 2 B₀ (-1) 1
          ≤ Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * K_w ^ 2) * B₀) :=
            hmid_bd hB₀_pos
        _ ≤ Real.sqrt ((‖fLp‖ / 4) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖fLp‖ / 4 := Real.sqrt_sq (by positivity)
    have hrhs_lt : rhsBound 1 2 B₀ ≤ ‖fLp‖ / 4 := by
      have hB3 : B₀ ≤ (‖fLp‖ / 4) ^ 2 /
          ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4 + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq : (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4) * B₀ ≤
          (‖fLp‖ / 4) ^ 2 := by
        calc (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4) * B₀
            ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4 + 1) * B₀ := by
              have hinv : 0 ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ := by positivity
              nlinarith
          _ ≤ (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4 + 1) *
                ((‖fLp‖ / 4) ^ 2 /
                  ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4 + 1))) :=
              mul_le_mul_of_nonneg_left hB3 (by positivity)
          _ = (‖fLp‖ / 4) ^ 2 := by
              field_simp [show (2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
                (8 * ‖fLp‖ ^ 4 + 1) ≠ 0 by positivity]
      calc rhsBound 1 2 B₀
          ≤ Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ * (8 * ‖fLp‖ ^ 4) * B₀) :=
            hrhs_bd hB₀_pos
        _ ≤ Real.sqrt ((‖fLp‖ / 4) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖fLp‖ / 4 := Real.sqrt_sq (by positivity)
    exact ⟨B₀, hB₀_pos, by linarith, by linarith⟩
  have hmoyal := cwt_moyal_energy hψ_int hadm.memLp_two hψ_int hadm
  have hnorm_sq : ∫ t : ℝ, ‖ψ t‖ ^ 2 = ‖fLp‖ ^ 2 := by
    have hre : ‖fLp‖ ^ 2 = RCLike.re ⟪fLp, fLp⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have hmem : MemLp ψ 2 volume := hadm.memLp_two
    have hcoe : (⇑fLp : ℝ → ℂ) =ᵐ[volume] ψ := hmem.coeFn_toLp
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with t ht
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht]
  have hpart_c : Real.sqrt ((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ *
      ∫ a : ℝ, (∫ b : ℝ, ‖cwt ψ ψ a b‖ ^ 2) / a ^ 2) = ‖fLp‖ := by
    rw [hmoyal, hnorm_sq, ← mul_assoc, inv_mul_cancel₀ h2piC_pos.ne', one_mul,
      Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hpart_a, hpart_b, hpart_c⟩

/-! ### 5. Section 5.3, Remark 2, Eq. (19): Missing `√|a|` Inside the Inner `ω`-Integral -/

private lemma hasCompactSupport_bochnerFourier_bandlimitedWavelet :
    HasCompactSupport (bochnerFourier bandlimitedWavelet) := by
  refine Real.hasCompactSupport_bandlimitedTestHat.mono fun ω hω ↦ ?_
  rw [Function.mem_support] at hω ⊢
  intro h0; apply hω
  change bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω = 0
  rw [bochnerFourier_bandlimitedTest, h0, mul_zero, Complex.ofReal_zero]

private lemma continuous_bochnerFourier_bandlimitedWavelet :
    Continuous (bochnerFourier bandlimitedWavelet) :=
  continuous_bochnerFourier integrable_bandlimitedWavelet

/-- **Erratum 5b (Sec 5.3, Remark 2, Eq. (19), `RYM10.tex:290–295`)**: literal Eq. (19) omits
`√|a|` inside the inner `ω`-integral while retaining `|a|^{-1/2}` inside `ψ_{a,b}` outside.
On `f = bandlimitedWavelet` and dilated mother wavelet `ψ(t) = bandlimitedWavelet (t / 16)`
(both in `L¹(ℝ) ∩ L²(ℝ)`, with `IsAdmissibleWavelet ψ`), evaluating at `t = 0` yields a real
integral strictly exceeding `(3 / 2) * (f 0).re > (f 0).re`, refuting literal Eq. (19). -/
theorem erratum_eq19_missing_sqrt_abs :
    let f : ℝ → ℂ := bandlimitedWavelet
    let ψ : ℝ → ℂ := fun t ↦ bandlimitedWavelet (t / 16)
    let Cψ_paper : ℝ := 2 * Real.pi * waveletAdmissibilityConst ψ
    let literalEq19_at_zero : ℂ :=
      (((2 * Real.pi * Cψ_paper)⁻¹ : ℝ) : ℂ) *
        ∫ a : ℝ, (∫ b : ℝ,
          cwtAtom ψ a b 0 *
            ∫ ω : ℝ, angularFourier f ω *
              Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
              starRingEnd ℂ (angularFourier ψ (a * ω))) / (a ^ 2 : ℂ)
    Integrable f volume ∧ MemLp f 2 volume ∧
      Integrable ψ volume ∧ IsAdmissibleWavelet ψ ∧
      0 < (f 0).re ∧ (3 / 2 : ℝ) * (f 0).re < literalEq19_at_zero.re ∧
      literalEq19_at_zero ≠ f 0 := by
  intro f ψ Cψ_paper literalEq19_at_zero
  have hf_int : Integrable f volume := integrable_bandlimitedWavelet
  have hf_mem2 : MemLp f 2 volume := isAdmissibleWavelet_bandlimitedTest.memLp_two
  have hψ_eq : ψ = fun t : ℝ ↦ f ((16 : ℝ)⁻¹ * t) := by
    ext t; simp [ψ, f, div_eq_mul_inv, mul_comm]
  have hψ_int : Integrable ψ volume := by
    rw [hψ_eq]; exact hf_int.comp_mul_left' (by norm_num : (16 : ℝ)⁻¹ ≠ 0)
  have hψ_mem2 : MemLp ψ 2 volume := by
    rw [hψ_eq, memLp_iff]; simp_rw [← smul_eq_mul]
    rw [eLpNorm_comp_smul_two hf_mem2.aestronglyMeasurable (by norm_num : (16 : ℝ)⁻¹ ≠ 0)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem2.eLpNorm_lt_top
  have hΨ_bf : ∀ ξ : ℝ, bochnerFourier ψ ξ = (16 : ℂ) * bochnerFourier f (16 * ξ) := fun ξ ↦ by
    rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self ℝ]
    simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
    have hchg := (Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp (-((16 * ξ * u : ℝ) : ℂ) * Complex.I) * f u)
      (16 : ℝ)⁻¹).symm
    rw [show |(16 : ℝ)⁻¹⁻¹| = (16 : ℝ) by norm_num, Complex.real_smul] at hchg
    have hpt : (fun t : ℝ ↦ Complex.exp (-((ξ * t : ℝ) : ℂ) * Complex.I) * ψ t) =
        fun t : ℝ ↦ Complex.exp (-((16 * ξ * ((16 : ℝ)⁻¹ * t) : ℝ) : ℂ) * Complex.I) *
          f ((16 : ℝ)⁻¹ * t) := by
      ext t; simp only [ψ, f, div_eq_mul_inv, mul_comm t (16 : ℝ)⁻¹]; congr 2; push_cast; ring
    rw [hpt, ← hchg]; push_cast; ring
  have hΨ_norm_div : (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) =
      fun ω : ℝ ↦ 4096 * (‖bochnerFourier f (16 * ω)‖ ^ 2 / |16 * ω|) := by
    ext ω; rw [hΨ_bf, norm_mul, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num, mul_pow,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; ring
  have hCψ_eq : waveletAdmissibilityConst ψ = 256 * waveletAdmissibilityConst f := by
    rw [waveletAdmissibilityConst_def, waveletAdmissibilityConst_def]
    have hchg := (Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ‖bochnerFourier f u‖ ^ 2 / |u|) (16 : ℝ)).symm
    rw [show |(16 : ℝ)⁻¹| = (16 : ℝ)⁻¹ by norm_num, smul_eq_mul] at hchg
    rw [hΨ_norm_div, integral_const_mul, ← hchg]; ring
  have hdiv_int : Integrable (fun ω : ℝ ↦ ‖bochnerFourier ψ ω‖ ^ 2 / |ω|) volume := by
    rw [hΨ_norm_div]
    exact (isAdmissibleWavelet_bandlimitedTest.integrable_div_abs.comp_mul_left'
      (by norm_num : (16 : ℝ) ≠ 0)).const_mul 4096
  have hψ_adm : IsAdmissibleWavelet ψ :=
    ⟨hψ_mem2,
      hCψ_eq ▸ mul_pos (by norm_num) isAdmissibleWavelet_bandlimitedTest.pos_admissibilityConst,
      hdiv_int⟩
  have hbf_nonneg : ∀ ω : ℝ, (bochnerFourier f ω).re = ‖bochnerFourier f ω‖ ∧
      (bochnerFourier f ω).im = 0 := fun ω ↦ by
    change (bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω).re =
        ‖bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω‖ ∧
      (bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω).im = 0
    rw [bochnerFourier_bandlimitedTest]
    have hnn : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.bandlimitedTestHat ω :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.bandlimitedTestHat_nonneg ω)
    rw [Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact ⟨rfl, rfl⟩
  have hbf_int : Integrable (bochnerFourier f) volume :=
    continuous_bochnerFourier_bandlimitedWavelet.integrable_of_hasCompactSupport
      hasCompactSupport_bochnerFourier_bandlimitedWavelet
  have hf0_re : (f 0).re = ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ ω : ℝ, (bochnerFourier f ω).re := by
    have hcont_f : Continuous f :=
      Complex.continuous_ofReal.comp (Real.contDiff_bandlimitedTest (n := 0)).continuous
    have hang_int : Integrable (angularFourier f) volume := by
      rw [show angularFourier f = fun ω ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          bochnerFourier f ω from funext (angularFourier_eq_sqrt_two_pi_mul_bochnerFourier f)]
      exact hbf_int.const_mul _
    have hinv0 := angularInv_angularFourier_eq hf_int hang_int hcont_f.continuousAt (t := 0)
    have hlhs : ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          angularInvFourier (angularFourier f) ((0 : ℝ) : ℂ)) =
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∫ ω : ℝ, bochnerFourier f ω := by
      rw [inv_two_pi_angularInvFourier_eq_inv_sqrt_two_pi_mul_bochnerFourierInv,
        bochnerFourierInv_def, Module.finrank_self ℝ]
      simp only [Nat.cast_one, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.real_smul, smul_eq_mul, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hbf_eq : angularFourier f = fun ω ↦
          (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * bochnerFourier f ω :=
        funext (angularFourier_eq_sqrt_two_pi_mul_bochnerFourier f)
      rw [hbf_eq, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
        show -(1 / 2 : ℝ) + -(1 : ℝ) / 2 + (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    rw [hlhs] at hinv0
    have hre := congrArg Complex.re hinv0.symm
    have hint_re : (∫ ω : ℝ, bochnerFourier f ω).re = ∫ ω : ℝ, (bochnerFourier f ω).re :=
      (integral_re hbf_int).symm
    rw [Complex.re_ofReal_mul, hint_re] at hre
    simpa [neg_div] using hre
  have hf0_pos : 0 < (f 0).re := by
    rw [hf0_re]; refine mul_pos (by positivity) ?_
    have hpt : (fun ω : ℝ ↦ (bochnerFourier f ω).re) =
        fun ω : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.bandlimitedTestHat ω := by
      ext ω; change (bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω).re = _
      rw [bochnerFourier_bandlimitedTest, Complex.ofReal_re]
    rw [hpt, integral_const_mul]
    have hpos := Real.bandlimitedTestHat_pos_integral 1 (-1) one_pos
    have hsimp : (fun η : ℝ ↦ |η| ^ (-(1 : ℝ) * (-1) - 1) * |Real.bandlimitedTestHat η| ^ (1 : ℝ)) =
        fun η : ℝ ↦ Real.bandlimitedTestHat η := by
      ext η; simp [abs_of_nonneg (Real.bandlimitedTestHat_nonneg η)]
    rw [hsimp] at hpos; exact mul_pos (by positivity) hpos
  have hinner_b : ∀ {a : ℝ}, a ≠ 0 →
      (∫ b : ℝ, cwtAtom ψ a b 0 *
        ∫ ω : ℝ, angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
          starRingEnd ℂ (angularFourier ψ (a * ω))) =
      ((2 * Real.pi * (Real.sqrt |a| * (2 * Real.pi) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ ω : ℝ, bochnerFourier f ω * ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
    intro a ha
    have hbf_real_a :
        ∀ ω : ℝ, starRingEnd ℂ (bochnerFourier ψ (a * ω)) = bochnerFourier ψ (a * ω) := fun ω ↦ by
      rw [hΨ_bf, map_mul, Complex.conj_ofNat, Complex.conj_eq_iff_im.mpr (hbf_nonneg _).2]
    have hwa_real : ∀ t : ℝ, starRingEnd ℂ (ψ t) = ψ t := fun t ↦ by simp [ψ, bandlimitedWavelet]
    have hinner_eq : (fun b : ℝ ↦
        cwtAtom ψ a b 0 *
          ∫ ω : ℝ, angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω))) =
        fun b : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
          (starRingEnd ℂ (cwtAtom ψ a 0 b) *
            bochnerFourierInv (fun ω ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω))) b) := by
      ext b
      have hψ_even : ψ (-b / a) = ψ (b / a) := by
        simp only [ψ, bandlimitedWavelet]; congr 1
        rw [show (-b / a) / 16 = -(b / a / 16) by ring, Real.bandlimitedTest_even]
      have hwa0 : cwtAtom ψ a b 0 = starRingEnd ℂ (cwtAtom ψ a 0 b) := by
        simp only [cwtAtom_apply, zero_sub, sub_zero, map_mul, Complex.conj_ofReal, hwa_real,
          hψ_even]
      let H : ℝ → ℂ := fun ω ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω))
      have hbf_inv : bochnerFourierInv H b =
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) * H ω := by
        rw [bochnerFourierInv_def, Module.finrank_self ℝ]
        simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
      have hang_eq : (∫ ω : ℝ, angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω))) =
          ((2 * Real.pi : ℝ) : ℂ) * bochnerFourierInv H b := by
        have hpt : (fun ω : ℝ ↦ angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
              starRingEnd ℂ (angularFourier ψ (a * ω))) =
            fun ω : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) * H ω) := by
          ext ω; dsimp only [H]
          rw [angularFourier_eq_sqrt_two_pi_mul_bochnerFourier,
            angularFourier_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
            show Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) =
              Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring]
          ring
        have hpi_half : ((2 * Real.pi : ℝ) : ℂ) *
              (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
            (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (2 * Real.pi)]
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]; norm_num
        rw [hpt, integral_const_mul, hbf_inv, ← mul_assoc, hpi_half]
      rw [hwa0, hang_eq]; ring
    rw [hinner_eq, integral_const_mul]
    let H : ℝ → ℂ := fun ω ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      bochnerFourier f ω * starRingEnd ℂ (bochnerFourier ψ (a * ω))
    have hH_cont : Continuous H :=
      ((continuous_const.mul continuous_bochnerFourier_bandlimitedWavelet).mul
        (Complex.continuous_conj.comp ((continuous_bochnerFourier hψ_int).comp
          (continuous_const.mul continuous_id))))
    have hH_supp : HasCompactSupport H :=
      hasCompactSupport_bochnerFourier_bandlimitedWavelet.mono fun ω hω ↦ by
        rw [Function.mem_support] at hω ⊢; intro h0; apply hω
        dsimp only [H]; rw [show f = bandlimitedWavelet from rfl, h0, mul_zero, zero_mul]
    have hpair := integral_star_mul_bochnerFourierInv_eq
      (hψ_int.cwtAtom ha 0) (hψ_mem2.cwtAtom ha 0)
      (hH_cont.integrable_of_hasCompactSupport hH_supp)
      (hH_cont.memLp_of_hasCompactSupport hH_supp)
    have hrhs_eq : (∫ ω : ℝ, starRingEnd ℂ (bochnerFourier (cwtAtom ψ a 0) ω) * H ω) =
        ((Real.sqrt |a| * (2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ ω : ℝ, bochnerFourier f ω * ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; rw [bochnerFourier_cwtAtom ψ ha 0 ω]
      simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, map_mul,
        Complex.conj_ofReal]
      dsimp only [H]
      have hsq : starRingEnd ℂ (bochnerFourier ψ (a * ω)) * bochnerFourier ψ (a * ω) =
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hsq2 : starRingEnd ℂ (bochnerFourier ψ (a * ω)) *
          starRingEnd ℂ (bochnerFourier ψ (a * ω)) =
          ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by rw [← hsq, hbf_real_a]
      rw [Complex.ofReal_mul]
      calc (Real.sqrt |a| : ℂ) * starRingEnd ℂ (bochnerFourier ψ (a * ω)) *
            ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * bochnerFourier f ω *
              starRingEnd ℂ (bochnerFourier ψ (a * ω)))
          = ((Real.sqrt |a| : ℂ) * (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
              (bochnerFourier f ω * (starRingEnd ℂ (bochnerFourier ψ (a * ω)) *
                starRingEnd ℂ (bochnerFourier ψ (a * ω)))) := by ring
        _ = _ := by rw [hsq2]
    change ((2 * Real.pi : ℝ) : ℂ) *
        ∫ b : ℝ, starRingEnd ℂ (cwtAtom ψ a 0 b) * bochnerFourierInv H b = _
    rw [hpair, hrhs_eq, ← mul_assoc, ← Complex.ofReal_mul]
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (bochnerFourier f p.2).re *
    (‖bochnerFourier ψ (p.1 * p.2)‖ ^ 2 * (Real.sqrt |p.1| / p.1 ^ 2))
  have hΨ_supp : ∀ u : ℝ, ‖bochnerFourier ψ u‖ ≠ 0 → 5 / 128 ≤ |u| ∧ |u| ≤ 7 / 128 :=
    fun u hu ↦ by
      rw [hΨ_bf, norm_mul, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num] at hu
      have hne : bochnerFourier f (16 * u) ≠ 0 := by intro h0; apply hu; rw [h0]; simp
      have hmem : 5 / 8 ≤ |16 * u| ∧ |16 * u| ≤ 7 / 8 := by
        by_contra hnot; apply hne
        change bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) (16 * u) = 0
        rw [bochnerFourier_bandlimitedTest, Real.bandlimitedTestHat_eq_zero_of_not_mem hnot]; simp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hmem
      exact ⟨by linarith, by linarith⟩
  have hF_supp : ∀ ω : ℝ, (bochnerFourier f ω).re ≠ 0 → 5 / 8 ≤ |ω| ∧ |ω| ≤ 7 / 8 :=
    fun ω hω ↦ by
      by_contra hnot; apply hω
      change (bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) ω).re = 0
      rw [bochnerFourier_bandlimitedTest, Real.bandlimitedTestHat_eq_zero_of_not_mem hnot]; simp
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hcont_re : Continuous (fun ω : ℝ ↦ (bochnerFourier f ω).re) :=
    Complex.continuous_re.comp continuous_bochnerFourier_bandlimitedWavelet
  have hF_int_re : Integrable (fun ω : ℝ ↦ (bochnerFourier f ω).re) volume :=
    hcont_re.integrable_of_hasCompactSupport
      (hasCompactSupport_bochnerFourier_bandlimitedWavelet.mono fun ω hω ↦ by
        rw [Function.mem_support] at hω ⊢; intro h0; apply hω; exact congrArg Complex.re h0)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    let Mf : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ t : ℝ, ‖f t‖
    let K : ℝ := Real.sqrt (7 / 80) * (5 / 112 : ℝ)⁻¹ ^ 2 * (16 * Mf) ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hcont_ψ_sq : Continuous (fun u : ℝ ↦ ‖bochnerFourier ψ u‖ ^ 2) :=
      (continuous_bochnerFourier hψ_int).norm.pow 2
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
      ((hcont_re.comp continuous_snd).measurable.mul
        ((hcont_ψ_sq.comp (continuous_fst.mul continuous_snd)).measurable.mul
          (((Real.continuous_sqrt.comp continuous_abs).measurable.div
            (continuous_pow 2).measurable).comp continuous_fst.measurable))).aestronglyMeasurable
    have hbox_int : Integrable (fun p : ℝ × ℝ ↦
        (Set.Icc (-(7 / 80 : ℝ)) (7 / 80)).indicator (fun _ : ℝ ↦ K) p.1 *
          (bochnerFourier f p.2).re) (volume.prod volume) :=
      ((integrableOn_const (C := K) (by simp)).integrable_indicator measurableSet_Icc).mul_prod
        hF_int_re
    refine hbox_int.mono' hΦ_meas (.of_forall fun ⟨a, ω⟩ ↦ ?_)
    have hre_nn : 0 ≤ (bochnerFourier f ω).re := by rw [(hbf_nonneg ω).1]; exact norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hre_nn (by positivity))]
    by_cases hf0 : (bochnerFourier f ω).re = 0
    · dsimp only [Φ]; rw [hf0, zero_mul, mul_zero]
    · have hω := hF_supp ω hf0
      by_cases hψ0 : ‖bochnerFourier ψ (a * ω)‖ = 0
      · dsimp only [Φ]; rw [hψ0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hK_nn) a) hre_nn
      · have haω := hΨ_supp (a * ω) hψ0; rw [abs_mul] at haω
        have ha_lo : 5 / 112 ≤ |a| := by nlinarith [haω.1, hω.2]
        have ha_hi : |a| ≤ 7 / 80 := by nlinarith [haω.2, hω.1]
        rw [Set.indicator_of_mem (abs_le.mp ha_hi), mul_comm ((bochnerFourier f ω).re)]
        refine mul_le_mul_of_nonneg_right ?_ hre_nn
        have hψ_bd : ‖bochnerFourier ψ (a * ω)‖ ≤ 16 * Mf := by
          rw [hΨ_bf, norm_mul, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Mf, Module.finrank_self ℝ, Nat.cast_one] using
            norm_bochnerFourier_le f (16 * (a * ω))
        have ha_inv_sq : (a ^ 2)⁻¹ ≤ (5 / 112 : ℝ)⁻¹ ^ 2 := by
          rw [← sq_abs a, ← inv_pow |a| 2]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ha_lo) 2
        have h1 : ‖bochnerFourier ψ (a * ω)‖ ^ 2 ≤ (16 * Mf) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hψ_bd 2
        have h2 : Real.sqrt |a| / a ^ 2 ≤ Real.sqrt (7 / 80) * (5 / 112 : ℝ)⁻¹ ^ 2 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (Real.sqrt_le_sqrt ha_hi) ha_inv_sq (by positivity) (by positivity)
        exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by dsimp only [K]; ring)
  have houter_eq : literalEq19_at_zero.re =
      (waveletAdmissibilityConst ψ)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        ∫ ω : ℝ, (bochnerFourier f ω).re *
          ∫ a : ℝ, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a| / a ^ 2) := by
    have hLHS : (∫ a : ℝ, (∫ b : ℝ,
        cwtAtom ψ a b 0 *
          ∫ ω : ℝ, angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
            starRingEnd ℂ (angularFourier ψ (a * ω))) / (a ^ 2 : ℂ)) =
        ((2 * Real.pi * (2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((∫ a : ℝ, ∫ ω : ℝ, Φ (a, ω) : ℝ) : ℂ) := by
      have ha_ae : (fun a : ℝ ↦ (∫ b : ℝ,
            cwtAtom ψ a b 0 *
              ∫ ω : ℝ, angularFourier f ω * Complex.exp (Complex.I * (b : ℂ) * (ω : ℂ)) *
                starRingEnd ℂ (angularFourier ψ (a * ω))) / (a ^ 2 : ℂ)) =ᵐ[volume]
          fun a : ℝ ↦ ((2 * Real.pi * (2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((∫ ω : ℝ, Φ (a, ω) : ℝ) : ℂ) := by
        filter_upwards [hae_ne] with a ha
        rw [hinner_b ha]
        have hint_re : (∫ ω : ℝ, bochnerFourier f ω * ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ ω : ℝ, (bochnerFourier f ω).re * ‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) := by
          have hpt : (fun ω : ℝ ↦ bochnerFourier f ω * ((‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ)) =
              fun ω : ℝ ↦ (((bochnerFourier f ω).re * ‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) :=
            funext fun ω ↦ by
              have hre : bochnerFourier f ω = (((bochnerFourier f ω).re : ℝ) : ℂ) :=
                Complex.ext rfl (hbf_nonneg ω).2
              conv_lhs => rw [hre, ← Complex.ofReal_mul]
          rw [hpt, integral_complex_ofReal]
        rw [hint_re, show ((2 * Real.pi * (Real.sqrt |a| * (2 * Real.pi) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((∫ ω : ℝ, (bochnerFourier f ω).re * ‖bochnerFourier ψ (a * ω)‖ ^ 2 : ℝ) : ℂ) /
              (a ^ 2 : ℂ) =
            ((2 * Real.pi * (2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              (((∫ ω : ℝ, (bochnerFourier f ω).re * ‖bochnerFourier ψ (a * ω)‖ ^ 2) *
                (Real.sqrt |a| / a ^ 2) : ℝ) : ℂ) by push_cast; ring]
        congr 2; rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [Φ]; ring)
      rw [integral_congr_ae ha_ae, integral_const_mul, integral_complex_ofReal]
    have hcoeff : (2 * Real.pi * Cψ_paper)⁻¹ * (2 * Real.pi * (2 * Real.pi) ^ (1 / 2 : ℝ)) =
        (waveletAdmissibilityConst ψ)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      dsimp only [Cψ_paper]
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hC_ne : waveletAdmissibilityConst ψ ≠ 0 := hψ_adm.pos_admissibilityConst.ne'
      have hrp : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) =
          (2 * Real.pi : ℝ)⁻¹ * (2 * Real.pi : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]; norm_num
      rw [hrp]; field_simp [h2pi_ne, hC_ne]
    dsimp only [literalEq19_at_zero]
    rw [hLHS, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      hcoeff, integral_integral_swap hΦ_int]
    congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Φ]; rw [integral_const_mul]
  have hrad_ω : ∀ {ω : ℝ}, ω ≠ 0 →
      (∫ a : ℝ, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a| / a ^ 2)) =
        |ω| ^ (1 / 2 : ℝ) * ∫ u : ℝ, ‖bochnerFourier ψ u‖ ^ 2 * (Real.sqrt |u| / u ^ 2) := by
    intro ω hω
    have hchg := Measure.integral_comp_mul_right
      (fun u : ℝ ↦ ‖bochnerFourier ψ u‖ ^ 2 * (Real.sqrt |u| / u ^ 2)) ω
    rw [smul_eq_mul] at hchg
    have hpt : (fun a : ℝ ↦ ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a * ω| / (a * ω) ^ 2)) =
        fun a : ℝ ↦ |ω| ^ (-(3 / 2 : ℝ)) *
          (‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a| / a ^ 2)) := by
      ext a
      have hsr : Real.sqrt |a * ω| = Real.sqrt |a| * |ω| ^ (1 / 2 : ℝ) := by
        rw [abs_mul, Real.sqrt_mul (abs_nonneg a), Real.sqrt_eq_rpow |a|, Real.sqrt_eq_rpow |ω|]
      have hω_sq : ω ^ 2 = |ω| ^ (2 : ℝ) := by rw [← sq_abs ω, Real.rpow_two]
      have hrp : |ω| ^ (1 / 2 : ℝ) / |ω| ^ (2 : ℝ) = |ω| ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg ω), ← Real.rpow_add (abs_pos.mpr hω)]
        norm_num
      calc ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a * ω| / (a * ω) ^ 2)
          = ‖bochnerFourier ψ (a * ω)‖ ^ 2 *
              ((Real.sqrt |a| * |ω| ^ (1 / 2 : ℝ)) / (a ^ 2 * |ω| ^ (2 : ℝ))) := by
            rw [hsr, mul_pow, hω_sq]
        _ = (|ω| ^ (1 / 2 : ℝ) / |ω| ^ (2 : ℝ)) *
              (‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a| / a ^ 2)) := by ring
        _ = _ := by rw [hrp]
    rw [hpt, integral_const_mul] at hchg
    have hmul := congrArg (|ω| ^ (3 / 2 : ℝ) * ·) hchg
    rw [← mul_assoc, ← Real.rpow_add (abs_pos.mpr hω),
      show (3 / 2 : ℝ) + -(3 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul,
      abs_inv, ← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add (abs_pos.mpr hω),
      show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num] at hmul
    exact hmul
  let I_u : ℝ := ∫ u : ℝ, ‖bochnerFourier ψ u‖ ^ 2 * (Real.sqrt |u| / u ^ 2)
  let I_f : ℝ := ∫ v : ℝ, ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)
  have hIu_eq : I_u = 1024 * I_f := by
    dsimp only [I_u, I_f]
    have hpt : (fun u : ℝ ↦ ‖bochnerFourier ψ u‖ ^ 2 * (Real.sqrt |u| / u ^ 2)) =
        fun u : ℝ ↦ 16384 *
          (‖bochnerFourier f (16 * u)‖ ^ 2 * (Real.sqrt |16 * u| / (16 * u) ^ 2)) := by
      ext u; rw [hΨ_bf]
      have h16_eq : ‖(16 : ℂ) * bochnerFourier f (16 * u)‖ ^ 2 =
          256 * ‖bochnerFourier f (16 * u)‖ ^ 2 := by
        rw [norm_mul, show ‖(16 : ℂ)‖ = (16 : ℝ) by norm_num, mul_pow]; ring
      have hsr : Real.sqrt |16 * u| = 4 * Real.sqrt |u| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), Real.sqrt_mul (by norm_num),
          show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [h16_eq, hsr]; ring
    rw [hpt, integral_const_mul]
    have hchg := Measure.integral_comp_mul_left
      (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)) (16 : ℝ)
    rw [show |(16 : ℝ)⁻¹| = (16 : ℝ)⁻¹ by norm_num, smul_eq_mul] at hchg; rw [hchg]; ring
  have hIf_pos : 0 < I_f := by
    dsimp only [I_f]
    have hpt2 : (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)) =
        fun v : ℝ ↦ (2 * Real.pi)⁻¹ *
          (|v| ^ (-(3 / 2 : ℝ)) * |Real.bandlimitedTestHat v| ^ (2 : ℝ)) := by
      ext v
      rcases eq_or_ne v 0 with rfl | hv
      · simp [f, bandlimitedWavelet]
      · change ‖bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) v‖ ^ 2 *
            (Real.sqrt |v| / v ^ 2) = _
        rw [bochnerFourier_bandlimitedTest, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_pow,
          ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity),
          show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, Real.sqrt_eq_rpow,
          show v ^ 2 = |v| ^ (2 : ℝ) by rw [← sq_abs v, Real.rpow_two], div_eq_mul_inv,
          ← Real.rpow_neg (abs_nonneg v), ← mul_assoc, mul_assoc _ _ (|v| ^ (-2 : ℝ)),
          ← Real.rpow_add (abs_pos.mpr hv), show (1 / 2 : ℝ) + -2 = -(3 / 2 : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
    rw [hpt2, integral_const_mul]
    have hpos := Real.bandlimitedTestHat_pos_integral 2 (1 / 4) (by norm_num)
    rw [show -(2 : ℝ) * (1 / 4) - 1 = -(3 / 2 : ℝ) by norm_num] at hpos
    exact mul_pos (by positivity) hpos
  have hCf_le_If : waveletAdmissibilityConst f ≤ I_f := by
    rw [waveletAdmissibilityConst_def]
    have hint_div : Integrable (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 / |v|) volume :=
      isAdmissibleWavelet_bandlimitedTest.integrable_div_abs
    have hIf_int : Integrable
        (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)) volume := by
      have hcont : Continuous
          (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)) := by
        rw [continuous_iff_continuousAt]; intro v
        rcases eq_or_ne v 0 with rfl | hv
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards
            [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 5 / 8)] with y hy
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
          change 0 = ‖bochnerFourier (fun t : ℝ ↦ (Real.bandlimitedTest t : ℂ)) y‖ ^ 2 *
            (Real.sqrt |y| / y ^ 2)
          rw [bochnerFourier_bandlimitedTest,
            Real.bandlimitedTestHat_eq_zero_of_not_mem fun h ↦ hy.not_ge h.1]
          simp
        · exact ((continuous_bochnerFourier_bandlimitedWavelet.norm.pow 2).continuousAt).mul
            (((Real.continuous_sqrt.comp continuous_abs).continuousAt).div
              ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hv))
      have hsupp : HasCompactSupport
          (fun v : ℝ ↦ ‖bochnerFourier f v‖ ^ 2 * (Real.sqrt |v| / v ^ 2)) :=
        hasCompactSupport_bochnerFourier_bandlimitedWavelet.mono fun v hv ↦ by
          rw [Function.mem_support] at hv ⊢; intro h0; apply hv
          have hv0 : bochnerFourier f v = 0 := h0
          rw [hv0]; simp
      exact hcont.integrable_of_hasCompactSupport hsupp
    refine integral_mono hint_div hIf_int fun v ↦ ?_
    by_cases hv0 : (bochnerFourier f v).re = 0
    · have hfn : bochnerFourier f v = 0 := Complex.ext hv0 (hbf_nonneg v).2
      rw [hfn]; simp
    · have hv_mem := hF_supp v hv0
      have hv_pos : 0 < |v| := by linarith [hv_mem.1]
      have hle1 : Real.sqrt |v| ≤ 1 := by rw [Real.sqrt_le_one]; linarith [hv_mem.2]
      have h_eq : |v|⁻¹ ≤ Real.sqrt |v| / v ^ 2 := by
        have hv_sq : v ^ 2 = |v| * |v| := by rw [← sq_abs v, sq]
        rw [hv_sq, le_div_iff₀ (mul_pos hv_pos hv_pos)]
        calc |v|⁻¹ * (|v| * |v|) = |v| := by field_simp [hv_pos.ne']
          _ = Real.sqrt |v| * Real.sqrt |v| := (Real.mul_self_sqrt hv_pos.le).symm
          _ ≤ Real.sqrt |v| * 1 := mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg _)
          _ = Real.sqrt |v| := mul_one _
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h_eq (sq_nonneg _)
  have hratio_ge : 4 ≤ (waveletAdmissibilityConst ψ)⁻¹ * I_u := by
    have hCf_pos : 0 < waveletAdmissibilityConst f :=
      isAdmissibleWavelet_bandlimitedTest.pos_admissibilityConst
    rw [hCψ_eq, hIu_eq]
    calc (4 : ℝ) = (256 * waveletAdmissibilityConst f)⁻¹ * (1024 * waveletAdmissibilityConst f) :=
          by field_simp [hCf_pos.ne']; norm_num
      _ ≤ (256 * waveletAdmissibilityConst f)⁻¹ * (1024 * I_f) := by gcongr
  have hω_int : (∫ ω : ℝ, (bochnerFourier f ω).re *
        ∫ a : ℝ, ‖bochnerFourier ψ (a * ω)‖ ^ 2 * (Real.sqrt |a| / a ^ 2)) =
      I_u * ∫ ω : ℝ, (bochnerFourier f ω).re * |ω| ^ (1 / 2 : ℝ) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hae_ne] with ω hω
    rw [hrad_ω hω]; ring
  have hω_lb : (5 / 8 : ℝ) ^ (1 / 2 : ℝ) * ∫ ω : ℝ, (bochnerFourier f ω).re ≤
      ∫ ω : ℝ, (bochnerFourier f ω).re * |ω| ^ (1 / 2 : ℝ) := by
    rw [← integral_const_mul]
    have hint2 : Integrable (fun ω : ℝ ↦ (bochnerFourier f ω).re * |ω| ^ (1 / 2 : ℝ)) volume :=
      (hcont_re.mul ((Real.continuous_sqrt.comp continuous_abs).congr fun x ↦
          Real.sqrt_eq_rpow |x|)).integrable_of_hasCompactSupport
        (hasCompactSupport_bochnerFourier_bandlimitedWavelet.mono fun ω hω ↦ by
          rw [Function.mem_support] at hω ⊢; intro h0; apply hω
          change (bochnerFourier bandlimitedWavelet ω).re * |ω| ^ (1 / 2 : ℝ) = 0
          rw [congrArg Complex.re h0, Complex.zero_re, zero_mul])
    refine integral_mono (hF_int_re.const_mul _) hint2 fun ω ↦ ?_
    by_cases hf0 : (bochnerFourier f ω).re = 0
    · rw [hf0, mul_zero, zero_mul]
    · have hω := hF_supp ω hf0
      have hre_nn : 0 ≤ (bochnerFourier f ω).re := by rw [(hbf_nonneg ω).1]; exact norm_nonneg _
      rw [mul_comm ((5 / 8 : ℝ) ^ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hω.1 (by norm_num)) hre_nn
  have hsqrt_gt : (3 / 8 : ℝ) < (5 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num
  have hint_f_pos : 0 < ∫ ω : ℝ, (bochnerFourier f ω).re := by
    have hre_eq := hf0_re
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (-(1 : ℝ) / 2)]
  have hgt : (3 / 2 : ℝ) * (f 0).re < literalEq19_at_zero.re := by
    rw [houter_eq, hω_int, hf0_re]
    have hpos_pref : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
    calc (3 / 2 : ℝ) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ ω : ℝ, (bochnerFourier f ω).re)
        = (4 * (3 / 8 : ℝ)) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ∫ ω : ℝ, (bochnerFourier f ω).re) := by ring
      _ < (4 * (5 / 8 : ℝ) ^ (1 / 2 : ℝ)) * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ∫ ω : ℝ, (bochnerFourier f ω).re) := by gcongr
      _ = 4 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ((5 / 8 : ℝ) ^ (1 / 2 : ℝ) * ∫ ω : ℝ, (bochnerFourier f ω).re) := by ring
      _ ≤ ((waveletAdmissibilityConst ψ)⁻¹ * I_u) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            ∫ ω : ℝ, (bochnerFourier f ω).re * |ω| ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hratio_ge hpos_pref.le)
            hω_lb (by positivity) (by positivity)
      _ = (waveletAdmissibilityConst ψ)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (I_u * ∫ ω : ℝ, (bochnerFourier f ω).re * |ω| ^ (1 / 2 : ℝ)) := by ring
  refine ⟨hf_int, hf_mem2, hψ_int, hψ_adm, hf0_pos, hgt, ?_⟩
  intro heq; have hre := congrArg Complex.re heq; linarith

end Papers.arxiv_2412_09633
