module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hibatallah Alwazani, Anas Chaaban,
   "Disruptive RIS for Enhancing Key Generation and Secret Transmission in Low-Entropy
   Environments", arXiv:2409.15303 (v1), https://arxiv.org/abs/2409.15303. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.SymmetricCapacity
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Practical Implementation for Secret Key Generation

This module formalizes the practical key generation framework of H. Alwazani and A. Chaaban
(`arXiv:2409.15303v1`), covering phase quantization of circularly symmetric complex Gaussian
channel estimates, key mismatch rate (KMR) and its high-SNR integral approximation, one-time pad
(OTP) perfect secrecy and binary symmetric channel (BSC) reconciliation for the effective secret
key rate (ESKR), and the Pinsker–data-processing upper bound on Eve's key interception
probability.

All results are proved under standard Lean axioms.

## Main declarations

* `complexPhase`, `phaseQuantize`, `phaseQuantize_eq_of_mem_Ioo`,
  `measure_phaseQuantize_complexGaussian1D`, `measureReal_phaseQuantize_complexGaussian1D`,
  `keyLength`: phase extraction into $[0, 2\pi)$, uniform $Q$-sector phase quantization, exact
  uniformity of quantized phases under $\mathcal{CN}(0, v)$, and total key length $F \log_2 Q$.
* `keyMismatchRate`, `matchProbKernel`, `matchProbApprox`, `matchProbApprox_eq_tan`,
  `integral_matchProbKernel_eq`, `matchProbApprox_closedForm`,
  `matchProbApprox_strictAnti_noise`, `matchProbApprox_lt_one`, `matchProbApprox_four_one`,
  `continuousOn_matchProbApprox`, `matchProbApprox_strictAnti_Q`,
  `tendsto_matchProbApprox_nhdsGT_zero`: empirical KMR and high-SNR match probability
  approximation, closed-form integral evaluation, strict monotonicity, continuity on
  $(0, \infty)$, and high-SNR limit $1$.
* `otpXor`, `otpXor_involutive`, `otpXor_decrypt_mismatch`, `otp_ciphertext_hasLaw`,
  `otp_ciphertext_indepFun`, `otp_perfect_secrecy`, `dualStage_otp_perfect_secrecy`,
  `qaryEntropyBase_two_one_sub`, `otp_mismatch_hasLaw_pmfBlockChannel_symChannel`,
  `dualStage_decode_errProb_le`, `dualStage_avg_decode_errProb_le`, `effectiveSKR`,
  `effectiveSKR_pos`, `theorem2_effectiveSKR`, `theorem2_dualStage_achievable`,
  `theorem2_dualStage_converse`, `theorem2_dualStage_endToEnd_achievable`: OTP perfect secrecy,
  dual-stage outer/OTP/inner secrecy and decoding error union bounds, canonical BSC
  mismatch-channel bridge on `InformationTheory.symChannel` and
  `InformationTheory.pmfBlockChannel`, ESKR characterization via
  `InformationTheory.decoderAvgCapacity`, and end-to-end dual-stage achievability and converse.
* `singleBlock_intercept_prob_le_pinsker`, `singleBlock_intercept_prob_le`,
  `singleBlock_intercept_prob_le_bits`, `lemma2_eveInterceptProb_le`,
  `lemma2_eveInterceptProb_le_bits`, `lemma2_eveInterceptProb_phaseQuantize_le`,
  `lemma2_eveInterceptProb_phaseQuantize_le_bits`: single-block and multi-block upper bounds on
  Eve's probability of guessing the entire quantized key via Pinsker's inequality and data
  processing.

## Source correspondence (`main.tex`, `arXiv:2409.15303v1`)

* Subsection `subQ`, `\eqref{quantizedphase}`, `\eqref{keylength}`: `complexPhase`,
  `phaseQuantize`, `phaseQuantize_eq_of_mem_Ioo`, `measure_phaseQuantize_complexGaussian1D`,
  `keyLength`.
* Subsection `submismach`, `\eqref{probappprox}`: `keyMismatchRate`, `matchProbKernel`,
  `matchProbApprox`, `matchProbApprox_eq_tan`, `matchProbApprox_closedForm`,
  `matchProbApprox_strictAnti_noise`, `matchProbApprox_lt_one`, `matchProbApprox_four_one`,
  `continuousOn_matchProbApprox`, `matchProbApprox_strictAnti_Q`,
  `tendsto_matchProbApprox_nhdsGT_zero`.
* Subsection `subeskr`, `\eqref{eqotp}`, Theorem `\label{avgthrough}`,
  `fig:aliceandbobschematic`: `otpXor`, `otp_perfect_secrecy`, `dualStage_otp_perfect_secrecy`,
  `otp_mismatch_hasLaw_pmfBlockChannel_symChannel`, `dualStage_decode_errProb_le`,
  `dualStage_avg_decode_errProb_le`, `effectiveSKR`, `effectiveSKR_pos`, `theorem2_effectiveSKR`,
  `theorem2_dualStage_achievable`, `theorem2_dualStage_converse`,
  `theorem2_dualStage_endToEnd_achievable`.
* Subsection `subEveleak`, Lemma `\label{probEve}`: `singleBlock_intercept_prob_le_pinsker`,
  `singleBlock_intercept_prob_le`, `lemma2_eveInterceptProb_le`,
  `lemma2_eveInterceptProb_phaseQuantize_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_15303

open scoped ComplexOrder ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Phase Quantization and Uniformity -/

section PhaseQuantization

/-- Extract the phase of a complex number into the interval $[0, 2\pi)$ by shifting negative
principal arguments by $2\pi$. -/
noncomputable def complexPhase (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Definitional unfolding of `complexPhase`. -/
theorem complexPhase_def (z : ℂ) :
    complexPhase z = if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi := by rfl

/-- The extracted phase `complexPhase z` is nonnegative for every complex number `z`. -/
theorem complexPhase_nonneg (z : ℂ) : 0 ≤ complexPhase z := by
  rw [complexPhase_def]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

/-- The extracted phase `complexPhase z` is strictly less than $2\pi$. -/
theorem complexPhase_lt_two_pi (z : ℂ) : complexPhase z < 2 * Real.pi := by
  rw [complexPhase_def]; split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith

/-- The phase extraction map `complexPhase` is Borel measurable. -/
theorem measurable_complexPhase : Measurable complexPhase := by
  change Measurable (fun z : ℂ ↦ if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi)
  exact Measurable.ite (measurableSet_le measurable_const Complex.measurable_arg)
    Complex.measurable_arg (Complex.measurable_arg.add_const (2 * Real.pi))

private theorem exp_complexPhase_mul_I (z : ℂ) :
    Complex.exp ((complexPhase z : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
  rw [complexPhase_def]; split_ifs with h
  · rfl
  · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem norm_mul_exp_complexPhase_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((complexPhase z : ℂ) * Complex.I) = z := by
  rw [exp_complexPhase_mul_I, Complex.norm_mul_exp_arg_mul_I]

private theorem complexPhase_real_mul_exp_mul_I {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 ≤ t) (ht : t < 2 * Real.pi) :
    complexPhase ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = t := by
  rw [complexPhase_def, Complex.arg_real_mul _ hr]
  by_cases hle : t ≤ Real.pi
  · have harg : (Complex.exp ((t : ℂ) * Complex.I)).arg = t := by
      rw [Complex.arg_exp_mul_I]; exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
        ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [harg, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
  · push Not at hle
    have hexp : Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp (((t - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hsub : ((t - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (t : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hsub, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have harg : (Complex.exp ((t : ℂ) * Complex.I)).arg = t - 2 * Real.pi := by
      rw [hexp, Complex.arg_exp_mul_I]; exact (toIocMod_eq_self (hp := Real.two_pi_pos)).mpr
        ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [harg, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]; ring

private theorem complexPhase_rot_mul {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < 2 * Real.pi)
    {z : ℂ} (hz : z ≠ 0) :
    complexPhase (Complex.exp ((φ : ℂ) * Complex.I) * z) =
      if φ + complexPhase z < 2 * Real.pi then φ + complexPhase z
      else φ + complexPhase z - 2 * Real.pi := by
  have hdecomp : Complex.exp ((φ : ℂ) * Complex.I) * z =
       (‖z‖ : ℂ) * Complex.exp (((φ + complexPhase z : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← norm_mul_exp_complexPhase_mul_I z]
    push_cast; rw [add_mul, Complex.exp_add]; ring
  split_ifs with hwrap
  · rw [hdecomp]; exact complexPhase_real_mul_exp_mul_I (norm_pos_iff.mpr hz)
      (add_nonneg hφ0 (complexPhase_nonneg z)) hwrap
  · push Not at hwrap
    have hdecomp2 : Complex.exp ((φ : ℂ) * Complex.I) * z =
        (‖z‖ : ℂ) * Complex.exp (((φ + complexPhase z - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [hdecomp]; congr 1
      have hsub : ((φ + complexPhase z - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          ((φ + complexPhase z : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hsub, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hdecomp2]; exact complexPhase_real_mul_exp_mul_I (norm_pos_iff.mpr hz) (by linarith)
      (by linarith [complexPhase_lt_two_pi z])

/-- Uniform phase quantizer mapping a phase angle $\theta \in \mathbb{R}$ to one of $Q$
equal-width quantization bins in `Fin Q`. -/
noncomputable def phaseQuantize (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) : Fin Q :=
  ⟨min (Q - 1) ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊,
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ Nat.one_pos)⟩

/-- Definitional unfolding of `phaseQuantize`. -/
theorem phaseQuantize_def (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) :
    phaseQuantize Q hQ θ =
      ⟨min (Q - 1) ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊,
        lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ Nat.one_pos)⟩ := by rfl

/-- The uniform phase quantizer `phaseQuantize Q hQ` is Borel measurable. -/
theorem measurable_phaseQuantize (Q : ℕ) (hQ : 0 < Q) : Measurable (phaseQuantize Q hQ) := by
  let g : ℕ → Fin Q := fun n ↦
    ⟨min (Q - 1) n, lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hQ Nat.one_pos)⟩
  have h1 : Measurable (fun θ : ℝ ↦ ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊) :=
    Nat.measurable_floor.comp ((measurable_id.mul_const (Q : ℝ)).div_const (2 * Real.pi))
  exact (measurable_from_top (f := g)).comp h1

/-- Sector characterization of `phaseQuantize` on half-open intervals
$[2\pi q / Q, 2\pi(q + 1)/Q)$. -/
theorem phaseQuantize_eq_of_mem_Ico {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (2 * Real.pi * (q : ℝ) / (Q : ℝ))
      (2 * Real.pi * ((q : ℝ) + 1) / (Q : ℝ))) :
    phaseQuantize Q hQ θ = q := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (q.val : ℝ) ≤ θ * (Q : ℝ) / (2 * Real.pi) := by
    rw [le_div_iff₀ h2pi]; have := (div_le_iff₀ hQpos).mp hθ.1; linarith
  have hhi : θ * (Q : ℝ) / (2 * Real.pi) < (q.val : ℝ) + 1 := by
    rw [div_lt_iff₀ h2pi]; have := (lt_div_iff₀ hQpos).mp hθ.2; linarith
  have hfloor : ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊ = q.val :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr ⟨hlo, hhi⟩
  ext; simp only [phaseQuantize_def, hfloor]; exact Nat.min_eq_right (Nat.le_sub_one_of_lt q.isLt)

/-- Sector characterization of `phaseQuantize` on open intervals
$(2\pi q / Q, 2\pi(q + 1)/Q)$. -/
theorem phaseQuantize_eq_of_mem_Ioo {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (2 * Real.pi * (q : ℝ) / (Q : ℝ))
      (2 * Real.pi * ((q : ℝ) + 1) / (Q : ℝ))) :
    phaseQuantize Q hQ θ = q := phaseQuantize_eq_of_mem_Ico hQ q ⟨hθ.1.le, hθ.2⟩

private theorem mem_Ico_of_phaseQuantize_eq {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2pi : θ < 2 * Real.pi) (heq : phaseQuantize Q hQ θ = q) :
    θ ∈ Set.Ico (2 * Real.pi * (q : ℝ) / (Q : ℝ)) (2 * Real.pi * ((q : ℝ) + 1) / (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfloor_lt : ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊ < Q :=
    (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ h2pi).mpr (by nlinarith))
  have hfloor : ⌊θ * (Q : ℝ) / (2 * Real.pi)⌋₊ = q.val := by
    have hval := congrArg Fin.val heq; simp only [phaseQuantize_def] at hval
    rwa [Nat.min_eq_right (Nat.le_sub_one_of_lt hfloor_lt)] at hval
  have hiff := (Nat.floor_eq_iff (by positivity)).mp hfloor
  exact ⟨(div_le_iff₀ hQpos).mpr (by linarith [(le_div_iff₀ h2pi).mp hiff.1]),
    (lt_div_iff₀ hQpos).mpr (by linarith [(div_lt_iff₀ h2pi).mp hiff.2])⟩

private theorem complexGaussian1D_eq_zero_of_volume_eq_zero {v : ℝ} (hv : 0 < v)
    {s : Set ℂ} (hs : volume s = 0) : InformationTheory.complexGaussian1D 0 v s = 0 := by
  obtain ⟨t, hst, ht_meas, ht_vol⟩ := exists_measurable_superset_of_null hs
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosDef := by
    rw [show (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) = Matrix.diagonal (fun _ : Unit ↦ (v : ℂ)) by
      ext ⟨⟩ ⟨⟩; rfl]; exact Matrix.PosDef.diagonal fun _ ↦ Complex.real_lt_real.mpr hv
  have hpre : volume ((fun f : Unit → ℂ ↦ f ()) ⁻¹' t) = 0 :=
    ((MeasureTheory.volume_preserving_funUnique Unit ℂ).measure_preimage
      ht_meas.nullMeasurableSet).trans ht_vol
  have hdens :=
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity (fun _ : Unit ↦ (0 : ℂ)) hC
  have ht_zero : InformationTheory.complexGaussian1D 0 v t = 0 := by
    rw [InformationTheory.complexGaussian1D_def, hdens,
      Measure.map_apply (measurable_pi_apply ()) ht_meas]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ hpre
  exact measure_mono_null hst ht_zero

private theorem volume_complexPhase_eq_zero (θ : ℝ) :
    volume {z : ℂ | complexPhase z = θ} = 0 := by
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hne : Submodule.span ℝ ({w} : Set ℂ) ≠ ⊤ := by
    intro htop; have hmem : Complex.I * w ∈ Submodule.span ℝ ({w} : Set ℂ) := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩; rw [Complex.real_smul] at hc
    have him := congrArg Complex.im (mul_right_cancel₀ (Complex.exp_ne_zero _) hc); simp at him
  have hsub : {z : ℂ | complexPhase z = θ} ⊆ (Submodule.span ℝ ({w} : Set ℂ) : Set ℂ) := by
    intro z hz; rw [Set.mem_ofPred_eq] at hz; refine Submodule.mem_span_singleton.mpr ⟨‖z‖, ?_⟩
    rw [Complex.real_smul]; dsimp only [w]; rw [← hz]; exact norm_mul_exp_complexPhase_mul_I z
  exact measure_mono_null hsub (Measure.addHaar_submodule volume (Submodule.span ℝ {w}) hne)

/-- Under a centered proper complex Gaussian law $\mathcal{CN}(0, v)$ with $v > 0$, the uniform
$Q$-sector phase quantizer outputs each bin in `Fin Q` with equal probability $1 / Q$. -/
theorem measure_phaseQuantize_complexGaussian1D {v : ℝ} (hv : 0 < v)
    {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) :
    InformationTheory.complexGaussian1D 0 v
      {z : ℂ | phaseQuantize Q hQ (complexPhase z) = q} = (Q : ℝ≥0∞)⁻¹ := by
  let μ := InformationTheory.complexGaussian1D 0 v
  let E : Fin Q → Set ℂ := fun k ↦ {z : ℂ | phaseQuantize Q hQ (complexPhase z) = k}
  let S : Fin Q → Set ℂ := fun k ↦ {z : ℂ | z ≠ 0 ∧ complexPhase z ∈
    Set.Ioo (2 * Real.pi * (k : ℝ) / (Q : ℝ)) (2 * Real.pi * ((k.val : ℝ) + 1) / (Q : ℝ))}
  have hE_meas : ∀ k : Fin Q, MeasurableSet (E k) := fun k ↦
    ((measurable_phaseQuantize Q hQ).comp measurable_complexPhase) (MeasurableSet.singleton k)
  have hS_meas : ∀ k : Fin Q, MeasurableSet (S k) := fun k ↦
    (measurableSet_singleton (0 : ℂ)).compl.inter (measurable_complexPhase measurableSet_Ioo)
  have hES : ∀ k : Fin Q, μ (E k) = μ (S k) := by
    intro k; have hsub : S k ⊆ E k := fun z hz ↦ phaseQuantize_eq_of_mem_Ioo hQ k hz.2
    have hdiff : E k \ S k ⊆
        ({(0 : ℂ)} ∪ {z : ℂ | complexPhase z = 2 * Real.pi * (k : ℝ) / (Q : ℝ)}) := by
      intro z hz; by_cases hz0 : z = 0
      · exact Or.inl hz0
      · right; have hIco := mem_Ico_of_phaseQuantize_eq hQ k
          (complexPhase_nonneg z) (complexPhase_lt_two_pi z) hz.1
        by_contra hne; exact hz.2 ⟨hz0, lt_of_le_of_ne hIco.1 (Ne.symm hne), hIco.2⟩
    have hzero : μ (E k \ S k) = 0 := measure_mono_null hdiff (measure_union_null
      (complexGaussian1D_eq_zero_of_volume_eq_zero hv (measure_singleton 0))
      (complexGaussian1D_eq_zero_of_volume_eq_zero hv (volume_complexPhase_eq_zero _)))
    exact (measure_sdiff_null hzero).symm.trans (by rw [sdiff_sdiff_eq_self hsub])
  have hS_eq : ∀ k : Fin Q, μ (S k) = μ (S ⟨0, hQ⟩) := by
    intro k; have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    let φ : ℝ := 2 * Real.pi * (k : ℝ) / (Q : ℝ); have hφ0 : 0 ≤ φ := by positivity
    have hφ_lt : φ < 2 * Real.pi := by
      dsimp only [φ]; rw [div_lt_iff₀ hQpos]
      have hk : (k.val : ℝ) < (Q : ℝ) := Nat.cast_lt.mpr k.isLt; nlinarith [Real.pi_pos]
    have hadd : φ + 2 * Real.pi / (Q : ℝ) = 2 * Real.pi * ((k.val : ℝ) + 1) / (Q : ℝ) := by
      dsimp only [φ]; ring
    have hadd_le : φ + 2 * Real.pi / (Q : ℝ) ≤ 2 * Real.pi := by
      rw [hadd, div_le_iff₀ hQpos]
      have hk1 : ((k.val : ℝ) + 1) ≤ (Q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      nlinarith [Real.pi_pos]
    let u : ℂ := Complex.exp ((φ : ℂ) * Complex.I); have hrot : μ.map (u * ·) = μ := by
      dsimp only [μ, u]; rw [InformationTheory.map_const_mul_complexGaussian1D _ 0 hv.le, mul_zero,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
    have hpre : (u * ·) ⁻¹' (S k) = S ⟨0, hQ⟩ := by
      ext z; simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo, Nat.cast_zero,
        mul_zero, zero_div, zero_add, mul_one]
      constructor
      · rintro ⟨huz, hlo, hhi⟩; have hz0 : z ≠ 0 := right_ne_zero_of_mul huz
        have hph := complexPhase_rot_mul hφ0 hφ_lt hz0; rw [hph] at hlo hhi
        split_ifs at hlo hhi with hwrap
        · exact ⟨hz0, by linarith, by linarith⟩
        · linarith [complexPhase_lt_two_pi z]
      · rintro ⟨hz0, hlo, hhi⟩; have hph := complexPhase_rot_mul hφ0 hφ_lt hz0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : φ + complexPhase z < 2 * Real.pi) h]
          at hph
        exact ⟨mul_ne_zero (Complex.exp_ne_zero _) hz0, by linarith, by linarith⟩
    calc μ (S k) = (μ.map (u * ·)) (S k) := by rw [hrot]
      _ = μ ((u * ·) ⁻¹' (S k)) :=
          Measure.map_apply (measurable_const.mul measurable_id) (hS_meas k)
      _ = μ (S ⟨0, hQ⟩) := by rw [hpre]
  have hE_eq : ∀ k : Fin Q, μ (E k) = μ (E ⟨0, hQ⟩) := fun k ↦
    (hES k).trans ((hS_eq k).trans (hES ⟨0, hQ⟩).symm)
  have hunion : (⋃ k : Fin Q, E k) = Set.univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true, E, mem_ofPred_eq]
    exact ⟨phaseQuantize Q hQ (complexPhase z), rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦
    Set.disjoint_left.mpr fun z hzi hzj ↦ hij (hzi.symm.trans hzj)
  have hsum : (Q : ℝ≥0∞) * μ (E ⟨0, hQ⟩) = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [← hunion, measure_iUnion hdisj hE_meas, tsum_fintype] at h1; simpa [hE_eq] using h1
  have h0 : μ (E ⟨0, hQ⟩) = (Q : ℝ≥0∞)⁻¹ := by
    calc μ (E ⟨0, hQ⟩) = (Q : ℝ≥0∞)⁻¹ * ((Q : ℝ≥0∞) * μ (E ⟨0, hQ⟩)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ))
            (ENNReal.natCast_ne_top Q), one_mul]
      _ = (Q : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  exact (hE_eq q).trans h0

/-- Real-valued uniformity of quantized phases under $\mathcal{CN}(0, v)$ for $v > 0$. -/
theorem measureReal_phaseQuantize_complexGaussian1D {v : ℝ} (hv : 0 < v)
    {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) :
    (InformationTheory.complexGaussian1D 0 v).real
      {z : ℂ | phaseQuantize Q hQ (complexPhase z) = q} = 1 / (Q : ℝ) := by
  rw [Measure.real, measure_phaseQuantize_complexGaussian1D hv hQ q, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Total number of secret key bits extracted over $F$ coherence blocks using $Q$ phase
quantization levels: $n = F \log_2 Q$. -/
noncomputable def keyLength (F Q : ℕ) : ℝ := (F : ℝ) * Real.logb 2 (Q : ℝ)

/-- Definitional unfolding of `keyLength`. -/
theorem keyLength_def (F Q : ℕ) : keyLength F Q = (F : ℝ) * Real.logb 2 (Q : ℝ) := by rfl

/-- The key length `keyLength F Q` is nonnegative whenever $Q \ge 1$. -/
theorem keyLength_nonneg (F : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) : 0 ≤ keyLength F Q :=
  mul_nonneg (Nat.cast_nonneg F) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ))

/-- The key length `keyLength F Q` is strictly positive whenever $F > 0$ and $Q \ge 2$. -/
theorem keyLength_pos {F Q : ℕ} (hF : 0 < F) (hQ : 2 ≤ Q) : 0 < keyLength F Q :=
  mul_pos (Nat.cast_pos.mpr hF)
    (Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by omega) hQ)))

end PhaseQuantization

/-! ### Key Mismatch Rate and High-SNR Match Probability Approximation -/

section KeyMismatchRate

/-- Empirical key mismatch rate (KMR) averaged across $F$ coherence blocks and $L$ switching
periods for two quantized phase processes $\theta_{\mathrm{ba}}$ and $\theta_{\mathrm{ab}}$. -/
noncomputable def keyMismatchRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F L Q : ℕ} (hQ : 0 < Q) (θba θab : Fin F → Fin L → Ω → ℝ) : ℝ :=
  (1 / ((F : ℝ) * (L : ℝ))) * ∑ f : Fin F, ∑ l : Fin L,
    P.real {ω | phaseQuantize Q hQ (θba f l ω) ≠ phaseQuantize Q hQ (θab f l ω)}

/-- Definitional unfolding of `keyMismatchRate`. -/
theorem keyMismatchRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F L Q : ℕ} (hQ : 0 < Q) (θba θab : Fin F → Fin L → Ω → ℝ) :
    keyMismatchRate P hQ θba θab =
      (1 / ((F : ℝ) * (L : ℝ))) * ∑ f : Fin F, ∑ l : Fin L,
        P.real {ω | phaseQuantize Q hQ (θba f l ω) ≠ phaseQuantize Q hQ (θab f l ω)} := by rfl

/-- The empirical key mismatch rate is nonnegative. -/
theorem keyMismatchRate_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F L Q : ℕ} (hQ : 0 < Q) (θba θab : Fin F → Fin L → Ω → ℝ) :
    0 ≤ keyMismatchRate P hQ θba θab :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- For any probability measure `P`, the empirical key mismatch rate is at most $1$. -/
theorem keyMismatchRate_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F L Q : ℕ} (hQ : 0 < Q) (θba θab : Fin F → Fin L → Ω → ℝ) :
    keyMismatchRate P hQ θba θab ≤ 1 := by
  rw [keyMismatchRate_def]
  by_cases hFL : (F : ℝ) * (L : ℝ) = 0
  · rw [hFL, div_zero, zero_mul]; norm_num
  · have hsum : ∑ f : Fin F, ∑ l : Fin L,
        P.real {ω | phaseQuantize Q hQ (θba f l ω) ≠ phaseQuantize Q hQ (θab f l ω)} ≤
        (F : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ _f : Fin F, ∑ _l : Fin L, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        _ = (F : ℝ) * (L : ℝ) := by simp
    calc _ ≤ (1 / ((F : ℝ) * (L : ℝ))) * ((F : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hFL

/-- Smooth trigonometric kernel $\sin^2\theta / (\sin^2\theta + s \cos^2\theta)$ extending
$\tan^2\theta / (\tan^2\theta + s)$ continuously to $\theta = \pi / 2$. -/
noncomputable def matchProbKernel (s θ : ℝ) : ℝ :=
  (Real.sin θ) ^ 2 / ((Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2)

/-- Definitional unfolding of `matchProbKernel`. -/
theorem matchProbKernel_def (s θ : ℝ) :
    matchProbKernel s θ = (Real.sin θ) ^ 2 / ((Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2) := by rfl

private theorem matchProbKernel_denom_pos {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    0 < (Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq θ; have hmin : 0 < min 1 s := lt_min zero_lt_one hs
  nlinarith [min_le_left (1 : ℝ) s, min_le_right (1 : ℝ) s,
    sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]

/-- The match probability kernel is nonnegative for $s \ge 0$ and $\theta \in \mathbb{R}$. -/
theorem matchProbKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : 0 ≤ matchProbKernel s θ :=
  div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _)))

/-- The match probability kernel is bounded above by $1$ for every $s \ge 0$. -/
theorem matchProbKernel_le_one {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : matchProbKernel s θ ≤ 1 :=
  div_le_one_of_le₀ (by linarith [mul_nonneg hs (sq_nonneg (Real.cos θ))])
    (add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _)))

/-- For every $s > 0$, `matchProbKernel s` is continuous on $\mathbb{R}$. -/
theorem continuous_matchProbKernel {s : ℝ} (hs : 0 < s) : Continuous (matchProbKernel s) :=
  (Real.continuous_sin.pow 2).div
    ((Real.continuous_sin.pow 2).add (continuous_const.mul (Real.continuous_cos.pow 2)))
    fun θ ↦ ne_of_gt (matchProbKernel_denom_pos hs θ)

/-- Tangent representation of `matchProbKernel` wherever $\cos\theta \neq 0$. -/
theorem matchProbKernel_eq_tan (s : ℝ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    matchProbKernel s θ = (Real.tan θ) ^ 2 / ((Real.tan θ) ^ 2 + s) := by
  rw [matchProbKernel_def, Real.tan_eq_sin_div_cos, div_pow]
  have hc2 : (Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hadd : (Real.sin θ) ^ 2 / (Real.cos θ) ^ 2 + s =
      ((Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2) / (Real.cos θ) ^ 2 := by field_simp
  rw [hadd, div_div_div_cancel_right₀ hc2]

/-- For every $s > 0$, `matchProbKernel s` is strictly increasing on $[0, \pi / 2]$. -/
theorem matchProbKernel_strictMonoOn {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (matchProbKernel s) (Set.Icc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
    ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ hlt
  have hsin1_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsq_lt : (Real.sin θ₁) ^ 2 < (Real.sin θ₂) ^ 2 := by nlinarith
  rw [matchProbKernel_def, matchProbKernel_def,
    div_lt_div_iff₀ (matchProbKernel_denom_pos hs θ₁) (matchProbKernel_denom_pos hs θ₂)]
  have hid : (Real.sin θ₂) ^ 2 * ((Real.sin θ₁) ^ 2 + s * (Real.cos θ₁) ^ 2) -
        (Real.sin θ₁) ^ 2 * ((Real.sin θ₂) ^ 2 + s * (Real.cos θ₂) ^ 2) =
      s * ((Real.sin θ₂) ^ 2 - (Real.sin θ₁) ^ 2) := by
    linear_combination s * (Real.sin θ₂) ^ 2 * Real.sin_sq_add_cos_sq θ₁ -
        s * (Real.sin θ₁) ^ 2 * Real.sin_sq_add_cos_sq θ₂
  linarith [mul_pos hs (sub_pos.mpr hsq_lt)]

/-- High-SNR phase match probability approximation $\tilde{p}_0(Q, s)$ as a function of the
quantization resolution $Q$ and inverse average SNR $s = \tilde{\sigma}^2$. -/
noncomputable def matchProbApprox (Q : ℕ) (s : ℝ) : ℝ :=
  matchProbKernel s (Real.pi / (Q : ℝ)) / 2 +
    (Q : ℝ) / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ

/-- Definitional unfolding of `matchProbApprox`. -/
theorem matchProbApprox_def (Q : ℕ) (s : ℝ) :
    matchProbApprox Q s = matchProbKernel s (Real.pi / (Q : ℝ)) / 2 +
      (Q : ℝ) / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ := by rfl

/-- Exact tangent form of `matchProbApprox` for $Q \ge 3$, where $\pi / Q < \pi / 2$. -/
theorem matchProbApprox_eq_tan {Q : ℕ} (hQ : 3 ≤ Q) (s : ℝ) :
    matchProbApprox Q s =
      (Real.tan (Real.pi / (Q : ℝ))) ^ 2 / (2 * ((Real.tan (Real.pi / (Q : ℝ))) ^ 2 + s)) +
        (Q : ℝ) / (2 * Real.pi) *
          ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), (Real.tan θ) ^ 2 / ((Real.tan θ) ^ 2 + s) := by
  have hQ3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpiQ_lt : Real.pi / (Q : ℝ) < Real.pi / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
  have hpiQ_pos : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos (by linarith)
  have hcos_end : Real.cos (Real.pi / (Q : ℝ)) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpiQ_lt⟩)
  have hint_eq : (∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), (Real.tan θ) ^ 2 / ((Real.tan θ) ^ 2 + s) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le hpiQ_pos.le] at hθ
      exact matchProbKernel_eq_tan s (ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], lt_of_le_of_lt hθ.2 hpiQ_lt⟩))
  rw [matchProbApprox_def, hint_eq, matchProbKernel_eq_tan s hcos_end, div_div, mul_comm _ 2]

/-- Closed-form evaluation of the integral $\int_0^{\pi / Q} \mathrm{matchProbKernel}(s, \theta)\,
d\theta$ for $Q \ge 3$, $s > 0$, and $s \neq 1$. -/
theorem integral_matchProbKernel_eq {Q : ℕ} (hQ : 3 ≤ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    (∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ) =
      (Real.pi / (Q : ℝ) -
        Real.sqrt s * Real.arctan (Real.tan (Real.pi / (Q : ℝ)) / Real.sqrt s)) / (1 - s) := by
  have hQ3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpiQ_pos : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos (by linarith)
  have hpiQ_lt : Real.pi / (Q : ℝ) < Real.pi / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
  let F : ℝ → ℝ := fun θ ↦ (θ - Real.sqrt s * Real.arctan (Real.tan θ / Real.sqrt s)) / (1 - s)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / (Q : ℝ)),
      HasDerivAt F (matchProbKernel s θ) θ := by
    intro θ hθ; rw [Set.uIcc_of_le hpiQ_pos.le] at hθ
    have hcos : Real.cos θ ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], lt_of_le_of_lt hθ.2 hpiQ_lt⟩)
    have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
    have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hd_tan : HasDerivAt (fun x ↦ Real.tan x / Real.sqrt s)
        ((1 / (Real.cos θ) ^ 2) / Real.sqrt s) θ :=
      (Real.hasDerivAt_tan hcos).div_const (Real.sqrt s)
    have hd_F : HasDerivAt F ((1 - Real.sqrt s *
          (1 / (1 + (Real.tan θ / Real.sqrt s) ^ 2) * (1 / (Real.cos θ) ^ 2 / Real.sqrt s))) /
          (1 - s)) θ :=
      ((hasDerivAt_id θ).sub (hd_tan.arctan.const_mul (Real.sqrt s))).div_const (1 - s)
    convert hd_F using 1
    have hdenom : (Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2 ≠ 0 :=
      ne_of_gt (matchProbKernel_denom_pos hs θ)
    have hc2 : (Real.cos θ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    have h1tan : 1 + (Real.tan θ / Real.sqrt s) ^ 2 =
        ((Real.sin θ) ^ 2 + s * (Real.cos θ) ^ 2) / (s * (Real.cos θ) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hs.le, Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hs.ne', hc2]; ring
    rw [matchProbKernel_def, h1tan]
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hsqrt_ne, h1ms, hdenom, hc2, hs.ne']; nlinarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_matchProbKernel hs).intervalIntegrable 0 (Real.pi / (Q : ℝ)))
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

/-- Closed-form evaluation of the high-SNR match probability approximation `matchProbApprox` for
$Q \ge 3$, $s > 0$, and $s \neq 1$. -/
theorem matchProbApprox_closedForm {Q : ℕ} (hQ : 3 ≤ Q) {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    matchProbApprox Q s =
      (Real.tan (Real.pi / (Q : ℝ))) ^ 2 / (2 * ((Real.tan (Real.pi / (Q : ℝ))) ^ 2 + s)) +
        (Q : ℝ) / (2 * Real.pi) *
          ((Real.pi / (Q : ℝ) -
            Real.sqrt s * Real.arctan (Real.tan (Real.pi / (Q : ℝ)) / Real.sqrt s)) /
            (1 - s)) := by
  have hQ3 : (3 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpiQ_lt : Real.pi / (Q : ℝ) < Real.pi / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
  have hpiQ_pos : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos (by linarith)
  have hcos_end : Real.cos (Real.pi / (Q : ℝ)) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpiQ_lt⟩)
  rw [matchProbApprox_def, integral_matchProbKernel_eq hQ hs hs1,
    matchProbKernel_eq_tan s hcos_end, div_div, mul_comm _ 2]

/-- The high-SNR match probability approximation is nonnegative for every $s \ge 0$. -/
theorem matchProbApprox_nonneg (Q : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ matchProbApprox Q s :=
  add_nonneg (div_nonneg (matchProbKernel_nonneg hs _) (by norm_num)) (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ matchProbKernel_nonneg hs θ))

/-- The high-SNR match probability approximation is at most $1$ for every $s > 0$. -/
theorem matchProbApprox_le_one (Q : ℕ) {s : ℝ} (hs : 0 < s) : matchProbApprox Q s ≤ 1 := by
  rw [matchProbApprox_def]
  by_cases hQ : Q = 0
  · subst hQ; simp [matchProbKernel]
  · have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
    have h1 : matchProbKernel s (Real.pi / (Q : ℝ)) / 2 ≤ 1 / 2 := by
      linarith [matchProbKernel_le_one hs.le (Real.pi / (Q : ℝ))]
    have hint : (∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ) ≤ Real.pi / (Q : ℝ) :=
      calc _ ≤ ∫ _θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity)
              ((continuous_matchProbKernel hs).intervalIntegrable _ _)
              intervalIntegrable_const fun θ _ ↦ matchProbKernel_le_one hs.le θ
        _ = Real.pi / (Q : ℝ) := by simp
    have h2 : (Q : ℝ) / (2 * Real.pi) *
        (∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ) ≤ 1 / 2 :=
      calc _ ≤ (Q : ℝ) / (2 * Real.pi) * (Real.pi / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 1 / 2 := by field_simp [hQpos.ne', Real.pi_ne_zero]
    linarith

/-- For every quantization resolution $Q \ge 2$, the match probability approximation is strictly
decreasing in the inverse average SNR $s > 0$. -/
theorem matchProbApprox_strictAnti_noise {Q : ℕ} (hQ : 2 ≤ Q) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hlt : s₁ < s₂) : matchProbApprox Q s₂ < matchProbApprox Q s₁ := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hlt
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpiQ_pos : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos hQpos
  have hker_le : ∀ θ, matchProbKernel s₂ θ ≤ matchProbKernel s₁ θ := fun θ ↦
    div_le_div_of_nonneg_left (sq_nonneg _) (matchProbKernel_denom_pos hs₁ θ)
      (by nlinarith [sq_nonneg (Real.cos θ)])
  let θm : ℝ := Real.pi / (2 * (Q : ℝ))
  have hθm_mem : θm ∈ Set.Icc (0 : ℝ) (Real.pi / (Q : ℝ)) :=
    ⟨by positivity, (div_le_div_iff₀ (by positivity) hQpos).mpr (by nlinarith [Real.pi_pos])⟩
  have hθm_lt : matchProbKernel s₂ θm < matchProbKernel s₁ θm := by
    have hθm_pos : 0 < θm := by dsimp only [θm]; positivity
    have hθm_lt_pi2 : θm < Real.pi / 2 :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
    have hcos_pos : 0 < (Real.cos θm) ^ 2 :=
      sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθm_lt_pi2⟩)
    exact div_lt_div_of_pos_left
      (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθm_pos (by linarith [Real.pi_pos])))
      (matchProbKernel_denom_pos hs₁ θm) (by nlinarith)
  have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hpiQ_pos (continuous_matchProbKernel hs₂).continuousOn
    (continuous_matchProbKernel hs₁).continuousOn (fun θ _ ↦ hker_le θ) ⟨θm, hθm_mem, hθm_lt⟩
  have hterm1 :=
    div_le_div_of_nonneg_right (hker_le (Real.pi / (Q : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
  have hterm2 :=
    mul_lt_mul_of_pos_left hint_lt (by positivity : (0 : ℝ) < (Q : ℝ) / (2 * Real.pi))
  rw [matchProbApprox_def, matchProbApprox_def]; linarith

/-- For every quantization resolution $Q \ge 2$ and inverse average SNR $s > 0$, the match
probability approximation is strictly less than $1$. -/
theorem matchProbApprox_lt_one {Q : ℕ} (hQ : 2 ≤ Q) {s : ℝ} (hs : 0 < s) :
    matchProbApprox Q s < 1 :=
  (matchProbApprox_strictAnti_noise hQ (half_pos hs) (half_lt_self hs)).trans_le
    (matchProbApprox_le_one Q (half_pos hs))

/-- Exact evaluation of `matchProbApprox` at $Q = 4$ and unit inverse average SNR $s = 1$:
$\tilde{p}_0(4, 1) = 1 / 2 - 1 / (2\pi)$. -/
theorem matchProbApprox_four_one : matchProbApprox 4 1 = 1 / 2 - 1 / (2 * Real.pi) := by
  have hker : ∀ θ : ℝ, matchProbKernel 1 θ = (Real.sin θ) ^ 2 := fun θ ↦ by
    rw [matchProbKernel_def, one_mul, Real.sin_sq_add_cos_sq, div_one]
  have hend : matchProbKernel 1 (Real.pi / (4 : ℕ)) = 1 / 2 := by
    rw [hker, Nat.cast_ofNat, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let G : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4), HasDerivAt G (matchProbKernel 1 θ) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))).div_const 4
    convert hd1.sub hd2 using 1; rw [hker, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
  have hint : (∫ θ in (0 : ℝ)..(Real.pi / 4), matchProbKernel 1 θ) = Real.pi / 8 - 1 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_matchProbKernel zero_lt_one).intervalIntegrable 0 (Real.pi / 4))]
    dsimp only [G]
    rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      mul_zero, Real.sin_zero]; ring
  rw [matchProbApprox_def, hend]; norm_num [hint]; field_simp [Real.pi_ne_zero]; ring

/-- For every quantization resolution $Q$, `matchProbApprox Q` is continuous on $(0, \infty)$. -/
theorem continuousOn_matchProbApprox (Q : ℕ) : ContinuousOn (matchProbApprox Q) (Set.Ioi 0) := by
  intro s₀ hs₀; have hs₀_pos : 0 < s₀ := hs₀
  have hker_cont : ∀ θ : ℝ, ContinuousAt (fun s : ℝ ↦ matchProbKernel s θ) s₀ := fun θ ↦
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (ne_of_gt (matchProbKernel_denom_pos hs₀_pos θ))
  have hint_tend : Tendsto
      (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ)
      (nhds s₀) (nhds (∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s₀ θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
      exact (continuous_matchProbKernel hs).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
      exact Filter.Eventually.of_forall fun θ _ ↦ by
        rw [Real.norm_of_nonneg (matchProbKernel_nonneg hs.le θ)]
        exact matchProbKernel_le_one hs.le θ
    · exact Filter.Eventually.of_forall fun θ _ ↦ (hker_cont θ).tendsto
  exact (((hker_cont (Real.pi / (Q : ℝ))).div_const 2).add
    (continuousAt_const.mul hint_tend)).continuousWithinAt

/-- For every fixed inverse average SNR $s > 0$, the match probability approximation is strictly
decreasing in the quantization resolution $Q \ge 2$. -/
theorem matchProbApprox_strictAnti_Q {Q₁ Q₂ : ℕ} (hQ₁ : 2 ≤ Q₁) (hlt : Q₁ < Q₂)
    {s : ℝ} (hs : 0 < s) : matchProbApprox Q₂ s < matchProbApprox Q₁ s := by
  have hQ₁pos : (0 : ℝ) < Q₁ := Nat.cast_pos.mpr (by omega)
  have hQ₂pos : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (by omega)
  have hQ₁2 : (2 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁
  let a₁ : ℝ := Real.pi / (Q₁ : ℝ); let a₂ : ℝ := Real.pi / (Q₂ : ℝ)
  have ha₂_pos : 0 < a₂ := div_pos Real.pi_pos hQ₂pos
  have ha₂_lt_a₁ : a₂ < a₁ := div_lt_div_of_pos_left Real.pi_pos hQ₁pos (Nat.cast_lt.mpr hlt)
  have ha₁_le : a₁ ≤ Real.pi / 2 :=
    (div_le_div_iff₀ hQ₁pos (by norm_num)).mpr (by nlinarith [Real.pi_pos])
  have hmono := matchProbKernel_strictMonoOn hs
  have hterm1 : matchProbKernel s a₂ / 2 < matchProbKernel s a₁ / 2 := by
    linarith [hmono ⟨ha₂_pos.le, le_trans ha₂_lt_a₁.le ha₁_le⟩ ⟨by linarith, ha₁_le⟩ ha₂_lt_a₁]
  have hint_split : (∫ θ in (0 : ℝ)..a₁, matchProbKernel s θ) =
        (∫ θ in (0 : ℝ)..a₂, matchProbKernel s θ) + ∫ θ in a₂..a₁, matchProbKernel s θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_matchProbKernel hs).intervalIntegrable 0 a₂)
      ((continuous_matchProbKernel hs).intervalIntegrable a₂ a₁)).symm
  have hint_le_1 : (∫ θ in (0 : ℝ)..a₂, matchProbKernel s θ) ≤ a₂ * matchProbKernel s a₂ :=
    calc _ ≤ ∫ _θ in (0 : ℝ)..a₂, matchProbKernel s a₂ :=
          intervalIntegral.integral_mono_on ha₂_pos.le
            ((continuous_matchProbKernel hs).intervalIntegrable 0 a₂) intervalIntegrable_const
            fun θ hθ ↦ hmono.monotoneOn ⟨hθ.1, le_trans hθ.2 (le_trans ha₂_lt_a₁.le ha₁_le)⟩
              ⟨ha₂_pos.le, le_trans ha₂_lt_a₁.le ha₁_le⟩ hθ.2
      _ = a₂ * matchProbKernel s a₂ := by simp
  have hint_ge_2 : (a₁ - a₂) * matchProbKernel s a₂ ≤ ∫ θ in a₂..a₁, matchProbKernel s θ :=
    calc _ = ∫ _θ in a₂..a₁, matchProbKernel s a₂ := by simp
      _ ≤ ∫ θ in a₂..a₁, matchProbKernel s θ :=
          intervalIntegral.integral_mono_on ha₂_lt_a₁.le intervalIntegrable_const
            ((continuous_matchProbKernel hs).intervalIntegrable a₂ a₁) fun θ hθ ↦
            hmono.monotoneOn ⟨ha₂_pos.le, le_trans ha₂_lt_a₁.le ha₁_le⟩
              ⟨le_trans ha₂_pos.le hθ.1, le_trans hθ.2 ha₁_le⟩ hθ.1
  have havg : (1 / a₂) * (∫ θ in (0 : ℝ)..a₂, matchProbKernel s θ) ≤
        (1 / a₁) * (∫ θ in (0 : ℝ)..a₁, matchProbKernel s θ) := by
    have ha₁_pos : 0 < a₁ := lt_trans ha₂_pos ha₂_lt_a₁
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ ha₂_pos ha₁_pos, hint_split]
    nlinarith
  have hterm2 : (Q₂ : ℝ) / (2 * Real.pi) * (∫ θ in (0 : ℝ)..a₂, matchProbKernel s θ) ≤
        (Q₁ : ℝ) / (2 * Real.pi) * (∫ θ in (0 : ℝ)..a₁, matchProbKernel s θ) := by
    have hc₁ : (Q₁ : ℝ) / (2 * Real.pi) = (1 / 2) * (1 / a₁) := by
      dsimp only [a₁]; field_simp [hQ₁pos.ne', Real.pi_ne_zero]
    have hc₂ : (Q₂ : ℝ) / (2 * Real.pi) = (1 / 2) * (1 / a₂) := by
      dsimp only [a₂]; field_simp [hQ₂pos.ne', Real.pi_ne_zero]
    rw [hc₁, hc₂, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left havg (by norm_num)
  rw [matchProbApprox_def, matchProbApprox_def]; linarith

/-- In the high-SNR limit $s \to 0^+$, the match probability approximation converges to $1$ for
every $Q \ge 2$. -/
theorem tendsto_matchProbApprox_nhdsGT_zero {Q : ℕ} (hQ : 2 ≤ Q) :
    Tendsto (matchProbApprox Q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hpiQ_pos : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos hQpos
  have hpiQ_le : Real.pi / (Q : ℝ) ≤ Real.pi / 2 :=
    (div_le_div_iff₀ hQpos (by norm_num)).mpr (by nlinarith [Real.pi_pos])
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε * Real.pi / (2 * (Q : ℝ))) (Real.pi / (2 * (Q : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < Real.pi / (Q : ℝ) := lt_of_le_of_lt (min_le_right _ _)
    ((div_lt_div_iff₀ (by positivity) hQpos).mpr (by nlinarith [Real.pi_pos]))
  have hsin_end :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpiQ_pos (by linarith [Real.pi_pos]))
  have hsin_δ := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hδ_pos
    (by linarith [hδ_lt, hpiQ_le, Real.pi_pos]))
  have ht1 : Tendsto (fun s : ℝ ↦ matchProbKernel s (Real.pi / (Q : ℝ)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ matchProbKernel s (Real.pi / (Q : ℝ)) / 2) 0 := by
      refine (continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) ?_).div_const 2
      simp [hsin_end.ne']
    have hval : matchProbKernel 0 (Real.pi / (Q : ℝ)) / 2 = 1 / 2 := by
      rw [matchProbKernel_def]; simp [hsin_end.ne']
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let c₂ : ℝ := (Q : ℝ) / (2 * Real.pi) * (Real.pi / (Q : ℝ) - δ)
  have ht2 : Tendsto (fun s : ℝ ↦ (Q : ℝ) / (2 * Real.pi) *
        ((Real.pi / (Q : ℝ) - δ) * ((Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + s))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c₂) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (Q : ℝ) / (2 * Real.pi) *
        ((Real.pi / (Q : ℝ) - δ) * ((Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + s)))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simp [hsin_δ.ne'])))
    have hval : (Q : ℝ) / (2 * Real.pi) *
        ((Real.pi / (Q : ℝ) - δ) * ((Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + 0))) = c₂ := by
      rw [add_zero, div_self hsin_δ.ne', mul_one]
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    ht1.eventually (Ioi_mem_nhds (by linarith : 1 / 2 - ε / 4 < 1 / 2)),
    ht2.eventually (Ioi_mem_nhds (by linarith : c₂ - ε / 4 < c₂))] with s hs h1s h2s
  have hs_pos : 0 < s := hs
  have hle1 : matchProbApprox Q s ≤ 1 := matchProbApprox_le_one Q hs_pos
  have hint_lb : (Real.pi / (Q : ℝ) - δ) * ((Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + s)) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / (Q : ℝ)), matchProbKernel s θ := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_matchProbKernel hs_pos).intervalIntegrable (μ := volume) (0 : ℝ) δ)
      ((continuous_matchProbKernel hs_pos).intervalIntegrable (μ := volume) δ
        (Real.pi / (Q : ℝ)))).symm
    have h0δ : 0 ≤ ∫ θ in (0 : ℝ)..δ, matchProbKernel s θ :=
      intervalIntegral.integral_nonneg hδ_pos.le fun θ _ ↦ matchProbKernel_nonneg hs_pos.le θ
    have hδend : (Real.pi / (Q : ℝ) - δ) * ((Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + s)) ≤
        ∫ θ in δ..(Real.pi / (Q : ℝ)), matchProbKernel s θ :=
      calc _ = ∫ _θ in δ..(Real.pi / (Q : ℝ)), (Real.sin δ) ^ 2 / ((Real.sin δ) ^ 2 + s) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ θ in δ..(Real.pi / (Q : ℝ)), matchProbKernel s θ :=
            intervalIntegral.integral_mono_on hδ_lt.le intervalIntegrable_const
              ((continuous_matchProbKernel hs_pos).intervalIntegrable δ (Real.pi / (Q : ℝ)))
              fun θ hθ ↦ le_trans
                (div_le_div_of_nonneg_left (sq_nonneg _) (matchProbKernel_denom_pos hs_pos δ)
                  (by nlinarith [Real.cos_sq_le_one δ]))
                ((matchProbKernel_strictMonoOn hs_pos).monotoneOn
                  ⟨hδ_pos.le, le_trans hδ_lt.le hpiQ_le⟩
                  ⟨le_trans hδ_pos.le hθ.1, le_trans hθ.2 hpiQ_le⟩ hθ.1)
    linarith
  have hQδ : 1 / 2 - ε / 4 ≤ c₂ := by
    have hcalc : c₂ = 1 / 2 - (Q : ℝ) / (2 * Real.pi) * δ := by
      dsimp only [c₂]; field_simp [hQpos.ne', Real.pi_ne_zero]
    have hδ_term : (Q : ℝ) / (2 * Real.pi) * δ ≤ ε / 4 :=
      calc _ ≤ (Q : ℝ) / (2 * Real.pi) * (ε * Real.pi / (2 * (Q : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = ε / 4 := by field_simp [hQpos.ne', Real.pi_ne_zero]; ring
    linarith
  have hlb : 1 - ε < matchProbApprox Q s := by
    rw [matchProbApprox_def]
    have hmul := mul_le_mul_of_nonneg_left hint_lb
      (by positivity : (0 : ℝ) ≤ (Q : ℝ) / (2 * Real.pi))
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end KeyMismatchRate

/-! ### One-Time Pad, BSC Reconciliation, and Effective Secret Key Rate -/

section EffectiveSKR

/-- Bitwise one-time pad (OTP) encryption on length-$n$ binary strings. -/
def otpXor {n : ℕ} (m k : Fin n → Bool) : Fin n → Bool := fun i ↦ xor (m i) (k i)

/-- Definitional unfolding of `otpXor`. -/
theorem otpXor_def {n : ℕ} (m k : Fin n → Bool) :
    otpXor m k = fun i ↦ xor (m i) (k i) := by rfl

/-- Coordinatewise evaluation of `otpXor`. -/
@[simp, grind =]
theorem otpXor_apply {n : ℕ} (m k : Fin n → Bool) (i : Fin n) :
    otpXor m k i = xor (m i) (k i) := by rfl

/-- Applying the same OTP key twice recovers the original message identically. -/
theorem otpXor_involutive {n : ℕ} (m k : Fin n → Bool) : otpXor (otpXor m k) k = m := by
  funext i; simp only [otpXor_apply]; cases m i <;> cases k i <;> rfl

/-- Decrypting an OTP ciphertext encrypted with key `kA` using a mismatched key `kB` yields the
message corrupted by the bitwise key-mismatch error vector `otpXor kA kB`. -/
theorem otpXor_decrypt_mismatch {n : ℕ} (m kA kB : Fin n → Bool) :
    otpXor (otpXor m kA) kB = otpXor m (otpXor kA kB) := by
  funext i; simp only [otpXor_apply]; cases m i <;> cases kA i <;> cases kB i <;> rfl

private theorem map_prod_otpXor_comp_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : α → (Fin n → Bool)) {M : Ω → α} {K : Ω → (Fin n → Bool)}
    (hM : AEMeasurable M P) (hK : HasLaw K (PMF.uniformFintype (Fin n → Bool)).toMeasure P)
    (hInd : IndepFun M K P) :
    P.map (fun ω ↦ (M ω, otpXor (φ (M ω)) (K ω))) =
      (P.map M).prod (PMF.uniformFintype (Fin n → Bool)).toMeasure := by
  let U : Measure (Fin n → Bool) := (PMF.uniformFintype (Fin n → Bool)).toMeasure
  let f : α × (Fin n → Bool) → α × (Fin n → Bool) := fun p ↦ (p.1, otpXor (φ p.1) p.2)
  have hf : Measurable f := measurable_fst.prodMk (Measurable.of_eval fun i ↦
    (Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      (((Measurable.of_discrete (f := fun a : α ↦ φ a i)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  have hjoint : P.map (fun ω ↦ (M ω, K ω)) = (P.map M).prod U := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hM hK.aemeasurable).mp hInd, hK.map_eq]
  have hcomp : P.map (fun ω ↦ (M ω, otpXor (φ (M ω)) (K ω))) = ((P.map M).prod U).map f := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
      (hM.prodMk hK.aemeasurable)]; rfl
  have : IsProbabilityMeasure (P.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM).mpr inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (M ω, otpXor (φ (M ω)) (K ω)))) :=
    (Measure.isProbabilityMeasure_map_iff (hM.prodMk (hf.snd.comp_aemeasurable
      (hM.prodMk hK.aemeasurable)))).mpr inferInstance
  rw [hcomp]; refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply (hf (hs.prod ht)), Measure.prod_prod]
  have hslice : ∀ x : α, U (Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ U t) x := by
    intro x; by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = otpXor (φ x) ⁻¹' t := by ext k; simp [f, hx]
      have hmap : U.map (otpXor (φ x)) = U := by
        refine Measure.ext_of_singleton fun c ↦ ?_
        rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.singleton c)]
        have hsing : (otpXor (φ x)) ⁻¹' {c} = ({otpXor (φ x) c} : Set (Fin n → Bool)) := by
          ext k; simp only [mem_preimage, mem_singleton_iff]
          constructor
          · intro hk; rw [← hk]; funext i; simp only [otpXor_apply]
            cases φ x i <;> cases k i <;> rfl
          · intro hk; rw [hk]; funext i; simp only [otpXor_apply]
            cases φ x i <;> cases c i <;> rfl
        rw [hsing, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
          PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
        simp [PMF.uniformFintype_apply]
      rw [hpre, ← Measure.map_apply (measurable_of_finite _) ht, hmap]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' (f ⁻¹' (s ×ˢ t)) = ∅ := by ext k; simp [f, hx]
      rw [hpre, measure_empty]
  simp_rw [hslice]; rw [MeasureTheory.lintegral_indicator hs, setLIntegral_const, mul_comm]

/-- An OTP ciphertext encrypted with an independent uniform key is itself uniformly distributed on
`Fin n → Bool`. -/
theorem otp_ciphertext_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {M K : Ω → (Fin n → Bool)}
    (hM : AEMeasurable M P) (hK : HasLaw K (PMF.uniformFintype (Fin n → Bool)).toMeasure P)
    (hInd : IndepFun M K P) :
    HasLaw (fun ω ↦ otpXor (M ω) (K ω)) (PMF.uniformFintype (Fin n → Bool)).toMeasure P := by
  let g : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) := fun p ↦ otpXor p.1 p.2
  have hC : AEMeasurable (fun ω ↦ otpXor (M ω) (K ω)) P :=
    (measurable_of_finite g).comp_aemeasurable (hM.prodMk hK.aemeasurable)
  refine ⟨hC, ?_⟩
  have : IsProbabilityMeasure (P.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM).mpr inferInstance
  calc P.map (fun ω ↦ otpXor (M ω) (K ω))
      = P.map (Prod.snd ∘ (fun ω ↦ (M ω, otpXor (id (M ω)) (K ω)))) := rfl
    _ = (P.map (fun ω ↦ (M ω, otpXor (id (M ω)) (K ω)))).map Prod.snd :=
        (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hM.prodMk hC)).symm
    _ = ((P.map M).prod (PMF.uniformFintype (Fin n → Bool)).toMeasure).map Prod.snd := by
        rw [map_prod_otpXor_comp_eq id hM hK hInd]
    _ = (PMF.uniformFintype (Fin n → Bool)).toMeasure := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- An OTP ciphertext encrypted with an independent uniform key is statistically independent of
the plaintext message. -/
theorem otp_ciphertext_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {M K : Ω → (Fin n → Bool)}
    (hM : AEMeasurable M P) (hK : HasLaw K (PMF.uniformFintype (Fin n → Bool)).toMeasure P)
    (hInd : IndepFun M K P) : IndepFun M (fun ω ↦ otpXor (M ω) (K ω)) P := by
  have hlaw := otp_ciphertext_hasLaw hM hK hInd
  rw [indepFun_iff_map_prod_eq_prod_map_map hM hlaw.aemeasurable, hlaw.map_eq]
  exact map_prod_otpXor_comp_eq id hM hK hInd

/-- Shannon perfect secrecy of the one-time pad: the mutual information between the plaintext `M`
and the ciphertext `otpXor M K` vanishes identically when `K` is uniform and independent of
`M`. -/
theorem otp_perfect_secrecy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {M K : Ω → (Fin n → Bool)}
    (hM : AEMeasurable M P) (hK : HasLaw K (PMF.uniformFintype (Fin n → Bool)).toMeasure P)
    (hInd : IndepFun M K P) :
    InformationTheory.mutualInfoRV M (fun ω ↦ otpXor (M ω) (K ω)) P = 0 :=
  (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hM
    (otp_ciphertext_hasLaw hM hK hInd).aemeasurable).mpr (otp_ciphertext_indepFun hM hK hInd)

/-- Dual-stage OTP perfect secrecy: for any outer encoder `c_out : Fin M → (Fin n → Bool)` and
measurable inner encoder `enc_in : (Fin n → Bool) → X`, when Alice's key `Ka` is uniform on
`Fin n → Bool` and independent of the message `msg`, both the OTP-encrypted codeword
`otpXor (c_out (msg ω)) (Ka ω)` and the inner-encoded signal
`enc_in (otpXor (c_out (msg ω)) (Ka ω))` have zero mutual information with `msg`. -/
theorem dualStage_otp_perfect_secrecy {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n : ℕ}
    (c_out : Fin M → (Fin n → Bool)) {enc_in : (Fin n → Bool) → X} (henc : Measurable enc_in)
    {msg : Ω → Fin M} {Ka : Ω → (Fin n → Bool)} (hmsg : AEMeasurable msg P)
    (hKa : HasLaw Ka (PMF.uniformFintype (Fin n → Bool)).toMeasure P)
    (hInd : IndepFun msg Ka P) :
    InformationTheory.mutualInfoRV msg (fun ω ↦ otpXor (c_out (msg ω)) (Ka ω)) P = 0 ∧
      InformationTheory.mutualInfoRV msg
        (fun ω ↦ enc_in (otpXor (c_out (msg ω)) (Ka ω))) P = 0 := by
  let S : Ω → (Fin n → Bool) := fun ω ↦ otpXor (c_out (msg ω)) (Ka ω)
  have hc_out : Measurable c_out := measurable_of_finite c_out
  have hS_law : HasLaw S (PMF.uniformFintype (Fin n → Bool)).toMeasure P :=
    otp_ciphertext_hasLaw (hc_out.comp_aemeasurable hmsg) hKa (hInd.comp hc_out measurable_id)
  have hIndS : IndepFun msg S P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hmsg hS_law.aemeasurable, hS_law.map_eq]
    exact map_prod_otpXor_comp_eq c_out hmsg hKa hInd
  have hMI1 : InformationTheory.mutualInfoRV msg S P = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hmsg hS_law.aemeasurable).mpr hIndS
  exact ⟨hMI1, nonpos_iff_eq_zero.mp ((InformationTheory.mutualInfoRV_comp_le hmsg
    hS_law.aemeasurable measurable_id henc).trans_eq hMI1)⟩

/-- Symmetry of the base-2 binary entropy function: $H_b(1 - p) = H_b(p)$. -/
theorem qaryEntropyBase_two_one_sub (p : ℝ) :
    Real.qaryEntropyBase 2 (1 - p) = Real.qaryEntropyBase 2 p := by
  rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
  have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.logb_one, mul_zero, mul_zero, zero_sub, zero_sub, sub_sub_cancel]; ring

/-- Dual-stage OTP key-mismatch channel equivalence: if Alice's and Bob's keys `Ka` and `Kb` have
mutually independent bitwise mismatch indicators `xor (Ka ω i) (Kb ω i)` each taking value `true`
with probability $1 - p_0$, then for every outer codeword `b : Fin n → Bool`, decrypting the OTP
ciphertext `otpXor b (Ka ω)` with `Kb ω` has exact law given by the $n$-fold memoryless extension
`pmfBlockChannel` of the canonical binary symmetric channel `symChannel Bool` with crossover
probability $1 - p_0$ evaluated at `b`. -/
theorem otp_mismatch_hasLaw_pmfBlockChannel_symChannel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {Ka Kb : Ω → (Fin n → Bool)}
    (hMeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ xor (Ka ω i) (Kb ω i)) P)
    (hInd : iIndepFun (fun i ω ↦ xor (Ka ω i) (Kb ω i)) P)
    (hMismatch : ∀ i : Fin n, P.real {ω | xor (Ka ω i) (Kb ω i) = true} = 1 - p₀)
    (b : Fin n → Bool) :
    HasLaw (fun ω ↦ otpXor (otpXor b (Ka ω)) (Kb ω))
      (InformationTheory.pmfBlockChannel n
        (InformationTheory.symChannel Bool (by decide) (1 - p₀)
          (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
        b).toMeasure P := by
  let E : Fin n → Ω → Bool := fun i ω ↦ xor (Ka ω i) (Kb ω i)
  let Evec : Ω → (Fin n → Bool) := fun ω i ↦ E i ω
  have hEvec_meas : AEMeasurable Evec P := aemeasurable_pi_iff.mpr hMeas
  have hcomp_eq : (fun ω ↦ otpXor (otpXor b (Ka ω)) (Kb ω)) = (otpXor b) ∘ Evec := by
    funext ω; exact otpXor_decrypt_mismatch b (Ka ω) (Kb ω)
  have hOut_meas : AEMeasurable (fun ω ↦ otpXor (otpXor b (Ka ω)) (Kb ω)) P := by
    rw [hcomp_eq]; exact (measurable_of_finite (otpXor b)).comp_aemeasurable hEvec_meas
  refine ⟨hOut_meas, ?_⟩
  have hpi : P.map Evec = Measure.pi (fun i ↦ P.map (E i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map hMeas).mp hInd
  have hbit : ∀ (i : Fin n) (x y : Bool), (P.map (E i)) {xor x y} =
      ENNReal.ofReal (if y = x then 1 - (1 - p₀) else 1 - p₀) := by
    intro i x y
    have : IsProbabilityMeasure (P.map (E i)) :=
      (Measure.isProbabilityMeasure_map_iff (hMeas i)).mpr inferInstance
    have htrue : (P.map (E i)) {true} = ENNReal.ofReal (1 - p₀) := by
      rw [Measure.map_apply_of_aemeasurable (hMeas i) (MeasurableSet.singleton true)]
      change P {ω | xor (Ka ω i) (Kb ω i) = true} = ENNReal.ofReal (1 - p₀)
      rw [← hMismatch i, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hfalse : (P.map (E i)) {false} = ENNReal.ofReal (1 - (1 - p₀)) := by
      have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext z; cases z <;> simp
      rw [hc, prob_compl_eq_one_sub (MeasurableSet.singleton true), htrue,
        ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one, sub_sub_cancel,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.mpr hp1)]
    cases x <;> cases y <;> simp [htrue, hfalse]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable
    (measurable_of_finite (otpXor b)).aemeasurable hEvec_meas, hpi,
    Measure.map_apply (measurable_of_finite (otpXor b)) (MeasurableSet.singleton y),
    PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
    InformationTheory.pmfBlockChannel_apply_word]
  have hpre : (otpXor b) ⁻¹' {y} = Set.univ.pi (fun i : Fin n ↦ {xor (b i) (y i)}) := by
    ext e; simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, forall_true_left,
      funext_iff, otpXor_apply]
    refine forall_congr' fun i ↦ ?_; cases b i <;> cases y i <;> cases e i <;> decide
  have : ∀ i : Fin n, IsProbabilityMeasure (P.map (E i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hMeas i)).mpr inferInstance
  rw [hpre, Measure.pi_pi]; refine Finset.prod_congr rfl fun i _ ↦ (hbit i (b i) (y i)).trans ?_
  rw [InformationTheory.symChannel_apply]
  have hcard : ((Fintype.card Bool - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcard, div_one]; split_ifs <;> rfl

/-- Per-message end-to-end decoding error union bound for the dual-stage outer-code + OTP +
inner-channel pipeline: on transmitted message `m`, Bob's decoded message error probability is at
most the inner-channel block recovery error probability plus the outer-code decoding error
probability over the `n`-fold `BSC(1 - p₀)` key-mismatch channel. -/
theorem dualStage_decode_errProb_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n : ℕ}
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (c_out : Fin M → (Fin n → Bool)) (g_out : (Fin n → Bool) → Fin M)
    {Ka Kb : Ω → (Fin n → Bool)} (hKa : AEMeasurable Ka P) (hKb : AEMeasurable Kb P)
    (hInd : iIndepFun (fun i ω ↦ xor (Ka ω i) (Kb ω i)) P)
    (hMismatch : ∀ i : Fin n, P.real {ω | xor (Ka ω i) (Kb ω i) = true} = 1 - p₀)
    {s_hat : Fin M → Ω → (Fin n → Bool)} (hs_hat : ∀ m : Fin M, AEMeasurable (s_hat m) P)
    (m : Fin M) :
    P.real {ω | g_out (otpXor (s_hat m ω) (Kb ω)) ≠ m} ≤
      P.real {ω | s_hat m ω ≠ otpXor (c_out m) (Ka ω)} +
        InformationTheory.decoderErrProb
          (InformationTheory.pmfBlockChannel n
            (InformationTheory.symChannel Bool (by decide) (1 - p₀)
              (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)))
          c_out g_out m := by
  have hMeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ xor (Ka ω i) (Kb ω i)) P := fun i ↦
    (measurable_of_finite fun p : Bool × Bool ↦ xor p.1 p.2).comp_aemeasurable
      (((measurable_pi_apply i).comp_aemeasurable hKa).prodMk
        ((measurable_pi_apply i).comp_aemeasurable hKb))
  let W_bsc := InformationTheory.symChannel Bool (by decide) (1 - p₀)
    (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
  let Y : Ω → (Fin n → Bool) := fun ω ↦ otpXor (otpXor (c_out m) (Ka ω)) (Kb ω)
  have hlaw :=
    otp_mismatch_hasLaw_pmfBlockChannel_symChannel hp0 hp1 hMeas hInd hMismatch (c_out m)
  let p_m := InformationTheory.pmfBlockChannel n W_bsc (c_out m)
  let F : Finset (Fin n → Bool) := Finset.univ.filter fun y ↦ g_out y ≠ m
  let D : Set (Fin n → Bool) := {y | g_out y ≠ m}
  have hD_union : D = ⋃ y : F, ({y.1} : Set (Fin n → Bool)) := by ext y; simp [D, F]
  have hB_eq : P.real {ω | g_out (Y ω) ≠ m} = InformationTheory.decoderErrProb
      (InformationTheory.pmfBlockChannel n W_bsc) c_out g_out m := by
    have hmap : P {ω | g_out (Y ω) ≠ m} = p_m.toMeasure D := by
      change P (Y ⁻¹' D) = p_m.toMeasure D
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.of_discrete,
        hlaw.map_eq]
    have hdisj : Pairwise (Function.onFun Disjoint fun y : F ↦ ({y.1} : Set (Fin n → Bool))) :=
      fun i j hij ↦ Set.disjoint_singleton.mpr fun h ↦ hij (Subtype.ext h)
    have hpm : p_m.toMeasure D = ∑ y ∈ F, p_m y := by
      rw [hD_union, measure_iUnion hdisj (fun _ ↦ MeasurableSet.singleton _), tsum_fintype]
      simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
      exact Finset.sum_attach F p_m
    rw [Measure.real, hmap, hpm, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top p_m y),
      InformationTheory.decoderErrProb_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hy : g_out y = m <;> simp [hy, p_m]
  let E : Set Ω := {ω | g_out (otpXor (s_hat m ω) (Kb ω)) ≠ m}
  let A : Set Ω := {ω | s_hat m ω ≠ otpXor (c_out m) (Ka ω)}
  let B : Set Ω := {ω | g_out (Y ω) ≠ m}
  have hpairA : AEMeasurable (fun ω ↦ (s_hat m ω, otpXor (c_out m) (Ka ω))) P :=
    (hs_hat m).prodMk ((measurable_of_finite (otpXor (c_out m))).comp_aemeasurable hKa)
  have hA_null : NullMeasurableSet A P := hpairA.nullMeasurable (MeasurableSet.of_discrete
    (s := {p : (Fin n → Bool) × (Fin n → Bool) | p.1 ≠ p.2}))
  have hsubB : E \ A ⊆ B := fun ω ⟨hE, hnA⟩ ↦ by
    have heq : s_hat m ω = otpXor (c_out m) (Ka ω) := not_ne_iff.mp hnA
    change g_out (Y ω) ≠ m; dsimp only [Y]; rw [← heq]; exact hE
  have hP_le : P E ≤ P A + P B := by
    rw [← measure_inter_add_sdiff₀ E hA_null]
    exact add_le_add (measure_mono Set.inter_subset_right) (measure_mono hsubB)
  have hreal_le := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P B⟩) hP_le
  rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P B)] at hreal_le
  change P.real E ≤ P.real A + _; rw [← hB_eq]; exact hreal_le

/-- Average end-to-end decoding error union bound for the dual-stage outer-code + OTP +
inner-channel pipeline across all `M` messages. -/
theorem dualStage_avg_decode_errProb_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M n : ℕ}
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (c_out : Fin M → (Fin n → Bool)) (g_out : (Fin n → Bool) → Fin M)
    {Ka Kb : Ω → (Fin n → Bool)} (hKa : AEMeasurable Ka P) (hKb : AEMeasurable Kb P)
    (hInd : iIndepFun (fun i ω ↦ xor (Ka ω i) (Kb ω i)) P)
    (hMismatch : ∀ i : Fin n, P.real {ω | xor (Ka ω i) (Kb ω i) = true} = 1 - p₀)
    {s_hat : Fin M → Ω → (Fin n → Bool)} (hs_hat : ∀ m : Fin M, AEMeasurable (s_hat m) P) :
    (∑ m : Fin M, P.real {ω | g_out (otpXor (s_hat m ω) (Kb ω)) ≠ m}) / (M : ℝ) ≤
      (∑ m : Fin M, P.real {ω | s_hat m ω ≠ otpXor (c_out m) (Ka ω)}) / (M : ℝ) +
        InformationTheory.avgDecoderErrProb
          (InformationTheory.pmfBlockChannel n
            (InformationTheory.symChannel Bool (by decide) (1 - p₀)
              (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)))
          c_out g_out := by
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
    dualStage_decode_errProb_le hp0 hp1 c_out g_out hKa hKb hInd hMismatch hs_hat m
  rw [Finset.sum_add_distrib] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg M)
  rwa [add_div, ← InformationTheory.avgDecoderErrProb_def] at hdiv

/-- Effective secret key rate (ESKR) in bits per symbol after BSC information reconciliation of
mismatched key bits with match probability $p_0$, quantization resolution $Q$, and RIS switching
duration $T_{\mathrm{s}}$:
$\bar{R}_{\mathrm{k}} = (1 - H_b(p_0)) \log_2(Q) / (T_{\mathrm{s}} / 2)$. -/
noncomputable def effectiveSKR (p₀ : ℝ) (Q : ℕ) (Ts : ℝ) : ℝ :=
  (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) / (Ts / 2)

/-- Definitional unfolding of `effectiveSKR`. -/
theorem effectiveSKR_def (p₀ : ℝ) (Q : ℕ) (Ts : ℝ) :
    effectiveSKR p₀ Q Ts =
      (1 - Real.qaryEntropyBase 2 p₀) * Real.logb 2 (Q : ℝ) / (Ts / 2) := by rfl

/-- The effective secret key rate is nonnegative for $p_0 \in [0, 1]$, $Q \ge 1$, and
$T_{\mathrm{s}} \ge 0$. -/
theorem effectiveSKR_nonneg {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {Q : ℕ} (hQ : 1 ≤ Q) {Ts : ℝ} (hTs : 0 ≤ Ts) : 0 ≤ effectiveSKR p₀ Q Ts :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.qaryEntropyBase_le_one (le_refl 2) hp0 hp1))
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hQ))) (by linarith)

/-- When the key match probability is $1 / 2$, the effective secret key rate vanishes. -/
theorem effectiveSKR_eq_zero_of_half (Q : ℕ) (Ts : ℝ) : effectiveSKR (1 / 2) Q Ts = 0 := by
  rw [effectiveSKR_def, Real.qaryEntropyBase_two_half, sub_self, zero_mul, zero_div]

/-- The effective secret key rate is strictly positive whenever $p_0 \in [0, 1]$,
$p_0 \neq 1 / 2$, $Q \ge 2$, and $T_{\mathrm{s}} > 0$. -/
theorem effectiveSKR_pos {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hpne : p₀ ≠ 1 / 2)
    {Q : ℕ} (hQ : 2 ≤ Q) {Ts : ℝ} (hTs : 0 < Ts) : 0 < effectiveSKR p₀ Q Ts := by
  rw [effectiveSKR_def]
  have hH : Real.qaryEntropyBase 2 p₀ < 1 :=
    Real.qaryEntropyBase_lt_one (le_refl 2) hp0 hp1 (by norm_num; exact hpne)
  have hlog : 0 < Real.logb 2 (Q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by omega) hQ))
  exact div_pos (mul_pos (sub_pos.mpr hH) hlog) (by linarith)

/-- Effective secret key rate characterization via the operational average-error capacity of the
canonical binary symmetric channel with crossover probability $1 - p_0$: multiplying the raw
key-generation rate $2 n / (F T_{\mathrm{s}})$ by `decoderAvgCapacity` of
`symChannel Bool (1 - p₀)` equals `effectiveSKR p₀ Q Ts`. -/
theorem theorem2_effectiveSKR {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {F Q : ℕ} (hF : 0 < F) {Ts : ℝ} (hTs : 0 < Ts) :
    (2 * keyLength F Q / ((F : ℝ) * Ts)) *
      InformationTheory.decoderAvgCapacity
        (InformationTheory.symChannel Bool (by decide) (1 - p₀)
          (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)) =
      effectiveSKR p₀ Q Ts := by
  rw [InformationTheory.decoderAvgCapacity_symChannel_bool,
    qaryEntropyBase_two_one_sub, keyLength_def, effectiveSKR_def]
  have hFne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF)
  field_simp [hFne, hTs.ne']

/-- Operational achievability for dual-stage outer-code key reconciliation: every nonnegative rate
$R < \mathrm{effectiveSKR}(p_0, Q, T_{\mathrm{s}})$ induces an outer code rate
$r = R (T_{\mathrm{s}} / 2) / \log_2 Q$ that is achievable under average block decoding error over
`symChannel Bool (1 - p₀)`. -/
theorem theorem2_dualStage_achievable {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {Q : ℕ} (hQ : 2 ≤ Q) {Ts R : ℝ} (hTs : 0 < Ts) (hR0 : 0 ≤ R)
    (hR : R < effectiveSKR p₀ Q Ts) :
    InformationTheory.IsAchievableDecoderAvgRate
      (InformationTheory.symChannel Bool (by decide) (1 - p₀)
        (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
      (R * (Ts / 2) / Real.logb 2 (Q : ℝ)) := by
  have hlog : 0 < Real.logb 2 (Q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by omega) hQ))
  have hr_lt : R * (Ts / 2) / Real.logb 2 (Q : ℝ) <
      1 - Real.qaryEntropyBase 2 (1 - p₀) := by
    rw [qaryEntropyBase_two_one_sub]
    rw [effectiveSKR_def, lt_div_iff₀ (by linarith)] at hR; rwa [div_lt_iff₀ hlog]
  exact InformationTheory.isAchievableDecoderAvgRate_symChannel_bool_of_lt
    (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) (by positivity) hr_lt

/-- Operational converse for dual-stage outer-code key reconciliation: any rate $R$ whose induced
outer code rate $R (T_{\mathrm{s}} / 2) / \log_2 Q$ is achievable under average block decoding
error over `symChannel Bool (1 - p₀)` satisfies
$R \le \mathrm{effectiveSKR}(p_0, Q, T_{\mathrm{s}})$. -/
theorem theorem2_dualStage_converse {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {Q : ℕ} (hQ : 2 ≤ Q) {Ts R : ℝ} (hTs : 0 < Ts)
    (hach : InformationTheory.IsAchievableDecoderAvgRate
      (InformationTheory.symChannel Bool (by decide) (1 - p₀)
        (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
      (R * (Ts / 2) / Real.logb 2 (Q : ℝ))) :
    R ≤ effectiveSKR p₀ Q Ts := by
  have hlog : 0 < Real.logb 2 (Q : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by omega) hQ))
  have hle_cap := InformationTheory.isAchievableDecoderAvgRate_symChannel_bool_le
    (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hach
  rw [qaryEntropyBase_two_one_sub, div_le_iff₀ hlog] at hle_cap
  rwa [effectiveSKR_def, le_div_iff₀ (by linarith)]

/-- End-to-end operational achievability of the dual-stage outer-code + OTP + inner-channel secret
transmission scheme: for every rate $0 \le R < \mathrm{effectiveSKR}(p_0, Q, T_{\mathrm{s}})$,
there exist outer codebooks and decoders of rate at least $R (T_{\mathrm{s}} / 2) / \log_2 Q$ such
that across any sequence of probability spaces `(Ω, P n)` with i.i.d. $(1 - p_0)$-mismatched keys
`(Ka n, Kb n)` and inner wireless channel recoveries `s_hat n` with vanishing average inner block
error, Bob's end-to-end average decoded message error tends to $0$ as $n \to \infty$. -/
theorem theorem2_dualStage_endToEnd_achievable {Ω : Type*} [MeasurableSpace Ω]
    {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    {Q : ℕ} (hQ : 2 ≤ Q) {Ts R : ℝ} (hTs : 0 < Ts) (hR0 : 0 ≤ R)
    (hR : R < effectiveSKR p₀ Q Ts) :
    ∃ (M : ℕ → ℕ) (c_out : ∀ n, Fin (M n) → (Fin n → Bool))
      (g_out : ∀ n, (Fin n → Bool) → Fin (M n)),
      (∀ n, 1 ≤ n →
        1 ≤ M n ∧ R * (Ts / 2) / Real.logb 2 (Q : ℝ) ≤ Real.logb 2 (M n : ℝ) / (n : ℝ)) ∧
      ∀ (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
        (Ka Kb : ∀ n, Ω → (Fin n → Bool))
        (s_hat : ∀ n, Fin (M n) → Ω → (Fin n → Bool)),
        (∀ n, AEMeasurable (Ka n) (P n)) → (∀ n, AEMeasurable (Kb n) (P n)) →
        (∀ n, iIndepFun (fun i ω ↦ xor (Ka n ω i) (Kb n ω i)) (P n)) →
        (∀ n (i : Fin n), (P n).real {ω | xor (Ka n ω i) (Kb n ω i) = true} = 1 - p₀) →
        (∀ n (m : Fin (M n)), AEMeasurable (s_hat n m) (P n)) →
        Tendsto (fun n ↦ (∑ m : Fin (M n), (P n).real
            {ω | s_hat n m ω ≠ otpXor (c_out n m) (Ka n ω)}) / (M n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n ↦ (∑ m : Fin (M n), (P n).real
            {ω | g_out n (otpXor (s_hat n m ω) (Kb n ω)) ≠ m}) / (M n : ℝ)) atTop (nhds 0) := by
  obtain ⟨_, M, c_out, g_out, hM_rate, herr_out⟩ :=
    InformationTheory.isAchievableDecoderAvgRate_iff.mp
      (theorem2_dualStage_achievable hp0 hp1 hQ hTs hR0 hR)
  refine ⟨M, c_out, g_out, hM_rate, fun P _ Ka Kb s_hat hKa hKb hInd hMismatch hs_hat herr_in ↦ ?_⟩
  have hsum_zero : Tendsto (fun n ↦ (∑ m : Fin (M n), (P n).real
        {ω | s_hat n m ω ≠ otpXor (c_out n m) (Ka n ω)}) / (M n : ℝ) +
      InformationTheory.avgDecoderErrProb (InformationTheory.pmfBlockChannel n
        (InformationTheory.symChannel Bool (by decide) (1 - p₀)
          (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))) (c_out n) (g_out n)) atTop (nhds 0) := by
    simpa using herr_in.add herr_out
  refine squeeze_zero
    (fun n ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _))
    (fun n ↦ dualStage_avg_decode_errProb_le hp0 hp1 (c_out n) (g_out n)
      (hKa n) (hKb n) (hInd n) (hMismatch n) (hs_hat n)) hsum_zero

end EffectiveSKR

/-! ### Eve Intercept Probability via Pinsker and Data Processing -/

section EveInterceptProbability

/-- Sharp single-block guessing probability upper bound obtained from Pinsker's inequality and the
data processing inequality: if `q ∘ X` places probability at most $1 / Q$ on each bin, then any
measurable estimator `ψ ∘ Y` guesses `q ∘ X` with probability at most
$\sqrt{I(X; Y) / 2} + 1 / Q$ (with $I(X; Y)$ in nats). -/
theorem singleBlock_intercept_prob_le_pinsker {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {Q : ℕ} {q : α → Fin Q} {ψ : β → Fin Q}
    (hq : Measurable q) (hψ : Measurable ψ)
    (hU : ∀ k : Fin Q, P.real {ω | q (X ω) = k} ≤ 1 / (Q : ℝ))
    (hI : InformationTheory.mutualInfoRV X Y P ≠ ⊤) :
    P.real {ω | q (X ω) = ψ (Y ω)} ≤
      Real.sqrt ((InformationTheory.mutualInfoRV X Y P).toReal / 2) + 1 / (Q : ℝ) := by
  let A : Ω → Fin Q := q ∘ X; let B : Ω → Fin Q := ψ ∘ Y
  have hA : AEMeasurable A P := hq.comp_aemeasurable hX
  have hB : AEMeasurable B P := hψ.comp_aemeasurable hY
  let ρ : Measure (Fin Q × Fin Q) := P.map fun ω ↦ (A ω, B ω)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hA.prodMk hB)).mpr ‹_›
  have : IsProbabilityMeasure ρ.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure ρ.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr ‹_›
  let diag : Set (Fin Q × Fin Q) := {p | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag := MeasurableSet.of_discrete
  have hρ_diag : ρ.real diag = P.real {ω | q (X ω) = ψ (Y ω)} := by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hA.prodMk hB) hdiag_meas]; rfl
  have hprod_diag : (ρ.fst.prod ρ.snd).real diag ≤ 1 / (Q : ℝ) := by
    have hdiag_u : diag = ⋃ k : Fin Q, ({(k, k)} : Set (Fin Q × Fin Q)) := by
      ext ⟨i, j⟩; simp [diag, eq_comm]
    have hdisj : Pairwise
        (Function.onFun Disjoint fun k : Fin Q ↦ ({(k, k)} : Set (Fin Q × Fin Q))) :=
      fun i j hij ↦ Set.disjoint_singleton.mpr fun h ↦ hij (Prod.mk.inj h).1
    have hsum_enn : (ρ.fst.prod ρ.snd) diag = ∑ k : Fin Q, ρ.fst {k} * ρ.snd {k} := by
      rw [hdiag_u, measure_iUnion hdisj (fun _ ↦ MeasurableSet.singleton _), tsum_fintype]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ({(k, k)} : Set (Fin Q × Fin Q)) = ({k} : Set (Fin Q)) ×ˢ ({k} : Set (Fin Q)) by
        ext ⟨i, j⟩; simp, Measure.prod_prod]
    have hsum_real : (ρ.fst.prod ρ.snd).real diag =
        ∑ k : Fin Q, ρ.fst.real {k} * ρ.snd.real {k} := by
      rw [Measure.real, hsum_enn, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
        (measure_ne_top _ _) (measure_ne_top _ _))]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    have hfst_le : ∀ k : Fin Q, ρ.fst.real {k} ≤ 1 / (Q : ℝ) := fun k ↦ by
      have hfst_eq : ρ.fst = P.map A := by
        dsimp only [Measure.fst, ρ]
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hA.prodMk hB)]; rfl
      have hreal : ρ.fst.real {k} = P.real {ω | q (X ω) = k} := by
        rw [hfst_eq, Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable hA (MeasurableSet.singleton k)]; rfl
      rw [hreal]; exact hU k
    have hsnd_sum : ∑ k : Fin Q, ρ.snd.real {k} = 1 := by
      have h1 : ρ.snd (⋃ k : Fin Q, ({k} : Set (Fin Q))) = 1 := by
        convert measure_univ (μ := ρ.snd); ext k; simp
      rw [measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun _ ↦ MeasurableSet.singleton _), tsum_fintype] at h1
      have hto := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hto
    calc _ = ∑ k : Fin Q, ρ.fst.real {k} * ρ.snd.real {k} := hsum_real
      _ ≤ ∑ k : Fin Q, (1 / (Q : ℝ)) * ρ.snd.real {k} :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hfst_le k) measureReal_nonneg
      _ = (1 / (Q : ℝ)) * ∑ k : Fin Q, ρ.snd.real {k} := (Finset.mul_sum _ _ _).symm
      _ = 1 / (Q : ℝ) := by rw [hsnd_sum, mul_one]
  have hpinsker : ENNReal.ofReal (2 * (ρ.real diag - (ρ.fst.prod ρ.snd).real diag) ^ 2) ≤
      InformationTheory.mutualInfoRV X Y P :=
    calc _ ≤ InformationTheory.klDiv ρ (ρ.fst.prod ρ.snd) :=
          TauCeti.two_mul_sq_measureReal_sub_le_klDiv hdiag_meas
      _ = InformationTheory.mutualInfoRV A B P := by
          rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
      _ ≤ InformationTheory.mutualInfoRV X Y P :=
          InformationTheory.mutualInfoRV_comp_le hX hY hq hψ
  have hreal_le : 2 * (ρ.real diag - (ρ.fst.prod ρ.snd).real diag) ^ 2 ≤
      (InformationTheory.mutualInfoRV X Y P).toReal := by
    have hto := ENNReal.toReal_mono hI hpinsker; rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have habs : ρ.real diag - (ρ.fst.prod ρ.snd).real diag ≤
      Real.sqrt ((InformationTheory.mutualInfoRV X Y P).toReal / 2) :=
    calc _ ≤ |ρ.real diag - (ρ.fst.prod ρ.snd).real diag| := le_abs_self _
      _ = Real.sqrt ((ρ.real diag - (ρ.fst.prod ρ.snd).real diag) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((InformationTheory.mutualInfoRV X Y P).toReal / 2) :=
          Real.sqrt_le_sqrt (by linarith)
  rw [← hρ_diag]; linarith

/-- Single-block guessing probability upper bound in nats:
$P(q(X) = \psi(Y)) \le \sqrt{2 I(X; Y)} + 1 / Q$. -/
theorem singleBlock_intercept_prob_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {Q : ℕ} {q : α → Fin Q} {ψ : β → Fin Q}
    (hq : Measurable q) (hψ : Measurable ψ)
    (hU : ∀ k : Fin Q, P.real {ω | q (X ω) = k} ≤ 1 / (Q : ℝ))
    (hI : InformationTheory.mutualInfoRV X Y P ≠ ⊤) :
    P.real {ω | q (X ω) = ψ (Y ω)} ≤
      Real.sqrt (2 * (InformationTheory.mutualInfoRV X Y P).toReal) + 1 / (Q : ℝ) := by
  have hsharp := singleBlock_intercept_prob_le_pinsker hX hY hq hψ hU hI
  have hnn : 0 ≤ (InformationTheory.mutualInfoRV X Y P).toReal := ENNReal.toReal_nonneg
  linarith [Real.sqrt_le_sqrt (by linarith :
    (InformationTheory.mutualInfoRV X Y P).toReal / 2 ≤
      2 * (InformationTheory.mutualInfoRV X Y P).toReal)]

private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

/-- Single-block guessing probability upper bound in bits:
$P(q(X) = \psi(Y)) \le \sqrt{2 (I(X; Y) / \ln 2)} + 1 / Q$. -/
theorem singleBlock_intercept_prob_le_bits {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {Q : ℕ} {q : α → Fin Q} {ψ : β → Fin Q}
    (hq : Measurable q) (hψ : Measurable ψ)
    (hU : ∀ k : Fin Q, P.real {ω | q (X ω) = k} ≤ 1 / (Q : ℝ))
    (hI : InformationTheory.mutualInfoRV X Y P ≠ ⊤) :
    P.real {ω | q (X ω) = ψ (Y ω)} ≤
      Real.sqrt (2 * ((InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2)) +
        1 / (Q : ℝ) := by
  have hnats := singleBlock_intercept_prob_le hX hY hq hψ hU hI
  have hle : (InformationTheory.mutualInfoRV X Y P).toReal ≤
      (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
      (by nlinarith [ENNReal.toReal_nonneg (a := InformationTheory.mutualInfoRV X Y P),
        log_two_lt_one])
  linarith [Real.sqrt_le_sqrt (by linarith :
    2 * (InformationTheory.mutualInfoRV X Y P).toReal ≤
      2 * ((InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2))]

private theorem measureReal_forall_eq_prod {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {F Q : ℕ} {X : Fin F → Ω → α} {Y : Fin F → Ω → β}
    (hInd : iIndepFun (fun f ω ↦ (X f ω, Y f ω)) P)
    {q : α → Fin Q} {ψ : Fin F → β → Fin Q}
    (hq : Measurable q) (hψ : ∀ f : Fin F, Measurable (ψ f)) :
    P.real {ω | ∀ f : Fin F, q (X f ω) = ψ f (Y f ω)} =
      ∏ f : Fin F, P.real {ω | q (X f ω) = ψ f (Y f ω)} := by
  have hset : {ω | ∀ f : Fin F, q (X f ω) = ψ f (Y f ω)} =
      ⋂ f : Fin F, {ω | q (X f ω) = ψ f (Y f ω)} := by ext ω; simp
  have hmeas : ∀ f : Fin F,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (X f ω, Y f ω)) inferInstance]
        {ω | q (X f ω) = ψ f (Y f ω)} := fun f ↦
    ⟨{p : α × β | q p.1 = ψ f p.2},
      measurableSet_eq_fun (hq.comp measurable_fst) ((hψ f).comp measurable_snd), rfl⟩
  rw [hset, Measure.real, hInd.meas_iInter hmeas, ENNReal.toReal_prod]; rfl

/-- Multi-block Eve intercept probability upper bound in nats: over $F$ independent blocks with
quantized-key marginals at most $1 / Q$ and per-block mutual information at most $I < \infty$, the
probability that Eve guesses all $F$ quantized blocks is at most $(\sqrt{2 I} + 1 / Q)^F$. -/
theorem lemma2_eveInterceptProb_le {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {F Q : ℕ} {X : Fin F → Ω → α} {Y : Fin F → Ω → β}
    (hX : ∀ f : Fin F, AEMeasurable (X f) P) (hY : ∀ f : Fin F, AEMeasurable (Y f) P)
    (hInd : iIndepFun (fun f ω ↦ (X f ω, Y f ω)) P) {q : α → Fin Q} {ψ : Fin F → β → Fin Q}
    (hq : Measurable q) (hψ : ∀ f : Fin F, Measurable (ψ f))
    (hU : ∀ f : Fin F, ∀ k : Fin Q, P.real {ω | q (X f ω) = k} ≤ 1 / (Q : ℝ))
    {I : ℝ≥0∞} (hI : ∀ f : Fin F, InformationTheory.mutualInfoRV (X f) (Y f) P ≤ I)
    (hIfin : I ≠ ⊤) :
    P.real {ω | ∀ f : Fin F, q (X f ω) = ψ f (Y f ω)} ≤
      (Real.sqrt (2 * I.toReal) + 1 / (Q : ℝ)) ^ F := by
  rw [measureReal_forall_eq_prod hInd hq hψ]
  calc ∏ f : Fin F, P.real {ω | q (X f ω) = ψ f (Y f ω)} ≤
        ∏ _f : Fin F, (Real.sqrt (2 * I.toReal) + 1 / (Q : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun f _ ↦ ?_
        have hsingle := singleBlock_intercept_prob_le (hX f) (hY f) hq (hψ f) (hU f)
          (ne_top_of_le_ne_top hIfin (hI f))
        have hmono := ENNReal.toReal_mono hIfin (hI f)
        linarith [Real.sqrt_le_sqrt (by linarith :
          2 * (InformationTheory.mutualInfoRV (X f) (Y f) P).toReal ≤ 2 * I.toReal)]
    _ = (Real.sqrt (2 * I.toReal) + 1 / (Q : ℝ)) ^ F := by simp

/-- Multi-block Eve intercept probability upper bound in bits:
$P(E) \le (\sqrt{2 (I / \ln 2)} + 1 / Q)^F$. -/
theorem lemma2_eveInterceptProb_le_bits {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {F Q : ℕ} {X : Fin F → Ω → α} {Y : Fin F → Ω → β}
    (hX : ∀ f : Fin F, AEMeasurable (X f) P) (hY : ∀ f : Fin F, AEMeasurable (Y f) P)
    (hInd : iIndepFun (fun f ω ↦ (X f ω, Y f ω)) P) {q : α → Fin Q} {ψ : Fin F → β → Fin Q}
    (hq : Measurable q) (hψ : ∀ f : Fin F, Measurable (ψ f))
    (hU : ∀ f : Fin F, ∀ k : Fin Q, P.real {ω | q (X f ω) = k} ≤ 1 / (Q : ℝ))
    {I : ℝ≥0∞} (hI : ∀ f : Fin F, InformationTheory.mutualInfoRV (X f) (Y f) P ≤ I)
    (hIfin : I ≠ ⊤) :
    P.real {ω | ∀ f : Fin F, q (X f ω) = ψ f (Y f ω)} ≤
      (Real.sqrt (2 * (I.toReal / Real.log 2)) + 1 / (Q : ℝ)) ^ F := by
  have hnats := lemma2_eveInterceptProb_le hX hY hInd hq hψ hU hI hIfin
  have hle : I.toReal ≤ I.toReal / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    (by nlinarith [ENNReal.toReal_nonneg (a := I), log_two_lt_one])
  have hbase : Real.sqrt (2 * I.toReal) + 1 / (Q : ℝ) ≤
      Real.sqrt (2 * (I.toReal / Real.log 2)) + 1 / (Q : ℝ) := by
    linarith [Real.sqrt_le_sqrt (by linarith : 2 * I.toReal ≤ 2 * (I.toReal / Real.log 2))]
  exact le_trans hnats (pow_le_pow_left₀ (by positivity) hbase F)

private theorem phaseQuantize_marginal_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ℕ} (hQ : 0 < Q) {v : ℝ} (hv : 0 < v) {X : Ω → ℂ}
    (hX : HasLaw X (InformationTheory.complexGaussian1D 0 v) P) (k : Fin Q) :
    P.real {ω | phaseQuantize Q hQ (complexPhase (X ω)) = k} ≤ 1 / (Q : ℝ) := by
  let S : Set ℂ := {z : ℂ | phaseQuantize Q hQ (complexPhase z) = k}
  have hS : MeasurableSet S :=
    ((measurable_phaseQuantize Q hQ).comp measurable_complexPhase) (MeasurableSet.singleton k)
  have hEq : P.real (X ⁻¹' S) = (InformationTheory.complexGaussian1D 0 v).real S := by
    rw [← hX.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hX.aemeasurable hS]
  change P.real (X ⁻¹' S) ≤ 1 / (Q : ℝ)
  rw [hEq, measureReal_phaseQuantize_complexGaussian1D hv hQ k]

/-- Specialization of the multi-block Eve intercept probability bound to the phase quantizer
applied to $F$ independent centered circularly symmetric complex Gaussian channel estimates
$\mathcal{CN}(0, v)$ with $v > 0$ (in nats). -/
theorem lemma2_eveInterceptProb_phaseQuantize_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {F Q : ℕ} (hQ : 0 < Q)
    {v : ℝ} (hv : 0 < v) {X : Fin F → Ω → ℂ} {Y : Fin F → Ω → β}
    (hX : ∀ f : Fin F, HasLaw (X f) (InformationTheory.complexGaussian1D 0 v) P)
    (hY : ∀ f : Fin F, AEMeasurable (Y f) P) (hInd : iIndepFun (fun f ω ↦ (X f ω, Y f ω)) P)
    {ψ : Fin F → β → Fin Q} (hψ : ∀ f : Fin F, Measurable (ψ f))
    {I : ℝ≥0∞} (hI : ∀ f : Fin F, InformationTheory.mutualInfoRV (X f) (Y f) P ≤ I)
    (hIfin : I ≠ ⊤) :
    P.real {ω | ∀ f : Fin F, phaseQuantize Q hQ (complexPhase (X f ω)) = ψ f (Y f ω)} ≤
      (Real.sqrt (2 * I.toReal) + 1 / (Q : ℝ)) ^ F :=
  lemma2_eveInterceptProb_le (fun f ↦ (hX f).aemeasurable) hY hInd
    ((measurable_phaseQuantize Q hQ).comp measurable_complexPhase) hψ
    (fun f k ↦ phaseQuantize_marginal_le_of_hasLaw hQ hv (hX f) k) hI hIfin

/-- Specialization of the multi-block Eve intercept probability bound to the phase quantizer
applied to $F$ independent centered circularly symmetric complex Gaussian channel estimates
$\mathcal{CN}(0, v)$ with $v > 0$ (in bits). -/
theorem lemma2_eveInterceptProb_phaseQuantize_le_bits {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {F Q : ℕ} (hQ : 0 < Q)
    {v : ℝ} (hv : 0 < v) {X : Fin F → Ω → ℂ} {Y : Fin F → Ω → β}
    (hX : ∀ f : Fin F, HasLaw (X f) (InformationTheory.complexGaussian1D 0 v) P)
    (hY : ∀ f : Fin F, AEMeasurable (Y f) P) (hInd : iIndepFun (fun f ω ↦ (X f ω, Y f ω)) P)
    {ψ : Fin F → β → Fin Q} (hψ : ∀ f : Fin F, Measurable (ψ f))
    {I : ℝ≥0∞} (hI : ∀ f : Fin F, InformationTheory.mutualInfoRV (X f) (Y f) P ≤ I)
    (hIfin : I ≠ ⊤) :
    P.real {ω | ∀ f : Fin F, phaseQuantize Q hQ (complexPhase (X f ω)) = ψ f (Y f ω)} ≤
      (Real.sqrt (2 * (I.toReal / Real.log 2)) + 1 / (Q : ℝ)) ^ F :=
  lemma2_eveInterceptProb_le_bits (fun f ↦ (hX f).aemeasurable) hY hInd
    ((measurable_phaseQuantize Q hQ).comp measurable_complexPhase) hψ
    (fun f k ↦ phaseQuantize_marginal_le_of_hasLaw hQ hv (hX f) k) hI hIfin

end EveInterceptProbability

end Papers.arxiv_2409_15303
