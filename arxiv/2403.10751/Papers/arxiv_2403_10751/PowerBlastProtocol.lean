module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v1), https://arxiv.org/abs/2403.10751v1, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10751.PowerBlastIndexDiff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# End-to-End PowerBlast Feedback Coding Protocols (`powerBlastMvueCode` and `powerBlastCode`)

End-to-end instantiation of the $D$-round PowerBlast scheme as genuine
`CausalNoiselessFeedbackCode K D` protocols in both variants from Section IV (`powerblast.tex`,
Algorithm 2 and Theorem 1, Eqs. (13)–(17)) of Ankireddy, Narayanan, and Kim, *LightCode: Light
Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v1`):

- `powerBlastMvueCode`: MVUE-initialized `(D - 1)`-round Phase 1 + unit-variance ternary MAP
  Round-$D$ signaling (matching the analytical setup of Theorem 1, Eqs. (13)–(17)).
- `powerBlastCode`: Algorithm 2's all-LMMSE `(D - 1)`-round Phase 1 (with unbiased terminal
  rescaling) + unit-variance ternary MAP Round-$D$ signaling.

## Main declarations

- **Product noise splitting and index reconstruction**: `awgnSplitEquiv`, `awgnSplitEquiv_apply`,
  `awgnNoiseMeasure_map_awgnSplitEquiv`, `awgnNoiseMeasure_map_prefix`, `clipTernary`,
  `clipTernary_def`, `reconstructPamIndex`.
- **MVUE-initialized PowerBlast protocol (`powerBlastMvueCode`)**:
  `powerBlastMvueCode`, `powerBlastMvueCode_round_power_eq`, `powerBlastMvueCode_sum_power_eq`,
  `powerBlastMvueCode_satisfiesSumPowerConstraint`, `powerBlastMvueDecodedIntIndex`,
  `powerBlast_full_protocol_errProb_eq_bpsk`, `powerBlastMvueCode_bpsk_blockErrorProb_le`,
  `powerBlastMvueCode_theorem1_bpsk`, `powerBlast_full_protocol_errProb_le`.
- **Algorithm 2 LMMSE-initialized PowerBlast protocol (`powerBlastCode`)**:
  `powerBlastCode`, `powerBlastCode_round_power_eq`, `powerBlastCode_sum_power_eq`,
  `powerBlastCode_satisfiesSumPowerConstraint`, `powerBlastDecodedIntIndex`,
  `powerBlastCode_full_protocol_errProb_eq_bpsk`, `powerBlastCode_bpsk_blockErrorProb_le`,
  `powerBlastCode_theorem1_bpsk`, `powerBlastCode_full_protocol_errProb_le`,
  `canonicalPowerBlastCode`, `canonicalPowerBlastCode_satisfiesSumPowerConstraint`.

## Source correspondence

- Section IV (`powerblast.tex`, Algorithm 2 `\label{alg:PB}`, lines 14–49, & Theorem 1, Eqs.
  (13)–(17)): `powerBlastMvueCode`, `powerBlastCode`,
  `powerBlastMvueCode_satisfiesSumPowerConstraint`, `powerBlastCode_satisfiesSumPowerConstraint`,
  `powerBlast_full_protocol_errProb_eq_bpsk`, `powerBlast_full_protocol_errProb_le`,
  `powerBlastCode_full_protocol_errProb_eq_bpsk`, `powerBlastCode_full_protocol_errProb_le`,
  `canonicalPowerBlastCode`, `canonicalPowerBlastCode_satisfiesSumPowerConstraint`.

## Formalization Notes

None (uses the repaired Round-$D$ power normalization `powerBlastRoundDTx` documented in
`PowerBlast.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

/-! ### Product AWGN noise splitting and ternary index reconstruction -/

/-- Measurable equivalence splitting a `D`-round noise vector (`2 ≤ D`) into its `(D - 1)`-round
Phase-1 prefix and its final Round-$D$ noise scalar. -/
def awgnSplitEquiv {D : ℕ} (hD : 2 ≤ D) : (Fin D → ℝ) ≃ᵐ (Fin (D - 1) → ℝ) × ℝ :=
  let eFin : Fin ((D - 1) + 1) ≃ Fin D := finCongr (by omega : (D - 1) + 1 = D)
  let ePi : (Fin ((D - 1) + 1) → ℝ) ≃ᵐ (Fin D → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin
  let eSucc : (Fin ((D - 1) + 1) → ℝ) ≃ᵐ ℝ × (Fin (D - 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((D - 1) + 1) ↦ ℝ) (Fin.last (D - 1))
  ePi.symm.trans (eSucc.trans MeasurableEquiv.prodComm)

/-- Pointwise action of `awgnSplitEquiv`. -/
theorem awgnSplitEquiv_apply {D : ℕ} (hD : 2 ≤ D) (ω : Fin D → ℝ) :
    awgnSplitEquiv hD ω =
      (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩, ω ⟨D - 1, by omega⟩) := by
  ext k
  · change ω (finCongr (by omega : (D - 1) + 1 = D) ((Fin.last (D - 1)).succAbove k)) = ω ⟨k.1, _⟩
    rw [Fin.succAbove_last]
    rfl
  · rfl

/-- Pushing `awgnNoiseMeasure D vff` forward through `awgnSplitEquiv hD` decomposes it into the
product `(awgnNoiseMeasure (D - 1) vff).prod (gaussianReal 0 vff)`. -/
theorem awgnNoiseMeasure_map_awgnSplitEquiv {D : ℕ} (hD : 2 ≤ D) (vff : ℝ≥0) :
    (awgnNoiseMeasure D vff).map (awgnSplitEquiv hD) =
      (awgnNoiseMeasure (D - 1) vff).prod (gaussianReal 0 vff) := by
  let eFin : Fin ((D - 1) + 1) ≃ Fin D := finCongr (by omega : (D - 1) + 1 = D)
  let ePi : (Fin ((D - 1) + 1) → ℝ) ≃ᵐ (Fin D → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin
  let eSucc : (Fin ((D - 1) + 1) → ℝ) ≃ᵐ ℝ × (Fin (D - 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((D - 1) + 1) ↦ ℝ) (Fin.last (D - 1))
  have hmp1 : (awgnNoiseMeasure D vff).map ePi.symm = awgnNoiseMeasure ((D - 1) + 1) vff := by
    rw [awgnNoiseMeasure_def, awgnNoiseMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ : Fin D ↦ gaussianReal 0 vff) eFin).symm.map_eq
  have hmp2 :
      (awgnNoiseMeasure ((D - 1) + 1) vff).map eSucc =
        (gaussianReal 0 vff).prod (awgnNoiseMeasure (D - 1) vff) := by
    rw [awgnNoiseMeasure_def, awgnNoiseMeasure_def]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((D - 1) + 1) ↦ gaussianReal 0 vff) (Fin.last (D - 1))).map_eq
  have hmp3 :
      ((gaussianReal 0 vff).prod (awgnNoiseMeasure (D - 1) vff)).map MeasurableEquiv.prodComm =
        (awgnNoiseMeasure (D - 1) vff).prod (gaussianReal 0 vff) :=
    Measure.prod_swap
  have he : (awgnSplitEquiv hD : (Fin D → ℝ) → (Fin (D - 1) → ℝ) × ℝ) =
      (MeasurableEquiv.prodComm : ℝ × (Fin (D - 1) → ℝ) → (Fin (D - 1) → ℝ) × ℝ) ∘
        (eSucc ∘ ePi.symm) := rfl
  rw [he, ← Measure.map_map MeasurableEquiv.prodComm.measurable
      (eSucc.measurable.comp ePi.symm.measurable),
    ← Measure.map_map eSucc.measurable ePi.symm.measurable, hmp1, hmp2, hmp3]

/-- Pushing `awgnNoiseMeasure D vff` forward to its first `D - 1` coordinates yields
`awgnNoiseMeasure (D - 1) vff`. -/
theorem awgnNoiseMeasure_map_prefix {D : ℕ} (hD : 2 ≤ D) (vff : ℝ≥0) :
    (awgnNoiseMeasure D vff).map (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) =
      awgnNoiseMeasure (D - 1) vff := by
  have hcomp : (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) =
      Prod.fst ∘ awgnSplitEquiv hD := by
    ext ω k
    rw [Function.comp_apply, awgnSplitEquiv_apply hD ω]
  rw [hcomp, ← Measure.map_map measurable_fst (awgnSplitEquiv hD).measurable,
    awgnNoiseMeasure_map_awgnSplitEquiv hD vff, Measure.map_fst_prod, measure_univ, one_smul]

/-- Clipping an integer PAM index difference to the symmetric ternary alphabet `{-1, 0, 1}`. -/
def clipTernary (u : ℤ) : ℤ :=
  max (-1) (min 1 u)

/-- Definitional unfolding of `clipTernary`. -/
theorem clipTernary_def (u : ℤ) :
    clipTernary u = max (-1) (min 1 u) := rfl

private lemma clipTernary_sq_eq_ite (u : ℤ) :
    (clipTernary u : ℝ) ^ 2 = if u = 0 then 0 else 1 := by
  rw [clipTernary_def]
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hmin : min 1 u = u := min_eq_right (by omega)
    have hmax : max (-1) u = -1 := max_eq_left (by omega)
    have hne : u ≠ 0 := by omega
    rw [hmin, hmax]
    simp [hne]
  · simp
  · have hmin : min 1 u = 1 := min_eq_left (by omega)
    have hmax : max (-1 : ℤ) 1 = 1 := by decide
    have hne : u ≠ 0 := by omega
    rw [hmin, hmax]
    simp [hne]

/-- Reconstructing a valid $M$-ary PAM index in `Fin M` from the Phase-1 decision `mHat : Fin M`
and the decoded ternary index difference `uHat : ℤ` by clamping `(mHat : ℤ) - uHat` to
`{0, ..., M - 1}`. -/
def reconstructPamIndex (M : ℕ) (hM : 0 < M) (mHat : Fin M) (uHat : ℤ) : Fin M :=
  let raw : ℤ := (mHat : ℤ) - uHat
  if h0 : 0 ≤ raw then
    if hM' : raw < M then ⟨raw.toNat, by omega⟩
    else ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  else ⟨0, hM⟩

private lemma reconstructPamIndex_eq_of_eq {M : ℕ} (hM : 0 < M) (m mHat : Fin M) {uHat : ℤ}
    (hu : (mHat : ℤ) - uHat = (m : ℤ)) :
    reconstructPamIndex M hM mHat uHat = m := by
  have h0 : 0 ≤ (mHat : ℤ) - uHat := by omega
  have hM' : (mHat : ℤ) - uHat < M := by
    have hm : m.1 < M := m.2
    omega
  rw [reconstructPamIndex]
  simp only [h0, hM', ↓reduceDIte]
  ext
  simp only [hu, Int.toNat_natCast]

private lemma measurable_ternaryMapDecoder (p S : ℝ) :
    Measurable (InformationTheory.ternaryMapDecoder p S) := by
  have hfun : InformationTheory.ternaryMapDecoder p S =
      fun z : ℝ ↦
        if p < 1 ∧ 0 < InformationTheory.ternaryMapThreshold p S then
          if InformationTheory.ternaryMapThreshold p S * √S < z then (1 : ℤ)
          else if z < -InformationTheory.ternaryMapThreshold p S * √S then -1
          else 0
        else
          if 0 < z then 1 else -1 :=
    funext (InformationTheory.ternaryMapDecoder_def p S)
  rw [hfun]
  split_ifs
  · exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma measurableSet_ternaryMapDecoder_ne (p S : ℝ) (k : ℤ) :
    MeasurableSet {z : ℝ | InformationTheory.ternaryMapDecoder p S z ≠ k} :=
  (measurable_ternaryMapDecoder p S) (measurableSet_singleton k).compl

private lemma gaussianReal_one_map_add_const (c : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ c + x) = gaussianReal c 1 := by
  have hfun : (fun x : ℝ ↦ c + x) = fun x : ℝ ↦ c + 1 * x := by
    ext x
    ring
  rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  simp

private lemma roundD_tx_sq_eq_indicator {K : ℕ} {P p₁ : ℝ} (hP : 0 < P) (hp₁ : 0 < p₁)
    (m : Fin (2 ^ K)) (y : ℝ) :
    powerBlastRoundDTx P p₁ (clipTernary (pamIndexDiff K m y)) ^ 2 =
      (P / p₁) * Set.indicator {y | InformationTheory.pamNearestIndex (2 ^ K)
        (by positivity) y ≠ m} (fun _ ↦ (1 : ℝ)) y := by
  rw [powerBlastRoundDTx_def, mul_pow, Real.sq_sqrt (div_nonneg hP.le hp₁.le),
    clipTernary_sq_eq_ite, pamIndexDiff_def]
  by_cases hm : InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y = m
  · simp [hm]
  · have hne : (InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y : ℤ) -
        (m : ℤ) ≠ 0 := by
      intro h0
      apply hm
      ext
      omega
    simp [hm, hne]

private lemma integrable_roundD_tx_sq {K D : ℕ} {P p₁ : ℝ} (hP : 0 < P) (hp₁ : 0 < p₁)
    (vff : ℝ≥0) (m : Fin (2 ^ K)) (est : (Fin (D - 1) → ℝ) → ℝ) (hEst : Measurable est) :
    Integrable (fun ω : Fin D → ℝ ↦
      powerBlastRoundDTx P p₁
        (clipTernary (pamIndexDiff K m
          (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2)
      (awgnNoiseMeasure D vff) := by
  let proj : (Fin D → ℝ) → Fin (D - 1) → ℝ := fun ω k ↦ ω ⟨k.1, by omega⟩
  let indFn : ℝ → ℝ := fun y ↦
    (P / p₁) * Set.indicator {y | InformationTheory.pamNearestIndex (2 ^ K)
      (by positivity) y ≠ m} (fun _ ↦ (1 : ℝ)) y
  have hmeas_proj : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
  have hmeas_ind : Measurable indFn :=
    (measurable_const.indicator
      (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)).const_mul _
  have hmeas_fn : Measurable (fun ω : Fin D → ℝ ↦
      powerBlastRoundDTx P p₁
        (clipTernary (pamIndexDiff K m
          (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2) := by
    have heq : (fun ω : Fin D → ℝ ↦
        powerBlastRoundDTx P p₁
          (clipTernary (pamIndexDiff K m
            (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2) =
        (indFn ∘ est) ∘ proj :=
      funext fun ω ↦ roundD_tx_sq_eq_indicator hP hp₁ m (est (proj ω))
    rw [heq]
    exact (hmeas_ind.comp hEst).comp hmeas_proj
  refine Integrable.of_bound hmeas_fn.aestronglyMeasurable (P / p₁)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), powerBlastRoundDTx_def, mul_pow,
    Real.sq_sqrt (div_nonneg hP.le hp₁.le), clipTernary_sq_eq_ite]
  split_ifs
  · rw [mul_zero]
    exact div_nonneg hP.le hp₁.le
  · rw [mul_one]

private lemma roundD_tx_sq_integral {K D : ℕ} (hD : 2 ≤ D) {P p₁ : ℝ} (hP : 0 < P) (hp₁ : 0 < p₁)
    (vff : ℝ≥0) (m : Fin (2 ^ K)) (est : (Fin (D - 1) → ℝ) → ℝ) (hEst : Measurable est) :
    ∫ ω, powerBlastRoundDTx P p₁
        (clipTernary (pamIndexDiff K m (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2
        ∂awgnNoiseMeasure D vff =
      (P / p₁) * (awgnNoiseMeasure (D - 1) vff).real
        {ω₁ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) (est ω₁) ≠ m} := by
  let proj : (Fin D → ℝ) → Fin (D - 1) → ℝ := fun ω k ↦ ω ⟨k.1, by omega⟩
  let indFn : ℝ → ℝ := fun y ↦
    (P / p₁) * Set.indicator {y | InformationTheory.pamNearestIndex (2 ^ K)
      (by positivity) y ≠ m} (fun _ ↦ (1 : ℝ)) y
  have hmeas_proj : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
  have hmeas_ind : Measurable indFn :=
    (measurable_const.indicator
      (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)).const_mul _
  simp_rw [roundD_tx_sq_eq_indicator hP hp₁ m]
  change ∫ ω, (indFn ∘ est) (proj ω) ∂awgnNoiseMeasure D vff = _
  rw [← integral_map hmeas_proj.aemeasurable (hmeas_ind.comp hEst).aestronglyMeasurable,
    awgnNoiseMeasure_map_prefix hD vff]
  change ∫ ω₁, indFn (est ω₁) ∂awgnNoiseMeasure (D - 1) vff = _
  rw [← integral_map hEst.aemeasurable hmeas_ind.aestronglyMeasurable]
  dsimp only [indFn]
  rw [integral_const_mul, integral_indicator_const (1 : ℝ)
    (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m),
    smul_eq_mul, mul_one]
  have hpre : {ω₁ : Fin (D - 1) → ℝ | InformationTheory.pamNearestIndex (2 ^ K)
      (by positivity) (est ω₁) ≠ m} =
      est ⁻¹' {y : ℝ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity) y ≠ m} := rfl
  rw [hpre, ← map_measureReal_apply hEst
    (InformationTheory.measurableSet_pamNearestIndex_ne (by positivity) m)]

private lemma phase2_intIndex_prob_eq {K D : ℕ} (hD : 2 ≤ D) {P p₁ : ℝ}
    {vff v₁ : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K))
    (est : (Fin (D - 1) → ℝ) → ℝ) (hEst : Measurable est)
    (hLaw : (awgnNoiseMeasure (D - 1) vff).map est =
      gaussianReal (InformationTheory.pamBinaryPoint K m) v₁)
    (decInt : (Fin D → ℝ) → ℤ)
    (hDecInt : ∀ ω : Fin D → ℝ,
      decInt ω ≠ (m : ℤ) ↔
        InformationTheory.ternaryMapDecoder p₁ (P / vff)
          (√((P / vff) / p₁) *
              (clipTernary (pamIndexDiff K m
                (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) : ℝ) +
            ω ⟨D - 1, by omega⟩ / √(vff : ℝ)) ≠
          pamIndexDiff K m (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) :
    let S : ℝ := P / vff
    let μ₁ : Measure ℝ := gaussianReal (InformationTheory.pamBinaryPoint K m) v₁
    (awgnNoiseMeasure D vff).real {ω | decInt ω ≠ (m : ℤ)} =
      μ₁.real {y | pamIndexDiff K m y = 0} *
        (gaussianReal 0 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0} +
      μ₁.real {y | pamIndexDiff K m y = 1} *
        (gaussianReal (√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} +
      μ₁.real {y | pamIndexDiff K m y = -1} *
        (gaussianReal (-√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} +
      μ₁.real {y | 2 ≤ |pamIndexDiff K m y|} := by
  intro S μ₁
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  let g₂ : ℝ → ℝ := fun x ↦ 0 + (1 / √(vff : ℝ)) * x
  have hg₂ : Measurable g₂ := by fun_prop
  have hlaw₂ : (gaussianReal 0 vff).map g₂ = gaussianReal 0 1 := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    refine congrArg (gaussianReal 0) ?_
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, div_pow, one_pow,
      Real.sq_sqrt hvff'.le]
    exact one_div_mul_cancel hvff'.ne'
  let Φ : (Fin D → ℝ) → ℝ × ℝ := Prod.map est g₂ ∘ awgnSplitEquiv hD
  have hΦ_meas : Measurable Φ := (hEst.prodMap hg₂).comp (awgnSplitEquiv hD).measurable
  have hΦ_law : (awgnNoiseMeasure D vff).map Φ = μ₁.prod (gaussianReal 0 1) := by
    rw [← Measure.map_map (hEst.prodMap hg₂) (awgnSplitEquiv hD).measurable,
      awgnNoiseMeasure_map_awgnSplitEquiv hD vff,
      ← Measure.map_prod_map (awgnNoiseMeasure (D - 1) vff) (gaussianReal 0 vff) hEst hg₂,
      hLaw, hlaw₂]
  have hΦ_apply : ∀ ω : Fin D → ℝ,
      Φ ω = (est (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩),
        ω ⟨D - 1, by omega⟩ / √(vff : ℝ)) := by
    intro ω
    change Prod.map est g₂ (awgnSplitEquiv hD ω) = _
    rw [awgnSplitEquiv_apply hD ω]
    simp [g₂, div_eq_inv_mul]
  let errSet : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | InformationTheory.ternaryMapDecoder p₁ S
      (√(S / p₁) * (clipTernary (pamIndexDiff K m q.1) : ℝ) + q.2) ≠ pamIndexDiff K m q.1}
  have hpre_err : {ω : Fin D → ℝ | decInt ω ≠ (m : ℤ)} = Φ ⁻¹' errSet := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, errSet, hΦ_apply]
    exact hDecInt ω
  have herr_part : errSet =
      ({y | pamIndexDiff K m y = 0} ×ˢ
          {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0}) ∪
      ({y | pamIndexDiff K m y = 1} ×ˢ
          {z | InformationTheory.ternaryMapDecoder p₁ S (√(S / p₁) + z) ≠ 1}) ∪
      ({y | pamIndexDiff K m y = -1} ×ˢ
          {z | InformationTheory.ternaryMapDecoder p₁ S (-√(S / p₁) + z) ≠ -1}) ∪
      ({y | 2 ≤ |pamIndexDiff K m y|} ×ˢ Set.univ) := by
    ext ⟨y, x⟩
    simp only [errSet, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    generalize pamIndexDiff K m y = u
    rcases lt_trichotomy u (-1) with hu_lt | rfl | hu_gt
    · have h2 : 2 ≤ |u| := le_abs.mpr (Or.inr (by omega))
      have h0 : u ≠ 0 := by omega
      have h1 : u ≠ 1 := by omega
      have hn1 : u ≠ -1 := by omega
      have hne : InformationTheory.ternaryMapDecoder p₁ S
          (√(S / p₁) * (clipTernary u : ℝ) + x) ≠ u := by
        rw [clipTernary_def, min_eq_right (by omega), max_eq_left (by omega)]
        have hdec := InformationTheory.ternaryMapDecoder_def p₁ S
          (√(S / p₁) * ((-1 : ℤ) : ℝ) + x)
        split_ifs at hdec <;> omega
      simp [h0, h1, hn1, h2, hne]
    · have h0 : (-1 : ℤ) ≠ 0 := by decide
      have h1 : (-1 : ℤ) ≠ 1 := by decide
      have h2 : ¬ (2 ≤ |(-1 : ℤ)|) := by decide
      have hclip : clipTernary (-1) = -1 := by decide
      rw [hclip]
      simp only [h0, h1, h2, false_and, true_and, or_false, false_or, Int.cast_neg, Int.cast_one,
        mul_neg, mul_one]
    · rcases eq_or_lt_of_le (by omega : 0 ≤ u) with rfl | hu_pos
      · have h1 : (0 : ℤ) ≠ 1 := by decide
        have hn1 : (0 : ℤ) ≠ -1 := by decide
        have h2 : ¬ (2 ≤ |(0 : ℤ)|) := by decide
        have hclip : clipTernary 0 = 0 := by decide
        rw [hclip]
        simp only [h1, hn1, h2, false_and, true_and, or_false, Int.cast_zero, mul_zero, zero_add]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ u) with rfl | hu_gt1
        · have h0 : (1 : ℤ) ≠ 0 := by decide
          have hn1 : (1 : ℤ) ≠ -1 := by decide
          have h2 : ¬ (2 ≤ |(1 : ℤ)|) := by decide
          have hclip : clipTernary 1 = 1 := by decide
          rw [hclip]
          simp only [h0, hn1, h2, false_and, true_and, or_false, false_or, Int.cast_one, mul_one]
        · have h2 : 2 ≤ |u| := le_abs.mpr (Or.inl (by omega))
          have h0 : u ≠ 0 := by omega
          have h1 : u ≠ 1 := by omega
          have hn1 : u ≠ -1 := by omega
          have hne : InformationTheory.ternaryMapDecoder p₁ S
              (√(S / p₁) * (clipTernary u : ℝ) + x) ≠ u := by
            rw [clipTernary_def, min_eq_left (by omega), max_eq_right (by omega)]
            have hdec := InformationTheory.ternaryMapDecoder_def p₁ S
              (√(S / p₁) * ((1 : ℤ) : ℝ) + x)
            split_ifs at hdec <;> omega
          simp [h0, h1, hn1, h2, hne]
  have hm_u : ∀ k : ℤ, MeasurableSet {y : ℝ | pamIndexDiff K m y = k} :=
    fun k ↦ (measurable_pamIndexDiff K m) (measurableSet_singleton k)
  have hm_u2 : MeasurableSet {y : ℝ | 2 ≤ |pamIndexDiff K m y|} := by
    have heq : {y : ℝ | 2 ≤ |pamIndexDiff K m y|} =
        pamIndexDiff K m ⁻¹' (Set.Iic (-2) ∪ Set.Ici 2) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
        le_abs]
      omega
    rw [heq]
    exact (measurable_pamIndexDiff K m) (measurableSet_Iic.union measurableSet_Ici)
  have hm_z0 : MeasurableSet {z : ℝ | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0} :=
    measurableSet_ternaryMapDecoder_ne p₁ S 0
  have hm_z1 :
      MeasurableSet {z : ℝ | InformationTheory.ternaryMapDecoder p₁ S (√(S / p₁) + z) ≠ 1} :=
    (measurable_const.add measurable_id) (measurableSet_ternaryMapDecoder_ne p₁ S 1)
  have hm_zn1 :
      MeasurableSet {z : ℝ | InformationTheory.ternaryMapDecoder p₁ S (-√(S / p₁) + z) ≠ -1} :=
    (measurable_const.add measurable_id) (measurableSet_ternaryMapDecoder_ne p₁ S (-1))
  set B₀ := {y | pamIndexDiff K m y = 0} ×ˢ
    {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0}
  set B₁ := {y | pamIndexDiff K m y = 1} ×ˢ
    {z | InformationTheory.ternaryMapDecoder p₁ S (√(S / p₁) + z) ≠ 1}
  set Bn₁ := {y | pamIndexDiff K m y = -1} ×ˢ
    {z | InformationTheory.ternaryMapDecoder p₁ S (-√(S / p₁) + z) ≠ -1}
  set B₂ := {y | 2 ≤ |pamIndexDiff K m y|} ×ˢ (Set.univ : Set ℝ)
  have hmB₀ : MeasurableSet B₀ := (hm_u 0).prod hm_z0
  have hmB₁ : MeasurableSet B₁ := (hm_u 1).prod hm_z1
  have hmBn₁ : MeasurableSet Bn₁ := (hm_u (-1)).prod hm_zn1
  have hmB₂ : MeasurableSet B₂ := hm_u2.prod MeasurableSet.univ
  have hm_err : MeasurableSet errSet := by
    rw [herr_part]
    exact ((hmB₀.union hmB₁).union hmBn₁).union hmB₂
  have hd01 : Disjoint B₀ B₁ :=
    Set.disjoint_left.mpr fun ⟨y, _⟩ h1 h2 ↦ by
      simp only [B₀, B₁, Set.mem_prod, Set.mem_ofPred_eq] at h1 h2; omega
  have hd01n1 : Disjoint (B₀ ∪ B₁) Bn₁ :=
    Set.disjoint_left.mpr fun ⟨y, _⟩ h1 h2 ↦ by
      simp only [B₀, B₁, Bn₁, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h1 | h1 <;> omega
  have hd01n12 : Disjoint (B₀ ∪ B₁ ∪ Bn₁) B₂ :=
    Set.disjoint_left.mpr fun ⟨y, _⟩ h1 h2 ↦ by
      simp only [B₀, B₁, Bn₁, B₂, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, le_abs] at h1 h2
      rcases h1 with (h1 | h1) | h1 <;> omega
  rw [hpre_err, ← map_measureReal_apply hΦ_meas hm_err, hΦ_law, herr_part,
    measureReal_union hd01n12 hmB₂, measureReal_union hd01n1 hmBn₁,
    measureReal_union hd01 hmB₁]
  have hprod_real : ∀ (A B : Set ℝ),
      (μ₁.prod (gaussianReal 0 1)).real (A ×ˢ B) = μ₁.real A * (gaussianReal 0 1).real B := by
    intro A B
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [hprod_real, hprod_real, hprod_real, hprod_real, probReal_univ, mul_one]
  have hshift1 :
      (gaussianReal 0 1).real {z | InformationTheory.ternaryMapDecoder p₁ S (√(S / p₁) + z) ≠ 1} =
        (gaussianReal (√(S / p₁)) 1).real
          {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} := by
    have hpre : {z : ℝ | InformationTheory.ternaryMapDecoder p₁ S (√(S / p₁) + z) ≠ 1} =
        (fun z : ℝ ↦ √(S / p₁) + z) ⁻¹'
          {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_ternaryMapDecoder_ne p₁ S 1),
      gaussianReal_one_map_add_const]
  have hshiftn1 :
      (gaussianReal 0 1).real
          {z | InformationTheory.ternaryMapDecoder p₁ S (-√(S / p₁) + z) ≠ -1} =
        (gaussianReal (-√(S / p₁)) 1).real
          {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} := by
    have hpre : {z : ℝ | InformationTheory.ternaryMapDecoder p₁ S (-√(S / p₁) + z) ≠ -1} =
        (fun z : ℝ ↦ -√(S / p₁) + z) ⁻¹'
          {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_ternaryMapDecoder_ne p₁ S (-1)),
      gaussianReal_one_map_add_const]
  rw [hshift1, hshiftn1]

private lemma phase2_avg_errProb_le {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P p₁ : ℝ} {vff v₁ : ℝ≥0} (hvff : 0 < vff) (hv₁ : 0 < v₁)
    (hp₁_eq : 2 * (1 - (2 : ℝ)⁻¹ ^ K) *
      ProbabilityTheory.gaussianQ (InformationTheory.pamScale K / √(v₁ : ℝ)) = p₁)
    (est : Fin (2 ^ K) → (Fin (D - 1) → ℝ) → ℝ) (hEst : ∀ m, Measurable (est m))
    (hLaw : ∀ m, (awgnNoiseMeasure (D - 1) vff).map (est m) =
      gaussianReal (InformationTheory.pamBinaryPoint K m) v₁)
    (decInt : Fin (2 ^ K) → (Fin D → ℝ) → ℤ)
    (hDecInt : ∀ m ω,
      decInt m ω ≠ (m : ℤ) ↔
        InformationTheory.ternaryMapDecoder p₁ (P / vff)
          (√((P / vff) / p₁) *
              (clipTernary (pamIndexDiff K m
                (est m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) : ℝ) +
            ω ⟨D - 1, by omega⟩ / √(vff : ℝ)) ≠
          pamIndexDiff K m (est m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) :
    (∑ m : Fin (2 ^ K), (awgnNoiseMeasure D vff).real {ω | decInt m ω ≠ (m : ℤ)}) / 2 ^ K ≤
      InformationTheory.ternaryMapErrProb p₁ (P / vff) + pamIndexDiffGeTwoProb K v₁ := by
  set S : ℝ := P / vff
  have hpt : ∀ m : Fin (2 ^ K),
      (awgnNoiseMeasure D vff).real {ω | decInt m ω ≠ (m : ℤ)} =
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
            {y | pamIndexDiff K m y = 0} *
          (gaussianReal 0 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0} +
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
            {y | pamIndexDiff K m y = 1} *
          (gaussianReal (√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} +
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
            {y | pamIndexDiff K m y = -1} *
          (gaussianReal (-√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} +
        (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
            {y | 2 ≤ |pamIndexDiff K m y|} :=
    fun m ↦ phase2_intIndex_prob_eq hD hvff m (est m) (hEst m) (hLaw m) (decInt m) (hDecInt m)
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    add_div, add_div, add_div, mul_div_right_comm, mul_div_right_comm, mul_div_right_comm,
    pamIndexDiff_avg_zero_eq hK hv₁, hp₁_eq, ← pamIndexDiffGeTwoProb_def K v₁]
  have hpos1 : (∑ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
        {y | pamIndexDiff K m y = 1}) / 2 ^ K ≤ p₁ / 2 := by
    have hle := pamIndexDiff_avg_pos_one_le hK hv₁
    linarith
  have hneg1 : (∑ m : Fin (2 ^ K),
      (gaussianReal (InformationTheory.pamBinaryPoint K m) v₁).real
        {y | pamIndexDiff K m y = -1}) / 2 ^ K ≤ p₁ / 2 := by
    have hle := pamIndexDiff_avg_neg_one_le hK hv₁
    linarith
  have hq1_nn : 0 ≤ (gaussianReal (√(S / p₁)) 1).real
      {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} := measureReal_nonneg
  have hqn1_nn : 0 ≤ (gaussianReal (-√(S / p₁)) 1).real
      {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} := measureReal_nonneg
  have ht1 := mul_le_mul_of_nonneg_right hpos1 hq1_nn
  have ht2 := mul_le_mul_of_nonneg_right hneg1 hqn1_nn
  rw [InformationTheory.ternaryMapErrProb_def]
  linarith

/-! ### MVUE-initialized PowerBlast protocol (`powerBlastMvueCode`) -/

/-- Full $D$-round PowerBlast protocol (with MVUE-initialized Phase 1 for `D - 1` rounds and
unit-variance ternary MAP signaling in Round `D`) packaged as a `CausalNoiselessFeedbackCode K D`.
-/
noncomputable def powerBlastMvueCode (K D : ℕ) (P : ℝ) (vff : ℝ≥0) :
    CausalNoiselessFeedbackCode K D where
  encodeRound i m y :=
    if hi : i.val < D - 1 then
      skMvueEncodeRound K (D - 1) P vff ⟨i.val, hi⟩ m (fun j ↦ y ⟨j.1, by omega⟩)
    else
      let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
      let thetaHat := skMvueRxEst (D - 1) P vff yPrefix (D - 2)
      let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
      let u := clipTernary ((mHat : ℤ) - (m : ℤ))
      powerBlastRoundDTx P (powerBlastPhase1ErrProb K D (P / vff)) u
  causal i m y y' hPast := by
    split_ifs with hi
    · exact (skMvueCode K (D - 1) P vff).causal ⟨i.val, hi⟩ m
        (fun j ↦ y ⟨j.1, by omega⟩) (fun j ↦ y' ⟨j.1, by omega⟩)
        fun j hj ↦ hPast ⟨j.1, by omega⟩ hj
    · have hyPrefix :
          (fun j : Fin (D - 1) ↦ y ⟨j.1, by omega⟩) =
            (fun j : Fin (D - 1) ↦ y' ⟨j.1, by omega⟩) := by
        ext j
        exact hPast ⟨j.1, by omega⟩ (by change j.1 < i.1; omega)
      rw [hyPrefix]
  decode y :=
    if hD : 2 ≤ D then
      let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
      let thetaHat := skMvueRxEst (D - 1) P vff yPrefix (D - 2)
      let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
      let z := y ⟨D - 1, by omega⟩ / √(vff : ℝ)
      let uHat := InformationTheory.ternaryMapDecoder (powerBlastPhase1ErrProb K D (P / vff))
        (P / vff) z
      reconstructPamIndex (2 ^ K) (by positivity) mHat uHat
    else ⟨0, by positivity⟩

private lemma powerBlastMvueCode_prefix_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (fun j : Fin (D - 1) ↦
        (powerBlastMvueCode K D P vff).runNoiselessChannel m ω ⟨j.1, by omega⟩) =
      fun j : Fin (D - 1) ↦
        skMvueRx P vff (D - 1) j m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [← skMvueCode_runNoiselessChannel hP hvff' m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)]
  refine ((skMvueCode K (D - 1) P vff).runNoiselessChannel_eq_of_eq m _ _ fun j ↦ ?_).symm
  rw [(powerBlastMvueCode K D P vff).runNoiselessChannel_apply]
  change (if h : j.1 < D - 1 then
      skMvueEncodeRound K (D - 1) P vff ⟨j.1, h⟩ m _ else _) + ω ⟨j.1, by omega⟩ = _
  simp only [j.2, ↓reduceDIte]
  rfl

private lemma powerBlastMvueCode_thetaHat_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skMvueRxEst (D - 1) P vff
        (fun j : Fin (D - 1) ↦
          (powerBlastMvueCode K D P vff).runNoiselessChannel m ω ⟨j.1, by omega⟩) (D - 2) =
      skMvueEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [powerBlastMvueCode_prefix_eq hD hP hvff m ω,
    skMvueRxEst_skMvueRx hP hvff' m _ (D - 2) (by omega : D - 2 < D - 1),
    skMvueRoundEstimate_def, skMvueEstimate_def]
  have hsub : (D - 1) - 1 = D - 2 := by omega
  rw [hsub]

private lemma powerBlastMvueCode_tx_phase1_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) (hi : i.val < D - 1)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (powerBlastMvueCode K D P vff).tx i m ω =
      skMvueTx P vff (D - 1) ⟨i.val, hi⟩ m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [CausalNoiselessFeedbackCode.tx_def]
  change (if h : i.val < D - 1 then
      skMvueEncodeRound K (D - 1) P vff ⟨i.val, h⟩ m _ else _) = _
  simp only [hi, ↓reduceDIte]
  rw [powerBlastMvueCode_prefix_eq hD hP hvff m ω, skMvueEncodeRound_def, skMvueTx_def]
  split_ifs with h0
  · rfl
  · exact congrArg _ (congrArg (· - _) (skMvueRxEst_skMvueRx hP hvff' m _ (i.val - 1) (by omega)))

private lemma powerBlastMvueCode_tx_last_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) (hi : ¬ i.val < D - 1)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (powerBlastMvueCode K D P vff).tx i m ω =
      powerBlastRoundDTx P (powerBlastPhase1ErrProb K D (P / vff))
        (clipTernary (pamIndexDiff K m
          (skMvueEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) := by
  rw [CausalNoiselessFeedbackCode.tx_def]
  change (if h : i.val < D - 1 then _ else _) = _
  simp only [hi, ↓reduceDIte]
  rw [powerBlastMvueCode_thetaHat_eq hD hP hvff m ω, pamIndexDiff_def]

private lemma measurable_skMvueRoundEstimate_local {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) : Measurable (skMvueRoundEstimate P vff D r m) := by
  have hfun : skMvueRoundEstimate P vff D r m =
      fun ω : Fin D → ℝ ↦ InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skMvueNoiseCoeff P vff r j.val * ω j :=
    funext (skMvueRoundEstimate_def P vff D r m)
  rw [hfun]
  exact measurable_const.add
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

/-- Exact per-round average transmit power of `powerBlastMvueCode K D P vff` equals `P` at every
round `i : Fin D` for `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastMvueCode_round_power_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) :
    (∑ m : Fin (2 ^ K),
      ∫ ω, ((powerBlastMvueCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K =
      P := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  have hmeas_proj : Measurable (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
  by_cases hi : i.val < D - 1
  · simp_rw [powerBlastMvueCode_tx_phase1_eq hD hP hvff i hi]
    have hint_eq : ∀ m : Fin (2 ^ K),
        ∫ ω, (skMvueTx P vff (D - 1) ⟨i.val, hi⟩ m
          (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)) ^ 2 ∂awgnNoiseMeasure D vff =
        ∫ ω₁, (skMvueTx P vff (D - 1) ⟨i.val, hi⟩ m ω₁) ^ 2 ∂awgnNoiseMeasure (D - 1) vff := by
      intro m
      have hmeas_tx : Measurable (fun ω₁ : Fin (D - 1) → ℝ ↦
          (skMvueTx P vff (D - 1) ⟨i.val, hi⟩ m ω₁) ^ 2) := by
        simp_rw [skMvueTx_def]
        split_ifs
        · exact measurable_const
        · exact (((measurable_skMvueRoundEstimate_local P vff (D - 1) (i.val - 1) m).sub_const
            _).const_mul _).pow_const 2
      rw [← awgnNoiseMeasure_map_prefix hD vff,
        integral_map hmeas_proj.aemeasurable hmeas_tx.aestronglyMeasurable]
    simp_rw [hint_eq, skMvueTx_def]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, mul_pow, Real.sq_sqrt hP.le, integral_const,
        MeasureTheory.probReal_univ, smul_eq_mul, one_mul, ← Finset.mul_sum, mul_div_assoc,
        InformationTheory.avg_pamBinaryPoint_sq_eq_one hK, mul_one]
    · simp only [h0, ↓reduceDIte]
      set r : ℕ := i.val - 1
      have hr : r < D - 1 := by omega
      set σ : ℝ := √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))
      have hvar_pos : 0 < InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1) := by
        rw [InformationTheory.linearFeedbackVarMVUE_eq_succ]
        positivity
      have hint_m : ∀ m : Fin (2 ^ K),
          ∫ ω₁, ((√P / σ) *
            (skMvueRoundEstimate P vff (D - 1) r m ω₁ -
              InformationTheory.pamBinaryPoint K m)) ^ 2 ∂awgnNoiseMeasure (D - 1) vff = P := by
        intro m
        have hlin : ∀ ω₁ : Fin (D - 1) → ℝ,
            (√P / σ) * (skMvueRoundEstimate P (vff : ℝ) (D - 1) r m ω₁ -
              InformationTheory.pamBinaryPoint K m) =
              0 + ∑ j : Fin (D - 1), ((√P / σ) * skMvueNoiseCoeff P (vff : ℝ) r j.val) * ω₁ j := by
          intro ω₁
          rw [skMvueRoundEstimate_def]
          ring_nf
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        simp_rw [hlin, integral_pi_linear_sq, zero_pow (by decide : 2 ≠ 0), add_zero,
          mul_pow, ← Finset.mul_sum, mul_assoc,
          sum_skMvueNoiseCoeff_sq_mul hP hvff' r hr, div_pow, Real.sq_sqrt hP.le]
        have hσ_sq : σ ^ 2 = InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1) :=
          Real.sq_sqrt hvar_pos.le
        rw [hσ_sq]
        field_simp [hvar_pos.ne']
      simp_rw [hint_m, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      push_cast
      field_simp
  · simp_rw [powerBlastMvueCode_tx_last_eq hD hP hvff i hi]
    set p₁ : ℝ := powerBlastPhase1ErrProb K D (P / vff)
    have hp₁_pos : 0 < p₁ := powerBlastPhase1ErrProb_pos hK D (P / vff)
    have hint_m : ∀ m : Fin (2 ^ K),
        ∫ ω, powerBlastRoundDTx P p₁ (clipTernary (pamIndexDiff K m
          (skMvueEstimate P vff (D - 1) m
            (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2 ∂awgnNoiseMeasure D vff =
        (P / p₁) * (awgnNoiseMeasure (D - 1) vff).real
          {ω₁ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (skMvueEstimate P vff (D - 1) m ω₁) ≠ m} :=
      fun m ↦ roundD_tx_sq_integral hD hP hp₁_pos vff m (skMvueEstimate P vff (D - 1) m)
        (measurable_skMvueRoundEstimate_local P vff (D - 1) ((D - 1) - 1) m)
    simp_rw [hint_m, ← Finset.mul_sum, mul_div_assoc,
      powerBlastPhase1_error_prob_eq hK hD hP hvff]
    change (P / p₁) * p₁ = P
    exact div_mul_cancel₀ P hp₁_pos.ne'

/-- Exact sum transmit power across all `D` rounds of `powerBlastMvueCode K D P vff` equals
`D * P` for `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastMvueCode_sum_power_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ i : Fin D, (∑ m : Fin (2 ^ K),
      ∫ ω, ((powerBlastMvueCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K) =
      D * P := by
  simp_rw [powerBlastMvueCode_round_power_eq hK hD hP hvff, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- `powerBlastMvueCode K D P vff` satisfies the `D`-round sum power constraint `D * P` for all
`K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastMvueCode_satisfiesSumPowerConstraint {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastMvueCode K D P vff).satisfiesSumPowerConstraint vff P := by
  rw [CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def]
  refine ⟨fun i m ↦ ?_, le_of_eq (powerBlastMvueCode_sum_power_eq hK hD hP hvff)⟩
  by_cases hi : i.val < D - 1
  · simp_rw [powerBlastMvueCode_tx_phase1_eq hD hP hvff i hi m, skMvueTx_def]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      exact integrable_const _
    · simp only [h0, ↓reduceDIte]
      set r : ℕ := i.val - 1
      set σ : ℝ := √(InformationTheory.linearFeedbackVarMVUE (P / vff) (r + 1))
      have hmeas_proj :
          Measurable (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
      have hlin :
          (fun ω₁ : Fin (D - 1) → ℝ ↦
            ((√P / σ) *
              (skMvueRoundEstimate P (vff : ℝ) (D - 1) r m ω₁ -
                InformationTheory.pamBinaryPoint K m)) ^ 2) =
            fun ω₁ : Fin (D - 1) → ℝ ↦
              (0 + ∑ j : Fin (D - 1),
                ((√P / σ) * skMvueNoiseCoeff P (vff : ℝ) r j.val) * ω₁ j) ^ 2 := by
        ext ω₁
        congr 1
        rw [skMvueRoundEstimate_def, add_sub_cancel_left, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hint₁ :
          Integrable
            (fun ω₁ : Fin (D - 1) → ℝ ↦
              ((√P / σ) *
                (skMvueRoundEstimate P (vff : ℝ) (D - 1) r m ω₁ -
                  InformationTheory.pamBinaryPoint K m)) ^ 2)
            (awgnNoiseMeasure (D - 1) vff) := by
        rw [hlin]
        exact integrable_pi_linear_sq (D - 1) vff _ _
      rw [← awgnNoiseMeasure_map_prefix hD vff] at hint₁
      exact hint₁.comp_measurable hmeas_proj
  · simp_rw [powerBlastMvueCode_tx_last_eq hD hP hvff i hi m]
    exact integrable_roundD_tx_sq hP (powerBlastPhase1ErrProb_pos hK D (P / vff)) vff m
      (skMvueEstimate P vff (D - 1) m)
      (measurable_skMvueRoundEstimate_local P vff (D - 1) ((D - 1) - 1) m)

/-- Decoded integer PAM index `(mHat : ℤ) - uHat` produced at Round `D` of
`powerBlastMvueCode K D P vff` before clamping to `Fin (2 ^ K)` (for `D ≥ 2`, and `0` otherwise).
-/
noncomputable def powerBlastMvueDecodedIntIndex (K D : ℕ) (P : ℝ) (vff : ℝ≥0)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℤ :=
  if hD : 2 ≤ D then
    let y := (powerBlastMvueCode K D P vff).runNoiselessChannel m ω
    let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
    let thetaHat := skMvueRxEst (D - 1) P vff yPrefix (D - 2)
    let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
    let z := y ⟨D - 1, by omega⟩ / √(vff : ℝ)
    let uHat := InformationTheory.ternaryMapDecoder (powerBlastPhase1ErrProb K D (P / vff))
      (P / vff) z
    (mHat : ℤ) - uHat
  else 0

private lemma powerBlastMvueCode_z_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    let y := (powerBlastMvueCode K D P vff).runNoiselessChannel m ω
    let y₁ := skMvueEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)
    let p₁ := powerBlastPhase1ErrProb K D (P / vff)
    y ⟨D - 1, by omega⟩ / √(vff : ℝ) =
      √((P / vff) / p₁) * (clipTernary (pamIndexDiff K m y₁) : ℝ) +
        ω ⟨D - 1, by omega⟩ / √(vff : ℝ) := by
  intro y y₁ p₁
  have hi : ¬ (D - 1 < D - 1) := Nat.lt_irrefl _
  have hy_apply := (powerBlastMvueCode K D P vff).runNoiselessChannel_apply m ω ⟨D - 1, by omega⟩
  rw [← CausalNoiselessFeedbackCode.tx_def, powerBlastMvueCode_tx_last_eq hD hP hvff _ hi]
    at hy_apply
  dsimp only [y, y₁, p₁]
  rw [hy_apply, powerBlastRoundDTx_def, add_div]
  congr 1
  rw [mul_div_right_comm,
    Real.sqrt_div hP.le (powerBlastPhase1ErrProb K D (P / vff)),
    Real.sqrt_div (div_nonneg hP.le vff.coe_nonneg) (powerBlastPhase1ErrProb K D (P / vff)),
    Real.sqrt_div hP.le (vff : ℝ)]
  ring

private lemma powerBlastMvueDecodedIntIndex_ne_iff {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    powerBlastMvueDecodedIntIndex K D P vff m ω ≠ (m : ℤ) ↔
      InformationTheory.ternaryMapDecoder (powerBlastPhase1ErrProb K D (P / vff)) (P / vff)
        (√((P / vff) / powerBlastPhase1ErrProb K D (P / vff)) *
            (clipTernary (pamIndexDiff K m
              (skMvueEstimate P vff (D - 1) m
                (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) : ℝ) +
          ω ⟨D - 1, by omega⟩ / √(vff : ℝ)) ≠
        pamIndexDiff K m
          (skMvueEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)) := by
  simp only [powerBlastMvueDecodedIntIndex, hD, ↓reduceDIte]
  rw [powerBlastMvueCode_thetaHat_eq hD hP hvff m ω, powerBlastMvueCode_z_eq hD hP hvff m ω,
    pamIndexDiff_def]
  omega

/-- **End-to-end unconditioned BPSK (`K = 1`) error probability**: for `D ≥ 2`, `P > 0`, and
`vff > 0` (`S = P / vff`), the exact unconditioned Round-`D` index-recovery error probability of
`powerBlastMvueCode 1 D P vff` equals `powerBlastMapErrProb 1 D S`. -/
theorem powerBlast_full_protocol_errProb_eq_bpsk {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure D vff).real
          {ω | powerBlastMvueDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)}) / 2 ^ 1 =
      powerBlastMapErrProb 1 D (P / vff) := by
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  set p₁ : ℝ := powerBlastPhase1ErrProb 1 D S
  set v₁ : ℝ≥0 := ⟨InformationTheory.linearFeedbackVarMVUE S (D - 1),
    linearFeedbackVarMVUE_nonneg hS (D - 1)⟩
  have hv₁_val : (v₁ : ℝ) = (S * (1 + S) ^ (D - 2))⁻¹ := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D - 1 = r + 1 := ⟨D - 2, by omega⟩
    change InformationTheory.linearFeedbackVarMVUE S (D - 1) = _
    rw [hr, InformationTheory.linearFeedbackVarMVUE_eq_succ]
    have hr2 : r = D - 2 := by omega
    rw [hr2]
  have hv₁_pos : 0 < v₁ := by
    rw [← NNReal.coe_pos, hv₁_val]
    positivity
  have hq : ProbabilityTheory.gaussianQ (1 / √(v₁ : ℝ)) = p₁ := by
    dsimp only [p₁]
    rw [powerBlastPhase1ErrProb_def]
    have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 1) = 1 := by norm_num
    have hden : (2 : ℝ) ^ (2 * 1) - 1 = 3 := by norm_num
    rw [hcoeff, one_mul, hden, hv₁_val, Real.sqrt_inv, one_div, inv_inv]
    congr 2
    ring
  have hpt : ∀ m : Fin (2 ^ 1),
      (awgnNoiseMeasure D vff).real
          {ω | powerBlastMvueDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)} =
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = 0} *
          (gaussianReal 0 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = 1} *
          (gaussianReal (√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = -1} *
          (gaussianReal (-√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | 2 ≤ |pamIndexDiff 1 m y|} :=
    fun m ↦ phase2_intIndex_prob_eq hD hvff m (skMvueEstimate P vff (D - 1) m)
      (measurable_skMvueRoundEstimate_local P vff (D - 1) ((D - 1) - 1) m)
      (skMvue_estimate_law (by omega : 1 ≤ D - 1) hP hvff m)
      (powerBlastMvueDecodedIntIndex 1 D P vff m)
      (powerBlastMvueDecodedIntIndex_ne_iff hD hP hvff m)
  simp_rw [hpt]
  have hge2_zero : ∀ m : Fin (2 ^ 1),
      (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
        {y | 2 ≤ |pamIndexDiff 1 m y|} = 0 := by
    intro m
    have hempty : {y : ℝ | 2 ≤ |pamIndexDiff 1 m y|} = ∅ := by
      ext y
      have hmem := pamIndexDiff_bpsk_mem m y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Set.mem_insert_iff, Set.mem_singleton_iff, abs_lt] at hmem ⊢
      omega
    rw [hempty, measureReal_empty]
  simp_rw [hge2_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul, add_div,
    mul_div_right_comm]
  rw [pamIndexDiff_bpsk_prob_zero_eq hv₁_pos, pamIndexDiff_bpsk_prob_pos_one_eq hv₁_pos,
    pamIndexDiff_bpsk_prob_neg_one_eq hv₁_pos, hq, powerBlastMapErrProb_def,
    InformationTheory.ternaryMapErrProb_def]

/-- Operational Gaussian-tail error formula for BPSK (`K = 1`, `D ≥ 2`): the unconditioned
Round-$D$ index-recovery error probability of `powerBlastMvueCode 1 D P vff` equals the exact
ternary MAP Gaussian-tail expression. -/
theorem powerBlastMvueCode_theorem1_bpsk {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff)
    (hγ : 0 < powerBlastThreshold 1 D (P / vff)) :
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure D vff).real
          {ω | powerBlastMvueDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)}) / 2 ^ 1 =
      2 * (1 - powerBlastPhase1ErrProb 1 D (P / vff)) *
          gaussianQ (powerBlastThreshold 1 D (P / vff) * √(P / vff)) +
        powerBlastPhase1ErrProb 1 D (P / vff) *
          gaussianQ ((1 / √(powerBlastPhase1ErrProb 1 D (P / vff)) -
            powerBlastThreshold 1 D (P / vff)) * √(P / vff)) := by
  rw [powerBlast_full_protocol_errProb_eq_bpsk hD hP hvff]
  exact powerBlast_theorem1_repaired (by decide) (div_pos hP (NNReal.coe_pos.mpr hvff)) hγ

private lemma blockErrorProb_le_intIndex_errProb {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (vff : ℝ≥0)
    (intIdx : Fin (2 ^ K) → (Fin D → ℝ) → ℤ)
    (hrec : ∀ (m : Fin (2 ^ K)) (ω : Fin D → ℝ),
      intIdx m ω = (m : ℤ) → code.decode (code.runNoiselessChannel m ω) = m) :
    code.blockErrorProb vff ≤
      (∑ m : Fin (2 ^ K), (awgnNoiseMeasure D vff).real {ω | intIdx m ω ≠ (m : ℤ)}) / 2 ^ K := by
  rw [CausalNoiselessFeedbackCode.blockErrorProb_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact fun heq ↦ hω (hrec m ω heq)

private lemma powerBlastMvueCode_decode_of_intIndex_eq {K D : ℕ} (hD : 2 ≤ D)
    (P : ℝ) (vff : ℝ≥0) (m : Fin (2 ^ K)) (ω : Fin D → ℝ)
    (heq : powerBlastMvueDecodedIntIndex K D P vff m ω = (m : ℤ)) :
    (powerBlastMvueCode K D P vff).decode
      ((powerBlastMvueCode K D P vff).runNoiselessChannel m ω) = m := by
  simp only [powerBlastMvueDecodedIntIndex, hD, ↓reduceDIte] at heq
  change (if h : 2 ≤ D then _ else _) = m
  simp only [hD, ↓reduceDIte]
  exact reconstructPamIndex_eq_of_eq (by positivity) m _ heq

/-- For BPSK (`K = 1`), the `Fin 2`-clamped block error probability of
`powerBlastMvueCode 1 D P vff` is bounded above by `powerBlastMapErrProb 1 D (P / vff)`. -/
theorem powerBlastMvueCode_bpsk_blockErrorProb_le {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastMvueCode 1 D P vff).blockErrorProb vff ≤ powerBlastMapErrProb 1 D (P / vff) := by
  rw [← powerBlast_full_protocol_errProb_eq_bpsk hD hP hvff]
  exact blockErrorProb_le_intIndex_errProb _ vff _
    (powerBlastMvueCode_decode_of_intIndex_eq hD P vff)

/-- **End-to-end unconditioned $2^K$-PAM error probability upper bound (`K ≥ 2`)**: for `K ≥ 2`,
`D ≥ 2`, `P > 0`, and `vff > 0` (`S = P / vff`), the unconditioned block error probability of
`powerBlastMvueCode K D P vff` on `Fin (2 ^ K)` is bounded above by
`powerBlastMapErrProb K D S + pamIndexDiffGeTwoProb K v₁`, where
`v₁ = ⟨(S * (1 + S) ^ (D - 2))⁻¹, _⟩` is the Phase-1 MVUE variance. -/
theorem powerBlast_full_protocol_errProb_le {K D : ℕ} (hK : 2 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastMvueCode K D P vff).blockErrorProb vff ≤
      powerBlastMapErrProb K D (P / vff) +
        pamIndexDiffGeTwoProb K ⟨((P / vff) * (1 + P / vff) ^ (D - 2))⁻¹, by positivity⟩ := by
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  set v₁ : ℝ≥0 := ⟨(S * (1 + S) ^ (D - 2))⁻¹, by positivity⟩
  have hv₁_eq : v₁ = ⟨InformationTheory.linearFeedbackVarMVUE S (D - 1),
      linearFeedbackVarMVUE_nonneg hS (D - 1)⟩ := by
    ext
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D - 1 = r + 1 := ⟨D - 2, by omega⟩
    change (S * (1 + S) ^ (D - 2))⁻¹ = InformationTheory.linearFeedbackVarMVUE S (D - 1)
    rw [hr, InformationTheory.linearFeedbackVarMVUE_eq_succ]
    have hr2 : r = D - 2 := by omega
    rw [hr2]
  have hv₁_pos : 0 < v₁ := by
    rw [← NNReal.coe_pos]
    change 0 < (S * (1 + S) ^ (D - 2))⁻¹
    positivity
  have hK1 : 1 ≤ K := by omega
  have hp₁_eq : 2 * (1 - (2 : ℝ)⁻¹ ^ K) *
      gaussianQ (InformationTheory.pamScale K / √(v₁ : ℝ)) =
      powerBlastPhase1ErrProb K D S := by
    rw [powerBlastPhase1ErrProb_def, InformationTheory.pamScale_def,
      InformationTheory.pamSpacing_def]
    congr 2
    have hpow : (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) = (2 : ℝ) ^ (2 * K) - 1 := by
      push_cast; rw [← pow_mul, mul_comm K 2]
    have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    change √(3 / (((2 ^ K : ℕ) : ℝ) ^ 2 - 1)) / √((S * (1 + S) ^ (D - 2))⁻¹) = _
    rw [hpow, Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hint_le := phase2_avg_errProb_le hK1 hD hvff hv₁_pos hp₁_eq
    (fun m ↦ skMvueEstimate P vff (D - 1) m)
    (fun m ↦ measurable_skMvueRoundEstimate_local P vff (D - 1) ((D - 1) - 1) m)
    (fun m ↦ by rw [hv₁_eq]; exact skMvue_estimate_law (by omega : 1 ≤ D - 1) hP hvff m)
    (fun m ↦ powerBlastMvueDecodedIntIndex K D P vff m)
    (fun m ↦ powerBlastMvueDecodedIntIndex_ne_iff hD hP hvff m)
  exact (blockErrorProb_le_intIndex_errProb _ vff _
    (powerBlastMvueCode_decode_of_intIndex_eq hD P vff)).trans hint_le

/-! ### LMMSE-initialized PowerBlast protocol (`powerBlastCode`) -/

/-- Full $D$-round LMMSE-initialized PowerBlast protocol (with LMMSE-initialized Phase 1 for
`D - 1` rounds, unbiased Phase-1 terminal rescaling, and unit-variance ternary MAP signaling in
Round `D`) packaged as a `CausalNoiselessFeedbackCode K D`. -/
noncomputable def powerBlastCode (K D : ℕ) (P : ℝ) (vff : ℝ≥0) :
    CausalNoiselessFeedbackCode K D where
  encodeRound i m y :=
    if hi : i.val < D - 1 then
      skLmmseEncodeRound K (D - 1) P vff ⟨i.val, hi⟩ m (fun j ↦ y ⟨j.1, by omega⟩)
    else
      let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
      let thetaHat := skLmmseRxEst (D - 1) P vff yPrefix (D - 2) /
        (1 - (1 + P / (vff : ℝ))⁻¹ ^ (D - 1))
      let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
      let u := clipTernary ((mHat : ℤ) - (m : ℤ))
      powerBlastRoundDTx P (powerBlastPhase1LmmseErrProb K D (P / vff)) u
  causal i m y y' hPast := by
    split_ifs with hi
    · exact (skLmmseCode K (D - 1) P vff).causal ⟨i.val, hi⟩ m
        (fun j ↦ y ⟨j.1, by omega⟩) (fun j ↦ y' ⟨j.1, by omega⟩)
        fun j hj ↦ hPast ⟨j.1, by omega⟩ hj
    · have hyPrefix :
          (fun j : Fin (D - 1) ↦ y ⟨j.1, by omega⟩) =
            (fun j : Fin (D - 1) ↦ y' ⟨j.1, by omega⟩) := by
        ext j
        exact hPast ⟨j.1, by omega⟩ (by change j.1 < i.1; omega)
      rw [hyPrefix]
  decode y :=
    if hD : 2 ≤ D then
      let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
      let thetaHat := skLmmseRxEst (D - 1) P vff yPrefix (D - 2) /
        (1 - (1 + P / (vff : ℝ))⁻¹ ^ (D - 1))
      let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
      let z := y ⟨D - 1, by omega⟩ / √(vff : ℝ)
      let uHat := InformationTheory.ternaryMapDecoder (powerBlastPhase1LmmseErrProb K D (P / vff))
        (P / vff) z
      reconstructPamIndex (2 ^ K) (by positivity) mHat uHat
    else ⟨0, by positivity⟩

private lemma powerBlastCode_prefix_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (fun j : Fin (D - 1) ↦
        (powerBlastCode K D P vff).runNoiselessChannel m ω ⟨j.1, by omega⟩) =
      fun j : Fin (D - 1) ↦
        skLmmseRx P vff (D - 1) j m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [← skLmmseCode_runNoiselessChannel hP hvff' m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)]
  refine ((skLmmseCode K (D - 1) P vff).runNoiselessChannel_eq_of_eq m _ _ fun j ↦ ?_).symm
  rw [(powerBlastCode K D P vff).runNoiselessChannel_apply]
  change (if h : j.1 < D - 1 then
      skLmmseEncodeRound K (D - 1) P vff ⟨j.1, h⟩ m _ else _) + ω ⟨j.1, by omega⟩ = _
  simp only [j.2, ↓reduceDIte]
  rfl

private lemma powerBlastCode_thetaHat_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    skLmmseRxEst (D - 1) P vff
        (fun j : Fin (D - 1) ↦
          (powerBlastCode K D P vff).runNoiselessChannel m ω ⟨j.1, by omega⟩) (D - 2) /
        (1 - (1 + P / (vff : ℝ))⁻¹ ^ (D - 1)) =
      skLmmseRescaledEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [powerBlastCode_prefix_eq hD hP hvff m ω,
    skLmmseRxEst_skLmmseRx hP hvff' m _ (D - 2) (by omega : D - 2 < D - 1),
    skLmmseRescaledEstimate_def, skLmmseEstimate_def]
  have hsub : (D - 1) - 1 = D - 2 := by omega
  rw [hsub]

private lemma powerBlastCode_tx_phase1_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) (hi : i.val < D - 1)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (powerBlastCode K D P vff).tx i m ω =
      (skLmmseCode K (D - 1) P vff).tx ⟨i.val, hi⟩ m
        (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  rw [CausalNoiselessFeedbackCode.tx_def, skLmmseCode_tx_eq hP hvff']
  change (if h : i.val < D - 1 then
      skLmmseEncodeRound K (D - 1) P vff ⟨i.val, h⟩ m _ else _) = _
  simp only [hi, ↓reduceDIte]
  rw [powerBlastCode_prefix_eq hD hP hvff m ω, skLmmseEncodeRound_def, skLmmseTx_def]
  split_ifs with h0
  · rfl
  · exact congrArg _ (congrArg (· - _) (skLmmseRxEst_skLmmseRx hP hvff' m _ (i.val - 1) (by omega)))

private lemma powerBlastCode_tx_last_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) (hi : ¬ i.val < D - 1)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    (powerBlastCode K D P vff).tx i m ω =
      powerBlastRoundDTx P (powerBlastPhase1LmmseErrProb K D (P / vff))
        (clipTernary (pamIndexDiff K m
          (skLmmseRescaledEstimate P vff (D - 1) m
            (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) := by
  rw [CausalNoiselessFeedbackCode.tx_def]
  change (if h : i.val < D - 1 then _ else _) = _
  simp only [hi, ↓reduceDIte]
  rw [powerBlastCode_thetaHat_eq hD hP hvff m ω, pamIndexDiff_def]

private lemma measurable_skLmmseRoundEstimate_local {K : ℕ} (P vff : ℝ) (D r : ℕ)
    (m : Fin (2 ^ K)) : Measurable (skLmmseRoundEstimate P vff D r m) := by
  have hfun : skLmmseRoundEstimate P vff D r m =
      fun ω : Fin D → ℝ ↦ (1 - (1 + P / vff)⁻¹ ^ (r + 1)) * InformationTheory.pamBinaryPoint K m +
        ∑ j : Fin D, skNoiseCoeff P vff r j.val * ω j :=
    funext (skLmmseRoundEstimate_def P vff D r m)
  rw [hfun]
  exact measurable_const.add
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))

/-- Exact per-round average transmit power of the LMMSE-initialized `powerBlastCode` equals `P` at
every round `i : Fin D` for `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastCode_round_power_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) (i : Fin D) :
    (∑ m : Fin (2 ^ K),
      ∫ ω, ((powerBlastCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K = P := by
  have hvff' : (0 : ℝ) < vff := NNReal.coe_pos.mpr hvff
  have hmeas_proj : Measurable (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
  by_cases hi : i.val < D - 1
  · simp_rw [powerBlastCode_tx_phase1_eq hD hP hvff i hi]
    have hint_eq : ∀ m : Fin (2 ^ K),
        ∫ ω, ((skLmmseCode K (D - 1) P vff).tx ⟨i.val, hi⟩ m
          (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)) ^ 2 ∂awgnNoiseMeasure D vff =
        ∫ ω₁, ((skLmmseCode K (D - 1) P vff).tx ⟨i.val, hi⟩ m ω₁) ^ 2
          ∂awgnNoiseMeasure (D - 1) vff := by
      intro m
      have hmeas_tx : Measurable (fun ω₁ : Fin (D - 1) → ℝ ↦
          ((skLmmseCode K (D - 1) P vff).tx ⟨i.val, hi⟩ m ω₁) ^ 2) := by
        simp_rw [skLmmseCode_tx_eq hP hvff', skLmmseTx_def]
        split_ifs
        · exact measurable_const
        · exact (((measurable_skLmmseRoundEstimate_local P vff (D - 1) (i.val - 1) m).sub_const
            _).const_mul _).pow_const 2
      rw [← awgnNoiseMeasure_map_prefix hD vff,
        integral_map hmeas_proj.aemeasurable hmeas_tx.aestronglyMeasurable]
    simp_rw [hint_eq]
    exact skLmmse_round_power_eq hK hP hvff ⟨i.val, hi⟩
  · simp_rw [powerBlastCode_tx_last_eq hD hP hvff i hi]
    set p₁ : ℝ := powerBlastPhase1LmmseErrProb K D (P / vff)
    have hp₁_pos : 0 < p₁ := powerBlastPhase1LmmseErrProb_pos hK D (P / vff)
    have hint_m : ∀ m : Fin (2 ^ K),
        ∫ ω, powerBlastRoundDTx P p₁ (clipTernary (pamIndexDiff K m
          (skLmmseRescaledEstimate P vff (D - 1) m
            (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)))) ^ 2 ∂awgnNoiseMeasure D vff =
        (P / p₁) * (awgnNoiseMeasure (D - 1) vff).real
          {ω₁ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
            (skLmmseRescaledEstimate P vff (D - 1) m ω₁) ≠ m} :=
      fun m ↦ roundD_tx_sq_integral hD hP hp₁_pos vff m
        (skLmmseRescaledEstimate P vff (D - 1) m)
        (measurable_skLmmseRescaledEstimate P vff (D - 1) m)
    have hphase1 : (∑ m : Fin (2 ^ K), (awgnNoiseMeasure (D - 1) vff).real
        {ω₁ | InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skLmmseRescaledEstimate P vff (D - 1) m ω₁) ≠ m}) / 2 ^ K = p₁ := by
      have hdec : ∀ m ω₁,
          (skLmmseCode K (D - 1) P vff).decode
              ((skLmmseCode K (D - 1) P vff).runNoiselessChannel m ω₁) =
            InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
              (skLmmseRescaledEstimate P vff (D - 1) m ω₁) := by
        intro m ω₁
        rw [skLmmseCode_runNoiselessChannel hP hvff' m ω₁]
        change InformationTheory.pamNearestIndex (2 ^ K) (by positivity)
          (skLmmseRxEst (D - 1) P vff (fun j ↦ skLmmseRx P vff (D - 1) j m ω₁) ((D - 1) - 1) /
            (1 - (1 + P / (vff : ℝ))⁻¹ ^ (D - 1))) = _
        rw [skLmmseRxEst_skLmmseRx hP hvff' m ω₁ ((D - 1) - 1) (by omega)]
        rfl
      have hblk := powerBlastPhase1_lmmse_error_prob_eq hK hD hP hvff
      rw [CausalNoiselessFeedbackCode.blockErrorProb_def] at hblk
      simpa [hdec] using hblk
    simp_rw [hint_m, ← Finset.mul_sum, mul_div_assoc, hphase1]
    exact div_mul_cancel₀ P hp₁_pos.ne'

/-- Exact sum transmit power across all `D` rounds of `powerBlastCode K D P vff` equals `D * P`
for `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastCode_sum_power_eq {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ i : Fin D, (∑ m : Fin (2 ^ K),
      ∫ ω, ((powerBlastCode K D P vff).tx i m ω) ^ 2 ∂awgnNoiseMeasure D vff) / 2 ^ K) =
      D * P := by
  simp_rw [powerBlastCode_round_power_eq hK hD hP hvff, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- The LMMSE-initialized `powerBlastCode K D P vff` satisfies the `D`-round sum power constraint
`D * P` for all `K ≥ 1`, `D ≥ 2`, `P > 0`, and `vff > 0`. -/
theorem powerBlastCode_satisfiesSumPowerConstraint {K D : ℕ} (hK : 1 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastCode K D P vff).satisfiesSumPowerConstraint vff P := by
  rw [CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def]
  refine ⟨fun i m ↦ ?_, le_of_eq (powerBlastCode_sum_power_eq hK hD hP hvff)⟩
  by_cases hi : i.val < D - 1
  · simp_rw [powerBlastCode_tx_phase1_eq hD hP hvff i hi m]
    have hmeas_proj :
        Measurable (fun ω : Fin D → ℝ ↦ fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.1, by omega⟩ : Fin D)
    have hint₁ :
        Integrable (fun ω₁ ↦ ((skLmmseCode K (D - 1) P vff).tx ⟨i.val, hi⟩ m ω₁) ^ 2)
          (awgnNoiseMeasure (D - 1) vff) :=
      ((CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def
        (skLmmseCode K (D - 1) P vff) vff P).mp
        (skLmmse_satisfiesSumPowerConstraint hK hP hvff)).1 ⟨i.val, hi⟩ m
    rw [← awgnNoiseMeasure_map_prefix hD vff] at hint₁
    exact hint₁.comp_measurable hmeas_proj
  · simp_rw [powerBlastCode_tx_last_eq hD hP hvff i hi m]
    exact integrable_roundD_tx_sq hP (powerBlastPhase1LmmseErrProb_pos hK D (P / vff)) vff m
      (skLmmseRescaledEstimate P vff (D - 1) m)
      (measurable_skLmmseRescaledEstimate P vff (D - 1) m)

/-- Decoded integer PAM index `(mHat : ℤ) - uHat` produced at Round `D` of
`powerBlastCode K D P vff` before clamping to `Fin (2 ^ K)` (for `D ≥ 2`, and `0` otherwise). -/
noncomputable def powerBlastDecodedIntIndex (K D : ℕ) (P : ℝ) (vff : ℝ≥0)
    (m : Fin (2 ^ K)) (ω : Fin D → ℝ) : ℤ :=
  if hD : 2 ≤ D then
    let y := (powerBlastCode K D P vff).runNoiselessChannel m ω
    let yPrefix : Fin (D - 1) → ℝ := fun j ↦ y ⟨j.1, by omega⟩
    let thetaHat := skLmmseRxEst (D - 1) P vff yPrefix (D - 2) /
      (1 - (1 + P / (vff : ℝ))⁻¹ ^ (D - 1))
    let mHat := InformationTheory.pamNearestIndex (2 ^ K) (by positivity) thetaHat
    let z := y ⟨D - 1, by omega⟩ / √(vff : ℝ)
    let uHat := InformationTheory.ternaryMapDecoder (powerBlastPhase1LmmseErrProb K D (P / vff))
      (P / vff) z
    (mHat : ℤ) - uHat
  else 0

private lemma powerBlastCode_z_eq {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    let y := (powerBlastCode K D P vff).runNoiselessChannel m ω
    let y₁ := skLmmseRescaledEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)
    let p₁ := powerBlastPhase1LmmseErrProb K D (P / vff)
    y ⟨D - 1, by omega⟩ / √(vff : ℝ) =
      √((P / vff) / p₁) * (clipTernary (pamIndexDiff K m y₁) : ℝ) +
        ω ⟨D - 1, by omega⟩ / √(vff : ℝ) := by
  intro y y₁ p₁
  have hi : ¬ (D - 1 < D - 1) := Nat.lt_irrefl _
  have hy_apply := (powerBlastCode K D P vff).runNoiselessChannel_apply m ω ⟨D - 1, by omega⟩
  rw [← CausalNoiselessFeedbackCode.tx_def, powerBlastCode_tx_last_eq hD hP hvff _ hi] at hy_apply
  dsimp only [y, y₁, p₁]
  rw [hy_apply, powerBlastRoundDTx_def, add_div]
  congr 1
  rw [mul_div_right_comm,
    Real.sqrt_div hP.le (powerBlastPhase1LmmseErrProb K D (P / vff)),
    Real.sqrt_div (div_nonneg hP.le vff.coe_nonneg) (powerBlastPhase1LmmseErrProb K D (P / vff)),
    Real.sqrt_div hP.le (vff : ℝ)]
  ring

private lemma powerBlastDecodedIntIndex_ne_iff {K D : ℕ} (hD : 2 ≤ D) {P : ℝ} (hP : 0 < P)
    {vff : ℝ≥0} (hvff : 0 < vff) (m : Fin (2 ^ K)) (ω : Fin D → ℝ) :
    powerBlastDecodedIntIndex K D P vff m ω ≠ (m : ℤ) ↔
      InformationTheory.ternaryMapDecoder (powerBlastPhase1LmmseErrProb K D (P / vff)) (P / vff)
        (√((P / vff) / powerBlastPhase1LmmseErrProb K D (P / vff)) *
            (clipTernary (pamIndexDiff K m
              (skLmmseRescaledEstimate P vff (D - 1) m
                (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩))) : ℝ) +
          ω ⟨D - 1, by omega⟩ / √(vff : ℝ)) ≠
        pamIndexDiff K m
          (skLmmseRescaledEstimate P vff (D - 1) m (fun k : Fin (D - 1) ↦ ω ⟨k.1, by omega⟩)) := by
  simp only [powerBlastDecodedIntIndex, hD, ↓reduceDIte]
  rw [powerBlastCode_thetaHat_eq hD hP hvff m ω, powerBlastCode_z_eq hD hP hvff m ω,
    pamIndexDiff_def]
  omega

/-- **End-to-end unconditioned BPSK (`K = 1`) error probability for LMMSE-initialized PowerBlast**:
for `D ≥ 2`, `P > 0`, and `vff > 0` (`S = P / vff`), the exact unconditioned Round-`D`
index-recovery error probability of `powerBlastCode 1 D P vff` equals
`powerBlastLmmseMapErrProb 1 D S`. -/
theorem powerBlastCode_full_protocol_errProb_eq_bpsk {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure D vff).real
          {ω | powerBlastDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)}) / 2 ^ 1 =
      powerBlastLmmseMapErrProb 1 D (P / vff) := by
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  set p₁ : ℝ := powerBlastPhase1LmmseErrProb 1 D S
  have hpow : 1 < (1 + S) ^ (D - 1) := one_lt_pow₀ (by linarith) (by omega)
  have hsnr_pos : 0 < (1 + S) ^ (D - 1) - 1 := sub_pos.mpr hpow
  set v₁ : ℝ≥0 := ⟨((1 + S) ^ (D - 1) - 1)⁻¹, inv_nonneg.mpr hsnr_pos.le⟩
  have hv₁_pos : 0 < v₁ := inv_pos.mpr hsnr_pos
  have hq : ProbabilityTheory.gaussianQ (1 / √(v₁ : ℝ)) = p₁ := by
    dsimp only [p₁]
    rw [powerBlastPhase1LmmseErrProb_def]
    have hcoeff : 2 * (1 - (2 : ℝ)⁻¹ ^ 1) = 1 := by norm_num
    have hden : (2 : ℝ) ^ (2 * 1) - 1 = 3 := by norm_num
    change gaussianQ (1 / √(((1 + S) ^ (D - 1) - 1)⁻¹)) = _
    rw [hcoeff, one_mul, hden, Real.sqrt_inv, one_div, inv_inv]
    congr 2
    ring
  have hpt : ∀ m : Fin (2 ^ 1),
      (awgnNoiseMeasure D vff).real
          {ω | powerBlastDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)} =
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = 0} *
          (gaussianReal 0 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 0} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = 1} *
          (gaussianReal (√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ 1} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | pamIndexDiff 1 m y = -1} *
          (gaussianReal (-√(S / p₁)) 1).real {z | InformationTheory.ternaryMapDecoder p₁ S z ≠ -1} +
        (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
            {y | 2 ≤ |pamIndexDiff 1 m y|} :=
    fun m ↦ phase2_intIndex_prob_eq hD hvff m (skLmmseRescaledEstimate P vff (D - 1) m)
      (measurable_skLmmseRescaledEstimate P vff (D - 1) m)
      (skLmmse_rescaled_estimate_law (by omega : 1 ≤ D - 1) hP hvff m)
      (powerBlastDecodedIntIndex 1 D P vff m)
      (powerBlastDecodedIntIndex_ne_iff hD hP hvff m)
  simp_rw [hpt]
  have hge2_zero : ∀ m : Fin (2 ^ 1),
      (gaussianReal (InformationTheory.pamBinaryPoint 1 m) v₁).real
        {y | 2 ≤ |pamIndexDiff 1 m y|} = 0 := by
    intro m
    have hempty : {y : ℝ | 2 ≤ |pamIndexDiff 1 m y|} = ∅ := by
      ext y
      have hmem := pamIndexDiff_bpsk_mem m y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Set.mem_insert_iff, Set.mem_singleton_iff, abs_lt] at hmem ⊢
      omega
    rw [hempty, measureReal_empty]
  simp_rw [hge2_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul, add_div,
    mul_div_right_comm]
  rw [pamIndexDiff_bpsk_prob_zero_eq hv₁_pos, pamIndexDiff_bpsk_prob_pos_one_eq hv₁_pos,
    pamIndexDiff_bpsk_prob_neg_one_eq hv₁_pos, hq, powerBlastLmmseMapErrProb_def,
    InformationTheory.ternaryMapErrProb_def]

/-- Operational Gaussian-tail error formula for the BPSK (`K = 1`, `D ≥ 2`) LMMSE-initialized
PowerBlast protocol. -/
theorem powerBlastCode_theorem1_bpsk {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff)
    (hγ : 0 < powerBlastLmmseThreshold 1 D (P / vff)) :
    (∑ m : Fin (2 ^ 1),
        (awgnNoiseMeasure D vff).real
          {ω | powerBlastDecodedIntIndex 1 D P vff m ω ≠ (m : ℤ)}) / 2 ^ 1 =
      2 * (1 - powerBlastPhase1LmmseErrProb 1 D (P / vff)) *
          gaussianQ (powerBlastLmmseThreshold 1 D (P / vff) * √(P / vff)) +
        powerBlastPhase1LmmseErrProb 1 D (P / vff) *
          gaussianQ ((1 / √(powerBlastPhase1LmmseErrProb 1 D (P / vff)) -
            powerBlastLmmseThreshold 1 D (P / vff)) * √(P / vff)) := by
  rw [powerBlastCode_full_protocol_errProb_eq_bpsk hD hP hvff]
  exact powerBlast_lmmse_theorem1 (by decide) (div_pos hP (NNReal.coe_pos.mpr hvff)) hγ

private lemma powerBlastCode_decode_of_intIndex_eq {K D : ℕ} (hD : 2 ≤ D)
    (P : ℝ) (vff : ℝ≥0) (m : Fin (2 ^ K)) (ω : Fin D → ℝ)
    (heq : powerBlastDecodedIntIndex K D P vff m ω = (m : ℤ)) :
    (powerBlastCode K D P vff).decode
      ((powerBlastCode K D P vff).runNoiselessChannel m ω) = m := by
  simp only [powerBlastDecodedIntIndex, hD, ↓reduceDIte] at heq
  change (if h : 2 ≤ D then _ else _) = m
  simp only [hD, ↓reduceDIte]
  exact reconstructPamIndex_eq_of_eq (by positivity) m _ heq

/-- For BPSK (`K = 1`), the `Fin 2`-clamped block error probability of `powerBlastCode 1 D P vff`
is bounded above by `powerBlastLmmseMapErrProb 1 D (P / vff)`. -/
theorem powerBlastCode_bpsk_blockErrorProb_le {D : ℕ} (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastCode 1 D P vff).blockErrorProb vff ≤ powerBlastLmmseMapErrProb 1 D (P / vff) := by
  rw [← powerBlastCode_full_protocol_errProb_eq_bpsk hD hP hvff]
  exact blockErrorProb_le_intIndex_errProb _ vff _
    (powerBlastCode_decode_of_intIndex_eq hD P vff)

/-- **End-to-end unconditioned $2^K$-PAM error probability upper bound (`K ≥ 2`)**: the block error
probability of `powerBlastCode K D P vff` is bounded above by
`powerBlastLmmseMapErrProb K D (P / vff) + pamIndexDiffGeTwoProb K v₁`, where
`v₁ = ⟨((1 + P / vff) ^ (D - 1) - 1)⁻¹, _⟩` is the Phase-1 LMMSE rescaled variance. -/
theorem powerBlastCode_full_protocol_errProb_le {K D : ℕ} (hK : 2 ≤ K) (hD : 2 ≤ D)
    {P : ℝ} (hP : 0 < P) {vff : ℝ≥0} (hvff : 0 < vff) :
    (powerBlastCode K D P vff).blockErrorProb vff ≤
      powerBlastLmmseMapErrProb K D (P / vff) +
        pamIndexDiffGeTwoProb K ⟨((1 + P / vff) ^ (D - 1) - 1)⁻¹, by
          have h1 : 1 < (1 + P / (vff : ℝ)) ^ (D - 1) :=
            one_lt_pow₀ (by linarith [div_pos hP (NNReal.coe_pos.mpr hvff)]) (by omega)
          exact inv_nonneg.mpr (sub_nonneg.mpr h1.le)⟩ := by
  set S : ℝ := P / vff
  have hS : 0 < S := div_pos hP (NNReal.coe_pos.mpr hvff)
  have hpow : 1 < (1 + S) ^ (D - 1) := one_lt_pow₀ (by linarith) (by omega)
  have hsnr_pos : 0 < (1 + S) ^ (D - 1) - 1 := sub_pos.mpr hpow
  set v₁ : ℝ≥0 := ⟨((1 + S) ^ (D - 1) - 1)⁻¹, inv_nonneg.mpr hsnr_pos.le⟩
  have hv₁_pos : 0 < v₁ := inv_pos.mpr hsnr_pos
  have hK1 : 1 ≤ K := by omega
  have hp₁_eq : 2 * (1 - (2 : ℝ)⁻¹ ^ K) *
      gaussianQ (InformationTheory.pamScale K / √(v₁ : ℝ)) =
      powerBlastPhase1LmmseErrProb K D S := by
    rw [powerBlastPhase1LmmseErrProb_def, InformationTheory.pamScale_def,
      InformationTheory.pamSpacing_def]
    congr 2
    have hpow2 : (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) = (2 : ℝ) ^ (2 * K) - 1 := by
      push_cast; rw [← pow_mul, mul_comm K 2]
    have hden : 0 < (2 : ℝ) ^ (2 * K) - 1 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    change √(3 / (((2 ^ K : ℕ) : ℝ) ^ 2 - 1)) / √(((1 + S) ^ (D - 1) - 1)⁻¹) = _
    rw [hpow2, Real.sqrt_inv, div_inv_eq_mul, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hint_le := phase2_avg_errProb_le hK1 hD hvff hv₁_pos hp₁_eq
    (fun m ↦ skLmmseRescaledEstimate P vff (D - 1) m)
    (fun m ↦ measurable_skLmmseRescaledEstimate P vff (D - 1) m)
    (fun m ↦ skLmmse_rescaled_estimate_law (by omega : 1 ≤ D - 1) hP hvff m)
    (fun m ↦ powerBlastDecodedIntIndex K D P vff m)
    (fun m ↦ powerBlastDecodedIntIndex_ne_iff hD hP hvff m)
  exact (blockErrorProb_le_intIndex_errProb _ vff _
    (powerBlastCode_decode_of_intIndex_eq hD P vff)).trans hint_le

/-- Canonical rate-`3/9` (`K = 3`, `D = 9`, `P = 1`, `vff = 1`) instantiation of the
LMMSE-initialized PowerBlast protocol. -/
noncomputable def canonicalPowerBlastCode : CausalNoiselessFeedbackCode 3 9 :=
  powerBlastCode 3 9 1 1

/-- `canonicalPowerBlastCode` satisfies the `9`-round unit-power sum constraint. -/
theorem canonicalPowerBlastCode_satisfiesSumPowerConstraint :
    canonicalPowerBlastCode.satisfiesSumPowerConstraint 1 1 := by
  rw [show canonicalPowerBlastCode = powerBlastCode 3 9 1 1 from rfl]
  exact powerBlastCode_satisfiesSumPowerConstraint (by decide) (by decide) one_pos one_pos

end Papers.arxiv_2403_10751
