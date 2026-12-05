module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, H. Vincent Poor,
   "PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
   arXiv:2401.13202, https://arxiv.org/abs/2401.13202. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor,
"PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
arXiv:2401.13202 (v1), https://arxiv.org/abs/2401.13202.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2401.13202/README.md.
-/

public import Papers.arxiv_2401_13202.Formulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.McDiarmid.Basic

/-!
# The $\alpha$-Virtual Sample Algorithm, PAC Sample-Complexity Guarantee, and Hyperparameter Rule

Formalization of the $\alpha$-virtual sample decoding metric, its distribution-free PAC
sample-complexity guarantee for achieving an LM rate within $\epsilon$ of channel mutual
information, the hyperparameter optimization rule of thumb, and the concrete evaluation discrete
memoryless channel from Sections III, IV-A, and Appendix B of Jiakun Liu, Wenyi Zhang, and
H. Vincent Poor, *PAC Learnability for Reliable Communication over Discrete Memoryless Channels*
(`arXiv:2401.13202v1`).

Specifically, this module develops:
- The $\alpha$-virtual sample decoding metric `virtualSampleMetric α s` assigning weight
  $N(x, y \mid s) + n^\alpha$ to each channel input-output pair $(x, y)$, together with its
  decoding-metric validity, strict positivity for $n > 0$, and marginal summation identities.
- The PAC learnability guarantee
  `one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric` showing that for
  $1 / 2 < \alpha < 1$, $\epsilon > 0$, $0 < \delta < 1$, any input distribution $p$, any discrete
  memoryless channel $w$, and any sample size $n$ satisfying the approximate-correctness and
  probable-correctness sample-complexity bounds, an i.i.d. training sample $S \sim (p \times w)^n$
  yields $I(p, w) - \epsilon < I_{\mathrm{LM}}(p, w, K)$ with probability strictly greater than
  $1 - \delta$.
- The log-scale sample-complexity parameters `vsaZeta` ($\zeta$), `vsaEta` ($\eta$), the sample
  threshold `vsaSampleThreshold` ($\nu_\alpha = \max(e^{\zeta / (1 - \alpha)},
  e^{\eta / (2 \alpha - 1)})$), and the optimal smoothing exponent
  `vsaOptimalAlpha` ($\alpha^* = (\zeta + \eta) / (2 \zeta + \eta)$) minimizing $\nu_\alpha$ over
  $\alpha \in (1 / 2, 1)$ when $\zeta, \eta > 0$.
- The concrete binary-input ternary-output evaluation model (`evalInputPMF` and `evalChannel`)
  with transition matrix $[0.86, 0.1, 0.04;\, 0.04, 0.1, 0.86]$ and its non-vacuous PAC
  instantiation at $\epsilon = 0.05$ and $\delta = 0.1$.

## Main declarations

- `Papers.«arxiv-2401.13202».virtualSampleMetric`,
  `Papers.«arxiv-2401.13202».virtualSampleMetric_def`,
  `Papers.«arxiv-2401.13202».virtualSampleMetric_apply`,
  `Papers.«arxiv-2401.13202».virtualSampleMetric_eq_of_occurrenceNumber_eq`,
  `Papers.«arxiv-2401.13202».isDecodingMetric_virtualSampleMetric`,
  `Papers.«arxiv-2401.13202».virtualSampleMetric_pos`,
  `Papers.«arxiv-2401.13202».sum_fst_virtualSampleMetric`,
  `Papers.«arxiv-2401.13202».sum_snd_virtualSampleMetric`.
- `Papers.«arxiv-2401.13202».one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`.
- `Papers.«arxiv-2401.13202».vsaZeta`, `Papers.«arxiv-2401.13202».vsaEta`,
  `Papers.«arxiv-2401.13202».vsaSampleThreshold`, `Papers.«arxiv-2401.13202».vsaOptimalAlpha`,
  `Papers.«arxiv-2401.13202».one_half_lt_vsaOptimalAlpha`,
  `Papers.«arxiv-2401.13202».vsaOptimalAlpha_lt_one`,
  `Papers.«arxiv-2401.13202».exp_div_one_sub_vsaOptimalAlpha_eq`,
  `Papers.«arxiv-2401.13202».vsaSampleThreshold_vsaOptimalAlpha`,
  `Papers.«arxiv-2401.13202».vsaSampleThreshold_vsaOptimalAlpha_le`,
  `Papers.«arxiv-2401.13202».one_sub_lt_prob_virtualSampleMetric_of_vsaSampleThreshold_le`.
- `Papers.«arxiv-2401.13202».evalInputPMF`, `Papers.«arxiv-2401.13202».evalChannel`,
  `Papers.«arxiv-2401.13202».vsaZeta_eval_pos`, `Papers.«arxiv-2401.13202».vsaEta_eval_pos`,
  `Papers.«arxiv-2401.13202».eval_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`.

## Source correspondence

In `arXiv:2401.13202v1`:
- `sections/results.tex` (`\label{def:results.vsa}`):
  `virtualSampleMetric`, `virtualSampleMetric_def`, `virtualSampleMetric_apply`,
  `virtualSampleMetric_eq_of_occurrenceNumber_eq`,
  `isDecodingMetric_virtualSampleMetric`, `virtualSampleMetric_pos`,
  `sum_fst_virtualSampleMetric`, `sum_snd_virtualSampleMetric`.
- `sections/results.tex` (`\label{thm:results.vsa}`, `\label{e:results.scac}`,
  `\label{e:results.scpc}`, `\label{e:results.phlmr}`) and
  `subsections/theoremproofs-vsa.tex` (`\label{u:theoremproofs.vsa}`,
  `\label{e:theoremproofs.vsa.cllmr}`, `\label{e:theoremproofs.vsa.unionbound}`,
  `\label{e:theoremproofs.vsa.pfxy}`, `\label{e:theoremproofs.vsa.meanu}`,
  `\label{e:theoremproofs.vsa.meansum}`):
  `one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`.
- `subsections/evaluations-vsa.tex` (`\label{u:evaluations.vsa}`,
  `\label{e:evaluations.vsa.transfunc}`):
  `vsaZeta`, `vsaZeta_def`, `vsaEta`, `vsaEta_def`, `vsaSampleThreshold`,
  `vsaSampleThreshold_def`, `vsaOptimalAlpha`, `vsaOptimalAlpha_def`,
  `one_half_lt_vsaOptimalAlpha`, `vsaOptimalAlpha_lt_one`, `vsaOptimalAlpha_mem_Ioo`,
  `exp_div_one_sub_vsaOptimalAlpha_eq`, `vsaSampleThreshold_vsaOptimalAlpha`,
  `vsaSampleThreshold_vsaOptimalAlpha_le`,
  `one_sub_lt_prob_virtualSampleMetric_of_vsaSampleThreshold_le`,
  `evalInputPMF`, `evalInputPMF_def`, `evalInputPMF_apply`, `toReal_evalInputPMF_apply`,
  `evalChannel`, `evalChannel_def`, `toReal_evalChannel_zero_zero`,
  `toReal_evalChannel_zero_one`, `toReal_evalChannel_zero_two`,
  `toReal_evalChannel_one_zero`, `toReal_evalChannel_one_one`,
  `toReal_evalChannel_one_two`, `vsaZeta_eval_pos`, `vsaEta_eval_pos`,
  `eval_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13202

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### The $\alpha$-virtual sample decoding metric (`def:results.vsa`) -/

section VirtualSampleMetric

variable {X Y : Type*} {n : ℕ}

/-- Decoding metric $k(x, y) = N(x, y \mid s) + n^\alpha$ returned by the $\alpha$-virtual sample
algorithm on a training sequence `s : Fin n → X × Y` of length `n` with smoothing exponent
`α : ℝ`. -/
def virtualSampleMetric [DecidableEq X] [DecidableEq Y] (α : ℝ) (s : Fin n → X × Y) :
    X × Y → ℝ :=
  fun z ↦ (occurrenceNumber z s : ℝ) + (n : ℝ) ^ α

/-- Definitional unfolding of `virtualSampleMetric`. -/
lemma virtualSampleMetric_def [DecidableEq X] [DecidableEq Y] (α : ℝ) (s : Fin n → X × Y) :
    virtualSampleMetric α s = fun z ↦ (occurrenceNumber z s : ℝ) + (n : ℝ) ^ α := rfl

/-- Pointwise evaluation of `virtualSampleMetric α s` at `z : X × Y`. -/
@[simp, grind =]
theorem virtualSampleMetric_apply [DecidableEq X] [DecidableEq Y] (α : ℝ) (s : Fin n → X × Y)
    (z : X × Y) :
    virtualSampleMetric α s z = (occurrenceNumber z s : ℝ) + (n : ℝ) ^ α := rfl

/-- `virtualSampleMetric α` depends on the training sample only through its pair occurrence counts
`occurrenceNumber z s`. -/
theorem virtualSampleMetric_eq_of_occurrenceNumber_eq [DecidableEq X] [DecidableEq Y] (α : ℝ)
    {s₁ s₂ : Fin n → X × Y}
    (h : ∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) :
    virtualSampleMetric α s₁ = virtualSampleMetric α s₂ := by
  ext z
  simp only [virtualSampleMetric_apply, h z]

/-- The $\alpha$-virtual sample metric `virtualSampleMetric α s` is a valid non-negative decoding
metric for every sample length `n : ℕ` and exponent `α : ℝ`. -/
theorem isDecodingMetric_virtualSampleMetric [DecidableEq X] [DecidableEq Y] (α : ℝ)
    (s : Fin n → X × Y) :
    IsDecodingMetric (virtualSampleMetric α s) :=
  fun _ _ ↦ add_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) α)

/-- When the training sample has positive length `0 < n`, `virtualSampleMetric α s z` is strictly
positive at every pair `z : X × Y`. -/
theorem virtualSampleMetric_pos [DecidableEq X] [DecidableEq Y] (hn : 0 < n) (α : ℝ)
    (s : Fin n → X × Y) (z : X × Y) :
    0 < virtualSampleMetric α s z :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α)

/-- Summing `virtualSampleMetric α s (x', y)` over all input symbols `x' : X` yields the marginal
output occurrence count `occurrenceNumber y (fun i ↦ (s i).2)` plus `|X| * n ^ α`. -/
theorem sum_fst_virtualSampleMetric [Fintype X] [DecidableEq X] [DecidableEq Y] (α : ℝ)
    (s : Fin n → X × Y) (y : Y) :
    ∑ x' : X, virtualSampleMetric α s (x', y) =
      (occurrenceNumber y (fun i ↦ (s i).2) : ℝ) + (Fintype.card X : ℝ) * (n : ℝ) ^ α := by
  simp only [virtualSampleMetric_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum, sum_occurrenceNumber_snd]

/-- Summing `virtualSampleMetric α s (x, y')` over all output symbols `y' : Y` yields the marginal
input occurrence count `occurrenceNumber x (fun i ↦ (s i).1)` plus `|Y| * n ^ α`. -/
theorem sum_snd_virtualSampleMetric [DecidableEq X] [Fintype Y] [DecidableEq Y] (α : ℝ)
    (s : Fin n → X × Y) (x : X) :
    ∑ y' : Y, virtualSampleMetric α s (x, y') =
      (occurrenceNumber x (fun i ↦ (s i).1) : ℝ) + (Fintype.card Y : ℝ) * (n : ℝ) ^ α := by
  simp only [virtualSampleMetric_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum, sum_occurrenceNumber_fst]

end VirtualSampleMetric

/-! ### PAC sample-complexity theorem for the virtual sample algorithm (`thm:results.vsa`) -/

section VirtualSamplePACGuarantee

variable {X Y : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma toMeasure_pmf_pi_eq_measure_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  rw [(PMF.pi p).toMeasure_eq_iff_eq_toPMF (Measure.pi fun i ↦ (p i).toMeasure)]
  ext s
  rw [Measure.toPMF_apply, PMF.pi_apply]
  have hsing : ({s} : Set (∀ i, α i)) = Set.univ.pi fun i ↦ {s i} := by
    ext s'
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    ((p i).toMeasure_apply_singleton (s i) (measurableSet_singleton (s i))).symm

private lemma toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) (E : Set (∀ i, α i)) :
    ((PMF.pi p).toOuterMeasure E).toReal =
      (Measure.pi fun i ↦ (p i).toMeasure).real E := by
  rw [← (PMF.pi p).toMeasure_apply_eq_toOuterMeasure E, toMeasure_pmf_pi_eq_measure_pi p,
    measureReal_def]

/-- Single-coordinate expectation of the Hoeffding observable
`u z = (if z.2 = y then ζ else 0) - (if z = (x, y) then η else 0)` under
`(channelJointPMF p w).toMeasure`. -/
private lemma integral_channelJointPMF_vsaObservable [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    (p : PMF X) (w : DiscreteChannel X Y) (x : X) (y : Y) (ζ η : ℝ)
    (hζ : ζ = (p x).toReal * (w x y).toReal) :
    (∫ z : X × Y,
        ((if z.2 = y then ζ else 0) - (if z = (x, y) then η else 0))
        ∂(channelJointPMF p w).toMeasure) =
      ζ * (channelOutputPMF p w y).toReal - ζ * η := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ x' : X,
        (∑ y' : Y, (channelJointPMF p w (x', y')).toReal * (if y' = y then ζ else 0)) =
          ((p x').toReal * (w x' y).toReal) * ζ := fun x' ↦ by
      rw [Finset.sum_eq_single y]
      · simp [channelJointPMF_apply, ENNReal.toReal_mul]
      · intro y' _ hy'; simp [hy']
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    simp_rw [hrow, ← Finset.sum_mul, ← toReal_channelOutputPMF_apply, mul_comm]
  · rw [Finset.sum_eq_single (x, y)]
    · simp [channelJointPMF_apply, ENNReal.toReal_mul, ← hζ]
    · intro z _ hz; simp [hz]
    · intro hxy; exact False.elim (hxy (Finset.mem_univ (x, y)))

/-- Product-measure expectation of the $n$-sample Hoeffding sum observable for a fixed pair
`(x, y)` under `Measure.pi (fun _ : Fin n ↦ (channelJointPMF p w).toMeasure)`. -/
private lemma integral_pi_channelJointPMF_vsaObservable [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ} (x : X) (y : Y) (ζ η : ℝ)
    (hζ : ζ = (p x).toReal * (w x y).toReal) :
    (∫ s : Fin n → X × Y,
        (∑ i : Fin n, ((if (s i).2 = y then ζ else 0) - (if s i = (x, y) then η else 0)))
        ∂Measure.pi (fun _ : Fin n ↦ (channelJointPMF p w).toMeasure)) =
      (n : ℝ) * (ζ * (channelOutputPMF p w y).toReal - ζ * η) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let u : X × Y → ℝ := fun z ↦ (if z.2 = y then ζ else 0) - (if z = (x, y) then η else 0)
  set μ : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ (channelJointPMF p w).toMeasure
  change (∫ s : Fin n → X × Y, (∑ i : Fin n, u (s i)) ∂μ) = _
  have hsum :
      (∫ s : Fin n → X × Y, (∑ i : Fin n, u (s i)) ∂μ) =
        ∑ i : Fin n, ∫ s : Fin n → X × Y, u (s i) ∂μ := by
    simp_rw [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  have hcoord : ∀ i : Fin n,
      (∫ s : Fin n → X × Y, u (s i) ∂μ) =
        ζ * (channelOutputPMF p w y).toReal - ζ * η := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (channelJointPMF p w).toMeasure) i
    have hcomp :
        (∫ s : Fin n → X × Y, u (s i) ∂μ) =
          ∫ z : X × Y, u z ∂(channelJointPMF p w).toMeasure := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    exact hcomp.trans (integral_channelJointPMF_vsaObservable p w x y ζ η hζ)
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Per-pair Hoeffding tail bound: under the sample-complexity hypotheses `hscac` and `hscpc`
with `0 < n`, for every pair `(x, y)` with `0 < (p x).toReal * (w x y).toReal`, the probability
that `(x, y)` violates the high-LM-rate condition is strictly less than
`δ / (|X| * |Y|)`. -/
private lemma measureReal_vsaBadEvent_lt [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    {α ε δ : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) (hε : 0 < ε) (hδ₁ : 0 < δ)
    (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ} (hn : 0 < n)
    (hscac : (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2)) ^
      (1 / (1 - α)) ≤ (n : ℝ))
    (hscpc : ((1 / 2 : ℝ) * Real.log
      (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ)) ^
      (1 / (2 * α - 1)) ≤ (n : ℝ))
    (hlog_pos : 0 < Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ))
    {x : X} {y : Y} (hxy : 0 < (p x).toReal * (w x y).toReal) :
    (Measure.pi fun _ : Fin n ↦ (channelJointPMF p w).toMeasure).real
      {s : Fin n → X × Y |
        (2 : ℝ) ^ (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)) *
          (channelOutputPMF p w y).toReal * virtualSampleMetric α s (x, y) ≤
          (p x).toReal * (w x y).toReal * ∑ x' : X, virtualSampleMetric α s (x', y)} <
      δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have _ : Nonempty X := ⟨x⟩
  have _ : Nonempty Y := ⟨y⟩
  have hcardX_pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardY_pos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set qy : ℝ := (channelOutputPMF p w y).toReal
  set ζ : ℝ := (p x).toReal * (w x y).toReal
  set c : ℝ := ε / ((Fintype.card Y : ℝ) * qy)
  set η : ℝ := (2 : ℝ) ^ c * qy
  have hζ_pos : 0 < ζ := hxy
  have hζ_le_qy : ζ ≤ qy := by
    dsimp [qy, ζ]
    rw [toReal_channelOutputPMF_apply]
    exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (w x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hqy_pos : 0 < qy := hζ_pos.trans_le hζ_le_qy
  have hc_pos : 0 < c := div_pos hε (mul_pos hcardY_pos hqy_pos)
  have hone_lt_pow : 1 < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc_pos
  have hqy_lt_η : qy < η := by
    dsimp [η]
    exact lt_mul_of_one_lt_left hqy_pos hone_lt_pow
  have hζ_lt_η : ζ < η := hζ_le_qy.trans_lt hqy_lt_η
  have hη_pos : 0 < η := hqy_pos.trans hqy_lt_η
  let u : X × Y → ℝ := fun z ↦ (if z.2 = y then ζ else 0) - (if z = (x, y) then η else 0)
  let f : (Fin n → X × Y) → ℝ := fun s ↦ ∑ i : Fin n, u (s i)
  have hu_bounds : ∀ z : X × Y, ζ - η ≤ u z ∧ u z ≤ ζ := fun z ↦ by
    dsimp [u]
    by_cases hz : z = (x, y)
    · subst hz; simp [hη_pos.le]
    · by_cases hy : z.2 = y
      · simp [hz, hy, hη_pos.le]
      · simp only [hz, hy, ↓reduceIte, sub_zero]; exact ⟨by linarith, hζ_pos.le⟩
  have hu_osc : ∀ z z' : X × Y, |u z - u z'| ≤ η := fun z z' ↦ by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(hu_bounds z).2, (hu_bounds z').1],
      by linarith [(hu_bounds z).1, (hu_bounds z').2]⟩
  have hbd : ∀ (i : Fin n) (s s' : Fin n → X × Y),
      (∀ j, j ≠ i → s j = s' j) → |f s - f s'| ≤ η := fun i s s' hss' ↦ by
    dsimp [f]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · exact hu_osc (s i) (s' i)
    · intro j _ hji; rw [hss' j hji, sub_self]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_eq : ∀ s : Fin n → X × Y,
      f s = ζ * (occurrenceNumber y (fun i ↦ (s i).2) : ℝ) -
        η * (occurrenceNumber (x, y) s : ℝ) := fun s ↦ by
    dsimp [f, u]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [occurrenceNumber_eq_sum_ite, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    · rw [occurrenceNumber_eq_sum_ite, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
  set μ : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ (channelJointPMF p w).toMeasure
  have hInt : (∫ s, f s ∂μ) = (n : ℝ) * (ζ * qy - ζ * η) :=
    integral_pi_channelJointPMF_vsaObservable p w x y ζ η rfl
  set t : ℝ := (n : ℝ) ^ α * (η - ζ * (Fintype.card X : ℝ)) - ∫ s, f s ∂μ
  have hset_eq :
      {s : Fin n → X × Y |
        η * virtualSampleMetric α s (x, y) ≤
          ζ * ∑ x' : X, virtualSampleMetric α s (x', y)} =
      {s : Fin n → X × Y | t ≤ f s - ∫ s', f s' ∂μ} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sum_fst_virtualSampleMetric,
      virtualSampleMetric_apply, hf_eq s]
    dsimp [t]
    constructor <;> intro h <;> linarith
  -- Prove `(n : ℝ) ^ α * η < t` (`e:theoremproofs.vsa.meansum`).
  have hexp_ineq : ε * Real.log 2 / (Fintype.card Y : ℝ) < η - qy := by
    have hlog2_c_ne : c * Real.log 2 ≠ 0 := mul_ne_zero hc_pos.ne' log_two_pos.ne'
    have h1 : c * Real.log 2 + 1 < (2 : ℝ) ^ c := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) c]
      exact Real.add_one_lt_exp hlog2_c_ne
    have h2 : c * Real.log 2 * qy < ((2 : ℝ) ^ c - 1) * qy :=
      mul_lt_mul_of_pos_right (by linarith) hqy_pos
    have h3 : c * Real.log 2 * qy = ε * Real.log 2 / (Fintype.card Y : ℝ) := by
      dsimp [c]
      have := hcardY_pos.ne'
      have := hqy_pos.ne'
      field_simp
    have h4 : ((2 : ℝ) ^ c - 1) * qy = η - qy := by dsimp [η]; ring
    linarith
  have h1_sub_α_pos : 0 < 1 - α := by linarith
  have hscac_rpow :
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2) ≤ (n : ℝ) ^ (1 - α) := by
    have hbase_nn : 0 ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2) :=
      div_nonneg (mul_nonneg hcardX_pos.le hcardY_pos.le) (mul_pos hε log_two_pos).le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hscac h1_sub_α_pos.le
    rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1_sub_α_pos.ne', Real.rpow_one] at hpow
  have hn_split : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hcardX_nα :
      (n : ℝ) ^ α * (Fintype.card X : ℝ) ≤
        (n : ℝ) * (ε * Real.log 2 / (Fintype.card Y : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hscac_rpow (Real.rpow_nonneg hn_pos.le α)
    rw [hn_split] at hmul
    have hpos_denom : 0 < ε * Real.log 2 := mul_pos hε log_two_pos
    have hmul2 := mul_le_mul_of_nonneg_right hmul (div_nonneg hpos_denom.le hcardY_pos.le)
    have hsimp :
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2)) * (n : ℝ) ^ α *
          (ε * Real.log 2 / (Fintype.card Y : ℝ)) =
        (n : ℝ) ^ α * (Fintype.card X : ℝ) := by
      have := hpos_denom.ne'
      have := hcardY_pos.ne'
      field_simp
    linarith
  have hn_lt : (n : ℝ) ^ α * (Fintype.card X : ℝ) < (n : ℝ) * (η - qy) :=
    hcardX_nα.trans_lt (mul_lt_mul_of_pos_left hexp_ineq hn_pos)
  have hmeansum : (n : ℝ) ^ α * η < t := by
    have hmul_ζ := mul_lt_mul_of_pos_left hn_lt hζ_pos
    dsimp [t]
    rw [hInt]
    linarith
  have hnα_η_pos : 0 < (n : ℝ) ^ α * η := mul_pos (Real.rpow_pos_of_pos hn_pos α) hη_pos
  have ht_pos : 0 < t := hnα_η_pos.trans hmeansum
  -- Apply McDiarmid / Hoeffding concentration bound.
  have hsubg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : Fin n ↦ (channelJointPMF p w).toMeasure) f hf_meas (fun _ : Fin n ↦ η) hbd
  have htail := hsubg.measure_ge_le ht_pos.le
  rw [← hset_eq] at htail
  have hvar_eq :
      -t ^ 2 / (2 * ((∑ _i : Fin n, η.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
        -2 * t ^ 2 / ((n : ℝ) * η ^ 2) := by
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (c := fun _ : Fin n ↦ η)
      (fun _ ↦ hη_pos.le), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := hn_pos.ne'
    have := hη_pos.ne'
    field_simp
  rw [hvar_eq] at htail
  have hdenom_pos : 0 < (n : ℝ) * η ^ 2 := mul_pos hn_pos (sq_pos_of_pos hη_pos)
  have hsq_lt : ((n : ℝ) ^ α * η) ^ 2 < t ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hnα_η_pos, abs_of_pos ht_pos]; exact hmeansum)
  have hexp_arg_lt :
      -2 * t ^ 2 / ((n : ℝ) * η ^ 2) < -2 * (n : ℝ) ^ (2 * α - 1) := by
    have hlt1 : -2 * t ^ 2 / ((n : ℝ) * η ^ 2) <
        -2 * ((n : ℝ) ^ α * η) ^ 2 / ((n : ℝ) * η ^ 2) :=
      div_lt_div_of_pos_right (by linarith) hdenom_pos
    have hsimp : -2 * ((n : ℝ) ^ α * η) ^ 2 / ((n : ℝ) * η ^ 2) =
        -2 * (n : ℝ) ^ (2 * α - 1) := by
      have hpow_eq : ((n : ℝ) ^ α) ^ 2 / (n : ℝ) = (n : ℝ) ^ (2 * α - 1) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one, two_mul, Real.rpow_add hn_pos, sq]
      rw [mul_pow, ← hpow_eq]
      have := hη_pos.ne'
      have := hn_pos.ne'
      field_simp
    linarith
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  have hscpc_rpow :
      (1 / 2 : ℝ) * Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ) ≤
        (n : ℝ) ^ (2 * α - 1) := by
    have hbase_nn :
        0 ≤ (1 / 2 : ℝ) * Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ) :=
      mul_nonneg (by norm_num) hlog_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hscpc h2α_pos.le
    rwa [← Real.rpow_mul hbase_nn, one_div_mul_cancel h2α_pos.ne', Real.rpow_one] at hpow
  have hexp_arg_le :
      -2 * (n : ℝ) ^ (2 * α - 1) ≤
        -Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ) := by
    linarith
  have hratio_pos : 0 < ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ :=
    div_pos (mul_pos hcardX_pos hcardY_pos) hδ₁
  have hexp_val :
      Real.exp (-Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ)) =
        δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  calc
    μ.real {s : Fin n → X × Y |
        η * virtualSampleMetric α s (x, y) ≤
          ζ * ∑ x' : X, virtualSampleMetric α s (x', y)}
      ≤ Real.exp (-2 * t ^ 2 / ((n : ℝ) * η ^ 2)) := htail
    _ < Real.exp (-2 * (n : ℝ) ^ (2 * α - 1)) := Real.exp_lt_exp.mpr hexp_arg_lt
    _ ≤ Real.exp (-Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ)) :=
        Real.exp_le_exp.mpr hexp_arg_le
    _ = δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := hexp_val

/-- **PAC sample-complexity theorem for the $\alpha$-virtual sample algorithm**: if
$1 / 2 < \alpha < 1$, $\epsilon > 0$, $0 < \delta < 1$, $p$ is an input PMF on $X$, $w$ is a
discrete memoryless channel from $X$ to $Y$, and the training sample size $n$ satisfies
$$n \ge \left(\frac{|X|\,|Y|}{\epsilon \ln 2}\right)^{1 / (1 - \alpha)} \quad\text{and}\quad
  n \ge \left(\frac{1}{2} \ln \frac{|X|\,|Y|}{\delta}\right)^{1 / (2 \alpha - 1)},$$
then under an i.i.d. training sample $S \sim (p \times w)^n$, the $\alpha$-virtual sample decoding
metric $K = \mathrm{virtualSampleMetric}\,\alpha\,S$ satisfies
$$\Pr\bigl(I(p, w) - \epsilon < I_{\mathrm{LM}}(p, w, K)\bigr) > 1 - \delta.$$ -/
theorem one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {α ε δ : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) (hε : 0 < ε)
    (hδ₁ : 0 < δ) (hδ₂ : δ < 1) (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ}
    (hscac : (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2)) ^
      (1 / (1 - α)) ≤ (n : ℝ))
    (hscpc : ((1 / 2 : ℝ) * Real.log
      (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ)) ^
      (1 / (2 * α - 1)) ≤ (n : ℝ)) :
    1 - δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y |
        channelMutualInfo p w - ε < lmRate p w (virtualSampleMetric α s)}).toReal := by
  let _ : MeasurableSpace (X × Y) := ⊤
  have _ : MeasurableSingletonClass (X × Y) := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  obtain ⟨y₀, hy₀⟩ := (w x₀).support_nonempty
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Y := ⟨y₀⟩
  have hx₀_pos : 0 < (p x₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)
  have hy₀_pos : 0 < (w x₀ y₀).toReal :=
    ENNReal.toReal_pos (((w x₀).mem_support_iff y₀).mp hy₀) ((w x₀).apply_ne_top y₀)
  have hx₀y₀_pos : 0 < (p x₀).toReal * (w x₀ y₀).toReal := mul_pos hx₀_pos hy₀_pos
  have hcardX_ge : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardY_ge : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardXY_ge : (1 : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    one_le_mul_of_one_le_of_one_le hcardX_ge hcardY_ge
  have hcardXY_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
     zero_lt_one.trans_le hcardXY_ge
  have hdiv_gt_one : 1 < ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ :=
    (one_lt_div hδ₁).mpr (hδ₂.trans_le hcardXY_ge)
  have hlog_pos : 0 < Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ) :=
    Real.log_pos hdiv_gt_one
  have hn_pos_real : 0 < (n : ℝ) :=
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hlog_pos) (1 / (2 * α - 1))).trans_le hscpc
  have hn : 0 < n := Nat.cast_pos.mp hn_pos_real
  let G : Set (Fin n → X × Y) :=
    {s : Fin n → X × Y | channelMutualInfo p w - ε < lmRate p w (virtualSampleMetric α s)}
  rw [toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi (fun _ : Fin n ↦ channelJointPMF p w) G]
  set μ : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ (channelJointPMF p w).toMeasure
  have _ : IsProbabilityMeasure μ := inferInstance
  let Z : Finset (X × Y) :=
    Finset.univ.filter fun z : X × Y ↦ 0 < (p z.1).toReal * (w z.1 z.2).toReal
  let A : X × Y → Set (Fin n → X × Y) := fun z ↦
    {s : Fin n → X × Y |
      (2 : ℝ) ^ (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w z.2).toReal)) *
        (channelOutputPMF p w z.2).toReal * virtualSampleMetric α s z ≤
        (p z.1).toReal * (w z.1 z.2).toReal * ∑ x' : X, virtualSampleMetric α s (x', z.2)}
  have hZ_ne : Z.Nonempty := ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀y₀_pos⟩⟩
  have hZ_card : (Z.card : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    have hle : Z.card ≤ Fintype.card (X × Y) := Finset.card_le_univ Z
    rw [Fintype.card_prod] at hle
    exact_mod_cast hle
  have hcompl_sub : Gᶜ ⊆ ⋃ z ∈ Z, A z := by
    intro s hs
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hs
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have hlt := channelMutualInfo_sub_lt_lmRate p w (virtualSampleMetric α s)
      (isDecodingMetric_virtualSampleMetric α s) hε fun x y hxy ↦ by
        have hmem : (x, y) ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        have hnotA := hnot (x, y) hmem
        simp only [A, Set.mem_ofPred_eq, not_le] at hnotA
        exact hnotA
    exact not_lt_of_ge hs hlt
  have hG_meas : MeasurableSet G := G.toFinite.measurableSet
  have hcompl_eq : μ.real Gᶜ = 1 - μ.real G := by
    linarith [probReal_add_probReal_compl (μ := μ) hG_meas]
  have hcompl_lt : μ.real Gᶜ < δ := by
    calc
      μ.real Gᶜ ≤ μ.real (⋃ z ∈ Z, A z) := measureReal_mono hcompl_sub (measure_ne_top μ _)
      _ ≤ ∑ z ∈ Z, μ.real (A z) := measureReal_biUnion_finset_le Z A
      _ < ∑ _z ∈ Z, δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty hZ_ne fun z hz ↦ ?_
          have hz_pos : 0 < (p z.1).toReal * (w z.1 z.2).toReal :=
            (Finset.mem_filter.mp hz).2
          exact measureReal_vsaBadEvent_lt hα₁ hα₂ hε hδ₁ p w hn hscac hscpc hlog_pos hz_pos
      _ = (Z.card : ℝ) * (δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
            (δ / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_right hZ_card (div_pos hδ₁ hcardXY_pos).le
      _ = δ := mul_div_cancel₀ δ hcardXY_pos.ne'
  linarith

end VirtualSamplePACGuarantee

/-! ### Section IV-A hyperparameter rule of thumb and concrete evaluation DMC
(`subsections/evaluations-vsa.tex`) -/

section HyperparameterRuleAndEvaluation

/-- Log-scale approximate-correctness sample-complexity parameter
$\zeta = \ln\bigl(\frac{|X|\,|Y|}{\epsilon \ln 2}\bigr)$ for the virtual sample algorithm. -/
def vsaZeta (cardX cardY : ℕ) (ε : ℝ) : ℝ :=
  Real.log (((cardX : ℝ) * (cardY : ℝ)) / (ε * Real.log 2))

/-- Definitional unfolding of `vsaZeta`. -/
lemma vsaZeta_def (cardX cardY : ℕ) (ε : ℝ) :
    vsaZeta cardX cardY ε = Real.log (((cardX : ℝ) * (cardY : ℝ)) / (ε * Real.log 2)) := rfl

/-- Log-scale probable-correctness sample-complexity parameter
$\eta = \ln\bigl(\frac{1}{2} \ln \frac{|X|\,|Y|}{\delta}\bigr)$ for the virtual sample
algorithm. -/
def vsaEta (cardX cardY : ℕ) (δ : ℝ) : ℝ :=
  Real.log ((1 / 2 : ℝ) * Real.log (((cardX : ℝ) * (cardY : ℝ)) / δ))

/-- Definitional unfolding of `vsaEta`. -/
lemma vsaEta_def (cardX cardY : ℕ) (δ : ℝ) :
    vsaEta cardX cardY δ =
      Real.log ((1 / 2 : ℝ) * Real.log (((cardX : ℝ) * (cardY : ℝ)) / δ)) := rfl

/-- Combined sample-complexity threshold
$\nu_\alpha = \max\bigl(e^{\zeta / (1 - \alpha)},\, e^{\eta / (2 \alpha - 1)}\bigr)$ for the
$\alpha$-virtual sample algorithm. -/
def vsaSampleThreshold (ζ η α : ℝ) : ℝ :=
  max (Real.exp (ζ / (1 - α))) (Real.exp (η / (2 * α - 1)))

/-- Definitional unfolding of `vsaSampleThreshold`. -/
lemma vsaSampleThreshold_def (ζ η α : ℝ) :
    vsaSampleThreshold ζ η α =
      max (Real.exp (ζ / (1 - α))) (Real.exp (η / (2 * α - 1))) := rfl

/-- Optimal smoothing hyperparameter
$\alpha^* = (\zeta + \eta) / (2 \zeta + \eta)$ balancing the two exponential sample-complexity
branches of `vsaSampleThreshold`. -/
def vsaOptimalAlpha (ζ η : ℝ) : ℝ :=
  (ζ + η) / (2 * ζ + η)

/-- Definitional unfolding of `vsaOptimalAlpha`. -/
lemma vsaOptimalAlpha_def (ζ η : ℝ) :
    vsaOptimalAlpha ζ η = (ζ + η) / (2 * ζ + η) := rfl

/-- When `0 < ζ` and `0 < η`, `1 / 2 < vsaOptimalAlpha ζ η`. -/
theorem one_half_lt_vsaOptimalAlpha {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    1 / 2 < vsaOptimalAlpha ζ η := by
  rw [vsaOptimalAlpha_def, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- When `0 < ζ` and `0 < η`, `vsaOptimalAlpha ζ η < 1`. -/
theorem vsaOptimalAlpha_lt_one {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    vsaOptimalAlpha ζ η < 1 := by
  rw [vsaOptimalAlpha_def, div_lt_iff₀ (by linarith)]
  linarith

/-- When `0 < ζ` and `0 < η`, `vsaOptimalAlpha ζ η ∈ Set.Ioo (1 / 2) 1`. -/
theorem vsaOptimalAlpha_mem_Ioo {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    vsaOptimalAlpha ζ η ∈ Set.Ioo (1 / 2) 1 :=
  ⟨one_half_lt_vsaOptimalAlpha hζ hη, vsaOptimalAlpha_lt_one hζ hη⟩

/-- At `α = vsaOptimalAlpha ζ η` (with `0 < ζ` and `0 < η`), both exponential branches of
`vsaSampleThreshold` coincide with `Real.exp (2 * ζ + η)`. -/
theorem exp_div_one_sub_vsaOptimalAlpha_eq {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    Real.exp (ζ / (1 - vsaOptimalAlpha ζ η)) =
      Real.exp (η / (2 * vsaOptimalAlpha ζ η - 1)) := by
  have hdenom : 2 * ζ + η ≠ 0 := by linarith
  have h1 : 1 - vsaOptimalAlpha ζ η = ζ / (2 * ζ + η) := by
    rw [vsaOptimalAlpha_def, ← div_self hdenom, ← sub_div]
    congr 1
    ring
  have h2 : 2 * vsaOptimalAlpha ζ η - 1 = η / (2 * ζ + η) := by
    rw [vsaOptimalAlpha_def, ← mul_div_assoc, ← div_self hdenom, ← sub_div]
    congr 1
    ring
  rw [h1, h2, div_div_eq_mul_div, mul_div_cancel_left₀ _ hζ.ne',
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hη.ne']

/-- At `α = vsaOptimalAlpha ζ η` (with `0 < ζ` and `0 < η`), the sample-complexity threshold
evaluates to `Real.exp (2 * ζ + η)`. -/
theorem vsaSampleThreshold_vsaOptimalAlpha {ζ η : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    vsaSampleThreshold ζ η (vsaOptimalAlpha ζ η) = Real.exp (2 * ζ + η) := by
  have hdenom : 2 * ζ + η ≠ 0 := by linarith
  have h1 : 1 - vsaOptimalAlpha ζ η = ζ / (2 * ζ + η) := by
    rw [vsaOptimalAlpha_def, ← div_self hdenom, ← sub_div]
    congr 1
    ring
  rw [vsaSampleThreshold_def, ← exp_div_one_sub_vsaOptimalAlpha_eq hζ hη, max_self, h1,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hζ.ne']

/-- **Optimality of `vsaOptimalAlpha`**: when `0 < ζ` and `0 < η`, `vsaOptimalAlpha ζ η` minimizes
`vsaSampleThreshold ζ η α` over all `α ∈ Set.Ioo (1 / 2) 1`. -/
theorem vsaSampleThreshold_vsaOptimalAlpha_le {ζ η α : ℝ} (hζ : 0 < ζ) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (1 / 2) 1) :
    vsaSampleThreshold ζ η (vsaOptimalAlpha ζ η) ≤ vsaSampleThreshold ζ η α := by
  rcases hα with ⟨hα₁, hα₂⟩
  have hopt := vsaOptimalAlpha_mem_Ioo hζ hη
  rcases le_total (vsaOptimalAlpha ζ η) α with hle | hge
  · have h1 : ζ / (1 - vsaOptimalAlpha ζ η) ≤ ζ / (1 - α) :=
      div_le_div_of_nonneg_left hζ.le (by linarith) (by linarith)
    rw [vsaSampleThreshold_def, ← exp_div_one_sub_vsaOptimalAlpha_eq hζ hη, max_self,
      vsaSampleThreshold_def]
    exact (Real.exp_le_exp.mpr h1).trans (le_max_left _ _)
  · have h2 : η / (2 * vsaOptimalAlpha ζ η - 1) ≤ η / (2 * α - 1) :=
      div_le_div_of_nonneg_left hη.le (by linarith) (by linarith)
    rw [vsaSampleThreshold_def, exp_div_one_sub_vsaOptimalAlpha_eq hζ hη, max_self,
      vsaSampleThreshold_def]
    exact (Real.exp_le_exp.mpr h2).trans (le_max_right _ _)

/-- Reformulation of the PAC guarantee in terms of `vsaSampleThreshold`, `vsaZeta`, and `vsaEta`:
whenever `1 / 2 < α < 1`, `0 < ε`, `0 < δ < 1`, and
`vsaSampleThreshold (vsaZeta |X| |Y| ε) (vsaEta |X| |Y| δ) α ≤ n`, the $\alpha$-virtual sample
algorithm achieves `channelMutualInfo p w - ε < lmRate p w (virtualSampleMetric α S)` with
probability strictly greater than `1 - δ`. -/
theorem one_sub_lt_prob_virtualSampleMetric_of_vsaSampleThreshold_le
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {α ε δ : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) (hε : 0 < ε)
    (hδ₁ : 0 < δ) (hδ₂ : δ < 1) (p : PMF X) (w : DiscreteChannel X Y) {n : ℕ}
    (hn : vsaSampleThreshold (vsaZeta (Fintype.card X) (Fintype.card Y) ε)
      (vsaEta (Fintype.card X) (Fintype.card Y) δ) α ≤ (n : ℝ)) :
    1 - δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      {s : Fin n → X × Y |
        channelMutualInfo p w - ε < lmRate p w (virtualSampleMetric α s)}).toReal := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  obtain ⟨y₀, _⟩ := (w x₀).support_nonempty
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Y := ⟨y₀⟩
  have hcardX_ge : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardY_ge : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardXY_ge : (1 : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    one_le_mul_of_one_le_of_one_le hcardX_ge hcardY_ge
  have hcardXY_pos : 0 < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    zero_lt_one.trans_le hcardXY_ge
  have hbase1_pos :
      0 < ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (ε * Real.log 2) :=
    div_pos hcardXY_pos (mul_pos hε log_two_pos)
  have hbase2_pos :
      0 < (1 / 2 : ℝ) * Real.log (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / δ) :=
    mul_pos (by norm_num) (Real.log_pos ((one_lt_div hδ₁).mpr (hδ₂.trans_le hcardXY_ge)))
  rw [vsaSampleThreshold_def, max_le_iff] at hn
  refine one_sub_lt_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric
    hα₁ hα₂ hε hδ₁ hδ₂ p w ?_ ?_
  · rw [Real.rpow_def_of_pos hbase1_pos, ← vsaZeta_def, mul_one_div]
    exact hn.1
  · rw [Real.rpow_def_of_pos hbase2_pos, ← vsaEta_def, mul_one_div]
    exact hn.2

/-- Uniform binary input distribution $p(0) = p(1) = 1 / 2$ on `Fin 2` used in the Section IV-A
numerical evaluation. -/
def evalInputPMF : PMF (Fin 2) :=
  PMF.uniformFintype (Fin 2)

/-- Definitional unfolding of `evalInputPMF`. -/
lemma evalInputPMF_def : evalInputPMF = PMF.uniformFintype (Fin 2) := rfl

/-- Pointwise evaluation of `evalInputPMF` in `ℝ≥0∞`: `evalInputPMF x = 1 / 2`. -/
@[simp, grind =]
theorem evalInputPMF_apply (x : Fin 2) : evalInputPMF x = 1 / 2 := by
  rw [evalInputPMF_def, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    inv_eq_one_div]

/-- Real-valued pointwise evaluation of `evalInputPMF`: `(evalInputPMF x).toReal = 1 / 2`. -/
@[grind =]
theorem toReal_evalInputPMF_apply (x : Fin 2) : (evalInputPMF x).toReal = 1 / 2 := by
  rw [evalInputPMF_apply, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Concrete binary-input ternary-output discrete memoryless channel from Section IV-A with
transition probability matrix
$$\begin{bmatrix} w(0 \mid 0) & w(1 \mid 0) & w(2 \mid 0) \\
w(0 \mid 1) & w(1 \mid 1) & w(2 \mid 1) \end{bmatrix} =
\begin{bmatrix} 0.86 & 0.10 & 0.04 \\ 0.04 & 0.10 & 0.86 \end{bmatrix}.$$ -/
def evalChannel : DiscreteChannel (Fin 2) (Fin 3) :=
  fun x ↦
    if x = 0 then
      PMF.ofFintype
        (fun y : Fin 3 ↦
          if y = 0 then ((86 / 100 : ℝ≥0) : ℝ≥0∞)
          else if y = 1 then ((10 / 100 : ℝ≥0) : ℝ≥0∞)
          else ((4 / 100 : ℝ≥0) : ℝ≥0∞))
        (by
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          rw [Fin.sum_univ_three]
          simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, h20, h21]
          norm_cast
          norm_num)
    else
      PMF.ofFintype
        (fun y : Fin 3 ↦
          if y = 0 then ((4 / 100 : ℝ≥0) : ℝ≥0∞)
          else if y = 1 then ((10 / 100 : ℝ≥0) : ℝ≥0∞)
          else ((86 / 100 : ℝ≥0) : ℝ≥0∞))
        (by
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          rw [Fin.sum_univ_three]
          simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, h20, h21]
          norm_cast
          norm_num)

/-- Definitional unfolding of `evalChannel`. -/
lemma evalChannel_def :
    evalChannel = fun x ↦
      if x = 0 then
        PMF.ofFintype
          (fun y : Fin 3 ↦
            if y = 0 then ((86 / 100 : ℝ≥0) : ℝ≥0∞)
            else if y = 1 then ((10 / 100 : ℝ≥0) : ℝ≥0∞)
            else ((4 / 100 : ℝ≥0) : ℝ≥0∞))
          (by
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            rw [Fin.sum_univ_three]
            simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, h20, h21]
            norm_cast
            norm_num)
      else
        PMF.ofFintype
          (fun y : Fin 3 ↦
            if y = 0 then ((4 / 100 : ℝ≥0) : ℝ≥0∞)
            else if y = 1 then ((10 / 100 : ℝ≥0) : ℝ≥0∞)
            else ((86 / 100 : ℝ≥0) : ℝ≥0∞))
          (by
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            rw [Fin.sum_univ_three]
            simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, h20, h21]
            norm_cast
            norm_num) := rfl

/-- Transition probability `(evalChannel 0 0).toReal = 86 / 100`. -/
@[simp, grind =]
theorem toReal_evalChannel_zero_zero : (evalChannel 0 0).toReal = 86 / 100 := by
  rw [evalChannel_def]
  simp only [ ↓reduceIte, PMF.ofFintype_apply, ENNReal.coe_toReal]
  norm_num

/-- Transition probability `(evalChannel 0 1).toReal = 1 / 10`. -/
@[simp, grind =]
theorem toReal_evalChannel_zero_one : (evalChannel 0 1).toReal = 1 / 10 := by
  rw [evalChannel_def]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, PMF.ofFintype_apply,
    ENNReal.coe_toReal]
  norm_num

/-- Transition probability `(evalChannel 0 2).toReal = 4 / 100`. -/
@[simp, grind =]
theorem toReal_evalChannel_zero_two : (evalChannel 0 2).toReal = 4 / 100 := by
  rw [evalChannel_def]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h20, h21, PMF.ofFintype_apply, ENNReal.coe_toReal]
  norm_num

/-- Transition probability `(evalChannel 1 0).toReal = 4 / 100`. -/
@[simp, grind =]
theorem toReal_evalChannel_one_zero : (evalChannel 1 0).toReal = 4 / 100 := by
  rw [evalChannel_def]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, PMF.ofFintype_apply,
    ENNReal.coe_toReal]
  norm_num

/-- Transition probability `(evalChannel 1 1).toReal = 1 / 10`. -/
@[simp, grind =]
theorem toReal_evalChannel_one_one : (evalChannel 1 1).toReal = 1 / 10 := by
  rw [evalChannel_def]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, PMF.ofFintype_apply,
    ENNReal.coe_toReal]
  norm_num

/-- Transition probability `(evalChannel 1 2).toReal = 86 / 100`. -/
@[simp, grind =]
theorem toReal_evalChannel_one_two : (evalChannel 1 2).toReal = 86 / 100 := by
  rw [evalChannel_def]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, h20, h21,
    PMF.ofFintype_apply, ENNReal.coe_toReal]
  norm_num

/-- For the Section IV-A evaluation parameters ($|X| = 2$, $|Y| = 3$, $\epsilon = 1 / 20 = 0.05$),
the approximate-correctness log-parameter `vsaZeta 2 3 (1 / 20)` is strictly positive. -/
theorem vsaZeta_eval_pos : 0 < vsaZeta 2 3 (1 / 20) := by
  rw [vsaZeta_def]
  apply Real.log_pos
  rw [one_lt_div (mul_pos (by norm_num) log_two_pos)]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

/-- For the Section IV-A evaluation parameters ($|X| = 2$, $|Y| = 3$, $\delta = 1 / 10 = 0.1$),
the probable-correctness log-parameter `vsaEta 2 3 (1 / 10)` is strictly positive. -/
theorem vsaEta_eval_pos : 0 < vsaEta 2 3 (1 / 10) := by
  rw [vsaEta_def]
  apply Real.log_pos
  have hexp2_lt : Real.exp 2 < ((2 : ℝ) * (3 : ℝ)) / (1 / 10 : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hexp2]
    nlinarith [Real.exp_pos 1]
  have hlog_gt_two : 2 < Real.log (((2 : ℝ) * (3 : ℝ)) / (1 / 10 : ℝ)) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact hexp2_lt
  linarith

/-- **Concrete Section IV-A PAC guarantee for the evaluation DMC**: on `evalInputPMF` and
`evalChannel` with accuracy $\epsilon = 1 / 20$ ($0.05$), confidence $\delta = 1 / 10$ ($0.1$),
and the optimal smoothing exponent
`α = vsaOptimalAlpha (vsaZeta 2 3 (1 / 20)) (vsaEta 2 3 (1 / 10))`, there exists a sample threshold
`N : ℕ` (namely `⌈vsaSampleThreshold (vsaZeta 2 3 (1 / 20)) (vsaEta 2 3 (1 / 10)) α⌉₊`) such that
for every sample size `n ≥ N`, the $\alpha$-virtual sample algorithm achieves an LM rate exceeding
`channelMutualInfo evalInputPMF evalChannel - 1 / 20` with probability strictly greater than
$9 / 10$. -/
theorem eval_prob_channelMutualInfo_sub_lt_lmRate_virtualSampleMetric :
    let ζ := vsaZeta 2 3 (1 / 20)
    let η := vsaEta 2 3 (1 / 10)
    let α := vsaOptimalAlpha ζ η
    α ∈ Set.Ioo (1 / 2) 1 ∧
      ∀ ⦃n : ℕ⦄, Nat.ceil (vsaSampleThreshold ζ η α) ≤ n →
        9 / 10 < ((PMF.pi fun _ : Fin n ↦ channelJointPMF evalInputPMF evalChannel).toOuterMeasure
          {s : Fin n → Fin 2 × Fin 3 |
            channelMutualInfo evalInputPMF evalChannel - 1 / 20 <
              lmRate evalInputPMF evalChannel (virtualSampleMetric α s)}).toReal := by
  dsimp only
  have hζ : 0 < vsaZeta 2 3 (1 / 20) := vsaZeta_eval_pos
  have hη : 0 < vsaEta 2 3 (1 / 10) := vsaEta_eval_pos
  have hα := vsaOptimalAlpha_mem_Ioo hζ hη
  refine ⟨hα, fun n hn ↦ ?_⟩
  have hthresh :
      vsaSampleThreshold (vsaZeta (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) (1 / 20))
        (vsaEta (Fintype.card (Fin 2)) (Fintype.card (Fin 3)) (1 / 10))
        (vsaOptimalAlpha (vsaZeta 2 3 (1 / 20)) (vsaEta 2 3 (1 / 10))) ≤ (n : ℝ) := by
    simp only [Fintype.card_fin]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hprob := one_sub_lt_prob_virtualSampleMetric_of_vsaSampleThreshold_le
    hα.1 hα.2 (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) evalInputPMF evalChannel hthresh
  linarith

end HyperparameterRuleAndEvaluation

end Papers.arxiv_2401_13202

end
