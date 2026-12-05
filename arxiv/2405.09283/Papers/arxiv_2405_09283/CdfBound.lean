module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09283.TangentialMeanAsymptotics
public import Papers.arxiv_2405_09283.ShiftedLogNormalProduct

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Affine

/-!
# CDF Upper Bound, Asymptotic Tightness, and Left-Tail Distribution (`arXiv:2405.09283`)

This module formalizes the sum of lognormal random variables $S_N = \sum_{i=1}^N e^{X_i}$, its
signal-to-interference ratio (SIR) outage probability relation, the main cumulative distribution
function (CDF) upper bound $F_{S_N}(\gamma) \le F_{Z_N}((\gamma / N + \delta)^N, \delta)$ for
arbitrarily correlated random variables, monotonicity in the shift parameter $\delta$ and
improvement over the geometric-mean bound, unconditional asymptotic tightness as
$\delta \to \infty$, the rescaled density change of variables, and the left-tail limit as
$\gamma \to 0^+$ with rescaled lognormal parameters $(\hat{\mu}, \hat{\sigma}^2)$ from Sections
II.A–II.C of Fredrik Berggren, *Bounds and Approximations for the Distribution of a Sum of
Lognormal Random Variables* (`arXiv:2405.09283v1`).

## Main declarations

* `Papers.«arxiv-2405.09283».sumLogNormal`,
  `Papers.«arxiv-2405.09283».sumLogNormalMeasure`: sum $S_N = \sum_{i=1}^N e^{X_i}$ and its
  independent Gaussian pushforward law, with `sumLogNormal_pos`, `sumLogNormal_eq_mul_arithMean`,
  `tendsto_mul_tangentialMean_exp_atTop`, `hasLaw_sumLogNormal`, `cdf_map_sumLogNormal_of_le`,
  `cdf_sumLogNormalMeasure_of_le`, `nullSingletonClass_map_sumLogNormal`,
  `nullSingletonClass_sumLogNormalMeasure`, and `sumLogNormalMeasure_singleton_eq_zero`.
* `Papers.«arxiv-2405.09283».sir_outage_event_eq`,
  `Papers.«arxiv-2405.09283».sir_outage_prob_eq_ge`,
  `Papers.«arxiv-2405.09283».prob_sumLogNormal_gt_eq_one_sub_cdf`,
  `Papers.«arxiv-2405.09283».prob_sumLogNormal_ge_eq_one_sub_cdf`,
  `Papers.«arxiv-2405.09283».sir_outage_prob_const_eq_one_sub_cdf`,
  `Papers.«arxiv-2405.09283».sir_outage_prob_indep_eq_integral`: SIR outage probability and
  complementary CDF identities (Eqs. (3)–(4)).
* `Papers.«arxiv-2405.09283».prodShiftedLogNormal_le_pow_iff`,
  `Papers.«arxiv-2405.09283».prodShiftedLogNormal_le_of_sumLogNormal_le`,
  `Papers.«arxiv-2405.09283».cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal`,
  `Papers.«arxiv-2405.09283».cdf_sumLogNormalMeasure_le_cdf_prodShiftedLogNormalMeasure`: main CDF
  upper bound holding without any independence assumption (Eq. (14)).
* `Papers.«arxiv-2405.09283».cdf_map_prodShiftedLogNormal_antitone_delta`,
  `Papers.«arxiv-2405.09283».cdf_map_prodShiftedLogNormal_le_cdf_map_prodLogNormal`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_map_prodShiftedLogNormal_atTop`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_prodShiftedLogNormalMeasure_atTop`: monotonicity in
  $\delta$, dominance over the geometric-mean bound, and asymptotic tightness as
  $\delta \to \infty$ (Eq. (15)).
* `Papers.«arxiv-2405.09283».rescaledProdDensity`,
  `Papers.«arxiv-2405.09283».hasDerivAt_div_add_pow`,
  `Papers.«arxiv-2405.09283».intervalIntegral_prod_density_eq_rescaledProdDensity`,
  `Papers.«arxiv-2405.09283».integral_prod_density_eq_integral_rescaledProdDensity`: rescaled
  density definition and change-of-variables identities (Eqs. (16)–(17); concrete independent-law
  density representations and the unconditional $\delta \to \infty$ density limit Eq. (18) are in
  `Papers.«arxiv-2405.09283».RescaledDensityLimit`).
* `Papers.«arxiv-2405.09283».leftTailMean`, `Papers.«arxiv-2405.09283».leftTailVar`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_map_prodShiftedLogNormal_nhdsGT_zero`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_map_prodLogNormal_nhdsGT_zero`,
  `Papers.«arxiv-2405.09283».tendsto_cdf_prodLogNormal_sub_prodShiftedLogNormal_nhdsGT_zero`,
  `Papers.«arxiv-2405.09283».cdf_prodLogNormalMeasure_pow_div_eq`,
  `Papers.«arxiv-2405.09283».left_tail_q_arg_eq`,
  `Papers.«arxiv-2405.09283».hasLaw_mul_geomMean_exp`,
  `Papers.«arxiv-2405.09283».cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail`,
  `Papers.«arxiv-2405.09283».cdf_sumLogNormalMeasure_le_cdf_leftTail`,
  `Papers.«arxiv-2405.09283».cdf_prodShiftedLogNormalMeasure_ne_leftTail_of_le_pow`,
  `Papers.«arxiv-2405.09283».cdf_prodShiftedLogNormalMeasure_two_one_ne_leftTail`: left-tail
  $\gamma \to 0^+$ asymptotics, rescaled lognormal law, and Eq. (26) counterexample witnesses
  (Eqs. (24)–(28)).

## Source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`):

* Section II.A, lines 104–113 and 129 (Eqs. (2)–(4), $S_N = \sum_{i=1}^N e^{X_i}$, SIR outage
  identity, and $N \cdot \mathrm{TM}(e^{\mathbf{X}}, \delta) \to S_N$): `sumLogNormal`,
  `sumLogNormalMeasure`, `sir_outage_prob_eq_ge`, `prob_sumLogNormal_ge_eq_one_sub_cdf`,
  `sir_outage_prob_const_eq_one_sub_cdf`, `sir_outage_prob_indep_eq_integral`,
  `tendsto_mul_tangentialMean_exp_atTop`.
* Section II.B, lines 155–159 (Eq. (14), `\label{eq:ub}`, $F_{S_N}(\gamma) \le
  F_{Z_N}((\gamma/N + \delta)^N, \delta)$ for correlated and independent variables):
  `prodShiftedLogNormal_le_pow_iff`, `prodShiftedLogNormal_le_of_sumLogNormal_le`,
  `cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal`,
  `cdf_sumLogNormalMeasure_le_cdf_prodShiftedLogNormalMeasure`.
* Section II.C, lines 161–175 (monotonicity in $\delta$, geometric-mean comparison, Eq. (15)
  $\lim_{\delta \to \infty} F_{Z_N}((\gamma/N + \delta)^N, \delta) = F_{S_N}(\gamma)$, and
  Eqs. (16)–(17) `\label{eq:cdf1}`, `\label{eq:cdf2}`):
  `cdf_map_prodShiftedLogNormal_antitone_delta`,
  `cdf_map_prodShiftedLogNormal_le_cdf_map_prodLogNormal`,
  `tendsto_cdf_map_prodShiftedLogNormal_atTop`, `rescaledProdDensity`,
  `intervalIntegral_prod_density_eq_rescaledProdDensity`,
  `integral_prod_density_eq_integral_rescaledProdDensity`.
* Section II.C, lines 203–216 (Eqs. (24)–(28), `\label{eq:gmas}`, `\label{eq:gmas2}`,
  `\label{eq:log1}`, `\label{eq:log2}`): `tendsto_cdf_map_prodShiftedLogNormal_nhdsGT_zero`,
  `tendsto_cdf_map_prodLogNormal_nhdsGT_zero`,
  `tendsto_cdf_prodLogNormal_sub_prodShiftedLogNormal_nhdsGT_zero`,
  `cdf_prodLogNormalMeasure_pow_div_eq`, `leftTailMean`, `leftTailVar`, `left_tail_q_arg_eq`,
  `hasLaw_mul_geomMean_exp`, `cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail`,
  `cdf_sumLogNormalMeasure_le_cdf_leftTail`.

## Formalization notes

* Section II.C (`arXiv:2405.09283v1`, line 210, Eq. (26), `\label{eq:gmas2}`): when rewriting the
  right-hand side $1 - Q((N \ln(\gamma/N) - \bar{\mu}) / \bar{\sigma})$ of `\label{eq:gmas}` as
  $1 - Q((\ln \gamma - \ln N - \bar{\mu}/N) / (\bar{\sigma}/N))$, the displayed left-hand side is
  written $F_{Z_N}(\gamma, \delta)$ rather than $F_{Z_N}((\gamma / N + \delta)^N, \delta)$ (for
  $\delta > 0$ and $\gamma \le \delta^N$, $F_{Z_N}(\gamma, \delta) = 0$ identically by
  `cdf_prodShiftedLogNormalMeasure_of_le`, whereas the right-hand side is strictly positive; see
  `cdf_prodShiftedLogNormalMeasure_ne_leftTail_of_le_pow` and
  `cdf_prodShiftedLogNormalMeasure_two_one_ne_leftTail`). Both the exact $Q$-argument rewriting
  (`left_tail_q_arg_eq`) and the exact upper-bound relation for
  $F_{Z_N}((\gamma / N + \delta)^N, \delta)$ (`cdf_sumLogNormalMeasure_le_cdf_leftTail`) are
  formalized below.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Sum of lognormal random variables and SIR outage probability (lines 99–113, 129) -/

/-- Sum `S_N = ∑ i, Real.exp (X i)` of `n` lognormal random variables. -/
def sumLogNormal {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, Real.exp (X i ω)

/-- Defining sum formula for `sumLogNormal`. -/
theorem sumLogNormal_def {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    sumLogNormal n X ω = ∑ i : Fin n, Real.exp (X i ω) := by
  rw [sumLogNormal]

/-- Every sum `sumLogNormal n X ω` of exponentials is nonnegative. -/
theorem sumLogNormal_nonneg {Ω : Type*} (n : ℕ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ sumLogNormal n X ω := by
  rw [sumLogNormal_def]
  exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (X i ω)).le

/-- For `0 < n`, `sumLogNormal n X ω` is strictly positive everywhere. -/
theorem sumLogNormal_pos {Ω : Type*} {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 < sumLogNormal n X ω := by
  rw [sumLogNormal_def]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (X i ω)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- For `0 < n`, `sumLogNormal n X ω` equals `n` times the arithmetic mean of
`Real.exp (X i ω)`. -/
theorem sumLogNormal_eq_mul_arithMean {Ω : Type*} {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (ω : Ω) :
    sumLogNormal n X ω = (n : ℝ) * arithMean (fun i ↦ Real.exp (X i ω)) := by
  rw [sumLogNormal_def, arithMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Pointwise convergence `(n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) δ →
sumLogNormal n X ω` as `δ → ∞` for `0 < n`. -/
theorem tendsto_mul_tangentialMean_exp_atTop {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    Tendsto (fun δ : ℝ ↦ (n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) δ) atTop
      (𝓝 (sumLogNormal n X ω)) := by
  rw [sumLogNormal_eq_mul_arithMean hn]
  exact (tendsto_tangentialMean_atTop hn (fun i ↦ Real.exp (X i ω))).const_mul (n : ℝ)

private theorem measurable_sumLogNormal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (sumLogNormal n X) := by
  have heq : sumLogNormal n X = fun ω ↦ ∑ i : Fin n, Real.exp (X i ω) :=
    funext (sumLogNormal_def n X)
  rw [heq]
  fun_prop

private theorem aemeasurable_sumLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (sumLogNormal n X) P := by
  have heq : sumLogNormal n X = fun ω ↦ ∑ i : Fin n, Real.exp (X i ω) :=
    funext (sumLogNormal_def n X)
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ measurable_exp.comp_aemeasurable (hX i)

private theorem aemeasurable_prodShiftedLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (δ : ℝ) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (prodShiftedLogNormal n δ X) P := by
  have heq : prodShiftedLogNormal n δ X = fun ω ↦ ∏ i : Fin n, (δ + Real.exp (X i ω)) :=
    funext (prodShiftedLogNormal_def n δ X)
  rw [heq]
  exact Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
    ((measurable_const.add measurable_exp).comp_aemeasurable (hX i))

private theorem aemeasurable_prodLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (prodLogNormal n X) P := by
  rw [prodLogNormal_eq_prodShiftedLogNormal_zero]
  exact aemeasurable_prodShiftedLogNormal 0 hX

/-- Law of the sum `S_N = ∑ i, Real.exp (X i)` of `n` independent lognormal random variables with
log-means `m i` and log-variances `v i`. -/
def sumLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) : Measure ℝ :=
  (Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map (fun y ↦ ∑ i : Fin n, y i)

/-- Defining pushforward formula for `sumLogNormalMeasure`. -/
theorem sumLogNormalMeasure_def (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    sumLogNormalMeasure n m v =
      (Measure.pi fun i : Fin n ↦ logNormalMeasure (m i) (v i)).map
        (fun y ↦ ∑ i : Fin n, y i) := by
  rw [sumLogNormalMeasure]

/-- `sumLogNormalMeasure n m v` is a probability measure. -/
instance isProbabilityMeasure_sumLogNormalMeasure (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    IsProbabilityMeasure (sumLogNormalMeasure n m v) := by
  rw [sumLogNormalMeasure_def]
  infer_instance

/-- When `X : Fin n → Ω → ℝ` are independent Gaussian random variables with `X i ∼ N(m i, v i)`,
their exponential sum `sumLogNormal n X` has law `sumLogNormalMeasure n m v`. -/
theorem hasLaw_sumLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (sumLogNormal n X) (sumLogNormalMeasure n m v) P := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ gaussianReal (m i) (v i)) P :=
    hindep.hasLaw_pi hX
  have hexp : HasLaw (fun ω i ↦ Real.exp (X i ω))
      (Measure.pi fun i ↦ logNormalMeasure (m i) (v i)) P := by
    have hg : Measurable (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) := by fun_prop
    refine ⟨hg.comp_aemeasurable hpi.aemeasurable, ?_⟩
    have hcomp : (fun ω i ↦ Real.exp (X i ω)) =
        (fun (x : Fin n → ℝ) i ↦ Real.exp (x i)) ∘ (fun ω i ↦ X i ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hpi.aemeasurable,
      hpi.map_eq, Measure.pi_map_pi fun _ ↦ measurable_exp.aemeasurable]
    simp_rw [← logNormalMeasure_map_exp]
  have hsum : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) := by fun_prop
  refine ⟨hsum.comp_aemeasurable hexp.aemeasurable, ?_⟩
  have hcomp2 : sumLogNormal n X =
      (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) ∘ (fun ω i ↦ Real.exp (X i ω)) :=
    funext (sumLogNormal_def n X)
  rw [hcomp2, ← AEMeasurable.map_map_of_aemeasurable hsum.aemeasurable hexp.aemeasurable,
    hexp.map_eq, sumLogNormalMeasure_def]

private theorem iIndepFun_coord_gaussianPi (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
  iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

private theorem hasLaw_coord_gaussianPi (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (i : Fin n) :
    HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal (m i) (v i))
      (Measure.pi fun j ↦ gaussianReal (m j) (v j)) :=
  (measurePreserving_eval (fun j ↦ gaussianReal (m j) (v j)) i).hasLaw

private theorem hasLaw_sumLogNormal_pi (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    HasLaw (sumLogNormal n (fun i (x : Fin n → ℝ) ↦ x i)) (sumLogNormalMeasure n m v)
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
  hasLaw_sumLogNormal (iIndepFun_coord_gaussianPi n m v) (hasLaw_coord_gaussianPi n m v)

private theorem hasLaw_prodShiftedLogNormal_pi (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (δ : ℝ) :
    HasLaw (prodShiftedLogNormal n δ (fun i (x : Fin n → ℝ) ↦ x i))
      (prodShiftedLogNormalMeasure n m v δ) (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
  hasLaw_prodShiftedLogNormal (iIndepFun_coord_gaussianPi n m v) (hasLaw_coord_gaussianPi n m v)

private theorem hasLaw_prodLogNormal_pi (n : ℕ) (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    HasLaw (prodLogNormal n (fun i (x : Fin n → ℝ) ↦ x i)) (prodLogNormalMeasure n m v)
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
  hasLaw_prodLogNormal (iIndepFun_coord_gaussianPi n m v) (hasLaw_coord_gaussianPi n m v)

/-- For `0 < n` and `γ ≤ 0`, the CDF of `sumLogNormal n X` vanishes at `γ` (without requiring
independence). -/
theorem cdf_map_sumLogNormal_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ≤ 0)
    {X : Fin n → Ω → ℝ} (hX : AEMeasurable (sumLogNormal n X) P) :
    cdf (P.map (sumLogNormal n X)) γ = 0 := by
  rw [Measure.cdf_map P _ hX]
  have hempty : sumLogNormal n X ⁻¹' Iic γ = ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hγ.trans_lt (sumLogNormal_pos hn X ω)
  rw [hempty, measureReal_empty]

/-- For `0 < n` and `γ ≤ 0`, `cdf (sumLogNormalMeasure n m v) γ = 0`. -/
theorem cdf_sumLogNormalMeasure_of_le {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (v : Fin n → ℝ≥0)
    {γ : ℝ} (hγ : γ ≤ 0) :
    cdf (sumLogNormalMeasure n m v) γ = 0 := by
  have hlaw := hasLaw_sumLogNormal_pi n m v
  rw [← hlaw.map_eq]
  exact cdf_map_sumLogNormal_of_le _ hn hγ hlaw.aemeasurable

private theorem isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem map_measureReal_apply_of_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {f : Ω → α} (hf : AEMeasurable f P)
    {s : Set α} (hs : MeasurableSet s) :
    (P.map f).real s = P.real (f ⁻¹' s) := by
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hf hs]

private theorem nullSingletonClass_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (logNormalMeasure m v) := by
  have hG : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  constructor
  intro y
  rw [logNormalMeasure_map_exp, Measure.map_apply measurable_exp (measurableSet_singleton y)]
  exact (subsingleton_singleton.preimage Real.exp_injective).measure_zero _

private theorem nullSingletonClass_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : IndepFun U V P)
    [NullSingletonClass (P.map U)] :
    NullSingletonClass (P.map (fun ω ↦ U ω + V ω)) := by
  have hprobU : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_of_aemeasurable hU
  have hprobV : IsProbabilityMeasure (P.map V) := isProbabilityMeasure_map_of_aemeasurable hV
  have hprod : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU hV).mp hind
  constructor
  intro c
  have hadd : (fun ω ↦ U ω + V ω) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (U ω, V ω)) := rfl
  have hmeas_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_add
  rw [hadd, ← AEMeasurable.map_map_of_aemeasurable hmeas_add.aemeasurable (hU.prodMk hV), hprod,
    Measure.map_apply hmeas_add (measurableSet_singleton c),
    Measure.prod_apply_symm (hmeas_add (measurableSet_singleton c))]
  have hslice : ∀ y : ℝ,
      (P.map U) ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c})) = 0 := by
    intro y
    have hset : (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c}) = {c - y} := by
      ext x
      simp [eq_sub_iff_add_eq]
    rw [hset, measure_singleton]
  simp [hslice]

/-- If `X : Fin n → Ω → ℝ` are independent Gaussian random variables `X i ∼ N(m i, v i)` with at
least one nonzero variance `v i ≠ 0`, then the law of `sumLogNormal n X` has no atoms. -/
theorem nullSingletonClass_map_sumLogNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∃ i, v i ≠ 0) :
    NullSingletonClass (P.map (sumLogNormal n X)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hv with ⟨i₀, hi₀⟩
  let U : Ω → ℝ := fun ω ↦ Real.exp (X i₀ ω)
  let V : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase i₀, Real.exp (X j ω)
  have hY_indep : iIndepFun (fun i ω ↦ Real.exp (X i ω)) P :=
    hindep.comp (fun _ ↦ Real.exp) fun _ ↦ measurable_exp
  have hindUV : IndepFun U V P := by
    have hind' := (hY_indep.indepFun_finsetSum_of_notMem₀
      (fun j ↦ measurable_exp.comp_aemeasurable (hX j).aemeasurable)
      (Finset.notMem_erase i₀ Finset.univ)).symm
    have hVeq : V = ∑ j ∈ Finset.univ.erase i₀, fun ω ↦ Real.exp (X j ω) := by
      ext ω
      exact (Finset.sum_apply ω (Finset.univ.erase i₀) fun j ω ↦ Real.exp (X j ω)).symm
    rwa [hVeq]
  have hU_law : P.map U = logNormalMeasure (m i₀) (v i₀) := by
    have hcomp : U = Real.exp ∘ X i₀ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_exp.aemeasurable
      (hX i₀).aemeasurable, (hX i₀).map_eq, ← logNormalMeasure_map_exp]
  have hU_noAtoms : NullSingletonClass (P.map U) := by
    rw [hU_law]
    exact nullSingletonClass_logNormalMeasure (m i₀) hi₀
  have hU_meas : AEMeasurable U P := measurable_exp.comp_aemeasurable (hX i₀).aemeasurable
  have hV_meas : AEMeasurable V P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ measurable_exp.comp_aemeasurable (hX j).aemeasurable
  have hsum_eq : sumLogNormal n X = fun ω ↦ U ω + V ω := by
    ext ω
    rw [sumLogNormal_def, ← Finset.add_sum_erase Finset.univ (fun i ↦ Real.exp (X i ω))
      (Finset.mem_univ i₀)]
  rw [hsum_eq]
  exact nullSingletonClass_map_add_of_indepFun hU_meas hV_meas hindUV

/-- When at least one log-variance `v i` is nonzero, `sumLogNormalMeasure n m v` is atomless. -/
theorem nullSingletonClass_sumLogNormalMeasure {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∃ i, v i ≠ 0) :
    NullSingletonClass (sumLogNormalMeasure n m v) := by
  rw [← (hasLaw_sumLogNormal_pi n m v).map_eq]
  exact nullSingletonClass_map_sumLogNormal (iIndepFun_coord_gaussianPi n m v)
    (hasLaw_coord_gaussianPi n m v) hv

/-- Every singleton `{c}` has measure zero under `sumLogNormalMeasure n m v` when
`∃ i, v i ≠ 0`. -/
theorem sumLogNormalMeasure_singleton_eq_zero {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∃ i, v i ≠ 0) (c : ℝ) :
    sumLogNormalMeasure n m v {c} = 0 := by
  have := nullSingletonClass_sumLogNormalMeasure (m := m) hv
  exact measure_singleton c

/-- For `0 < n` and a positive SIR threshold `0 < γ_th`, the outage event
`{ω | Real.exp (X₀ ω) / sumLogNormal n X ω ≤ γ_th}` coincides with
`{ω | Real.exp (X₀ ω) / γ_th ≤ sumLogNormal n X ω}`. -/
theorem sir_outage_event_eq {Ω : Type*} {n : ℕ} (hn : 0 < n) {γ_th : ℝ} (hγ : 0 < γ_th)
    (X₀ : Ω → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | Real.exp (X₀ ω) / sumLogNormal n X ω ≤ γ_th} =
      {ω | Real.exp (X₀ ω) / γ_th ≤ sumLogNormal n X ω} := by
  ext ω
  simp only [mem_ofPred_eq, div_le_iff₀ (sumLogNormal_pos hn X ω), div_le_iff₀ hγ, mul_comm]

/-- Outage probability identity `P(exp(X₀) / S_N ≤ γ_th) = P(S_N ≥ exp(X₀) / γ_th)` for `0 < n`,
`0 < γ_th`, and arbitrarily correlated `(X₀, X)`. -/
theorem sir_outage_prob_eq_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {γ_th : ℝ} (hγ : 0 < γ_th) (X₀ : Ω → ℝ) (X : Fin n → Ω → ℝ) :
    P.real {ω | Real.exp (X₀ ω) / sumLogNormal n X ω ≤ γ_th} =
      P.real {ω | Real.exp (X₀ ω) / γ_th ≤ sumLogNormal n X ω} := by
  rw [sir_outage_event_eq hn hγ]

/-- Unconditional strict complementary CDF identity `P(S_N > c) = 1 - cdf (P.map S_N) c`. -/
theorem prob_sumLogNormal_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : AEMeasurable (sumLogNormal n X) P) (c : ℝ) :
    P.real {ω | c < sumLogNormal n X ω} = 1 - cdf (P.map (sumLogNormal n X)) c := by
  have hprob : IsProbabilityMeasure (P.map (sumLogNormal n X)) :=
    isProbabilityMeasure_map_of_aemeasurable hX
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
  rfl

/-- Weak complementary CDF identity `P(S_N ≥ c) = 1 - cdf (P.map S_N) c` at any continuity point
`(P.map (sumLogNormal n X)) {c} = 0`. -/
theorem prob_sumLogNormal_ge_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : AEMeasurable (sumLogNormal n X) P) {c : ℝ}
    (hc : P.map (sumLogNormal n X) {c} = 0) :
    P.real {ω | c ≤ sumLogNormal n X ω} = 1 - cdf (P.map (sumLogNormal n X)) c := by
  have hprob : IsProbabilityMeasure (P.map (sumLogNormal n X)) :=
    isProbabilityMeasure_map_of_aemeasurable hX
  have hIci : (Ici c : Set ℝ) = Ioi c ∪ {c} := Ioi_union_left.symm
  have hpre : {ω | c ≤ sumLogNormal n X ω} = sumLogNormal n X ⁻¹' Ici c := rfl
  have hc' : (P.map (sumLogNormal n X)).real {c} = 0 := by simp [measureReal_def, hc]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ici, hIci,
    measureReal_union (disjoint_singleton_right.mpr (lt_irrefl c)) (measurableSet_singleton c),
    hc', add_zero, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- SIR outage probability for deterministic log-signal `x₀` at any atomless threshold
`(P.map (sumLogNormal n X)) {Real.exp x₀ / γ_th} = 0`. -/
theorem sir_outage_prob_const_eq_one_sub_cdf_of_measure_singleton_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {γ_th : ℝ} (hγ : 0 < γ_th) (x₀ : ℝ) {X : Fin n → Ω → ℝ}
    (hX : AEMeasurable (sumLogNormal n X) P)
    (hc : P.map (sumLogNormal n X) {Real.exp x₀ / γ_th} = 0) :
    P.real {ω | Real.exp x₀ / sumLogNormal n X ω ≤ γ_th} =
      1 - cdf (P.map (sumLogNormal n X)) (Real.exp x₀ / γ_th) := by
  rw [sir_outage_prob_eq_ge P hn hγ (fun _ ↦ x₀) X]
  exact prob_sumLogNormal_ge_eq_one_sub_cdf P hX hc

/-- SIR outage probability for deterministic log-signal `x₀` and independent Gaussian interferers
`X i ∼ N(m i, v i)` with `∃ i, v i ≠ 0`. -/
theorem sir_outage_prob_const_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∃ i, v i ≠ 0) {γ_th : ℝ} (hγ : 0 < γ_th) (x₀ : ℝ) :
    P.real {ω | Real.exp x₀ / sumLogNormal n X ω ≤ γ_th} =
      1 - cdf (sumLogNormalMeasure n m v) (Real.exp x₀ / γ_th) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hv with ⟨i₀, hi₀⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  have hlaw := hasLaw_sumLogNormal hindep hX
  rw [sir_outage_prob_const_eq_one_sub_cdf_of_measure_singleton_eq_zero P hn hγ x₀
    hlaw.aemeasurable, hlaw.map_eq]
  rw [hlaw.map_eq]
  exact sumLogNormalMeasure_singleton_eq_zero ⟨i₀, hi₀⟩ _

private theorem sir_outage_prob_indep_eq_integral_of_nullSingletonClass
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {γ_th : ℝ} (hγ : 0 < γ_th)
    {X₀ : Ω → ℝ} {X : Fin n → Ω → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hX : AEMeasurable (sumLogNormal n X) P) (hind : IndepFun X₀ (sumLogNormal n X) P)
    [NullSingletonClass (P.map (sumLogNormal n X))] :
    P.real {ω | Real.exp (X₀ ω) / sumLogNormal n X ω ≤ γ_th} =
      ∫ ω, (1 - cdf (P.map (sumLogNormal n X)) (Real.exp (X₀ ω) / γ_th)) ∂P := by
  let μ₀ := P.map X₀
  let μS := P.map (sumLogNormal n X)
  have hprob₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_of_aemeasurable hX₀
  have hprobS : IsProbabilityMeasure μS := isProbabilityMeasure_map_of_aemeasurable hX
  have hprod : P.map (fun ω ↦ (X₀ ω, sumLogNormal n X ω)) = μ₀.prod μS :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₀ hX).mp hind
  let E : Set (ℝ × ℝ) := {p | Real.exp p.1 / γ_th ≤ p.2}
  have hE : MeasurableSet E :=
    measurableSet_le (by fun_prop) measurable_snd
  have hevent : {ω | Real.exp (X₀ ω) / γ_th ≤ sumLogNormal n X ω} =
      (fun ω ↦ (X₀ ω, sumLogNormal n X ω)) ⁻¹' E := rfl
  rw [sir_outage_prob_eq_ge P hn hγ X₀ X, hevent,
    ← map_measureReal_apply_of_aemeasurable (hX₀.prodMk hX) hE, hprod, measureReal_def,
    Measure.prod_apply hE]
  have hslice : ∀ x : ℝ, μS (Prod.mk x ⁻¹' E) =
      ENNReal.ofReal (1 - cdf μS (Real.exp x / γ_th)) := by
    intro x
    have hpre : Prod.mk x ⁻¹' E = Ici (Real.exp x / γ_th) := rfl
    have hIci : (Ici (Real.exp x / γ_th) : Set ℝ) = Ioi (Real.exp x / γ_th) ∪
        {Real.exp x / γ_th} := Ioi_union_left.symm
    rw [hpre, hIci, measure_union (disjoint_singleton_right.mpr (lt_irrefl _))
      (measurableSet_singleton _), measure_singleton, add_zero,
      ← ENNReal.ofReal_toReal (measure_ne_top μS _), ← measureReal_def,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  simp_rw [hslice]
  have hmeas_g : Measurable (fun x : ℝ ↦ 1 - cdf μS (Real.exp x / γ_th)) :=
    measurable_const.sub ((cdf μS).mono.measurable.comp (by fun_prop))
  have hnn_g : ∀ x : ℝ, 0 ≤ 1 - cdf μS (Real.exp x / γ_th) :=
    fun x ↦ sub_nonneg.mpr (cdf_le_one (μ := μS) _)
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_g) hmeas_g.aestronglyMeasurable,
    integral_map hX₀ hmeas_g.aestronglyMeasurable]

/-- When `X : Fin n → Ω → ℝ` are independent Gaussian interferers `X i ∼ N(m i, v i)` with
`∃ i, v i ≠ 0` and the desired log-signal `X₀` (`AEMeasurable X₀ P`) is independent of
`sumLogNormal n X` (`0 < γ_th`), the SIR outage probability equals the expectation of
`1 - cdf (sumLogNormalMeasure n m v) (Real.exp (X₀ ω) / γ_th)`. -/
theorem sir_outage_prob_indep_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X₀ : Ω → ℝ} {X : Fin n → Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hv : ∃ i, v i ≠ 0) (hind : IndepFun X₀ (sumLogNormal n X) P) {γ_th : ℝ} (hγ : 0 < γ_th) :
    P.real {ω | Real.exp (X₀ ω) / sumLogNormal n X ω ≤ γ_th} =
      ∫ ω, (1 - cdf (sumLogNormalMeasure n m v) (Real.exp (X₀ ω) / γ_th)) ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hv with ⟨i₀, hi₀⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  have hlaw := hasLaw_sumLogNormal hindep hX
  have : NullSingletonClass (P.map (sumLogNormal n X)) :=
    nullSingletonClass_map_sumLogNormal hindep hX ⟨i₀, hi₀⟩
  rw [sir_outage_prob_indep_eq_integral_of_nullSingletonClass hn hγ hX₀ hlaw.aemeasurable hind,
    hlaw.map_eq]

/-! ### Main CDF upper bound (Eq. 14, `\label{eq:ub}`, lines 155–159) -/

/-- Exact pointwise equivalence between `prodShiftedLogNormal n δ X ω ≤ (γ / n + δ) ^ n` and
`(n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) δ ≤ γ` for `0 < n`, `0 ≤ δ`, and `0 ≤ γ`. -/
theorem prodShiftedLogNormal_le_pow_iff {Ω : Type*} {n : ℕ} (hn : 0 < n) {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    prodShiftedLogNormal n δ X ω ≤ (γ / n + δ) ^ n ↔
      (n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) δ ≤ γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hZ_nonneg : 0 ≤ prodShiftedLogNormal n δ X ω :=
    (pow_nonneg hδ n).trans (pow_lt_prodShiftedLogNormal hn hδ X ω).le
  have hbase_nonneg : 0 ≤ γ / n + δ := add_nonneg (div_nonneg hγ hn_pos.le) hδ
  rw [tangentialMean_def, ← prodShiftedLogNormal_def]
  constructor
  · intro hle
    have hrpow : (prodShiftedLogNormal n δ X ω) ^ ((n : ℝ)⁻¹) ≤ γ / n + δ := by
      have h := Real.rpow_le_rpow hZ_nonneg hle (inv_nonneg.mpr hn_pos.le)
      rwa [Real.pow_rpow_inv_natCast hbase_nonneg hn.ne'] at h
    have hsub : (prodShiftedLogNormal n δ X ω) ^ ((n : ℝ)⁻¹) - δ ≤ γ / n :=
      sub_le_iff_le_add.mpr hrpow
    exact (le_div_iff₀' hn_pos).mp hsub
  · intro hle
    have hsub : (prodShiftedLogNormal n δ X ω) ^ ((n : ℝ)⁻¹) ≤ γ / n + δ :=
      sub_le_iff_le_add.mp ((le_div_iff₀' hn_pos).mpr hle)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hZ_nonneg _) hsub n
    rwa [Real.rpow_inv_natCast_pow hZ_nonneg hn.ne'] at hpow

/-- Pointwise event inclusion: whenever `0 < n`, `0 ≤ δ`, and `sumLogNormal n X ω ≤ γ`,
`prodShiftedLogNormal n δ X ω ≤ (γ / n + δ) ^ n` (holding without any assumption on `X`). -/
theorem prodShiftedLogNormal_le_of_sumLogNormal_le {Ω : Type*} {n : ℕ} (hn : 0 < n)
    {δ γ : ℝ} (hδ : 0 ≤ δ) {X : Fin n → Ω → ℝ} {ω : Ω} (hS : sumLogNormal n X ω ≤ γ) :
    prodShiftedLogNormal n δ X ω ≤ (γ / n + δ) ^ n := by
  have hγ : 0 ≤ γ := (sumLogNormal_nonneg n X ω).trans hS
  rw [prodShiftedLogNormal_le_pow_iff hn hδ hγ]
  calc (n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) δ
      ≤ (n : ℝ) * arithMean (fun i ↦ Real.exp (X i ω)) :=
        mul_le_mul_of_nonneg_left
          (tangentialMean_le_arithMean hn (fun i ↦ (Real.exp_pos (X i ω)).le) hδ)
          (Nat.cast_nonneg n)
    _ = sumLogNormal n X ω := (sumLogNormal_eq_mul_arithMean hn X ω).symm
    _ ≤ γ := hS

/-- **Main CDF upper bound** for arbitrarily correlated random variables: for `0 < n`, `0 ≤ δ`,
and any threshold `γ : ℝ` (in particular `0 ≤ γ`), `cdf (P.map (sumLogNormal n X)) γ ≤
cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n)`. -/
theorem cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 ≤ δ) (γ : ℝ) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (sumLogNormal n X)) γ ≤
      cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n) := by
  rw [Measure.cdf_map P _ (aemeasurable_sumLogNormal hX),
    Measure.cdf_map P _ (aemeasurable_prodShiftedLogNormal δ hX)]
  exact measureReal_mono fun _ hω ↦ prodShiftedLogNormal_le_of_sumLogNormal_le hn hδ hω

/-- Main CDF upper bound specialized to independent lognormal random variables:
`cdf (sumLogNormalMeasure n m v) γ ≤ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n)`
for `0 < n`, `0 ≤ δ`, and any `γ : ℝ`. -/
theorem cdf_sumLogNormalMeasure_le_cdf_prodShiftedLogNormalMeasure {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) :
    cdf (sumLogNormalMeasure n m v) γ ≤
      cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) := by
  rw [← (hasLaw_sumLogNormal_pi n m v).map_eq, ← (hasLaw_prodShiftedLogNormal_pi n m v δ).map_eq]
  exact cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal _ hn hδ γ fun i ↦
    (measurable_pi_apply i).aemeasurable

/-! ### Monotonicity in `δ`, GM bound comparison, and `δ → ∞` tightness (lines 160–164) -/

/-- Event inclusion for Sándor's monotonicity: for `0 < n`, `0 ≤ δ₁ ≤ δ₂`, and `0 ≤ γ`,
`{ω | prodShiftedLogNormal n δ₂ X ω ≤ (γ / n + δ₂) ^ n} ⊆
{ω | prodShiftedLogNormal n δ₁ X ω ≤ (γ / n + δ₁) ^ n}`. -/
theorem prodShiftedLogNormal_event_antitone_delta {Ω : Type*} {n : ℕ} (hn : 0 < n)
    {δ₁ δ₂ γ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hγ : 0 ≤ γ) (X : Fin n → Ω → ℝ) :
    {ω | prodShiftedLogNormal n δ₂ X ω ≤ (γ / n + δ₂) ^ n} ⊆
      {ω | prodShiftedLogNormal n δ₁ X ω ≤ (γ / n + δ₁) ^ n} := by
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  rw [prodShiftedLogNormal_le_pow_iff hn (hδ₁.trans hδ) hγ] at hω
  rw [prodShiftedLogNormal_le_pow_iff hn hδ₁ hγ]
  refine le_trans ?_ hω
  exact mul_le_mul_of_nonneg_left
    (tangentialMean_le_of_le hn (fun i ↦ (Real.exp_pos (X i ω)).le) hδ₁ hδ) (Nat.cast_nonneg n)

/-- The CDF upper bound `δ ↦ cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n)` is
antitone on `[0, ∞)` for any `0 < n`, `0 ≤ γ`, and arbitrarily correlated `X`. -/
theorem cdf_map_prodShiftedLogNormal_antitone_delta {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ₁ δ₂ γ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hγ : 0 ≤ γ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (prodShiftedLogNormal n δ₂ X)) ((γ / n + δ₂) ^ n) ≤
      cdf (P.map (prodShiftedLogNormal n δ₁ X)) ((γ / n + δ₁) ^ n) := by
  rw [Measure.cdf_map P _ (aemeasurable_prodShiftedLogNormal δ₂ hX),
    Measure.cdf_map P _ (aemeasurable_prodShiftedLogNormal δ₁ hX)]
  exact measureReal_mono (prodShiftedLogNormal_event_antitone_delta hn hδ₁ hδ hγ X)

/-- Antitonicity in `δ ≥ 0` of `cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n)`. -/
theorem cdf_prodShiftedLogNormalMeasure_antitone_delta {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ₁ δ₂ γ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (hγ : 0 ≤ γ) :
    cdf (prodShiftedLogNormalMeasure n m v δ₂) ((γ / n + δ₂) ^ n) ≤
      cdf (prodShiftedLogNormalMeasure n m v δ₁) ((γ / n + δ₁) ^ n) := by
  rw [← (hasLaw_prodShiftedLogNormal_pi n m v δ₂).map_eq,
    ← (hasLaw_prodShiftedLogNormal_pi n m v δ₁).map_eq]
  exact cdf_map_prodShiftedLogNormal_antitone_delta _ hn hδ₁ hδ hγ fun i ↦
    (measurable_pi_apply i).aemeasurable

/-- Dominance over the geometric-mean upper bound (`δ = 0`): for `0 < n`, `0 ≤ δ`, and `0 ≤ γ`,
`cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n) ≤
cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n)` without requiring independence. -/
theorem cdf_map_prodShiftedLogNormal_le_cdf_map_prodLogNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ γ : ℝ}
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n) ≤
      cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n) := by
  rw [prodLogNormal_eq_prodShiftedLogNormal_zero]
  simpa only [add_zero] using
    cdf_map_prodShiftedLogNormal_antitone_delta P hn le_rfl hδ hγ hX

/-- Dominance over the geometric-mean upper bound for independent lognormal random variables. -/
theorem cdf_prodShiftedLogNormalMeasure_le_cdf_prodLogNormalMeasure {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) :
    cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) ≤
      cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n) := by
  rw [prodLogNormalMeasure_def]
  simpa only [add_zero] using
    cdf_prodShiftedLogNormalMeasure_antitone_delta hn m v le_rfl hδ hγ

/-- Exact countable intersection of the shifted-product sublevel events over `k : ℕ`: for `0 < n`
and `0 ≤ γ`, `{ω | sumLogNormal n X ω ≤ γ} =
⋂ k : ℕ, {ω | prodShiftedLogNormal n (k : ℝ) X ω ≤ (γ / n + (k : ℝ)) ^ n}`. -/
theorem iInter_nat_prodShiftedLogNormal_le_eq {Ω : Type*} {n : ℕ} (hn : 0 < n)
    {γ : ℝ} (hγ : 0 ≤ γ) (X : Fin n → Ω → ℝ) :
    {ω | sumLogNormal n X ω ≤ γ} =
      ⋂ k : ℕ, {ω | prodShiftedLogNormal n (k : ℝ) X ω ≤ (γ / n + (k : ℝ)) ^ n} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro hS k
    exact prodShiftedLogNormal_le_of_sumLogNormal_le hn (Nat.cast_nonneg k) hS
  · intro hk
    have htm : ∀ k : ℕ, (n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) (k : ℝ) ≤ γ :=
      fun k ↦ (prodShiftedLogNormal_le_pow_iff hn (Nat.cast_nonneg k) hγ X ω).mp (hk k)
    have hlim : Tendsto
        (fun k : ℕ ↦ (n : ℝ) * tangentialMean (fun i ↦ Real.exp (X i ω)) (k : ℝ)) atTop
        (𝓝 (sumLogNormal n X ω)) :=
      (tendsto_mul_tangentialMean_exp_atTop hn X ω).comp tendsto_natCast_atTop_atTop
    exact le_of_tendsto' hlim htm

/-- **Asymptotic tightness of the CDF upper bound as `δ → ∞`**: for any probability measure `P`,
any `0 < n`, any `0 ≤ γ`, and any measurable (arbitrarily correlated, possibly atomic) family `X`,
`cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n)` converges to
`cdf (P.map (sumLogNormal n X)) γ`. -/
theorem tendsto_cdf_map_prodShiftedLogNormal_atTop {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    Tendsto (fun δ : ℝ ↦ cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n)) atTop
      (𝓝 (cdf (P.map (sumLogNormal n X)) γ)) := by
  let s : ℕ → Set Ω :=
    fun k ↦ {ω | prodShiftedLogNormal n (k : ℝ) X ω ≤ (γ / n + (k : ℝ)) ^ n}
  have hs_meas : ∀ k : ℕ, NullMeasurableSet (s k) P := fun k ↦
    (aemeasurable_prodShiftedLogNormal (k : ℝ) hX).nullMeasurable measurableSet_Iic
  have hs_anti : Antitone s := fun j k hjk ↦
    prodShiftedLogNormal_event_antitone_delta hn (Nat.cast_nonneg j) (Nat.cast_le.mpr hjk) hγ X
  have hmeas_tendsto : Tendsto (fun k : ℕ ↦ P (s k)) atTop (𝓝 (P (⋂ k, s k))) :=
    tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top P _⟩
  have hreal_tendsto : Tendsto (fun k : ℕ ↦ P.real (s k)) atTop (𝓝 (P.real (⋂ k, s k))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hmeas_tendsto
  have hnat : Tendsto
      (fun k : ℕ ↦ cdf (P.map (prodShiftedLogNormal n (k : ℝ) X)) ((γ / n + (k : ℝ)) ^ n))
      atTop (𝓝 (cdf (P.map (sumLogNormal n X)) γ)) := by
    rw [Measure.cdf_map P _ (aemeasurable_sumLogNormal hX)]
    have hcdf_k : ∀ k : ℕ,
        cdf (P.map (prodShiftedLogNormal n (k : ℝ) X)) ((γ / n + (k : ℝ)) ^ n) = P.real (s k) :=
      fun k ↦ Measure.cdf_map P _ (aemeasurable_prodShiftedLogNormal (k : ℝ) hX) _
    simp_rw [hcdf_k]
    change Tendsto (fun k : ℕ ↦ P.real (s k)) atTop
      (𝓝 (P.real {ω | sumLogNormal n X ω ≤ γ}))
    rw [iInter_nat_prodShiftedLogNormal_le_eq hn hγ X]
    exact hreal_tendsto
  have hupper : Tendsto
      (fun δ : ℝ ↦ cdf (P.map (prodShiftedLogNormal n (⌊δ⌋₊ : ℝ) X))
        ((γ / n + (⌊δ⌋₊ : ℝ)) ^ n))
      atTop (𝓝 (cdf (P.map (sumLogNormal n X)) γ)) :=
    hnat.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
    exact cdf_map_sumLogNormal_le_cdf_map_prodShiftedLogNormal P hn hδ γ hX
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
    exact cdf_map_prodShiftedLogNormal_antitone_delta P hn (Nat.cast_nonneg ⌊δ⌋₊)
      (Nat.floor_le hδ) hγ hX

/-- Asymptotic tightness as `δ → ∞` specialized to independent lognormal random variables. -/
theorem tendsto_cdf_prodShiftedLogNormalMeasure_atTop {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun δ : ℝ ↦ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n)) atTop
      (𝓝 (cdf (sumLogNormalMeasure n m v) γ)) := by
  have heq : (fun δ : ℝ ↦ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n)) =
      fun δ : ℝ ↦ cdf ((Measure.pi fun i ↦ gaussianReal (m i) (v i)).map
        (prodShiftedLogNormal n δ (fun i (x : Fin n → ℝ) ↦ x i))) ((γ / n + δ) ^ n) := by
    ext δ
    rw [(hasLaw_prodShiftedLogNormal_pi n m v δ).map_eq]
  rw [heq, ← (hasLaw_sumLogNormal_pi n m v).map_eq]
  exact tendsto_cdf_map_prodShiftedLogNormal_atTop _ hn hγ fun i ↦
    (measurable_pi_apply i).aemeasurable

/-! ### Change of variables and rescaled density (Eqs. 16–17, lines 165–175) -/

/-- Rescaled density `(x / n + δ) ^ (n - 1) * fZ ((x / n + δ) ^ n)` obtained from the substitution
`u = (x / n + δ) ^ n`. -/
def rescaledProdDensity (n : ℕ) (fZ : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  (x / n + δ) ^ (n - 1) * fZ ((x / n + δ) ^ n)

/-- Defining formula for `rescaledProdDensity`. -/
theorem rescaledProdDensity_def (n : ℕ) (fZ : ℝ → ℝ) (δ x : ℝ) :
    rescaledProdDensity n fZ δ x = (x / n + δ) ^ (n - 1) * fZ ((x / n + δ) ^ n) := by
  rw [rescaledProdDensity]

/-- For `0 < n`, `t ↦ (t / n + δ) ^ n` has derivative `(x / n + δ) ^ (n - 1)` at every `x : ℝ`. -/
theorem hasDerivAt_div_add_pow {n : ℕ} (hn : 0 < n) (δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t / n + δ) ^ n) ((x / n + δ) ^ (n - 1)) x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ t / n + δ) (1 / (n : ℝ)) x :=
    ((hasDerivAt_id x).div_const (n : ℝ)).add_const δ
  convert hlin.pow n using 1
  field_simp

/-- Interval-integral change of variables `∫ u in (δ ^ n)..((γ / n + δ) ^ n), fZ u =
∫ x in 0..γ, rescaledProdDensity n fZ δ x` for `0 < n`, `0 ≤ δ`, and `0 ≤ γ`. -/
theorem intervalIntegral_prod_density_eq_rescaledProdDensity {n : ℕ} (hn : 0 < n)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (fZ : ℝ → ℝ) :
    (∫ u in (δ ^ n)..((γ / n + δ) ^ n), fZ u) =
      ∫ x in (0 : ℝ)..γ, rescaledProdDensity n fZ δ x := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := γ) (f := fun x : ℝ ↦ (x / n + δ) ^ n)
    (f' := fun x : ℝ ↦ (x / n + δ) ^ (n - 1)) (g := fZ)
    (by fun_prop)
    (fun x _ ↦ hasDerivAt_div_add_pow hn δ x)
    (fun x hx ↦ by
      rw [min_eq_left hγ] at hx
      exact pow_nonneg (add_nonneg (div_nonneg hx.1.le (Nat.cast_nonneg n)) hδ) _)
  have h0 : ((0 : ℝ) / n + δ) ^ n = δ ^ n := by simp
  rw [h0] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [rescaledProdDensity_def, Function.comp_apply, mul_comm]

/-- Set-integral change of variables `∫ u in Ioc (δ ^ n) ((γ / n + δ) ^ n), fZ u =
∫ x in Ioc 0 γ, rescaledProdDensity n fZ δ x` for `0 < n`, `0 ≤ δ`, and `0 ≤ γ`. -/
theorem integral_prod_density_eq_integral_rescaledProdDensity {n : ℕ} (hn : 0 < n)
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (fZ : ℝ → ℝ) :
    (∫ u in Ioc (δ ^ n) ((γ / n + δ) ^ n), fZ u) =
      ∫ x in Ioc 0 γ, rescaledProdDensity n fZ δ x := by
  have hpow : δ ^ n ≤ (γ / n + δ) ^ n :=
    pow_le_pow_left₀ hδ (le_add_of_nonneg_left (div_nonneg hγ (Nat.cast_nonneg n))) n
  rw [← intervalIntegral.integral_of_le hpow, ← intervalIntegral.integral_of_le hγ]
  exact intervalIntegral_prod_density_eq_rescaledProdDensity hn hδ hγ fZ

/-! ### Left-tail limit `γ → 0⁺` and rescaled lognormal parameters (Eqs. 24–28, lines 203–216) -/

/-- For `γ ≤ 0`, the CDF of `prodLogNormal n X` vanishes at `γ` without requiring independence. -/
theorem cdf_map_prodLogNormal_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {γ : ℝ} (hγ : γ ≤ 0)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    cdf (P.map (prodLogNormal n X)) γ = 0 := by
  rw [Measure.cdf_map P _ (aemeasurable_prodLogNormal hX)]
  have hempty : prodLogNormal n X ⁻¹' Iic γ = ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hγ.trans_lt (prodLogNormal_pos n X ω)
  rw [hempty, measureReal_empty]

/-- Left-tail limit `cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n) → 0` as `γ → 0⁺` for `0 < n`
and arbitrarily correlated `X`. -/
theorem tendsto_cdf_map_prodLogNormal_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    Tendsto (fun γ : ℝ ↦ cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n)) (𝓝[>] 0) (𝓝 0) := by
  have hprob : IsProbabilityMeasure (P.map (prodLogNormal n X)) :=
    isProbabilityMeasure_map_of_aemeasurable (aemeasurable_prodLogNormal hX)
  have hrc : Tendsto (cdf (P.map (prodLogNormal n X))) (𝓝[≥] 0) (𝓝 0) := by
    have h0 := (cdf (P.map (prodLogNormal n X))).right_continuous 0
    rwa [ContinuousWithinAt, cdf_map_prodLogNormal_of_le P le_rfl hX] at h0
  have hpow : Tendsto (fun γ : ℝ ↦ (γ / n) ^ n) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun γ : ℝ ↦ (γ / n) ^ n) := by fun_prop
      have ht0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [zero_pow hn.ne'] using ht0
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact pow_nonneg (div_nonneg hγ.le (Nat.cast_nonneg n)) n
  exact hrc.comp hpow

/-- Left-tail limit `cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n) → 0` as `γ → 0⁺`
for `0 < n`, `0 ≤ δ`, and arbitrarily correlated `X`. -/
theorem tendsto_cdf_map_prodShiftedLogNormal_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    Tendsto (fun γ : ℝ ↦ cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_cdf_map_prodLogNormal_nhdsGT_zero P hn hX) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with γ _
    exact cdf_nonneg (μ := P.map (prodShiftedLogNormal n δ X)) _
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact cdf_map_prodShiftedLogNormal_le_cdf_map_prodLogNormal P hn hδ hγ.le hX

/-- The nonnegative gap between the geometric-mean CDF bound and the shifted-lognormal CDF bound
converges to `0` as `γ → 0⁺` for any `0 < n`, `0 ≤ δ`, and arbitrarily correlated `X`. -/
theorem tendsto_cdf_prodLogNormal_sub_prodShiftedLogNormal_nhdsGT_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    Tendsto (fun γ : ℝ ↦ cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n) -
      cdf (P.map (prodShiftedLogNormal n δ X)) ((γ / n + δ) ^ n)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_cdf_map_prodLogNormal_nhdsGT_zero P hn hX).sub
    (tendsto_cdf_map_prodShiftedLogNormal_nhdsGT_zero P hn hδ hX)

/-- Left-tail limit `cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n) → 0` as `γ → 0⁺`. -/
theorem tendsto_cdf_prodLogNormalMeasure_nhdsGT_zero {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    Tendsto (fun γ : ℝ ↦ cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n)) (𝓝[>] 0) (𝓝 0) := by
  rw [← (hasLaw_prodLogNormal_pi n m v).map_eq]
  exact tendsto_cdf_map_prodLogNormal_nhdsGT_zero _ hn fun i ↦
    (measurable_pi_apply i).aemeasurable

/-- Left-tail limit `cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) → 0` as
`γ → 0⁺`. -/
theorem tendsto_cdf_prodShiftedLogNormalMeasure_nhdsGT_zero {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun γ : ℝ ↦ cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n))
      (𝓝[>] 0) (𝓝 0) := by
  rw [← (hasLaw_prodShiftedLogNormal_pi n m v δ).map_eq]
  exact tendsto_cdf_map_prodShiftedLogNormal_nhdsGT_zero _ hn hδ fun i ↦
    (measurable_pi_apply i).aemeasurable

/-- Closed-form `Q`-function expression for `cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n)` when
`∑ i, X i ∼ N(μBar, vBar)` with `vBar ≠ 0`, `0 < n`, and `0 < γ` (including correlated Gaussian
summands). -/
theorem cdf_map_prodLogNormal_pow_div_of_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {μBar : ℝ} {vBar : ℝ≥0}
    (hsum : HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal μBar vBar) P)
    (hv : vBar ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n) =
      1 - gaussianQ (((n : ℝ) * Real.log (γ / n) - μBar) / √(vBar : ℝ)) := by
  have hpos : 0 < (γ / n) ^ n := pow_pos (div_pos hγ (Nat.cast_pos.mpr hn)) n
  rw [cdf_map_prodLogNormal_of_hasLaw_sum_of_pos hsum hv hpos, Real.log_pow]

/-- Closed-form `Q`-function expression for `cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n)` for
any jointly Gaussian family `X` (`0 < n`, `0 < γ`, `Var[∑ i, X i; P] ≠ 0`). -/
theorem cdf_map_prodLogNormal_pow_div_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hv : Var[fun ω ↦ ∑ i, X i ω; P] ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) :
    cdf (P.map (prodLogNormal n X)) ((γ / n) ^ n) =
      1 - gaussianQ (((n : ℝ) * Real.log (γ / n) - ∑ i, P[X i]) /
        √Var[fun ω ↦ ∑ i, X i ω; P]) := by
  have hpos : 0 < (γ / n) ^ n := pow_pos (div_pos hγ (Nat.cast_pos.mpr hn)) n
  rw [cdf_map_prodLogNormal_of_hasGaussianLaw_of_pos hX hv hpos, Real.log_pow]

/-- Closed-form `Q`-function expression for `cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n)` for
`0 < n`, `0 < γ`, and `∑ i, v i ≠ 0`. -/
theorem cdf_prodLogNormalMeasure_pow_div_eq {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    {v : Fin n → ℝ≥0} (hv : ∑ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n) =
      1 - gaussianQ (((n : ℝ) * Real.log (γ / n) - ∑ i, m i) / √(∑ i, (v i : ℝ))) := by
  have hpos : 0 < (γ / n) ^ n := pow_pos (div_pos hγ (Nat.cast_pos.mpr hn)) n
  rw [cdf_prodLogNormalMeasure_of_pos hv hpos, Real.log_pow]

/-- Left-tail limit `1 - gaussianQ (((n : ℝ) * Real.log (γ / n) - μBar) / √(vBar : ℝ)) → 0` as
`γ → 0⁺` for `0 < n` and `vBar ≠ 0`. -/
theorem tendsto_one_sub_gaussianQ_left_tail_nhdsGT_zero {n : ℕ} (hn : 0 < n)
    (μBar : ℝ) {vBar : ℝ≥0} (hv : vBar ≠ 0) :
    Tendsto (fun γ : ℝ ↦ 1 - gaussianQ (((n : ℝ) * Real.log (γ / n) - μBar) / √(vBar : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
  let P : Measure ℝ := gaussianReal μBar vBar
  have : IsProbabilityMeasure P := inferInstance
  let X : Fin n → ℝ → ℝ := fun i x ↦ if i = ⟨0, hn⟩ then x else 0
  have hsum : HasLaw (fun x ↦ ∑ i : Fin n, X i x) (gaussianReal μBar vBar) P := by
    have heq : (fun x : ℝ ↦ ∑ i : Fin n, X i x) = id := by
      ext x
      simp [X]
    rw [heq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ by
    change AEMeasurable (fun x : ℝ ↦ if i = ⟨0, hn⟩ then x else 0) P
    split_ifs
    · exact aemeasurable_id
    · exact aemeasurable_const
  refine (tendsto_cdf_map_prodLogNormal_nhdsGT_zero P hn hX_meas).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact cdf_map_prodLogNormal_pow_div_of_hasLaw_sum hn hsum hv hγ

/-- Rescaled left-tail log-mean parameter `μ̂ = ln n + (∑ i, m i) / n`. -/
def leftTailMean (n : ℕ) (m : Fin n → ℝ) : ℝ :=
  Real.log n + (∑ i : Fin n, m i) / n

/-- Defining formula for `leftTailMean`. -/
theorem leftTailMean_def (n : ℕ) (m : Fin n → ℝ) :
    leftTailMean n m = Real.log n + (∑ i : Fin n, m i) / n := by
  rw [leftTailMean]

/-- Termwise-divided form `leftTailMean n m = Real.log n + ∑ i, m i / n`. -/
theorem leftTailMean_eq_log_add_sum_div (n : ℕ) (m : Fin n → ℝ) :
    leftTailMean n m = Real.log n + ∑ i : Fin n, m i / n := by
  rw [leftTailMean_def, Finset.sum_div]

/-- Rescaled left-tail log-variance parameter `σ̂² = (∑ i, v i) / n²`. -/
def leftTailVar (n : ℕ) (v : Fin n → ℝ≥0) : ℝ≥0 :=
  (∑ i : Fin n, v i) / (n ^ 2 : ℝ≥0)

/-- Defining formula for `leftTailVar`. -/
theorem leftTailVar_def (n : ℕ) (v : Fin n → ℝ≥0) :
    leftTailVar n v = (∑ i : Fin n, v i) / (n ^ 2 : ℝ≥0) := by
  rw [leftTailVar]

/-- Real coercion formula for `leftTailVar`. -/
@[simp]
theorem coe_leftTailVar (n : ℕ) (v : Fin n → ℝ≥0) :
    ((leftTailVar n v : ℝ≥0) : ℝ) = (∑ i : Fin n, (v i : ℝ)) / (n : ℝ) ^ 2 := by
  rw [leftTailVar_def, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_natCast]

/-- Standard-deviation scaling `√(leftTailVar n v : ℝ) = √(∑ i, (v i : ℝ)) / n`. -/
theorem sqrt_leftTailVar (n : ℕ) (v : Fin n → ℝ≥0) :
    √(leftTailVar n v : ℝ) = √(∑ i : Fin n, (v i : ℝ)) / n := by
  rw [coe_leftTailVar, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ (v i).coe_nonneg),
    Real.sqrt_sq (Nat.cast_nonneg n)]

/-- For `0 < n`, `leftTailVar n v ≠ 0` if and only if `∑ i, v i ≠ 0`. -/
theorem leftTailVar_ne_zero_iff {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ≥0) :
    leftTailVar n v ≠ 0 ↔ ∑ i, v i ≠ 0 := by
  rw [leftTailVar_def, div_ne_zero_iff]
  simp [hn.ne']

/-- Exact algebraic identity rewriting the standardized `Q`-argument
`((n : ℝ) * Real.log (γ / n) - μBar) / σBar` as
`(Real.log γ - Real.log n - μBar / n) / (σBar / n)` for `0 < n` and `0 < γ`. -/
theorem left_tail_q_arg_eq {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (μBar σBar : ℝ) :
    ((n : ℝ) * Real.log (γ / n) - μBar) / σBar =
      (Real.log γ - Real.log n - μBar / n) / (σBar / n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Real.log_div hγ.ne' hn_ne]
  have hnum : (n : ℝ) * (Real.log γ - Real.log n) - μBar =
      (Real.log γ - Real.log n - μBar / n) * n := by
    field_simp
  have hden : σBar = (σBar / n) * n := by
    field_simp
  nth_rw 1 [hnum, hden]
  exact mul_div_mul_right _ _ hn_ne

/-- Pushing `prodLogNormalMeasure n m v` forward along `w ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)` (`0 < n`)
yields `logNormalMeasure (leftTailMean n m) (leftTailVar n v)`. -/
theorem prodLogNormalMeasure_map_mul_rpow_eq_leftTail {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) :
    (prodLogNormalMeasure n m v).map (fun w : ℝ ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)) =
      logNormalMeasure (leftTailMean n m) (leftTailVar n v) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmeas_g : Measurable (fun w : ℝ ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)) := by fun_prop
  rw [prodLogNormalMeasure_eq_logNormalMeasure, logNormalMeasure_map_exp,
    Measure.map_map hmeas_g measurable_exp]
  have hcomp : (fun w : ℝ ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)) ∘ Real.exp =
      Real.exp ∘ (fun z : ℝ ↦ Real.log n + z / n) := by
    ext z
    simp only [Function.comp_apply, ← Real.exp_mul, Real.exp_add, Real.exp_log hn_pos,
      div_eq_mul_inv]
  rw [hcomp, ← Measure.map_map measurable_exp (by fun_prop)]
  have hlin : (fun z : ℝ ↦ Real.log n + z / n) = (fun u : ℝ ↦ Real.log n + u) ∘ (· / (n : ℝ)) :=
    rfl
  rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_div_const,
    gaussianReal_map_const_add, ← logNormalMeasure_map_exp]
  have hm : (∑ i, m i) / (n : ℝ) + Real.log n = leftTailMean n m := by
    rw [leftTailMean_def, add_comm]
  have hv : (∑ i, v i) / NNReal.mk ((n : ℝ) ^ 2) (sq_nonneg _) = leftTailVar n v := by
    ext
    simp [coe_leftTailVar]
  rw [hm, hv]

/-- For `0 < n` and independent Gaussian random variables `X i ∼ N(m i, v i)`, the scaled
geometric mean `ω ↦ (n : ℝ) * geomMean (fun i ↦ Real.exp (X i ω))` has law
`logNormalMeasure (leftTailMean n m) (leftTailVar n v)`. -/
theorem hasLaw_mul_geomMean_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ} {v : Fin n → ℝ≥0} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ (n : ℝ) * geomMean (fun i ↦ Real.exp (X i ω)))
      (logNormalMeasure (leftTailMean n m) (leftTailVar n v)) P := by
  have hW := hasLaw_prodLogNormal hindep hX
  have hg : Measurable (fun w : ℝ ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)) := by fun_prop
  have hcomp : (fun ω ↦ (n : ℝ) * geomMean (fun i ↦ Real.exp (X i ω))) =
      (fun w : ℝ ↦ (n : ℝ) * w ^ ((n : ℝ)⁻¹)) ∘ prodLogNormal n X := by
    ext ω
    rw [Function.comp_apply, geomMean_def, prodLogNormal_def]
  rw [hcomp, ← prodLogNormalMeasure_map_mul_rpow_eq_leftTail hn m v]
  exact (hasLaw_map hg.aemeasurable).comp hW

/-- Exact CDF identity `cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n) =
cdf (logNormalMeasure (leftTailMean n m) (leftTailVar n v)) γ` for `0 < n` and `0 ≤ γ`. -/
theorem cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {γ : ℝ} (hγ : 0 ≤ γ) :
    cdf (prodLogNormalMeasure n m v) ((γ / n) ^ n) =
      cdf (logNormalMeasure (leftTailMean n m) (leftTailVar n v)) γ := by
  have hlaw := hasLaw_mul_geomMean_exp hn (iIndepFun_coord_gaussianPi n m v)
    (hasLaw_coord_gaussianPi n m v)
  rw [← (hasLaw_prodLogNormal_pi n m v).map_eq, ← hlaw.map_eq,
    Measure.cdf_map _ _ (hasLaw_prodLogNormal_pi n m v).aemeasurable,
    Measure.cdf_map _ _ hlaw.aemeasurable]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  have hiff := prodShiftedLogNormal_le_pow_iff hn le_rfl hγ
    (fun i (y : Fin n → ℝ) ↦ y i) x
  simpa only [← prodLogNormal_eq_prodShiftedLogNormal_zero, add_zero, tangentialMean_zero]
    using hiff

/-- Explicit `Q`-function formula for the left-tail rescaled lognormal CDF (`0 < n`, `0 < γ`,
`∑ i, v i ≠ 0`). -/
theorem cdf_leftTailLogNormal_of_pos {n : ℕ} (hn : 0 < n) {m : Fin n → ℝ}
    {v : Fin n → ℝ≥0} (hv : ∑ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    cdf (logNormalMeasure (leftTailMean n m) (leftTailVar n v)) γ =
      1 - gaussianQ ((Real.log γ - Real.log n - (∑ i, m i) / n) /
        (√(∑ i, (v i : ℝ)) / n)) := by
  rw [← cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail hn m v hγ.le,
    cdf_prodLogNormalMeasure_pow_div_eq hn hv hγ,
    left_tail_q_arg_eq hn hγ (∑ i, m i) √(∑ i, (v i : ℝ))]

/-- Complete upper-bound chain for independent lognormal random variables (`0 < n`, `0 ≤ δ`,
`0 ≤ γ`): the sum CDF is bounded above by the shifted-product CDF, which in turn is bounded
above by the rescaled left-tail lognormal CDF
`logNormalMeasure (leftTailMean n m) (leftTailVar n v)`. -/
theorem cdf_sumLogNormalMeasure_le_cdf_leftTail {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) :
    cdf (sumLogNormalMeasure n m v) γ ≤
        cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) ∧
      cdf (prodShiftedLogNormalMeasure n m v δ) ((γ / n + δ) ^ n) ≤
        cdf (logNormalMeasure (leftTailMean n m) (leftTailVar n v)) γ := by
  refine ⟨cdf_sumLogNormalMeasure_le_cdf_prodShiftedLogNormalMeasure hn m v hδ γ, ?_⟩
  rw [← cdf_prodLogNormalMeasure_pow_div_eq_cdf_leftTail hn m v hγ]
  exact cdf_prodShiftedLogNormalMeasure_le_cdf_prodLogNormalMeasure hn m v hδ hγ

/-- For `0 < n`, `0 ≤ δ`, and any `γ ≤ δ ^ n` (in particular any positive `γ ∈ (0, δ ^ n]` when
`0 < δ`), the unscaled product CDF `cdf (prodShiftedLogNormalMeasure n m v δ) γ` vanishes, whereas
the rescaled Gaussian-tail expression `1 - gaussianQ ((Real.log γ - Real.log n - (∑ i, m i) / n) /
(√(∑ i, (v i : ℝ)) / n))` is strictly positive, so the two expressions are unequal. -/
theorem cdf_prodShiftedLogNormalMeasure_ne_leftTail_of_le_pow {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℝ) (v : Fin n → ℝ≥0) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : γ ≤ δ ^ n) :
    cdf (prodShiftedLogNormalMeasure n m v δ) γ ≠
      1 - gaussianQ ((Real.log γ - Real.log n - (∑ i, m i) / n) /
        (√(∑ i, (v i : ℝ)) / n)) := by
  rw [cdf_prodShiftedLogNormalMeasure_of_le hn m v hδ hγ]
  have hpos : 0 < 1 - gaussianQ ((Real.log γ - Real.log n - (∑ i, m i) / n) /
      (√(∑ i, (v i : ℝ)) / n)) :=
    sub_pos.mpr (gaussianQ_lt_one _)
  exact hpos.ne

/-- Concrete positive-threshold witness (`n = 2`, `m = 0`, `v = 1`, `δ = 1 > 0`, `γ = 1 > 0`):
`cdf (prodShiftedLogNormalMeasure 2 0 1 1) 1 = 0`, whereas the rescaled left-tail lognormal CDF
`cdf (logNormalMeasure (leftTailMean 2 0) (leftTailVar 2 1)) 1` equals
`1 - gaussianQ (-√2 * Real.log 2) > 0`. -/
theorem cdf_prodShiftedLogNormalMeasure_two_one_ne_leftTail :
    cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ 0) (fun _ ↦ 1) 1) 1 = 0 ∧
      0 < cdf (logNormalMeasure (leftTailMean 2 (fun _ ↦ 0)) (leftTailVar 2 (fun _ ↦ 1))) 1 ∧
      cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ 0) (fun _ ↦ 1) 1) 1 ≠
        1 - gaussianQ ((Real.log 1 - Real.log (2 : ℕ) -
          (∑ _ : Fin 2, (0 : ℝ)) / (2 : ℕ)) /
          (√(∑ _ : Fin 2, ((1 : ℝ≥0) : ℝ)) / (2 : ℕ))) := by
  have h0 : cdf (prodShiftedLogNormalMeasure 2 (fun _ ↦ 0) (fun _ ↦ 1) 1) 1 = 0 :=
    cdf_prodShiftedLogNormalMeasure_of_le (by decide : 0 < 2) _ _ zero_le_one (by norm_num)
  have hv : ∑ _ : Fin 2, (1 : ℝ≥0) ≠ 0 := by simp
  have hpos : 0 <
      cdf (logNormalMeasure (leftTailMean 2 (fun _ ↦ 0)) (leftTailVar 2 (fun _ ↦ 1))) 1 := by
    rw [cdf_leftTailLogNormal_of_pos (by decide : 0 < 2) hv zero_lt_one]
    exact sub_pos.mpr (gaussianQ_lt_one _)
  exact ⟨h0, hpos, cdf_prodShiftedLogNormalMeasure_ne_leftTail_of_le_pow (by decide : 0 < 2)
    (fun _ ↦ 0) (fun _ ↦ 1) zero_le_one (by norm_num)⟩

end Papers.arxiv_2405_09283
