module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.SpectralContraction
public import PaperLib.Probability.Independence.IIDSample
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_07114.ScalarDecay

/-!
# Random Initialization, Uniform Bounds, and Diagonal Dominance

Formalization of the random-initialization assumption (`dist`), uniform box bounds (`lem5-jan3`),
diagonal lower-bound event probabilities (`lb-diag`), and Appendix B (`unif-hard`) for Das,
Agarwal, Sanghavi, and Dhillon, *Towards Quantifying the Preconditioning Effect of Adam*
(`arXiv:2402.07114v1`, 2024).

## Main declarations

- **Uniform box space**: `unifBoxMeasure`, `isProbabilityMeasure_unifBoxMeasure`,
  `isIIDSample_unifBoxMeasure`, `unifClippedVec`, `measurable_unifClippedVec`,
  `infNorm_unifClippedVec_le`, `unifClippedVec_ae_eq`, `isIIDSample_unifClippedVec`,
  `isUniform_coord_of_isIIDSample_unif`, `ae_abs_le_of_isIIDSample_unif`.
- **Interval tail bounds**: `uniformMeasure_abs_sub_gt_ge`, `uniformMeasure_abs_sub_gt_eq_of_le`.
- **Minimum-coordinate & `lb-diag` probabilities**: `lem5_jan3_tail`, `lem5_jan3`,
  `lb_diag_good_event_prob`, `lb_diag_init_event_prob`.
- **Random initialization & Appendix B**: `RandomInitAssumption`,
  `RandomInitAssumption.infNorm_gHat_le`, `unif_satisfies_randomInit`,
  `abs_gHat_ge_of_isNuDiagDominant`, `approxDiag_unif_min_gHat_bound`,
  `approxDiag_unif_min_gHat_bound_of_le`.

## Source correspondence

- `dist` (`main-adam.tex`, lines 175–180): `RandomInitAssumption` (guarded by `zeta * t ^ theta < d`
  against `0 / 0` at `d = 1, t = 1, zeta = 1`) and `unif_satisfies_randomInit`.
- `lem5-jan3` (`main-adam.tex`, lines 1158–1174): `lem5_jan3_tail` and `lem5_jan3` (generalized by
  omitting `infNorm xStar ≤ B`).
- `lb-diag` (`main-adam.tex`, lines 1201–1214): `lb_diag_good_event_prob`,
  `lb_diag_init_event_prob`.
- `unif-hard` (`main-adam.tex`, lines 614–626): `abs_gHat_ge_of_isNuDiagDominant`,
  `approxDiag_unif_min_gHat_bound`, `approxDiag_unif_min_gHat_bound_of_le`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

/-! ### Canonical uniform box probability space and coordinate bridges -/

section CanonicalUniformSpace

/-- Product uniform probability measure on `Fin d → ℝ` with coordinates i.i.d. on `(-2B, 2B]`. -/
def unifBoxMeasure (d : ℕ) (B : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)

theorem unifBoxMeasure_def (d : ℕ) (B : ℝ) :
    unifBoxMeasure d B =
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-2 * B) (2 * B) := rfl

/-- When `0 < B`, `unifBoxMeasure d B` is a probability measure. -/
theorem isProbabilityMeasure_unifBoxMeasure {d : ℕ} {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (unifBoxMeasure d B) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [unifBoxMeasure_def]
  infer_instance

/-- Coordinate projections on `(Fin d → ℝ, unifBoxMeasure d B)` are i.i.d. uniform on
`(-2B, 2B]`. -/
theorem isIIDSample_unifBoxMeasure {d : ℕ} {B : ℝ} (hB : 0 < B) :
    IsIIDSample (fun i (ω : Fin d → ℝ) ↦ ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) (unifBoxMeasure d B) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine isIIDSample_iff.mpr ⟨?_, fun i ↦ measurable_pi_apply i, fun i ↦ ?_⟩
  · simpa [unifBoxMeasure_def] using
      (iIndepFun_pi (μ := fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-2 * B) (2 * B))
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable)
  · simpa [unifBoxMeasure_def] using
      (measurePreserving_eval
        (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) i).map_eq

/-- Clipped Euclidean embedding sending `ω : Fin d → ℝ` into `[-2B, 2B]^d` in
`EuclideanSpace ℝ (Fin d)` by zeroing coordinates with `|ω i| > 2B`. -/
def unifClippedVec {d : ℕ} (B : ℝ) (ω : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if |ω i| ≤ 2 * B then ω i else 0

theorem unifClippedVec_def {d : ℕ} (B : ℝ) (ω : Fin d → ℝ) :
    unifClippedVec B ω = WithLp.toLp 2 fun i ↦ if |ω i| ≤ 2 * B then ω i else 0 := rfl

@[simp, grind =]
theorem unifClippedVec_apply {d : ℕ} (B : ℝ) (ω : Fin d → ℝ) (i : Fin d) :
    unifClippedVec B ω i = if |ω i| ≤ 2 * B then ω i else 0 := rfl

/-- Measurability of `unifClippedVec B : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_unifClippedVec {d : ℕ} (B : ℝ) : Measurable (unifClippedVec (d := d) B) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp (Measurable.of_eval fun i ↦ ?_)
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
    (measurable_pi_apply i) measurable_const

/-- Pointwise `ℓ_∞` bound `infNorm (unifClippedVec B ω) ≤ 2 * B` for `0 ≤ B`. -/
theorem infNorm_unifClippedVec_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (ω : Fin d → ℝ) :
    infNorm (unifClippedVec B ω) ≤ 2 * B := by
  refine (infNorm_le_iff (by linarith)).mpr fun i ↦ ?_
  rw [unifClippedVec_apply]
  split_ifs with h
  · exact h
  · simpa [abs_zero] using show (0 : ℝ) ≤ 2 * B by linarith

/-- Almost everywhere under `unifBoxMeasure d B`, `unifClippedVec B` agrees with `WithLp.toLp 2`. -/
theorem unifClippedVec_ae_eq {d : ℕ} (B : ℝ) :
    unifClippedVec B =ᵐ[unifBoxMeasure d B] WithLp.toLp 2 := by
  have hae : ∀ i : Fin d, ∀ᵐ ω ∂unifBoxMeasure d B, ω i ∈ Set.Ioc (-2 * B) (2 * B) := fun i ↦
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) i).ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  exact PiLp.ext fun i ↦ by
    simp [unifClippedVec_apply, abs_le.mpr ⟨by linarith [(hω i).1], (hω i).2⟩]

/-- Coordinates of `unifClippedVec B` under `unifBoxMeasure d B` are i.i.d. uniform on
`(-2B, 2B]`. -/
theorem isIIDSample_unifClippedVec {d : ℕ} {B : ℝ} (hB : 0 < B) :
    IsIIDSample (fun i ω ↦ unifClippedVec B ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) (unifBoxMeasure d B) := by
  have hbase := isIIDSample_unifBoxMeasure (d := d) hB
  have hae : ∀ i : Fin d,
      (fun ω : Fin d → ℝ ↦ unifClippedVec B ω i) =ᵐ[unifBoxMeasure d B] (fun ω ↦ ω i) :=
    fun i ↦ (unifClippedVec_ae_eq (d := d) B).mono fun ω hω ↦ congrArg (fun v ↦ v i) hω
  refine isIIDSample_iff.mpr ⟨(iIndepFun_congr hae).mpr hbase.iIndepFun,
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (measurable_unifClippedVec B),
    fun i ↦ by rw [Measure.map_congr (hae i)]; exact hbase.map_eq i⟩

/-- Every coordinate of an i.i.d. uniform vector sample is `MeasureTheory.pdf.IsUniform` on
`Set.Ioc (-2 * B) (2 * B)`. -/
theorem isUniform_coord_of_isIIDSample_unif {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B : ℝ}
    {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P) (i : Fin d) :
    pdf.IsUniform (fun ω ↦ x0 ω i) (Set.Ioc (-2 * B) (2 * B)) P volume :=
  TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure (h.hasLaw i)

/-- Almost surely, every coordinate of an i.i.d. uniform sample satisfies `|x0 ω i| ≤ 2 * B`. -/
theorem ae_abs_le_of_isIIDSample_unif {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {B : ℝ}
    {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P) :
    ∀ᵐ ω ∂P, ∀ i : Fin d, |x0 ω i| ≤ 2 * B := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hnull : TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)
      (Set.Ioc (-2 * B) (2 * B))ᶜ = 0 :=
    ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hpre : P ((fun ω ↦ x0 ω i) ⁻¹' (Set.Ioc (-2 * B) (2 * B))ᶜ) = 0 := by
    rw [← Measure.map_apply (h.measurable i) measurableSet_Ioc.compl, h.map_eq i, hnull]
  exact (ae_iff.mpr hpre).mono fun ω hmem ↦ abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩

end CanonicalUniformSpace

/-! ### Interval tail bounds for `TauCeti.Probability.uniformMeasure` -/

section UniformIntervalBounds

private lemma compl_abs_sub_gt_eq_Icc (w c : ℝ) :
    ({y : ℝ | w < |y - c|} : Set ℝ)ᶜ = Set.Icc (c - w) (c + w) := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Icc, abs_le]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma uniform_compl_ennreal_eq {B w : ℝ} (hB : 0 < B) (hw : 0 ≤ w) :
    (ENNReal.ofReal (2 * B - -2 * B))⁻¹ * ENNReal.ofReal (2 * w) =
      ENNReal.ofReal (w / (2 * B)) := by
  rw [show 2 * B - -2 * B = 4 * B by ring, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul' (mul_nonneg zero_le_two hw)]
  congr 1; field_simp; ring

/-- Lower bound `1 - ENNReal.ofReal (w / (2 * B)) ≤ uniformMeasure (-2 * B) (2 * B) s` for
`s = {y | w < |y - c|}` holding for every center `c : ℝ` whenever `0 < B` and `0 ≤ w`. -/
theorem uniformMeasure_abs_sub_gt_ge {B w c : ℝ} (hB : 0 < B) (hw : 0 ≤ w) :
    1 - ENNReal.ofReal (w / (2 * B)) ≤
      TauCeti.Probability.uniformMeasure (-2 * B) (2 * B) {y : ℝ | w < |y - c|} := by
  let μ := TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hcompl := compl_abs_sub_gt_eq_Icc w c
  have hμ_compl : μ ({y : ℝ | w < |y - c|} : Set ℝ)ᶜ ≤ ENNReal.ofReal (w / (2 * B)) := by
    rw [hcompl, TauCeti.Probability.uniformMeasure_apply, ← uniform_compl_ennreal_eq hB hw]
    gcongr
    exact (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; ring_nf)
  have hprob_compl : μ {y : ℝ | w < |y - c|} = 1 - μ ({y : ℝ | w < |y - c|} : Set ℝ)ᶜ := by
    rw [← prob_compl_eq_one_sub (hcompl ▸ measurableSet_Icc), compl_compl]
  rw [hprob_compl]
  exact tsub_le_tsub_left hμ_compl 1

/-- Exact formula `uniformMeasure (-2 * B) (2 * B) s = 1 - ENNReal.ofReal (w / (2 * B))` for
`s = {y | w < |y - c|}` when `|c| + w ≤ 2 * B`. -/
theorem uniformMeasure_abs_sub_gt_eq_of_le {B w c : ℝ} (hB : 0 < B) (hw : 0 ≤ w)
    (hcw : |c| + w ≤ 2 * B) :
    TauCeti.Probability.uniformMeasure (-2 * B) (2 * B) {y : ℝ | w < |y - c|} =
      1 - ENNReal.ofReal (w / (2 * B)) := by
  let μ := TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hc_abs := abs_le.mp (show |c| ≤ 2 * B - w by linarith)
  have hcompl := compl_abs_sub_gt_eq_Icc w c
  have hIoo_sub : Set.Ioo (c - w) (c + w) ⊆ Set.Icc (c - w) (c + w) ∩ Set.Ioc (-2 * B) (2 * B) :=
    fun y hy ↦ ⟨Set.Ioo_subset_Icc_self hy, by linarith [hy.1, hc_abs.1],
      by linarith [hy.2, hc_abs.2]⟩
  have hvol : volume (Set.Icc (c - w) (c + w) ∩ Set.Ioc (-2 * B) (2 * B)) =
      ENNReal.ofReal (2 * w) := le_antisymm
    ((measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; ring_nf))
    ((by rw [Real.volume_Ioo]; ring_nf : ENNReal.ofReal (2 * w) =
      volume (Set.Ioo (c - w) (c + w))).trans_le (measure_mono hIoo_sub))
  have hprob_compl : μ {y : ℝ | w < |y - c|} = 1 - μ ({y : ℝ | w < |y - c|} : Set ℝ)ᶜ := by
    rw [← prob_compl_eq_one_sub (hcompl ▸ measurableSet_Icc), compl_compl]
  rw [hprob_compl, hcompl, TauCeti.Probability.uniformMeasure_apply, hvol,
    uniform_compl_ennreal_eq hB hw]

end UniformIntervalBounds

/-! ### Minimum-coordinate tail bounds (`lem5-jan3`) and `lb-diag` probabilities -/

section UniformMinCoordAndLBDiag

private lemma exp_neg_div_one_sub_le_pow_one_sub {d : ℕ} [NeZero d] {t : ℝ}
    (ht0 : 0 ≤ t) (htd : t < d) :
    Real.exp (-t / (1 - t / d)) ≤ (1 - t / d) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have h1q : 0 < 1 - t / d := sub_pos.mpr ((div_lt_one hd_pos).mpr htd)
  let a : ℝ := -(t / d) / (1 - t / d)
  have ha1 : a < 1 :=
    lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h1q.le)
      zero_lt_one
  have h1a_inv : 1 / (1 - a) = 1 - t / d := by
    dsimp [a]; field_simp [hd_pos.ne', h1q.ne']; ring
  have hlog : a ≤ Real.log (1 - t / d) := h1a_inv ▸ log_inv_one_sub_ge ha1
  have hmul : -t / (1 - t / d) ≤ Real.log ((1 - t / d) ^ d) := by
    rw [Real.log_pow, show -t / (1 - t / d) = (d : ℝ) * a by
      dsimp [a]; field_simp [hd_pos.ne', h1q.ne']]
    exact mul_le_mul_of_nonneg_left hlog hd_pos.le
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (pow_pos h1q d))

/-- Quantitative tail estimate for `lem5-jan3`: for `t ∈ [0, d)` and any center `xStar`,
`P.real {ω | 2 * t * B / d < min_i |x0 ω i - xStar i|}` is bounded below by `(1 - t / d) ^ d`
and by `Real.exp (-t / (1 - t / d))`. -/
theorem lem5_jan3_tail {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {B : ℝ}
    (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    (xStar : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (htd : t < d) :
    (1 - t / d) ^ d ≤
        P.real {ω | 2 * t * B / d <
          Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} ∧
      Real.exp (-t / (1 - t / d)) ≤
        P.real {ω | 2 * t * B / d <
          Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} := by
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  let w : ℝ := 2 * t * B / d
  let A : Fin d → Set ℝ := fun i ↦ {y : ℝ | w < |y - xStar i|}
  have hA_meas : ∀ i : Fin d, MeasurableSet (A i) := fun i ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  let S : Set Ω := {ω | w < Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|}
  have hprod : P S = ∏ i : Fin d, TauCeti.Probability.uniformMeasure (-2 * B) (2 * B) (A i) := by
    rw [show S = ⋂ i ∈ (Finset.univ : Finset (Fin d)), (fun ω ↦ x0 ω i) ⁻¹' A i by
      ext ω; simp [S, A, Finset.lt_inf'_iff]]
    exact h.measure_biInter_preimage_eq_prod Finset.univ fun i _ ↦ hA_meas i
  have hpow_enn : ENNReal.ofReal ((1 - t / d) ^ d) ≤ P S := by
    rw [ENNReal.ofReal_pow (sub_nonneg.mpr ((div_le_one hd_pos).mpr htd.le)),
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one, hprod]
    calc
      (1 - ENNReal.ofReal (t / d)) ^ d
        = ∏ _ : Fin d, (1 - ENNReal.ofReal (t / d)) := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i : Fin d, TauCeti.Probability.uniformMeasure (-2 * B) (2 * B) (A i) :=
          Finset.prod_le_prod fun i _ ↦
            (show w / (2 * B) = t / d by dsimp [w]; field_simp [hB.ne']) ▸
              uniformMeasure_abs_sub_gt_ge hB (by positivity)
  have hpow_le : (1 - t / d) ^ d ≤ P.real S := by
    have hto := ENNReal.toReal_mono (measure_ne_top P S) hpow_enn
    rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ((div_le_one hd_pos).mpr htd.le)) d),
      ← measureReal_def] at hto
  exact ⟨hpow_le, (exp_neg_div_one_sub_le_pow_one_sub ht0 htd).trans hpow_le⟩

/-- **Minimum coordinate lower bound (`lem5-jan3`)**: for `p ∈ (0, 1)` and
`pTilde := log(1/p) / (1 + log(1/p)/d)`, with probability at least `p` both `∀ i, |x0 ω i| ≤ 2 * B`
and `2 * pTilde * B / d < min_i |x0 ω i - xStar i|` hold. -/
theorem lem5_jan3 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {B : ℝ} (hB : 0 < B)
    {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    (xStar : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let pTilde : ℝ := Real.log (1 / p) / (1 + Real.log (1 / p) / d)
    p ≤ P.real {ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧
      2 * pTilde * B / d < Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} := by
  intro pTilde
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hlog_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp.1 hp.2)
  have hden_pos : 0 < 1 + Real.log (1 / p) / d := by positivity
  have hpTilde_lt_d : pTilde < d := by
    dsimp [pTilde]; rw [div_lt_iff₀ hden_pos]
    nlinarith [show (d : ℝ) * (Real.log (1 / p) / d) = Real.log (1 / p) by
      field_simp [hd_pos.ne']]
  have hae : ({ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧
        2 * pTilde * B / d <
          Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} : Set Ω) =ᵐ[P]
      {ω | 2 * pTilde * B / d <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} := by
    filter_upwards [ae_abs_le_of_isIIDSample_unif h] with ω hω
    exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨hω, hmem⟩⟩
  have hexp_eq : Real.exp (-pTilde / (1 - pTilde / d)) = p := by
    have h1sub : 1 - pTilde / d = 1 / (1 + Real.log (1 / p) / d) := by
      dsimp [pTilde]; field_simp [hd_pos.ne', hden_pos.ne']; ring
    rw [h1sub]; dsimp [pTilde]
    rw [show -(Real.log (1 / p) / (1 + Real.log (1 / p) / d)) / (1 / (1 + Real.log (1 / p) / d)) =
        Real.log p by field_simp [hden_pos.ne']; rw [one_div, Real.log_inv, neg_neg],
      Real.exp_log hp.1]
  rw [measureReal_congr hae, ← hexp_eq]
  exact (lem5_jan3_tail hB h xStar (div_nonneg hlog_pos.le hden_pos.le) hpTilde_lt_d).2

/-- Event probability `≥ 15 / 16` used in `lb-diag`: all coordinates satisfy `|x0 ω i| ≤ 2B` and
`|x0 ω i - xStar i| > B / (8d)`. -/
theorem lb_diag_good_event_prob {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {B : ℝ}
    (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    (15 / 16 : ℝ) ≤
      P.real {ω | (∀ i, B / (8 * d) < |x0 ω i - xStar i|) ∧ ∀ i, |x0 ω i| ≤ 2 * B} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_neZero d)
  have hw_eq : 2 * (1 / 16 : ℝ) * B / d = B / (8 * d) := by ring
  have hae : ({ω | (∀ i, B / (8 * d) < |x0 ω i - xStar i|) ∧ ∀ i, |x0 ω i| ≤ 2 * B} : Set Ω) =ᵐ[P]
      {ω | 2 * (1 / 16 : ℝ) * B / d <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |x0 ω i - xStar i|} := by
    filter_upwards [ae_abs_le_of_isIIDSample_unif h] with ω hω
    simp only [hw_eq, Finset.lt_inf'_iff, Finset.mem_univ, forall_const]
    exact ⟨fun hmem ↦ hmem.1, fun hmem ↦ ⟨hmem, hω⟩⟩
  rw [measureReal_congr hae]
  have hpow := (lem5_jan3_tail hB h xStar (by norm_num) (by linarith : (1 / 16 : ℝ) < d)).1
  have hge : (-2 : ℝ) ≤ -(1 / (16 * (d : ℝ))) := by
    have : 1 / (16 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hb := one_add_mul_le_pow hge d
  have hlin : 1 + (d : ℝ) * (-(1 / (16 * (d : ℝ)))) = 15 / 16 := by
    field_simp [hd_pos.ne']; norm_num
  have hpow_eq : (1 + -(1 / (16 * (d : ℝ)))) ^ d = (1 - (1 / 16 : ℝ) / d) ^ d := by congr 1; ring
  linarith

/-- Initial-coordinate lower-bound event probability for `lb-diag` (`main-adam.tex`, lines
1204–1212): for `2 ≤ d` and `infNorm xStar ≤ B`, with `i0 := ⟨d - 1, _⟩`, the joint event
`∀ i, |x0 ω i| ≤ 2B`, `B ≤ |x0 ω i0 - xStar i0|`, and `∃ j ≠ i0, |x0 ω j - xStar j| ≤ B / d` has
probability at least `(1 / 2) * (1 - exp (-(1 / 2) * (1 - 1 / d)))`. -/
theorem lb_diag_init_event_prob {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d) {B : ℝ}
    (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B) :
    let i0 : Fin d := ⟨d - 1, by omega⟩
    (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ) * (1 - 1 / (d : ℝ)))) ≤
      P.real {ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧ B ≤ |x0 ω i0 - xStar i0| ∧
        ∃ j : Fin d, j ≠ i0 ∧ |x0 ω j - xStar j| ≤ B / d} := by
  intro i0
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  let μ := TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)
  have hprobμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let A0 : Set ℝ := {y : ℝ | B ≤ |y - xStar i0|}
  let Aj : Fin d → Set ℝ := fun j ↦ {y : ℝ | B / d < |y - xStar j|}
  let E1 : Set Ω := (fun ω ↦ x0 ω i0) ⁻¹' A0
  let E2 : Set Ω := ⋂ j ∈ Finset.univ.erase i0, (fun ω ↦ x0 ω j) ⁻¹' Aj j
  have hA0_meas : MeasurableSet A0 :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hAj_meas : ∀ j : Fin d, MeasurableSet (Aj j) := fun j ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hE1E2_meas : MeasurableSet (E1 ∩ E2) := ((h.measurable i0) hA0_meas).inter
    ((Finset.univ.erase i0).measurableSet_biInter fun j _ ↦ (h.measurable j) (hAj_meas j))
  have hae : ({ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧ B ≤ |x0 ω i0 - xStar i0| ∧
        ∃ j : Fin d, j ≠ i0 ∧ |x0 ω j - xStar j| ≤ B / d} : Set Ω) =ᵐ[P] E1 \ (E1 ∩ E2) := by
    filter_upwards [ae_abs_le_of_isIIDSample_unif h] with ω hω
    simp only [E1, E2, A0, Aj, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq,
      not_and, not_forall, not_lt, exists_prop]
    exact ⟨fun ⟨_, h0, j, hne, hj⟩ ↦ ⟨h0, fun _ ↦ ⟨j, hne, hj⟩⟩,
      fun ⟨h0, hex⟩ ↦ ⟨hω, h0, hex h0⟩⟩
  rw [measureReal_congr hae,
    measureReal_sdiff Set.inter_subset_left hE1E2_meas (measure_ne_top P E1)]
  have hPE1 : P.real E1 = μ.real A0 := by
    rw [measureReal_def, ← Measure.map_apply (h.measurable i0) hA0_meas, h.map_eq i0,
      ← measureReal_def]
  have hE1E2_eq : E1 ∩ E2 = ⋂ i ∈ (Finset.univ : Finset (Fin d)),
      (fun ω ↦ x0 ω i) ⁻¹' (if i = i0 then A0 else Aj i) := by
    ext ω
    simp only [E1, E2, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨h0, hrest⟩ i _ ↦ by by_cases hi : i = i0 <;> simp [hi, h0, hrest],
      fun hall ↦ ⟨by simpa using hall i0 trivial, fun j hj ↦ by simpa [hj] using hall j trivial⟩⟩
  have hPE1E2 : P.real (E1 ∩ E2) = μ.real A0 * ∏ j ∈ Finset.univ.erase i0, μ.real (Aj j) := by
    rw [hE1E2_eq, measureReal_def, h.measure_biInter_preimage_eq_prod Finset.univ fun i _ ↦ by
      split_ifs; exacts [hA0_meas, hAj_meas i]]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hprod : (∏ j ∈ Finset.univ.erase i0, μ (if j = i0 then A0 else Aj j)) =
        ∏ j ∈ Finset.univ.erase i0, μ (Aj j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    simp only [↓reduceIte]
    change (μ A0 * ∏ j ∈ Finset.univ.erase i0, μ (if j = i0 then A0 else Aj j)).toReal = _
    rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_prod]
    simp only [measureReal_def]
  rw [hPE1, hPE1E2, show μ.real A0 - μ.real A0 * ∏ j ∈ Finset.univ.erase i0, μ.real (Aj j) =
      μ.real A0 * (1 - ∏ j ∈ Finset.univ.erase i0, μ.real (Aj j)) by ring]
  have hA0_ge : (1 / 2 : ℝ) ≤ μ.real A0 := by
    have hge := uniformMeasure_abs_sub_gt_ge (c := xStar i0) hB hB.le
    rw [show B / (2 * B) = 1 / 2 by field_simp [hB.ne']] at hge
    have hto := ENNReal.toReal_mono (measure_ne_top μ A0)
      (hge.trans (measure_mono fun _ hy ↦ show B ≤ |_ - xStar i0| from le_of_lt hy))
    rw [← measureReal_def, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (by norm_num)] at hto
    linarith
  have hAj_eq : ∀ j ∈ Finset.univ.erase i0, μ.real (Aj j) = 1 - 1 / (2 * (d : ℝ)) := fun j _ ↦ by
    have hj_abs : |xStar j| + B / d ≤ 2 * B :=
      (add_le_add ((abs_apply_le_infNorm xStar j).trans hxStar)
        (div_le_self hB.le (by linarith))).trans_eq (by ring)
    have heq := uniformMeasure_abs_sub_gt_eq_of_le (c := xStar j) hB (by positivity) hj_abs
    rw [show (B / d) / (2 * B) = 1 / (2 * (d : ℝ)) by field_simp [hB.ne', hd_pos.ne']] at heq
    have hle1 : 1 / (2 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [measureReal_def, heq, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hle1)
      ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)]
  have hprod_le_exp : ∏ j ∈ Finset.univ.erase i0, μ.real (Aj j) ≤
      Real.exp (-(1 / 2 : ℝ) * (1 - 1 / (d : ℝ))) := by
    rw [Finset.prod_congr rfl hAj_eq, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have h1 : 1 - 1 / (2 * (d : ℝ)) ≤ Real.exp (-(1 / (2 * (d : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * (d : ℝ))))]
    have hpow :=
      pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) h1 (d - 1)
    rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one,
      show ((d : ℝ) - 1) * (-(1 / (2 * (d : ℝ)))) = -(1 / 2 : ℝ) * (1 - 1 / (d : ℝ)) by
        field_simp [hd_pos.ne']] at hpow
    exact hpow
  have hsub_nn : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ) * (1 - 1 / (d : ℝ))) := by
    have : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(1 / 2 : ℝ) * (1 - 1 / (d : ℝ)) ≤ 0)]
  exact mul_le_mul hA0_ge (by linarith) hsub_nn (by positivity)

end UniformMinCoordAndLBDiag

/-! ### Random initialization assumption (`dist`) and Appendix B (`unif-hard`) -/

section RandomInitAndApproxDiag

/-- Random initialization assumption (`dist`, `main-adam.tex`, lines 175–178) with domain guard
`zeta * t ^ theta < d` preventing zero division at `d = 1, t = 1, zeta = 1`. -/
def RandomInitAssumption {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (B theta zeta : ℝ) (P : Measure Ω) (x0 : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧ 0 < B ∧ theta ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ zeta ∧ Measurable x0 ∧
    infNorm ((diagInv Q * Q).toEuclideanLin xStar) ≤ B ∧
    (∀ ω, infNorm ((diagInv Q * Q).toEuclideanLin (x0 ω)) ≤ 2 * B) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, zeta * t ^ theta < (d : ℝ) →
      Real.exp (-(zeta * t ^ theta) / (1 - zeta * t ^ theta / d)) ≤
        P.real {ω | 2 * t * B / d <
          Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|}

theorem randomInitAssumption_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (B theta zeta : ℝ) (P : Measure Ω) (x0 : Ω → EuclideanSpace ℝ (Fin d)) :
    RandomInitAssumption Q xStar B theta zeta P x0 =
      (IsProbabilityMeasure P ∧ 0 < B ∧ theta ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ zeta ∧ Measurable x0 ∧
        infNorm ((diagInv Q * Q).toEuclideanLin xStar) ≤ B ∧
        (∀ ω, infNorm ((diagInv Q * Q).toEuclideanLin (x0 ω)) ≤ 2 * B) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, zeta * t ^ theta < (d : ℝ) →
          Real.exp (-(zeta * t ^ theta) / (1 - zeta * t ^ theta / d)) ≤
            P.real {ω | 2 * t * B / d <
              Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|}) := rfl

@[simp, grind =]
theorem randomInitAssumption_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {B theta zeta : ℝ} {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)} :
    RandomInitAssumption Q xStar B theta zeta P x0 ↔
      IsProbabilityMeasure P ∧ 0 < B ∧ theta ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ zeta ∧ Measurable x0 ∧
        infNorm ((diagInv Q * Q).toEuclideanLin xStar) ≤ B ∧
        (∀ ω, infNorm ((diagInv Q * Q).toEuclideanLin (x0 ω)) ≤ 2 * B) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, zeta * t ^ theta < (d : ℝ) →
          Real.exp (-(zeta * t ^ theta) / (1 - zeta * t ^ theta / d)) ≤
            P.real {ω | 2 * t * B / d <
              Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|} :=
  Iff.rfl

namespace RandomInitAssumption

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
  {Q : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {B theta zeta : ℝ} {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}

theorem isProbabilityMeasure (h : RandomInitAssumption Q xStar B theta zeta P x0) :
    IsProbabilityMeasure P := h.1
theorem b_pos (h : RandomInitAssumption Q xStar B theta zeta P x0) : 0 < B := h.2.1
theorem theta_mem_Ioc (h : RandomInitAssumption Q xStar B theta zeta P x0) :
    theta ∈ Set.Ioc (0 : ℝ) 1 := h.2.2.1
theorem one_le_zeta (h : RandomInitAssumption Q xStar B theta zeta P x0) : 1 ≤ zeta := h.2.2.2.1
theorem measurable (h : RandomInitAssumption Q xStar B theta zeta P x0) :
    Measurable x0 := h.2.2.2.2.1
theorem infNorm_xStar_le (h : RandomInitAssumption Q xStar B theta zeta P x0) :
    infNorm ((diagInv Q * Q).toEuclideanLin xStar) ≤ B := h.2.2.2.2.2.1
theorem infNorm_x0_le (h : RandomInitAssumption Q xStar B theta zeta P x0) (ω : Ω) :
    infNorm ((diagInv Q * Q).toEuclideanLin (x0 ω)) ≤ 2 * B := h.2.2.2.2.2.2.1 ω
theorem tail_prob_ge (h : RandomInitAssumption Q xStar B theta zeta P x0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (htd : zeta * t ^ theta < (d : ℝ)) :
    Real.exp (-(zeta * t ^ theta) / (1 - zeta * t ^ theta / d)) ≤
      P.real {ω | 2 * t * B / d <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|} :=
  h.2.2.2.2.2.2.2 t ht htd

end RandomInitAssumption

private lemma infNorm_sub_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    infNorm (u - v) ≤ infNorm u + infNorm v := by
  rw [infNorm_def, infNorm_def, infNorm_def]; exact norm_sub_le u.ofLp v.ofLp

/-- Identity `gHat Q xStar x = (diagInv Q * Q).toEuclideanLin (x - xStar)`. -/
theorem gHat_eq_diagInv_mul_toEuclideanLin {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gHat Q xStar x = (diagInv Q * Q).toEuclideanLin (x - xStar) := by
  rw [toLpLin_mul_same, LinearMap.comp_apply, ← quadGrad_def]; rfl

/-- From `RandomInitAssumption`, `infNorm (gHat Q xStar (x0 ω)) ≤ 3 * B` pointwise. -/
theorem RandomInitAssumption.infNorm_gHat_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {B theta zeta : ℝ} {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : RandomInitAssumption Q xStar B theta zeta P x0) (ω : Ω) :
    infNorm (gHat Q xStar (x0 ω)) ≤ 3 * B := by
  rw [gHat_eq_diagInv_mul_toEuclideanLin, map_sub]
  exact (infNorm_sub_le _ _).trans (by linarith [h.infNorm_x0_le ω, h.infNorm_xStar_le])

/-- For a diagonal matrix with nonzero entries, `diagInv (diagonal lam) * diagonal lam` acts as
the identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem diagInv_mul_diagonal_toEuclideanLin {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (diagInv (diagonal lam) * diagonal lam).toEuclideanLin x = x := by
  refine PiLp.ext fun i ↦ ?_
  have h1 : (diagInv (diagonal lam) * diagonal lam).toEuclideanLin x = gHat (diagonal lam) 0 x := by
    rw [gHat_eq_diagInv_mul_toEuclideanLin, sub_zero]
  rw [h1, gHat_apply, quadGrad_apply, WithLp.ofLp_zero, sub_zero, mulVec_diagonal,
    diagonal_apply_eq]
  exact mul_div_cancel_left₀ (x i) (hlam i)

/-- For a diagonal matrix with nonzero entries, `gHat (diagonal lam) xStar x = x - xStar`. -/
theorem gHat_diagonal {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, lam i ≠ 0)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    gHat (diagonal lam) xStar x = x - xStar := by
  refine PiLp.ext fun i ↦ ?_
  rw [gHat_apply, quadGrad_apply, mulVec_diagonal, diagonal_apply_eq, PiLp.sub_apply]
  exact mul_div_cancel_left₀ (x i - xStar i) (hlam i)

/-- Canonical clipped uniform box initialization `(unifBoxMeasure d B, unifClippedVec B)` satisfies
`RandomInitAssumption (diagonal lam) xStar B 1 1` whenever `∀ i, 0 < lam i` and
`infNorm xStar ≤ B`. -/
theorem unif_satisfies_randomInit {d : ℕ} [NeZero d] {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {xStar : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 < B) (hxStar : infNorm xStar ≤ B) :
    RandomInitAssumption (diagonal lam) xStar B 1 1 (unifBoxMeasure d B) (unifClippedVec B) := by
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam i).ne'
  refine ⟨isProbabilityMeasure_unifBoxMeasure hB, hB, ⟨zero_lt_one, le_rfl⟩, le_rfl,
    measurable_unifClippedVec B, ?_, ?_, ?_⟩
  · rwa [diagInv_mul_diagonal_toEuclideanLin hlam_ne]
  · intro ω; rw [diagInv_mul_diagonal_toEuclideanLin hlam_ne]
    exact infNorm_unifClippedVec_le hB.le ω
  · intro t ht htd
    rw [Real.rpow_one, one_mul] at htd ⊢
    simp_rw [gHat_diagonal hlam_ne, PiLp.sub_apply]
    exact (lem5_jan3_tail hB (isIIDSample_unifClippedVec hB) xStar ht.1 htd).2

/-- Deterministic coordinatewise bound (`unif-hard`, `main-adam.tex`, lines 616–618): for
`Q.PosDef` and `IsNuDiagDominant ν Q`,
`|x i - xStar i| - ν * infNorm (x - xStar) ≤ |gHat Q xStar x i|`. -/
theorem abs_gHat_ge_of_isNuDiagDominant {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q)
    (xStar x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - xStar i| - ν * infNorm (x - xStar) ≤ |gHat Q xStar x i| := by
  let z : EuclideanSpace ℝ (Fin d) := x - xStar
  have hq_pos : 0 < Q i i := hQ.diag_pos
  have hsplit : (Q *ᵥ z.ofLp) i = Q i i * z i + ∑ j ∈ Finset.univ.erase i, Q i j * z j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Q i j * z j) (Finset.mem_univ i)).symm
  have hg_eq : gHat Q xStar x i = z i + (∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i := by
    rw [gHat_apply, quadGrad_apply, show x.ofLp - xStar.ofLp = z.ofLp from rfl, hsplit,
      add_div, mul_div_cancel_left₀ (z i) hq_pos.ne']
  have hrem_le : |(∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i| ≤ ν * infNorm z := by
    rw [abs_div, abs_of_pos hq_pos]
    have hsum_le : |∑ j ∈ Finset.univ.erase i, Q i j * z j| ≤
        (∑ j ∈ Finset.univ.erase i, |Q i j|) * infNorm z := by
      calc |∑ j ∈ Finset.univ.erase i, Q i j * z j|
          ≤ ∑ j ∈ Finset.univ.erase i, |Q i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, |Q i j| * |z j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |Q i j| * infNorm z :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_apply_le_infNorm z j)
              (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, |Q i j|) * infNorm z := (Finset.sum_mul _ _ _).symm
    have hoff : ∑ j ∈ Finset.univ.erase i, |Q i j| ≤ ν * Q i i := by
      simpa only [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos hq_pos] using
        hdom.offDiagRowSum_le i
    exact (div_le_div_of_nonneg_right
      (hsum_le.trans (mul_le_mul_of_nonneg_right hoff (infNorm_nonneg z))) hq_pos.le).trans_eq
      (by field_simp [hq_pos.ne'])
  have h1 := abs_add_le (gHat Q xStar x i) (-((∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i))
  rw [show gHat Q xStar x i + -((∑ j ∈ Finset.univ.erase i, Q i j * z j) / Q i i) = z i by
    rw [hg_eq]; ring, abs_neg] at h1
  change |z i| - ν * infNorm z ≤ |gHat Q xStar x i|
  linarith

/-- Appendix B (`unif-hard`, `main-adam.tex`, lines 614–625): for `Q.PosDef`,
`IsNuDiagDominant ν Q`, `infNorm xStar ≤ B`, i.i.d. uniform initialization `x0`, and `p ∈ (0, 1)`,
with probability at least `p` both `∀ i, |x0 ω i| ≤ 2B` and
`(2 * pTilde / d - 3 * ν) * B < min_i |gHat Q xStar (x0 ω) i|` hold. -/
theorem approxDiag_unif_min_gHat_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ} (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q)
    {B : ℝ} (hB : 0 < B) {P : Measure Ω} {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let pTilde : ℝ := Real.log (1 / p) / (1 + Real.log (1 / p) / d)
    p ≤ P.real {ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧
      (2 * pTilde / d - 3 * ν) * B <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|} := by
  intro pTilde
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  refine (lem5_jan3 hB h xStar hp).trans (measureReal_mono ?_ (measure_ne_top P _))
  intro ω ⟨hω, hmin⟩
  refine ⟨hω, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_⟩
  have hz_inf : infNorm (x0 ω - xStar) ≤ 3 * B :=
    (infNorm_sub_le _ _).trans (by linarith [(infNorm_le_iff (by linarith)).mpr hω, hxStar])
  have hg := abs_gHat_ge_of_isNuDiagDominant hQ hdom xStar (x0 ω) i
  have hnu : ν * infNorm (x0 ω - xStar) ≤ ν * (3 * B) :=
    mul_le_mul_of_nonneg_left hz_inf hdom.nonneg
  have hi := (Finset.lt_inf'_iff Finset.univ_nonempty).mp hmin i (Finset.mem_univ i)
  linarith [show (2 * pTilde / d - 3 * ν) * B = 2 * pTilde * B / d - ν * (3 * B) by ring]

/-- Specialization of `approxDiag_unif_min_gHat_bound` to `ν ≤ 1 / (3 * d)` (`main-adam.tex`, line
624): `(2 * pTilde - 1) * B / d < min_i |gHat Q xStar (x0 ω) i|` holds with probability `≥ p`. -/
theorem approxDiag_unif_min_gHat_bound_of_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ} (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q)
    (hν : ν ≤ 1 / (3 * (d : ℝ))) {B : ℝ} (hB : 0 < B) {P : Measure Ω}
    {x0 : Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsIIDSample (fun i ω ↦ x0 ω i)
      (TauCeti.Probability.uniformMeasure (-2 * B) (2 * B)) P)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : infNorm xStar ≤ B)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let pTilde : ℝ := Real.log (1 / p) / (1 + Real.log (1 / p) / d)
    p ≤ P.real {ω | (∀ i, |x0 ω i| ≤ 2 * B) ∧
      (2 * pTilde - 1) * B / d <
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ |gHat Q xStar (x0 ω) i|} := by
  intro pTilde
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure_left
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_neZero d)
  refine (approxDiag_unif_min_gHat_bound hQ hdom hB h hxStar hp).trans
    (measureReal_mono ?_ (measure_ne_top P _))
  intro ω ⟨hω, hmin⟩
  refine ⟨hω, lt_of_le_of_lt ?_ hmin⟩
  have h3ν : 3 * ν ≤ 1 / (d : ℝ) :=
    (mul_le_mul_of_nonneg_left hν (by norm_num)).trans_eq (by field_simp [hd_pos.ne'])
  rw [show (2 * pTilde - 1) * B / d = (2 * pTilde / d - 1 / (d : ℝ)) * B by
    field_simp [hd_pos.ne']]
  exact mul_le_mul_of_nonneg_right (by linarith) hB.le

end RandomInitAndApproxDiag

end Papers.arxiv_2402_07114
