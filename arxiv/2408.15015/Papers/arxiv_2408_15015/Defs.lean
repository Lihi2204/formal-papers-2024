module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Defs

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Channels, Rate-Distortion-Perception Functions, and the Five-Point Property

Single-letter discrete channels, relative entropy, mutual information, the rate-distortion-
perception function (RDPF), and Csiszár–Tusnády five-point alternating minimization optimality on
canonical `InformationTheory` carriers (`DiscreteChannel`, `PMF.mix`, `channelMix`,
`channelJointPMF`, `channelOutputPMF`, `expectedDistortion`, `channelMutualInfoNat`).

## Main declarations
* `channelMatrix`, `channelKL`, `channelMutualInfoENN`, `toReal_channelMutualInfoENN`,
  `channelMutualInfoENN_eq_channelKL_outputPMF`, `channelKL_eq_channelMutualInfoENN_add_klDiv`,
  `klDiv_mix_right_le`, `channelMutualInfoENN_channelMix_le`, `channelKL_ne_top`,
  `channelMutualInfoENN_ne_top`, `channelKL_eq_channelMutualInfoENN_iff`,
  `channelKL_toReal_eq_sum`, `channelMutualInfoNat_channelMix_lt`.
* `rdpfFeasibleSet`, `rdpf`, `rdpfReal`, `exists_achiever_rdpf`, `rdpf_anti`, `rdpfReal_anti`,
  `rdpf_convex`, `rdpfReal_convex`, `channelMix_mem_rdpfFeasibleSet`,
  `pure_not_always_mem_rdpfFeasibleSet`, `pure_mem_rdpfFeasibleSet_iff`,
  `pure_mem_rdpfFeasibleSet_of_diag_zero`, `rdpfFeasibleSet_mono_div`, `rdpf_mono_div`,
  `rdpfReal_mono_div`.
* `HasFivePointProperty`, `antitone_of_alternating_min`, `tendsto_iInf_of_hasFivePointProperty`.

## Source correspondence (`main.tex`)
* Section II-A (`lines 130–184`), `\label{def:rdpf}`: channel/marginal/distortion/mutual-information
  identities, `rdpfFeasibleSet`, `rdpf`, `rdpfReal`, `exists_achiever_rdpf`, variational golden
  identity, and finite-sum `channelKL` formula.
* `\label{remark:1}` (`lines 185–187`): `rdpfFeasibleSet_mono`, `rdpf_anti`, `rdpfReal_anti`,
  `rdpfFeasibleSet_convex_nonempty`, `rdpf_convex`, `rdpfReal_convex`, `klDiv_mix_right_le`.
* `\label{remark:2}` (`lines 188–189`): `channelMutualInfoENN_channelMix_le`,
  `channelMutualInfoNat_channelMix_lt`, `channelMix_mem_rdpfFeasibleSet`, and identity-channel
  theorems.
* `\label{lemma: RDP_Perception_upperbound}` (`lines 808–821`): `rdpfFeasibleSet_mono_div`,
  `rdpf_mono_div`, `rdpfReal_mono_div`.
* `\label{sec: AM and BA-type algorithms}` (`lines 256–277`): `HasFivePointProperty`,
  `antitone_of_alternating_min`, `tendsto_iInf_of_hasFivePointProperty`.

## Formalization notes
* In `\label{remark:2}` (`main.tex` line 189), `PMF.pure` fails feasibility when diagonal distortion
  is positive (`pure_not_always_mem_rdpfFeasibleSet`); repaired in `pure_mem_rdpfFeasibleSet_iff`
  and `pure_mem_rdpfFeasibleSet_of_diag_zero`. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Channel Matrix, Relative Entropy, Mutual Information, and Strict Convexity -/

section ChannelDefs
variable {X : Type*}

/-- Column-stochastic transition matrix $M_{y, x} = Q(y \mid x)$ of
`Q : DiscreteChannel X X`. -/
def channelMatrix (Q : DiscreteChannel X X) : Matrix X X ℝ := Matrix.of fun y x ↦ (Q x y).toReal

/-- Definitional unfolding of `channelMatrix`. -/
theorem channelMatrix_def (Q : DiscreteChannel X X) :
    channelMatrix Q = Matrix.of fun y x ↦ (Q x y).toReal := by rfl

/-- Entrywise evaluation of `channelMatrix Q` at row `y` and column `x`. -/
@[simp, grind =] theorem channelMatrix_apply (Q : DiscreteChannel X X) (y x : X) :
    channelMatrix Q y x = (Q x y).toReal := by rfl

/-- Every entry of `channelMatrix Q` is nonnegative. -/
theorem channelMatrix_nonneg (Q : DiscreteChannel X X) (y x : X) : 0 ≤ channelMatrix Q y x :=
  ENNReal.toReal_nonneg

/-- On a finite alphabet $X$, every column of `channelMatrix Q` sums to $1$. -/
theorem sum_channelMatrix_col [Fintype X] (Q : DiscreteChannel X X) (x : X) :
    ∑ y : X, channelMatrix Q y x = 1 := (Q x).sum_toReal_eq_one

private lemma channelOutputPMF_ne_zero_of_pos [Finite X] {p_X : PMF X} {Q : DiscreteChannel X X}
    {x y : X} (hp : p_X x ≠ 0) (hQ : Q x y ≠ 0) : channelOutputPMF p_X Q y ≠ 0 := by
  let _ : Fintype X := Fintype.ofFinite X; intro h0
  have hle : p_X x * Q x y ≤ channelOutputPMF p_X Q y := by
    rw [channelOutputPMF_apply_fintype]
    exact Finset.single_le_sum (f := fun x' ↦ p_X x' * Q x' y) (fun _ _ ↦ zero_le)
      (Finset.mem_univ x)
  exact mul_ne_zero hp hQ (le_antisymm (hle.trans_eq h0) (by positivity))
end ChannelDefs

section ChannelInfoMeasurable
variable {X : Type*} [MeasurableSpace X]

/-- Relative entropy $D_{\mathrm{KL}}(p_X Q \Vert p_X \otimes h)$ for $h : \mathrm{PMF}\,X$. -/
def channelKL (p_X : PMF X) (Q : DiscreteChannel X X) (h : PMF X) : ℝ≥0∞ :=
  klDiv (channelJointPMF p_X Q).toMeasure (p_X.toMeasure.prod h.toMeasure)

/-- Definitional unfolding of `channelKL`. -/
theorem channelKL_def (p_X : PMF X) (Q : DiscreteChannel X X) (h : PMF X) :
    channelKL p_X Q h =
      klDiv (channelJointPMF p_X Q).toMeasure (p_X.toMeasure.prod h.toMeasure) := by rfl

/-- Extended-nonnegative mutual information $I(p_X, Q) = I(p_X Q) \in [0, \infty]$. -/
def channelMutualInfoENN (p_X : PMF X) (Q : DiscreteChannel X X) : ℝ≥0∞ :=
  mutualInfo (channelJointPMF p_X Q).toMeasure

/-- Definitional unfolding of `channelMutualInfoENN`. -/
theorem channelMutualInfoENN_def (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoENN p_X Q = mutualInfo (channelJointPMF p_X Q).toMeasure := by rfl

private lemma channelJointPMF_toMeasure_fst (p_X : PMF X) (Q : DiscreteChannel X X) :
    (channelJointPMF p_X Q).toMeasure.fst = p_X.toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]

private lemma channelJointPMF_toMeasure_snd (p_X : PMF X) (Q : DiscreteChannel X X) :
    (channelJointPMF p_X Q).toMeasure.snd = (channelOutputPMF p_X Q).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]

/-- Mutual information $I(p_X, Q)$ equals $D_{\mathrm{KL}}(p_X Q \Vert p_X \otimes q_Y)$. -/
theorem channelMutualInfoENN_eq_channelKL_outputPMF (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoENN p_X Q = channelKL p_X Q (channelOutputPMF p_X Q) := by
  rw [channelMutualInfoENN_def, mutualInfo_def, channelKL_def, channelJointPMF_toMeasure_fst,
    channelJointPMF_toMeasure_snd]

/-- **Variational golden identity**: $D_{\mathrm{KL}}(p_X Q \Vert p_X \otimes h) =
I(p_X, Q) + D_{\mathrm{KL}}(q_Y \Vert h)$. -/
theorem channelKL_eq_channelMutualInfoENN_add_klDiv (p_X : PMF X) (Q : DiscreteChannel X X)
    (h : PMF X) :
    channelKL p_X Q h =
      channelMutualInfoENN p_X Q + klDiv (channelOutputPMF p_X Q).toMeasure h.toMeasure := by
  rw [channelKL_def, ← channelJointPMF_toMeasure_fst p_X Q,
    klDiv_fst_prod_eq_mutualInfo_add (channelJointPMF p_X Q).toMeasure h.toMeasure,
    channelJointPMF_toMeasure_snd, ← channelMutualInfoENN_def]

/-- Convexity of KL divergence in its second PMF argument under `PMF.mix`. -/
theorem klDiv_mix_right_le {a b : ℝ≥0} (hab : a + b = 1) (p q₁ q₂ : PMF X) :
    klDiv p.toMeasure (q₁.mix hab q₂).toMeasure ≤
      (a : ℝ≥0∞) * klDiv p.toMeasure q₁.toMeasure +
        (b : ℝ≥0∞) * klDiv p.toMeasure q₂.toMeasure := by
  have hp : a • p.toMeasure + b • p.toMeasure = p.toMeasure := by
    rw [← add_smul, hab, one_smul]
  conv_lhs => rw [PMF.toMeasure_mix, ← hp]
  exact klDiv_smul_add_smul_le_add hab

/-- Extended-nonnegative mutual information `Q ↦ channelMutualInfoENN p_X Q` is convex. -/
theorem channelMutualInfoENN_channelMix_le {a b : ℝ≥0} (hab : a + b = 1) (p_X : PMF X)
    (Q₁ Q₂ : DiscreteChannel X X) :
    channelMutualInfoENN p_X (channelMix hab Q₁ Q₂) ≤
      (a : ℝ≥0∞) * channelMutualInfoENN p_X Q₁ + (b : ℝ≥0∞) * channelMutualInfoENN p_X Q₂ := by
  rw [channelMutualInfoENN_eq_channelKL_outputPMF, channelMutualInfoENN_eq_channelKL_outputPMF,
    channelMutualInfoENN_eq_channelKL_outputPMF, channelKL_def, channelKL_def, channelKL_def,
    channelJointPMF_channelMix, PMF.toMeasure_mix, channelOutputPMF_channelMix, PMF.toMeasure_mix,
    Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
  exact klDiv_smul_add_smul_le_add hab
end ChannelInfoMeasurable

section ChannelInfoFinite
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma channelJointPMF_ac_prod {p_X : PMF X} {Q : DiscreteChannel X X} {h : PMF X}
    (hsupp : ∀ x y, p_X x ≠ 0 → Q x y ≠ 0 → h y ≠ 0) :
    (channelJointPMF p_X Q).toMeasure ≪ p_X.toMeasure.prod h.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hprod0 : (p_X.toMeasure.prod h.toMeasure) {z} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hz)) hs
  rw [show ({z} : Set (X × X)) = {z.1} ×ˢ {z.2} by ext ⟨a, b⟩; simp [Prod.ext_iff],
    Measure.prod_prod, p_X.toMeasure_apply_singleton z.1 (measurableSet_singleton z.1),
    h.toMeasure_apply_singleton z.2 (measurableSet_singleton z.2), mul_eq_zero] at hprod0
  rw [(channelJointPMF p_X Q).toMeasure_apply_singleton z (measurableSet_singleton z),
    channelJointPMF_apply]; rcases hprod0 with hp0 | hh0; · simp [hp0]
  by_cases hp0 : p_X z.1 = 0; · simp [hp0]
  exact mul_eq_zero_of_right _ (by by_contra hQne; exact hsupp z.1 z.2 hp0 hQne hh0)

/-- `channelKL p_X Q h ≠ ⊤` whenever $h$ is positive on all active outputs of $(p_X, Q)$. -/
theorem channelKL_ne_top {p_X : PMF X} {Q : DiscreteChannel X X} {h : PMF X}
    (hsupp : ∀ x y, p_X x ≠ 0 → Q x y ≠ 0 → h y ≠ 0) : channelKL p_X Q h ≠ ⊤ := by
  rw [channelKL_def]; exact klDiv_ne_top (channelJointPMF_ac_prod hsupp) Integrable.of_finite

/-- On a finite measurable singleton space $X$, `channelMutualInfoENN p_X Q` is always finite. -/
theorem channelMutualInfoENN_ne_top (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoENN p_X Q ≠ ⊤ := by
  rw [channelMutualInfoENN_eq_channelKL_outputPMF]
  exact channelKL_ne_top fun _ _ hp hQ ↦ channelOutputPMF_ne_zero_of_pos hp hQ

/-- `channelKL p_X Q h = channelMutualInfoENN p_X Q` iff $h = \mathrm{channelOutputPMF}\,p_X\,Q$. -/
theorem channelKL_eq_channelMutualInfoENN_iff (p_X : PMF X) (Q : DiscreteChannel X X) (h : PMF X) :
    channelKL p_X Q h = channelMutualInfoENN p_X Q ↔ h = channelOutputPMF p_X Q := by
  rw [channelKL_def, channelMutualInfoENN_def, ← channelJointPMF_toMeasure_fst p_X Q,
    klDiv_fst_prod_eq_mutualInfo_iff (channelMutualInfoENN_ne_top p_X Q),
    channelJointPMF_toMeasure_snd, PMF.toMeasure_inj]
end ChannelInfoFinite

section ChannelInfoFintype
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Bridge between `(channelMutualInfoENN p_X Q).toReal` and canonical
`InformationTheory.channelMutualInfoNat p_X Q`. -/
theorem toReal_channelMutualInfoENN (p_X : PMF X) (Q : DiscreteChannel X X) :
    (channelMutualInfoENN p_X Q).toReal = channelMutualInfoNat p_X Q :=
  toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p_X Q

/-- Finite-sum formula for `(channelKL p_X Q h).toReal` when $h$ dominates active outputs. -/
theorem channelKL_toReal_eq_sum {p_X : PMF X} {Q : DiscreteChannel X X} {h : PMF X}
    (hsupp : ∀ x y, p_X x ≠ 0 → Q x y ≠ 0 → h y ≠ 0) :
    channelKL p_X Q h ≠ ⊤ ∧ (channelKL p_X Q h).toReal = ∑ x : X, ∑ y : X,
      (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (h y).toReal) := by
  refine ⟨channelKL_ne_top hsupp, ?_⟩
  set μJ := (channelJointPMF p_X Q).toMeasure; set μR := p_X.toMeasure.prod h.toMeasure
  rw [channelKL_def, toReal_klDiv_of_measure_eq (channelJointPMF_ac_prod hsupp) (by simp),
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_; simp only [smul_eq_mul]
  have hJ_real : μJ.real {(x, y)} = (p_X x).toReal * (Q x y).toReal := by
    rw [Measure.real,
      (channelJointPMF p_X Q).toMeasure_apply_singleton _ (measurableSet_singleton _),
      channelJointPMF_apply, ENNReal.toReal_mul]
  rw [hJ_real]; by_cases hp : p_X x = 0; · simp [hp]
  by_cases hQ : Q x y = 0; · simp [hQ]
  have hR_ne : μR {(x, y)} ≠ 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      p_X.toMeasure_apply_singleton x (measurableSet_singleton x),
      h.toMeasure_apply_singleton y (measurableSet_singleton y)]
    exact mul_ne_zero hp (hsupp x y hp hQ)
  rw [Measure.llr_eq_log_real_div_real_singleton μJ μR (x, y) hR_ne (measure_ne_top μR _), hJ_real,
    PMF.real_prod_toMeasure_singleton p_X h x y,
    mul_div_mul_left _ _ (ENNReal.toReal_pos hp (p_X.apply_ne_top x)).ne']
  · exact measurableSet_singleton x
  · exact measurableSet_singleton y
end ChannelInfoFintype

section ChannelStrictConvex
private lemma mul_log_div_eq_klFun_expr {u w : ℝ} (hu : 0 ≤ u) (hw : 0 < w) :
    u * Real.log (u / w) = w * klFun (u / w) - w + u := by
  rcases hu.eq_or_lt with rfl | _; · simp [klFun_zero]
  rw [klFun_apply]; have := hw.ne'; field_simp; ring

private lemma mix_log_div_lt {u₁ u₂ w s₁ s₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hw : 0 < w)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1) (hne : u₁ ≠ u₂) :
    (s₁ * u₁ + s₂ * u₂) * Real.log ((s₁ * u₁ + s₂ * u₂) / w) <
      s₁ * (u₁ * Real.log (u₁ / w)) + s₂ * (u₂ * Real.log (u₂ / w)) := by
  have hcomb : (s₁ * u₁ + s₂ * u₂) / w = s₁ • (u₁ / w) + s₂ • (u₂ / w) := by
    simp only [smul_eq_mul]; ring
  rw [mul_log_div_eq_klFun_expr (by positivity) hw, mul_log_div_eq_klFun_expr hu₁ hw,
    mul_log_div_eq_klFun_expr hu₂ hw]
  have hscvx := strictConvexOn_klFun.2 (div_nonneg hu₁ hw.le) (div_nonneg hu₂ hw.le)
    (fun heq ↦ hne ((div_left_inj₀ hw.ne').mp heq)) hs₁ hs₂ hs
  rw [← hcomb] at hscvx; simp only [smul_eq_mul] at hscvx
  have hmul := mul_lt_mul_of_pos_left hscvx hw
  linear_combination hmul + w * hs

/-- **Strict convexity of channel mutual information at a shared output marginal**. -/
theorem channelMutualInfoNat_channelMix_lt {X : Type*} [Fintype X] {p_X : PMF X}
    {Q₁ Q₂ : DiscreteChannel X X} {a b : ℝ≥0} (hab : a + b = 1) (ha : 0 < a) (hb : 0 < b)
    (hmarg : channelOutputPMF p_X Q₁ = channelOutputPMF p_X Q₂)
    (hdiff : ∃ x : X, p_X x ≠ 0 ∧ Q₁ x ≠ Q₂ x) :
    channelMutualInfoNat p_X (channelMix hab Q₁ Q₂) <
      (a : ℝ) * channelMutualInfoNat p_X Q₁ + (b : ℝ) * channelMutualInfoNat p_X Q₂ := by
  let q : PMF X := channelOutputPMF p_X Q₁
  have hq1 : channelOutputPMF p_X Q₁ = q := rfl
  have hq2 : channelOutputPMF p_X Q₂ = q := hmarg.symm
  have hmarg_mix : channelOutputPMF p_X (channelMix hab Q₁ Q₂) = q := by
    rw [channelOutputPMF_channelMix, hq1, hq2]; ext y
    rw [PMF.mix_apply, ← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  have hmix_toReal (x y : X) : (channelMix hab Q₁ Q₂ x y).toReal =
      (a : ℝ) * (Q₁ x y).toReal + (b : ℝ) * (Q₂ x y).toReal := by
    rw [channelMix_apply, PMF.mix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Q₁ x).apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Q₂ x).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have ha_pos : (0 : ℝ) < a := ha; have hb_pos : (0 : ℝ) < b := hb
  have hab_r : (a : ℝ) + b = 1 := by exact_mod_cast hab
  rw [channelMutualInfoNat_def, channelMutualInfoNat_def, channelMutualInfoNat_def,
    hmarg_mix, hq1, hq2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Fintype.sum_prod_type']
  let term (Q : DiscreteChannel X X) (z : X × X) : ℝ :=
    (p_X z.1).toReal * (Q z.1 z.2).toReal * Real.log ((Q z.1 z.2).toReal / (q z.2).toReal)
  have hterm_le : ∀ z : X × X,
      term (channelMix hab Q₁ Q₂) z ≤ (a : ℝ) * term Q₁ z + (b : ℝ) * term Q₂ z := fun ⟨x, y⟩ ↦ by
    dsimp only [term]; by_cases hp : p_X x = 0
    · simp only [hp, ENNReal.toReal_zero, zero_mul, mul_zero, add_zero, le_rfl]
    by_cases hQ12 : Q₁ x y = 0 ∧ Q₂ x y = 0
    · simp only [hmix_toReal, hQ12.1, hQ12.2, ENNReal.toReal_zero, mul_zero,
        add_zero, zero_mul, le_rfl]
    have hqy_ne : q y ≠ 0 := (not_and_or.mp hQ12).elim (channelOutputPMF_ne_zero_of_pos hp)
      fun hQ2 ↦ hq2 ▸ channelOutputPMF_ne_zero_of_pos hp hQ2
    have hqw := ENNReal.toReal_pos hqy_ne (q.apply_ne_top y)
    rcases eq_or_ne (Q₁ x y).toReal (Q₂ x y).toReal with heq | hne
    · rw [hmix_toReal, ← heq, ← add_mul, hab_r, one_mul, ← add_mul, hab_r, one_mul]
    · exact le_of_lt <| by
        have hpt := mix_log_div_lt (ENNReal.toReal_nonneg (a := Q₁ x y))
          (ENNReal.toReal_nonneg (a := Q₂ x y)) hqw ha_pos hb_pos hab_r hne
        rw [hmix_toReal]
        calc (p_X x).toReal * ((a : ℝ) * (Q₁ x y).toReal + (b : ℝ) * (Q₂ x y).toReal) *
              Real.log (((a : ℝ) * (Q₁ x y).toReal + (b : ℝ) * (Q₂ x y).toReal) / (q y).toReal)
            = (p_X x).toReal * (((a : ℝ) * (Q₁ x y).toReal + (b : ℝ) * (Q₂ x y).toReal) *
              Real.log (((a : ℝ) * (Q₁ x y).toReal + (b : ℝ) * (Q₂ x y).toReal) /
                (q y).toReal)) := by ring
          _ < (p_X x).toReal * ((a : ℝ) * ((Q₁ x y).toReal *
                Real.log ((Q₁ x y).toReal / (q y).toReal)) +
              (b : ℝ) * ((Q₂ x y).toReal * Real.log ((Q₂ x y).toReal / (q y).toReal))) :=
                mul_lt_mul_of_pos_left hpt (ENNReal.toReal_pos hp (p_X.apply_ne_top x))
          _ = _ := by ring
  obtain ⟨x₀, hpx₀, hQne⟩ := hdiff
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, (Q₁ x₀ y₀).toReal ≠ (Q₂ x₀ y₀).toReal := by
    by_contra! hall; apply hQne; ext y
    exact (ENNReal.toReal_eq_toReal_iff' ((Q₁ x₀).apply_ne_top y) ((Q₂ x₀).apply_ne_top y)).mp
      (hall y)
  refine Finset.sum_lt_sum (fun z _ ↦ hterm_le z) ⟨(x₀, y₀), Finset.mem_univ _, ?_⟩
  dsimp only [term]
  have hQ12_ne : ¬ (Q₁ x₀ y₀ = 0 ∧ Q₂ x₀ y₀ = 0) := fun ⟨h1, h2⟩ ↦ hy₀ (by simp [h1, h2])
  have hqy₀_ne : q y₀ ≠ 0 := (not_and_or.mp hQ12_ne).elim (channelOutputPMF_ne_zero_of_pos hpx₀)
    fun hQ2 ↦ hq2 ▸ channelOutputPMF_ne_zero_of_pos hpx₀ hQ2
  have hpt := mix_log_div_lt (ENNReal.toReal_nonneg (a := Q₁ x₀ y₀))
    (ENNReal.toReal_nonneg (a := Q₂ x₀ y₀)) (ENNReal.toReal_pos hqy₀_ne (q.apply_ne_top y₀))
    ha_pos hb_pos hab_r hy₀
  rw [hmix_toReal]
  calc (p_X x₀).toReal * ((a : ℝ) * (Q₁ x₀ y₀).toReal + (b : ℝ) * (Q₂ x₀ y₀).toReal) *
        Real.log (((a : ℝ) * (Q₁ x₀ y₀).toReal + (b : ℝ) * (Q₂ x₀ y₀).toReal) / (q y₀).toReal)
      = (p_X x₀).toReal * (((a : ℝ) * (Q₁ x₀ y₀).toReal + (b : ℝ) * (Q₂ x₀ y₀).toReal) *
        Real.log (((a : ℝ) * (Q₁ x₀ y₀).toReal + (b : ℝ) * (Q₂ x₀ y₀).toReal) /
          (q y₀).toReal)) := by ring
    _ < (p_X x₀).toReal * ((a : ℝ) * ((Q₁ x₀ y₀).toReal *
          Real.log ((Q₁ x₀ y₀).toReal / (q y₀).toReal)) +
        (b : ℝ) * ((Q₂ x₀ y₀).toReal * Real.log ((Q₂ x₀ y₀).toReal / (q y₀).toReal))) :=
          mul_lt_mul_of_pos_left hpt (ENNReal.toReal_pos hpx₀ (p_X.apply_ne_top x₀))
    _ = _ := by ring
end ChannelStrictConvex

/-! ### 2. Single-Letter Rate-Distortion-Perception Function (RDPF) -/

section RDPFDefs
variable {X : Type*} [Fintype X] {p_X : PMF X} {d : X → X → ℝ} {div : PMF X → PMF X → ℝ≥0∞}

/-- Feasible set of single-letter channels satisfying $\mathbb{E}[d(X, Y)] \le D$, $0 \le P$, and
$\mathrm{div}(p_X, q_Y) \le P$. -/
def rdpfFeasibleSet (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : Set (DiscreteChannel X X) :=
  {Q | expectedDistortion p_X Q d ≤ D ∧ 0 ≤ P ∧
    div p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P}

/-- Definitional unfolding of `rdpfFeasibleSet`. -/
theorem rdpfFeasibleSet_def (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞)
    (D P : ℝ) : rdpfFeasibleSet p_X d div D P =
      {Q | expectedDistortion p_X Q d ≤ D ∧ 0 ≤ P ∧
        div p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P} := by rfl

/-- Membership characterization for `rdpfFeasibleSet`. -/
@[simp, grind =] theorem mem_rdpfFeasibleSet_iff {D P : ℝ} {Q : DiscreteChannel X X} :
    Q ∈ rdpfFeasibleSet p_X d div D P ↔ expectedDistortion p_X Q d ≤ D ∧ 0 ≤ P ∧
      div p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P := Iff.rfl

/-- Increasing $(D, P)$ enlarges `rdpfFeasibleSet`. -/
theorem rdpfFeasibleSet_mono {D₁ D₂ P₁ P₂ : ℝ} (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂) :
    rdpfFeasibleSet p_X d div D₁ P₁ ⊆ rdpfFeasibleSet p_X d div D₂ P₂ := fun _ hQ ↦
  ⟨hQ.1.trans hD, hQ.2.1.trans hP, hQ.2.2.trans (ENNReal.ofReal_le_ofReal hP)⟩

/-- Mixing $(D_1, P_1)$- and $(D_2, P_2)$-feasible channels yields an interpolated feasible channel
when $\mathrm{div}(p_X, \cdot)$ is convex under `PMF.mix`. -/
theorem channelMix_mem_rdpfFeasibleSet_of_mem
    (hdiv : ∀ {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ : PMF X),
      div p_X (q₁.mix hab q₂) ≤ (a : ℝ≥0∞) * div p_X q₁ + (b : ℝ≥0∞) * div p_X q₂)
    {D₁ D₂ P₁ P₂ : ℝ} {Q₁ Q₂ : DiscreteChannel X X}
    (hQ₁ : Q₁ ∈ rdpfFeasibleSet p_X d div D₁ P₁) (hQ₂ : Q₂ ∈ rdpfFeasibleSet p_X d div D₂ P₂)
    {a b : ℝ≥0} (hab : a + b = 1) :
    channelMix hab Q₁ Q₂ ∈
      rdpfFeasibleSet p_X d div ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂) := by
  obtain ⟨hd₁, hP₁, hp₁⟩ := mem_rdpfFeasibleSet_iff.mp hQ₁
  obtain ⟨hd₂, hP₂, hp₂⟩ := mem_rdpfFeasibleSet_iff.mp hQ₂
  rw [mem_rdpfFeasibleSet_iff, expectedDistortion_channelMix, channelOutputPMF_channelMix]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hd₁ a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hd₂ b.coe_nonneg),
    by positivity, (hdiv hab _ _).trans ((add_le_add (mul_le_mul_right hp₁ _)
      (mul_le_mul_right hp₂ _)).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Convexity of the domain of feasibility in $(D, P)$ when $\mathrm{div}(p_X, \cdot)$ is convex. -/
theorem rdpfFeasibleSet_convex_nonempty
    (hdiv : ∀ {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ : PMF X),
      div p_X (q₁.mix hab q₂) ≤ (a : ℝ≥0∞) * div p_X q₁ + (b : ℝ≥0∞) * div p_X q₂)
    {D₁ D₂ P₁ P₂ : ℝ} (hne₁ : (rdpfFeasibleSet p_X d div D₁ P₁).Nonempty)
    (hne₂ : (rdpfFeasibleSet p_X d div D₂ P₂).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    (rdpfFeasibleSet p_X d div
      ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂)).Nonempty := by
  obtain ⟨Q₁, hQ₁⟩ := hne₁; obtain ⟨Q₂, hQ₂⟩ := hne₂
  exact ⟨channelMix hab Q₁ Q₂, channelMix_mem_rdpfFeasibleSet_of_mem hdiv hQ₁ hQ₂ hab⟩

/-- **Convexity of `rdpfFeasibleSet` under `channelMix`** when $\mathrm{div}(p_X, \cdot)$ is
convex. -/
theorem channelMix_mem_rdpfFeasibleSet
    (hdiv : ∀ {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ : PMF X),
      div p_X (q₁.mix hab q₂) ≤ (a : ℝ≥0∞) * div p_X q₁ + (b : ℝ≥0∞) * div p_X q₂)
    {D P : ℝ} {Q₁ Q₂ : DiscreteChannel X X} (hQ₁ : Q₁ ∈ rdpfFeasibleSet p_X d div D P)
    (hQ₂ : Q₂ ∈ rdpfFeasibleSet p_X d div D P) {a b : ℝ≥0} (hab : a + b = 1) :
    channelMix hab Q₁ Q₂ ∈ rdpfFeasibleSet p_X d div D P := by
  have hab_r : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have h := channelMix_mem_rdpfFeasibleSet_of_mem hdiv hQ₁ hQ₂ hab
  rwa [← add_mul, hab_r, one_mul, ← add_mul, hab_r, one_mul] at h

/-- Exact characterization of when `PMF.pure` belongs to `rdpfFeasibleSet p_X d div D P`. -/
theorem pure_mem_rdpfFeasibleSet_iff (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : PMF.pure ∈ rdpfFeasibleSet p_X d div D P ↔
      (∑ x : X, (p_X x).toReal * d x x) ≤ D ∧ 0 ≤ P ∧ div p_X p_X ≤ ENNReal.ofReal P := by
  rw [mem_rdpfFeasibleSet_iff, show (PMF.pure : DiscreteChannel X X) = fun x ↦ PMF.pure x from rfl,
    expectedDistortion_idChannel, show channelOutputPMF p_X (fun x ↦ PMF.pure x) = p_X from
      PMF.bind_pure p_X]

/-- **Repaired identity-kernel feasibility** under zero diagonal distortion and self-divergence. -/
theorem pure_mem_rdpfFeasibleSet_of_diag_zero {D P : ℝ} (hd : ∀ x, d x x = 0)
    (hdiv : div p_X p_X = 0) (hD : 0 ≤ D) (hP : 0 ≤ P) :
    PMF.pure ∈ rdpfFeasibleSet p_X d div D P := by
  rw [pure_mem_rdpfFeasibleSet_iff]; simp [hd, hdiv, hD, hP]

/-- Pointwise dominance $\mathrm{div}_1 \le \mathrm{div}_2$ reverses inclusion of feasible sets. -/
theorem rdpfFeasibleSet_mono_div {div₁ div₂ : PMF X → PMF X → ℝ≥0∞}
    (hdiv : ∀ p q : PMF X, div₁ p q ≤ div₂ p q) (D P : ℝ) :
    rdpfFeasibleSet p_X d div₂ D P ⊆ rdpfFeasibleSet p_X d div₁ D P := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1, (hdiv _ _).trans hQ.2.2⟩
end RDPFDefs

/-- **Counterexample to unqualified identity-kernel feasibility** on `Bool` with $d \equiv 1$ at
$(D, P) = (0, 0)$. -/
theorem pure_not_always_mem_rdpfFeasibleSet :
    PMF.pure ∉ rdpfFeasibleSet (PMF.uniformFintype Bool) (fun _ _ ↦ (1 : ℝ))
      (fun p q ↦ klDiv p.toMeasure q.toMeasure) 0 0 := by
  rw [mem_rdpfFeasibleSet_iff,
    show (PMF.pure : DiscreteChannel Bool Bool) = fun x ↦ PMF.pure x from rfl,
    expectedDistortion_idChannel]; rintro ⟨hd, _, _⟩
  simp only [mul_one] at hd; linarith [(PMF.uniformFintype Bool).sum_toReal_eq_one]

section RDPFMeasurable
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Extended-nonnegative single-letter RDPF
$R(D, P) = \inf_{Q \in \mathcal{L}(D, P)} I(p_X, Q)$. -/
def rdpf (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ≥0∞ :=
  ⨅ Q ∈ rdpfFeasibleSet p_X d div D P, channelMutualInfoENN p_X Q

/-- Definitional unfolding of `rdpf`. -/
theorem rdpf_def (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpf p_X d div D P =
      ⨅ Q ∈ rdpfFeasibleSet p_X d div D P, channelMutualInfoENN p_X Q := by rfl

/-- Real-valued single-letter RDPF $R_{\mathbb{R}}(D, P) = (R(D, P))_{\mathbb{R}}$. -/
def rdpfReal (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) : ℝ :=
  (rdpf p_X d div D P).toReal

/-- Definitional unfolding of `rdpfReal`. -/
theorem rdpfReal_def (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpfReal p_X d div D P = (rdpf p_X d div D P).toReal := by rfl

/-- Real-valued RDPF is always nonnegative. -/
theorem rdpfReal_nonneg (p_X : PMF X) (d : X → X → ℝ) (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    0 ≤ rdpfReal p_X d div D P := ENNReal.toReal_nonneg

/-- **Antitonicity of `rdpf` in $(D, P)$**: $D_1 \le D_2, P_1 \le P_2 \implies R(D_2, P_2) \le
R(D_1, P_1)$. -/
theorem rdpf_anti {p_X : PMF X} {d : X → X → ℝ} {div : PMF X → PMF X → ℝ≥0∞}
    {D₁ D₂ P₁ P₂ : ℝ} (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂) :
    rdpf p_X d div D₂ P₂ ≤ rdpf p_X d div D₁ P₁ := biInf_mono (rdpfFeasibleSet_mono hD hP)

/-- Pointwise dominance $\mathrm{div}_1 \le \mathrm{div}_2$ yields
$R_{\mathrm{div}_1}(D, P) \le R_{\mathrm{div}_2}(D, P)$. -/
theorem rdpf_mono_div {p_X : PMF X} {d : X → X → ℝ} {div₁ div₂ : PMF X → PMF X → ℝ≥0∞}
    (hdiv : ∀ p q : PMF X, div₁ p q ≤ div₂ p q) (D P : ℝ) :
    rdpf p_X d div₁ D P ≤ rdpf p_X d div₂ D P := biInf_mono (rdpfFeasibleSet_mono_div hdiv D P)
end RDPFMeasurable

section RDPFSingleton
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  {p_X : PMF X} {d : X → X → ℝ} {div : PMF X → PMF X → ℝ≥0∞}

/-- `rdpf p_X d div D P ≠ ⊤` iff `rdpfFeasibleSet p_X d div D P` is nonempty. -/
theorem rdpf_ne_top_iff_nonempty (p_X : PMF X) (d : X → X → ℝ)
    (div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    rdpf p_X d div D P ≠ ⊤ ↔ (rdpfFeasibleSet p_X d div D P).Nonempty := by
  refine ⟨fun hne_top ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne_top (by simp [rdpf_def, hempty])
  · rw [rdpf_def]; exact ne_top_of_le_ne_top (channelMutualInfoENN_ne_top p_X Q) (iInf₂_le Q hQ)

/-- Every feasible channel upper-bounds `rdpfReal`. -/
theorem rdpfReal_le_of_mem {D P : ℝ} {Q : DiscreteChannel X X}
    (hQ : Q ∈ rdpfFeasibleSet p_X d div D P) :
    rdpfReal p_X d div D P ≤ channelMutualInfoNat p_X Q := by
  rw [rdpfReal_def, ← toReal_channelMutualInfoENN, rdpf_def]
  exact ENNReal.toReal_mono (channelMutualInfoENN_ne_top p_X Q) (iInf₂_le Q hQ)

/-- Lower-bound characterization of `rdpfReal` when the feasible set is nonempty. -/
theorem le_rdpfReal_iff {D P R : ℝ} (hne : (rdpfFeasibleSet p_X d div D P).Nonempty) :
    R ≤ rdpfReal p_X d div D P ↔
      ∀ Q ∈ rdpfFeasibleSet p_X d div D P, R ≤ channelMutualInfoNat p_X Q := by
  refine ⟨fun hR Q hQ ↦ hR.trans (rdpfReal_le_of_mem hQ), fun h ↦ ?_⟩
  rcases le_or_gt R 0 with hR0 | hR_pos; · exact hR0.trans (rdpfReal_nonneg p_X d div D P)
  have hle : ENNReal.ofReal R ≤ rdpf p_X d div D P := by
    rw [rdpf_def]; refine le_iInf₂ fun Q hQ ↦ ?_
    rw [← ENNReal.ofReal_toReal (channelMutualInfoENN_ne_top p_X Q), toReal_channelMutualInfoENN]
    exact ENNReal.ofReal_le_ofReal (h Q hQ)
  have htr := ENNReal.toReal_mono ((rdpf_ne_top_iff_nonempty p_X d div D P).mpr hne) hle
  rwa [ENNReal.toReal_ofReal hR_pos.le, ← rdpfReal_def] at htr

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma channelMutualInfoNat_eq_negMulLog (p_X : PMF X) (Q : DiscreteChannel X X) :
    channelMutualInfoNat p_X Q =
      (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * (Q x y).toReal)) -
        ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (Q x y).toReal := by
  rw [channelMutualInfoNat_def, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ (p_X x).toReal * Real.negMulLog (Q x y).toReal), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; set qy := (channelOutputPMF p_X Q y).toReal
  have hqy_sum : qy = ∑ x : X, (p_X x).toReal * (Q x y).toReal :=
    toReal_channelOutputPMF_apply p_X Q y
  rw [← hqy_sum]; by_cases hqy0 : qy = 0
  · have hterm0 : ∀ x : X, (p_X x).toReal * (Q x y).toReal = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (hqy_sum.symm.trans hqy0) x
        (Finset.mem_univ x)
    rw [Finset.sum_eq_zero fun x _ ↦ by rw [hterm0 x, zero_mul], Finset.sum_eq_zero fun x _ ↦ by
      rcases mul_eq_zero.mp (hterm0 x) with hp0 | hQ0 <;> [simp [hp0]; simp [hQ0]]]; simp [hqy0]
  · have hsplit : ∀ x : X, (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / qy) =
        -(p_X x).toReal * Real.negMulLog (Q x y).toReal -
          (p_X x).toReal * (Q x y).toReal * Real.log qy := fun x ↦ by
      by_cases hQ0 : (Q x y).toReal = 0; · simp [hQ0]
      rw [Real.log_div hQ0 hqy0, Real.negMulLog]; ring
    simp_rw [hsplit]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hqy_sum, Real.negMulLog]
    simp only [neg_mul, Finset.sum_neg_distrib]; ring

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i₀ J hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]; exact (hf i₀ (Finset.mem_insert_self i₀ J)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Attainment of the single-letter RDPF minimum** on compact channel simplices. -/
theorem exists_achiever_rdpf {D P : ℝ} (hne : (rdpfFeasibleSet p_X d div D P).Nonempty)
    (hclosed : IsClosed {w : X → ℝ |
      ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ div p_X q ≤ ENNReal.ofReal P}) :
    ∃ Qstar ∈ rdpfFeasibleSet p_X d div D P,
      channelMutualInfoENN p_X Qstar = rdpf p_X d div D P ∧
      channelMutualInfoNat p_X Qstar = rdpfReal p_X d div D P := by
  obtain ⟨Q₀, hQ₀⟩ := hne; have hP0 : 0 ≤ P := hQ₀.2.1
  let S : Set (X → X → ℝ) := {W | (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y : X, W x y = 1}
  let margMap : (X → X → ℝ) → (X → ℝ) := fun W y ↦ ∑ x : X, (p_X x).toReal * W x y
  let F : Set (X → X → ℝ) := S ∩ {W | ∑ x : X, ∑ y : X, (p_X x).toReal * W x y * d x y ≤ D} ∩
    (margMap ⁻¹' {w | ∃ q : PMF X, (∀ y, (q y).toReal = w y) ∧ div p_X q ≤ ENNReal.ofReal P})
  have hcoord : ∀ x y : X, Continuous (fun W : X → X → ℝ ↦ W x y) := fun x y ↦
    (continuous_apply y).comp (continuous_apply (i := x))
  have h1 : IsClosed {W : X → X → ℝ | ∀ x y, 0 ≤ W x y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le continuous_const (hcoord x y)
  have h2 : IsClosed {W : X → X → ℝ | ∀ x, ∑ y : X, W x y = 1} := by
    simp_rw [Set.ofPred_forall]; exact isClosed_iInter fun x ↦
      isClosed_eq (continuous_sum_univ _ fun y _ ↦ hcoord x y) continuous_const
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : X ↦ isCompact_univ_pi fun _ : X ↦ isCompact_Icc).of_isClosed_subset
      (h1.inter h2) fun W hW x _ y _ ↦ ⟨hW.1 x y,
        (Finset.single_le_sum (fun y' _ ↦ hW.1 x y') (Finset.mem_univ y)).trans_eq (hW.2 x)⟩
  have hF_compact : IsCompact F := hS_compact.of_isClosed_subset
    (((h1.inter h2).inter (isClosed_le (continuous_sum_univ _ fun x _ ↦
      continuous_sum_univ _ fun y _ ↦ (continuous_const.mul (hcoord x y)).mul continuous_const)
      continuous_const)).inter (hclosed.preimage (continuous_pi fun y ↦
        continuous_sum_univ _ fun x _ ↦ continuous_const.mul (hcoord x y)))) fun _ hW ↦ hW.1.1
  have toF : ∀ Q ∈ rdpfFeasibleSet p_X d div D P, (fun x y ↦ (Q x y).toReal) ∈ F := fun Q hQ ↦
    ⟨⟨⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (Q x).sum_toReal_eq_one⟩, hQ.1⟩,
      ⟨channelOutputPMF p_X Q, toReal_channelOutputPMF_apply p_X Q, hQ.2.2⟩⟩
  let obj : (X → X → ℝ) → ℝ := fun W ↦ (∑ y : X, Real.negMulLog (∑ x : X, (p_X x).toReal * W x y)) -
    ∑ x : X, ∑ y : X, (p_X x).toReal * Real.negMulLog (W x y)
  have hobj_cont : Continuous obj := (continuous_sum_univ _ fun y _ ↦ Real.continuous_negMulLog.comp
    (continuous_sum_univ _ fun x _ ↦ continuous_const.mul (hcoord x y))).sub
    (continuous_sum_univ _ fun x _ ↦ continuous_sum_univ _ fun y _ ↦
      continuous_const.mul (Real.continuous_negMulLog.comp (hcoord x y)))
  obtain ⟨Wstar, hWstarF, hmin⟩ := hF_compact.exists_isMinOn ⟨_, toF Q₀ hQ₀⟩ hobj_cont.continuousOn
  let Qstar : DiscreteChannel X X := fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (Wstar x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hWstarF.1.1.1 x y, hWstarF.1.1.2 x,
      ENNReal.ofReal_one])
  have hQstar_toReal : ∀ x y, (Qstar x y).toReal = Wstar x y := fun x y ↦
    ENNReal.toReal_ofReal (hWstarF.1.1.1 x y)
  have hQstar_feas : Qstar ∈ rdpfFeasibleSet p_X d div D P := by
    rw [mem_rdpfFeasibleSet_iff]; refine ⟨?_, hP0, ?_⟩
    · rw [expectedDistortion_def]; simp_rw [hQstar_toReal]; exact hWstarF.1.2
    · obtain ⟨q, hq_eq, hq_div⟩ := hWstarF.2; have hqm : q = channelOutputPMF p_X Qstar := by
        ext y; refine (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top y)
          ((channelOutputPMF p_X Qstar).apply_ne_top y)).mp ?_
        rw [hq_eq y, toReal_channelOutputPMF_apply]; simp_rw [hQstar_toReal]; rfl
      rwa [← hqm]
  have hQstar_le : ∀ Q ∈ rdpfFeasibleSet p_X d div D P,
      channelMutualInfoENN p_X Qstar ≤ channelMutualInfoENN p_X Q := fun Q hQ ↦ by
    have hreal_le : channelMutualInfoNat p_X Qstar ≤ channelMutualInfoNat p_X Q := by
      rw [channelMutualInfoNat_eq_negMulLog, channelMutualInfoNat_eq_negMulLog]
      simp_rw [hQstar_toReal]; exact isMinOn_iff.mp hmin _ (toF Q hQ)
    rw [← ENNReal.ofReal_toReal (channelMutualInfoENN_ne_top p_X Qstar),
      ← ENNReal.ofReal_toReal (channelMutualInfoENN_ne_top p_X Q),
      toReal_channelMutualInfoENN, toReal_channelMutualInfoENN]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hrdpf_eq : channelMutualInfoENN p_X Qstar = rdpf p_X d div D P := by
    rw [rdpf_def]; exact le_antisymm (le_iInf₂ hQstar_le) (iInf₂_le Qstar hQstar_feas)
  exact ⟨Qstar, hQstar_feas, hrdpf_eq,
    by rw [← toReal_channelMutualInfoENN, rdpfReal_def, hrdpf_eq]⟩

/-- **Antitonicity of `rdpfReal` in $(D, P)$** when `rdpfFeasibleSet p_X d div D₁ P₁` is
nonempty. -/
theorem rdpfReal_anti {D₁ D₂ P₁ P₂ : ℝ} (hne : (rdpfFeasibleSet p_X d div D₁ P₁).Nonempty)
    (hD : D₁ ≤ D₂) (hP : P₁ ≤ P₂) : rdpfReal p_X d div D₂ P₂ ≤ rdpfReal p_X d div D₁ P₁ :=
  ENNReal.toReal_mono ((rdpf_ne_top_iff_nonempty p_X d div D₁ P₁).mpr hne) (rdpf_anti hD hP)

private lemma le_add_mul_rdpfReal {D P r a s : ℝ} (hne : (rdpfFeasibleSet p_X d div D P).Nonempty)
    (hs : 0 ≤ s)
    (h : ∀ Q ∈ rdpfFeasibleSet p_X d div D P, r ≤ a + s * channelMutualInfoNat p_X Q) :
    r ≤ a + s * rdpfReal p_X d div D P := by
  rcases hs.eq_or_lt with rfl | hs_pos; · obtain ⟨Q, hQ⟩ := hne; simpa using h Q hQ
  have hle : (r - a) / s ≤ rdpfReal p_X d div D P :=
    (le_rdpfReal_iff hne).mpr fun Q hQ ↦ (div_le_iff₀ hs_pos).mpr (by linarith [h Q hQ])
  linarith [(div_le_iff₀ hs_pos).mp hle]

/-- **Joint convexity of `rdpfReal` in $(D, P)$** when $\mathrm{div}(p_X, \cdot)$ is convex. -/
theorem rdpfReal_convex
    (hdiv : ∀ {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ : PMF X),
      div p_X (q₁.mix hab q₂) ≤ (a : ℝ≥0∞) * div p_X q₁ + (b : ℝ≥0∞) * div p_X q₂)
    {D₁ D₂ P₁ P₂ : ℝ} (hne₁ : (rdpfFeasibleSet p_X d div D₁ P₁).Nonempty)
    (hne₂ : (rdpfFeasibleSet p_X d div D₂ P₂).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    (rdpfFeasibleSet p_X d div
        ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂)).Nonempty ∧
      rdpfReal p_X d div ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂) ≤
        (a : ℝ) * rdpfReal p_X d div D₁ P₁ + (b : ℝ) * rdpfReal p_X d div D₂ P₂ := by
  set r := rdpfReal p_X d div ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂)
  refine ⟨rdpfFeasibleSet_convex_nonempty hdiv hne₁ hne₂ hab,
    le_add_mul_rdpfReal hne₂ b.coe_nonneg fun Q₂ hQ₂ ↦ ?_⟩
  linarith [le_add_mul_rdpfReal (r := r) (a := (b : ℝ) * channelMutualInfoNat p_X Q₂) hne₁
    a.coe_nonneg fun Q₁ hQ₁ ↦ by
      linarith [rdpfReal_le_of_mem (channelMix_mem_rdpfFeasibleSet_of_mem hdiv hQ₁ hQ₂ hab),
        channelMutualInfoNat_channelMix_le hab p_X Q₁ Q₂]]

/-- **Joint convexity of `rdpf` in $(D, P)$** when $\mathrm{div}(p_X, \cdot)$ is convex. -/
theorem rdpf_convex
    (hdiv : ∀ {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ : PMF X),
      div p_X (q₁.mix hab q₂) ≤ (a : ℝ≥0∞) * div p_X q₁ + (b : ℝ≥0∞) * div p_X q₂)
    {D₁ D₂ P₁ P₂ : ℝ} (hne₁ : (rdpfFeasibleSet p_X d div D₁ P₁).Nonempty)
    (hne₂ : (rdpfFeasibleSet p_X d div D₂ P₂).Nonempty) {a b : ℝ≥0} (hab : a + b = 1) :
    rdpf p_X d div ((a : ℝ) * D₁ + (b : ℝ) * D₂) ((a : ℝ) * P₁ + (b : ℝ) * P₂) ≤
      (a : ℝ≥0∞) * rdpf p_X d div D₁ P₁ + (b : ℝ≥0∞) * rdpf p_X d div D₂ P₂ := by
  obtain ⟨hne_mix, hcvx⟩ := rdpfReal_convex hdiv hne₁ hne₂ hab
  rw [← ENNReal.ofReal_toReal ((rdpf_ne_top_iff_nonempty p_X d div _ _).mpr hne_mix),
    ← ENNReal.ofReal_toReal ((rdpf_ne_top_iff_nonempty p_X d div D₁ P₁).mpr hne₁),
    ← ENNReal.ofReal_toReal ((rdpf_ne_top_iff_nonempty p_X d div D₂ P₂).mpr hne₂),
    ← rdpfReal_def, ← rdpfReal_def, ← rdpfReal_def,
    ← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (rdpfReal_nonneg ..))
      (mul_nonneg b.coe_nonneg (rdpfReal_nonneg ..))]
  exact ENNReal.ofReal_le_ofReal hcvx

/-- When $\mathcal{L}_{\mathrm{div}_2}(D, P)$ is nonempty, $\mathrm{div}_1 \le \mathrm{div}_2$
yields $R_{\mathrm{div}_1, \mathbb{R}}(D, P) \le R_{\mathrm{div}_2, \mathbb{R}}(D, P)$. -/
theorem rdpfReal_mono_div {div₁ div₂ : PMF X → PMF X → ℝ≥0∞}
    (hdiv : ∀ p q : PMF X, div₁ p q ≤ div₂ p q) {D P : ℝ}
    (hne : (rdpfFeasibleSet p_X d div₂ D P).Nonempty) :
    rdpfReal p_X d div₁ D P ≤ rdpfReal p_X d div₂ D P :=
  ENNReal.toReal_mono ((rdpf_ne_top_iff_nonempty p_X d div₂ D P).mpr hne) (rdpf_mono_div hdiv D P)
end RDPFSingleton

/-- Non-vacuity witness on `Bool`: strict midpoint mutual-information convexity holds between
identity and bit-flip channels, and `rdpfFeasibleSet` is nonempty under Hamming distortion. -/
theorem exists_bool_strict_channelMix_and_rdpf_convex :
    ∃ (p_X : PMF Bool) (Q₁ Q₂ : DiscreteChannel Bool Bool) (a b : ℝ≥0) (hab : a + b = 1),
      channelOutputPMF p_X Q₁ = channelOutputPMF p_X Q₂ ∧
      channelMutualInfoNat p_X (channelMix hab Q₁ Q₂) <
        (a : ℝ) * channelMutualInfoNat p_X Q₁ + (b : ℝ) * channelMutualInfoNat p_X Q₂ ∧
      (rdpfFeasibleSet p_X (fun x y ↦ if x = y then (0 : ℝ) else 1)
        (fun p q ↦ klDiv p.toMeasure q.toMeasure) 0 0).Nonempty := by
  let p_X : PMF Bool := PMF.uniformFintype Bool
  let a : ℝ≥0 := 2⁻¹; let b : ℝ≥0 := 2⁻¹
  have hab : a + b = 1 := by ext; norm_num
  let Q₁ : DiscreteChannel Bool Bool := PMF.pure
  let Q₂ : DiscreteChannel Bool Bool := fun x ↦ PMF.pure (!x)
  have hmarg : channelOutputPMF p_X Q₁ = channelOutputPMF p_X Q₂ := by
    rw [show channelOutputPMF p_X Q₁ = p_X from PMF.bind_pure p_X]; ext y
    rw [channelOutputPMF_apply_fintype]
    cases y <;> simp [p_X, Q₂, PMF.pure_apply]
  refine ⟨p_X, Q₁, Q₂, a, b, hab, hmarg,
    channelMutualInfoNat_channelMix_lt hab (by norm_num [a]) (by norm_num [b]) hmarg
      ⟨false, by simp [p_X], fun h ↦ by
        have := congrArg (· false) h; simp [Q₁, Q₂, PMF.pure_apply] at this⟩,
    ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ by simp) (klDiv_self _) le_rfl
      le_rfl⟩⟩

/-! ### 3. Csiszár–Tusnády Five-Point Property -/

section FivePointProperty
variable {α β : Type*}

/-- Csiszár–Tusnády **five-point property** on $F : \alpha \to \beta \to \mathbb{R}$. -/
def HasFivePointProperty (F : α → β → ℝ) (xSeq : ℕ → α) (ySeq : ℕ → β) : Prop :=
  ∀ (n : ℕ) (x : α) (y : β), F x (ySeq (n + 1)) + F (xSeq (n + 1)) (ySeq n) ≤ F x y + F x (ySeq n)

/-- Definitional unfolding of `HasFivePointProperty`. -/
theorem hasFivePointProperty_def (F : α → β → ℝ) (xSeq : ℕ → α) (ySeq : ℕ → β) :
    HasFivePointProperty F xSeq ySeq = (∀ (n : ℕ) (x : α) (y : β),
      F x (ySeq (n + 1)) + F (xSeq (n + 1)) (ySeq n) ≤ F x y + F x (ySeq n)) := by rfl

/-- Coordinatewise alternating minimization makes $n \mapsto F(x^{(n+1)}, y^{(n)})$ antitone. -/
theorem antitone_of_alternating_min {F : α → β → ℝ} {xSeq : ℕ → α} {ySeq : ℕ → β}
    (hx : ∀ n x, F (xSeq (n + 1)) (ySeq n) ≤ F x (ySeq n))
    (hy : ∀ n y, F (xSeq (n + 1)) (ySeq (n + 1)) ≤ F (xSeq (n + 1)) y) :
    Antitone (fun n ↦ F (xSeq (n + 1)) (ySeq n)) :=
  antitone_nat_of_succ_le fun n ↦ (hx (n + 1) (xSeq (n + 1))).trans (hy n (ySeq n))

/-- **Csiszár–Tusnády five-point optimality theorem**: if $\alpha, \beta$ are nonempty, $F$ is
bounded below, and $(x^{(n)}, y^{(n)})$ satisfies `HasFivePointProperty` with antitone half-steps,
then $F(x^{(n+1)}, y^{(n)}) \to \inf_{x \in \alpha} \inf_{y \in \beta} F(x, y)$. -/
theorem tendsto_iInf_of_hasFivePointProperty [Nonempty α] [Nonempty β] {F : α → β → ℝ}
    {xSeq : ℕ → α} {ySeq : ℕ → β} (hbdd : BddBelow (Set.range (Function.uncurry F)))
    (hfp : HasFivePointProperty F xSeq ySeq)
    (hanti : Antitone (fun n ↦ F (xSeq (n + 1)) (ySeq n))) :
    Tendsto (fun n ↦ F (xSeq (n + 1)) (ySeq n)) atTop (𝓝 (⨅ x : α, ⨅ y : β, F x y)) := by
  obtain ⟨B, hB⟩ := hbdd; have hBF : ∀ x y, B ≤ F x y := fun x y ↦ hB ⟨(x, y), rfl⟩
  have hs_le : ∀ x y, (⨅ x : α, ⨅ y : β, F x y) ≤ F x y := fun x y ↦
    (ciInf_le ⟨B, by rintro _ ⟨x', rfl⟩; exact le_ciInf (hBF x')⟩ x).trans
      (ciInf_le ⟨B, by rintro _ ⟨y', rfl⟩; exact hBF x y'⟩ y)
  set a : ℕ → ℝ := fun n ↦ F (xSeq (n + 1)) (ySeq n)
  have hbdd_a : BddBelow (Set.range a) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hs_le _ _⟩
  suffices h_eq : (⨅ n : ℕ, a n) = ⨅ x : α, ⨅ y : β, F x y by
    simpa only [h_eq] using tendsto_atTop_ciInf hanti hbdd_a
  refine le_antisymm (le_ciInf fun x ↦ le_ciInf fun y ↦ ?_) (le_ciInf fun _ ↦ hs_le _ _)
  set L := ⨅ n : ℕ, a n; by_contra! hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((F x (ySeq 0) - B) / (L - F x y)))
  have hN_gt := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right 0 _).trans_lt hN)
  have htel : ∑ k ∈ Finset.range N, (a k - F x y) ≤ F x (ySeq 0) - F x (ySeq N) :=
    (Finset.sum_le_sum fun k _ ↦ by linarith [hfp k x y]).trans_eq
      (Finset.sum_range_sub' (fun k ↦ F x (ySeq k)) N)
  have hlow : (N : ℝ) * (L - F x y) ≤ ∑ k ∈ Finset.range N, (a k - F x y) := by
    rw [show (N : ℝ) * (L - F x y) = ∑ _ ∈ Finset.range N, (L - F x y) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun k _ ↦ sub_le_sub_right (ciInf_le hbdd_a k) _
  linarith [hBF x (ySeq N)]
end FivePointProperty
end Papers.arxiv_2408_15015
end
