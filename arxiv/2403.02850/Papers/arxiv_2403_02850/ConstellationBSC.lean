module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2403_02850.BICMChannel

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constellation Euclidean Isometries and Equivalent BSC Reduction (Theorem 1 Part 2)

This module formalizes the general constellation symmetry and Binary Symmetric Channel (BSC)
reduction of Section II-B.2 (Theorem 1, Eq. (7)) and Appendix A (Eq. (29)) of De Boni Rovella et
al. (`arXiv:2403.02850v1`) strictly inside `namespace Papers.«arxiv-2403.02850»`:

1. **Euclidean linear-isometry symmetries on `ℂ ≃ₗᵢ[ℝ] ℂ`**: `IsPositionSymmetry` and `mulILIE`,
   yielding `posChannelPDF_isometry_swap`, `posChannelMeasure_map_isometry`,
   `bitLLR_isometry_neg`, `approxBitLLR_isometry_neg`, `posLLRMeasure_map_neg_isometry`, and
   a.e.-invariant `sum_integral_subconstellation_eq_of_isometry`.
2. **Equivalent Binary Symmetric Channel reduction**: `bicmCrossoverProb`, exact bridges to
   `InformationTheory.symChannel (ZMod 2)` (`bicmHardDecisionPMF_eq_symChannel`,
   `bicmHardDecisionBlockPMF_eq_pi_symChannel` via `(Measure.pi ...).toPMF`), and the
   measure-level `ProbabilityTheory.bernoulliMeasure` additive bit-flip model $\boldsymbol{L}^b =
   \boldsymbol{C} \oplus \boldsymbol{W}^b$ (`bicmLLRChannelMeasure_hardDecision_eq_bernoulli`,
   `bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli`).

## Main declarations

- `Papers.«arxiv-2403.02850».mulILIE`, `Papers.«arxiv-2403.02850».IsPositionSymmetry`
- `Papers.«arxiv-2403.02850».posChannelMeasure_map_isometry`,
  `Papers.«arxiv-2403.02850».posLLRMeasure_map_neg_isometry`
- `Papers.«arxiv-2403.02850».sum_integral_subconstellation_eq_of_isometry`
- `Papers.«arxiv-2403.02850».bicmCrossoverProb`,
  `Papers.«arxiv-2403.02850».bicmHardDecisionPMF_eq_symChannel`,
  `Papers.«arxiv-2403.02850».bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-B.2, Theorem 1 (`\label{thm:binary_channel_model}`), Eq. (7)
  (`\label{eq:equivalent_BSC}`): `bicmCrossoverProb`, `bicmHardDecisionPMF_eq_symChannel`,
  `bicmHardDecisionBlockPMF_eq_pi_symChannel`,
  `bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli`.
- Appendix A (`\label{app:proof_binary_channel_model}`), Eq. (29) (`\label{eq:symmetry}`):
  `IsPositionSymmetry`, `sum_integral_subconstellation_eq_of_isometry`,
  `posHardDecisionProb_zero_zero_eq_one_one_of_isometry`,
  `posHardDecisionProb_zero_one_eq_one_zero_of_isometry`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal unitInterval

namespace Papers.arxiv_2403_02850

/-! ### 1. Euclidean Linear-Isometry Symmetries on `ℂ ≃ₗᵢ[ℝ] ℂ` -/

section IsometrySymmetry

variable {m n : ℕ}

/-- Quarter-turn counterclockwise rotation $z \mapsto z i$ on $\mathbb{C}$ as a real linear
isometric equivalence $\mathbb{C} \simeq_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def mulILIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z * Complex.I
  invFun z := -(z * Complex.I)
  map_add' z w := add_mul z w Complex.I
  map_smul' r z := by simp [Algebra.smul_def, mul_assoc]
  left_inv z := by calc
    -(z * Complex.I * Complex.I) = -(z * (Complex.I * Complex.I)) := by rw [mul_assoc]
    _ = z := by simp
  right_inv z := by calc
    -(z * Complex.I) * Complex.I = -(z * (Complex.I * Complex.I)) := by ring
    _ = z := by simp
  norm_map' z := by change ‖z * Complex.I‖ = ‖z‖; rw [norm_mul, Complex.norm_I, mul_one]

@[simp, grind =]
theorem coe_mulILIE : (mulILIE : ℂ → ℂ) = (· * Complex.I) := rfl

@[simp, grind =]
theorem mulILIE_apply (z : ℂ) : mulILIE z = z * Complex.I := rfl

/-- Predicate stating that a real linear isometric equivalence $f : \mathbb{C} \simeq_{\mathbb{R}}
\mathbb{C}$ exchanges the two subconstellations $\mathcal{X}_0^s$ and $\mathcal{X}_1^s$ at bit
position $s$. -/
def IsPositionSymmetry (C : ConstellationLabeling m) (s : Fin m) (f : ℂ ≃ₗᵢ[ℝ] ℂ) : Prop :=
  by classical exact
    (C.subconstellation s 0).image f = C.subconstellation s 1 ∧
    (C.subconstellation s 1).image f = C.subconstellation s 0

@[simp, grind =]
theorem isPositionSymmetry_iff (C : ConstellationLabeling m) (s : Fin m) (f : ℂ ≃ₗᵢ[ℝ] ℂ) :
    IsPositionSymmetry C s f ↔
      by classical exact
        (C.subconstellation s 0).image f = C.subconstellation s 1 ∧
        (C.subconstellation s 1).image f = C.subconstellation s 0 := Iff.rfl

private lemma isometry_norm_sub_eq (f : ℂ ≃ₗᵢ[ℝ] ℂ) (z w : ℂ) : ‖f z - f w‖ = ‖z - w‖ := by
  rw [← map_sub, f.norm_map]

theorem posChannelPDF_isometry_swap (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m)
    {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry C s f) (y : ℂ) :
    posChannelPDF C σSq s 0 (f y) = posChannelPDF C σSq s 1 y ∧
      posChannelPDF C σSq s 1 (f y) = posChannelPDF C σSq s 0 y := by
  classical
  rw [isPositionSymmetry_iff] at hf
  constructor
  · rw [posChannelPDF_def, posChannelPDF_def, card_subconstellation_zero_eq_one C s]
    refine congrArg ((1 / ((C.subconstellation s 1).card : ℝ)) * ·) ?_
    rw [← hf.2, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦
      complexGaussianPDF_of_norm_sub_eq σSq (isometry_norm_sub_eq f y x)
  · rw [posChannelPDF_def, posChannelPDF_def, card_subconstellation_zero_eq_one C s]
    refine congrArg ((1 / ((C.subconstellation s 1).card : ℝ)) * ·) ?_
    rw [← hf.1, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦
      complexGaussianPDF_of_norm_sub_eq σSq (isometry_norm_sub_eq f y x)

/-- Under a position symmetry $f : \mathbb{C} \simeq_{\mathbb{R}} \mathbb{C}$, the exact bit-LLR
satisfies $f^s(f(y)) = -f^s(y)$. -/
theorem bitLLR_isometry_neg (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m)
    {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry C s f) (y : ℂ) :
    bitLLR C σSq s (f y) = -bitLLR C σSq s y := by
  have h := posChannelPDF_isometry_swap C σSq s hf y
  rw [bitLLR_def, bitLLR_def, h.1, h.2]
  ring

private lemma minSqDist_image_lie (S : Finset ℂ) (f : ℂ ≃ₗᵢ[ℝ] ℂ) (y : ℂ) :
    minSqDist (S.image f) (f y) = minSqDist S y := by
  classical
  by_cases hS : S.Nonempty
  · rw [minSqDist_eq_inf' (hS.image _), minSqDist_eq_inf' hS, Finset.inf'_image]
    refine Finset.inf'_congr hS rfl fun x _ ↦ ?_
    dsimp [Function.comp_def]; rw [isometry_norm_sub_eq]
  · have hSim : ¬(S.image f).Nonempty := by simpa using hS
    simp [minSqDist_def, hS, hSim]

/-- Under a position symmetry $f : \mathbb{C} \simeq_{\mathbb{R}} \mathbb{C}$, the max-log
bit-LLR satisfies $f^s_{\mathrm{approx}}(f(y)) = -f^s_{\mathrm{approx}}(y)$. -/
theorem approxBitLLR_isometry_neg (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m)
    {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry C s f) (y : ℂ) :
    approxBitLLR C σSq s (f y) = -approxBitLLR C σSq s y := by
  classical
  rw [isPositionSymmetry_iff] at hf
  have h0 : minSqDist (C.subconstellation s 1) (f y) = minSqDist (C.subconstellation s 0) y := by
    simpa only [hf.1] using minSqDist_image_lie (C.subconstellation s 0) f y
  have h1 : minSqDist (C.subconstellation s 0) (f y) = minSqDist (C.subconstellation s 1) y := by
    simpa only [hf.2] using minSqDist_image_lie (C.subconstellation s 1) f y
  rw [approxBitLLR_def, approxBitLLR_def, h0, h1]
  ring

private lemma map_complexGaussian1D_lie {σSq : ℝ} (hσ : 0 < σSq) (f : ℂ ≃ₗᵢ[ℝ] ℂ) (x : ℂ) :
    (InformationTheory.complexGaussian1D x σSq).map f =
      InformationTheory.complexGaussian1D (f x) σSq := by
  rw [complexGaussian1D_eq_withDensity hσ x, complexGaussian1D_eq_withDensity hσ (f x)]
  let e : ℂ ≃ᵐ ℂ := f.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : ℂ → ℂ) = f := rfl
  have he_mp : MeasurePreserving e volume volume := f.measurePreserving
  rw [← he_coe, MeasurableEquiv.map_withDensity, he_mp.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ENNReal.ofReal (complexGaussianPDF σSq x (f.symm y)) =
    ENNReal.ofReal (complexGaussianPDF σSq (f x) y)
  congr 1
  refine complexGaussianPDF_of_norm_sub_eq σSq ?_
  calc
    ‖f.symm y - x‖ = ‖f (f.symm y - x)‖ := (f.norm_map _).symm
    _ = ‖y - f x‖ := by rw [map_sub, f.apply_symm_apply]

/-- Measure-level position symmetry: pushing forward `posChannelMeasure C σSq s 0` by `f`
produces `posChannelMeasure C σSq s 1`. -/
theorem posChannelMeasure_map_isometry (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry C s f) :
    (posChannelMeasure C σSq s 0).map f = posChannelMeasure C σSq s 1 := by
  classical
  rw [isPositionSymmetry_iff] at hf
  ext A hA
  have hfm : Measurable f := f.continuous.measurable
  rw [Measure.map_apply hfm hA, posChannelMeasure_def, posChannelMeasure_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, card_subconstellation_zero_eq_one C s,
    Measure.sum_apply _ (hfm hA), Measure.sum_apply _ hA, tsum_fintype, tsum_fintype]
  refine congrArg (((C.subconstellation s 1).card : ℝ≥0∞)⁻¹ * ·) ?_
  have hsum0 : (∑ x : C.subconstellation s 0,
      InformationTheory.complexGaussian1D x.1 σSq (f ⁻¹' A)) =
      ∑ x ∈ C.subconstellation s 0,
        (InformationTheory.complexGaussian1D x σSq).map f A := by
    rw [Finset.sum_coe_sort (C.subconstellation s 0)
      (fun x ↦ InformationTheory.complexGaussian1D x σSq (f ⁻¹' A))]
    exact Finset.sum_congr rfl fun x _ ↦ (Measure.map_apply hfm hA).symm
  have hsum1 : (∑ x : C.subconstellation s 1, InformationTheory.complexGaussian1D x.1 σSq A) =
      ∑ x ∈ C.subconstellation s 1, InformationTheory.complexGaussian1D x σSq A :=
    Finset.sum_coe_sort (C.subconstellation s 1)
      (fun x ↦ InformationTheory.complexGaussian1D x σSq A)
  rw [hsum0, hsum1, ← hf.1, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_complexGaussian1D_lie hσ f x]

/-- Continuous position-level LLR symmetry: negating the output of `bitLLR C σSq s` maps the
conditional LLR law for $c = 0$ identically to the conditional LLR law for $c = 1$. -/
theorem posLLRMeasure_map_neg_isometry (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) {f : ℂ ≃ₗᵢ[ℝ] ℂ} (hf : IsPositionSymmetry C s f) :
    ((posChannelMeasure C σSq s 0).map (bitLLR C σSq s)).map (-·) =
      (posChannelMeasure C σSq s 1).map (bitLLR C σSq s) := by
  have hcomp : ((-· : ℝ → ℝ) ∘ bitLLR C σSq s) = (bitLLR C σSq s) ∘ f := by
    ext y; exact (bitLLR_isometry_neg C σSq s hf y).symm
  rw [Measure.map_map measurable_neg (measurable_bitLLR C σSq s), hcomp,
    ← Measure.map_map (measurable_bitLLR C σSq s) f.continuous.measurable,
    posChannelMeasure_map_isometry C hσ s hf]

/-- General subconstellation integral symmetry under a real linear isometry $f : \mathbb{C}
\simeq_{\mathbb{R}} \mathbb{C}$, allowing `volume`-a.e. agreement of decision regions. -/
theorem sum_integral_subconstellation_eq_of_isometry (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (f : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hX : by classical exact (C.subconstellation s 0).image f = C.subconstellation s 1)
    (hY : (f ⁻¹' region s 1 : Set ℂ) =ᵐ[volume] region s 0) :
    (∑ x ∈ C.subconstellation s 0, ∫ y in region s 0, complexGaussianPDF σSq x y) =
      ∑ x ∈ C.subconstellation s 1, ∫ y in region s 1, complexGaussianPDF σSq x y := by
  classical
  rw [← hX, Finset.sum_image (fun _ _ _ _ h ↦ f.injective h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hset : (∫ y in region s 0, complexGaussianPDF σSq x y) =
      ∫ y in f ⁻¹' region s 1, complexGaussianPDF σSq x y :=
    setIntegral_congr_set hY.symm
  rw [hset, ← f.measurePreserving.setIntegral_preimage_emb
    f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (complexGaussianPDF σSq (f x)) (region s 1)]
  refine congrArg (fun g : ℂ → ℝ ↦ ∫ y in f ⁻¹' region s 1, g y) (funext fun y ↦ ?_)
  exact complexGaussianPDF_of_norm_sub_eq σSq (isometry_norm_sub_eq f y x).symm

theorem posHardDecisionProb_zero_zero_eq_one_one_of_isometry (C : ConstellationLabeling m)
    (σSq : ℝ) (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (f : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hX : by classical exact (C.subconstellation s 0).image f = C.subconstellation s 1)
    (hY : (f ⁻¹' region s 1 : Set ℂ) =ᵐ[volume] region s 0) :
    posHardDecisionProb C σSq region s 0 0 = posHardDecisionProb C σSq region s 1 1 :=
  posHardDecisionProb_zero_zero_eq_one_one C σSq region s
    (sum_integral_subconstellation_eq_of_isometry C σSq region s f hX hY)

theorem posHardDecisionProb_zero_one_eq_one_zero_of_isometry (C : ConstellationLabeling m)
    (σSq : ℝ) (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (f : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hX : by classical exact (C.subconstellation s 0).image f = C.subconstellation s 1)
    (hY : (f ⁻¹' region s 0 : Set ℂ) =ᵐ[volume] region s 1) :
    posHardDecisionProb C σSq region s 0 1 = posHardDecisionProb C σSq region s 1 0 := by
  rw [posHardDecisionProb_def, posHardDecisionProb_def, card_subconstellation_zero_eq_one C s]
  congr 1
  let regionSwap : Fin m → ZMod 2 → Set ℂ := fun s' b ↦ region s' (b + 1)
  have hY' : (f ⁻¹' regionSwap s 1 : Set ℂ) =ᵐ[volume] regionSwap s 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simpa [regionSwap, h11] using hY
  exact sum_integral_subconstellation_eq_of_isometry C σSq regionSwap s f hX hY'

end IsometrySymmetry

/-! ### 2. Equivalent Binary Symmetric Channel Reduction & Canonical Bridges -/

section EquivalentBSC

variable {m n : ℕ}

/-- Average BICM hard-decision crossover probability
$q \triangleq \frac{1}{m} \sum_{s=1}^m P^s_{L^b|C}(1|0)$. -/
noncomputable def bicmCrossoverProb (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, posHardDecisionProb C σSq region s 0 1

@[simp, grind =]
theorem bicmCrossoverProb_def (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) :
    bicmCrossoverProb C σSq region =
      (1 / (m : ℝ)) * ∑ s : Fin m, posHardDecisionProb C σSq region s 0 1 := rfl

theorem bicmCrossoverProb_eq_bicmHardDecisionPMF_zero_one (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) :
    bicmCrossoverProb C σSq region = bicmHardDecisionPMF C σSq region 0 1 := rfl

theorem bicmCrossoverProb_nonneg (C : ConstellationLabeling m) {σSq : ℝ} (_hσ : 0 < σSq)
    (region : Fin m → ZMod 2 → Set ℂ) :
    0 ≤ bicmCrossoverProb C σSq region := by
  rw [bicmCrossoverProb_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ ?_)
  rw [posHardDecisionProb_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ ↦ integral_nonneg fun y ↦ complexGaussianPDF_nonneg σSq x y)

theorem bicmHardDecisionPMF_add_eq_one (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c : ZMod 2)
    (hSum : ∀ s : Fin m,
      posHardDecisionProb C σSq region s c 0 + posHardDecisionProb C σSq region s c 1 = 1) :
    bicmHardDecisionPMF C σSq region c 0 + bicmHardDecisionPMF C σSq region c 1 = 1 := by
  rw [bicmHardDecisionPMF_def, bicmHardDecisionPMF_def, ← mul_add, ← Finset.sum_add_distrib]
  simp only [hSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr C.m_pos.ne')

theorem bicmCrossoverProb_le_one (C : ConstellationLabeling m) {σSq : ℝ} (_hσ : 0 < σSq)
    (region : Fin m → ZMod 2 → Set ℂ)
    (hSum0 : ∀ s : Fin m,
      posHardDecisionProb C σSq region s 0 0 + posHardDecisionProb C σSq region s 0 1 = 1) :
    bicmCrossoverProb C σSq region ≤ 1 := by
  have hadd := bicmHardDecisionPMF_add_eq_one C σSq region 0 hSum0
  have hp0 : 0 ≤ bicmHardDecisionPMF C σSq region 0 0 := by
    rw [bicmHardDecisionPMF_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ ?_)
    rw [posHardDecisionProb_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ ↦ integral_nonneg fun y ↦ complexGaussianPDF_nonneg σSq x y)
  rw [bicmCrossoverProb_eq_bicmHardDecisionPMF_zero_one]
  linarith

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- When `bicmHardDecisionPMF` is symmetric and normalized, it equals the single-letter transition
probability of `InformationTheory.symChannel (ZMod 2)`. -/
theorem bicmHardDecisionPMF_eq_symChannel (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ)
    (hq0 : 0 ≤ bicmCrossoverProb C σSq region) (hq1 : bicmCrossoverProb C σSq region ≤ 1)
    (hSymm : bicmHardDecisionPMF C σSq region 0 0 = bicmHardDecisionPMF C σSq region 1 1)
    (hSum : ∀ (s : Fin m) (c : ZMod 2),
      posHardDecisionProb C σSq region s c 0 + posHardDecisionProb C σSq region s c 1 = 1)
    (c b : ZMod 2) :
    bicmHardDecisionPMF C σSq region c b =
      (InformationTheory.symChannel (ZMod 2) (by decide)
        (bicmCrossoverProb C σSq region) hq0 hq1 c b).toReal := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hq01 : bicmCrossoverProb C σSq region = bicmHardDecisionPMF C σSq region 0 1 := rfl
  have hs0 := bicmHardDecisionPMF_add_eq_one C σSq region 0 (fun s ↦ hSum s 0)
  have hs1 := bicmHardDecisionPMF_add_eq_one C σSq region 1 (fun s ↦ hSum s 1)
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [InformationTheory.toReal_symChannel_apply_self, hq01]; linarith
  · rw [InformationTheory.toReal_symChannel_apply_ne _ _ _ _ h01.symm, hcard, hq01]
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, div_one]
  · rw [InformationTheory.toReal_symChannel_apply_ne _ _ _ _ h01, hcard, hq01]
    rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, div_one]; linarith
  · rw [InformationTheory.toReal_symChannel_apply_self, hq01]; linarith

/-- Under symmetry and normalization, `bicmHardDecisionBlockPMF` equals the memoryless product of
`InformationTheory.symChannel` on `(Measure.pi ...).toPMF`. -/
theorem bicmHardDecisionBlockPMF_eq_pi_symChannel (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ)
    (hq0 : 0 ≤ bicmCrossoverProb C σSq region) (hq1 : bicmCrossoverProb C σSq region ≤ 1)
    (hSymm : bicmHardDecisionPMF C σSq region 0 0 = bicmHardDecisionPMF C σSq region 1 1)
    (hSum : ∀ (s : Fin m) (c : ZMod 2),
      posHardDecisionProb C σSq region s c 0 + posHardDecisionProb C σSq region s c 1 = 1)
    (c lb : Fin n → ZMod 2) :
    bicmHardDecisionBlockPMF C σSq region c lb =
      ((Measure.pi fun i : Fin n ↦
        (InformationTheory.symChannel (ZMod 2) (by decide)
          (bicmCrossoverProb C σSq region) hq0 hq1 (c i)).toMeasure).toPMF lb).toReal := by
  rw [bicmHardDecisionBlockPMF_eq_prod, MeasureTheory.Measure.toPMF_apply, Measure.pi_singleton,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact bicmHardDecisionPMF_eq_symChannel C σSq region hq0 hq1 hSymm hSum (c i) (lb i)

/-- Single-letter measure-level BSC equivalence: pushing forward
`bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c` by `llrHardDecision` equals the pushforward of
`ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit` by `w ↦ c + w`. -/
theorem bicmLLRChannelMeasure_hardDecision_eq_bernoulli (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq)
    (hSymm : bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) 0 0 =
      bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) 1 1)
    (qUnit : I)
    (hq : (qUnit : ℝ) = bicmCrossoverProb C σSq (exactDecisionRegion C σSq))
    (c : ZMod 2) :
    (bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c).map llrHardDecision =
      (ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit).map (fun w ↦ c + w) := by
  classical
  have hq0 : 0 ≤ bicmCrossoverProb C σSq (exactDecisionRegion C σSq) :=
    bicmCrossoverProb_nonneg C hσ _
  have hq1 : bicmCrossoverProb C σSq (exactDecisionRegion C σSq) ≤ 1 :=
    bicmCrossoverProb_le_one C hσ _
      (fun s ↦ posHardDecisionProb_exactDecisionRegion_add_eq_one C hσ s 0)
  have hsingleton : ∀ b : ZMod 2,
      ((bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c).map llrHardDecision) {b} =
        ((ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit).map (fun w ↦ c + w)) {b} := by
    intro b
    have hL : ((bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c).map llrHardDecision) {b} =
        ENNReal.ofReal (bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) c b) := by
      rw [Measure.map_apply measurable_llrHardDecision (measurableSet_singleton b),
        bicmLLRChannelMeasure_def, smul_apply, smul_eq_mul,
        Measure.sum_apply _ (measurable_llrHardDecision (measurableSet_singleton b)), tsum_fintype]
      have hterm : ∀ s : Fin m,
          ((((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
            Measure.sum fun x : C.subconstellation s c ↦ awgnLLRKernel C σSq s x.1)
              (llrHardDecision ⁻¹' {b})) =
          ENNReal.ofReal (posHardDecisionProb C σSq (exactDecisionRegion C σSq) s c b) := fun s ↦ by
        have hpx := (posHardDecisionProb_exact_eq_measure C hσ s c b).symm
        rw [Measure.map_apply measurable_llrHardDecision (measurableSet_singleton b),
          Measure.map_apply (measurable_bitLLR C σSq s)
            (measurable_llrHardDecision (measurableSet_singleton b)),
          posChannelMeasure_def, smul_apply, smul_eq_mul,
          Measure.sum_apply _ (measurable_bitLLR C σSq s
            (measurable_llrHardDecision (measurableSet_singleton b)))] at hpx
        rw [smul_apply, smul_eq_mul,
          Measure.sum_apply _ (measurable_llrHardDecision (measurableSet_singleton b))]
        simp_rw [awgnLLRKernel_def, Measure.map_apply (measurable_bitLLR C σSq s)
          (measurable_llrHardDecision (measurableSet_singleton b))]
        exact hpx
      simp_rw [hterm, bicmHardDecisionPMF_def, one_div]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr C.m_pos),
        ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by
          rw [posHardDecisionProb_def]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun x _ ↦ integral_nonneg fun y ↦ complexGaussianPDF_nonneg σSq x y)]
    have hR : ((ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit).map
        (fun w ↦ c + w)) {b} =
        ENNReal.ofReal (bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) c b) := by
      rw [ProbabilityTheory.map_bernoulliMeasure (1 : ZMod 2) 0 (fun w ↦ c + w) qUnit]
      have hSym := bicmHardDecisionPMF_eq_symChannel C σSq (exactDecisionRegion C σSq)
        hq0 hq1 hSymm (fun s c' ↦ posHardDecisionProb_exactDecisionRegion_add_eq_one C hσ s c') c b
      rw [hSym]
      by_cases hcb_eq : c = b
      · have hn1 : c + (1 : ZMod 2) ∉ ({b} : Set (ZMod 2)) := by
          simp only [Set.mem_singleton_iff, hcb_eq]
          rcases zmod2_cases b with rfl | rfl <;> decide
        have hm0 : c + (0 : ZMod 2) ∈ ({b} : Set (ZMod 2)) := by
          simp only [Set.mem_singleton_iff, add_zero, hcb_eq]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem qUnit
            (measurableSet_singleton _) hn1 hm0,
          hcb_eq, InformationTheory.toReal_symChannel_apply_self,
          ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
          unitInterval.coe_symm_eq, ← hq]
      · have hm1 : c + (1 : ZMod 2) ∈ ({b} : Set (ZMod 2)) := by
          simp only [Set.mem_singleton_iff]
          rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
            first | exact absurd rfl hcb_eq | decide
        have hn0 : c + (0 : ZMod 2) ∉ ({b} : Set (ZMod 2)) := by
          simp only [Set.mem_singleton_iff, add_zero]; exact hcb_eq
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem qUnit
            (measurableSet_singleton _) hm1 hn0,
          InformationTheory.toReal_symChannel_apply_ne _ _ _ _ (Ne.symm hcb_eq),
          ZMod.card 2, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, ← hq]
        rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, div_one]
    rw [hL, hR]
  ext S _
  let F : Finset (ZMod 2) := Finset.univ.filter (· ∈ S)
  have hSF : S = ⋃ b ∈ F, ({b} : Set (ZMod 2)) := by ext x; simp [F]
  rw [hSF, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun b _ ↦ hsingleton b

/-- Block measure-level BSC equivalence: $\boldsymbol{L}^b = \boldsymbol{C} \oplus
\boldsymbol{W}^b$ with $\boldsymbol{W}^b \sim \mathrm{Bern}(q)^{\otimes n}$. -/
theorem bicmBlockLLRMeasure_vecHardDecision_eq_pi_bernoulli (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq)
    (hSymm : bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) 0 0 =
      bicmHardDecisionPMF C σSq (exactDecisionRegion C σSq) 1 1)
    (qUnit : I)
    (hq : (qUnit : ℝ) = bicmCrossoverProb C σSq (exactDecisionRegion C σSq))
    (c : Fin n → ZMod 2) :
    (bicmBlockLLRMeasure C (awgnLLRKernel C σSq) c).map vecHardDecision =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bernoulliMeasure (1 : ZMod 2) 0 qUnit).map
        (fun w i ↦ c i + w i) := by
  rw [bicmBlockHardDecisionMeasure_eq_pi,
    Measure.pi_map_pi
      (fun _ ↦ (Measurable.of_discrete (f := fun w : ZMod 2 ↦ _ + w)).aemeasurable)]
  congr 1; funext i
  exact bicmLLRChannelMeasure_hardDecision_eq_bernoulli C hσ hSymm qUnit hq (c i)

end EquivalentBSC

end Papers.arxiv_2403_02850
