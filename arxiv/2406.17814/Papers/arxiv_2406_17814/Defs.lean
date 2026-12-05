/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import PaperLib.Statistics.Robust.YatracosSelection
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Distribution Learnability and Robustness: Core Definitions and Basic Implications

This module defines the learnability, robust learnability, differential privacy, known-corruption,
and sample-compression notions from Shai Ben-David, Alex Bie, Gautam Kamath, and Tosca Lechner,
*Distribution Learnability and Robustness* (`arXiv:2406.17814v1`), together with the direct
implications among these models on canonical `ProbabilityMeasure`, `Kernel`, `probTvDist`,
`ProbabilityMeasure.convexComb`, and `InformationTheory.IsDifferentiallyPrivate` carriers.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17814

open MeasureTheory ProbabilityTheory InformationTheory MeasurableSpace
open scoped ENNReal NNReal

/-! ### 1. Mixture distributions, total variation distance to a class, and core decomposition -/

section MixturesAndDistance

variable {X : Type*} [MeasurableSpace X]

private lemma ennreal_ofReal_add_sub_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ENNReal.ofReal η + ENNReal.ofReal (1 - η) = 1 := by
  rw [← ENNReal.ofReal_add hη0 (sub_nonneg.mpr hη1), add_sub_cancel, ENNReal.ofReal_one]

/-- Convex mixture `η q + (1 - η) p` of two probability measures for `η ∈ [0, 1]`, backed by
`MeasureTheory.ProbabilityMeasure.convexComb`. -/
def mixProb (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q p : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ProbabilityMeasure.convexComb (ennreal_ofReal_add_sub_one hη0 hη1) q p

/-- Unfolding formula for `mixProb`. -/
lemma mixProb_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q p : ProbabilityMeasure X) :
    mixProb η hη0 hη1 q p =
      ProbabilityMeasure.convexComb
        (by rw [← ENNReal.ofReal_add hη0 (sub_nonneg.mpr hη1), add_sub_cancel, ENNReal.ofReal_one] :
          ENNReal.ofReal η + ENNReal.ofReal (1 - η) = 1) q p := by
  unfold mixProb
  rfl

/-- Underlying measure of `mixProb η hη0 hη1 q p`. -/
@[simp]
lemma toMeasure_mixProb (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q p : ProbabilityMeasure X) :
    (mixProb η hη0 hη1 q p : Measure X) =
      ENNReal.ofReal η • (q : Measure X) + ENNReal.ofReal (1 - η) • (p : Measure X) :=
  ProbabilityMeasure.toMeasure_convexComb (ennreal_ofReal_add_sub_one hη0 hη1) q p

/-- Convex combination of a distribution with itself returns the distribution. -/
@[simp]
lemma mixProb_self (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (p : ProbabilityMeasure X) :
    mixProb η hη0 hη1 p p = p :=
  ProbabilityMeasure.convexComb_self (ennreal_ofReal_add_sub_one hη0 hη1) p

/-- Total variation distance from `η q + (1 - η) p` to `p` is at most `η`. -/
lemma probTvDist_mixProb_right_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (q p : ProbabilityMeasure X) :
    probTvDist (mixProb η hη0 hη1 q p : Measure X) (p : Measure X) ≤ η := by
  have hetv :
      etvDist (mixProb η hη0 hη1 q p : Measure X) (p : Measure X) ≤
        2 * ENNReal.ofReal η := by
    refine (etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).mpr fun A _ ↦ ?_
    rw [toMeasure_mixProb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_comm]
    refine add_le_add ?_ ?_
    · calc
        ENNReal.ofReal (1 - η) * (p : Measure X) A ≤ 1 * (p : Measure X) A := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr (sub_le_self 1 hη0)
        _ = (p : Measure X) A := one_mul _
    · calc
        ENNReal.ofReal η * (q : Measure X) A ≤ ENNReal.ofReal η * 1 := by
          gcongr
          exact prob_le_one
        _ = ENNReal.ofReal η := mul_one _
  have htv : MeasureTheory.tvDist (mixProb η hη0 hη1 q p : Measure X) (p : Measure X) ≤
      2 * η := by
    have htop : (2 : ℝ≥0∞) * ENNReal.ofReal η ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono htop hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hη0] at hreal
    exact hreal
  rw [probTvDist_def]
  linarith

/-- Total variation distance from `η q + (1 - η) p` to `q` is at most `1 - η`. -/
lemma probTvDist_mixProb_left_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (q p : ProbabilityMeasure X) :
    probTvDist (mixProb η hη0 hη1 q p : Measure X) (q : Measure X) ≤ 1 - η := by
  have h_eq : mixProb η hη0 hη1 q p =
      mixProb (1 - η) (sub_nonneg.mpr hη1) (sub_le_self 1 hη0) p q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_mixProb, toMeasure_mixProb, sub_sub_cancel, add_comm]
  rw [h_eq]
  exact probTvDist_mixProb_right_le (sub_nonneg.mpr hη1) (sub_le_self 1 hη0) p q

/-- Infimum normalized total variation distance `inf_{q ∈ C} d_TV(p, q)` from `p` to a class `C`. -/
def distToClass (p : ProbabilityMeasure X) (C : Set (ProbabilityMeasure X)) : ℝ :=
  sInf ((fun q : ProbabilityMeasure X ↦ probTvDist (p : Measure X) (q : Measure X)) '' C)

/-- Unfolding formula for `distToClass`. -/
lemma distToClass_def (p : ProbabilityMeasure X) (C : Set (ProbabilityMeasure X)) :
    distToClass p C =
      sInf ((fun q : ProbabilityMeasure X ↦ probTvDist (p : Measure X) (q : Measure X)) '' C) := by
  unfold distToClass
  rfl

private lemma bddBelow_image_probTvDist (p : ProbabilityMeasure X)
    (C : Set (ProbabilityMeasure X)) :
    BddBelow
      ((fun q : ProbabilityMeasure X ↦ probTvDist (p : Measure X) (q : Measure X)) '' C) :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact probTvDist_nonneg _ _⟩

/-- Nonnegativity of `distToClass p C` for nonempty classes `C`. -/
lemma distToClass_nonneg {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    (p : ProbabilityMeasure X) : 0 ≤ distToClass p C :=
  le_csInf (hC.image _) (by rintro _ ⟨q, _, rfl⟩; exact probTvDist_nonneg _ _)

/-- Upper bound `distToClass p C ≤ d_TV(p, q)` for any member `q ∈ C`. -/
lemma distToClass_le {p q : ProbabilityMeasure X} {C : Set (ProbabilityMeasure X)} (hq : q ∈ C) :
    distToClass p C ≤ probTvDist (p : Measure X) (q : Measure X) :=
  csInf_le (bddBelow_image_probTvDist p C) ⟨q, hq, rfl⟩

/-- Distance to a class containing `p` is zero. -/
@[simp]
lemma distToClass_eq_zero_of_mem {p : ProbabilityMeasure X} {C : Set (ProbabilityMeasure X)}
    (hp : p ∈ C) : distToClass p C = 0 :=
  le_antisymm ((distToClass_le hp).trans_eq (probTvDist_self _))
    (distToClass_nonneg ⟨p, hp⟩ p)

/-- Lower bound characterization of `distToClass` for nonempty `C`. -/
lemma le_distToClass_iff {p : ProbabilityMeasure X} {C : Set (ProbabilityMeasure X)}
    (hC : C.Nonempty) {r : ℝ} :
    r ≤ distToClass p C ↔ ∀ q ∈ C, r ≤ probTvDist (p : Measure X) (q : Measure X) := by
  rw [distToClass_def, le_csInf_iff (bddBelow_image_probTvDist p C) (hC.image _)]
  exact ⟨fun h q hq ↦ h _ ⟨q, hq, rfl⟩, by rintro h _ ⟨q, hq, rfl⟩; exact h q hq⟩

/-- Existence of a near-optimal representative in `C` within any `ε > 0` of `distToClass p C`. -/
lemma exists_probTvDist_lt_distToClass_add {p : ProbabilityMeasure X}
    {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ C, probTvDist (p : Measure X) (q : Measure X) < distToClass p C + ε := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (hC.image _) (lt_add_of_pos_right (distToClass p C) hε)
  exact ⟨q, hq, hlt⟩

/-- Triangle-like transfer bound for `distToClass` along an `ε₀`-cover. -/
lemma distToClass_le_add_of_cover {C H : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    {ε₀ : ℝ} (hcov : ∀ q ∈ C, ∃ h ∈ H, probTvDist (q : Measure X) (h : Measure X) ≤ ε₀)
    (p : ProbabilityMeasure X) :
    distToClass p H ≤ distToClass p C + ε₀ := by
  by_cases hH : H.Nonempty
  · rw [← sub_le_iff_le_add, le_distToClass_iff hC]
    intro q hq
    obtain ⟨h, hh, hqh⟩ := hcov q hq
    have htri := probTvDist_triangle (p : Measure X) (q : Measure X) (h : Measure X)
    have hle := (distToClass_le hh).trans htri
    linarith
  · obtain ⟨q, hq⟩ := hC
    obtain ⟨h, hh, _⟩ := hcov q hq
    exact absurd ⟨h, hh⟩ hH

/-- Total variation overlap decomposition: if `d_TV(p, q) ≤ η < 1` with `0 ≤ η`, there exist
`q₁, q₂, q₃` such that `p = η q₂ + (1 - η) q₁` and `q = η q₃ + (1 - η) q₁`. -/
lemma exists_commonCore_of_probTvDist_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {p q : ProbabilityMeasure X}
    (htv : probTvDist (p : Measure X) (q : Measure X) ≤ η) :
    ∃ q₁ q₂ q₃ : ProbabilityMeasure X,
      p = mixProb η hη0 hη1.le q₂ q₁ ∧ q = mixProb η hη0 hη1.le q₃ q₁ := by
  by_cases hη_zero : η = 0
  · subst hη_zero
    have htv0 : MeasureTheory.tvDist (p : Measure X) (q : Measure X) = 0 := by
      have h0 : probTvDist (p : Measure X) (q : Measure X) = 0 :=
        le_antisymm htv (probTvDist_nonneg _ _)
      rw [probTvDist_def] at h0
      linarith
    have hpq : p = q := ProbabilityMeasure.toMeasure_injective (tvDist_eq_zero_iff.mp htv0)
    refine ⟨p, p, p, ?_, ?_⟩
    · exact (mixProb_self 0 hη0 hη1.le p).symm
    · rw [hpq, mixProb_self]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition (p : Measure X) (q : Measure X)
    let m : Measure X := (p : Measure X).restrict s + (q : Measure X).restrict sᶜ
    have hm_le_p : m ≤ (p : Measure X) := by
      calc
        m = (p : Measure X).restrict s + (q : Measure X).restrict sᶜ := rfl
        _ ≤ (p : Measure X).restrict s + (p : Measure X).restrict sᶜ :=
          add_le_add_right hs.ge_on_compl _
        _ = (p : Measure X) := Measure.restrict_add_restrict_compl hs.measurableSet
    have hm_le_q : m ≤ (q : Measure X) := by
      calc
        m = (p : Measure X).restrict s + (q : Measure X).restrict sᶜ := rfl
        _ ≤ (q : Measure X).restrict s + (q : Measure X).restrict sᶜ :=
          add_le_add_left hs.le_on _
        _ = (q : Measure X) := Measure.restrict_add_restrict_compl hs.measurableSet
    have _ : IsFiniteMeasure m := isFiniteMeasure_of_le (p : Measure X) hm_le_p
    have hm_real : m.real Set.univ = (p : Measure X).real s + (q : Measure X).real sᶜ := by
      simp only [m, Measure.real, add_apply, Measure.restrict_apply_univ]
      exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    have hprob_eq : probTvDist (p : Measure X) (q : Measure X) = 1 - m.real Set.univ := by
      have hpc : (p : Measure X).real sᶜ = 1 - (p : Measure X).real s := by
        rw [measureReal_compl hs.measurableSet]; simp
      have hqc : (q : Measure X).real sᶜ = 1 - (q : Measure X).real s := by
        rw [measureReal_compl hs.measurableSet]; simp
      rw [probTvDist_def, hs.tvDist_eq, hpc, hqc, hm_real, hqc]
      ring
    have hm_ge : 1 - η ≤ m.real Set.univ := by linarith
    have hm_pos : 0 < m.real Set.univ := lt_of_lt_of_le h1η_pos hm_ge
    let c : ℝ := (1 - η) / m.real Set.univ
    have hc_pos : 0 < c := div_pos h1η_pos hm_pos
    have hc_le : c ≤ 1 := (div_le_one hm_pos).mpr hm_ge
    let m' : Measure X := ENNReal.ofReal c • m
    have hm'_le_m : m' ≤ m := by
      intro A
      rw [smul_apply, smul_eq_mul]
      calc
        ENNReal.ofReal c * m A ≤ 1 * m A := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr hc_le
        _ = m A := one_mul _
    have hm'_le_p : m' ≤ (p : Measure X) := hm'_le_m.trans hm_le_p
    have hm'_le_q : m' ≤ (q : Measure X) := hm'_le_m.trans hm_le_q
    have _ : IsFiniteMeasure m' := isFiniteMeasure_of_le (p : Measure X) hm'_le_p
    have hm'_univ : m' Set.univ = ENNReal.ofReal (1 - η) := by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top m Set.univ),
        ← ENNReal.ofReal_mul hc_pos.le]
      simp only [c, div_mul_cancel₀ _ hm_pos.ne']
    let μ₁ : Measure X := ENNReal.ofReal (1 - η)⁻¹ • m'
    have hμ₁ : IsProbabilityMeasure μ₁ := ⟨by
      rw [smul_apply, smul_eq_mul, hm'_univ,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr h1η_pos.le), inv_mul_cancel₀ h1η_pos.ne',
        ENNReal.ofReal_one]⟩
    have hm'_eq_μ₁ : ENNReal.ofReal (1 - η) • μ₁ = m' := by
      rw [smul_smul, ← ENNReal.ofReal_mul h1η_pos.le, mul_inv_cancel₀ h1η_pos.ne',
        ENNReal.ofReal_one, one_smul]
    let μ₂ : Measure X := ENNReal.ofReal η⁻¹ • ((p : Measure X) - m')
    have hp_sub_univ : ((p : Measure X) - m') Set.univ = ENNReal.ofReal η := by
      rw [Measure.sub_apply MeasurableSet.univ hm'_le_p, measure_univ, hm'_univ,
        ← ennreal_ofReal_add_sub_one hη0 hη1.le, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    have hμ₂ : IsProbabilityMeasure μ₂ := ⟨by
      rw [smul_apply, smul_eq_mul, hp_sub_univ,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne',
        ENNReal.ofReal_one]⟩
    let μ₃ : Measure X := ENNReal.ofReal η⁻¹ • ((q : Measure X) - m')
    have hq_sub_univ : ((q : Measure X) - m') Set.univ = ENNReal.ofReal η := by
      rw [Measure.sub_apply MeasurableSet.univ hm'_le_q, measure_univ, hm'_univ,
        ← ennreal_ofReal_add_sub_one hη0 hη1.le, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    have hμ₃ : IsProbabilityMeasure μ₃ := ⟨by
      rw [smul_apply, smul_eq_mul, hq_sub_univ,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne',
        ENNReal.ofReal_one]⟩
    let q₁ : ProbabilityMeasure X := ⟨μ₁, hμ₁⟩
    let q₂ : ProbabilityMeasure X := ⟨μ₂, hμ₂⟩
    let q₃ : ProbabilityMeasure X := ⟨μ₃, hμ₃⟩
    refine ⟨q₁, q₂, q₃, ?_, ?_⟩
    · apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_mixProb]
      change (p : Measure X) = ENNReal.ofReal η • μ₂ + ENNReal.ofReal (1 - η) • μ₁
      rw [hm'_eq_μ₁, smul_smul, ← ENNReal.ofReal_mul hη0, mul_inv_cancel₀ hη_pos.ne',
        ENNReal.ofReal_one, one_smul, Measure.sub_add_cancel_of_le hm'_le_p]
    · apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_mixProb]
      change (q : Measure X) = ENNReal.ofReal η • μ₃ + ENNReal.ofReal (1 - η) • μ₁
      rw [hm'_eq_μ₁, smul_smul, ← ENNReal.ofReal_mul hη0, mul_inv_cancel₀ hη_pos.ne',
        ENNReal.ofReal_one, one_smul, Measure.sub_add_cancel_of_le hm'_le_q]

end MixturesAndDistance

/-! ### 2. Learning guarantee, sample-law Giry pushforward, and measurability -/

section LearnerCore

variable {X : Type*} [MeasurableSpace X]

/-- Learning event guarantee: drawing `n` i.i.d. samples from `p` and running Markov kernel
`A : Kernel (Fin n → X) (ProbabilityMeasure X)` produces an output `q` with
`probTvDist q target ≤ ε` with probability at least `1 - δ`. -/
def LearnsDist {n : ℕ} (A : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (ε δ : ℝ) : Prop :=
  1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind (A ·)).real
    {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε}

/-- Unfolding formula for `LearnsDist`. -/
lemma learnsDist_def {n : ℕ} (A : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (ε δ : ℝ) :
    LearnsDist A p target ε δ =
      (1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind (A ·)).real
        {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε}) := by
  unfold LearnsDist
  rfl

/-- Characterization of `LearnsDist`. -/
@[simp]
lemma learnsDist_iff {n : ℕ} (A : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (ε δ : ℝ) :
    LearnsDist A p target ε δ ↔
      1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind (A ·)).real
        {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε} := by
  unfold LearnsDist
  exact Iff.rfl

/-- Monotonicity of `LearnsDist` in `(ε, δ)`. -/
lemma LearnsDist.mono {n : ℕ} {A : Kernel (Fin n → X) (ProbabilityMeasure X)}
    [IsMarkovKernel A] {p target : ProbabilityMeasure X} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : LearnsDist A p target ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    LearnsDist A p target ε₂ δ₂ := by
  rw [learnsDist_iff] at h ⊢
  have hsub : {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε₁} ⊆
      {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε₂} :=
    fun _ hq ↦ hq.trans hε
  exact (sub_le_sub_left hδ 1).trans (h.trans (measureReal_mono hsub))

/-- Any Markov kernel learner automatically achieves `ε ≥ 1` against any target distribution. -/
lemma learnsDist_of_one_le {n : ℕ} (A : Kernel (Fin n → X) (ProbabilityMeasure X))
    [IsMarkovKernel A] (p target : ProbabilityMeasure X) {ε : ℝ} (hε : 1 ≤ ε)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    LearnsDist A p target ε δ := by
  let μ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
  have hprob : IsProbabilityMeasure (μ.bind (A ·)) := inferInstance
  have huniv : {q : ProbabilityMeasure X |
      probTvDist (q : Measure X) (target : Measure X) ≤ ε} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (probTvDist_le_one (q : Measure X) (target : Measure X)).trans hε
  rw [learnsDist_iff, show (Measure.pi fun _ : Fin n ↦ (p : Measure X)) = μ from rfl, huniv,
    probReal_univ]
  linarith

/-- On a countably generated measurable space, closed `probTvDist` balls are measurable in the
Giry $\sigma$-algebra on `ProbabilityMeasure X`. -/
lemma measurableSet_ball_probTvDist [CountablyGenerated X]
    (target : ProbabilityMeasure X) (ε : ℝ) :
    MeasurableSet
      {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε} :=
  measurableSet_le
    ((ProbabilityTheory.measurable_tvDist.comp (measurable_id.prodMk measurable_const)).const_mul
      (1 / 2 : ℝ))
    measurable_const

/-- Evaluation of `LearnsDist` for a deterministic learner `Kernel.deterministic f hf` when the
`probTvDist` ball is measurable (automatic under `[CountablyGenerated X]`). -/
lemma learnsDist_deterministic_iff_of_measurableSet {n : ℕ}
    {f : (Fin n → X) → ProbabilityMeasure X} (hf : Measurable f)
    (p target : ProbabilityMeasure X) (ε δ : ℝ)
    (hball : MeasurableSet
      {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε}) :
    LearnsDist (Kernel.deterministic f hf) p target ε δ ↔
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real
        {S : Fin n → X | probTvDist (f S : Measure X) (target : Measure X) ≤ ε} := by
  let μ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
  have hbind : μ.bind (Kernel.deterministic f hf ·) = μ.map f := by
    change (Kernel.deterministic f hf) ∘ₘ μ = μ.map f
    exact Measure.deterministic_comp_eq_map hf
  rw [learnsDist_iff, show (Measure.pi fun _ : Fin n ↦ (p : Measure X)) = μ from rfl,
    hbind, map_measureReal_apply hf hball]
  rfl

/-- Evaluation of `LearnsDist` for `Kernel.deterministic f hf` on countably generated spaces. -/
lemma learnsDist_deterministic_iff [CountablyGenerated X] {n : ℕ}
    {f : (Fin n → X) → ProbabilityMeasure X} (hf : Measurable f)
    (p target : ProbabilityMeasure X) (ε δ : ℝ) :
    LearnsDist (Kernel.deterministic f hf) p target ε δ ↔
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real
        {S : Fin n → X | probTvDist (f S : Measure X) (target : Measure X) ≤ ε} :=
  learnsDist_deterministic_iff_of_measurableSet hf p target ε δ
    (measurableSet_ball_probTvDist target ε)

/-- Giry integral expansion of `LearnsDist` for any Markov kernel `A` on a countably generated
space. -/
lemma learnsDist_iff_integral [CountablyGenerated X] {n : ℕ}
    (A : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel A]
    (p target : ProbabilityMeasure X) (ε δ : ℝ) :
    LearnsDist A p target ε δ ↔
      1 - δ ≤ ∫ S, (A S).real
        {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε}
        ∂(Measure.pi fun _ : Fin n ↦ (p : Measure X)) := by
  let E : Set (ProbabilityMeasure X) :=
    {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ ε}
  have hE : MeasurableSet E := measurableSet_ball_probTvDist target ε
  rw [learnsDist_iff,
    Measure.bind_apply_real A.aemeasurable hE
      (Filter.Eventually.of_forall fun S ↦ measure_ne_top (A S) E)]

end LearnerCore

/-! ### 3. Learnability notions (Section 1.1, Section 3, Section 5, Appendix B, Appendix F) -/

section LearnabilityDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- Realizable distribution learnability with explicit sample-complexity function
`nC : ℝ → ℝ → ℕ`. -/
def IsRealizablyLearnableWith (C : Set (ProbabilityMeasure X)) (nC : ℝ → ℝ → ℕ) : Prop :=
  ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)),
    ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
      ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p ε δ

/-- Unfolding formula for `IsRealizablyLearnableWith`. -/
lemma isRealizablyLearnableWith_def (C : Set (ProbabilityMeasure X)) (nC : ℝ → ℝ → ℕ) :
    IsRealizablyLearnableWith C nC =
      (∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)),
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p ε δ) := by
  unfold IsRealizablyLearnableWith
  rfl

/-- Characterization of `IsRealizablyLearnableWith`. -/
@[simp]
lemma isRealizablyLearnableWith_iff (C : Set (ProbabilityMeasure X)) (nC : ℝ → ℝ → ℕ) :
    IsRealizablyLearnableWith C nC ↔
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)),
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p ε δ := by
  unfold IsRealizablyLearnableWith
  exact Iff.rfl

/-- Definition (Learnability / realizable learnability), `Arxiv_version.tex:146-150`. -/
def IsRealizablyLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ nC : ℝ → ℝ → ℕ, IsRealizablyLearnableWith C nC

/-- Unfolding formula for `IsRealizablyLearnable`. -/
lemma isRealizablyLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsRealizablyLearnable C = ∃ nC : ℝ → ℝ → ℕ, IsRealizablyLearnableWith C nC := by
  unfold IsRealizablyLearnable
  rfl

/-- Characterization of `IsRealizablyLearnable`. -/
@[simp]
lemma isRealizablyLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsRealizablyLearnable C ↔ ∃ nC : ℝ → ℝ → ℕ, IsRealizablyLearnableWith C nC := by
  unfold IsRealizablyLearnable
  exact Iff.rfl

/-- Definition (`def:robust-learnability`, `Arxiv_version.tex:158-166`): `α`-robust (agnostic)
learnability of a nonempty distribution class `C`. -/
def IsAlphaRobustlyLearnable (C : Set (ProbabilityMeasure X)) (α : ℝ) : Prop :=
  C.Nonempty ∧
    ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
      ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * distToClass p C + ε) δ

/-- Unfolding formula for `IsAlphaRobustlyLearnable`. -/
lemma isAlphaRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaRobustlyLearnable C α =
      (C.Nonempty ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * distToClass p C + ε) δ) := by
  unfold IsAlphaRobustlyLearnable
  rfl

/-- Characterization of `IsAlphaRobustlyLearnable`. -/
@[simp]
lemma isAlphaRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaRobustlyLearnable C α ↔
      C.Nonempty ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * distToClass p C + ε) δ := by
  unfold IsAlphaRobustlyLearnable
  exact Iff.rfl

/-- Robust (agnostic) learnability: `C` is `α`-robustly learnable for some `α > 0`. -/
def IsRobustlyLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ α : ℝ, 0 < α ∧ IsAlphaRobustlyLearnable C α

/-- Unfolding formula for `IsRobustlyLearnable`. -/
lemma isRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsRobustlyLearnable C = ∃ α : ℝ, 0 < α ∧ IsAlphaRobustlyLearnable C α := by
  unfold IsRobustlyLearnable
  rfl

/-- Characterization of `IsRobustlyLearnable`. -/
@[simp]
lemma isRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsRobustlyLearnable C ↔ ∃ α : ℝ, 0 < α ∧ IsAlphaRobustlyLearnable C α := by
  unfold IsRobustlyLearnable
  exact Iff.rfl

/-- Definition (Additively robust learnability), `Arxiv_version.tex:171-176`. -/
def IsAlphaAdditivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) (α : ℝ) : Prop :=
  ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
    ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
      ⦃p : ProbabilityMeasure X⦄, p ∈ C →
      ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
          LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p)
            (mixProb η hη0.le hη1.le q p) (α * η + ε) δ

/-- Unfolding formula for `IsAlphaAdditivelyRobustlyLearnable`. -/
lemma isAlphaAdditivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaAdditivelyRobustlyLearnable C α =
      (∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
          ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
              LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p)
                (mixProb η hη0.le hη1.le q p) (α * η + ε) δ) := by
  unfold IsAlphaAdditivelyRobustlyLearnable
  rfl

/-- Characterization of `IsAlphaAdditivelyRobustlyLearnable`. -/
@[simp]
lemma isAlphaAdditivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaAdditivelyRobustlyLearnable C α ↔
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
          ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
              LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p)
                (mixProb η hη0.le hη1.le q p) (α * η + ε) δ := by
  unfold IsAlphaAdditivelyRobustlyLearnable
  exact Iff.rfl

/-- Existential additively robust learnability. -/
def IsAdditivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ α : ℝ, IsAlphaAdditivelyRobustlyLearnable C α

/-- Unfolding formula for `IsAdditivelyRobustlyLearnable`. -/
lemma isAdditivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsAdditivelyRobustlyLearnable C = ∃ α : ℝ, IsAlphaAdditivelyRobustlyLearnable C α := by
  unfold IsAdditivelyRobustlyLearnable
  rfl

/-- Characterization of `IsAdditivelyRobustlyLearnable`. -/
@[simp]
lemma isAdditivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsAdditivelyRobustlyLearnable C ↔ ∃ α : ℝ, IsAlphaAdditivelyRobustlyLearnable C α := by
  unfold IsAdditivelyRobustlyLearnable
  exact Iff.rfl

/-- Huber additive `α`-robust learnability (`Arxiv_version.tex:178`): recovering the uncorrupted
distribution `p ∈ C` within `α * η + ε` from i.i.d. samples of `η q + (1 - η) p`. -/
def IsAlphaHuberAdditivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) (α : ℝ) : Prop :=
  ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
    ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
      ⦃p : ProbabilityMeasure X⦄, p ∈ C →
      ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
          LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p) p (α * η + ε) δ

/-- Unfolding formula for `IsAlphaHuberAdditivelyRobustlyLearnable`. -/
lemma isAlphaHuberAdditivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaHuberAdditivelyRobustlyLearnable C α =
      (∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
          ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
              LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p) p (α * η + ε) δ) := by
  unfold IsAlphaHuberAdditivelyRobustlyLearnable
  rfl

/-- Characterization of `IsAlphaHuberAdditivelyRobustlyLearnable`. -/
@[simp]
lemma isAlphaHuberAdditivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaHuberAdditivelyRobustlyLearnable C α ↔
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
          ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
              LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p) p (α * η + ε) δ := by
  unfold IsAlphaHuberAdditivelyRobustlyLearnable
  exact Iff.rfl

/-- Definition (Subtractive robust learnability), `Arxiv_version.tex:180-185`. -/
def IsAlphaSubtractivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) (α : ℝ) : Prop :=
  ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
    ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (p : ProbabilityMeasure X),
      (∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C) →
      ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ

/-- Unfolding formula for `IsAlphaSubtractivelyRobustlyLearnable`. -/
lemma isAlphaSubtractivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaSubtractivelyRobustlyLearnable C α =
      (∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (p : ProbabilityMeasure X),
          (∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C) →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ) := by
  unfold IsAlphaSubtractivelyRobustlyLearnable
  rfl

/-- Characterization of `IsAlphaSubtractivelyRobustlyLearnable`. -/
@[simp]
lemma isAlphaSubtractivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    IsAlphaSubtractivelyRobustlyLearnable C α ↔
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ ⦃η : ℝ⦄ (hη0 : 0 < η) (hη1 : η < 1) (p : ProbabilityMeasure X),
          (∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C) →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ := by
  unfold IsAlphaSubtractivelyRobustlyLearnable
  exact Iff.rfl

/-- Existential subtractively robust learnability. -/
def IsSubtractivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ α : ℝ, IsAlphaSubtractivelyRobustlyLearnable C α

/-- Unfolding formula for `IsSubtractivelyRobustlyLearnable`. -/
lemma isSubtractivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsSubtractivelyRobustlyLearnable C = ∃ α : ℝ, IsAlphaSubtractivelyRobustlyLearnable C α := by
  unfold IsSubtractivelyRobustlyLearnable
  rfl

/-- Characterization of `IsSubtractivelyRobustlyLearnable`. -/
@[simp]
lemma isSubtractivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsSubtractivelyRobustlyLearnable C ↔ ∃ α : ℝ, IsAlphaSubtractivelyRobustlyLearnable C α := by
  unfold IsSubtractivelyRobustlyLearnable
  exact Iff.rfl

/-- Definition (`def:weak-learn`, `Arxiv_version.tex:581-585`, repaired from `< δ` to
`≥ 1 - δ`): `ε`-weak learnability of `C`. -/
def IsWeaklyLearnable (C : Set (ProbabilityMeasure X)) (ε : ℝ) : Prop :=
  ∃ (A : ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ δ n, IsMarkovKernel (A δ n)) (nC : ℝ → ℕ),
    ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC δ ≤ n → LearnsDist (A δ n) p p ε δ

/-- Unfolding formula for `IsWeaklyLearnable`. -/
lemma isWeaklyLearnable_def (C : Set (ProbabilityMeasure X)) (ε : ℝ) :
    IsWeaklyLearnable C ε =
      (∃ (A : ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ δ n, IsMarkovKernel (A δ n)) (nC : ℝ → ℕ),
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC δ ≤ n → LearnsDist (A δ n) p p ε δ) := by
  unfold IsWeaklyLearnable
  rfl

/-- Characterization of `IsWeaklyLearnable`. -/
@[simp]
lemma isWeaklyLearnable_iff (C : Set (ProbabilityMeasure X)) (ε : ℝ) :
    IsWeaklyLearnable C ε ↔
      ∃ (A : ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ δ n, IsMarkovKernel (A δ n)) (nC : ℝ → ℕ),
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC δ ≤ n → LearnsDist (A δ n) p p ε δ := by
  unfold IsWeaklyLearnable
  exact Iff.rfl

/-- Definition (Approximate DP learnable class), `Arxiv_version.tex:1150-1161`: using
`InformationTheory.IsDifferentiallyPrivate` for privacy parameters `(ε, δ) ∈ (0, 1)^2` and accuracy
`(α, β) ∈ (0, 1)^2`. -/
def IsApproxDPLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ (A : ℝ → ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ α β ε δ n, IsMarkovKernel (A α β ε δ n)) (nC : ℝ → ℝ → ℝ → ℝ → ℕ),
    ∀ ⦃α β ε δ : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ ⦃n : ℕ⦄, nC α β ε δ ≤ n →
        InformationTheory.IsDifferentiallyPrivate
          (fun S ↦ (A α β ε δ n S : Measure (ProbabilityMeasure X))) ε δ ∧
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε δ n) p p α β

/-- Unfolding formula for `IsApproxDPLearnable`. -/
lemma isApproxDPLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsApproxDPLearnable C =
      (∃ (A : ℝ → ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ α β ε δ n, IsMarkovKernel (A α β ε δ n)) (nC : ℝ → ℝ → ℝ → ℝ → ℕ),
        ∀ ⦃α β ε δ : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃n : ℕ⦄, nC α β ε δ ≤ n →
            InformationTheory.IsDifferentiallyPrivate
              (fun S ↦ (A α β ε δ n S : Measure (ProbabilityMeasure X))) ε δ ∧
            ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε δ n) p p α β) := by
  unfold IsApproxDPLearnable
  rfl

/-- Characterization of `IsApproxDPLearnable`. -/
@[simp]
lemma isApproxDPLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsApproxDPLearnable C ↔
      ∃ (A : ℝ → ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ α β ε δ n, IsMarkovKernel (A α β ε δ n)) (nC : ℝ → ℝ → ℝ → ℝ → ℕ),
        ∀ ⦃α β ε δ : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃n : ℕ⦄, nC α β ε δ ≤ n →
            InformationTheory.IsDifferentiallyPrivate
              (fun S ↦ (A α β ε δ n S : Measure (ProbabilityMeasure X))) ε δ ∧
            ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε δ n) p p α β := by
  unfold IsApproxDPLearnable
  exact Iff.rfl

/-- Definition (Pure DP learnable class), `Arxiv_version.tex:1160`: `(ε, 0)`-DP with sample
complexity `nC α β ε`. -/
def IsPureDPLearnable (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
    (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
    ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
      ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
        InformationTheory.IsDifferentiallyPrivate
          (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
        ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε n) p p α β

/-- Unfolding formula for `IsPureDPLearnable`. -/
lemma isPureDPLearnable_def (C : Set (ProbabilityMeasure X)) :
    IsPureDPLearnable C =
      (∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
        ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
          ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
            InformationTheory.IsDifferentiallyPrivate
              (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
            ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε n) p p α β) := by
  unfold IsPureDPLearnable
  rfl

/-- Characterization of `IsPureDPLearnable`. -/
@[simp]
lemma isPureDPLearnable_iff (C : Set (ProbabilityMeasure X)) :
    IsPureDPLearnable C ↔
      ∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
        ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
          ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
            InformationTheory.IsDifferentiallyPrivate
              (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
            ∀ ⦃p : ProbabilityMeasure X⦄, p ∈ C → LearnsDist (A α β ε n) p p α β := by
  unfold IsPureDPLearnable
  exact Iff.rfl

/-- Pure DP `γ`-robust learnability (`Arxiv_version.tex:1217-1219`): `(ε, 0)`-DP learning achieving
`γ * distToClass p C + α` accuracy for every `p`. -/
def IsPureDPAlphaRobustlyLearnable (C : Set (ProbabilityMeasure X)) (γ : ℝ) : Prop :=
  C.Nonempty ∧
    ∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
      ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
        ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
          InformationTheory.IsDifferentiallyPrivate
            (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
          ∀ p : ProbabilityMeasure X, LearnsDist (A α β ε n) p p (γ * distToClass p C + α) β

/-- Unfolding formula for `IsPureDPAlphaRobustlyLearnable`. -/
lemma isPureDPAlphaRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (γ : ℝ) :
    IsPureDPAlphaRobustlyLearnable C γ =
      (C.Nonempty ∧
        ∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
          ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
            ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
              InformationTheory.IsDifferentiallyPrivate
                (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
              ∀ p : ProbabilityMeasure X,
                LearnsDist (A α β ε n) p p (γ * distToClass p C + α) β) := by
  unfold IsPureDPAlphaRobustlyLearnable
  rfl

/-- Characterization of `IsPureDPAlphaRobustlyLearnable`. -/
@[simp]
lemma isPureDPAlphaRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (γ : ℝ) :
    IsPureDPAlphaRobustlyLearnable C γ ↔
      C.Nonempty ∧
        ∃ (A : ℝ → ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ α β ε n, IsMarkovKernel (A α β ε n)) (nC : ℝ → ℝ → ℝ → ℕ),
          ∀ ⦃α β ε : ℝ⦄, 0 < α → α < 1 → 0 < β → β < 1 → 0 < ε → ε < 1 →
            ∀ ⦃n : ℕ⦄, nC α β ε ≤ n →
              InformationTheory.IsDifferentiallyPrivate
                (fun S ↦ (A α β ε n S : Measure (ProbabilityMeasure X))) ε 0 ∧
              ∀ p : ProbabilityMeasure X,
                LearnsDist (A α β ε n) p p (γ * distToClass p C + α) β := by
  unfold IsPureDPAlphaRobustlyLearnable
  exact Iff.rfl

/-- Definition (`def:knowncorruption`, `Arxiv_version.tex:1309-1311`): `(η, α)`-robust
learnability with known corruption level `0 ≤ η ≤ 1` (repaired upper endpoint from missing `1`). -/
def IsKnownRobustlyLearnable (C : Set (ProbabilityMeasure X)) (η α : ℝ) : Prop :=
  C.Nonempty ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < α ∧
    ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
      ∀ (p : ProbabilityMeasure X), distToClass p C ≤ η →
        ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ

/-- Unfolding formula for `IsKnownRobustlyLearnable`. -/
lemma isKnownRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownRobustlyLearnable C η α =
      (C.Nonempty ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X), distToClass p C ≤ η →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ) := by
  unfold IsKnownRobustlyLearnable
  rfl

/-- Characterization of `IsKnownRobustlyLearnable`. -/
@[simp]
lemma isKnownRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownRobustlyLearnable C η α ↔
      C.Nonempty ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X), distToClass p C ≤ η →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ := by
  unfold IsKnownRobustlyLearnable
  exact Iff.rfl

/-- Definition (`def:knowncorruption`, `Arxiv_version.tex:1312`): `η`-additive `α`-robust
learnability with known corruption level `0 ≤ η ≤ 1`. -/
def IsKnownAdditivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) (η α : ℝ) : Prop :=
  ∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
    ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
      ∀ (q : ProbabilityMeasure X) ⦃p : ProbabilityMeasure X⦄, p ∈ C →
        ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
            LearnsDist (A ε δ n) (mixProb η hη0 hη1 q p)
              (mixProb η hη0 hη1 q p) (α * η + ε) δ

/-- Unfolding formula for `IsKnownAdditivelyRobustlyLearnable`. -/
lemma isKnownAdditivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownAdditivelyRobustlyLearnable C η α =
      (∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (q : ProbabilityMeasure X) ⦃p : ProbabilityMeasure X⦄, p ∈ C →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
                LearnsDist (A ε δ n) (mixProb η hη0 hη1 q p)
                  (mixProb η hη0 hη1 q p) (α * η + ε) δ) := by
  unfold IsKnownAdditivelyRobustlyLearnable
  rfl

/-- Characterization of `IsKnownAdditivelyRobustlyLearnable`. -/
@[simp]
lemma isKnownAdditivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownAdditivelyRobustlyLearnable C η α ↔
      ∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (q : ProbabilityMeasure X) ⦃p : ProbabilityMeasure X⦄, p ∈ C →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
                LearnsDist (A ε δ n) (mixProb η hη0 hη1 q p)
                  (mixProb η hη0 hη1 q p) (α * η + ε) δ := by
  unfold IsKnownAdditivelyRobustlyLearnable
  exact Iff.rfl

/-- Definition (`def:knowncorruption`, `Arxiv_version.tex:1313`): `η`-subtractive `α`-robust
learnability with known corruption level `0 ≤ η ≤ 1`. -/
def IsKnownSubtractivelyRobustlyLearnable (C : Set (ProbabilityMeasure X)) (η α : ℝ) : Prop :=
  ∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
    ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
      ∀ (p : ProbabilityMeasure X),
        (∃ q : ProbabilityMeasure X, mixProb η hη0 hη1 q p ∈ C) →
        ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ

/-- Unfolding formula for `IsKnownSubtractivelyRobustlyLearnable`. -/
lemma isKnownSubtractivelyRobustlyLearnable_def (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownSubtractivelyRobustlyLearnable C η α =
      (∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X),
            (∃ q : ProbabilityMeasure X, mixProb η hη0 hη1 q p ∈ C) →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ) := by
  unfold IsKnownSubtractivelyRobustlyLearnable
  rfl

/-- Characterization of `IsKnownSubtractivelyRobustlyLearnable`. -/
@[simp]
lemma isKnownSubtractivelyRobustlyLearnable_iff (C : Set (ProbabilityMeasure X)) (η α : ℝ) :
    IsKnownSubtractivelyRobustlyLearnable C η α ↔
      ∃ (hη0 : 0 ≤ η) (hη1 : η ≤ 1), 0 < α ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X),
            (∃ q : ProbabilityMeasure X, mixProb η hη0 hη1 q p ∈ C) →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ := by
  unfold IsKnownSubtractivelyRobustlyLearnable
  exact Iff.rfl

end LearnabilityDefinitions

/-- Deterministic sample compression decoder mapping a finite list of domain samples and a finite
list of bits to a distribution over `X` (`Arxiv_version.tex:1888-1892` and `1940-1942`). -/
structure SampleDecoder (X : Type*) [MeasurableSpace X] where
  /-- Decoding map taking compressed samples and auxiliary bits to a probability distribution. -/
  decode : List X → List Bool → ProbabilityMeasure X

section CompressionDefinitions

variable {X : Type*} [MeasurableSpace X]

/-- A decoder is proper for `C` if every output belongs to `C`. -/
def SampleDecoder.IsProper (J : SampleDecoder X) (C : Set (ProbabilityMeasure X)) : Prop :=
  ∀ L B, J.decode L B ∈ C

/-- Unfolding formula for `SampleDecoder.IsProper`. -/
lemma sampleDecoder_isProper_def (J : SampleDecoder X) (C : Set (ProbabilityMeasure X)) :
    J.IsProper C = ∀ L B, J.decode L B ∈ C := by
  unfold SampleDecoder.IsProper
  rfl

/-- Repaired `(τ, t, n)` `r`-robust sample compression (`def_robustcompression`,
`Arxiv_version.tex:1896-1904` with `L1118` accuracy
`probTvDist (J.decode L B) p ≤ probTvDist p q + ε`):
for every `q ∈ C`, `p` with `probTvDist p q ≤ r`, and `ε ∈ (0, 1)`, with probability at least
`2 / 3` over `S ~ p^(n ε)`, there exist a sub-sequence `L` of elements of `S` of length
`≤ τ ε` and bits `B` of length `≤ t ε` decoding within `probTvDist p q + ε` of `p`. -/
def HasRobustCompressionWith (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ J : SampleDecoder X,
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
          (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
            {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
              L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                  probTvDist (p : Measure X) (q : Measure X) + ε}

/-- Unfolding formula for `HasRobustCompressionWith`. -/
lemma hasRobustCompressionWith_def (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) :
    HasRobustCompressionWith C τ t n r =
      (0 ≤ r ∧ ∃ J : SampleDecoder X,
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
            ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
              (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
                {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                  L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                    probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                      probTvDist (p : Measure X) (q : Measure X) + ε}) := by
  unfold HasRobustCompressionWith
  rfl

/-- Characterization of `HasRobustCompressionWith`. -/
@[simp]
lemma hasRobustCompressionWith_iff (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) :
    HasRobustCompressionWith C τ t n r ↔
      0 ≤ r ∧ ∃ J : SampleDecoder X,
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
            ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
              (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
                {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                  L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                    probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                      probTvDist (p : Measure X) (q : Measure X) + ε} := by
  unfold HasRobustCompressionWith
  exact Iff.rfl

/-- Realizable `(τ, t, n)` sample compression (`r = 0` specialization of
`HasRobustCompressionWith`). -/
def HasRealizableCompressionWith (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) : Prop :=
  ∃ J : SampleDecoder X,
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
        (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
          {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
            L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
              probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε}

/-- Unfolding formula for `HasRealizableCompressionWith`. -/
lemma hasRealizableCompressionWith_def (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) :
    HasRealizableCompressionWith C τ t n =
      (∃ J : SampleDecoder X,
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
            (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
              {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                  probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε}) := by
  unfold HasRealizableCompressionWith
  rfl

/-- Characterization of `HasRealizableCompressionWith`. -/
@[simp]
lemma hasRealizableCompressionWith_iff (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) :
    HasRealizableCompressionWith C τ t n ↔
      ∃ J : SampleDecoder X,
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
            (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
              {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                  probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε} := by
  unfold HasRealizableCompressionWith
  exact Iff.rfl

/-- Existence of a realizable sample compression scheme (`τ, t, n`). -/
def HasRealizableCompression (C : Set (ProbabilityMeasure X)) : Prop :=
  ∃ τ t n : ℝ → ℕ, HasRealizableCompressionWith C τ t n

/-- Existence of an `α`-robust sample compression scheme (`Arxiv_version.tex:1122`: corresponding to
`r > 0` with `max 3 (2 / r) ≤ α`, or `r = 2 / α` for `α ≥ 2`, `r = 1` for `α ≥ 3`; here stated as
existence of an `r`-robust compression scheme with `0 < r` and `max 3 (2 / r) ≤ α`). -/
def HasAlphaRobustCompression (C : Set (ProbabilityMeasure X)) (α : ℝ) : Prop :=
  ∃ (τ t n : ℝ → ℕ) (r : ℝ), 0 < r ∧ max 3 (2 / r) ≤ α ∧ HasRobustCompressionWith C τ t n r

/-- Unfolding formula for `HasRealizableCompression`. -/
lemma hasRealizableCompression_def (C : Set (ProbabilityMeasure X)) :
    HasRealizableCompression C = ∃ τ t n : ℝ → ℕ, HasRealizableCompressionWith C τ t n := by
  unfold HasRealizableCompression
  rfl

/-- Unfolding formula for `HasAlphaRobustCompression`. -/
lemma hasAlphaRobustCompression_def (C : Set (ProbabilityMeasure X)) (α : ℝ) :
    HasAlphaRobustCompression C α =
      ∃ (τ t n : ℝ → ℕ) (r : ℝ), 0 < r ∧ max 3 (2 / r) ≤ α ∧
        HasRobustCompressionWith C τ t n r := by
  unfold HasAlphaRobustCompression
  rfl

end CompressionDefinitions

/-! ### 4. Direct implications between learnability models (`L178, L187-192, L586, L1317-1320`) -/

section DirectImplications

variable {X : Type*} [MeasurableSpace X]

/-- Monotonicity of `IsAlphaRobustlyLearnable` in `α`. -/
lemma IsAlphaRobustlyLearnable.mono {C : Set (ProbabilityMeasure X)} {α₁ α₂ : ℝ}
    (h : IsAlphaRobustlyLearnable C α₁) (hα : α₁ ≤ α₂) :
    IsAlphaRobustlyLearnable C α₂ := by
  rcases h with ⟨hC, A, hK, nC, hlearn⟩
  refine ⟨hC, A, hK, nC, fun p ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  refine (hlearn p hε0 hε1 hδ0 hδ1 hn).mono ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right hα (distToClass_nonneg hC p)) le_rfl

/-- Monotonicity of `IsAlphaSubtractivelyRobustlyLearnable` in `α`. -/
lemma IsAlphaSubtractivelyRobustlyLearnable.mono {C : Set (ProbabilityMeasure X)} {α₁ α₂ : ℝ}
    (h : IsAlphaSubtractivelyRobustlyLearnable C α₁) (hα : α₁ ≤ α₂) :
    IsAlphaSubtractivelyRobustlyLearnable C α₂ := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  refine (hlearn hη0 hη1 p hp hε0 hε1 hδ0 hδ1 hn).mono ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right hα hη0.le) le_rfl

/-- Monotonicity of `IsAlphaAdditivelyRobustlyLearnable` in `α`. -/
lemma IsAlphaAdditivelyRobustlyLearnable.mono {C : Set (ProbabilityMeasure X)} {α₁ α₂ : ℝ}
    (h : IsAlphaAdditivelyRobustlyLearnable C α₁) (hα : α₁ ≤ α₂) :
    IsAlphaAdditivelyRobustlyLearnable C α₂ := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  refine (hlearn hη0 hη1 q hp hε0 hε1 hδ0 hδ1 hn).mono ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right hα hη0.le) le_rfl

/-- Additive `α`-robustness implies Huber additive `(α + 1)`-robustness
(`Arxiv_version.tex:178`). -/
theorem IsAlphaAdditivelyRobustlyLearnable.huber {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (h : IsAlphaAdditivelyRobustlyLearnable C α) :
    IsAlphaHuberAdditivelyRobustlyLearnable C (α + 1) := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  have h1 := hlearn hη0 hη1 q hp hε0 hε1 hδ0 hδ1 hn
  rw [learnsDist_iff] at h1 ⊢
  refine h1.trans (measureReal_mono fun r hr ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have htri := probTvDist_triangle (r : Measure X)
    (mixProb η hη0.le hη1.le q p : Measure X) (p : Measure X)
  have hmix := probTvDist_mixProb_right_le hη0.le hη1.le q p
  linarith

/-- Huber additive `α`-robustness implies additive `(α + 1)`-robustness
(`Arxiv_version.tex:178`). -/
theorem IsAlphaHuberAdditivelyRobustlyLearnable.additive {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (h : IsAlphaHuberAdditivelyRobustlyLearnable C α) :
    IsAlphaAdditivelyRobustlyLearnable C (α + 1) := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  have h1 := hlearn hη0 hη1 q hp hε0 hε1 hδ0 hδ1 hn
  rw [learnsDist_iff] at h1 ⊢
  refine h1.trans (measureReal_mono fun r hr ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have htri := probTvDist_triangle (r : Measure X) (p : Measure X)
    (mixProb η hη0.le hη1.le q p : Measure X)
  have hmix := probTvDist_mixProb_right_le hη0.le hη1.le q p
  rw [probTvDist_comm (p : Measure X)] at htri
  linarith

/-- Robust `α`-learnability (`0 ≤ α`) implies additive `α`-robustness (`Arxiv_version.tex:189`). -/
theorem IsAlphaRobustlyLearnable.additive {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (hα : 0 ≤ α) (h : IsAlphaRobustlyLearnable C α) :
    IsAlphaAdditivelyRobustlyLearnable C α := by
  rcases h with ⟨_, A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  refine (hlearn (mixProb η hη0.le hη1.le q p) hε0 hε1 hδ0 hδ1 hn).mono ?_ le_rfl
  have hdist : distToClass (mixProb η hη0.le hη1.le q p) C ≤ η :=
    (distToClass_le hp).trans (probTvDist_mixProb_right_le hη0.le hη1.le q p)
  exact add_le_add (mul_le_mul_of_nonneg_left hdist hα) le_rfl

/-- Robust `α`-learnability (`0 ≤ α`) implies subtractive `α`-robustness
(`Arxiv_version.tex:189`). -/
theorem IsAlphaRobustlyLearnable.subtractive {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (hα : 0 ≤ α) (h : IsAlphaRobustlyLearnable C α) :
    IsAlphaSubtractivelyRobustlyLearnable C α := by
  rcases h with ⟨_, A, hK, nC, hlearn⟩
  refine ⟨A, hK, nC, fun η hη0 hη1 p ⟨q, hqC⟩ ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  refine (hlearn p hε0 hε1 hδ0 hδ1 hn).mono ?_ le_rfl
  have hdist : distToClass p C ≤ η := by
    have h1 : distToClass p C ≤
        probTvDist (p : Measure X) (mixProb η hη0.le hη1.le q p : Measure X) :=
      distToClass_le hqC
    rw [probTvDist_comm] at h1
    exact h1.trans (probTvDist_mixProb_right_le hη0.le hη1.le q p)
  exact add_le_add (mul_le_mul_of_nonneg_left hdist hα) le_rfl

/-- Additively `α`-robust learnability implies realizable learnability (`Arxiv_version.tex:190`). -/
theorem IsAlphaAdditivelyRobustlyLearnable.realizable {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (h : IsAlphaAdditivelyRobustlyLearnable C α) : IsRealizablyLearnable C := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨fun ε δ ↦ nC (ε / 2) δ, fun ε δ n ↦ A (ε / 2) δ n, fun _ _ _ ↦ hK _ _ _,
    fun p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK (ε / 2) δ n
  let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * (max α 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε0 (by positivity))
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hαη : α * η ≤ ε / 2 := by
    have hη_le : η ≤ ε / (2 * max α 1) := min_le_right _ _
    have hmax_pos : (0 : ℝ) < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc
      α * η ≤ max α 1 * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le
      _ ≤ max α 1 * (ε / (2 * max α 1)) := mul_le_mul_of_nonneg_left hη_le hmax_pos.le
      _ = ε / 2 := by field_simp [hmax_pos.ne']
  have h1 := hlearn hη0 hη1 p hp (half_pos hε0) (by linarith) hδ0 hδ1 hn
  rw [mixProb_self] at h1
  exact h1.mono (by linarith) le_rfl

/-- Subtractively `α`-robust learnability implies realizable learnability
(`Arxiv_version.tex:191`). -/
theorem IsAlphaSubtractivelyRobustlyLearnable.realizable {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (h : IsAlphaSubtractivelyRobustlyLearnable C α) : IsRealizablyLearnable C := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨fun ε δ ↦ nC (ε / 2) δ, fun ε δ n ↦ A (ε / 2) δ n, fun _ _ _ ↦ hK _ _ _,
    fun p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK (ε / 2) δ n
  let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * (max α 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε0 (by positivity))
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hαη : α * η ≤ ε / 2 := by
    have hη_le : η ≤ ε / (2 * max α 1) := min_le_right _ _
    have hmax_pos : (0 : ℝ) < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc
      α * η ≤ max α 1 * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le
      _ ≤ max α 1 * (ε / (2 * max α 1)) := mul_le_mul_of_nonneg_left hη_le hmax_pos.le
      _ = ε / 2 := by field_simp [hmax_pos.ne']
  have hp_mix : ∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C :=
    ⟨p, by simpa using hp⟩
  exact (hlearn hη0 hη1 p hp_mix (half_pos hε0) (by linarith) hδ0 hδ1 hn).mono
    (by linarith) le_rfl

/-- Any nonempty subtractively `α`-robustly learnable class must have `0 ≤ α`. -/
lemma IsAlphaSubtractivelyRobustlyLearnable.nonneg {C : Set (ProbabilityMeasure X)}
    (hC : C.Nonempty) {α : ℝ} (h : IsAlphaSubtractivelyRobustlyLearnable C α) : 0 ≤ α := by
  by_contra hlt
  push Not at hlt
  rcases h with ⟨A, hK, nC, hlearn⟩
  obtain ⟨p, hp⟩ := hC
  let ε : ℝ := min (1 / 2 : ℝ) (-α / 4)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := hlearn (η := 1 / 2) (by norm_num) (by norm_num) p ⟨p, by simpa using hp⟩
    hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
  rw [learnsDist_iff] at h1
  have hempty : {q : ProbabilityMeasure X |
      probTvDist (q : Measure X) (p : Measure X) ≤ α * (1 / 2 : ℝ) + ε} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hε_le : ε ≤ -α / 4 := min_le_right _ _
    linarith [probTvDist_nonneg (q : Measure X) (p : Measure X)]
  rw [hempty, measureReal_empty] at h1
  linarith

/-- Realizable learnability implies `ε`-weak learnability for every `ε ∈ (0, 1)`
(`Arxiv_version.tex:586`). -/
theorem IsRealizablyLearnable.weaklyLearnable {C : Set (ProbabilityMeasure X)}
    (h : IsRealizablyLearnable C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsWeaklyLearnable C ε := by
  rcases h with ⟨nC, A, hK, hlearn⟩
  exact ⟨fun δ ↦ A ε δ, fun _ _ ↦ hK _ _ _, fun δ ↦ nC ε δ,
    fun _ hp _ hδ0 hδ1 _ hn ↦ hlearn hp hε0 hε1 hδ0 hδ1 hn⟩

/-- Approximate DP learnability implies realizable learnability (`Arxiv_version.tex:1176`). -/
theorem IsApproxDPLearnable.realizable {C : Set (ProbabilityMeasure X)}
    (h : IsApproxDPLearnable C) : IsRealizablyLearnable C := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  exact ⟨fun ε δ ↦ nC ε δ (1 / 2) (1 / 2), fun ε δ ↦ A ε δ (1 / 2) (1 / 2),
    fun _ _ _ ↦ hK _ _ _ _ _, fun _ hp _ _ hε0 hε1 hδ0 hδ1 _ hn ↦
      (hlearn hε0 hε1 hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn).2 hp⟩

/-- Pure DP learnability implies approximate DP learnability. -/
theorem IsPureDPLearnable.approxDP {C : Set (ProbabilityMeasure X)}
    (h : IsPureDPLearnable C) : IsApproxDPLearnable C := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  refine ⟨fun α β ε _ ↦ A α β ε, fun _ _ _ _ _ ↦ hK _ _ _ _,
    fun α β ε _ ↦ nC α β ε, fun α β ε δ hα0 hα1 hβ0 hβ1 hε0 hε1 hδ0 _ n hn ↦ ?_⟩
  have h1 := hlearn hα0 hα1 hβ0 hβ1 hε0 hε1 hn
  exact ⟨h1.1.mono le_rfl hδ0.le, h1.2⟩

/-- Robust `α`-learnability implies known-corruption `(η, α)`-robustness for `0 < η < 1` and
`0 < α` (`Arxiv_version.tex:1318`). -/
theorem IsAlphaRobustlyLearnable.knownRobust {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (hα : 0 < α) (h : IsAlphaRobustlyLearnable C α) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    IsKnownRobustlyLearnable C η α := by
  rcases h with ⟨hC, A, hK, nC, hlearn⟩
  refine ⟨hC, hη0.le, hη1.le, hα, A, hK, nC, fun p hp ε δ hε0 hε1 hδ0 hδ1 n hn ↦ ?_⟩
  have := hK ε δ n
  exact (hlearn p hε0 hε1 hδ0 hδ1 hn).mono
    (add_le_add (mul_le_mul_of_nonneg_left hp hα.le) le_rfl) le_rfl

/-- Additive `α`-robustness implies known-corruption `η`-additive `α`-robustness for `0 < η < 1`
and `0 < α` (`Arxiv_version.tex:1319`). -/
theorem IsAlphaAdditivelyRobustlyLearnable.knownAdditive {C : Set (ProbabilityMeasure X)} {α : ℝ}
    (hα : 0 < α) (h : IsAlphaAdditivelyRobustlyLearnable C α) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    IsKnownAdditivelyRobustlyLearnable C η α := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  exact ⟨hη0.le, hη1.le, hα, A, hK, nC,
    fun q _ hp _ _ hε0 hε1 hδ0 hδ1 _ hn ↦ hlearn hη0 hη1 q hp hε0 hε1 hδ0 hδ1 hn⟩

/-- Subtractive `α`-robustness implies known-corruption `η`-subtractive `α`-robustness for
`0 < η < 1` and `0 < α` (`Arxiv_version.tex:1320`). -/
theorem IsAlphaSubtractivelyRobustlyLearnable.knownSubtractive
    {C : Set (ProbabilityMeasure X)} {α : ℝ} (hα : 0 < α)
    (h : IsAlphaSubtractivelyRobustlyLearnable C α) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    IsKnownSubtractivelyRobustlyLearnable C η α := by
  rcases h with ⟨A, hK, nC, hlearn⟩
  exact ⟨hη0.le, hη1.le, hα, A, hK, nC,
    fun p hp _ _ hε0 hε1 hδ0 hδ1 _ hn ↦ hlearn hη0 hη1 p hp hε0 hε1 hδ0 hδ1 hn⟩

end DirectImplications

end Papers.arxiv_2406_17814

end
