module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.Defs

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Smirnov Decompositions of Vector Fields: Charge Linearity and Polar Decomposition

Linearity and bounds for signed integrals and charge pairings, finiteness of the variation measure,
and polar decomposition $\mu = f \cdot \lvert\!\lvert\mu\rvert\!\rvert$ from Section 2 of
`arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth,
*Smirnov-decompositions of vector fields*), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.signedIntegral_add_right`, `signedIntegral_add_left`,
  `signedIntegral_smul_right`, `signedIntegral_smul_left`: bilinearity of integration against a
  finite signed measure.
* `Papers.arxiv_2405_13406.chargePair_add_right`, `chargePair_add_left`,
  `chargePair_smul_right`, `chargePair_smul_left`: bilinearity of the charge pairing
  $\langle \mu, \varphi \rangle$.
* `Papers.arxiv_2405_13406.instIsFiniteMeasureVariation`: finiteness of the variation measure
  $\lvert\!\lvert\mu\rvert\!\rvert$.
* `Papers.arxiv_2405_13406.exists_polarDensity`: polar decomposition $\mu = f \cdot
  \lvert\!\lvert\mu\rvert\!\rvert$ with a Borel measurable density $f : \mathbb{R}^n \to
  \mathbb{R}^n$ satisfying $\lvert f(x)\rvert = 1$ $\lvert\!\lvert\mu\rvert\!\rvert$-a.e.
  (and everywhere when $n \ge 1$).
* `Papers.arxiv_2405_13406.abs_chargePair_le`: variation bound
  $\lvert\langle \mu, \varphi \rangle\rvert \le
  \int \lvert\varphi\rvert\,d\lvert\!\lvert\mu\rvert\!\rvert$.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 244–267): finiteness of the variation measure
  $\lvert\!\lvert\mu\rvert\!\rvert$ and polar decomposition $\mu = f \cdot
  \lvert\!\lvert\mu\rvert\!\rvert$.

## Formalization Notes

None.
-/

public section

open scoped Distributions ENNReal Function InnerProductSpace MeasureTheory NNReal Topology
open MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-! ### Linearity and Basic Bounds for `signedIntegral` and `chargePair` -/

section Linearity

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma integrable_of_measurable_norm_le {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable g m :=
  Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    Integrable g m := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  exact integrable_of_measurable_norm_le m hgm C fun x ↦ hC (g x) ⟨x, rfl⟩

private lemma integrable_norm_sub_of_le_one {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    (m : Measure α) [IsFiniteMeasure m] {f g : α → E}
    (hfm : Measurable f) (hgm : Measurable g) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x ↦ ‖f x - g x‖) m :=
  integrable_of_measurable_norm_le m (hfm.sub hgm).norm 2 fun x ↦ by
    rw [Real.norm_eq_abs, abs_norm]
    exact (norm_sub_le _ _).trans (by linarith [hf x, hg x])

private lemma isBounded_range_neg {α : Type*} {g : α → ℝ}
    (hgb : Bornology.IsBounded (Set.range g)) :
    Bornology.IsBounded (Set.range (fun x ↦ -g x)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  exact isBounded_of_norm_le C fun x ↦ by simpa using hC (g x) ⟨x, rfl⟩

private lemma coord_measurable_of_measurable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (j : Fin n) :
    Measurable (fun x ↦ φ x j) := by
  have h : (fun x ↦ φ x j) = (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM n j v) ∘ φ := by
    ext x; simp
  rw [h]
  exact (coordCLM n j).continuous.measurable.comp hφm

private lemma coord_isBounded_of_isBounded {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφb : Bornology.IsBounded (Set.range φ)) (j : Fin n) :
    Bornology.IsBounded (Set.range (fun x ↦ φ x j)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  exact isBounded_of_norm_le C fun x ↦
    (PiLp.norm_apply_le (φ x) j).trans (hC (φ x) ⟨x, rfl⟩)

/-- If a finite signed measure equals $m_1 - m_2$ for finite positive measures $m_1, m_2$, then
its signed integral equals $\int g\,dm_1 - \int g\,dm_2$. -/
theorem signedIntegral_eq_sub_of_eq_sub {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (m₁ m₂ : Measure α) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (hs : s = m₁.toSignedMeasure - m₂.toSignedMeasure)
    {g : α → ℝ} (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    signedIntegral s g = ∫ x, g x ∂m₁ - ∫ x, g x ∂m₂ := by
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hpq : p + m₂ = q + m₁ := by
    ext A hA
    have h1 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real s hA
    have h2 : s A = m₁.real A - m₂.real A := by
      rw [hs, sub_apply, Measure.toSignedMeasure_apply_measurable hA,
        Measure.toSignedMeasure_apply_measurable hA]
    have hreal : (p + m₂).real A = (q + m₁).real A := by
      rw [measureReal_add_apply, measureReal_add_apply]; linarith
    simp only [measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ A) (measure_ne_top _ A)).mp hreal
  have hsum : ∫ x, g x ∂p + ∫ x, g x ∂m₂ = ∫ x, g x ∂q + ∫ x, g x ∂m₁ := by
    rw [← integral_add_measure (integrable_of_measurable_bounded p hgm hgb)
          (integrable_of_measurable_bounded m₂ hgm hgb),
        ← integral_add_measure (integrable_of_measurable_bounded q hgm hgb)
          (integrable_of_measurable_bounded m₁ hgm hgb), hpq]
  rw [signedIntegral_def]; change ∫ x, g x ∂p - ∫ x, g x ∂q = _; linarith

theorem signedIntegral_congr {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {g₁ g₂ : α → ℝ} (h : ∀ x, g₁ x = g₂ x) :
    signedIntegral s g₁ = signedIntegral s g₂ := by
  simp only [signedIntegral_def]
  congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall h)

theorem signedIntegral_add_right {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {g₁ g₂ : α → ℝ}
    (hm₁ : Measurable g₁) (hb₁ : Bornology.IsBounded (Set.range g₁))
    (hm₂ : Measurable g₂) (hb₂ : Bornology.IsBounded (Set.range g₂)) :
    signedIntegral s (fun x ↦ g₁ x + g₂ x) = signedIntegral s g₁ + signedIntegral s g₂ := by
  simp only [signedIntegral_def]
  rw [integral_add (integrable_of_measurable_bounded _ hm₁ hb₁)
        (integrable_of_measurable_bounded _ hm₂ hb₂),
      integral_add (integrable_of_measurable_bounded _ hm₁ hb₁)
        (integrable_of_measurable_bounded _ hm₂ hb₂)]
  ring

theorem signedIntegral_smul_right {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (c : ℝ) (g : α → ℝ) :
    signedIntegral s (fun x ↦ c * g x) = c * signedIntegral s g := by
  simp only [signedIntegral_def, integral_const_mul]; ring

theorem signedIntegral_neg_right {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (g : α → ℝ) :
    signedIntegral s (fun x ↦ -g x) = -signedIntegral s g := by
  simp only [signedIntegral_def, integral_neg]; ring

theorem signedIntegral_sub_right {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {g₁ g₂ : α → ℝ}
    (hm₁ : Measurable g₁) (hb₁ : Bornology.IsBounded (Set.range g₁))
    (hm₂ : Measurable g₂) (hb₂ : Bornology.IsBounded (Set.range g₂)) :
    signedIntegral s (fun x ↦ g₁ x - g₂ x) = signedIntegral s g₁ - signedIntegral s g₂ := by
  have h := signedIntegral_add_right s hm₁ hb₁ hm₂.neg (isBounded_range_neg hb₂)
  rw [show (fun x ↦ g₁ x - g₂ x) = (fun x ↦ g₁ x + (-g₂) x) from by ext x; simp [sub_eq_add_neg]]
  rw [h]; change signedIntegral s g₁ + signedIntegral s (fun x ↦ -g₂ x) = _
  rw [signedIntegral_neg_right, sub_eq_add_neg]

theorem signedIntegral_add_left {α : Type*} [MeasurableSpace α]
    (s₁ s₂ : SignedMeasure α) {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    signedIntegral (s₁ + s₂) g = signedIntegral s₁ g + signedIntegral s₂ g := by
  let p₁ := s₁.toJordanDecomposition.posPart; let q₁ := s₁.toJordanDecomposition.negPart
  let p₂ := s₂.toJordanDecomposition.posPart; let q₂ := s₂.toJordanDecomposition.negPart
  have hdecomp : s₁ + s₂ = (p₁ + p₂).toSignedMeasure - (q₁ + q₂).toSignedMeasure := by
    ext A hA
    rw [add_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA, measureReal_add_apply, measureReal_add_apply]
    linarith [SignedMeasure.apply_eq_posPart_real_sub_negPart_real s₁ hA,
      SignedMeasure.apply_eq_posPart_real_sub_negPart_real s₂ hA]
  rw [signedIntegral_eq_sub_of_eq_sub (s₁ + s₂) (p₁ + p₂) (q₁ + q₂) hdecomp hgm hgb,
    integral_add_measure (integrable_of_measurable_bounded p₁ hgm hgb)
      (integrable_of_measurable_bounded p₂ hgm hgb),
    integral_add_measure (integrable_of_measurable_bounded q₁ hgm hgb)
      (integrable_of_measurable_bounded q₂ hgm hgb),
    signedIntegral_def, signedIntegral_def]
  change (∫ x, g x ∂p₁ + ∫ x, g x ∂p₂) - (∫ x, g x ∂q₁ + ∫ x, g x ∂q₂) = _; ring

theorem signedIntegral_neg_left {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (g : α → ℝ) :
    signedIntegral (-s) g = -signedIntegral s g := by
  simp only [signedIntegral_def, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; ring

theorem signedIntegral_sub_left {α : Type*} [MeasurableSpace α]
    (s₁ s₂ : SignedMeasure α) {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    signedIntegral (s₁ - s₂) g = signedIntegral s₁ g - signedIntegral s₂ g := by
  rw [sub_eq_add_neg, signedIntegral_add_left s₁ (-s₂) hgm hgb, signedIntegral_neg_left,
      sub_eq_add_neg]

theorem signedIntegral_smul_left {α : Type*} [MeasurableSpace α]
    (c : ℝ) (s : SignedMeasure α) {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    signedIntegral (c • s) g = c * signedIntegral s g := by
  have hnonneg : ∀ (r : ℝ), 0 ≤ r → signedIntegral (r • s) g = r * signedIntegral s g := by
    intro r hr
    let p := s.toJordanDecomposition.posPart; let q := s.toJordanDecomposition.negPart
    let rnn : NNReal := ⟨r, hr⟩
    have hdecomp : r • s = (rnn • p).toSignedMeasure - (rnn • q).toSignedMeasure := by
      ext A hA
      rw [smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hA,
        Measure.toSignedMeasure_apply_measurable hA,
        measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
      change r * s A = r * p.real A - r * q.real A
      rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real s hA]; ring
    rw [signedIntegral_eq_sub_of_eq_sub (r • s) (rnn • p) (rnn • q) hdecomp hgm hgb,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, signedIntegral_def]
    change r * ∫ x, g x ∂p - r * ∫ x, g x ∂q = r * (∫ x, g x ∂p - ∫ x, g x ∂q); ring
  rcases le_total 0 c with hc | hc
  · exact hnonneg c hc
  · rw [show c • s = -((-c) • s) by rw [neg_smul, neg_neg], signedIntegral_neg_left,
      hnonneg (-c) (neg_nonneg.mpr hc)]; ring

theorem signedIntegral_indicator_const {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) {E : Set α} (hE : MeasurableSet E) (c : ℝ) :
    signedIntegral s (E.indicator (fun _ ↦ c)) = c * s E := by
  simp only [signedIntegral_def, integral_indicator_const _ hE, smul_eq_mul]
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real s hE]; ring

theorem signedIntegral_mono_of_nonneg {α : Type*} [MeasurableSpace α]
    {s : SignedMeasure α} (hs : ∀ A, 0 ≤ s A) {g₁ g₂ : α → ℝ}
    (hm₁ : Measurable g₁) (hb₁ : Bornology.IsBounded (Set.range g₁))
    (hm₂ : Measurable g₂) (hb₂ : Bornology.IsBounded (Set.range g₂))
    (hle : ∀ x, g₁ x ≤ g₂ x) :
    signedIntegral s g₁ ≤ signedIntegral s g₂ := by
  have hs_le : 0 ≤[univ] s :=
    VectorMeasure.restrict_le_restrict_of_subset_le _ _ fun _ _ _ ↦ hs _
  have hdecomp : s = (s.toMeasureOfZeroLE univ MeasurableSet.univ hs_le).toSignedMeasure -
      (0 : Measure α).toSignedMeasure := by
    ext A hA
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA]
    simp [SignedMeasure.toMeasureOfZeroLE_real_apply _ hs_le MeasurableSet.univ hA]
  rw [signedIntegral_eq_sub_of_eq_sub s _ _ hdecomp hm₁ hb₁,
      signedIntegral_eq_sub_of_eq_sub s _ _ hdecomp hm₂ hb₂]
  simp only [integral_zero_measure, sub_zero]
  exact integral_mono (integrable_of_measurable_bounded _ hm₁ hb₁)
    (integrable_of_measurable_bounded _ hm₂ hb₂) hle

theorem signedIntegral_dirac {α : Type*} [MeasurableSpace α] (x : α)
    {g : α → ℝ} (hg : Measurable g) :
    signedIntegral (Measure.dirac x).toSignedMeasure g = g x := by
  have hjd : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
      { posPart := Measure.dirac x
        negPart := 0
        mutuallySingular := Measure.MutuallySingular.zero_right } :=
    SignedMeasure.toJordanDecomposition_eq (by
      ext A hA
      rw [JordanDecomposition.toSignedMeasure, sub_apply]
      dsimp only
      rw [Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]
      simp)
  rw [signedIntegral_def, hjd]; simp only [integral_zero_measure, sub_zero]
  exact integral_dirac' g x hg.stronglyMeasurable

private lemma coordSignedMeasure_add {n : ℕ} (μ ν : Charge n) (j : Fin n) :
    coordSignedMeasure (μ + ν) j = coordSignedMeasure μ j + coordSignedMeasure ν j := by
  ext A _; simp

private lemma coordSignedMeasure_neg {n : ℕ} (μ : Charge n) (j : Fin n) :
    coordSignedMeasure (-μ) j = -coordSignedMeasure μ j := by
  ext A _; simp

private lemma coordSignedMeasure_smul {n : ℕ} (c : ℝ) (μ : Charge n) (j : Fin n) :
    coordSignedMeasure (c • μ) j = c • coordSignedMeasure μ j := by
  ext A _; simp

theorem chargePair_congr {n : ℕ} (μ : Charge n)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (h : ∀ x, φ₁ x = φ₂ x) :
    chargePair μ φ₁ = chargePair μ φ₂ := by
  simp only [chargePair_def]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_congr _ fun x ↦ by rw [h x]

theorem chargePair_add_right {n : ℕ} (μ : Charge n)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hm₁ : Measurable φ₁) (hb₁ : Bornology.IsBounded (Set.range φ₁))
    (hm₂ : Measurable φ₂) (hb₂ : Bornology.IsBounded (Set.range φ₂)) :
    chargePair μ (fun x ↦ φ₁ x + φ₂ x) = chargePair μ φ₁ + chargePair μ φ₂ := by
  simp only [chargePair_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_add_right _
    (coord_measurable_of_measurable hm₁ j) (coord_isBounded_of_isBounded hb₁ j)
    (coord_measurable_of_measurable hm₂ j) (coord_isBounded_of_isBounded hb₂ j)

theorem chargePair_smul_right {n : ℕ} (μ : Charge n) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    chargePair μ (fun x ↦ c • φ x) = c * chargePair μ φ := by
  simp only [chargePair_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_smul_right _ c _

theorem chargePair_neg_right {n : ℕ} (μ : Charge n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    chargePair μ (fun x ↦ -φ x) = -chargePair μ φ := by
  simp only [chargePair_def, PiLp.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_neg_right _ _

theorem chargePair_sub_right {n : ℕ} (μ : Charge n)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hm₁ : Measurable φ₁) (hb₁ : Bornology.IsBounded (Set.range φ₁))
    (hm₂ : Measurable φ₂) (hb₂ : Bornology.IsBounded (Set.range φ₂)) :
    chargePair μ (fun x ↦ φ₁ x - φ₂ x) = chargePair μ φ₁ - chargePair μ φ₂ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb₂
  have hneg_b : Bornology.IsBounded (Set.range (fun x ↦ -φ₂ x)) :=
    isBounded_of_norm_le C fun x ↦ by simpa using hC (φ₂ x) ⟨x, rfl⟩
  have h := chargePair_add_right μ hm₁ hb₁ hm₂.neg hneg_b
  rw [show (fun x ↦ φ₁ x - φ₂ x) = (fun x ↦ φ₁ x + (-φ₂) x) from by ext x; simp [sub_eq_add_neg]]
  rw [h]; change chargePair μ φ₁ + chargePair μ (fun x ↦ -φ₂ x) = _
  rw [chargePair_neg_right, sub_eq_add_neg]

theorem chargePair_add_left {n : ℕ} (μ ν : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (μ + ν) φ = chargePair μ φ + chargePair ν φ := by
  simp only [chargePair_def, coordSignedMeasure_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_add_left _ _
    (coord_measurable_of_measurable hφm j) (coord_isBounded_of_isBounded hφb j)

theorem chargePair_neg_left {n : ℕ} (μ : Charge n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    chargePair (-μ) φ = -chargePair μ φ := by
  simp only [chargePair_def, coordSignedMeasure_neg, signedIntegral_neg_left,
    Finset.sum_neg_distrib]

theorem chargePair_sub_left {n : ℕ} (μ ν : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (μ - ν) φ = chargePair μ φ - chargePair ν φ := by
  rw [sub_eq_add_neg, chargePair_add_left μ (-ν) hφm hφb, chargePair_neg_left, sub_eq_add_neg]

theorem chargePair_smul_left {n : ℕ} (c : ℝ) (μ : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (c • μ) φ = c * chargePair μ φ := by
  simp only [chargePair_def, coordSignedMeasure_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_smul_left c _
    (coord_measurable_of_measurable hφm j) (coord_isBounded_of_isBounded hφb j)

theorem chargePair_indicator_const {n : ℕ} (μ : Charge n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    (v : EuclideanSpace ℝ (Fin n)) :
    chargePair μ (E.indicator (fun _ ↦ v)) = ⟪μ E, v⟫_ℝ := by
  simp only [chargePair_def]
  have hcoord : ∀ j : Fin n,
      signedIntegral (coordSignedMeasure μ j) (fun x ↦ E.indicator (fun _ ↦ v) x j) =
        v j * (μ E) j := fun j ↦ by
    have hind : (fun x ↦ E.indicator (fun _ ↦ v) x j) = E.indicator (fun _ ↦ v j) := by
      ext x; by_cases hx : x ∈ E <;> simp [hx]
    rw [hind, signedIntegral_indicator_const _ hE (v j), coordSignedMeasure_apply]
  simp_rw [hcoord, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]

end Linearity

/-! ### Finiteness of Variation and Polar Decomposition -/

section PolarDecomposition

private lemma norm_euclid_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ j : Fin n, |v j| := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc ‖v‖ = ‖∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hv]
    _ ≤ ∑ j : Fin n, ‖v j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |v j| := Finset.sum_congr rfl fun j _ ↦ by simp [norm_smul]

instance instIsFiniteMeasureVariation {n : ℕ} (μ : Charge n) :
    IsFiniteMeasure μ.variation where
  measure_univ_lt_top := by
    have hle : μ.variation ≤ ∑ j : Fin n, (coordSignedMeasure μ j).totalVariation := by
      refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
      have hreal : ‖μ E‖ ≤ ∑ j : Fin n, (coordSignedMeasure μ j).totalVariation.real E := by
        calc ‖μ E‖ ≤ ∑ j : Fin n, |(μ E) j| := norm_euclid_le_sum_abs (μ E)
          _ ≤ ∑ j : Fin n, (coordSignedMeasure μ j).totalVariation.real E := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real
              (coordSignedMeasure μ j) hE
            rw [coordSignedMeasure_apply] at h1; rw [h1]
            simp only [SignedMeasure.totalVariation]; rw [measureReal_add_apply]
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖μ E‖
        _ ≤ ENNReal.ofReal (∑ j : Fin n, (coordSignedMeasure μ j).totalVariation.real E) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = ∑ j : Fin n, ENNReal.ofReal ((coordSignedMeasure μ j).totalVariation.real E) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg
        _ = (∑ j : Fin n, (coordSignedMeasure μ j).totalVariation) E := by
          rw [FunLike.coe_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    exact lt_of_le_of_lt (hle univ) (measure_lt_top _ univ)

private lemma coord_apply_abs_le_variation_real {n : ℕ} (μ : Charge n) (j : Fin n)
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    |(coordSignedMeasure μ j) A| ≤ μ.variation.real A := by
  rw [coordSignedMeasure_apply]
  exact (PiLp.norm_apply_le (μ A) j).trans VectorMeasure.norm_measure_le_variation

private lemma coord_posPart_absolutelyContinuous {n : ℕ} (μ : Charge n) (j : Fin n) :
    (coordSignedMeasure μ j).toJordanDecomposition.posPart ≪ μ.variation := by
  obtain ⟨P, _, _, _, hpos_eq, _⟩ := (coordSignedMeasure μ j).toJordanDecomposition_spec
  refine Measure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_
  rw [hpos_eq, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hE, ENNReal.coe_eq_zero]
  have hreal0 : μ.variation.real (P ∩ E) = 0 := by
    simp [measureReal_def, measure_mono_null inter_subset_right hμE]
  have habs := coord_apply_abs_le_variation_real μ j (A := P ∩ E)
  rw [hreal0] at habs; ext; exact abs_nonpos_iff.mp habs

private lemma coord_negPart_absolutelyContinuous {n : ℕ} (μ : Charge n) (j : Fin n) :
    (coordSignedMeasure μ j).toJordanDecomposition.negPart ≪ μ.variation := by
  obtain ⟨P, _, _, _, _, hneg_eq⟩ := (coordSignedMeasure μ j).toJordanDecomposition_spec
  refine Measure.AbsolutelyContinuous.mk fun E hE hμE ↦ ?_
  rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ _ _ hE, ENNReal.coe_eq_zero]
  have hreal0 : μ.variation.real (Pᶜ ∩ E) = 0 := by
    simp [measureReal_def, measure_mono_null inter_subset_right hμE]
  have habs := coord_apply_abs_le_variation_real μ j (A := Pᶜ ∩ E)
  rw [hreal0] at habs; ext; simp [abs_nonpos_iff.mp habs]

private noncomputable def rawPolarDensity {n : ℕ} (μ : Charge n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    ((coordSignedMeasure μ j).toJordanDecomposition.posPart.rnDeriv μ.variation x).toReal -
      ((coordSignedMeasure μ j).toJordanDecomposition.negPart.rnDeriv μ.variation x).toReal

private lemma measurable_rawPolarDensity {n : ℕ} (μ : Charge n) :
    Measurable (rawPolarDensity μ) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal)

private lemma integrable_rnDeriv_toReal_mul {n : ℕ} (μ : Charge n)
    (m : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure m] (hm_ac : m ≪ μ.variation)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgm : Measurable g)
    (hgb : Bornology.IsBounded (Set.range g)) :
    Integrable (fun x ↦ (m.rnDeriv μ.variation x).toReal * g x) μ.variation :=
  (integrable_toReal_rnDeriv_mul_iff hm_ac).mpr (integrable_of_measurable_bounded m hgm hgb)

private lemma chargePair_eq_integral_rawPolarDensity {n : ℕ} (μ : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair μ φ = ∫ x, ⟪rawPolarDensity μ x, φ x⟫_ℝ ∂μ.variation := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ (rawPolarDensity μ x j) * (φ x j)) μ.variation := fun j _ ↦ by
    let p := (coordSignedMeasure μ j).toJordanDecomposition.posPart
    let q := (coordSignedMeasure μ j).toJordanDecomposition.negPart
    have hip := integrable_rnDeriv_toReal_mul μ p (coord_posPart_absolutelyContinuous μ j)
      (coord_measurable_of_measurable hφm j) (coord_isBounded_of_isBounded hφb j)
    have hiq := integrable_rnDeriv_toReal_mul μ q (coord_negPart_absolutelyContinuous μ j)
      (coord_measurable_of_measurable hφm j) (coord_isBounded_of_isBounded hφb j)
    refine (hip.sub hiq).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (p.rnDeriv μ.variation x).toReal * φ x j -
      (q.rnDeriv μ.variation x).toReal * φ x j = _
    dsimp only [rawPolarDensity]; rw [WithLp.ofLp_toLp]; ring
  have hcoord : ∀ j : Fin n,
      signedIntegral (coordSignedMeasure μ j) (fun x ↦ φ x j) =
        ∫ x, (rawPolarDensity μ x j) * (φ x j) ∂μ.variation := fun j ↦ by
    let p := (coordSignedMeasure μ j).toJordanDecomposition.posPart
    let q := (coordSignedMeasure μ j).toJordanDecomposition.negPart
    have hg_m := coord_measurable_of_measurable hφm j
    have hg_b := coord_isBounded_of_isBounded hφb j
    rw [signedIntegral_def,
      ← integral_toReal_rnDeriv_mul (coord_posPart_absolutelyContinuous μ j),
      ← integral_toReal_rnDeriv_mul (coord_negPart_absolutelyContinuous μ j),
      ← integral_sub
        (integrable_rnDeriv_toReal_mul μ p (coord_posPart_absolutelyContinuous μ j) hg_m hg_b)
        (integrable_rnDeriv_toReal_mul μ q (coord_negPart_absolutelyContinuous μ j) hg_m hg_b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [rawPolarDensity]; rw [WithLp.ofLp_toLp]; ring
  simp only [chargePair_def]
  simp_rw [hcoord]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrable_rawPolarDensity {n : ℕ} (μ : Charge n) :
    Integrable (rawPolarDensity μ) μ.variation := by
  have hcoord : ∀ j : Fin n, Integrable (fun x ↦ rawPolarDensity μ x j) μ.variation := fun j ↦ by
    let p := (coordSignedMeasure μ j).toJordanDecomposition.posPart
    let q := (coordSignedMeasure μ j).toJordanDecomposition.negPart
    have hint_p : Integrable (fun x ↦ (p.rnDeriv μ.variation x).toReal) μ.variation :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top p univ))
    have hint_q : Integrable (fun x ↦ (q.rnDeriv μ.variation x).toReal) μ.variation :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top q univ))
    refine (hint_p.sub hint_q).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (p.rnDeriv μ.variation x).toReal - (q.rnDeriv μ.variation x).toReal =
      rawPolarDensity μ x j
    dsimp only [p, q, rawPolarDensity]
  refine Integrable.mono' (g := fun x ↦ ∑ j : Fin n, |rawPolarDensity μ x j|)
    (integrable_finsetSum _ fun j _ ↦ (hcoord j).norm)
    (measurable_rawPolarDensity μ).aestronglyMeasurable ?_
  filter_upwards with x; exact norm_euclid_le_sum_abs (rawPolarDensity μ x)

private lemma setIntegral_rawPolarDensity_eq {n : ℕ} (μ : Charge n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    ∫ x in E, rawPolarDensity μ x ∂μ.variation = μ E := by
  ext j
  have hcomm : (∫ x in E, rawPolarDensity μ x ∂μ.variation) j =
      ∫ x in E, rawPolarDensity μ x j ∂μ.variation := by
    simpa using (ContinuousLinearMap.integral_comp_comm (coordCLM n j)
      (integrable_rawPolarDensity μ).integrableOn).symm
  rw [hcomm]
  let p := (coordSignedMeasure μ j).toJordanDecomposition.posPart
  let q := (coordSignedMeasure μ j).toJordanDecomposition.negPart
  have hsub : ∫ x in E, rawPolarDensity μ x j ∂μ.variation =
      ∫ x in E, (p.rnDeriv μ.variation x).toReal ∂μ.variation -
        ∫ x in E, (q.rnDeriv μ.variation x).toReal ∂μ.variation := by
    rw [← integral_sub (Measure.integrableOn_toReal_rnDeriv (measure_ne_top p E))
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top q E))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change rawPolarDensity μ x j =
      (p.rnDeriv μ.variation x).toReal - (q.rnDeriv μ.variation x).toReal
    dsimp only [p, q, rawPolarDensity]
  rw [hsub,
    Measure.setIntegral_toReal_rnDeriv' (coord_posPart_absolutelyContinuous μ j) hE,
    Measure.setIntegral_toReal_rnDeriv' (coord_negPart_absolutelyContinuous μ j) hE]
  have h1 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real (coordSignedMeasure μ j) hE
  rw [coordSignedMeasure_apply] at h1; exact h1.symm

private lemma simpleFunc_eq_sum_erase_zero {α : Type*} [MeasurableSpace α]
    {V : Type*} [AddCommMonoid V] [DecidableEq V] (s : SimpleFunc α V) (x : α) :
    s x = ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ v) x := by
  by_cases hx : s x = 0
  · rw [hx, Finset.sum_eq_zero]; intro v hv
    simp [Set.indicator, hx, Ne.symm (Finset.mem_erase.mp hv).1]
  · have hmem : s x ∈ s.range.erase 0 := Finset.mem_erase.mpr ⟨hx, s.mem_range_self x⟩
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro v _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

private lemma chargePair_simpleFunc_le {n : ℕ} (μ : Charge n)
    (s : SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hsupp : ∀ x ∉ A, s x = 0) (hbound : ∀ x, ‖s x‖ ≤ 1) :
    chargePair μ s ≤ μ.variation.real A := by
  rw [chargePair_congr μ (simpleFunc_eq_sum_erase_zero s)]
  have hsum_pair :
      chargePair μ (fun x ↦ ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ v) x) =
        ∑ v ∈ s.range.erase 0, chargePair μ ((s ⁻¹' {v}).indicator (fun _ ↦ v)) := by
    induction s.range.erase 0 using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact chargePair_zero_right μ
    | @insert v S hv ih =>
      simp_rw [Finset.sum_insert hv]
      have hterm_m : Measurable ((s ⁻¹' {v}).indicator (fun _ ↦ v)) :=
        measurable_const.indicator (s.measurableSet_preimage {v})
      have hterm_b : Bornology.IsBounded
          (Set.range ((s ⁻¹' {v}).indicator (fun _ ↦ v))) :=
        isBounded_of_norm_le (f := (s ⁻¹' {v}).indicator (fun _ ↦ v)) ‖v‖ fun x ↦ by
          by_cases hx : x ∈ s ⁻¹' {v}
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
      have hrest_m : Measurable (fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x) :=
        Finset.measurable_fun_sum S fun w _ ↦
          measurable_const.indicator (s.measurableSet_preimage {w})
      have hrest_b : Bornology.IsBounded
          (Set.range (fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x)) :=
        isBounded_of_norm_le (f := fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x)
          (∑ w ∈ S, ‖w‖) fun x ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ by
              by_cases hx : x ∈ s ⁻¹' {w}
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
      rw [chargePair_add_right μ hterm_m hterm_b hrest_m hrest_b, ih]
  rw [hsum_pair]
  have hsubA : ∀ v ∈ s.range.erase 0, s ⁻¹' {v} ⊆ A := by
    intro v hv x hx; by_contra hxA
    have hsx : s x = v := hx
    rw [hsupp x hxA] at hsx; exact (Finset.mem_erase.mp hv).1 hsx.symm
  have hdisj : (s.range.erase 0 : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun v ↦ s ⁻¹' {v}) := fun _ _ _ _ hvw ↦ (Set.disjoint_singleton.mpr hvw).preimage s
  calc ∑ v ∈ s.range.erase 0, chargePair μ ((s ⁻¹' {v}).indicator (fun _ ↦ v))
    _ = ∑ v ∈ s.range.erase 0, ⟪μ (s ⁻¹' {v}), v⟫_ℝ :=
      Finset.sum_congr rfl fun v _ ↦ chargePair_indicator_const μ (s.measurableSet_preimage {v}) v
    _ ≤ ∑ v ∈ s.range.erase 0, μ.variation.real (s ⁻¹' {v}) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨x, rfl⟩ := s.mem_range.mp (Finset.mem_of_mem_erase hv)
      calc ⟪μ (s ⁻¹' {s x}), s x⟫_ℝ ≤ ‖μ (s ⁻¹' {s x})‖ * ‖s x‖ := real_inner_le_norm _ _
        _ ≤ μ.variation.real (s ⁻¹' {s x}) * 1 := by
          gcongr
          · exact VectorMeasure.norm_measure_le_variation
          · exact hbound x
        _ = μ.variation.real (s ⁻¹' {s x}) := mul_one _
    _ = μ.variation.real (⋃ v ∈ s.range.erase 0, s ⁻¹' {v}) := by
      rw [measureReal_biUnion_finset hdisj (fun v _ ↦ s.measurableSet_preimage {v})]
    _ ≤ μ.variation.real A := measureReal_mono (Set.iUnion₂_subset hsubA)

private lemma norm_rawPolarDensity_ae_le_one {n : ℕ} (μ : Charge n) :
    ∀ᵐ x ∂μ.variation, ‖rawPolarDensity μ x‖ ≤ 1 := by
  have hlevel : ∀ k : ℕ, μ.variation {x | 1 + 1 / ((k : ℝ) + 1) ≤ ‖rawPolarDensity μ x‖} = 0 := by
    intro k
    let r : ℝ := 1 + 1 / ((k : ℝ) + 1)
    have hr : 1 < r := by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [show r = 1 + 1 / ((k : ℝ) + 1) from rfl]
    let A : Set (EuclideanSpace ℝ (Fin n)) := {x | r ≤ ‖rawPolarDensity μ x‖}
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (measurable_rawPolarDensity μ).norm
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      A.indicator (fun x ↦ (‖rawPolarDensity μ x‖)⁻¹ • rawPolarDensity μ x)
    have hφm : Measurable φ :=
      ((measurable_rawPolarDensity μ).norm.inv.smul (measurable_rawPolarDensity μ)).indicator hA
    have hφ_norm : ∀ x, ‖φ x‖ ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ A
      · have hx_pos : 0 < ‖rawPolarDensity μ x‖ := lt_of_lt_of_le (zero_lt_one.trans hr) hx
        simp [φ, hx, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      · simp [φ, hx]
    have hpair_ge : r * μ.variation.real A ≤ chargePair μ φ := by
      rw [chargePair_eq_integral_rawPolarDensity μ hφm (isBounded_of_norm_le 1 hφ_norm)]
      have hinner : ∀ x, ⟪rawPolarDensity μ x, φ x⟫_ℝ =
          A.indicator (fun x ↦ ‖rawPolarDensity μ x‖) x := fun x ↦ by
        by_cases hx : x ∈ A
        · have hx_pos : 0 < ‖rawPolarDensity μ x‖ := lt_of_lt_of_le (zero_lt_one.trans hr) hx
          simp only [φ, hx, Set.indicator_of_mem, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hx_pos.ne']
        · simp [φ, hx]
      simp_rw [hinner]; rw [integral_indicator hA]
      calc r * μ.variation.real A = ∫ _ in A, r ∂μ.variation := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A, ‖rawPolarDensity μ x‖ ∂μ.variation :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (integrable_rawPolarDensity μ).norm.integrableOn hA fun _ hx ↦ hx
    have hpair_le : chargePair μ φ ≤ μ.variation.real A := by
      let B1 : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
      have h0B1 : (0 : EuclideanSpace ℝ (Fin n)) ∈ B1 := by simp [B1]
      let sm : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
        fun m ↦ SimpleFunc.piecewise A hA (SimpleFunc.approxOn φ hφm B1 0 h0B1 m) 0
      have hsm_norm : ∀ m x, ‖sm m x‖ ≤ 1 := fun m x ↦ by
        by_cases hx : x ∈ A
        · simp only [sm, SimpleFunc.piecewise_apply, hx, ↓reduceIte]
          simpa [B1] using SimpleFunc.approxOn_mem hφm h0B1 m x
        · simp [sm, SimpleFunc.piecewise_apply, hx]
      have htend : Filter.Tendsto (fun m ↦ ∫ x, ⟪rawPolarDensity μ x, sm m x⟫_ℝ ∂μ.variation)
          Filter.atTop (𝓝 (∫ x, ⟪rawPolarDensity μ x, φ x⟫_ℝ ∂μ.variation)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun x ↦ ‖rawPolarDensity μ x‖) (fun m ↦ ?_) (integrable_rawPolarDensity μ).norm
          (fun m ↦ Filter.Eventually.of_forall fun x ↦
            (norm_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_left (hsm_norm m x) (norm_nonneg _)).trans_eq (mul_one _)))
          (Filter.Eventually.of_forall fun x ↦ ?_)
        · have hpair_m : Measurable (fun x ↦ (rawPolarDensity μ x, sm m x)) :=
            (measurable_rawPolarDensity μ).prodMk (sm m).measurable
          exact ((continuous_inner : Continuous
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              ⟪p.1, p.2⟫_ℝ)).measurable.comp hpair_m).aestronglyMeasurable
        · have hlim : Filter.Tendsto (fun m ↦ sm m x) Filter.atTop (𝓝 (φ x)) := by
            by_cases hx : x ∈ A
            · simp only [sm, SimpleFunc.piecewise_apply, hx, ↓reduceIte]
              exact SimpleFunc.tendsto_approxOn hφm h0B1 (subset_closure (by simp [B1, hφ_norm x]))
            · simp [sm, SimpleFunc.piecewise_apply, hx, φ]
          exact Filter.Tendsto.inner tendsto_const_nhds hlim
      rw [chargePair_eq_integral_rawPolarDensity μ hφm (isBounded_of_norm_le 1 hφ_norm)]
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
      rw [← chargePair_eq_integral_rawPolarDensity μ (sm m).measurable
        (isBounded_of_norm_le 1 (hsm_norm m))]
      exact chargePair_simpleFunc_le μ (sm m)
        (fun x hx ↦ by simp [sm, SimpleFunc.piecewise_apply, hx]) (hsm_norm m)
    have hrealA : μ.variation.real A = 0 := by
      have hnonneg : 0 ≤ μ.variation.real A := measureReal_nonneg; nlinarith
    rwa [measureReal_eq_zero_iff] at hrealA
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hlevel)
  simp only [not_le] at hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
  exact Set.mem_iUnion.mpr ⟨k, by simp only [Set.mem_ofPred_eq]; linarith⟩

private lemma one_le_norm_rawPolarDensity_ae {n : ℕ} (μ : Charge n) :
    ∀ᵐ x ∂μ.variation, 1 ≤ ‖rawPolarDensity μ x‖ := by
  have hvar_le : μ.variation ≤ μ.variation.withDensity (fun x ↦ ‖rawPolarDensity μ x‖ₑ) := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
    rw [← setIntegral_rawPolarDensity_eq μ hE, withDensity_apply _ hE]
    exact eNorm_integral_le_lintegral_eNorm _
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖rawPolarDensity μ x‖ < 1}
  have hB : MeasurableSet B := measurableSet_lt (measurable_rawPolarDensity μ).norm measurable_const
  have hB_le : μ.variation B ≤ ∫⁻ x in B, ‖rawPolarDensity μ x‖ₑ ∂μ.variation := by
    simpa [withDensity_apply _ hB] using hvar_le B
  have hB_real : μ.variation.real B ≤ ∫ x in B, ‖rawPolarDensity μ x‖ ∂μ.variation := by
    have hofReal : ENNReal.ofReal (∫ x in B, ‖rawPolarDensity μ x‖ ∂μ.variation) =
        ∫⁻ x in B, ‖rawPolarDensity μ x‖ₑ ∂μ.variation :=
      ofReal_integral_norm_eq_lintegral_eNorm (integrable_rawPolarDensity μ).integrableOn
    have hlt_top : ∫⁻ x in B, ‖rawPolarDensity μ x‖ₑ ∂μ.variation < ∞ := by
      rw [← hofReal]; exact ENNReal.ofReal_lt_top
    rw [measureReal_def, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), hofReal]
    exact ENNReal.toReal_mono hlt_top.ne hB_le
  have hB_zero : μ.variation B = 0 := by
    by_contra hne
    have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) B μ.variation :=
      integrableOn_const (measure_ne_top _ B)
    have hint_norm : IntegrableOn (fun x ↦ ‖rawPolarDensity μ x‖) B μ.variation :=
      (integrable_rawPolarDensity μ).norm.integrableOn
    have hdiff_pos : 0 < ∫ x in B, ((1 : ℝ) - ‖rawPolarDensity μ x‖) ∂μ.variation := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hB fun x hx ↦ sub_nonneg.mpr (le_of_lt hx))
        (hint_one.sub hint_norm)]
      have hsupp : Function.support (fun x ↦ (1 : ℝ) - ‖rawPolarDensity μ x‖) ∩ B = B := by
        ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, B,
          Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro hx h1; linarith
      rw [hsupp]; exact pos_iff_ne_zero.mpr hne
    rw [integral_sub hint_one hint_norm] at hdiff_pos
    have hconst : ∫ _ in B, (1 : ℝ) ∂μ.variation = μ.variation.real B := by simp [smul_eq_mul]
    linarith
  rw [ae_iff]; simpa [B] using hB_zero

/-- Polar decomposition of an $n$-dimensional charge $\mu$: there exists a Borel measurable
density $f : \mathbb{R}^n \to \mathbb{R}^n$ with $\lvert f(x) \rvert \le 1$ everywhere
(and $\lvert f(x) \rvert = 1$ everywhere when $n \ge 1$), $\lvert f(x) \rvert = 1$
$\lvert\!\lvert\mu\rvert\!\rvert$-a.e.,
$\mu(E) = \int_E f\,d\lvert\!\lvert\mu\rvert\!\rvert$ for all Borel sets
$E \subseteq \mathbb{R}^n$, and
$\langle \mu, \varphi \rangle = \int \langle f, \varphi \rangle\,d\lvert\!\lvert\mu\rvert\!\rvert$
for all bounded Borel measurable vector fields $\varphi$. -/
theorem exists_polarDensity {n : ℕ} (μ : Charge n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable f ∧
      (∀ x, ‖f x‖ ≤ 1) ∧
      (1 ≤ n → ∀ x, ‖f x‖ = 1) ∧
      (∀ᵐ x ∂μ.variation, ‖f x‖ = 1) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
        μ E = ∫ x in E, f x ∂μ.variation) ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Measurable φ → Bornology.IsBounded (Set.range φ) →
        chargePair μ φ = ∫ x, ⟪f x, φ x⟫_ℝ ∂μ.variation) := by
  let u₀ : EuclideanSpace ℝ (Fin n) :=
    if hn : 0 < n then EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else 0
  let N : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖rawPolarDensity μ x‖ = 1}
  have hN : MeasurableSet N :=
    measurableSet_eq_fun (measurable_rawPolarDensity μ).norm measurable_const
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if x ∈ N then rawPolarDensity μ x else u₀
  have hae_norm : ∀ᵐ x ∂μ.variation, ‖rawPolarDensity μ x‖ = 1 := by
    filter_upwards [norm_rawPolarDensity_ae_le_one μ, one_le_norm_rawPolarDensity_ae μ] with x h1 h2
    exact le_antisymm h1 h2
  have hae_eq : ∀ᵐ x ∂μ.variation, f x = rawPolarDensity μ x := by
    filter_upwards [hae_norm] with x hx; simp [f, N, hx]
  refine ⟨f, (measurable_rawPolarDensity μ).ite hN measurable_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ N
    · simp only [f, hx, ↓reduceIte]; exact le_of_eq hx
    · simp only [f, hx, ↓reduceIte, u₀]; split_ifs <;> simp
  · intro hn x
    by_cases hx : x ∈ N
    · simp only [f, hx, ↓reduceIte]; exact hx
    · have h0 : 0 < n := hn
      simp only [f, hx, ↓reduceIte, u₀, h0, ↓reduceDIte, PiLp.norm_single, norm_one]
  · filter_upwards [hae_eq, hae_norm] with x hfx hnx; rw [hfx, hnx]
  · intro E hE
    rw [← setIntegral_rawPolarDensity_eq μ hE]
    exact setIntegral_congr_ae hE (hae_eq.mono fun _ hx _ ↦ hx.symm)
  · intro φ hφm hφb
    rw [chargePair_eq_integral_rawPolarDensity μ hφm hφb]
    exact integral_congr_ae (hae_eq.mono fun _ hx ↦ by simp only [hx])

/-- Variation bound for pairing a charge $\mu$ with a bounded Borel vector field $\varphi$:
$\lvert\langle \mu, \varphi \rangle\rvert \le
\int \lvert\varphi\rvert\,d\lvert\!\lvert\mu\rvert\!\rvert$. -/
theorem abs_chargePair_le {n : ℕ} (μ : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    |chargePair μ φ| ≤ ∫ x, ‖φ x‖ ∂μ.variation := by
  obtain ⟨f, _, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  rw [hpair φ hφm hφb]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (integrable_of_measurable_norm_le μ.variation (by fun_prop) C fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hf_le x) (hC (φ x) ⟨x, rfl⟩) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul C)))
    (integrable_of_measurable_norm_le μ.variation hφm.norm C fun x ↦ by
      simpa using hC (φ x) ⟨x, rfl⟩)
    fun x ↦ (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hf_le x) (norm_nonneg _)).trans_eq (one_mul _)))

end PolarDecomposition

end Papers.arxiv_2405_13406
