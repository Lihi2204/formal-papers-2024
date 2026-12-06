module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan D. Sokal, James Walrad,
   "Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi,
   \infty)$", arXiv:2404.12131, https://arxiv.org/abs/2404.12131. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.StieltjesMoment
public import PaperLib.RingTheory.PowerSeries.BinomialJFraction
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Core Definitions for Sokal–Walrad (arXiv:2404.12131)

This module defines $\xi$-Stieltjes moment representations and sequences, shift equivalences under
the generalized $\xi$-binomial transform, Wall and Sokal–Walrad continued-fraction coefficient maps,
the canonical $g$-sequence recursion, and the admissible initial-parameter set under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_12131.RepresentsXiStieltjesMoment` and
  `Papers.arxiv_2404_12131.IsXiStieltjesMomentSeq`: Borel moment representations supported on
  $[\xi, \infty)$, preservation and closure lemmas, and translation equivalences
  `representsXiStieltjesMoment_map_add_iff`, `representsStieltjesMoment_map_sub_iff`, and
  `isXiStieltjesMomentSeq_iff_exists_xiBinomSeq`.
- `Papers.arxiv_2404_12131.wallAlphaCoeff`: Wall's S-fraction parametrization
  $\alpha_k = \xi (1 - g_k) g_{k+1}$.
- `Papers.arxiv_2404_12131.sokalWalradAlphaCoeff`: Sokal–Walrad's alternating S-fraction
  parametrization for $[\xi, \infty)$-supported Stieltjes moment sequences.
- `Papers.arxiv_2404_12131.sokalWalradGSeq`: canonical recursive inversion producing a
  nonnegative parameter sequence $g$ with $g_0 = 0$.
- `Papers.arxiv_2404_12131.admissibleG0Set`,
  `Papers.arxiv_2404_12131.literalAdmissibleG0Set`: sets of admissible nonnegative initial
  values `g₀` (via S-fraction agreement and pointwise coefficient equality), with
  `literalAdmissibleG0Set_subset_admissibleG0Set`,
  `literalAdmissibleG0Set_eq_admissibleG0Set_of_pos`,
  `mem_admissibleG0Set_iff_toStandardSFrac`, and
  `mem_admissibleG0Set_iff_prefix_eq`.

## Source correspondence

- `main.tex` (`arXiv:2404.12131`):
  - Definition of $\xi$-Stieltjes moment sequences and $\mathcal{S}_{[\xi, \infty)}$:
    `RepresentsXiStieltjesMoment`, `IsXiStieltjesMomentSeq`.
  - Generalized $\xi$-binomial transform and translation $T_\xi \mu$:
    `representsXiStieltjesMoment_map_add_iff`, `representsStieltjesMoment_map_sub_iff`,
    `isXiStieltjesMomentSeq_iff_exists_xiBinomSeq`.
  - Theorem 1: `wallAlphaCoeff`.
  - Theorem 2: `sokalWalradAlphaCoeff`.
  - Inductive construction: `sokalWalradGSeq`.
  - Remark 2 (admissible set $I(\mathbf{a})$): `admissibleG0Set`, `literalAdmissibleG0Set`,
    `literalAdmissibleG0Set_subset_admissibleG0Set`,
    `literalAdmissibleG0Set_eq_admissibleG0Set_of_pos`,
    `mem_admissibleG0Set_iff_toStandardSFrac`, `mem_admissibleG0Set_iff_prefix_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12131

open MeasureTheory PaperLib
open scoped PowerSeries

/-! ### 1. $\xi$-Stieltjes moment representations and shift equivalences -/

/-- A Borel measure `μ` on `ℝ` represents `a : ℕ → ℝ` as a `ξ`-Stieltjes moment sequence if `μ`
is finite, assigns zero measure to `(-∞, ξ)`, and has finite power moments matching `a`. -/
@[nolint defsWithUnderscore]
def RepresentsXiStieltjesMoment (ξ : ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ (Set.Iio ξ) = 0 ∧
    ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) μ ∧ ∫ u : ℝ, u ^ m ∂μ = a m

/-- Definitional unfolding of `RepresentsXiStieltjesMoment`. -/
theorem representsXiStieltjesMoment_def (ξ : ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) :
    RepresentsXiStieltjesMoment ξ μ a =
      (IsFiniteMeasure μ ∧ μ (Set.Iio ξ) = 0 ∧
        ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) μ ∧ ∫ u : ℝ, u ^ m ∂μ = a m) := by
  rfl

/-- Characterization of `RepresentsXiStieltjesMoment`. -/
@[simp, grind =]
theorem representsXiStieltjesMoment_iff {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ} :
    RepresentsXiStieltjesMoment ξ μ a ↔
      IsFiniteMeasure μ ∧ μ (Set.Iio ξ) = 0 ∧
        ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) μ ∧ ∫ u : ℝ, u ^ m ∂μ = a m :=
  Iff.rfl

namespace RepresentsXiStieltjesMoment

/-- A `ξ`-Stieltjes representing measure on `ℝ` is finite. -/
theorem isFiniteMeasure {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) : IsFiniteMeasure μ := h.1

/-- A `ξ`-Stieltjes representing measure assigns measure zero to `(-∞, ξ)`. -/
theorem measure_Iio_eq_zero {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) : μ (Set.Iio ξ) = 0 := h.2.1

/-- Every monomial `u ↦ u ^ m` is integrable under a `ξ`-Stieltjes representing measure. -/
theorem integrable_pow {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) (m : ℕ) : Integrable (fun u : ℝ ↦ u ^ m) μ :=
  (h.2.2 m).1

/-- The `m`-th power moment of a `ξ`-Stieltjes representing measure equals `a m`. -/
theorem integral_pow_eq {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) (m : ℕ) : ∫ u : ℝ, u ^ m ∂μ = a m :=
  (h.2.2 m).2

/-- Monotonicity in the lower threshold: if `ξ₁ ≤ ξ₂`, any `ξ₂`-Stieltjes representing measure
is also a `ξ₁`-Stieltjes representing measure. -/
theorem mono {ξ₁ ξ₂ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ₂ μ a) (hξ : ξ₁ ≤ ξ₂) :
    RepresentsXiStieltjesMoment ξ₁ μ a :=
  ⟨h.isFiniteMeasure, measure_mono_null (Set.Iio_subset_Iio hξ) h.measure_Iio_eq_zero,
    fun m ↦ ⟨h.integrable_pow m, h.integral_pow_eq m⟩⟩

/-- Every `ξ`-Stieltjes representing measure with `0 ≤ ξ` is a Stieltjes representing measure. -/
theorem representsStieltjesMoment {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) (hξ : 0 ≤ ξ) :
    RepresentsStieltjesMoment μ a :=
  representsStieltjesMoment_iff.mpr
    ⟨h.isFiniteMeasure, measure_mono_null (Set.Iio_subset_Iio hξ) h.measure_Iio_eq_zero,
      fun m ↦ ⟨h.integrable_pow m, h.integral_pow_eq m⟩⟩

/-- The zero measure represents the zero `ξ`-Stieltjes moment sequence. -/
protected theorem zero (ξ : ℝ) : RepresentsXiStieltjesMoment ξ (0 : Measure ℝ) 0 :=
  ⟨inferInstance, by simp, fun _ ↦ ⟨integrable_zero_measure, by simp⟩⟩

/-- Addition of `ξ`-Stieltjes representing measures adds their moment sequences. -/
protected theorem add {ξ : ℝ} {μ₁ μ₂ : Measure ℝ} {a₁ a₂ : ℕ → ℝ}
    (h₁ : RepresentsXiStieltjesMoment ξ μ₁ a₁) (h₂ : RepresentsXiStieltjesMoment ξ μ₂ a₂) :
    RepresentsXiStieltjesMoment ξ (μ₁ + μ₂) (a₁ + a₂) := by
  have := h₁.isFiniteMeasure
  have := h₂.isFiniteMeasure
  refine ⟨inferInstance, by simp [h₁.measure_Iio_eq_zero, h₂.measure_Iio_eq_zero], fun m ↦ ?_⟩
  refine ⟨(h₁.integrable_pow m).add_measure (h₂.integrable_pow m), ?_⟩
  rw [integral_add_measure (h₁.integrable_pow m) (h₂.integrable_pow m),
    h₁.integral_pow_eq m, h₂.integral_pow_eq m, Pi.add_apply]

/-- Scaling a `ξ`-Stieltjes representing measure by `ENNReal.ofReal c` (`c ≥ 0`) scales its moment
sequence by `c`. -/
protected theorem smul {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) {c : ℝ} (hc : 0 ≤ c) :
    RepresentsXiStieltjesMoment ξ (ENNReal.ofReal c • μ) (fun m ↦ c * a m) := by
  have := h.isFiniteMeasure
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩
  refine ⟨hfin, by simp [h.measure_Iio_eq_zero], fun m ↦ ?_⟩
  refine ⟨(h.integrable_pow m).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, h.integral_pow_eq m]

/-- The Dirac measure `δ_a` at `a ≥ ξ` represents `m ↦ a ^ m` as a `ξ`-Stieltjes moment
sequence. -/
protected theorem dirac {ξ a : ℝ} (ha : ξ ≤ a) :
    RepresentsXiStieltjesMoment ξ (Measure.dirac a) (fun m ↦ a ^ m) := by
  refine ⟨inferInstance, ?_, fun m ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.mpr ha]
  · exact integral_dirac' (fun u : ℝ ↦ u ^ m) a (continuous_id.pow m).stronglyMeasurable

/-- Any `ξ`-Stieltjes representing measure has topological support contained in `[ξ, ∞)`. -/
theorem support_subset_Ici {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ}
    (h : RepresentsXiStieltjesMoment ξ μ a) :
    μ.support ⊆ Set.Ici ξ := by
  refine Measure.support_subset_of_isClosed isClosed_Ici ?_
  rw [mem_ae_iff, Set.compl_Ici]
  exact h.measure_Iio_eq_zero

end RepresentsXiStieltjesMoment

/-- A finite Borel measure on `ℝ` represents `a` as a `ξ`-Stieltjes moment sequence if and only if
its topological support is contained in `[ξ, ∞)` and its power moments equal `a`. -/
theorem representsXiStieltjesMoment_iff_support_subset_Ici {ξ : ℝ} {μ : Measure ℝ} {a : ℕ → ℝ} :
    RepresentsXiStieltjesMoment ξ μ a ↔
      IsFiniteMeasure μ ∧ μ.support ⊆ Set.Ici ξ ∧
        ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) μ ∧ ∫ u : ℝ, u ^ m ∂μ = a m := by
  refine ⟨fun h ↦ ⟨h.isFiniteMeasure, h.support_subset_Ici,
      fun m ↦ ⟨h.integrable_pow m, h.integral_pow_eq m⟩⟩, fun ⟨hfin, hsupp, hmom⟩ ↦ ?_⟩
  refine ⟨hfin, ?_, hmom⟩
  refine measure_mono_null (fun x (hx : x < ξ) ↦ ?_) μ.measure_compl_support
  exact fun hxs ↦ (not_le_of_gt hx) (hsupp hxs)

/-- For `0 ≤ ξ`, `RepresentsXiStieltjesMoment ξ μ a` holds if and only if `μ` is a Stieltjes
representing measure for `a` and assigns measure zero to `(-∞, ξ)`. -/
theorem representsXiStieltjesMoment_iff_representsStieltjesMoment {ξ : ℝ} {μ : Measure ℝ}
    {a : ℕ → ℝ} (hξ : 0 ≤ ξ) :
    RepresentsXiStieltjesMoment ξ μ a ↔ RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0 :=
  ⟨fun h ↦ ⟨h.representsStieltjesMoment hξ, h.measure_Iio_eq_zero⟩,
    fun ⟨h, hμ⟩ ↦ ⟨h.isFiniteMeasure, hμ, fun m ↦ ⟨h.integrable_pow m, h.integral_pow_eq m⟩⟩⟩

/-- Specialization of `RepresentsXiStieltjesMoment` to `ξ = 0`. -/
theorem representsXiStieltjesMoment_zero_iff {μ : Measure ℝ} {a : ℕ → ℝ} :
    RepresentsXiStieltjesMoment 0 μ a ↔ RepresentsStieltjesMoment μ a := by
  simp [representsStieltjesMoment_iff]

private lemma representsXiStieltjesMoment_map_add_aux (η ξ : ℝ) (μ : Measure ℝ) (a : ℕ → ℝ)
    (h : RepresentsXiStieltjesMoment η μ a) :
    RepresentsXiStieltjesMoment (η + ξ) (μ.map (fun x : ℝ ↦ x + ξ))
      (PowerSeries.xiBinomSeq ξ a) := by
  have := h.isFiniteMeasure
  have hmeas : Measurable (fun x : ℝ ↦ x + ξ) := measurable_id.add_const ξ
  have hfin : IsFiniteMeasure (μ.map (fun x : ℝ ↦ x + ξ)) := ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ⟩
  refine ⟨hfin, ?_, fun m ↦ ?_⟩
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    have hpre : (fun x : ℝ ↦ x + ξ) ⁻¹' Set.Iio (η + ξ) = Set.Iio η := by
      ext x
      simp
    rw [hpre, h.measure_Iio_eq_zero]
  · have hterm_int : ∀ k : ℕ,
        Integrable (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) μ := fun k ↦ by
      have hmul : (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) =
          fun x : ℝ ↦ ((Nat.choose m k : ℝ) * ξ ^ (m - k)) * x ^ k := by
        funext x
        ring
      rw [hmul]
      exact (h.integrable_pow k).const_mul _
    have hpow_eq : (fun x : ℝ ↦ (x + ξ) ^ m) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ) := by
      funext x
      exact add_pow x ξ m
    have hint : Integrable (fun x : ℝ ↦ (x + ξ) ^ m) μ :=
      hpow_eq ▸ integrable_finsetSum _ fun k _ ↦ hterm_int k
    refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr hint, ?_⟩
    rw [integral_map hmeas.aemeasurable (by fun_prop), hpow_eq,
      integral_finsetSum _ fun k _ ↦ hterm_int k, PowerSeries.xiBinomSeq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) =
        fun x : ℝ ↦ ((Nat.choose m k : ℝ) * ξ ^ (m - k)) * x ^ k := by
      funext x
      ring
    rw [hmul, integral_const_mul, h.integral_pow_eq k]

/-- Translation equivalence: pushing a measure `ν` forward by `x ↦ x + ξ` sends a Stieltjes
representing measure for `b` to a `ξ`-Stieltjes representing measure for the `ξ`-binomial
transform `PowerSeries.xiBinomSeq ξ b`. -/
theorem representsXiStieltjesMoment_map_add_iff (ξ : ℝ) (ν : Measure ℝ) (b : ℕ → ℝ) :
    RepresentsXiStieltjesMoment ξ (ν.map (fun x ↦ x + ξ)) (PowerSeries.xiBinomSeq ξ b) ↔
      RepresentsStieltjesMoment ν b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := representsXiStieltjesMoment_map_add_aux ξ (-ξ)
      (ν.map (fun x ↦ x + ξ)) (PowerSeries.xiBinomSeq ξ b) h
    have hmap : (ν.map (fun x : ℝ ↦ x + ξ)).map (fun x : ℝ ↦ x + (-ξ)) = ν := by
      rw [Measure.map_map (measurable_add_const (-ξ)) (measurable_add_const ξ)]
      have hid : ((fun x : ℝ ↦ x + (-ξ)) ∘ fun x : ℝ ↦ x + ξ) = id := by
        funext x
        dsimp only [Function.comp_apply, id_eq]
        ring
      rw [hid, Measure.map_id]
    have hseq : PowerSeries.xiBinomSeq (-ξ) (PowerSeries.xiBinomSeq ξ b) = b := by
      funext m
      rw [PowerSeries.xiBinomSeq_xiBinomSeq, neg_add_cancel, PowerSeries.xiBinomSeq_zero_param]
    rw [add_neg_cancel, hmap, hseq] at hback
    exact representsXiStieltjesMoment_zero_iff.mp hback
  · have hf := representsXiStieltjesMoment_map_add_aux 0 ξ ν b
      (representsXiStieltjesMoment_zero_iff.mpr h)
    simpa only [zero_add] using hf

/-- Inverse translation equivalence: pulling a measure `μ` back by `x ↦ x - ξ` sends a
`ξ`-Stieltjes representing measure for `a` to a Stieltjes representing measure for
`PowerSeries.xiBinomSeq (-ξ) a`. -/
theorem representsStieltjesMoment_map_sub_iff (ξ : ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) :
    RepresentsStieltjesMoment (μ.map (fun x ↦ x - ξ)) (PowerSeries.xiBinomSeq (-ξ) a) ↔
      RepresentsXiStieltjesMoment ξ μ a := by
  have heqv := (representsXiStieltjesMoment_map_add_iff ξ (μ.map (fun x ↦ x - ξ))
    (PowerSeries.xiBinomSeq (-ξ) a)).symm
  have hmap : (μ.map (fun x : ℝ ↦ x - ξ)).map (fun x : ℝ ↦ x + ξ) = μ := by
    rw [Measure.map_map (measurable_add_const ξ) (measurable_sub_const ξ)]
    have hid : ((fun x : ℝ ↦ x + ξ) ∘ fun x : ℝ ↦ x - ξ) = id := by
      funext x
      dsimp only [Function.comp_apply, id_eq]
      ring
    rw [hid, Measure.map_id]
  have hseq : PowerSeries.xiBinomSeq ξ (PowerSeries.xiBinomSeq (-ξ) a) = a := by
    funext m
    rw [PowerSeries.xiBinomSeq_xiBinomSeq, add_neg_cancel, PowerSeries.xiBinomSeq_zero_param]
  rwa [hmap, hseq] at heqv

/-- A real sequence `a : ℕ → ℝ` is a `ξ`-Stieltjes moment sequence if it admits a finite Borel
representing measure assigning zero mass to `(-∞, ξ)`. -/
@[nolint defsWithUnderscore]
def IsXiStieltjesMomentSeq (ξ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, RepresentsXiStieltjesMoment ξ μ a

/-- Definitional unfolding of `IsXiStieltjesMomentSeq`. -/
theorem isXiStieltjesMomentSeq_def (ξ : ℝ) (a : ℕ → ℝ) :
    IsXiStieltjesMomentSeq ξ a = ∃ μ : Measure ℝ, RepresentsXiStieltjesMoment ξ μ a := by
  rfl

/-- Characterization of `IsXiStieltjesMomentSeq`. -/
@[simp, grind =]
theorem isXiStieltjesMomentSeq_iff {ξ : ℝ} {a : ℕ → ℝ} :
    IsXiStieltjesMomentSeq ξ a ↔ ∃ μ : Measure ℝ, RepresentsXiStieltjesMoment ξ μ a :=
  Iff.rfl

/-- Specialization of `IsXiStieltjesMomentSeq` to `ξ = 0`. -/
theorem isXiStieltjesMomentSeq_zero_iff {a : ℕ → ℝ} :
    IsXiStieltjesMomentSeq 0 a ↔ ∃ ν : Measure ℝ, RepresentsStieltjesMoment ν a := by
  simp only [isXiStieltjesMomentSeq_iff, representsXiStieltjesMoment_zero_iff]

/-- A sequence `a` is a `ξ`-Stieltjes moment sequence if and only if its `(-ξ)`-binomial transform
`PowerSeries.xiBinomSeq (-ξ) a` is a Stieltjes moment sequence. -/
theorem isXiStieltjesMomentSeq_iff_exists_xiBinomSeq {ξ : ℝ} {a : ℕ → ℝ} :
    IsXiStieltjesMomentSeq ξ a ↔
      ∃ ν : Measure ℝ, RepresentsStieltjesMoment ν (PowerSeries.xiBinomSeq (-ξ) a) := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ.map (fun x ↦ x - ξ), (representsStieltjesMoment_map_sub_iff ξ μ a).mpr hμ⟩
  · rintro ⟨ν, hν⟩
    refine ⟨ν.map (fun x ↦ x + ξ), ?_⟩
    have hadd :=
      (representsXiStieltjesMoment_map_add_iff ξ ν (PowerSeries.xiBinomSeq (-ξ) a)).mpr hν
    have hseq : PowerSeries.xiBinomSeq ξ (PowerSeries.xiBinomSeq (-ξ) a) = a := by
      funext m
      rw [PowerSeries.xiBinomSeq_xiBinomSeq, add_neg_cancel, PowerSeries.xiBinomSeq_zero_param]
    rwa [hseq] at hadd

/-- Monotonicity of `IsXiStieltjesMomentSeq` in the threshold `ξ`: if `ξ₁ ≤ ξ₂`, every
`ξ₂`-Stieltjes moment sequence is also a `ξ₁`-Stieltjes moment sequence. -/
theorem IsXiStieltjesMomentSeq.mono {ξ₁ ξ₂ : ℝ} {a : ℕ → ℝ}
    (h : IsXiStieltjesMomentSeq ξ₂ a) (hξ : ξ₁ ≤ ξ₂) : IsXiStieltjesMomentSeq ξ₁ a := by
  rcases h with ⟨μ, hμ⟩
  exact ⟨μ, hμ.mono hξ⟩

/-! ### 2. Continued-fraction coefficient maps and recursive inversion -/

/-- Wall's S-fraction coefficient sequence `α_k = ξ * (1 - g k) * g (k + 1)` characterizing
Stieltjes moment sequences supported on `[0, ξ]`. -/
@[nolint defsWithUnderscore]
noncomputable def wallAlphaCoeff (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ξ * (1 - g k) * g (k + 1)

/-- Definitional unfolding of `wallAlphaCoeff`. -/
theorem wallAlphaCoeff_def (ξ : ℝ) (g : ℕ → ℝ) :
    wallAlphaCoeff ξ g = fun k ↦ ξ * (1 - g k) * g (k + 1) := by
  rfl

/-- Pointwise evaluation of `wallAlphaCoeff`. -/
@[simp, grind =]
theorem wallAlphaCoeff_apply (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    wallAlphaCoeff ξ g k = ξ * (1 - g k) * g (k + 1) := by
  rfl

/-- Nonnegativity of `wallAlphaCoeff` for `0 ≤ ξ` and `0 ≤ g j ≤ 1`. -/
theorem wallAlphaCoeff_nonneg {ξ : ℝ} {g : ℕ → ℝ} (hξ : 0 ≤ ξ)
    (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) (k : ℕ) :
    0 ≤ wallAlphaCoeff ξ g k := by
  rw [wallAlphaCoeff_apply]
  exact mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr (hg1 k))) (hg0 (k + 1))

/-- Sokal–Walrad's alternating S-fraction coefficient sequence:
at even index `k` (corresponding to odd 1-based index), `ξ * (1 + g k) + g (k + 1)`;
at odd index `k` (corresponding to even 1-based index), `g k * g (k + 1) / (1 + g (k - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def sokalWalradAlphaCoeff (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then ξ * (1 + g k) + g (k + 1) else g k * g (k + 1) / (1 + g (k - 1))

/-- Definitional unfolding of `sokalWalradAlphaCoeff`. -/
theorem sokalWalradAlphaCoeff_def (ξ : ℝ) (g : ℕ → ℝ) :
    sokalWalradAlphaCoeff ξ g = fun k ↦
      if k % 2 = 0 then ξ * (1 + g k) + g (k + 1) else g k * g (k + 1) / (1 + g (k - 1)) := by
  rfl

/-- Pointwise evaluation of `sokalWalradAlphaCoeff`. -/
theorem sokalWalradAlphaCoeff_apply (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    sokalWalradAlphaCoeff ξ g k =
      if k % 2 = 0 then ξ * (1 + g k) + g (k + 1) else g k * g (k + 1) / (1 + g (k - 1)) := by
  rfl

/-- Evaluation of `sokalWalradAlphaCoeff` at an even index `2 * k`. -/
@[simp, grind =]
theorem sokalWalradAlphaCoeff_two_mul (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    sokalWalradAlphaCoeff ξ g (2 * k) = ξ * (1 + g (2 * k)) + g (2 * k + 1) := by
  simp [sokalWalradAlphaCoeff]

/-- Evaluation of `sokalWalradAlphaCoeff` at an odd index `2 * k + 1`. -/
@[simp, grind =]
theorem sokalWalradAlphaCoeff_two_mul_add_one (ξ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    sokalWalradAlphaCoeff ξ g (2 * k + 1) =
      g (2 * k + 1) * g (2 * k + 2) / (1 + g (2 * k)) := by
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  have hadd : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  simp [sokalWalradAlphaCoeff, hsub, hadd]

/-- Nonnegativity of `sokalWalradAlphaCoeff` when `0 ≤ ξ` and all entries of `g` are nonnegative.
-/
theorem sokalWalradAlphaCoeff_nonneg {ξ : ℝ} {g : ℕ → ℝ} (hξ : 0 ≤ ξ)
    (hg : ∀ j, 0 ≤ g j) (k : ℕ) : 0 ≤ sokalWalradAlphaCoeff ξ g k := by
  rw [sokalWalradAlphaCoeff_apply]
  have hk := hg k
  have hk1 := hg (k + 1)
  have hksub := hg (k - 1)
  split_ifs <;> positivity

/-- Canonical recursive sequence `g` inverted from an S-fraction coefficient sequence `α` starting
from `g 0 = 0`, `g 1 = α 0`, `g (2 * k + 1) = α (2 * k)`, and
`g (2 * k + 2) = ((1 + g (2 * k)) / (ξ * (1 + g (2 * k)) + g (2 * k + 1))) * α (2 * k + 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def sokalWalradGSeq (ξ : ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => α 0
  | k + 2 =>
    if k % 2 = 0 then
      (1 + sokalWalradGSeq ξ α k) /
        (ξ * (1 + sokalWalradGSeq ξ α k) + sokalWalradGSeq ξ α (k + 1)) * α (k + 1)
    else α (k + 1)

/-- Definitional unfolding of `sokalWalradGSeq`. -/
theorem sokalWalradGSeq_def (ξ : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    sokalWalradGSeq ξ α n =
      match n with
      | 0 => 0
      | 1 => α 0
      | k + 2 =>
        if k % 2 = 0 then
          (1 + sokalWalradGSeq ξ α k) /
            (ξ * (1 + sokalWalradGSeq ξ α k) + sokalWalradGSeq ξ α (k + 1)) * α (k + 1)
        else α (k + 1) := by
  rcases n with _ | _ | k <;> rfl

/-- Initial value `sokalWalradGSeq ξ α 0 = 0`. -/
@[simp, grind =]
theorem sokalWalradGSeq_zero (ξ : ℝ) (α : ℕ → ℝ) : sokalWalradGSeq ξ α 0 = 0 := by rfl

/-- First-step value `sokalWalradGSeq ξ α 1 = α 0`. -/
@[simp, grind =]
theorem sokalWalradGSeq_one (ξ : ℝ) (α : ℕ → ℝ) : sokalWalradGSeq ξ α 1 = α 0 := by rfl

/-- Odd-index recurrence `sokalWalradGSeq ξ α (2 * k + 1) = α (2 * k)`. -/
theorem sokalWalradGSeq_two_mul_add_one (ξ : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    sokalWalradGSeq ξ α (2 * k + 1) = α (2 * k) := by
  rcases k with _ | k
  · rfl
  · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    rw [sokalWalradGSeq_def]
    simp only
    split_ifs with h
    · omega
    · exact congrArg α (by omega)

/-- Even-index recurrence `sokalWalradGSeq ξ α (2 * k + 2)`. -/
theorem sokalWalradGSeq_two_mul_add_two (ξ : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    sokalWalradGSeq ξ α (2 * k + 2) =
      (1 + sokalWalradGSeq ξ α (2 * k)) /
        (ξ * (1 + sokalWalradGSeq ξ α (2 * k)) + sokalWalradGSeq ξ α (2 * k + 1)) *
          α (2 * k + 1) := by
  rw [sokalWalradGSeq_def]
  simp

/-- Nonnegativity of `sokalWalradGSeq` when `0 ≤ ξ` and `α` is nonnegative. -/
theorem sokalWalradGSeq_nonneg {ξ : ℝ} {α : ℕ → ℝ} (hξ : 0 ≤ ξ)
    (hα : ∀ k, 0 ≤ α k) (k : ℕ) : 0 ≤ sokalWalradGSeq ξ α k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · simpa [sokalWalradGSeq_one] using hα 0
    · rw [sokalWalradGSeq_def]
      dsimp only
      split_ifs
      · have hm := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        have hα1 := hα (m + 1)
        positivity
      · exact hα (m + 1)

/-- Set of admissible initial values `g0 ≥ 0` that extend to a nonnegative sequence `g`
reproducing the S-fraction `PowerSeries.sFraction α` via `sokalWalradAlphaCoeff ξ g`. -/
@[nolint defsWithUnderscore]
def admissibleG0Set (ξ : ℝ) (α : ℕ → ℝ) : Set ℝ :=
  {g0 : ℝ | 0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
    PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) = PowerSeries.sFraction α}

/-- Definitional unfolding of `admissibleG0Set`. -/
theorem admissibleG0Set_def (ξ : ℝ) (α : ℕ → ℝ) :
    admissibleG0Set ξ α =
      {g0 : ℝ | 0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) = PowerSeries.sFraction α} := by
  rfl

/-- Membership characterization for `admissibleG0Set`. -/
@[simp, grind =]
theorem mem_admissibleG0Set_iff {ξ : ℝ} {α : ℕ → ℝ} {g0 : ℝ} :
    g0 ∈ admissibleG0Set ξ α ↔
      0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) = PowerSeries.sFraction α :=
  Iff.rfl

/-- Set of admissible initial values `g0 ≥ 0` that extend to a nonnegative sequence `g`
matching every coefficient `α k` pointwise via `sokalWalradAlphaCoeff ξ g k`. -/
@[nolint defsWithUnderscore]
def literalAdmissibleG0Set (ξ : ℝ) (α : ℕ → ℝ) : Set ℝ :=
  {g0 : ℝ | 0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
    ∀ k, α k = sokalWalradAlphaCoeff ξ g k}

/-- Definitional unfolding of `literalAdmissibleG0Set`. -/
theorem literalAdmissibleG0Set_def (ξ : ℝ) (α : ℕ → ℝ) :
    literalAdmissibleG0Set ξ α =
      {g0 : ℝ | 0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        ∀ k, α k = sokalWalradAlphaCoeff ξ g k} := by
  rfl

/-- Membership characterization for `literalAdmissibleG0Set`. -/
@[simp, grind =]
theorem mem_literalAdmissibleG0Set_iff {ξ : ℝ} {α : ℕ → ℝ} {g0 : ℝ} :
    g0 ∈ literalAdmissibleG0Set ξ α ↔
      0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        ∀ k, α k = sokalWalradAlphaCoeff ξ g k :=
  Iff.rfl

/-- Every pointwise-matching initial parameter `g0 ∈ literalAdmissibleG0Set ξ α` also
reproduces the S-fraction `PowerSeries.sFraction α`. -/
theorem literalAdmissibleG0Set_subset_admissibleG0Set {ξ : ℝ} {α : ℕ → ℝ} :
    literalAdmissibleG0Set ξ α ⊆ admissibleG0Set ξ α := by
  rintro g0 ⟨hg0, g, h0, hg, hα⟩
  refine ⟨hg0, g, h0, hg, ?_⟩
  exact congrArg PowerSeries.sFraction (funext fun k ↦ (hα k).symm)

/-- When `α` is standard, `g0 ∈ admissibleG0Set ξ α` is equivalent to `toStandardSFrac` of
`sokalWalradAlphaCoeff ξ g` equaling `α`. -/
theorem mem_admissibleG0Set_iff_toStandardSFrac {ξ : ℝ} {α : ℕ → ℝ}
    (hα : PowerSeries.IsStandardSFrac α) {g0 : ℝ} :
    g0 ∈ admissibleG0Set ξ α ↔
      0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) = α := by
  constructor
  · rintro ⟨hg0, g, h0, hg, hs⟩
    refine ⟨hg0, g, h0, hg, ?_⟩
    have hs' : PowerSeries.sFraction (PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g)) =
        PowerSeries.sFraction α := by
      rw [PowerSeries.sFraction_toStandardSFrac, hs]
    exact PowerSeries.eq_of_sFraction_eq_of_standard
      (PowerSeries.isStandardSFrac_toStandardSFrac _) hα hs'
  · rintro ⟨hg0, g, h0, hg, ht⟩
    refine ⟨hg0, g, h0, hg, ?_⟩
    rw [← PowerSeries.sFraction_toStandardSFrac (sokalWalradAlphaCoeff ξ g), ht]

/-- When all coefficients `α k` are strictly positive, pointwise reproduction and S-fraction
reproduction coincide: `literalAdmissibleG0Set ξ α = admissibleG0Set ξ α`. -/
theorem literalAdmissibleG0Set_eq_admissibleG0Set_of_pos {ξ : ℝ} {α : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) :
    literalAdmissibleG0Set ξ α = admissibleG0Set ξ α := by
  refine Set.Subset.antisymm literalAdmissibleG0Set_subset_admissibleG0Set ?_
  have hstd : PowerSeries.IsStandardSFrac α :=
    PowerSeries.isStandardSFrac_iff.mpr fun i _ _ hi ↦ absurd hi (hα i).ne'
  intro g0 hg0
  rcases (mem_admissibleG0Set_iff_toStandardSFrac hstd).mp hg0 with ⟨hg0_nn, g, h0, hg, ht⟩
  refine ⟨hg0_nn, g, h0, hg, fun k ↦ ?_⟩
  have hne : ∀ j ≤ k, sokalWalradAlphaCoeff ξ g j ≠ 0 := fun j hjk hj ↦ by
    have htz : PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) k = 0 :=
      PowerSeries.toStandardSFrac_eq_zero_of_le hjk hj
    rw [ht] at htz
    exact (hα k).ne' htz
  rw [← ht, PowerSeries.toStandardSFrac_eq_self_of_ne_zero hne]

/-- When `α` is standard, `g0 ∈ admissibleG0Set ξ α` holds iff there is a nonnegative sequence
`g` with `g 0 = g0` matching `α k` pointwise on every index `k` in the nonzero prefix before the
first zero of `α` (and vanishing at that first zero if `α` terminates). -/
theorem mem_admissibleG0Set_iff_prefix_eq {ξ : ℝ} {α : ℕ → ℝ}
    (hα : PowerSeries.IsStandardSFrac α) {g0 : ℝ} :
    g0 ∈ admissibleG0Set ξ α ↔
      0 ≤ g0 ∧ ∃ g : ℕ → ℝ, g 0 = g0 ∧ (∀ k, 0 ≤ g k) ∧
        (∀ k, (∀ i ≤ k, α i ≠ 0) → sokalWalradAlphaCoeff ξ g k = α k) ∧
        (∀ k, α k = 0 → (∀ i < k, α i ≠ 0) → sokalWalradAlphaCoeff ξ g k = 0) := by
  classical
  rw [mem_admissibleG0Set_iff_toStandardSFrac hα]
  constructor
  · rintro ⟨hg0, g, h0, hg, ht⟩
    refine ⟨hg0, g, h0, hg, fun k hk ↦ ?_, fun k hzk hlt ↦ ?_⟩
    · have hne : ∀ j ≤ k, sokalWalradAlphaCoeff ξ g j ≠ 0 := fun j hjk hj ↦
        hk k le_rfl (ht ▸ PowerSeries.toStandardSFrac_eq_zero_of_le hjk hj)
      rw [← ht, PowerSeries.toStandardSFrac_eq_self_of_ne_zero hne]
    · have htz : PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) k = 0 := by rw [ht, hzk]
      rcases PowerSeries.toStandardSFrac_eq_zero_iff.mp htz with ⟨m, hm, hmz⟩
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · exact hmz
      · exact False.elim (hlt m hmlt (ht ▸ PowerSeries.toStandardSFrac_eq_zero_of_le le_rfl hmz))
  · rintro ⟨hg0, g, h0, hg, hpre, hzero⟩
    refine ⟨hg0, g, h0, hg, ?_⟩
    funext k
    by_cases h : ∃ i ≤ k, α i = 0
    · let m : ℕ := Nat.find h
      have hm_spec : m ≤ k ∧ α m = 0 := Nat.find_spec h
      have hlt : ∀ i < m, α i ≠ 0 := fun i hi hai ↦
        Nat.find_min h hi ⟨hi.le.trans hm_spec.1, hai⟩
      have hsm : sokalWalradAlphaCoeff ξ g m = 0 := hzero m hm_spec.2 hlt
      rw [PowerSeries.toStandardSFrac_eq_zero_of_le hm_spec.1 hsm,
        (PowerSeries.isStandardSFrac_iff.mp hα hm_spec.1 hm_spec.2).symm]
    · push Not at h
      have hne : ∀ j ≤ k, sokalWalradAlphaCoeff ξ g j ≠ 0 := fun j hjk hj ↦
        h j hjk ((hpre j fun i hij ↦ h i (hij.trans hjk)).symm.trans hj)
      rw [PowerSeries.toStandardSFrac_eq_self_of_ne_zero hne]
      exact hpre k h

end Papers.arxiv_2404_12131
