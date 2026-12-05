module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.RightIntervalDifferentiation
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.CDF

import PaperLib.Statistics.Dependence.Copula.Sklar
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Bivariate Sarmanov Distributions and Density Representation

This module formalizes topological supports $D_X$ and $D_Y$, bivariate and proper bivariate
Sarmanov distributions (`IsBivariateSarmanov`, `IsProperBivariateSarmanov`, Definition 1.1 of Cui
and Wang, `arXiv:2404.17404`), constructive Sarmanov measures (`sarmanovMeasure`), density
identification (`sarmanov_eq_withDensity`), product-tail integral representation
(`sarmanov_tail_eq`), and right-interval conditional tail convergence
(`sarmanov_condTailRatio_tendsto_of_continuousAt`).

## Main declarations

- `realSupport`, `realSupport_def`, `mem_realSupport_iff`, `isClosed_realSupport`,
  `measurableSet_realSupport`, `measure_compl_realSupport_eq_zero`, `ae_mem_realSupport`,
  `posSupport_eq_Ioi_inter_realSupport`, `ae_mem_posSupport_of_pos`,
  `ae_mem_posSupport_of_ae_pos`.
- `IsBivariateSarmanov`, `isBivariateSarmanov_iff`, `isBivariateSarmanov_def`,
  `IsProperBivariateSarmanov`, `isProperBivariateSarmanov_iff`, `isProperBivariateSarmanov_def`.
- `sarmanovMeasure`, `sarmanovMeasure_def`, `sarmanovMeasure_isProbabilityMeasure`,
  `sarmanovMeasure_fst`, `sarmanovMeasure_snd`, `isBivariateSarmanov_sarmanovMeasure`,
  `isProperBivariateSarmanov_sarmanovMeasure`.
- `sarmanov_eq_withDensity`, `sarmanov_tail_eq`,
  `sarmanov_condTailRatio_tendsto_of_continuousAt`.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 205–227 (Definition 1.1)
  and lines 360–375 (Proposition 2.1 conditional limit identity).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Topological Supports (`D_X` and `D_Y`) -/

section Supports

/-- The full-line topological support $D_X$ of a Borel measure $\mu$ on $\mathbb{R}$. -/
def realSupport (μ : Measure ℝ) : Set ℝ :=
  {x : ℝ | ∀ δ > 0, 0 < μ (Set.Ioo (x - δ) (x + δ))}

/-- Definitional unfolding of `realSupport`. -/
lemma realSupport_def (μ : Measure ℝ) :
    realSupport μ = {x : ℝ | ∀ δ > 0, 0 < μ (Set.Ioo (x - δ) (x + δ))} := rfl

/-- Membership characterization for `realSupport`. -/
@[simp, grind =]
lemma mem_realSupport_iff {μ : Measure ℝ} {x : ℝ} :
    x ∈ realSupport μ ↔ ∀ δ > 0, 0 < μ (Set.Ioo (x - δ) (x + δ)) := Iff.rfl

/-- `realSupport μ` is closed in `ℝ`. -/
theorem isClosed_realSupport (μ : Measure ℝ) : IsClosed (realSupport μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, mem_realSupport_iff] at hx
  push Not at hx
  obtain ⟨δ, hδ, hμ⟩ := hx
  have hμ0 : μ (Set.Ioo (x - δ) (x + δ)) = 0 := le_antisymm hμ bot_le
  refine ⟨Set.Ioo (x - δ / 2) (x + δ / 2), fun z hz ↦ ?_, isOpen_Ioo,
    ⟨by linarith, by linarith⟩⟩
  simp only [mem_compl_iff, mem_realSupport_iff]; push Not
  exact ⟨δ / 2, half_pos hδ,
    (measure_mono (s := Set.Ioo (z - δ / 2) (z + δ / 2)) (t := Set.Ioo (x - δ) (x + δ))
      fun w hw ↦ ⟨by linarith [hz.1, hw.1], by linarith [hz.2, hw.2]⟩).trans hμ0.le⟩

/-- `realSupport μ` is Borel measurable. -/
theorem measurableSet_realSupport (μ : Measure ℝ) : MeasurableSet (realSupport μ) :=
  (isClosed_realSupport μ).measurableSet

/-- The complement of `realSupport μ` has `μ`-measure zero. -/
theorem measure_compl_realSupport_eq_zero (μ : Measure ℝ) : μ (realSupport μ)ᶜ = 0 := by
  have hcompl : (realSupport μ)ᶜ = ⋃ p : ℚ, ⋃ q : ℚ,
      if μ (Set.Ioo (p : ℝ) (q : ℝ)) = 0 then Set.Ioo (p : ℝ) (q : ℝ) else ∅ := by
    ext x
    simp only [mem_compl_iff, mem_realSupport_iff, mem_iUnion]
    push Not
    constructor
    · rintro ⟨δ, hδ, hμ⟩
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hδ)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
      have hpq : μ (Set.Ioo (p : ℝ) (q : ℝ)) = 0 := le_antisymm
        ((measure_mono (s := Set.Ioo (p : ℝ) (q : ℝ)) (t := Set.Ioo (x - δ) (x + δ))
          fun z hz ↦ ⟨hp1.trans hz.1, hz.2.trans hq2⟩).trans hμ) bot_le
      exact ⟨p, q, by rw [ite_eq_left hpq]; exact ⟨hp2, hq1⟩⟩
    · rintro ⟨p, q, hx⟩
      by_cases hpq : μ (Set.Ioo (p : ℝ) (q : ℝ)) = 0
      · rw [ite_eq_left hpq] at hx
        let δ := min (x - p) (q - x)
        exact ⟨δ, lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2),
          (measure_mono (s := Set.Ioo (x - δ) (x + δ)) (t := Set.Ioo (p : ℝ) (q : ℝ))
            fun z hz ↦ ⟨by linarith [hz.1, min_le_left (x - p) (q - x)],
              by linarith [hz.2, min_le_right (x - p) (q - x)]⟩).trans hpq.le⟩
      · rw [ite_eq_right hpq] at hx; exact False.elim hx
  rw [hcompl]
  refine measure_iUnion_null fun p ↦ measure_iUnion_null fun q ↦ ?_
  split_ifs with hpq <;> [exact hpq; exact measure_empty]

/-- `μ`-almost every real number belongs to `realSupport μ`. -/
theorem ae_mem_realSupport (μ : Measure ℝ) : ∀ᵐ x ∂μ, x ∈ realSupport μ := by
  rw [ae_iff]; exact measure_compl_realSupport_eq_zero μ

/-- Relation between `ProbabilityTheory.posSupport` and `realSupport`. -/
theorem posSupport_eq_Ioi_inter_realSupport (μ : Measure ℝ) :
    ProbabilityTheory.posSupport μ = Set.Ioi 0 ∩ realSupport μ := rfl

/-- If `μ (Set.Iic 0) = 0`, then `μ`-a.e. `y` lies in `ProbabilityTheory.posSupport μ`. -/
theorem ae_mem_posSupport_of_pos (μ : Measure ℝ) (hpos : μ (Set.Iic 0) = 0) :
    ∀ᵐ y ∂μ, y ∈ ProbabilityTheory.posSupport μ := by
  have hy_pos : ∀ᵐ y ∂μ, 0 < y := by
    rw [ae_iff, show {y : ℝ | ¬ (0 < y)} = Set.Iic 0 by ext y; simp]; exact hpos
  exact hy_pos.and (ae_mem_realSupport μ)

/-- Almost-everywhere positive version of `ae_mem_posSupport_of_pos`. -/
theorem ae_mem_posSupport_of_ae_pos (μ : Measure ℝ) (hpos : ∀ᵐ y ∂μ, 0 < y) :
    ∀ᵐ y ∂μ, y ∈ ProbabilityTheory.posSupport μ :=
  ae_mem_posSupport_of_pos μ (by
    rw [ae_iff] at hpos; rwa [show Set.Iic (0 : ℝ) = {y : ℝ | ¬ (0 < y)} by ext y; simp])

lemma measure_pos_of_measureReal_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (h : 0 < μ.real s) : 0 < μ s :=
  by_contra fun h0 ↦ by
    have hz : μ s = 0 := le_antisymm (le_of_not_gt h0) bot_le
    simp [Measure.real, hz] at h

lemma unbounded_realSupport_of_one_sub_cdf_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ x : ℝ, 0 < 1 - cdf μ x) : ∀ M : ℝ, ∃ x ∈ realSupport μ, M < x := fun M ↦ by
  have hIoi : 0 < μ (Set.Ioi M) :=
    measure_pos_of_measureReal_pos (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; exact hpos M)
  have hinter : 0 < μ (Set.Ioi M ∩ realSupport μ) := by
    have hle : μ (Set.Ioi M) ≤ μ (Set.Ioi M ∩ realSupport μ) + μ (realSupport μ)ᶜ :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ realSupport μ <;> simp [hx, h]).trans
        (measure_union_le _ _)
    rw [measure_compl_realSupport_eq_zero, add_zero] at hle
    exact hIoi.trans_le hle
  obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero hinter.ne'
  exact ⟨x, hx.2, hx.1⟩

end Supports

/-! ### 2. Bivariate Sarmanov Distributions and Density Construction -/

section SarmanovDef

/-- A random vector `(X, Y)` on `(Ω, P)` follows a **bivariate Sarmanov distribution** with
parameter `θ : ℝ` and kernels `φ₁ φ₂ : ℝ → ℝ` if `X, Y` are a.e. measurable, `φ₁, φ₂` are
measurable and marginally integrable with mean zero, `1 + θ * φ₁ x * φ₂ y ≥ 0` on
`realSupport (P.map X) ×ˢ posSupport (P.map Y)`, and the joint CDF satisfies (1.4). -/
def IsBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  AEMeasurable X P ∧ AEMeasurable Y P ∧
  Measurable φ₁ ∧ Measurable φ₂ ∧
  Integrable φ₁ (P.map X) ∧ Integrable φ₂ (P.map Y) ∧
  (∫ x, φ₁ x ∂(P.map X) = 0) ∧ (∫ y, φ₂ y ∂(P.map Y) = 0) ∧
  (∀ x ∈ realSupport (P.map X), ∀ y ∈ ProbabilityTheory.posSupport (P.map Y),
    0 ≤ 1 + θ * φ₁ x * φ₂ y) ∧
  ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
    ∫ v in Set.Iic y, ∫ u in Set.Iic x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X) ∂(P.map Y)

/-- Characterization of `IsBivariateSarmanov`. -/
theorem isBivariateSarmanov_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsBivariateSarmanov P X Y θ φ₁ φ₂ ↔
      AEMeasurable X P ∧ AEMeasurable Y P ∧
      Measurable φ₁ ∧ Measurable φ₂ ∧
      Integrable φ₁ (P.map X) ∧ Integrable φ₂ (P.map Y) ∧
      (∫ x, φ₁ x ∂(P.map X) = 0) ∧ (∫ y, φ₂ y ∂(P.map Y) = 0) ∧
      (∀ x ∈ realSupport (P.map X), ∀ y ∈ ProbabilityTheory.posSupport (P.map Y),
        0 ≤ 1 + θ * φ₁ x * φ₂ y) ∧
      ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        ∫ v in Set.Iic y, ∫ u in Set.Iic x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X) ∂(P.map Y) :=
  Iff.rfl

/-- Definitional unfolding of `IsBivariateSarmanov`. -/
theorem isBivariateSarmanov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsBivariateSarmanov P X Y θ φ₁ φ₂ =
      (AEMeasurable X P ∧ AEMeasurable Y P ∧
      Measurable φ₁ ∧ Measurable φ₂ ∧
      Integrable φ₁ (P.map X) ∧ Integrable φ₂ (P.map Y) ∧
      (∫ x, φ₁ x ∂(P.map X) = 0) ∧ (∫ y, φ₂ y ∂(P.map Y) = 0) ∧
      (∀ x ∈ realSupport (P.map X), ∀ y ∈ ProbabilityTheory.posSupport (P.map Y),
        0 ≤ 1 + θ * φ₁ x * φ₂ y) ∧
      ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        ∫ v in Set.Iic y, ∫ u in Set.Iic x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X) ∂(P.map Y)) :=
  rfl

section Projections
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Ω → ℝ} {θ : ℝ} {φ₁ φ₂ : ℝ → ℝ}

lemma IsBivariateSarmanov.aemeasurable_fst (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    AEMeasurable X P := h.1
lemma IsBivariateSarmanov.aemeasurable_snd (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    AEMeasurable Y P := h.2.1
lemma IsBivariateSarmanov.measurable_fst (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    Measurable φ₁ := h.2.2.1
lemma IsBivariateSarmanov.measurable_snd (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    Measurable φ₂ := h.2.2.2.1
lemma IsBivariateSarmanov.integrable_fst (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    Integrable φ₁ (P.map X) := h.2.2.2.2.1
lemma IsBivariateSarmanov.integrable_snd (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    Integrable φ₂ (P.map Y) := h.2.2.2.2.2.1
lemma IsBivariateSarmanov.integral_fst_eq_zero (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    ∫ x, φ₁ x ∂(P.map X) = 0 := h.2.2.2.2.2.2.1
lemma IsBivariateSarmanov.integral_snd_eq_zero (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    ∫ y, φ₂ y ∂(P.map Y) = 0 := h.2.2.2.2.2.2.2.1
lemma IsBivariateSarmanov.nonneg_on_support (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    ∀ x ∈ realSupport (P.map X), ∀ y ∈ ProbabilityTheory.posSupport (P.map Y),
      0 ≤ 1 + θ * φ₁ x * φ₂ y := h.2.2.2.2.2.2.2.2.1
lemma IsBivariateSarmanov.jointCdf_eq (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) (x y : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      ∫ v in Set.Iic y, ∫ u in Set.Iic x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X) ∂(P.map Y) :=
  h.2.2.2.2.2.2.2.2.2 x y

variable [IsProbabilityMeasure P]

lemma isProbabilityMeasure_sarmanov_fst (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff h.aemeasurable_fst).mpr inferInstance
lemma isProbabilityMeasure_sarmanov_snd (h : IsBivariateSarmanov P X Y θ φ₁ φ₂) :
    IsProbabilityMeasure (P.map Y) :=
  (Measure.isProbabilityMeasure_map_iff h.aemeasurable_snd).mpr inferInstance

end Projections

/-- A random vector `(X, Y)` follows a **proper bivariate Sarmanov distribution** if it is
bivariate Sarmanov with `θ ≠ 0` and neither kernel vanishes a.e. under its marginal law. -/
def IsProperBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  IsBivariateSarmanov P X Y θ φ₁ φ₂ ∧
    θ ≠ 0 ∧ ¬ (φ₁ =ᵐ[P.map X] 0) ∧ ¬ (φ₂ =ᵐ[P.map Y] 0)

/-- Characterization of `IsProperBivariateSarmanov`. -/
@[simp, grind =]
theorem isProperBivariateSarmanov_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsProperBivariateSarmanov P X Y θ φ₁ φ₂ ↔
      IsBivariateSarmanov P X Y θ φ₁ φ₂ ∧
        θ ≠ 0 ∧ ¬ (φ₁ =ᵐ[P.map X] 0) ∧ ¬ (φ₂ =ᵐ[P.map Y] 0) :=
  Iff.rfl

/-- Definitional unfolding of `IsProperBivariateSarmanov`. -/
theorem isProperBivariateSarmanov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsProperBivariateSarmanov P X Y θ φ₁ φ₂ =
      (IsBivariateSarmanov P X Y θ φ₁ φ₂ ∧
        θ ≠ 0 ∧ ¬ (φ₁ =ᵐ[P.map X] 0) ∧ ¬ (φ₂ =ᵐ[P.map Y] 0)) :=
  rfl

private lemma integrable_sarmanovKernel (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ} (hi₁ : Integrable φ₁ μ)
    (hi₂ : Integrable φ₂ ν) :
    Integrable (fun p : ℝ × ℝ ↦ 1 + θ * φ₁ p.1 * φ₂ p.2) (μ.prod ν) := by
  have hθ : Integrable (fun p : ℝ × ℝ ↦ θ * φ₁ p.1 * φ₂ p.2) (μ.prod ν) := by
    simpa only [mul_assoc] using (hi₁.mul_prod hi₂).const_mul θ
  exact (integrable_const (1 : ℝ)).add hθ

private lemma ae_prod_mem_realSupport_posSupport (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν_pos : ∀ᵐ y ∂ν, 0 < y) :
    ∀ᵐ p ∂(μ.prod ν), p.1 ∈ realSupport μ ∧ p.2 ∈ ProbabilityTheory.posSupport ν :=
  (MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable
    (by simpa using ae_mem_realSupport μ)).and
    (MeasureTheory.ae_of_ae_map measurable_snd.aemeasurable
      (by simpa using ae_mem_posSupport_of_ae_pos ν hν_pos))

private lemma setIntegral_sarmanov_Iic_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ} (hi₁ : Integrable φ₁ μ)
    (hi₂ : Integrable φ₂ ν) (x y : ℝ) :
    ∫ p in Set.Iic x ×ˢ Set.Iic y, (1 + θ * φ₁ p.1 * φ₂ p.2) ∂(μ.prod ν) =
      ∫ v in Set.Iic y, ∫ u in Set.Iic x, (1 + θ * φ₁ u * φ₂ v) ∂μ ∂ν := by
  rw [← Measure.prod_restrict]
  exact integral_prod_symm _ ((integrable_sarmanovKernel μ ν θ hi₁ hi₂).mono_measure
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))

/-- Slice integral along the first coordinate of a Sarmanov kernel. -/
lemma integral_sarmanov_slice_fst (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ} (hi₁ : Integrable φ₁ μ) (hz₁ : ∫ x, φ₁ x ∂μ = 0) (y : ℝ) :
    ∫ x, (1 + θ * φ₁ x * φ₂ y) ∂μ = 1 := by
  have hmul : Integrable (fun x ↦ θ * φ₁ x * φ₂ y) μ := by
    simpa only [mul_assoc, mul_comm (φ₁ _) (φ₂ y)] using hi₁.const_mul (θ * φ₂ y)
  rw [integral_add (integrable_const (1 : ℝ)) hmul, integral_const, probReal_univ,
    smul_eq_mul, mul_one, show (fun x ↦ θ * φ₁ x * φ₂ y) = fun x ↦ (θ * φ₂ y) * φ₁ x by
      ext x; ring, integral_const_mul, hz₁, mul_zero, add_zero]

private lemma integral_sarmanov_slice_snd (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ} (hi₂ : Integrable φ₂ ν) (hz₂ : ∫ y, φ₂ y ∂ν = 0) (x : ℝ) :
    ∫ y, (1 + θ * φ₁ x * φ₂ y) ∂ν = 1 := by
  have hmul : Integrable (fun y ↦ θ * φ₁ x * φ₂ y) ν := by
    simpa only [mul_assoc] using hi₂.const_mul (θ * φ₁ x)
  rw [integral_add (integrable_const (1 : ℝ)) hmul, integral_const, probReal_univ,
    smul_eq_mul, mul_one, show (fun y ↦ θ * φ₁ x * φ₂ y) = fun y ↦ (θ * φ₁ x) * φ₂ y by
      ext y; ring, integral_const_mul, hz₂, mul_zero, add_zero]

/-- Constructive bivariate Sarmanov probability measure on `ℝ × ℝ`. -/
noncomputable def sarmanovMeasure (μ ν : Measure ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    Measure (ℝ × ℝ) :=
  (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (1 + θ * φ₁ p.1 * φ₂ p.2))

/-- Definitional unfolding of `sarmanovMeasure`. -/
lemma sarmanovMeasure_def (μ ν : Measure ℝ) (θ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    sarmanovMeasure μ ν θ φ₁ φ₂ =
      (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (1 + θ * φ₁ p.1 * φ₂ p.2)) := rfl

/-- `sarmanovMeasure μ ν θ φ₁ φ₂` is a probability measure under standard kernel and
positivity assumptions. -/
theorem sarmanovMeasure_isProbabilityMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hi₁ : Integrable φ₁ μ) (hi₂ : Integrable φ₂ ν) (hz₁ : ∫ x, φ₁ x ∂μ = 0)
    (hν_pos : ∀ᵐ y ∂ν, 0 < y)
    (hsupp : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y) :
    IsProbabilityMeasure (sarmanovMeasure μ ν θ φ₁ φ₂) := by
  constructor
  rw [sarmanovMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_sarmanovKernel μ ν θ hi₁ hi₂
  have hnn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport μ ν hν_pos).mono fun _ hp ↦ hsupp _ hp.1 _ hp.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_prod_symm _ hint]
  simp [integral_sarmanov_slice_fst μ θ hi₁ hz₁]

/-- The first marginal of `sarmanovMeasure μ ν θ φ₁ φ₂` is `μ`. -/
theorem sarmanovMeasure_fst (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hi₁ : Integrable φ₁ μ) (hi₂ : Integrable φ₂ ν) (hz₂ : ∫ y, φ₂ y ∂ν = 0)
    (hν_pos : ∀ᵐ y ∂ν, 0 < y)
    (hsupp : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y) :
    (sarmanovMeasure μ ν θ φ₁ φ₂).fst = μ := by
  ext s hs
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rw [Measure.fst_apply hs, hpre, sarmanovMeasure_def,
    withDensity_apply _ (hs.prod MeasurableSet.univ)]
  have hnn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport μ ν hν_pos).mono fun _ hp ↦ hsupp _ hp.1 _ hp.2
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_sarmanovKernel μ ν θ hi₁ hi₂).integrableOn) (ae_restrict_of_ae hnn)]
  have hint_eq : ∫ p in s ×ˢ Set.univ, (1 + θ * φ₁ p.1 * φ₂ p.2) ∂(μ.prod ν) = μ.real s := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ ((integrable_sarmanovKernel μ ν θ hi₁ hi₂).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    simp only [integral_sarmanov_slice_snd ν θ hi₂ hz₂, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  rw [hint_eq, ofReal_measureReal]

/-- The second marginal of `sarmanovMeasure μ ν θ φ₁ φ₂` is `ν`. -/
theorem sarmanovMeasure_snd (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hi₁ : Integrable φ₁ μ) (hi₂ : Integrable φ₂ ν) (hz₁ : ∫ x, φ₁ x ∂μ = 0)
    (hν_pos : ∀ᵐ y ∂ν, 0 < y)
    (hsupp : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y) :
    (sarmanovMeasure μ ν θ φ₁ φ₂).snd = ν := by
  ext t ht
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set ℝ) ×ˢ t := by ext p; simp
  rw [Measure.snd_apply ht, hpre, sarmanovMeasure_def,
    withDensity_apply _ (MeasurableSet.univ.prod ht)]
  have hnn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport μ ν hν_pos).mono fun _ hp ↦ hsupp _ hp.1 _ hp.2
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_sarmanovKernel μ ν θ hi₁ hi₂).integrableOn) (ae_restrict_of_ae hnn)]
  have hint_eq : ∫ p in Set.univ ×ˢ t, (1 + θ * φ₁ p.1 * φ₂ p.2) ∂(μ.prod ν) = ν.real t := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ ((integrable_sarmanovKernel μ ν θ hi₁ hi₂).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self))]
    simp only [integral_sarmanov_slice_fst μ θ hi₁ hz₁, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  rw [hint_eq, ofReal_measureReal]

/-- `sarmanovMeasure μ ν θ φ₁ φ₂` with coordinate projections `(Prod.fst, Prod.snd)` satisfies
`IsBivariateSarmanov` under the standard kernel and positivity conditions. -/
theorem isBivariateSarmanov_sarmanovMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hi₁ : Integrable φ₁ μ) (hi₂ : Integrable φ₂ ν)
    (hz₁ : ∫ x, φ₁ x ∂μ = 0) (hz₂ : ∫ y, φ₂ y ∂ν = 0)
    (hν_pos : ∀ᵐ y ∂ν, 0 < y)
    (hsupp : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y) :
    let _ : IsProbabilityMeasure (sarmanovMeasure μ ν θ φ₁ φ₂) :=
      sarmanovMeasure_isProbabilityMeasure μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
    IsBivariateSarmanov (sarmanovMeasure μ ν θ φ₁ φ₂) Prod.fst Prod.snd θ φ₁ φ₂ := by
  let _ : IsProbabilityMeasure (sarmanovMeasure μ ν θ φ₁ φ₂) :=
    sarmanovMeasure_isProbabilityMeasure μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
  have hnn : ∀ᵐ p ∂(μ.prod ν), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport μ ν hν_pos).mono fun _ hp ↦ hsupp _ hp.1 _ hp.2
  have hfst : (sarmanovMeasure μ ν θ φ₁ φ₂).map Prod.fst = μ :=
    sarmanovMeasure_fst μ ν θ hi₁ hi₂ hz₂ hν_pos hsupp
  have hsnd : (sarmanovMeasure μ ν θ φ₁ φ₂).map Prod.snd = ν :=
    sarmanovMeasure_snd μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, hφ₁, hφ₂, ?_, ?_, ?_, ?_,
    ?_, fun x y ↦ ?_⟩
  · rwa [hfst]
  · rwa [hsnd]
  · rwa [hfst]
  · rwa [hsnd]
  · rw [hfst, hsnd]; exact hsupp
  · rw [hfst, hsnd, show {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} = Set.Iic x ×ˢ Set.Iic y by rfl,
      sarmanovMeasure_def, measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
      (measurableSet_Iic.prod measurableSet_Iic)
      (integrable_sarmanovKernel μ ν θ hi₁ hi₂).integrableOn.aemeasurable]
    exact setIntegral_sarmanov_Iic_eq μ ν θ hi₁ hi₂ x y

/-- `sarmanovMeasure μ ν θ φ₁ φ₂` satisfies `IsProperBivariateSarmanov` when `θ ≠ 0` and
neither kernel vanishes a.e. under its marginal. -/
theorem isProperBivariateSarmanov_sarmanovMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hi₁ : Integrable φ₁ μ) (hi₂ : Integrable φ₂ ν)
    (hz₁ : ∫ x, φ₁ x ∂μ = 0) (hz₂ : ∫ y, φ₂ y ∂ν = 0)
    (hν_pos : ∀ᵐ y ∂ν, 0 < y)
    (hsupp : ∀ x ∈ realSupport μ, ∀ y ∈ ProbabilityTheory.posSupport ν,
      0 ≤ 1 + θ * φ₁ x * φ₂ y)
    (hθ : θ ≠ 0) (hne₁ : ¬ (φ₁ =ᵐ[μ] 0)) (hne₂ : ¬ (φ₂ =ᵐ[ν] 0)) :
    let _ : IsProbabilityMeasure (sarmanovMeasure μ ν θ φ₁ φ₂) :=
      sarmanovMeasure_isProbabilityMeasure μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
    IsProperBivariateSarmanov (sarmanovMeasure μ ν θ φ₁ φ₂) Prod.fst Prod.snd θ φ₁ φ₂ := by
  let _ : IsProbabilityMeasure (sarmanovMeasure μ ν θ φ₁ φ₂) :=
    sarmanovMeasure_isProbabilityMeasure μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
  have hS := isBivariateSarmanov_sarmanovMeasure μ ν θ hφ₁ hφ₂ hi₁ hi₂ hz₁ hz₂ hν_pos hsupp
  have hfst : (sarmanovMeasure μ ν θ φ₁ φ₂).map Prod.fst = μ :=
    sarmanovMeasure_fst μ ν θ hi₁ hi₂ hz₂ hν_pos hsupp
  have hsnd : (sarmanovMeasure μ ν θ φ₁ φ₂).map Prod.snd = ν :=
    sarmanovMeasure_snd μ ν θ hi₁ hi₂ hz₁ hν_pos hsupp
  exact ⟨hS, hθ, by rwa [hfst], by rwa [hsnd]⟩

/-- **Density identification for bivariate Sarmanov vectors**: when `0 < Y` a.s., the joint law
`P.map (fun ω ↦ (X ω, Y ω))` coincides with `sarmanovMeasure (P.map X) (P.map Y) θ φ₁ φ₂`. -/
theorem sarmanov_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    P.map (fun ω ↦ (X ω, Y ω)) =
      ((P.map X).prod (P.map Y)).withDensity
        (fun p ↦ ENNReal.ofReal (1 + θ * φ₁ p.1 * φ₂ p.2)) := by
  have _ := isProbabilityMeasure_sarmanov_fst hS
  have _ := isProbabilityMeasure_sarmanov_snd hS
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hS.aemeasurable_fst.prodMk hS.aemeasurable_snd
  have hYpos_map : ∀ᵐ y ∂(P.map Y), 0 < y :=
    (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  have _ : IsProbabilityMeasure (((P.map X).prod (P.map Y)).withDensity
      (fun p ↦ ENNReal.ofReal (1 + θ * φ₁ p.1 * φ₂ p.2))) :=
    sarmanovMeasure_isProbabilityMeasure (P.map X) (P.map Y) θ hS.integrable_fst
      hS.integrable_snd hS.integral_fst_eq_zero hYpos_map hS.nonneg_on_support
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  have hnn : ∀ᵐ p ∂((P.map X).prod (P.map Y)), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport (P.map X) (P.map Y) hYpos_map).mono
      fun _ hp ↦ hS.nonneg_on_support _ hp.1 _ hp.2
  rw [jointCdf_def,
    map_measureReal_apply_of_aemeasurable hXY (measurableSet_Iic.prod measurableSet_Iic),
    show (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = {ω | X ω ≤ x ∧ Y ω ≤ y} by rfl,
    hS.jointCdf_eq x y, jointCdf_def,
    measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
      (measurableSet_Iic.prod measurableSet_Iic)
      (integrable_sarmanovKernel (P.map X) (P.map Y) θ hS.integrable_fst
        hS.integrable_snd).integrableOn.aemeasurable,
    setIntegral_sarmanov_Iic_eq (P.map X) (P.map Y) θ hS.integrable_fst hS.integrable_snd x y]

/-- Product-tail integral identity for a bivariate Sarmanov vector with `0 < Y` a.s. -/
theorem sarmanov_tail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (x : ℝ) :
    P.real {ω | x < X ω * Y ω} =
      ∫ y in Set.Ioi (0 : ℝ),
        ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) ∂(P.map Y) := by
  have _ := isProbabilityMeasure_sarmanov_fst hS
  have _ := isProbabilityMeasure_sarmanov_snd hS
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hS.aemeasurable_fst.prodMk hS.aemeasurable_snd
  have hYpos_map : ∀ᵐ y ∂(P.map Y), 0 < y :=
    (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  have hS_set : MeasurableSet {p : ℝ × ℝ | x < p.1 * p.2} :=
    measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  have hnn : ∀ᵐ p ∂((P.map X).prod (P.map Y)), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport (P.map X) (P.map Y) hYpos_map).mono
      fun _ hp ↦ hS.nonneg_on_support _ hp.1 _ hp.2
  have hprod_int := integrable_sarmanovKernel (P.map X) (P.map Y) θ hS.integrable_fst
    hS.integrable_snd
  calc P.real {ω | x < X ω * Y ω}
      = (P.map (fun ω ↦ (X ω, Y ω))).real {p : ℝ × ℝ | x < p.1 * p.2} := by
        rw [map_measureReal_apply_of_aemeasurable hXY hS_set]; rfl
    _ = ∫ p in {p : ℝ × ℝ | x < p.1 * p.2},
          (1 + θ * φ₁ p.1 * φ₂ p.2) ∂((P.map X).prod (P.map Y)) := by
        rw [sarmanov_eq_withDensity hS hYpos]
        exact measureReal_withDensity_ofReal (ae_restrict_of_ae hnn) hS_set
          hprod_int.integrableOn.aemeasurable
    _ = ∫ y, ∫ u, {p : ℝ × ℝ | x < p.1 * p.2}.indicator (fun p ↦ 1 + θ * φ₁ p.1 * φ₂ p.2) (u, y)
          ∂(P.map X) ∂(P.map Y) := by
        rw [← integral_indicator hS_set]
        exact integral_prod_symm _ (hprod_int.indicator hS_set)
    _ = ∫ y in Set.Ioi (0 : ℝ),
          ∫ u, {p : ℝ × ℝ | x < p.1 * p.2}.indicator (fun p ↦ 1 + θ * φ₁ p.1 * φ₂ p.2) (u, y)
            ∂(P.map X) ∂(P.map Y) := by
        rw [← setIntegral_univ]
        exact (setIntegral_congr_set (Filter.eventuallyEqSet_univ.mpr hYpos_map)).symm
    _ = ∫ y in Set.Ioi (0 : ℝ),
          ∫ u in Set.Ioi (x / y), (1 + θ * φ₁ u * φ₂ y) ∂(P.map X) ∂(P.map Y) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have h_ind : (fun u ↦ {p : ℝ × ℝ | x < p.1 * p.2}.indicator
            (fun p ↦ 1 + θ * φ₁ p.1 * φ₂ p.2) (u, y)) =
            (Set.Ioi (x / y)).indicator (fun u ↦ 1 + θ * φ₁ u * φ₂ y) := by
          ext u; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hy]
        rw [h_ind, integral_indicator measurableSet_Ioi]

/-- Right-interval conditional tail ratio convergence at any continuity point
`y ∈ rightPosSupport (P.map Y)` of `φ₂` for a bivariate Sarmanov vector with `0 < Y` a.s. -/
theorem sarmanov_condTailRatio_tendsto_of_continuousAt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {θ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hS : IsBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    {y : ℝ} (hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y))
    (hcont : ContinuousAt φ₂ y) (x : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} /
          P.real {ω | Y ω ∈ Set.Ico y (y + t)})
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X))) := by
  have _ := isProbabilityMeasure_sarmanov_fst hS
  have _ := isProbabilityMeasure_sarmanov_snd hS
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hS.aemeasurable_fst.prodMk hS.aemeasurable_snd
  have hYpos_map : ∀ᵐ v ∂(P.map Y), 0 < v :=
    (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  have hnn : ∀ᵐ p ∂((P.map X).prod (P.map Y)), 0 ≤ 1 + θ * φ₁ p.1 * φ₂ p.2 :=
    (ae_prod_mem_realSupport_posSupport (P.map X) (P.map Y) hYpos_map).mono
      fun _ hp ↦ hS.nonneg_on_support _ hp.1 _ hp.2
  have hprod_int := integrable_sarmanovKernel (P.map X) (P.map Y) θ hS.integrable_fst
    hS.integrable_snd
  let A : ℝ := ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ y) ∂(P.map X)
  let B : ℝ := |θ * ∫ u in Set.Ioi x, φ₁ u ∂(P.map X)|
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / (B + 1)) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht_pos ht_dist ↦ ?_⟩
  have ht0 : 0 < t := ht_pos
  have ht_lt : t < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using ht_dist
  have hden_eq : P.real {ω | Y ω ∈ Set.Ico y (y + t)} = (P.map Y).real (Set.Ico y (y + t)) := by
    rw [map_measureReal_apply_of_aemeasurable hS.aemeasurable_snd measurableSet_Ico]; rfl
  have hden_pos : 0 < (P.map Y).real (Set.Ico y (y + t)) :=
    ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht0
  have hnum_eq : P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} =
      ∫ v in Set.Ico y (y + t),
        ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X) ∂(P.map Y) := by
    have hrect : P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} =
        (P.map (fun ω ↦ (X ω, Y ω))).real (Set.Ioi x ×ˢ Set.Ico y (y + t)) := by
      rw [map_measureReal_apply_of_aemeasurable hXY (measurableSet_Ioi.prod measurableSet_Ico)]
      rfl
    rw [hrect, sarmanov_eq_withDensity hS hYpos,
      measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
        (measurableSet_Ioi.prod measurableSet_Ico) hprod_int.integrableOn.aemeasurable,
      ← Measure.prod_restrict]
    exact integral_prod_symm _ (hprod_int.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  have hdiff_eq : ∀ v : ℝ,
      (∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A =
        (θ * ∫ u in Set.Ioi x, φ₁ u ∂(P.map X)) * (φ₂ v - φ₂ y) := fun v ↦ by
    have hi_mul : ∀ c : ℝ, IntegrableOn (fun u ↦ θ * φ₁ u * c) (Set.Ioi x) (P.map X) := fun c ↦ by
      change Integrable (fun u ↦ θ * φ₁ u * c) ((P.map X).restrict (Set.Ioi x))
      simpa only [mul_assoc, mul_comm (φ₁ _) c] using
        (hS.integrable_fst.integrableOn (s := Set.Ioi x)).const_mul (θ * c)
    have hint_c : ∀ c : ℝ, ∫ u in Set.Ioi x, θ * φ₁ u * c ∂(P.map X) =
        (θ * c) * ∫ u in Set.Ioi x, φ₁ u ∂(P.map X) := fun c ↦ by
      rw [show (fun u ↦ θ * φ₁ u * c) = fun u ↦ (θ * c) * φ₁ u by ext u; ring, integral_const_mul]
    dsimp only [A]
    rw [integral_add (integrableOn_const (measure_ne_top _ _)) (hi_mul (φ₂ v)),
      integral_add (integrableOn_const (measure_ne_top _ _)) (hi_mul (φ₂ y)),
      add_sub_add_left_eq_sub, hint_c (φ₂ v), hint_c (φ₂ y)]
    ring
  have hf_int : IntegrableOn (fun v ↦ ∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X))
      (Set.Ico y (y + t)) (P.map Y) :=
    (hprod_int.mono_measure (Measure.prod_mono
      (Measure.restrict_le_self (s := Set.Ioi x))
      (Measure.restrict_le_self (s := Set.Ico y (y + t))))).integral_prod_right
  have hsub_int : P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} /
        P.real {ω | Y ω ∈ Set.Ico y (y + t)} - A =
      (∫ v in Set.Ico y (y + t),
        ((∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A) ∂(P.map Y)) /
        (P.map Y).real (Set.Ico y (y + t)) := by
    rw [hnum_eq, hden_eq, integral_sub hf_int (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ A hden_pos.ne']
  rw [Real.dist_eq, hsub_int, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hnorm_bd : |∫ v in Set.Ico y (y + t),
      ((∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A) ∂(P.map Y)| ≤
      (B * (ε / (B + 1))) * (P.map Y).real (Set.Ico y (y + t)) := by
    calc |∫ v in Set.Ico y (y + t),
          ((∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A) ∂(P.map Y)|
        ≤ ∫ v in Set.Ico y (y + t),
            |(∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A| ∂(P.map Y) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun v ↦ (∫ u in Set.Ioi x, (1 + θ * φ₁ u * φ₂ v) ∂(P.map X)) - A)
      _ ≤ ∫ _ in Set.Ico y (y + t), (B * (ε / (B + 1))) ∂(P.map Y) := by
          refine setIntegral_mono_on (hf_int.sub (integrableOn_const (measure_ne_top _ _))).abs
            (integrableOn_const (measure_ne_top _ _)) measurableSet_Ico fun v hv ↦ ?_
          rw [hdiff_eq v, abs_mul]
          have hdist : dist v y < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2]
          have hφ := hδ hdist; rw [Real.dist_eq] at hφ
          exact mul_le_mul_of_nonneg_left hφ.le (abs_nonneg _)
      _ = (B * (ε / (B + 1))) * (P.map Y).real (Set.Ico y (y + t)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hstrict : B * (ε / (B + 1)) < ε := by
    calc B * (ε / (B + 1)) = ε * (B / (B + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one B)) hε
      _ = ε := mul_one ε
  exact hnorm_bd.trans_lt (mul_lt_mul_of_pos_right hstrict hden_pos)

end SarmanovDef

end Papers.arxiv_2404_17404

end

end
