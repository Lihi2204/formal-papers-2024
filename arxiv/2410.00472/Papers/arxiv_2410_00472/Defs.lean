module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472v1,
   https://arxiv.org/abs/2410.00472v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Signed-Measure Pairing, Affinity, Test-Function Classes, and the Equality Order

This module formalizes Section 2 and the basic test-function and identity-order
definitions of Section 3.1 of Kamihigashi and Stachurski (`arXiv:2410.00472v1`):

1. **Signed-measure pairing and test-function classes (`H`, `H₀`, `iH`, `iH₀`)**: the Jordan-part
   integral pairing `signedIntegral l h`, the bounded measurable classes `IsUnitBounded`,
   `IsUnitNonneg`, `IsMonoUnitBounded`, `IsMonoUnitNonneg`, and the test-function total variation
   norm `signedTVNorm l`, identified with `l.totalVariation.real Set.univ` and `tvDist`.
2. **Classical affinity and maximal couplings**: `affinity μ ν := (μ ⊓ ν).real Set.univ`, the
   overlap identity `tvDist μ ν = μ.real Set.univ + ν.real Set.univ - 2 * affinity μ ν`, event
   supremum identities (Eq. (4)), elementary properties (Lemma 2.1), and Dobrushin
   maximal-coupling attainment (Eqs. (5)–(6)).
3. **Identity-order Polish carrier (`EqualityOrder S`)**: wrapper equipping a space `S` with the
   equality partial order `x ≤ y ↔ x = y` while preserving its Polish topology and Borel measurable
   structure, together with collapse of upper sets, monotone functions, and stochastic dominance.

## Main declarations

* `Papers.arxiv_2410_00472.signedIntegral`, `Papers.arxiv_2410_00472.signedTVNorm`,
  `Papers.arxiv_2410_00472.signedTVNorm_eq_totalVariation`,
  `Papers.arxiv_2410_00472.signedTVNorm_toSignedMeasure_sub`
* `Papers.arxiv_2410_00472.IsUnitBounded`, `Papers.arxiv_2410_00472.IsUnitNonneg`,
  `Papers.arxiv_2410_00472.IsMonoUnitBounded`, `Papers.arxiv_2410_00472.IsMonoUnitNonneg`
* `Papers.arxiv_2410_00472.affinity`, `Papers.arxiv_2410_00472.affinity_nonneg_and_le_min`,
  `Papers.arxiv_2410_00472.affinity_eq_univ_iff`, `Papers.arxiv_2410_00472.affinity_smul`,
  `Papers.arxiv_2410_00472.sSup_measureReal_sub_eq_sSup_abs`,
  `Papers.arxiv_2410_00472.sSup_abs_measureReal_sub_eq_tvDist_div_two`,
  `Papers.arxiv_2410_00472.affinity_eq_one_sub_sSup_abs`,
  `Papers.arxiv_2410_00472.affinity_eq_max_coupling_diagonal`,
  `Papers.arxiv_2410_00472.tvDist_eq_two_mul_one_sub_affinity`
* `Papers.arxiv_2410_00472.EqualityOrder`,
  `Papers.arxiv_2410_00472.isUpperSet_of_le_iff_eq`,
  `Papers.arxiv_2410_00472.monotone_of_le_iff_eq`,
  `Papers.arxiv_2410_00472.isStochasticallyDominated_iff_eq_of_le_iff_eq`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472v1`):
* Section 2 (lines 349–450): `signedIntegral`, `IsUnitBounded`, `IsUnitNonneg`,
  `signedTVNorm`, `signedTVNorm_eq_totalVariation`, `signedTVNorm_toSignedMeasure_sub`, `affinity`,
  `tvDist_eq_add_sub_two_mul_affinity`.
* Eq. (4) (lines 402–407): `sSup_measureReal_sub_eq_sSup_abs`,
  `sSup_abs_measureReal_sub_eq_tvDist_div_two`.
* Lemma 2.1 (lines 416–426): `affinity_nonneg_and_le_min`, `affinity_eq_univ_iff`,
  `affinity_smul`.
* Eq. (5) (lines 431–436): `affinity_eq_one_sub_sSup_abs`,
  `affinity_eq_max_coupling_diagonal`.
* Eq. (6) (lines 445–448): `tvDist_eq_two_mul_one_sub_affinity`.
* Section 3.1 (lines 483–507): `IsMonoUnitBounded`, `IsMonoUnitNonneg`,
  `EqualityOrder`, `isUpperSet_of_le_iff_eq`, `monotone_of_le_iff_eq`,
  `isStochasticallyDominated_iff_eq_of_le_iff_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal BigOperators

/-! ### Signed-Measure Pairing and Test-Function Classes -/

section SignedIntegral

variable {S : Type*} [MeasurableSpace S]

/-- Integral pairing of a signed measure `l : SignedMeasure S` with `h : S → ℝ`, defined via the
Jordan decomposition `l = l⁺ - l⁻`. -/
def signedIntegral (l : SignedMeasure S) (h : S → ℝ) : ℝ :=
  ∫ x, h x ∂l.toJordanDecomposition.posPart - ∫ x, h x ∂l.toJordanDecomposition.negPart

/-- Unfolding formula for `signedIntegral`. -/
theorem signedIntegral_def (l : SignedMeasure S) (h : S → ℝ) :
    signedIntegral l h =
      ∫ x, h x ∂l.toJordanDecomposition.posPart - ∫ x, h x ∂l.toJordanDecomposition.negPart := by
  rfl

private lemma integrable_of_bounded_measurable {μ : Measure S} [IsFiniteMeasure μ]
    {h : S → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) : Integrable h μ :=
  ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all μ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hb x)⟩

@[simp]
theorem signedIntegral_zero_left (h : S → ℝ) : signedIntegral (0 : SignedMeasure S) h = 0 := by
  simp [signedIntegral, SignedMeasure.toJordanDecomposition_zero]

@[simp]
theorem signedIntegral_zero_right (l : SignedMeasure S) : signedIntegral l 0 = 0 := by
  simp [signedIntegral]

/-- `signedIntegral` is additive in the integrand under Jordan-part integrability. -/
theorem signedIntegral_add (l : SignedMeasure S) {f g : S → ℝ}
    (hf_pos : Integrable f l.toJordanDecomposition.posPart)
    (hf_neg : Integrable f l.toJordanDecomposition.negPart)
    (hg_pos : Integrable g l.toJordanDecomposition.posPart)
    (hg_neg : Integrable g l.toJordanDecomposition.negPart) :
    signedIntegral l (f + g) = signedIntegral l f + signedIntegral l g := by
  simp only [signedIntegral, Pi.add_def, integral_add hf_pos hg_pos, integral_add hf_neg hg_neg]
  ring

/-- `signedIntegral` is subtractive in the integrand under Jordan-part integrability. -/
theorem signedIntegral_sub (l : SignedMeasure S) {f g : S → ℝ}
    (hf_pos : Integrable f l.toJordanDecomposition.posPart)
    (hf_neg : Integrable f l.toJordanDecomposition.negPart)
    (hg_pos : Integrable g l.toJordanDecomposition.posPart)
    (hg_neg : Integrable g l.toJordanDecomposition.negPart) :
    signedIntegral l (f - g) = signedIntegral l f - signedIntegral l g := by
  simp only [signedIntegral, Pi.sub_def, integral_sub hf_pos hg_pos, integral_sub hf_neg hg_neg]
  ring

@[simp]
theorem signedIntegral_smul (l : SignedMeasure S) (c : ℝ) (h : S → ℝ) :
    signedIntegral l (fun x ↦ c * h x) = c * signedIntegral l h := by
  simp only [signedIntegral, integral_const_mul]
  ring

@[simp]
theorem signedIntegral_const (l : SignedMeasure S) (c : ℝ) :
    signedIntegral l (fun _ ↦ c) = c * l Set.univ := by
  simp only [signedIntegral, integral_const, smul_eq_mul,
    l.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  ring

@[simp]
theorem signedIntegral_neg_right (l : SignedMeasure S) (h : S → ℝ) :
    signedIntegral l (-h) = -signedIntegral l h := by
  simp only [signedIntegral, Pi.neg_def, integral_neg]
  ring

@[simp]
theorem signedIntegral_neg_left (l : SignedMeasure S) (h : S → ℝ) :
    signedIntegral (-l) h = -signedIntegral l h := by
  simp only [signedIntegral, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]
  ring

/-- `signedIntegral` of a finite sum of Jordan-integrable functions is the sum of their
integrals. -/
theorem signedIntegral_finset_sum {ι : Type*} (l : SignedMeasure S) (s : Finset ι)
    (f : ι → S → ℝ)
    (h_pos : ∀ i ∈ s, Integrable (f i) l.toJordanDecomposition.posPart)
    (h_neg : ∀ i ∈ s, Integrable (f i) l.toJordanDecomposition.negPart) :
    signedIntegral l (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, signedIntegral l (f i) := by
  simp only [signedIntegral, integral_finsetSum s h_pos, integral_finsetSum s h_neg,
    Finset.sum_sub_distrib]

@[simp]
theorem signedIntegral_indicator (l : SignedMeasure S) {B : Set S} (hB : MeasurableSet B) :
    signedIntegral l (B.indicator (1 : S → ℝ)) = l B := by
  simp only [signedIntegral, integral_indicator_one hB,
    l.apply_eq_posPart_real_sub_negPart_real hB]

/-- For finite measures `μ` and `ν` and a bounded measurable function `h : S → ℝ`, the signed
integral against `μ.toSignedMeasure - ν.toSignedMeasure` equals `∫ h ∂μ - ∫ h ∂ν`. -/
theorem signedIntegral_sub_toSignedMeasure {μ ν : Measure S} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {h : S → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    signedIntegral (μ.toSignedMeasure - ν.toSignedMeasure) h = ∫ x, h x ∂μ - ∫ x, h x ∂ν := by
  set j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have hbal : μ + j.negPart = ν + j.posPart := add_toJordanDecomposition_negPart_eq
  have heq : ∫ x, h x ∂(μ + j.negPart) = ∫ x, h x ∂(ν + j.posPart) := by rw [hbal]
  rw [integral_add_measure (integrable_of_bounded_measurable hm hb)
      (integrable_of_bounded_measurable hm hb),
    integral_add_measure (integrable_of_bounded_measurable hm hb)
      (integrable_of_bounded_measurable hm hb)] at heq
  rw [signedIntegral]
  linarith

/-- Variation bound: if `|h x| ≤ C` for all `x`, then `|signedIntegral l h| ≤ C * |l|(S)`. -/
theorem abs_signedIntegral_le_mul_totalVariation (l : SignedMeasure S) {h : S → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hb : ∀ x, |h x| ≤ C) :
    |signedIntegral l h| ≤ C * l.totalVariation.real Set.univ := by
  set j := l.toJordanDecomposition
  have hpos_le : |∫ x, h x ∂j.posPart| ≤ C * j.posPart.real Set.univ := by
    simpa only [Real.norm_eq_abs, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := j.posPart) (f := h) (C := C)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hneg_le : |∫ x, h x ∂j.negPart| ≤ C * j.negPart.real Set.univ := by
    simpa only [Real.norm_eq_abs, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := j.negPart) (f := h) (C := C)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have htv : l.totalVariation.real Set.univ =
      j.posPart.real Set.univ + j.negPart.real Set.univ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  calc |signedIntegral l h|
      ≤ |∫ x, h x ∂j.posPart| + |∫ x, h x ∂j.negPart| := abs_sub _ _
    _ ≤ C * j.posPart.real Set.univ + C * j.negPart.real Set.univ := add_le_add hpos_le hneg_le
    _ = C * l.totalVariation.real Set.univ := by rw [htv]; ring

/-- Unit variation bound: if `|h x| ≤ 1` for all `x`, then
`|signedIntegral l h| ≤ l.totalVariation.real Set.univ`. -/
theorem abs_signedIntegral_le_totalVariation (l : SignedMeasure S) {h : S → ℝ}
    (hb : ∀ x, |h x| ≤ 1) :
    |signedIntegral l h| ≤ l.totalVariation.real Set.univ := by
  simpa only [one_mul] using abs_signedIntegral_le_mul_totalVariation l zero_le_one hb

/-- Class `H`: measurable functions `h : S → ℝ` taking values in `[-1, 1]`. -/
def IsUnitBounded (h : S → ℝ) : Prop :=
  Measurable h ∧ ∀ x, -1 ≤ h x ∧ h x ≤ 1

theorem isUnitBounded_def (h : S → ℝ) :
    IsUnitBounded h = (Measurable h ∧ ∀ x, -1 ≤ h x ∧ h x ≤ 1) := by rfl

@[simp, grind =]
theorem isUnitBounded_iff {h : S → ℝ} :
    IsUnitBounded h ↔ Measurable h ∧ ∀ x, -1 ≤ h x ∧ h x ≤ 1 := by rfl

/-- Equivalent `abs`-bound characterization of `IsUnitBounded`. -/
theorem isUnitBounded_iff_abs {h : S → ℝ} :
    IsUnitBounded h ↔ Measurable h ∧ ∀ x, |h x| ≤ 1 := by
  simp only [isUnitBounded_iff, abs_le]

/-- Class `H₀`: measurable functions `h : S → ℝ` taking values in `[0, 1]`. -/
def IsUnitNonneg (h : S → ℝ) : Prop :=
  Measurable h ∧ ∀ x, 0 ≤ h x ∧ h x ≤ 1

theorem isUnitNonneg_def (h : S → ℝ) :
    IsUnitNonneg h = (Measurable h ∧ ∀ x, 0 ≤ h x ∧ h x ≤ 1) := by rfl

@[simp, grind =]
theorem isUnitNonneg_iff {h : S → ℝ} :
    IsUnitNonneg h ↔ Measurable h ∧ ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by rfl

/-- Every function in `H₀` belongs to `H`. -/
theorem IsUnitNonneg.isUnitBounded {h : S → ℝ} (hh : IsUnitNonneg h) : IsUnitBounded h :=
  ⟨hh.1, fun x ↦ ⟨by linarith [(hh.2 x).1], (hh.2 x).2⟩⟩

/-- Every function in `H` is integrable against any finite measure. -/
theorem IsUnitBounded.integrable {h : S → ℝ} (hh : IsUnitBounded h) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable h μ :=
  integrable_of_bounded_measurable hh.1 (isUnitBounded_iff_abs.1 hh).2

/-- Every function in `H₀` is integrable against any finite measure. -/
theorem IsUnitNonneg.integrable {h : S → ℝ} (hh : IsUnitNonneg h) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable h μ :=
  hh.isUnitBounded.integrable μ

/-- The zero function belongs to `H₀`. -/
theorem isUnitNonneg_zero : IsUnitNonneg (0 : S → ℝ) :=
  ⟨measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The zero function belongs to `H`. -/
theorem isUnitBounded_zero : IsUnitBounded (0 : S → ℝ) :=
  isUnitNonneg_zero.isUnitBounded

/-- The indicator of a measurable set belongs to `H₀`. -/
theorem isUnitNonneg_indicator {B : Set S} (hB : MeasurableSet B) :
    IsUnitNonneg (B.indicator (1 : S → ℝ)) := by
  refine ⟨measurable_const.indicator hB, fun x ↦ ?_⟩
  by_cases hx : x ∈ B <;> simp [hx]

/-- Class `H` is closed under negation. -/
theorem IsUnitBounded.neg {h : S → ℝ} (hh : IsUnitBounded h) : IsUnitBounded (-h) :=
  ⟨hh.1.neg, fun x ↦ ⟨neg_le_neg (hh.2 x).2, neg_le.mp (hh.2 x).1⟩⟩

/-- Total variation norm of a signed measure defined via the supremum over test functions in `H`:
`‖l‖ = sup_{h ∈ H} |l(h)|`. -/
def signedTVNorm (l : SignedMeasure S) : ℝ :=
  sSup {r : ℝ | ∃ h : S → ℝ, IsUnitBounded h ∧ r = |signedIntegral l h|}

theorem signedTVNorm_def (l : SignedMeasure S) :
    signedTVNorm l = sSup {r : ℝ | ∃ h : S → ℝ, IsUnitBounded h ∧ r = |signedIntegral l h|} := by
  rfl

/-- The test-function total variation norm `signedTVNorm l` equals `l.totalVariation.real Set.univ`.
-/
theorem signedTVNorm_eq_totalVariation (l : SignedMeasure S) :
    signedTVNorm l = l.totalVariation.real Set.univ := by
  set T : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsUnitBounded h ∧ r = |signedIntegral l h|}
  have hT_ne : T.Nonempty := ⟨0, 0, isUnitBounded_zero, by simp⟩
  have hT_bdd : BddAbove T := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact abs_signedIntegral_le_totalVariation l (isUnitBounded_iff_abs.1 hh).2⟩
  apply le_antisymm
  · refine csSup_le hT_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    exact abs_signedIntegral_le_totalVariation l (isUnitBounded_iff_abs.1 hh).2
  · obtain ⟨A, hA, hpos, hneg⟩ := l.toJordanDecomposition.mutuallySingular
    set j := l.toJordanDecomposition
    let h : S → ℝ := Aᶜ.indicator (1 : S → ℝ) - A.indicator (1 : S → ℝ)
    have hh : IsUnitBounded h := ⟨(measurable_const.indicator hA.compl).sub
      (measurable_const.indicator hA), fun x ↦ by by_cases hx : x ∈ A <;> simp [h, hx]⟩
    have hpos_int : ∫ x, h x ∂j.posPart = j.posPart.real Set.univ := by
      have hsub : ∫ x, (Aᶜ.indicator (1 : S → ℝ) x - A.indicator (1 : S → ℝ) x) ∂j.posPart =
          ∫ x, Aᶜ.indicator (1 : S → ℝ) x ∂j.posPart -
            ∫ x, A.indicator (1 : S → ℝ) x ∂j.posPart :=
        integral_sub ((integrable_const (1 : ℝ)).indicator hA.compl)
          ((integrable_const (1 : ℝ)).indicator hA)
      change ∫ x, (Aᶜ.indicator (1 : S → ℝ) x - A.indicator (1 : S → ℝ) x) ∂j.posPart = _
      rw [hsub, integral_indicator_one hA.compl, integral_indicator_one hA]
      have h1 : j.posPart.real A = 0 := by rw [measureReal_def, hpos, ENNReal.toReal_zero]
      linarith [measureReal_add_measureReal_compl (μ := j.posPart) hA]
    have hneg_int : ∫ x, h x ∂j.negPart = -j.negPart.real Set.univ := by
      have hsub : ∫ x, (Aᶜ.indicator (1 : S → ℝ) x - A.indicator (1 : S → ℝ) x) ∂j.negPart =
          ∫ x, Aᶜ.indicator (1 : S → ℝ) x ∂j.negPart -
            ∫ x, A.indicator (1 : S → ℝ) x ∂j.negPart :=
        integral_sub ((integrable_const (1 : ℝ)).indicator hA.compl)
          ((integrable_const (1 : ℝ)).indicator hA)
      change ∫ x, (Aᶜ.indicator (1 : S → ℝ) x - A.indicator (1 : S → ℝ) x) ∂j.negPart = _
      rw [hsub, integral_indicator_one hA.compl, integral_indicator_one hA]
      have h1 : j.negPart.real Aᶜ = 0 := by rw [measureReal_def, hneg, ENNReal.toReal_zero]
      linarith [measureReal_add_measureReal_compl (μ := j.negPart) hA]
    have hval : signedIntegral l h = l.totalVariation.real Set.univ := by
      rw [signedIntegral, hpos_int, hneg_int, SignedMeasure.totalVariation, measureReal_add_apply]
      ring
    exact le_csSup hT_bdd ⟨h, hh, by rw [hval, abs_of_nonneg measureReal_nonneg]⟩

/-- For finite measures `μ` and `ν`, `signedTVNorm (μ.toSignedMeasure - ν.toSignedMeasure)` equals
`MeasureTheory.tvDist μ ν`. -/
theorem signedTVNorm_toSignedMeasure_sub {μ ν : Measure S} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    signedTVNorm (μ.toSignedMeasure - ν.toSignedMeasure) = MeasureTheory.tvDist μ ν := by
  rw [signedTVNorm_eq_totalVariation, measureReal_def, SignedMeasure.totalVariation_eq_variation,
    ← VectorMeasure.etvDist, ← etvDist_eq_etvDist_toSignedMeasure, tvDist]

end SignedIntegral

section MonotoneClasses

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- Class `iH`: monotone measurable functions `h : S → ℝ` taking values in `[-1, 1]`. -/
def IsMonoUnitBounded (h : S → ℝ) : Prop :=
  Monotone h ∧ IsUnitBounded h

theorem isMonoUnitBounded_def (h : S → ℝ) :
    IsMonoUnitBounded h = (Monotone h ∧ IsUnitBounded h) := by rfl

@[simp, grind =]
theorem isMonoUnitBounded_iff {h : S → ℝ} :
    IsMonoUnitBounded h ↔ Monotone h ∧ IsUnitBounded h := by rfl

/-- Class `iH₀`: monotone measurable functions `h : S → ℝ` taking values in `[0, 1]`. -/
def IsMonoUnitNonneg (h : S → ℝ) : Prop :=
  Monotone h ∧ IsUnitNonneg h

theorem isMonoUnitNonneg_def (h : S → ℝ) :
    IsMonoUnitNonneg h = (Monotone h ∧ IsUnitNonneg h) := by rfl

@[simp, grind =]
theorem isMonoUnitNonneg_iff {h : S → ℝ} :
    IsMonoUnitNonneg h ↔ Monotone h ∧ IsUnitNonneg h := by rfl

/-- Every function in `iH₀` belongs to `iH`. -/
theorem IsMonoUnitNonneg.isMonoUnitBounded {h : S → ℝ} (hh : IsMonoUnitNonneg h) :
    IsMonoUnitBounded h :=
  ⟨hh.1, hh.2.isUnitBounded⟩

/-- The zero function belongs to `iH₀`. -/
theorem isMonoUnitNonneg_zero : IsMonoUnitNonneg (0 : S → ℝ) :=
  ⟨monotone_const, isUnitNonneg_zero⟩

/-- The zero function belongs to `iH`. -/
theorem isMonoUnitBounded_zero : IsMonoUnitBounded (0 : S → ℝ) :=
  isMonoUnitNonneg_zero.isMonoUnitBounded

/-- The indicator of a measurable upper set belongs to `iH₀`. -/
theorem isMonoUnitNonneg_indicator {I : Set S} (hI : MeasurableSet I) (hUp : IsUpperSet I) :
    IsMonoUnitNonneg (I.indicator (1 : S → ℝ)) := by
  refine ⟨fun x y hxy ↦ ?_, isUnitNonneg_indicator hI⟩
  by_cases hx : x ∈ I
  · simp [hx, hUp hxy hx]
  · by_cases hy : y ∈ I <;> simp [hx, hy]

end MonotoneClasses

/-! ### Classical Affinity, Event Suprema, and Maximal Coupling -/

section Affinity

variable {S : Type*} [MeasurableSpace S]

/-- The **affinity** between two measures `μ` and `ν` on `S`, defined as the real total mass of
their measure-theoretic infimum `(μ ⊓ ν).real Set.univ`. -/
def affinity (μ ν : Measure S) : ℝ :=
  (μ ⊓ ν).real Set.univ

theorem affinity_def (μ ν : Measure S) : affinity μ ν = (μ ⊓ ν).real Set.univ := by rfl

/-- Affinity is symmetric in its two measure arguments. -/
theorem affinity_comm (μ ν : Measure S) : affinity μ ν = affinity ν μ := by
  simp only [affinity, inf_comm]

@[simp]
theorem affinity_self (μ : Measure S) : affinity μ μ = μ.real Set.univ := by
  simp only [affinity, inf_idem]

/-- Overlap–total-variation identity for finite measures:
`tvDist μ ν = μ.real Set.univ + ν.real Set.univ - 2 * affinity μ ν`. -/
theorem tvDist_eq_add_sub_two_mul_affinity (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν = μ.real Set.univ + ν.real Set.univ - 2 * affinity μ ν := by
  have h := two_mul_inf_real_univ_add_tvDist (μ := μ) (ν := ν)
  rw [affinity]
  linarith

/-- Elementary bounds on affinity (Lemma 2.1(a)):
`0 ≤ affinity μ ν ≤ min (μ.real Set.univ) (ν.real Set.univ)`. -/
theorem affinity_nonneg_and_le_min (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ affinity μ ν ∧ affinity μ ν ≤ min (μ.real Set.univ) (ν.real Set.univ) := by
  refine ⟨measureReal_nonneg, le_min ?_ ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) (Measure.measure_mono_left inf_le_left _)
  · exact ENNReal.toReal_mono (measure_ne_top ν Set.univ) (Measure.measure_mono_left inf_le_right _)

/-- Equality characterization of affinity (Lemma 2.1(b)): for finite measures `μ` and `ν`,
`affinity μ ν = μ.real Set.univ` and `affinity μ ν = ν.real Set.univ` if and only if `μ = ν`. -/
theorem affinity_eq_univ_iff (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (affinity μ ν = μ.real Set.univ ∧ affinity μ ν = ν.real Set.univ) ↔ μ = ν := by
  constructor
  · rintro ⟨h1, h2⟩
    have htv : MeasureTheory.tvDist μ ν = 0 := by
      rw [tvDist_eq_add_sub_two_mul_affinity]
      linarith
    exact tvDist_eq_zero_iff.mp htv
  · rintro rfl
    simp

private lemma smul_inf_eq {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure S) :
    (c • μ) ⊓ (c • ν) = c • (μ ⊓ ν) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hle_l : c • (μ ⊓ ν) ≤ c • μ := Measure.le_iff.2 fun A _ ↦ by
      simpa only [smul_apply, smul_eq_mul] using
        mul_le_mul_right (Measure.measure_mono_left inf_le_left A) c
    have hle_r : c • (μ ⊓ ν) ≤ c • ν := Measure.le_iff.2 fun A _ ↦ by
      simpa only [smul_apply, smul_eq_mul] using
        mul_le_mul_right (Measure.measure_mono_left inf_le_right A) c
    refine le_antisymm ?_ (le_inf hle_l hle_r)
    have hinv : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hc
    have hinv' : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hc
    have h1 : c⁻¹ • ((c • μ) ⊓ (c • ν)) ≤ μ := Measure.le_iff.2 fun A _ ↦ by
      have h := mul_le_mul_right
        (Measure.measure_mono_left (inf_le_left (a := c • μ) (b := c • ν)) A) c⁻¹
      simpa only [smul_apply, smul_eq_mul, ← mul_assoc, hinv', one_mul] using h
    have h2 : c⁻¹ • ((c • μ) ⊓ (c • ν)) ≤ ν := Measure.le_iff.2 fun A _ ↦ by
      have h := mul_le_mul_right
        (Measure.measure_mono_left (inf_le_right (a := c • μ) (b := c • ν)) A) c⁻¹
      simpa only [smul_apply, smul_eq_mul, ← mul_assoc, hinv', one_mul] using h
    refine Measure.le_iff.2 fun A _ ↦ ?_
    have hmul := mul_le_mul_right (Measure.measure_mono_left (le_inf h1 h2) A) c
    simpa only [smul_apply, smul_eq_mul, ← mul_assoc, hinv, one_mul] using hmul

/-- Positive homogeneity of affinity (Lemma 2.1(c)): for `c ≥ 0` and measures `μ, ν`,
`affinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * affinity μ ν`. -/
theorem affinity_smul (μ ν : Measure S) {c : ℝ} (hc : 0 ≤ c) :
    affinity (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * affinity μ ν := by
  rw [affinity, smul_inf_eq ENNReal.ofReal_ne_top, measureReal_def, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, affinity]

/-- First equality of Eq. (4): for probability measures `μ` and `ν`, the supremum of
`μ.real B - ν.real B` over measurable sets equals the supremum of `|μ.real B - ν.real B|`. -/
theorem sSup_measureReal_sub_eq_sSup_abs (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sSup {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = μ.real B - ν.real B} =
      sSup {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = |μ.real B - ν.real B|} := by
  set A₁ : Set ℝ := {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = μ.real B - ν.real B}
  set A₂ : Set ℝ := {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = |μ.real B - ν.real B|}
  have hA₁_ne : A₁.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hA₂_ne : A₂.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hA₁_bdd : BddAbove A₁ := ⟨1, by
    rintro _ ⟨B, _, rfl⟩
    have h1 : μ.real B ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ B)
    linarith [measureReal_nonneg (μ := ν) (s := B)]⟩
  have hA₂_bdd : BddAbove A₂ := ⟨MeasureTheory.tvDist μ ν, by
    rintro _ ⟨B, hB, rfl⟩
    exact abs_measureReal_sub_le_tvDist hB⟩
  apply le_antisymm
  · refine csSup_le hA₁_ne ?_
    rintro _ ⟨B, hB, rfl⟩
    exact (le_abs_self _).trans (le_csSup hA₂_bdd ⟨B, hB, rfl⟩)
  · refine csSup_le hA₂_ne ?_
    rintro _ ⟨B, hB, rfl⟩
    rcases le_total 0 (μ.real B - ν.real B) with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      exact le_csSup hA₁_bdd ⟨B, hB, rfl⟩
    · rw [abs_of_nonpos hnonpos]
      have hcompl : μ.real Bᶜ - ν.real Bᶜ = -(μ.real B - ν.real B) := by
        rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB]; ring
      exact hcompl ▸ le_csSup hA₁_bdd ⟨Bᶜ, hB.compl, rfl⟩

/-- Second equality of Eq. (4): for probability measures `μ` and `ν`,
`sup_{B measurable} |μ(B) - ν(B)| = tvDist μ ν / 2`. -/
theorem sSup_abs_measureReal_sub_eq_tvDist_div_two (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sSup {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = |μ.real B - ν.real B|} =
      MeasureTheory.tvDist μ ν / 2 := by
  rw [← sSup_measureReal_sub_eq_sSup_abs μ ν]
  set A₁ : Set ℝ := {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = μ.real B - ν.real B}
  set j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have hA₁_ne : A₁.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hpos_eq_neg : j.posPart Set.univ = j.negPart Set.univ := by
    have hs := (μ.toSignedMeasure - ν.toSignedMeasure).apply_eq_posPart_real_sub_negPart_real
      MeasurableSet.univ
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ, probReal_univ, probReal_univ,
      sub_self] at hs
    have hreal : j.posPart.real Set.univ = j.negPart.real Set.univ := by linarith
    simpa only [measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top j.posPart _) (measure_ne_top j.negPart _)]
      using hreal
  have htv_eq : MeasureTheory.tvDist μ ν = 2 * j.posPart.real Set.univ := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ, ← hpos_eq_neg, ← two_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  rw [show MeasureTheory.tvDist μ ν / 2 = j.posPart.real Set.univ by linarith]
  apply le_antisymm
  · refine csSup_le hA₁_ne ?_
    rintro _ ⟨B, hB, rfl⟩
    have hs := (μ.toSignedMeasure - ν.toSignedMeasure).apply_eq_posPart_real_sub_negPart_real hB
    rw [Measure.toSignedMeasure_sub_apply hB] at hs
    have hle : j.posPart.real B ≤ j.posPart.real Set.univ := measureReal_mono (subset_univ B)
    linarith [measureReal_nonneg (μ := j.negPart) (s := B)]
  · obtain ⟨H, hH, hpos, hneg⟩ := j.mutuallySingular
    have hA₁_bdd : BddAbove A₁ := ⟨1, by
      rintro _ ⟨B, _, rfl⟩
      have h1 : μ.real B ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ B)
      linarith [measureReal_nonneg (μ := ν) (s := B)]⟩
    have hHc : μ.real Hᶜ - ν.real Hᶜ = j.posPart.real Set.univ := by
      have hs := (μ.toSignedMeasure - ν.toSignedMeasure).apply_eq_posPart_real_sub_negPart_real
        hH.compl
      rw [Measure.toSignedMeasure_sub_apply hH.compl] at hs
      have hneg0 : j.negPart.real Hᶜ = 0 := by rw [measureReal_def, hneg, ENNReal.toReal_zero]
      have hpos0 : j.posPart.real H = 0 := by rw [measureReal_def, hpos, ENNReal.toReal_zero]
      have hsum := measureReal_add_measureReal_compl (μ := j.posPart) hH
      linarith
    exact le_csSup hA₁_bdd ⟨Hᶜ, hH.compl, hHc.symm⟩

/-- Identity Eq. (6): for probability measures `μ` and `ν`,
`tvDist μ ν = 2 * (1 - affinity μ ν)`. -/
theorem tvDist_eq_two_mul_one_sub_affinity (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist μ ν = 2 * (1 - affinity μ ν) := by
  rw [tvDist_eq_add_sub_two_mul_affinity, probReal_univ, probReal_univ]
  ring

/-- First equality of Eq. (5): for probability measures `μ` and `ν`,
`affinity μ ν = 1 - sup_{B measurable} |μ(B) - ν(B)|`. -/
theorem affinity_eq_one_sub_sSup_abs (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    affinity μ ν =
      1 - sSup {r : ℝ | ∃ B : Set S, MeasurableSet B ∧ r = |μ.real B - ν.real B|} := by
  rw [sSup_abs_measureReal_sub_eq_tvDist_div_two, tvDist_eq_two_mul_one_sub_affinity]
  ring

/-- Second equality of Eq. (5): for probability measures `μ` and `ν` on a measurable
space with measurable diagonal, `affinity μ ν` is attained by Dobrushin's maximal coupling and
upper-bounds `π.real (Set.diagonal S)` for every coupling `π` of `μ` and `ν`. -/
theorem affinity_eq_max_coupling_diagonal [MeasurableEq S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (S × S), TauCeti.IsCoupling π μ ν ∧ π.real (Set.diagonal S) = affinity μ ν) ∧
      ∀ π : Measure (S × S), TauCeti.IsCoupling π μ ν → π.real (Set.diagonal S) ≤ affinity μ ν := by
  refine ⟨⟨dobrushinCoupling μ ν, isCoupling_dobrushinCoupling (by simp), ?_⟩, fun π hπ ↦ ?_⟩
  · rw [measureReal_def, dobrushinCoupling_diagonal, ← measureReal_def, affinity]
  · have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    rw [measureReal_def, affinity, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_diagonal_le_inf_univ hπ)

end Affinity

/-! ### Identity-Order Carrier (`EqualityOrder S`) and Specializations -/

section IdentityOrder

/-- Carrier equipping `S` with the identity partial order (`x ≤ y ↔ x = y`) while preserving its
underlying topology and measurable structure. -/
@[ext]
structure EqualityOrder (S : Type*) where
  /-- Underlying element of `S`. -/
  val : S

/-- Canonical equivalence `EqualityOrder S ≃ S`. -/
def EqualityOrder.equiv (S : Type*) : EqualityOrder S ≃ S where
  toFun := EqualityOrder.val
  invFun := EqualityOrder.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp]
theorem EqualityOrder.equiv_apply {S : Type*} (x : EqualityOrder S) :
    EqualityOrder.equiv S x = x.val := by rfl

@[simp]
theorem EqualityOrder.equiv_symm_apply {S : Type*} (x : S) :
    (EqualityOrder.equiv S).symm x = ⟨x⟩ := by rfl

instance {S : Type*} [h : Nonempty S] : Nonempty (EqualityOrder S) := by
  obtain ⟨x⟩ := h; exact ⟨⟨x⟩⟩

instance {S : Type*} [Nontrivial S] : Nontrivial (EqualityOrder S) :=
  (EqualityOrder.equiv S).symm.injective.nontrivial

/-- The identity partial order `x ≤ y ↔ x = y` on `EqualityOrder S`. -/
instance {S : Type*} : PartialOrder (EqualityOrder S) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp]
theorem EqualityOrder.le_iff_eq {S : Type*} {x y : EqualityOrder S} : x ≤ y ↔ x = y := by rfl

/-- Induced topology on `EqualityOrder S` matching `S`. -/
instance {S : Type*} [TopologicalSpace S] : TopologicalSpace (EqualityOrder S) :=
  TopologicalSpace.induced EqualityOrder.val ‹_›

/-- Canonical homeomorphism `EqualityOrder S ≃ₜ S`. -/
def EqualityOrder.homeomorph (S : Type*) [TopologicalSpace S] : EqualityOrder S ≃ₜ S where
  toEquiv := EqualityOrder.equiv S
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem EqualityOrder.coe_homeomorph (S : Type*) [TopologicalSpace S] :
    (EqualityOrder.homeomorph S : EqualityOrder S → S) = EqualityOrder.val := by rfl

@[simp]
theorem EqualityOrder.coe_homeomorph_symm (S : Type*) [TopologicalSpace S] :
    ((EqualityOrder.homeomorph S).symm : S → EqualityOrder S) = EqualityOrder.mk := by rfl

instance {S : Type*} [TopologicalSpace S] [T2Space S] : T2Space (EqualityOrder S) :=
  (EqualityOrder.homeomorph S).symm.t2Space

instance {S : Type*} [TopologicalSpace S] [PolishSpace S] : PolishSpace (EqualityOrder S) :=
  (EqualityOrder.homeomorph S).isClosedEmbedding.polishSpace

instance {S : Type*} [TopologicalSpace S] [T2Space S] :
    OrderClosedTopology (EqualityOrder S) where
  isClosed_le' := by
    simpa only [EqualityOrder.le_iff_eq] using isClosed_eq continuous_fst continuous_snd

/-- Induced measurable space on `EqualityOrder S` matching `S`. -/
instance {S : Type*} [MeasurableSpace S] : MeasurableSpace (EqualityOrder S) :=
  MeasurableSpace.comap EqualityOrder.val ‹_›

/-- Canonical measurable equivalence `EqualityOrder S ≃ᵐ S`. -/
def EqualityOrder.measurableEquiv (S : Type*) [MeasurableSpace S] : EqualityOrder S ≃ᵐ S where
  toEquiv := EqualityOrder.equiv S
  measurable_toFun := fun s hs ↦ ⟨s, hs, rfl⟩
  measurable_invFun := fun _ ⟨_, ht, hst⟩ ↦ hst ▸ ht

@[simp]
theorem EqualityOrder.coe_measurableEquiv (S : Type*) [MeasurableSpace S] :
    (EqualityOrder.measurableEquiv S : EqualityOrder S → S) = EqualityOrder.val := by rfl

@[simp]
theorem EqualityOrder.coe_measurableEquiv_symm (S : Type*) [MeasurableSpace S] :
    ((EqualityOrder.measurableEquiv S).symm : S → EqualityOrder S) = EqualityOrder.mk := by rfl

instance {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] :
    BorelSpace (EqualityOrder S) where
  measurable_eq := by
    change MeasurableSpace.comap EqualityOrder.val ‹MeasurableSpace S› = borel (EqualityOrder S)
    rw [BorelSpace.measurable_eq (α := S), ← borel_comap]

variable {S : Type*} [Preorder S]

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), every subset `I : Set S` is an upper set. -/
theorem isUpperSet_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y) (I : Set S) :
    IsUpperSet I := fun x y hxy hx ↦ (h_id x y).1 hxy ▸ hx

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), every function `h : S → ℝ` is monotone. -/
theorem monotone_of_le_iff_eq (h_id : ∀ x y : S, x ≤ y ↔ x = y) (h : S → ℝ) :
    Monotone h := fun x y hxy ↦ by rw [(h_id x y).1 hxy]

/-- Under the identity order (`∀ x y, x ≤ y ↔ x = y`), a finite measure `μ` and a measure `ν`
satisfy `IsStochasticallyDominated μ ν` if and only if `μ = ν`. -/
theorem isStochasticallyDominated_iff_eq_of_le_iff_eq [MeasurableSpace S]
    (h_id : ∀ x y : S, x ≤ y ↔ x = y) {μ ν : Measure S} [IsFiniteMeasure μ] :
    IsStochasticallyDominated μ ν ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsStochasticallyDominated.refl μ⟩
  ext B hB
  apply le_antisymm
  · exact h.measure_upperSet_le hB (isUpperSet_of_le_iff_eq h_id B)
  · have hlow : IsLowerSet B := fun x y hxy hy ↦ (h_id y x).1 hxy ▸ hy
    exact h.measure_lowerSet_le hB hlow

end IdentityOrder

end Papers.arxiv_2410_00472
