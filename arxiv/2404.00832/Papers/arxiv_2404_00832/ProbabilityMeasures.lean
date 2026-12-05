module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v1), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Papers.arxiv_2404_00832.FaceGenerated
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith

/-!
# Faces of Spaces of Probability Measures

This module formalizes Section 9 (`\label{sec:example-prob-measures}`) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2404.00832».probToSignedMeasure` and `Papers.«arxiv-2404.00832».probSpace`:
  embedding of `MeasureTheory.ProbabilityMeasure Ω` as a convex subset of `SignedMeasure Ω`.
- `Papers.«arxiv-2404.00832».isConvexFace_absolutelyContinuous`: for every `μ`, the image of
  `{ν | ν ≪ μ}` is a convex face of `probSpace Ω`.
- `Papers.«arxiv-2404.00832».mem_faceGen_probSpace_tfae` (Theorem `\label{thm:faces-propm}`):
  characterization of membership in `faceGen (probSpace Ω) (probToSignedMeasure μ)` via a
  uniform domination bound `ν(A) ≤ c · μ(A)` and via `ν ≪ μ` with `μ`-a.e. bounded
  Radon–Nikodym derivative `dν/dμ ≤ c`.
- `Papers.«arxiv-2404.00832».mem_rai_faceGen_probSpace_tfae` (Corollary (Dubins),
  `\label{cor:ri-faces-propm}`): characterization of membership in
  `rai (faceGen (probSpace Ω) (probToSignedMeasure μ))` via two-sided domination
  `μ(A)/c ≤ ν(A) ≤ c · μ(A)`, mutual absolute continuity with bounded Radon–Nikodym
  derivatives, and `ν ≪ μ` with `1/c ≤ dν/dμ ≤ c` `μ`-a.s.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_00832

section ProbabilityMeasures

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Convex embedding of probability measures into signed measures -/

/-- Embed a probability measure on `Ω` into the real vector space `SignedMeasure Ω`. -/
@[expose] def probToSignedMeasure (μ : ProbabilityMeasure Ω) : SignedMeasure Ω :=
  (μ : Measure Ω).toSignedMeasure

theorem probToSignedMeasure_def (μ : ProbabilityMeasure Ω) :
    probToSignedMeasure μ = (μ : Measure Ω).toSignedMeasure := rfl

@[simp]
theorem probToSignedMeasure_apply (μ : ProbabilityMeasure Ω) {A : Set Ω}
    (hA : MeasurableSet A) : probToSignedMeasure μ A = (μ : Measure Ω).real A :=
  Measure.toSignedMeasure_apply_measurable hA

/-- `probToSignedMeasure` is injective. -/
theorem probToSignedMeasure_injective :
    Function.Injective (probToSignedMeasure (Ω := Ω)) := by
  intro μ ν h
  exact ProbabilityMeasure.toMeasure_injective
    (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp h)

/-- A convex combination of two probability measures is a probability measure. -/
theorem isProbabilityMeasure_convexCombo (μ ν : ProbabilityMeasure Ω) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (a.toNNReal • (μ : Measure Ω) + b.toNNReal • (ν : Measure Ω)) where
  measure_univ := by
    simp only [_root_.add_apply, _root_.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
      mul_one]
    rw [← ENNReal.coe_add, ← Real.toNNReal_add ha hb, hab, Real.toNNReal_one, ENNReal.coe_one]

/-- Convex combinations of probability measures in `SignedMeasure Ω` correspond to convex
combinations of the underlying measures. -/
theorem probToSignedMeasure_convexCombo (μ ν : ProbabilityMeasure Ω) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • probToSignedMeasure μ + b • probToSignedMeasure ν =
      probToSignedMeasure
        (⟨a.toNNReal • (μ : Measure Ω) + b.toNNReal • (ν : Measure Ω),
          isProbabilityMeasure_convexCombo μ ν ha hb hab⟩ : ProbabilityMeasure Ω) := by
  ext A hA
  let η : ProbabilityMeasure Ω :=
    ⟨a.toNNReal • (μ : Measure Ω) + b.toNNReal • (ν : Measure Ω),
      isProbabilityMeasure_convexCombo μ ν ha hb hab⟩
  change (a • probToSignedMeasure μ + b • probToSignedMeasure ν) A = probToSignedMeasure η A
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, probToSignedMeasure_apply μ hA,
    probToSignedMeasure_apply ν hA, probToSignedMeasure_apply η hA]
  have hfin1 : (a.toNNReal • (μ : Measure Ω)) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ A)
  have hfin2 : (b.toNNReal • (ν : Measure Ω)) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ A)
  simp only [η, ProbabilityMeasure.coe_mk, measureReal_def, _root_.add_apply,
    ENNReal.toReal_add hfin1 hfin2]
  simp only [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

end ProbabilityMeasures

section ProbSpace

variable (Ω : Type*) [MeasurableSpace Ω]

/-- The set `probSpace Ω` of probability measures on `Ω` embedded in `SignedMeasure Ω`. -/
@[expose] def probSpace : Set (SignedMeasure Ω) :=
  Set.range probToSignedMeasure

theorem probSpace_def :
    probSpace Ω = Set.range probToSignedMeasure := rfl

/-- The set `probSpace Ω` of probability measures on `Ω` is convex in `SignedMeasure Ω`. -/
theorem convex_probSpace : Convex ℝ (probSpace Ω) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  exact ⟨_, (probToSignedMeasure_convexCombo μ ν ha hb hab).symm⟩

end ProbSpace

section ProbabilityMeasures

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem mem_probSpace {s : SignedMeasure Ω} :
    s ∈ probSpace Ω ↔ ∃ μ : ProbabilityMeasure Ω, probToSignedMeasure μ = s := Iff.rfl

theorem probToSignedMeasure_mem_probSpace (μ : ProbabilityMeasure Ω) :
    probToSignedMeasure μ ∈ probSpace Ω :=
  ⟨μ, rfl⟩

/-! ### Faces of absolutely continuous probability measures -/

/-- For every probability measure `μ`, the set of probability measures absolutely continuous
with respect to `μ` forms a convex face of `probSpace Ω`. -/
theorem isConvexFace_absolutelyContinuous (μ : ProbabilityMeasure Ω) :
    Set.IsConvexFace (probSpace Ω)
      (probToSignedMeasure '' {ν : ProbabilityMeasure Ω | (ν : Measure Ω) ≪ (μ : Measure Ω)}) := by
  refine Set.isConvexFace_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
    refine ⟨⟨a.toNNReal • (ν₁ : Measure Ω) + b.toNNReal • (ν₂ : Measure Ω),
      isProbabilityMeasure_convexCombo ν₁ ν₂ ha hb hab⟩, ?_,
      (probToSignedMeasure_convexCombo ν₁ ν₂ ha hb hab).symm⟩
    intro A hμA
    simp only [ProbabilityMeasure.coe_mk, _root_.add_apply, _root_.smul_apply, hν₁ hμA, hν₂ hμA,
      smul_zero, add_zero]
  · refine ⟨Set.image_subset_range _ _, ?_⟩
    rintro _ ⟨ν₁, rfl⟩ _ ⟨ν₂, rfl⟩ _ ⟨ν, hνμ, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hmeas : (ν : Measure Ω) =
        a.toNNReal • (ν₁ : Measure Ω) + b.toNNReal • (ν₂ : Measure Ω) := by
      have h' := probToSignedMeasure_convexCombo ν₁ ν₂ ha.le hb.le hab
      rw [hcomb] at h'
      exact congrArg Subtype.val (probToSignedMeasure_injective h')
    refine ⟨ν₁, fun A hμA ↦ ?_, rfl⟩
    have hνA : (ν : Measure Ω) A = 0 := hνμ hμA
    rw [hmeas, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul, add_eq_zero, mul_eq_zero, mul_eq_zero] at hνA
    have ha0 : (a.toNNReal : ℝ≥0∞) ≠ 0 := by
      simp [Real.toNNReal_eq_zero, not_le.mpr ha]
    exact hνA.1.resolve_left ha0

/-! ### Face generated by a probability measure -/

private lemma absolutelyContinuous_of_forall_measureReal_le {μ ν : ProbabilityMeasure Ω}
    {c : ℝ}
    (hle : ∀ A : Set Ω, MeasurableSet A → (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A) :
    (ν : Measure Ω) ≪ (μ : Measure Ω) := by
  intro s hμs
  set A := toMeasurable (μ : Measure Ω) s
  have hA : MeasurableSet A := measurableSet_toMeasurable _ s
  have hμA : (μ : Measure Ω) A = 0 := by rwa [measure_toMeasurable]
  have hμA_real : (μ : Measure Ω).real A = 0 := by simp [measureReal_def, hμA]
  have hνA_real : (ν : Measure Ω).real A ≤ 0 := by
    simpa [hμA_real] using hle A hA
  have hνA : (ν : Measure Ω) A = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ A)).mp (le_antisymm hνA_real measureReal_nonneg)
  exact measure_mono_null (subset_toMeasurable _ s) hνA

private lemma ae_rnDeriv_toReal_le_of_forall_measureReal_le {μ ν : ProbabilityMeasure Ω}
    {c : ℝ} (hc0 : 0 ≤ c)
    (hle : ∀ A : Set Ω, MeasurableSet A → (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A) :
    ∀ᵐ ω ∂(μ : Measure Ω), ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c := by
  have hνμ : (ν : Measure Ω) ≪ (μ : Measure Ω) :=
    absolutelyContinuous_of_forall_measureReal_le hle
  have hae_ennreal :
      (ν : Measure Ω).rnDeriv (μ : Measure Ω) ≤ᵐ[(μ : Measure Ω)] fun _ ↦ ENNReal.ofReal c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) fun A hA _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv' hνμ hA, setLIntegral_const]
    have hfin1 : (ν : Measure Ω) A ≠ ⊤ := measure_ne_top _ A
    have hfin2 : ENNReal.ofReal c * (μ : Measure Ω) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
    rw [← ENNReal.toReal_le_toReal hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
    exact hle A hA
  filter_upwards [hae_ennreal] with ω hω
  calc
    ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal
      ≤ (ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
    _ = c := ENNReal.toReal_ofReal hc0

/-- **Theorem (`\label{thm:faces-propm}`)**: for two probability measures `μ, ν` on `Ω`,
membership of `ν` in the face generated by `μ` is equivalent to uniform domination `ν ≤ c · μ`
on measurable sets and to `ν ≪ μ` with `μ`-a.e. bounded Radon–Nikodym derivative `dν/dμ ≤ c`. -/
theorem mem_faceGen_probSpace_tfae (μ ν : ProbabilityMeasure Ω) :
    List.TFAE [
      probToSignedMeasure ν ∈ faceGen (probSpace Ω) (probToSignedMeasure μ),
      ∃ c : ℝ, 1 ≤ c ∧ ∀ A : Set Ω, MeasurableSet A →
        (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A,
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ ∃ c : ℝ, 1 ≤ c ∧
        ∀ᵐ ω ∂(μ : Measure Ω), ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c
    ] := by
  tfae_have 1 → 2 := by
    intro hmem
    rw [faceGen_eq_radialSet (convex_probSpace Ω) (probToSignedMeasure_mem_probSpace μ),
      mem_radialSet] at hmem
    obtain ⟨_, ε, hε, η, hη⟩ := hmem
    refine ⟨(1 + ε) / ε, ?_, fun A hA ↦ ?_⟩
    · rw [le_div_iff₀ hε]
      linarith
    · have hA_eq := congrArg (fun s : SignedMeasure Ω ↦ s A) hη
      simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
        probToSignedMeasure_apply _ hA, smul_eq_mul] at hA_eq
      have hηA : 0 ≤ (η : Measure Ω).real A := measureReal_nonneg
      rw [hA_eq] at hηA
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
  tfae_have 2 → 1 := by
    rintro ⟨c, hc1, hle⟩
    have hcpos : 0 < c := by linarith
    set ε : ℝ := 1 / c
    have hε : 0 < ε := div_pos zero_lt_one hcpos
    rw [faceGen_eq_radialSet (convex_probSpace Ω) (probToSignedMeasure_mem_probSpace μ),
      mem_radialSet]
    refine ⟨probToSignedMeasure_mem_probSpace ν, ε, hε, ?_⟩
    let s : SignedMeasure Ω :=
      probToSignedMeasure μ + ε • (probToSignedMeasure μ - probToSignedMeasure ν)
    have hs_nonneg : 0 ≤[Set.univ] s := by
      rw [VectorMeasure.le_restrict_univ_iff_le]
      intro A hA
      simp only [s, _root_.zero_apply, _root_.add_apply, _root_.smul_apply,
        _root_.sub_apply, probToSignedMeasure_apply _ hA, smul_eq_mul]
      have hε_mul : ε * (ν : Measure Ω).real A ≤ (μ : Measure Ω).real A := by
        calc
          ε * (ν : Measure Ω).real A ≤ ε * (c * (μ : Measure Ω).real A) :=
            mul_le_mul_of_nonneg_left (hle A hA) hε.le
          _ = (ε * c) * (μ : Measure Ω).real A := by ring
          _ = (μ : Measure Ω).real A := by
            simp only [ε, one_div, inv_mul_cancel₀ hcpos.ne', one_mul]
      have hμA : 0 ≤ (μ : Measure Ω).real A := measureReal_nonneg
      nlinarith
    let m : Measure Ω := s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hs_nonneg
    have hm_univ : m Set.univ = 1 := by
      rw [SignedMeasure.toMeasureOfZeroLE_apply s hs_nonneg MeasurableSet.univ MeasurableSet.univ,
        ENNReal.coe_eq_one]
      ext
      simp only [Set.inter_univ, NNReal.coe_mk, NNReal.coe_one, s, _root_.add_apply,
        _root_.smul_apply, _root_.sub_apply, probToSignedMeasure_apply _ MeasurableSet.univ,
        measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
      ring
    have hm_prob : IsProbabilityMeasure m := ⟨hm_univ⟩
    refine ⟨⟨m, hm_prob⟩, ?_⟩
    change m.toSignedMeasure = s
    exact s.toMeasureOfZeroLE_toSignedMeasure hs_nonneg
  tfae_have 2 → 3 := by
    rintro ⟨c, hc1, hle⟩
    exact ⟨absolutelyContinuous_of_forall_measureReal_le hle, c, hc1,
      ae_rnDeriv_toReal_le_of_forall_measureReal_le (by linarith) hle⟩
  tfae_have 3 → 2 := by
    rintro ⟨hνμ, c, hc1, hae⟩
    refine ⟨c, hc1, fun A hA ↦ ?_⟩
    rw [← Measure.setIntegral_toReal_rnDeriv hνμ A]
    have hint1 : IntegrableOn (fun ω ↦ ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal)
        A (μ : Measure Ω) := Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ A)
    have hint2 : IntegrableOn (fun _ : Ω ↦ c) A (μ : Measure Ω) := integrableOn_const
    have hmono := setIntegral_mono_ae hint1 hint2 hae
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  tfae_finish

/-- Equivalence between `ν ∈ faceGen (probSpace Ω) μ` and uniform domination `ν(A) ≤ c · μ(A)`. -/
theorem mem_faceGen_probSpace_iff_exists_le_mul (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ faceGen (probSpace Ω) (probToSignedMeasure μ) ↔
      ∃ c : ℝ, 1 ≤ c ∧ ∀ A : Set Ω, MeasurableSet A →
        (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A :=
  (mem_faceGen_probSpace_tfae μ ν).out 1 2

/-- Equivalence between `ν ∈ faceGen (probSpace Ω) μ` and `ν ≪ μ` with `μ`-a.e. bounded
Radon–Nikodym derivative. -/
theorem mem_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ faceGen (probSpace Ω) (probToSignedMeasure μ) ↔
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ ∃ c : ℝ, 1 ≤ c ∧
        ∀ᵐ ω ∂(μ : Measure Ω), ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c :=
  (mem_faceGen_probSpace_tfae μ ν).out 1 3

/-- Equivalence between uniform domination `ν(A) ≤ c · μ(A)` and `ν ≪ μ` with `μ`-a.e.
bounded Radon–Nikodym derivative. -/
theorem exists_le_mul_iff_absolutelyContinuous_rnDeriv (μ ν : ProbabilityMeasure Ω) :
    (∃ c : ℝ, 1 ≤ c ∧ ∀ A : Set Ω, MeasurableSet A →
      (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A) ↔
    ((ν : Measure Ω) ≪ (μ : Measure Ω) ∧ ∃ c : ℝ, 1 ≤ c ∧
      ∀ᵐ ω ∂(μ : Measure Ω), ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c) :=
  (mem_faceGen_probSpace_tfae μ ν).out 2 3

/-! ### Relative algebraic interior of the face generated by a probability measure -/

/-- A probability measure `ν` belongs to `rai (faceGen (probSpace Ω) μ)` if and only if
`ν ∈ faceGen (probSpace Ω) μ` and `μ ∈ faceGen (probSpace Ω) ν`. -/
theorem mem_rai_faceGen_probSpace_iff_mem_and_mem (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ rai (faceGen (probSpace Ω) (probToSignedMeasure μ)) ↔
      probToSignedMeasure ν ∈ faceGen (probSpace Ω) (probToSignedMeasure μ) ∧
      probToSignedMeasure μ ∈ faceGen (probSpace Ω) (probToSignedMeasure ν) := by
  have hK := convex_probSpace Ω
  have hμ := probToSignedMeasure_mem_probSpace μ
  have hν := probToSignedMeasure_mem_probSpace ν
  constructor
  · intro hrai
    have hyF : probToSignedMeasure ν ∈ faceGen (probSpace Ω) (probToSignedMeasure μ) :=
      rai_subset _ hrai
    have hint : IsInternalPoint (faceGen (probSpace Ω) (probToSignedMeasure μ))
        (probToSignedMeasure ν) :=
      (isInternalPoint_iff_mem_rai (convex_faceGen hK hμ) hyF).mpr hrai
    obtain ⟨ε, hε, hzF⟩ :=
      (isInternalPoint_iff_forall.mp hint).2 (probToSignedMeasure μ) (mem_faceGen_self _ _)
    refine ⟨hyF, ?_⟩
    rw [faceGen_eq_radialSet hK hν, mem_radialSet]
    exact ⟨hμ, ε, hε, faceGen_subset hK hμ hzF⟩
  · rintro ⟨hνμ, hμν⟩
    have hsub1 : faceGen (probSpace Ω) (probToSignedMeasure ν) ⊆
        faceGen (probSpace Ω) (probToSignedMeasure μ) :=
      faceGen_subset_of_mem (isConvexFace_faceGen hK hμ) hνμ
    have hsub2 : faceGen (probSpace Ω) (probToSignedMeasure μ) ⊆
        faceGen (probSpace Ω) (probToSignedMeasure ν) :=
      faceGen_subset_of_mem (isConvexFace_faceGen hK hν) hμν
    rw [← Subset.antisymm hsub1 hsub2]
    exact mem_rai_faceGen hK hν

/-- **Corollary (Dubins, `\label{cor:ri-faces-propm}`)**: four-way characterization of
membership of a probability measure `ν` in `rai (faceGen (probSpace Ω) μ)`. -/
theorem mem_rai_faceGen_probSpace_tfae (μ ν : ProbabilityMeasure Ω) :
    List.TFAE [
      probToSignedMeasure ν ∈ rai (faceGen (probSpace Ω) (probToSignedMeasure μ)),
      ∃ c : ℝ, 1 ≤ c ∧ ∀ A : Set Ω, MeasurableSet A →
        (μ : Measure Ω).real A / c ≤ (ν : Measure Ω).real A ∧
        (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A,
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ (μ : Measure Ω) ≪ (ν : Measure Ω) ∧
        (∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ᵐ ω ∂(μ : Measure Ω),
          ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c₁) ∧
        (∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ᵐ ω ∂(ν : Measure Ω),
          ((μ : Measure Ω).rnDeriv (ν : Measure Ω) ω).toReal ≤ c₂),
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ ∃ c : ℝ, 1 ≤ c ∧
        ∀ᵐ ω ∂(μ : Measure Ω),
          1 / c ≤ ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ∧
          ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c
    ] := by
  tfae_have 1 → 2 := by
    intro hrai
    obtain ⟨hνμ, hμν⟩ := (mem_rai_faceGen_probSpace_iff_mem_and_mem μ ν).mp hrai
    obtain ⟨c₁, hc₁, hle₁⟩ := (mem_faceGen_probSpace_iff_exists_le_mul μ ν).mp hνμ
    obtain ⟨c₂, hc₂, hle₂⟩ := (mem_faceGen_probSpace_iff_exists_le_mul ν μ).mp hμν
    refine ⟨max c₁ c₂, le_max_of_le_left hc₁, fun A hA ↦ ⟨?_, ?_⟩⟩
    · have hcpos : 0 < max c₁ c₂ := by linarith [le_max_left c₁ c₂]
      rw [div_le_iff₀ hcpos]
      calc
        (μ : Measure Ω).real A ≤ c₂ * (ν : Measure Ω).real A := hle₂ A hA
        _ ≤ max c₁ c₂ * (ν : Measure Ω).real A :=
          mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) measureReal_nonneg
        _ = (ν : Measure Ω).real A * max c₁ c₂ := mul_comm _ _
    · calc
        (ν : Measure Ω).real A ≤ c₁ * (μ : Measure Ω).real A := hle₁ A hA
        _ ≤ max c₁ c₂ * (μ : Measure Ω).real A :=
          mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) measureReal_nonneg
  tfae_have 2 → 3 := by
    rintro ⟨c, hc1, hbounds⟩
    have hcpos : 0 < c := by linarith
    have h1 : ∀ A : Set Ω, MeasurableSet A →
        (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A := fun A hA ↦ (hbounds A hA).2
    have h2 : ∀ A : Set Ω, MeasurableSet A →
        (μ : Measure Ω).real A ≤ c * (ν : Measure Ω).real A := by
      intro A hA
      have hdiv := (div_le_iff₀ hcpos).mp (hbounds A hA).1
      linarith [mul_comm ((ν : Measure Ω).real A) c]
    obtain ⟨hνμ, hbd₁⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv μ ν).mp ⟨c, hc1, h1⟩
    obtain ⟨hμν, hbd₂⟩ := (exists_le_mul_iff_absolutelyContinuous_rnDeriv ν μ).mp ⟨c, hc1, h2⟩
    exact ⟨hνμ, hμν, hbd₁, hbd₂⟩
  tfae_have 3 → 4 := by
    rintro ⟨hνμ, hμν, ⟨c₁, hc₁, hae₁⟩, ⟨c₂, hc₂, hae₂⟩⟩
    refine ⟨hνμ, max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
    have hc₂pos : 0 < c₂ := by linarith
    filter_upwards [hae₁, hμν.ae_le hae₂, hμν.ae_eq (Measure.inv_rnDeriv hνμ),
      hμν.ae_le (Measure.rnDeriv_pos hνμ),
      Measure.rnDeriv_lt_top (ν : Measure Ω) (μ : Measure Ω)] with ω h1 h2 hinv hpos htop
    refine ⟨?_, h1.trans (le_max_left c₁ c₂)⟩
    have hinv_real : (((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal)⁻¹ ≤ c₂ := by
      rw [← ENNReal.toReal_inv, ← Pi.inv_apply, hinv]
      exact h2
    have hpos_real : 0 < ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal :=
      ENNReal.toReal_pos hpos.ne' htop.ne
    have hle_c₂ : 1 / c₂ ≤ ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal := by
      rw [one_div, inv_le_comm₀ hc₂pos hpos_real]
      exact hinv_real
    exact (one_div_le_one_div_of_le hc₂pos (le_max_right c₁ c₂)).trans hle_c₂
  tfae_have 4 → 1 := by
    rintro ⟨hνμ, c, hc1, hae⟩
    have hcpos : 0 < c := by linarith
    rw [mem_rai_faceGen_probSpace_iff_mem_and_mem]
    refine ⟨(mem_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv μ ν).mpr
      ⟨hνμ, c, hc1, hae.mono fun _ h ↦ h.2⟩, ?_⟩
    refine (mem_faceGen_probSpace_iff_exists_le_mul ν μ).mpr ⟨c, hc1, fun A hA ↦ ?_⟩
    rw [← Measure.setIntegral_toReal_rnDeriv hνμ A]
    have hint1 : IntegrableOn (fun _ : Ω ↦ (1 / c : ℝ)) A (μ : Measure Ω) := integrableOn_const
    have hint2 : IntegrableOn (fun ω ↦ ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal)
        A (μ : Measure Ω) := Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ A)
    have hmono := setIntegral_mono_ae hint1 hint2 (hae.mono fun _ h ↦ h.1)
    simp only [setIntegral_const, smul_eq_mul, mul_comm ((μ : Measure Ω).real A)] at hmono
    have hmul : 1 ≤ c * (1 / c) := by
      rw [mul_one_div_cancel hcpos.ne']
    calc
      (μ : Measure Ω).real A
        = 1 * (μ : Measure Ω).real A := (one_mul _).symm
      _ ≤ (c * (1 / c)) * (μ : Measure Ω).real A :=
          mul_le_mul_of_nonneg_right hmul measureReal_nonneg
      _ = c * ((1 / c) * (μ : Measure Ω).real A) := by ring
      _ ≤ c * ∫ ω in A, ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ∂(μ : Measure Ω) :=
          mul_le_mul_of_nonneg_left hmono hcpos.le
  tfae_finish

/-- Equivalence between `ν ∈ rai (faceGen (probSpace Ω) μ)` and two-sided domination
`μ(A)/c ≤ ν(A) ≤ c · μ(A)` on measurable sets. -/
theorem mem_rai_faceGen_probSpace_iff_exists_div_le_and_le_mul (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ rai (faceGen (probSpace Ω) (probToSignedMeasure μ)) ↔
      ∃ c : ℝ, 1 ≤ c ∧ ∀ A : Set Ω, MeasurableSet A →
        (μ : Measure Ω).real A / c ≤ (ν : Measure Ω).real A ∧
        (ν : Measure Ω).real A ≤ c * (μ : Measure Ω).real A :=
  (mem_rai_faceGen_probSpace_tfae μ ν).out 1 2

/-- Equivalence between `ν ∈ rai (faceGen (probSpace Ω) μ)` and mutual absolute continuity
`ν ≪ μ` and `μ ≪ ν` with almost-everywhere bounded Radon–Nikodym derivatives. -/
theorem mem_rai_faceGen_probSpace_iff_equiv_rnDeriv (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ rai (faceGen (probSpace Ω) (probToSignedMeasure μ)) ↔
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ (μ : Measure Ω) ≪ (ν : Measure Ω) ∧
        (∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ᵐ ω ∂(μ : Measure Ω),
          ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c₁) ∧
        (∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ᵐ ω ∂(ν : Measure Ω),
          ((μ : Measure Ω).rnDeriv (ν : Measure Ω) ω).toReal ≤ c₂) :=
  (mem_rai_faceGen_probSpace_tfae μ ν).out 1 3

/-- Equivalence between `ν ∈ rai (faceGen (probSpace Ω) μ)` and `ν ≪ μ` with `μ`-a.e.
two-sided bounds `1/c ≤ dν/dμ ≤ c`. -/
theorem mem_rai_faceGen_probSpace_iff_absolutelyContinuous_rnDeriv_between
    (μ ν : ProbabilityMeasure Ω) :
    probToSignedMeasure ν ∈ rai (faceGen (probSpace Ω) (probToSignedMeasure μ)) ↔
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ ∃ c : ℝ, 1 ≤ c ∧
        ∀ᵐ ω ∂(μ : Measure Ω),
          1 / c ≤ ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ∧
          ((ν : Measure Ω).rnDeriv (μ : Measure Ω) ω).toReal ≤ c :=
  (mem_rai_faceGen_probSpace_tfae μ ν).out 1 4

end ProbabilityMeasures

end Papers.arxiv_2404_00832
