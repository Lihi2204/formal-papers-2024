module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v2),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2407_11846.Classical

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Intended-Domain Witnesses for Commutative Polymorphisms (`arXiv:2407.11846v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of concrete
continuous and discrete standard Borel polymorphism witnesses for Section 2 of Palle E. T.
Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in Non-Commutative
Probability"* (`arXiv:2407.11846v2`, `qpoly.tex`).

## Main declarations

- `Papers.arxiv_2407_11846.isClassicalPolymorphism_dirac`: every Dirac point-mass measure
  `Measure.dirac (x₁, x₂)` has pure Dirac marginals `Measure.dirac x₁` and `Measure.dirac x₂`.
- `Papers.arxiv_2407_11846.lebesgueUnitInterval`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism`,
  `Papers.arxiv_2407_11846.isClassicalPolymorphism_diagLebesgue`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism_compProd`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism_condKernel_ae`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism_prod_set`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism_real_prod_set`,
  `Papers.arxiv_2407_11846.diagLebesguePolymorphism_rectangle_example`:
  continuous standard Borel witness on `ℝ`.
- `Papers.arxiv_2407_11846.boolCouplingMeasure`,
  `Papers.arxiv_2407_11846.boolCouplingFst`,
  `Papers.arxiv_2407_11846.boolCouplingSnd`,
  `Papers.arxiv_2407_11846.boolForwardKernel`,
  `Papers.arxiv_2407_11846.boolBackwardKernel`,
  `Papers.arxiv_2407_11846.isClassicalPolymorphism_boolCoupling`,
  `Papers.arxiv_2407_11846.boolCoupling_marginals_ne`,
  `Papers.arxiv_2407_11846.boolCouplingMeasure_swap_ne`,
  `Papers.arxiv_2407_11846.boolCouplingMeasure_ne_prod`,
  `Papers.arxiv_2407_11846.not_exists_deterministic_forwardCondKernel_boolCoupling`,
  `Papers.arxiv_2407_11846.not_exists_deterministic_backwardCondKernel_boolCoupling`:
  non-deterministic asymmetric discrete coupling on `Bool × Bool`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:2}`, lines 193–249) of
`qpoly.tex` (`arXiv:2407.11846v2`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2407_11846

/-! ### Dirac point-mass classical polymorphisms -/

/-- A joint Dirac point-mass measure `Measure.dirac (x₁, x₂)` is a classical polymorphism whose
marginals are the pure Dirac point-mass measures `Measure.dirac x₁` and `Measure.dirac x₂`. -/
theorem isClassicalPolymorphism_dirac {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (x₁ : X₁) (x₂ : X₂) :
    IsClassicalPolymorphism (Measure.dirac (x₁, x₂)) (Measure.dirac x₁) (Measure.dirac x₂) := by
  rw [isClassicalPolymorphism_iff]
  simp [Measure.fst, Measure.snd, measurable_fst, measurable_snd]

/-! ### 1. Continuous standard Borel witness on `ℝ` -/

/-- Lebesgue probability measure restricted to the unit interval `[0, 1]`. -/
noncomputable def lebesgueUnitInterval : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Diagonal polymorphism on `ℝ × ℝ` given by pushing `lebesgueUnitInterval` forward along
`x ↦ (x, x)`. -/
noncomputable def diagLebesguePolymorphism : Measure (ℝ × ℝ) :=
  lebesgueUnitInterval.map (fun x : ℝ ↦ (x, x))

/-- `lebesgueUnitInterval` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureLebesgueUnitInterval :
    IsProbabilityMeasure lebesgueUnitInterval := by
  refine ⟨?_⟩
  rw [lebesgueUnitInterval, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- `diagLebesguePolymorphism` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureDiagLebesguePolymorphism :
    IsProbabilityMeasure diagLebesguePolymorphism := by
  have hmeas : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨?_⟩
  rw [diagLebesguePolymorphism, Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- `diagLebesguePolymorphism` is a classical self-polymorphism for `lebesgueUnitInterval`. -/
theorem isClassicalPolymorphism_diagLebesgue :
    IsClassicalPolymorphism diagLebesguePolymorphism lebesgueUnitInterval lebesgueUnitInterval :=
  isClassicalPolymorphism_diag lebesgueUnitInterval

/-- `diagLebesguePolymorphism` is symmetric under coordinate swap. -/
theorem diagLebesguePolymorphism_map_swap :
    diagLebesguePolymorphism.map Prod.swap = diagLebesguePolymorphism := by
  have hmeas : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [diagLebesguePolymorphism, Measure.map_map measurable_swap hmeas]
  rfl

/-- Explicit measure-product Rokhlin disintegration of `diagLebesguePolymorphism` using the
identity Dirac kernel `Kernel.deterministic id measurable_id`. -/
theorem diagLebesguePolymorphism_compProd :
    lebesgueUnitInterval ⊗ₘ Kernel.deterministic (id : ℝ → ℝ) measurable_id =
        diagLebesguePolymorphism ∧
      (lebesgueUnitInterval ⊗ₘ Kernel.deterministic (id : ℝ → ℝ) measurable_id).map Prod.swap =
        diagLebesguePolymorphism := by
  have hid : (Kernel.deterministic (id : ℝ → ℝ) measurable_id : Kernel ℝ ℝ) = Kernel.id := rfl
  rw [hid, Measure.compProd_id]
  exact ⟨rfl, diagLebesguePolymorphism_map_swap⟩

/-- Both `forwardCondKernel` and `backwardCondKernel` of `diagLebesguePolymorphism` agree
`lebesgueUnitInterval`-almost everywhere with `Kernel.deterministic id measurable_id`. -/
theorem diagLebesguePolymorphism_condKernel_ae :
    forwardCondKernel diagLebesguePolymorphism =ᵐ[lebesgueUnitInterval]
        Kernel.deterministic (id : ℝ → ℝ) measurable_id ∧
      backwardCondKernel diagLebesguePolymorphism =ᵐ[lebesgueUnitInterval]
        Kernel.deterministic (id : ℝ → ℝ) measurable_id := by
  obtain ⟨h1, h2⟩ := rokhlin_disintegration_unique isClassicalPolymorphism_diagLebesgue
    (Kernel.deterministic (id : ℝ → ℝ) measurable_id) diagLebesguePolymorphism_compProd.1
    (Kernel.deterministic (id : ℝ → ℝ) measurable_id) diagLebesguePolymorphism_compProd.2
  exact ⟨h1.symm, h2.symm⟩

/-- Explicit product-set Rokhlin disintegration of `diagLebesguePolymorphism` on measurable
rectangles `A ×ˢ B`. -/
theorem diagLebesguePolymorphism_prod_set {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    diagLebesguePolymorphism (A ×ˢ B) =
        ∫⁻ x₁ in A,
          (Kernel.deterministic (id : ℝ → ℝ) measurable_id : Kernel ℝ ℝ) x₁ B
            ∂lebesgueUnitInterval ∧
      diagLebesguePolymorphism (A ×ˢ B) = lebesgueUnitInterval (A ∩ B) := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← diagLebesguePolymorphism_compProd.1]
    exact Measure.compProd_apply_prod hA hB
  · have hmeas : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [diagLebesguePolymorphism, Measure.map_apply hmeas (hA.prod hB)]
    rfl

/-- Explicit `ℝ`-valued Bochner integral identity for `diagLebesguePolymorphism` on measurable
rectangles `A ×ˢ B`. -/
theorem diagLebesguePolymorphism_real_prod_set {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    diagLebesguePolymorphism.real (A ×ˢ B) =
        ∫ x₁ in A,
          ((Kernel.deterministic (id : ℝ → ℝ) measurable_id : Kernel ℝ ℝ) x₁).real B
            ∂lebesgueUnitInterval ∧
      diagLebesguePolymorphism.real (A ×ˢ B) = lebesgueUnitInterval.real (A ∩ B) := by
  obtain ⟨h1, h2⟩ := diagLebesguePolymorphism_prod_set hA hB
  let κ : Kernel ℝ ℝ := Kernel.deterministic (id : ℝ → ℝ) measurable_id
  refine ⟨?_, ?_⟩
  · rw [Measure.real_def, h1, ← integral_toReal
      (Kernel.measurable_coe κ hB).aemeasurable
      (Filter.Eventually.of_forall fun x₁ ↦ measure_lt_top (κ x₁) B)]
    rfl
  · rw [Measure.real_def, h2, Measure.real_def]

/-- Explicit non-trivial rectangle mass `diagLebesguePolymorphism ([0, 1/2] × [1/4, 1]) = 1/4`. -/
theorem diagLebesguePolymorphism_rectangle_example :
    diagLebesguePolymorphism (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) 1) = 1 / 4 := by
  rw [(diagLebesguePolymorphism_prod_set measurableSet_Icc measurableSet_Icc).2,
    lebesgueUnitInterval, Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Icc),
    Set.Icc_inter_Icc, Set.Icc_inter_Icc]
  have hmax : max (max (0 : ℝ) (1 / 4)) 0 = 1 / 4 := by norm_num
  have hmin : min (min (1 / 2 : ℝ) 1) 1 = 1 / 2 := by norm_num
  rw [hmax, hmin, Real.volume_Icc]
  have hsub : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
  rw [hsub, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ### 2. Non-deterministic asymmetric discrete coupling on `Bool × Bool` -/

private lemma ennreal_eq_of_toReal {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (h : x.toReal = y.toReal) : x = y :=
  (ENNReal.toReal_eq_toReal_iff' hx hy).1 h

private lemma ennreal_div_add_div {a b c d e f : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ 0) (hc : c ≠ ⊤) (hd : d ≠ 0) (he : e ≠ ⊤) (hf : f ≠ 0)
    (h : a.toReal / b.toReal + c.toReal / d.toReal = e.toReal / f.toReal) :
    a / b + c / d = e / f := by
  apply ennreal_eq_of_toReal (by finiteness) (by finiteness)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
  exact h

private lemma ennreal_div_mul_div {a b c d e f : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ 0) (hc : c ≠ ⊤) (hd : d ≠ 0) (he : e ≠ ⊤) (hf : f ≠ 0)
    (h : (a.toReal / b.toReal) * (c.toReal / d.toReal) = e.toReal / f.toReal) :
    (a / b) * (c / d) = e / f := by
  apply ennreal_eq_of_toReal (by finiteness) (by finiteness)
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
  exact h

/-- Asymmetric non-deterministic joint probability measure on `Bool × Bool` assigning masses
`1/2` to `(false, false)`, `1/4` to `(false, true)`, `0` to `(true, false)`, and `1/4` to
`(true, true)`. -/
noncomputable def boolCouplingMeasure : Measure (Bool × Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (false, false) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (false, true) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (true, true)

/-- First marginal of `boolCouplingMeasure`: `3/4` at `false` and `1/4` at `true`. -/
noncomputable def boolCouplingFst : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true

/-- Second marginal of `boolCouplingMeasure`: `1/2` at `false` and `1/2` at `true`. -/
noncomputable def boolCouplingSnd : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Explicit forward Markov kernel for `boolCouplingMeasure`: sends `false` to
`(2/3) • dirac false + (1/3) • dirac true` and `true` to `dirac true`. -/
noncomputable def boolForwardKernel : Kernel Bool Bool where
  toFun
    | false => (2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true
    | true => Measure.dirac true
  measurable' := Measurable.of_discrete

/-- Explicit backward Markov kernel for `boolCouplingMeasure`: sends `false` to `dirac false`
and `true` to `(1/2) • dirac false + (1/2) • dirac true`. -/
noncomputable def boolBackwardKernel : Kernel Bool Bool where
  toFun
    | false => Measure.dirac false
    | true => (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  measurable' := Measurable.of_discrete

@[simp]
private lemma boolForwardKernel_false :
    boolForwardKernel false =
      (2 / 3 : ℝ≥0∞) • Measure.dirac false + (1 / 3 : ℝ≥0∞) • Measure.dirac true := rfl

@[simp]
private lemma boolForwardKernel_true :
    boolForwardKernel true = Measure.dirac true := rfl

@[simp]
private lemma boolBackwardKernel_false :
    boolBackwardKernel false = Measure.dirac false := rfl

@[simp]
private lemma boolBackwardKernel_true :
    boolBackwardKernel true =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl

/-- `boolCouplingFst` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolCouplingFst : IsProbabilityMeasure boolCouplingFst := by
  refine ⟨?_⟩
  simp only [boolCouplingFst, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← div_one (1 : ℝ≥0∞)]
  exact ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp; norm_num)

/-- `boolCouplingSnd` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolCouplingSnd : IsProbabilityMeasure boolCouplingSnd := by
  refine ⟨?_⟩
  simp only [boolCouplingSnd, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← div_one (1 : ℝ≥0∞)]
  exact ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp; norm_num)

/-- `boolForwardKernel` is a Markov kernel. -/
instance instIsMarkovKernelBoolForwardKernel : IsMarkovKernel boolForwardKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  cases x
  · simp only [boolForwardKernel_false, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← div_one (1 : ℝ≥0∞)]
    exact ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  · simp

/-- `boolBackwardKernel` is a Markov kernel. -/
instance instIsMarkovKernelBoolBackwardKernel : IsMarkovKernel boolBackwardKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  cases x
  · simp
  · simp only [boolBackwardKernel_true, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← div_one (1 : ℝ≥0∞)]
    exact ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)

/-- `boolCouplingMeasure` is a classical polymorphism for `boolCouplingFst` and
`boolCouplingSnd`. -/
theorem isClassicalPolymorphism_boolCoupling :
    IsClassicalPolymorphism boolCouplingMeasure boolCouplingFst boolCouplingSnd := by
  have h12 : (1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / 4 = 3 / 4 :=
    ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  have h14 : (1 : ℝ≥0∞) / 4 + (1 : ℝ≥0∞) / 4 = 1 / 2 :=
    ennreal_div_add_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  rw [isClassicalPolymorphism_iff]
  refine ⟨?_, ?_⟩
  · simp only [Measure.fst, boolCouplingMeasure, Measure.map_add, Measure.map_smul,
      Measure.map_dirac, measurable_fst, measurable_fst.aemeasurable]
    rw [← add_smul, h12]
    rfl
  · simp only [Measure.snd, boolCouplingMeasure, Measure.map_add, Measure.map_smul,
      Measure.map_dirac, measurable_snd, measurable_snd.aemeasurable]
    rw [add_assoc, ← add_smul, h14]
    rfl

/-- `boolCouplingMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureBoolCouplingMeasure :
    IsProbabilityMeasure boolCouplingMeasure :=
  isClassicalPolymorphism_boolCoupling.isProbabilityMeasure

/-- `boolCouplingMeasure` has unequal marginals (`3/4 ≠ 1/2` at `false`). -/
theorem boolCoupling_marginals_ne : boolCouplingFst ≠ boolCouplingSnd := by
  intro h
  have hval := congrArg (fun μ : Measure Bool ↦ μ {false}) h
  rw [boolCouplingFst, boolCouplingSnd, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hval
  have htoReal := congrArg ENNReal.toReal hval
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at htoReal
  simp_rw [ENNReal.toReal_mul] at htoReal
  simp at htoReal
  norm_num at htoReal

/-- `boolCouplingMeasure` is asymmetric under coordinate swap. -/
theorem boolCouplingMeasure_swap_ne : boolCouplingMeasure.map Prod.swap ≠ boolCouplingMeasure := by
  intro h
  have hval := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(false, true)}) h
  rw [Measure.map_apply measurable_swap (measurableSet_singleton _)] at hval
  have hpre : Prod.swap ⁻¹' {(false, true)} = ({(true, false)} : Set (Bool × Bool)) := by
    ext p
    simp [Prod.ext_iff, and_comm]
  rw [hpre] at hval
  simp only [boolCouplingMeasure, add_apply, smul_apply, smul_eq_mul] at hval
  have htoReal := congrArg ENNReal.toReal hval
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at htoReal
  simp_rw [ENNReal.toReal_mul] at htoReal
  simp at htoReal

/-- `boolCouplingMeasure` is not the independent product of its marginals. -/
theorem boolCouplingMeasure_ne_prod :
    boolCouplingMeasure ≠ boolCouplingFst.prod boolCouplingSnd := by
  intro h
  have hval := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(true, false)}) h
  rw [← Set.singleton_prod_singleton, Measure.prod_prod] at hval
  simp only [boolCouplingMeasure, boolCouplingFst, boolCouplingSnd, add_apply, smul_apply,
    smul_eq_mul] at hval
  have htoReal := congrArg ENNReal.toReal hval
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at htoReal
  simp_rw [ENNReal.toReal_mul] at htoReal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at htoReal
  simp_rw [ENNReal.toReal_mul] at htoReal
  simp at htoReal

/-- Forward Rokhlin disintegration of `boolCouplingMeasure` via `boolForwardKernel`. -/
theorem boolCouplingMeasure_compProd_fwd :
    boolCouplingFst ⊗ₘ boolForwardKernel = boolCouplingMeasure := by
  have hm1 : (3 : ℝ≥0∞) / 4 * ((2 : ℝ≥0∞) / 3) = 1 / 2 :=
    ennreal_div_mul_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  have hm2 : (3 : ℝ≥0∞) / 4 * ((1 : ℝ≥0∞) / 3) = 1 / 4 :=
    ennreal_div_mul_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  ext s hs
  have h0 : MeasurableSet (Prod.mk false ⁻¹' s) := measurable_prodMk_left hs
  have h1 : MeasurableSet (Prod.mk true ⁻¹' s) := measurable_prodMk_left hs
  rw [Measure.compProd_apply hs]
  simp only [boolCouplingFst, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, boolForwardKernel_false, boolForwardKernel_true, boolCouplingMeasure,
    add_apply, smul_apply, hs, h0, h1, Measure.dirac_apply']
  simp only [mul_add, ← mul_assoc, hm1, hm2, add_assoc]
  rfl

/-- Backward Rokhlin disintegration of `boolCouplingMeasure` via `boolBackwardKernel`. -/
theorem boolCouplingMeasure_compProd_bwd :
    (boolCouplingSnd ⊗ₘ boolBackwardKernel).map Prod.swap = boolCouplingMeasure := by
  have hm : (1 : ℝ≥0∞) / 2 * ((1 : ℝ≥0∞) / 2) = 1 / 4 :=
    ennreal_div_mul_div (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp; norm_num)
  ext s hs
  have h0 : MeasurableSet (Prod.mk false ⁻¹' (Prod.swap ⁻¹' s)) :=
    measurable_prodMk_left (measurable_swap hs)
  have h1 : MeasurableSet (Prod.mk true ⁻¹' (Prod.swap ⁻¹' s)) :=
    measurable_prodMk_left (measurable_swap hs)
  rw [Measure.map_apply measurable_swap hs, Measure.compProd_apply (measurable_swap hs)]
  simp only [boolCouplingSnd, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, boolBackwardKernel_false, boolBackwardKernel_true, boolCouplingMeasure,
    add_apply, smul_apply, hs, h0, h1, Measure.dirac_apply']
  simp only [mul_add, ← mul_assoc, hm, add_assoc]
  rfl

/-- Product-set Rokhlin disintegration for `boolCouplingMeasure`. -/
theorem boolCouplingMeasure_prod_set (A B : Set Bool) :
    boolCouplingMeasure (A ×ˢ B) =
        ∫⁻ x₁ in A, boolForwardKernel x₁ B ∂boolCouplingFst ∧
      boolCouplingMeasure (A ×ˢ B) =
        ∫⁻ x₂ in B, boolBackwardKernel x₂ A ∂boolCouplingSnd := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← boolCouplingMeasure_compProd_fwd]
    exact Measure.compProd_apply_prod hA hB
  · conv_lhs => rw [← boolCouplingMeasure_compProd_bwd]
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod]
    exact Measure.compProd_apply_prod hB hA

/-- `forwardCondKernel boolCouplingMeasure` agrees pointwise everywhere with `boolForwardKernel`. -/
theorem forwardCondKernel_boolCoupling_eq (x : Bool) :
    forwardCondKernel boolCouplingMeasure x = boolForwardKernel x := by
  have hae := (rokhlin_disintegration_unique isClassicalPolymorphism_boolCoupling
    boolForwardKernel boolCouplingMeasure_compProd_fwd
    boolBackwardKernel boolCouplingMeasure_compProd_bwd).1
  rw [Filter.EventuallyEq, ae_iff] at hae
  by_contra hne
  have hle : boolCouplingFst {x} ≤ boolCouplingFst {y | boolForwardKernel y ≠
      forwardCondKernel boolCouplingMeasure y} :=
    measure_mono fun y hy ↦ by
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact Ne.symm hne
  rw [hae, nonpos_iff_eq_zero] at hle
  cases x <;> simp [boolCouplingFst] at hle

/-- `backwardCondKernel boolCouplingMeasure` agrees pointwise everywhere with
`boolBackwardKernel`. -/
theorem backwardCondKernel_boolCoupling_eq (y : Bool) :
    backwardCondKernel boolCouplingMeasure y = boolBackwardKernel y := by
  have hae := (rokhlin_disintegration_unique isClassicalPolymorphism_boolCoupling
    boolForwardKernel boolCouplingMeasure_compProd_fwd
    boolBackwardKernel boolCouplingMeasure_compProd_bwd).2
  rw [Filter.EventuallyEq, ae_iff] at hae
  by_contra hne
  have hle : boolCouplingSnd {y} ≤ boolCouplingSnd {x | boolBackwardKernel x ≠
      backwardCondKernel boolCouplingMeasure x} :=
    measure_mono fun x hx ↦ by
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact Ne.symm hne
  rw [hae, nonpos_iff_eq_zero] at hle
  cases y <;> simp [boolCouplingSnd] at hle

/-- `forwardCondKernel boolCouplingMeasure` is genuinely non-deterministic (not equal to any
deterministic kernel `Kernel.deterministic f hf`). -/
theorem not_exists_deterministic_forwardCondKernel_boolCoupling :
    ¬ ∃ (f : Bool → Bool) (hf : Measurable f),
      forwardCondKernel boolCouplingMeasure = Kernel.deterministic f hf := by
  rintro ⟨f, hf, hEq⟩
  have hval := congrArg (fun κ : Kernel Bool Bool ↦ κ false {f false}) hEq
  rw [forwardCondKernel_boolCoupling_eq false,
    Kernel.deterministic_apply' hf false (measurableSet_singleton (f false)),
    Set.indicator_of_mem (Set.mem_singleton _)] at hval
  cases hf0 : f false
  · rw [boolForwardKernel_false, hf0, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul] at hval
    have htoReal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
    simp at htoReal
    norm_num at htoReal
  · rw [boolForwardKernel_false, hf0, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul] at hval
    have htoReal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
    simp at htoReal

/-- `backwardCondKernel boolCouplingMeasure` is genuinely non-deterministic (not equal to any
deterministic kernel `Kernel.deterministic g hg`). -/
theorem not_exists_deterministic_backwardCondKernel_boolCoupling :
    ¬ ∃ (g : Bool → Bool) (hg : Measurable g),
      backwardCondKernel boolCouplingMeasure = Kernel.deterministic g hg := by
  rintro ⟨g, hg, hEq⟩
  have hval := congrArg (fun κ : Kernel Bool Bool ↦ κ true {g true}) hEq
  rw [backwardCondKernel_boolCoupling_eq true,
    Kernel.deterministic_apply' hg true (measurableSet_singleton (g true)),
    Set.indicator_of_mem (Set.mem_singleton _)] at hval
  cases hg1 : g true
  · rw [boolBackwardKernel_true, hg1, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul] at hval
    have htoReal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
    simp at htoReal
  · rw [boolBackwardKernel_true, hg1, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul] at hval
    have htoReal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
    simp at htoReal

end Papers.arxiv_2407_11846
