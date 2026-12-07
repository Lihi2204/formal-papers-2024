module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v2), https://arxiv.org/abs/2411.14297v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.Topology.Instances.CantorSpace
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Cantor Shift: Symbolic Coding, Bernoulli Ball Measures, and Non-Regular Variation

Formalizes Section 3.1 (`Cantor Shift`) of Ignacio del Amo, George Datseris, and Mark Holland,
*"Limitations of the Generalized Pareto Distribution-based estimators for the local dimension"*
(`arXiv:2411.14297v2`).

## Main declarations
- `cantorIFSStep`, `preCantorSet_eq_iterate_cantorIFSStep`, `cantorIFSStep_cantorSet`:
  iterated function system construction of `preCantorSet n` and `cantorSet`.
- `cantorEmbedding`, `cantorEmbedding_eq_tsum`, `cantorShiftSeq`, `cantorShiftMap`,
  `coe_cantorShiftMap_eq`: symbolic coding `(ℕ → Bool) → cantorSet`, corrected base-3 series
  formula, and topological conjugacy with the piecewise-expanding real ternary shift.
- `cantorBernoulliMeasure`, `map_cantorEmbedding_cantorUniformMeasure`,
  `measurePreserving_cantorShiftMap`, `ergodic_cantorShiftMap`,
  `cantorBernoulliMeasure_mutuallySingular_volume`: $(1/2, 1/2)$ Bernoulli measure as pushforward
  of `cantorUniformMeasure`, shift invariance, ergodicity, and singularity.

## Source correspondence
- `MAIN.tex` Section 3.1 (`Cantor Shift`, lines 212–230), Eq. `(9)`.

## Formalization Notes
- `MAIN.tex` Eq. `(9)` (line 227) omits the exponent $i$ in the denominator, writing $a_i / 3$
  instead of $a_i / 3^i$; formalized in corrected form as `cantorEmbedding_eq_tsum`.
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric PiNat Real Set Topology
open scoped ENNReal NNReal Topology

public section

/-! ### Cantor IFS, symbolic coding, and shift dynamics -/

section CantorIFSAndShift

/-- One step of the middle-thirds Cantor iterated function system on `Set ℝ`:
$f_C(S) = (S / 3) \cup (S / 3 + 2 / 3)$. -/
@[expose]
noncomputable def cantorIFSStep (S : Set ℝ) : Set ℝ :=
  (fun x ↦ x / 3) '' S ∪ (fun x ↦ x / 3 + 2 / 3) '' S

/-- Definitional unfolding of `cantorIFSStep`. -/
lemma cantorIFSStep_def (S : Set ℝ) :
    cantorIFSStep S = (fun x ↦ x / 3) '' S ∪ (fun x ↦ x / 3 + 2 / 3) '' S :=
  rfl

/-- Iterating `cantorIFSStep` from `[0, 1]` yields `preCantorSet n`. -/
theorem preCantorSet_eq_iterate_cantorIFSStep (n : ℕ) :
    preCantorSet n = (cantorIFSStep^[n]) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero => simp [preCantorSet_zero]
  | succ n ih =>
    rw [preCantorSet_succ, Function.iterate_succ_apply', ih, cantorIFSStep_def]
    congr 1
    ext y
    simp only [mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by ring⟩

/-- `cantorSet` is the intersection of the iterates of `cantorIFSStep` starting from `[0, 1]`. -/
theorem cantorSet_eq_iInter_iterate_cantorIFSStep :
    cantorSet = ⋂ n : ℕ, (cantorIFSStep^[n]) (Icc (0 : ℝ) 1) := by
  simp_rw [← preCantorSet_eq_iterate_cantorIFSStep]
  rfl

/-- `cantorSet` is invariant under `cantorIFSStep`. -/
theorem cantorIFSStep_cantorSet : cantorIFSStep cantorSet = cantorSet := by
  have h : (fun x : ℝ ↦ x / 3 + 2 / 3) = fun x : ℝ ↦ (2 + x) / 3 := by
    ext x
    ring
  rw [cantorIFSStep_def, h, ← cantorSet_eq_union_halves]

/-- Canonical embedding $P : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ mapping a binary
sequence `s` to the point $0.(2 s_0)(2 s_1)\dots$ in `cantorSet`. -/
@[expose]
noncomputable def cantorEmbedding (s : ℕ → Bool) : ℝ :=
  (cantorSetEquivNatToBool.symm s : ℝ)

/-- Definitional unfolding of `cantorEmbedding`. -/
lemma cantorEmbedding_def :
    cantorEmbedding = fun s ↦ (cantorSetEquivNatToBool.symm s : ℝ) :=
  rfl

/-- Evaluation of `cantorEmbedding`. -/
@[simp]
lemma cantorEmbedding_apply (s : ℕ → Bool) :
    cantorEmbedding s = (cantorSetEquivNatToBool.symm s : ℝ) :=
  rfl

/-- Every point in the image of `cantorEmbedding` belongs to `cantorSet`. -/
theorem cantorEmbedding_mem_cantorSet (s : ℕ → Bool) : cantorEmbedding s ∈ cantorSet :=
  (cantorSetEquivNatToBool.symm s).2

/-- `cantorEmbedding` is continuous. -/
theorem continuous_cantorEmbedding : Continuous cantorEmbedding :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

/-- `cantorEmbedding` is Borel measurable. -/
theorem measurable_cantorEmbedding : Measurable cantorEmbedding :=
  continuous_cantorEmbedding.measurable

/-- `cantorEmbedding` is injective. -/
theorem cantorEmbedding_injective : Injective cantorEmbedding :=
  Subtype.coe_injective.comp cantorSetEquivNatToBool.symm.injective

/-- The range of `cantorEmbedding` is `cantorSet`. -/
theorem range_cantorEmbedding : range cantorEmbedding = cantorSet := by
  ext x
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ cantorEmbedding_mem_cantorSet s, fun hx ↦ ?_⟩
  exact ⟨cantorSetEquivNatToBool ⟨x, hx⟩, by simp⟩

/-- Base-3 series representation of `cantorEmbedding s`:
$\sum_{i=0}^\infty \frac{2 \mathbf{1}_{s_i}}{3^{i+1}}$. -/
theorem cantorEmbedding_eq_tsum (s : ℕ → Bool) :
    cantorEmbedding s =
      ∑' i : ℕ, (if s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1) := by
  rw [cantorEmbedding_apply]
  change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) = _
  rw [Real.ofDigits]
  congr 1
  ext i
  cases hsi : s i <;> simp [hsi, Real.ofDigitsTerm, div_eq_mul_inv]

/-- Flipping all bits reflects `cantorEmbedding` across $1/2$:
`cantorEmbedding (fun i ↦ !s i) = 1 - cantorEmbedding s`. -/
theorem cantorEmbedding_not (s : ℕ → Bool) :
    cantorEmbedding (fun i ↦ !s i) = 1 - cantorEmbedding s := by
  have hsum1 : Summable (fun i : ℕ ↦ (if !s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1)) := by
    convert Real.summable_ofDigitsTerm (digits := fun i ↦ cond (!s i) (2 : Fin 3) 0) using 1
    ext i
    cases hsi : s i <;> simp [hsi, Real.ofDigitsTerm, div_eq_mul_inv]
  have hsum2 : Summable (fun i : ℕ ↦ (if s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1)) := by
    convert Real.summable_ofDigitsTerm (digits := fun i ↦ cond (s i) (2 : Fin 3) 0) using 1
    ext i
    cases hsi : s i <;> simp [hsi, Real.ofDigitsTerm, div_eq_mul_inv]
  have hadd : cantorEmbedding (fun i ↦ !s i) + cantorEmbedding s = 1 := by
    rw [cantorEmbedding_eq_tsum, cantorEmbedding_eq_tsum, ← hsum1.tsum_add hsum2]
    have hconst : (fun i : ℕ ↦
        (if !s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1) +
          (if s i then (2 : ℝ) else 0) / (3 : ℝ) ^ (i + 1)) =
        fun i : ℕ ↦ Real.ofDigitsTerm (fun _ ↦ Fin.last 2) i := by
      ext i
      cases s i <;> simp [Real.ofDigitsTerm, div_eq_mul_inv]
    rw [hconst]
    exact Real.ofDigits_const_last_eq_one 2
  linarith

/-- Reflection $x \mapsto 1 - x$ preserves `cantorSet`. -/
theorem one_sub_mem_cantorSet {ζ : ℝ} (hζ : ζ ∈ cantorSet) : 1 - ζ ∈ cantorSet := by
  have h : 1 - ζ = cantorEmbedding (fun i ↦ !cantorSetEquivNatToBool ⟨ζ, hζ⟩ i) := by
    rw [cantorEmbedding_not, cantorEmbedding_apply]
    simp
  rw [h]
  exact cantorEmbedding_mem_cantorSet _

/-- Binary coordinates of $1 - \zeta$ in `cantorSet` are bitwise negations of those of $\zeta$. -/
theorem cantorSetEquivNatToBool_one_sub {ζ : ℝ} (hζ : ζ ∈ cantorSet) (i : ℕ) :
    cantorSetEquivNatToBool ⟨1 - ζ, one_sub_mem_cantorSet hζ⟩ i =
      !cantorSetEquivNatToBool ⟨ζ, hζ⟩ i := by
  have h : (⟨1 - ζ, one_sub_mem_cantorSet hζ⟩ : cantorSet) =
      cantorSetEquivNatToBool.symm (fun k ↦ !cantorSetEquivNatToBool ⟨ζ, hζ⟩ k) := by
    ext
    change 1 - ζ = cantorEmbedding (fun k ↦ !cantorSetEquivNatToBool ⟨ζ, hζ⟩ k)
    rw [cantorEmbedding_not, cantorEmbedding_apply]
    simp
  rw [h, Equiv.apply_symm_apply]

/-- The one-sided Bernoulli shift on binary sequences `ℕ → Bool`. -/
@[expose]
def cantorShiftSeq (s : ℕ → Bool) : ℕ → Bool :=
  PiNat.shift s

/-- Definitional unfolding of `cantorShiftSeq`. -/
lemma cantorShiftSeq_def : cantorShiftSeq = (PiNat.shift : (ℕ → Bool) → ℕ → Bool) :=
  rfl

/-- Evaluation of `cantorShiftSeq`. -/
@[simp]
lemma cantorShiftSeq_apply (s : ℕ → Bool) (n : ℕ) : cantorShiftSeq s n = s (n + 1) :=
  rfl

private lemma cantorEmbedding_eq_ternary_shift (s : ℕ → Bool) :
    cantorEmbedding s =
      (if s 0 then (2 : ℝ) / 3 else 0) + cantorEmbedding (cantorShiftSeq s) / 3 := by
  rw [cantorEmbedding_apply, cantorEmbedding_apply]
  change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) =
    (if s 0 then (2 : ℝ) / 3 else 0) +
      Real.ofDigits (fun i ↦ cond (s (i + 1)) (2 : Fin 3) 0) / 3
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one, Real.ofDigitsTerm]
  cases s 0 <;> simp <;> ring

/-- The Cantor shift map $T_c : \mathcal{C} \to \mathcal{C}$ conjugated from `PiNat.shift` via
`cantorSetHomeomorphNatToBool`. -/
@[expose]
noncomputable def cantorShiftMap (x : cantorSet) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (cantorShiftSeq (cantorSetHomeomorphNatToBool x))

/-- Definitional unfolding of `cantorShiftMap`. -/
lemma cantorShiftMap_def :
    cantorShiftMap =
      fun x : cantorSet ↦
        cantorSetHomeomorphNatToBool.symm (cantorShiftSeq (cantorSetHomeomorphNatToBool x)) :=
  rfl

/-- Applying `cantorSetHomeomorphNatToBool` turns `cantorShiftMap` into `cantorShiftSeq`. -/
@[simp]
lemma cantorSetHomeomorphNatToBool_cantorShiftMap (x : cantorSet) :
    cantorSetHomeomorphNatToBool (cantorShiftMap x) =
      cantorShiftSeq (cantorSetHomeomorphNatToBool x) := by
  simp [cantorShiftMap]

/-- `cantorShiftMap` is continuous on `cantorSet`. -/
theorem continuous_cantorShiftMap : Continuous cantorShiftMap :=
  cantorSetHomeomorphNatToBool.symm.continuous.comp
    (PiNat.continuous_shift.comp cantorSetHomeomorphNatToBool.continuous)

/-- `cantorShiftMap` is Borel measurable on `cantorSet`. -/
theorem measurable_cantorShiftMap : Measurable cantorShiftMap :=
  continuous_cantorShiftMap.measurable

/-- `cantorShiftMap` is surjective on `cantorSet`. -/
theorem cantorShiftMap_surjective : Surjective cantorShiftMap := fun y ↦ by
  obtain ⟨s, hs⟩ := PiNat.shift_surjective (cantorSetHomeomorphNatToBool y)
  refine ⟨cantorSetHomeomorphNatToBool.symm s, ?_⟩
  simp [cantorShiftMap, cantorShiftSeq_def, hs]

/-- Real ternary formula for `cantorShiftMap`:
$(T_c x) = 3x$ if $x \le 1/3$, and $3x - 2$ otherwise. -/
theorem coe_cantorShiftMap_eq (x : cantorSet) :
    (cantorShiftMap x : ℝ) =
      if (x : ℝ) ≤ 1 / 3 then 3 * (x : ℝ) else 3 * (x : ℝ) - 2 := by
  let s : ℕ → Bool := cantorSetHomeomorphNatToBool x
  have hx_eq : (x : ℝ) = cantorEmbedding s := by
    have hx' : x = cantorSetHomeomorphNatToBool.symm s := by
      simp [s]
    exact (congrArg Subtype.val hx').trans rfl
  have hshift_eq : (cantorShiftMap x : ℝ) = cantorEmbedding (cantorShiftSeq s) := rfl
  rw [hx_eq, hshift_eq, cantorEmbedding_eq_ternary_shift s]
  have h0 : 0 ≤ cantorEmbedding (cantorShiftSeq s) :=
    (cantorSet_subset_unitInterval (cantorEmbedding_mem_cantorSet _)).1
  have h1 : cantorEmbedding (cantorShiftSeq s) ≤ 1 :=
    (cantorSet_subset_unitInterval (cantorEmbedding_mem_cantorSet _)).2
  cases hs0 : s 0
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
    ring
  · simp only [↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    ring

/-- The ambient real extension of the Cantor shift: $x \mapsto 3x$ on $(-\infty, 1/3]$ and
$x \mapsto 3x - 2$ on $(1/3, \infty)$. -/
@[expose]
noncomputable def cantorRealShift (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 3 * x else 3 * x - 2

/-- Definitional unfolding of `cantorRealShift`. -/
lemma cantorRealShift_def (x : ℝ) :
    cantorRealShift x = if x ≤ 1 / 3 then 3 * x else 3 * x - 2 :=
  rfl

/-- `cantorRealShift` is Borel measurable on `ℝ`. -/
theorem measurable_cantorRealShift : Measurable cantorRealShift := by
  have hdef : cantorRealShift = fun x : ℝ ↦ if x ≤ 1 / 3 then 3 * x else 3 * x - 2 := rfl
  rw [hdef]
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- On `cantorSet`, `cantorShiftMap` agrees with `cantorStep` from Mathlib. -/
theorem coe_cantorShiftMap_eq_cantorStep (x : cantorSet) :
    (cantorShiftMap x : ℝ) = cantorStep (x : ℝ) := by
  rw [coe_cantorShiftMap_eq, cantorStep]
  have hx0 : 0 ≤ (x : ℝ) := (cantorSet_subset_unitInterval x.2).1
  by_cases hx : (x : ℝ) ≤ 1 / 3
  · rw [ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hx⟩ h]
  · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx]

/-- `Subtype.val : cantorSet → ℝ` semiconjugates `cantorShiftMap` to `cantorRealShift`. -/
theorem cantorShiftMap_semiconj : Semiconj Subtype.val cantorShiftMap cantorRealShift :=
  fun x ↦ (coe_cantorShiftMap_eq x).trans (cantorRealShift_def _).symm

/-- `cantorEmbedding` semiconjugates `cantorShiftSeq` to `cantorRealShift`. -/
theorem cantorEmbedding_semiconj : Semiconj cantorEmbedding cantorShiftSeq cantorRealShift :=
  fun s ↦ by
    have h := cantorShiftMap_semiconj (cantorSetHomeomorphNatToBool.symm s)
    have hl : (cantorShiftMap (cantorSetHomeomorphNatToBool.symm s) : ℝ) =
        cantorEmbedding (cantorShiftSeq s) := by
      change (cantorSetHomeomorphNatToBool.symm
        (cantorShiftSeq (cantorSetHomeomorphNatToBool
          (cantorSetHomeomorphNatToBool.symm s))) : ℝ) = _
      rw [cantorSetHomeomorphNatToBool.apply_symm_apply]
      rfl
    exact hl.symm.trans h

end CantorIFSAndShift

/-! ### Bernoulli $(1/2, 1/2)$ measure, shift invariance, ergodicity, and singularity -/

section BernoulliMeasureDynamics

/-- The $(1/2, 1/2)$ Bernoulli measure on `cantorSet`, defined by pushing `cantorUniformMeasure`
forward along `cantorSetHomeomorphNatToBool.symm`. -/
@[expose]
noncomputable def cantorSetMeasure : Measure cantorSet :=
  MeasureTheory.cantorUniformMeasure.map cantorSetHomeomorphNatToBool.symm

/-- Definitional unfolding of `cantorSetMeasure`. -/
lemma cantorSetMeasure_def :
    cantorSetMeasure =
      MeasureTheory.cantorUniformMeasure.map cantorSetHomeomorphNatToBool.symm :=
  rfl

/-- `cantorSetMeasure` is a probability measure on `cantorSet`. -/
instance instIsProbabilityMeasureCantorSetMeasure : IsProbabilityMeasure cantorSetMeasure := by
  rw [cantorSetMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    cantorSetHomeomorphNatToBool.symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- `cantorUniformMeasure` is invariant under `cantorShiftSeq`. -/
theorem measurePreserving_cantorShiftSeq :
    MeasurePreserving cantorShiftSeq MeasureTheory.cantorUniformMeasure
      MeasureTheory.cantorUniformMeasure :=
  MeasureTheory.ergodic_shift_cantorUniformMeasure.toMeasurePreserving

/-- `cantorShiftSeq` is ergodic with respect to `cantorUniformMeasure`. -/
theorem ergodic_cantorShiftSeq :
    Ergodic cantorShiftSeq MeasureTheory.cantorUniformMeasure :=
  MeasureTheory.ergodic_shift_cantorUniformMeasure

/-- `cantorShiftMap` is ergodic with respect to `cantorSetMeasure`. -/
theorem ergodic_cantorShiftMap : Ergodic cantorShiftMap cantorSetMeasure := by
  let e : (ℕ → Bool) ≃ᵐ cantorSet := cantorSetHomeomorphNatToBool.symm.toMeasurableEquiv
  have hmp : MeasurePreserving e MeasureTheory.cantorUniformMeasure cantorSetMeasure :=
    (Homeomorph.continuous _).measurable.measurePreserving _
  have hconj : (e ∘ cantorShiftSeq ∘ e.symm) = cantorShiftMap := by
    ext x
    rfl
  rw [← hconj]
  exact (hmp.ergodic_conjugate_iff (f := cantorShiftSeq)).mpr ergodic_cantorShiftSeq

/-- `cantorShiftMap` preserves `cantorSetMeasure`. -/
theorem measurePreserving_cantorShiftMap :
    MeasurePreserving cantorShiftMap cantorSetMeasure cantorSetMeasure :=
  ergodic_cantorShiftMap.toMeasurePreserving

/-- The $(1/2, 1/2)$ Cantor--Bernoulli measure $\mu_C$ on $\mathbb{R}$, given by the
Cantor--Lebesgue Stieltjes measure `TauCeti.cantorStieltjesFunction.measure`. -/
@[expose]
noncomputable def cantorBernoulliMeasure : Measure ℝ :=
  TauCeti.cantorStieltjesFunction.measure

/-- Definitional unfolding of `cantorBernoulliMeasure`. -/
lemma cantorBernoulliMeasure_def :
    cantorBernoulliMeasure = TauCeti.cantorStieltjesFunction.measure :=
  rfl

/-- `cantorBernoulliMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureCantorBernoulliMeasure :
    IsProbabilityMeasure cantorBernoulliMeasure := by
  rw [cantorBernoulliMeasure_def]
  infer_instance

/-- `cantorBernoulliMeasure` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassCantorBernoulliMeasure :
    NullSingletonClass cantorBernoulliMeasure := by
  rw [cantorBernoulliMeasure_def]
  infer_instance

/-- `cantorBernoulliMeasure` is concentrated on `cantorSet`. -/
theorem cantorBernoulliMeasure_compl_cantorSet : cantorBernoulliMeasure cantorSetᶜ = 0 :=
  TauCeti.cantorStieltjesFunction_measure_compl_cantorSet

/-- Pushing `cantorSetMeasure` forward along `Subtype.val : cantorSet → ℝ` equals
`cantorBernoulliMeasure`. -/
theorem map_subtypeVal_cantorSetMeasure :
    cantorSetMeasure.map Subtype.val = cantorBernoulliMeasure := by
  let μ₀ : Measure cantorSet := cantorBernoulliMeasure.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : cantorSet → ℝ) :=
    isClosed_cantorSet.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_val, cantorBernoulliMeasure_def,
      cantorMeasure_cantorSet]
  have hfin : IsFiniteMeasure (μ₀.map cantorSetHomeomorphNatToBool) := by
    refine ⟨?_⟩
    rw [Measure.map_apply cantorSetHomeomorphNatToBool.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, hμ₀_univ]
    exact ENNReal.one_lt_top
  have hν_eq : μ₀.map cantorSetHomeomorphNatToBool = MeasureTheory.cantorUniformMeasure := by
    refine measure_ext_of_wordCylinder fun w ↦ ?_
    let w' : Fin w.length → Bool := fun i ↦ w[i.1]
    rw [Measure.map_apply cantorSetHomeomorphNatToBool.continuous.measurable
      (PiNat.measurableSet_wordCylinder w),
      hemb.comap_apply, MeasureTheory.cantorUniformMeasure_wordCylinder]
    have himg : Subtype.val '' (cantorSetHomeomorphNatToBool ⁻¹' PiNat.wordCylinder w) =
        cantorSet ∩ cantorCylinder w' := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      constructor
      · rintro ⟨y, hy, hyw, rfl⟩
        refine ⟨hy, (mem_cantorCylinder_iff_cantorSetEquivNatToBool hy).mpr fun i ↦ ?_⟩
        exact PiNat.mem_wordCylinder_iff.mp hyw i.1 i.2
      · rintro ⟨hx, hxw'⟩
        refine ⟨x, hx, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_, rfl⟩
        exact (mem_cantorCylinder_iff_cantorSetEquivNatToBool hx).mp hxw' ⟨i, hi⟩
    rw [himg, cantorBernoulliMeasure_def, cantorMeasure_inter_cantorSet,
      cantorMeasure_cantorCylinder, ENNReal.inv_pow]
  have hμ₀_eq : μ₀ = cantorSetMeasure := by
    have hmap := congrArg (Measure.map cantorSetHomeomorphNatToBool.symm) hν_eq
    rw [Measure.map_map cantorSetHomeomorphNatToBool.symm.continuous.measurable
      cantorSetHomeomorphNatToBool.continuous.measurable] at hmap
    have hid : (cantorSetHomeomorphNatToBool.symm ∘ cantorSetHomeomorphNatToBool :
        cantorSet → cantorSet) = id := by
      ext x
      simp
    rw [hid, Measure.map_id] at hmap
    exact hmap
  rw [← hμ₀_eq]
  ext S hS
  rw [Measure.map_apply continuous_subtype_val.measurable hS, hemb.comap_apply]
  have himg : (Subtype.val : cantorSet → ℝ) '' ((Subtype.val : cantorSet → ℝ) ⁻¹' S) =
      cantorSet ∩ S := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_comm]
  rw [himg, cantorBernoulliMeasure_def, cantorMeasure_inter_cantorSet]

/-- Pushing `cantorUniformMeasure` forward along `cantorEmbedding` yields
`cantorBernoulliMeasure`. -/
theorem map_cantorEmbedding_cantorUniformMeasure :
    MeasureTheory.cantorUniformMeasure.map cantorEmbedding = cantorBernoulliMeasure := by
  have hcomp : cantorEmbedding = Subtype.val ∘ cantorSetHomeomorphNatToBool.symm := by
    ext s
    rfl
  rw [hcomp, ← Measure.map_map continuous_subtype_val.measurable
    cantorSetHomeomorphNatToBool.symm.continuous.measurable]
  exact map_subtypeVal_cantorSetMeasure

/-- `cantorRealShift` is ergodic with respect to `cantorBernoulliMeasure`. -/
theorem ergodic_cantorRealShift : Ergodic cantorRealShift cantorBernoulliMeasure := by
  have hmp : MeasurePreserving (Subtype.val : cantorSet → ℝ) cantorSetMeasure
      cantorBernoulliMeasure := by
    rw [← map_subtypeVal_cantorSetMeasure]
    exact continuous_subtype_val.measurable.measurePreserving cantorSetMeasure
  exact hmp.ergodic_of_ergodic_semiconj ergodic_cantorShiftMap measurable_cantorRealShift
    cantorShiftMap_semiconj

/-- `cantorRealShift` preserves `cantorBernoulliMeasure`. -/
theorem measurePreserving_cantorRealShift :
    MeasurePreserving cantorRealShift cantorBernoulliMeasure cantorBernoulliMeasure :=
  ergodic_cantorRealShift.toMeasurePreserving

/-- `cantorBernoulliMeasure` is mutually singular with Lebesgue measure `volume` on $\mathbb{R}$. -/
theorem cantorBernoulliMeasure_mutuallySingular_volume : cantorBernoulliMeasure ⟂ₘ volume :=
  TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume

end BernoulliMeasureDynamics

end

end Papers.arxiv_2411_14297
