module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.StableMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Finset.Max
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random Constrained Stable Matching Model and Observables

Formalizes the random constrained stable matching model of Boris Pittel (`arXiv:2406.10319`) on
balanced markets `Fin n × Fin n` with independent `Uniform(0, 1]` score matrices `X`, `Y` and
independent `Bernoulli(p)` admissibility matrix `A`:

1. **Canonical product law and abstract model predicate**: `ModelSpace`, `constrainedModelLaw`,
   `isProbabilityMeasure_constrainedModelLaw`, `HasConstrainedModelLaw`, the `3 n^2`-entry
   independence characterization `hasConstrainedModelLaw_of_iIndepFun` /
   `hasConstrainedModelLaw_iff_iIndepFun`, and the canonical joint-satisfiability witness
   `canonicalModel_hasConstrainedModelLaw`.
2. **Tie-free preference orders**: `tieFreeRows`, `tieFreeCols`, `rowPref`, `colPref`,
   `rowPref_lt_iff_of_injective`, `colPref_lt_iff_of_injective`, score-stability equivalence
   `isStable_iff_isScoreStable_of_tieFree`, and almost-everywhere tie-freeness
   `ae_tieFree_constrainedModelLaw`.
3. **Matching observables and Rural Hospitals invariance**: `admRel`, `stablePartialMatchings`,
   `completeStableMatchings`, `completeStableCount`, `partialStableSize`, `minTotalRankLeft`,
   `maxTotalRankLeft`, `minTotalRankRight`, `maxTotalRankRight`, Gale–Shapley rank optimality
   `minTotalRankLeft_eq_galeShapley` and `maxTotalRankRight_eq_galeShapley`, and measurability of
   all stability events and observables.
4. **Transpose and permutation symmetries, canonical expectations, and diagonal partial
   matchings**: `transposeModel`, `measurePreserving_transposeModel`,
   `identDistrib_totalRankLeft_right`, `permModel`, `measurePreserving_permModel`,
   `diagPartialMatching`, homogeneity `measure_isStable_eq_diagPartialMatching`,
   `expectedCompleteStableCount`, and `HasConstrainedModelLaw` distribution transfer lemmas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Canonical Product Space, Law, and Independence Characterization -/

/-- Canonical sample space of uncurried left scores, right scores, and admissibility flags on
`Fin n × Fin n`. -/
abbrev ModelSpace (n : ℕ) : Type :=
  (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) × (Fin n × Fin n → Bool)

/-- Left-side score matrix extracted from a canonical sample point. -/
def modelX {n : ℕ} (z : ModelSpace n) : Fin n → Fin n → ℝ := Function.curry z.1

theorem modelX_def {n : ℕ} (z : ModelSpace n) : modelX z = Function.curry z.1 := by rfl

@[simp, grind =]
theorem modelX_apply {n : ℕ} (z : ModelSpace n) (i j : Fin n) : modelX z i j = z.1 (i, j) := by
  rfl

/-- Right-side score matrix extracted from a canonical sample point. -/
def modelY {n : ℕ} (z : ModelSpace n) : Fin n → Fin n → ℝ := Function.curry z.2.1

theorem modelY_def {n : ℕ} (z : ModelSpace n) : modelY z = Function.curry z.2.1 := by rfl

@[simp, grind =]
theorem modelY_apply {n : ℕ} (z : ModelSpace n) (i j : Fin n) : modelY z i j = z.2.1 (i, j) := by
  rfl

/-- Pairwise admissibility matrix extracted from a canonical sample point. -/
def modelAdm {n : ℕ} (z : ModelSpace n) : Fin n → Fin n → Bool := Function.curry z.2.2

theorem modelAdm_def {n : ℕ} (z : ModelSpace n) : modelAdm z = Function.curry z.2.2 := by rfl

@[simp, grind =]
theorem modelAdm_apply {n : ℕ} (z : ModelSpace n) (i j : Fin n) :
    modelAdm z i j = z.2.2 (i, j) := by rfl

/-- Canonical product measure on `ModelSpace n` assigning independent `uniformMeasure 0 1` entries
to `X` and `Y` and independent `bernoulliMeasure true false p` entries to `A`. -/
noncomputable def constrainedModelLaw (n : ℕ) (p : unitInterval) : Measure (ModelSpace n) :=
  (Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1).prod
    ((Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1).prod
      (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure true false p))

theorem constrainedModelLaw_def (n : ℕ) (p : unitInterval) :
    constrainedModelLaw n p =
      (Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1).prod
        ((Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1).prod
          (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure true false p)) := by rfl

/-- `constrainedModelLaw n p` is a probability measure for every `n : ℕ` and `p : unitInterval`. -/
instance isProbabilityMeasure_constrainedModelLaw (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (constrainedModelLaw n p) := by
  rw [constrainedModelLaw_def]; infer_instance

/-- Predicate stating that `(X, Y, A)` on `(Ω, P)` jointly follows `constrainedModelLaw n p`. -/
def HasConstrainedModelLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X Y : Fin n → Fin n → Ω → ℝ) (A : Fin n → Fin n → Ω → Bool) (p : unitInterval) : Prop :=
  HasLaw
    (fun ω ↦ (fun ij : Fin n × Fin n ↦ X ij.1 ij.2 ω,
      fun ij : Fin n × Fin n ↦ Y ij.1 ij.2 ω,
      fun ij : Fin n × Fin n ↦ A ij.1 ij.2 ω))
    (constrainedModelLaw n p) P

theorem hasConstrainedModelLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X Y : Fin n → Fin n → Ω → ℝ) (A : Fin n → Fin n → Ω → Bool) (p : unitInterval) :
    HasConstrainedModelLaw P X Y A p ↔
      HasLaw (fun ω ↦ (fun ij : Fin n × Fin n ↦ X ij.1 ij.2 ω,
        fun ij : Fin n × Fin n ↦ Y ij.1 ij.2 ω,
        fun ij : Fin n × Fin n ↦ A ij.1 ij.2 ω)) (constrainedModelLaw n p) P := by rfl

@[simp, grind =]
theorem hasConstrainedModelLaw_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X Y : Fin n → Fin n → Ω → ℝ) (A : Fin n → Fin n → Ω → Bool) (p : unitInterval) :
    HasConstrainedModelLaw P X Y A p ↔
      HasLaw (fun ω ↦ (fun ij : Fin n × Fin n ↦ X ij.1 ij.2 ω,
        fun ij : Fin n × Fin n ↦ Y ij.1 ij.2 ω,
        fun ij : Fin n × Fin n ↦ A ij.1 ij.2 ω)) (constrainedModelLaw n p) P := by rfl

/-- Underlying `HasLaw` witness extracted from `HasConstrainedModelLaw`. -/
theorem HasConstrainedModelLaw.hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval}
    (h : HasConstrainedModelLaw P X Y A p) :
    HasLaw (fun ω ↦ (fun ij : Fin n × Fin n ↦ X ij.1 ij.2 ω,
      fun ij : Fin n × Fin n ↦ Y ij.1 ij.2 ω,
      fun ij : Fin n × Fin n ↦ A ij.1 ij.2 ω)) (constrainedModelLaw n p) P := h

/-- Any measure `P` supporting a `HasConstrainedModelLaw` tuple is a probability measure. -/
theorem HasConstrainedModelLaw.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) : IsProbabilityMeasure P :=
  h.hasLaw.isProbabilityMeasure

/-- Coordinate fiber type over `(Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)` for the
`3 n^2` entries `(X, Y, A)` (`ℝ` on the first two summands, `Bool` on the third). -/
@[expose]
def ModelEntryType (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) → Type
  | .inl _ => ℝ
  | .inr (.inl _) => ℝ
  | .inr (.inr _) => Bool

/-- Measurable space instance on each fiber of `ModelEntryType n`. -/
instance instMeasurableSpaceModelEntryType (n : ℕ)
    (k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    MeasurableSpace (ModelEntryType n k) := by
  cases k with
  | inl _ => exact inferInstanceAs (MeasurableSpace ℝ)
  | inr k' => cases k' with
    | inl _ => exact inferInstanceAs (MeasurableSpace ℝ)
    | inr _ => exact inferInstanceAs (MeasurableSpace Bool)

/-- Packs `(X, Y, A)` into a single family indexed by
`(Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)`. -/
def modelEntries {Ω : Type*} {n : ℕ} (X Y : Fin n → Fin n → Ω → ℝ)
    (A : Fin n → Fin n → Ω → Bool) :
    ∀ k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n), Ω → ModelEntryType n k
  | .inl ij => X ij.1 ij.2
  | .inr (.inl ij) => Y ij.1 ij.2
  | .inr (.inr ij) => A ij.1 ij.2

@[simp, grind =]
theorem modelEntries_inl {Ω : Type*} {n : ℕ} (X Y : Fin n → Fin n → Ω → ℝ)
    (A : Fin n → Fin n → Ω → Bool) (ij : Fin n × Fin n) :
    modelEntries X Y A (.inl ij) = X ij.1 ij.2 := by rfl

@[simp, grind =]
theorem modelEntries_inr_inl {Ω : Type*} {n : ℕ} (X Y : Fin n → Fin n → Ω → ℝ)
    (A : Fin n → Fin n → Ω → Bool) (ij : Fin n × Fin n) :
    modelEntries X Y A (.inr (.inl ij)) = Y ij.1 ij.2 := by rfl

@[simp, grind =]
theorem modelEntries_inr_inr {Ω : Type*} {n : ℕ} (X Y : Fin n → Fin n → Ω → ℝ)
    (A : Fin n → Fin n → Ω → Bool) (ij : Fin n × Fin n) :
    modelEntries X Y A (.inr (.inr ij)) = A ij.1 ij.2 := by rfl

private noncomputable def modelEntryMeasure (n : ℕ) (p : unitInterval) :
    ∀ k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n), Measure (ModelEntryType n k)
  | .inl _ => uniformMeasure 0 1
  | .inr (.inl _) => uniformMeasure 0 1
  | .inr (.inr _) => bernoulliMeasure true false p

private instance instIsProbabilityMeasureModelEntry (n : ℕ) (p : unitInterval)
    (k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    IsProbabilityMeasure (modelEntryMeasure n p k) := by
  cases k with
  | inl _ => exact inferInstanceAs (IsProbabilityMeasure (uniformMeasure 0 1))
  | inr k' => cases k' with
    | inl _ => exact inferInstanceAs (IsProbabilityMeasure (uniformMeasure 0 1))
    | inr _ => exact inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))

private def modelEntriesEquiv (n : ℕ) :
    (∀ k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n), ModelEntryType n k) ≃ᵐ
      ModelSpace n :=
  (MeasurableEquiv.sumPiEquivProdPi (ModelEntryType n)).trans
    ((MeasurableEquiv.refl (Fin n × Fin n → ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi fun k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ↦
        ModelEntryType n (.inr k)))

private theorem measurePreserving_modelEntriesEquiv (n : ℕ) (p : unitInterval) :
    MeasurePreserving (modelEntriesEquiv n)
      (Measure.pi (modelEntryMeasure n p)) (constrainedModelLaw n p) := by
  rw [constrainedModelLaw_def]
  exact ((MeasurePreserving.id (Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1)).prod
    (measurePreserving_sumPiEquivProdPi fun k : (Fin n × Fin n) ⊕ (Fin n × Fin n) ↦
      modelEntryMeasure n p (.inr k))).comp
    (measurePreserving_sumPiEquivProdPi (modelEntryMeasure n p))

/-- Joint independence (`iIndepFun`) of all `3 n^2` entries `(X_{i,j}, Y_{i,j}, A_{i,j})` with
`Uniform(0, 1]` score marginals and `Bernoulli(p)` admissibility marginals implies
`HasConstrainedModelLaw`. -/
theorem hasConstrainedModelLaw_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval}
    (hX : ∀ i j, HasLaw (X i j) (uniformMeasure 0 1) P)
    (hY : ∀ i j, HasLaw (Y i j) (uniformMeasure 0 1) P)
    (hA : ∀ i j, HasLaw (A i j) (bernoulliMeasure true false p) P)
    (hindep : iIndepFun (modelEntries X Y A) P) :
    HasConstrainedModelLaw P X Y A p := by
  have hmarg : ∀ k, HasLaw (modelEntries X Y A k) (modelEntryMeasure n p k) P := by
    rintro (ij | ij | ij)
    · exact hX ij.1 ij.2
    · exact hY ij.1 ij.2
    · exact hA ij.1 ij.2
  exact (measurePreserving_modelEntriesEquiv n p).fun_comp_hasLaw (hindep.hasLaw_pi hmarg)

/-- Each entry `X i j` of a `HasConstrainedModelLaw` tuple has law `uniformMeasure 0 1`. -/
theorem HasConstrainedModelLaw.hasLaw_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval}
    (h : HasConstrainedModelLaw P X Y A p) (i j : Fin n) :
    HasLaw (X i j) (uniformMeasure 0 1) P := by
  have heval : MeasurePreserving (fun z : ModelSpace n ↦ z.1 (i, j))
      (constrainedModelLaw n p) (uniformMeasure 0 1) := by
    rw [constrainedModelLaw_def]
    exact (measurePreserving_eval (fun _ : Fin n × Fin n ↦ uniformMeasure 0 1) (i, j)).comp
      measurePreserving_fst
  exact heval.fun_comp_hasLaw h.hasLaw

/-- Each entry `Y i j` of a `HasConstrainedModelLaw` tuple has law `uniformMeasure 0 1`. -/
theorem HasConstrainedModelLaw.hasLaw_Y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval}
    (h : HasConstrainedModelLaw P X Y A p) (i j : Fin n) :
    HasLaw (Y i j) (uniformMeasure 0 1) P := by
  have heval : MeasurePreserving (fun z : ModelSpace n ↦ z.2.1 (i, j))
      (constrainedModelLaw n p) (uniformMeasure 0 1) := by
    rw [constrainedModelLaw_def]
    exact ((measurePreserving_eval (fun _ : Fin n × Fin n ↦ uniformMeasure 0 1) (i, j)).comp
      measurePreserving_fst).comp measurePreserving_snd
  exact heval.fun_comp_hasLaw h.hasLaw

/-- Each entry `A i j` of a `HasConstrainedModelLaw` tuple has law
`bernoulliMeasure true false p`. -/
theorem HasConstrainedModelLaw.hasLaw_A {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval}
    (h : HasConstrainedModelLaw P X Y A p) (i j : Fin n) :
    HasLaw (A i j) (bernoulliMeasure true false p) P := by
  have heval : MeasurePreserving (fun z : ModelSpace n ↦ z.2.2 (i, j))
      (constrainedModelLaw n p) (bernoulliMeasure true false p) := by
    rw [constrainedModelLaw_def]
    exact ((measurePreserving_eval
      (fun _ : Fin n × Fin n ↦ bernoulliMeasure true false p) (i, j)).comp
      measurePreserving_snd).comp measurePreserving_snd
  exact heval.fun_comp_hasLaw h.hasLaw

/-- Conversely, `HasConstrainedModelLaw` implies joint independence (`iIndepFun`) of all `3 n^2`
entries `modelEntries X Y A`. -/
theorem HasConstrainedModelLaw.iIndepFun_modelEntries {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) :
    iIndepFun (modelEntries X Y A) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hmarg : ∀ k, HasLaw (modelEntries X Y A k) (modelEntryMeasure n p k) P := by
    rintro (ij | ij | ij)
    · exact h.hasLaw_X ij.1 ij.2
    · exact h.hasLaw_Y ij.1 ij.2
    · exact h.hasLaw_A ij.1 ij.2
  have hsymm := (measurePreserving_modelEntriesEquiv n p).symm (modelEntriesEquiv n)
  have hpi : HasLaw (fun ω k ↦ modelEntries X Y A k ω) (Measure.pi (modelEntryMeasure n p)) P := by
    convert hsymm.fun_comp_hasLaw h.hasLaw using 1
    funext ω k; rcases k with ij | ij | ij <;> rfl
  exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpi

/-- Equivalence between `HasConstrainedModelLaw` and joint independence plus marginal laws of all
`3 n^2` entries. -/
theorem hasConstrainedModelLaw_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool} {p : unitInterval} :
    HasConstrainedModelLaw P X Y A p ↔
      (∀ i j, HasLaw (X i j) (uniformMeasure 0 1) P) ∧
      (∀ i j, HasLaw (Y i j) (uniformMeasure 0 1) P) ∧
      (∀ i j, HasLaw (A i j) (bernoulliMeasure true false p) P) ∧
      iIndepFun (modelEntries X Y A) P :=
  ⟨fun h ↦ ⟨h.hasLaw_X, h.hasLaw_Y, h.hasLaw_A, h.iIndepFun_modelEntries⟩,
    fun ⟨hX, hY, hA, hind⟩ ↦ hasConstrainedModelLaw_of_iIndepFun hX hY hA hind⟩

/-- Canonical left-score coordinate variables on `ModelSpace n`. -/
def canonicalX (n : ℕ) (i j : Fin n) (z : ModelSpace n) : ℝ := z.1 (i, j)

/-- Canonical right-score coordinate variables on `ModelSpace n`. -/
def canonicalY (n : ℕ) (i j : Fin n) (z : ModelSpace n) : ℝ := z.2.1 (i, j)

/-- Canonical admissibility coordinate variables on `ModelSpace n`. -/
def canonicalAdm (n : ℕ) (i j : Fin n) (z : ModelSpace n) : Bool := z.2.2 (i, j)

@[simp] theorem canonicalX_apply (n : ℕ) (i j : Fin n) (z : ModelSpace n) :
    canonicalX n i j z = z.1 (i, j) := by rfl

@[simp] theorem canonicalY_apply (n : ℕ) (i j : Fin n) (z : ModelSpace n) :
    canonicalY n i j z = z.2.1 (i, j) := by rfl

@[simp] theorem canonicalAdm_apply (n : ℕ) (i j : Fin n) (z : ModelSpace n) :
    canonicalAdm n i j z = z.2.2 (i, j) := by rfl

/-- The coordinate projections on `(ModelSpace n, constrainedModelLaw n p)` satisfy
`HasConstrainedModelLaw` for every `n : ℕ` and `p : unitInterval` (joint satisfiability witness). -/
theorem canonicalModel_hasConstrainedModelLaw (n : ℕ) (p : unitInterval) :
    HasConstrainedModelLaw (constrainedModelLaw n p)
      (canonicalX n) (canonicalY n) (canonicalAdm n) p := by
  rw [hasConstrainedModelLaw_iff]; exact HasLaw.id

/-! ### 2. Symmetries of `ModelSpace n` (`transposeModel` and `permModel`) -/

/-- Side-swapping involution `(X, Y, A) ↦ (Yᵀ, Xᵀ, Aᵀ)` on `ModelSpace n`. -/
def transposeModel (n : ℕ) (z : ModelSpace n) : ModelSpace n :=
  (fun ij ↦ z.2.1 (ij.2, ij.1), fun ij ↦ z.1 (ij.2, ij.1), fun ij ↦ z.2.2 (ij.2, ij.1))

theorem transposeModel_def (n : ℕ) (z : ModelSpace n) :
    transposeModel n z =
      (fun ij ↦ z.2.1 (ij.2, ij.1), fun ij ↦ z.1 (ij.2, ij.1), fun ij ↦ z.2.2 (ij.2, ij.1)) := by
  rfl

@[simp] theorem transposeModel_involutive (n : ℕ) (z : ModelSpace n) :
    transposeModel n (transposeModel n z) = z := by rcases z with ⟨x, y, a⟩; rfl

private theorem measurePreserving_piReindex {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (e : Fin n × Fin n ≃ Fin n × Fin n) :
    MeasurePreserving (fun (x : Fin n × Fin n → α) (ij : Fin n × Fin n) ↦ x (e ij))
      (Measure.pi fun _ : Fin n × Fin n ↦ μ) (Measure.pi fun _ : Fin n × Fin n ↦ μ) := by
  convert (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n ↦ μ) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n ↦ α) e) using 1
  funext x ij; exact (Equiv.piCongrLeft_symm_apply (fun _ : Fin n × Fin n ↦ α) e x ij).symm

/-- `transposeModel n` preserves `constrainedModelLaw n p`. -/
theorem measurePreserving_transposeModel (n : ℕ) (p : unitInterval) :
    MeasurePreserving (transposeModel n) (constrainedModelLaw n p) (constrainedModelLaw n p) := by
  rw [constrainedModelLaw_def]
  set μU := Measure.pi fun _ : Fin n × Fin n ↦ uniformMeasure 0 1
  set μB := Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure true false p
  have htrU := measurePreserving_piReindex (uniformMeasure 0 1) (Equiv.prodComm (Fin n) (Fin n))
  have htrB := measurePreserving_piReindex (bernoulliMeasure true false p)
    (Equiv.prodComm (Fin n) (Fin n))
  have hswap12 : MeasurePreserving (fun z : ModelSpace n ↦ (z.2.1, z.1, z.2.2))
      (μU.prod (μU.prod μB)) (μU.prod (μU.prod μB)) := by
    have ha₁ := (measurePreserving_prodAssoc μU μU μB).symm MeasurableEquiv.prodAssoc
    have hsw := (Measure.measurePreserving_swap (μ := μU) (ν := μU)).prod (MeasurePreserving.id μB)
    convert ((measurePreserving_prodAssoc μU μU μB).comp hsw).comp ha₁ using 1
    funext ⟨x, y, a⟩; rfl
  convert (htrU.prod (htrU.prod htrB)).comp hswap12 using 1
  funext ⟨x, y, a⟩; rfl

theorem measurable_transposeModel (n : ℕ) : Measurable (transposeModel n) :=
  (measurePreserving_transposeModel n 0).measurable

/-- Relabeling action of permutations `(σ, τ) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)` on
`ModelSpace n`. -/
def permModel {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (z : ModelSpace n) : ModelSpace n :=
  (fun ij ↦ z.1 (σ ij.1, τ ij.2), fun ij ↦ z.2.1 (σ ij.1, τ ij.2),
   fun ij ↦ z.2.2 (σ ij.1, τ ij.2))

theorem permModel_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (z : ModelSpace n) :
    permModel σ τ z = (fun ij ↦ z.1 (σ ij.1, τ ij.2), fun ij ↦ z.2.1 (σ ij.1, τ ij.2),
      fun ij ↦ z.2.2 (σ ij.1, τ ij.2)) := by rfl

/-- Permutation relabeling `permModel σ τ` preserves `constrainedModelLaw n p` for all
`σ, τ : Equiv.Perm (Fin n)`. -/
theorem measurePreserving_permModel {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : unitInterval) :
    MeasurePreserving (permModel σ τ) (constrainedModelLaw n p) (constrainedModelLaw n p) := by
  rw [constrainedModelLaw_def]
  exact (measurePreserving_piReindex (uniformMeasure 0 1) (Equiv.prodCongr σ τ)).prod
    ((measurePreserving_piReindex (uniformMeasure 0 1) (Equiv.prodCongr σ τ)).prod
      (measurePreserving_piReindex (bernoulliMeasure true false p) (Equiv.prodCongr σ τ)))

/-! ### 3. Tie-Free Score Orders and Almost-Everywhere Injectivity -/

/-- Row-wise tie-freeness of a left score matrix: every row `X i` is injective. -/
def tieFreeRows {n : ℕ} (X : Fin n → Fin n → ℝ) : Prop := ∀ i : Fin n, Function.Injective (X i)

theorem tieFreeRows_def {n : ℕ} (X : Fin n → Fin n → ℝ) :
    tieFreeRows X ↔ ∀ i : Fin n, Function.Injective (X i) := by rfl

@[simp, grind =]
theorem tieFreeRows_iff {n : ℕ} (X : Fin n → Fin n → ℝ) :
    tieFreeRows X ↔ ∀ i : Fin n, Function.Injective (X i) := by rfl

/-- Column-wise tie-freeness of a right score matrix: every column `fun i ↦ Y i j` is injective. -/
def tieFreeCols {n : ℕ} (Y : Fin n → Fin n → ℝ) : Prop :=
  ∀ j : Fin n, Function.Injective (fun i ↦ Y i j)

theorem tieFreeCols_def {n : ℕ} (Y : Fin n → Fin n → ℝ) :
    tieFreeCols Y ↔ ∀ j : Fin n, Function.Injective (fun i ↦ Y i j) := by rfl

@[simp, grind =]
theorem tieFreeCols_iff {n : ℕ} (Y : Fin n → Fin n → ℝ) :
    tieFreeCols Y ↔ ∀ j : Fin n, Function.Injective (fun i ↦ Y i j) := by rfl

/-- Strict linear preference order of left agent `i` on `Fin n` induced by `j ↦ toLex (X i j, j)`
(smaller score is strictly preferred, with deterministic lexicographic tie-breaking). -/
@[instance_reducible]
noncomputable def rowPref {n : ℕ} (X : Fin n → Fin n → ℝ) (i : Fin n) : LinearOrder (Fin n) :=
  LinearOrder.lift' (fun j : Fin n ↦ toLex (X i j, j)) fun _ _ h ↦
    (Prod.mk.inj (ofLex_inj.mpr h)).2

/-- Strict linear preference order of right agent `j` on `Fin n` induced by `i ↦ toLex (Y i j, i)`
(smaller score is strictly preferred, with deterministic lexicographic tie-breaking). -/
@[instance_reducible]
noncomputable def colPref {n : ℕ} (Y : Fin n → Fin n → ℝ) (j : Fin n) : LinearOrder (Fin n) :=
  LinearOrder.lift' (fun i : Fin n ↦ toLex (Y i j, i)) fun _ _ h ↦
    (Prod.mk.inj (ofLex_inj.mpr h)).2

theorem rowPref_lt_iff {n : ℕ} (X : Fin n → Fin n → ℝ) (i j₁ j₂ : Fin n) :
    (rowPref X i).lt j₁ j₂ ↔ X i j₁ < X i j₂ ∨ X i j₁ = X i j₂ ∧ j₁ < j₂ := by exact Prod.Lex.lt_iff

theorem rowPref_le_iff {n : ℕ} (X : Fin n → Fin n → ℝ) (i j₁ j₂ : Fin n) :
    (rowPref X i).le j₁ j₂ ↔ X i j₁ < X i j₂ ∨ X i j₁ = X i j₂ ∧ j₁ ≤ j₂ := by exact Prod.Lex.le_iff

/-- When row `X i` is injective, strict preference under `rowPref X i` is equivalent to strict
inequality of scores `X i j₁ < X i j₂`. -/
theorem rowPref_lt_iff_of_injective {n : ℕ} {X : Fin n → Fin n → ℝ} {i : Fin n}
    (hi : Function.Injective (X i)) (j₁ j₂ : Fin n) :
    (rowPref X i).lt j₁ j₂ ↔ X i j₁ < X i j₂ := by
  rw [rowPref_lt_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd (hi heq) hlt.ne, Or.inl⟩

theorem rowPref_lt_iff_of_tieFreeRows {n : ℕ} {X : Fin n → Fin n → ℝ} (hX : tieFreeRows X)
    (i j₁ j₂ : Fin n) : (rowPref X i).lt j₁ j₂ ↔ X i j₁ < X i j₂ :=
  rowPref_lt_iff_of_injective (hX i) j₁ j₂

theorem colPref_lt_iff {n : ℕ} (Y : Fin n → Fin n → ℝ) (j i₁ i₂ : Fin n) :
    (colPref Y j).lt i₁ i₂ ↔ Y i₁ j < Y i₂ j ∨ Y i₁ j = Y i₂ j ∧ i₁ < i₂ := by exact Prod.Lex.lt_iff

theorem colPref_le_iff {n : ℕ} (Y : Fin n → Fin n → ℝ) (j i₁ i₂ : Fin n) :
    (colPref Y j).le i₁ i₂ ↔ Y i₁ j < Y i₂ j ∨ Y i₁ j = Y i₂ j ∧ i₁ ≤ i₂ := by exact Prod.Lex.le_iff

/-- When column `fun i ↦ Y i j` is injective, strict preference under `colPref Y j` is equivalent
to strict inequality of scores `Y i₁ j < Y i₂ j`. -/
theorem colPref_lt_iff_of_injective {n : ℕ} {Y : Fin n → Fin n → ℝ} {j : Fin n}
    (hj : Function.Injective (fun i ↦ Y i j)) (i₁ i₂ : Fin n) :
    (colPref Y j).lt i₁ i₂ ↔ Y i₁ j < Y i₂ j := by
  rw [colPref_lt_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ absurd (hj heq) hlt.ne, Or.inl⟩

theorem colPref_lt_iff_of_tieFreeCols {n : ℕ} {Y : Fin n → Fin n → ℝ} (hY : tieFreeCols Y)
    (j i₁ i₂ : Fin n) : (colPref Y j).lt i₁ i₂ ↔ Y i₁ j < Y i₂ j :=
  colPref_lt_iff_of_injective (hY j) i₁ i₂

/-- Under tie-free rows and columns, order-based stability for `(rowPref X, colPref Y, adm)`
coincides with score-based stability `StableMatching.IsScoreStable adm X Y`. -/
theorem isStable_iff_isScoreStable_of_tieFree {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    (hX : tieFreeRows X) (hY : tieFreeCols Y) (adm : Fin n → Fin n → Prop)
    (M : Finset (Fin n × Fin n)) :
    StableMatching.IsStable (rowPref X) (colPref Y) adm M ↔
      StableMatching.IsScoreStable adm X Y M :=
  (StableMatching.isScoreStable_iff_isStable_of_lt_iff (rU := rowPref X) (rV := colPref Y)
    adm X Y (rowPref_lt_iff_of_tieFreeRows hX) (colPref_lt_iff_of_tieFreeCols hY) M).symm

private theorem uniformMeasure_zero_one_prod_diagonal :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) (Set.diagonal ℝ) = 0 := by
  rw [Measure.prod_apply isClosed_diagonal.measurableSet]
  have hzero (x : ℝ) : uniformMeasure 0 1 (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := by
    have hpre : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by ext y; simp [Set.mem_diagonal_iff, eq_comm]
    rw [hpre, uniformMeasure_apply]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left (measure_singleton x))
  simp_rw [hzero]; simp

private theorem ae_mem_Ioc_uniformMeasure_zero_one :
    ∀ᵐ x ∂(uniformMeasure 0 1), x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff, uniformMeasure_apply]
  have hempty : {x : ℝ | x ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Ioc 0 1 = ∅ := Set.compl_inter_self _
  rw [hempty, measure_empty, mul_zero]

/-- Almost everywhere under `constrainedModelLaw n p`, all rows of `X` and all columns of `Y` are
injective. -/
theorem ae_tieFreeRows_and_tieFreeCols (n : ℕ) (p : unitInterval) :
    ∀ᵐ z ∂constrainedModelLaw n p,
      tieFreeRows (Function.curry z.1) ∧ tieFreeCols (Function.curry z.2.1) := by
  have hrows : ∀ᵐ z ∂constrainedModelLaw n p, tieFreeRows (Function.curry z.1) := by
    simp only [tieFreeRows_iff, Function.Injective, Function.curry_apply]
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j₁
    rw [Filter.eventually_all]; intro j₂
    by_cases hne : j₁ = j₂
    · subst hne; exact Filter.Eventually.of_forall fun _ _ ↦ rfl
    · have hab : ((i, j₁) : Fin n × Fin n) ≠ (i, j₂) := fun h ↦ hne (Prod.mk.inj h).2
      have hmp : MeasurePreserving (fun z : ModelSpace n ↦ (z.1 (i, j₁), z.1 (i, j₂)))
          (constrainedModelLaw n p) ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) := by
        rw [constrainedModelLaw_def]
        exact (TauCeti.measurePreserving_eval_pair
          (fun _ : Fin n × Fin n ↦ uniformMeasure 0 1) hab).comp measurePreserving_fst
      rw [ae_iff]
      have hset : {z : ModelSpace n | ¬ (z.1 (i, j₁) = z.1 (i, j₂) → j₁ = j₂)} =
          (fun z : ModelSpace n ↦ (z.1 (i, j₁), z.1 (i, j₂))) ⁻¹' Set.diagonal ℝ := by
        ext z; simp [Set.mem_diagonal_iff, hne]
      rw [hset, hmp.measure_preimage isClosed_diagonal.measurableSet.nullMeasurableSet]
      exact uniformMeasure_zero_one_prod_diagonal
  have hcols : ∀ᵐ z ∂constrainedModelLaw n p, tieFreeCols (Function.curry z.2.1) :=
    (measurePreserving_transposeModel n p).quasiMeasurePreserving.ae hrows
  exact hrows.and hcols

/-- Almost everywhere under `constrainedModelLaw n p`, all rows of `X` and all columns of `Y` are
injective, and every score entry of `X` and `Y` lies in `Set.Ioc (0 : ℝ) 1`. -/
theorem ae_tieFree_constrainedModelLaw (n : ℕ) (p : unitInterval) :
    ∀ᵐ z ∂constrainedModelLaw n p,
      tieFreeRows (Function.curry z.1) ∧ tieFreeCols (Function.curry z.2.1) ∧
      (∀ i j, z.1 (i, j) ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i j, z.2.1 (i, j) ∈ Set.Ioc (0 : ℝ) 1) := by
  have htie := ae_tieFreeRows_and_tieFreeCols n p
  have hX : ∀ᵐ z ∂constrainedModelLaw n p, ∀ i j, z.1 (i, j) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact ((canonicalModel_hasConstrainedModelLaw n p).hasLaw_X i j).ae_iff
      measurableSet_Ioc.mem |>.mpr ae_mem_Ioc_uniformMeasure_zero_one
  have hY : ∀ᵐ z ∂constrainedModelLaw n p, ∀ i j, z.2.1 (i, j) ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact ((canonicalModel_hasConstrainedModelLaw n p).hasLaw_Y i j).ae_iff
      measurableSet_Ioc.mem |>.mpr ae_mem_Ioc_uniformMeasure_zero_one
  filter_upwards [htie, hX, hY] with z hz hXz hYz using ⟨hz.1, hz.2, hXz, hYz⟩

/-! ### 4. Matching Observables and Rural Hospitals Invariance -/

/-- Pairwise admissibility relation encoded by a Boolean matrix `A`. -/
def admRel {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) : Prop := A i j = true

theorem admRel_def {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    admRel A i j ↔ A i j = true := by rfl

@[simp, grind =]
theorem admRel_iff {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    admRel A i j ↔ A i j = true := by rfl

/-- Decidability of `admRel A`. -/
instance instDecidableRelAdmRel {n : ℕ} (A : Fin n → Fin n → Bool) : DecidableRel (admRel A) :=
  fun i j ↦ decidable_of_iff (A i j = true) (admRel_iff A i j).symm

/-- Finset of all stable (possibly partial) matchings for `(X, Y, A)`. -/
noncomputable def stablePartialMatchings {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : Finset (Finset (Fin n × Fin n)) :=
  StableMatching.stableMatchings (rowPref X) (colPref Y) (admRel A)

theorem stablePartialMatchings_def {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    stablePartialMatchings X Y A =
      StableMatching.stableMatchings (rowPref X) (colPref Y) (admRel A) := by rfl

@[simp, grind =]
theorem mem_stablePartialMatchings_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) (M : Finset (Fin n × Fin n)) :
    M ∈ stablePartialMatchings X Y A ↔
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M := by
  rw [stablePartialMatchings_def, StableMatching.mem_stableMatchings_iff]

/-- Every `(X, Y, A)` instance admits at least one stable partial matching. -/
theorem stablePartialMatchings_nonempty {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : (stablePartialMatchings X Y A).Nonempty := by
  rw [stablePartialMatchings_def]
  exact StableMatching.stableMatchings_nonempty (rowPref X) (colPref Y) (admRel A)

/-- Finset of all complete stable matchings (those of cardinality `n`) for `(X, Y, A)`. -/
noncomputable def completeStableMatchings {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : Finset (Finset (Fin n × Fin n)) :=
  (stablePartialMatchings X Y A).filter fun M ↦ M.card = n

theorem completeStableMatchings_def {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    completeStableMatchings X Y A =
      (stablePartialMatchings X Y A).filter fun M ↦ M.card = n := by rfl

@[simp, grind =]
theorem mem_completeStableMatchings_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) (M : Finset (Fin n × Fin n)) :
    M ∈ completeStableMatchings X Y A ↔
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧ M.card = n := by
  rw [completeStableMatchings_def, Finset.mem_filter, mem_stablePartialMatchings_iff]

/-- Total count of complete stable matchings for `(X, Y, A)`. -/
noncomputable def completeStableCount {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (completeStableMatchings X Y A).card

theorem completeStableCount_def {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    completeStableCount X Y A = (completeStableMatchings X Y A).card := by rfl

/-- Size of the stable partial matching delivered by the Gale–Shapley deferred-acceptance
algorithm for `(X, Y, A)`. -/
noncomputable def partialStableSize {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (StableMatching.galeShapley (rowPref X) (colPref Y) (admRel A)).card

theorem partialStableSize_def {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    partialStableSize X Y A =
      (StableMatching.galeShapley (rowPref X) (colPref Y) (admRel A)).card := by rfl

/-- The size of any stable partial matching on `Fin n × Fin n` is at most `n`. -/
theorem partialStableSize_le {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    partialStableSize X Y A ≤ n := by
  rw [partialStableSize_def]
  exact (StableMatching.card_le_left
    ((StableMatching.isStable_iff _ _ _ _).mp
      (StableMatching.isStable_galeShapley (rowPref X) (colPref Y) (admRel A))).1).trans_eq
    (Fintype.card_fin n)

/-- Rural Hospitals cardinality invariance: every stable partial matching for `(X, Y, A)` has
cardinality equal to `partialStableSize X Y A`. -/
theorem partialStableSize_eq_card_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    partialStableSize X Y A = M.card := by
  rw [partialStableSize_def]
  exact StableMatching.card_eq_of_isStable
    (StableMatching.isStable_galeShapley (rowPref X) (colPref Y) (admRel A)) hM

/-- Characterization of `partialStableSize X Y A = k` via existence of a stable partial matching
of cardinality `k`. -/
theorem partialStableSize_eq_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) :
    partialStableSize X Y A = k ↔
      ∃ M : Finset (Fin n × Fin n),
        StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧ M.card = k :=
  ⟨fun hk ↦ ⟨StableMatching.galeShapley (rowPref X) (colPref Y) (admRel A),
      StableMatching.isStable_galeShapley _ _ _, hk⟩,
    fun ⟨_, hM, hk⟩ ↦ (partialStableSize_eq_card_of_isStable hM).trans hk⟩

/-- At least one complete stable matching exists if and only if `partialStableSize X Y A = n`. -/
theorem completeStableCount_pos_iff_partialStableSize_eq {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    0 < completeStableCount X Y A ↔ partialStableSize X Y A = n := by
  rw [completeStableCount_def, Finset.card_pos, Finset.Nonempty, partialStableSize_eq_iff]
  exact exists_congr fun M ↦ mem_completeStableMatchings_iff X Y A M

/-- Minimum total rank of left-side partners among admissible right-side candidates across all
stable partial matchings for `(X, Y, A)`. -/
noncomputable def minTotalRankLeft {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (stablePartialMatchings X Y A).inf' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankLeft (rowPref X) (admRel A))

/-- Maximum total rank of left-side partners among admissible right-side candidates across all
stable partial matchings for `(X, Y, A)`. -/
noncomputable def maxTotalRankLeft {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (stablePartialMatchings X Y A).sup' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankLeft (rowPref X) (admRel A))

/-- Minimum total rank of right-side partners among admissible left-side candidates across all
stable partial matchings for `(X, Y, A)`. -/
noncomputable def minTotalRankRight {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (stablePartialMatchings X Y A).inf' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankRight (colPref Y) (admRel A))

/-- Maximum total rank of right-side partners among admissible left-side candidates across all
stable partial matchings for `(X, Y, A)`. -/
noncomputable def maxTotalRankRight {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : ℕ :=
  (stablePartialMatchings X Y A).sup' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankRight (colPref Y) (admRel A))

theorem minTotalRankLeft_def {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    minTotalRankLeft X Y A = (stablePartialMatchings X Y A).inf'
      (stablePartialMatchings_nonempty X Y A)
      (StableMatching.totalRankLeft (rowPref X) (admRel A)) := by rfl

theorem maxTotalRankLeft_def {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    maxTotalRankLeft X Y A = (stablePartialMatchings X Y A).sup'
      (stablePartialMatchings_nonempty X Y A)
      (StableMatching.totalRankLeft (rowPref X) (admRel A)) := by rfl

theorem minTotalRankRight_def {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    minTotalRankRight X Y A = (stablePartialMatchings X Y A).inf'
      (stablePartialMatchings_nonempty X Y A)
      (StableMatching.totalRankRight (colPref Y) (admRel A)) := by rfl

theorem maxTotalRankRight_def {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool) :
    maxTotalRankRight X Y A = (stablePartialMatchings X Y A).sup'
      (stablePartialMatchings_nonempty X Y A)
      (StableMatching.totalRankRight (colPref Y) (admRel A)) := by rfl

theorem minTotalRankLeft_le_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    minTotalRankLeft X Y A ≤ StableMatching.totalRankLeft (rowPref X) (admRel A) M := by
  rw [minTotalRankLeft_def]
  exact Finset.inf'_le _ ((mem_stablePartialMatchings_iff X Y A M).mpr hM)

theorem le_maxTotalRankLeft_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    StableMatching.totalRankLeft (rowPref X) (admRel A) M ≤ maxTotalRankLeft X Y A := by
  rw [maxTotalRankLeft_def]
  exact Finset.le_sup' _ ((mem_stablePartialMatchings_iff X Y A M).mpr hM)

theorem minTotalRankRight_le_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    minTotalRankRight X Y A ≤ StableMatching.totalRankRight (colPref Y) (admRel A) M := by
  rw [minTotalRankRight_def]
  exact Finset.inf'_le _ ((mem_stablePartialMatchings_iff X Y A M).mpr hM)

theorem le_maxTotalRankRight_of_isStable {n : ℕ} {X Y : Fin n → Fin n → ℝ}
    {A : Fin n → Fin n → Bool} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M) :
    StableMatching.totalRankRight (colPref Y) (admRel A) M ≤ maxTotalRankRight X Y A := by
  rw [maxTotalRankRight_def]
  exact Finset.le_sup' _ ((mem_stablePartialMatchings_iff X Y A M).mpr hM)

theorem minTotalRankLeft_le_maxTotalRankLeft {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : minTotalRankLeft X Y A ≤ maxTotalRankLeft X Y A :=
  let hGS := StableMatching.isStable_galeShapley (rowPref X) (colPref Y) (admRel A)
  (minTotalRankLeft_le_of_isStable hGS).trans (le_maxTotalRankLeft_of_isStable hGS)

theorem minTotalRankRight_le_maxTotalRankRight {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) : minTotalRankRight X Y A ≤ maxTotalRankRight X Y A :=
  let hGS := StableMatching.isStable_galeShapley (rowPref X) (colPref Y) (admRel A)
  (minTotalRankRight_le_of_isStable hGS).trans (le_maxTotalRankRight_of_isStable hGS)

theorem minTotalRankLeft_le_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : minTotalRankLeft X Y A ≤ k ↔ ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      StableMatching.totalRankLeft (rowPref X) (admRel A) M ≤ k := by
  rw [minTotalRankLeft_def, Finset.inf'_le_iff]; simp only [mem_stablePartialMatchings_iff]

theorem le_maxTotalRankLeft_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : k ≤ maxTotalRankLeft X Y A ↔ ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      k ≤ StableMatching.totalRankLeft (rowPref X) (admRel A) M := by
  rw [maxTotalRankLeft_def, Finset.le_sup'_iff]; simp only [mem_stablePartialMatchings_iff]

theorem maxTotalRankLeft_le_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : maxTotalRankLeft X Y A ≤ k ↔ ∀ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M →
      StableMatching.totalRankLeft (rowPref X) (admRel A) M ≤ k := by
  rw [maxTotalRankLeft_def, Finset.sup'_le_iff]; simp only [mem_stablePartialMatchings_iff]

theorem minTotalRankRight_le_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : minTotalRankRight X Y A ≤ k ↔ ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      StableMatching.totalRankRight (colPref Y) (admRel A) M ≤ k := by
  rw [minTotalRankRight_def, Finset.inf'_le_iff]; simp only [mem_stablePartialMatchings_iff]

theorem le_maxTotalRankRight_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : k ≤ maxTotalRankRight X Y A ↔ ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      k ≤ StableMatching.totalRankRight (colPref Y) (admRel A) M := by
  rw [maxTotalRankRight_def, Finset.le_sup'_iff]; simp only [mem_stablePartialMatchings_iff]

theorem maxTotalRankRight_le_iff {n : ℕ} (X Y : Fin n → Fin n → ℝ) (A : Fin n → Fin n → Bool)
    (k : ℕ) : maxTotalRankRight X Y A ≤ k ↔ ∀ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M →
      StableMatching.totalRankRight (colPref Y) (admRel A) M ≤ k := by
  rw [maxTotalRankRight_def, Finset.sup'_le_iff]; simp only [mem_stablePartialMatchings_iff]

theorem exists_isStable_totalRankLeft_eq_min {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      StableMatching.totalRankLeft (rowPref X) (admRel A) M = minTotalRankLeft X Y A := by
  rw [minTotalRankLeft_def]
  obtain ⟨M, hM, heq⟩ := Finset.exists_mem_eq_inf' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankLeft (rowPref X) (admRel A))
  exact ⟨M, (mem_stablePartialMatchings_iff X Y A M).mp hM, heq.symm⟩

theorem exists_isStable_totalRankLeft_eq_max {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    ∃ M : Finset (Fin n × Fin n),
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M ∧
      StableMatching.totalRankLeft (rowPref X) (admRel A) M = maxTotalRankLeft X Y A := by
  rw [maxTotalRankLeft_def]
  obtain ⟨M, hM, heq⟩ := Finset.exists_mem_eq_sup' (stablePartialMatchings_nonempty X Y A)
    (StableMatching.totalRankLeft (rowPref X) (admRel A))
  exact ⟨M, (mem_stablePartialMatchings_iff X Y A M).mp hM, heq.symm⟩

/-- Left-optimality of Gale–Shapley: `minTotalRankLeft` equals the left total rank of the
Gale–Shapley stable matching. -/
theorem minTotalRankLeft_eq_galeShapley {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    minTotalRankLeft X Y A =
      StableMatching.totalRankLeft (rowPref X) (admRel A)
        (StableMatching.galeShapley (rowPref X) (colPref Y) (admRel A)) := by
  refine le_antisymm
    (minTotalRankLeft_le_of_isStable (StableMatching.isStable_galeShapley _ _ _)) ?_
  rw [minTotalRankLeft_def]
  exact Finset.le_inf' _ _ fun M hM ↦
    StableMatching.totalRankLeft_galeShapley_le ((mem_stablePartialMatchings_iff X Y A M).mp hM)

/-- Right-pessimality of Gale–Shapley: `maxTotalRankRight` equals the right total rank of the
Gale–Shapley stable matching. -/
theorem maxTotalRankRight_eq_galeShapley {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) :
    maxTotalRankRight X Y A =
      StableMatching.totalRankRight (colPref Y) (admRel A)
        (StableMatching.galeShapley (rowPref X) (colPref Y) (admRel A)) := by
  refine le_antisymm ?_
    (le_maxTotalRankRight_of_isStable (StableMatching.isStable_galeShapley _ _ _))
  rw [maxTotalRankRight_def]
  exact Finset.sup'_le _ _ fun M hM ↦
    StableMatching.totalRankRight_le_galeShapley ((mem_stablePartialMatchings_iff X Y A M).mp hM)

/-! ### 5. Transpose Identities for Total Ranks and Measurability of Observables -/

private theorem isStable_transpose_image_swap {n : ℕ} (X Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) (M : Finset (Fin n × Fin n)) :
    StableMatching.IsStable (rowPref fun i j ↦ Y j i) (colPref fun i j ↦ X j i)
        (admRel fun i j ↦ A j i) (M.image Prod.swap) ↔
      StableMatching.IsStable (rowPref X) (colPref Y) (admRel A) M := by
  have hrU : rowPref (fun i j ↦ Y j i) = colPref Y := rfl
  have hrV : colPref (fun i j ↦ X j i) = rowPref X := rfl
  have hadm : admRel (fun i j ↦ A j i) = fun j i ↦ admRel A i j := rfl
  rw [hrU, hrV, hadm]
  have hmem (u v : Fin n) : (v, u) ∈ M.image Prod.swap ↔ (u, v) ∈ M := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab,
      fun h ↦ ⟨(u, v), h, rfl⟩⟩
  rw [StableMatching.isStable_iff, StableMatching.isStable_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [StableMatching.isMatching_iff, hmem]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun u v₁ v₂ ↦ h₂ v₁ v₂ u, fun u₁ u₂ v ↦ h₁ v u₁ u₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun v u₁ u₂ ↦ h₂ u₁ u₂ v, fun v₁ v₂ u ↦ h₁ u v₁ v₂⟩⟩
  · simp only [StableMatching.isAdmissible_iff, hmem]
    exact ⟨fun h u v huv ↦ h v u huv, fun h v u hvu ↦ h u v hvu⟩
  · refine ⟨fun h u v hb ↦ h v u ?_, fun h v u hb ↦ h u v ?_⟩
    · rw [StableMatching.isBlocking_iff] at hb ⊢
      exact ⟨hb.1, mt (hmem u v).mp hb.2.1, fun u' hu' ↦ hb.2.2.2 u' ((hmem u' v).mp hu'),
        fun v' hv' ↦ hb.2.2.1 v' ((hmem u v').mp hv')⟩
    · rw [StableMatching.isBlocking_iff] at hb ⊢
      exact ⟨hb.1, mt (hmem u v).mpr hb.2.1, fun v' hv' ↦ hb.2.2.2 v' ((hmem u v').mpr hv'),
        fun u' hu' ↦ hb.2.2.1 u' ((hmem u' v).mpr hu')⟩

private theorem totalRankLeft_transpose_image_swap {n : ℕ} (Y : Fin n → Fin n → ℝ)
    (A : Fin n → Fin n → Bool) (M : Finset (Fin n × Fin n)) :
    StableMatching.totalRankLeft (rowPref fun i j ↦ Y j i) (admRel fun i j ↦ A j i)
        (M.image Prod.swap) =
      StableMatching.totalRankRight (colPref Y) (admRel A) M := by
  rw [StableMatching.totalRankLeft_def, StableMatching.totalRankRight_def,
    Finset.card_image_of_injective M Prod.swap_injective,
    Finset.sum_image fun _ _ _ _ h ↦ Prod.swap_injective h]
  refine congrArg (M.card + ·) (Finset.sum_congr rfl fun e _ ↦ congrArg Finset.card ?_)
  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- Pointwise identity `minTotalRankLeft (Yᵀ) (Xᵀ) (Aᵀ) = minTotalRankRight X Y A`. -/
theorem minTotalRankLeft_transposeModel (n : ℕ) (z : ModelSpace n) :
    minTotalRankLeft (Function.curry (transposeModel n z).1)
        (Function.curry (transposeModel n z).2.1) (Function.curry (transposeModel n z).2.2) =
      minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  set X := Function.curry z.1; set Y := Function.curry z.2.1; set A := Function.curry z.2.2
  change minTotalRankLeft (fun i j ↦ Y j i) (fun i j ↦ X j i) (fun i j ↦ A j i) =
    minTotalRankRight X Y A
  refine le_antisymm ?_ ?_
  · rw [minTotalRankRight_def]
    refine Finset.le_inf' _ _ fun M hM ↦ ?_
    have hM' := (isStable_transpose_image_swap X Y A M).mpr
      ((mem_stablePartialMatchings_iff X Y A M).mp hM)
    exact (minTotalRankLeft_le_of_isStable hM').trans_eq (totalRankLeft_transpose_image_swap Y A M)
  · rw [minTotalRankLeft_def]
    refine Finset.le_inf' _ _ fun M' hM' ↦ ?_
    have himg : (M'.image Prod.swap).image Prod.swap = M' := by ext ⟨a, b⟩; simp [Finset.mem_image]
    have hstab : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A)
        (M'.image Prod.swap) := by
      rw [← isStable_transpose_image_swap, himg]
      exact (mem_stablePartialMatchings_iff (fun i j ↦ Y j i) (fun i j ↦ X j i)
        (fun i j ↦ A j i) M').mp hM'
    calc minTotalRankRight X Y A
        ≤ StableMatching.totalRankRight (colPref Y) (admRel A) (M'.image Prod.swap) :=
          minTotalRankRight_le_of_isStable hstab
      _ = StableMatching.totalRankLeft (rowPref fun i j ↦ Y j i) (admRel fun i j ↦ A j i) M' := by
          rw [← totalRankLeft_transpose_image_swap Y A, himg]

/-- Pointwise identity `maxTotalRankLeft (Yᵀ) (Xᵀ) (Aᵀ) = maxTotalRankRight X Y A`. -/
theorem maxTotalRankLeft_transposeModel (n : ℕ) (z : ModelSpace n) :
    maxTotalRankLeft (Function.curry (transposeModel n z).1)
        (Function.curry (transposeModel n z).2.1) (Function.curry (transposeModel n z).2.2) =
      maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  set X := Function.curry z.1; set Y := Function.curry z.2.1; set A := Function.curry z.2.2
  change maxTotalRankLeft (fun i j ↦ Y j i) (fun i j ↦ X j i) (fun i j ↦ A j i) =
    maxTotalRankRight X Y A
  refine le_antisymm ?_ ?_
  · rw [maxTotalRankLeft_def]
    refine Finset.sup'_le _ _ fun M' hM' ↦ ?_
    have himg : (M'.image Prod.swap).image Prod.swap = M' := by ext ⟨a, b⟩; simp [Finset.mem_image]
    have hstab : StableMatching.IsStable (rowPref X) (colPref Y) (admRel A)
        (M'.image Prod.swap) := by
      rw [← isStable_transpose_image_swap, himg]
      exact (mem_stablePartialMatchings_iff (fun i j ↦ Y j i) (fun i j ↦ X j i)
        (fun i j ↦ A j i) M').mp hM'
    calc StableMatching.totalRankLeft (rowPref fun i j ↦ Y j i) (admRel fun i j ↦ A j i) M'
        = StableMatching.totalRankRight (colPref Y) (admRel A) (M'.image Prod.swap) := by
          rw [← totalRankLeft_transpose_image_swap Y A, himg]
      _ ≤ maxTotalRankRight X Y A := le_maxTotalRankRight_of_isStable hstab
  · rw [maxTotalRankRight_def]
    refine Finset.sup'_le _ _ fun M hM ↦ ?_
    have hM' := (isStable_transpose_image_swap X Y A M).mpr
      ((mem_stablePartialMatchings_iff X Y A M).mp hM)
    exact (totalRankLeft_transpose_image_swap Y A M).symm.trans_le
      (le_maxTotalRankLeft_of_isStable hM')

private theorem measurableSet_rowPref_lt (n : ℕ) (i j₁ j₂ : Fin n) :
    MeasurableSet {z : ModelSpace n | (rowPref (Function.curry z.1) i).lt j₁ j₂} := by
  have hm₁ : Measurable fun z : ModelSpace n ↦ z.1 (i, j₁) :=
    (measurable_pi_apply (i, j₁)).comp measurable_fst
  have hm₂ : Measurable fun z : ModelSpace n ↦ z.1 (i, j₂) :=
    (measurable_pi_apply (i, j₂)).comp measurable_fst
  have hset : {z : ModelSpace n | (rowPref (Function.curry z.1) i).lt j₁ j₂} =
      {z | z.1 (i, j₁) < z.1 (i, j₂)} ∪
        ({z | z.1 (i, j₁) = z.1 (i, j₂)} ∩ {z | j₁ < j₂}) := by
    ext z; simp [rowPref_lt_iff, Function.curry_apply]
  rw [hset]
  exact (measurableSet_lt hm₁ hm₂).union
    ((measurableSet_eq_fun hm₁ hm₂).inter (MeasurableSet.const _))

private theorem measurableSet_colPref_lt (n : ℕ) (j i₁ i₂ : Fin n) :
    MeasurableSet {z : ModelSpace n | (colPref (Function.curry z.2.1) j).lt i₁ i₂} :=
  measurable_transposeModel n (measurableSet_rowPref_lt n j i₁ i₂)

private theorem measurableSet_admRel (n : ℕ) (i j : Fin n) :
    MeasurableSet {z : ModelSpace n | admRel (Function.curry z.2.2) i j} := by
  have hset : {z : ModelSpace n | admRel (Function.curry z.2.2) i j} =
      ((fun f : Fin n × Fin n → Bool ↦ f (i, j)) ∘ Prod.snd ∘ Prod.snd) ⁻¹' {true} := by
    ext z; simp
  rw [hset]
  exact ((measurable_pi_apply (i, j)).comp (measurable_snd.comp measurable_snd))
    (measurableSet_singleton true)

/-- For any fixed candidate matching `M`, the stability event on `ModelSpace n` is measurable. -/
theorem measurableSet_isStable (n : ℕ) (M : Finset (Fin n × Fin n)) :
    MeasurableSet {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M} := by
  have hset : {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M} =
      {z | StableMatching.IsMatching M} ∩
        ((⋂ u : Fin n, ⋂ v : Fin n,
          {z | (u, v) ∈ M}ᶜ ∪ {z | admRel (Function.curry z.2.2) u v}) ∩
         (⋂ u : Fin n, ⋂ v : Fin n,
          ({z | admRel (Function.curry z.2.2) u v} ∩
           ({z | (u, v) ∉ M} ∩
            ((⋂ v' : Fin n, {z | (u, v') ∈ M}ᶜ ∪
              {z | (rowPref (Function.curry z.1) u).lt v v'}) ∩
             (⋂ u' : Fin n, {z | (u', v) ∈ M}ᶜ ∪
              {z | (colPref (Function.curry z.2.1) v).lt u u'}))))ᶜ)) := by
    ext z
    simp [StableMatching.isStable_iff, StableMatching.isAdmissible_iff,
      StableMatching.isBlocking_iff, imp_iff_not_or]
  rw [hset]
  refine (MeasurableSet.const _).inter ((MeasurableSet.iInter fun u ↦
    MeasurableSet.iInter fun v ↦
      (MeasurableSet.const _).compl.union (measurableSet_admRel n u v)).inter
    (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_))
  exact ((measurableSet_admRel n u v).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.iInter fun v' ↦ (MeasurableSet.const _).compl.union
        (measurableSet_rowPref_lt n u v v')).inter
     (MeasurableSet.iInter fun u' ↦ (MeasurableSet.const _).compl.union
        (measurableSet_colPref_lt n v u u'))))).compl

/-- Measurability of `StableMatching.totalRankLeft` on `ModelSpace n` for any fixed `M`. -/
theorem measurable_totalRankLeft (n : ℕ) (M : Finset (Fin n × Fin n)) :
    Measurable fun z : ModelSpace n ↦
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) M := by
  have hrew : (fun z : ModelSpace n ↦
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) M) =
      fun z ↦ M.card + ∑ e ∈ M, ∑ v : Fin n,
        @ite _ (admRel (Function.curry z.2.2) e.1 v ∧
          (rowPref (Function.curry z.1) e.1).lt v e.2) (Classical.propDecidable _) 1 0 := by
    funext z; rw [StableMatching.totalRankLeft_def]
    refine congrArg (M.card + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by congr
  rw [hrew]
  refine measurable_const.add (Finset.measurable_sum M fun e _ ↦
    Finset.measurable_sum Finset.univ fun v _ ↦ ?_)
  exact measurable_const.ite
    ((measurableSet_admRel n e.1 v).inter (measurableSet_rowPref_lt n e.1 v e.2)) measurable_const

/-- Measurability of `StableMatching.totalRankRight` on `ModelSpace n` for any fixed `M`. -/
theorem measurable_totalRankRight (n : ℕ) (M : Finset (Fin n × Fin n)) :
    Measurable fun z : ModelSpace n ↦
      StableMatching.totalRankRight (colPref (Function.curry z.2.1))
        (admRel (Function.curry z.2.2)) M := by
  have hcomp : (fun z : ModelSpace n ↦
      StableMatching.totalRankRight (colPref (Function.curry z.2.1))
        (admRel (Function.curry z.2.2)) M) =
      (fun z : ModelSpace n ↦ StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) (M.image Prod.swap)) ∘ transposeModel n := by
    funext z; exact (totalRankLeft_transpose_image_swap _ _ M).symm
  rw [hcomp]
  exact (measurable_totalRankLeft n (M.image Prod.swap)).comp (measurable_transposeModel n)

private theorem measurable_nat_of_measurableSet_eq {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (h : ∀ k : ℕ, MeasurableSet {x | f x = k}) : Measurable f := by
  classical
  intro s _
  have hpre : f ⁻¹' s = ⋃ k : ℕ, if k ∈ s then {x | f x = k} else ∅ := by ext x; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ by split_ifs; exacts [h k, MeasurableSet.empty]

private theorem measurable_nat_of_measurableSet_le {α : Type*} [MeasurableSpace α] {f : α → ℕ}
    (h : ∀ k : ℕ, MeasurableSet {x | f x ≤ k}) : Measurable f := by
  refine measurable_nat_of_measurableSet_eq fun k ↦ ?_
  cases k with
  | zero =>
    have : {x | f x = 0} = {x | f x ≤ 0} := by ext x; simp
    rw [this]; exact h 0
  | succ k =>
    have : {x | f x = k + 1} = {x | f x ≤ k + 1} \ {x | f x ≤ k} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
    rw [this]; exact (h (k + 1)).diff (h k)

/-- Measurability of `completeStableCount` on `ModelSpace n`. -/
theorem measurable_completeStableCount (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      completeStableCount (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  have hrew : (fun z : ModelSpace n ↦
      completeStableCount (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)) =
      fun z ↦ ∑ M : Finset (Fin n × Fin n),
        @ite _ (StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧ M.card = n)
          (Classical.propDecidable _) 1 0 := by
    funext z
    rw [completeStableCount_def, completeStableMatchings_def, stablePartialMatchings_def,
      StableMatching.stableMatchings_def, Finset.filter_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr
  rw [hrew]
  exact Finset.measurable_sum Finset.univ fun M _ ↦ measurable_const.ite
    ((measurableSet_isStable n M).inter (MeasurableSet.const _)) measurable_const

/-- Measurability of `partialStableSize` on `ModelSpace n`. -/
theorem measurable_partialStableSize (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  refine measurable_nat_of_measurableSet_eq fun k ↦ ?_
  have hset : {z : ModelSpace n |
      partialStableSize (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) = k} =
      ⋃ M : Finset (Fin n × Fin n),
        {z | StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M} ∩
          {z | M.card = k} := by
    ext z; simp [partialStableSize_eq_iff]
  rw [hset]
  exact MeasurableSet.iUnion fun M ↦ (measurableSet_isStable n M).inter (MeasurableSet.const _)

/-- Measurability of `minTotalRankLeft` on `ModelSpace n`. -/
theorem measurable_minTotalRankLeft (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  refine measurable_nat_of_measurableSet_le fun k ↦ ?_
  have hset : {z : ModelSpace n |
      minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤ k} =
      ⋃ M : Finset (Fin n × Fin n),
        {z | StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M} ∩
          (fun z : ModelSpace n ↦ StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M) ⁻¹' Set.Iic k := by
    ext z; simp [minTotalRankLeft_le_iff]
  rw [hset]
  exact MeasurableSet.iUnion fun M ↦
    (measurableSet_isStable n M).inter (measurable_totalRankLeft n M measurableSet_Iic)

/-- Measurability of `maxTotalRankLeft` on `ModelSpace n`. -/
theorem measurable_maxTotalRankLeft (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  refine measurable_nat_of_measurableSet_le fun k ↦ ?_
  have hset : {z : ModelSpace n |
      maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) ≤ k} =
      ⋂ M : Finset (Fin n × Fin n),
        {z | StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M}ᶜ ∪
          (fun z : ModelSpace n ↦ StableMatching.totalRankLeft (rowPref (Function.curry z.1))
            (admRel (Function.curry z.2.2)) M) ⁻¹' Set.Iic k := by
    ext z; simp [maxTotalRankLeft_le_iff, imp_iff_not_or]
  rw [hset]
  exact MeasurableSet.iInter fun M ↦
    (measurableSet_isStable n M).compl.union (measurable_totalRankLeft n M measurableSet_Iic)

/-- Measurability of `minTotalRankRight` on `ModelSpace n`. -/
theorem measurable_minTotalRankRight (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  have hcomp : (fun z : ModelSpace n ↦
      minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)) =
      (fun z : ModelSpace n ↦
        minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)) ∘
      transposeModel n := by funext z; exact (minTotalRankLeft_transposeModel n z).symm
  rw [hcomp]; exact (measurable_minTotalRankLeft n).comp (measurable_transposeModel n)

/-- Measurability of `maxTotalRankRight` on `ModelSpace n`. -/
theorem measurable_maxTotalRankRight (n : ℕ) :
    Measurable fun z : ModelSpace n ↦
      maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2) := by
  have hcomp : (fun z : ModelSpace n ↦
      maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)) =
      (fun z : ModelSpace n ↦
        maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)) ∘
      transposeModel n := by funext z; exact (maxTotalRankLeft_transposeModel n z).symm
  rw [hcomp]; exact (measurable_maxTotalRankLeft n).comp (measurable_transposeModel n)

/-- Side symmetry of extreme total ranks: under `constrainedModelLaw n p`, the left extreme rank
pair `(minTotalRankLeft, maxTotalRankLeft)` has the exact same joint distribution as the right
extreme rank pair `(minTotalRankRight, maxTotalRankRight)`. -/
theorem identDistrib_totalRankLeft_right (n : ℕ) (p : unitInterval) :
    IdentDistrib
      (fun z : ModelSpace n ↦
        (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)))
      (fun z : ModelSpace n ↦
        (minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2)))
      (constrainedModelLaw n p) (constrainedModelLaw n p) := by
  have hmL := (measurable_minTotalRankLeft n).prodMk (measurable_maxTotalRankLeft n)
  have hmR := (measurable_minTotalRankRight n).prodMk (measurable_maxTotalRankRight n)
  refine ⟨hmL.aemeasurable, hmR.aemeasurable, ?_⟩
  have hcomp : (fun z : ModelSpace n ↦
      (minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
       maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2))) =
      (fun z : ModelSpace n ↦
        (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2))) ∘
      transposeModel n := by
    funext z
    exact Prod.ext (minTotalRankLeft_transposeModel n z).symm
      (maxTotalRankLeft_transposeModel n z).symm
  rw [hcomp, ← Measure.map_map hmL (measurable_transposeModel n),
    (measurePreserving_transposeModel n p).map_eq]

/-! ### 6. Canonical Expectations, Transfer Lemmas, and Diagonal Partial Matchings -/

/-- Expected number of complete stable matchings under `constrainedModelLaw n p`. -/
noncomputable def expectedCompleteStableCount (n : ℕ) (p : unitInterval) : ℝ :=
  ∫ z, (completeStableCount (Function.curry z.1) (Function.curry z.2.1)
    (Function.curry z.2.2) : ℝ) ∂(constrainedModelLaw n p)

theorem expectedCompleteStableCount_def (n : ℕ) (p : unitInterval) :
    expectedCompleteStableCount n p =
      ∫ z, (completeStableCount (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) ∂(constrainedModelLaw n p) := by rfl

theorem expectedCompleteStableCount_nonneg (n : ℕ) (p : unitInterval) :
    0 ≤ expectedCompleteStableCount n p := by
  rw [expectedCompleteStableCount_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Transfer of `expectedCompleteStableCount` to any probability space `(Ω, P)` satisfying
`HasConstrainedModelLaw P X Y A p`. -/
theorem HasConstrainedModelLaw.integral_completeStableCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) :
    (∫ ω, (completeStableCount (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω) : ℝ) ∂P) = expectedCompleteStableCount n p := by
  have hm : Measurable fun z : ModelSpace n ↦
      (completeStableCount (Function.curry z.1) (Function.curry z.2.1)
        (Function.curry z.2.2) : ℝ) :=
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_completeStableCount n)
  rw [expectedCompleteStableCount_def, ← h.hasLaw.integral_comp hm.aestronglyMeasurable]
  rfl

/-- Transfer of probabilities of `partialStableSize` events from `(Ω, P)` to
`constrainedModelLaw n p`. -/
theorem HasConstrainedModelLaw.measureReal_partialStableSize_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) (s : Set ℕ) :
    P.real {ω | partialStableSize (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω) ∈ s} =
      (constrainedModelLaw n p).real {z | partialStableSize (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ∈ s} :=
  h.hasLaw.measureReal_eq (measurable_partialStableSize n MeasurableSet.of_discrete)

/-- Transfer of probabilities of `minTotalRankLeft` events from `(Ω, P)` to
`constrainedModelLaw n p`. -/
theorem HasConstrainedModelLaw.measureReal_minTotalRankLeft_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) (s : Set ℕ) :
    P.real {ω | minTotalRankLeft (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω) ∈ s} =
      (constrainedModelLaw n p).real {z | minTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ∈ s} :=
  h.hasLaw.measureReal_eq (measurable_minTotalRankLeft n MeasurableSet.of_discrete)

/-- Transfer of probabilities of `maxTotalRankLeft` events from `(Ω, P)` to
`constrainedModelLaw n p`. -/
theorem HasConstrainedModelLaw.measureReal_maxTotalRankLeft_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) (s : Set ℕ) :
    P.real {ω | maxTotalRankLeft (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω) ∈ s} =
      (constrainedModelLaw n p).real {z | maxTotalRankLeft (Function.curry z.1)
        (Function.curry z.2.1) (Function.curry z.2.2) ∈ s} :=
  h.hasLaw.measureReal_eq (measurable_maxTotalRankLeft n MeasurableSet.of_discrete)

/-- Transfer of joint probabilities of `(minTotalRankLeft, maxTotalRankLeft)` events from `(Ω, P)`
to `constrainedModelLaw n p`. -/
theorem HasConstrainedModelLaw.measureReal_totalRankLeft_pair_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) (s : Set (ℕ × ℕ)) :
    P.real {ω | (minTotalRankLeft (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω) (fun i j ↦ A i j ω),
      maxTotalRankLeft (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω) (fun i j ↦ A i j ω)) ∈ s} =
      (constrainedModelLaw n p).real {z |
        (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2))
          ∈ s} :=
  h.hasLaw.measureReal_eq (((measurable_minTotalRankLeft n).prodMk (measurable_maxTotalRankLeft n))
    MeasurableSet.of_discrete)

/-- Transfer of joint probabilities of `(minTotalRankRight, maxTotalRankRight)` events to the
canonical `(minTotalRankLeft, maxTotalRankLeft)` law via side symmetry. -/
theorem HasConstrainedModelLaw.measureReal_totalRankRight_pair_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X Y : Fin n → Fin n → Ω → ℝ} {A : Fin n → Fin n → Ω → Bool}
    {p : unitInterval} (h : HasConstrainedModelLaw P X Y A p) (s : Set (ℕ × ℕ)) :
    P.real {ω | (minTotalRankRight (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω) (fun i j ↦ A i j ω),
      maxTotalRankRight (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω) (fun i j ↦ A i j ω)) ∈ s} =
      (constrainedModelLaw n p).real {z |
        (minTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankLeft (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2))
          ∈ s} := by
  have h₁ : P.real {ω | (minTotalRankRight (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω), maxTotalRankRight (fun i j ↦ X i j ω) (fun i j ↦ Y i j ω)
      (fun i j ↦ A i j ω)) ∈ s} =
      (constrainedModelLaw n p).real {z |
        (minTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2),
         maxTotalRankRight (Function.curry z.1) (Function.curry z.2.1) (Function.curry z.2.2))
          ∈ s} :=
    h.hasLaw.measureReal_eq (((measurable_minTotalRankRight n).prodMk
      (measurable_maxTotalRankRight n)) MeasurableSet.of_discrete)
  rw [h₁]
  exact congrArg ENNReal.toReal ((identDistrib_totalRankLeft_right n p).symm.measure_mem_eq
    (s := s) MeasurableSet.of_discrete)

/-- Canonical diagonal partial matching of size `ℓ ≤ n` pairing `(i, i)` for `0 ≤ i < ℓ`. -/
def diagPartialMatching (n ℓ : ℕ) (hℓ : ℓ ≤ n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i : Fin ℓ ↦ (Fin.castLE hℓ i, Fin.castLE hℓ i)

theorem diagPartialMatching_def (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    diagPartialMatching n ℓ hℓ =
      Finset.univ.image fun i : Fin ℓ ↦ (Fin.castLE hℓ i, Fin.castLE hℓ i) := by rfl

@[simp, grind =]
theorem mem_diagPartialMatching_iff (n ℓ : ℕ) (hℓ : ℓ ≤ n) (e : Fin n × Fin n) :
    e ∈ diagPartialMatching n ℓ hℓ ↔ e.1 = e.2 ∧ (e.1 : ℕ) < ℓ := by
  rw [diagPartialMatching_def, Finset.mem_image]
  refine ⟨fun ⟨i, _, heq⟩ ↦ ?_, fun ⟨heq, hlt⟩ ↦ ?_⟩
  · rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact ⟨h1.symm.trans h2, by rw [← h1]; exact i.isLt⟩
  · exact ⟨⟨e.1, hlt⟩, Finset.mem_univ _, Prod.ext rfl heq⟩

/-- `diagPartialMatching n ℓ hℓ` is a valid matching on `Fin n × Fin n`. -/
theorem isMatching_diagPartialMatching (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    StableMatching.IsMatching (diagPartialMatching n ℓ hℓ) := by
  rw [StableMatching.isMatching_iff]
  refine ⟨fun u v₁ v₂ hv₁ hv₂ ↦ ?_, fun u₁ u₂ v hu₁ hu₂ ↦ ?_⟩
  · rw [mem_diagPartialMatching_iff] at hv₁ hv₂; exact hv₁.1.symm.trans hv₂.1
  · rw [mem_diagPartialMatching_iff] at hu₁ hu₂; exact hu₁.1.trans hu₂.1.symm

/-- `diagPartialMatching n ℓ hℓ` has cardinality `ℓ`. -/
@[simp]
theorem card_diagPartialMatching (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    (diagPartialMatching n ℓ hℓ).card = ℓ := by
  rw [diagPartialMatching_def, Finset.card_image_of_injective]
  · exact Finset.card_fin ℓ
  · exact fun _ _ h ↦ Fin.castLE_injective hℓ (Prod.mk.inj h).1

/-- Relabeling of a matching `M` by `(σ, τ) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)`. -/
def permMatching {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (M : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  M.image (Equiv.prodCongr σ τ)

theorem permMatching_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (M : Finset (Fin n × Fin n)) :
    permMatching σ τ M = M.image (Equiv.prodCongr σ τ) := by rfl

@[simp, grind =]
theorem mem_permMatching_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (M : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) :
    e ∈ permMatching σ τ M ↔ (σ.symm e.1, τ.symm e.2) ∈ M := by
  rw [permMatching_def, Finset.mem_image]
  refine ⟨fun ⟨⟨a, b⟩, hab, heq⟩ ↦ ?_, fun h ↦ ⟨(σ.symm e.1, τ.symm e.2), h, by simp⟩⟩
  rcases Prod.mk.inj heq with ⟨ha, hb⟩
  rwa [← ha, ← hb, σ.symm_apply_apply, τ.symm_apply_apply]

/-- Every matching `M` on `Fin n × Fin n` is a permutation relabeling of
`diagPartialMatching n M.card hℓ`. -/
theorem exists_perm_eq_diagPartialMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsMatching M)
    (hℓ : M.card ≤ n := (StableMatching.card_le_left hM).trans_eq (Fintype.card_fin n)) :
    ∃ σ τ : Equiv.Perm (Fin n), permMatching σ τ (diagPartialMatching n M.card hℓ) = M := by
  induction M using Finset.induction_on with
  | empty => exact ⟨1, 1, by ext e; simp⟩
  | @insert e₀ M' hnot ih =>
    rcases e₀ with ⟨u, v⟩
    have hcard_ins : (insert (u, v) M').card = M'.card + 1 := Finset.card_insert_of_notMem hnot
    have hℓ_succ : M'.card + 1 ≤ n := hcard_ins ▸ hℓ
    have hM' : StableMatching.IsMatching M' :=
      StableMatching.isMatching_subset (Finset.subset_insert _ _) hM
    have hℓ' : M'.card ≤ n := Nat.le_of_succ_le hℓ_succ
    obtain ⟨σ', τ', hστ'⟩ := ih hM' hℓ'
    let i₀ : Fin n := ⟨M'.card, Nat.lt_of_succ_le hℓ_succ⟩
    have hu_ne (i : Fin M'.card) : σ'.symm u ≠ Fin.castLE hℓ' i := fun heq ↦ by
      have hmem : (u, τ' (Fin.castLE hℓ' i)) ∈
          permMatching σ' τ' (diagPartialMatching n M'.card hℓ') := by
        rw [mem_permMatching_iff]; simp [heq, i.isLt]
      rw [hστ'] at hmem
      have hv_eq := ((StableMatching.isMatching_iff _).mp hM).1 u (τ' (Fin.castLE hℓ' i)) v
        (Finset.mem_insert_of_mem hmem) (Finset.mem_insert_self _ _)
      exact hnot (hv_eq ▸ hmem)
    have hv_ne (i : Fin M'.card) : τ'.symm v ≠ Fin.castLE hℓ' i := fun heq ↦ by
      have hmem : (σ' (Fin.castLE hℓ' i), v) ∈
          permMatching σ' τ' (diagPartialMatching n M'.card hℓ') := by
        rw [mem_permMatching_iff]; simp [heq, i.isLt]
      rw [hστ'] at hmem
      have hu_eq := ((StableMatching.isMatching_iff _).mp hM).2 (σ' (Fin.castLE hℓ' i)) u v
        (Finset.mem_insert_of_mem hmem) (Finset.mem_insert_self _ _)
      exact hnot (hu_eq ▸ hmem)
    let σ : Equiv.Perm (Fin n) := (Equiv.swap i₀ (σ'.symm u)).trans σ'
    let τ : Equiv.Perm (Fin n) := (Equiv.swap i₀ (τ'.symm v)).trans τ'
    have hlt_i₀ (i : Fin M'.card) : Fin.castLE hℓ' i ≠ i₀ :=
      Fin.ne_of_lt (show (Fin.castLE hℓ' i : ℕ) < (i₀ : ℕ) from i.isLt)
    have hσ_lt (i : Fin M'.card) : σ (Fin.castLE hℓ' i) = σ' (Fin.castLE hℓ' i) := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne (hlt_i₀ i) (hu_ne i).symm]
    have hτ_lt (i : Fin M'.card) : τ (Fin.castLE hℓ' i) = τ' (Fin.castLE hℓ' i) := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne (hlt_i₀ i) (hv_ne i).symm]
    refine ⟨σ, τ, ?_⟩
    have hdiag_split : diagPartialMatching n (insert (u, v) M').card hℓ =
        insert (i₀, i₀) (diagPartialMatching n M'.card hℓ') := by
      ext ⟨a, b⟩
      simp only [mem_diagPartialMatching_iff, hcard_ins, Finset.mem_insert, Prod.mk.injEq,
        Nat.lt_succ_iff_lt_or_eq]
      refine ⟨fun ⟨hab, hle⟩ ↦ hle.elim (fun hlt' ↦ .inr ⟨hab, hlt'⟩) fun heq' ↦
          .inl ⟨Fin.ext heq', Fin.ext (hab.symm ▸ heq')⟩,
        fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨ha.trans hb.symm, .inr (congrArg Fin.val ha)⟩)
          fun ⟨hab, hlt'⟩ ↦ ⟨hab, .inl hlt'⟩⟩
    rw [permMatching_def, hdiag_split, Finset.image_insert]
    have himg_i₀ : Equiv.prodCongr σ τ (i₀, i₀) = (u, v) := by simp [σ, τ]
    have himg_rest : (diagPartialMatching n M'.card hℓ').image (Equiv.prodCongr σ τ) = M' := by
      refine (Finset.image_congr fun e he ↦ ?_).trans hστ'
      rw [Finset.mem_coe, diagPartialMatching_def, Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact Prod.ext (hσ_lt i) (hτ_lt i)
    rw [himg_i₀, himg_rest]

private theorem isScoreStable_permModel_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (z : ModelSpace n)
    (M : Finset (Fin n × Fin n)) :
    StableMatching.IsScoreStable (admRel (Function.curry (permModel σ τ z).2.2))
        (Function.curry (permModel σ τ z).1) (Function.curry (permModel σ τ z).2.1) M ↔
      StableMatching.IsScoreStable (admRel (Function.curry z.2.2))
        (Function.curry z.1) (Function.curry z.2.1) (permMatching σ τ M) := by
  simp only [StableMatching.isScoreStable_iff, StableMatching.isMatching_iff,
    StableMatching.isAdmissible_iff, StableMatching.isScoreBlocking_iff, mem_permMatching_iff,
    permModel_def, Function.curry_apply, admRel_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact and_congr
      ⟨fun h u v₁ v₂ hv₁ hv₂ ↦ τ.symm.injective (h (σ.symm u) _ _ hv₁ hv₂),
       fun h u v₁ v₂ hv₁ hv₂ ↦ by
         simpa using congrArg τ.symm (h (σ u) (τ v₁) (τ v₂) (by simpa) (by simpa))⟩
      ⟨fun h u₁ u₂ v hu₁ hu₂ ↦ σ.symm.injective (h _ _ (τ.symm v) hu₁ hu₂),
       fun h u₁ u₂ v hu₁ hu₂ ↦ by
         simpa using congrArg σ.symm (h (σ u₁) (σ u₂) (τ v) (by simpa) (by simpa))⟩
  · exact ⟨fun h u v huv ↦ by simpa using h (σ.symm u) (τ.symm v) huv,
      fun h u v huv ↦ h (σ u) (τ v) (by simpa)⟩
  · refine ⟨fun h u v hb ↦ h (σ.symm u) (τ.symm v) ?_, fun h u v hb ↦ h (σ u) (τ v) ?_⟩
    · exact ⟨by simpa using hb.1, hb.2.1,
        fun v' hv' ↦ by simpa using hb.2.2.1 (τ v') (by simpa),
        fun u' hu' ↦ by simpa using hb.2.2.2 (σ u') (by simpa)⟩
    · exact ⟨hb.1, by simpa using hb.2.1,
        fun v' hv' ↦ by simpa using hb.2.2.1 (τ.symm v') (by simpa using hv'),
        fun u' hu' ↦ by simpa using hb.2.2.2 (σ.symm u') (by simpa using hu')⟩

private theorem totalRankLeft_permModel_of_tieFreeRows {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    {z : ModelSpace n} (hX : tieFreeRows (Function.curry z.1)) (M : Finset (Fin n × Fin n)) :
    StableMatching.totalRankLeft (rowPref (Function.curry (permModel σ τ z).1))
        (admRel (Function.curry (permModel σ τ z).2.2)) M =
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) (permMatching σ τ M) := by
  have hX' : tieFreeRows (Function.curry (permModel σ τ z).1) := fun i _ _ h ↦
    τ.injective (hX (σ i) h)
  rw [StableMatching.totalRankLeft_def, StableMatching.totalRankLeft_def, permMatching_def,
    Finset.card_image_of_injective M (Equiv.prodCongr σ τ).injective,
    Finset.sum_image fun _ _ _ _ h ↦ (Equiv.prodCongr σ τ).injective h]
  refine congrArg (M.card + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [← Finset.card_image_of_injective _ τ.injective]
  congr 1; ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    rowPref_lt_iff_of_tieFreeRows hX', rowPref_lt_iff_of_tieFreeRows hX,
    permModel_def, Function.curry_apply, admRel_iff, Equiv.prodCongr_apply]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ ⟨τ.symm w, by simpa using hw, τ.apply_symm_apply w⟩⟩

/-- Homogeneity of joint stability and left total rank: for every matching `M` on `Fin n × Fin n`,
its joint stability and `totalRankLeft` distribution under `constrainedModelLaw n p` coincides
with that of `diagPartialMatching n M.card hℓ`. -/
theorem measure_isStable_and_totalRankLeft_eq_diagPartialMatching {n : ℕ}
    {M : Finset (Fin n × Fin n)} (hM : StableMatching.IsMatching M)
    (hℓ : M.card ≤ n := (StableMatching.card_le_left hM).trans_eq (Fintype.card_fin n))
    (p : unitInterval) (s : Set ℕ) :
    constrainedModelLaw n p {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) M ∈ s} =
      constrainedModelLaw n p {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n M.card hℓ) ∧
        StableMatching.totalRankLeft (rowPref (Function.curry z.1))
          (admRel (Function.curry z.2.2)) (diagPartialMatching n M.card hℓ) ∈ s} := by
  obtain ⟨σ, τ, hστ⟩ := exists_perm_eq_diagPartialMatching hM hℓ
  set D := diagPartialMatching n M.card hℓ
  have hmeasD : MeasurableSet {z : ModelSpace n |
      StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) D ∧
      StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) D ∈ s} :=
    (measurableSet_isStable n D).inter (measurable_totalRankLeft n D MeasurableSet.of_discrete)
  rw [← (measurePreserving_permModel σ τ p).measure_preimage hmeasD.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_tieFreeRows_and_tieFreeCols n p] with z ⟨hX, hY⟩
  have hX' : tieFreeRows (Function.curry (permModel σ τ z).1) := fun i _ _ h ↦
    τ.injective (hX (σ i) h)
  have hY' : tieFreeCols (Function.curry (permModel σ τ z).2.1) := fun j _ _ h ↦
    σ.injective (hY (τ j) h)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hstab : StableMatching.IsStable (rowPref (Function.curry z.1))
        (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M ↔
      StableMatching.IsStable (rowPref (Function.curry (permModel σ τ z).1))
        (colPref (Function.curry (permModel σ τ z).2.1))
        (admRel (Function.curry (permModel σ τ z).2.2)) D := by
    rw [← hστ, isStable_iff_isScoreStable_of_tieFree hX hY,
      ← isScoreStable_permModel_iff σ τ z D,
      ← isStable_iff_isScoreStable_of_tieFree hX' hY']
  have hrank : StableMatching.totalRankLeft (rowPref (Function.curry z.1))
        (admRel (Function.curry z.2.2)) M =
      StableMatching.totalRankLeft (rowPref (Function.curry (permModel σ τ z).1))
        (admRel (Function.curry (permModel σ τ z).2.2)) D := by
    rw [← hστ, totalRankLeft_permModel_of_tieFreeRows σ τ hX D]
  rw [hstab, hrank]

/-- Homogeneity of stability probabilities: every matching `M` of size `ℓ` has the same stability
probability under `constrainedModelLaw n p` as `diagPartialMatching n M.card hℓ`. -/
theorem measure_isStable_eq_diagPartialMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : StableMatching.IsMatching M)
    (hℓ : M.card ≤ n := (StableMatching.card_le_left hM).trans_eq (Fintype.card_fin n))
    (p : unitInterval) :
    constrainedModelLaw n p {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2)) M} =
      constrainedModelLaw n p {z : ModelSpace n |
        StableMatching.IsStable (rowPref (Function.curry z.1))
          (colPref (Function.curry z.2.1)) (admRel (Function.curry z.2.2))
            (diagPartialMatching n M.card hℓ)} := by
  simpa using measure_isStable_and_totalRankLeft_eq_diagPartialMatching hM hℓ p Set.univ

end Papers.arxiv_2406_10319
