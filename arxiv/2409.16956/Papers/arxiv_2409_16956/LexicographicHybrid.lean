module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Fiaschi, Marco Cococcioni,
   "Informed deep hierarchical classification: a non-standard analysis inspired approach",
   arXiv:2409.16956 (v1), https://arxiv.org/abs/2409.16956v1. Original paper copyright (c) 2024
   Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present
   version of the manuscript"), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Lexicographic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic Hybrid Deep Neural Networks and Non-Standard Gradients

This module formalizes Sections 4.1–4.2 and the secondary-gradient optimality results of
Section 4.3 of Lorenzo Fiaschi and Marco Cococcioni, *"Informed deep hierarchical classification:
a non-standard analysis inspired approach"* (`arXiv:2409.16956v1`), under standard Lean axioms:

1. **Hierarchical classification datasets and LMOP formulation (Section 4.1)**:
   `TreeHierarchyLabels`, `IsCoherentLabelPath`, `threeLevelBinaryHierarchy`, `singleSampleLoss`,
   `datasetMeanLoss`, `epsilonWeightedObj_datasetMeanLoss`,
   `dataset_lmop_iff_isMinOn_epsilonWeightedObj`,
   `single_sample_lmop_iff_isMinOn_epsilonWeightedObj`.
2. **LH-DNNs and non-standard loss equivalence (Section 4.2)**:
   `LHDNNParams`, `LHDNNMultiParams`, `nsHybridLoss`, `nsHybridDatasetLoss`, `nsHybridMultiLoss`,
   `proposition1_general_exists`, `proposition1_ns_dhl`, `proposition1_ns_dhl_dataset`,
   `proposition1_ns_dhl_exists`, `proposition1_ns_dhl_dataset_exists`,
   `proposition1_ns_dhl_multiclass`, `threeLevelReluWitness`, `threeLevelMultiReluWitness`.
3. **Secondary-gradient descent and steepest feasible direction (Section 4.3, `main.tex:419-517`)**:
   `nsPairObj`, `theorem4_grad_zero_counterexample`, `theorem4_finite_step_iff`,
   `theorem4_repaired_eventually_lt`, `theorem4_repaired_step_iff`,
   `theorem4_repaired_eventually_step_iff`, `theorem4_repaired_le_step_iff`,
   `feasibleSphereZeroDirs`, `mem_feasibleSphereZeroDirs_of_nsPairObj_lt`,
   `corollary1_equality_counterexample`, `corollary1_small_step_tie_counterexample`,
   `corollary1_finite_step_counterexample`, `corollary1_first_order_rate_isMaxOn`,
   `corollary1_strict_descent_of_pos_rate`, `corollary1_repaired_iff`,
   `theorem4_corollary1_joint_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16956

open Filter InnerProductSpace PaperLib.Optimization Topology
open scoped Gradient

/-! ### 1. Hierarchical classification datasets and lexicographic formulation -/

section HierarchicalDatasets

/-- A full-depth tree-structured label hierarchy (`⟨T, S, F⟩`) of depth `levels`, assigning a
label type `Label i` to each level `i : Fin levels` and a unique `parent` map from each child
level `i + 1` to level `i`. -/
structure TreeHierarchyLabels where
  /-- Number of levels in the classification hierarchy. -/
  levels : ℕ
  /-- Label type at hierarchy level `i`. -/
  Label : Fin levels → Type*
  /-- Unique parent map sending level `i + 1` labels to level `i` labels. -/
  parent : ∀ (i : Fin levels) (hi : i.1 + 1 < levels), Label ⟨i.1 + 1, hi⟩ → Label i

/-- A label assignment `y` across all levels of `H` is a coherent single path if every level
`i + 1` label maps to the level `i` label under `H.parent`. -/
def IsCoherentLabelPath (H : TreeHierarchyLabels) (y : ∀ i : Fin H.levels, H.Label i) : Prop :=
  ∀ (i : Fin H.levels) (hi : i.1 + 1 < H.levels), H.parent i hi (y ⟨i.1 + 1, hi⟩) = y i

/-- Definitional equality for `IsCoherentLabelPath`. -/
theorem isCoherentLabelPath_def (H : TreeHierarchyLabels)
    (y : ∀ i : Fin H.levels, H.Label i) :
    IsCoherentLabelPath H y =
      (∀ (i : Fin H.levels) (hi : i.1 + 1 < H.levels), H.parent i hi (y ⟨i.1 + 1, hi⟩) = y i) :=
  rfl

/-- Characterization of coherent label paths via parent compatibility at every adjacent level. -/
@[simp, grind =]
theorem isCoherentLabelPath_iff {H : TreeHierarchyLabels}
    {y : ∀ i : Fin H.levels, H.Label i} :
    IsCoherentLabelPath H y ↔
      ∀ (i : Fin H.levels) (hi : i.1 + 1 < H.levels), H.parent i hi (y ⟨i.1 + 1, hi⟩) = y i :=
  Iff.rfl

/-- Iterated ancestor projection ascending `d` levels from `⟨i.1 + d, hi⟩` to `i`. -/
def TreeHierarchyLabels.ancestor (H : TreeHierarchyLabels) :
    ∀ (i : Fin H.levels) (d : ℕ) (hi : i.1 + d < H.levels), H.Label ⟨i.1 + d, hi⟩ → H.Label i
  | _, 0, _, y => y
  | i, d + 1, hi, y =>
    have hprev : i.1 + d < H.levels := Nat.lt_of_succ_lt hi
    H.ancestor i d hprev (H.parent ⟨i.1 + d, hprev⟩ hi y)

/-- A coherent label path respects iterated ancestor projections across arbitrary level gaps. -/
theorem IsCoherentLabelPath.ancestor_eq {H : TreeHierarchyLabels}
    {y : ∀ i : Fin H.levels, H.Label i} (hy : IsCoherentLabelPath H y)
    (i : Fin H.levels) (d : ℕ) (hi : i.1 + d < H.levels) :
    H.ancestor i d hi (y ⟨i.1 + d, hi⟩) = y i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hprev : i.1 + d < H.levels := Nat.lt_of_succ_lt hi
    change H.ancestor i d hprev (H.parent ⟨i.1 + d, hprev⟩ hi (y ⟨(i.1 + d) + 1, hi⟩)) = y i
    rw [hy ⟨i.1 + d, hprev⟩ hi]
    exact ih hprev

/-- Per-level label types (`Fin 2`, `Fin 4`, `Fin 8`) for a concrete 3-level binary tree. -/
abbrev threeLevelBinaryLabel (i : Fin 3) : Type :=
  Fin (2 ^ (i.1 + 1))

/-- Parent projections `k ↦ ⌊k / 2⌋` for the 3-level binary hierarchy `2 → 4 → 8`. -/
def threeLevelBinaryParent (i : Fin 3) (hi : i.1 + 1 < 3)
    (k : threeLevelBinaryLabel ⟨i.1 + 1, hi⟩) : threeLevelBinaryLabel i :=
  ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by
    rw [← pow_succ']
    exact k.isLt)⟩

/-- Concrete 3-level binary tree hierarchy (`2 → 4 → 8` classes across levels `0, 1, 2`). -/
def threeLevelBinaryHierarchy : TreeHierarchyLabels where
  levels := 3
  Label := threeLevelBinaryLabel
  parent := threeLevelBinaryParent

/-- Concrete coherent path `(1, 2, 5)` in `threeLevelBinaryHierarchy`. -/
def threeLevelBinaryCoherentPath :
    ∀ i : Fin threeLevelBinaryHierarchy.levels, threeLevelBinaryHierarchy.Label i
  | ⟨0, _⟩ => (1 : Fin 2)
  | ⟨1, _⟩ => (2 : Fin 4)
  | ⟨2, _⟩ => (5 : Fin 8)

/-- Concrete incoherent path `(0, 2, 5)` in `threeLevelBinaryHierarchy` (`parent 2 = 1 ≠ 0`). -/
def threeLevelBinaryIncoherentPath :
    ∀ i : Fin threeLevelBinaryHierarchy.levels, threeLevelBinaryHierarchy.Label i
  | ⟨0, _⟩ => (0 : Fin 2)
  | ⟨1, _⟩ => (2 : Fin 4)
  | ⟨2, _⟩ => (5 : Fin 8)

/-- Verification that `(1, 2, 5)` is a coherent path in `threeLevelBinaryHierarchy`. -/
theorem isCoherentLabelPath_threeLevelBinaryCoherentPath :
    IsCoherentLabelPath threeLevelBinaryHierarchy threeLevelBinaryCoherentPath := by
  intro i hi
  change threeLevelBinaryParent i hi (threeLevelBinaryCoherentPath ⟨i.1 + 1, hi⟩) =
    threeLevelBinaryCoherentPath i
  change i.1 + 1 < 3 at hi
  rcases i with ⟨_ | _ | _ | j, hj⟩
  · refine Fin.ext ?_
    simp [threeLevelBinaryParent, threeLevelBinaryCoherentPath]
  · refine Fin.ext ?_
    simp [threeLevelBinaryParent, threeLevelBinaryCoherentPath]
  · dsimp only at hi
    omega
  · change j + 3 < 3 at hj
    omega

/-- Negative benchmark check: `(0, 2, 5)` is not coherent in `threeLevelBinaryHierarchy`. -/
theorem not_isCoherentLabelPath_threeLevelBinaryIncoherentPath :
    ¬ IsCoherentLabelPath threeLevelBinaryHierarchy threeLevelBinaryIncoherentPath := by
  intro h
  have h0 := congrArg Fin.val (h ⟨0, by decide⟩ (by decide))
  have h1 : (2 : Fin 4).1 / 2 = (0 : Fin 2).1 := h0
  omega

/-- Single-sample per-level loss `ℓ i (f i θ x) (y i)` at parameter `θ` and hierarchy level `i`. -/
def singleSampleLoss {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : ∀ i : Fin n, Label i) (θ : Θ) (i : Fin n) : ℝ :=
  ℓ i (f i θ x) (y i)

/-- Definitional equality for `singleSampleLoss`. -/
theorem singleSampleLoss_def {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : ∀ i : Fin n, Label i) (θ : Θ) (i : Fin n) :
    singleSampleLoss ℓ f x y θ i = ℓ i (f i θ x) (y i) :=
  rfl

/-- Evaluation lemma for `singleSampleLoss`. -/
@[simp, grind =]
theorem singleSampleLoss_apply {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ) (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : ∀ i : Fin n, Label i) (θ : Θ) (i : Fin n) :
    singleSampleLoss ℓ f x y θ i = ℓ i (f i θ x) (y i) := rfl

/-- Finite-dataset arithmetic mean per-level loss on a nonempty sample finset `X`. -/
noncomputable def datasetMeanLoss {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i)
    (θ : Θ) (i : Fin n) : ℝ :=
  (∑ x ∈ X, ℓ i (f i θ x) (y x i)) / ((⟨X.card, hX.card_pos⟩ : { k : ℕ // 0 < k }).1 : ℝ)

/-- Definitional equality for `datasetMeanLoss`. -/
theorem datasetMeanLoss_def {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i)
    (θ : Θ) (i : Fin n) :
    datasetMeanLoss X hX ℓ f y θ i = (∑ x ∈ X, ℓ i (f i θ x) (y x i)) / (X.card : ℝ) := rfl

/-- Evaluation lemma for `datasetMeanLoss`. -/
@[simp, grind =]
theorem datasetMeanLoss_apply {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i)
    (θ : Θ) (i : Fin n) :
    datasetMeanLoss X hX ℓ f y θ i = (∑ x ∈ X, ℓ i (f i θ x) (y x i)) / (X.card : ℝ) := rfl

/-- On a singleton dataset `{x}`, `datasetMeanLoss` collapses to `singleSampleLoss`. -/
theorem datasetMeanLoss_singleton {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ) (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : Sample → ∀ i : Fin n, Label i) (θ : Θ) (i : Fin n) :
    datasetMeanLoss {x} (Finset.singleton_nonempty x) ℓ f y θ i =
      singleSampleLoss ℓ f x (y x) θ i := by
  simp only [datasetMeanLoss_apply, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    div_one, singleSampleLoss_apply]

/-- Arithmetic-mean linearity of `Multiobjective.epsilonWeightedObj` on `datasetMeanLoss`. -/
theorem epsilonWeightedObj_datasetMeanLoss
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} (X : Finset Sample) (hX : X.Nonempty)
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ) (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (y : Sample → ∀ i : Fin n, Label i) (θ : Θ) :
    Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX ℓ f y) θ =
      (∑ x ∈ X, Multiobjective.epsilonWeightedObj (singleSampleLoss ℓ f x (y x)) θ) /
        ((X.card : ℝ) : ℝ*) := by
  simp only [Multiobjective.epsilonWeightedObj_apply, datasetMeanLoss_apply, singleSampleLoss_apply]
  have hcoe_sum : ∀ i : Fin n,
      (((∑ x ∈ X, ℓ i (f i θ x) (y x i)) / (X.card : ℝ) : ℝ) : ℝ*) =
        (∑ x ∈ X, (ℓ i (f i θ x) (y x i) : ℝ*)) / ((X.card : ℝ) : ℝ*) := fun i ↦ by
    rw [Hyperreal.coe_div]
    exact congrArg (· / _) (map_sum Hyperreal.coeRingHom (fun x ↦ ℓ i (f i θ x) (y x i)) X)
  simp_rw [hcoe_sum, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Minimizing `epsilonWeightedObj (datasetMeanLoss ...)` on `Ω` iff minimizing the sample mean. -/
theorem isMinOn_epsilonWeightedObj_datasetMeanLoss_iff_mean
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} {Ω : Set Θ}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i) {θStar : Θ} :
    IsMinOn (Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX ℓ f y)) Ω θStar ↔
      IsMinOn
        (fun θ ↦ (∑ x ∈ X, Multiobjective.epsilonWeightedObj (singleSampleLoss ℓ f x (y x)) θ) /
          ((X.card : ℝ) : ℝ*)) Ω θStar := by
  simp only [isMinOn_iff, epsilonWeightedObj_datasetMeanLoss]

/-- Minimizing `epsilonWeightedObj (datasetMeanLoss ...)` on `Ω` iff minimizing the sample sum. -/
theorem isMinOn_epsilonWeightedObj_datasetMeanLoss_iff_sum
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} {Ω : Set Θ}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i) {θStar : Θ} :
    IsMinOn (Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX ℓ f y)) Ω θStar ↔
      IsMinOn (fun θ ↦ ∑ x ∈ X, Multiobjective.epsilonWeightedObj (singleSampleLoss ℓ f x (y x)) θ)
        Ω θStar := by
  have hcard_pos : (0 : ℝ*) < ((X.card : ℝ) : ℝ*) :=
    Hyperreal.coe_pos.mpr (Nat.cast_pos.mpr hX.card_pos)
  simp only [isMinOn_iff, epsilonWeightedObj_datasetMeanLoss, div_le_div_iff_of_pos_right hcard_pos]

/-- Dataset LMOP equivalence on nonempty `X`. -/
theorem dataset_lmop_iff_isMinOn_epsilonWeightedObj
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} {Ω : Set Θ}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i)
    {θStar : Θ} (hθ : θStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (datasetMeanLoss X hX ℓ f y) θStar ↔
      IsMinOn (Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX ℓ f y)) Ω θStar :=
  (Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn hθ).symm

/-- Dataset LMOP equivalence with sample-average `epsilonWeightedObj` minimization. -/
theorem dataset_lmop_iff_isMinOn_mean_epsilonWeightedObj
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} {Ω : Set Θ}
    (X : Finset Sample) (hX : X.Nonempty) (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ)
    (f : ∀ i : Fin n, Θ → Sample → Pred i) (y : Sample → ∀ i : Fin n, Label i)
    {θStar : Θ} (hθ : θStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (datasetMeanLoss X hX ℓ f y) θStar ↔
      IsMinOn
        (fun θ ↦ (∑ x ∈ X, Multiobjective.epsilonWeightedObj (singleSampleLoss ℓ f x (y x)) θ) /
          ((X.card : ℝ) : ℝ*)) Ω θStar :=
  (dataset_lmop_iff_isMinOn_epsilonWeightedObj X hX ℓ f y hθ).trans
    (isMinOn_epsilonWeightedObj_datasetMeanLoss_iff_mean X hX ℓ f y)

/-- Single-point LMOP equivalence with `epsilonWeightedObj`. -/
theorem single_sample_lmop_iff_isMinOn_epsilonWeightedObj
    {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*} {Ω : Set Θ}
    (ℓ : ∀ i : Fin n, Pred i → Label i → ℝ) (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : ∀ i : Fin n, Label i) {θStar : Θ} (hθ : θStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (singleSampleLoss ℓ f x y) θStar ↔
      IsMinOn (Multiobjective.epsilonWeightedObj (singleSampleLoss ℓ f x y)) Ω θStar :=
  (Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn hθ).symm

end HierarchicalDatasets

/-! ### 2. Lexicographic hybrid DNNs and non-standard loss equivalence -/

section LexicographicHybridDNN

/-- Parameters `(θ_s, θ_head)` of an `n`-level Lexicographic Hybrid Deep Neural Network (LH-DNN). -/
@[ext]
structure LHDNNParams (Θ_s E : Type*) (n : ℕ) where
  /-- Shared feature-extractor parameters `θ_s`. -/
  θ_s : Θ_s
  /-- Per-level linear readout vectors `θ_i` in feature space `E`. -/
  θ_head : Fin n → E

/-- Linear readout `⟪θ_head i, g_s θ_s x⟫_ℝ` of an LH-DNN at hierarchy level `i` and sample `x`. -/
def lhDNNReadout {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (g_s : Θ_s → Sample → E) (i : Fin n) (p : LHDNNParams Θ_s E n) (x : Sample) : ℝ :=
  ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ

/-- Definitional equality for `lhDNNReadout`. -/
theorem lhDNNReadout_def {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (g_s : Θ_s → Sample → E) (i : Fin n) (p : LHDNNParams Θ_s E n) (x : Sample) :
    lhDNNReadout g_s i p x = ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ := rfl

/-- Evaluation lemma for `lhDNNReadout`. -/
@[simp, grind =]
theorem lhDNNReadout_apply {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (g_s : Θ_s → Sample → E) (i : Fin n) (p : LHDNNParams Θ_s E n) (x : Sample) :
    lhDNNReadout g_s i p x = ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ := rfl

/-- Non-standard scalar loss `∑ i, ε^i * loss i ⟪θ_head i, g_s θ_s x⟫_ℝ (y i)` for a single
sample `(x, y)` under an LH-DNN with shared feature extractor `g_s`. -/
noncomputable def nsHybridLoss {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, ℝ → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) : ℝ* :=
  ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) * (loss i ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ (y i) : ℝ*)

/-- Definitional equality for `nsHybridLoss`. -/
theorem nsHybridLoss_def {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {Label : Fin n → Type*} (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridLoss loss g_s x y p =
      ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) * (loss i ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ (y i) : ℝ*) :=
  rfl

/-- Evaluation lemma for `nsHybridLoss`. -/
@[simp, grind =]
theorem nsHybridLoss_apply {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {Label : Fin n → Type*} (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridLoss loss g_s x y p =
      ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) * (loss i ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ (y i) : ℝ*) :=
  rfl

/-- Equivalence between `nsHybridLoss` and `Multiobjective.epsilonWeightedObj`. -/
theorem nsHybridLoss_eq_epsilonWeightedObj {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, ℝ → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridLoss loss g_s x y p =
      Multiobjective.epsilonWeightedObj (singleSampleLoss loss (lhDNNReadout g_s) x y) p := rfl

/-- Dataset-averaged non-standard LH-DNN loss over a nonempty sample finset `X`. -/
noncomputable def nsHybridDatasetLoss {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (y : Sample → ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) : ℝ* :=
  Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX loss (lhDNNReadout g_s) y) p

/-- Definitional equality for `nsHybridDatasetLoss`. -/
theorem nsHybridDatasetLoss_def {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (y : Sample → ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridDatasetLoss X hX loss g_s y p =
      Multiobjective.epsilonWeightedObj (datasetMeanLoss X hX loss (lhDNNReadout g_s) y) p := rfl

/-- Expansion of `nsHybridDatasetLoss` in terms of per-level dataset means. -/
@[simp, grind =]
theorem nsHybridDatasetLoss_apply {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (y : Sample → ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridDatasetLoss X hX loss g_s y p =
      ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) *
        (((∑ x ∈ X, loss i ⟪p.θ_head i, g_s p.θ_s x⟫_ℝ (y x i)) / (X.card : ℝ)) : ℝ*) := rfl

/-- Sample-average decomposition of `nsHybridDatasetLoss`. -/
theorem nsHybridDatasetLoss_eq_mean {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (X : Finset Sample) (hX : X.Nonempty) (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (y : Sample → ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridDatasetLoss X hX loss g_s y p =
      (∑ x ∈ X, nsHybridLoss loss g_s x (y x) p) / ((X.card : ℝ) : ℝ*) :=
  epsilonWeightedObj_datasetMeanLoss X hX loss (lhDNNReadout g_s) y p

/-- On a singleton dataset `{x}`, `nsHybridDatasetLoss` equals `nsHybridLoss`. -/
theorem nsHybridDatasetLoss_singleton {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, ℝ → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : Sample → ∀ i : Fin n, Label i) (p : LHDNNParams Θ_s E n) :
    nsHybridDatasetLoss {x} (Finset.singleton_nonempty x) loss g_s y p =
      nsHybridLoss loss g_s x (y x) p := by
  simp only [nsHybridDatasetLoss_eq_mean, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    Hyperreal.coe_one, div_one]

/-- Unconditional general non-standard scalarization existence (`main.tex:327–336`): for any
family of per-level predictors `f` and losses `loss`, there exists a hyperreal objective `L_ns`
whose minimizers on every feasible set `Ω` coincide with the lexicographic minimizers of
`singleSampleLoss loss f x y`. -/
theorem proposition1_general_exists {Θ Sample : Type*} {n : ℕ} {Pred Label : Fin n → Type*}
    (loss : ∀ i : Fin n, Pred i → Label i → ℝ) (f : ∀ i : Fin n, Θ → Sample → Pred i)
    (x : Sample) (y : ∀ i : Fin n, Label i) :
    ∃ L_ns : Θ → ℝ*,
      ∀ (Ω : Set Θ) {θStar : Θ}, θStar ∈ Ω →
        (Multiobjective.IsLexMinOn Ω (singleSampleLoss loss f x y) θStar ↔
          IsMinOn L_ns Ω θStar) :=
  ⟨Multiobjective.epsilonWeightedObj (singleSampleLoss loss f x y),
    fun _ _ hθ ↦ single_sample_lmop_iff_isMinOn_epsilonWeightedObj loss f x y hθ⟩

/-- **Proposition 1 (single-sample LH-DNN equivalence)**. -/
theorem proposition1_ns_dhl {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    {Ω : Set (LHDNNParams Θ_s E n)} {loss : ∀ i : Fin n, ℝ → Label i → ℝ}
    {g_s : Θ_s → Sample → E} {x : Sample} {y : ∀ i : Fin n, Label i}
    {pStar : LHDNNParams Θ_s E n} (hp : pStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (singleSampleLoss loss (lhDNNReadout g_s) x y) pStar ↔
      IsMinOn (nsHybridLoss loss g_s x y) Ω pStar := by
  rw [funext (nsHybridLoss_eq_epsilonWeightedObj loss g_s x y)]
  exact (Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn hp).symm

/-- **Proposition 1 (dataset-level LH-DNN equivalence)**. -/
theorem proposition1_ns_dhl_dataset {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    {Ω : Set (LHDNNParams Θ_s E n)} {X : Finset Sample} (hX : X.Nonempty)
    {loss : ∀ i : Fin n, ℝ → Label i → ℝ} {g_s : Θ_s → Sample → E}
    {y : Sample → ∀ i : Fin n, Label i} {pStar : LHDNNParams Θ_s E n} (hp : pStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (datasetMeanLoss X hX loss (lhDNNReadout g_s) y) pStar ↔
      IsMinOn (nsHybridDatasetLoss X hX loss g_s y) Ω pStar :=
  dataset_lmop_iff_isMinOn_epsilonWeightedObj X hX loss (lhDNNReadout g_s) y hp

/-- **Proposition 1 (existential single-sample form)**. -/
theorem proposition1_ns_dhl_exists {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, ℝ → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) :
    ∃ L_ns : LHDNNParams Θ_s E n → ℝ*, L_ns = nsHybridLoss loss g_s x y ∧
      ∀ (Ω : Set (LHDNNParams Θ_s E n)) {pStar : LHDNNParams Θ_s E n}, pStar ∈ Ω →
        (Multiobjective.IsLexMinOn Ω (singleSampleLoss loss (lhDNNReadout g_s) x y) pStar ↔
          IsMinOn L_ns Ω pStar) :=
  ⟨nsHybridLoss loss g_s x y, rfl, fun _ _ hp ↦ proposition1_ns_dhl hp⟩

/-- **Proposition 1 (existential dataset form)**. -/
theorem proposition1_ns_dhl_dataset_exists {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Label : Fin n → Type*}
    {X : Finset Sample} (hX : X.Nonempty) (loss : ∀ i : Fin n, ℝ → Label i → ℝ)
    (g_s : Θ_s → Sample → E) (y : Sample → ∀ i : Fin n, Label i) :
    ∃ L_ns : LHDNNParams Θ_s E n → ℝ*, L_ns = nsHybridDatasetLoss X hX loss g_s y ∧
      ∀ (Ω : Set (LHDNNParams Θ_s E n)) {pStar : LHDNNParams Θ_s E n}, pStar ∈ Ω →
        (Multiobjective.IsLexMinOn Ω (datasetMeanLoss X hX loss (lhDNNReadout g_s) y) pStar ↔
          IsMinOn L_ns Ω pStar) :=
  ⟨nsHybridDatasetLoss X hX loss g_s y, rfl, fun _ _ hp ↦ proposition1_ns_dhl_dataset hX hp⟩

/-- Multi-class matrix-readout LH-DNN parameters (`c i` logits at level `i`). -/
@[ext]
structure LHDNNMultiParams (Θ_s E : Type*) (n : ℕ) (c : Fin n → ℕ) where
  /-- Shared feature-extractor parameters `θ_s`. -/
  θ_s : Θ_s
  /-- Per-level linear readout rows `θ_head i k : E` for `c i` classes at level `i`. -/
  θ_head : ∀ i : Fin n, Fin (c i) → E

/-- Multi-class linear logit vector `k ↦ ⟪p.θ_head i k, g_s p.θ_s x⟫_ℝ` at level `i`. -/
def lhDNNMultiReadout {Θ_s Sample E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {c : Fin n → ℕ} (g_s : Θ_s → Sample → E) (i : Fin n)
    (p : LHDNNMultiParams Θ_s E n c) (x : Sample) : Fin (c i) → ℝ :=
  fun k ↦ ⟪p.θ_head i k, g_s p.θ_s x⟫_ℝ

/-- Definitional equality for `lhDNNMultiReadout`. -/
theorem lhDNNMultiReadout_def {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} (g_s : Θ_s → Sample → E) (i : Fin n)
    (p : LHDNNMultiParams Θ_s E n c) (x : Sample) :
    lhDNNMultiReadout g_s i p x = fun k ↦ ⟪p.θ_head i k, g_s p.θ_s x⟫_ℝ := rfl

/-- Evaluation lemma for `lhDNNMultiReadout`. -/
@[simp, grind =]
theorem lhDNNMultiReadout_apply {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} (g_s : Θ_s → Sample → E) (i : Fin n)
    (p : LHDNNMultiParams Θ_s E n c) (x : Sample) (k : Fin (c i)) :
    lhDNNMultiReadout g_s i p x k = ⟪p.θ_head i k, g_s p.θ_s x⟫_ℝ := rfl

/-- Non-standard scalar loss for a multi-class matrix-readout LH-DNN on sample `(x, y)`. -/
noncomputable def nsHybridMultiLoss {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, (Fin (c i) → ℝ) → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNMultiParams Θ_s E n c) : ℝ* :=
  Multiobjective.epsilonWeightedObj (singleSampleLoss loss (lhDNNMultiReadout g_s) x y) p

/-- Definitional equality for `nsHybridMultiLoss`. -/
theorem nsHybridMultiLoss_def {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, (Fin (c i) → ℝ) → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNMultiParams Θ_s E n c) :
    nsHybridMultiLoss loss g_s x y p =
      Multiobjective.epsilonWeightedObj (singleSampleLoss loss (lhDNNMultiReadout g_s) x y) p := rfl

/-- Evaluation lemma for `nsHybridMultiLoss`. -/
@[simp, grind =]
theorem nsHybridMultiLoss_apply {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} {Label : Fin n → Type*}
    (loss : ∀ i : Fin n, (Fin (c i) → ℝ) → Label i → ℝ) (g_s : Θ_s → Sample → E)
    (x : Sample) (y : ∀ i : Fin n, Label i) (p : LHDNNMultiParams Θ_s E n c) :
    nsHybridMultiLoss loss g_s x y p =
      ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) *
        (loss i (fun k ↦ ⟪p.θ_head i k, g_s p.θ_s x⟫_ℝ) (y i) : ℝ*) := rfl

/-- **Proposition 1 (multi-class matrix-readout LH-DNN equivalence)**. -/
theorem proposition1_ns_dhl_multiclass {Θ_s Sample E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {c : Fin n → ℕ} {Label : Fin n → Type*}
    {Ω : Set (LHDNNMultiParams Θ_s E n c)}
    {loss : ∀ i : Fin n, (Fin (c i) → ℝ) → Label i → ℝ} {g_s : Θ_s → Sample → E}
    {x : Sample} {y : ∀ i : Fin n, Label i} {pStar : LHDNNMultiParams Θ_s E n c} (hp : pStar ∈ Ω) :
    Multiobjective.IsLexMinOn Ω (singleSampleLoss loss (lhDNNMultiReadout g_s) x y) pStar ↔
      IsMinOn (nsHybridMultiLoss loss g_s x y) Ω pStar :=
  (Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn hp).symm

/-- Shared affine-ReLU feature extractor `x ↦ max(0, ⟨W_k, x⟩ + b_k)` in `EuclideanSpace ℝ (Fin 3)`
(`m = 3`). -/
noncomputable def reluFeatureMap
    (θ_s : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ max 0 (⟪θ_s.1 k, x⟫_ℝ + θ_s.2 k)

/-- Non-degenerate 3-level ReLU LH-DNN parameter witness (`m = 3`, `n = 3`). -/
def threeLevelReluWitness :
    LHDNNParams ((Fin 3 → EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 3 where
  θ_s := (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 1]], !₂[0, 1, -1])
  θ_head := ![!₂[1, 0, 0], !₂[1, 1, 1], !₂[0, 1, 3]]

private theorem inner_fin3_eq (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Non-degeneracy of `threeLevelReluWitness`: every head vector is nonzero, and at
`x₀ = !₂[2, -3, 4]` the ReLU hidden layer has both active positive neurons and a clipped negative
neuron, producing nonzero feature vector `!₂[2, 0, 2]` and distinct readouts `2, 4, 6`. -/
theorem threeLevelReluWitness_nondegenerate :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[2, -3, 4]
    (∀ i : Fin 3, threeLevelReluWitness.θ_head i ≠ 0) ∧
      reluFeatureMap threeLevelReluWitness.θ_s x₀ = !₂[2, 0, 2] ∧
      reluFeatureMap threeLevelReluWitness.θ_s x₀ ≠ 0 ∧
      lhDNNReadout reluFeatureMap 0 threeLevelReluWitness x₀ = 2 ∧
      lhDNNReadout reluFeatureMap 1 threeLevelReluWitness x₀ = 4 ∧
      lhDNNReadout reluFeatureMap 2 threeLevelReluWitness x₀ = 6 := by
  intro x₀
  have hz : reluFeatureMap threeLevelReluWitness.θ_s x₀ = !₂[2, 0, 2] := by
    ext k
    fin_cases k
    · simp [reluFeatureMap, threeLevelReluWitness, x₀, inner_fin3_eq]
    · simp [reluFeatureMap, threeLevelReluWitness, x₀, inner_fin3_eq]
    · simp [reluFeatureMap, threeLevelReluWitness, x₀, inner_fin3_eq]; norm_num
  refine ⟨?_, hz, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> intro h
    · simpa [threeLevelReluWitness] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    · simpa [threeLevelReluWitness] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    · simpa [threeLevelReluWitness] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  · intro h
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hz.symm.trans h)
  · rw [lhDNNReadout_apply, hz]
    simp [threeLevelReluWitness, inner_fin3_eq]
  · rw [lhDNNReadout_apply, hz]
    simp [threeLevelReluWitness, inner_fin3_eq]
    norm_num
  · rw [lhDNNReadout_apply, hz]
    simp [threeLevelReluWitness, inner_fin3_eq]
    norm_num

/-- On `Set.univ` with squared error against targets `(2, 4, 6)` at `x₀ = !₂[2, -3, 4]`,
`threeLevelReluWitness` achieves zero `nsHybridLoss` and is lexicographically optimal. -/
theorem threeLevelReluWitness_isLexMin :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[2, -3, 4]
    let y : Fin 3 → ℝ := ![2, 4, 6]
    let loss : Fin 3 → ℝ → ℝ → ℝ := fun _ pred target ↦ (pred - target) ^ 2
    nsHybridLoss loss reluFeatureMap x₀ y threeLevelReluWitness = 0 ∧
      Multiobjective.IsLexMinOn Set.univ
        (fun p i ↦ loss i (lhDNNReadout reluFeatureMap i p x₀) (y i))
        threeLevelReluWitness := by
  intro x₀ y loss
  obtain ⟨_, _, _, hr0, hr1, hr2⟩ := threeLevelReluWitness_nondegenerate
  rw [lhDNNReadout_apply] at hr0 hr1 hr2
  have hx₀ : x₀ = !₂[2, -3, 4] := rfl
  have hloss0 : ∀ i : Fin 3,
      loss i (lhDNNReadout reluFeatureMap i threeLevelReluWitness x₀) (y i) = 0 := by
    intro i
    rcases i with ⟨_ | _ | _ | j, hj⟩
    · change (⟪threeLevelReluWitness.θ_head 0,
        reluFeatureMap threeLevelReluWitness.θ_s x₀⟫_ℝ - 2) ^ 2 = 0
      rw [hx₀, hr0]; norm_num
    · change (⟪threeLevelReluWitness.θ_head 1,
        reluFeatureMap threeLevelReluWitness.θ_s x₀⟫_ℝ - 4) ^ 2 = 0
      rw [hx₀, hr1]; norm_num
    · change (⟪threeLevelReluWitness.θ_head 2,
        reluFeatureMap threeLevelReluWitness.θ_s x₀⟫_ℝ - 6) ^ 2 = 0
      rw [hx₀, hr2]; norm_num
    · exact absurd hj (by omega)
  have hns : nsHybridLoss loss reluFeatureMap x₀ y threeLevelReluWitness = 0 := by
    simp only [nsHybridLoss_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hloss0 i
    simp only [lhDNNReadout_apply] at hi
    rw [hi, Hyperreal.coe_zero, mul_zero]
  refine ⟨hns, ?_⟩
  change Multiobjective.IsLexMinOn Set.univ
    (singleSampleLoss loss (lhDNNReadout reluFeatureMap) x₀ y) threeLevelReluWitness
  rw [proposition1_ns_dhl (Set.mem_univ _), isMinOn_iff]
  intro p _
  rw [hns]
  simp only [nsHybridLoss_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg Hyperreal.epsilon_pos.le _) ?_
  exact Hyperreal.coe_nonneg.mpr (sq_nonneg _)

/-- Non-degenerate multi-class 3-level ReLU LH-DNN parameter witness (`2 → 4 → 8` classes,
`m = 3`, `n = 3`) instantiating `LHDNNMultiParams`. -/
def threeLevelMultiReluWitness :
    LHDNNMultiParams ((Fin 3 → EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 3 (fun i : Fin 3 ↦ 2 ^ (i.1 + 1)) where
  θ_s := threeLevelReluWitness.θ_s
  θ_head := fun i k ↦ (k.1 + 1 : ℝ) • threeLevelReluWitness.θ_head i

/-- Non-degeneracy of `threeLevelMultiReluWitness`: every per-level class weight vector is
nonzero, and at `x₀ = !₂[2, -3, 4]` the class logits evaluate distinctly along the coherent path
`threeLevelBinaryCoherentPath` (`4`, `12`, `36`). -/
theorem threeLevelMultiReluWitness_nondegenerate :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[2, -3, 4]
    (∀ (i : Fin 3) (k : Fin (2 ^ (i.1 + 1))), threeLevelMultiReluWitness.θ_head i k ≠ 0) ∧
      lhDNNMultiReadout reluFeatureMap 0 threeLevelMultiReluWitness x₀ 1 = 4 ∧
      lhDNNMultiReadout reluFeatureMap 1 threeLevelMultiReluWitness x₀ 2 = 12 ∧
      lhDNNMultiReadout reluFeatureMap 2 threeLevelMultiReluWitness x₀ 5 = 36 := by
  intro x₀
  obtain ⟨hhead, _, _, hr0, hr1, hr2⟩ := threeLevelReluWitness_nondegenerate
  refine ⟨fun i k ↦ ?_, ?_, ?_, ?_⟩
  · exact smul_ne_zero (by positivity) (hhead i)
  · simp only [lhDNNMultiReadout_apply, threeLevelMultiReluWitness, real_inner_smul_left]
    rw [← lhDNNReadout_apply, hr0]
    norm_num
  · simp only [lhDNNMultiReadout_apply, threeLevelMultiReluWitness, real_inner_smul_left]
    rw [← lhDNNReadout_apply, hr1]
    norm_num
  · simp only [lhDNNMultiReadout_apply, threeLevelMultiReluWitness, real_inner_smul_left]
    rw [← lhDNNReadout_apply, hr2]
    norm_num

end LexicographicHybridDNN

/-! ### 3. Secondary-gradient descent criterion and steepest feasible direction -/

section SecondaryGradient

/-- Bi-objective non-standard scalarization `(f₁ x : ℝ*) + ε * (f₂ x : ℝ*)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def nsPairObj {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ* :=
  (f₁ x : ℝ*) + Hyperreal.epsilon * (f₂ x : ℝ*)

/-- Definitional equality for `nsPairObj`. -/
theorem nsPairObj_def {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nsPairObj f₁ f₂ x = (f₁ x : ℝ*) + Hyperreal.epsilon * (f₂ x : ℝ*) :=
  rfl

/-- Evaluation lemma for `nsPairObj`. -/
@[simp, grind =]
theorem nsPairObj_apply {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nsPairObj f₁ f₂ x = (f₁ x : ℝ*) + Hyperreal.epsilon * (f₂ x : ℝ*) :=
  rfl

/-- Identification of `nsPairObj` with `Multiobjective.epsilonWeightedObj` on `Fin 2`. -/
theorem nsPairObj_eq_epsilonWeightedObj {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nsPairObj f₁ f₂ x = Multiobjective.epsilonWeightedObj (fun y i ↦ ![f₁ y, f₂ y] i) x := by
  rw [Multiobjective.epsilonWeightedObj_fin_two]
  rfl

/-- Strict lexicographic characterization of `nsPairObj f₁ f₂ y < nsPairObj f₁ f₂ x`. -/
theorem nsPairObj_lt_iff {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    nsPairObj f₁ f₂ y < nsPairObj f₁ f₂ x ↔
      f₁ y < f₁ x ∨ (f₁ y = f₁ x ∧ f₂ y < f₂ x) := by
  have hw_step : ∀ (i : Fin 2) (_ : i.1 + 1 < 2),
      0 < ArchimedeanClass.mk (Hyperreal.epsilon ^ (i.1 + 1) / Hyperreal.epsilon ^ i.1) := by
    intro i _
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ Hyperreal.epsilon_ne_zero)]
    exact Hyperreal.archimedeanClassMk_epsilon_pos
  have hlt := Multiobjective.nonArchWeightedObj_lt_iff_toLex_lt Hyperreal.coeRingHom
    (fun i ↦ pow_pos Hyperreal.epsilon_pos _) hw_step (fun z i ↦ ![f₁ z, f₂ z] i) y x
  rw [nsPairObj_eq_epsilonWeightedObj f₁ f₂ y, nsPairObj_eq_epsilonWeightedObj f₁ f₂ x]
  change Multiobjective.nonArchWeightedObj ℝ* Hyperreal.coeRingHom
      (fun i : Fin 2 ↦ Hyperreal.epsilon ^ (i : ℕ)) (fun z i ↦ ![f₁ z, f₂ z] i) y <
    Multiobjective.nonArchWeightedObj ℝ* Hyperreal.coeRingHom
      (fun i : Fin 2 ↦ Hyperreal.epsilon ^ (i : ℕ)) (fun z i ↦ ![f₁ z, f₂ z] i) x ↔ _
  rw [hlt]
  change (∃ i : Fin 2, (∀ j < i, ![f₁ y, f₂ y] j = ![f₁ x, f₂ x] j) ∧
      ![f₁ y, f₂ y] i < ![f₁ x, f₂ x] i) ↔ _
  refine ⟨fun ⟨i, hpre, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr ⟨hpre 0 (by decide), hi⟩],
    ?_⟩
  rintro (h1 | ⟨h1, h2⟩)
  · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, h1⟩
  · exact ⟨1, fun j hj ↦ by fin_cases j; exacts [h1, (Nat.lt_irrefl 1 hj).elim], h2⟩

/-- Non-strict lexicographic characterization of `nsPairObj f₁ f₂ y ≤ nsPairObj f₁ f₂ x`. -/
theorem nsPairObj_le_iff {n : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) :
    nsPairObj f₁ f₂ y ≤ nsPairObj f₁ f₂ x ↔
      f₁ y < f₁ x ∨ (f₁ y = f₁ x ∧ f₂ y ≤ f₂ x) := by
  rw [← not_lt, nsPairObj_lt_iff]
  constructor
  · intro h
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h.2 heq.symm⟩
  · rintro (hlt | ⟨heq, hle⟩) (h1 | ⟨h1, h2⟩)
    · exact hlt.not_gt h1
    · exact hlt.ne h1.symm
    · exact h1.ne heq.symm
    · exact hle.not_gt h2

/-- Fermat's stationary-point condition for the gradient: if `f` is differentiable at a local
minimum `x₀`, then `∇ f x₀ = 0`. -/
theorem gradient_eq_zero_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x₀) (hmin : IsLocalMin f x₀) :
    ∇ f x₀ = 0 := by
  rw [TauCeti.gradient_eq_zero_iff]
  exact hmin.hasFDerivAt_eq_zero hf.hasFDerivAt

private lemma hasGradientAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (EuclideanSpace.single i 1) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
      ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
    ext z
    simp [EuclideanSpace.inner_single_left]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
      ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
    ext z
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContinuousLinearMap.contDiff _

private lemma hasGradientAt_coord_sq {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2)
      ((2 * x i) • EuclideanSpace.single i 1) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i) := by
    simpa [pow_one] using hasDerivAt_pow 2 (x i)
  exact HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ t ^ 2)
    (g := fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hpow (hasGradientAt_coord i x)

private lemma hasGradientAt_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f g x) :
    HasGradientAt (fun z ↦ -f z) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hf.hasFDerivAt.neg

private lemma hasGradientAt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_const_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' x : EuclideanSpace ℝ (Fin n)} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun z ↦ c * f z) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.const_mul c

private lemma not_isLocalMin_of_dir_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ dir : EuclideanSpace ℝ (Fin n)} (hdir : ‖dir‖ = 1)
    (hlt : ∀ t : ℝ, 0 < t → f (x₀ + t • dir) < f x₀) : ¬ IsLocalMin f x₀ := by
  intro hloc
  rw [IsLocalMin, IsMinFilter] at hloc
  change { y | f x₀ ≤ f y } ∈ 𝓝 x₀ at hloc
  rw [Metric.mem_nhds_iff] at hloc
  obtain ⟨r, hr_pos, hr⟩ := hloc
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr_pos
  have hdist : x₀ + t • dir ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, hdir, mul_one]
    exact half_lt_self hr_pos
  exact not_lt_of_ge (hr hdist) (hlt t ht_pos)

private lemma nhdsGT_Ioo_of_eventually {P : ℝ → Prop}
    (hev : ∀ᶠ lam : ℝ in 𝓝[>] 0, P lam) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀, P lam := by
  change { lam : ℝ | P lam } ∈ 𝓝[>] 0 at hev
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := hev
  refine ⟨lam₀, hlam₀_pos, fun lam hlam ↦ hlam₀ ⟨?_, hlam.1⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hlam.1.le]
  exact hlam.2

/-- Counterexample to the unguarded statement of `\label{theo:secondary_grad_at_opt}`:
on `EuclideanSpace ℝ (Fin 1)` with `f₁ x = (x 0) ^ 2`, `f₂ x = -(x 0) ^ 2`, and `x₀ = 0`, both
`f₁` and `f₂` are `C^∞`, `x₀` is a global (hence local) minimum of `f₁` and not a local minimum
of `f₂`, `f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀` holds for all `lam > 0`, yet `nsPairObj` never
strictly decreases. -/
theorem theorem4_grad_zero_counterexample :
    let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧
      IsMinOn f₁ Set.univ x₀ ∧ IsLocalMin f₁ x₀ ∧ ¬ IsLocalMin f₂ x₀ ∧
      ∇ f₂ x₀ = 0 ∧
      (∀ lam : ℝ, 0 < lam → f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀) ∧
      (∀ lam : ℝ, 0 < lam → ¬ (nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) < nsPairObj f₁ f₂ x₀)) := by
  intro f₁ f₂ x₀
  have hC1 : ContDiff ℝ ⊤ f₁ := (contDiff_coord 0).pow 2
  have hC2 : ContDiff ℝ ⊤ f₂ := hC1.neg
  have hmin_univ : IsMinOn f₁ Set.univ x₀ := fun x _ ↦ by
    dsimp [f₁, x₀]
    simpa using sq_nonneg (x 0)
  have hmin_loc : IsLocalMin f₁ x₀ := Filter.Eventually.of_forall fun x ↦ by
    dsimp [f₁, x₀]
    simpa using sq_nonneg (x 0)
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hnot_min₂ : ¬ IsLocalMin f₂ x₀ := by
    refine not_isLocalMin_of_dir_lt hnorm_e0 fun t ht ↦ ?_
    dsimp [f₂, x₀]
    simp only [zero_add, Pi.single_apply]
    simpa [mul_one, neg_lt_zero] using sq_pos_of_pos ht
  have hgrad₂ : ∇ f₂ x₀ = 0 := by
    have hneg := hasGradientAt_neg (hasGradientAt_coord_sq 0 x₀)
    simpa [x₀] using hneg.gradient
  refine ⟨hC1, hC2, hmin_univ, hmin_loc, hnot_min₂, hgrad₂, ?_, ?_⟩
  · intro lam _
    simp [hgrad₂]
  · intro lam _
    simp [hgrad₂]

/-- Finite-step equivalence underlying `\label{theo:secondary_grad_at_opt}`: whenever
`f₁ x₀ ≤ f₁ (x₀ - lam • g₂)` and `f₂ (x₀ - lam • g₂) < f₂ x₀`, strict decrease of `nsPairObj`
at `x₀ - lam • g₂` holds iff `f₁ (x₀ - lam • g₂) = f₁ x₀`. -/
theorem theorem4_finite_step_iff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ g₂ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hf₁ : f₁ x₀ ≤ f₁ (x₀ - lam • g₂)) (hf₂ : f₂ (x₀ - lam • g₂) < f₂ x₀) :
    nsPairObj f₁ f₂ (x₀ - lam • g₂) < nsPairObj f₁ f₂ x₀ ↔
      f₁ (x₀ - lam • g₂) = f₁ x₀ := by
  rw [nsPairObj_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact absurd hlt (not_lt_of_ge hf₁)
    · exact heq
  · intro heq
    exact Or.inr ⟨heq, hf₂⟩

/-- Exact directional first-order decrease-rate limit along `x₀ - lam • δ` as `lam → 0⁺`:
`(f₂ x₀ - f₂ (x₀ - lam • δ)) / lam → ⟪δ, ∇ f₂ x₀⟫_ℝ`. -/
theorem directional_first_order_rate_tendsto {n : ℕ} {f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀) :
    Tendsto (fun lam : ℝ ↦ (f₂ x₀ - f₂ (x₀ - lam • δ)) / lam) (𝓝[>] 0)
      (𝓝 ⟪δ, ∇ f₂ x₀⟫_ℝ) := by
  have hline : HasDerivAt (fun lam : ℝ ↦ x₀ - lam • δ) (-δ) 0 := by
    have hsmul : HasDerivAt (fun lam : ℝ ↦ lam • δ) ((1 : ℝ) • δ) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const δ
    simpa only [one_smul, zero_sub] using hsmul.const_sub x₀
  have hf₂_at0 : HasFDerivAt f₂ (toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f₂ x₀))
      (x₀ - (0 : ℝ) • δ) := by
    simpa only [zero_smul, sub_zero] using hf₂.hasFDerivAt
  have hcomp : HasDerivAt (fun lam : ℝ ↦ f₂ (x₀ - lam • δ)) (-⟪δ, ∇ f₂ x₀⟫_ℝ) 0 := by
    have hc := hf₂_at0.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, toDual_apply_apply, map_neg, real_inner_comm] using hc
  have hdiff : HasDerivAt (fun lam : ℝ ↦ f₂ x₀ - f₂ (x₀ - lam • δ)) ⟪δ, ∇ f₂ x₀⟫_ℝ 0 := by
    simpa only [neg_neg] using hcomp.const_sub (f₂ x₀)
  have hslope := hdiff.tendsto_slope_zero_right
  simpa only [zero_add, zero_smul, sub_zero, sub_self, smul_eq_mul, ← div_eq_inv_mul] using hslope

private lemma theorem4_repaired_eventually_nhdsGT {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀) (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    ∀ᶠ lam : ℝ in 𝓝[>] 0,
      f₂ (x₀ - lam • ∇ f₂ x₀) < f₂ x₀ ∧ f₁ x₀ ≤ f₁ (x₀ - lam • ∇ f₂ x₀) := by
  have hpos_inner : 0 < ⟪∇ f₂ x₀, ∇ f₂ x₀⟫_ℝ := real_inner_self_pos.mpr hg₂
  have hrate := directional_first_order_rate_tendsto (δ := ∇ f₂ x₀) hf₂
  have hev₂ : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₂ (x₀ - lam • ∇ f₂ x₀) < f₂ x₀ := by
    have hgt : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        0 < (f₂ x₀ - f₂ (x₀ - lam • ∇ f₂ x₀)) / lam :=
      hrate.eventually (Ioi_mem_nhds hpos_inner)
    have hlam : ∀ᶠ lam : ℝ in 𝓝[>] 0, (0 : ℝ) < lam := eventually_nhdsWithin_of_forall fun _ h ↦ h
    filter_upwards [hgt, hlam] with lam hq hl
    have hmul : 0 < (f₂ x₀ - f₂ (x₀ - lam • ∇ f₂ x₀)) / lam * lam := mul_pos hq hl
    rw [div_mul_cancel₀ _ hl.ne'] at hmul
    linarith
  have htend_line : Tendsto (fun lam : ℝ ↦ x₀ - lam • ∇ f₂ x₀) (𝓝[>] 0) (𝓝 x₀) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ x₀ - lam • ∇ f₂ x₀) 0 :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    have h0 : x₀ - (0 : ℝ) • ∇ f₂ x₀ = x₀ := by simp
    exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hev₁ : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ x₀ ≤ f₁ (x₀ - lam • ∇ f₂ x₀) :=
    htend_line.eventually hmin₁
  exact hev₂.and hev₁

/-- Repaired strict descent along `∇ f₂ x₀` for sufficiently small positive step sizes: if `f₂`
has gradient `∇ f₂ x₀ ≠ 0` at `x₀` and `x₀` is a local minimum of `f₁`, then there exists
`lam₀ > 0` such that on `(0, lam₀)`, `f₂ (x₀ - lam • ∇ f₂ x₀) < f₂ x₀` and
`f₁ x₀ ≤ f₁ (x₀ - lam • ∇ f₂ x₀)`. -/
theorem theorem4_repaired_eventually_lt {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀,
      f₂ (x₀ - lam • ∇ f₂ x₀) < f₂ x₀ ∧ f₁ x₀ ≤ f₁ (x₀ - lam • ∇ f₂ x₀) :=
  nhdsGT_Ioo_of_eventually (theorem4_repaired_eventually_nhdsGT hf₂ hmin₁ hg₂)

/-- Repaired local equivalence for `\label{theo:secondary_grad_at_opt}` along `𝓝[>] 0`: under
`HasGradientAt f₂ (∇ f₂ x₀) x₀`, `IsLocalMin f₁ x₀`, and `∇ f₂ x₀ ≠ 0`, `nsPairObj` strictly
decreases along `x₀ - lam • ∇ f₂ x₀` iff `f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀` eventually as
`lam → 0⁺`. -/
theorem theorem4_repaired_step_iff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    ∀ᶠ lam : ℝ in 𝓝[>] 0,
      (nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) < nsPairObj f₁ f₂ x₀ ↔
        f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀) :=
  (theorem4_repaired_eventually_nhdsGT hf₂ hmin₁ hg₂).mono fun _ h ↦
    theorem4_finite_step_iff h.2 h.1

/-- Explicit interval form of `theorem4_repaired_step_iff` on `Set.Ioo 0 lam₀`. -/
theorem theorem4_repaired_step_iff_Ioo {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀,
      (nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) < nsPairObj f₁ f₂ x₀ ↔
        f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀) :=
  nhdsGT_Ioo_of_eventually (theorem4_repaired_step_iff hf₂ hmin₁ hg₂)

/-- Filter-germ equivalence form of `\label{theo:secondary_grad_at_opt}` (`main.tex:422-425`):
under `HasGradientAt f₂ (∇ f₂ x₀) x₀`, `IsLocalMin f₁ x₀`, and `∇ f₂ x₀ ≠ 0`, `∇ f₂ x₀` is a
locally improving direction for `nsPairObj f₁ f₂` on `𝓝[>] 0` iff `f₁` is locally invariant
along `x₀ - lam • ∇ f₂ x₀` on `𝓝[>] 0`. -/
theorem theorem4_repaired_eventually_step_iff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    (∀ᶠ lam : ℝ in 𝓝[>] 0, nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) < nsPairObj f₁ f₂ x₀) ↔
      (∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀) :=
  eventually_congr (theorem4_repaired_step_iff hf₂ hmin₁ hg₂)

/-- Canonical feasible direction set `Δ_{f₁} := {δ ∈ S^{n-1} ∪ {0} | ∀ᶠ λ in 𝓝[>] 0,
f₁ (x₀ - λ • δ) = f₁ x₀}` from `\label{cor:secondary_grad_at_opt}` (`main.tex:479`). -/
def feasibleSphereZeroDirs {n : ℕ} (f₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  { δ | (‖δ‖ = 1 ∨ δ = 0) ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δ) = f₁ x₀ }

/-- Membership characterization for `feasibleSphereZeroDirs`. -/
@[simp, grind =]
theorem mem_feasibleSphereZeroDirs_iff {n : ℕ} {f₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δ : EuclideanSpace ℝ (Fin n)} :
    δ ∈ feasibleSphereZeroDirs f₁ x₀ ↔
      (‖δ‖ = 1 ∨ δ = 0) ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δ) = f₁ x₀ :=
  Iff.rfl

/-- `0` always belongs to `feasibleSphereZeroDirs f₁ x₀` (`main.tex:489`). -/
theorem zero_mem_feasibleSphereZeroDirs {n : ℕ} (f₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ feasibleSphereZeroDirs f₁ x₀ :=
  ⟨Or.inr rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Necessary condition from `main.tex:485`: when `IsLocalMin f₁ x₀`, any direction
`δ ∈ S^{n-1} ∪ {0}` along which `nsPairObj f₁ f₂` eventually strictly decreases as `lam → 0⁺`
must belong to `feasibleSphereZeroDirs f₁ x₀`. -/
theorem mem_feasibleSphereZeroDirs_of_nsPairObj_lt {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ δ : EuclideanSpace ℝ (Fin n)}
    (hmin₁ : IsLocalMin f₁ x₀) (hδ : ‖δ‖ = 1 ∨ δ = 0)
    (hdec : ∀ᶠ lam : ℝ in 𝓝[>] 0, nsPairObj f₁ f₂ (x₀ - lam • δ) < nsPairObj f₁ f₂ x₀) :
    δ ∈ feasibleSphereZeroDirs f₁ x₀ := by
  refine ⟨hδ, ?_⟩
  have htend : Tendsto (fun lam : ℝ ↦ x₀ - lam • δ) (𝓝[>] 0) (𝓝 x₀) := by
    have hcont : ContinuousAt (fun lam : ℝ ↦ x₀ - lam • δ) 0 :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    have h0 : x₀ - (0 : ℝ) • δ = x₀ := by simp
    exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually hmin₁, hdec] with lam hle hlt
  rcases (nsPairObj_lt_iff f₁ f₂ (x₀ - lam • δ) x₀).mp hlt with hlt1 | ⟨heq, _⟩
  · exact absurd hlt1 (not_lt_of_ge hle)
  · exact heq

/-- First counterexample to `\label{cor:secondary_grad_at_opt}` (failure at `⟪δ, ∇ f₂ x₀⟫ = 0`,
`main.tex:492-500`): on `EuclideanSpace ℝ (Fin 2)` with `f₁ x = (x 0) ^ 2`,
`f₂ x = (x 1) ^ 2 - x 0`, `x₀ = 0`, and `δ = e₁`, `δ ∈ feasibleSphereZeroDirs f₁ x₀` maximizes
`⟪·, ∇ f₂ x₀⟫_ℝ` (at `0`) over `feasibleSphereZeroDirs f₁ x₀`, yet for every `lam > 0`,
`f₂ (x₀ - lam • δ) = lam ^ 2 > f₂ x₀` and `nsPairObj f₁ f₂ x₀ < nsPairObj f₁ f₂ (x₀ - lam • δ)`. -/
theorem corollary1_equality_counterexample :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1) ^ 2 - x 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let δ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧
      IsMinOn f₁ Set.univ x₀ ∧ IsLocalMin f₁ x₀ ∧
      ∇ f₂ x₀ = -EuclideanSpace.single 0 1 ∧ ∇ f₂ x₀ ≠ 0 ∧ ¬ IsLocalMin f₂ x₀ ∧
      ‖δ‖ = 1 ∧ δ ∈ feasibleSphereZeroDirs f₁ x₀ ∧ ⟪δ, ∇ f₂ x₀⟫_ℝ = 0 ∧
      IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δ ∧
      (∀ lam : ℝ, 0 < lam →
        f₁ (x₀ - lam • δ) = f₁ x₀ ∧ f₂ (x₀ - lam • δ) = lam ^ 2 ∧
        f₂ x₀ < f₂ (x₀ - lam • δ) ∧ nsPairObj f₁ f₂ x₀ < nsPairObj f₁ f₂ (x₀ - lam • δ)) := by
  intro f₁ f₂ x₀ δ
  have hC1 : ContDiff ℝ ⊤ f₁ := (contDiff_coord 0).pow 2
  have hC2 : ContDiff ℝ ⊤ f₂ := ((contDiff_coord 1).pow 2).sub (contDiff_coord 0)
  have hmin_univ : IsMinOn f₁ Set.univ x₀ := fun x _ ↦ by simpa [f₁, x₀] using sq_nonneg (x 0)
  have hmin_loc : IsLocalMin f₁ x₀ := Eventually.of_forall fun x ↦ by
    simpa [f₁, x₀] using sq_nonneg (x 0)
  have hgrad₂ : ∇ f₂ x₀ = -EuclideanSpace.single 0 1 := by
    simpa [f₂, x₀] using
      (hasGradientAt_sub (hasGradientAt_coord_sq 1 x₀) (hasGradientAt_coord 0 x₀)).gradient
  have hgrad_ne : ∇ f₂ x₀ ≠ 0 := fun h ↦ by
    simpa [EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad₂.symm.trans h)
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hnot_min₂ : ¬ IsLocalMin f₂ x₀ :=
    not_isLocalMin_of_dir_lt hnorm_e0 fun t ht ↦ by simpa [f₂, x₀, EuclideanSpace.single] using ht
  have hnorm_δ : ‖δ‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hf₁_δ : ∀ lam : ℝ, f₁ (x₀ - lam • δ) = f₁ x₀ := fun _ ↦ by simp [f₁, x₀, δ]
  have hδ_mem : δ ∈ feasibleSphereZeroDirs f₁ x₀ := ⟨Or.inl hnorm_δ, Eventually.of_forall hf₁_δ⟩
  have hinner_δ : ⟪δ, ∇ f₂ x₀⟫_ℝ = 0 := by
    rw [hgrad₂, inner_neg_right, EuclideanSpace.inner_single_right]
    simp [δ, EuclideanSpace.single]
  have hmax : IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δ := fun d hd ↦ by
    obtain ⟨lam, hfeq, hlam_pos⟩ :=
      (hd.2.and (eventually_nhdsWithin_of_forall fun _ h ↦ h)).exists
    have hsq : (-lam * d 0) ^ 2 = 0 := by simpa [f₁, x₀] using hfeq
    have hd0 : d 0 = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left (neg_ne_zero.mpr hlam_pos.ne')
    have hdin : ⟪d, ∇ f₂ x₀⟫_ℝ = 0 := by
      rw [hgrad₂, inner_neg_right, EuclideanSpace.inner_single_right]
      simp [hd0]
    change ⟪d, ∇ f₂ x₀⟫_ℝ ≤ ⟪δ, ∇ f₂ x₀⟫_ℝ
    rw [hdin, hinner_δ]
  refine ⟨hC1, hC2, hmin_univ, hmin_loc, hgrad₂, hgrad_ne, hnot_min₂, hnorm_δ, hδ_mem, hinner_δ,
    hmax, fun lam hlam ↦ ?_⟩
  have hf₂_val : f₂ (x₀ - lam • δ) = lam ^ 2 := by simp [f₂, x₀, δ]
  have hf₂_lt : f₂ x₀ < f₂ (x₀ - lam • δ) := by
    rw [show f₂ x₀ = 0 by simp [f₂, x₀], hf₂_val]
    exact sq_pos_of_pos hlam
  exact ⟨hf₁_δ lam, hf₂_val, hf₂_lt,
    (nsPairObj_lt_iff _ _ _ _).mpr (Or.inr ⟨(hf₁_δ lam).symm, hf₂_lt⟩)⟩

/-- Second counterexample to `\label{cor:secondary_grad_at_opt}` (arbitrarily small `lam > 0` with
strictly positive max rate `⟪δBar, ∇ f₂ x₀⟫_ℝ = 1 > 0`, `main.tex:472-481`): on
`EuclideanSpace ℝ (Fin 2)` with `f₁ x = (x 0 * x 1) ^ 2`, `f₂ x = x 0 + x 1 + (x 0) ^ 2`, and
`x₀ = 0`, `δBar = e₀ ∈ feasibleSphereZeroDirs f₁ x₀` maximizes `⟪·, ∇ f₂ x₀⟫_ℝ` over
`feasibleSphereZeroDirs f₁ x₀` with value `1 > 0`, yet for **every** `lam > 0` the feasible
direction `δ' = e₁ ∈ feasibleSphereZeroDirs f₁ x₀` achieves strictly smaller `f₂` and
`nsPairObj`. -/
theorem corollary1_small_step_tie_counterexample :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 * x 1) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + x 1 + (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let δBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let δ' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧
      IsMinOn f₁ Set.univ x₀ ∧ IsLocalMin f₁ x₀ ∧ ∇ f₂ x₀ ≠ 0 ∧ ¬ IsLocalMin f₂ x₀ ∧
      δBar ∈ feasibleSphereZeroDirs f₁ x₀ ∧ δ' ∈ feasibleSphereZeroDirs f₁ x₀ ∧
      ⟪δBar, ∇ f₂ x₀⟫_ℝ = 1 ∧ 0 < ⟪δBar, ∇ f₂ x₀⟫_ℝ ∧
      IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar ∧
      ∀ lam : ℝ, 0 < lam →
        f₂ (x₀ - lam • δ') < f₂ (x₀ - lam • δBar) ∧
          nsPairObj f₁ f₂ (x₀ - lam • δ') < nsPairObj f₁ f₂ (x₀ - lam • δBar) := by
  intro f₁ f₂ x₀ δBar δ'
  have hC1 : ContDiff ℝ ⊤ f₁ := ((contDiff_coord 0).mul (contDiff_coord 1)).pow 2
  have hC2 : ContDiff ℝ ⊤ f₂ :=
    ((contDiff_coord 0).add (contDiff_coord 1)).add ((contDiff_coord 0).pow 2)
  have hmin_univ : IsMinOn f₁ Set.univ x₀ := fun x _ ↦ by simpa [f₁, x₀] using sq_nonneg _
  have hmin_loc : IsLocalMin f₁ x₀ := Eventually.of_forall fun x ↦ by
    simpa [f₁, x₀] using sq_nonneg _
  have hgrad₂ : ∇ f₂ x₀ = δBar + δ' := by
    have hsum := hasGradientAt_add
      (hasGradientAt_add (hasGradientAt_coord 0 x₀) (hasGradientAt_coord 1 x₀))
      (hasGradientAt_coord_sq 0 x₀)
    simpa [f₂, x₀, δBar, δ'] using hsum.gradient
  have hgrad_ne : ∇ f₂ x₀ ≠ 0 := fun h ↦ by
    simpa [δBar, δ', EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hgrad₂.symm.trans h)
  have hnorm_δBar : ‖δBar‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hnorm_δ' : ‖δ'‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hnot_min₂ : ¬ IsLocalMin f₂ x₀ :=
    not_isLocalMin_of_dir_lt (by rw [norm_neg, hnorm_δ'] : ‖-δ'‖ = 1) fun t ht ↦ by
      simpa [f₂, x₀, δ', EuclideanSpace.single] using ht
  have hf₁_bar : ∀ lam : ℝ, f₁ (x₀ - lam • δBar) = f₁ x₀ := fun _ ↦ by
    simp [f₁, x₀, δBar, EuclideanSpace.single]
  have hf₁_p : ∀ lam : ℝ, f₁ (x₀ - lam • δ') = f₁ x₀ := fun _ ↦ by
    simp [f₁, x₀, δ', EuclideanSpace.single]
  have hmem_bar : δBar ∈ feasibleSphereZeroDirs f₁ x₀ :=
    ⟨Or.inl hnorm_δBar, Eventually.of_forall hf₁_bar⟩
  have hmem_p : δ' ∈ feasibleSphereZeroDirs f₁ x₀ :=
    ⟨Or.inl hnorm_δ', Eventually.of_forall hf₁_p⟩
  have hinner_bar : ⟪δBar, ∇ f₂ x₀⟫_ℝ = 1 := by
    rw [hgrad₂, inner_add_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp [δBar, EuclideanSpace.single]
  have hmax : IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar := fun d hd ↦ by
    obtain ⟨lam, hfeq, hlam_pos⟩ :=
      (hd.2.and (eventually_nhdsWithin_of_forall fun _ h ↦ h)).exists
    have hmul0 : (-lam * d 0) * (-lam * d 1) = 0 :=
      sq_eq_zero_iff.mp (by simpa [f₁, x₀] using hfeq)
    have hd01 : d 0 * d 1 = 0 := by
      have hlam_sq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
      exact (mul_eq_zero.mp (by linear_combination hmul0 : lam ^ 2 * (d 0 * d 1) = 0)).resolve_left
        hlam_sq
    have hnorm_sq : (d 0) ^ 2 + (d 1) ^ 2 ≤ 1 := by
      have hle1 : ‖d‖ ≤ 1 := hd.1.elim le_of_eq (fun h0 ↦ by simp [h0])
      have hsq1 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq1
    have hdin : ⟪d, ∇ f₂ x₀⟫_ℝ = d 0 + d 1 := by
      rw [hgrad₂, inner_add_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]
      simp
    change ⟪d, ∇ f₂ x₀⟫_ℝ ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ
    rw [hdin, hinner_bar]
    nlinarith [sq_nonneg (d 0 + d 1 - 1)]
  refine ⟨hC1, hC2, hmin_univ, hmin_loc, hgrad_ne, hnot_min₂, hmem_bar, hmem_p, hinner_bar,
    by rw [hinner_bar]; exact one_pos, hmax, fun lam hlam ↦ ?_⟩
  have hlt_f₂ : f₂ (x₀ - lam • δ') < f₂ (x₀ - lam • δBar) := by
    have hv1 : f₂ (x₀ - lam • δ') = -lam := by simp [f₂, x₀, δ', EuclideanSpace.single]
    have hv2 : f₂ (x₀ - lam • δBar) = -lam + lam ^ 2 := by
      simp [f₂, x₀, δBar, EuclideanSpace.single]
    rw [hv1, hv2]
    linarith [sq_pos_of_pos hlam]
  exact ⟨hlt_f₂, (nsPairObj_lt_iff _ _ _ _).mpr
    (Or.inr ⟨(hf₁_p lam).trans (hf₁_bar lam).symm, hlt_f₂⟩)⟩

/-- Third counterexample to `\label{cor:secondary_grad_at_opt}` (unique maximizer over the full
sphere at finite step `lam = 1`): on `EuclideanSpace ℝ (Fin 2)` with `f₁ x = 0`,
`f₂ x = 2 * x 0 + x 1 + 100 * (x 0) ^ 2`, and `x₀ = 0`, `δBar = (2 / √5) • e₀ + (1 / √5) • e₁`
maximizes `⟪·, ∇ f₂ x₀⟫_ℝ` over `feasibleSphereZeroDirs f₁ x₀`, yet at step `lam = 1` the feasible
unit direction `δ' = e₁ ∈ feasibleSphereZeroDirs f₁ x₀` gives strictly smaller `f₂` and
`nsPairObj`. -/
theorem corollary1_finite_step_counterexample :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * x 0 + x 1 + 100 * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let δBar : EuclideanSpace ℝ (Fin 2) :=
      (2 / Real.sqrt 5) • EuclideanSpace.single 0 1 +
        (1 / Real.sqrt 5) • EuclideanSpace.single 1 1
    let δ' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧
      IsLocalMin f₁ x₀ ∧ ∇ f₂ x₀ ≠ 0 ∧ ¬ IsLocalMin f₂ x₀ ∧
      ‖δBar‖ = 1 ∧ ‖δ'‖ = 1 ∧
      δBar ∈ feasibleSphereZeroDirs f₁ x₀ ∧ δ' ∈ feasibleSphereZeroDirs f₁ x₀ ∧
      IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar ∧
      f₂ (x₀ - (1 : ℝ) • δ') < f₂ (x₀ - (1 : ℝ) • δBar) ∧
      nsPairObj f₁ f₂ (x₀ - (1 : ℝ) • δ') < nsPairObj f₁ f₂ (x₀ - (1 : ℝ) • δBar) := by
  intro f₁ f₂ x₀ δBar δ'
  have hC1 : ContDiff ℝ ⊤ f₁ := contDiff_const
  have hC2 : ContDiff ℝ ⊤ f₂ :=
    (((contDiff_coord 0).const_smul (2 : ℝ)).add (contDiff_coord 1)).add
      (((contDiff_coord 0).pow 2).const_smul (100 : ℝ))
  have hmin_loc : IsLocalMin f₁ x₀ := Eventually.of_forall fun _ ↦ le_rfl
  let g₂ : EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hgrad₂ : ∇ f₂ x₀ = g₂ := by
    have h0 := hasGradientAt_const_mul 2 (hasGradientAt_coord 0 x₀)
    have h1 := hasGradientAt_coord 1 x₀
    have h2 := hasGradientAt_const_mul 100 (hasGradientAt_coord_sq 0 x₀)
    simpa [f₂, x₀, g₂] using (hasGradientAt_add (hasGradientAt_add h0 h1) h2).gradient
  have hgrad_ne : ∇ f₂ x₀ ≠ 0 := fun h ↦ by
    simpa [g₂, EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hgrad₂.symm.trans h)
  have hnorm_δ' : ‖δ'‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hnot_min₂ : ¬ IsLocalMin f₂ x₀ :=
    not_isLocalMin_of_dir_lt (by rw [norm_neg, hnorm_δ'] : ‖-δ'‖ = 1) fun t ht ↦ by
      simpa [f₂, x₀, δ', EuclideanSpace.single] using ht
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hδBar0 : δBar 0 = 2 / Real.sqrt 5 := by simp [δBar, EuclideanSpace.single]
  have hδBar1 : δBar 1 = 1 / Real.sqrt 5 := by simp [δBar, EuclideanSpace.single]
  have hnorm_δBar : ‖δBar‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg δBar) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hδBar0, hδBar1]
    field_simp [hs5_pos.ne']
    rw [hs5_sq]
    norm_num
  have hg₂0 : g₂ 0 = 2 := by simp [g₂, EuclideanSpace.single]
  have hg₂1 : g₂ 1 = 1 := by simp [g₂, EuclideanSpace.single]
  have hnorm_g₂ : ‖g₂‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hg₂0, hg₂1]
    norm_num
  have hinner_δBar : ⟪δBar, ∇ f₂ x₀⟫_ℝ = Real.sqrt 5 := by
    rw [hgrad₂, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hδBar0, hδBar1, hg₂0, hg₂1]
    field_simp [hs5_pos.ne']
    rw [hs5_sq]
    norm_num
  have hmax : IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar :=
    fun d hd ↦ by
      have hd_le : ‖d‖ ≤ 1 := hd.1.elim le_of_eq (fun h ↦ by simp [h])
      change ⟪d, ∇ f₂ x₀⟫_ℝ ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ
      rw [hinner_δBar, hgrad₂]
      calc ⟪d, g₂⟫_ℝ ≤ |⟪d, g₂⟫_ℝ| := le_abs_self _
        _ ≤ ‖d‖ * ‖g₂‖ := abs_real_inner_le_norm d g₂
        _ ≤ 1 * Real.sqrt 5 := by
          rw [hnorm_g₂]
          exact mul_le_mul_of_nonneg_right hd_le (Real.sqrt_nonneg 5)
        _ = Real.sqrt 5 := one_mul _
  have hf₂_δ' : f₂ (x₀ - (1 : ℝ) • δ') = -1 := by simp [f₂, x₀, δ']
  have hf₂_δBar : f₂ (x₀ - (1 : ℝ) • δBar) = 80 - Real.sqrt 5 := by
    have h0 : (x₀ - (1 : ℝ) • δBar) 0 = -(2 / Real.sqrt 5) := by simp [x₀, hδBar0]
    have h1 : (x₀ - (1 : ℝ) • δBar) 1 = -(1 / Real.sqrt 5) := by simp [x₀, hδBar1]
    change 2 * (x₀ - (1 : ℝ) • δBar) 0 + (x₀ - (1 : ℝ) • δBar) 1 +
      100 * ((x₀ - (1 : ℝ) • δBar) 0) ^ 2 = 80 - Real.sqrt 5
    rw [h0, h1]
    field_simp [hs5_pos.ne']
    rw [hs5_sq]
    ring
  have hs5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt_f₂ : f₂ (x₀ - (1 : ℝ) • δ') < f₂ (x₀ - (1 : ℝ) • δBar) := by
    rw [hf₂_δ', hf₂_δBar]
    linarith
  refine ⟨hC1, hC2, hmin_loc, hgrad_ne, hnot_min₂, hnorm_δBar, hnorm_δ',
    ⟨Or.inl hnorm_δBar, Eventually.of_forall fun _ ↦ rfl⟩,
    ⟨Or.inl hnorm_δ', Eventually.of_forall fun _ ↦ rfl⟩,
    hmax, hlt_f₂, ?_⟩
  rw [nsPairObj_lt_iff]
  exact Or.inr ⟨rfl, hlt_f₂⟩

/-- Repaired first-order optimality characterization for `\label{cor:secondary_grad_at_opt}`:
if `δBar` maximizes `δ ↦ ⟪δ, ∇ f₂ x₀⟫_ℝ` over a direction set `Δ` containing `0`, then
`0 ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ`, `δBar` maximizes the first-order infinitesimal decrease rate of `f₂`
over `Δ` (`(f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam` has nonnegative limit
`⟪δBar, ∇ f₂ x₀⟫_ℝ - ⟪δ, ∇ f₂ x₀⟫_ℝ` as `lam → 0⁺`), and any `δ ∈ Δ` with strictly smaller
inner product is eventually strictly beaten in `f₂` for small `lam > 0`. -/
theorem corollary1_first_order_rate_isMaxOn {n : ℕ} {f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δBar : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    {Δ : Set (EuclideanSpace ℝ (Fin n))} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Δ)
    (hmax : IsMaxOn (fun δ ↦ ⟪δ, ∇ f₂ x₀⟫_ℝ) Δ δBar) :
    0 ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ ∧
      ∀ δ ∈ Δ,
        Tendsto (fun lam : ℝ ↦ (f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam) (𝓝[>] 0)
            (𝓝 (⟪δBar, ∇ f₂ x₀⟫_ℝ - ⟪δ, ∇ f₂ x₀⟫_ℝ)) ∧
          0 ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ - ⟪δ, ∇ f₂ x₀⟫_ℝ ∧
          (⟪δ, ∇ f₂ x₀⟫_ℝ < ⟪δBar, ∇ f₂ x₀⟫_ℝ →
            ∀ᶠ lam : ℝ in 𝓝[>] 0, f₂ (x₀ - lam • δBar) < f₂ (x₀ - lam • δ)) := by
  have hnonneg : 0 ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ := by
    have h : ⟪(0 : EuclideanSpace ℝ (Fin n)), ∇ f₂ x₀⟫_ℝ ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ := hmax h0
    simpa only [inner_zero_left] using h
  refine ⟨hnonneg, fun δ hδ ↦ ?_⟩
  have hdiff_lim : Tendsto
      (fun lam : ℝ ↦ (f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam) (𝓝[>] 0)
      (𝓝 (⟪δBar, ∇ f₂ x₀⟫_ℝ - ⟪δ, ∇ f₂ x₀⟫_ℝ)) := by
    have h1 := directional_first_order_rate_tendsto (δ := δBar) hf₂
    have h2 := directional_first_order_rate_tendsto (δ := δ) hf₂
    have hsub := h1.sub h2
    refine hsub.congr fun lam ↦ ?_
    ring
  refine ⟨hdiff_lim, sub_nonneg.mpr (hmax hδ), fun hlt ↦ ?_⟩
  have hpos_gap : 0 < ⟪δBar, ∇ f₂ x₀⟫_ℝ - ⟪δ, ∇ f₂ x₀⟫_ℝ := sub_pos.mpr hlt
  have hq : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      0 < (f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam :=
    hdiff_lim.eventually (Ioi_mem_nhds hpos_gap)
  have hlam : ∀ᶠ lam : ℝ in 𝓝[>] 0, (0 : ℝ) < lam := eventually_nhdsWithin_of_forall fun _ h ↦ h
  filter_upwards [hq, hlam] with lam hq_lam hpos_lam
  have hmul : 0 < (f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam * lam :=
    mul_pos hq_lam hpos_lam
  rw [div_mul_cancel₀ _ hpos_lam.ne'] at hmul
  linarith

/-- Strict descent sufficiency in `\label{cor:secondary_grad_at_opt}`: when `0 < ⟪δBar, ∇ f₂ x₀⟫_ℝ`
and `f₁ (x₀ - lam • δBar) = f₁ x₀` eventually as `lam → 0⁺`, both `f₂` and `nsPairObj f₁ f₂`
strictly decrease along `x₀ - lam • δBar` for all sufficiently small `lam > 0`. -/
theorem corollary1_strict_descent_of_pos_rate {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δBar : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hpos : 0 < ⟪δBar, ∇ f₂ x₀⟫_ℝ)
    (hf₁ : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δBar) = f₁ x₀) :
    ∀ᶠ lam : ℝ in 𝓝[>] 0,
      f₂ (x₀ - lam • δBar) < f₂ x₀ ∧
        nsPairObj f₁ f₂ (x₀ - lam • δBar) < nsPairObj f₁ f₂ x₀ := by
  have hrate := directional_first_order_rate_tendsto (δ := δBar) hf₂
  have hq : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < (f₂ x₀ - f₂ (x₀ - lam • δBar)) / lam :=
    hrate.eventually (Ioi_mem_nhds hpos)
  have hlam : ∀ᶠ lam : ℝ in 𝓝[>] 0, (0 : ℝ) < lam := eventually_nhdsWithin_of_forall fun _ h ↦ h
  filter_upwards [hq, hlam, hf₁] with lam hq_lam hpos_lam hf₁_eq
  have hmul : 0 < (f₂ x₀ - f₂ (x₀ - lam • δBar)) / lam * lam := mul_pos hq_lam hpos_lam
  rw [div_mul_cancel₀ _ hpos_lam.ne'] at hmul
  have hf₂_lt : f₂ (x₀ - lam • δBar) < f₂ x₀ := by linarith
  refine ⟨hf₂_lt, ?_⟩
  rw [nsPairObj_lt_iff]
  exact Or.inr ⟨hf₁_eq, hf₂_lt⟩

/-- Explicit open-interval form `(0, lam₀)` of `corollary1_strict_descent_of_pos_rate`. -/
theorem corollary1_strict_descent_of_pos_rate_Ioo {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δBar : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hpos : 0 < ⟪δBar, ∇ f₂ x₀⟫_ℝ)
    (hf₁ : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δBar) = f₁ x₀) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀,
      f₂ (x₀ - lam • δBar) < f₂ x₀ ∧
        nsPairObj f₁ f₂ (x₀ - lam • δBar) < nsPairObj f₁ f₂ x₀ :=
  nhdsGT_Ioo_of_eventually (corollary1_strict_descent_of_pos_rate hf₂ hpos hf₁)

/-- Comparison of `nsPairObj` across two feasible directions: if `δBar` and `δ` both preserve `f₁`
near `lam = 0⁺` and `⟪δ, ∇ f₂ x₀⟫_ℝ < ⟪δBar, ∇ f₂ x₀⟫_ℝ`, then `δBar` achieves strictly smaller
`nsPairObj` than `δ` for all sufficiently small `lam > 0`. -/
theorem corollary1_strict_improvement_vs_dir {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δBar δ : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    {Δ : Set (EuclideanSpace ℝ (Fin n))} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Δ)
    (hmax : IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) Δ δBar) (hδ : δ ∈ Δ)
    (hlt : ⟪δ, ∇ f₂ x₀⟫_ℝ < ⟪δBar, ∇ f₂ x₀⟫_ℝ)
    (hf₁_bar : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δBar) = f₁ x₀)
    (hf₁_δ : ∀ᶠ lam : ℝ in 𝓝[>] 0, f₁ (x₀ - lam • δ) = f₁ x₀) :
    ∀ᶠ lam : ℝ in 𝓝[>] 0,
      nsPairObj f₁ f₂ (x₀ - lam • δBar) < nsPairObj f₁ f₂ (x₀ - lam • δ) := by
  have hev_f₂ := ((corollary1_first_order_rate_isMaxOn hf₂ h0 hmax).2 δ hδ).2.2 hlt
  filter_upwards [hev_f₂, hf₁_bar, hf₁_δ] with lam hf₂_lt h1_bar h1_δ
  rw [nsPairObj_lt_iff]
  exact Or.inr ⟨h1_bar.trans h1_δ.symm, hf₂_lt⟩

/-- Non-strict `\eqref{eq:f_grad_dec}` form of `\label{theo:secondary_grad_at_opt}`: under
`HasGradientAt f₂ (∇ f₂ x₀) x₀`, `IsLocalMin f₁ x₀`, and `∇ f₂ x₀ ≠ 0`, non-strict decrease
`nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) ≤ nsPairObj f₁ f₂ x₀` is also equivalent to
`f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀` eventually as `lam → 0⁺`, and the hyperreal gradient
decomposition `(∇ f₁ x₀ i : ℝ*) + ε * (∇ f₂ x₀ i : ℝ*) = ε * (∇ f₂ x₀ i : ℝ*)` holds when `f₁`
is differentiable at `x₀`. -/
theorem theorem4_repaired_le_step_iff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf₁ : DifferentiableAt ℝ f₁ x₀)
    (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀) (hmin₁ : IsLocalMin f₁ x₀) (hg₂ : ∇ f₂ x₀ ≠ 0) :
    (∀ i : Fin n, (∇ f₁ x₀ i : ℝ*) + Hyperreal.epsilon * (∇ f₂ x₀ i : ℝ*) =
        Hyperreal.epsilon * (∇ f₂ x₀ i : ℝ*)) ∧
      ∀ᶠ lam : ℝ in 𝓝[>] 0,
        (nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) ≤ nsPairObj f₁ f₂ x₀ ↔
          f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀) := by
  have h0 : ∇ f₁ x₀ = 0 := gradient_eq_zero_of_isLocalMin hf₁ hmin₁
  refine ⟨fun i ↦ by simp [h0], ?_⟩
  refine (theorem4_repaired_eventually_nhdsGT hf₂ hmin₁ hg₂).mono fun lam ⟨hf₂_lt, hf₁_le⟩ ↦ ?_
  rw [nsPairObj_le_iff]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd hlt (not_lt_of_ge hf₁_le)) And.left,
    fun heq ↦ Or.inr ⟨heq, hf₂_lt.le⟩⟩

/-- **Bidirectional first-order hyperreal equivalence for `\label{cor:secondary_grad_at_opt}`**:
for `δBar ∈ feasibleSphereZeroDirs f₁ x₀`, `δBar` maximizes `δ ↦ ⟪δ, ∇ f₂ x₀⟫_ℝ` over
`feasibleSphereZeroDirs f₁ x₀` if and only if `δBar` dominates every
`δ ∈ feasibleSphereZeroDirs f₁ x₀` on `nsPairObj f₁ f₂` up to arbitrary positive first-order
`ε * (r * lam)` slack as `lam → 0⁺`. -/
theorem corollary1_repaired_iff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ δBar : EuclideanSpace ℝ (Fin n)} (hf₂ : HasGradientAt f₂ (∇ f₂ x₀) x₀)
    (hδBar : δBar ∈ feasibleSphereZeroDirs f₁ x₀) :
    IsMaxOn (fun δ ↦ ⟪δ, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar ↔
      ∀ δ ∈ feasibleSphereZeroDirs f₁ x₀, ∀ r : ℝ, 0 < r →
        ∀ᶠ lam : ℝ in 𝓝[>] 0,
          nsPairObj f₁ f₂ (x₀ - lam • δBar) ≤
            nsPairObj f₁ f₂ (x₀ - lam • δ) + Hyperreal.epsilon * ((r * lam : ℝ) : ℝ*) := by
  constructor
  · intro hmax δ hδ r hr
    have hlim := ((corollary1_first_order_rate_isMaxOn hf₂
      (zero_mem_feasibleSphereZeroDirs f₁ x₀) hmax).2 δ hδ)
    have hgt : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        -r < (f₂ (x₀ - lam • δ) - f₂ (x₀ - lam • δBar)) / lam :=
      hlim.1.eventually (Ioi_mem_nhds (by linarith [hlim.2.1]))
    have hlam : ∀ᶠ lam : ℝ in 𝓝[>] 0, (0 : ℝ) < lam :=
      eventually_nhdsWithin_of_forall fun _ h ↦ h
    filter_upwards [hgt, hlam, hδBar.2, hδ.2] with lam hq hl h1_bar h1_δ
    have hmul := mul_lt_mul_of_pos_right hq hl
    rw [div_mul_cancel₀ _ hl.ne'] at hmul
    have hf₂_le : f₂ (x₀ - lam • δBar) ≤ f₂ (x₀ - lam • δ) + r * lam := by linarith
    simp only [nsPairObj_apply, h1_bar, h1_δ]
    calc (f₁ x₀ : ℝ*) + Hyperreal.epsilon * (f₂ (x₀ - lam • δBar) : ℝ*)
          ≤ (f₁ x₀ : ℝ*) + Hyperreal.epsilon * ((f₂ (x₀ - lam • δ) + r * lam : ℝ) : ℝ*) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (Hyperreal.coe_le_coe.mpr hf₂_le)
              Hyperreal.epsilon_pos.le) _
      _ = (f₁ x₀ : ℝ*) + Hyperreal.epsilon * (f₂ (x₀ - lam • δ) : ℝ*) +
            Hyperreal.epsilon * ((r * lam : ℝ) : ℝ*) := by push_cast; ring
  · intro hdom δ hδ
    change ⟪δ, ∇ f₂ x₀⟫_ℝ ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ
    by_contra hnot
    push Not at hnot
    let r : ℝ := (⟪δ, ∇ f₂ x₀⟫_ℝ - ⟪δBar, ∇ f₂ x₀⟫_ℝ) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hnot)
    have hdiff : Tendsto (fun lam : ℝ ↦ (f₂ (x₀ - lam • δBar) - f₂ (x₀ - lam • δ)) / lam)
        (𝓝[>] 0) (𝓝 (⟪δ, ∇ f₂ x₀⟫_ℝ - ⟪δBar, ∇ f₂ x₀⟫_ℝ)) :=
      ((directional_first_order_rate_tendsto (δ := δ) hf₂).sub
        (directional_first_order_rate_tendsto (δ := δBar) hf₂)).congr fun _ ↦ by ring
    have hgt : ∀ᶠ lam : ℝ in 𝓝[>] 0,
        r < (f₂ (x₀ - lam • δBar) - f₂ (x₀ - lam • δ)) / lam :=
      hdiff.eventually (Ioi_mem_nhds (by dsimp [r]; linarith))
    have hlam : ∀ᶠ lam : ℝ in 𝓝[>] 0, (0 : ℝ) < lam :=
      eventually_nhdsWithin_of_forall fun _ h ↦ h
    have hev_false : ∀ᶠ _ : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hdom δ hδ r hr_pos, hgt, hlam, hδBar.2, hδ.2] with
        lam hle hq hl h1_bar h1_δ
      have hmul := mul_lt_mul_of_pos_right hq hl
      rw [div_mul_cancel₀ _ hl.ne'] at hmul
      have hf₂_gt : f₂ (x₀ - lam • δ) + r * lam < f₂ (x₀ - lam • δBar) := by linarith
      have hns_gt : nsPairObj f₁ f₂ (x₀ - lam • δ) + Hyperreal.epsilon * ((r * lam : ℝ) : ℝ*) <
          nsPairObj f₁ f₂ (x₀ - lam • δBar) := by
        simp only [nsPairObj_apply, h1_bar, h1_δ]
        calc (f₁ x₀ : ℝ*) + Hyperreal.epsilon * (f₂ (x₀ - lam • δ) : ℝ*) +
                Hyperreal.epsilon * ((r * lam : ℝ) : ℝ*)
              = (f₁ x₀ : ℝ*) + Hyperreal.epsilon * ((f₂ (x₀ - lam • δ) + r * lam : ℝ) : ℝ*) := by
                push_cast; ring
          _ < (f₁ x₀ : ℝ*) + Hyperreal.epsilon * (f₂ (x₀ - lam • δBar) : ℝ*) :=
                add_lt_add_right (mul_lt_mul_of_pos_left (Hyperreal.coe_lt_coe.mpr hf₂_gt)
                  Hyperreal.epsilon_pos) _
      exact hns_gt.not_ge hle
    exact hev_false.exists.choose_spec

/-- Joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying
all hypotheses of `theorem4_repaired_step_iff` and `corollary1_repaired_iff` with non-constant `f₁`,
strict positive decrease rate, and strict `nsPairObj` descent. -/
theorem theorem4_corollary1_joint_witness :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * x 1 + (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let δBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ContDiff ℝ ⊤ f₁ ∧ ContDiff ℝ ⊤ f₂ ∧ f₁ (EuclideanSpace.single 0 1) ≠ f₁ x₀ ∧
      IsMinOn f₁ Set.univ x₀ ∧ IsLocalMin f₁ x₀ ∧ ¬ IsLocalMin f₂ x₀ ∧ ∇ f₂ x₀ ≠ 0 ∧
      δBar ∈ feasibleSphereZeroDirs f₁ x₀ ∧ ⟪δBar, ∇ f₂ x₀⟫_ℝ = 2 ∧
      IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar ∧
      (∀ lam : ℝ, 0 < lam →
        f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀ ∧
          nsPairObj f₁ f₂ (x₀ - lam • ∇ f₂ x₀) < nsPairObj f₁ f₂ x₀ ∧
          nsPairObj f₁ f₂ (x₀ - lam • δBar) < nsPairObj f₁ f₂ x₀) := by
  intro f₁ f₂ x₀ δBar
  have hC1 : ContDiff ℝ ⊤ f₁ := (contDiff_coord 0).pow 2
  have hC2 : ContDiff ℝ ⊤ f₂ := ((contDiff_coord 1).const_smul (2 : ℝ)).add hC1
  have hnonconst : f₁ (EuclideanSpace.single 0 1) ≠ f₁ x₀ := by simp [f₁, x₀]
  have hmin_univ : IsMinOn f₁ Set.univ x₀ := fun x _ ↦ by simpa [f₁, x₀] using sq_nonneg (x 0)
  have hmin_loc : IsLocalMin f₁ x₀ := Eventually.of_forall fun x ↦ by
    simpa [f₁, x₀] using sq_nonneg (x 0)
  have hgrad₂ : ∇ f₂ x₀ = (2 : ℝ) • δBar := by
    have hsum := hasGradientAt_add (hasGradientAt_const_mul 2 (hasGradientAt_coord 1 x₀))
      (hasGradientAt_coord_sq 0 x₀)
    simpa [f₂, x₀, δBar] using hsum.gradient
  have hgrad_ne : ∇ f₂ x₀ ≠ 0 := fun h ↦ by
    simpa [δBar, EuclideanSpace.single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hgrad₂.symm.trans h)
  have hnorm_δBar : ‖δBar‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hnot_min₂ : ¬ IsLocalMin f₂ x₀ :=
    not_isLocalMin_of_dir_lt (by rw [norm_neg, hnorm_δBar] : ‖-δBar‖ = 1) fun t ht ↦ by
      simpa [f₂, x₀, δBar, EuclideanSpace.single] using ht
  have hmem : δBar ∈ feasibleSphereZeroDirs f₁ x₀ :=
    ⟨Or.inl hnorm_δBar, Eventually.of_forall fun _ ↦ by simp [f₁, x₀, δBar]⟩
  have hinner : ⟪δBar, ∇ f₂ x₀⟫_ℝ = 2 := by
    rw [hgrad₂, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [δBar]
  have hmax : IsMaxOn (fun d ↦ ⟪d, ∇ f₂ x₀⟫_ℝ) (feasibleSphereZeroDirs f₁ x₀) δBar :=
    fun d hd ↦ by
      have hd_le : ‖d‖ ≤ 1 := hd.1.elim le_of_eq (fun h0 ↦ by simp [h0])
      have hd1_le : d 1 ≤ 1 := by
        have hsq1 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq1
        nlinarith [sq_nonneg (d 0), sq_nonneg (d 1 - 1)]
      change ⟪d, ∇ f₂ x₀⟫_ℝ ≤ ⟪δBar, ∇ f₂ x₀⟫_ℝ
      rw [hinner, hgrad₂, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simpa using mul_le_mul_of_nonneg_left hd1_le (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨hC1, hC2, hnonconst, hmin_univ, hmin_loc, hnot_min₂, hgrad_ne, hmem, hinner, hmax,
    fun lam hlam ↦ ?_⟩
  have hf1_g : f₁ (x₀ - lam • ∇ f₂ x₀) = f₁ x₀ := by simp [hgrad₂, f₁, x₀, δBar]
  have hf2_g : f₂ (x₀ - lam • ∇ f₂ x₀) < f₂ x₀ := by
    have hv : f₂ (x₀ - lam • ∇ f₂ x₀) = -4 * lam := by
      simp [hgrad₂, f₂, x₀, δBar, EuclideanSpace.single]
      ring
    rw [hv, show f₂ x₀ = 0 by simp [f₂, x₀]]
    linarith
  have hf1_b : f₁ (x₀ - lam • δBar) = f₁ x₀ := by simp [f₁, x₀, δBar]
  have hf2_b : f₂ (x₀ - lam • δBar) < f₂ x₀ := by
    have hv : f₂ (x₀ - lam • δBar) = -2 * lam := by simp [f₂, x₀, δBar, EuclideanSpace.single]
    rw [hv, show f₂ x₀ = 0 by simp [f₂, x₀]]
    linarith
  exact ⟨hf1_g, (nsPairObj_lt_iff _ _ _ _).mpr (Or.inr ⟨hf1_g, hf2_g⟩),
    (nsPairObj_lt_iff _ _ _ _).mpr (Or.inr ⟨hf1_b, hf2_b⟩)⟩

end SecondaryGradient

end Papers.arxiv_2409_16956
