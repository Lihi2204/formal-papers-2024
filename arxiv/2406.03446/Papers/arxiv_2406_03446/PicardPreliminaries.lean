module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Cristina Maria Pacurar,
   Bessem Samet, "Fixed point results for contractions of polynomial type", arXiv:2406.03446,
   https://arxiv.org/abs/2406.03446, DOI: https://doi.org/10.1515/dema-2025-0098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Discrete Metrics, Picard Continuity, and Picard Operators for `arxiv-2406.03446`

Foundational metric and operator infrastructure for Mohamed Jleli, Cristina Maria Păcurar, and
Bessem Samet, *Fixed point results for contractions of polynomial type*
(`main.tex`), proved under standard Lean axioms inside
`namespace Papers.«arxiv-2406.03446»`.

## Main declarations

- `DiscreteMetric`, `DiscreteMetric.instMetricSpace`, `DiscreteMetric.instDiscreteUniformity`:
  unit discrete metric space ($d(x, y) = 0$ if $x = y$, $1$ if $x \ne y$) inducing the discrete
  uniformity, discrete topology, and completeness without requiring `[DecidableEq α]`.
- `IsPicardContinuous`, `isPicardContinuous_iff_dist_tendsto_zero`,
  `IsPicardContinuous.of_continuous`, `IsPicardContinuous.isFixedPt_of_tendsto_iterate`:
  Picard-continuous mappings (`\label{ddef-2.8}`, Definition 2.7), continuity implication, and
  fixed-point persistence of convergent Picard orbits.
- `IsWeaklyPicardOperator`, `IsPicardOperator`, `IsPicardOperator.of_contractingWith`,
  `exists_fixedPt_tendsto_iterate_of_berinde`: weakly Picard operators (Definition 3.2), Picard
  operators, Banach contraction bridge, and Berinde almost-contraction orbit convergence.
- `iccRightEndpointStepMap`, `picardDiscontinuousIccMap`,
  `iterate_picardDiscontinuousIccMap_eq_of_two_le`,
  `isPicardContinuous_picardDiscontinuousIccMap`,
  `not_continuousAt_picardDiscontinuousIccMap`: Example 2.8 (`\label{ex2.9}`) on $[a, b]$ ($a < b$),
  separating Picard continuity from continuity.

## Source correspondence

- Source file: `main.tex`
- `\label{Banach-CT}` (`lines 84–96`) and `\label{def1.1}`–`\label{T1.2}` (`lines 102–118`):
  `IsPicardOperator.of_contractingWith`, `exists_fixedPt_tendsto_iterate_of_berinde`
- `\label{ex2.7}` & `\label{example-3.6}` discrete metric carrier (`lines 328–335, 660–667`):
  `DiscreteMetric`, `DiscreteMetric.dist_eq`, `DiscreteMetric.dist_ofVal`,
  `DiscreteMetric.continuous`
- `\label{ddef-2.8}` (Definition 2.7 & unnumbered remark, `lines 393–402`): `IsPicardContinuous`,
  `isPicardContinuous_def`, `isPicardContinuous_iff`, `isPicardContinuous_iff_dist_tendsto_zero`,
  `IsPicardContinuous.of_continuous`, `IsPicardContinuous.tendsto_iterate_succ`,
  `IsPicardContinuous.isFixedPt_of_tendsto_iterate`, `exists_isPicardContinuous_not_continuous_icc`
- `\label{ex2.9}` (Example 2.8, `lines 405–427`): `iccRightEndpointStepMap`,
  `iccRightEndpointStepMap_def`, `iccRightEndpointStepMap_apply`,
  `iterate_iccRightEndpointStepMap_eq_of_two_le`, `isPicardContinuous_iccRightEndpointStepMap`,
  `not_continuousAt_iccRightEndpointStepMap`, `not_continuous_iccRightEndpointStepMap`,
  `picardDiscontinuousIccMap`, `picardDiscontinuousIccMap_def`,
  `coe_picardDiscontinuousIccMap_apply`, `iterate_picardDiscontinuousIccMap_eq_of_two_le`,
  `isPicardOperator_picardDiscontinuousIccMap`, `isPicardContinuous_picardDiscontinuousIccMap`,
  `not_continuousAt_picardDiscontinuousIccMap`, `not_continuous_picardDiscontinuousIccMap`
- Definition 3.2 (weakly Picard operator, `lines 539–545`): `IsWeaklyPicardOperator`,
  `isWeaklyPicardOperator_def`, `isWeaklyPicardOperator_iff`, `IsPicardOperator`,
  `isPicardOperator_def`, `isPicardOperator_iff`, `not_isWeaklyPicardOperator_add_one`
-/

public section

namespace Papers.arxiv_2406_03446

open Filter Function Metric Set
open scoped Topology NNReal

/-! ### Unit Discrete Metric Space Carrier -/

/-- Type copy of `α` equipped with the unit discrete metric ($d(x, y) = 0$ if $x = y$ and
$d(x, y) = 1$ if $x \ne y$), used for the finite discrete metric examples in `main.tex`. -/
@[ext]
structure DiscreteMetric (α : Type*) where
  /-- Wraps an element of `α` in `DiscreteMetric α`. -/
  ofVal ::
  /-- Underlying element of `α`. -/
  val : α

namespace DiscreteMetric

/-- Unwrapping `ofVal x` recovers `x`. -/
@[simp] lemma val_ofVal {α : Type*} (x : α) : (ofVal x).val = x := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp] lemma ofVal_val {α : Type*} (x : DiscreteMetric α) : ofVal x.val = x := rfl

/-- `DiscreteMetric.ofVal` is injective. -/
@[grind =] lemma ofVal_inj {α : Type*} {x y : α} : ofVal x = ofVal y ↔ x = y :=
  ⟨congrArg val, congrArg ofVal⟩

/-- `DiscreteMetric.val` is injective. -/
@[simp, grind =] lemma val_inj {α : Type*} {x y : DiscreteMetric α} : x.val = y.val ↔ x = y :=
  DiscreteMetric.ext_iff.symm

/-- Canonical equivalence between `α` and `DiscreteMetric α`. -/
def equiv {α : Type*} : α ≃ DiscreteMetric α := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit definition of `DiscreteMetric.equiv`. -/
lemma equiv_def {α : Type*} :
    (equiv : α ≃ DiscreteMetric α) = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Transfer `Nonempty` from `α` to `DiscreteMetric α`. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (DiscreteMetric α) :=
  Equiv.nonempty equiv.symm

/-- Transfer `Inhabited` from `α` to `DiscreteMetric α`. -/
instance instInhabited {α : Type*} [Inhabited α] : Inhabited (DiscreteMetric α) :=
  ⟨ofVal default⟩

/-- Transfer `Subsingleton` from `α` to `DiscreteMetric α`. -/
instance instSubsingleton {α : Type*} [Subsingleton α] : Subsingleton (DiscreteMetric α) :=
  equiv.symm.injective.subsingleton

/-- Transfer `Nontrivial` from `α` to `DiscreteMetric α`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (DiscreteMetric α) :=
  equiv.injective.nontrivial

/-- Transfer `DecidableEq` from `α` to `DiscreteMetric α`. -/
instance instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (DiscreteMetric α) :=
  equiv.symm.decidableEq

/-- Transfer `Finite` from `α` to `DiscreteMetric α`. -/
instance instFinite {α : Type*} [Finite α] : Finite (DiscreteMetric α) :=
  Finite.of_equiv α equiv

/-- Transfer `Fintype` from `α` to `DiscreteMetric α`. -/
instance instFintype {α : Type*} [Fintype α] : Fintype (DiscreteMetric α) :=
  Fintype.ofEquiv α equiv

/-- Unit discrete metric space structure on `DiscreteMetric α`: $d(x, y) = 0$ if $x = y$ and
$d(x, y) = 1$ if $x \ne y$, without requiring `DecidableEq α`. -/
noncomputable instance instMetricSpace {α : Type*} : MetricSpace (DiscreteMetric α) where
  dist x y := @ite ℝ (x = y) (Classical.propDecidable _) 0 1
  dist_self _ := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by split_ifs <;> subst_vars <;> first | tauto | norm_num
  eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h

/-- Distance evaluation on `DiscreteMetric α` polymorphic over `Decidable (x = y)`. -/
@[simp, grind =] lemma dist_eq {α : Type*} (x y : DiscreteMetric α) [Decidable (x = y)] :
    dist x y = if x = y then 0 else 1 := by
  change @ite ℝ (x = y) (Classical.propDecidable (x = y)) 0 1 = if x = y then 0 else 1; congr

/-- Distance evaluation on wrapped elements `ofVal x` and `ofVal y`. -/
@[simp 1100, grind =] lemma dist_ofVal {α : Type*} (x y : α) [Decidable (x = y)] :
    dist (ofVal x) (ofVal y) = if x = y then 0 else 1 := by
  classical rw [dist_eq]; by_cases h : x = y <;> simp [h]

/-- Distinct points in `DiscreteMetric α` have unit distance $1$. -/
lemma dist_of_ne {α : Type*} {x y : DiscreteMetric α} (h : x ≠ y) : dist x y = 1 := by
  classical rw [dist_eq, ite_eq_right h]

/-- The unit discrete metric induces the discrete uniformity on `DiscreteMetric α` (and hence
synthesizes `DiscreteTopology`, `CompleteSpace`, and `[Finite α] → CompactSpace`). -/
instance instDiscreteUniformity {α : Type*} : DiscreteUniformity (DiscreteMetric α) := by
  rw [discreteUniformity_iff_setRelId_mem_uniformity, Metric.mem_uniformity_dist]
  refine ⟨1 / 2, by norm_num, fun {x y} hxy ↦ ?_⟩
  by_contra hne; rw [dist_of_ne hne] at hxy; linarith

/-- Every mapping out of `DiscreteMetric α` into a topological space is continuous. -/
theorem continuous {α β : Type*} [TopologicalSpace β] (f : DiscreteMetric α → β) :
    Continuous f :=
  continuous_of_discreteTopology

end DiscreteMetric

/-! ### Picard-Continuous Mappings (Definition 2.7, `\label{ddef-2.8}`) -/

/-- A self-mapping $T : X \to X$ on a topological space is *Picard-continuous* (`\label{ddef-2.8}`,
Definition 2.7) if for all $z, w \in X$, convergence $\lim_{n \to \infty} T^{[n]}(z) = w$ implies
$\lim_{n \to \infty} T(T^{[n]}(z)) = T(w)$. -/
def IsPicardContinuous {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ z w : X, Tendsto (fun n ↦ T^[n] z) atTop (𝓝 w) →
    Tendsto (fun n ↦ T (T^[n] z)) atTop (𝓝 (T w))

/-- Explicit unapplied definition of `IsPicardContinuous`. -/
lemma isPicardContinuous_def {X : Type*} [TopologicalSpace X] :
    (IsPicardContinuous : (X → X) → Prop) = fun T ↦ ∀ z w : X,
      Tendsto (fun n ↦ T^[n] z) atTop (𝓝 w) → Tendsto (fun n ↦ T (T^[n] z)) atTop (𝓝 (T w)) := by
  rfl

/-- Unfolding characterization of `IsPicardContinuous T`. -/
@[grind =] lemma isPicardContinuous_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsPicardContinuous T ↔ ∀ z w : X, Tendsto (fun n ↦ T^[n] z) atTop (𝓝 w) →
      Tendsto (fun n ↦ T (T^[n] z)) atTop (𝓝 (T w)) := by rfl

/-- Metric/pseudometric characterization of `IsPicardContinuous` matching `\label{ddef-2.8}`:
$d(T^{[n]}(z), w) \to 0$ implies $d(T(T^{[n]}(z)), T(w)) \to 0$ for all $z, w \in X$. -/
theorem isPicardContinuous_iff_dist_tendsto_zero {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsPicardContinuous T ↔ ∀ z w : X, Tendsto (fun n ↦ dist (T^[n] z) w) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist (T (T^[n] z)) (T w)) atTop (𝓝 0) :=
  forall₂_congr fun _ _ ↦ imp_congr tendsto_iff_dist_tendsto_zero tendsto_iff_dist_tendsto_zero

namespace IsPicardContinuous

/-- Every continuous self-mapping is Picard-continuous (`main.tex`, line 402). -/
theorem of_continuous {X : Type*} [TopologicalSpace X] {T : X → X} (hT : Continuous T) :
    IsPicardContinuous T :=
  fun _ w hw ↦ (hT.tendsto w).comp hw

/-- If $T$ is Picard-continuous and $T^{[n]}(z) \to w$, then $T^{[n+1]}(z) \to T(w)$. -/
theorem tendsto_iterate_succ {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsPicardContinuous T) {z w : X} (hw : Tendsto (fun n ↦ T^[n] z) atTop (𝓝 w)) :
    Tendsto (fun n ↦ T^[n + 1] z) atTop (𝓝 (T w)) := by
  simpa only [iterate_succ_apply'] using hT z w hw

/-- On a Hausdorff space, any limit $w = \lim_{n \to \infty} T^{[n]}(z)$ of a Picard orbit of a
Picard-continuous mapping $T$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_iterate {X : Type*} [TopologicalSpace X] [T2Space X] {T : X → X}
    (hT : IsPicardContinuous T) {z w : X} (hw : Tendsto (fun n ↦ T^[n] z) atTop (𝓝 w)) :
    IsFixedPt T w :=
  tendsto_nhds_unique (hT.tendsto_iterate_succ hw) ((tendsto_add_atTop_iff_nat 1).mpr hw)

end IsPicardContinuous

/-! ### Weakly Picard and Picard Operators (Definition 3.2, `main.tex` lines 539–545) -/

/-- A self-mapping $T : X \to X$ on a topological space is a *weakly Picard operator* (Rus;
Definition 3.2, `main.tex` lines 539–545) if (i) $\mathrm{Fix}(T) \ne \emptyset$ and (ii) for every
$z_0 \in X$, the Picard sequence $(T^{[n]}(z_0))_{n \ge 0}$ converges to a fixed point of $T$. -/
def IsWeaklyPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  (fixedPoints T).Nonempty ∧
    ∀ z₀ : X, ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z)

/-- A self-mapping $T : X \to X$ on a topological space is a *Picard operator* if it admits a
unique fixed point $z \in X$ and every Picard sequence $(T^{[n]}(z_0))_{n \ge 0}$ converges to
$z$. -/
def IsPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∃ z : X, IsFixedPt T z ∧ (∀ w : X, IsFixedPt T w → w = z) ∧
    ∀ z₀ : X, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z)

/-- Explicit unapplied definition of `IsWeaklyPicardOperator`. -/
lemma isWeaklyPicardOperator_def {X : Type*} [TopologicalSpace X] :
    (IsWeaklyPicardOperator : (X → X) → Prop) = fun T ↦ (fixedPoints T).Nonempty ∧
      ∀ z₀ : X, ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by rfl

/-- Unfolding characterization of `IsWeaklyPicardOperator T`. -/
@[grind =] lemma isWeaklyPicardOperator_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsWeaklyPicardOperator T ↔ (fixedPoints T).Nonempty ∧
      ∀ z₀ : X, ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by rfl

/-- Explicit unapplied definition of `IsPicardOperator`. -/
lemma isPicardOperator_def {X : Type*} [TopologicalSpace X] :
    (IsPicardOperator : (X → X) → Prop) = fun T ↦ ∃ z : X, IsFixedPt T z ∧
      (∀ w : X, IsFixedPt T w → w = z) ∧
        ∀ z₀ : X, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by rfl

/-- Unfolding characterization of `IsPicardOperator T`. -/
@[grind =] lemma isPicardOperator_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsPicardOperator T ↔ ∃ z : X, IsFixedPt T z ∧ (∀ w : X, IsFixedPt T w → w = z) ∧
      ∀ z₀ : X, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by rfl

/-- On a nonempty topological space, $T$ is a weakly Picard operator as soon as every Picard orbit
converges to a fixed point of $T$. -/
theorem IsWeaklyPicardOperator.of_forall_tendsto {X : Type*} [TopologicalSpace X] [Nonempty X]
    {T : X → X} (h : ∀ z₀ : X, ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z)) :
    IsWeaklyPicardOperator T :=
  let ⟨x₀⟩ := ‹Nonempty X›; let ⟨z, hz, _⟩ := h x₀; ⟨⟨z, hz⟩, h⟩

/-- Berinde's orbit convergence lemma (`\label{T1.2}`, Berinde 2004): on a complete metric space,
if $d(Tx, Ty) \le \lambda \, d(x, y) + \ell \, d(y, Tx)$ for all $x, y \in X$ with
$\lambda \in [0, 1)$ and $\ell \ge 0$, then for every $z_0 \in X$ the Picard orbit
$(T^{[n]}(z_0))_{n \ge 0}$ converges to a fixed point of $T$. -/
theorem exists_fixedPt_tendsto_iterate_of_berinde {X : Type*} [MetricSpace X] [CompleteSpace X]
    {lam l : ℝ} {T : X → X} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (_hl : 0 ≤ l)
    (hT : ∀ x y, dist (T x) (T y) ≤ lam * dist x y + l * dist y (T x)) (z₀ : X) :
    ∃ z ∈ fixedPoints T, Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 z) := by
  have hstep : ∀ n : ℕ, dist (T^[n] z₀) (T^[n + 1] z₀) ≤ dist z₀ (T z₀) * lam ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := hT (T^[m] z₀) (T^[m + 1] z₀)
      rw [← iterate_succ_apply' T m z₀, ← iterate_succ_apply' T (m + 1) z₀, dist_self,
        mul_zero, add_zero] at hm
      calc dist (T^[m + 1] z₀) (T^[m + 2] z₀)
          ≤ lam * dist (T^[m] z₀) (T^[m + 1] z₀) := hm
        _ ≤ lam * (dist z₀ (T z₀) * lam ^ m) := mul_le_mul_of_nonneg_left ih hlam₀
        _ = dist z₀ (T z₀) * lam ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric lam (dist z₀ (T z₀)) hlam₁ hstep)
  refine ⟨z, ?_, hz⟩
  have hdz : Tendsto (fun n ↦ dist (T^[n] z₀) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hz
  have hdz1 : Tendsto (fun n ↦ dist z (T (T^[n] z₀))) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hdz).congr fun n ↦ by
      rw [iterate_succ_apply', dist_comm]
  have hrhs : Tendsto (fun n ↦ lam * dist (T^[n] z₀) z + l * dist z (T (T^[n] z₀)))
      atTop (𝓝 0) := by
    simpa using (hdz.const_mul lam).add (hdz1.const_mul l)
  have hTz : Tendsto (fun n ↦ T (T^[n] z₀)) atTop (𝓝 (T z)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hT (T^[n] z₀) z) hrhs
  have hshift : Tendsto (fun n ↦ T (T^[n] z₀)) atTop (𝓝 z) := by
    simpa only [iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hz
  exact tendsto_nhds_unique hTz hshift

namespace IsPicardOperator

variable {X : Type*} [TopologicalSpace X] {T : X → X}

/-- Every Picard operator is a weakly Picard operator. -/
theorem isWeaklyPicardOperator (h : IsPicardOperator T) : IsWeaklyPicardOperator T :=
  let ⟨z, hz, _, htend⟩ := h; ⟨⟨z, hz⟩, fun z₀ ↦ ⟨z, hz, htend z₀⟩⟩

/-- Every Picard operator admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsPicardOperator T) : ∃! z : X, IsFixedPt T z :=
  let ⟨z, hz, huniq, _⟩ := h; ⟨z, hz, huniq⟩

/-- Distinguished unique fixed point of a Picard operator $T$. -/
noncomputable def fixedPoint (h : IsPicardOperator T) : X := h.existsUnique_fixedPt.choose

/-- Explicit definition of `IsPicardOperator.fixedPoint`. -/
lemma fixedPoint_def (h : IsPicardOperator T) : h.fixedPoint = h.existsUnique_fixedPt.choose := by
  rfl

/-- `IsPicardOperator.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (h : IsPicardOperator T) : IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Any fixed point of a Picard operator $T$ equals `IsPicardOperator.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsPicardOperator T) {w : X} (hw : IsFixedPt T w) :
    w = h.fixedPoint := h.existsUnique_fixedPt.choose_spec.2 w hw

/-- The fixed-point set of a Picard operator $T$ is the singleton `{h.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (h : IsPicardOperator T) : fixedPoints T = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hw ↦ h.eq_fixedPoint_of_isFixedPt hw, fun hw ↦ hw.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $(T^{[n]}(z_0))_{n \ge 0}$ of a Picard operator tends to `h.fixedPoint`. -/
theorem tendsto_iterate_fixedPoint (h : IsPicardOperator T) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 h.fixedPoint) :=
  let ⟨_, hz, _, htend⟩ := h; h.eq_fixedPoint_of_isFixedPt hz ▸ htend z₀

/-- Banach's contraction mapping theorem in Picard-operator language (`\label{Banach-CT}`). -/
theorem of_contractingWith {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {K : ℝ≥0}
    {S : Y → Y} (hS : ContractingWith K S) : IsPicardOperator S :=
  ⟨hS.fixedPoint S, hS.fixedPoint_isFixedPt, fun _ hw ↦ hS.fixedPoint_unique hw,
    hS.tendsto_iterate_fixedPoint⟩

end IsPicardOperator

/-- On a Hausdorff space, every weakly Picard operator is Picard-continuous. -/
theorem IsWeaklyPicardOperator.isPicardContinuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → X} (h : IsWeaklyPicardOperator T) : IsPicardContinuous T := by
  intro z w hw
  obtain ⟨zStar, hzStar, hz_lim⟩ := h.2 z
  have hw_eq : w = zStar := tendsto_nhds_unique hw hz_lim
  subst hw_eq
  simpa only [iterate_succ_apply', hzStar.eq] using (tendsto_add_atTop_iff_nat 1).mpr hw

/-- On a Hausdorff space, every Picard operator is Picard-continuous. -/
theorem IsPicardOperator.isPicardContinuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → X} (h : IsPicardOperator T) : IsPicardContinuous T :=
  h.isWeaklyPicardOperator.isPicardContinuous

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ admits no fixed point and is therefore not a
weakly Picard operator. -/
theorem not_isWeaklyPicardOperator_add_one : ¬ IsWeaklyPicardOperator (fun x : ℝ ↦ x + 1) := by
  rintro ⟨⟨z, hz⟩, _⟩; change IsFixedPt (fun x : ℝ ↦ x + 1) z at hz; linarith [hz.eq]

/-! ### Right-Endpoint Step Maps and Example 2.8 (`\label{ex2.9}`, `main.tex` lines 405–427) -/

/-- Right-endpoint step self-mapping on $[a, b] \subseteq \mathbb{R}$ sending $[a, b)$ to $c$ and
the right endpoint $b$ to $d$. -/
noncomputable def iccRightEndpointStepMap {a b : ℝ} (c d : Set.Icc a b) (x : Set.Icc a b) :
    Set.Icc a b := if (x : ℝ) < b then c else d

/-- Explicit unfolding formula for `iccRightEndpointStepMap`. -/
lemma iccRightEndpointStepMap_def {a b : ℝ} (c d : Set.Icc a b) :
    iccRightEndpointStepMap c d = fun x : Set.Icc a b ↦ if (x : ℝ) < b then c else d := by rfl

/-- Evaluation formula for `iccRightEndpointStepMap c d x`. -/
@[simp, grind =] lemma iccRightEndpointStepMap_apply {a b : ℝ} (c d x : Set.Icc a b) :
    iccRightEndpointStepMap c d x = if (x : ℝ) < b then c else d := by rfl

/-- On $[a, b)$, `iccRightEndpointStepMap c d` evaluates to $c$. -/
lemma iccRightEndpointStepMap_of_lt {a b : ℝ} (c d : Set.Icc a b) {x : Set.Icc a b}
    (hx : (x : ℝ) < b) : iccRightEndpointStepMap c d x = c := by
  rw [iccRightEndpointStepMap_apply, ite_eq_left hx]

/-- When `(x : ℝ) = b`, `iccRightEndpointStepMap c d x` evaluates to $d$. -/
lemma iccRightEndpointStepMap_of_coe_eq {a b : ℝ} (c d : Set.Icc a b) {x : Set.Icc a b}
    (hx : (x : ℝ) = b) : iccRightEndpointStepMap c d x = d := by
  rw [iccRightEndpointStepMap_apply, ite_eq_right (by linarith)]

/-- At the right endpoint $\langle b, \dots \rangle \in [a, b]$, `iccRightEndpointStepMap c d` is
$d$. -/
lemma iccRightEndpointStepMap_right {a b : ℝ} (c d : Set.Icc a b) (hab : a ≤ b) :
    iccRightEndpointStepMap c d ⟨b, Set.right_mem_Icc.mpr hab⟩ = d := by
  rw [iccRightEndpointStepMap_apply, ite_eq_right (lt_irrefl b)]

/-- Whenever $c < b$ and $d < b$, every iterate $(T_{c,d})^{[n]}(z)$ with $n \ge 2$ equals $c$ for
all $z \in [a, b]$. -/
theorem iterate_iccRightEndpointStepMap_eq_of_two_le {a b : ℝ} {c d : Set.Icc a b}
    (hc : (c : ℝ) < b) (hd : (d : ℝ) < b) (z : Set.Icc a b) {n : ℕ} (hn : 2 ≤ n) :
    (iccRightEndpointStepMap c d)^[n] z = c := by
  have htwo : (iccRightEndpointStepMap c d)^[2] z = c := by
    simp only [iterate_succ, iterate_zero, comp_apply, id_eq]
    by_cases hz : (z : ℝ) < b
    · rw [iccRightEndpointStepMap_of_lt c d hz, iccRightEndpointStepMap_of_lt c d hc]
    · have hzd : iccRightEndpointStepMap c d z = d := by
        rw [iccRightEndpointStepMap_apply, ite_eq_right hz]
      rw [hzd, iccRightEndpointStepMap_of_lt c d hd]
  have hfix : IsFixedPt (iccRightEndpointStepMap c d) c := iccRightEndpointStepMap_of_lt c d hc
  rw [← Nat.sub_add_cancel hn, iterate_add_apply, htwo, hfix.iterate]

/-- Whenever $c < b$ and $d < b$, `iccRightEndpointStepMap c d` is a Picard operator on $[a, b]$
with unique fixed point $c$. -/
theorem isPicardOperator_iccRightEndpointStepMap {a b : ℝ} {c d : Set.Icc a b}
    (hc : (c : ℝ) < b) (hd : (d : ℝ) < b) : IsPicardOperator (iccRightEndpointStepMap c d) := by
  refine ⟨c, iccRightEndpointStepMap_of_lt c d hc, fun w hw ↦ ?_, fun z₀ ↦ ?_⟩
  · calc w = (iccRightEndpointStepMap c d)^[2] w := (hw.iterate 2).symm
      _ = c := iterate_iccRightEndpointStepMap_eq_of_two_le hc hd w le_rfl
  · exact tendsto_atTop_of_eventually_const fun n hn ↦
      iterate_iccRightEndpointStepMap_eq_of_two_le hc hd z₀ hn

/-- Whenever $c < b$ (for any $d \in [a, b]$), `iccRightEndpointStepMap c d` is Picard-continuous
on $[a, b]$. -/
theorem isPicardContinuous_iccRightEndpointStepMap {a b : ℝ} {c d : Set.Icc a b}
    (hc : (c : ℝ) < b) : IsPicardContinuous (iccRightEndpointStepMap c d) := by
  rcases lt_or_eq_of_le d.2.2 with hd | hd
  · exact (isPicardOperator_iccRightEndpointStepMap hc hd).isPicardContinuous
  · refine IsWeaklyPicardOperator.isPicardContinuous ⟨⟨c, iccRightEndpointStepMap_of_lt c d hc⟩,
      fun z₀ ↦ ?_⟩
    rcases lt_or_eq_of_le z₀.2.2 with hz₀ | hz₀
    · refine ⟨c, iccRightEndpointStepMap_of_lt c d hc,
        tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_⟩
      have hfix : IsFixedPt (iccRightEndpointStepMap c d) c :=
        iccRightEndpointStepMap_of_lt c d hc
      rw [← Nat.sub_add_cancel hn, iterate_add_apply, iterate_one,
        iccRightEndpointStepMap_of_lt c d hz₀, hfix.iterate]
    · rw [show z₀ = d from Subtype.ext (hz₀.trans hd.symm)]
      have hfixd : IsFixedPt (iccRightEndpointStepMap c d) d :=
        iccRightEndpointStepMap_of_coe_eq c d hd
      exact ⟨d, hfixd, tendsto_const_nhds.congr fun n ↦ (hfixd.iterate n).symm⟩

/-- For $a < b$ and $c \ne d$, `iccRightEndpointStepMap c d` is discontinuous at $b$. -/
theorem not_continuousAt_iccRightEndpointStepMap {a b : ℝ} (hab : a < b) {c d : Set.Icc a b}
    (hcd : c ≠ d) :
    ¬ ContinuousAt (iccRightEndpointStepMap c d) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ := by
  intro hcont; have hba : 0 < b - a := sub_pos.mpr hab
  let bPt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
  let u : ℕ → Set.Icc a b := fun n ↦ ⟨b - (b - a) * (1 / ((n : ℝ) + 1)), by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_self zero_le_one hn1
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hdiv_le hba.le],
      by nlinarith [mul_pos hba (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]⟩⟩
  have hu_lt : ∀ n : ℕ, (u n : ℝ) < b := fun n ↦ by
    change b - (b - a) * (1 / ((n : ℝ) + 1)) < b
    linarith [mul_pos hba (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  have hu_lim : Tendsto u atTop (𝓝 bPt) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun n : ℕ ↦ (b - a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((b - a) * 0)) :=
      (tendsto_const_nhds (x := b - a)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := b)).sub hzero
  have hval : (iccRightEndpointStepMap c d ∘ u) = fun _ ↦ c :=
    funext fun n ↦ iccRightEndpointStepMap_of_lt c d (hu_lt n)
  have hlim := hcont.tendsto.comp hu_lim
  rw [hval, iccRightEndpointStepMap_right c d hab.le] at hlim
  exact hcd (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- For $a < b$ and $c \ne d$, `iccRightEndpointStepMap c d` is not continuous on $[a, b]$. -/
theorem not_continuous_iccRightEndpointStepMap {a b : ℝ} (hab : a < b) {c d : Set.Icc a b}
    (hcd : c ≠ d) : ¬ Continuous (iccRightEndpointStepMap c d) :=
  fun h ↦ not_continuousAt_iccRightEndpointStepMap hab hcd h.continuousAt

/-- Example 2.8 (`\label{ex2.9}`, `main.tex` lines 405–427): mapping on $[a, b]$ ($a < b$) sending
$[a, b)$ to $a$ and $b$ to $(a + b) / 2$. -/
noncomputable def picardDiscontinuousIccMap {a b : ℝ} (hab : a < b) : Set.Icc a b → Set.Icc a b :=
  iccRightEndpointStepMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    ⟨(a + b) / 2, by constructor <;> linarith⟩

/-- Explicit definition of `picardDiscontinuousIccMap`. -/
lemma picardDiscontinuousIccMap_def {a b : ℝ} (hab : a < b) :
    picardDiscontinuousIccMap hab = iccRightEndpointStepMap ⟨a, Set.left_mem_Icc.mpr hab.le⟩
      ⟨(a + b) / 2, by constructor <;> linarith⟩ := by rfl

/-- Underlying real evaluation of `picardDiscontinuousIccMap hab x`. -/
@[simp, grind =] lemma coe_picardDiscontinuousIccMap_apply {a b : ℝ} (hab : a < b)
    (x : Set.Icc a b) :
    (picardDiscontinuousIccMap hab x : ℝ) = if (x : ℝ) < b then a else (a + b) / 2 := by
  rw [picardDiscontinuousIccMap_def, iccRightEndpointStepMap_apply]; split_ifs <;> rfl

/-- For all $z \in [a, b]$ and $n \ge 2$, $(picardDiscontinuousIccMap hab)^{[n]}(z) = a$
(`main.tex`, line 416). -/
theorem iterate_picardDiscontinuousIccMap_eq_of_two_le {a b : ℝ} (hab : a < b)
    (z : Set.Icc a b) {n : ℕ} (hn : 2 ≤ n) :
    (picardDiscontinuousIccMap hab)^[n] z = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ :=
  iterate_iccRightEndpointStepMap_eq_of_two_le hab (by change (a + b) / 2 < b; linarith) z hn

/-- `picardDiscontinuousIccMap hab` is a Picard operator on $[a, b]$. -/
theorem isPicardOperator_picardDiscontinuousIccMap {a b : ℝ} (hab : a < b) :
    IsPicardOperator (picardDiscontinuousIccMap hab) :=
  isPicardOperator_iccRightEndpointStepMap hab (by change (a + b) / 2 < b; linarith)

/-- `picardDiscontinuousIccMap hab` is Picard-continuous on $[a, b]$ (`\label{ex2.9}`). -/
theorem isPicardContinuous_picardDiscontinuousIccMap {a b : ℝ} (hab : a < b) :
    IsPicardContinuous (picardDiscontinuousIccMap hab) :=
  (isPicardOperator_picardDiscontinuousIccMap hab).isPicardContinuous

/-- `picardDiscontinuousIccMap hab` is discontinuous at $b \in [a, b]$ (`\label{ex2.9}`). -/
theorem not_continuousAt_picardDiscontinuousIccMap {a b : ℝ} (hab : a < b) :
    ¬ ContinuousAt (picardDiscontinuousIccMap hab) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ :=
  not_continuousAt_iccRightEndpointStepMap hab fun h ↦ by
    have hval : a = (a + b) / 2 := congrArg Subtype.val h; linarith

/-- `picardDiscontinuousIccMap hab` is not continuous on $[a, b]$ (`\label{ex2.9}`). -/
theorem not_continuous_picardDiscontinuousIccMap {a b : ℝ} (hab : a < b) :
    ¬ Continuous (picardDiscontinuousIccMap hab) :=
  fun h ↦ not_continuousAt_picardDiscontinuousIccMap hab h.continuousAt

/-- Separating witness on $[0, 1]$ (`main.tex`, lines 402–427): the converse of
`IsPicardContinuous.of_continuous` fails because there exists a Picard-continuous self-map on
$[0, 1]$ that is not continuous. -/
theorem exists_isPicardContinuous_not_continuous_icc :
    ∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, IsPicardContinuous T ∧ ¬ Continuous T :=
  ⟨picardDiscontinuousIccMap zero_lt_one,
    isPicardContinuous_picardDiscontinuousIccMap zero_lt_one,
    not_continuous_picardDiscontinuousIccMap zero_lt_one⟩

end Papers.arxiv_2406_03446
