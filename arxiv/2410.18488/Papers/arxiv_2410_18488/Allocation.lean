module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Benjamin Weiss, "Kac's
   Lemma and countable generators for actions of countable groups", arXiv:2410.18488v2,
   https://arxiv.org/abs/2410.18488. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.List
import TauCeti.MeasureTheory.Group.CountableAction

/-!
# Allocations, Sweep-Out Sets, and Generalized Kac's Lemma for Countable Group Actions

This module formalizes the foundational theory of $A$-allocations, sweep-out sets, and the
generalized Kac lemma for probability-preserving actions of countable groups in Lean with
standard axioms, following Meyerovitch and Weiss, *Kac's Lemma and countable generators for
actions of countable groups* (`arXiv:2410.18488v2`).

Given a countable group $\Gamma$ acting by measure-preserving transformations on a probability
space $(X, \mathcal{B}, \mu)$ and a measurable set $A \subseteq X$, an $A$-allocation is a
measurable map $\kappa : X \to \Gamma$ sending $\mu$-almost every $x \in X$ into $A$ via the
induced allocation map $T_\kappa(x) = \kappa(x) \cdot x$. The allocation cell
$B_\kappa(x) = \{\gamma \in \Gamma : \kappa(\gamma^{-1} \cdot x) = \gamma\}$ is in canonical
bijection with the preimage fiber $T_\kappa^{-1}(\{x\})$ for every group action without any
freeness assumption. Pushing nonnegative functions forward along $T_\kappa$ preserves Lebesgue
integrals, yielding the expected cell-size identity $\int_A |B_\kappa(x)| \, d\mu(x) = 1$ and the
existence of universal sequences of finite shapes $(B_n)_{n \in \mathbb{N}}$ with $1 \in B_n$ for
which every sweep-out set admits a Kac shape-index function partitioning $X$ up to null sets.

## Main declarations

* `Papers.arxiv_2410_18488.IsAllocation`: measurable maps $\kappa : X \to \Gamma$ (expressed
  via singleton preimages so countable groups carry no auxiliary measurable-space instance) with
  $\kappa(x) \cdot x \in A$ $\mu$-almost everywhere.
* `Papers.arxiv_2410_18488.allocationCell`, `Papers.arxiv_2410_18488.allocationMap`,
  `Papers.arxiv_2410_18488.allocationFiberEquiv`, `Papers.arxiv_2410_18488.allocationPushSum`:
  allocation cell $B_\kappa(x)$, allocation map $T_\kappa(x)$, fiber equivalence
  $\{y : X // T_\kappa(y) = x\} \simeq B_\kappa(x)$, and fiber pushforward sum $f_\kappa(x)$.
* `Papers.arxiv_2410_18488.IsSweepOutSet`,
  `Papers.arxiv_2410_18488.ergodicSMul_iff_forall_isSweepOutSet`,
  `Papers.arxiv_2410_18488.firstHitAllocation`,
  `Papers.arxiv_2410_18488.isAllocation_firstHitAllocation`,
  `Papers.arxiv_2410_18488.mem_allocationCell_firstHitAllocation_iff`: sweep-out sets,
  ergodicity characterization, and canonical first-hit allocations from an enumeration of $\Gamma$.
* `Papers.arxiv_2410_18488.setLIntegral_allocationPushSum_eq`,
  `Papers.arxiv_2410_18488.setLIntegral_allocationCell_encard_eq_one`,
  `Papers.arxiv_2410_18488.ae_finite_allocationCell`,
  `Papers.arxiv_2410_18488.setIntegral_allocationCell_ncard_eq_one`: Kac's formula and expected
  cell size for $A$-allocations.
* `Papers.arxiv_2410_18488.shapePushSum`,
  `Papers.arxiv_2410_18488.lintegral_shapePushSum_le`,
  `Papers.arxiv_2410_18488.lintegral_shapePushSum_eq`,
  `Papers.arxiv_2410_18488.measure_shape_encard_ge_le`,
  `Papers.arxiv_2410_18488.measureReal_shape_encard_ge_le`,
  `Papers.arxiv_2410_18488.measure_preimage_eq_zero_of_infinite`: shape pushforward integral
  inequality/equality and Markov tail bound.
* `Papers.arxiv_2410_18488.exists_finset_seq_allocation_partition_of_infinite`,
  `Papers.arxiv_2410_18488.exists_finset_seq_allocation_kac_partition`,
  `Papers.arxiv_2410_18488.exists_kac_shape_seq_of_property`,
  `Papers.arxiv_2410_18488.exists_kac_shape_seq_group_action`: universal finite-shape partitions
  and Kac functions for countable group actions.
* `Papers.arxiv_2410_18488.lemma_2_1_uninverted_counterexample`,
  `Papers.arxiv_2410_18488.lemma_2_3_finite_group_counterexample`: concrete counterexamples
  illustrating the source discrepancies noted in `README.md`.

## Source correspondence

* `\label{def:A_allocation}` and `\label{eq:B_kappa_def}`: `IsAllocation`, `allocationCell`,
  `allocationMap`, `allocationFiberEquiv`.
* `\label{thm:Kacs_lemma_A_allocation}`, `\label{eq:f_kappa_def}`, and
  `\label{eq:A_alloc_exp_cell_size}`: `allocationPushSum`, `setLIntegral_allocationPushSum_eq`,
  `setLIntegral_allocationCell_encard_eq_one`, `setIntegral_allocationCell_ncard_eq_one`.
* `\label{def:sweep_out}`: `IsSweepOutSet`, `isSweepOutSet_iff_ae_exists_smul_mem`,
  `ergodicSMul_iff_forall_isSweepOutSet`, `firstHitAllocation`.
* `\label{thm:Kac_function_group_action}`, `\label{eq:X_partition}`, and
  `\label{eq:int_Kac_function_is_1}`: `exists_kac_shape_seq_of_property`,
  `exists_kac_shape_seq_group_action`.
* `\label{lem:Kac_int_upperbound}`, `\label{eq:f_phi_def}`, and `\label{eq:f_phi_int}`:
  `shapePushSum`, `lintegral_shapePushSum_le`, `lintegral_shapePushSum_eq`,
  `setLIntegral_shapePushSum_le`, `setLIntegral_shapePushSum_eq`.
* `\label{lem:Kac_function_set_finite}`: `measure_shape_encard_ge_le`,
  `measureReal_shape_encard_ge_le`, `measure_preimage_eq_zero_of_infinite`.
* `\label{prop:A_allocation_partition}`, `\label{eq:A_partition_B_kappa}`, and
  `\label{eq:phi_kappa_def}`: `exists_finset_seq_allocation_partition_of_infinite`,
  `exists_finset_seq_allocation_kac_partition`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function Pointwise

namespace Papers.arxiv_2410_18488

/-! ### Allocations, cells, fibers, and pushforward sums -/

/-- An $A$-allocation for an action of $\Gamma$ on $(X, \mu)$ is a map $\kappa : X \to \Gamma$
whose singleton preimages are measurable and which sends $\mu$-almost every $x$ into $A$ via
$x \mapsto \kappa(x) \cdot x$. Measurability is expressed via singleton preimages so that
countable groups need not carry a `MeasurableSpace` structure. -/
def IsAllocation (Γ : Type*) {X : Type*} [MeasurableSpace X] [SMul Γ X]
    (μ : Measure X) (A : Set X) (κ : X → Γ) : Prop :=
  (∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) ∧ ∀ᵐ x ∂μ, κ x • x ∈ A

theorem isAllocation_def (Γ : Type*) {X : Type*} [MeasurableSpace X] [SMul Γ X]
    (μ : Measure X) (A : Set X) (κ : X → Γ) :
    IsAllocation Γ μ A κ =
      ((∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) ∧ ∀ᵐ x ∂μ, κ x • x ∈ A) := by
  rfl

@[simp, grind =]
theorem isAllocation_iff {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    {μ : Measure X} {A : Set X} {κ : X → Γ} :
    IsAllocation Γ μ A κ ↔
      (∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) ∧ ∀ᵐ x ∂μ, κ x • x ∈ A :=
  Iff.rfl

theorem IsAllocation.measurableSet_preimage_singleton {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    {μ : Measure X} {A : Set X} {κ : X → Γ} (hκ : IsAllocation Γ μ A κ) (γ : Γ) :
    MeasurableSet (κ ⁻¹' {γ}) :=
  hκ.1 γ

theorem IsAllocation.ae_smul_mem {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    {μ : Measure X} {A : Set X} {κ : X → Γ} (hκ : IsAllocation Γ μ A κ) :
    ∀ᵐ x ∂μ, κ x • x ∈ A :=
  hκ.2

/-- When a countable type carries the discrete measurable structure, measurability of singleton
preimages is equivalent to `Measurable`. -/
theorem forall_measurableSet_preimage_singleton_iff_measurable {Γ X : Type*}
    [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] [MeasurableSpace X]
    {κ : X → Γ} :
    (∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) ↔ Measurable κ := by
  refine ⟨fun h s _ ↦ ?_, fun h γ ↦ h (measurableSet_singleton γ)⟩
  have hs : κ ⁻¹' s = ⋃ γ ∈ s, κ ⁻¹' {γ} := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (to_countable s) fun γ _ ↦ h γ

/-- The allocation cell $B_\kappa(x) = \{\gamma \in \Gamma : \kappa(\gamma^{-1} \cdot x) = \gamma\}$
associated with $\kappa : X \to \Gamma$ at $x \in X$. -/
def allocationCell {Γ X : Type*} [Group Γ] [MulAction Γ X] (κ : X → Γ) (x : X) : Set Γ :=
  {γ : Γ | κ (γ⁻¹ • x) = γ}

theorem allocationCell_def {Γ X : Type*} [Group Γ] [MulAction Γ X] (κ : X → Γ) (x : X) :
    allocationCell κ x = {γ : Γ | κ (γ⁻¹ • x) = γ} := by
  rfl

@[simp, grind =]
theorem mem_allocationCell_iff {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {κ : X → Γ} {x : X} {γ : Γ} :
    γ ∈ allocationCell κ x ↔ κ (γ⁻¹ • x) = γ :=
  Iff.rfl

/-- The allocation map $T_\kappa(x) = \kappa(x) \cdot x$ induced by $\kappa : X \to \Gamma$. -/
def allocationMap {Γ X : Type*} [SMul Γ X] (κ : X → Γ) (x : X) : X :=
  κ x • x

theorem allocationMap_def {Γ X : Type*} [SMul Γ X] (κ : X → Γ) :
    allocationMap κ = fun x ↦ κ x • x := by
  rfl

@[simp, grind =]
theorem allocationMap_apply {Γ X : Type*} [SMul Γ X] (κ : X → Γ) (x : X) :
    allocationMap κ x = κ x • x := by
  rfl

/-- If $\Gamma$ is countable and singleton preimages of $\kappa$ are measurable, then the induced
allocation map $T_\kappa$ is measurable. -/
theorem measurable_allocationMap {Γ X : Type*} [Countable Γ] [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {κ : X → Γ} (hκ : ∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) :
    Measurable (allocationMap κ) := by
  intro s hs
  have hpre : allocationMap κ ⁻¹' s = ⋃ γ : Γ, κ ⁻¹' {γ} ∩ (γ • ·) ⁻¹' s := by
    ext x
    simp only [mem_preimage, allocationMap_apply, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨κ x, rfl, hx⟩, fun ⟨γ, hγ, hx⟩ ↦ hγ.symm ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun γ ↦ (hκ γ).inter (hs.preimage (measurable_const_smul γ))

/-- Canonical bijection between the preimage fiber $\{y : X // T_\kappa(y) = x\}$ and the
allocation cell $B_\kappa(x)$. This holds for every group action without any freeness assumption,
because $T_\kappa(y) = x$ determines $y = \kappa(y)^{-1} \cdot x$. -/
def allocationFiberEquiv {Γ X : Type*} [Group Γ] [MulAction Γ X] (κ : X → Γ) (x : X) :
    {y : X // allocationMap κ y = x} ≃ allocationCell κ x where
  toFun y := ⟨κ y.1, by
    rcases y with ⟨y, hy⟩
    rw [allocationMap_apply] at hy
    have hinv : (κ y)⁻¹ • x = y := by rw [← hy, inv_smul_smul]
    simp [mem_allocationCell_iff, hinv]⟩
  invFun γ := ⟨γ.1⁻¹ • x, by
    rcases γ with ⟨γ, hγ⟩
    rw [mem_allocationCell_iff] at hγ
    simp [allocationMap_apply, hγ]⟩
  left_inv y := by
    rcases y with ⟨y, hy⟩
    ext
    rw [allocationMap_apply] at hy
    simp [← hy]
  right_inv γ := by
    ext
    exact γ.2

@[simp]
theorem allocationFiberEquiv_apply {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (x : X) (y : {y : X // allocationMap κ y = x}) :
    (allocationFiberEquiv κ x y : Γ) = κ y.1 := by
  rfl

@[simp]
theorem allocationFiberEquiv_symm_apply {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (x : X) (γ : allocationCell κ x) :
    ((allocationFiberEquiv κ x).symm γ : X) = γ.1⁻¹ • x := by
  rfl

/-- The extended cardinality of the preimage fiber $T_\kappa^{-1}(\{x\})$ equals that of the
allocation cell $B_\kappa(x)$. -/
theorem encard_preimage_allocationMap_eq {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (x : X) :
    (allocationMap κ ⁻¹' {x}).encard = (allocationCell κ x).encard :=
  ENat.card_congr (allocationFiberEquiv κ x)

/-- Pushforward sum $f_\kappa(x) = \sum_{T_\kappa(y) = x} f(y)$ of a nonnegative extended-real
function $f$ along the fibers of $T_\kappa$. -/
noncomputable def allocationPushSum {Γ X : Type*} [SMul Γ X]
    (κ : X → Γ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' y : {y : X // allocationMap κ y = x}, f y.1

theorem allocationPushSum_def {Γ X : Type*} [SMul Γ X]
    (κ : X → Γ) (f : X → ℝ≥0∞) (x : X) :
    allocationPushSum κ f x = ∑' y : {y : X // allocationMap κ y = x}, f y.1 := by
  rfl

/-- Rewriting the fiber pushforward sum over the allocation cell $B_\kappa(x)$. -/
theorem allocationPushSum_eq_tsum_allocationCell {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (f : X → ℝ≥0∞) (x : X) :
    allocationPushSum κ f x = ∑' γ : allocationCell κ x, f (γ.1⁻¹ • x) := by
  rw [allocationPushSum_def, ← (allocationFiberEquiv κ x).symm.tsum_eq]
  rfl

/-- Rewriting the fiber pushforward sum as an unconditional sum over $\Gamma$ of indicators. -/
theorem allocationPushSum_eq_tsum_univ {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (f : X → ℝ≥0∞) (x : X) :
    allocationPushSum κ f x =
      ∑' γ : Γ, Set.indicator {z : X | κ (γ⁻¹ • z) = γ} (fun z ↦ f (γ⁻¹ • z)) x := by
  rw [allocationPushSum_eq_tsum_allocationCell, tsum_subtype (allocationCell κ x)
    (fun γ ↦ f (γ⁻¹ • x))]
  refine tsum_congr fun γ ↦ ?_
  by_cases hγ : κ (γ⁻¹ • x) = γ <;> simp [allocationCell, Set.indicator, hγ]

/-- Evaluating the pushforward sum of the constant function $1$ gives the extended cardinality of
$B_\kappa(x)$. -/
@[simp]
theorem allocationPushSum_const_one {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (κ : X → Γ) (x : X) :
    allocationPushSum κ 1 x = (allocationCell κ x).encard := by
  rw [allocationPushSum_eq_tsum_allocationCell]
  exact ENNReal.tsum_set_one (allocationCell κ x)

/-- Measurability of the pushforward sum $f_\kappa$ when $\Gamma$ is countable. -/
theorem measurable_allocationPushSum {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    {κ : X → Γ} (hκ : ∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ}))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (allocationPushSum κ f) := by
  have heq : allocationPushSum κ f =
      fun x ↦ ∑' γ : Γ, Set.indicator {z : X | κ (γ⁻¹ • z) = γ} (fun z ↦ f (γ⁻¹ • z)) x :=
    funext (allocationPushSum_eq_tsum_univ κ f)
  rw [heq]
  simp_rw [tsum_eq_iSup_sum]
  refine .iSup fun s ↦ s.measurable_fun_sum fun γ _ ↦ ?_
  have hset : MeasurableSet {z : X | κ (γ⁻¹ • z) = γ} :=
    (hκ γ).preimage (measurable_const_smul γ⁻¹)
  exact (hf.comp (measurable_const_smul γ⁻¹)).indicator hset

/-! ### Sweep-out sets, ergodicity, and canonical first-hit allocations -/

/-- A subset $A \subseteq X$ is a sweep-out set for a $\Gamma$-action on $(X, \mu)$ if the
saturation $\bigcup_{\gamma \in \Gamma} \gamma \cdot A$ has measure $1$. -/
def IsSweepOutSet (Γ : Type*) {X : Type*} [MeasurableSpace X] [SMul Γ X]
    (μ : Measure X) (A : Set X) : Prop :=
  μ (⋃ γ : Γ, γ • A) = 1

theorem isSweepOutSet_def (Γ : Type*) {X : Type*} [MeasurableSpace X] [SMul Γ X]
    (μ : Measure X) (A : Set X) :
    IsSweepOutSet Γ μ A = (μ (⋃ γ : Γ, γ • A) = 1) := by
  rfl

@[simp, grind =]
theorem isSweepOutSet_iff {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    {μ : Measure X} {A : Set X} :
    IsSweepOutSet Γ μ A ↔ μ (⋃ γ : Γ, γ • A) = 1 :=
  Iff.rfl

/-- On a probability space, a measurable set $A$ is a sweep-out set if and only if the orbit of
$\mu$-almost every $x \in X$ intersects $A$. -/
theorem isSweepOutSet_iff_ae_exists_smul_mem {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] {A : Set X} (hA : MeasurableSet A) :
    IsSweepOutSet Γ μ A ↔ ∀ᵐ x ∂μ, ∃ γ : Γ, γ • x ∈ A := by
  rw [isSweepOutSet_iff, ← prob_compl_eq_zero_iff (.iUnion fun γ ↦ hA.const_smul γ),
    ← mem_ae_iff]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  change x ∈ ⋃ γ : Γ, γ • A ↔ ∃ γ : Γ, γ • x ∈ A
  simp only [mem_iUnion, mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, hγ⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by simpa using hγ⟩⟩

/-- Supersets of a sweep-out set on a probability space are sweep-out sets. -/
theorem IsSweepOutSet.mono {Γ X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SMul Γ X] {A B : Set X}
    (hA : IsSweepOutSet Γ μ A) (hAB : A ⊆ B) :
    IsSweepOutSet Γ μ B := by
  rw [isSweepOutSet_iff] at hA ⊢
  refine le_antisymm prob_le_one ?_
  rw [← hA]
  exact measure_mono (iUnion_mono fun γ ↦ smul_set_mono hAB)

/-- Any sweep-out set for a measure-preserving countable group action has strictly positive
measure. -/
theorem IsSweepOutSet.measure_pos {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [MulAction Γ X] [SMulInvariantMeasure Γ X μ] {A : Set X}
    (hA_sweep : IsSweepOutSet Γ μ A) :
    0 < μ A := by
  by_contra! hle
  have hzero : μ A = 0 := nonpos_iff_eq_zero.mp hle
  have hu : μ (⋃ γ : Γ, γ • A) = 0 :=
    measure_iUnion_null fun γ ↦ by rw [measure_smul, hzero]
  rw [isSweepOutSet_iff] at hA_sweep
  rw [hA_sweep] at hu
  exact one_ne_zero hu

/-- A probability-preserving action of a countable group is ergodic if and only if every
measurable set of positive measure is a sweep-out set. -/
theorem ergodicSMul_iff_forall_isSweepOutSet {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ] :
    ErgodicSMul Γ X μ ↔
      ∀ A : Set X, MeasurableSet A → 0 < μ A → IsSweepOutSet Γ μ A := by
  rw [TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant]
  refine ⟨fun herg A hA hpos ↦ ?_, fun hsweep t ht ht_inv ↦ ?_⟩
  · let U : Set X := ⋃ γ : Γ, γ • A
    have hU_meas : MeasurableSet U := .iUnion fun γ ↦ hA.const_smul γ
    have hU_inv : ∀ γ : Γ, (fun x ↦ γ • x) ⁻¹' U = U := by
      intro γ
      simp only [U, preimage_smul, smul_set_iUnion, smul_smul]
      exact (Equiv.mulLeft γ⁻¹).surjective.iUnion_comp (· • A)
    rcases eventuallyEmptyOrUniv_iff'.mp (herg U hU_meas hU_inv) with hU0 | hU1
    · exfalso
      have hsub : A ⊆ U := fun x hx ↦ mem_iUnion.mpr ⟨1, by simpa using hx⟩
      have hA0 : μ A = 0 := measure_mono_null hsub (ae_eq_empty.mp hU0)
      exact hpos.ne' hA0
    · rw [isSweepOutSet_iff]
      have h1 : μ U = μ Set.univ := measure_congr hU1
      rwa [measure_univ] at h1
  · rw [eventuallyEmptyOrUniv_iff']
    by_cases hpos : 0 < μ t
    · right
      have hs := hsweep t ht hpos
      rw [isSweepOutSet_iff] at hs
      have hU_eq : (⋃ γ : Γ, γ • t) = t := by
        ext x
        simp only [mem_iUnion, mem_smul_set_iff_inv_smul_mem]
        exact ⟨fun ⟨γ, hγ⟩ ↦ by
          have hmem := congrArg (x ∈ ·) (ht_inv γ⁻¹)
          exact hmem.mp hγ,
          fun hx ↦ ⟨1, by simpa using hx⟩⟩
      rw [hU_eq] at hs
      rwa [ae_eq_univ, prob_compl_eq_zero_iff ht]
    · left
      rw [ae_eq_empty]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)

/-- If $A$ admits an $A$-allocation on a probability space, then $A$ is a sweep-out set. -/
theorem IsAllocation.isSweepOutSet {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] {A : Set X} (hA : MeasurableSet A)
    {κ : X → Γ} (hκ : IsAllocation Γ μ A κ) :
    IsSweepOutSet Γ μ A := by
  rw [isSweepOutSet_iff_ae_exists_smul_mem (μ := μ) hA]
  exact hκ.ae_smul_mem.mono fun x hx ↦ ⟨κ x, hx⟩

/-- If a measurable set $A$ admits an $A$-allocation for a probability-preserving action of a
countable group, then $0 < \mu(A)$. -/
theorem IsAllocation.measure_pos {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} (hA : MeasurableSet A) {κ : X → Γ} (hκ : IsAllocation Γ μ A κ) :
    0 < μ A :=
  (hκ.isSweepOutSet hA).measure_pos

/-- Canonical first-hit allocation associated with an enumeration $g : \mathbb{N} \to \Gamma$ and
a target set $A \subseteq X$, sending $x$ to $g(n)$ for the least $n$ with $g(n) \cdot x \in A$,
and defaulting to $1$ if the orbit along $g$ misses $A$. -/
noncomputable def firstHitAllocation {Γ X : Type*} [Group Γ] [SMul Γ X]
    (g : ℕ → Γ) (A : Set X) (x : X) : Γ := by
  classical
  exact if h : ∃ n : ℕ, g n • x ∈ A then g (Nat.find h) else 1

private theorem firstHitAllocation_of_exists {Γ X : Type*} [Group Γ] [SMul Γ X]
    (g : ℕ → Γ) (A : Set X) (x : X) (hex : ∃ n : ℕ, g n • x ∈ A) :
    ∃ n : ℕ, firstHitAllocation g A x = g n ∧ g n • x ∈ A ∧ ∀ m < n, g m • x ∉ A := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  change (if h : ∃ n : ℕ, g n • x ∈ A then g (Nat.find h) else 1) = g (Nat.find hex)
  exact dite_eq_left hex

private theorem firstHitAllocation_of_not_exists {Γ X : Type*} [Group Γ] [SMul Γ X]
    (g : ℕ → Γ) (A : Set X) (x : X) (hnot : ¬ ∃ n : ℕ, g n • x ∈ A) :
    firstHitAllocation g A x = 1 := by
  classical
  change (if h : ∃ n : ℕ, g n • x ∈ A then g (Nat.find h) else 1) = 1
  exact dite_eq_right hnot

private theorem firstHitAllocation_eq_of_first {Γ X : Type*} [Group Γ] [SMul Γ X]
    (g : ℕ → Γ) (A : Set X) (x : X) {n : ℕ} (hn : g n • x ∈ A)
    (hmin : ∀ m < n, g m • x ∉ A) :
    firstHitAllocation g A x = g n := by
  obtain ⟨k, hk_eq, hk_mem, hk_min⟩ := firstHitAllocation_of_exists g A x ⟨n, hn⟩
  have hkn : k = n :=
    le_antisymm (not_lt.mp fun hlt ↦ hk_min n hlt hn) (not_lt.mp fun hlt ↦ hmin k hlt hk_mem)
  rw [hk_eq, hkn]

/-- Measurability of singleton preimages of `firstHitAllocation` for any measurable set $A$. -/
theorem measurableSet_preimage_firstHitAllocation {Γ X : Type*} [Group Γ]
    [MeasurableSpace X] [SMul Γ X] [MeasurableConstSMul Γ X]
    (g : ℕ → Γ) {A : Set X} (hA : MeasurableSet A) (γ : Γ) :
    MeasurableSet (firstHitAllocation g A ⁻¹' {γ}) := by
  classical
  let hit : ℕ → Set X := fun n ↦ (g n • ·) ⁻¹' A ∩ ⋂ m < n, ((g m • ·) ⁻¹' A)ᶜ
  have hhit_meas : ∀ n : ℕ, MeasurableSet (hit n) := fun n ↦
    (hA.preimage (measurable_const_smul (g n))).inter
      (MeasurableSet.biInter (to_countable _) fun m _ ↦
        (hA.preimage (measurable_const_smul (g m))).compl)
  let miss : Set X := ⋂ n : ℕ, ((g n • ·) ⁻¹' A)ᶜ
  have hmiss_meas : MeasurableSet miss :=
    MeasurableSet.iInter fun n ↦ (hA.preimage (measurable_const_smul (g n))).compl
  have hpre : firstHitAllocation g A ⁻¹' {γ} =
      (⋃ n ∈ {n : ℕ | g n = γ}, hit n) ∪ (if (1 : Γ) = γ then miss else ∅) := by
    ext x
    constructor
    · intro hx
      rw [mem_preimage, mem_singleton_iff] at hx
      by_cases hex : ∃ n : ℕ, g n • x ∈ A
      · obtain ⟨n, hn_eq, hn_mem, hn_min⟩ := firstHitAllocation_of_exists g A x hex
        refine Or.inl (mem_biUnion (hn_eq.symm.trans hx) ⟨hn_mem, ?_⟩)
        exact mem_iInter₂.mpr hn_min
      · rw [firstHitAllocation_of_not_exists g A x hex] at hx
        refine Or.inr ?_
        rw [ite_eq_left hx]
        exact mem_iInter.mpr fun n hn ↦ hex ⟨n, hn⟩
    · rintro (hx | hx)
      · rw [mem_iUnion₂] at hx
        rcases hx with ⟨n, hgn, hxn, hmin⟩
        rw [mem_iInter₂] at hmin
        rw [mem_preimage, mem_singleton_iff, firstHitAllocation_eq_of_first g A x hxn hmin, hgn]
      · split_ifs at hx with h1
        · rw [mem_iInter] at hx
          rw [mem_preimage, mem_singleton_iff,
            firstHitAllocation_of_not_exists g A x (fun ⟨n, hn⟩ ↦ hx n hn), h1]
        · exact False.elim hx
  rw [hpre]
  refine (MeasurableSet.biUnion (to_countable _) fun n _ ↦ hhit_meas n).union ?_
  split_ifs <;> [exact hmiss_meas; exact MeasurableSet.empty]

/-- For a surjective enumeration $g : \mathbb{N} \to \Gamma$ and a measurable sweep-out set $A$,
`firstHitAllocation g A` is an $A$-allocation. -/
theorem isAllocation_firstHitAllocation {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X]
    {g : ℕ → Γ} (hg : Function.Surjective g) {A : Set X} (hA : MeasurableSet A)
    (hA_sweep : IsSweepOutSet Γ μ A) :
    IsAllocation Γ μ A (firstHitAllocation g A) := by
  refine ⟨measurableSet_preimage_firstHitAllocation g hA, ?_⟩
  rw [isSweepOutSet_iff_ae_exists_smul_mem (μ := μ) hA] at hA_sweep
  refine hA_sweep.mono fun x ⟨γ, hγ⟩ ↦ ?_
  obtain ⟨n, rfl⟩ := hg γ
  obtain ⟨k, hk_eq, hk_mem, -⟩ := firstHitAllocation_of_exists g A x ⟨n, hγ⟩
  rwa [hk_eq]

/-- When $g(0) = 1$, every point $x \in A$ has `firstHitAllocation g A x = 1`. -/
theorem firstHitAllocation_of_mem {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {g : ℕ → Γ} (hg0 : g 0 = 1) {A : Set X} {x : X} (hx : x ∈ A) :
    firstHitAllocation g A x = 1 := by
  have hx0 : g 0 • x ∈ A := by simpa [hg0] using hx
  rw [firstHitAllocation_eq_of_first g A x hx0 (fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)),
    hg0]

/-- When $g(0) = 1$, the identity $1 \in \Gamma$ belongs to the first-hit allocation cell
$B_\kappa(x)$ for every $x \in A$. -/
theorem one_mem_allocationCell_firstHitAllocation {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {g : ℕ → Γ} (hg0 : g 0 = 1) {A : Set X} {x : X} (hx : x ∈ A) :
    (1 : Γ) ∈ allocationCell (firstHitAllocation g A) x := by
  rw [mem_allocationCell_iff, inv_one, one_smul]
  exact firstHitAllocation_of_mem hg0 hx

/-- Explicit description of the first-hit allocation cell associated with a bijection
$g : \mathbb{N} \simeq \Gamma$: for $x \in A$, $\gamma \in B_\kappa(x)$ if and only if
$g(n) \cdot (\gamma^{-1} \cdot x) \notin A$ for every $n < g^{-1}(\gamma)$. -/
theorem mem_allocationCell_firstHitAllocation_iff {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (g : ℕ ≃ Γ) {A : Set X} {x : X} (hx : x ∈ A) {γ : Γ} :
    γ ∈ allocationCell (firstHitAllocation g A) x ↔
      ∀ n < g.symm γ, g n • (γ⁻¹ • x) ∉ A := by
  rw [mem_allocationCell_iff]
  have hhit : g (g.symm γ) • (γ⁻¹ • x) ∈ A := by simpa [g.apply_symm_apply] using hx
  obtain ⟨k, hk_eq, -, hk_min⟩ := firstHitAllocation_of_exists g A (γ⁻¹ • x) ⟨g.symm γ, hhit⟩
  constructor
  · intro hγ
    have hk : k = g.symm γ := g.injective (by rw [← hk_eq, hγ, g.apply_symm_apply])
    rwa [← hk]
  · intro hmin
    rw [firstHitAllocation_eq_of_first g A (γ⁻¹ • x) hhit hmin, g.apply_symm_apply]

/-! ### Kac's formula and expected cell size for allocations -/

/-- Kac's pushforward integral identity for an $A$-allocation $\kappa$: for every measurable
$f : X \to [0, \infty]$, $\int_A f_\kappa \, d\mu = \int_X f \, d\mu$. -/
theorem setLIntegral_allocationPushSum_eq {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] {A : Set X} {κ : X → Γ} (hA : MeasurableSet A)
    (hκ : IsAllocation Γ μ A κ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in A, allocationPushSum κ f x ∂μ = ∫⁻ x, f x ∂μ := by
  simp_rw [allocationPushSum_eq_tsum_univ κ f]
  have hterm_meas : ∀ γ : Γ,
      Measurable (Set.indicator {z : X | κ (γ⁻¹ • z) = γ} (fun z ↦ f (γ⁻¹ • z))) := fun γ ↦
    (hf.comp (measurable_const_smul γ⁻¹)).indicator
      ((hκ.measurableSet_preimage_singleton γ).preimage (measurable_const_smul γ⁻¹))
  rw [lintegral_tsum fun γ ↦ (hterm_meas γ).aemeasurable]
  have hpiece : ∀ γ : Γ,
      ∫⁻ x in A, Set.indicator {z : X | κ (γ⁻¹ • z) = γ} (fun z ↦ f (γ⁻¹ • z)) x ∂μ =
        ∫⁻ y in κ ⁻¹' {γ} ∩ (γ • ·) ⁻¹' A, f y ∂μ := by
    intro γ
    have hset : MeasurableSet {z : X | κ (γ⁻¹ • z) = γ} :=
      (hκ.measurableSet_preimage_singleton γ).preimage (measurable_const_smul γ⁻¹)
    rw [lintegral_indicator hset, Measure.restrict_restrict hset,
      (measurePreserving_smul γ⁻¹ μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul γ⁻¹) f ({z : X | κ (γ⁻¹ • z) = γ} ∩ A)]
    have himg : (γ⁻¹ • ·) '' ({z : X | κ (γ⁻¹ • z) = γ} ∩ A) =
        κ ⁻¹' {γ} ∩ (γ • ·) ⁻¹' A := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨z, ⟨hκz, hzA⟩, hzy⟩ ↦ ⟨hzy ▸ hκz, by simpa [← hzy] using hzA⟩,
        fun ⟨hκy, hyA⟩ ↦ ⟨γ • y, ⟨by simpa [inv_smul_smul] using hκy, hyA⟩, inv_smul_smul γ y⟩⟩
    rw [himg]
  simp_rw [hpiece]
  let S : Γ → Set X := fun γ ↦ κ ⁻¹' {γ} ∩ (γ • ·) ⁻¹' A
  have hS_meas : ∀ γ : Γ, MeasurableSet (S γ) := fun γ ↦
    (hκ.measurableSet_preimage_singleton γ).inter (hA.preimage (measurable_const_smul γ))
  have hS_disj : Pairwise (Disjoint on S) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (hy₁.1.symm.trans hy₂.1)
  rw [← lintegral_iUnion hS_meas hS_disj f]
  have hae : (⋃ γ : Γ, S γ) =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ, ← mem_ae_iff]
    exact hκ.ae_smul_mem.mono fun y hy ↦ mem_iUnion.mpr ⟨κ y, rfl, hy⟩
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ]

/-- On any measure-preserving action space, the integral of the extended cell size of an
$A$-allocation equals $\mu(\mathrm{univ})$. -/
private theorem setLIntegral_allocationCell_encard_eq_univ {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X}
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    ∫⁻ x in A, ((allocationCell κ x).encard : ℝ≥0∞) ∂μ = μ Set.univ := by
  have heq : ∀ x : X, ((allocationCell κ x).encard : ℝ≥0∞) =
      allocationPushSum κ (fun _ ↦ 1) x := fun x ↦ (allocationPushSum_const_one κ x).symm
  simp_rw [heq]
  rw [setLIntegral_allocationPushSum_eq hA hκ measurable_const]
  simp

/-- Expected extended cell size of an $A$-allocation on a probability space equals $1$:
$\int_A |B_\kappa(x)| \, d\mu(x) = 1$. -/
theorem setLIntegral_allocationCell_encard_eq_one {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    ∫⁻ x in A, ((allocationCell κ x).encard : ℝ≥0∞) ∂μ = 1 := by
  rw [setLIntegral_allocationCell_encard_eq_univ hA hκ, measure_univ]

private theorem measurable_allocationCell_encard {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    {κ : X → Γ} (hκ : ∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) :
    Measurable (fun x : X ↦ ((allocationCell κ x).encard : ℝ≥0∞)) := by
  have heq : (fun x : X ↦ ((allocationCell κ x).encard : ℝ≥0∞)) = allocationPushSum κ 1 :=
    funext fun x ↦ (allocationPushSum_const_one κ x).symm
  rw [heq]
  exact measurable_allocationPushSum hκ measurable_const

/-- For any $A$-allocation on a finite measure space, the allocation cell $B_\kappa(x)$ is finite
for $\mu.restrict\,A$-almost every $x$. -/
theorem ae_restrict_finite_allocationCell {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    ∀ᵐ x ∂μ.restrict A, (allocationCell κ x).Finite := by
  have hmeas := measurable_allocationCell_encard hκ.measurableSet_preimage_singleton
  have hint : ∫⁻ x in A, ((allocationCell κ x).encard : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [setLIntegral_allocationCell_encard_eq_univ hA hκ]
    exact measure_ne_top μ Set.univ
  refine (ae_lt_top hmeas hint).mono fun x hx ↦ ?_
  rw [← encard_lt_top_iff]
  exact ENat.toENNReal_lt.mp hx

/-- Pointwise-implication form of `ae_restrict_finite_allocationCell`: for $\mu$-almost every $x$,
$x \in A$ implies that $B_\kappa(x)$ is finite. -/
theorem ae_finite_allocationCell {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    ∀ᵐ x ∂μ, x ∈ A → (allocationCell κ x).Finite :=
  (ae_restrict_iff' hA).mp (ae_restrict_finite_allocationCell hA hκ)

/-- The real-valued cardinality $x \mapsto (B_\kappa(x).\mathrm{ncard} : \mathbb{R})$ is
Bochner integrable on $A$ on any finite measure space. -/
theorem integrableOn_allocationCell_ncard {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    IntegrableOn (fun x : X ↦ ((allocationCell κ x).ncard : ℝ)) A μ := by
  have hmeas := measurable_allocationCell_encard hκ.measurableSet_preimage_singleton
  have hint : ∫⁻ x in A, ((allocationCell κ x).encard : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [setLIntegral_allocationCell_encard_eq_univ hA hκ]
    exact measure_ne_top μ Set.univ
  refine (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hint).congr ?_
  refine (ae_restrict_finite_allocationCell hA hκ).mono fun x hx ↦ ?_
  change ((allocationCell κ x).encard : ℝ≥0∞).toReal = ((allocationCell κ x).ncard : ℝ)
  rw [← hx.cast_ncard_eq]
  simp

/-- Bochner integral form of Kac's cell-size formula on a probability space:
$\int_A |B_\kappa(x)| \, d\mu(x) = 1$. -/
theorem setIntegral_allocationCell_ncard_eq_one {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {A : Set X} {κ : X → Γ} (hA : MeasurableSet A) (hκ : IsAllocation Γ μ A κ) :
    ∫ x in A, ((allocationCell κ x).ncard : ℝ) ∂μ = 1 := by
  have hmeas := measurable_allocationCell_encard hκ.measurableSet_preimage_singleton
  have hae_eq : (fun x : X ↦ ((allocationCell κ x).ncard : ℝ)) =ᵐ[μ.restrict A]
      fun x : X ↦ ((allocationCell κ x).encard : ℝ≥0∞).toReal := by
    refine (ae_restrict_finite_allocationCell hA hκ).mono fun x hx ↦ ?_
    change ((allocationCell κ x).ncard : ℝ) = ((allocationCell κ x).encard : ℝ≥0∞).toReal
    rw [← hx.cast_ncard_eq]
    simp
  have hae_lt : ∀ᵐ x ∂μ.restrict A, ((allocationCell κ x).encard : ℝ≥0∞) < ∞ :=
    (ae_restrict_finite_allocationCell hA hκ).mono fun _ hx ↦
      ENat.toENNReal_lt.mpr (encard_lt_top_iff.mpr hx)
  rw [integral_congr_ae hae_eq, integral_toReal hmeas.aemeasurable hae_lt,
    setLIntegral_allocationCell_encard_eq_one hA hκ]
  simp

/-! ### Shape pushforward sums, Markov tail bounds, and universal Kac shape sequences -/

/-- Shape pushforward sum $f_\phi(x) = \sum_{\gamma \in B_{\phi(x)}} f(\gamma^{-1} \cdot x)$
associated with a sequence of subsets $B : \mathbb{N} \to \mathrm{Set}\,\Gamma$ and a shape-index
function $\phi : A \to \mathbb{N}$. -/
noncomputable def shapePushSum {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) {A : Set X} (φ : A → ℕ) (f : X → ℝ≥0∞) (x : A) : ℝ≥0∞ :=
  ∑' γ : B (φ x), f (γ.1⁻¹ • x.1)

theorem shapePushSum_def {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) {A : Set X} (φ : A → ℕ) (f : X → ℝ≥0∞) (x : A) :
    shapePushSum B φ f x = ∑' γ : B (φ x), f (γ.1⁻¹ • x.1) := by
  rfl

@[simp]
theorem shapePushSum_const_one {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) {A : Set X} (φ : A → ℕ) (x : A) :
    shapePushSum B φ 1 x = (B (φ x)).encard := by
  rw [shapePushSum_def]
  exact ENNReal.tsum_set_one (B (φ x))

/-- Measurability of `shapePushSum` on the subtype $A$ when $\Gamma$ is countable and $\phi$ and
$f$ are measurable. -/
theorem measurable_shapePushSum {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    (B : ℕ → Set Γ) {A : Set X} {φ : A → ℕ} (hφ : Measurable φ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (shapePushSum B φ f) := by
  have heq : shapePushSum B φ f = fun x : A ↦
      ∑' n : ℕ, Set.indicator (φ ⁻¹' {n}) (fun y : A ↦ ∑' γ : B n, f (γ.1⁻¹ • y.1)) x := by
    ext x
    rw [tsum_eq_single (φ x) fun n hn ↦ by simp [Set.indicator, hn.symm]]
    simp [shapePushSum_def, Set.indicator]
  rw [heq]
  simp_rw [tsum_eq_iSup_sum]
  refine .iSup fun s ↦ s.measurable_fun_sum fun n _ ↦ ?_
  refine (Measurable.iSup fun t ↦ t.measurable_fun_sum fun γ _ ↦ ?_).indicator
    (hφ (measurableSet_singleton n))
  exact hf.comp ((measurable_const_smul γ.1⁻¹).comp measurable_subtype_coe)

/-- Core identity relating the integral of `shapePushSum` over $A$ to the integral of $f$ over the
disjoint union of inverse-translate pieces
$\bigcup_{n, \gamma \in B_n} T_\gamma^{-1}(\phi^{-1}(\{n\}))$. No finiteness assumption on $B_n$ is
required. -/
private theorem lintegral_shapePushSum_eq_setLIntegral_iUnion {Γ X : Type*}
    [Group Γ] [Countable Γ] [MeasurableSpace X] {μ : Measure X}
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A) {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : A, shapePushSum B φ f x ∂(μ.comap Subtype.val) =
      ∫⁻ y in ⋃ p : Σ n : ℕ, B n, (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1})),
        f y ∂μ := by
  have hAn : ∀ n : ℕ, MeasurableSet (Subtype.val '' (φ ⁻¹' {n})) := fun n ↦
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr (hφ (measurableSet_singleton n))
  have hpiece_meas : ∀ p : Σ n : ℕ, B n,
      MeasurableSet ((p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) := fun p ↦
    (hAn p.1).preimage (measurable_const_smul p.2.1)
  have hpw : Pairwise (Disjoint on fun p : Σ n : ℕ, B n ↦
      (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) :=
    fun p q hpq ↦ hdisj trivial trivial hpq
  rw [lintegral_iUnion hpiece_meas hpw f]
  have heq : ∀ x : A, shapePushSum B φ f x =
      ∑' p : Σ n : ℕ, B n,
        Set.indicator (Subtype.val '' (φ ⁻¹' {p.1})) (fun z : X ↦ f (p.2.1⁻¹ • z)) x.1 := by
    intro x
    rw [tsum_sigma']
    have hsingle : (∑' n : ℕ, ∑' γ : B n,
        Set.indicator (Subtype.val '' (φ ⁻¹' {n})) (fun z : X ↦ f (γ.1⁻¹ • z)) x.1) =
        ∑' γ : B (φ x),
          Set.indicator (Subtype.val '' (φ ⁻¹' {φ x})) (fun z : X ↦ f (γ.1⁻¹ • z)) x.1 := by
      refine tsum_eq_single (φ x) fun n hn ↦ ?_
      have hx_not : x.1 ∉ Subtype.val '' (φ ⁻¹' {n}) := by
        rintro ⟨y, hy, hyx⟩
        exact hn.symm ((Subtype.ext hyx.symm) ▸ hy)
      simp [Set.indicator, hx_not]
    rw [hsingle, shapePushSum_def]
    have hx_mem : x.1 ∈ Subtype.val '' (φ ⁻¹' {φ x}) := ⟨x, rfl, rfl⟩
    exact tsum_congr fun _ ↦ by simp [Set.indicator, hx_mem]
  simp_rw [heq]
  rw [lintegral_subtype_comap hA
    (fun z : X ↦ ∑' p : Σ n : ℕ, B n,
      Set.indicator (Subtype.val '' (φ ⁻¹' {p.1})) (fun w : X ↦ f (p.2.1⁻¹ • w)) z)]
  have hterm_meas : ∀ p : Σ n : ℕ, B n,
      Measurable (Set.indicator (Subtype.val '' (φ ⁻¹' {p.1})) (fun w : X ↦ f (p.2.1⁻¹ • w))) :=
    fun p ↦ (hf.comp (measurable_const_smul p.2.1⁻¹)).indicator (hAn p.1)
  rw [lintegral_tsum fun p ↦ (hterm_meas p).aemeasurable]
  refine tsum_congr fun p ↦ ?_
  have hsub : Subtype.val '' (φ ⁻¹' {p.1}) ⊆ A := Subtype.coe_image_subset A _
  rw [lintegral_indicator (hAn p.1), Measure.restrict_restrict (hAn p.1), inter_eq_left.mpr hsub,
    (measurePreserving_smul p.2.1⁻¹ μ).setLIntegral_comp_emb
      (measurableEmbedding_const_smul p.2.1⁻¹) f (Subtype.val '' (φ ⁻¹' {p.1}))]
  have himg : (p.2.1⁻¹ • · : X → X) '' (Subtype.val '' (φ ⁻¹' {p.1})) =
      (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1})) := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by simpa [← hzy] using hz,
      fun hy ↦ ⟨p.2.1 • y, hy, inv_smul_smul p.2.1 y⟩⟩
  rw [himg]

/-- Upper bound for the Lebesgue integral of `shapePushSum` over $A$ when the inverse-translate
pieces $(T_\gamma^{-1}(\phi^{-1}(\{n\})))_{n, \gamma \in B_n}$ are pairwise disjoint. -/
theorem lintegral_shapePushSum_le {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A)
    {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : A, shapePushSum B φ f x ∂(μ.comap Subtype.val) ≤ ∫⁻ x, f x ∂μ := by
  rw [lintegral_shapePushSum_eq_setLIntegral_iUnion hA hφ hdisj hf]
  exact setLIntegral_le_lintegral _ f

/-- Set-lintegral formulation of `lintegral_shapePushSum_le` on $(X, \mu)$ via zero-extension
outside $A$. -/
theorem setLIntegral_shapePushSum_le {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A)
    {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in A, Function.extend Subtype.val (shapePushSum B φ f) 0 x ∂μ ≤ ∫⁻ x, f x ∂μ := by
  rw [← lintegral_subtype_comap hA]
  have hcongr : (fun x : A ↦ Function.extend Subtype.val (shapePushSum B φ f) 0 x.1) =
      shapePushSum B φ f := funext fun x ↦ Subtype.coe_injective.extend_apply _ _ x
  rw [hcongr]
  exact lintegral_shapePushSum_le hA hφ hdisj hf

/-- Exact Lebesgue integral identity for `shapePushSum` when the disjoint pieces
$T_\gamma^{-1}(\phi^{-1}(\{n\}))$ also cover $X$ up to a $\mu$-null set. -/
theorem lintegral_shapePushSum_eq {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A)
    {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    (hcov :
      (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : A, shapePushSum B φ f x ∂(μ.comap Subtype.val) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_shapePushSum_eq_setLIntegral_iUnion hA hφ hdisj hf]
  have hu : (⋃ p : Σ n : ℕ, B n, (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) =
      ⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n})) := by
    ext y
    simp only [mem_iUnion, Sigma.exists, Subtype.exists]
  rw [hu, Measure.restrict_congr_set hcov, Measure.restrict_univ]

/-- Set-lintegral formulation of `lintegral_shapePushSum_eq` on $(X, \mu)$ via zero-extension
outside $A$. -/
theorem setLIntegral_shapePushSum_eq {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X]
    [SMulInvariantMeasure Γ X μ] {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A)
    {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    (hcov :
      (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in A, Function.extend Subtype.val (shapePushSum B φ f) 0 x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_subtype_comap hA]
  have hcongr : (fun x : A ↦ Function.extend Subtype.val (shapePushSum B φ f) 0 x.1) =
      shapePushSum B φ f := funext fun x ↦ Subtype.coe_injective.extend_apply _ _ x
  rw [hcongr]
  exact lintegral_shapePushSum_eq hA hφ hdisj hcov hf

/-- Markov tail bound for shape sizes on a probability space: for every $n \in \mathbb{N}$,
$\mu(\{x \in A : |B_{\phi(x)}| \ge n\}) \le n^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem measure_shape_encard_ge_le {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A) {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ m : ℕ, B m)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    (n : ℕ) :
    μ {x : X | ∃ hx : x ∈ A, (n : ℕ∞) ≤ (B (φ ⟨x, hx⟩)).encard} ≤ (n : ℝ≥0∞)⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hle1 : ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) ≤ 1 := by
      have heq : (fun x : A ↦ ((B (φ x)).encard : ℝ≥0∞)) = shapePushSum B φ (fun _ ↦ 1) :=
        funext fun x ↦ (shapePushSum_const_one B φ x).symm
      rw [heq]
      refine (lintegral_shapePushSum_le hA hφ hdisj measurable_const).trans ?_
      simp
    have hmeas : Measurable (fun x : A ↦ ((B (φ x)).encard : ℝ≥0∞)) := by
      have heq : (fun x : A ↦ ((B (φ x)).encard : ℝ≥0∞)) = shapePushSum B φ (fun _ ↦ 1) :=
        funext fun x ↦ (shapePushSum_const_one B φ x).symm
      rw [heq]
      exact measurable_shapePushSum B hφ measurable_const
    have hmarkov := meas_ge_le_lintegral_div hmeas.aemeasurable
      (μ := μ.comap Subtype.val) (ε := (n : ℝ≥0∞))
      (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)
    have hdiv : (∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val)) / (n : ℝ≥0∞) ≤
        (n : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul]
      calc (n : ℝ≥0∞)⁻¹ * ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val)
          ≤ (n : ℝ≥0∞)⁻¹ * 1 := by gcongr
        _ = (n : ℝ≥0∞)⁻¹ := mul_one _
    have hsub_meas : MeasurableSet {x : A | (n : ℝ≥0∞) ≤ ((B (φ x)).encard : ℝ≥0∞)} :=
      measurableSet_le measurable_const hmeas
    have himg : Subtype.val '' {x : A | (n : ℝ≥0∞) ≤ ((B (φ x)).encard : ℝ≥0∞)} =
        {x : X | ∃ hx : x ∈ A, (n : ℕ∞) ≤ (B (φ ⟨x, hx⟩)).encard} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists]
      refine ⟨fun ⟨y, hy, hle, hyx⟩ ↦ ?_, fun ⟨hx, hle⟩ ↦ ⟨x, hx, ?_, rfl⟩⟩
      · subst hyx
        exact ⟨hy, ENat.natCast_le_toENNReal.mp hle⟩
      · exact ENat.natCast_le_toENNReal.mpr hle
    rw [← himg, ← Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun t ht ↦ (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr ht) _ hsub_meas]
    exact hmarkov.trans hdiv

/-- Real-valued measure tail bound for shape sizes on a probability space: for $1 \le n$,
$\mu.\mathrm{real}(\{x \in A : |B_{\phi(x)}| \ge n\}) \le 1 / n$. -/
theorem measureReal_shape_encard_ge_le {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A) {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ m : ℕ, B m)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    {n : ℕ} (hn : 1 ≤ n) :
    μ.real {x : X | ∃ hx : x ∈ A, (n : ℕ∞) ≤ (B (φ ⟨x, hx⟩)).encard} ≤ 1 / (n : ℝ) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hinv_real : 1 / (n : ℝ) = ((n : ℝ≥0∞)⁻¹).toReal := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Measure.real, hinv_real]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hn0)
    (measure_shape_encard_ge_le hA hφ hdisj n)

/-- If $B_n$ is infinite under the pairwise disjointness hypothesis, then $\phi^{-1}(\{n\})$ is
$\mu$-null. -/
theorem measure_preimage_eq_zero_of_infinite {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A) {φ : A → ℕ} (hφ : Measurable φ)
    (hdisj : (Set.univ : Set (Σ m : ℕ, B m)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))))
    {n : ℕ} (hinf : (B n).Infinite) :
    μ (Subtype.val '' (φ ⁻¹' {n})) = 0 := by
  have hle_all : ∀ k : ℕ, μ (Subtype.val '' (φ ⁻¹' {n})) ≤ (k : ℝ≥0∞)⁻¹ := by
    intro k
    refine (measure_mono ?_).trans (measure_shape_encard_ge_le hA hφ hdisj k)
    rintro x ⟨y, hy, rfl⟩
    rw [mem_preimage, mem_singleton_iff] at hy
    refine ⟨y.2, ?_⟩
    have heq : φ ⟨y.1, y.2⟩ = n := hy
    rw [heq, encard_eq_top hinf]
    exact le_top
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero hle_all)

/-! ### Universal finite-shape sequences and Kac partitions -/

/-- Measurability of the allocation-cell event $\{x \in X : B_\kappa(x) = F\}$ for any finite
subset $F \subseteq \Gamma$ and measurable singleton-preimage map $\kappa : X \to \Gamma$. -/
private theorem measurableSet_allocationCell_eq_finset {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    {κ : X → Γ} (hκ : ∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) (F : Finset Γ) :
    MeasurableSet {x : X | allocationCell κ x = (F : Set Γ)} := by
  have heq : {x : X | allocationCell κ x = (F : Set Γ)} =
      (⋂ γ ∈ (F : Set Γ), (γ⁻¹ • ·) ⁻¹' (κ ⁻¹' {γ})) ∩
      (⋂ γ ∈ (F : Set Γ)ᶜ, ((γ⁻¹ • ·) ⁻¹' (κ ⁻¹' {γ}))ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, Set.ext_iff, mem_allocationCell_iff, mem_inter_iff, mem_iInter,
      mem_preimage, mem_singleton_iff, mem_compl_iff]
    exact ⟨fun h ↦ ⟨fun γ hγ ↦ (h γ).mpr hγ, fun γ hγ hκx ↦ hγ ((h γ).mp hκx)⟩,
      fun ⟨h1, h2⟩ γ ↦ ⟨fun hκx ↦ by_contra fun hnot ↦ h2 γ hnot hκx, fun hγ ↦ h1 γ hγ⟩⟩
  rw [heq]
  refine (MeasurableSet.biInter (to_countable _) fun γ _ ↦
    (hκ γ).preimage (measurable_const_smul γ⁻¹)).inter ?_
  exact MeasurableSet.biInter (to_countable _) fun γ _ ↦
    ((hκ γ).preimage (measurable_const_smul γ⁻¹)).compl

/-- First-match index function assigning to $x \in A$ the least $n$ with $B_\kappa(x) = B_n$,
defaulting to $0$ when no such index exists. -/
private noncomputable def shapeIndexOfAllocation {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) (κ : X → Γ) {A : Set X} (x : A) : ℕ := by
  classical
  exact if hex : ∃ n : ℕ, allocationCell κ x.1 = B n then Nat.find hex else 0

private theorem shapeIndexOfAllocation_of_exists {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) (κ : X → Γ) {A : Set X} (x : A)
    (hex : ∃ n : ℕ, allocationCell κ x.1 = B n) :
    ∃ n : ℕ, shapeIndexOfAllocation B κ x = n ∧ allocationCell κ x.1 = B n ∧
      ∀ m < n, allocationCell κ x.1 ≠ B m := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  change (if h : ∃ n : ℕ, allocationCell κ x.1 = B n then Nat.find h else 0) = Nat.find hex
  exact dite_eq_left hex

private theorem shapeIndexOfAllocation_of_not_exists {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (B : ℕ → Set Γ) (κ : X → Γ) {A : Set X} (x : A)
    (hnot : ¬ ∃ n : ℕ, allocationCell κ x.1 = B n) :
    shapeIndexOfAllocation B κ x = 0 := by
  classical
  change (if h : ∃ n : ℕ, allocationCell κ x.1 = B n then Nat.find h else 0) = 0
  exact dite_eq_right hnot

private theorem measurable_shapeIndexOfAllocation {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    {B : ℕ → Set Γ} (hB_fin : ∀ n, (B n).Finite)
    {κ : X → Γ} (hκ : ∀ γ : Γ, MeasurableSet (κ ⁻¹' {γ})) {A : Set X} :
    Measurable (shapeIndexOfAllocation B κ (A := A)) := by
  have hcell : ∀ n : ℕ, MeasurableSet {x : A | allocationCell κ x.1 = B n} := by
    intro n
    let F : Finset Γ := (hB_fin n).toFinset
    have hBF : B n = (F : Set Γ) := ((hB_fin n).coe_toFinset).symm
    have hpre : {x : A | allocationCell κ x.1 = B n} =
        Subtype.val ⁻¹' {z : X | allocationCell κ z = (F : Set Γ)} := by ext x; simp [hBF]
    rw [hpre]
    exact (measurableSet_allocationCell_eq_finset hκ F).preimage measurable_subtype_coe
  refine measurable_to_countable' fun n ↦ ?_
  let exactHit : ℕ → Set A := fun k ↦
    {x : A | allocationCell κ x.1 = B k} ∩ ⋂ m < k, {x : A | allocationCell κ x.1 = B m}ᶜ
  have hexact_meas : ∀ k : ℕ, MeasurableSet (exactHit k) := fun k ↦
    (hcell k).inter (MeasurableSet.biInter (to_countable _) fun m _ ↦ (hcell m).compl)
  let miss : Set A := ⋂ m : ℕ, {x : A | allocationCell κ x.1 = B m}ᶜ
  have hmiss_meas : MeasurableSet miss := MeasurableSet.iInter fun m ↦ (hcell m).compl
  have hpre : shapeIndexOfAllocation B κ ⁻¹' {n} =
      exactHit n ∪ (if n = 0 then miss else ∅) := by
    ext x
    constructor
    · intro hx
      rw [mem_preimage, mem_singleton_iff] at hx
      by_cases hex : ∃ m : ℕ, allocationCell κ x.1 = B m
      · obtain ⟨k, hk_eq, hk_mem, hk_min⟩ := shapeIndexOfAllocation_of_exists B κ x hex
        have hkn : k = n := hk_eq.symm.trans hx
        subst hkn
        exact Or.inl ⟨hk_mem, mem_iInter₂.mpr hk_min⟩
      · rw [shapeIndexOfAllocation_of_not_exists B κ x hex] at hx
        refine Or.inr ?_
        rw [ite_eq_left hx.symm]
        exact mem_iInter.mpr fun m hm ↦ hex ⟨m, hm⟩
    · rintro (⟨hxn, hmin⟩ | h)
      · rw [mem_iInter₂] at hmin
        obtain ⟨k, hk_eq, hk_mem, hk_min⟩ := shapeIndexOfAllocation_of_exists B κ x ⟨n, hxn⟩
        rw [mem_preimage, mem_singleton_iff, hk_eq]
        exact le_antisymm (not_lt.mp fun hlt ↦ hk_min n hlt hxn)
          (not_lt.mp fun hlt ↦ hmin k hlt hk_mem)
      · split_ifs at h with hn0
        · rw [mem_iInter] at h
          rw [mem_preimage, mem_singleton_iff,
            shapeIndexOfAllocation_of_not_exists B κ x (fun ⟨m, hm⟩ ↦ h m hm), hn0]
        · exact False.elim h
  rw [hpre]
  refine (hexact_meas n).union ?_
  split_ifs <;> [exact hmiss_meas; exact MeasurableSet.empty]

/-- For an infinite countable group $\Gamma$, there is an injective sequence
$(B_n)_{n \in \mathbb{N}}$ enumerating all finite subsets of $\Gamma$, so that for every
probability-preserving action, every measurable set $A$, and every $A$-allocation $\kappa$, the
level sets $\{x \in A : B_\kappa(x) = B_n\}$ are pairwise disjoint and partition $A$ up to a
$\mu$-null set. -/
theorem exists_finset_seq_allocation_partition_of_infinite {Γ : Type*} [Group Γ]
    [Countable Γ] [Infinite Γ] :
    ∃ B : ℕ → Set Γ, Function.Injective B ∧ (∀ n : ℕ, (B n).Finite) ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
        {A : Set X}, MeasurableSet A → ∀ {κ : X → Γ}, IsAllocation Γ μ A κ →
        Pairwise (Disjoint on fun n : ℕ ↦ {x ∈ A | allocationCell κ x = B n}) ∧
        (⋃ n : ℕ, {x ∈ A | allocationCell κ x = B n}) =ᵐ[μ] A := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Finset Γ)
  refine ⟨fun n ↦ ((e n : Finset Γ) : Set Γ), fun m n hmn ↦ e.injective (Finset.coe_inj.mp hmn),
    fun n ↦ (e n).finite_toSet, ?_⟩
  intro X _ μ _ _ _ _ A hA κ hκ
  have hinj : Function.Injective (fun n : ℕ ↦ ((e n : Finset Γ) : Set Γ)) :=
    fun m n hmn ↦ e.injective (Finset.coe_inj.mp hmn)
  refine ⟨fun m n hmn ↦ Set.disjoint_left.mpr fun x hxm hxn ↦
    hmn (hinj (hxm.2.symm.trans hxn.2)), ?_⟩
  have hsub : (⋃ n : ℕ, {x ∈ A | allocationCell κ x = ((e n : Finset Γ) : Set Γ)}) ⊆ A :=
    iUnion_subset fun n x hx ↦ hx.1
  refine (ae_finite_allocationCell hA hκ).mono fun x hfin ↦ ?_
  refine ⟨fun hx ↦ hsub hx, fun hxA ↦ ?_⟩
  let F : Finset Γ := (hfin hxA).toFinset
  exact mem_iUnion.mpr ⟨e.symm F, hxA, by simp [F]⟩

/-- Shared core proof that `shapeIndexOfAllocation B κ` produces pairwise disjoint inverse
translates and covers `Set.univ` up to a null set whenever `B (φ x) ⊆ allocationCell κ x` holds
everywhere on `A` and `B (φ x) = allocationCell κ x` holds whenever `allocationCell κ x` is
finite. -/
private theorem shapeIndex_disjoint_and_ae_univ {Γ X : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {B : ℕ → Set Γ} {A : Set X} (hA : MeasurableSet A) {κ : X → Γ} (hκ : IsAllocation Γ μ A κ)
    {φ : A → ℕ} (hBφ_sub : ∀ x : A, B (φ x) ⊆ allocationCell κ x.1)
    (hBφ_eq_of_fin : ∀ x : A, (allocationCell κ x.1).Finite → B (φ x) = allocationCell κ x.1) :
    (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
    (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ] Set.univ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n₁, γ₁, hγ₁⟩ - ⟨n₂, γ₂, hγ₂⟩ - hpq
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hpq ?_
    rcases hy₁ with ⟨x₁, hx₁, hgx₁⟩
    rcases hy₂ with ⟨x₂, hx₂, hgx₂⟩
    change φ x₁ = n₁ at hx₁
    change φ x₂ = n₂ at hx₂
    change x₁.1 = γ₁ • y at hgx₁
    change x₂.1 = γ₂ • y at hgx₂
    have hc₁ : γ₁ ∈ allocationCell κ x₁.1 := hBφ_sub x₁ (hx₁.symm ▸ hγ₁)
    have hc₂ : γ₂ ∈ allocationCell κ x₂.1 := hBφ_sub x₂ (hx₂.symm ▸ hγ₂)
    rw [mem_allocationCell_iff, hgx₁, inv_smul_smul] at hc₁
    rw [mem_allocationCell_iff, hgx₂, inv_smul_smul] at hc₂
    have hγ_eq : γ₁ = γ₂ := hc₁.symm.trans hc₂
    subst hγ_eq
    have hx_eq : x₁ = x₂ := Subtype.ext (hgx₁.trans hgx₂.symm)
    subst hx_eq
    have hn_eq : n₁ = n₂ := hx₁.symm.trans hx₂
    subst hn_eq
    rfl
  · rw [ae_eq_univ, ← mem_ae_iff]
    have hpull : ∀ᵐ y ∂μ, κ y • y ∈ {z : X | z ∈ A → (allocationCell κ z).Finite} := by
      rw [ae_iff]
      have hnull : μ {z : X | z ∈ A → (allocationCell κ z).Finite}ᶜ = 0 :=
        mem_ae_iff.mp (ae_finite_allocationCell hA hκ)
      have hsub : {y : X | ¬ (κ y • y ∈ {z : X | z ∈ A → (allocationCell κ z).Finite})} ⊆
          ⋃ γ : Γ, (γ • · : X → X) ⁻¹' {z : X | z ∈ A → (allocationCell κ z).Finite}ᶜ :=
        fun y hy ↦ mem_iUnion.mpr ⟨κ y, hy⟩
      exact measure_mono_null hsub
        (measure_iUnion_null fun γ ↦ by rw [measure_preimage_smul, hnull])
    refine (hκ.ae_smul_mem.and hpull).mono fun y ⟨hyA, hfy⟩ ↦ ?_
    let x : A := ⟨κ y • y, hyA⟩
    have hκ_mem : κ y ∈ B (φ x) := by
      rw [hBφ_eq_of_fin x (hfy hyA), mem_allocationCell_iff]
      simp [x]
    exact mem_iUnion.mpr ⟨φ x, mem_iUnion₂.mpr ⟨κ y, hκ_mem, x, rfl, rfl⟩⟩

/-- Universal finite-shape Kac partition for arbitrary countable groups (finite or infinite):
there exists a sequence $(B_n)_{n \in \mathbb{N}}$ of finite subsets of $\Gamma$ (with
$B_0 = \emptyset$) such that for every probability-preserving $\Gamma$-action, every measurable
set $A$, and every $A$-allocation $\kappa$, the least-index map $\phi : A \to \mathbb{N}$ is
measurable, satisfies $B_{\phi(x)} = B_\kappa(x)$ almost everywhere on $A$, makes the pieces
$T_\gamma^{-1}(\phi^{-1}(\{n\}))$ strictly pairwise disjoint, and covers $X$ up to a $\mu$-null
set. -/
theorem exists_finset_seq_allocation_kac_partition {Γ : Type*} [Group Γ] [Countable Γ] :
    ∃ B : ℕ → Set Γ, B 0 = ∅ ∧ (∀ n : ℕ, (B n).Finite) ∧
      ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
        {A : Set X}, MeasurableSet A → ∀ {κ : X → Γ}, IsAllocation Γ μ A κ →
        ∃ φ : A → ℕ, Measurable φ ∧
          (∀ᵐ x ∂(μ.comap Subtype.val), B (φ x) = allocationCell κ x.1) ∧
          (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
            (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
          (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ]
            Set.univ := by
  obtain ⟨f, hf_surj⟩ := exists_surjective_nat (Finset Γ)
  let B : ℕ → Set Γ := fun n ↦ match n with | 0 => ∅ | m + 1 => (f m : Set Γ)
  have hB0 : B 0 = ∅ := rfl
  have hB_fin : ∀ n : ℕ, (B n).Finite := by
    rintro (_ | m)
    · exact finite_empty
    · exact (f m).finite_toSet
  refine ⟨B, hB0, hB_fin, ?_⟩
  intro X _ μ _ _ _ _ A hA κ hκ
  let φ : A → ℕ := shapeIndexOfAllocation B κ
  have hφ_meas : Measurable φ :=
    measurable_shapeIndexOfAllocation hB_fin hκ.measurableSet_preimage_singleton
  have hBφ_sub : ∀ x : A, B (φ x) ⊆ allocationCell κ x.1 := by
    intro x
    by_cases hex : ∃ n : ℕ, allocationCell κ x.1 = B n
    · obtain ⟨k, hk_eq, hk_mem, -⟩ := shapeIndexOfAllocation_of_exists B κ x hex
      change B (shapeIndexOfAllocation B κ x) ⊆ allocationCell κ x.1
      rw [hk_eq, hk_mem]
    · change B (shapeIndexOfAllocation B κ x) ⊆ allocationCell κ x.1
      rw [shapeIndexOfAllocation_of_not_exists B κ x hex, hB0]
      exact empty_subset _
  have hBφ_eq_of_fin : ∀ x : A, (allocationCell κ x.1).Finite →
      B (φ x) = allocationCell κ x.1 := by
    intro x hfin
    obtain ⟨m, hm⟩ := hf_surj hfin.toFinset
    have hex : ∃ n : ℕ, allocationCell κ x.1 = B n :=
      ⟨m + 1, by change allocationCell κ x.1 = (f m : Set Γ); rw [hm]; simp⟩
    obtain ⟨k, hk_eq, hk_mem, -⟩ := shapeIndexOfAllocation_of_exists B κ x hex
    change B (shapeIndexOfAllocation B κ x) = allocationCell κ x.1
    rw [hk_eq, hk_mem]
  have hae_sub : ∀ᵐ x : A ∂(μ.comap Subtype.val), (allocationCell κ x.1).Finite := by
    have h1 : ∀ᵐ z ∂(μ.comap (Subtype.val : A → X)).map (Subtype.val : A → X),
        (allocationCell κ z).Finite := by
      rw [map_comap_subtype_coe hA]
      exact ae_restrict_finite_allocationCell hA hκ
    exact (MeasurableEmbedding.subtype_coe hA).ae_map_iff.mp h1
  obtain ⟨hdisj, hcov⟩ := shapeIndex_disjoint_and_ae_univ hA hκ hBφ_sub hBφ_eq_of_fin
  exact ⟨φ, hφ_meas, hae_sub.mono hBφ_eq_of_fin, hdisj, hcov⟩

/-- Reusable Kac shape-sequence theorem parameterized by an invariant shape property $P$:
if $P(\{1\})$ holds and there exists a surjective enumeration $g : \mathbb{N} \to \Gamma$ with
$g(0) = 1$ such that every finite first-hit allocation cell $B_{\kappa_g}(x)$ ($x \in A$)
satisfies $P$, then there exists a sequence $B : \mathbb{N} \to \mathrm{Set}\,\Gamma$ of finite
subsets containing $1$ and satisfying $P$ for which every probability-preserving action and
measurable sweep-out set $A$ admits a Kac shape-index function $\phi : A \to \mathbb{N}$. -/
theorem exists_kac_shape_seq_of_property.{u, v} {Γ : Type u} [Group Γ] [Countable Γ]
    {P : Set Γ → Prop} (hP_one : P {(1 : Γ)})
    {g : ℕ → Γ} (hg_surj : Function.Surjective g) (hg0 : g 0 = 1)
    (hP_cell : ∀ {X : Type v} [MulAction Γ X] (A : Set X) {x : X}, x ∈ A →
      (allocationCell (firstHitAllocation g A) x).Finite →
      P (allocationCell (firstHitAllocation g A) x)) :
    ∃ B : ℕ → Set Γ, (∀ n : ℕ, (B n).Finite ∧ (1 : Γ) ∈ B n ∧ P (B n)) ∧
      ∀ {X : Type v} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
        {A : Set X}, MeasurableSet A → IsSweepOutSet Γ μ A →
        ∃ φ : A → ℕ, Measurable φ ∧
          (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
            (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
          (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ]
            Set.univ ∧
          ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x : A, ((B (φ x)).ncard : ℝ) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x in A, Function.extend Subtype.val (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x ∂μ =
            1 := by
  have : Nonempty {F : Finset Γ // (1 : Γ) ∈ F ∧ P (F : Set Γ)} :=
    ⟨⟨{1}, Finset.mem_singleton_self 1, by simpa using hP_one⟩⟩
  obtain ⟨enumF, henum_surj⟩ :=
    exists_surjective_nat {F : Finset Γ // (1 : Γ) ∈ F ∧ P (F : Set Γ)}
  let B : ℕ → Set Γ := fun n ↦ match n with | 0 => {(1 : Γ)} | m + 1 => ((enumF m).1 : Set Γ)
  have hB0 : B 0 = {(1 : Γ)} := rfl
  have hB_props : ∀ n : ℕ, (B n).Finite ∧ (1 : Γ) ∈ B n ∧ P (B n) := by
    rintro (_ | m)
    · exact ⟨finite_singleton 1, mem_singleton 1, hP_one⟩
    · exact ⟨(enumF m).1.finite_toSet, (enumF m).2.1, (enumF m).2.2⟩
  refine ⟨B, hB_props, ?_⟩
  intro X _ μ _ _ _ _ A hA hA_sweep
  let κ : X → Γ := firstHitAllocation g A
  have hκ : IsAllocation Γ μ A κ := isAllocation_firstHitAllocation hg_surj hA hA_sweep
  let φ : A → ℕ := shapeIndexOfAllocation B κ
  have hφ_meas : Measurable φ :=
    measurable_shapeIndexOfAllocation (fun n ↦ (hB_props n).1)
      hκ.measurableSet_preimage_singleton
  have hBφ_sub : ∀ x : A, B (φ x) ⊆ allocationCell κ x.1 := by
    intro x
    by_cases hex : ∃ n : ℕ, allocationCell κ x.1 = B n
    · obtain ⟨k, hk_eq, hk_mem, -⟩ := shapeIndexOfAllocation_of_exists B κ x hex
      change B (shapeIndexOfAllocation B κ x) ⊆ allocationCell κ x.1
      rw [hk_eq, hk_mem]
    · change B (shapeIndexOfAllocation B κ x) ⊆ allocationCell κ x.1
      rw [shapeIndexOfAllocation_of_not_exists B κ x hex, hB0, singleton_subset_iff]
      exact one_mem_allocationCell_firstHitAllocation hg0 x.2
  have hBφ_eq_of_fin : ∀ x : A, (allocationCell κ x.1).Finite →
      B (φ x) = allocationCell κ x.1 := by
    intro x hfin
    let F : Finset Γ := hfin.toFinset
    have h1F : (1 : Γ) ∈ F :=
      hfin.mem_toFinset.mpr (one_mem_allocationCell_firstHitAllocation hg0 x.2)
    have hPF : P (F : Set Γ) := by rw [hfin.coe_toFinset]; exact hP_cell A x.2 hfin
    obtain ⟨m, hm⟩ := henum_surj ⟨F, h1F, hPF⟩
    have hex : ∃ n : ℕ, allocationCell κ x.1 = B n :=
      ⟨m + 1, by change allocationCell κ x.1 = ((enumF m).1 : Set Γ); rw [hm]; simp [F]⟩
    obtain ⟨k, hk_eq, hk_mem, -⟩ := shapeIndexOfAllocation_of_exists B κ x hex
    change B (shapeIndexOfAllocation B κ x) = allocationCell κ x.1
    rw [hk_eq, hk_mem]
  obtain ⟨hdisj, hcov⟩ := shapeIndex_disjoint_and_ae_univ hA hκ hBφ_sub hBφ_eq_of_fin
  have hlint : ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) = 1 := by
    have heq : (fun x : A ↦ ((B (φ x)).encard : ℝ≥0∞)) = shapePushSum B φ (fun _ ↦ 1) :=
      funext fun x ↦ (shapePushSum_const_one B φ x).symm
    rw [heq, lintegral_shapePushSum_eq hA hφ_meas hdisj hcov measurable_const]
    simp
  have hint_ext :
      ∫ x in A, Function.extend Subtype.val (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x ∂μ = 1 := by
    have hae_congr :
        Function.extend Subtype.val (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 =ᵐ[μ.restrict A]
        fun x : X ↦ ((allocationCell κ x).ncard : ℝ) := by
      refine (ae_restrict_iff' hA).mpr ((ae_finite_allocationCell hA hκ).mono fun x hfin hxA ↦ ?_)
      have hx_eq : x = (⟨x, hxA⟩ : A).1 := rfl
      rw [hx_eq, Subtype.coe_injective.extend_apply, hBφ_eq_of_fin ⟨x, hxA⟩ (hfin hxA)]
    rw [integral_congr_ae hae_congr]
    exact setIntegral_allocationCell_ncard_eq_one hA hκ
  have hint_sub : ∫ x : A, ((B (φ x)).ncard : ℝ) ∂(μ.comap Subtype.val) = 1 := by
    have hcomp : (fun x : A ↦ ((B (φ x)).ncard : ℝ)) =
        fun x : A ↦ Function.extend Subtype.val (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x.1 :=
      funext fun x ↦
        (Subtype.coe_injective.extend_apply (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x).symm
    rw [hcomp, integral_subtype_comap hA, hint_ext]
  exact ⟨φ, hφ_meas, hdisj, hcov, hlint, hint_sub, hint_ext⟩

/-- Generalized Kac's theorem for countable group actions: for every countable group $\Gamma$,
there exists a sequence $(B_n)_{n \in \mathbb{N}}$ of finite subsets of $\Gamma$ with $1 \in B_n$
such that for every probability-preserving $\Gamma$-action $(X, \mu)$ and every measurable
sweep-out set $A \subseteq X$, there exists a measurable Kac shape-index function
$\phi : A \to \mathbb{N}$ whose inverse translates $T_\gamma^{-1}(\phi^{-1}(\{n\}))$ are pairwise
disjoint, cover $X$ up to a null set, and satisfy $\int_A |B_{\phi(x)}| \, d\mu(x) = 1$. -/
theorem exists_kac_shape_seq_group_action.{u, v} (Γ : Type u) [Group Γ] [Countable Γ] :
    ∃ B : ℕ → Set Γ, (∀ n : ℕ, (B n).Finite ∧ (1 : Γ) ∈ B n) ∧
      ∀ {X : Type v} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
        {A : Set X}, MeasurableSet A → IsSweepOutSet Γ μ A →
        ∃ φ : A → ℕ, Measurable φ ∧
          (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
            (fun p ↦ (p.2.1 • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
          (⋃ n : ℕ, ⋃ γ ∈ B n, (γ • · : X → X) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) =ᵐ[μ]
            Set.univ ∧
          ∫⁻ x : A, ((B (φ x)).encard : ℝ≥0∞) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x : A, ((B (φ x)).ncard : ℝ) ∂(μ.comap Subtype.val) = 1 ∧
          ∫ x in A, Function.extend Subtype.val (fun y : A ↦ ((B (φ y)).ncard : ℝ)) 0 x ∂μ =
            1 := by
  obtain ⟨g₀, hg₀⟩ := exists_surjective_nat Γ
  let g : ℕ → Γ := fun n ↦ match n with | 0 => 1 | m + 1 => g₀ m
  have hg_surj : Function.Surjective g := fun γ ↦ by
    obtain ⟨m, rfl⟩ := hg₀ γ
    exact ⟨m + 1, rfl⟩
  obtain ⟨B, hB, hmain⟩ :=
    exists_kac_shape_seq_of_property.{u, v} (Γ := Γ) (P := fun _ ↦ True) trivial hg_surj rfl
      (fun _ _ _ _ ↦ trivial)
  exact ⟨B, fun n ↦ ⟨(hB n).1, (hB n).2.1⟩, hmain⟩

/-! ### Source-errata counterexamples -/

/-- Uniform probability-preserving action of `Equiv.Perm α` on a nonempty fintype with discrete
measurable space via normalized counting measure. -/
private theorem smulInvariantMeasure_perm_count {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (c : ℝ≥0∞) :
    SMulInvariantMeasure (Equiv.Perm α) α (c • Measure.count) := by
  refine ⟨fun σ s _ ↦ ?_⟩
  rw [smul_apply, smul_apply, Measure.count_apply (.of_discrete),
    Measure.count_apply (.of_discrete)]
  have hpre : (fun x : α ↦ σ • x) ⁻¹' s = (σ : α → α) ⁻¹' s := rfl
  have himg : (σ : α → α) '' ((σ : α → α) ⁻¹' s) = s := σ.surjective.image_preimage s
  rw [hpre, ← σ.injective.encard_image, himg]

/-- Counterexample showing that if `shapePushSum` used the uninverted action `f (γ • x)` instead
of `f (γ⁻¹ • x)`, both the upper bound and equality for the shape pushforward integral would fail
on the uniform probability-preserving permutation action of `Equiv.Perm (Fin 3)` on `Fin 3`. -/
theorem lemma_2_1_uninverted_counterexample :
    let μ : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
    let σ : Equiv.Perm (Fin 3) := finRotate 3
    let A : Set (Fin 3) := {(0 : Fin 3), (1 : Fin 3)}
    let B : ℕ → Set (Equiv.Perm (Fin 3)) := fun n ↦
      match n with | 0 => {1, σ} | 1 => {1} | _ + 2 => ∅
    let φ : A → ℕ := fun x ↦ if x.1 = 0 then 0 else 1
    let f : Fin 3 → ℝ≥0∞ := Set.indicator {(1 : Fin 3)} 1
    IsProbabilityMeasure μ ∧
      SMulInvariantMeasure (Equiv.Perm (Fin 3)) (Fin 3) μ ∧
      (∀ n : ℕ, (B n).Finite) ∧
      MeasurableSet A ∧
      Measurable φ ∧
      Measurable f ∧
      (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
        (fun p ↦ (p.2.1 • · : Fin 3 → Fin 3) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) ∧
      (⋃ n : ℕ, ⋃ γ ∈ B n,
        (γ • · : Fin 3 → Fin 3) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) = Set.univ ∧
      ∫⁻ x, f x ∂μ < ∫⁻ x : A, (∑' γ : B (φ x), f (γ.1 • x.1)) ∂(μ.comap Subtype.val) := by
  intro μ σ A B φ f
  have : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have himg0 : Subtype.val '' (φ ⁻¹' {0}) = {(0 : Fin 3)} := by ext z; fin_cases z <;> simp [φ, A]
  have himg1 : Subtype.val '' (φ ⁻¹' {1}) = {(1 : Fin 3)} := by ext z; fin_cases z <;> simp [φ, A]
  have hp00 : ((1 : Equiv.Perm (Fin 3)) • ·) ⁻¹' (Subtype.val '' (φ ⁻¹' {0})) = {0} := by
    rw [himg0]; ext y; change (1 : Equiv.Perm (Fin 3)) y = 0 ↔ y = 0; simp
  have hp01 : (σ • ·) ⁻¹' (Subtype.val '' (φ ⁻¹' {0})) = {2} := by
    rw [himg0]; ext y; change finRotate 3 y = 0 ↔ y = 2; fin_cases y <;> decide
  have hp10 : ((1 : Equiv.Perm (Fin 3)) • ·) ⁻¹' (Subtype.val '' (φ ⁻¹' {1})) = {1} := by
    rw [himg1]; ext y; change (1 : Equiv.Perm (Fin 3)) y = 1 ↔ y = 1; simp
  have hB0_iff : ∀ γ, γ ∈ B 0 ↔ γ = 1 ∨ γ = σ := fun _ ↦ Iff.rfl
  have hB1_iff : ∀ γ, γ ∈ B 1 ↔ γ = 1 := fun _ ↦ Iff.rfl
  have hdisj : (Set.univ : Set (Σ n : ℕ, B n)).PairwiseDisjoint
      (fun p ↦ (p.2.1 • · : Fin 3 → Fin 3) ⁻¹' (Subtype.val '' (φ ⁻¹' {p.1}))) := by
    rintro ⟨n₁, γ₁, hγ₁⟩ - ⟨n₂, γ₂, hγ₂⟩ - hpq
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hpq ?_
    change y ∈ (γ₁ • ·) ⁻¹' (Subtype.val '' (φ ⁻¹' {n₁})) at hy₁
    change y ∈ (γ₂ • ·) ⁻¹' (Subtype.val '' (φ ⁻¹' {n₂})) at hy₂
    match n₁, n₂ with
    | 0, 0 =>
      rcases (hB0_iff γ₁).mp hγ₁ with h1 | h1 <;> rcases (hB0_iff γ₂).mp hγ₂ with h2 | h2
      · exact Sigma.subtype_ext rfl (h1.trans h2.symm)
      · rw [h1, hp00, mem_singleton_iff] at hy₁; rw [h2, hp01, mem_singleton_iff] at hy₂; omega
      · rw [h1, hp01, mem_singleton_iff] at hy₁; rw [h2, hp00, mem_singleton_iff] at hy₂; omega
      · exact Sigma.subtype_ext rfl (h1.trans h2.symm)
    | 0, 1 =>
      rw [(hB1_iff γ₂).mp hγ₂, hp10, mem_singleton_iff] at hy₂
      rcases (hB0_iff γ₁).mp hγ₁ with h1 | h1
      · rw [h1, hp00, mem_singleton_iff] at hy₁; omega
      · rw [h1, hp01, mem_singleton_iff] at hy₁; omega
    | 1, 0 =>
      rw [(hB1_iff γ₁).mp hγ₁, hp10, mem_singleton_iff] at hy₁
      rcases (hB0_iff γ₂).mp hγ₂ with h2 | h2
      · rw [h2, hp00, mem_singleton_iff] at hy₂; omega
      · rw [h2, hp01, mem_singleton_iff] at hy₂; omega
    | 1, 1 =>
      exact Sigma.subtype_ext rfl (((hB1_iff γ₁).mp hγ₁).trans ((hB1_iff γ₂).mp hγ₂).symm)
    | _ + 2, _ => exact False.elim hγ₁
    | _, _ + 2 => exact False.elim hγ₂
  have hcov : (⋃ n : ℕ, ⋃ γ ∈ B n,
      (γ • · : Fin 3 → Fin 3) ⁻¹' (Subtype.val '' (φ ⁻¹' {n}))) = Set.univ := by
    ext y; simp only [mem_univ, iff_true, mem_iUnion]
    fin_cases y
    · exact ⟨0, 1, Or.inl rfl, by rw [hp00]; rfl⟩
    · exact ⟨1, 1, rfl, by rw [hp10]; rfl⟩
    · exact ⟨0, σ, Or.inr rfl, by rw [hp01]; rfl⟩
  have hrhs : ∫⁻ x, f x ∂μ = (3 : ℝ≥0∞)⁻¹ := by
    change ∫⁻ x, f x ∂((3 : ℝ≥0∞)⁻¹ • Measure.count) = (3 : ℝ≥0∞)⁻¹
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, Fin.sum_univ_three]
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]
    have hf2 : f 2 = 0 := by simp [f]
    rw [hf0, hf1, hf2]; simp
  have hlhs : ∫⁻ x : A, (∑' γ : B (φ x), f (γ.1 • x.1)) ∂(μ.comap Subtype.val) =
      (3 : ℝ≥0∞)⁻¹ * 2 := by
    let q : A → ℝ≥0∞ := fun x ↦ ∑' γ : B (φ x), f (γ.1 • x.1)
    let g : Fin 3 → ℝ≥0∞ := Function.extend Subtype.val q 0
    have hcomp : q = fun x : A ↦ g x.1 :=
      funext fun x ↦ (Subtype.coe_injective.extend_apply q 0 x).symm
    change ∫⁻ x : A, q x ∂(μ.comap Subtype.val) = (3 : ℝ≥0∞)⁻¹ * 2
    rw [hcomp, lintegral_subtype_comap (.of_discrete) g]
    change ∫⁻ z in A, g z ∂((3 : ℝ≥0∞)⁻¹ • Measure.count) = (3 : ℝ≥0∞)⁻¹ * 2
    rw [Measure.restrict_smul, lintegral_smul_measure, ← lintegral_indicator (.of_discrete),
      lintegral_count, tsum_fintype, Fin.sum_univ_three]
    have hg0 : g 0 = 1 := by
      have h0A : (0 : Fin 3) ∈ A := Or.inl rfl
      have hq0 : g 0 = q ⟨0, h0A⟩ := Subtype.coe_injective.extend_apply q 0 ⟨0, h0A⟩
      rw [hq0]
      change (∑' γ : B 0, f (γ.1 • (0 : Fin 3))) = 1
      refine (tsum_eq_single ⟨σ, Or.inr rfl⟩ ?_).trans ?_
      · rintro ⟨γ, hγ⟩ hne
        rcases (hB0_iff γ).mp hγ with rfl | rfl
        · change f 0 = 0; simp [f]
        · exact False.elim (hne rfl)
      · have hσ0 : σ • (0 : Fin 3) = 1 := by decide
        change f (σ • (0 : Fin 3)) = 1; rw [hσ0]; simp [f]
    have hg1 : g 1 = 1 := by
      have h1A : (1 : Fin 3) ∈ A := Or.inr rfl
      have hq1 : g 1 = q ⟨1, h1A⟩ := Subtype.coe_injective.extend_apply q 0 ⟨1, h1A⟩
      rw [hq1]
      change (∑' γ : B 1, f (γ.1 • (1 : Fin 3))) = 1
      refine (tsum_eq_single ⟨1, (hB1_iff 1).mpr rfl⟩ ?_).trans ?_
      · rintro ⟨γ, hγ⟩ hne; exact False.elim (hne (Subtype.ext ((hB1_iff γ).mp hγ)))
      · change f 1 = 1; simp [f]
    have hi0 : A.indicator g 0 = 1 := by simp [A, hg0]
    have hi1 : A.indicator g 1 = 1 := by simp [A, hg1]
    have hi2 : A.indicator g 2 = 0 := by simp [A]
    rw [hi0, hi1, hi2, smul_eq_mul]; norm_num
  refine ⟨hprob, smulInvariantMeasure_perm_count (3 : ℝ≥0∞)⁻¹, fun n ↦ Set.toFinite (B n),
    .of_discrete, measurable_of_finite φ, measurable_of_finite f, hdisj, hcov, ?_⟩
  rw [hrhs, hlhs]
  have hne0 : (3 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have hneT : (3 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  nth_rw 1 [← mul_one (3 : ℝ≥0∞)⁻¹]
  exact (ENNReal.mul_lt_mul_iff_right hne0 hneT).mpr (by norm_num)

/-- Counterexample showing that for a finite non-trivial group (`Equiv.Perm Bool` acting on `Bool`
with normalized counting measure), no single sequence $(B_n)_{n \in \mathbb{N}}$ of subsets of the
group can make the level sets $\{x \in A : B_\kappa(x) = B_n\}$ simultaneously pairwise
$\mu$-almost disjoint and $\mu$-almost covering $A = \mathrm{univ}$ for all allocations. -/
theorem lemma_2_3_finite_group_counterexample :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    IsProbabilityMeasure μ ∧
      SMulInvariantMeasure (Equiv.Perm Bool) Bool μ ∧
      IsSweepOutSet (Equiv.Perm Bool) μ (Set.univ : Set Bool) ∧
      ∀ B : ℕ → Set (Equiv.Perm Bool),
        ∃ κ : Bool → Equiv.Perm Bool,
          IsAllocation (Equiv.Perm Bool) μ Set.univ κ ∧
          ¬ (Pairwise (AEDisjoint μ on fun n : ℕ ↦
              {x ∈ (Set.univ : Set Bool) | allocationCell κ x = B n}) ∧
            (⋃ n : ℕ, {x ∈ (Set.univ : Set Bool) | allocationCell κ x = B n}) =ᵐ[μ]
              (Set.univ : Set Bool)) := by
  intro μ
  have : DiscreteMeasurableSpace Bool := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hsweep : IsSweepOutSet (Equiv.Perm Bool) μ (Set.univ : Set Bool) := by
    rw [isSweepOutSet_iff]
    have hu : (⋃ γ : Equiv.Perm Bool, γ • (Set.univ : Set Bool)) = Set.univ :=
      eq_univ_of_forall fun b ↦ mem_iUnion.mpr ⟨1, b, trivial, one_smul _ b⟩
    rw [hu, measure_univ]
  refine ⟨hprob, smulInvariantMeasure_perm_count (2 : ℝ≥0∞)⁻¹, hsweep, fun B ↦ ?_⟩
  classical
  have hpos_false : μ {false} ≠ 0 := by rw [smul_apply, Measure.count_singleton]; norm_num
  rcases Function.not_injective_iff.mp (not_injective_infinite_finite B) with ⟨n₁, n₂, hBeq, hne⟩
  let g0 : Equiv.Perm Bool := 1
  let g1 : Equiv.Perm Bool := Equiv.swap false true
  let κ : Bool → Equiv.Perm Bool := fun b ↦
    if b = false then (if g0 ∈ B n₁ then g0 else g1) else (if g1 ∈ B n₁ then g1 else g0)
  have hg01 : g0 ≠ g1 := by decide
  have hcell_false : allocationCell κ false = B n₁ := by
    ext γ; rw [mem_allocationCell_iff]
    have hcases : γ = g0 ∨ γ = g1 := by
      by_cases h : γ false = false
      · left; ext b; cases b
        · exact h
        · cases h1 : γ true
          · exact False.elim (Bool.false_ne_true (γ.injective (h.trans h1.symm)))
          · rfl
      · right; ext b; cases b
        · exact Bool.eq_true_of_not_eq_false h
        · cases h1 : γ true
          · rfl
          · exact False.elim (Bool.false_ne_true
              (γ.injective ((Bool.eq_true_of_not_eq_false h).trans h1.symm)))
    rcases hcases with rfl | rfl
    · change (if g0 ∈ B n₁ then g0 else g1) = g0 ↔ g0 ∈ B n₁
      by_cases h0 : g0 ∈ B n₁ <;> simp [h0, hg01.symm]
    · have hf1 : g1⁻¹ • false = true := by decide
      rw [hf1]; change (if g1 ∈ B n₁ then g1 else g0) = g1 ↔ g1 ∈ B n₁
      by_cases h1 : g1 ∈ B n₁ <;> simp [h1, hg01]
  refine ⟨κ, ⟨fun _ ↦ trivial, Eventually.of_forall fun _ ↦ trivial⟩, fun ⟨hpw, _⟩ ↦ ?_⟩
  refine hpos_false (measure_mono_null (fun b hb ↦ ?_) (hpw hne))
  rw [mem_singleton_iff] at hb; subst hb
  exact ⟨⟨trivial, hcell_false⟩, ⟨trivial, hcell_false.trans hBeq⟩⟩

end Papers.arxiv_2410_18488
