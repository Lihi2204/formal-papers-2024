module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2404_13741.Defs

import all Papers.arxiv_2404_13741.Defs

/-!
# Geometric Representations of $\mathcal{F}_m(X)$ and $\mathcal{C}_m(X)$ (Section 4, Part 1)

This module formalizes the first part of Section 4 (lines 217–263) of Sebastián Barría,
*Hyperspaces of the double arrow* (`arXiv:2404.13741v1`):

- **Proposition 4.1 (`\label{qhom}`)**: For any linearly ordered space $X$ and $m \ge 1$, the
  descended coordinate-range map $\tilde{\rho} \colon \Delta_m(X)/{\sim} \to \mathcal{F}_m(X)$ is a
  homeomorphism (`orderedTupleRangeQuotientHomeomorphFiniteSubsets`,
  `OrderedTupleRangeQuotient.isHomeomorph_toFiniteSubsets`).
- **Maps $\varrho$ and $\tilde{\varrho}$**: For any linearly ordered space $X$ and $m \ge 1$, the
  interval-union map $\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$
  (`OrderedTuple.toClosedIntervalUnion`) and its quotient descent
  $\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$
  (`OrderedTupleIntervalQuotient.toClosedIntervalUnion`).
- **Proposition 4.2**: For any linearly ordered space $X$ and $m \ge 1$,
  $\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$ is continuous
  (`OrderedTuple.continuous_toClosedIntervalUnion`).
- **Corollary 4.3 (`\label{ordchar}`)**: For any compact linearly ordered space $X$ and $m \ge 1$,
  $\Delta_{2m}(X)$ is closed in $X^{2m}$ and compact, and
  $\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ is a homeomorphism
  (`orderedTupleIntervalQuotientHomeomorphCm`,
  `OrderedTupleIntervalQuotient.isHomeomorph_toClosedIntervalUnion`).
- **Remark 4.4 (`\label{intervals}`)**: The quotient projections
  $\Delta_2(X) \to \Delta_2(X)/{\approx}$ and $\Delta_2(X) \to \Delta_2(X)/{\sim}$ are
  homeomorphisms (`orderedTupleTwoHomeomorphIntervalQuotientOne`,
  `orderedTupleTwoHomeomorphRangeQuotientTwo`), and for any compact linearly ordered space $X$,
  $\mathcal{F}_2(X) \simeq_t \mathcal{C}_1(X)$ (`finiteSubsetsTwoHomeomorphC1`).
-/

public section

namespace Papers.arxiv_2404_13741

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Closedness and Compactness of $\Delta_m(X)$ -/

section OrderedTupleTopology

variable {X : Type*}

section PreorderTopology

variable [Preorder X] [TopologicalSpace X]

theorem OrderedTupleRangeQuotient.isQuotientMap_mk {m : ℕ} :
    IsQuotientMap (OrderedTupleRangeQuotient.mk :
      OrderedTuple X m → OrderedTupleRangeQuotient X m) :=
  isQuotientMap_quot_mk

@[continuity, fun_prop]
theorem OrderedTupleRangeQuotient.continuous_mk {m : ℕ} :
    Continuous (OrderedTupleRangeQuotient.mk :
      OrderedTuple X m → OrderedTupleRangeQuotient X m) :=
  continuous_quot_mk

theorem OrderedTupleIntervalQuotient.isQuotientMap_mk {m : ℕ} :
    IsQuotientMap (OrderedTupleIntervalQuotient.mk :
      OrderedTuple X (2 * m) → OrderedTupleIntervalQuotient X m) :=
  isQuotientMap_quot_mk

@[continuity, fun_prop]
theorem OrderedTupleIntervalQuotient.continuous_mk {m : ℕ} :
    Continuous (OrderedTupleIntervalQuotient.mk :
      OrderedTuple X (2 * m) → OrderedTupleIntervalQuotient X m) :=
  continuous_quot_mk

@[continuity, fun_prop]
theorem OrderedTuple.continuous_toFiniteSubsets {m : ℕ} (hm : 1 ≤ m) :
    Continuous (OrderedTuple.toFiniteSubsets (X := X) hm) :=
  (FiniteSubsets.continuous_ofFn hm).comp continuous_subtype_val

end PreorderTopology

variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-- In any linearly ordered space $X$, the set of monotone $m$-tuples
$\{x \in X^m : \mathrm{Monotone}\,x\}$ is closed in $X^m$ (Section 4, proof of Corollary 4.3,
p. 5). -/
theorem isClosed_setOf_monotone (m : ℕ) :
    IsClosed {x : Fin m → X | Monotone x} := by
  have heq : {x : Fin m → X | Monotone x} =
      ⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {x : Fin m → X | x i ≤ x j} := by
    ext x
    simp [Monotone]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j)

/-- For any compact linearly ordered space $X$ and $m \in \mathbb{N}$, $\Delta_m(X)$ is compact
(Section 4, proof of Corollary 4.3, p. 5). -/
theorem OrderedTuple.compactSpace [CompactSpace X] (m : ℕ) :
    CompactSpace (OrderedTuple X m) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_monotone (X := X) m).isCompact

/-- For any compact linearly ordered space $X$ and $m \in \mathbb{N}$, the quotient space
$\Delta_m(X)/{\sim}$ is compact. -/
theorem OrderedTupleRangeQuotient.compactSpace [CompactSpace X] (m : ℕ) :
    CompactSpace (OrderedTupleRangeQuotient X m) :=
  have : CompactSpace (OrderedTuple X m) := OrderedTuple.compactSpace m
  Quotient.compactSpace

/-- For any compact linearly ordered space $X$ and $m \in \mathbb{N}$, the quotient space
$\Delta_{2m}(X)/{\approx}$ is compact (Section 4, proof of Corollary 4.3, p. 5). -/
theorem OrderedTupleIntervalQuotient.compactSpace [CompactSpace X] (m : ℕ) :
    CompactSpace (OrderedTupleIntervalQuotient X m) :=
  have : CompactSpace (OrderedTuple X (2 * m)) := OrderedTuple.compactSpace (2 * m)
  Quotient.compactSpace

end OrderedTupleTopology

/-! ### 2. Proposition 4.1: $\Delta_m(X)/{\sim} \simeq_t \mathcal{F}_m(X)$ -/

section Proposition4_1

variable {X : Type*}

/-- Sort an arbitrary $m$-tuple $x \in X^m$ in a linear order into a non-decreasing $m$-tuple
$\langle x \circ \sigma, \dots \rangle \in \Delta_m(X)$. -/
def OrderedTuple.ofSort [LinearOrder X] {m : ℕ} (x : Fin m → X) : OrderedTuple X m :=
  ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩

@[simp]
lemma OrderedTuple.coe_ofSort [LinearOrder X] {m : ℕ} (x : Fin m → X) :
    (OrderedTuple.ofSort x).1 = x ∘ Tuple.sort x := by
  rfl

lemma OrderedTuple.range_ofSort [LinearOrder X] {m : ℕ} (x : Fin m → X) :
    Set.range (OrderedTuple.ofSort x).1 = Set.range x :=
  (Tuple.sort x).surjective.range_comp x

/-- Canonical map $\Delta_m(X)/{\sim} \to X^m/{\sim_{\mathrm{set}}}$ induced by the inclusion
$\Delta_m(X) \hookrightarrow X^m$. -/
def OrderedTupleRangeQuotient.toCoordSetQuotient [Preorder X] {m : ℕ} :
    OrderedTupleRangeQuotient X m → CoordSetQuotient X m :=
  Quotient.lift (fun x : OrderedTuple X m ↦ CoordSetQuotient.mk x.1)
    (fun _ _ h ↦ CoordSetQuotient.mk_eq_mk_iff.mpr h)

@[simp]
lemma OrderedTupleRangeQuotient.toCoordSetQuotient_mk [Preorder X] {m : ℕ}
    (x : OrderedTuple X m) :
    OrderedTupleRangeQuotient.toCoordSetQuotient (OrderedTupleRangeQuotient.mk x) =
      CoordSetQuotient.mk x.1 := by
  rfl

/-- Inverse map $X^m/{\sim_{\mathrm{set}}} \to \Delta_m(X)/{\sim}$ sending $[x]$ to the class of
the sorted tuple `OrderedTuple.ofSort x`. -/
def CoordSetQuotient.toOrderedTupleRangeQuotient [LinearOrder X] {m : ℕ} :
    CoordSetQuotient X m → OrderedTupleRangeQuotient X m :=
  Quotient.lift (fun x : Fin m → X ↦ OrderedTupleRangeQuotient.mk (OrderedTuple.ofSort x))
    (fun x y h ↦ OrderedTupleRangeQuotient.mk_eq_mk_iff.mpr <| by
      rw [OrderedTuple.range_ofSort, OrderedTuple.range_ofSort, h])

@[simp]
lemma CoordSetQuotient.toOrderedTupleRangeQuotient_mk [LinearOrder X] {m : ℕ}
    (x : Fin m → X) :
    CoordSetQuotient.toOrderedTupleRangeQuotient (CoordSetQuotient.mk x) =
      OrderedTupleRangeQuotient.mk (OrderedTuple.ofSort x) := by
  rfl

@[simp]
lemma OrderedTupleRangeQuotient.toOrderedTupleRangeQuotient_toCoordSetQuotient
    [LinearOrder X] {m : ℕ} (q : OrderedTupleRangeQuotient X m) :
    CoordSetQuotient.toOrderedTupleRangeQuotient (toCoordSetQuotient q) = q := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  change OrderedTupleRangeQuotient.mk (OrderedTuple.ofSort x.1) = OrderedTupleRangeQuotient.mk x
  rw [OrderedTupleRangeQuotient.mk_eq_mk_iff, OrderedTuple.range_ofSort]

@[simp]
lemma CoordSetQuotient.toCoordSetQuotient_toOrderedTupleRangeQuotient
    [LinearOrder X] {m : ℕ} (q : CoordSetQuotient X m) :
    OrderedTupleRangeQuotient.toCoordSetQuotient (toOrderedTupleRangeQuotient q) = q := by
  obtain ⟨x, rfl⟩ := CoordSetQuotient.mk_surjective q
  rw [toOrderedTupleRangeQuotient_mk, OrderedTupleRangeQuotient.toCoordSetQuotient_mk,
    CoordSetQuotient.mk_eq_mk_iff, OrderedTuple.range_ofSort]

variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

omit [OrderTopology X] in
theorem OrderedTupleRangeQuotient.continuous_toCoordSetQuotient {m : ℕ} :
    Continuous (toCoordSetQuotient : OrderedTupleRangeQuotient X m → CoordSetQuotient X m) := by
  rw [isQuotientMap_mk.continuous_iff]
  exact CoordSetQuotient.continuous_mk.comp continuous_subtype_val

private lemma isClosed_monotone_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsClosed {x : Fin m → X | Monotone (x ∘ σ)} := by
  have hcont : Continuous (fun (x : Fin m → X) (i : Fin m) ↦ x (σ i)) :=
    continuous_pi fun i ↦ continuous_apply (σ i)
  exact (isClosed_setOf_monotone (X := X) m).preimage hcont

private lemma continuous_mk_ofSort {m : ℕ} :
    Continuous (fun x : Fin m → X ↦ OrderedTupleRangeQuotient.mk (OrderedTuple.ofSort x)) := by
  let g : (Fin m → X) → OrderedTupleRangeQuotient X m :=
    fun x ↦ OrderedTupleRangeQuotient.mk (OrderedTuple.ofSort x)
  let C : Equiv.Perm (Fin m) → Set (Fin m → X) := fun σ ↦ {x : Fin m → X | Monotone (x ∘ σ)}
  let f : ∀ σ : Equiv.Perm (Fin m), C σ → OrderedTupleRangeQuotient X m :=
    fun σ x ↦ OrderedTupleRangeQuotient.mk ⟨x.1 ∘ σ, x.2⟩
  have hf_cont : ∀ σ, Continuous (f σ) := fun σ ↦ by
    refine OrderedTupleRangeQuotient.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun i ↦ (continuous_apply (σ i)).comp continuous_subtype_val
  have hgf : ∀ (σ : Equiv.Perm (Fin m)) (x : C σ), g x.1 = f σ x := fun σ x ↦ by
    apply OrderedTupleRangeQuotient.mk_eq_mk_iff.mpr
    rw [OrderedTuple.range_ofSort, σ.surjective.range_comp x.1]
  rw [continuous_iff_isClosed]
  intro F hF
  have hpre : g ⁻¹' F = ⋃ σ : Equiv.Perm (Fin m), Subtype.val '' (f σ ⁻¹' F) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists]
    constructor
    · intro hx
      refine ⟨Tuple.sort x, x, Tuple.monotone_sort x, ?_, rfl⟩
      rw [← hgf (Tuple.sort x) ⟨x, Tuple.monotone_sort x⟩]
      exact hx
    · rintro ⟨σ, y, hy, hyF, rfl⟩
      rw [hgf σ ⟨y, hy⟩]
      exact hyF
  rw [hpre]
  refine isClosed_iUnion_of_finite fun σ ↦ ?_
  exact (isClosed_monotone_comp_perm (X := X) σ).isClosedEmbedding_subtypeVal.isClosedMap _
    (hF.preimage (hf_cont σ))

theorem CoordSetQuotient.continuous_toOrderedTupleRangeQuotient {m : ℕ} :
    Continuous (toOrderedTupleRangeQuotient :
      CoordSetQuotient X m → OrderedTupleRangeQuotient X m) := by
  rw [CoordSetQuotient.continuous_iff_comp_mk]
  exact continuous_mk_ofSort

/-- In a linearly ordered space $X$, the quotient $\Delta_m(X)/{\sim}$ of non-decreasing $m$-tuples
is canonically homeomorphic to the coordinate-set quotient $X^m/{\sim_{\mathrm{set}}}$. -/
def orderedTupleRangeQuotientHomeomorphCoordSetQuotient (m : ℕ) :
    OrderedTupleRangeQuotient X m ≃ₜ CoordSetQuotient X m where
  toFun := OrderedTupleRangeQuotient.toCoordSetQuotient
  invFun := CoordSetQuotient.toOrderedTupleRangeQuotient
  left_inv := OrderedTupleRangeQuotient.toOrderedTupleRangeQuotient_toCoordSetQuotient
  right_inv := CoordSetQuotient.toCoordSetQuotient_toOrderedTupleRangeQuotient
  continuous_toFun := OrderedTupleRangeQuotient.continuous_toCoordSetQuotient
  continuous_invFun := CoordSetQuotient.continuous_toOrderedTupleRangeQuotient

@[simp]
lemma orderedTupleRangeQuotientHomeomorphCoordSetQuotient_apply {m : ℕ}
    (q : OrderedTupleRangeQuotient X m) :
    orderedTupleRangeQuotientHomeomorphCoordSetQuotient m q =
      OrderedTupleRangeQuotient.toCoordSetQuotient q := by
  rfl

@[simp]
lemma orderedTupleRangeQuotientHomeomorphCoordSetQuotient_symm_apply {m : ℕ}
    (q : CoordSetQuotient X m) :
    (orderedTupleRangeQuotientHomeomorphCoordSetQuotient m).symm q =
      CoordSetQuotient.toOrderedTupleRangeQuotient q := by
  rfl

/-- **Proposition 4.1 (`\label{qhom}`)** (Ganea [Ga54], Section 4, p. 4):
If $X$ is a linearly ordered space and $m \ge 1$, then the map
$\tilde{\rho} \colon \Delta_m(X)/{\sim} \to \mathcal{F}_m(X)$ given by $\tilde{\rho}([x]) = \rho(x)$
is a homeomorphism. -/
noncomputable def orderedTupleRangeQuotientHomeomorphFiniteSubsets {m : ℕ} (hm : 1 ≤ m) :
    OrderedTupleRangeQuotient X m ≃ₜ FiniteSubsets X m :=
  (orderedTupleRangeQuotientHomeomorphCoordSetQuotient (X := X) m).trans
    (CoordSetQuotient.ganeaHomeomorph (X := X) hm)

@[simp]
lemma orderedTupleRangeQuotientHomeomorphFiniteSubsets_apply {m : ℕ} (hm : 1 ≤ m)
    (q : OrderedTupleRangeQuotient X m) :
    orderedTupleRangeQuotientHomeomorphFiniteSubsets hm q =
      OrderedTupleRangeQuotient.toFiniteSubsets hm q := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  rfl

/-- **Proposition 4.1 (`\label{qhom}`)** in predicate form: for any linearly ordered space $X$ and
$m \ge 1$, $\tilde{\rho} \colon \Delta_m(X)/{\sim} \to \mathcal{F}_m(X)$ is a homeomorphism. -/
theorem OrderedTupleRangeQuotient.isHomeomorph_toFiniteSubsets {m : ℕ} (hm : 1 ≤ m) :
    IsHomeomorph (OrderedTupleRangeQuotient.toFiniteSubsets (X := X) hm) := by
  have heq : OrderedTupleRangeQuotient.toFiniteSubsets (X := X) hm =
      orderedTupleRangeQuotientHomeomorphFiniteSubsets hm := by
    funext q
    exact (orderedTupleRangeQuotientHomeomorphFiniteSubsets_apply hm q).symm
  rw [heq]
  exact (orderedTupleRangeQuotientHomeomorphFiniteSubsets hm).isHomeomorph

end Proposition4_1

/-! ### 3. The Interval-Union Map $\varrho$ and Proposition 4.2 -/

section Proposition4_2

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-- In a linearly ordered space $X$, for every $x \in \Delta_{2m}(X)$, the interval union
$\bigcup_{i < m} [x(2i), x(2i+1)]$ is a closed subset of $X$ (Section 4, p. 4). -/
theorem OrderedTuple.isClosed_intervalUnion {m : ℕ} (x : OrderedTuple X (2 * m)) :
    IsClosed x.intervalUnion :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc

/-- For $m \ge 1$, the interval-union map $\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$
defined by $\varrho(x) = \bigcup_{i < m} [x(2i), x(2i+1)]$ (Section 4, p. 4). -/
def OrderedTuple.toClosedIntervalUnion {m : ℕ} (hm : 1 ≤ m) (x : OrderedTuple X (2 * m)) :
    ClosedIntervalUnionHyperspace X m :=
  ⟨⟨⟨x.intervalUnion, x.isClosed_intervalUnion⟩, x.intervalUnion_nonempty hm⟩,
    x.isClosedIntervalUnion_intervalUnion hm⟩

@[simp]
lemma OrderedTuple.coe_toClosedIntervalUnion {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedTuple X (2 * m)) :
    ((x.toClosedIntervalUnion hm : ClosedIntervalUnionHyperspace X m) : Set X) =
      x.intervalUnion := by
  rfl

@[simp]
lemma OrderedTuple.toClosedIntervalUnion_eq_iff {m : ℕ} (hm : 1 ≤ m)
    {x y : OrderedTuple X (2 * m)} :
    x.toClosedIntervalUnion hm = y.toClosedIntervalUnion hm ↔
      x.intervalUnion = y.intervalUnion :=
  NonemptyCloseds.VietorisSubspace.coe_inj.symm

/-- For $m \ge 1$, the quotient-descended interval-union map
$\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ defined by
$\tilde{\varrho}([x]) = \varrho(x)$ (Section 4, Corollary 4.3, p. 5). -/
def OrderedTupleIntervalQuotient.toClosedIntervalUnion {m : ℕ} (hm : 1 ≤ m) :
    OrderedTupleIntervalQuotient X m → ClosedIntervalUnionHyperspace X m :=
  Quotient.lift (OrderedTuple.toClosedIntervalUnion hm)
    (fun _ _ h ↦ NonemptyCloseds.VietorisSubspace.coe_injective h)

@[simp]
lemma OrderedTupleIntervalQuotient.toClosedIntervalUnion_mk {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedTuple X (2 * m)) :
    OrderedTupleIntervalQuotient.toClosedIntervalUnion hm
      (OrderedTupleIntervalQuotient.mk x) = x.toClosedIntervalUnion hm := by
  rfl

lemma OrderedTupleIntervalQuotient.coe_toClosedIntervalUnion_mk {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedTuple X (2 * m)) :
    ((OrderedTupleIntervalQuotient.toClosedIntervalUnion hm
      (OrderedTupleIntervalQuotient.mk x) : ClosedIntervalUnionHyperspace X m) : Set X) =
      x.intervalUnion := by
  rfl

/-- Every open neighborhood $V$ of a point $p$ in a linearly ordered space contains an open
order-convex (`Set.OrdConnected`) neighborhood of $p$. -/
private lemma exists_ordConnected_isOpen_subset {V : Set X} (hV : IsOpen V) {p : X} (hp : p ∈ V) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧ U.OrdConnected := by
  have hbasis :=
    TopologicalSpace.isTopologicalBasis_of_subbasis
      (OrderTopology.topology_eq_generate_intervals (α := X))
  obtain ⟨U, ⟨f, ⟨hfin, hf_sub⟩, rfl⟩, hpU, hUV⟩ := hbasis.exists_subset_of_mem_open hp hV
  refine ⟨⋂₀ f, hfin.isOpen_sInter (fun s hs ↦ ?_), hpU, hUV, ordConnected_sInter fun s hs ↦ ?_⟩
  · rcases hf_sub hs with ⟨a, rfl | rfl⟩
    · exact isOpen_Ioi
    · exact isOpen_Iio
  · rcases hf_sub hs with ⟨a, rfl | rfl⟩
    · exact ordConnected_Ioi
    · exact ordConnected_Iio

private lemma isOpen_preimage_Icc_subset {m : ℕ} (i : Fin m) {V : Set X} (hV : IsOpen V) :
    IsOpen {x : OrderedTuple X (2 * m) |
      Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) ⊆ V} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hab : x.1 (finTwoMul i) ≤ x.1 (finTwoMulAddOne i) :=
    x.2 (finTwoMul_le_finTwoMulAddOne i)
  have haV : x.1 (finTwoMul i) ∈ V := hx ⟨le_rfl, hab⟩
  have hbV : x.1 (finTwoMulAddOne i) ∈ V := hx ⟨hab, le_rfl⟩
  obtain ⟨Ua, hUa_open, haUa, hUaV, hUa_ord⟩ := exists_ordConnected_isOpen_subset hV haV
  obtain ⟨Ub, hUb_open, hbUb, hUbV, hUb_ord⟩ := exists_ordConnected_isOpen_subset hV hbV
  have hpi0 : Continuous (fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMul i)) :=
    (continuous_apply (finTwoMul i)).comp continuous_subtype_val
  have hpi1 : Continuous (fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMulAddOne i)) :=
    (continuous_apply (finTwoMulAddOne i)).comp continuous_subtype_val
  refine ⟨{y : OrderedTuple X (2 * m) |
      y.1 (finTwoMul i) ∈ Ua ∧ y.1 (finTwoMulAddOne i) ∈ Ub}, ?_, ?_, ⟨haUa, hbUb⟩⟩
  · rintro y ⟨hyUa, hyUb⟩ z ⟨hzy0, hzy1⟩
    by_cases hza : z < x.1 (finTwoMul i)
    · exact hUaV (hUa_ord.out hyUa haUa ⟨hzy0, hza.le⟩)
    · by_cases hbz : x.1 (finTwoMulAddOne i) < z
      · exact hUbV (hUb_ord.out hbUb hyUb ⟨hbz.le, hzy1⟩)
      · exact hx ⟨not_lt.mp hza, not_lt.mp hbz⟩
  · exact IsOpen.inter (hUa_open.preimage hpi0) (hUb_open.preimage hpi1)

private lemma isOpen_preimage_Icc_inter_nonempty {m : ℕ} (i : Fin m) {W : Set X} (hW : IsOpen W) :
    IsOpen {x : OrderedTuple X (2 * m) |
      (Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) ∩ W).Nonempty} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨z, ⟨haz, hzb⟩, hzW⟩
  obtain ⟨Uz, hUz_open, hzUz, hUzW, -⟩ := exists_ordConnected_isOpen_subset hW hzW
  let Ua : Set X := Set.Iio z ∪ Uz
  let Ub : Set X := Set.Ioi z ∪ Uz
  have hUa_open : IsOpen Ua := isOpen_Iio.union hUz_open
  have hUb_open : IsOpen Ub := isOpen_Ioi.union hUz_open
  have haUa : x.1 (finTwoMul i) ∈ Ua := by
    rcases lt_or_eq_of_le haz with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (heq.symm ▸ hzUz)
  have hbUb : x.1 (finTwoMulAddOne i) ∈ Ub := by
    rcases lt_or_eq_of_le hzb with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (heq ▸ hzUz)
  have hpi0 : Continuous (fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMul i)) :=
    (continuous_apply (finTwoMul i)).comp continuous_subtype_val
  have hpi1 : Continuous (fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMulAddOne i)) :=
    (continuous_apply (finTwoMulAddOne i)).comp continuous_subtype_val
  refine ⟨(fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMul i)) ⁻¹' Ua ∩
      (fun y : OrderedTuple X (2 * m) ↦ y.1 (finTwoMulAddOne i)) ⁻¹' Ub,
      ?_, IsOpen.inter (hUa_open.preimage hpi0) (hUb_open.preimage hpi1), ⟨haUa, hbUb⟩⟩
  rintro y ⟨hyUa, hyUb⟩
  have hy_le : y.1 (finTwoMul i) ≤ y.1 (finTwoMulAddOne i) :=
    y.2 (finTwoMul_le_finTwoMulAddOne i)
  rcases hyUa with hlt_a | hmem_a
  · rcases hyUb with hlt_b | hmem_b
    · exact ⟨z, ⟨hlt_a.le, hlt_b.le⟩, hzW⟩
    · exact ⟨y.1 (finTwoMulAddOne i), ⟨hy_le, le_rfl⟩, hUzW hmem_b⟩
  · exact ⟨y.1 (finTwoMul i), ⟨le_rfl, hy_le⟩, hUzW hmem_a⟩

/-- **Proposition 4.2** (Section 4, p. 4):
If $(X, <)$ is a linearly ordered space and $m \ge 1$, then the map
$\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$ defined by
$\varrho(x) = \bigcup_{i < m} [x(2i), x(2i+1)]$ is continuous. -/
@[continuity, fun_prop]
theorem OrderedTuple.continuous_toClosedIntervalUnion {m : ℕ} (hm : 1 ≤ m) :
    Continuous (OrderedTuple.toClosedIntervalUnion (X := X) hm) := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  have hpre : OrderedTuple.toClosedIntervalUnion (X := X) hm ⁻¹'
      NonemptyCloseds.VietorisSubspace.splitOpen U₀ U =
      (⋂ i : Fin m,
        {x : OrderedTuple X (2 * m) |
          Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) ⊆ U₀}) ∩
      ⋂ j : Fin k, ⋃ i : Fin m,
        {x : OrderedTuple X (2 * m) |
          (Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) ∩ U j).Nonempty} := by
    ext x
    simp only [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff,
      OrderedTuple.coe_toClosedIntervalUnion, OrderedTuple.intervalUnion_def, iUnion_subset_iff,
      iUnion_inter, nonempty_iUnion, mem_inter_iff, mem_iInter, mem_iUnion]
    rfl
  rw [hpre]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_preimage_Icc_subset i hU₀).inter
    (isOpen_iInter_of_finite fun j ↦
      isOpen_iUnion fun i ↦ isOpen_preimage_Icc_inter_nonempty i (hU j))

/-- For any linearly ordered space $X$ and $m \ge 1$, the descended map
$\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ is continuous. -/
@[continuity, fun_prop]
theorem OrderedTupleIntervalQuotient.continuous_toClosedIntervalUnion {m : ℕ} (hm : 1 ≤ m) :
    Continuous (OrderedTupleIntervalQuotient.toClosedIntervalUnion (X := X) hm) := by
  rw [OrderedTupleIntervalQuotient.isQuotientMap_mk.continuous_iff]
  exact OrderedTuple.continuous_toClosedIntervalUnion hm

end Proposition4_2

/-! ### 4. Corollary 4.3: $\Delta_{2m}(X)/{\approx} \simeq_t \mathcal{C}_m(X)$ -/

section Corollary4_3

variable {X : Type*}

private lemma Icc_union_Icc_eq_Icc_min_max [LinearOrder X] {a₁ b₁ a₂ b₂ : X}
    (hover : max a₁ a₂ ≤ min b₁ b₂) :
    Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂ = Set.Icc (min a₁ a₂) (max b₁ b₂) := by
  ext z
  simp only [mem_union, mem_Icc, min_le_iff, le_max_iff]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr ha, Or.inr hb⟩
  · rintro ⟨ha, hb⟩
    by_cases hza₁ : a₁ ≤ z
    · by_cases hzb₁ : z ≤ b₁
      · exact Or.inl ⟨hza₁, hzb₁⟩
      · right
        have hb₁z : b₁ < z := not_le.mp hzb₁
        refine ⟨(le_max_right a₁ a₂).trans (hover.trans ((min_le_left b₁ b₂).trans hb₁z.le)), ?_⟩
        rcases hb with h | h
        · exact (hzb₁ h).elim
        · exact h
    · right
      have hza : z < a₁ := not_le.mp hza₁
      rcases ha with h | h
      · exact (hza₁ h).elim
      · exact ⟨h, hza.le.trans ((le_max_left a₁ a₂).trans (hover.trans (min_le_right b₁ b₂)))⟩

/-- Any finite family of $k \ge 1$ non-empty closed intervals in a linear order can be merged into
$1 \le s \le k$ pairwise strictly separated non-empty closed intervals with the same union. -/
private lemma exists_pairwise_separated_intervals [LinearOrder X] :
    ∀ (k : ℕ) (_ : 1 ≤ k) (a b : Fin k → X) (_ : ∀ i, a i ≤ b i),
      ∃ (s : ℕ) (_ : 1 ≤ s) (_ : s ≤ k) (c d : Fin s → X),
        (∀ i, c i ≤ d i) ∧
        (∀ i j, i ≠ j → d i < c j ∨ d j < c i) ∧
        (⋃ i, Set.Icc (c i) (d i)) = ⋃ i, Set.Icc (a i) (b i)
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, a, b, hab =>
    ⟨1, le_rfl, le_rfl, a, b, hab, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, rfl⟩
  | k + 2, _, a, b, hab => by
    classical
    by_cases hover : ∃ i j : Fin (k + 2), i ≠ j ∧ max (a i) (a j) ≤ min (b i) (b j)
    · obtain ⟨i, j, hij, hmaxmin⟩ := hover
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
      let a' : Fin (k + 1) → X :=
        fun r ↦ if r = i' then min (a i) (a j) else a (j.succAbove r)
      let b' : Fin (k + 1) → X :=
        fun r ↦ if r = i' then max (b i) (b j) else b (j.succAbove r)
      have hab' : ∀ r, a' r ≤ b' r := fun r ↦ by
        dsimp [a', b']
        split_ifs with hr
        · exact (min_le_left _ _).trans ((hab i).trans (le_max_left _ _))
        · exact hab (j.succAbove r)
      obtain ⟨s, hs1, hsk, c, d, hcd, hsep, hunion⟩ :=
        exists_pairwise_separated_intervals (k + 1) (by omega) a' b' hab'
      refine ⟨s, hs1, hsk.trans (Nat.le_succ _), c, d, hcd, hsep, hunion.trans ?_⟩
      have hmerge : Set.Icc (a' i') (b' i') = Set.Icc (a i) (b i) ∪ Set.Icc (a j) (b j) := by
        dsimp [a', b']
        simp only [↓reduceIte, Icc_union_Icc_eq_Icc_min_max hmaxmin]
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        by_cases hri : r = i'
        · subst hri
          rw [hmerge] at hr
          rcases hr with h | h
          · exact ⟨i, h⟩
          · exact ⟨j, h⟩
        · dsimp [a', b'] at hr
          simp only [hri, ↓reduceIte] at hr
          exact ⟨j.succAbove r, hr⟩
      · rintro ⟨t, ht⟩
        by_cases htj : t = j
        · subst htj
          refine ⟨i', ?_⟩
          rw [hmerge]
          exact Or.inr ht
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq htj
          by_cases hri : r = i'
          · subst hri
            rw [hi'] at hr
            subst hr
            refine ⟨r, ?_⟩
            rw [hmerge]
            exact Or.inl ht
          · refine ⟨r, ?_⟩
            dsimp [a', b']
            simp only [hri, ↓reduceIte, hr]
            exact ht
    · refine ⟨k + 2, by omega, le_rfl, a, b, hab, fun i j hij ↦ ?_, rfl⟩
      have hnot : ¬ (max (a i) (a j) ≤ min (b i) (b j)) := fun h ↦ hover ⟨i, j, hij, h⟩
      rw [not_le, min_lt_iff, lt_max_iff, lt_max_iff] at hnot
      rcases hnot with (h | h) | (h | h)
      · exact (lt_irrefl _ (h.trans_le (hab i))).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (lt_irrefl _ (h.trans_le (hab j))).elim

/-- Every union of $m \ge 1$ non-empty closed intervals in a linearly ordered type $X$ equals
`x.intervalUnion` for some non-decreasing $2m$-tuple $x \in \Delta_{2m}(X)$. -/
theorem OrderedTuple.exists_intervalUnion_eq [LinearOrder X] {m : ℕ}
    {A : Set X} (hA : IsClosedIntervalUnion m A) :
    ∃ x : OrderedTuple X (2 * m), x.intervalUnion = A := by
  obtain ⟨k, hk1, hkm, a, b, hab, rfl⟩ := hA
  obtain ⟨s, hs1, hsk, c, d, hcd, hsep, hunion⟩ :=
    exists_pairwise_separated_intervals k hk1 a b hab
  have hsm : s ≤ m := hsk.trans hkm
  let σ : Equiv.Perm (Fin s) := Tuple.sort c
  let c' : Fin s → X := c ∘ σ
  let d' : Fin s → X := d ∘ σ
  have hc'_mono : Monotone c' := Tuple.monotone_sort c
  have hcd' : ∀ i, c' i ≤ d' i := fun i ↦ hcd (σ i)
  have hsep' : ∀ i j : Fin s, i < j → d' i < c' j := fun i j hij ↦ by
    have hne : σ i ≠ σ j := σ.injective.ne (ne_of_lt hij)
    rcases hsep (σ i) (σ j) hne with h | h
    · exact h
    · exact absurd ((hc'_mono hij.le).trans (hcd' j)) (not_le_of_gt h)
  have hs_last : s - 1 < s := by omega
  let i_last : Fin s := ⟨s - 1, hs_last⟩
  let f : Fin (2 * m) → X := fun q ↦
    if h : q.1 / 2 < s then
      if q.1 % 2 = 0 then c' ⟨q.1 / 2, h⟩ else d' ⟨q.1 / 2, h⟩
    else d' i_last
  have hf_pair : ∀ (idx : ℕ) (h : idx < s) (r : ℕ),
      (if r = 0 then c' ⟨idx, h⟩ else d' ⟨idx, h⟩) ≤ d' ⟨idx, h⟩ := fun idx h r ↦ by
    split_ifs
    · exact hcd' ⟨idx, h⟩
    · exact le_rfl
  have hf_le_last : ∀ q : Fin (2 * m), f q ≤ d' i_last := fun q ↦ by
    dsimp [f]
    split_ifs with h hmod
    · have hle : (⟨q.1 / 2, h⟩ : Fin s) ≤ i_last := by
        change q.1 / 2 ≤ s - 1
        omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hcd' _).trans ((hsep' _ _ hlt).le.trans (hcd' _))
      · rw [heq]
        exact hcd' i_last
    · have hle : (⟨q.1 / 2, h⟩ : Fin s) ≤ i_last := by
        change q.1 / 2 ≤ s - 1
        omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hsep' _ _ hlt).le.trans (hcd' _)
      · rw [heq]
    · exact le_rfl
  have hf_mono : Monotone f := by
    intro p q hpq
    change p.1 ≤ q.1 at hpq
    by_cases hq : q.1 / 2 < s
    · have hp : p.1 / 2 < s := (Nat.div_le_div_right hpq).trans_lt hq
      have hp_div_le : p.1 / 2 ≤ q.1 / 2 := Nat.div_le_div_right hpq
      rcases lt_or_eq_of_le hp_div_le with hlt | heq
      · have h1 : f p ≤ d' ⟨p.1 / 2, hp⟩ := by
          dsimp [f]
          simp only [hp, ↓reduceDIte]
          exact hf_pair (p.1 / 2) hp (p.1 % 2)
        have h2 : d' ⟨p.1 / 2, hp⟩ ≤ c' ⟨q.1 / 2, hq⟩ :=
          (hsep' ⟨p.1 / 2, hp⟩ ⟨q.1 / 2, hq⟩ hlt).le
        have h3 : c' ⟨q.1 / 2, hq⟩ ≤ f q := by
          dsimp [f]
          simp only [hq, ↓reduceDIte]
          split_ifs
          · exact le_rfl
          · exact hcd' ⟨q.1 / 2, hq⟩
        exact h1.trans (h2.trans h3)
      · dsimp [f]
        simp only [hp, hq, ↓reduceDIte]
        have hfin_eq : (⟨p.1 / 2, hp⟩ : Fin s) = ⟨q.1 / 2, hq⟩ := Fin.ext heq
        rw [hfin_eq]
        by_cases hp_mod : p.1 % 2 = 0
        · simp only [hp_mod, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact hcd' _
        · have hq_mod : q.1 % 2 ≠ 0 := by omega
          simp only [hp_mod, hq_mod, ↓reduceIte, le_rfl]
    · have hfq : f q = d' i_last := by
        dsimp [f]
        simp only [hq, ↓reduceDIte]
      rw [hfq]
      exact hf_le_last p
  refine ⟨⟨f, hf_mono⟩, ?_⟩
  rw [← hunion]
  have hperm_union :
      (⋃ i : Fin s, Set.Icc (c' i) (d' i)) = ⋃ i : Fin s, Set.Icc (c i) (d i) :=
    σ.surjective.iUnion_comp (fun i ↦ Set.Icc (c i) (d i))
  rw [← hperm_union]
  ext z
  simp only [OrderedTuple.intervalUnion_def, mem_iUnion]
  constructor
  · rintro ⟨i, hz⟩
    have hdiv0 : (finTwoMul i).1 / 2 = i.1 := by
      change (2 * i.1) / 2 = i.1
      omega
    have hmod0 : (finTwoMul i).1 % 2 = 0 := by
      change (2 * i.1) % 2 = 0
      omega
    have hdiv1 : (finTwoMulAddOne i).1 / 2 = i.1 := by
      change (2 * i.1 + 1) / 2 = i.1
      omega
    have hmod1 : (finTwoMulAddOne i).1 % 2 ≠ 0 := by
      change (2 * i.1 + 1) % 2 ≠ 0
      omega
    by_cases hi : i.1 < s
    · refine ⟨⟨i.1, hi⟩, ?_⟩
      have hi0 : (finTwoMul i).1 / 2 < s := hdiv0.symm ▸ hi
      have hi1 : (finTwoMulAddOne i).1 / 2 < s := hdiv1.symm ▸ hi
      have hf0 : f (finTwoMul i) = c' ⟨i.1, hi⟩ := by
        dsimp [f]
        simp only [hi0, ↓reduceDIte, hmod0, ↓reduceIte]
        exact congrArg c' (Fin.ext hdiv0)
      have hf1 : f (finTwoMulAddOne i) = d' ⟨i.1, hi⟩ := by
        dsimp [f]
        simp only [hi1, ↓reduceDIte, hmod1, ↓reduceIte]
        exact congrArg d' (Fin.ext hdiv1)
      simpa [hf0, hf1] using hz
    · refine ⟨i_last, ?_⟩
      have hi0 : ¬ ((finTwoMul i).1 / 2 < s) := hdiv0.symm ▸ hi
      have hi1 : ¬ ((finTwoMulAddOne i).1 / 2 < s) := hdiv1.symm ▸ hi
      have hf0 : f (finTwoMul i) = d' i_last := by
        dsimp [f]
        simp only [hi0, ↓reduceDIte]
      have hf1 : f (finTwoMulAddOne i) = d' i_last := by
        dsimp [f]
        simp only [hi1, ↓reduceDIte]
      rw [hf0, hf1] at hz
      exact ⟨(hcd' i_last).trans hz.1, hz.2⟩
  · rintro ⟨j, hj⟩
    let i : Fin m := ⟨j.1, j.2.trans_le hsm⟩
    have hdiv0 : (finTwoMul i).1 / 2 = j.1 := by
      change (2 * j.1) / 2 = j.1
      omega
    have hmod0 : (finTwoMul i).1 % 2 = 0 := by
      change (2 * j.1) % 2 = 0
      omega
    have hdiv1 : (finTwoMulAddOne i).1 / 2 = j.1 := by
      change (2 * j.1 + 1) / 2 = j.1
      omega
    have hmod1 : (finTwoMulAddOne i).1 % 2 ≠ 0 := by
      change (2 * j.1 + 1) % 2 ≠ 0
      omega
    have hj0 : (finTwoMul i).1 / 2 < s := hdiv0.symm ▸ j.2
    have hj1 : (finTwoMulAddOne i).1 / 2 < s := hdiv1.symm ▸ j.2
    have hf0 : f (finTwoMul i) = c' j := by
      dsimp [f]
      simp only [hj0, ↓reduceDIte, hmod0, ↓reduceIte]
      exact congrArg c' (Fin.ext hdiv0)
    have hf1 : f (finTwoMulAddOne i) = d' j := by
      dsimp [f]
      simp only [hj1, ↓reduceDIte, hmod1, ↓reduceIte]
      exact congrArg d' (Fin.ext hdiv1)
    refine ⟨i, ?_⟩
    simpa [hf0, hf1] using hj

variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-- For $m \ge 1$, the interval-union map $\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$ is
surjective. -/
theorem OrderedTuple.toClosedIntervalUnion_surjective {m : ℕ} (hm : 1 ≤ m) :
    Surjective (OrderedTuple.toClosedIntervalUnion (X := X) hm) := by
  intro A
  obtain ⟨x, hx⟩ := OrderedTuple.exists_intervalUnion_eq A.property
  exact ⟨x, NonemptyCloseds.VietorisSubspace.coe_injective hx⟩

/-- For $m \ge 1$, the descended map
$\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ is bijective
(Section 4, proof of Corollary 4.3, p. 5). -/
theorem OrderedTupleIntervalQuotient.toClosedIntervalUnion_bijective {m : ℕ} (hm : 1 ≤ m) :
    Bijective (OrderedTupleIntervalQuotient.toClosedIntervalUnion (X := X) hm) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun A ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective q₂
    exact OrderedTupleIntervalQuotient.mk_eq_mk_iff.mpr
      ((OrderedTuple.toClosedIntervalUnion_eq_iff hm).mp h)
  · obtain ⟨x, rfl⟩ := OrderedTuple.toClosedIntervalUnion_surjective hm A
    exact ⟨OrderedTupleIntervalQuotient.mk x, rfl⟩

/-- **Corollary 4.3 (`\label{ordchar}`)** (Section 4, p. 5):
If $(X, <)$ is a compact linearly ordered space and $m \ge 1$, then the map
$\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ given by
$\tilde{\varrho}([x]) = \varrho(x)$ is a homeomorphism. -/
noncomputable def orderedTupleIntervalQuotientHomeomorphCm [CompactSpace X]
    {m : ℕ} (hm : 1 ≤ m) :
    OrderedTupleIntervalQuotient X m ≃ₜ ClosedIntervalUnionHyperspace X m :=
  have : CompactSpace (OrderedTupleIntervalQuotient X m) :=
    OrderedTupleIntervalQuotient.compactSpace m
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (OrderedTupleIntervalQuotient.toClosedIntervalUnion (X := X) hm)
      (OrderedTupleIntervalQuotient.toClosedIntervalUnion_bijective hm))
    (OrderedTupleIntervalQuotient.continuous_toClosedIntervalUnion hm)

@[simp]
lemma orderedTupleIntervalQuotientHomeomorphCm_apply [CompactSpace X] {m : ℕ} (hm : 1 ≤ m)
    (q : OrderedTupleIntervalQuotient X m) :
    orderedTupleIntervalQuotientHomeomorphCm hm q =
      OrderedTupleIntervalQuotient.toClosedIntervalUnion hm q := by
  rfl

/-- **Corollary 4.3 (`\label{ordchar}`)** in predicate form: for any compact linearly ordered space
$X$ and $m \ge 1$, $\tilde{\varrho} \colon \Delta_{2m}(X)/{\approx} \to \mathcal{C}_m(X)$ is a
homeomorphism. -/
theorem OrderedTupleIntervalQuotient.isHomeomorph_toClosedIntervalUnion [CompactSpace X]
    {m : ℕ} (hm : 1 ≤ m) :
    IsHomeomorph (OrderedTupleIntervalQuotient.toClosedIntervalUnion (X := X) hm) :=
  (orderedTupleIntervalQuotientHomeomorphCm (X := X) hm).isHomeomorph

end Corollary4_3

/-! ### 5. Remark 4.4: $\Delta_2(X) \simeq_t \Delta_2(X)/{\approx}$ and
$\mathcal{F}_2(X) \simeq_t \mathcal{C}_1(X)$ -/

section Remark4_4

variable {X : Type*}

@[simp]
private lemma finTwoMul_zero_one : finTwoMul (0 : Fin 1) = (0 : Fin (2 * 1)) := by
  rfl

@[simp]
private lemma finTwoMulAddOne_zero_one : finTwoMulAddOne (0 : Fin 1) = (1 : Fin (2 * 1)) := by
  rfl

@[simp]
lemma OrderedTuple.intervalUnion_one [Preorder X] (x : OrderedTuple X (2 * 1)) :
    x.intervalUnion = Set.Icc (x.1 0) (x.1 1) := by
  rw [OrderedTuple.intervalUnion_def]
  ext z
  simp

/-- In a partial order $X$, two non-decreasing pairs $x, y \in \Delta_2(X)$ have the same closed
interval $[x(0), x(1)] = [y(0), y(1)]$ iff $x = y$ (Section 4, Remark 4.4, p. 5). -/
theorem OrderedTupleIntervalQuotient.mk_one_bijective [PartialOrder X] :
    Bijective (OrderedTupleIntervalQuotient.mk :
      OrderedTuple X (2 * 1) → OrderedTupleIntervalQuotient X 1) := by
  refine ⟨fun x y h ↦ ?_, Quotient.mk_surjective⟩
  rw [OrderedTupleIntervalQuotient.mk_eq_mk_iff, OrderedTuple.intervalUnion_one,
    OrderedTuple.intervalUnion_one] at h
  have hx01 : x.1 0 ≤ x.1 1 := x.2 (by decide : (0 : Fin 2) ≤ 1)
  have hy01 : y.1 0 ≤ y.1 1 := y.2 (by decide : (0 : Fin 2) ≤ 1)
  have hx0_mem : x.1 0 ∈ Set.Icc (y.1 0) (y.1 1) := h ▸ ⟨le_rfl, hx01⟩
  have hy0_mem : y.1 0 ∈ Set.Icc (x.1 0) (x.1 1) := h.symm ▸ ⟨le_rfl, hy01⟩
  have hx1_mem : x.1 1 ∈ Set.Icc (y.1 0) (y.1 1) := h ▸ ⟨hx01, le_rfl⟩
  have hy1_mem : y.1 1 ∈ Set.Icc (x.1 0) (x.1 1) := h.symm ▸ ⟨hy01, le_rfl⟩
  ext i
  fin_cases i
  · exact le_antisymm hy0_mem.1 hx0_mem.1
  · exact le_antisymm hx1_mem.2 hy1_mem.2

/-- In a partial order $X$, two non-decreasing pairs $x, y \in \Delta_2(X)$ have the same coordinate
range $\{x(0), x(1)\} = \{y(0), y(1)\}$ iff $x = y$. -/
theorem OrderedTupleRangeQuotient.mk_two_bijective [PartialOrder X] :
    Bijective (OrderedTupleRangeQuotient.mk :
      OrderedTuple X 2 → OrderedTupleRangeQuotient X 2) := by
  refine ⟨fun x y h ↦ ?_, Quotient.mk_surjective⟩
  rw [OrderedTupleRangeQuotient.mk_eq_mk_iff] at h
  have hx01 : x.1 0 ≤ x.1 1 := x.2 (by decide : (0 : Fin 2) ≤ 1)
  have hy01 : y.1 0 ≤ y.1 1 := y.2 (by decide : (0 : Fin 2) ≤ 1)
  have hx0 : x.1 0 ∈ Set.range y.1 := h ▸ mem_range_self (0 : Fin 2)
  have hy0 : y.1 0 ∈ Set.range x.1 := h.symm ▸ mem_range_self (0 : Fin 2)
  have hx1 : x.1 1 ∈ Set.range y.1 := h ▸ mem_range_self (1 : Fin 2)
  have hy1 : y.1 1 ∈ Set.range x.1 := h.symm ▸ mem_range_self (1 : Fin 2)
  have hy0_le_x0 : y.1 0 ≤ x.1 0 := by
    obtain ⟨i, hi⟩ := hx0
    fin_cases i <;> [exact hi.le; exact hy01.trans hi.le]
  have hx0_le_y0 : x.1 0 ≤ y.1 0 := by
    obtain ⟨i, hi⟩ := hy0
    fin_cases i <;> [exact hi.le; exact hx01.trans hi.le]
  have hx1_le_y1 : x.1 1 ≤ y.1 1 := by
    obtain ⟨i, hi⟩ := hx1
    fin_cases i <;> [exact hi.ge.trans hy01; exact hi.ge]
  have hy1_le_x1 : y.1 1 ≤ x.1 1 := by
    obtain ⟨i, hi⟩ := hy1
    fin_cases i <;> [exact hi.ge.trans hx01; exact hi.ge]
  ext i
  fin_cases i
  · exact le_antisymm hx0_le_y0 hy0_le_x0
  · exact le_antisymm hx1_le_y1 hy1_le_x1

variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

omit [OrderTopology X] in
/-- **Remark 4.4 (`\label{intervals}`, Part 1)** (Section 4, p. 5):
For any linearly ordered space $X$, the quotient map
$p \colon \Delta_2(X) \to \Delta_2(X)/{\approx}$ is a homeomorphism. -/
noncomputable def orderedTupleTwoHomeomorphIntervalQuotientOne :
    OrderedTuple X 2 ≃ₜ OrderedTupleIntervalQuotient X 1 :=
  let e := Equiv.ofBijective
    (OrderedTupleIntervalQuotient.mk : OrderedTuple X (2 * 1) → OrderedTupleIntervalQuotient X 1)
    OrderedTupleIntervalQuotient.mk_one_bijective
  { toEquiv := e
    continuous_toFun := OrderedTupleIntervalQuotient.continuous_mk
    continuous_invFun := by
      change Continuous ⇑e.symm
      rw [OrderedTupleIntervalQuotient.isQuotientMap_mk.continuous_iff]
      have hcomp : ⇑e.symm ∘ OrderedTupleIntervalQuotient.mk = id := funext e.left_inv
      rw [hcomp]
      exact continuous_id }

omit [OrderTopology X] in
@[simp]
lemma orderedTupleTwoHomeomorphIntervalQuotientOne_apply (x : OrderedTuple X 2) :
    orderedTupleTwoHomeomorphIntervalQuotientOne x = OrderedTupleIntervalQuotient.mk x := by
  rfl

omit [OrderTopology X] in
/-- For any linearly ordered space $X$, the quotient map
$\Delta_2(X) \to \Delta_2(X)/{\sim}$ is a homeomorphism. -/
noncomputable def orderedTupleTwoHomeomorphRangeQuotientTwo :
    OrderedTuple X 2 ≃ₜ OrderedTupleRangeQuotient X 2 :=
  let e := Equiv.ofBijective
    (OrderedTupleRangeQuotient.mk : OrderedTuple X 2 → OrderedTupleRangeQuotient X 2)
    OrderedTupleRangeQuotient.mk_two_bijective
  { toEquiv := e
    continuous_toFun := OrderedTupleRangeQuotient.continuous_mk
    continuous_invFun := by
      change Continuous ⇑e.symm
      rw [OrderedTupleRangeQuotient.isQuotientMap_mk.continuous_iff]
      have hcomp : ⇑e.symm ∘ OrderedTupleRangeQuotient.mk = id := funext e.left_inv
      rw [hcomp]
      exact continuous_id }

omit [OrderTopology X] in
@[simp]
lemma orderedTupleTwoHomeomorphRangeQuotientTwo_apply (x : OrderedTuple X 2) :
    orderedTupleTwoHomeomorphRangeQuotientTwo x = OrderedTupleRangeQuotient.mk x := by
  rfl

/-- For any linearly ordered space $X$, $\rho \colon \Delta_2(X) \to \mathcal{F}_2(X)$ is a
homeomorphism. -/
noncomputable def orderedTupleTwoHomeomorphFiniteSubsetsTwo :
    OrderedTuple X 2 ≃ₜ FiniteSubsets X 2 :=
  orderedTupleTwoHomeomorphRangeQuotientTwo.trans
    (orderedTupleRangeQuotientHomeomorphFiniteSubsets (X := X) (by decide : 1 ≤ 2))

@[simp]
lemma orderedTupleTwoHomeomorphFiniteSubsetsTwo_apply (x : OrderedTuple X 2) :
    orderedTupleTwoHomeomorphFiniteSubsetsTwo x =
      OrderedTuple.toFiniteSubsets (by decide : 1 ≤ 2) x := by
  rfl

/-- For any compact linearly ordered space $X$, $\varrho \colon \Delta_2(X) \to \mathcal{C}_1(X)$ is
a homeomorphism (Section 4, Remark 4.4, p. 5). -/
noncomputable def orderedTupleTwoHomeomorphC1 [CompactSpace X] :
    OrderedTuple X 2 ≃ₜ ClosedIntervalUnionHyperspace X 1 :=
  orderedTupleTwoHomeomorphIntervalQuotientOne.trans
    (orderedTupleIntervalQuotientHomeomorphCm (X := X) (by decide : 1 ≤ 1))

@[simp]
lemma orderedTupleTwoHomeomorphC1_apply [CompactSpace X] (x : OrderedTuple X 2) :
    orderedTupleTwoHomeomorphC1 x =
      OrderedTuple.toClosedIntervalUnion (by decide : 1 ≤ 1) x := by
  rfl

/-- **Remark 4.4 (`\label{intervals}`, Part 2)** (Section 4, p. 5):
For any compact linearly ordered space $X$, $\mathcal{F}_2(X) \simeq_t \mathcal{C}_1(X)$. -/
noncomputable def finiteSubsetsTwoHomeomorphC1 [CompactSpace X] :
    FiniteSubsets X 2 ≃ₜ ClosedIntervalUnionHyperspace X 1 :=
  (orderedTupleTwoHomeomorphFiniteSubsetsTwo (X := X)).symm.trans
    (orderedTupleTwoHomeomorphC1 (X := X))

end Remark4_4

end Papers.arxiv_2404_13741
