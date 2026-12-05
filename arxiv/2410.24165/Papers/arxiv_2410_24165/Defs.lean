module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Egyptian fractions on
   groups", arXiv:2410.24165, https://arxiv.org/abs/2410.24165. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Separation.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for Generalized Egyptian Fractions on Topological Groups

This module defines the fundamental notions from Section 2 of David A. Ross,
"Egyptian fractions on groups" (`arXiv:2410.24165`), on potentially non-abelian topological
and ordered groups.

## Main declarations

- `IsLocallyCofiniteAtZero`: subsets `T ⊆ G` locally cofinite at `0` (LCF0): `0 ∉ T` and
  `T \ u` is finite for every open neighborhood `u` of `0`.
- `zeroInsert`: the augmented set `A' = A ∪ {0}`.
- `egyptianSum`, `egyptianPrimeSum`, `egyptianReps`: the `n`-term generalized Egyptian
  fraction set `E_n = T_1 + ⋯ + T_n`, its zero-augmented counterpart `E'_n = T'_1 + ⋯ + T'_n`,
  and the set of `n`-tuple representations of `g` in `E_n`.
- `positiveCone`: the strict positive cone `{g ∈ G | 0 < g}` of an ordered group.
- `OrderRespectsTopology`, `OrderWeaklyRespectsTopology`: compatibility conditions between
  a partial order and a topology on `G`, together with the implication and linear-order
  equivalence proved in Section 2.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Section 2:
  - LCF0 definition (`main.tex:103-107`): `IsLocallyCofiniteAtZero`.
  - Generalized Egyptian fractions `E_n` (`main.tex:112-116`): `egyptianSum`.
  - Zero-augmented sets `A'` and `E'_n` (`main.tex:129`): `zeroInsert`, `egyptianPrimeSum`.
  - Representations in `E_n` (`main.tex:159-160`): `egyptianReps`.
  - Positive cone (`main.tex:165`): `positiveCone`.
  - Order respecting / weakly respecting topology (`main.tex:172-173`):
    `OrderRespectsTopology`, `OrderWeaklyRespectsTopology`,
    `OrderRespectsTopology.weaklyRespects`,
    `orderRespectsTopology_iff_weaklyRespects_of_linearOrder`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2410_24165

open Set Topology
open scoped Pointwise

section LocallyCofinite

variable {G : Type*} [Zero G] [TopologicalSpace G]

/-- A subset `T ⊆ G` is **locally cofinite at `0`** (LCF0) if `0 ∉ T` and `T \ u` is finite
for every open neighborhood `u` of `0`. -/
def IsLocallyCofiniteAtZero (T : Set G) : Prop :=
  (0 : G) ∉ T ∧ ∀ u : Set G, IsOpen u → (0 : G) ∈ u → (T \ u).Finite

/-- Definitional equality for `IsLocallyCofiniteAtZero`. -/
theorem isLocallyCofiniteAtZero_def (T : Set G) :
    IsLocallyCofiniteAtZero T =
      ((0 : G) ∉ T ∧ ∀ u : Set G, IsOpen u → (0 : G) ∈ u → (T \ u).Finite) := by
  rfl

/-- Unfolding equivalence for `IsLocallyCofiniteAtZero`. -/
theorem isLocallyCofiniteAtZero_iff {T : Set G} :
    IsLocallyCofiniteAtZero T ↔
      (0 : G) ∉ T ∧ ∀ u : Set G, IsOpen u → (0 : G) ∈ u → (T \ u).Finite := by
  rfl

/-- An LCF0 set does not contain `0`. -/
lemma IsLocallyCofiniteAtZero.zero_notMem {T : Set G}
    (hT : IsLocallyCofiniteAtZero T) : (0 : G) ∉ T :=
  hT.1

/-- For an LCF0 set `T` and any open neighborhood `u` of `0`, `T \ u` is finite. -/
lemma IsLocallyCofiniteAtZero.sdiff_finite {T u : Set G}
    (hT : IsLocallyCofiniteAtZero T) (hu : IsOpen u) (h0 : (0 : G) ∈ u) :
    (T \ u).Finite :=
  hT.2 u hu h0

/-- For an LCF0 set `T` and any neighborhood `s ∈ 𝓝 0`, `T \ s` is finite. -/
lemma IsLocallyCofiniteAtZero.sdiff_finite_nhds {T s : Set G}
    (hT : IsLocallyCofiniteAtZero T) (hs : s ∈ 𝓝 (0 : G)) : (T \ s).Finite := by
  obtain ⟨u, hus, hu_open, h0u⟩ := mem_nhds_iff.mp hs
  exact (hT.sdiff_finite hu_open h0u).subset (sdiff_subset_sdiff_right hus)

/-- The empty set is locally cofinite at `0`. -/
@[simp]
lemma isLocallyCofiniteAtZero_empty : IsLocallyCofiniteAtZero (∅ : Set G) :=
  ⟨notMem_empty 0, fun _ _ _ ↦ by simp⟩

/-- A subset of an LCF0 set is LCF0. -/
lemma IsLocallyCofiniteAtZero.subset {S T : Set G}
    (hT : IsLocallyCofiniteAtZero T) (hST : S ⊆ T) : IsLocallyCofiniteAtZero S :=
  ⟨fun h0 ↦ hT.zero_notMem (hST h0),
    fun _ hu h0 ↦ (hT.sdiff_finite hu h0).subset (sdiff_subset_sdiff_left hST)⟩

/-- Any finite subset not containing `0` is locally cofinite at `0`. -/
lemma isLocallyCofiniteAtZero_of_finite {T : Set G} (hfin : T.Finite) (h0 : (0 : G) ∉ T) :
    IsLocallyCofiniteAtZero T :=
  ⟨h0, fun _ _ _ ↦ hfin.subset sdiff_subset⟩

/-- A finite union of LCF0 sets is LCF0. -/
lemma IsLocallyCofiniteAtZero.union {S T : Set G}
    (hS : IsLocallyCofiniteAtZero S) (hT : IsLocallyCofiniteAtZero T) :
    IsLocallyCofiniteAtZero (S ∪ T) :=
  ⟨fun h ↦ h.elim hS.zero_notMem hT.zero_notMem, fun _ hu h0 ↦ by
    rw [union_sdiff_distrib]
    exact (hS.sdiff_finite hu h0).union (hT.sdiff_finite hu h0)⟩

end LocallyCofinite

section ZeroInsertAndSums

variable {G : Type*}

/-- The zero-augmented set `A' = A ∪ {0}` used in `E'_n`. -/
def zeroInsert [Zero G] (A : Set G) : Set G :=
  insert (0 : G) A

/-- Definitional equality for `zeroInsert`. -/
theorem zeroInsert_def [Zero G] (A : Set G) : zeroInsert A = insert (0 : G) A := by
  rfl

/-- Characterization of membership in `zeroInsert A`. -/
@[simp]
lemma mem_zeroInsert_iff [Zero G] {A : Set G} {g : G} :
    g ∈ zeroInsert A ↔ g = 0 ∨ g ∈ A := by
  rfl

/-- `0` always belongs to `zeroInsert A`. -/
lemma zero_mem_zeroInsert [Zero G] (A : Set G) : (0 : G) ∈ zeroInsert A :=
  mem_insert 0 A

/-- Every set `A` is a subset of `zeroInsert A`. -/
lemma subset_zeroInsert [Zero G] (A : Set G) : A ⊆ zeroInsert A :=
  subset_insert 0 A

/-- Union expression `zeroInsert A = A ∪ {0}` matching the paper notation `A' = A ∪ {0}`. -/
lemma zeroInsert_eq_union [Zero G] (A : Set G) : zeroInsert A = A ∪ {0} := by
  ext g
  simp [or_comm]

/-- The `n`-term generalized Egyptian fraction set `E_n = T_0 + ⋯ + T_{n-1}` in a possibly
non-abelian additive monoid. -/
def egyptianSum [AddMonoid G] {n : ℕ} (T : Fin n → Set G) : Set G :=
  {g : G | ∃ a : Fin n → G, (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g}

/-- Definitional equality for `egyptianSum`. -/
theorem egyptianSum_def [AddMonoid G] {n : ℕ} (T : Fin n → Set G) :
    egyptianSum T = {g : G | ∃ a : Fin n → G, (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g} := by
  rfl

/-- Characterization of membership in `egyptianSum`. -/
@[simp]
lemma mem_egyptianSum_iff [AddMonoid G] {n : ℕ} {T : Fin n → Set G} {g : G} :
    g ∈ egyptianSum T ↔ ∃ a : Fin n → G, (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g := by
  rfl

/-- The `0`-term generalized Egyptian sum is `{0}`. -/
@[simp]
lemma egyptianSum_zero [AddMonoid G] (T : Fin 0 → Set G) :
    egyptianSum T = {(0 : G)} := by
  ext g
  simp [eq_comm]

/-- The `1`-term generalized Egyptian sum is `T 0`. -/
@[simp]
lemma egyptianSum_one [AddMonoid G] (T : Fin 1 → Set G) :
    egyptianSum T = T 0 := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha 0
  · intro hg
    refine ⟨fun _ ↦ g, fun k ↦ ?_, by simp⟩
    simpa [Fin.eq_zero k] using hg

/-- Inductive decomposition `E_{n+1} = E_n + T_n` for possibly non-abelian additive monoids. -/
lemma egyptianSum_succ [AddMonoid G] {n : ℕ} (T : Fin (n + 1) → Set G) :
    egyptianSum T = egyptianSum (Fin.init T) + T (Fin.last n) := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(List.ofFn (Fin.init a)).sum, ?_, a (Fin.last n), ha (Fin.last n), ?_⟩
    · exact ⟨Fin.init a, fun k ↦ ha k.castSucc, rfl⟩
    · rw [List.ofFn_succ', List.concat_eq_append, List.sum_append, List.sum_singleton]
      rfl
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, hy, rfl⟩
    refine ⟨Fin.snoc a y, fun k ↦ ?_, ?_⟩
    · induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hy
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact ha j
    · rw [List.ofFn_succ', List.concat_eq_append, List.sum_append, List.sum_singleton]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Monotonicity of `egyptianSum` under pointwise inclusion of term sets. -/
lemma egyptianSum_mono [AddMonoid G] {n : ℕ} {S T : Fin n → Set G}
    (hST : ∀ k, S k ⊆ T k) : egyptianSum S ⊆ egyptianSum T := by
  rintro g ⟨a, ha, rfl⟩
  exact ⟨a, fun k ↦ hST k (ha k), rfl⟩

/-- Countability of `egyptianSum` when each term set `T k` is countable. -/
lemma countable_egyptianSum [AddMonoid G] {n : ℕ} {T : Fin n → Set G}
    (hT : ∀ k, (T k).Countable) : (egyptianSum T).Countable := by
  have : ∀ k, Countable (T k) := fun k ↦ (hT k).to_subtype
  have hpi : Countable (∀ k : Fin n, T k) := inferInstance
  have himg : (egyptianSum T) ⊆
      Set.range (fun a : ∀ k : Fin n, T k ↦ (List.ofFn (fun k ↦ (a k : G))).sum) := by
    rintro g ⟨a, ha, rfl⟩
    exact ⟨fun k ↦ ⟨a k, ha k⟩, rfl⟩
  exact (Set.countable_range _).mono himg

/-- The zero-augmented `n`-term sum `E'_n = T'_0 + ⋯ + T'_{n-1}` where `T'_k = T_k ∪ {0}`. -/
def egyptianPrimeSum [AddMonoid G] {n : ℕ} (T : Fin n → Set G) : Set G :=
  egyptianSum (fun k ↦ zeroInsert (T k))

/-- Definitional equality for `egyptianPrimeSum`. -/
theorem egyptianPrimeSum_def [AddMonoid G] {n : ℕ} (T : Fin n → Set G) :
    egyptianPrimeSum T = egyptianSum (fun k ↦ zeroInsert (T k)) := by
  rfl

/-- Characterization of membership in `egyptianPrimeSum`. -/
@[simp]
lemma mem_egyptianPrimeSum_iff [AddMonoid G] {n : ℕ} {T : Fin n → Set G} {g : G} :
    g ∈ egyptianPrimeSum T ↔
      ∃ a : Fin n → G, (∀ k, a k ∈ zeroInsert (T k)) ∧ (List.ofFn a).sum = g := by
  rfl

/-- `E_n` is always a subset of `E'_n`. -/
lemma egyptianSum_subset_egyptianPrimeSum [AddMonoid G] {n : ℕ} (T : Fin n → Set G) :
    egyptianSum T ⊆ egyptianPrimeSum T :=
  egyptianSum_mono fun k ↦ subset_zeroInsert (T k)

/-- Countability of `E'_n` when each term set `T k` is countable. -/
lemma countable_egyptianPrimeSum [AddMonoid G] {n : ℕ} {T : Fin n → Set G}
    (hT : ∀ k, (T k).Countable) : (egyptianPrimeSum T).Countable :=
  countable_egyptianSum fun k ↦ (hT k).insert 0

/-- The set of `n`-term representations `⟨g_0, …, g_{n-1}⟩ ∈ T_0 × ⋯ × T_{n-1}` of `g`
satisfying `g_0 + ⋯ + g_{n-1} = g`. -/
def egyptianReps [AddMonoid G] {n : ℕ} (T : Fin n → Set G) (g : G) : Set (Fin n → G) :=
  {a : Fin n → G | (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g}

/-- Definitional equality for `egyptianReps`. -/
theorem egyptianReps_def [AddMonoid G] {n : ℕ} (T : Fin n → Set G) (g : G) :
    egyptianReps T g = {a : Fin n → G | (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g} := by
  rfl

/-- Characterization of membership in `egyptianReps`. -/
@[simp]
lemma mem_egyptianReps_iff [AddMonoid G] {n : ℕ} {T : Fin n → Set G} {g : G}
    {a : Fin n → G} :
    a ∈ egyptianReps T g ↔ (∀ k, a k ∈ T k) ∧ (List.ofFn a).sum = g := by
  rfl

/-- `g ∈ E_n` if and only if `g` admits at least one representation in `T_0 × ⋯ × T_{n-1}`. -/
lemma mem_egyptianSum_iff_nonempty_egyptianReps [AddMonoid G] {n : ℕ} {T : Fin n → Set G}
    {g : G} : g ∈ egyptianSum T ↔ (egyptianReps T g).Nonempty := by
  rfl

end ZeroInsertAndSums

section OrderTopologyCompatibility

variable (G : Type*)

/-- The strict positive cone `{g ∈ G | 0 < g}` of a preordered additive group. -/
def positiveCone [Zero G] [LT G] : Set G :=
  {g : G | (0 : G) < g}

/-- Definitional equality for `positiveCone`. -/
theorem positiveCone_def [Zero G] [LT G] :
    positiveCone G = {g : G | (0 : G) < g} := by
  rfl

/-- Characterization of membership in `positiveCone`. -/
@[simp]
lemma mem_positiveCone_iff [Zero G] [LT G] {g : G} :
    g ∈ positiveCone G ↔ (0 : G) < g := by
  rfl

/-- A partial order `≤` on `G` **respects the topology** if for every `g ∈ G`, the strict
lower ray `U_g = {x ∈ G | x < g}` is open. -/
def OrderRespectsTopology [TopologicalSpace G] [LT G] : Prop :=
  ∀ g : G, IsOpen {x : G | x < g}

/-- Definitional equality for `OrderRespectsTopology`. -/
theorem orderRespectsTopology_def [TopologicalSpace G] [LT G] :
    OrderRespectsTopology G = ∀ g : G, IsOpen {x : G | x < g} := by
  rfl

/-- Unfolding equivalence for `OrderRespectsTopology`. -/
theorem orderRespectsTopology_iff [TopologicalSpace G] [LT G] :
    OrderRespectsTopology G ↔ ∀ g : G, IsOpen {x : G | x < g} := by
  rfl

/-- A partial order `≤` on `G` **weakly respects the topology** if for every `h < g`, there is
an open neighborhood `u` of `h` containing no `x` with `g < x`. -/
def OrderWeaklyRespectsTopology [TopologicalSpace G] [LT G] : Prop :=
  ∀ ⦃h g : G⦄, h < g → ∃ u : Set G, IsOpen u ∧ h ∈ u ∧ ∀ x ∈ u, ¬ (g < x)

/-- Definitional equality for `OrderWeaklyRespectsTopology`. -/
theorem orderWeaklyRespectsTopology_def [TopologicalSpace G] [LT G] :
    OrderWeaklyRespectsTopology G =
      ∀ ⦃h g : G⦄, h < g → ∃ u : Set G, IsOpen u ∧ h ∈ u ∧ ∀ x ∈ u, ¬ (g < x) := by
  rfl

/-- Unfolding equivalence for `OrderWeaklyRespectsTopology`. -/
theorem orderWeaklyRespectsTopology_iff [TopologicalSpace G] [LT G] :
    OrderWeaklyRespectsTopology G ↔
      ∀ ⦃h g : G⦄, h < g → ∃ u : Set G, IsOpen u ∧ h ∈ u ∧ ∀ x ∈ u, ¬ (g < x) := by
  rfl

variable {G}

/-- If the order respects the topology, then it weakly respects the topology. -/
theorem OrderRespectsTopology.weaklyRespects [Preorder G] [TopologicalSpace G]
    (hord : OrderRespectsTopology G) : OrderWeaklyRespectsTopology G := by
  intro h g hhg
  refine ⟨{x : G | x < g}, hord g, hhg, fun x hx ↦ not_lt_of_gt hx⟩

/-- On a `T1` (in particular Hausdorff) linearly ordered space, weak order-topology
compatibility implies that every strict lower ray `{x | x < g}` is open. -/
theorem OrderWeaklyRespectsTopology.respects_of_linearOrder [LinearOrder G]
    [TopologicalSpace G] [T1Space G] (hw : OrderWeaklyRespectsTopology G) :
    OrderRespectsTopology G := by
  intro g
  rw [isOpen_iff_forall_mem_open]
  intro h hh
  obtain ⟨u, hu_open, hhu, hno⟩ := hw hh
  refine ⟨u \ {g}, fun x hx ↦ ?_, hu_open.sdiff isClosed_singleton, hhu, ne_of_lt hh⟩
  exact lt_of_le_of_ne (not_lt.mp (hno x hx.1)) hx.2

/-- On a `T1` (in particular Hausdorff) linearly ordered space, `OrderRespectsTopology` and
`OrderWeaklyRespectsTopology` coincide. -/
theorem orderRespectsTopology_iff_weaklyRespects_of_linearOrder [LinearOrder G]
    [TopologicalSpace G] [T1Space G] :
    OrderRespectsTopology G ↔ OrderWeaklyRespectsTopology G :=
  ⟨OrderRespectsTopology.weaklyRespects, OrderWeaklyRespectsTopology.respects_of_linearOrder⟩

end OrderTopologyCompatibility

end Papers.arxiv_2410_24165
