module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Distant digraph domination", arXiv:2409.05039v1, https://arxiv.org/abs/2409.05039v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05039.SplitPrelim

/-!
# Large `2`-Kernels, Breaks, and the Mixed Quasi-Kernel Conjecture

Complete, `sorry`-free, formalization (under standard Lean axioms) of Section 3
(`\label{sec:large}`) of Tung Nguyen,
Alex Scott, and Paul Seymour, *Distant digraph domination* (`arXiv:2409.05039`), building on
`Papers.«arxiv-2409.05039».SplitPrelim`, `PaperLib.Combinatorics.Digraph.Kernel`, and
`PaperLib.Combinatorics.Digraph.Tournament`:

1. **Breaks and vertex non-neighborhoods**:
   Partitions `(S, T)` of an oriented digraph into an induced acyclic subdigraph `D.induce S` and an
   induced tournament `D.induce T` (`Digraph.IsBreak`, `Digraph.AdmitsBreak`), isomorphism
   transport, inclusion of split digraphs (`Digraph.isBreak_of_isStableSet`,
   `Digraph.IsSplit.isBreak`, `Digraph.IsSplitDigraph.admitsBreak`), and vertex non-neighborhoods
   `Digraph.nonNeighborSet` with induced acyclicity and unique `1`-kernel on
   `D.induce (D.nonNeighborSet v)` for `v ∈ T`.
2. **Weighted and unweighted large `2`-kernels for digraphs admitting a break**:
   Full inductive proof on `2 * S.ncard + T.ncard` that every break `(S, T)` of a finite oriented
   digraph `D` and weight `f : V → ℕ` admits a `2`-kernel `K` capturing at least half the total
   weight in `D.closedOutImage K` (`((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ∑ᶠ v ∈ D.closedOutImage K, f v`),
   with `K ⊆ S` or `K = insert v ((↑) '' (D.induce (D.nonNeighborSet v)).acyclicKernel)` for some
   `v ∈ T`, together with the `AdmitsBreak`, `IsSplitDigraph`, unweighted `Nat.card`, and
   `S.ncard ≤ 2` corollaries.
3. **Mixed quasi-kernel conjecture, equivalence (under standard Lean axioms), and literal-statement
   counterexamples**:
   Standard Lean axioms disproofs of the literal unguarded formulation of `\label{mixedconj}` (both
   without
   sourcelessness on `⊥ : Digraph (Fin 1)` and with open `outImage` on `cycleFinThree`), the
   repaired `Digraph.MixedQuasiKernelConjecture` on sourceless loopless digraphs using
   `D.closedOutImage K`, and its equivalence (under standard Lean axioms) with
   `Digraph.SmallQuasiKernelConjecture` and
   implications to `Digraph.WeightedLargeQuasiKernelConjecture` and
   `Digraph.LargeClosedQuasiKernelConjecture`.
4. **Non-degenerate intended-domain witness beyond split digraphs**:
   Explicit sourceless `5`-vertex oriented digraph `Digraph.nonSplitBreakFinFive` admitting a break
   `(S, T)` where `S` is not stable (`¬ D.IsStableSet S`), `D.induce T` is a non-transitive
   `3`-cycle tournament, and `D` is not a split digraph (`¬ D.IsSplitDigraph`).

## Main declarations

- `Digraph.IsBreak`, `Digraph.Iso.isBreak_image_iff`, `Digraph.isBreak_of_isStableSet`,
  `Digraph.IsSplit.isBreak`, `Digraph.AdmitsBreak`, `Digraph.IsSplitDigraph.admitsBreak`,
  `Digraph.Iso.admitsBreak_iff`
- `Digraph.nonNeighborSet`, `Digraph.IsBreak.nonNeighborSet_subset_left`,
  `Digraph.IsBreak.isAcyclic_induce_nonNeighborSet`,
  `Digraph.IsBreak.isStepKernel_one_acyclicKernel_nonNeighborSet`
- `Digraph.IsBreak.exists_special_isStepKernel_two_half_le_weight`,
  `Digraph.IsBreak.exists_isStepKernel_two_half_le_weight_existsUnique`,
  `Digraph.AdmitsBreak.exists_isStepKernel_two_half_le_weight`,
  `Digraph.AdmitsBreak.exists_isStepKernel_two_half_le_ncard_closedOutImage`,
  `Digraph.IsSplitDigraph.exists_isStepKernel_two_half_le_weight`,
  `Digraph.IsSplitDigraph.exists_isStepKernel_two_half_le_ncard_closedOutImage`,
  `Digraph.exists_isStepKernel_two_half_le_weight_of_ncard_le_two`
- `Digraph.erratum_mixedconj_source_counterexample`,
  `Digraph.erratum_mixedconj_open_outImage_counterexample`,
  `Digraph.MixedQuasiKernelConjecture`,
  `Digraph.mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture`,
  `Digraph.MixedQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`,
  `Digraph.MixedQuasiKernelConjecture.largeClosedQuasiKernelConjecture`
- `Digraph.nonSplitBreakFinFive`, `Digraph.isBreak_nonSplitBreakFinFive`,
  `Digraph.exists_fin_five_isBreak_not_isStableSet_not_isTrans`

## Source correspondence

`main.tex` (`\label{sec:large}`, lines 137–144 and 706–810):
- Conjectures `\label{largeconj}` (lines 138–141) and `\label{largeweightconj}` (lines 720–722),
  Spiro's out-leaf blowup reductions `\label{smallconj}` → `\label{largeweightconj}` →
  `\label{largeconj}` (lines 709–722), and the von Neumann–Morgenstern theorem `\label{neumann}`
  (lines 732–734): already formalized in `PaperLib.Combinatorics.Digraph.Kernel` as
  `Digraph.LargeClosedQuasiKernelConjecture`, `Digraph.WeightedLargeQuasiKernelConjecture`,
  `Digraph.SmallQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`,
  `Digraph.SmallQuasiKernelConjecture.largeClosedQuasiKernelConjecture`, and
  `Digraph.IsAcyclic.existsUnique_isStepKernel_one` (`Digraph.acyclicKernel`).
- Breaks and non-neighborhoods (lines 724–725, 735–736): `Digraph.IsBreak`, `Digraph.AdmitsBreak`,
  `Digraph.isBreak_of_isStableSet`, `Digraph.nonNeighborSet`,
  `Digraph.IsBreak.nonNeighborSet_subset_left`, `Digraph.IsBreak.isAcyclic_induce_nonNeighborSet`.
- Theorem `\label{betterlargethm}` (lines 737–794):
  `Digraph.IsBreak.exists_special_isStepKernel_two_half_le_weight`,
  `Digraph.IsBreak.exists_isStepKernel_two_half_le_weight_existsUnique`.
- Theorem `\label{largethm}` (lines 726–729) and unweighted / small-`S` corollaries (lines 142–143,
  796–798): `Digraph.AdmitsBreak.exists_isStepKernel_two_half_le_weight`,
  `Digraph.AdmitsBreak.exists_isStepKernel_two_half_le_ncard_closedOutImage`,
  `Digraph.IsOriented.isAcyclic_induce_of_ncard_le_two`, `Digraph.isBreak_of_ncard_le_two`,
  `Digraph.exists_isStepKernel_two_half_le_weight_of_ncard_le_two`.
- Conjecture `\label{mixedconj}` and reductions (lines 801–808):
  `Digraph.MixedQuasiKernelConjecture`, `Digraph.mixedQuasiKernelConjecture_iff_finite`,
  `Digraph.mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture`,
  `Digraph.MixedQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`,
  `Digraph.MixedQuasiKernelConjecture.largeClosedQuasiKernelConjecture`, together with
  `Digraph.erratum_mixedconj_source_counterexample` and
  `Digraph.erratum_mixedconj_open_outImage_counterexample`.
-/

@[expose] public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2409_05039

/-! ### 1. Breaks and vertex non-neighborhoods -/

section BreaksAndNonNeighborhoods
variable {V W : Type*}

/-- A pair `(S, T)` of vertex sets is a break of a digraph `D` if `D` is oriented, `(S, T)`
partitions `Set.univ`, `D.induce S` is acyclic, and `D.induce T` is a tournament. -/
def IsBreak (D : Digraph V) (S T : Set V) : Prop :=
  D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧
    (D.induce S).IsAcyclic ∧ (D.induce T).IsTournament

lemma isBreak_def (D : Digraph V) (S T : Set V) :
    IsBreak D S T =
      (D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧
        (D.induce S).IsAcyclic ∧ (D.induce T).IsTournament) := rfl

@[grind =] theorem isBreak_iff {D : Digraph V} {S T : Set V} :
    IsBreak D S T ↔
      D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧
        (D.induce S).IsAcyclic ∧ (D.induce T).IsTournament := .rfl

/-- Every digraph admitting a break `(S, T)` is oriented. -/
theorem IsBreak.isOriented {D : Digraph V} {S T : Set V} (h : IsBreak D S T) : D.IsOriented := h.1

/-- Every digraph admitting a break `(S, T)` is loopless. -/
theorem IsBreak.isLoopless {D : Digraph V} {S T : Set V} (h : IsBreak D S T) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- The parts `S` and `T` of a break cover `Set.univ`. -/
theorem IsBreak.union_eq_univ {D : Digraph V} {S T : Set V} (h : IsBreak D S T) :
    S ∪ T = Set.univ := h.2.1

/-- The parts `S` and `T` of a break are disjoint. -/
theorem IsBreak.disjoint {D : Digraph V} {S T : Set V} (h : IsBreak D S T) : Disjoint S T :=
  h.2.2.1

/-- The subdigraph induced on the left part `S` of a break is acyclic. -/
theorem IsBreak.isAcyclic_induce {D : Digraph V} {S T : Set V} (h : IsBreak D S T) :
    (D.induce S).IsAcyclic := h.2.2.2.1

/-- The subdigraph induced on the right part `T` of a break is a tournament. -/
theorem IsBreak.isTournament_induce {D : Digraph V} {S T : Set V} (h : IsBreak D S T) :
    (D.induce T).IsTournament := h.2.2.2.2

/-- Every vertex belongs to `S` or `T` in a break `(S, T)`. -/
theorem IsBreak.mem_or_mem {D : Digraph V} {S T : Set V} (h : IsBreak D S T) (v : V) :
    v ∈ S ∨ v ∈ T :=
  Set.mem_union _ _ _ |>.mp (h.union_eq_univ ▸ Set.mem_univ v)

/-- Digraph isomorphisms preserve and reflect breaks under set image. -/
theorem Iso.isBreak_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S T : Set V} :
    IsBreak E (φ '' S) (φ '' T) ↔ IsBreak D S T := by
  rw [isBreak_iff, isBreak_iff, ← φ.isOriented_iff, ← Set.image_union,
    Set.disjoint_image_iff φ.injective, ← (φ.induce (T := φ '' S) rfl).isAcyclic_iff,
    ← (φ.induce (T := φ '' T) rfl).isTournament_iff]
  refine and_congr_right' (and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · ext v
    simp only [Set.mem_univ, iff_true]
    obtain ⟨u, hu, hfu⟩ := h ▸ Set.mem_univ (φ v)
    exact φ.injective hfu ▸ hu
  · rw [h, Set.image_univ_of_surjective φ.surjective]

/-- Every partition `(S, T)` of an oriented digraph `D` into a stable set `S` and an induced
tournament `D.induce T` (i.e., a split digraph partition) is a break of `D`. -/
theorem isBreak_of_isStableSet {D : Digraph V} {S T : Set V} (hD : D.IsOriented)
    (hU : S ∪ T = Set.univ) (hd : Disjoint S T) (hS : D.IsStableSet S)
    (hT : (D.induce T).IsTournament) : IsBreak D S T := by
  refine ⟨hD, hU, hd, ?_, hT⟩
  rw [isAcyclic_iff]
  intro v hvv
  obtain ⟨u, hadj, -⟩ := TransGen.head'_iff.mp hvv
  exact hS.not_adj v.2 u.2 (induce_adj.mp hadj)

/-- Every split `(S, T)` of a digraph `D` is a break of `D`. -/
theorem IsSplit.isBreak {D : Digraph V} {S T : Set V} (h : IsSplit D S T) : IsBreak D S T :=
  isBreak_of_isStableSet h.isOriented h.union_eq_univ h.disjoint h.isStableSet h.isTournament_induce

/-- A digraph `D` admits a break if there exist sets `S` and `T` forming a break of `D`. -/
def AdmitsBreak (D : Digraph V) : Prop := ∃ S T : Set V, IsBreak D S T

lemma admitsBreak_def (D : Digraph V) : AdmitsBreak D = ∃ S T : Set V, IsBreak D S T := rfl

@[grind =] theorem admitsBreak_iff {D : Digraph V} :
    AdmitsBreak D ↔ ∃ S T : Set V, IsBreak D S T := .rfl

/-- Packaging a concrete break `(S, T)` into `AdmitsBreak`. -/
theorem IsBreak.admitsBreak {D : Digraph V} {S T : Set V} (h : IsBreak D S T) : AdmitsBreak D :=
  ⟨S, T, h⟩

/-- Every split digraph admits a break. -/
theorem IsSplitDigraph.admitsBreak {D : Digraph V} (h : IsSplitDigraph D) : AdmitsBreak D :=
  let ⟨S, T, hST⟩ := h; ⟨S, T, hST.isBreak⟩

/-- Every digraph admitting a break is oriented. -/
theorem AdmitsBreak.isOriented {D : Digraph V} (h : AdmitsBreak D) : D.IsOriented :=
  let ⟨_, _, hST⟩ := h; hST.isOriented

/-- Every digraph admitting a break is loopless. -/
theorem AdmitsBreak.isLoopless {D : Digraph V} (h : AdmitsBreak D) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- Digraph isomorphisms preserve and reflect `AdmitsBreak`. -/
theorem Iso.admitsBreak_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    AdmitsBreak D ↔ AdmitsBreak E :=
  ⟨fun ⟨S, T, hST⟩ ↦ ⟨φ '' S, φ '' T, (Iso.isBreak_image_iff φ).mpr hST⟩,
    fun ⟨S, T, hST⟩ ↦ ⟨φ.symm '' S, φ.symm '' T, (Iso.isBreak_image_iff φ.symm).mpr hST⟩⟩

/-- The non-neighborhood `{u : V | u ≠ v ∧ ¬ D.Adj v u ∧ ¬ D.Adj u v}` of a vertex `v` in `D`,
consisting of all vertices distinct from and nonadjacent with `v` in both directions. -/
def nonNeighborSet (D : Digraph V) (v : V) : Set V :=
  {u : V | u ≠ v ∧ ¬ D.Adj v u ∧ ¬ D.Adj u v}

lemma nonNeighborSet_def (D : Digraph V) (v : V) :
    nonNeighborSet D v = {u : V | u ≠ v ∧ ¬ D.Adj v u ∧ ¬ D.Adj u v} := rfl

@[simp, grind =] theorem mem_nonNeighborSet_iff {D : Digraph V} {v u : V} :
    u ∈ nonNeighborSet D v ↔ u ≠ v ∧ ¬ D.Adj v u ∧ ¬ D.Adj u v := .rfl

/-- No vertex belongs to its own non-neighborhood. -/
theorem notMem_nonNeighborSet_self (D : Digraph V) (v : V) :
    v ∉ nonNeighborSet D v := fun h ↦ h.1 rfl

/-- For any break `(S, T)` of `D` and any `v ∈ T`, `nonNeighborSet D v` is contained in `S`. -/
theorem IsBreak.nonNeighborSet_subset_left {D : Digraph V} {S T : Set V} (hST : IsBreak D S T)
    {v : V} (hv : v ∈ T) : nonNeighborSet D v ⊆ S := by
  intro u ⟨hne, hnvu, hnuv⟩
  refine (hST.mem_or_mem u).resolve_right fun huT ↦ ?_
  have hsub_ne : (⟨u, huT⟩ : T) ≠ ⟨v, hv⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
  rcases hST.isTournament_induce.adj_or_adj hsub_ne with huv | hvu
  exacts [hnuv (induce_adj.mp huv), hnvu (induce_adj.mp hvu)]

/-- For any break `(S, T)` of `D` and any `v ∈ T`, the subdigraph induced on `nonNeighborSet D v`
is acyclic. -/
theorem IsBreak.isAcyclic_induce_nonNeighborSet {D : Digraph V} {S T : Set V}
    (hST : IsBreak D S T) {v : V} (hv : v ∈ T) : (D.induce (nonNeighborSet D v)).IsAcyclic := by
  have hsub := hST.nonNeighborSet_subset_left hv
  let ι : (D.induce (nonNeighborSet D v)).Hom (D.induce S) :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun {a b} hadj ↦
      (induce_adj (D := D) (S := S)).mpr ((induce_adj (D := D) (S := nonNeighborSet D v)).mp hadj)⟩
  exact Hom.isAcyclic_of_codomain ι hST.isAcyclic_induce

/-- For any break `(S, T)` on a finite vertex type and any `v ∈ T`,
`(D.induce (nonNeighborSet D v)).acyclicKernel` is a `1`-kernel of
`D.induce (nonNeighborSet D v)`. -/
theorem IsBreak.isStepKernel_one_acyclicKernel_nonNeighborSet [Finite V] {D : Digraph V}
    {S T : Set V} (hST : IsBreak D S T) {v : V} (hv : v ∈ T) :
    (D.induce (nonNeighborSet D v)).IsStepKernel 1
      (D.induce (nonNeighborSet D v)).acyclicKernel :=
  (hST.isAcyclic_induce_nonNeighborSet hv).isStepKernel_one_acyclicKernel

/-- For any break `(S, T)` on a finite vertex type and any `v ∈ T`,
`(D.induce (nonNeighborSet D v)).acyclicKernel` is the unique `1`-kernel of
`D.induce (nonNeighborSet D v)`. -/
theorem IsBreak.isStepKernel_one_nonNeighborSet_iff [Finite V] {D : Digraph V} {S T : Set V}
    (hST : IsBreak D S T) {v : V} (hv : v ∈ T) {A : Set (nonNeighborSet D v)} :
    (D.induce (nonNeighborSet D v)).IsStepKernel 1 A ↔
      A = (D.induce (nonNeighborSet D v)).acyclicKernel :=
  (hST.isAcyclic_induce_nonNeighborSet hv).isStepKernel_one_iff_eq_acyclicKernel

end BreaksAndNonNeighborhoods

/-! ### 2. Large `2`-kernels in digraphs admitting a break -/

section LargeKernelsAndBreaks
universe u
variable {V : Type u}

/-- Candidate `2`-kernel `{v} ∪ A(M(v))` associated to a vertex `v` in `D`. -/
private noncomputable def specialCand [Finite V] (D : Digraph V) (v : V) : Set V :=
  insert v ((↑) '' (D.induce (nonNeighborSet D v)).acyclicKernel)

/-- Whether `K` has the special form relative to `(D, S, T)`: either `K ⊆ S`, or `K` equals
`insert v ((↑) '' (D.induce (D.nonNeighborSet v)).acyclicKernel)` for some `v ∈ T`. -/
private def IsSpecialFor [Finite V] (D : Digraph V) (S T K : Set V) : Prop :=
  K ⊆ S ∨ ∃ v ∈ T, K = specialCand D v

/-- Digraph isomorphisms transport `Digraph.acyclicKernel` on finite acyclic digraphs. -/
private lemma iso_image_acyclicKernel {A B : Type*} [Finite A] [Finite B]
    {E₁ : Digraph A} {E₂ : Digraph B} (φ : E₁.Iso E₂) (hE₁ : E₁.IsAcyclic) :
    φ '' E₁.acyclicKernel = E₂.acyclicKernel :=
  (φ.isAcyclic_iff.mp hE₁).eq_acyclicKernel_of_isStepKernel_one
    (φ.isStepKernel_image_iff.mpr hE₁.isStepKernel_one_acyclicKernel)

/-- For any break `(S, T)` and `v ∈ T`, `specialCand D v` is stable and `1`-step covers
`{v} ∪ D.outNeighborSet v ∪ D.nonNeighborSet v`. -/
private lemma isStableSet_specialCand [Finite V] {D : Digraph V} {S T : Set V}
    (hST : IsBreak D S T) {v : V} (hv : v ∈ T) :
    D.IsStableSet (specialCand D v) ∧
      D.StepCovers 1 ((↑) '' (D.induce (nonNeighborSet D v)).acyclicKernel)
        (nonNeighborSet D v) := by
  obtain ⟨hstA, hcovA⟩ := (hST.isStepKernel_one_acyclicKernel_nonNeighborSet hv).image_val_of_induce
  refine ⟨?_, hcovA⟩
  rw [isStableSet_iff]
  rintro a (rfl | ⟨x, hx, rfl⟩) b (rfl | ⟨y, hy, rfl⟩) hab
  exacts [hST.isLoopless.not_adj_self _ hab, y.2.2.1 hab, x.2.2.2 hab,
    hstA.not_adj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hab]

/-- If `specialCand D v` fails to be a `2`-kernel of `D` for `v ∈ T`, there exists `w ≠ v` such
that `D.Adj w v` and `D.inNeighborSet w ⊆ D.inNeighborSet v`. -/
private lemma exists_inNeighborSet_subset_of_not_isStepKernel_specialCand [Finite V]
    {D : Digraph V} {S T : Set V} (hST : IsBreak D S T) {v : V} (hv : v ∈ T)
    (hnot : ¬ D.IsStepKernel 2 (specialCand D v)) :
    ∃ w : V, w ≠ v ∧ D.Adj w v ∧ ∀ s : V, D.Adj s w → D.Adj s v := by
  obtain ⟨hst, hcovM⟩ := isStableSet_specialCand hST hv
  have hncov : ¬ D.StepCovers 2 (specialCand D v) Set.univ := fun hcov ↦ hnot ⟨hst, hcov⟩
  rw [stepCovers_two_iff] at hncov
  push Not at hncov
  obtain ⟨w, -, hw0, hw1, hw2⟩ := hncov
  have hw_ne : w ≠ v := fun heq ↦ hw0 (heq ▸ .inl rfl)
  have hnvw : ¬ D.Adj v w := fun hvw ↦ hw1 v (.inl rfl) hvw
  have hw_notM : w ∉ nonNeighborSet D v := fun hwM ↦ by
    rcases stepCovers_one_iff.mp hcovM hwM with hwA | ⟨x, hxA, hxw⟩
    exacts [hw0 (.inr hwA), hw1 x (.inr hxA) hxw]
  have hwv : D.Adj w v := by
    by_contra hn
    exact hw_notM ⟨hw_ne, hnvw, hn⟩
  refine ⟨w, hw_ne, hwv, fun s hsw ↦ ?_⟩
  by_contra hnsv
  have hsv_ne : s ≠ v := fun heq ↦ hnvw (heq ▸ hsw)
  have hnvs : ¬ D.Adj v s := fun hvs ↦ hw2 v (.inl rfl) s hvs hsw
  rcases stepCovers_one_iff.mp hcovM ⟨hsv_ne, hnvs, hnsv⟩ with hsA | ⟨x, hxA, hxs⟩
  exacts [hw1 s (.inr hsA) hsw, hw2 x (.inr hxA) s hxs hsw]

/-- Step (1) of the break induction: if `specialCand D v` is not a `2`-kernel for some `v ∈ T`,
deleting `v` and shifting its weight `f v` onto the dominated vertex `w` yields a break of smaller
measure whose special weighted `2`-kernel lifts back to `D`. -/
private lemma step_one_delete_vertex [Finite V] {D : Digraph V} {S T : Set V}
    (hST : IsBreak D S T) {v : V} (hv : v ∈ T)
    (hnot : ¬ D.IsStepKernel 2 (specialCand D v))
    (ih : ∀ {W : Type u} [Finite W] {E : Digraph W} {S' T' : Set W},
      2 * S'.ncard + T'.ncard < 2 * S.ncard + T.ncard → IsBreak E S' T' → ∀ g : W → ℕ,
        ∃ K : Set W, E.IsStepKernel 2 K ∧
          ((∑ᶠ x, g x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ E.closedOutImage K, g x : ℕ) : ℝ) ∧
          IsSpecialFor E S' T' K)
    (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ x, f x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ D.closedOutImage K, f x : ℕ) : ℝ) ∧
      IsSpecialFor D S T K := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨w, hw_ne, hwv, hin_sub⟩ :=
    exists_inNeighborSet_subset_of_not_isStepKernel_specialCand hST hv hnot
  let U := {x : V | x ≠ v}
  let D' := D.induce U
  let S' : Set U := Subtype.val ⁻¹' S
  let T' : Set U := Subtype.val ⁻¹' T
  have hv_notS : v ∉ S := Set.disjoint_right.mp hST.disjoint hv
  have hS'_img : (Subtype.val '' S' : Set V) = S := by
    ext x; refine ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hxS ↦ ?_⟩
    exact ⟨⟨x, fun hxv ↦ hv_notS (hxv ▸ hxS)⟩, hxS, rfl⟩
  have hT'_img : (Subtype.val '' T' : Set V) = T \ {v} := by
    ext x; refine ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩, fun ⟨hxT, hxv⟩ ↦ ⟨⟨x, hxv⟩, hxT, rfl⟩⟩
  have hS'_ncard : S'.ncard = S.ncard := by
    rw [← hS'_img, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hT'_lt : T'.ncard < T.ncard := by
    rw [← Set.ncard_image_of_injective T' Subtype.val_injective, hT'_img]
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hv) (Set.toFinite T)
  have hBr' : IsBreak D' S' T' := by
    refine ⟨hST.isOriented.induce U, ?_, ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, S', T']
      exact hST.mem_or_mem x.1
    · exact Set.disjoint_left.mpr fun x hxS hxT ↦ Set.disjoint_left.mp hST.disjoint hxS hxT
    · let ιS : (D'.induce S').Hom (D.induce S) :=
        ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun {a b} hadj ↦
          (induce_adj (D := D) (S := S)).mpr ((induce_adj (D := D) (S := U)).mp
            ((induce_adj (D := D') (S := S')).mp hadj))⟩
      exact Hom.isAcyclic_of_codomain ιS hST.isAcyclic_induce
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨(hST.isLoopless.induce U).induce T', fun a b hne ↦ ?_⟩
      have hab_ne : (⟨a.1.1, a.2⟩ : T) ≠ ⟨b.1.1, b.2⟩ := fun h ↦
        hne (Subtype.ext (Subtype.ext (congrArg (fun p : T ↦ p.1) h)))
      simp only [D', induce_adj]
      simpa only [induce_adj] using hST.isTournament_induce.adj_iff_not_adj hab_ne
  let w' : U := ⟨w, hw_ne⟩
  let f' : U → ℕ := fun x ↦ if x = w' then f w + f v else f x.1
  obtain ⟨K', hK', hwK', hsp'⟩ := ih (by omega) hBr' f'
  let K : Set V := Subtype.val '' K'
  have hK_ker : D.IsStepKernel 2 K := by
    obtain ⟨hstK, hcovU⟩ := hK'.image_val_of_induce
    refine ⟨hstK, stepCovers_two_iff.mpr fun z _ ↦ ?_⟩
    by_cases hzv : z = v
    · subst hzv
      rcases (stepCovers_two_iff.mp hK'.stepCovers) w' (Set.mem_univ _) with
        hwK | ⟨a, ha, haw⟩ | ⟨a, ha, b, hab, hbw⟩
      · exact .inr (.inl ⟨w, ⟨w', hwK, rfl⟩, hwv⟩)
      · exact .inr (.inl ⟨a.1, ⟨a, ha, rfl⟩, hin_sub a.1 (induce_adj.mp haw)⟩)
      · exact .inr (.inr ⟨a.1, ⟨a, ha, rfl⟩, b.1, induce_adj.mp hab,
          hin_sub b.1 (induce_adj.mp hbw)⟩)
    · exact (stepCovers_two_iff.mp hcovU) z hzv
  have hsp : IsSpecialFor D S T K := by
    rcases hsp' with hsubS' | ⟨u', hu'T, rfl⟩
    · exact .inl ((Set.image_mono hsubS').trans hS'_img.le)
    · refine .inr ⟨u'.1, hu'T, ?_⟩
      have huv_adj : D.Adj u'.1 v ∨ D.Adj v u'.1 := by
        have hne_uv : (⟨u'.1, hu'T⟩ : T) ≠ ⟨v, hv⟩ := fun h ↦ u'.2 (congrArg Subtype.val h)
        rcases hST.isTournament_induce.adj_or_adj hne_uv with h1 | h2
        exacts [.inl (induce_adj.mp h1), .inr (induce_adj.mp h2)]
      have hv_notMu : v ∉ nonNeighborSet D u'.1 := fun h ↦
        huv_adj.elim h.2.1 h.2.2
      let ψ : (D'.induce (nonNeighborSet D' u')).Iso (D.induce (nonNeighborSet D u'.1)) :=
        { toFun := fun a ↦ ⟨a.1.1, a.2.1 ∘ Subtype.ext,
            fun h ↦ a.2.2.1 ((induce_adj (D := D) (S := U)).mpr h),
            fun h ↦ a.2.2.2 ((induce_adj (D := D) (S := U)).mpr h)⟩
          invFun := fun b ↦ ⟨⟨b.1, fun hbv ↦ hv_notMu (hbv ▸ b.2)⟩,
            Subtype.ext_iff.not.mpr b.2.1,
            fun hadj ↦ b.2.2.1 ((induce_adj (D := D) (S := U)).mp hadj),
            fun hadj ↦ b.2.2.2 ((induce_adj (D := D) (S := U)).mp hadj)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro a b; simp only [D', induce_adj]; rfl }
      have hA_eq := iso_image_acyclicKernel ψ (hBr'.isAcyclic_induce_nonNeighborSet hu'T)
      change Subtype.val '' insert u'
          (Subtype.val '' (D'.induce (nonNeighborSet D' u')).acyclicKernel) =
        insert u'.1 (Subtype.val '' (D.induce (nonNeighborSet D u'.1)).acyclicKernel)
      rw [Set.image_insert_eq]
      congr 1
      ext z
      simp only [Set.mem_image, ← hA_eq]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨ψ a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
  have htot : (∑ᶠ x : U, f' x) = ∑ᶠ z : V, f z := by
    have h1 : (∑ᶠ x : U, f' x) = ∑ x : U, f' x := finsum_eq_sum_of_fintype _
    have h2 : (∑ᶠ z : V, f z) = ∑ z : V, f z := finsum_eq_sum_of_fintype _
    rw [h1, h2]
    have hsumU : ∑ x : U, f' x = (∑ x : U, f x.1) + f v := by
      rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ w'),
        ← Finset.add_sum_erase Finset.univ (fun x : U ↦ f x.1) (Finset.mem_univ w')]
      have hcongr : ∑ x ∈ Finset.univ.erase w', f' x = ∑ x ∈ Finset.univ.erase w', f x.1 :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦
          ((Finset.mem_erase.mp hx).1 heq).elim
      have hfw : f' w' = f w + f v := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hfw1 : (w' : U).1 = w := rfl
      rw [hcongr, hfw, hfw1]; omega
    have hsumV : ∑ z : V, f z = f v + ∑ z ∈ Finset.univ.erase v, f z :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)).symm
    have hbij : ∑ x : U, f x.1 = ∑ z ∈ Finset.univ.erase v, f z :=
      Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    omega
  have hcov_le : (∑ᶠ x ∈ D'.closedOutImage K', f' x) ≤ ∑ᶠ z ∈ D.closedOutImage K, f z := by
    let C' := D'.closedOutImage K'
    have hsub_C : Subtype.val '' C' ⊆ D.closedOutImage K := by
      rintro _ ⟨x, hx | ⟨u, hu, hux⟩, rfl⟩
      exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨u.1, ⟨u, hu, rfl⟩, induce_adj.mp hux⟩]
    by_cases hwC' : w' ∈ C'
    · have hvC : v ∈ D.closedOutImage K := by
        rcases hwC' with hwK' | ⟨u, huK', huw⟩
        · exact .inr ⟨w, ⟨w', hwK', rfl⟩, hwv⟩
        · exact .inr ⟨u.1, ⟨u, huK', rfl⟩, hin_sub u.1 (induce_adj.mp huw)⟩
      have hv_not_img : v ∉ Subtype.val '' C' := by rintro ⟨x, -, hxv⟩; exact x.2 hxv
      have hins_sub : insert v (Subtype.val '' C') ⊆ D.closedOutImage K :=
        Set.insert_subset hvC hsub_C
      have hsplitC' : (∑ᶠ x ∈ C', f' x) = (∑ᶠ x ∈ C', f x.1) + f v := by
        have hfinC' := Set.toFinite C'
        rw [finsum_mem_eq_finite_toFinset_sum _ hfinC',
          finsum_mem_eq_finite_toFinset_sum _ hfinC']
        have hw_mem : w' ∈ hfinC'.toFinset := hfinC'.mem_toFinset.mpr hwC'
        rw [← Finset.add_sum_erase _ f' hw_mem,
          ← Finset.add_sum_erase _ (fun x : U ↦ f x.1) hw_mem]
        have hc : ∑ x ∈ hfinC'.toFinset.erase w', f' x =
            ∑ x ∈ hfinC'.toFinset.erase w', f x.1 :=
          Finset.sum_congr rfl fun x hx ↦
            ite_eq_right_iff.mpr fun heq ↦ ((Finset.mem_erase.mp hx).1 heq).elim
        have hfw : f' w' = f w + f v := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        have hfw1 : (w' : U).1 = w := rfl
        rw [hc, hfw, hfw1]; omega
      have himg_sum : (∑ᶠ z ∈ insert v (Subtype.val '' C'), f z) =
          f v + ∑ᶠ x ∈ C', f x.1 := by
        rw [finsum_mem_insert _ hv_not_img (Set.toFinite _),
          finsum_mem_image Subtype.val_injective.injOn]
      have hsdiff := finsum_mem_add_sdiff (f := f) hins_sub (Set.toFinite _)
      rw [hsplitC']
      omega
    · have heq_f' : (∑ᶠ x ∈ C', f' x) = ∑ᶠ x ∈ C', f x.1 :=
        finsum_mem_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun hxw ↦ (hwC' (hxw ▸ hx)).elim
      rw [heq_f', ← finsum_mem_image Subtype.val_injective.injOn]
      have hsdiff := finsum_mem_add_sdiff (f := f) hsub_C (Set.toFinite _)
      omega
  have hw_real : ((∑ᶠ z : V, f z : ℕ) : ℝ) / 2 ≤ ((∑ᶠ z ∈ D.closedOutImage K, f z : ℕ) : ℝ) := by
    rw [← htot]
    exact hwK'.trans (Nat.cast_le.mpr hcov_le)
  exact ⟨K, hK_ker, hw_real, hsp⟩

/-- Tournament weight-averaging lemma: in any finite nonempty tournament `D`, for every weight
`f : V → ℕ` there exists a vertex `v : V` whose closed out-neighborhood captures at least half the
total weight. -/
private lemma exists_half_le_weight_closedOutNeighborhood_of_isTournament [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament) (f : V → ℕ) :
    ∃ v : V, ((∑ᶠ u, f u : ℕ) : ℝ) / 2 ≤ ((∑ᶠ u ∈ D.closedOutNeighborhood v, f u : ℕ) : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let W : V → ℕ := fun v ↦ ∑ u ∈ Finset.univ.filter (· ∈ D.closedOutNeighborhood v), f u
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have hW_eq : ∀ v : V, (∑ᶠ u ∈ D.closedOutNeighborhood v, f u) = W v := fun v ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp
  have htot_eq : (∑ᶠ u : V, f u) = ∑ u : V, f u := finsum_eq_sum_of_fintype _
  have hpair : ∀ v u : V, f v * f u ≤
      (if u ∈ D.closedOutNeighborhood v then f v * f u else 0) +
      (if v ∈ D.closedOutNeighborhood u then f v * f u else 0) := fun v u ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rcases hD.adj_or_adj huv with h1 | h2
      · have hmem : v ∈ D.closedOutNeighborhood u := .inr h1
        simp only [hmem, ↓reduceIte]; omega
      · have hmem : u ∈ D.closedOutNeighborhood v := .inr h2
        simp only [hmem, ↓reduceIte]; omega
  have hquad : (∑ v : V, f v) * (∑ u : V, f u) ≤ 2 * ∑ v : V, f v * W v := by
    have h1 : (∑ v : V, f v) * (∑ u : V, f u) = ∑ v : V, ∑ u : V, f v * f u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    have h2 : ∑ v : V, ∑ u : V, f v * f u ≤
        (∑ v : V, ∑ u : V, if u ∈ D.closedOutNeighborhood v then f v * f u else 0) +
        (∑ v : V, ∑ u : V, if v ∈ D.closedOutNeighborhood u then f v * f u else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ ↦ hpair v u
    have hleft : (∑ v : V, ∑ u : V, if u ∈ D.closedOutNeighborhood v then f v * f u else 0) =
        ∑ v : V, f v * W v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [W, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    have hright : (∑ v : V, ∑ u : V, if v ∈ D.closedOutNeighborhood u then f v * f u else 0) =
        ∑ u : V, f u * W u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [W, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x ∈ D.closedOutNeighborhood u <;> simp [hx, mul_comm]
    rw [h1]
    have := h2
    rw [hleft, hright, ← two_mul] at this
    exact this
  have hmax_sum : ∑ v : V, f v * W v ≤ (∑ v : V, f v) * W v₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left (f v) (hv₀ v (Finset.mem_univ v))
  have hfinal_nat : ∑ u : V, f u ≤ 2 * W v₀ := by
    by_cases hzero : ∑ u : V, f u = 0
    · omega
    · have hpos : 0 < ∑ u : V, f u := Nat.pos_of_ne_zero hzero
      have hmul : (∑ u : V, f u) * (∑ u : V, f u) ≤ (∑ u : V, f u) * (2 * W v₀) := by
        calc
          (∑ u : V, f u) * (∑ u : V, f u) ≤ 2 * ∑ v : V, f v * W v := hquad
          _ ≤ 2 * ((∑ v : V, f v) * W v₀) := Nat.mul_le_mul_left 2 hmax_sum
          _ = (∑ u : V, f u) * (2 * W v₀) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
  refine ⟨v₀, ?_⟩
  rw [htot_eq, hW_eq v₀]
  have hcast : ((∑ u : V, f u : ℕ) : ℝ) ≤ 2 * (W v₀ : ℝ) := by exact_mod_cast hfinal_nat
  linarith

/-- Step (2) and inductive step for `S.Nonempty`: given a sink `s` of `D.induce S` and assuming
`specialCand D v` is already a `2`-kernel of `D` for every `v ∈ T`, adding all missing arcs
`t → s` (`t ∈ T` nonadjacent with `s`) yields an oriented superdigraph `D'` in which
`(S \ {s}, insert s T)` is a break of smaller measure, and any special `2`-kernel of `D'` yields a
special `2`-kernel of `D` of at least the same closed out-image weight. -/
private lemma step_two_move_sink [Finite V] {D : Digraph V} {S T : Set V}
    (hST : IsBreak D S T) (hH1 : ∀ v ∈ T, D.IsStepKernel 2 (specialCand D v))
    {s : V} (hsS : s ∈ S) (hs_sink : ∀ u ∈ S, ¬ D.Adj s u)
    (ih : ∀ {W : Type u} [Finite W] {E : Digraph W} {S' T' : Set W},
      2 * S'.ncard + T'.ncard < 2 * S.ncard + T.ncard → IsBreak E S' T' → ∀ g : W → ℕ,
        ∃ K : Set W, E.IsStepKernel 2 K ∧
          ((∑ᶠ x, g x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ E.closedOutImage K, g x : ℕ) : ℝ) ∧
          IsSpecialFor E S' T' K)
    (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ x, f x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ D.closedOutImage K, f x : ℕ) : ℝ) ∧
      IsSpecialFor D S T K := by
  have hs_notT : s ∉ T := Set.disjoint_left.mp hST.disjoint hsS
  let D' : Digraph V :=
    ⟨fun x y ↦ D.Adj x y ∨ (x ∈ T ∧ ¬ D.Adj s x ∧ ¬ D.Adj x s ∧ y = s)⟩
  have hle : D ≤ D' := fun _ _ h ↦ .inl h
  have hD'_or : D'.IsOriented := by
    rw [isOriented_iff]
    rintro x y (hxy | ⟨hxT, hnsx, _, rfl⟩) (hyx | ⟨hyT, hnsy, _, rfl⟩)
    exacts [hST.isOriented.not_adj_symm hxy hyx, hnsy hxy, hnsx hyx, hs_notT hxT]
  have hadj_S : ∀ {a y : V}, a ∈ S → (D'.Adj a y ↔ D.Adj a y) := fun haS ↦
    ⟨fun h ↦ h.resolve_right fun ha ↦ Set.disjoint_left.mp hST.disjoint haS ha.1, .inl⟩
  let S₁ : Set V := S \ {s}
  let T₁ : Set V := insert s T
  have hBr' : IsBreak D' S₁ T₁ := by
    refine ⟨hD'_or, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [S₁, T₁, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_univ, iff_true]
      by_cases hxs : x = s
      exacts [.inr (.inl hxs), (hST.mem_or_mem x).imp (fun h ↦ ⟨h, hxs⟩) .inr]
    · refine Set.disjoint_left.mpr fun x ⟨hxS, hxs⟩ hxT₁ ↦ ?_
      rcases hxT₁ with rfl | hxT
      exacts [hxs rfl, Set.disjoint_left.mp hST.disjoint hxS hxT]
    · let ι : (D'.induce S₁).Hom (D.induce S) :=
        ⟨fun a ↦ ⟨a.1, a.2.1⟩, fun {a b} hadj ↦
          (induce_adj (D := D) (S := S)).mpr
            ((hadj_S a.2.1).mp ((induce_adj (D := D') (S := S₁)).mp hadj))⟩
      exact Hom.isAcyclic_of_codomain ι hST.isAcyclic_induce
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨hD'_or.isLoopless.induce T₁, fun a b hne ↦ ?_⟩
      simp only [induce_adj]
      refine ⟨hD'_or.not_adj_symm, fun hnba ↦ ?_⟩
      have hab_ne : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      rcases a with ⟨a_val, ha_eq | haT⟩ <;> rcases b with ⟨b_val, hb_eq | hbT⟩
      · exact (hab_ne (ha_eq.trans hb_eq.symm)).elim
      · have hsa_eq : a_val = s := ha_eq
        subst hsa_eq
        by_cases hsb : D.Adj a_val b_val
        · exact .inl hsb
        · have hnbs : ¬ D.Adj b_val a_val := fun hbs ↦ hnba (.inl hbs)
          exact (hnba (.inr ⟨hbT, hsb, hnbs, rfl⟩)).elim
      · have hsb_eq : b_val = s := hb_eq
        subst hsb_eq
        by_cases has : D.Adj a_val b_val
        · exact .inl has
        · by_cases hsa : D.Adj b_val a_val
          · exact (hnba (.inl hsa)).elim
          · exact .inr ⟨haT, hsa, has, rfl⟩
      · have hsub_ne : (⟨a_val, haT⟩ : T) ≠ ⟨b_val, hbT⟩ :=
          fun h ↦ hab_ne (congrArg (fun p : T ↦ p.1) h)
        rcases hST.isTournament_induce.adj_or_adj hsub_ne with h1 | h2
        exacts [.inl ((induce_adj (D := D) (S := T)).mp h1),
          (hnba (.inl ((induce_adj (D := D) (S := T)).mp h2))).elim]
  have hlt_meas : 2 * S₁.ncard + T₁.ncard < 2 * S.ncard + T.ncard := by
    have hS_nc : S₁.ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hsS (Set.toFinite S)
    have hT_nc : T₁.ncard = T.ncard + 1 := Set.ncard_insert_of_notMem hs_notT (Set.toFinite T)
    omega
  obtain ⟨K', hK', hwK', hsp'⟩ := ih hlt_meas hBr' f
  have hsp_D' : K' ⊆ S ∨ ∃ v ∈ T, K' = specialCand D' v := by
    rcases hsp' with hsubS₁ | ⟨v, hv_eq | hvT, rfl⟩
    · exact .inl (hsubS₁.trans Set.sdiff_subset)
    · subst hv_eq
      refine .inl (Set.insert_subset hsS ?_)
      rintro _ ⟨x, -, rfl⟩
      exact (hBr'.nonNeighborSet_subset_left (.inl rfl) x.2).1
    · exact .inr ⟨v, hvT, rfl⟩
  have hmono_wt : ∀ {K : Set V}, D'.closedOutImage K' ⊆ D.closedOutImage K →
      ((∑ᶠ x, f x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ D.closedOutImage K, f x : ℕ) : ℝ) := fun hsub ↦ by
    refine hwK'.trans (Nat.cast_le.mpr ?_)
    have hsdiff := finsum_mem_add_sdiff (f := f) hsub (Set.toFinite _)
    omega
  rcases hsp_D' with hK'S | ⟨v, hvT, rfl⟩
  · -- Case 4: `K' ⊆ S`
    have hclosed_eq : D'.closedOutImage K' = D.closedOutImage K' := by
      ext y
      simp only [mem_closedOutImage_iff]
      exact or_congr_right ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hadj_S (hK'S hx)).mp hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, .inl hxy⟩⟩
    by_cases hDK' : D.IsStepKernel 2 K'
    · exact ⟨K', hDK', hmono_wt hclosed_eq.le, .inl hK'S⟩
    · have hstK' : D.IsStableSet K' := hK'.isStableSet.anti hle
      have hcov_ne : ∀ z : V, z ≠ s →
          z ∈ K' ∨ (∃ x ∈ K', D.Adj x z) ∨ ∃ x ∈ K', ∃ u : V, D.Adj x u ∧ D.Adj u z := by
        intro z hzs
        rcases (stepCovers_two_iff.mp hK'.stepCovers) z (Set.mem_univ z) with
          hzK | ⟨x, hx, hxz⟩ | ⟨x, hx, u, hxu, huz⟩
        · exact .inl hzK
        · exact .inr (.inl ⟨x, hx, (hadj_S (hK'S hx)).mp hxz⟩)
        · have hxuD : D.Adj x u := (hadj_S (hK'S hx)).mp hxu
          have huzD : D.Adj u z := huz.resolve_right fun hadd ↦ hzs hadd.2.2.2
          exact .inr (.inr ⟨x, hx, u, hxuD, huzD⟩)
      have hs_uncov : s ∉ K' ∧ ∀ x ∈ K', ¬ D.Adj x s := by
        refine ⟨fun hsK ↦ hDK' ⟨hstK', stepCovers_two_iff.mpr fun z _ ↦ ?_⟩,
          fun x hx hxs ↦ hDK' ⟨hstK', stepCovers_two_iff.mpr fun z _ ↦ ?_⟩⟩
        · by_cases hzs : z = s
          exacts [.inl (hzs ▸ hsK), hcov_ne z hzs]
        · by_cases hzs : z = s
          exacts [.inr (.inl ⟨x, hx, hzs ▸ hxs⟩), hcov_ne z hzs]
      have hst_ins : D.IsStableSet (insert s K') := by
        rw [isStableSet_iff]
        rintro a (rfl | ha) b (rfl | hb) hab
        exacts [hST.isLoopless.not_adj_self _ hab, hs_sink b (hK'S hb) hab,
          hs_uncov.2 a ha hab, hstK'.not_adj ha hb hab]
      have hcov_ins : D.StepCovers 2 (insert s K') Set.univ := by
        rw [stepCovers_two_iff]
        intro z _
        by_cases hzs : z = s
        · exact .inl (.inl hzs)
        · rcases hcov_ne z hzs with hzK | ⟨x, hx, hxz⟩ | ⟨x, hx, u, hxu, huz⟩
          exacts [.inl (.inr hzK), .inr (.inl ⟨x, .inr hx, hxz⟩),
            .inr (.inr ⟨x, .inr hx, u, hxu, huz⟩)]
      refine ⟨insert s K', ⟨hst_ins, hcov_ins⟩,
        hmono_wt (hclosed_eq.le.trans (D.closedOutImage_mono_right (Set.subset_insert s K'))),
        .inl (Set.insert_subset hsS hK'S)⟩
  · -- Cases 1, 2, 3: `K' = specialCand D' v` for some `v ∈ T`
    have hvs_ne : v ≠ s := fun heq ↦ hs_notT (heq ▸ hvT)
    have hM_ne_s : ∀ {u : V}, u ≠ s → (u ∈ nonNeighborSet D' v ↔ u ∈ nonNeighborSet D v) := by
      intro u hus
      simp only [mem_nonNeighborSet_iff]
      have hvu_iff : D'.Adj v u ↔ D.Adj v u :=
        ⟨fun h ↦ h.resolve_right fun ha ↦ hus ha.2.2.2, .inl⟩
      have huv_iff : D'.Adj u v ↔ D.Adj u v :=
        ⟨fun h ↦ h.resolve_right fun ha ↦ hvs_ne ha.2.2.2, .inl⟩
      rw [hvu_iff, huv_iff]
    have hM_subS : nonNeighborSet D v ⊆ S := hST.nonNeighborSet_subset_left hvT
    by_cases hadj_sv : D.Adj s v ∨ D.Adj v s
    · -- Cases 1 & 2: `s` and `v` are already adjacent in `D`
      have hM_eq : nonNeighborSet D' v = nonNeighborSet D v := by
        ext u
        by_cases hus : u = s
        · subst hus
          refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
          · exact hadj_sv.elim (fun hsv ↦ h.2.2 (.inl hsv)) (fun hvs ↦ h.2.1 (.inl hvs))
          · exact hadj_sv.elim h.2.2 h.2.1
        · exact hM_ne_s hus
      let φ : (D'.induce (nonNeighborSet D' v)).Iso (D.induce (nonNeighborSet D v)) :=
        { toFun := fun x ↦ ⟨x.1, hM_eq ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, hM_eq.symm ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro a b; simp only [induce_adj]
            exact (hadj_S (hM_subS (hM_eq.subset a.2))).symm }
      have hM'_acyc : (D'.induce (nonNeighborSet D' v)).IsAcyclic :=
        φ.isAcyclic_iff.mpr (hST.isAcyclic_induce_nonNeighborSet hvT)
      have hA_eq := iso_image_acyclicKernel φ hM'_acyc
      have hcand_eq : specialCand D' v = specialCand D v := by
        ext z
        simp only [specialCand, Set.mem_insert_iff, Set.mem_image]
        refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨φ x, hA_eq ▸ ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨x, hx, hxy⟩ := hA_eq ▸ hy
          exact ⟨x, hx, congrArg Subtype.val hxy⟩
      have hclosed_sub : D'.closedOutImage (specialCand D' v) ⊆
          D.closedOutImage (specialCand D v) := by
        rintro y (hy | ⟨x, hx, hxy⟩)
        · exact .inl (hcand_eq ▸ hy)
        · have hxD : x ∈ specialCand D v := hcand_eq ▸ hx
          rcases hx with rfl | ⟨u, -, rfl⟩
          · refine .inr ⟨x, .inl rfl, hxy.resolve_right fun ha ↦ ?_⟩
            exact hadj_sv.elim ha.2.1 ha.2.2.1
          · exact .inr ⟨u.1, hxD, (hadj_S (hM_subS (hM_eq.subset u.2))).mp hxy⟩
      exact ⟨specialCand D v, hH1 v hvT, hmono_wt hclosed_sub, .inr ⟨v, hvT, rfl⟩⟩
    · -- Case 3: `s` and `v` are nonadjacent in `D`
      push Not at hadj_sv
      obtain ⟨hnsv, hnvs⟩ := hadj_sv
      have hsM : s ∈ nonNeighborSet D v := ⟨hvs_ne.symm, hnvs, hnsv⟩
      have hvs_D' : D'.Adj v s := .inr ⟨hvT, hnsv, hnvs, rfl⟩
      have hM'_eq : nonNeighborSet D' v = nonNeighborSet D v \ {s} := by
        ext u
        by_cases hus : u = s
        · subst hus
          exact iff_of_false (fun h ↦ h.2.1 hvs_D') (fun h ↦ h.2 rfl)
        · simp only [Set.mem_sdiff, Set.mem_singleton_iff, hus, not_false_eq_true, and_true]
          exact hM_ne_s hus
      let M := nonNeighborSet D v
      let M' := nonNeighborSet D' v
      have hM'_subS : M' ⊆ S := (hM'_eq.le.trans Set.sdiff_subset).trans hM_subS
      let A'_ker := (D'.induce M').acyclicKernel
      let B₀ : Set V := Subtype.val '' A'_ker
      have hM'_acyc : (D'.induce M').IsAcyclic := by
        let ι : (D'.induce M').Hom (D.induce S) :=
          ⟨fun a ↦ ⟨a.1, hM'_subS a.2⟩, fun {a b} hadj ↦
            (induce_adj (D := D) (S := S)).mpr
              ((hadj_S (hM'_subS a.2)).mp ((induce_adj (D := D') (S := M')).mp hadj))⟩
        exact Hom.isAcyclic_of_codomain ι hST.isAcyclic_induce
      obtain ⟨hstB₀', hcovB₀'⟩ := hM'_acyc.isStepKernel_one_acyclicKernel.image_val_of_induce
      have hstB₀ : D.IsStableSet B₀ := hstB₀'.anti hle
      have hcovB₀ : ∀ u ∈ M', u ∈ B₀ ∨ ∃ x ∈ B₀, D.Adj x u := fun u hu ↦ by
        rcases stepCovers_one_iff.mp hcovB₀' hu with huB | ⟨x, ⟨a, ha, rfl⟩, hxu⟩
        · exact .inl huB
        · exact .inr ⟨a.1, ⟨a, ha, rfl⟩, (hadj_S (hM'_subS a.2)).mp hxu⟩
      have hB₀_subM : B₀ ⊆ M := by
        rintro _ ⟨a, -, rfl⟩
        exact (hM'_eq.subset a.2).1
      -- Compare `B₀` with the unique `1`-kernel of `D.induce M` depending on `s` coverage
      by_cases hcov_s : ∃ x ∈ B₀, D.Adj x s
      · -- Subcase 3a: `B₀` `1`-covers `s`, so `(↑) '' (D.induce M).acyclicKernel = B₀`
        let Y : Set M := Subtype.val ⁻¹' B₀
        have hY_img : (Subtype.val '' Y : Set V) = B₀ :=
          Set.image_preimage_eq_iff.mpr (hB₀_subM.trans (by simp))
        have hY_ker : (D.induce M).IsStepKernel 1 Y := by
          rw [isStepKernel_one_iff, isStableSet_induce_iff, hY_img]
          refine ⟨hstB₀, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
          by_cases hzs : z.1 = s
          · obtain ⟨x, hxB, hxs⟩ := hcov_s
            exact .inr ⟨⟨x, hB₀_subM hxB⟩, hxB, induce_adj.mpr (hzs ▸ hxs)⟩
          · have hzM' : z.1 ∈ M' := hM'_eq.symm.subset ⟨z.2, hzs⟩
            rcases hcovB₀ z.1 hzM' with hzB | ⟨x, hxB, hxz⟩
            exacts [.inl hzB, .inr ⟨⟨x, hB₀_subM hxB⟩, hxB, induce_adj.mpr hxz⟩]
        have hY_eq := (hST.isStepKernel_one_nonNeighborSet_iff hvT).mp hY_ker
        have hA_img : (Subtype.val '' (D.induce M).acyclicKernel : Set V) = B₀ :=
          hY_eq ▸ hY_img
        have hcand_eq : specialCand D' v = specialCand D v := by
          change insert v B₀ = insert v (Subtype.val '' (D.induce M).acyclicKernel)
          rw [hA_img]
        have hclosed_sub : D'.closedOutImage (specialCand D' v) ⊆
            D.closedOutImage (specialCand D v) := by
          rintro y (hy | ⟨x, rfl | ⟨u, hu, rfl⟩, hxy⟩)
          · exact .inl (hcand_eq ▸ hy)
          · rcases hxy with hvy | ⟨_, _, _, rfl⟩
            · exact .inr ⟨x, .inl rfl, hvy⟩
            · obtain ⟨z, hzB, hzs⟩ := hcov_s
              exact .inr ⟨z, .inr (hA_img.symm ▸ hzB), hzs⟩
          · exact .inr ⟨u.1, .inr (hA_img.symm ▸ ⟨u, hu, rfl⟩),
              (hadj_S (hM'_subS u.2)).mp hxy⟩
        exact ⟨specialCand D v, hH1 v hvT, hmono_wt hclosed_sub, .inr ⟨v, hvT, rfl⟩⟩
      · -- Subcase 3b: `B₀` does not `1`-cover `s`, so kernel is `insert s B₀`
        push Not at hcov_s
        let Y : Set M := Subtype.val ⁻¹' (insert s B₀)
        have hY_img : (Subtype.val '' Y : Set V) = insert s B₀ :=
          Set.image_preimage_eq_iff.mpr
            ((Set.insert_subset hsM hB₀_subM).trans (by rw [Subtype.range_coe]))
        have hst_ins : D.IsStableSet (insert s B₀) := by
          rw [isStableSet_iff]
          rintro a (rfl | ha) b (rfl | hb) hab
          exacts [hST.isLoopless.not_adj_self _ hab, hs_sink b (hM_subS (hB₀_subM hb)) hab,
            hcov_s a ha hab, hstB₀.not_adj ha hb hab]
        have hY_ker : (D.induce M).IsStepKernel 1 Y := by
          rw [isStepKernel_one_iff, isStableSet_induce_iff, hY_img]
          refine ⟨hst_ins, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
          by_cases hzs : z.1 = s
          · exact .inl (.inl hzs)
          · have hzM' : z.1 ∈ M' := hM'_eq.symm.subset ⟨z.2, hzs⟩
            rcases hcovB₀ z.1 hzM' with hzB | ⟨x, hxB, hxz⟩
            exacts [.inl (.inr hzB),
              .inr ⟨⟨x, hB₀_subM hxB⟩, .inr hxB, induce_adj.mpr hxz⟩]
        have hY_eq := (hST.isStepKernel_one_nonNeighborSet_iff hvT).mp hY_ker
        have hA_img : (Subtype.val '' (D.induce M).acyclicKernel : Set V) = insert s B₀ :=
          hY_eq ▸ hY_img
        have hsub_cand : specialCand D' v ⊆ specialCand D v := by
          rintro z (rfl | hzB)
          exacts [.inl rfl, .inr (hA_img.symm ▸ .inr hzB)]
        have hs_mem_cand : s ∈ specialCand D v := .inr (hA_img.symm ▸ .inl rfl)
        have hclosed_sub : D'.closedOutImage (specialCand D' v) ⊆
            D.closedOutImage (specialCand D v) := by
          rintro y (hy | ⟨x, rfl | ⟨u, hu, rfl⟩, hxy⟩)
          · exact .inl (hsub_cand hy)
          · rcases hxy with hvy | ⟨_, _, _, rfl⟩
            exacts [.inr ⟨x, .inl rfl, hvy⟩, .inl hs_mem_cand]
          · exact .inr ⟨u.1, hsub_cand (.inr ⟨u, hu, rfl⟩),
              (hadj_S (hM'_subS u.2)).mp hxy⟩
        exact ⟨specialCand D v, hH1 v hvT, hmono_wt hclosed_sub, .inr ⟨v, hvT, rfl⟩⟩

/-- Every break `(S, T)` of an oriented digraph `D` on a finite vertex type `V` and weight
`f : V → ℕ` admits a `2`-kernel `K` capturing at least half the total weight in
`D.closedOutImage K`, where either `K ⊆ S` or
`K = insert v ((↑) '' (D.induce (D.nonNeighborSet v)).acyclicKernel)` for some `v ∈ T`. -/
theorem IsBreak.exists_special_isStepKernel_two_half_le_weight [Finite V] {D : Digraph V}
    {S T : Set V} (hST : IsBreak D S T) (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) ∧
      (K ⊆ S ∨ ∃ v ∈ T, K = insert v ((↑) '' (D.induce (nonNeighborSet D v)).acyclicKernel)) := by
  suffices hmain : ∀ (m : ℕ) {W : Type u} [Finite W] {E : Digraph W} {S' T' : Set W},
      2 * S'.ncard + T'.ncard = m → IsBreak E S' T' → ∀ g : W → ℕ,
        ∃ K : Set W, E.IsStepKernel 2 K ∧
          ((∑ᶠ v, g v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ E.closedOutImage K, g v : ℕ) : ℝ) ∧
          IsSpecialFor E S' T' K from
    hmain (2 * S.ncard + T.ncard) rfl hST f
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ E S' T' hm hBr g
    have ih' : ∀ {W₁ : Type u} [Finite W₁] {E₁ : Digraph W₁} {S₁ T₁ : Set W₁},
        2 * S₁.ncard + T₁.ncard < 2 * S'.ncard + T'.ncard → IsBreak E₁ S₁ T₁ → ∀ g₁ : W₁ → ℕ,
          ∃ K : Set W₁, E₁.IsStepKernel 2 K ∧
            ((∑ᶠ x, g₁ x : ℕ) : ℝ) / 2 ≤ ((∑ᶠ x ∈ E₁.closedOutImage K, g₁ x : ℕ) : ℝ) ∧
            IsSpecialFor E₁ S₁ T₁ K :=
      fun hlt ↦ ih _ (hm ▸ hlt) rfl
    by_cases hH1 : ∀ v ∈ T', E.IsStepKernel 2 (specialCand E v)
    · by_cases hS_ne : S'.Nonempty
      · have hne_sub : Nonempty S' := hS_ne.to_subtype
        obtain ⟨s₀, hs₀⟩ := hBr.isAcyclic_induce.exists_isSink
        exact step_two_move_sink hBr hH1 s₀.2
          (fun u huS hsu ↦ hs₀.not_adj ⟨u, huS⟩ (induce_adj.mpr hsu)) ih' g
      · have hS_empty : S' = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_ne
        have hT_univ : T' = Set.univ := by simpa [hS_empty] using hBr.union_eq_univ
        by_cases hW_ne : Nonempty W
        · have hE_tourn : E.IsTournament := by
            let ψ : (E.induce T').Iso E :=
              { toFun := Subtype.val
                invFun := fun x ↦ ⟨x, hT_univ ▸ Set.mem_univ x⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := by
                  intro a b
                  exact (induce_adj (D := E) (S := T')).symm }
            exact ψ.isTournament_iff.mp hBr.isTournament_induce
          obtain ⟨v, hv_wt⟩ :=
            exists_half_le_weight_closedOutNeighborhood_of_isTournament hE_tourn g
          have hvT : v ∈ T' := hT_univ ▸ Set.mem_univ v
          have hMv_empty : nonNeighborSet E v = ∅ :=
            Set.eq_empty_of_subset (hBr.nonNeighborSet_subset_left hvT) hS_empty
          have hcand_singleton : specialCand E v = {v} := by
            ext x
            simp only [specialCand, Set.mem_insert_iff, Set.mem_image, Set.mem_singleton_iff,
              or_iff_left_iff_imp]
            rintro ⟨y, -, rfl⟩
            exact (hMv_empty.subset y.2).elim
          refine ⟨specialCand E v, hH1 v hvT, ?_, .inr ⟨v, hvT, rfl⟩⟩
          rw [hcand_singleton, closedOutImage_singleton]
          exact hv_wt
        · have : IsEmpty W := not_nonempty_iff.mp hW_ne
          refine ⟨∅, ⟨isStableSet_empty E, fun w ↦ isEmptyElim w⟩, ?_,
            .inl (Set.empty_subset S')⟩
          have hfin_zero : (∑ᶠ x : W, g x) = 0 := finsum_of_isEmpty _
          simp [hfin_zero]
    · push Not at hH1
      obtain ⟨v, hvT, hnot⟩ := hH1
      exact step_one_delete_vertex hBr hvT hnot ih' g

/-- Equivalent formulation of `IsBreak.exists_special_isStepKernel_two_half_le_weight` packaging the
unique `1`-kernel property of `(D.induce (D.nonNeighborSet v)).acyclicKernel` explicitly. -/
theorem IsBreak.exists_isStepKernel_two_half_le_weight_existsUnique [Finite V] {D : Digraph V}
    {S T : Set V} (hST : IsBreak D S T) (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) ∧
      (K ⊆ S ∨ ∃ v ∈ T, ∃ A : Set (nonNeighborSet D v),
        (D.induce (nonNeighborSet D v)).IsStepKernel 1 A ∧
          (∀ B, (D.induce (nonNeighborSet D v)).IsStepKernel 1 B → B = A) ∧
          K = insert v ((↑) '' A)) := by
  obtain ⟨K, hK, hw, hsp⟩ := hST.exists_special_isStepKernel_two_half_le_weight f
  refine ⟨K, hK, hw, hsp.imp id fun ⟨v, hvT, hKeq⟩ ↦ ⟨v, hvT,
    (D.induce (nonNeighborSet D v)).acyclicKernel,
    hST.isStepKernel_one_acyclicKernel_nonNeighborSet hvT,
    fun _ hB ↦ (hST.isStepKernel_one_nonNeighborSet_iff hvT).mp hB, hKeq⟩⟩

/-- In every finite oriented digraph `D` admitting a break and for every weight `f : V → ℕ`, there
exists a `2`-kernel `K` of `D` such that `D.closedOutImage K` captures at least half the total
weight. -/
theorem AdmitsBreak.exists_isStepKernel_two_half_le_weight [Finite V] {D : Digraph V}
    (hD : AdmitsBreak D) (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := by
  obtain ⟨S, T, hST⟩ := hD
  obtain ⟨K, hK, hw, -⟩ := hST.exists_special_isStepKernel_two_half_le_weight f
  exact ⟨K, hK, hw⟩

/-- Unweighted large `2`-kernel theorem for digraphs admitting a break: every finite oriented
digraph `D` admitting a break possesses a `2`-kernel `K` with
`(Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ)`. -/
theorem AdmitsBreak.exists_isStepKernel_two_half_le_ncard_closedOutImage [Finite V] {D : Digraph V}
    (hD : AdmitsBreak D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨K, hK, hw⟩ := hD.exists_isStepKernel_two_half_le_weight (fun _ ↦ 1)
  have htot : (∑ᶠ _ : V, (1 : ℕ)) = Nat.card V := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]; simp
  have hfin := Set.toFinite (D.closedOutImage K)
  have hsub : (∑ᶠ _ ∈ D.closedOutImage K, (1 : ℕ)) = (D.closedOutImage K).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]; simp
  rw [htot, hsub] at hw
  exact ⟨K, hK, hw⟩

/-- Weighted large `2`-kernel corollary for split digraphs: in every finite split digraph `D` and
for every weight `f : V → ℕ`, there exists a `2`-kernel `K` whose closed out-image captures at
least half the total weight. -/
theorem IsSplitDigraph.exists_isStepKernel_two_half_le_weight [Finite V] {D : Digraph V}
    (hD : IsSplitDigraph D) (f : V → ℕ) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) :=
  hD.admitsBreak.exists_isStepKernel_two_half_le_weight f

/-- Unweighted large `2`-kernel corollary for split digraphs: every finite split digraph `D`
possesses a `2`-kernel `K` with `(Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ)`. -/
theorem IsSplitDigraph.exists_isStepKernel_two_half_le_ncard_closedOutImage [Finite V]
    {D : Digraph V} (hD : IsSplitDigraph D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ) :=
  hD.admitsBreak.exists_isStepKernel_two_half_le_ncard_closedOutImage

/-- In any oriented digraph `D`, every finite vertex set `S` of cardinality at most `2` induces an
acyclic subdigraph `D.induce S`. -/
theorem IsOriented.isAcyclic_induce_of_ncard_le_two {D : Digraph V} (hD : D.IsOriented)
    {S : Set V} (hSfin : S.Finite) (hS : S.ncard ≤ 2) : (D.induce S).IsAcyclic := by
  have : Finite S := hSfin.to_subtype
  have hcard : Nat.card S ≤ 2 := (Nat.card_coe_set_eq S).trans_le hS
  have hor := hD.induce S
  have hlen1 : ∀ {x y : S}, TransGen (D.induce S).Adj x y → (D.induce S).Adj x y := by
    intro x y htr
    induction htr with
    | single hadj => exact hadj
    | @tail u z _ huz ih =>
      have hxu : x ≠ u := hor.isLoopless.ne_of_adj ih
      have huz_ne : u ≠ z := hor.isLoopless.ne_of_adj huz
      have hxz : x ≠ z := fun heq ↦ hor.not_adj_symm ih (heq ▸ huz)
      have h3 : ({x, u, z} : Set S).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hxu, hxz]),
          Set.ncard_insert_of_notMem (by simp [huz_ne]), Set.ncard_singleton]
      have hle : ({x, u, z} : Set S).ncard ≤ Nat.card S := by
        rw [← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      omega
  exact fun v hvv ↦ hor.isLoopless.not_adj_self v (hlen1 hvv)

/-- Any partition `(S, T)` of a finite oriented digraph `D` where `D.induce T` is a tournament and
`S.ncard ≤ 2` is a break of `D`. -/
theorem isBreak_of_ncard_le_two [Finite V] {D : Digraph V} {S T : Set V}
    (hD : D.IsOriented) (hU : S ∪ T = Set.univ) (hd : Disjoint S T)
    (hT : (D.induce T).IsTournament) (hS : S.ncard ≤ 2) : IsBreak D S T :=
  ⟨hD, hU, hd, IsOriented.isAcyclic_induce_of_ncard_le_two hD (Set.toFinite S) hS, hT⟩

/-- If a finite oriented digraph `D` admits a vertex partition `(S, T)` with `D.induce T` a
tournament and `S.ncard ≤ 2`, then `(S, T)` is a break of `D` and for every weight `f : V → ℕ`
there exists a `2`-kernel `K` capturing at least half the total weight in `D.closedOutImage K`. -/
theorem exists_isStepKernel_two_half_le_weight_of_ncard_le_two [Finite V] {D : Digraph V}
    {S T : Set V} (hD : D.IsOriented) (hU : S ∪ T = Set.univ) (hd : Disjoint S T)
    (hT : (D.induce T).IsTournament) (hS : S.ncard ≤ 2) (f : V → ℕ) :
    IsBreak D S T ∧ ∃ K : Set V, D.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := by
  have hBr := isBreak_of_ncard_le_two hD hU hd hT hS
  exact ⟨hBr, hBr.admitsBreak.exists_isStepKernel_two_half_le_weight f⟩

end LargeKernelsAndBreaks

/-! ### 3. Mixed quasi-kernel conjecture and literal-statement counterexamples -/

section MixedQuasiKernelConjecture

/-- **Source counterexample to the unguarded mixed quasi-kernel inequality**: the `1`-vertex empty
digraph `⊥ : Digraph (Fin 1)` is loopless (and oriented), yet for `f ≡ 0` no `2`-kernel `K`
satisfies `K.ncard + f(V) / 2 ≤ 1 / 2 + f(N^+[K])` (or with open `outImage`). -/
theorem erratum_mixedconj_source_counterexample :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧
      (let f : Fin 1 → ℕ := fun _ ↦ 0
       ¬ ∃ K : Set (Fin 1), (⊥ : Digraph (Fin 1)).IsStepKernel 2 K ∧
         (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
           (1 : ℝ) / 2 + ((∑ᶠ v ∈ (⊥ : Digraph (Fin 1)).closedOutImage K, f v : ℕ) : ℝ)) ∧
      (let f : Fin 1 → ℕ := fun _ ↦ 0
       ¬ ∃ K : Set (Fin 1), (⊥ : Digraph (Fin 1)).IsStepKernel 2 K ∧
         (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
           (1 : ℝ) / 2 + ((∑ᶠ v ∈ (⊥ : Digraph (Fin 1)).outImage K, f v : ℕ) : ℝ)) := by
  obtain ⟨hloop, -, hgt⟩ := half_lt_ncard_of_isStepKernel_two_bot_fin_one
  refine ⟨hloop, ?_, ?_⟩
  · intro f ⟨K, hK, hle⟩
    have hlt := hgt K hK
    have h0 : (∑ᶠ v : Fin 1, f v) = 0 := by simp [f]
    have h1 : (∑ᶠ v ∈ (⊥ : Digraph (Fin 1)).closedOutImage K, f v) = 0 := by simp [f]
    rw [h0, h1] at hle
    norm_num at hle
    linarith
  · intro f ⟨K, hK, hle⟩
    have hlt := hgt K hK
    have h0 : (∑ᶠ v : Fin 1, f v) = 0 := by simp [f]
    have h1 : (∑ᶠ v ∈ (⊥ : Digraph (Fin 1)).outImage K, f v) = 0 := by simp [f]
    rw [h0, h1] at hle
    norm_num at hle
    linarith

/-- **Open out-image counterexample to the literal mixed quasi-kernel inequality**: the directed
`3`-cycle `cycleFinThree` is loopless and sourceless, yet for constant weight `f ≡ 4` no `2`-kernel
`K` satisfies `K.ncard + f(V) / 2 ≤ 3 / 2 + f(cycleFinThree.outImage K)`. -/
theorem erratum_mixedconj_open_outImage_counterexample :
    (cycleFinThree.IsLoopless ∧ ∀ v, ¬ cycleFinThree.IsSource v) ∧
      let f : Fin 3 → ℕ := fun _ ↦ 4
      ¬ ∃ K : Set (Fin 3), cycleFinThree.IsStepKernel 2 K ∧
        (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
          (3 : ℝ) / 2 + ((∑ᶠ v ∈ cycleFinThree.outImage K, f v : ℕ) : ℝ) := by
  refine ⟨⟨isLoopless_cycleFinThree, fun v hv ↦ ?_⟩, ?_⟩
  · fin_cases v
    exacts [hv 2 (by simp), hv 0 (by simp), hv 1 (by simp)]
  · intro f ⟨K, hK, hle⟩
    have hK_ne : K.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      have huniv : (Set.univ : Set (Fin 3)) = ∅ :=
        stepCovers_empty_left_iff.mp (hempty ▸ hK.stepCovers)
      exact Set.notMem_empty (0 : Fin 3) (huniv ▸ Set.mem_univ 0)
    obtain ⟨a, ha⟩ := hK_ne
    have hK_eq : K = {a} := by
      refine Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr ?_)
        (Set.singleton_subset_iff.mpr ha)
      by_contra hba
      have hadj : cycleFinThree.Adj a b ∨ cycleFinThree.Adj b a := by
        fin_cases a <;> fin_cases b <;> simp_all
      exact hadj.elim (hK.isStableSet.not_adj ha hb) (hK.isStableSet.not_adj hb ha)
    have htot : (∑ᶠ v : Fin 3, f v) = 12 := by
      rw [finsum_eq_sum_of_fintype]; decide
    have hout : (∑ᶠ v ∈ cycleFinThree.outImage K, f v) = 4 := by
      rw [hK_eq, outImage_singleton]
      have himg : ∀ x : Fin 3,
          (cycleFinThree.outNeighborSet x) = ({x + 1} : Set (Fin 3)) := by
        intro x; ext w; fin_cases x <;> fin_cases w <;> simp
      rw [himg a, finsum_mem_singleton]
    have hK_nc : K.ncard = 1 := by rw [hK_eq, Set.ncard_singleton]
    rw [hK_nc, htot, hout] at hle
    norm_num at hle

/-- **Mixed Quasi-Kernel Conjecture**: for every sourceless loopless digraph `D` on `Fin n` and
every weight `f : Fin n → ℕ`, there exists a `2`-kernel `K` of `D` satisfying `K.ncard + f(V)/2 ≤
n/2 + f(D.closedOutImage K)`. -/
def MixedQuasiKernelConjecture : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ),
    D.IsLoopless → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧
        (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
          (n : ℝ) / 2 + ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ)

lemma mixedQuasiKernelConjecture_def :
    MixedQuasiKernelConjecture =
      ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ),
        D.IsLoopless → (∀ v, ¬ D.IsSource v) →
          ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧
            (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
              (n : ℝ) / 2 + ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := rfl

@[grind =] theorem mixedQuasiKernelConjecture_iff :
    MixedQuasiKernelConjecture ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ),
        D.IsLoopless → (∀ v, ¬ D.IsSource v) →
          ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧
            (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
              (n : ℝ) / 2 + ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := .rfl

private lemma transport_mixed_quasi_kernel {A B : Type*} {D : Digraph A} {f : A → ℕ}
    (e : A ≃ B) {K' : Set B} {c : ℝ} (hK' : (D.mapEquiv e).IsStepKernel 2 K')
    (hw : (K'.ncard : ℝ) + ((∑ᶠ w, f (e.symm w) : ℕ) : ℝ) / 2 ≤
      c + ((∑ᶠ w ∈ (D.mapEquiv e).closedOutImage K', f (e.symm w) : ℕ) : ℝ)) :
    D.IsStepKernel 2 (e.symm '' K') ∧
      ((e.symm '' K').ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
        c + ((∑ᶠ v ∈ D.closedOutImage (e.symm '' K'), f v : ℕ) : ℝ) := by
  let φ := (D.isoMapEquiv e).symm
  have hcoe : (φ : B → A) = e.symm := rfl
  have htot : (∑ᶠ w : B, f (e.symm w)) = ∑ᶠ v : A, f v := finsum_comp_equiv e.symm
  have himg : D.closedOutImage (e.symm '' K') = e.symm '' ((D.mapEquiv e).closedOutImage K') := by
    rw [← hcoe]; exact (Iso.image_closedOutImage φ K').symm
  have hsub : (∑ᶠ w ∈ (D.mapEquiv e).closedOutImage K', f (e.symm w)) =
      ∑ᶠ v ∈ D.closedOutImage (e.symm '' K'), f v := by
    rw [himg, finsum_mem_image e.symm.injective.injOn]
  rw [htot, hsub, ← Set.ncard_image_of_injective K' e.symm.injective] at hw
  exact ⟨by rw [← hcoe]; exact Iso.isStepKernel_image_iff φ |>.mpr hK', hw⟩

private lemma forall_not_isSource_mapEquiv' {A B : Type*} {D : Digraph A} (e : A ≃ B)
    (h : ∀ v, ¬ D.IsSource v) : ∀ w, ¬ (D.mapEquiv e).IsSource w := fun w hw ↦ by
  let φ := D.isoMapEquiv e
  have hw' : (D.mapEquiv e).IsSource (φ (e.symm w)) := by
    change (D.mapEquiv e).IsSource (e (e.symm w)); rwa [e.apply_symm_apply]
  exact h (e.symm w) (φ.isSource_iff.mp hw')

/-- Universe-polymorphic `[Finite V]` equivalence for `MixedQuasiKernelConjecture`. -/
theorem mixedQuasiKernelConjecture_iff_finite.{u} :
    MixedQuasiKernelConjecture ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V) (f : V → ℕ),
        D.IsLoopless → (∀ v, ¬ D.IsSource v) →
          ∃ K : Set V, D.IsStepKernel 2 K ∧
            (K.ncard : ℝ) + ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
              (Nat.card V : ℝ) / 2 + ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := by
  refine ⟨fun h V _ D f hl hn ↦ ?_, fun h n D f hl hn ↦ ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    let e : V ≃ Fin (Nat.card V) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
    obtain ⟨K', hK', hw⟩ := h (Nat.card V) (D.mapEquiv e) (fun i ↦ f (e.symm i))
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (forall_not_isSource_mapEquiv' e hn)
    exact ⟨e.symm '' K', transport_mixed_quasi_kernel e hK' hw⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    obtain ⟨K', hK', hw⟩ := h (ULift.{u} (Fin n)) (D.mapEquiv e) (fun w ↦ f (e.symm w))
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (forall_not_isSource_mapEquiv' e hn)
    have hcard : (Nat.card (ULift.{u} (Fin n)) : ℝ) = (n : ℝ) := by
      rw [Nat.card_congr Equiv.ulift, Nat.card_fin]
    rw [hcard] at hw
    exact ⟨e.symm '' K', transport_mixed_quasi_kernel e hK' hw⟩

/-- **Equivalence (under standard Lean axioms) between `MixedQuasiKernelConjecture` and
  `SmallQuasiKernelConjecture`**:
specializing `f ≡ 0` recovers `SmallQuasiKernelConjecture`, and attaching `f v` out-leaves at each
vertex `v` deduces `MixedQuasiKernelConjecture` from `SmallQuasiKernelConjecture`. -/
theorem mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture :
    MixedQuasiKernelConjecture ↔ SmallQuasiKernelConjecture := by
  refine ⟨fun hMix n D hl hns ↦ ?_, fun hSmall n D f hloop hnsrc ↦ ?_⟩
  · obtain ⟨K, hK, hle⟩ := hMix n D (fun _ ↦ 0) hl hns
    simp only [finsum_zero, CharP.cast_eq_zero, zero_div, add_zero] at hle
    exact ⟨K, hK, hle⟩
  · have hS := smallQuasiKernelConjecture_iff_finite.{0}.mp hSmall
    let W := Fin n ⊕ (Σ v : Fin n, Fin (f v))
    let E : Digraph W := ⟨fun a b ↦ match a, b with
      | .inl u, .inl v => D.Adj u v
      | .inl u, .inr ⟨v, _⟩ => u = v
      | .inr _, _ => False⟩
    have hE_loop : E.IsLoopless := by rintro (u | _) h; exacts [hloop.not_adj_self u h, h]
    have hE_nsrc : ∀ w : W, ¬ E.IsSource w := by
      rintro (v | ⟨v, _⟩) hw
      · have hv := hnsrc v; rw [isSource_iff] at hv; push Not at hv
        obtain ⟨u, huv⟩ := hv; exact hw (.inl u) huv
      · exact hw (.inl v) rfl
    obtain ⟨K', hK', hK'_card⟩ := hS W E hE_loop hE_nsrc
    let K : Set (Fin n) := Sum.inl ⁻¹' K'
    have hK_ker : D.IsStepKernel 2 K := by
      refine ⟨?_, stepCovers_two_iff.mpr fun y _ ↦ ?_⟩
      · rw [isStableSet_iff]; exact fun u hu v hv huv ↦ hK'.isStableSet.not_adj hu hv huv
      · rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inl y) (Set.mem_univ _) with
          hy | ⟨x | _, ha, hay⟩ | ⟨x | _, ha, u | _, hab, hby⟩
        exacts [.inl hy, .inr (.inl ⟨x, ha, hay⟩), hay.elim,
          .inr (.inr ⟨x, ha, u, hab, hby⟩), hby.elim, hab.elim, hby.elim]
    let A : Set (Fin n) := D.closedOutImage K
    let B : Set (Fin n) := Aᶜ
    have hleaves_mem : ∀ v ∈ B, ∀ i : Fin (f v), (.inr ⟨v, i⟩ : W) ∈ K' := fun v hvB i ↦ by
      rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inr ⟨v, i⟩) (Set.mem_univ _) with
        hmem | ⟨u | _, ha, hadj⟩ | ⟨x | _, ha, u | _, hab, hbl⟩
      exacts [hmem, (hvB (.inl ((hadj : u = v) ▸ ha))).elim, hadj.elim,
        (hvB (.inr ⟨x, ha, (hbl : u = v) ▸ hab⟩)).elim, hbl.elim, hab.elim, hbl.elim]
    let WA : ℕ := ∑ᶠ v ∈ A, f v
    let WB : ℕ := ∑ᶠ v ∈ B, f v
    have htot_AB : (∑ᶠ v : Fin n, f v) = WA + WB := by
      rw [← finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, finsum_mem_univ]
    have hW_card : Nat.card W = n + (WA + WB) := by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin, ← finsum_eq_sum_of_fintype, htot_AB]
    let SB : Set W := Sum.inr '' {p : Σ v : Fin n, Fin (f v) | p.1 ∈ B}
    have hSB_nc : SB.ncard = WB := by
      classical
      let _ : Fintype B := Fintype.ofFinite B
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, ← Nat.card_coe_set_eq]
      have heq : Nat.card {p : Σ v : Fin n, Fin (f v) | p.1 ∈ B} =
          Nat.card (Σ v : B, Fin (f v.1)) :=
        Nat.card_congr ⟨fun ⟨⟨v, i⟩, hv⟩ ↦ ⟨⟨v, hv⟩, i⟩,
          fun ⟨⟨v, hv⟩, i⟩ ↦ ⟨⟨v, i⟩, hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin, ← finsum_eq_sum_of_fintype, finsum_set_coe_eq_finsum_mem, WB]
    have hdisj_KSB : Disjoint (Sum.inl '' K) SB := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hunion_sub : Sum.inl '' K ∪ SB ⊆ K' := by
      rintro _ (⟨u, hu, rfl⟩ | ⟨⟨v, i⟩, hvB, rfl⟩)
      exacts [hu, hleaves_mem v hvB i]
    have hle_K' : K.ncard + WB ≤ K'.ncard := by
      have hnc := Set.ncard_le_ncard hunion_sub (Set.toFinite K')
      rwa [Set.ncard_union_eq hdisj_KSB (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective, hSB_nc] at hnc
    have hle_real : (K.ncard : ℝ) + (WB : ℝ) ≤ (K'.ncard : ℝ) := by exact_mod_cast hle_K'
    have hW_real : (Nat.card W : ℝ) = (n : ℝ) + (WA : ℝ) + (WB : ℝ) := by
      rw [hW_card]; push_cast; ring
    refine ⟨K, hK_ker, ?_⟩
    rw [htot_AB, Nat.cast_add]
    change (K.ncard : ℝ) + ((WA : ℝ) + (WB : ℝ)) / 2 ≤ (n : ℝ) / 2 + (WA : ℝ)
    linarith

/-- `MixedQuasiKernelConjecture` implies `WeightedLargeQuasiKernelConjecture` under standard Lean
  axioms. -/
theorem MixedQuasiKernelConjecture.weightedLargeQuasiKernelConjecture
    (hMix : MixedQuasiKernelConjecture) : WeightedLargeQuasiKernelConjecture :=
  (mixedQuasiKernelConjecture_iff_smallQuasiKernelConjecture.mp
    hMix).weightedLargeQuasiKernelConjecture

/-- `MixedQuasiKernelConjecture` implies `LargeClosedQuasiKernelConjecture` under standard Lean
  axioms. -/
theorem MixedQuasiKernelConjecture.largeClosedQuasiKernelConjecture
    (hMix : MixedQuasiKernelConjecture) : LargeClosedQuasiKernelConjecture :=
  hMix.weightedLargeQuasiKernelConjecture.largeClosedQuasiKernelConjecture

end MixedQuasiKernelConjecture

/-! ### 4. Non-degenerate intended-domain witness beyond split digraphs -/

section NonSplitBreakWitness

/-- Explicit sourceless `5`-vertex oriented digraph on `Fin 5` with arcs `0 → 1`, `2 → 0`, and the
directed `3`-cycle `2 → 3 → 4 → 2`, admitting the break `({0, 1}, {2, 3, 4})` while admitting no
split-digraph partition into a stable set and a tournament. -/
def nonSplitBreakFinFive : Digraph (Fin 5) :=
  ofArcSet {(0, 1), (2, 0), (2, 3), (3, 4), (4, 2)}

lemma nonSplitBreakFinFive_def :
    nonSplitBreakFinFive = ofArcSet {(0, 1), (2, 0), (2, 3), (3, 4), (4, 2)} := rfl

@[simp, grind =] theorem nonSplitBreakFinFive_adj (u v : Fin 5) :
    nonSplitBreakFinFive.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
  simp [nonSplitBreakFinFive_def, ofArcSet_adj, Prod.mk.injEq]

/-- The partition `({0, 1}, {2, 3, 4})` is a break of `nonSplitBreakFinFive`. -/
theorem isBreak_nonSplitBreakFinFive :
    IsBreak nonSplitBreakFinFive ({0, 1} : Set (Fin 5)) ({2, 3, 4} : Set (Fin 5)) := by
  have hor : nonSplitBreakFinFive.IsOriented := by
    rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> simp
  have hU : ({0, 1} : Set (Fin 5)) ∪ {2, 3, 4} = Set.univ := by
    ext v; fin_cases v <;> simp
  have hd : Disjoint ({0, 1} : Set (Fin 5)) {2, 3, 4} := by
    rw [Set.disjoint_left]
    rintro v (rfl | rfl) hv <;> simp at hv
  have hT : (nonSplitBreakFinFive.induce ({2, 3, 4} : Set (Fin 5))).IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hor.isLoopless.induce _, fun a b hne ↦ ?_⟩
    simp only [induce_adj]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    have hab : a ≠ b := fun h ↦ hne (Subtype.ext h)
    have ha_eq : a = 2 ∨ a = 3 ∨ a = 4 := by simpa using ha
    have hb_eq : b = 2 ∨ b = 3 ∨ b = 4 := by simpa using hb
    rcases ha_eq with rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl <;> simp_all
  have hS_nc : ({0, 1} : Set (Fin 5)).ncard ≤ 2 := (Set.ncard_pair (by decide)).le
  exact isBreak_of_ncard_le_two hor hU hd hT hS_nc

/-- **Non-degenerate intended-domain witness**: `nonSplitBreakFinFive` on `Fin 5` is sourceless and
admits a break `(S, T)` where `S` is not stable (`¬ D.IsStableSet S`), `D.induce T` is a
non-transitive `3`-cycle tournament, and `D` admits no split-digraph partition into a stable set and
a tournament. -/
theorem exists_fin_five_isBreak_not_isStableSet_not_isTrans :
    ∃ (D : Digraph (Fin 5)) (S T : Set (Fin 5)),
      IsBreak D S T ∧
      (∀ v, ¬ D.IsSource v) ∧
      ¬ D.IsStableSet S ∧
      ¬ IsTrans T (D.induce T).Adj ∧
      ¬ IsSplitDigraph D ∧
      ¬ ∃ S' T' : Set (Fin 5), S' ∪ T' = Set.univ ∧ Disjoint S' T' ∧
        D.IsStableSet S' ∧ (D.induce T').IsTournament := by
  have hno_part : ¬ ∃ S' T' : Set (Fin 5), S' ∪ T' = Set.univ ∧ Disjoint S' T' ∧
      nonSplitBreakFinFive.IsStableSet S' ∧ (nonSplitBreakFinFive.induce T').IsTournament := by
    rintro ⟨S', T', hU', _, hst', htourn'⟩
    have h01 : (0 : Fin 5) ∈ T' ∨ (1 : Fin 5) ∈ T' := by
      rcases hU' ▸ Set.mem_univ (0 : Fin 5) with h0S | h0T
      · rcases hU' ▸ Set.mem_univ (1 : Fin 5) with h1S | h1T
        · exact (hst'.not_adj h0S h1S (by simp)).elim
        · exact .inr h1T
      · exact .inl h0T
    have h34 : (3 : Fin 5) ∈ T' ∨ (4 : Fin 5) ∈ T' := by
      rcases hU' ▸ Set.mem_univ (3 : Fin 5) with h3S | h3T
      · rcases hU' ▸ Set.mem_univ (4 : Fin 5) with h4S | h4T
        · exact (hst'.not_adj h3S h4S (by simp)).elim
        · exact .inr h4T
      · exact .inl h3T
    have hne03 : ∀ h0 h3, (⟨0, h0⟩ : T') ≠ ⟨3, h3⟩ := fun _ _ h ↦ by
      have hv := congrArg Subtype.val h; simp at hv
    have hne04 : ∀ h0 h4, (⟨0, h0⟩ : T') ≠ ⟨4, h4⟩ := fun _ _ h ↦ by
      have hv := congrArg Subtype.val h; simp at hv
    have hne13 : ∀ h1 h3, (⟨1, h1⟩ : T') ≠ ⟨3, h3⟩ := fun _ _ h ↦ by
      have hv := congrArg Subtype.val h; simp at hv
    have hne14 : ∀ h1 h4, (⟨1, h1⟩ : T') ≠ ⟨4, h4⟩ := fun _ _ h ↦ by
      have hv := congrArg Subtype.val h; simp at hv
    rcases h01 with haT | haT <;> rcases h34 with hbT | hbT
    · rcases htourn'.adj_or_adj (hne03 haT hbT) with h | h <;>
        exact absurd (induce_adj.mp h) (by simp)
    · rcases htourn'.adj_or_adj (hne04 haT hbT) with h | h <;>
        exact absurd (induce_adj.mp h) (by simp)
    · rcases htourn'.adj_or_adj (hne13 haT hbT) with h | h <;>
        exact absurd (induce_adj.mp h) (by simp)
    · rcases htourn'.adj_or_adj (hne14 haT hbT) with h | h <;>
        exact absurd (induce_adj.mp h) (by simp)
  refine ⟨nonSplitBreakFinFive, {0, 1}, {2, 3, 4}, isBreak_nonSplitBreakFinFive, ?_, ?_, ?_,
    fun ⟨S', T', hST'⟩ ↦ hno_part ⟨S', T', hST'.union_eq_univ, hST'.disjoint, hST'.isStableSet,
      hST'.isTournament_induce⟩, hno_part⟩
  · intro v hv
    fin_cases v
    exacts [hv 2 (by simp), hv 0 (by simp), hv 4 (by simp), hv 2 (by simp), hv 3 (by simp)]
  · intro hst
    exact hst.not_adj (.inl rfl) (.inr rfl) (by simp)
  · intro htrans
    let v2 : ({2, 3, 4} : Set (Fin 5)) := ⟨2, by simp⟩
    let v3 : ({2, 3, 4} : Set (Fin 5)) := ⟨3, by simp⟩
    let v4 : ({2, 3, 4} : Set (Fin 5)) := ⟨4, by simp⟩
    have h24 := htrans.trans v2 v3 v4 (induce_adj.mpr (by simp [v2, v3]))
      (induce_adj.mpr (by simp [v3, v4]))
    have h24' : nonSplitBreakFinFive.Adj 2 4 := induce_adj.mp h24
    simp at h24'

end NonSplitBreakWitness

end Papers.arxiv_2409_05039
