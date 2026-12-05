module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Skew circuits and
   circumference in a binary matroid", arXiv:2406.13861, https://arxiv.org/abs/2406.13861.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BinaryCycle
public import PaperLib.Combinatorics.Matroid.Linkage
public import PaperLib.Combinatorics.SimpleGraph.SmithLongestCycle

import Mathlib.Tactic.TautoSet

/-!
# Definitions, Set Relations, Scenarios S1/S2, and Reduced Chord Systems

This module establishes the shared notation, set-theoretic comparison and co-disjointness relations,
conjecture bridges, proof-overview scenarios **S1** and **S2** with their circumference bounds, and
the reduced binary matroid minor configuration (`ReducedChordSystem`, $D_I$, $D_I^1$, $D_I^2$,
$I$-pairs, and $I$-triples) for Sean McGuinness, *Skew circuits and circumference in a binary
matroid* (`arXiv:2406.13861`).

## Main declarations

- Set relations: `StrictlyComparable`, `Comparable`, `CoDisjointOn`, `DisjointOrCoDisjointOn`,
  `FinsetLt`, together with symmetry, restriction, and union-ordering APIs.
- Conjectures: `smithLongestCycleConjecture_iff_paper` and
  `skewCircuitCircumferenceConjecture_iff_paper`.
- Proof-overview scenarios: `ScenarioS1`, `ScenarioS2`, symmetric-difference cardinality identities
  `ncard_symmDiff_add_ncard_symmDiff_eq` and `ncard_symmDiff_union_disjoint_eq`, and circumference
  bounds `ScenarioS1.circumference_bound` and `ScenarioS2.circumference_bound`.
- Reduced binary minor & chord circuits: `ReducedChordSystem`, `ReducedChordSystem.setX`,
  `ReducedChordSystem.cycleD`, `ReducedChordSystem.partD₁`, `ReducedChordSystem.partD₂`,
  `ReducedChordSystem.IsITriple`, and `ReducedChordSystem.IsIPair`.

## Source correspondence

In `CircuitIntersectSubmit4.tex`:

- Lines 303–305 (Smith's Conjecture, 1984): `smithLongestCycleConjecture_iff_paper` (via canonical
  `SimpleGraph.SmithLongestCycleConjecture`).
- `\label{con1}` (lines 329–332): `skewCircuitCircumferenceConjecture_iff_paper` (via canonical
  `Matroid.SkewCircuitCircumferenceConjecture`).
- Subsection 1.1 Notation (lines 343–355): `StrictlyComparable`, `Comparable`, `CoDisjointOn`,
  `DisjointOrCoDisjointOn`, `FinsetLt`.
- Section 2 Overview (lines 360–378): `ScenarioS1`, `ScenarioS2`,
  `ncard_symmDiff_add_ncard_symmDiff_eq`, `ncard_symmDiff_union_disjoint_eq`,
  `ScenarioS1.circumference_bound`, `ScenarioS2.circumference_bound`.
- Subsections 3.1–3.2 & 6.1 (lines 444–484, 850–855): `ReducedChordSystem`,
  `ReducedChordSystem.cycleD`, `ReducedChordSystem.partD₁`, `ReducedChordSystem.partD₂`,
  `ReducedChordSystem.IsITriple`, `ReducedChordSystem.IsIPair`.

## Formalization Notes

None.
-/

public section

namespace Matroid

export PaperLib.Matroid (localConn IsSkew linkage IsLinked circumference)

/-- McGuinness's Skew Circuit Circumference Conjecture (Conjecture 1.2): for every `k : ℕ`, there
exists `α : ℕ` such that every finite matroid `M` and `α`-linked skew circuits `C₁, C₂` satisfy
`|C₁| + |C₂| + k ≤ 2 * c(M)`. -/
def SkewCircuitCircumferenceConjecture : Prop :=
  ∀ k : ℕ, ∃ α : ℕ, ∀ (n : ℕ) (M : Matroid (Fin n)) {C₁ C₂ : Set (Fin n)},
    M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
      C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference

/-- Universe-polymorphic equivalence for `Matroid.SkewCircuitCircumferenceConjecture`. -/
theorem skewCircuitCircumferenceConjecture_iff_univ.{u} :
    SkewCircuitCircumferenceConjecture ↔
      ∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
        M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
          C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference := by
  constructor
  · intro h k
    obtain ⟨α, hα⟩ := h k
    refine ⟨α, fun V _ M C₁ C₂ hC₁ hC₂ hskew hlink ↦ ?_⟩
    let e := Finite.equivFin V
    let φ : M.Iso (M.mapEquiv e) := Matroid.Iso.ofEquiv rfl
    have hbound := hα (Nat.card V) (M.mapEquiv e)
      ((φ.isCircuit_image_iff hC₁.subset_ground).mpr hC₁)
      ((φ.isCircuit_image_iff hC₂.subset_ground).mpr hC₂)
      ((PaperLib.Matroid.Iso.isSkew_image_iff φ hC₁.subset_ground hC₂.subset_ground).mpr hskew)
      ((PaperLib.Matroid.Iso.isLinked_image_iff φ hC₁.subset_ground hC₂.subset_ground).mpr hlink)
    rw [φ.ncard_image hC₁.subset_ground, φ.ncard_image hC₂.subset_ground,
      ← PaperLib.Matroid.Iso.circumference_eq φ] at hbound
    exact hbound
  · intro h k
    obtain ⟨α, hα⟩ := h k
    refine ⟨α, fun n M C₁ C₂ hC₁ hC₂ hskew hlink ↦ ?_⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ : M.Iso (M.mapEquiv e) := Matroid.Iso.ofEquiv rfl
    have hbound := hα (ULift.{u} (Fin n)) (M.mapEquiv e)
      ((φ.isCircuit_image_iff hC₁.subset_ground).mpr hC₁)
      ((φ.isCircuit_image_iff hC₂.subset_ground).mpr hC₂)
      ((PaperLib.Matroid.Iso.isSkew_image_iff φ hC₁.subset_ground hC₂.subset_ground).mpr hskew)
      ((PaperLib.Matroid.Iso.isLinked_image_iff φ hC₁.subset_ground hC₂.subset_ground).mpr hlink)
    rw [φ.ncard_image hC₁.subset_ground, φ.ncard_image hC₂.subset_ground,
      ← PaperLib.Matroid.Iso.circumference_eq φ] at hbound
    exact hbound

end Matroid

namespace Papers.arxiv_2406_13861

open Set Matroid

/-! ### 1. Set Relations and Ordered Finite Set Blocks -/

section SetRelations

variable {α : Type*} {U V X Y : Set α}

/-- Strict inclusion comparability `X ⊂ Y ∨ Y ⊂ X` (written $X \subandsup Y$ in the paper). -/
def StrictlyComparable (X Y : Set α) : Prop :=
  X ⊂ Y ∨ Y ⊂ X

/-- Unfolded definition of `StrictlyComparable`. -/
lemma strictlyComparable_def (X Y : Set α) :
    StrictlyComparable X Y ↔ (X ⊂ Y ∨ Y ⊂ X) := Iff.rfl

/-- Logical characterization of `StrictlyComparable`. -/
@[grind =]
lemma strictlyComparable_iff : StrictlyComparable X Y ↔ X ⊂ Y ∨ Y ⊂ X := Iff.rfl

/-- Symmetry of `StrictlyComparable`. -/
lemma StrictlyComparable.symm (h : StrictlyComparable X Y) : StrictlyComparable Y X :=
  Or.symm h

/-- Commutativity equivalence for `StrictlyComparable`. -/
lemma strictlyComparable_comm : StrictlyComparable X Y ↔ StrictlyComparable Y X :=
  or_comm

/-- Strictly comparable sets are distinct. -/
lemma StrictlyComparable.ne (h : StrictlyComparable X Y) : X ≠ Y :=
  h.elim (fun h1 ↦ h1.ne) (fun h2 ↦ h2.ne.symm)

/-- Weak inclusion comparability `X ⊆ Y ∨ Y ⊆ X` (written $X \subandsupeq Y$ in the paper). -/
def Comparable (X Y : Set α) : Prop :=
  X ⊆ Y ∨ Y ⊆ X

/-- Unfolded definition of `Comparable`. -/
lemma comparable_def (X Y : Set α) :
    Comparable X Y ↔ (X ⊆ Y ∨ Y ⊆ X) := Iff.rfl

/-- Logical characterization of `Comparable`. -/
@[grind =]
lemma comparable_iff : Comparable X Y ↔ X ⊆ Y ∨ Y ⊆ X := Iff.rfl

/-- Symmetry of `Comparable`. -/
lemma Comparable.symm (h : Comparable X Y) : Comparable Y X :=
  Or.symm h

/-- Commutativity equivalence for `Comparable`. -/
lemma comparable_comm : Comparable X Y ↔ Comparable Y X :=
  or_comm

/-- Strict comparability implies weak comparability. -/
lemma StrictlyComparable.comparable (h : StrictlyComparable X Y) : Comparable X Y :=
  h.imp (fun h1 ↦ h1.subset) (fun h2 ↦ h2.subset)

/-- Intersecting weakly comparable sets with any set `V` preserves weak comparability. -/
lemma Comparable.inter_right (h : Comparable X Y) (V : Set α) : Comparable (X ∩ V) (Y ∩ V) :=
  h.imp (fun h1 ↦ inter_subset_inter_left V h1) (fun h2 ↦ inter_subset_inter_left V h2)

/-- Intersecting strictly comparable sets with any set `V` yields weakly comparable sets. -/
lemma StrictlyComparable.inter_comparable (h : StrictlyComparable X Y) (V : Set α) :
    Comparable (X ∩ V) (Y ∩ V) :=
  h.comparable.inter_right V

/-- Co-disjointness relative to a ground set `U`: `Disjoint (U \ X) (U \ Y)` (written
$X \bowtie_U Y$ in the paper). -/
def CoDisjointOn (U X Y : Set α) : Prop :=
  Disjoint (U \ X) (U \ Y)

/-- Unfolded definition of `CoDisjointOn`. -/
lemma coDisjointOn_def (U X Y : Set α) :
    CoDisjointOn U X Y ↔ Disjoint (U \ X) (U \ Y) := Iff.rfl

/-- Logical characterization of `CoDisjointOn`. -/
@[grind =]
lemma coDisjointOn_iff : CoDisjointOn U X Y ↔ Disjoint (U \ X) (U \ Y) := Iff.rfl

/-- Symmetry of `CoDisjointOn`. -/
lemma CoDisjointOn.symm (h : CoDisjointOn U X Y) : CoDisjointOn U Y X :=
  Disjoint.symm h

/-- Commutativity equivalence for `CoDisjointOn`. -/
lemma coDisjointOn_comm : CoDisjointOn U X Y ↔ CoDisjointOn U Y X :=
  disjoint_comm

/-- Restricting the ambient ground set `V ⊆ U` preserves co-disjointness and intersections. -/
lemma CoDisjointOn.inter_mono {V : Set α} (hVU : V ⊆ U) (h : CoDisjointOn U X Y) :
    CoDisjointOn V (X ∩ V) (Y ∩ V) := by
  rw [coDisjointOn_iff] at h ⊢
  refine h.mono ?_ ?_ <;>
  · intro z hz
    exact ⟨hVU hz.1, fun hzX ↦ hz.2 ⟨hzX, hz.1⟩⟩

/-- Disjointness or co-disjointness relative to `U` (written $X \parallelbowtie_U Y$ in the
paper). -/
def DisjointOrCoDisjointOn (U X Y : Set α) : Prop :=
  Disjoint X Y ∨ CoDisjointOn U X Y

/-- Unfolded definition of `DisjointOrCoDisjointOn`. -/
lemma disjointOrCoDisjointOn_def (U X Y : Set α) :
    DisjointOrCoDisjointOn U X Y ↔ (Disjoint X Y ∨ CoDisjointOn U X Y) := Iff.rfl

/-- Logical characterization of `DisjointOrCoDisjointOn`. -/
@[grind =]
lemma disjointOrCoDisjointOn_iff :
    DisjointOrCoDisjointOn U X Y ↔ Disjoint X Y ∨ CoDisjointOn U X Y := Iff.rfl

/-- Symmetry of `DisjointOrCoDisjointOn`. -/
lemma DisjointOrCoDisjointOn.symm (h : DisjointOrCoDisjointOn U X Y) :
    DisjointOrCoDisjointOn U Y X :=
  h.imp (fun hd ↦ hd.symm) (fun hc ↦ hc.symm)

/-- Commutativity equivalence for `DisjointOrCoDisjointOn`. -/
lemma disjointOrCoDisjointOn_comm :
    DisjointOrCoDisjointOn U X Y ↔ DisjointOrCoDisjointOn U Y X :=
  ⟨DisjointOrCoDisjointOn.symm, DisjointOrCoDisjointOn.symm⟩

/-- Restricting to any subset `V ⊆ U` preserves `DisjointOrCoDisjointOn`. -/
lemma DisjointOrCoDisjointOn.inter_mono {V : Set α} (hVU : V ⊆ U)
    (h : DisjointOrCoDisjointOn U X Y) :
    DisjointOrCoDisjointOn V (X ∩ V) (Y ∩ V) :=
  h.imp (fun hd ↦ hd.mono inter_subset_left inter_subset_left) (fun hc ↦ hc.inter_mono hVU)

/-- If two subsets of `V` are both comparable and disjoint-or-co-disjoint on `V`, and neither equals
`V`, then one of them is empty. -/
lemma Comparable.eq_empty_or_eq_empty_of_disjointOrCoDisjointOn {A B : Set α}
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hcomp : Comparable A B) (hdc : DisjointOrCoDisjointOn V A B)
    (hAne : A ≠ V) (hBne : B ≠ V) : A = ∅ ∨ B = ∅ := by
  rcases hcomp with hAB | hBA
  · rcases hdc with hdj | hcodj
    · exact Or.inl (disjoint_self.mp (disjoint_of_subset_right hAB hdj))
    · exfalso
      have hsub : V \ B ⊆ V \ A := sdiff_subset_sdiff_right hAB
      have hempty : V \ B = ∅ := disjoint_self.mp (disjoint_of_subset_left hsub hcodj)
      exact hBne (Subset.antisymm hBV (sdiff_eq_empty.mp hempty))
  · rcases hdc with hdj | hcodj
    · exact Or.inr (disjoint_self.mp (disjoint_of_subset_left hBA hdj))
    · exfalso
      have hsub : V \ A ⊆ V \ B := sdiff_subset_sdiff_right hBA
      have hempty : V \ A = ∅ := disjoint_self.mp (disjoint_of_subset_right hsub hcodj)
      exact hAne (Subset.antisymm hAV (sdiff_eq_empty.mp hempty))

end SetRelations

section FinsetOrder

/-- Elementwise strict ordering `U < V` on `Finset`s: every `u ∈ U` is strictly less than every
`v ∈ V`. -/
def FinsetLt {α : Type*} [LT α] (U V : Finset α) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u < v

/-- Unfolded definition of `FinsetLt`. -/
lemma finsetLt_def {α : Type*} [LT α] (U V : Finset α) :
    FinsetLt U V ↔ (∀ u ∈ U, ∀ v ∈ V, u < v) := Iff.rfl

/-- Logical characterization of `FinsetLt`. -/
@[grind =]
lemma finsetLt_iff {α : Type*} [LT α] {U V : Finset α} :
    FinsetLt U V ↔ ∀ u ∈ U, ∀ v ∈ V, u < v := Iff.rfl

/-- Subset monotonicity of `FinsetLt` in both arguments. -/
lemma FinsetLt.mono {α : Type*} [LT α] {U U' V V' : Finset α}
    (h : FinsetLt U V) (hU : U' ⊆ U) (hV : V' ⊆ V) : FinsetLt U' V' :=
  fun u hu v hv ↦ h u (hU hu) v (hV hv)

/-- In a preorder, `FinsetLt U V` implies `Disjoint U V`. -/
lemma FinsetLt.disjoint {α : Type*} [Preorder α] {U V : Finset α} (h : FinsetLt U V) :
    Disjoint U V :=
  Finset.disjoint_left.mpr fun u huU huV ↦ (h u huU u huV).false

/-- Transitivity of `FinsetLt` through a nonempty middle `Finset`. -/
lemma FinsetLt.trans_nonempty {α : Type*} [Preorder α] {U V W : Finset α}
    (hUV : FinsetLt U V) (hVW : FinsetLt V W) (hV : V.Nonempty) : FinsetLt U W := by
  obtain ⟨v, hv⟩ := hV
  exact fun u hu w hw ↦ (hUV u hu v hv).trans (hVW v hv w hw)

/-- Union characterization of `FinsetLt` on the left. -/
lemma finsetLt_union_left {α : Type*} [LT α] [DecidableEq α] {U₁ U₂ V : Finset α} :
    FinsetLt (U₁ ∪ U₂) V ↔ FinsetLt U₁ V ∧ FinsetLt U₂ V := by
  simp only [finsetLt_iff, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun u hu v hv ↦ h u (Or.inl hu) v hv, fun u hu v hv ↦ h u (Or.inr hu) v hv⟩,
    fun ⟨h1, h2⟩ u hu v hv ↦ hu.elim (fun h ↦ h1 u h v hv) (fun h ↦ h2 u h v hv)⟩

/-- Union characterization of `FinsetLt` on the right. -/
lemma finsetLt_union_right {α : Type*} [LT α] [DecidableEq α] {U V₁ V₂ : Finset α} :
    FinsetLt U (V₁ ∪ V₂) ↔ FinsetLt U V₁ ∧ FinsetLt U V₂ := by
  simp only [finsetLt_iff, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun u hu v hv ↦ h u hu v (Or.inl hv), fun u hu v hv ↦ h u hu v (Or.inr hv)⟩,
    fun ⟨h1, h2⟩ u hu v hv ↦ hv.elim (fun h ↦ h1 u hu v h) (fun h ↦ h2 u hu v h)⟩

/-- On nonempty `Finset`s in a linear order, `FinsetLt U V` is equivalent to `U.max' < V.min'`. -/
lemma finsetLt_iff_max'_lt_min' {α : Type*} [LinearOrder α] {U V : Finset α}
    (hU : U.Nonempty) (hV : V.Nonempty) :
    FinsetLt U V ↔ U.max' hU < V.min' hV := by
  rw [finsetLt_iff]
  refine ⟨fun h ↦ h _ (Finset.max'_mem U hU) _ (Finset.min'_mem V hV), fun h u hu v hv ↦ ?_⟩
  exact (Finset.le_max' U u hu).trans_lt (h.trans_le (Finset.min'_le V v hv))

end FinsetOrder

/-! ### 2. Conjectures Stated in Section 1 -/

section Conjectures

/-- Universe-polymorphic characterization of Smith's 1984 Longest Cycle Conjecture (Section 1,
lines 303–305) via canonical `SimpleGraph.SmithLongestCycleConjecture`. -/
theorem smithLongestCycleConjecture_iff_paper.{u} :
    SimpleGraph.SmithLongestCycleConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V) {k : ℕ}, 2 ≤ k → G.IsVertexConnected k →
        ∀ ⦃a b : V⦄ {p : G.Walk a a} {q : G.Walk b b},
          G.IsLongestCycle p → G.IsLongestCycle q →
            k ≤ {x : V | x ∈ p.support ∧ x ∈ q.support}.ncard :=
  SimpleGraph.smithLongestCycleConjecture_iff_univ.{u}

/-- Universe-polymorphic characterization of McGuinness's Skew Circuit Circumference Conjecture
(Conjecture 1.2, lines 329–332) via canonical
`Matroid.SkewCircuitCircumferenceConjecture`. -/
theorem skewCircuitCircumferenceConjecture_iff_paper.{u} :
    Matroid.SkewCircuitCircumferenceConjecture ↔
      ∀ k : ℕ, ∃ α : ℕ, ∀ (V : Type u) [Finite V] (M : Matroid V) {C₁ C₂ : Set V},
        M.IsCircuit C₁ → M.IsCircuit C₂ → M.IsSkew C₁ C₂ → M.IsLinked α C₁ C₂ →
          C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference :=
  Matroid.skewCircuitCircumferenceConjecture_iff_univ.{u}

end Conjectures

/-! ### 3. Proof Overview Scenarios S1 and S2 -/

section Scenarios

variable {α : Type*}

/-- **Scenario S1** (Section 2, line 367): there exists a cycle `C` of `M` such that `C ∆ C₁` and
`C ∆ C₂` are circuits of `M` and `2 * |C \ (C₁ ∪ C₂)| ≥ k`. -/
def ScenarioS1 (M : Matroid α) (C₁ C₂ : Set α) (k : ℕ) : Prop :=
  ∃ C : Set α, M.IsCycle C ∧ M.IsCircuit (symmDiff C C₁) ∧ M.IsCircuit (symmDiff C C₂) ∧
    k ≤ 2 * (C \ (C₁ ∪ C₂)).ncard

/-- Unfolded definition of `ScenarioS1`. -/
lemma scenarioS1_def (M : Matroid α) (C₁ C₂ : Set α) (k : ℕ) :
    ScenarioS1 M C₁ C₂ k ↔
      ∃ C : Set α, M.IsCycle C ∧ M.IsCircuit (symmDiff C C₁) ∧ M.IsCircuit (symmDiff C C₂) ∧
        k ≤ 2 * (C \ (C₁ ∪ C₂)).ncard := Iff.rfl

/-- Logical characterization of `ScenarioS1`. -/
lemma scenarioS1_iff {M : Matroid α} {C₁ C₂ : Set α} {k : ℕ} :
    ScenarioS1 M C₁ C₂ k ↔
      ∃ C : Set α, M.IsCycle C ∧ M.IsCircuit (symmDiff C C₁) ∧ M.IsCircuit (symmDiff C C₂) ∧
        k ≤ 2 * (C \ (C₁ ∪ C₂)).ncard := Iff.rfl

/-- **Scenario S2** (Section 2, line 368): there exist disjoint cycles `C₁'` and `C₂'` of `M` such
that `(C₁ ∆ C₂) ∆ C₁'` and `(C₁ ∆ C₂) ∆ C₂'` are circuits of `M` and
`|(C₁ ∪ C₂) ∆ (C₁' ∪ C₂')| ≥ k`. -/
def ScenarioS2 (M : Matroid α) (C₁ C₂ : Set α) (k : ℕ) : Prop :=
  ∃ C₁' C₂' : Set α, Disjoint C₁' C₂' ∧ M.IsCycle C₁' ∧ M.IsCycle C₂' ∧
    M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₁') ∧
    M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₂') ∧
    k ≤ (symmDiff (C₁ ∪ C₂) (C₁' ∪ C₂')).ncard

/-- Unfolded definition of `ScenarioS2`. -/
lemma scenarioS2_def (M : Matroid α) (C₁ C₂ : Set α) (k : ℕ) :
    ScenarioS2 M C₁ C₂ k ↔
      ∃ C₁' C₂' : Set α, Disjoint C₁' C₂' ∧ M.IsCycle C₁' ∧ M.IsCycle C₂' ∧
        M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₁') ∧
        M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₂') ∧
        k ≤ (symmDiff (C₁ ∪ C₂) (C₁' ∪ C₂')).ncard := Iff.rfl

/-- Logical characterization of `ScenarioS2`. -/
lemma scenarioS2_iff {M : Matroid α} {C₁ C₂ : Set α} {k : ℕ} :
    ScenarioS2 M C₁ C₂ k ↔
      ∃ C₁' C₂' : Set α, Disjoint C₁' C₂' ∧ M.IsCycle C₁' ∧ M.IsCycle C₂' ∧
        M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₁') ∧
        M.IsCircuit (symmDiff (symmDiff C₁ C₂) C₂') ∧
        k ≤ (symmDiff (C₁ ∪ C₂) (C₁' ∪ C₂')).ncard := Iff.rfl

/-- Exact symmetric-difference cardinality identity underlying Scenario S1 (Section 2, line 377):
for finite sets `C, C₁, C₂` with `Disjoint C₁ C₂`,
`|C ∆ C₁| + |C ∆ C₂| = |C₁| + |C₂| + 2 * |C \ (C₁ ∪ C₂)|`. -/
theorem ncard_symmDiff_add_ncard_symmDiff_eq {C C₁ C₂ : Set α}
    (hC : C.Finite) (hC₁ : C₁.Finite) (hC₂ : C₂.Finite) (hdj : Disjoint C₁ C₂) :
    (symmDiff C C₁).ncard + (symmDiff C C₂).ncard =
      C₁.ncard + C₂.ncard + 2 * (C \ (C₁ ∪ C₂)).ncard := by
  classical
  let FC := hC.toFinset
  let FC₁ := hC₁.toFinset
  let FC₂ := hC₂.toFinset
  have hdjF : Disjoint FC₁ FC₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdj.le_bot ⟨(Finite.mem_toFinset hC₁).mp hx1, (Finite.mem_toFinset hC₂).mp hx2⟩
  have hsd1 : symmDiff C C₁ = ((symmDiff FC FC₁ : Finset α) : Set α) := by
    ext x; simp [FC, FC₁, mem_symmDiff]
  have hsd2 : symmDiff C C₂ = ((symmDiff FC FC₂ : Finset α) : Set α) := by
    ext x; simp [FC, FC₂, mem_symmDiff]
  have hsdiff : C \ (C₁ ∪ C₂) = ((FC \ (FC₁ ∪ FC₂) : Finset α) : Set α) := by
    ext x; simp [FC, FC₁, FC₂]
  have hc1 : C₁ = (FC₁ : Set α) := (Finite.coe_toFinset hC₁).symm
  have hc2 : C₂ = (FC₂ : Set α) := (Finite.coe_toFinset hC₂).symm
  rw [hsd1, hsd2, hsdiff, hc1, hc2]
  simp only [ncard_coe_finset]
  let U := FC ∪ FC₁ ∪ FC₂
  have hsum : ∀ A : Finset α, A ⊆ U → A.card = ∑ x ∈ U, if x ∈ A then 1 else 0 := by
    intro A hAU
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU, Nat.cast_id]
  rw [hsum (symmDiff FC FC₁) (by intro x; simp [U, Finset.mem_symmDiff]; tauto),
    hsum (symmDiff FC FC₂) (by intro x; simp [U, Finset.mem_symmDiff]; tauto),
    hsum FC₁ (by intro x hx; simp [U, hx]),
    hsum FC₂ (by intro x hx; simp [U, hx]),
    hsum (FC \ (FC₁ ∪ FC₂)) (by intro x hx; simp only [Finset.mem_sdiff] at hx; simp [U, hx.1])]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx1 : x ∈ FC₁
  · have hx2 : x ∉ FC₂ := Finset.disjoint_left.mp hdjF hx1
    by_cases hxC : x ∈ FC <;> simp [Finset.mem_symmDiff, hxC, hx1, hx2]
  · by_cases hx2 : x ∈ FC₂ <;> by_cases hxC : x ∈ FC <;>
      simp [Finset.mem_symmDiff, hxC, hx1, hx2]

/-- Exact symmetric-difference cardinality identity underlying Scenario S2 (Section 2, line 377):
for finite sets `W, C₁', C₂'` with `Disjoint C₁' C₂'`,
`|W ∆ C₁'| + |W ∆ C₂'| = |W| + |W ∆ (C₁' ∪ C₂')|`. -/
theorem ncard_symmDiff_union_disjoint_eq {W C₁' C₂' : Set α}
    (hW : W.Finite) (hC₁' : C₁'.Finite) (hC₂' : C₂'.Finite) (hdj : Disjoint C₁' C₂') :
    (symmDiff W C₁').ncard + (symmDiff W C₂').ncard =
      W.ncard + (symmDiff W (C₁' ∪ C₂')).ncard := by
  classical
  let FW := hW.toFinset
  let F₁ := hC₁'.toFinset
  let F₂ := hC₂'.toFinset
  have hdjF : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdj.le_bot ⟨(Finite.mem_toFinset hC₁').mp hx1, (Finite.mem_toFinset hC₂').mp hx2⟩
  have hsd1 : symmDiff W C₁' = ((symmDiff FW F₁ : Finset α) : Set α) := by
    ext x; simp [FW, F₁, mem_symmDiff]
  have hsd2 : symmDiff W C₂' = ((symmDiff FW F₂ : Finset α) : Set α) := by
    ext x; simp [FW, F₂, mem_symmDiff]
  have hsdu : symmDiff W (C₁' ∪ C₂') = ((symmDiff FW (F₁ ∪ F₂) : Finset α) : Set α) := by
    ext x; simp [FW, F₁, F₂, mem_symmDiff]
  have hw : W = (FW : Set α) := (Finite.coe_toFinset hW).symm
  rw [hsd1, hsd2, hsdu, hw]
  simp only [ncard_coe_finset]
  let U := FW ∪ F₁ ∪ F₂
  have hsum : ∀ A : Finset α, A ⊆ U → A.card = ∑ x ∈ U, if x ∈ A then 1 else 0 := by
    intro A hAU
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU, Nat.cast_id]
  rw [hsum (symmDiff FW F₁) (by intro x; simp [U, Finset.mem_symmDiff]; tauto),
    hsum (symmDiff FW F₂) (by intro x; simp [U, Finset.mem_symmDiff]; tauto),
    hsum FW (by intro x hx; simp [U, hx]),
    hsum (symmDiff FW (F₁ ∪ F₂)) (by intro x; simp [U, Finset.mem_symmDiff]; tauto)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx1 : x ∈ F₁
  · have hx2 : x ∉ F₂ := Finset.disjoint_left.mp hdjF hx1
    by_cases hxW : x ∈ FW <;> simp [Finset.mem_symmDiff, hxW, hx1, hx2]
  · by_cases hx2 : x ∈ F₂ <;> by_cases hxW : x ∈ FW <;>
      simp [Finset.mem_symmDiff, hxW, hx1, hx2]

/-- Circumference bound from Scenario S1 (Section 2, line 377). -/
theorem ScenarioS1.circumference_bound {M : Matroid α} [M.Finite] {C₁ C₂ : Set α} {k : ℕ}
    (hC₁ : C₁ ⊆ M.E) (hC₂ : C₂ ⊆ M.E) (hdj : Disjoint C₁ C₂) (hS1 : ScenarioS1 M C₁ C₂ k) :
    C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference := by
  obtain ⟨C, hCcyc, hK₁, hK₂, hk⟩ := hS1
  have h1 := PaperLib.Matroid.IsCircuit.ncard_le_circumference hK₁
  have h2 := PaperLib.Matroid.IsCircuit.ncard_le_circumference hK₂
  have hid := ncard_symmDiff_add_ncard_symmDiff_eq hCcyc.finite
    (M.ground_finite.subset hC₁) (M.ground_finite.subset hC₂) hdj
  omega

/-- Circumference bound from Scenario S2 (Section 2, line 377). -/
theorem ScenarioS2.circumference_bound {M : Matroid α} [M.Finite] {C₁ C₂ : Set α} {k : ℕ}
    (hC₁ : C₁ ⊆ M.E) (hC₂ : C₂ ⊆ M.E) (hdj : Disjoint C₁ C₂) (hS2 : ScenarioS2 M C₁ C₂ k) :
    C₁.ncard + C₂.ncard + k ≤ 2 * M.circumference := by
  obtain ⟨C₁', C₂', hdj', hC₁'cyc, hC₂'cyc, hK₁, hK₂, hk⟩ := hS2
  have h1 := PaperLib.Matroid.IsCircuit.ncard_le_circumference hK₁
  have h2 := PaperLib.Matroid.IsCircuit.ncard_le_circumference hK₂
  have hC₁fin := M.ground_finite.subset hC₁
  have hC₂fin := M.ground_finite.subset hC₂
  have hUeq : symmDiff C₁ C₂ = C₁ ∪ C₂ := hdj.symmDiff_eq_sup
  rw [hUeq] at h1 h2
  have hid := ncard_symmDiff_union_disjoint_eq (hC₁fin.union hC₂fin) hC₁'cyc.finite hC₂'cyc.finite
    hdj'
  have hunion : (C₁ ∪ C₂).ncard = C₁.ncard + C₂.ncard := ncard_union_eq hdj hC₁fin hC₂fin
  omega

end Scenarios

/-! ### 4. Reduced Binary Minor Configuration and Chord Circuits -/

section ReducedChordSystem

/-- A reduced binary matroid minor configuration $(N, C_1, C_2, \{x_1, \dots, x_t\},
\{D_1, \dots, D_t\})$ as constructed in Subsections 3.1–3.2 (lines 444–484):
`N` is a finite binary matroid on disjoint union `C₁ ∪ C₂ ∪ range x`, where `C₁` and `C₂` are
disjoint skew circuits, `Cᵢ` is the unique circuit of `N` inside `Cᵢ ∪ range x`, and each `D i`
is a circuit of `N` satisfying `x i ∈ D i ⊆ insert (x i) (C₁ ∪ C₂)`. -/
structure ReducedChordSystem (α : Type*) (t : ℕ) where
  /-- The underlying reduced matroid `N`. -/
  N : Matroid α
  /-- Finiteness of `N`. -/
  isFinite : N.Finite
  /-- Binary representability of `N`. -/
  isBinary : N.IsBinary
  /-- First skew circuit `C₁`. -/
  C₁ : Set α
  /-- Second skew circuit `C₂`. -/
  C₂ : Set α
  /-- `C₁` is a circuit of `N`. -/
  isCircuit_C₁ : N.IsCircuit C₁
  /-- `C₂` is a circuit of `N`. -/
  isCircuit_C₂ : N.IsCircuit C₂
  /-- `C₁` and `C₂` are disjoint. -/
  disjoint_circuits : Disjoint C₁ C₂
  /-- `C₁` and `C₂` are skew in `N`. -/
  isSkew_circuits : N.IsSkew C₁ C₂
  /-- Enumeration `x : Fin t ↪ α` of `X = E(N) \ (C₁ ∪ C₂)`. -/
  x : Fin t ↪ α
  /-- Ground-set decomposition `N.E = C₁ ∪ C₂ ∪ range x`. -/
  ground_eq : N.E = C₁ ∪ C₂ ∪ Set.range x
  /-- `C₁ ∪ C₂` is disjoint from `range x`. -/
  disjoint_X : Disjoint (C₁ ∪ C₂) (Set.range x)
  /-- Observation 3.4 for `C₁`: `C₁` is the unique circuit of `N` contained in `C₁ ∪ range x`. -/
  only_circuit_C₁ : ∀ K, N.IsCircuit K → K ⊆ C₁ ∪ Set.range x → K = C₁
  /-- Observation 3.4 for `C₂`: `C₂` is the unique circuit of `N` contained in `C₂ ∪ range x`. -/
  only_circuit_C₂ : ∀ K, N.IsCircuit K → K ⊆ C₂ ∪ Set.range x → K = C₂
  /-- Chosen fundamental chord circuits `D i` (`i ∈ Fin t`). -/
  D : Fin t → Set α
  /-- Each `D i` is a circuit of `N`. -/
  isCircuit_D : ∀ i, N.IsCircuit (D i)
  /-- Each `D i` contains `x i`. -/
  mem_D : ∀ i, x i ∈ D i
  /-- Each `D i` is contained in `insert (x i) (C₁ ∪ C₂)`. -/
  D_subset : ∀ i, D i ⊆ insert (x i) (C₁ ∪ C₂)

namespace ReducedChordSystem

variable {α : Type*} {t : ℕ} (S : ReducedChordSystem α t)

/-- Automatic `Matroid.Finite` instance on `S.N`. -/
instance instMatroidFinite : S.N.Finite := S.isFinite

/-- The set `X = {x₁, …, xₜ} = range S.x` of elements outside `C₁ ∪ C₂`. -/
def setX : Set α := Set.range S.x

/-- Unfolded definition of `ReducedChordSystem.setX`. -/
lemma setX_def : S.setX = Set.range S.x := by rfl

/-- Membership in `S.setX`. -/
@[simp]
lemma mem_setX_iff {e : α} : e ∈ S.setX ↔ ∃ i : Fin t, S.x i = e := Iff.rfl

/-- Cardinality of `S.setX` equals `t`. -/
@[simp]
lemma ncard_setX : S.setX.ncard = t := by
  rw [setX_def, ncard_range_of_injective S.x.injective, Nat.card_fin]

/-- `S.C₁` is disjoint from `S.setX`. -/
lemma disjoint_C₁_setX : Disjoint S.C₁ S.setX :=
  S.disjoint_X.mono_left subset_union_left

/-- `S.C₂` is disjoint from `S.setX`. -/
lemma disjoint_C₂_setX : Disjoint S.C₂ S.setX :=
  S.disjoint_X.mono_left subset_union_right

/-- For each `i : Fin t`, `S.D i ∩ S.setX = {S.x i}`. -/
lemma D_inter_setX (i : Fin t) : S.D i ∩ S.setX = {S.x i} := by
  ext e
  simp only [mem_inter_iff, mem_setX_iff, mem_singleton_iff]
  constructor
  · rintro ⟨heD, j, rfl⟩
    rcases S.D_subset i heD with heq | hC
    · exact heq
    · exact False.elim (S.disjoint_X.le_bot ⟨hC, j, rfl⟩)
  · rintro rfl
    exact ⟨S.mem_D i, i, rfl⟩

/-- The indexed symmetric-difference cycle $D_I = \sum_{i \in I} D_i$ (`L478`). -/
noncomputable def cycleD (I : Finset (Fin t)) : Set α :=
  Set.finsetSymmDiff I S.D

/-- Unfolded definition of `ReducedChordSystem.cycleD`. -/
lemma cycleD_def (I : Finset (Fin t)) : S.cycleD I = Set.finsetSymmDiff I S.D := by rfl

/-- `S.cycleD ∅ = ∅`. -/
@[simp]
lemma cycleD_empty : S.cycleD ∅ = ∅ := by
  rw [cycleD_def, Set.finsetSymmDiff_empty]

/-- `S.cycleD {i} = S.D i`. -/
@[simp]
lemma cycleD_singleton (i : Fin t) : S.cycleD {i} = S.D i := by
  rw [cycleD_def, Set.finsetSymmDiff_singleton]

/-- `S.cycleD` distributes over symmetric difference of index `Finset`s. -/
lemma cycleD_symmDiff (I J : Finset (Fin t)) :
    S.cycleD (symmDiff I J) = symmDiff (S.cycleD I) (S.cycleD J) := by
  rw [cycleD_def, cycleD_def, cycleD_def, Set.finsetSymmDiff_symmDiff]

/-- `S.cycleD` turns a disjoint union of index `Finset`s into symmetric difference. -/
lemma cycleD_union_disjoint {I J : Finset (Fin t)} (hdj : Disjoint I J) :
    S.cycleD (I ∪ J) = symmDiff (S.cycleD I) (S.cycleD J) := by
  rw [cycleD_def, cycleD_def, cycleD_def, Set.finsetSymmDiff_union_disjoint hdj]

/-- Every `S.cycleD I` is a cycle of `S.N`. -/
theorem cycleD_isCycle (I : Finset (Fin t)) : S.N.IsCycle (S.cycleD I) :=
  Matroid.IsCycle.finsetSymmDiff S.isBinary fun i _ ↦ (S.isCircuit_D i).isCycle

/-- Exact intersection of `S.cycleD I` with `S.setX`: `S.cycleD I ∩ S.setX = S.x '' I`. -/
theorem cycleD_inter_setX (I : Finset (Fin t)) :
    S.cycleD I ∩ S.setX = S.x '' (I : Set (Fin t)) := by
  classical
  rw [cycleD_def, Set.finsetSymmDiff_inter_right]
  ext e
  rw [Set.mem_finsetSymmDiff_iff_of_decidable]
  simp only [mem_image, Finset.mem_coe]
  have hcongr : ∀ i, (e ∈ S.D i ∩ S.setX) ↔ e = S.x i := by
    intro i; rw [S.D_inter_setX i, mem_singleton_iff]
  have hfeq : (I.filter fun i ↦ e ∈ S.D i ∩ S.setX) = I.filter fun i ↦ e = S.x i :=
    Finset.filter_congr fun i _ ↦ hcongr i
  rw [hfeq]
  constructor
  · intro hodd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hodd.pos
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.1, hi.2.symm⟩
  · rintro ⟨i, hiI, rfl⟩
    have hfilt : (I.filter fun j ↦ S.x i = S.x j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ S.x.injective h.symm, fun h ↦ ⟨h ▸ hiI, congrArg S.x h.symm⟩⟩
    rw [hfilt, Finset.card_singleton]
    exact odd_one

/-- Cardinality of `S.cycleD I ∩ S.setX` equals `I.card`. -/
theorem ncard_cycleD_inter_setX (I : Finset (Fin t)) :
    (S.cycleD I ∩ S.setX).ncard = I.card := by
  rw [S.cycleD_inter_setX, ncard_image_of_injective _ S.x.injective, ncard_coe_finset]

/-- Intersection $D_I^1 = D_I \cap C_1$ (`L470`). -/
noncomputable def partD₁ (I : Finset (Fin t)) : Set α :=
  S.cycleD I ∩ S.C₁

/-- Unfolded definition of `ReducedChordSystem.partD₁`. -/
lemma partD₁_def (I : Finset (Fin t)) : S.partD₁ I = S.cycleD I ∩ S.C₁ := by rfl

/-- `S.partD₁` is a subset of `S.C₁`. -/
lemma partD₁_subset (I : Finset (Fin t)) : S.partD₁ I ⊆ S.C₁ :=
  inter_subset_right

/-- `S.partD₁ ∅ = ∅`. -/
@[simp]
lemma partD₁_empty : S.partD₁ ∅ = ∅ := by
  rw [partD₁_def, cycleD_empty, empty_inter]

/-- `S.partD₁ {i} = S.D i ∩ S.C₁`. -/
@[simp]
lemma partD₁_singleton (i : Fin t) : S.partD₁ {i} = S.D i ∩ S.C₁ := by
  rw [partD₁_def, cycleD_singleton]

/-- `S.partD₁` distributes over symmetric difference of index `Finset`s. -/
lemma partD₁_symmDiff (I J : Finset (Fin t)) :
    S.partD₁ (symmDiff I J) = symmDiff (S.partD₁ I) (S.partD₁ J) := by
  rw [partD₁_def, partD₁_def, partD₁_def, cycleD_symmDiff]
  ext e; simp only [mem_inter_iff, mem_symmDiff]; tauto

/-- `S.partD₁` turns a disjoint union into symmetric difference. -/
lemma partD₁_union_disjoint {I J : Finset (Fin t)} (hdj : Disjoint I J) :
    S.partD₁ (I ∪ J) = symmDiff (S.partD₁ I) (S.partD₁ J) := by
  rw [← hdj.symmDiff_eq_sup, partD₁_symmDiff]

/-- Intersection $D_I^2 = D_I \cap C_2$ (`L470`). -/
noncomputable def partD₂ (I : Finset (Fin t)) : Set α :=
  S.cycleD I ∩ S.C₂

/-- Unfolded definition of `ReducedChordSystem.partD₂`. -/
lemma partD₂_def (I : Finset (Fin t)) : S.partD₂ I = S.cycleD I ∩ S.C₂ := by rfl

/-- `S.partD₂` is a subset of `S.C₂`. -/
lemma partD₂_subset (I : Finset (Fin t)) : S.partD₂ I ⊆ S.C₂ :=
  inter_subset_right

/-- `S.partD₂ ∅ = ∅`. -/
@[simp]
lemma partD₂_empty : S.partD₂ ∅ = ∅ := by
  rw [partD₂_def, cycleD_empty, empty_inter]

/-- `S.partD₂ {i} = S.D i ∩ S.C₂`. -/
@[simp]
lemma partD₂_singleton (i : Fin t) : S.partD₂ {i} = S.D i ∩ S.C₂ := by
  rw [partD₂_def, cycleD_singleton]

/-- `S.partD₂` distributes over symmetric difference of index `Finset`s. -/
lemma partD₂_symmDiff (I J : Finset (Fin t)) :
    S.partD₂ (symmDiff I J) = symmDiff (S.partD₂ I) (S.partD₂ J) := by
  rw [partD₂_def, partD₂_def, partD₂_def, cycleD_symmDiff]
  ext e; simp only [mem_inter_iff, mem_symmDiff]; tauto

/-- `S.partD₂` turns a disjoint union into symmetric difference. -/
lemma partD₂_union_disjoint {I J : Finset (Fin t)} (hdj : Disjoint I J) :
    S.partD₂ (I ∪ J) = symmDiff (S.partD₂ I) (S.partD₂ J) := by
  rw [← hdj.symmDiff_eq_sup, partD₂_symmDiff]

/-- Decomposition of `S.cycleD I` across `C₁`, `C₂`, and `X`. -/
lemma cycleD_eq_parts (I : Finset (Fin t)) :
    S.cycleD I = S.partD₁ I ∪ S.partD₂ I ∪ S.x '' (I : Set (Fin t)) := by
  have hsub := (S.cycleD_isCycle I).subset_ground
  rw [S.ground_eq] at hsub
  rw [← S.cycleD_inter_setX I, partD₁_def, partD₂_def, setX_def]
  ext e
  simp only [mem_union, mem_inter_iff]
  exact ⟨fun he ↦ by rcases hsub he with (h1 | h2) | hx <;> tauto,
    fun h ↦ by rcases h with (⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩ <;> exact he⟩

/-- The cycles of `S.N` contained in `S.C₁ ∪ S.C₂` are precisely `∅`, `S.C₁`, `S.C₂`, and
`S.C₁ ∪ S.C₂`. -/
theorem isCycle_subset_circuits_iff {H : Set α} :
    S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ↔
      H = ∅ ∨ H = S.C₁ ∨ H = S.C₂ ∨ H = S.C₁ ∪ S.C₂ :=
  Matroid.isCycle_subset_two_disjoint_circuits_iff S.isCircuit_C₁ S.isCircuit_C₂
    S.disjoint_circuits fun _ hK hsub ↦
      PaperLib.Matroid.IsSkew.eq_or_eq_of_isCircuit_subset_union S.isCircuit_C₁ S.isCircuit_C₂
        S.isSkew_circuits hK hsub

/-- Helper: no cycle of `S.N` contained in `S.C₁ ∪ S.setX` or `S.C₂ ∪ S.setX` can meet `S.setX`. -/
private lemma disjoint_setX_of_isCycle_subset_C₁ {W : Set α}
    (hW : S.N.IsCycle W) (hsub : W ⊆ S.C₁ ∪ S.setX) : Disjoint W S.setX := by
  rw [Set.disjoint_left]
  intro e heW heX
  obtain ⟨𝒞, -, h𝒞circ, h𝒞eq⟩ := Matroid.isCycle_iff.mp hW
  rw [← h𝒞eq, mem_sUnion] at heW
  obtain ⟨K, hKmem, heK⟩ := heW
  have hKsub : K ⊆ S.C₁ ∪ S.setX :=
    (subset_sUnion_of_mem hKmem).trans (h𝒞eq.subset.trans hsub)
  have hKeq : K = S.C₁ := S.only_circuit_C₁ K (h𝒞circ K hKmem) hKsub
  exact S.disjoint_C₁_setX.le_bot ⟨hKeq ▸ heK, heX⟩

/-- Helper: no cycle of `S.N` contained in `S.C₂ ∪ S.setX` can meet `S.setX`. -/
private lemma disjoint_setX_of_isCycle_subset_C₂ {W : Set α}
    (hW : S.N.IsCycle W) (hsub : W ⊆ S.C₂ ∪ S.setX) : Disjoint W S.setX := by
  rw [Set.disjoint_left]
  intro e heW heX
  obtain ⟨𝒞, -, h𝒞circ, h𝒞eq⟩ := Matroid.isCycle_iff.mp hW
  rw [← h𝒞eq, mem_sUnion] at heW
  obtain ⟨K, hKmem, heK⟩ := heW
  have hKsub : K ⊆ S.C₂ ∪ S.setX :=
    (subset_sUnion_of_mem hKmem).trans (h𝒞eq.subset.trans hsub)
  have hKeq : K = S.C₂ := S.only_circuit_C₂ K (h𝒞circ K hKmem) hKsub
  exact S.disjoint_C₂_setX.le_bot ⟨hKeq ▸ heK, heX⟩

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₁`: for nonempty `I`, `D_I^1` is
nonempty. -/
theorem partD₁_nonempty {I : Finset (Fin t)} (hI : I.Nonempty) : (S.partD₁ I).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsub : S.cycleD I ⊆ S.C₂ ∪ S.setX := by
    rw [S.cycleD_eq_parts I, hempty, empty_union, setX_def]
    exact union_subset_union (S.partD₂_subset I) (image_subset_range _ _)
  have hdj := S.disjoint_setX_of_isCycle_subset_C₂ (S.cycleD_isCycle I) hsub
  obtain ⟨i, hi⟩ := hI
  have hx : S.x i ∈ S.cycleD I ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    exact ⟨i, hi, rfl⟩
  exact hdj.le_bot hx

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₂`: for nonempty `I`, `D_I^2` is
nonempty. -/
theorem partD₂_nonempty {I : Finset (Fin t)} (hI : I.Nonempty) : (S.partD₂ I).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsub : S.cycleD I ⊆ S.C₁ ∪ S.setX := by
    rw [S.cycleD_eq_parts I, hempty, union_empty, setX_def]
    exact union_subset_union (S.partD₁_subset I) (image_subset_range _ _)
  have hdj := S.disjoint_setX_of_isCycle_subset_C₁ (S.cycleD_isCycle I) hsub
  obtain ⟨i, hi⟩ := hI
  have hx : S.x i ∈ S.cycleD I ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    exact ⟨i, hi, rfl⟩
  exact hdj.le_bot hx

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₁`: for nonempty `I`, `D_I^1 ⊂ C₁`. -/
theorem partD₁_ssubset {I : Finset (Fin t)} (hI : I.Nonempty) : S.partD₁ I ⊂ S.C₁ := by
  refine ssubset_of_subset_of_ne (S.partD₁_subset I) fun heq ↦ ?_
  have hWcyc : S.N.IsCycle (symmDiff (S.cycleD I) S.C₁) :=
    (S.cycleD_isCycle I).symmDiff S.isCircuit_C₁.isCycle S.isBinary
  have hWsub : symmDiff (S.cycleD I) S.C₁ ⊆ S.C₂ ∪ S.setX := by
    intro e he
    have hground := hWcyc.subset_ground he
    rw [S.ground_eq, ← setX_def] at hground
    rcases hground with (heC₁ | heC₂) | heX
    · exfalso
      have heD : e ∈ S.cycleD I := ((heq ▸ heC₁ : e ∈ S.partD₁ I).1)
      simp only [mem_symmDiff, heD, heC₁, not_true_eq_false, and_false, or_self] at he
    · exact Or.inl heC₂
    · exact Or.inr heX
  have hdj := S.disjoint_setX_of_isCycle_subset_C₂ hWcyc hWsub
  obtain ⟨i, hi⟩ := hI
  have hxD : S.x i ∈ S.cycleD I ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    exact ⟨i, hi, rfl⟩
  have hxnotC₁ : S.x i ∉ S.C₁ := fun h ↦ S.disjoint_C₁_setX.le_bot ⟨h, hxD.2⟩
  exact hdj.le_bot ⟨Or.inl ⟨hxD.1, hxnotC₁⟩, hxD.2⟩

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₂`: for nonempty `I`, `D_I^2 ⊂ C₂`. -/
theorem partD₂_ssubset {I : Finset (Fin t)} (hI : I.Nonempty) : S.partD₂ I ⊂ S.C₂ := by
  refine ssubset_of_subset_of_ne (S.partD₂_subset I) fun heq ↦ ?_
  have hWcyc : S.N.IsCycle (symmDiff (S.cycleD I) S.C₂) :=
    (S.cycleD_isCycle I).symmDiff S.isCircuit_C₂.isCycle S.isBinary
  have hWsub : symmDiff (S.cycleD I) S.C₂ ⊆ S.C₁ ∪ S.setX := by
    intro e he
    have hground := hWcyc.subset_ground he
    rw [S.ground_eq, ← setX_def] at hground
    rcases hground with (heC₁ | heC₂) | heX
    · exact Or.inl heC₁
    · exfalso
      have heD : e ∈ S.cycleD I := ((heq ▸ heC₂ : e ∈ S.partD₂ I).1)
      simp only [mem_symmDiff, heD, heC₂, not_true_eq_false, and_false, or_self] at he
    · exact Or.inr heX
  have hdj := S.disjoint_setX_of_isCycle_subset_C₁ hWcyc hWsub
  obtain ⟨i, hi⟩ := hI
  have hxD : S.x i ∈ S.cycleD I ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    exact ⟨i, hi, rfl⟩
  have hxnotC₂ : S.x i ∉ S.C₂ := fun h ↦ S.disjoint_C₂_setX.le_bot ⟨h, hxD.2⟩
  exact hdj.le_bot ⟨Or.inl ⟨hxD.1, hxnotC₂⟩, hxD.2⟩

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₁`: for nonempty `I`, no nonempty
cycle of `S.N` in `C₁ ∪ C₂` is contained in `D_I ∆ C₁`. -/
theorem no_nonempty_cycle_subset_symmDiff_C₁ {I : Finset (Fin t)} (hI : I.Nonempty)
    {H : Set α} (hHcyc : S.N.IsCycle H) (hHsub : H ⊆ S.C₁ ∪ S.C₂) (hHne : H.Nonempty) :
    ¬ H ⊆ symmDiff (S.cycleD I) S.C₁ := by
  intro hsub
  have hcases := S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩
  have hor : S.C₁ ⊆ H ∨ S.C₂ ⊆ H := by
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (not_nonempty_empty hHne)
    · exact Or.inl Subset.rfl
    · exact Or.inr Subset.rfl
    · exact Or.inl subset_union_left
  rcases hor with hC₁H | hC₂H
  · obtain ⟨e, heD, heC₁⟩ := S.partD₁_nonempty hI
    have he := hsub (hC₁H heC₁)
    simp only [mem_symmDiff, heD, heC₁, not_true_eq_false, and_false, or_self] at he
  · have hC₂sub : S.C₂ ⊆ S.partD₂ I := by
      intro e heC₂
      have henotC₁ : e ∉ S.C₁ := fun h ↦ S.disjoint_circuits.le_bot ⟨h, heC₂⟩
      have he := hsub (hC₂H heC₂)
      simp only [mem_symmDiff, henotC₁, not_false_eq_true, and_true, false_and, or_false] at he
      exact ⟨he, heC₂⟩
    exact (S.partD₂_ssubset hI).not_subset hC₂sub

/-- Observation 3.6 (`\label{obs-noempty}`, line 481) for `C₂`: for nonempty `I`, no nonempty
cycle of `S.N` in `C₁ ∪ C₂` is contained in `D_I ∆ C₂`. -/
theorem no_nonempty_cycle_subset_symmDiff_C₂ {I : Finset (Fin t)} (hI : I.Nonempty)
    {H : Set α} (hHcyc : S.N.IsCycle H) (hHsub : H ⊆ S.C₁ ∪ S.C₂) (hHne : H.Nonempty) :
    ¬ H ⊆ symmDiff (S.cycleD I) S.C₂ := by
  intro hsub
  have hcases := S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩
  have hor : S.C₁ ⊆ H ∨ S.C₂ ⊆ H := by
    rcases hcases with rfl | rfl | rfl | rfl
    · exact False.elim (not_nonempty_empty hHne)
    · exact Or.inl Subset.rfl
    · exact Or.inr Subset.rfl
    · exact Or.inl subset_union_left
  rcases hor with hC₁H | hC₂H
  · have hC₁sub : S.C₁ ⊆ S.partD₁ I := by
      intro e heC₁
      have henotC₂ : e ∉ S.C₂ := fun h ↦ S.disjoint_circuits.le_bot ⟨heC₁, h⟩
      have he := hsub (hC₁H heC₁)
      simp only [mem_symmDiff, henotC₂, not_false_eq_true, and_true, false_and, or_false] at he
      exact ⟨he, heC₁⟩
    exact (S.partD₁_ssubset hI).not_subset hC₁sub
  · obtain ⟨e, heD, heC₂⟩ := S.partD₂_nonempty hI
    have he := hsub (hC₂H heC₂)
    simp only [mem_symmDiff, heD, heC₂, not_true_eq_false, and_false, or_self] at he

/-- Distinct index `Finset`s have distinct `partD₁` intersections (`L483`). -/
theorem partD₁_injective : Function.Injective S.partD₁ := by
  intro I J heq
  by_contra hne
  have hne_sd : (symmDiff I J).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  have h1 := S.partD₁_nonempty hne_sd
  rw [S.partD₁_symmDiff, heq, symmDiff_self] at h1
  exact not_nonempty_empty h1

/-- Distinct index `Finset`s have distinct `partD₂` intersections (`L483`). -/
theorem partD₂_injective : Function.Injective S.partD₂ := by
  intro I J heq
  by_contra hne
  have hne_sd : (symmDiff I J).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  have h2 := S.partD₂_nonempty hne_sd
  rw [S.partD₂_symmDiff, heq, symmDiff_self] at h2
  exact not_nonempty_empty h2

/-- An **$I$-triple** `(S₁, S₂, H)` (Subsection 6.1, line 854): `I = S₁ ∪ S₂` is a disjoint
partition of `I` into nonempty subsets, `H` is a cycle of `S.N` contained in `S.C₁ ∪ S.C₂`, and
there exist disjoint cycles `G₁, G₂` of `S.N` with `G₁ ∪ G₂ = D_I ∆ C₁`, `Gᵢ ∩ X = D_{Sᵢ} ∩ X`,
and `D_{S₁} ∆ G₁ = H`. -/
def IsITriple (I S₁ S₂ : Finset (Fin t)) (H : Set α) : Prop :=
  Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = I ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
    S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
    ∃ G₁ G₂ : Set α, S.N.IsCycle G₁ ∧ S.N.IsCycle G₂ ∧ Disjoint G₁ G₂ ∧
      G₁ ∪ G₂ = symmDiff (S.cycleD I) S.C₁ ∧
      G₁ ∩ S.setX = S.cycleD S₁ ∩ S.setX ∧
      G₂ ∩ S.setX = S.cycleD S₂ ∩ S.setX ∧
      symmDiff (S.cycleD S₁) G₁ = H

/-- Unfolded definition of `ReducedChordSystem.IsITriple`. -/
lemma isITriple_def (I S₁ S₂ : Finset (Fin t)) (H : Set α) :
    S.IsITriple I S₁ S₂ H ↔
      (Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = I ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
        S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
        ∃ G₁ G₂ : Set α, S.N.IsCycle G₁ ∧ S.N.IsCycle G₂ ∧ Disjoint G₁ G₂ ∧
          G₁ ∪ G₂ = symmDiff (S.cycleD I) S.C₁ ∧
          G₁ ∩ S.setX = S.cycleD S₁ ∩ S.setX ∧
          G₂ ∩ S.setX = S.cycleD S₂ ∩ S.setX ∧
          symmDiff (S.cycleD S₁) G₁ = H) := Iff.rfl

/-- Logical characterization of `ReducedChordSystem.IsITriple`. -/
lemma isITriple_iff {I S₁ S₂ : Finset (Fin t)} {H : Set α} :
    S.IsITriple I S₁ S₂ H ↔
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = I ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
        S.N.IsCycle H ∧ H ⊆ S.C₁ ∪ S.C₂ ∧
        ∃ G₁ G₂ : Set α, S.N.IsCycle G₁ ∧ S.N.IsCycle G₂ ∧ Disjoint G₁ G₂ ∧
          G₁ ∪ G₂ = symmDiff (S.cycleD I) S.C₁ ∧
          G₁ ∩ S.setX = S.cycleD S₁ ∩ S.setX ∧
          G₂ ∩ S.setX = S.cycleD S₂ ∩ S.setX ∧
          symmDiff (S.cycleD S₁) G₁ = H := Iff.rfl

/-- An **$I$-pair** `(S₁, S₂)` (Subsection 6.1, line 854): there exists `H` such that
`(S₁, S₂, H)` is an `I`-triple. -/
def IsIPair (I S₁ S₂ : Finset (Fin t)) : Prop :=
  ∃ H : Set α, S.IsITriple I S₁ S₂ H

/-- Unfolded definition of `ReducedChordSystem.IsIPair`. -/
lemma isIPair_def (I S₁ S₂ : Finset (Fin t)) :
    S.IsIPair I S₁ S₂ ↔ ∃ H : Set α, S.IsITriple I S₁ S₂ H := Iff.rfl

/-- Logical characterization of `ReducedChordSystem.IsIPair`. -/
lemma isIPair_iff {I S₁ S₂ : Finset (Fin t)} :
    S.IsIPair I S₁ S₂ ↔ ∃ H : Set α, S.IsITriple I S₁ S₂ H := Iff.rfl

/-- Every `I`-triple yields an `I`-pair. -/
lemma IsITriple.isIPair {I S₁ S₂ : Finset (Fin t)} {H : Set α} (h : S.IsITriple I S₁ S₂ H) :
    S.IsIPair I S₁ S₂ :=
  ⟨H, h⟩

/-- Helper algebraic identity for symmetric differences in an `I`-triple. -/
private lemma symmDiff_partner_eq {D₁ D₂ G₁ G₂ C H : Set α}
    (hG : symmDiff G₁ G₂ = symmDiff (symmDiff D₁ D₂) C)
    (hH : symmDiff D₁ G₁ = H) :
    symmDiff D₂ G₂ = symmDiff H C := by
  have hG₂ : G₂ = symmDiff G₁ (symmDiff (symmDiff D₁ D₂) C) := by
    rw [← hG, symmDiff_symmDiff_cancel_left]
  have hG₁ : G₁ = symmDiff D₁ H := by
    rw [← hH, symmDiff_symmDiff_cancel_left]
  rw [hG₂, hG₁]
  ext e
  by_cases heD₁ : e ∈ D₁ <;> by_cases heD₂ : e ∈ D₂ <;>
    by_cases heH : e ∈ H <;> by_cases heC : e ∈ C <;>
    simp [mem_symmDiff, heD₁, heD₂, heH, heC]

/-- Swapping `(S₁, S₂)` in an `I`-triple replaces `H` by `symmDiff H S.C₁`. -/
theorem IsITriple.symm {I S₁ S₂ : Finset (Fin t)} {H : Set α} (h : S.IsITriple I S₁ S₂ H) :
    S.IsITriple I S₂ S₁ (symmDiff H S.C₁) := by
  obtain ⟨hdj, hu, hS₁, hS₂, hHcyc, hHsub, G₁, G₂, hG₁, hG₂, hGdj, hGu, hGX₁, hGX₂, hGH⟩ := h
  refine ⟨hdj.symm, Finset.union_comm S₂ S₁ ▸ hu, hS₂, hS₁,
    hHcyc.symmDiff S.isCircuit_C₁.isCycle S.isBinary,
    symmDiff_subset_union.trans (union_subset hHsub subset_union_left),
    G₂, G₁, hG₂, hG₁, hGdj.symm, union_comm G₂ G₁ ▸ hGu, hGX₂, hGX₁, ?_⟩
  have hDI : S.cycleD I = symmDiff (S.cycleD S₁) (S.cycleD S₂) := by
    rw [← hu, S.cycleD_union_disjoint hdj]
  have hGsd : symmDiff G₁ G₂ = symmDiff (symmDiff (S.cycleD S₁) (S.cycleD S₂)) S.C₁ := by
    rw [hGdj.symmDiff_eq_sup, hGu, hDI]
  exact symmDiff_partner_eq hGsd hGH

/-- Symmetry of `IsIPair`. -/
theorem IsIPair.symm {I S₁ S₂ : Finset (Fin t)} (h : S.IsIPair I S₁ S₂) :
    S.IsIPair I S₂ S₁ :=
  let ⟨H, hH⟩ := h
  ⟨symmDiff H S.C₁, hH.symm⟩

/-- Every `I`-pair `(S₁, S₂)` satisfies `StrictlyComparable (S.partD₁ S₁) (S.partD₁ S₂)` and
`DisjointOrCoDisjointOn S.C₂ (S.partD₂ S₁) (S.partD₂ S₂)` (`L525–526`, `L852`). -/
theorem IsITriple.relations {I S₁ S₂ : Finset (Fin t)} {H : Set α} (h : S.IsITriple I S₁ S₂ H) :
    StrictlyComparable (S.partD₁ S₁) (S.partD₁ S₂) ∧
      DisjointOrCoDisjointOn S.C₂ (S.partD₂ S₁) (S.partD₂ S₂) := by
  obtain ⟨hdj, hu, hS₁, _, hHcyc, hHsub, G₁, G₂, _, _, hGdj, hGu, _, _, hGH⟩ := h
  have hSne : S₁ ≠ S₂ := by
    obtain ⟨a, ha⟩ := hS₁
    exact fun heq ↦ Finset.disjoint_left.mp hdj ha (heq ▸ ha)
  have hp1ne : S.partD₁ S₁ ≠ S.partD₁ S₂ := fun heq ↦ hSne (S.partD₁_injective heq)
  have hDI : S.cycleD I = symmDiff (S.cycleD S₁) (S.cycleD S₂) := by
    rw [← hu, S.cycleD_union_disjoint hdj]
  have hGsd : symmDiff G₁ G₂ = symmDiff (symmDiff (S.cycleD S₁) (S.cycleD S₂)) S.C₁ := by
    rw [hGdj.symmDiff_eq_sup, hGu, hDI]
  have hGH₂ : symmDiff (S.cycleD S₂) G₂ = symmDiff H S.C₁ := symmDiff_partner_eq hGsd hGH
  have hG₁eq : G₁ = symmDiff (S.cycleD S₁) H := by
    rw [← hGH, symmDiff_symmDiff_cancel_left]
  have hG₂eq : G₂ = symmDiff (S.cycleD S₂) (symmDiff H S.C₁) := by
    rw [← hGH₂, symmDiff_symmDiff_cancel_left]
  have hHcases := S.isCycle_subset_circuits_iff.mp ⟨hHcyc, hHsub⟩
  have hC₁C₂dj := S.disjoint_circuits
  constructor
  · have hH₁ : H ∩ S.C₁ = ∅ ∨ H ∩ S.C₁ = S.C₁ := by
      rcases hHcases with rfl | rfl | rfl | rfl
      · exact Or.inl (empty_inter _)
      · exact Or.inr (inter_self _)
      · exact Or.inl hC₁C₂dj.symm.inter_eq
      · exact Or.inr (inter_eq_right.mpr subset_union_left)
    rcases hH₁ with hH₁e | hH₁c
    · left
      refine ssubset_of_subset_of_ne ?_ hp1ne
      intro e ⟨heD₁, heC₁⟩
      have henotH : e ∉ H := fun hH ↦ by
        have : e ∈ (∅ : Set α) := hH₁e ▸ ⟨hH, heC₁⟩
        exact this
      have heG₁ : e ∈ G₁ := by rw [hG₁eq]; exact Or.inl ⟨heD₁, henotH⟩
      have henotG₂ : e ∉ G₂ := Disjoint.notMem_of_mem_left hGdj heG₁
      have heD₂ : e ∈ S.cycleD S₂ := by
        by_contra hnD₂
        apply henotG₂
        rw [hG₂eq]
        exact Or.inr ⟨Or.inr ⟨heC₁, henotH⟩, hnD₂⟩
      exact ⟨heD₂, heC₁⟩
    · right
      refine ssubset_of_subset_of_ne ?_ hp1ne.symm
      intro e ⟨heD₂, heC₁⟩
      have heH : e ∈ H := (hH₁c.symm ▸ heC₁).1
      have heG₂ : e ∈ G₂ := by
        rw [hG₂eq]
        refine Or.inl ⟨heD₂, ?_⟩
        simp only [mem_symmDiff, heH, heC₁, not_true_eq_false, and_false, or_self,
          not_false_eq_true]
      have henotG₁ : e ∉ G₁ := Disjoint.notMem_of_mem_right hGdj heG₂
      have heD₁ : e ∈ S.cycleD S₁ := by
        by_contra hnD₁
        exact henotG₁ (hG₁eq ▸ Or.inr ⟨heH, hnD₁⟩)
      exact ⟨heD₁, heC₁⟩
  · have hH₂ : H ∩ S.C₂ = ∅ ∨ H ∩ S.C₂ = S.C₂ := by
      rcases hHcases with rfl | rfl | rfl | rfl
      · exact Or.inl (empty_inter _)
      · exact Or.inl hC₁C₂dj.inter_eq
      · exact Or.inr (inter_self _)
      · exact Or.inr (inter_eq_right.mpr subset_union_right)
    rcases hH₂ with hH₂e | hH₂c
    · left
      rw [Set.disjoint_left]
      intro e ⟨heD₁, heC₂⟩ ⟨heD₂, _⟩
      have henotC₁ : e ∉ S.C₁ := fun h ↦ hC₁C₂dj.le_bot ⟨h, heC₂⟩
      have henotH : e ∉ H := fun hH ↦ by
        have : e ∈ (∅ : Set α) := hH₂e ▸ ⟨hH, heC₂⟩
        exact this
      have heG₁ : e ∈ G₁ := hG₁eq ▸ Or.inl ⟨heD₁, henotH⟩
      have heG₂ : e ∈ G₂ :=
        hG₂eq ▸ Or.inl ⟨heD₂, fun h ↦ h.elim (fun h1 ↦ henotH h1.1) (fun h2 ↦ henotC₁ h2.1)⟩
      exact hGdj.le_bot ⟨heG₁, heG₂⟩
    · right
      rw [coDisjointOn_iff, Set.disjoint_left]
      intro e ⟨heC₂, hn1⟩ ⟨_, hn2⟩
      have henotC₁ : e ∉ S.C₁ := fun h ↦ hC₁C₂dj.le_bot ⟨h, heC₂⟩
      have heH : e ∈ H := (hH₂c.symm ▸ heC₂).1
      have hnD₁ : e ∉ S.cycleD S₁ := fun h ↦ hn1 ⟨h, heC₂⟩
      have hnD₂ : e ∉ S.cycleD S₂ := fun h ↦ hn2 ⟨h, heC₂⟩
      have heG₁ : e ∈ G₁ := hG₁eq ▸ Or.inr ⟨heH, hnD₁⟩
      have heG₂ : e ∈ G₂ := hG₂eq ▸ Or.inr ⟨Or.inl ⟨heH, henotC₁⟩, hnD₂⟩
      exact hGdj.le_bot ⟨heG₁, heG₂⟩

/-- Every `I`-pair satisfies `StrictlyComparable (S.partD₁ S₁) (S.partD₁ S₂)` and
`DisjointOrCoDisjointOn S.C₂ (S.partD₂ S₁) (S.partD₂ S₂)`. -/
theorem IsIPair.relations {I S₁ S₂ : Finset (Fin t)} (h : S.IsIPair I S₁ S₂) :
    StrictlyComparable (S.partD₁ S₁) (S.partD₁ S₂) ∧
      DisjointOrCoDisjointOn S.C₂ (S.partD₂ S₁) (S.partD₂ S₂) :=
  let ⟨_, hH⟩ := h
  hH.relations

/-- Existence of an `I`-triple whenever `I` is nonempty and `D_I ∆ C₁` is not a circuit of `S.N`
(proof of Lemma 3.7, lines 519–526, and Subsection 6.1, line 850). -/
theorem exists_isITriple_of_not_isCircuit {I : Finset (Fin t)} (hI : I.Nonempty)
    (hnc : ¬ S.N.IsCircuit (symmDiff (S.cycleD I) S.C₁)) :
    ∃ S₁ S₂ : Finset (Fin t), ∃ H : Set α, S.IsITriple I S₁ S₂ H := by
  classical
  have hcyc : S.N.IsCycle (symmDiff (S.cycleD I) S.C₁) :=
    (S.cycleD_isCycle I).symmDiff S.isCircuit_C₁.isCycle S.isBinary
  have hne : (symmDiff (S.cycleD I) S.C₁).Nonempty := by
    obtain ⟨i, hi⟩ := hI
    have hxD : S.x i ∈ S.cycleD I ∩ S.setX := by
      rw [S.cycleD_inter_setX]; exact ⟨i, hi, rfl⟩
    exact ⟨S.x i, Or.inl ⟨hxD.1, fun h ↦ S.disjoint_C₁_setX.le_bot ⟨h, hxD.2⟩⟩⟩
  obtain ⟨G₁, G₂, hG₁, hG₂, hG₁ne, hG₂ne, hGdj, hGu⟩ :=
    hcyc.exists_disjoint_isCycle_of_not_isCircuit hne hnc
  let S₁ : Finset (Fin t) := I.filter fun j ↦ S.x j ∈ G₁
  let S₂ : Finset (Fin t) := I.filter fun j ↦ S.x j ∉ G₁
  have hSdj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  have hSu : S₁ ∪ S₂ = I := by
    ext j
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hjI ↦ ?_⟩
    by_cases hj : S.x j ∈ G₁
    · exact Or.inl ⟨hjI, hj⟩
    · exact Or.inr ⟨hjI, hj⟩
  have hUX : (G₁ ∪ G₂) ∩ S.setX = S.x '' (I : Set (Fin t)) := by
    rw [hGu]
    have hdjC₁ : symmDiff (S.cycleD I) S.C₁ ∩ S.setX = S.cycleD I ∩ S.setX := by
      ext e
      simp only [mem_inter_iff, mem_symmDiff]
      exact ⟨fun ⟨h, heX⟩ ↦ ⟨h.elim And.left
          fun ⟨heC₁, _⟩ ↦ False.elim (S.disjoint_C₁_setX.le_bot ⟨heC₁, heX⟩), heX⟩,
        fun ⟨heD, heX⟩ ↦ ⟨Or.inl ⟨heD, fun heC₁ ↦ S.disjoint_C₁_setX.le_bot ⟨heC₁, heX⟩⟩, heX⟩⟩
    rw [hdjC₁, S.cycleD_inter_setX]
  have hGX₁ : G₁ ∩ S.setX = S.cycleD S₁ ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    ext e
    simp only [mem_inter_iff, mem_image, Finset.mem_coe, S₁, Finset.mem_filter]
    constructor
    · rintro ⟨heG₁, heX⟩
      have heU : e ∈ (G₁ ∪ G₂) ∩ S.setX := ⟨Or.inl heG₁, heX⟩
      rw [hUX] at heU
      obtain ⟨j, hjI, rfl⟩ := heU
      exact ⟨j, ⟨hjI, heG₁⟩, rfl⟩
    · rintro ⟨j, ⟨_, hjG₁⟩, rfl⟩
      exact ⟨hjG₁, j, rfl⟩
  have hGX₂ : G₂ ∩ S.setX = S.cycleD S₂ ∩ S.setX := by
    rw [S.cycleD_inter_setX]
    ext e
    simp only [mem_inter_iff, mem_image, Finset.mem_coe, S₂, Finset.mem_filter]
    constructor
    · rintro ⟨heG₂, heX⟩
      have heU : e ∈ (G₁ ∪ G₂) ∩ S.setX := ⟨Or.inr heG₂, heX⟩
      rw [hUX] at heU
      obtain ⟨j, hjI, rfl⟩ := heU
      exact ⟨j, ⟨hjI, Disjoint.notMem_of_mem_right hGdj heG₂⟩, rfl⟩
    · rintro ⟨j, ⟨hjI, hnjG₁⟩, rfl⟩
      have hxU : S.x j ∈ (G₁ ∪ G₂) ∩ S.setX := by
        rw [hUX]; exact ⟨j, hjI, rfl⟩
      rcases hxU.1 with hjG₁ | hjG₂
      · exact False.elim (hnjG₁ hjG₁)
      · exact ⟨hjG₂, j, rfl⟩
  have hS₁ne : S₁.Nonempty := by
    by_contra hS₁e
    rw [Finset.not_nonempty_iff_eq_empty] at hS₁e
    have hG₁X : G₁ ∩ S.setX = ∅ := by
      rw [hGX₁, hS₁e, cycleD_empty, empty_inter]
    have hG₁sub : G₁ ⊆ S.C₁ ∪ S.C₂ := by
      intro e heG₁
      have hg := hG₁.subset_ground heG₁
      rw [S.ground_eq, ← setX_def] at hg
      rcases hg with h12 | heX
      · exact h12
      · exfalso
        have : e ∈ (∅ : Set α) := hG₁X ▸ ⟨heG₁, heX⟩
        exact this
    exact S.no_nonempty_cycle_subset_symmDiff_C₁ hI hG₁ hG₁sub hG₁ne
      (subset_union_left.trans hGu.subset)
  have hS₂ne : S₂.Nonempty := by
    by_contra hS₂e
    rw [Finset.not_nonempty_iff_eq_empty] at hS₂e
    have hG₂X : G₂ ∩ S.setX = ∅ := by
      rw [hGX₂, hS₂e, cycleD_empty, empty_inter]
    have hG₂sub : G₂ ⊆ S.C₁ ∪ S.C₂ := by
      intro e heG₂
      have hg := hG₂.subset_ground heG₂
      rw [S.ground_eq, ← setX_def] at hg
      rcases hg with h12 | heX
      · exact h12
      · exfalso
        have : e ∈ (∅ : Set α) := hG₂X ▸ ⟨heG₂, heX⟩
        exact this
    exact S.no_nonempty_cycle_subset_symmDiff_C₁ hI hG₂ hG₂sub hG₂ne
      (subset_union_right.trans hGu.subset)
  let H := symmDiff (S.cycleD S₁) G₁
  have hHcyc : S.N.IsCycle H := (S.cycleD_isCycle S₁).symmDiff hG₁ S.isBinary
  have hHsub : H ⊆ S.C₁ ∪ S.C₂ := by
    intro e heH
    have hg := hHcyc.subset_ground heH
    rw [S.ground_eq, ← setX_def] at hg
    rcases hg with h12 | heX
    · exact h12
    · exfalso
      have heqX := Set.ext_iff.mp hGX₁ e
      simp only [H, mem_symmDiff] at heH
      rcases heH with ⟨heD₁, hnG₁⟩ | ⟨heG₁, hnD₁⟩
      · exact hnG₁ (heqX.mpr ⟨heD₁, heX⟩).1
      · exact hnD₁ (heqX.mp ⟨heG₁, heX⟩).1
  exact ⟨S₁, S₂, H, hSdj, hSu, hS₁ne, hS₂ne, hHcyc, hHsub,
    G₁, G₂, hG₁, hG₂, hGdj, hGu, hGX₁, hGX₂, rfl⟩

end ReducedChordSystem

end ReducedChordSystem

end Papers.arxiv_2406_13861
