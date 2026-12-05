module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Grade
import Mathlib.Tactic.Ring

/-!
# Euler Characteristic and Adjacent-Pair Equivalence in Boolean Lattices

This module formalizes the Euler characteristic of a configuration (finite family of finite sets),
adjacent pairs in the Boolean lattice, the adjacent-pair rewriting game, the hypercube graph
`G_S`, the chaining and fetching lemmas, and the characterization of adjacent-pair equivalence on
connected configurations via equality of Euler characteristics.

## Main declarations

* `Papers.arxiv_2401_16210.eulerChar`: Euler characteristic `∑ X ∈ C, (-1 : ℤ) ^ X.card` of a
  configuration `C`.
* `Papers.arxiv_2401_16210.natAbs_eulerChar_le_card`,
  `Papers.arxiv_2401_16210.card_eq_natAbs_eulerChar_iff`: bound
  `|(eulerChar C)| ≤ C.card` and characterization of equality by constant cardinality parity.
* `Papers.arxiv_2401_16210.IsAdjacentPair`,
  `Papers.arxiv_2401_16210.isAdjacentPair_iff_exists_erase`: adjacent pairs `{X, X \ {x}}`.
* `Papers.arxiv_2401_16210.PairStepPlus`, `Papers.arxiv_2401_16210.PairStepMinus`,
  `Papers.arxiv_2401_16210.PairStep`, `Papers.arxiv_2401_16210.PairEquiv`,
`Papers.arxiv_2401_16210.allowedAdjPairs`: the adjacent-pair rewriting game and induced
  equivalence relation.
* `Papers.arxiv_2401_16210.hypercubeGraph`, `Papers.arxiv_2401_16210.IsConnectedConfig`,
`Papers.arxiv_2401_16210.isConnectedConfig_inter_Ici_of_isLowerSet`: the hypercube graph `G_S`,
  connected
  configurations, and connectedness of upper intervals inside downsets.
* `Papers.arxiv_2401_16210.pairEquiv_erase_of_isPath`,
  `Papers.arxiv_2401_16210.pairEquiv_teleport_of_isPath`: the chaining lemma
  (erasing and teleporting along simple paths in `G_S`).
* `Papers.arxiv_2401_16210.exists_fetch_path`: the fetching lemma on connected configurations.
* `Papers.arxiv_2401_16210.eulerChar_eq_iff_pairEquiv`: characterization `eulerChar C₁ = eulerChar
  C₂ ↔
  PairEquiv (allowedAdjPairs G) C₁ C₂` on connected configurations `G`.
* `Papers.arxiv_2401_16210.pairEquiv_witness_fin3_neg_eulerChar`: concrete witness on a connected
  proper subset of
  `Finset (Fin 3)` with negative Euler characteristic `-1`.

## Source correspondence

Anchored to `alt.tex` and
`partial.tex` (`arXiv:2401.16210`):

* `alt.tex` (Euler characteristic definition): `Papers.arxiv_2401_16210.eulerChar`,
  `Papers.arxiv_2401_16210.eulerChar_def`,
`Papers.arxiv_2401_16210.eulerChar_empty`, `Papers.arxiv_2401_16210.eulerChar_singleton`,
  `Papers.arxiv_2401_16210.eulerChar_union_of_disjoint`,
`Papers.arxiv_2401_16210.eulerChar_sdiff_of_subset`, `Papers.arxiv_2401_16210.eulerChar_insert`,
  `Papers.arxiv_2401_16210.eulerChar_erase`,
`Papers.arxiv_2401_16210.natAbs_eulerChar_le_card`,
  `Papers.arxiv_2401_16210.card_eq_natAbs_eulerChar_iff`.
* `partial.tex`, `\label{def:pair}`: `Papers.arxiv_2401_16210.IsAdjacentPair`,
`Papers.arxiv_2401_16210.isAdjacentPair_iff_exists_erase`,
  `Papers.arxiv_2401_16210.IsAdjacentPair.card_eq_two`,
  `Papers.arxiv_2401_16210.IsAdjacentPair.eulerChar_eq_zero`.
* `partial.tex`, `\label{def:bla}`:
  `Papers.arxiv_2401_16210.PairStepPlus`,
`Papers.arxiv_2401_16210.PairStepMinus`, `Papers.arxiv_2401_16210.pairStepMinus_iff`,
  `Papers.arxiv_2401_16210.PairStep`, `Papers.arxiv_2401_16210.pairStep_symm`,
`Papers.arxiv_2401_16210.PairEquiv`, `Papers.arxiv_2401_16210.pairEquiv_equivalence`,
  `Papers.arxiv_2401_16210.PairEquiv.mono`,
  `Papers.arxiv_2401_16210.PairEquiv.eulerChar_eq`, `Papers.arxiv_2401_16210.allowedAdjPairs`.
* `partial.tex`, `\label{def:connected}`: `Papers.arxiv_2401_16210.hypercubeGraph`,
  `Papers.arxiv_2401_16210.hypercubeGraph_adj_iff_isAdjacentPair`,
`Papers.arxiv_2401_16210.neg_one_pow_card_ne_of_hypercubeGraph_adj`,
  `Papers.arxiv_2401_16210.IsConnectedConfig`,
`Papers.arxiv_2401_16210.isConnectedConfig_iff_connected`,
  `Papers.arxiv_2401_16210.isConnectedConfig_inter_Ici_of_isLowerSet`.
* `partial.tex`, `\label{lem:chaining}`: `Papers.arxiv_2401_16210.pairEquiv_erase_of_isPath`,
  `Papers.arxiv_2401_16210.pairEquiv_teleport_of_isPath`.
* `partial.tex`, `\label{lem:fetch}`: `Papers.arxiv_2401_16210.exists_fetch_path`.
* `partial.tex`, `\label{prp:eul-equiv}`: `Papers.arxiv_2401_16210.eulerChar_eq_iff_pairEquiv`.

## Formalization Notes

* In `partial.tex`, the statement of `\label{lem:fetch}` omits the connectedness assumption on
  `G` (which is explicitly invoked in the proof and in the surrounding text). Our formalization
  `Papers.arxiv_2401_16210.exists_fetch_path` includes the hypothesis `IsConnectedConfig G`.
-/

namespace Papers.arxiv_2401_16210

public section

section EulerChar

variable {S : Type*}

/-- The Euler characteristic of a finite family of finite sets `C`, defined as
`∑ X ∈ C, (-1 : ℤ) ^ X.card`. -/
def eulerChar (C : Finset (Finset S)) : ℤ :=
  ∑ X ∈ C, (-1 : ℤ) ^ X.card

theorem eulerChar_def (C : Finset (Finset S)) :
    eulerChar C = ∑ X ∈ C, (-1 : ℤ) ^ X.card := by
  rfl

@[simp, grind =]
theorem eulerChar_empty : eulerChar (∅ : Finset (Finset S)) = 0 := by
  simp [eulerChar]

@[simp, grind =]
theorem eulerChar_singleton (X : Finset S) :
    eulerChar ({X} : Finset (Finset S)) = (-1 : ℤ) ^ X.card := by
  simp [eulerChar]

theorem eulerChar_union_of_disjoint [DecidableEq S] {C₁ C₂ : Finset (Finset S)}
    (h : Disjoint C₁ C₂) : eulerChar (C₁ ∪ C₂) = eulerChar C₁ + eulerChar C₂ := by
  simp [eulerChar, Finset.sum_union h]

theorem eulerChar_sdiff_of_subset [DecidableEq S] {C₁ C₂ : Finset (Finset S)}
    (h : C₂ ⊆ C₁) : eulerChar (C₁ \ C₂) = eulerChar C₁ - eulerChar C₂ := by
  have hunion := eulerChar_union_of_disjoint (Finset.sdiff_disjoint (s := C₂) (t := C₁))
  rw [Finset.sdiff_union_of_subset h] at hunion
  omega

theorem eulerChar_insert [DecidableEq S] {C : Finset (Finset S)} {X : Finset S}
    (hX : X ∉ C) : eulerChar (insert X C) = (-1 : ℤ) ^ X.card + eulerChar C := by
  simp [eulerChar, Finset.sum_insert hX]

theorem eulerChar_erase [DecidableEq S] {C : Finset (Finset S)} {X : Finset S}
    (hX : X ∈ C) : eulerChar (C.erase X) = eulerChar C - (-1 : ℤ) ^ X.card := by
  have h := eulerChar_insert (C := C.erase X) (Finset.notMem_erase X C)
  rw [Finset.insert_erase hX] at h
  omega

/-- The absolute value of the Euler characteristic of a configuration `C` is at most `C.card`. -/
theorem natAbs_eulerChar_le_card (C : Finset (Finset S)) :
    (eulerChar C).natAbs ≤ C.card := by
  have hle : |eulerChar C| ≤ (C.card : ℤ) := by
    calc
      |eulerChar C| = |∑ X ∈ C, (-1 : ℤ) ^ X.card| := by rw [eulerChar_def]
      _ ≤ ∑ X ∈ C, |(-1 : ℤ) ^ X.card| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _X ∈ C, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rcases neg_one_pow_eq_or ℤ X.card with h | h <;> rw [h] <;> decide
      _ = (C.card : ℤ) := by simp
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hle)

/-- A configuration `C` satisfies `C.card = |(eulerChar C)|` if and only if all elements of `C`
have the same cardinality parity. -/
theorem card_eq_natAbs_eulerChar_iff (C : Finset (Finset S)) :
    C.card = (eulerChar C).natAbs ↔
      ∀ X ∈ C, ∀ Y ∈ C, (-1 : ℤ) ^ X.card = (-1 : ℤ) ^ Y.card := by
  classical
  let Ce := C.filter fun X ↦ Even X.card
  let Co := C.filter fun X ↦ ¬ Even X.card
  have hcard : C.card = Ce.card + Co.card :=
    (Finset.card_filter_add_card_filter_not (s := C) (fun X ↦ Even X.card)).symm
  have heul : eulerChar C = (Ce.card : ℤ) - (Co.card : ℤ) := by
    rw [eulerChar_def, ← Finset.sum_filter_add_sum_filter_not C (fun X ↦ Even X.card)]
    have h1 : ∑ X ∈ Ce, (-1 : ℤ) ^ X.card = (Ce.card : ℤ) := by
      calc
        ∑ X ∈ Ce, (-1 : ℤ) ^ X.card = ∑ _X ∈ Ce, (1 : ℤ) :=
          Finset.sum_congr rfl fun X hX ↦ (Finset.mem_filter.mp hX).2.neg_one_pow
        _ = (Ce.card : ℤ) := by simp
    have h2 : ∑ X ∈ Co, (-1 : ℤ) ^ X.card = -(Co.card : ℤ) := by
      calc
        ∑ X ∈ Co, (-1 : ℤ) ^ X.card = ∑ _X ∈ Co, (-1 : ℤ) :=
          Finset.sum_congr rfl fun X hX ↦
            (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hX).2).neg_one_pow
        _ = -(Co.card : ℤ) := by simp
    rw [h1, h2, sub_eq_add_neg]
  constructor
  · intro h
    have hzero : Ce.card = 0 ∨ Co.card = 0 := by
      rw [hcard, heul] at h
      omega
    rcases hzero with hCe | hCo
    · intro X hX Y hY
      have hXe : ¬ Even X.card := fun he ↦ by
        have : X ∈ Ce := Finset.mem_filter.mpr ⟨hX, he⟩
        exact Finset.card_ne_zero_of_mem this hCe
      have hYe : ¬ Even Y.card := fun he ↦ by
        have : Y ∈ Ce := Finset.mem_filter.mpr ⟨hY, he⟩
        exact Finset.card_ne_zero_of_mem this hCe
      rw [(Nat.not_even_iff_odd.mp hXe).neg_one_pow, (Nat.not_even_iff_odd.mp hYe).neg_one_pow]
    · intro X hX Y hY
      have hXe : Even X.card := by
        by_contra ho
        have : X ∈ Co := Finset.mem_filter.mpr ⟨hX, ho⟩
        exact Finset.card_ne_zero_of_mem this hCo
      have hYe : Even Y.card := by
        by_contra ho
        have : Y ∈ Co := Finset.mem_filter.mpr ⟨hY, ho⟩
        exact Finset.card_ne_zero_of_mem this hCo
      rw [hXe.neg_one_pow, hYe.neg_one_pow]
  · intro h
    rcases C.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
    · simp
    · have hsum : eulerChar C = (C.card : ℤ) * (-1 : ℤ) ^ X₀.card := by
        rw [eulerChar_def]
        calc
          ∑ X ∈ C, (-1 : ℤ) ^ X.card = ∑ _X ∈ C, (-1 : ℤ) ^ X₀.card :=
            Finset.sum_congr rfl fun X hX ↦ h X hX X₀ hX₀
          _ = (C.card : ℤ) * (-1 : ℤ) ^ X₀.card := by simp
      rw [hsum, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
      simp

end EulerChar

section AdjacentPairs

variable {S : Type*}

/-- A configuration `P` is an *adjacent pair* if it consists of two finite sets `X` and `Y`
with `Y ⋖ X` (equivalently, `Y = X.erase x` for some `x ∈ X`). -/
def IsAdjacentPair (P : Finset (Finset S)) : Prop :=
  ∃ (X Y : Finset S), Y ⋖ X ∧ (P : Set (Finset S)) = {X, Y}

theorem isAdjacentPair_def (P : Finset (Finset S)) :
    IsAdjacentPair P ↔ ∃ (X Y : Finset S), Y ⋖ X ∧ (P : Set (Finset S)) = {X, Y} := by
  rfl

/-- Characterization of adjacent pairs as configurations `{X, X.erase x}` with `x ∈ X`. -/
theorem isAdjacentPair_iff_exists_erase [DecidableEq S] {P : Finset (Finset S)} :
    IsAdjacentPair P ↔ ∃ (X : Finset S) (x : S), x ∈ X ∧ P = {X, X.erase x} := by
  constructor
  · rintro ⟨X, Y, hYX, hP⟩
    obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_erase.mp hYX
    refine ⟨X, x, hx, Finset.coe_inj.mp ?_⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using hP
  · rintro ⟨X, x, hx, rfl⟩
    refine ⟨X, X.erase x, Finset.erase_covBy hx, ?_⟩
    simp [Finset.coe_insert, Finset.coe_singleton]

/-- Every adjacent pair has cardinality `2`. -/
theorem IsAdjacentPair.card_eq_two {P : Finset (Finset S)} (hP : IsAdjacentPair P) :
    P.card = 2 := by
  classical
  obtain ⟨X, Y, hYX, hP⟩ := hP
  have hEq : P = {X, Y} := Finset.coe_inj.mp (by simpa using hP)
  rw [hEq, Finset.card_pair hYX.ne.symm]

/-- Every adjacent pair has Euler characteristic `0`. -/
theorem IsAdjacentPair.eulerChar_eq_zero {P : Finset (Finset S)} (hP : IsAdjacentPair P) :
    eulerChar P = 0 := by
  classical
  obtain ⟨X, Y, hYX, hP⟩ := hP
  have hEq : P = {X, Y} := Finset.coe_inj.mp (by simpa using hP)
  obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_erase.mp hYX
  have hcard : (X.erase x).card + 1 = X.card := Finset.card_erase_add_one hx
  rw [hEq, eulerChar_insert (by simp [hYX.ne.symm]), eulerChar_singleton, ← hcard, pow_succ]
  ring

end AdjacentPairs

section RewritingGame

variable {S : Type*}

/-- One additive step of the adjacent-pair rewriting game: `C'` is obtained from `C` by taking
the disjoint union with an adjacent pair `P ∈ A`. -/
def PairStepPlus (A : Set (Finset (Finset S))) (C C' : Finset (Finset S)) : Prop :=
  ∃ P ∈ A, Disjoint C P ∧ (C' : Set (Finset S)) = (C : Set (Finset S)) ∪ (P : Set (Finset S))

theorem pairStepPlus_def {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)} :
    PairStepPlus A C C' ↔
      ∃ P ∈ A, Disjoint C P ∧
        (C' : Set (Finset S)) = (C : Set (Finset S)) ∪ (P : Set (Finset S)) := by
  rfl

/-- One subtractive step of the adjacent-pair rewriting game: `C'` is obtained from `C` by
removing a subset pair `P ∈ A`, defined symmetrically as `PairStepPlus A C' C`. -/
def PairStepMinus (A : Set (Finset (Finset S))) (C C' : Finset (Finset S)) : Prop :=
  PairStepPlus A C' C

/-- Characterization of `PairStepMinus` as removing a pair `P ∈ A` included in `C`. -/
theorem pairStepMinus_iff {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)} :
    PairStepMinus A C C' ↔
      ∃ P ∈ A, P ⊆ C ∧ (C' : Set (Finset S)) = (C : Set (Finset S)) \ (P : Set (Finset S)) := by
  constructor
  · rintro ⟨P, hPA, hdisj, hEq⟩
    have hPsub : P ⊆ C := by
      rw [← Finset.coe_subset, hEq]
      exact Set.subset_union_right
    refine ⟨P, hPA, hPsub, ?_⟩
    rw [hEq, Set.union_sdiff_cancel_right (Set.disjoint_iff.mp (Finset.disjoint_coe.mpr hdisj))]
  · rintro ⟨P, hPA, hsub, hEq⟩
    have hdisj : Disjoint C' P := by
      rw [← Finset.disjoint_coe, hEq]
      exact Set.disjoint_sdiff_left
    refine ⟨P, hPA, hdisj, ?_⟩
    rw [hEq, Set.sdiff_union_of_subset (Finset.coe_subset.mpr hsub)]

/-- One undirected step of the adjacent-pair rewriting game (either adding or removing a pair
in `A`). -/
def PairStep (A : Set (Finset (Finset S))) (C C' : Finset (Finset S)) : Prop :=
  PairStepPlus A C C' ∨ PairStepMinus A C C'

theorem pairStep_def {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)} :
    PairStep A C C' ↔ PairStepPlus A C C' ∨ PairStepMinus A C C' := by
  rfl

/-- Symmetry of a single adjacent-pair rewriting step. -/
theorem PairStep.symm {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)}
    (h : PairStep A C C') : PairStep A C' C := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The single-step adjacent-pair relation `PairStep A` is symmetric. -/
theorem pairStep_symm (A : Set (Finset (Finset S))) : Std.Symm (PairStep A) :=
  ⟨fun _ _ h ↦ h.symm⟩

/-- The equivalence relation on configurations generated by adding or removing adjacent pairs
from `A`. -/
def PairEquiv (A : Set (Finset (Finset S))) :
    Finset (Finset S) → Finset (Finset S) → Prop :=
  Relation.ReflTransGen (PairStep A)

theorem pairEquiv_def {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)} :
    PairEquiv A C C' ↔ Relation.ReflTransGen (PairStep A) C C' := by
  rfl

theorem PairEquiv.refl {A : Set (Finset (Finset S))} (C : Finset (Finset S)) :
    PairEquiv A C C :=
  Relation.ReflTransGen.refl

theorem PairEquiv.symm {A : Set (Finset (Finset S))} {C C' : Finset (Finset S)}
    (h : PairEquiv A C C') : PairEquiv A C' C := by
  have : Std.Symm (PairStep A) := pairStep_symm A
  exact (Relation.ReflTransGen.stdSymm (r := PairStep A)).symm C C' h

theorem PairEquiv.trans {A : Set (Finset (Finset S))} {C₁ C₂ C₃ : Finset (Finset S)}
    (h₁ : PairEquiv A C₁ C₂) (h₂ : PairEquiv A C₂ C₃) : PairEquiv A C₁ C₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `PairEquiv A` is an equivalence relation on configurations. -/
theorem pairEquiv_equivalence (A : Set (Finset (Finset S))) : Equivalence (PairEquiv A) where
  refl := PairEquiv.refl
  symm := PairEquiv.symm
  trans := PairEquiv.trans

/-- Monotonicity of `PairEquiv` in the set of allowed pairs. -/
theorem PairEquiv.mono {A B : Set (Finset (Finset S))} (hAB : A ⊆ B)
    {C C' : Finset (Finset S)} (h : PairEquiv A C C') : PairEquiv B C C' := by
  refine Relation.ReflTransGen.mono (fun C₁ C₂ hstep ↦ ?_) C C' h
  rcases hstep with ⟨P, hPA, hdisj, hEq⟩ | ⟨P, hPA, hdisj, hEq⟩
  · exact Or.inl ⟨P, hAB hPA, hdisj, hEq⟩
  · exact Or.inr ⟨P, hAB hPA, hdisj, hEq⟩

/-- Rewriting with adjacent pairs preserves the Euler characteristic. -/
theorem PairEquiv.eulerChar_eq {A : Set (Finset (Finset S))}
    (hA : ∀ P ∈ A, IsAdjacentPair P) {C C' : Finset (Finset S)}
    (h : PairEquiv A C C') : eulerChar C = eulerChar C' := by
  classical
  have hstep : ∀ {C₁ C₂ : Finset (Finset S)},
      PairStepPlus A C₁ C₂ → eulerChar C₁ = eulerChar C₂ := by
    rintro C₁ C₂ ⟨P, hPA, hdisj, hEq⟩
    have hEq' : C₂ = C₁ ∪ P := Finset.coe_inj.mp (by simpa [Finset.coe_union] using hEq)
    rw [hEq', eulerChar_union_of_disjoint hdisj, (hA P hPA).eulerChar_eq_zero, add_zero]
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact ih.trans (hstep hs)
    · exact ih.trans (hstep hs).symm

/-- The set of adjacent pairs contained in a configuration `G`. -/
def allowedAdjPairs (G : Finset (Finset S)) : Set (Finset (Finset S)) :=
  {P | IsAdjacentPair P ∧ P ⊆ G}

@[simp, grind =]
theorem mem_allowedAdjPairs {G P : Finset (Finset S)} :
    P ∈ allowedAdjPairs G ↔ IsAdjacentPair P ∧ P ⊆ G := by
  rfl

theorem allowedAdjPairs_mono {G₁ G₂ : Finset (Finset S)} (h : G₁ ⊆ G₂) :
    allowedAdjPairs G₁ ⊆ allowedAdjPairs G₂ :=
  fun _ ⟨hP, hsub⟩ ↦ ⟨hP, hsub.trans h⟩

end RewritingGame

section HypercubeGraph

variable {S : Type*}

/-- The hypercube graph on `Finset S`, defined as the Hasse diagram of the subset order. -/
abbrev hypercubeGraph (S : Type*) : SimpleGraph (Finset S) :=
  SimpleGraph.hasse (Finset S)

/-- Two finite sets are adjacent in `hypercubeGraph S` if and only if they form an adjacent
pair. -/
theorem hypercubeGraph_adj_iff_isAdjacentPair [DecidableEq S] {A B : Finset S} :
    (hypercubeGraph S).Adj A B ↔ IsAdjacentPair {A, B} := by
  constructor
  · rintro (h | h)
    · refine ⟨B, A, h, ?_⟩
      simp [Finset.coe_insert, Finset.coe_singleton, Set.pair_comm]
    · refine ⟨A, B, h, ?_⟩
      simp [Finset.coe_insert, Finset.coe_singleton]
  · rintro ⟨X, Y, hYX, hEq⟩
    have hEq' : ({A, B} : Set (Finset S)) = {X, Y} := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using hEq
    have hA : A = X ∨ A = Y := by
      have : A ∈ ({X, Y} : Set (Finset S)) := hEq' ▸ Set.mem_insert A _
      simpa using this
    have hB : B = X ∨ B = Y := by
      have : B ∈ ({X, Y} : Set (Finset S)) := hEq' ▸ Set.mem_insert_of_mem A (Set.mem_singleton B)
      simpa using this
    have hX : X = A ∨ X = B := by
      have : X ∈ ({A, B} : Set (Finset S)) := hEq'.symm ▸ Set.mem_insert X _
      simpa using this
    have hY : Y = A ∨ Y = B := by
      have : Y ∈ ({A, B} : Set (Finset S)) :=
        hEq'.symm ▸ Set.mem_insert_of_mem X (Set.mem_singleton Y)
      simpa using this
    have hne : Y ≠ X := hYX.ne
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exfalso; rcases hY with h | h <;> exact hne h
    · exact Or.inr hYX
    · exact Or.inl hYX
    · exfalso; rcases hX with h | h <;> exact hne h.symm

private lemma neg_one_pow_card_adj {A B : Finset S} (h : (hypercubeGraph S).Adj A B) :
    (-1 : ℤ) ^ B.card = -((-1 : ℤ) ^ A.card) := by
  classical
  rcases h with h | h
  · obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_erase.mp h
    rw [← Finset.card_erase_add_one hx, pow_succ]
    ring
  · obtain ⟨x, hx, rfl⟩ := Finset.covBy_iff_exists_erase.mp h
    rw [← Finset.card_erase_add_one hx, pow_succ]
    ring

/-- Adjacent vertices in `hypercubeGraph S` have opposite cardinality parity. -/
theorem neg_one_pow_card_ne_of_hypercubeGraph_adj {A B : Finset S}
    (h : (hypercubeGraph S).Adj A B) : (-1 : ℤ) ^ A.card ≠ (-1 : ℤ) ^ B.card := by
  rw [neg_one_pow_card_adj h]
  rcases neg_one_pow_eq_or ℤ A.card with h1 | h1 <;> rw [h1] <;> decide

/-- A configuration `G` is *connected* if the subgraph of `hypercubeGraph S` induced on `G` is
preconnected. -/
def IsConnectedConfig (G : Finset (Finset S)) : Prop :=
  ((hypercubeGraph S).induce (G : Set (Finset S))).Preconnected

theorem isConnectedConfig_def (G : Finset (Finset S)) :
    IsConnectedConfig G ↔ ((hypercubeGraph S).induce (G : Set (Finset S))).Preconnected := by
  rfl

/-- For nonempty configurations `G`, `IsConnectedConfig G` coincides with graph connectedness of
the induced subgraph of `hypercubeGraph S`. -/
theorem isConnectedConfig_iff_connected {G : Finset (Finset S)} (hG : G.Nonempty) :
    IsConnectedConfig G ↔ ((hypercubeGraph S).induce (G : Set (Finset S))).Connected := by
  rw [isConnectedConfig_def, SimpleGraph.connected_iff]
  have hne : Nonempty (G : Set (Finset S)) := hG.to_subtype
  exact ⟨fun h ↦ ⟨h, hne⟩, fun h ↦ h.1⟩

/-- If `I` is a downset of finite sets and `Z ∈ I`, then the upper slice `{X ∈ I | Z ⊆ X}` is a
connected configuration in `hypercubeGraph S`. -/
theorem isConnectedConfig_inter_Ici_of_isLowerSet [DecidableEq S]
    {I : Finset (Finset S)} (hI : IsLowerSet (I : Set (Finset S)))
    {Z : Finset S} (hZ : Z ∈ I) :
    IsConnectedConfig (I.filter (Z ⊆ ·)) := by
  set G := I.filter (Z ⊆ ·)
  have hZG : Z ∈ G := Finset.mem_filter.mpr ⟨hZ, Finset.Subset.rfl⟩
  have hreach : ∀ (n : ℕ) (X : Finset S) (hX : X ∈ G), (X \ Z).card = n →
      ((hypercubeGraph S).induce (G : Set (Finset S))).Reachable ⟨X, hX⟩ ⟨Z, hZG⟩ := by
    intro n
    induction n with
    | zero =>
      intro X hX hcard
      have hXZ : X ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      have hZX : Z ⊆ X := (Finset.mem_filter.mp hX).2
      have hEq : X = Z := Finset.Subset.antisymm hXZ hZX
      subst hEq
      exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro X hX hcard
      have hne : (X \ Z).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
      have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hx).2
      have hXI : X ∈ I := (Finset.mem_filter.mp hX).1
      have hZX : Z ⊆ X := (Finset.mem_filter.mp hX).2
      have hX'I : X.erase x ∈ I := hI (Finset.erase_subset x X) hXI
      have hZX' : Z ⊆ X.erase x := Finset.subset_erase.mpr ⟨hZX, hxZ⟩
      have hX'G : X.erase x ∈ G := Finset.mem_filter.mpr ⟨hX'I, hZX'⟩
      have hadj : ((hypercubeGraph S).induce (G : Set (Finset S))).Adj ⟨X, hX⟩ ⟨X.erase x, hX'G⟩ :=
        Or.inr (Finset.erase_covBy hxX)
      have hcard' : (X.erase x \ Z).card = n := by
        have hEq : X.erase x \ Z = (X \ Z).erase x := by
          ext y
          simp [Finset.mem_sdiff, Finset.mem_erase, and_assoc]
        rw [hEq, Finset.card_erase_of_mem hx, hcard]
        simp
      exact hadj.reachable.trans (ih (X.erase x) hX'G hcard')
  intro u v
  exact (hreach (u.1 \ Z).card u.1 u.2 rfl).trans (hreach (v.1 \ Z).card v.1 v.2 rfl).symm

end HypercubeGraph

section ChainingAndFetching

variable {S : Type*}

private lemma pairEquiv_step_two [DecidableEq S] {A : Set (Finset (Finset S))}
    {C : Finset (Finset S)} {X X₁ X₂ : Finset S}
    (h01 : {X, X₁} ∈ A) (h12 : {X₁, X₂} ∈ A)
    (hXX₂ : X ≠ X₂) (hX₁X₂ : X₁ ≠ X₂)
    (hX : X ∈ C) (hX₁ : X₁ ∉ C) (hX₂ : X₂ ∉ C) :
    PairEquiv A C (insert X₂ (C.erase X)) := by
  have hdisj : Disjoint C {X₁, X₂} := by
    rw [Finset.disjoint_right]
    intro V hV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl <;> assumption
  have hstep1 : PairStepPlus A C (C ∪ {X₁, X₂}) :=
    ⟨{X₁, X₂}, h12, hdisj, by simp⟩
  have hsub : ({X, X₁} : Finset (Finset S)) ⊆ C ∪ {X₁, X₂} := by
    intro V hV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with rfl | rfl
    · exact Finset.mem_union_left _ hX
    · exact Finset.mem_union_right _ (by simp)
  have hstep2 : PairStepMinus A (C ∪ {X₁, X₂}) (insert X₂ (C.erase X)) := by
    rw [pairStepMinus_iff]
    refine ⟨{X, X₁}, h01, hsub, ?_⟩
    ext V
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, Set.mem_sdiff,
      Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hVX, hVC⟩)
      · exact ⟨Or.inr (Or.inr rfl), by simp [hXX₂.symm, hX₁X₂.symm]⟩
      · refine ⟨Or.inl hVC, ?_⟩
        rintro (rfl | rfl)
        · exact hVX rfl
        · exact hX₁ hVC
    · rintro ⟨hV, hnot⟩
      have hVX : V ≠ X := fun h ↦ hnot (Or.inl h)
      have hVX₁ : V ≠ X₁ := fun h ↦ hnot (Or.inr h)
      rcases hV with hVC | rfl | rfl
      · exact Or.inr ⟨hVX, hVC⟩
      · exact (hVX₁ rfl).elim
      · exact Or.inl rfl
  exact (Relation.ReflTransGen.single (r := PairStep A) (Or.inl hstep1)).trans
    (Relation.ReflTransGen.single (r := PairStep A) (Or.inr hstep2))

/-- **Chaining lemma (erasing)**: if `X ≠ X'` are elements of `C` with opposite cardinality
parity joined by a simple path `p` in `hypercubeGraph S` whose internal vertices lie outside `C`,
then `C` is equivalent to `(C.erase X).erase X'` using only adjacent pairs on `p`. -/
theorem pairEquiv_erase_of_isPath [DecidableEq S] {C : Finset (Finset S)} {X X' : Finset S}
    (hne : X ≠ X') (p : (hypercubeGraph S).Walk X X') (hp : p.IsPath)
    (hint : ∀ V ∈ p.support, V ≠ X → V ≠ X' → V ∉ C)
    (hpar : (-1 : ℤ) ^ X.card ≠ (-1 : ℤ) ^ X'.card)
    (hX : X ∈ C) (hX' : X' ∈ C) :
    PairEquiv (allowedAdjPairs p.support.toFinset) C ((C.erase X).erase X') := by
  match p with
  | .nil => exact (hne rfl).elim
  | .cons (v := Y) hadj .nil =>
    have hPmem : ({X, Y} : Finset (Finset S)) ∈
        allowedAdjPairs (SimpleGraph.Walk.cons hadj .nil).support.toFinset := by
      refine ⟨hypercubeGraph_adj_iff_isAdjacentPair.mp hadj, ?_⟩
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      simp [hV]
    have hsub : ({X, Y} : Finset (Finset S)) ⊆ C := by
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> assumption
    have hstep : PairStepMinus (allowedAdjPairs (SimpleGraph.Walk.cons hadj .nil).support.toFinset)
        C ((C.erase X).erase Y) := by
      rw [pairStepMinus_iff]
      refine ⟨{X, Y}, hPmem, hsub, ?_⟩
      ext V
      simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      tauto
    exact Relation.ReflTransGen.single (r := PairStep _) (Or.inr hstep)
  | .cons (v := X₁) h01 (.cons (v := X₂) h12 q) =>
    have hp1 : (SimpleGraph.Walk.cons h12 q).IsPath := hp.of_cons
    have hX_not_tail : X ∉ (SimpleGraph.Walk.cons h12 q).support :=
      (SimpleGraph.Walk.cons_isPath_iff h01 _).mp hp |>.2
    have hX₁_not_q : X₁ ∉ q.support :=
      (SimpleGraph.Walk.cons_isPath_iff h12 q).mp hp1 |>.2
    have hq : q.IsPath := hp1.of_cons
    have hpar2 : (-1 : ℤ) ^ X₂.card = (-1 : ℤ) ^ X.card := by
      rw [neg_one_pow_card_adj h12, neg_one_pow_card_adj h01, neg_neg]
    have hX₂_ne_X' : X₂ ≠ X' := by
      intro h
      rw [h] at hpar2
      exact hpar hpar2.symm
    have hX₁_ne_X : X₁ ≠ X := h01.ne.symm
    have hX₁_ne_X' : X₁ ≠ X' := fun h ↦ hX₁_not_q (h ▸ q.end_mem_support)
    have hX₂_ne_X : X₂ ≠ X :=
      fun h ↦ hX_not_tail (h ▸ List.mem_cons_of_mem X₁ q.start_mem_support)
    have hX₁_ne_X₂ : X₁ ≠ X₂ := h12.ne
    have hX₁C : X₁ ∉ C := hint X₁ (by simp) hX₁_ne_X hX₁_ne_X'
    have hX₂C : X₂ ∉ C := hint X₂ (by simp) hX₂_ne_X hX₂_ne_X'
    set Ssup := (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 q)).support.toFinset
    have h01A : ({X, X₁} : Finset (Finset S)) ∈ allowedAdjPairs Ssup := by
      refine ⟨hypercubeGraph_adj_iff_isAdjacentPair.mp h01, ?_⟩
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> simp [Ssup]
    have h12A : ({X₁, X₂} : Finset (Finset S)) ∈ allowedAdjPairs Ssup := by
      refine ⟨hypercubeGraph_adj_iff_isAdjacentPair.mp h12, ?_⟩
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> simp [Ssup]
    have hfirst : PairEquiv (allowedAdjPairs Ssup) C (insert X₂ (C.erase X)) :=
      pairEquiv_step_two h01A h12A hX₂_ne_X.symm hX₁_ne_X₂ hX hX₁C hX₂C
    have hint_q : ∀ V ∈ q.support, V ≠ X₂ → V ≠ X' → V ∉ insert X₂ (C.erase X) := by
      intro V hVq hVX₂ hVX' hVC
      simp only [Finset.mem_insert, Finset.mem_erase] at hVC
      rcases hVC with rfl | ⟨hVX, hVC⟩
      · exact hVX₂ rfl
      · exact hint V (by simp [hVq]) hVX hVX' hVC
    have hX'C₂ : X' ∈ insert X₂ (C.erase X) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hX'⟩)
    have hrec := pairEquiv_erase_of_isPath hX₂_ne_X' q hq hint_q (hpar2.symm ▸ hpar)
      (Finset.mem_insert_self X₂ _) hX'C₂
    have hsub : q.support.toFinset ⊆ Ssup := by
      intro V hV
      simp only [List.mem_toFinset] at hV
      simp [Ssup, hV]
    have hsecond := hrec.mono (allowedAdjPairs_mono hsub)
    have hclean : ((insert X₂ (C.erase X)).erase X₂).erase X' = (C.erase X).erase X' := by
      rw [Finset.erase_insert (fun h ↦ hX₂C (Finset.mem_of_mem_erase h))]
    rw [hclean] at hsecond
    exact hfirst.trans hsecond

/-- **Chaining lemma (teleporting)**: if `X ∈ C` and `X' ∉ C` are distinct sets of equal
cardinality parity joined by a simple path `p` in `hypercubeGraph S` whose internal vertices lie
outside `C`, then `C` is equivalent to `insert X' (C.erase X)` using only adjacent pairs on `p`. -/
theorem pairEquiv_teleport_of_isPath [DecidableEq S] {C : Finset (Finset S)} {X X' : Finset S}
    (hne : X ≠ X') (p : (hypercubeGraph S).Walk X X') (hp : p.IsPath)
    (hint : ∀ V ∈ p.support, V ≠ X → V ≠ X' → V ∉ C)
    (hpar : (-1 : ℤ) ^ X.card = (-1 : ℤ) ^ X'.card)
    (hX : X ∈ C) (hX' : X' ∉ C) :
    PairEquiv (allowedAdjPairs p.support.toFinset) C (insert X' (C.erase X)) := by
  match p with
  | .nil => exact (hne rfl).elim
  | .cons hadj .nil => exact (neg_one_pow_card_ne_of_hypercubeGraph_adj hadj hpar).elim
  | .cons (v := X₁) h01 (.cons (v := X₂) h12 q) =>
    have hp1 : (SimpleGraph.Walk.cons h12 q).IsPath := hp.of_cons
    have hX_not_tail : X ∉ (SimpleGraph.Walk.cons h12 q).support :=
      (SimpleGraph.Walk.cons_isPath_iff h01 _).mp hp |>.2
    have hX₁_not_q : X₁ ∉ q.support :=
      (SimpleGraph.Walk.cons_isPath_iff h12 q).mp hp1 |>.2
    have hq : q.IsPath := hp1.of_cons
    have hpar2 : (-1 : ℤ) ^ X₂.card = (-1 : ℤ) ^ X.card := by
      rw [neg_one_pow_card_adj h12, neg_one_pow_card_adj h01, neg_neg]
    have hX₁_ne_X : X₁ ≠ X := h01.ne.symm
    have hX₁_ne_X' : X₁ ≠ X' := fun h ↦ hX₁_not_q (h ▸ q.end_mem_support)
    have hX₂_ne_X : X₂ ≠ X :=
      fun h ↦ hX_not_tail (h ▸ List.mem_cons_of_mem X₁ q.start_mem_support)
    have hX₁_ne_X₂ : X₁ ≠ X₂ := h12.ne
    have hX₁C : X₁ ∉ C := hint X₁ (by simp) hX₁_ne_X hX₁_ne_X'
    set Ssup := (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 q)).support.toFinset
    have h01A : ({X, X₁} : Finset (Finset S)) ∈ allowedAdjPairs Ssup := by
      refine ⟨hypercubeGraph_adj_iff_isAdjacentPair.mp h01, ?_⟩
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> simp [Ssup]
    have h12A : ({X₁, X₂} : Finset (Finset S)) ∈ allowedAdjPairs Ssup := by
      refine ⟨hypercubeGraph_adj_iff_isAdjacentPair.mp h12, ?_⟩
      intro V hV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hV
      rcases hV with rfl | rfl <;> simp [Ssup]
    by_cases hX₂X' : X₂ = X'
    · subst hX₂X'
      exact pairEquiv_step_two h01A h12A hne hX₁_ne_X₂ hX hX₁C hX'
    · have hX₂C : X₂ ∉ C := hint X₂ (by simp) hX₂_ne_X hX₂X'
      have hfirst : PairEquiv (allowedAdjPairs Ssup) C (insert X₂ (C.erase X)) :=
        pairEquiv_step_two h01A h12A hX₂_ne_X.symm hX₁_ne_X₂ hX hX₁C hX₂C
      have hint_q : ∀ V ∈ q.support, V ≠ X₂ → V ≠ X' → V ∉ insert X₂ (C.erase X) := by
        intro V hVq hVX₂ hVX' hVC
        simp only [Finset.mem_insert, Finset.mem_erase] at hVC
        rcases hVC with rfl | ⟨hVX, hVC⟩
        · exact hVX₂ rfl
        · exact hint V (by simp [hVq]) hVX hVX' hVC
      have hX'C₂ : X' ∉ insert X₂ (C.erase X) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨Ne.symm hX₂X', fun h ↦ hX' h.2⟩
      have hrec := pairEquiv_teleport_of_isPath hX₂X' q hq hint_q (hpar2.trans hpar)
        (Finset.mem_insert_self X₂ _) hX'C₂
      have hsub : q.support.toFinset ⊆ Ssup := by
        intro V hV
        simp only [List.mem_toFinset] at hV
        simp [Ssup, hV]
      have hsecond := hrec.mono (allowedAdjPairs_mono hsub)
      have hclean : insert X' ((insert X₂ (C.erase X)).erase X₂) = insert X' (C.erase X) := by
        rw [Finset.erase_insert (fun h ↦ hX₂C (Finset.mem_of_mem_erase h))]
      rw [hclean] at hsecond
      exact hfirst.trans hsecond

private lemma exists_isPath_in_config {G : Finset (Finset S)}
    (hG : IsConnectedConfig G) {A B : Finset S} (hA : A ∈ G) (hB : B ∈ G) :
    ∃ p : (hypercubeGraph S).Walk A B, p.IsPath ∧ ∀ V ∈ p.support, V ∈ G := by
  obtain ⟨q, hq⟩ := hG.exists_isPath ⟨A, hA⟩ ⟨B, hB⟩
  let f := (SimpleGraph.Embedding.induce (G := hypercubeGraph S) (G : Set (Finset S))).toHom
  have hf : ∀ x : (G : Set (Finset S)), f x = x.1 := fun _ ↦ rfl
  refine ⟨(q.map f).copy (hf ⟨A, hA⟩) (hf ⟨B, hB⟩),
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hq.map Subtype.val_injective), ?_⟩
  intro V hV
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hV
  obtain ⟨⟨W, hW⟩, _, rfl⟩ := hV
  exact hW

/-- **Fetching lemma**: inside a connected configuration `G`, if a subconfiguration `C ⊆ G` does
not have `C.card = |(eulerChar C)|`, then there exist `X, X' ∈ C` of opposite cardinality parity
connected by a simple path in `G` whose internal vertices lie outside `C`. -/
theorem exists_fetch_path {G C : Finset (Finset S)}
    (hG : IsConnectedConfig G) (hCG : C ⊆ G) (hne : C.card ≠ (eulerChar C).natAbs) :
    ∃ X ∈ C, ∃ X' ∈ C, ∃ p : (hypercubeGraph S).Walk X X',
      (-1 : ℤ) ^ X.card ≠ (-1 : ℤ) ^ X'.card ∧ p.IsPath ∧
      (∀ V ∈ p.support, V ∈ G) ∧ (∀ V ∈ p.support, V ≠ X → V ≠ X' → V ∉ C) := by
  classical
  have hdiff : ∃ A ∈ C, ∃ B ∈ C, (-1 : ℤ) ^ A.card ≠ (-1 : ℤ) ^ B.card := by
    rw [ne_eq, card_eq_natAbs_eulerChar_iff] at hne
    push Not at hne
    exact hne
  obtain ⟨A, hA, B, hB, hpar⟩ := hdiff
  obtain ⟨p₀, hp₀, hp₀G⟩ := exists_isPath_in_config hG (hCG hA) (hCG hB)
  have hshrink : ∀ (n : ℕ) {A B : Finset S} (_ : A ∈ C) (_ : B ∈ C)
      (p : (hypercubeGraph S).Walk A B), p.length ≤ n →
      (-1 : ℤ) ^ A.card ≠ (-1 : ℤ) ^ B.card → p.IsPath → (∀ V ∈ p.support, V ∈ G) →
      ∃ X ∈ C, ∃ X' ∈ C, ∃ q : (hypercubeGraph S).Walk X X',
        (-1 : ℤ) ^ X.card ≠ (-1 : ℤ) ^ X'.card ∧ q.IsPath ∧
        (∀ V ∈ q.support, V ∈ G) ∧ (∀ V ∈ q.support, V ≠ X → V ≠ X' → V ∉ C) := by
    intro n
    induction n with
    | zero =>
      intro A B _ _ p hlen hAB _ _
      have hnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      exact (hAB (congrArg (fun X : Finset S ↦ (-1 : ℤ) ^ X.card) hnil.eq)).elim
    | succ n ih =>
      intro A B hAC hBC p hlen hAB hp hpG
      by_cases hint : ∀ V ∈ p.support, V ≠ A → V ≠ B → V ∉ C
      · exact ⟨A, hAC, B, hBC, p, hAB, hp, hpG, hint⟩
      · push Not at hint
        obtain ⟨M, hMp, hMA, hMB, hMC⟩ := hint
        let p₁ := p.takeUntil M hMp
        let p₂ := p.dropUntil M hMp
        have happ : p₁.append p₂ = p := p.take_spec hMp
        have hlen_sum : p₁.length + p₂.length = p.length := by
          rw [← SimpleGraph.Walk.length_append, happ]
        have hp₁_pos : 0 < p₁.length :=
          Nat.pos_of_ne_zero fun h ↦ hMA (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq.symm
        have hp₂_pos : 0 < p₂.length :=
          Nat.pos_of_ne_zero fun h ↦ hMB (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq
        have hp₁_isPath : p₁.IsPath := (happ ▸ hp).of_append_left
        have hp₂_isPath : p₂.IsPath := (happ ▸ hp).of_append_right
        have hp₁G : ∀ V ∈ p₁.support, V ∈ G :=
          fun V hV ↦ hpG V (p.support_takeUntil_subset_support hMp hV)
        have hp₂G : ∀ V ∈ p₂.support, V ∈ G :=
          fun V hV ↦ hpG V (p.support_dropUntil_subset_support hMp hV)
        by_cases hAM : (-1 : ℤ) ^ A.card = (-1 : ℤ) ^ M.card
        · exact ih hMC hBC p₂ (by omega) (hAM ▸ hAB) hp₂_isPath hp₂G
        · exact ih hAC hMC p₁ (by omega) hAM hp₁_isPath hp₁G
  exact hshrink p₀.length hA hB p₀ le_rfl hpar hp₀ hp₀G

end ChainingAndFetching

section EulerCharEquiv

variable {S : Type*}

private lemma exists_pairEquiv_card_eq_natAbs_eulerChar
    {G C : Finset (Finset S)} (hG : IsConnectedConfig G) (hCG : C ⊆ G) :
    ∃ C', C' ⊆ G ∧ PairEquiv (allowedAdjPairs G) C C' ∧ C'.card = (eulerChar C').natAbs := by
  classical
  have haux : ∀ (n : ℕ) (C : Finset (Finset S)), C.card ≤ n → C ⊆ G →
      ∃ C', C' ⊆ G ∧ PairEquiv (allowedAdjPairs G) C C' ∧ C'.card = (eulerChar C').natAbs := by
    intro n
    induction n with
    | zero =>
      intro C hcard hCG
      have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hC
      exact ⟨∅, Finset.empty_subset _, PairEquiv.refl _, by simp⟩
    | succ n ih =>
      intro C hcard hCG
      by_cases heq : C.card = (eulerChar C).natAbs
      · exact ⟨C, hCG, PairEquiv.refl _, heq⟩
      · obtain ⟨X, hX, X', hX', p, hpar, hp, hpG, hint⟩ := exists_fetch_path hG hCG heq
        have hne : X ≠ X' := fun h ↦ hpar (by rw [h])
        have herase := pairEquiv_erase_of_isPath hne p hp hint hpar hX hX'
        have hsubG : p.support.toFinset ⊆ G := by
          intro V hV
          exact hpG V (List.mem_toFinset.mp hV)
        have hstep : PairEquiv (allowedAdjPairs G) C ((C.erase X).erase X') :=
          herase.mono (allowedAdjPairs_mono hsubG)
        have hC₁G : (C.erase X).erase X' ⊆ G :=
          (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hCG)
        have hcard₁ : ((C.erase X).erase X').card ≤ n := by
          have h1 : ((C.erase X).erase X').card ≤ (C.erase X).card := Finset.card_erase_le
          have h2 : (C.erase X).card = C.card - 1 := Finset.card_erase_of_mem hX
          have h3 : 0 < C.card := Finset.card_pos.mpr ⟨X, hX⟩
          omega
        obtain ⟨C', hC'G, hC'eq, hC'card⟩ := ih ((C.erase X).erase X') hcard₁ hC₁G
        exact ⟨C', hC'G, hstep.trans hC'eq, hC'card⟩
  exact haux C.card C le_rfl hCG

private lemma eulerChar_eq_card_mul_of_card_eq_natAbs {C : Finset (Finset S)}
    (hC : C.card = (eulerChar C).natAbs) {X : Finset S} (hX : X ∈ C) :
    eulerChar C = (C.card : ℤ) * (-1 : ℤ) ^ X.card := by
  have hsame := (card_eq_natAbs_eulerChar_iff C).mp hC
  rw [eulerChar_def]
  calc
    ∑ Y ∈ C, (-1 : ℤ) ^ Y.card = ∑ _Y ∈ C, (-1 : ℤ) ^ X.card :=
      Finset.sum_congr rfl fun Y hY ↦ hsame Y hY X hX
    _ = (C.card : ℤ) * (-1 : ℤ) ^ X.card := by simp

private lemma neg_one_pow_card_eq_of_pure_eulerChar_eq {C₁ C₂ : Finset (Finset S)}
    (h₁ : C₁.card = (eulerChar C₁).natAbs) (h₂ : C₂.card = (eulerChar C₂).natAbs)
    (he : eulerChar C₁ = eulerChar C₂) {X Y : Finset S} (hX : X ∈ C₁) (hY : Y ∈ C₂) :
    (-1 : ℤ) ^ X.card = (-1 : ℤ) ^ Y.card := by
  have hcard : C₁.card = C₂.card := by rw [h₁, he, ← h₂]
  have hmul : (C₁.card : ℤ) * (-1 : ℤ) ^ X.card = (C₁.card : ℤ) * (-1 : ℤ) ^ Y.card := by
    rw [← eulerChar_eq_card_mul_of_card_eq_natAbs h₁ hX, he,
      eulerChar_eq_card_mul_of_card_eq_natAbs h₂ hY, hcard]
  have hne : (C₁.card : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hX)
  exact mul_left_cancel₀ hne hmul

private lemma pairEquiv_teleport_same_parity [DecidableEq S]
    {G : Finset (Finset S)} :
    ∀ (n : ℕ) {C : Finset (Finset S)} {X X' : Finset S}
      (p : (hypercubeGraph S).Walk X X'), p.length ≤ n → p.IsPath →
      (∀ V ∈ p.support, V ∈ G) →
      (∀ V ∈ C, (-1 : ℤ) ^ V.card = (-1 : ℤ) ^ X.card) →
      (-1 : ℤ) ^ X.card = (-1 : ℤ) ^ X'.card →
      X ∈ C → X' ∉ C →
      PairEquiv (allowedAdjPairs G) C (insert X' (C.erase X)) := by
  intro n
  induction n with
  | zero =>
    intro C X X' p hlen _ _ _ _ hX hX'
    have hnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    exact (hX' (hnil.eq ▸ hX)).elim
  | succ n ih =>
    intro C X X' p hlen hp hpG hsame hpar hX hX'
    have hne : X ≠ X' := fun h ↦ hX' (h ▸ hX)
    by_cases hint : ∀ V ∈ p.support, V ≠ X → V ≠ X' → V ∉ C
    · have hsubG : p.support.toFinset ⊆ G :=
        fun V hV ↦ hpG V (List.mem_toFinset.mp hV)
      exact (pairEquiv_teleport_of_isPath hne p hp hint hpar hX hX').mono
        (allowedAdjPairs_mono hsubG)
    · push Not at hint
      obtain ⟨M, hMp, hMX, hMX', hMC⟩ := hint
      let p₁ := p.takeUntil M hMp
      let p₂ := p.dropUntil M hMp
      have happ : p₁.append p₂ = p := p.take_spec hMp
      have hlen_sum : p₁.length + p₂.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, happ]
      have hp₁_pos : 0 < p₁.length :=
        Nat.pos_of_ne_zero fun h ↦ hMX (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq.symm
      have hp₂_pos : 0 < p₂.length :=
        Nat.pos_of_ne_zero fun h ↦ hMX' (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq
      have hp₁_isPath : p₁.IsPath := (happ ▸ hp).of_append_left
      have hp₂_isPath : p₂.IsPath := (happ ▸ hp).of_append_right
      have hp₁G : ∀ V ∈ p₁.support, V ∈ G :=
        fun V hV ↦ hpG V (p.support_takeUntil_subset_support hMp hV)
      have hp₂G : ∀ V ∈ p₂.support, V ∈ G :=
        fun V hV ↦ hpG V (p.support_dropUntil_subset_support hMp hV)
      have hparM : (-1 : ℤ) ^ M.card = (-1 : ℤ) ^ X.card := hsame M hMC
      have hstep1 : PairEquiv (allowedAdjPairs G) C (insert X' (C.erase M)) :=
        ih p₂ (by omega) hp₂_isPath hp₂G (fun V hV ↦ (hsame V hV).trans hparM.symm)
          (hparM.trans hpar) hMC hX'
      let Cmid := insert X' (C.erase M)
      have hsame_mid : ∀ V ∈ Cmid, (-1 : ℤ) ^ V.card = (-1 : ℤ) ^ X.card := by
        intro V hV
        simp only [Cmid, Finset.mem_insert, Finset.mem_erase] at hV
        rcases hV with rfl | ⟨_, hVC⟩
        · exact hpar.symm
        · exact hsame V hVC
      have hX_mid : X ∈ Cmid :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hMX.symm, hX⟩)
      have hM_not_mid : M ∉ Cmid := by
        simp only [Cmid, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hMX', fun h ↦ h.1 rfl⟩
      have hstep2 : PairEquiv (allowedAdjPairs G) Cmid (insert M (Cmid.erase X)) :=
        ih p₁ (by omega) hp₁_isPath hp₁G hsame_mid hparM.symm hX_mid hM_not_mid
      have hclean : insert M (Cmid.erase X) = insert X' (C.erase X) := by
        ext V
        simp only [Cmid, Finset.mem_insert, Finset.mem_erase]
        by_cases hVM : V = M
        · subst hVM
          simp [hMX, hMC]
        · by_cases hVX' : V = X'
          · subst hVX'
            simp [hne.symm]
          · simp [hVM, hVX']
      rw [hclean] at hstep2
      exact hstep1.trans hstep2

private lemma pairEquiv_of_pure_eulerChar_eq [DecidableEq S]
    {G C₂ : Finset (Finset S)} (hG : IsConnectedConfig G)
    (h₂ : C₂ ⊆ G) (hcard₂ : C₂.card = (eulerChar C₂).natAbs) :
    ∀ (n : ℕ) (C₁ : Finset (Finset S)), C₁ ⊆ G → C₁.card = (eulerChar C₁).natAbs →
      eulerChar C₁ = eulerChar C₂ → (C₁ \ C₂).card = n →
      PairEquiv (allowedAdjPairs G) C₁ C₂ := by
  intro n
  induction n with
  | zero =>
    intro C₁ _ hcard₁ he hsdiff
    have hsub : C₁ ⊆ C₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)
    have hcard_eq : C₁.card = C₂.card := by rw [hcard₁, he, ← hcard₂]
    have hEq : C₁ = C₂ := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    subst hEq
    exact PairEquiv.refl _
  | succ n ih =>
    intro C₁ h₁ hcard₁ he hsdiff
    have hne₁ : (C₁ \ C₂).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨X, hX⟩ := hne₁
    have hXC₁ : X ∈ C₁ := (Finset.mem_sdiff.mp hX).1
    have hXC₂ : X ∉ C₂ := (Finset.mem_sdiff.mp hX).2
    have hcard_eq : C₁.card = C₂.card := by rw [hcard₁, he, ← hcard₂]
    have hne₂ : (C₂ \ C₁).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hEq : C₂ = C₁ := Finset.eq_of_subset_of_card_le hempty hcard_eq.symm.ge
      exact hXC₂ (hEq ▸ hXC₁)
    obtain ⟨X', hX'⟩ := hne₂
    have hX'C₂ : X' ∈ C₂ := (Finset.mem_sdiff.mp hX').1
    have hX'C₁ : X' ∉ C₁ := (Finset.mem_sdiff.mp hX').2
    obtain ⟨p, hp, hpG⟩ := exists_isPath_in_config hG (h₁ hXC₁) (h₂ hX'C₂)
    have hpar : (-1 : ℤ) ^ X.card = (-1 : ℤ) ^ X'.card :=
      neg_one_pow_card_eq_of_pure_eulerChar_eq hcard₁ hcard₂ he hXC₁ hX'C₂
    have hsame : ∀ V ∈ C₁, (-1 : ℤ) ^ V.card = (-1 : ℤ) ^ X.card :=
      fun V hV ↦ (card_eq_natAbs_eulerChar_iff C₁).mp hcard₁ V hV X hXC₁
    let C₁' := insert X' (C₁.erase X)
    have hstep : PairEquiv (allowedAdjPairs G) C₁ C₁' :=
      pairEquiv_teleport_same_parity p.length p le_rfl hp hpG hsame hpar hXC₁ hX'C₁
    have h₁' : C₁' ⊆ G := by
      intro V hV
      simp only [C₁', Finset.mem_insert, Finset.mem_erase] at hV
      rcases hV with rfl | ⟨_, hVC₁⟩
      · exact h₂ hX'C₂
      · exact h₁ hVC₁
    have he' : eulerChar C₁' = eulerChar C₂ :=
      (hstep.eulerChar_eq fun _ hP ↦ (mem_allowedAdjPairs.mp hP).1).symm.trans he
    have hcard₁' : C₁'.card = (eulerChar C₁').natAbs := by
      have hX'not : X' ∉ C₁.erase X := fun h ↦ hX'C₁ (Finset.mem_of_mem_erase h)
      have hcard_step : C₁'.card = C₁.card := by
        rw [Finset.card_insert_of_notMem hX'not, Finset.card_erase_of_mem hXC₁]
        have hpos : 0 < C₁.card := Finset.card_pos.mpr ⟨X, hXC₁⟩
        omega
      rw [hcard_step, hcard₁, he, ← he']
    have hsdiff' : (C₁' \ C₂).card = n := by
      have hEq : C₁' \ C₂ = (C₁ \ C₂).erase X := by
        ext V
        simp only [C₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hVX' : V = X'
        · subst hVX'
          simp [hX'C₂]
        · simp [hVX', and_assoc]
      rw [hEq, Finset.card_erase_of_mem hX, hsdiff]
      simp
    exact hstep.trans (ih C₁' h₁' hcard₁' he' hsdiff')

/-- **Euler characteristic equivalence**: two configurations `C₁, C₂` contained in a connected
configuration `G` have the same Euler characteristic if and only if they are equivalent under
adding and removing adjacent pairs contained in `G`. -/
theorem eulerChar_eq_iff_pairEquiv {G C₁ C₂ : Finset (Finset S)}
    (hG : IsConnectedConfig G) (h₁ : C₁ ⊆ G) (h₂ : C₂ ⊆ G) :
    eulerChar C₁ = eulerChar C₂ ↔ PairEquiv (allowedAdjPairs G) C₁ C₂ := by
  classical
  constructor
  · intro he
    obtain ⟨C₁', h₁', heq₁, hcard₁⟩ := exists_pairEquiv_card_eq_natAbs_eulerChar hG h₁
    obtain ⟨C₂', h₂', heq₂, hcard₂⟩ := exists_pairEquiv_card_eq_natAbs_eulerChar hG h₂
    have he' : eulerChar C₁' = eulerChar C₂' := by
      rw [← heq₁.eulerChar_eq fun _ hP ↦ (mem_allowedAdjPairs.mp hP).1, he,
        heq₂.eulerChar_eq fun _ hP ↦ (mem_allowedAdjPairs.mp hP).1]
    have hmid : PairEquiv (allowedAdjPairs G) C₁' C₂' :=
      pairEquiv_of_pure_eulerChar_eq hG h₂' hcard₂ (C₁' \ C₂').card C₁' h₁' hcard₁ he' rfl
    exact heq₁.trans (hmid.trans heq₂.symm)
  · exact fun h ↦ h.eulerChar_eq fun _ hP ↦ (mem_allowedAdjPairs.mp hP).1

/-- Concrete witness of `eulerChar_eq_iff_pairEquiv` on a connected proper subset of
`Finset (Fin 3)` with negative Euler characteristic `-1`. -/
theorem pairEquiv_witness_fin3_neg_eulerChar :
    let G : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, {0, 1}}
    let C₁ : Finset (Finset (Fin 3)) := {∅, {0}, {1}}
    let C₂ : Finset (Finset (Fin 3)) := {{2}}
    G ≠ Finset.univ ∧ IsConnectedConfig G ∧
      eulerChar C₁ = -1 ∧ eulerChar C₂ = -1 ∧
      PairEquiv (allowedAdjPairs G) C₁ C₂ := by
  intro G C₁ C₂
  have hproper : G ≠ Finset.univ := by
    intro h
    have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ G := h ▸ Finset.mem_univ _
    exact absurd hmem (by decide)
  have hlower : IsLowerSet (G : Set (Finset (Fin 3))) := by
    intro X Y hYX hXG
    have hdec : ∀ A ∈ G, ∀ B ∈ A.powerset, B ∈ G := by decide
    exact hdec X hXG Y (Finset.mem_powerset.mpr hYX)
  have hG : IsConnectedConfig G := by
    have hfilt : G.filter (∅ ⊆ ·) = G := by
      ext X
      simp
    rw [← hfilt]
    exact isConnectedConfig_inter_Ici_of_isLowerSet hlower (by decide : (∅ : Finset (Fin 3)) ∈ G)
  have h₁ : C₁ ⊆ G := by decide
  have h₂ : C₂ ⊆ G := by decide
  have he₁ : eulerChar C₁ = -1 := by
    simp [C₁, eulerChar_def]
  have he₂ : eulerChar C₂ = -1 := by
    simp [C₂, eulerChar_def]
  exact ⟨hproper, hG, he₁, he₂, (eulerChar_eq_iff_pairEquiv hG h₁ h₂).mp (by rw [he₁, he₂])⟩

end EulerCharEquiv

end

end Papers.arxiv_2401_16210
