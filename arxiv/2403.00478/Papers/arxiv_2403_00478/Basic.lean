module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Admissable sets do not exist
   for all parameters", arXiv:2403.00478, https://arxiv.org/abs/2403.00478. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Admissible Sets: Basic Definitions, Clashes, and Involution

This module formalizes the foundational definitions from Section 1 and Section 2 of Luke Pebody,
*Admissible sets do not exist for all parameters* (`arXiv:2403.00478`): supports of vectors in
$\{0, 1, 2\}^m$, support fibers $V_S$, $I(m, w)$ sets, two-element and three-element clashes,
admissible sets, the coordinate-inversion involution $v \mapsto v^*$, and restriction to coordinate
subsets.

## Main declarations

- `Papers.arxiv_2403_00478.vecSupp`: support $\{i \in [m] \mid v_i \ne 0\}$ of
  $v \in \{0, 1, 2\}^m$.
- `Papers.arxiv_2403_00478.vecsWithSupp`: the fiber $V_S$ of vectors with support $S$, with
  `card_vecsWithSupp` proving $|V_S| = 2^{|S|}$.
- `Papers.arxiv_2403_00478.IsI`: predicate characterizing $I(m, w)$ sets, with `card_of_isI`
  proving $|A| = \binom{m}{w}$ and `vecOfSupp` extracting the unique vector for each $w$-subset.
- `Papers.arxiv_2403_00478.IsTwoClash`, `Papers.arxiv_2403_00478.IsClashCoord`,
  `Papers.arxiv_2403_00478.IsThreeClash`, `Papers.arxiv_2403_00478.IsAdmissible`,
  `Papers.arxiv_2403_00478.IsIAdmissible`: clash predicates, equivalences between the equivalent
  coordinate clash formulations, and `isIAdmissible_iff_no_threeClash`.
- `Papers.arxiv_2403_00478.starFin3`, `Papers.arxiv_2403_00478.starVec`: the involution
  sending $0 \mapsto 0$ and $a \mapsto 3 - a$ for $a \in \{1, 2\}$.
- `Papers.arxiv_2403_00478.restrictSub`: restriction of an $I(m, w)$ admissible set to a
  coordinate subset $T \subseteq [m]$ of cardinality $k$.

## Source correspondence

Corresponds to Section 1 (`admissable.tex:76-105`) and the involution definition in Section 2
(`admissable.tex:153-159`) of `arXiv:2403.00478`.

## Formalization Notes

None for the definitions and equivalences in this module.
-/

@[expose] public section

namespace Papers.arxiv_2403_00478

/-! ### 1. Supports, Fibers $V_S$, and $I(m, w)$ Sets -/

section SupportsAndI

/-- Support of a vector `v : Fin m → Fin 3`: the finset of coordinates `i` where `v i ≠ 0`. -/
def vecSupp {m : ℕ} (v : Fin m → Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ v i ≠ 0)

/-- Definitional equality for `vecSupp`. -/
lemma vecSupp_def {m : ℕ} (v : Fin m → Fin 3) :
    vecSupp v = Finset.univ.filter (fun i ↦ v i ≠ 0) := rfl

/-- Membership characterization for `vecSupp`. -/
@[simp, grind =]
lemma mem_vecSupp {m : ℕ} {v : Fin m → Fin 3} {i : Fin m} :
    i ∈ vecSupp v ↔ v i ≠ 0 := by
  simp [vecSupp]

/-- Characterization of `vecSupp v = ∅`: every coordinate of `v` is `0`. -/
lemma vecSupp_eq_empty_iff {m : ℕ} {v : Fin m → Fin 3} :
    vecSupp v = ∅ ↔ v = 0 := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

/-- The set $V_S$ of all vectors in $\{0, 1, 2\}^m$ with support equal to `S`. -/
def vecsWithSupp {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun v ↦ vecSupp v = S)

/-- Definitional equality for `vecsWithSupp`. -/
lemma vecsWithSupp_def {m : ℕ} (S : Finset (Fin m)) :
    vecsWithSupp S = Finset.univ.filter (fun v ↦ vecSupp v = S) := rfl

/-- Membership characterization for `vecsWithSupp`. -/
@[simp, grind =]
lemma mem_vecsWithSupp {m : ℕ} {S : Finset (Fin m)} {v : Fin m → Fin 3} :
    v ∈ vecsWithSupp S ↔ vecSupp v = S := by
  simp [vecsWithSupp]

private def nonzeroToFin2 (x : Fin 3) : Fin 2 :=
  if x = 1 then 0 else 1

private def fin2ToNonzero (b : Fin 2) : Fin 3 :=
  if b = 0 then 1 else 2

private lemma fin2ToNonzero_ne_zero (b : Fin 2) : fin2ToNonzero b ≠ 0 := by
  fin_cases b <;> decide

private lemma nonzeroToFin2_fin2ToNonzero (b : Fin 2) :
    nonzeroToFin2 (fin2ToNonzero b) = b := by
  fin_cases b <;> decide

private lemma fin2ToNonzero_nonzeroToFin2 {x : Fin 3} (hx : x ≠ 0) :
    fin2ToNonzero (nonzeroToFin2 x) = x := by
  fin_cases x <;> simp_all [nonzeroToFin2, fin2ToNonzero]

/-- Cardinality of the support fiber $V_S$: $|V_S| = 2^{|S|}$. -/
theorem card_vecsWithSupp {m : ℕ} (S : Finset (Fin m)) :
    (vecsWithSupp S).card = 2 ^ S.card := by
  classical
  have hcard : Fintype.card (S → Fin 2) = 2 ^ S.card := by
    simp
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij
    (fun v _ i ↦ nonzeroToFin2 (v i.1))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun g _ ↦ ?_)
  · have hs₁ : vecSupp v₁ = S := (mem_vecsWithSupp.mp hv₁)
    have hs₂ : vecSupp v₂ = S := (mem_vecsWithSupp.mp hv₂)
    funext i
    by_cases hi : i ∈ S
    · have h1 : v₁ i ≠ 0 := mem_vecSupp.mp (hs₁ ▸ hi)
      have h2 : v₂ i ≠ 0 := mem_vecSupp.mp (hs₂ ▸ hi)
      have hfg := congrFun heq ⟨i, hi⟩
      calc v₁ i = fin2ToNonzero (nonzeroToFin2 (v₁ i)) := (fin2ToNonzero_nonzeroToFin2 h1).symm
        _ = fin2ToNonzero (nonzeroToFin2 (v₂ i)) := congrArg fin2ToNonzero hfg
        _ = v₂ i := fin2ToNonzero_nonzeroToFin2 h2
    · have h1 : v₁ i = 0 := by by_contra hne; exact hi (hs₁ ▸ mem_vecSupp.mpr hne)
      have h2 : v₂ i = 0 := by by_contra hne; exact hi (hs₂ ▸ mem_vecSupp.mpr hne)
      exact h1.trans h2.symm
  · let v : Fin m → Fin 3 := fun i ↦ if hi : i ∈ S then fin2ToNonzero (g ⟨i, hi⟩) else 0
    have hsupp : vecSupp v = S := by
      ext i
      rw [mem_vecSupp]
      by_cases hi : i ∈ S
      · simp [v, hi, fin2ToNonzero_ne_zero]
      · simp [v, hi]
    refine ⟨v, mem_vecsWithSupp.mpr hsupp, ?_⟩
    funext ⟨i, hi⟩
    simp [v, hi, nonzeroToFin2_fin2ToNonzero]

/-- A subset `A ⊆ {0, 1, 2}^m` is an `I(m, w)` set if every element of `A` has support size `w`
and `A` contains a unique element of $V_S$ for every `S ⊆ Fin m` of cardinality `w`. -/
def IsI (m w : ℕ) (A : Finset (Fin m → Fin 3)) : Prop :=
  (∀ v ∈ A, (vecSupp v).card = w) ∧
    ∀ S : Finset (Fin m), S.card = w → ∃! v, v ∈ A ∧ vecSupp v = S

/-- Definitional equality for `IsI`. -/
lemma isI_def {m w : ℕ} {A : Finset (Fin m → Fin 3)} :
    IsI m w A =
      ((∀ v ∈ A, (vecSupp v).card = w) ∧
        ∀ S : Finset (Fin m), S.card = w → ∃! v, v ∈ A ∧ vecSupp v = S) := rfl

/-- Unfolding characterization of `IsI`. -/
@[simp, grind =]
lemma isI_iff {m w : ℕ} {A : Finset (Fin m → Fin 3)} :
    IsI m w A ↔
      (∀ v ∈ A, (vecSupp v).card = w) ∧
        ∀ S : Finset (Fin m), S.card = w → ∃! v, v ∈ A ∧ vecSupp v = S := Iff.rfl

/-- Characterization of `IsI` via fiber intersection cardinalities $|A \cap V_S| = 1$. -/
theorem isI_iff_card_inter_eq_one {m w : ℕ} {A : Finset (Fin m → Fin 3)} :
    IsI m w A ↔
      (∀ v ∈ A, (vecSupp v).card = w) ∧
        ∀ S : Finset (Fin m), S.card = w → (A ∩ vecsWithSupp S).card = 1 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨v, ⟨hvA, hvS⟩, huniq⟩
    refine ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr
      ⟨hvA, mem_vecsWithSupp.mpr hvS⟩, fun u hu ↦ ?_⟩⟩
    rcases Finset.mem_inter.mp hu with ⟨huA, huS⟩
    exact huniq u ⟨huA, mem_vecsWithSupp.mp huS⟩
  · rintro ⟨v, hv⟩
    have hvmem : v ∈ A ∩ vecsWithSupp S := hv ▸ Finset.mem_singleton_self v
    rcases Finset.mem_inter.mp hvmem with ⟨hvA, hvS⟩
    refine ⟨v, ⟨hvA, mem_vecsWithSupp.mp hvS⟩, fun u ⟨huA, huS⟩ ↦ ?_⟩
    have humem : u ∈ ({v} : Finset (Fin m → Fin 3)) :=
      hv ▸ Finset.mem_inter.mpr ⟨huA, mem_vecsWithSupp.mpr huS⟩
    exact Finset.mem_singleton.mp humem

/-- An `I(m, w)` set has cardinality $\binom{m}{w}$. -/
theorem card_of_isI {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A) :
    A.card = Nat.choose m w := by
  classical
  have hpow : (Finset.univ.powersetCard w : Finset (Finset (Fin m))).card = Nat.choose m w := by
    simp
  rw [← hpow]
  refine Finset.card_bij
    (fun v _ ↦ vecSupp v)
    (fun v hv ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA.1 v hv⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    (fun S hS ↦ ?_)
  · have hScard : (vecSupp v₁).card = w := hA.1 v₁ hv₁
    obtain ⟨v, -, huniq⟩ := hA.2 (vecSupp v₁) hScard
    exact (huniq v₁ ⟨hv₁, rfl⟩).trans (huniq v₂ ⟨hv₂, heq.symm⟩).symm
  · obtain ⟨v, ⟨hvA, hvS⟩, _⟩ := hA.2 S (Finset.mem_powersetCard.mp hS).2
    exact ⟨v, hvA, hvS⟩

/-- The unique element of an `I(m, w)` set `A` having support `S` (for `S.card = w`). -/
noncomputable def vecOfSupp {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A)
    (S : Finset (Fin m)) (hS : S.card = w) : Fin m → Fin 3 :=
  (hA.2 S hS).exists.choose

/-- Membership of `vecOfSupp hA S hS` in `A`. -/
lemma vecOfSupp_mem {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A)
    {S : Finset (Fin m)} (hS : S.card = w) :
    vecOfSupp hA S hS ∈ A :=
  (hA.2 S hS).exists.choose_spec.1

/-- Support of `vecOfSupp hA S hS` equals `S`. -/
@[simp]
lemma vecSupp_vecOfSupp {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A)
    {S : Finset (Fin m)} (hS : S.card = w) :
    vecSupp (vecOfSupp hA S hS) = S :=
  (hA.2 S hS).exists.choose_spec.2

/-- Uniqueness characterization of `vecOfSupp`: any `v ∈ A` with `vecSupp v = S` equals
`vecOfSupp hA S hS`. -/
lemma eq_vecOfSupp {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A)
    {S : Finset (Fin m)} (hS : S.card = w) {v : Fin m → Fin 3}
    (hvA : v ∈ A) (hvS : vecSupp v = S) :
    v = vecOfSupp hA S hS := by
  obtain ⟨u, _, huniq⟩ := hA.2 S hS
  exact (huniq v ⟨hvA, hvS⟩).trans (huniq _ ⟨vecOfSupp_mem hA hS, vecSupp_vecOfSupp hA hS⟩).symm

/-- Injectivity of `vecOfSupp` on distinct supports of size `w`. -/
lemma vecOfSupp_ne_of_ne {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hA : IsI m w A)
    {S₁ S₂ : Finset (Fin m)} (hS₁ : S₁.card = w) (hS₂ : S₂.card = w) (hne : S₁ ≠ S₂) :
    vecOfSupp hA S₁ hS₁ ≠ vecOfSupp hA S₂ hS₂ := by
  intro heq
  apply hne
  rw [← vecSupp_vecOfSupp hA hS₁, ← vecSupp_vecOfSupp hA hS₂, heq]

end SupportsAndI

/-! ### 2. Clashes and Admissible Sets -/

section ClashesAndAdmissible

/-- Two distinct vectors `v₁ ≠ v₂` form a two-element clash (`vecSupp v₁ ⊆ vecSupp v₂`). -/
def IsTwoClash {m : ℕ} (v₁ v₂ : Fin m → Fin 3) : Prop :=
  v₁ ≠ v₂ ∧ vecSupp v₁ ⊆ vecSupp v₂

/-- Definitional equality for `IsTwoClash`. -/
lemma isTwoClash_def {m : ℕ} (v₁ v₂ : Fin m → Fin 3) :
    IsTwoClash v₁ v₂ = (v₁ ≠ v₂ ∧ vecSupp v₁ ⊆ vecSupp v₂) := rfl

/-- Unfolding characterization of `IsTwoClash`. -/
@[simp, grind =]
lemma isTwoClash_iff {m : ℕ} {v₁ v₂ : Fin m → Fin 3} :
    IsTwoClash v₁ v₂ ↔ v₁ ≠ v₂ ∧ vecSupp v₁ ⊆ vecSupp v₂ := Iff.rfl

/-- Coordinatewise clash condition for a triple `(a, b, c) ∈ {0, 1, 2}^3`: neither exactly one
entry is nonzero, nor are all three entries pairwise distinct. -/
def IsClashCoord (a b c : Fin 3) : Prop :=
  ¬ ((a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0)) ∧
    ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c)

/-- Definitional equality for `IsClashCoord`. -/
lemma isClashCoord_def (a b c : Fin 3) :
    IsClashCoord a b c =
      (¬ ((a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0)) ∧
        ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c)) := rfl

/-- Decidability of `IsClashCoord`. -/
instance instDecidableIsClashCoord (a b c : Fin 3) : Decidable (IsClashCoord a b c) := by
  unfold IsClashCoord
  infer_instance

/-- Equivalence with the abstract formulation: neither exactly one entry is nonzero, nor are
exactly two entries nonzero and different. -/
theorem isClashCoord_iff_abstract (a b c : Fin 3) :
    IsClashCoord a b c ↔
      ¬ ((a ≠ 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c ≠ 0)) ∧
        ¬ ((a = 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c) ∨ (b = 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c) ∨
          (c = 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Equivalence with the explicit three-case characterization: none are nonzero, all three are
nonzero, or exactly two are nonzero and equal. -/
theorem isClashCoord_iff_cases (a b c : Fin 3) :
    IsClashCoord a b c ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
        (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
        (a = 0 ∧ b ≠ 0 ∧ b = c) ∨
        (b = 0 ∧ a ≠ 0 ∧ a = c) ∨
        (c = 0 ∧ a ≠ 0 ∧ a = b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Coordinatewise clash condition is symmetric under permuting `(a, b, c)`. -/
lemma isClashCoord_swap₁₂ {a b c : Fin 3} (h : IsClashCoord a b c) :
    IsClashCoord b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [IsClashCoord]

/-- Coordinatewise clash condition is symmetric under swapping the last two entries. -/
lemma isClashCoord_swap₂₃ {a b c : Fin 3} (h : IsClashCoord a b c) :
    IsClashCoord a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [IsClashCoord]

/-- Three distinct vectors `v₁, v₂, v₃ ∈ {0, 1, 2}^m` form a three-element clash if every
coordinate satisfies `IsClashCoord`. -/
def IsThreeClash {m : ℕ} (v₁ v₂ v₃ : Fin m → Fin 3) : Prop :=
  v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ ∀ i : Fin m, IsClashCoord (v₁ i) (v₂ i) (v₃ i)

/-- Definitional equality for `IsThreeClash`. -/
lemma isThreeClash_def {m : ℕ} (v₁ v₂ v₃ : Fin m → Fin 3) :
    IsThreeClash v₁ v₂ v₃ =
      (v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ ∀ i : Fin m, IsClashCoord (v₁ i) (v₂ i) (v₃ i)) := rfl

/-- Unfolding characterization of `IsThreeClash`. -/
@[simp, grind =]
lemma isThreeClash_iff {m : ℕ} {v₁ v₂ v₃ : Fin m → Fin 3} :
    IsThreeClash v₁ v₂ v₃ ↔
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ ∀ i : Fin m, IsClashCoord (v₁ i) (v₂ i) (v₃ i) := Iff.rfl

/-- Symmetry of `IsThreeClash` under swapping the first two vectors. -/
lemma IsThreeClash.swap₁₂ {m : ℕ} {v₁ v₂ v₃ : Fin m → Fin 3} (h : IsThreeClash v₁ v₂ v₃) :
    IsThreeClash v₂ v₁ v₃ :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun i ↦ isClashCoord_swap₁₂ (h.2.2.2 i)⟩

/-- Symmetry of `IsThreeClash` under swapping the last two vectors. -/
lemma IsThreeClash.swap₂₃ {m : ℕ} {v₁ v₂ v₃ : Fin m → Fin 3} (h : IsThreeClash v₁ v₂ v₃) :
    IsThreeClash v₁ v₃ v₂ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun i ↦ isClashCoord_swap₂₃ (h.2.2.2 i)⟩

/-- A subset `A ⊆ {0, 1, 2}^m` is admissible if it contains neither a two-element clash nor a
three-element clash. -/
def IsAdmissible {m : ℕ} (A : Finset (Fin m → Fin 3)) : Prop :=
  (∀ v₁ ∈ A, ∀ v₂ ∈ A, ¬ IsTwoClash v₁ v₂) ∧
    (∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreeClash v₁ v₂ v₃)

/-- Definitional equality for `IsAdmissible`. -/
lemma isAdmissible_def {m : ℕ} (A : Finset (Fin m → Fin 3)) :
    IsAdmissible A =
      ((∀ v₁ ∈ A, ∀ v₂ ∈ A, ¬ IsTwoClash v₁ v₂) ∧
        (∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreeClash v₁ v₂ v₃)) := rfl

/-- Unfolding characterization of `IsAdmissible`. -/
@[simp, grind =]
lemma isAdmissible_iff {m : ℕ} {A : Finset (Fin m → Fin 3)} :
    IsAdmissible A ↔
      (∀ v₁ ∈ A, ∀ v₂ ∈ A, ¬ IsTwoClash v₁ v₂) ∧
        (∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreeClash v₁ v₂ v₃) := Iff.rfl

/-- A subset `A ⊆ {0, 1, 2}^m` is an `I(m, w)` admissible set if it satisfies both `IsI m w A`
and `IsAdmissible A`. -/
def IsIAdmissible (m w : ℕ) (A : Finset (Fin m → Fin 3)) : Prop :=
  IsI m w A ∧ IsAdmissible A

/-- Definitional equality for `IsIAdmissible`. -/
lemma isIAdmissible_def (m w : ℕ) (A : Finset (Fin m → Fin 3)) :
    IsIAdmissible m w A = (IsI m w A ∧ IsAdmissible A) := rfl

/-- Unfolding characterization of `IsIAdmissible`. -/
@[simp, grind =]
lemma isIAdmissible_iff {m w : ℕ} {A : Finset (Fin m → Fin 3)} :
    IsIAdmissible m w A ↔ IsI m w A ∧ IsAdmissible A := Iff.rfl

/-- Every `I(m, w)` set has an antichain of supports, so it contains no two-element clashes; thus
it is admissible if and only if it contains no three-element clash. -/
theorem isIAdmissible_iff_no_threeClash {m w : ℕ} {A : Finset (Fin m → Fin 3)} (hI : IsI m w A) :
    IsIAdmissible m w A ↔ ∀ v₁ ∈ A, ∀ v₂ ∈ A, ∀ v₃ ∈ A, ¬ IsThreeClash v₁ v₂ v₃ := by
  rw [isIAdmissible_iff, isAdmissible_iff, and_iff_right hI]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun v₁ hv₁ v₂ hv₂ hclash ↦ ?_, h⟩⟩
  have hsub : vecSupp v₁ ⊆ vecSupp v₂ := hclash.2
  have hcard : (vecSupp v₁).card = (vecSupp v₂).card := (hI.1 v₁ hv₁).trans (hI.1 v₂ hv₂).symm
  have heq_supp : vecSupp v₁ = vecSupp v₂ := (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  obtain ⟨u, _, huniq⟩ := hI.2 (vecSupp v₁) (hI.1 v₁ hv₁)
  exact hclash.1 ((huniq v₁ ⟨hv₁, rfl⟩).trans (huniq v₂ ⟨hv₂, heq_supp.symm⟩).symm)

end ClashesAndAdmissible

/-! ### 3. Coordinate Involution $v \mapsto v^*$ and Coordinate Restriction -/

section InvolutionAndRestriction

/-- Coordinate involution on `{0, 1, 2}`: fixes `0` and swaps `1 ↔ 2` ($a \mapsto 3 - a$). -/
def starFin3 (x : Fin 3) : Fin 3 :=
  if x = 0 then 0 else if x = 1 then 2 else 1

/-- Definitional equality for `starFin3`. -/
lemma starFin3_def (x : Fin 3) :
    starFin3 x = if x = 0 then 0 else if x = 1 then 2 else 1 := rfl

@[simp]
lemma starFin3_zero : starFin3 0 = 0 := rfl

@[simp]
lemma starFin3_one : starFin3 1 = 2 := rfl

@[simp]
lemma starFin3_two : starFin3 2 = 1 := rfl

/-- Involution law `starFin3 (starFin3 x) = x`. -/
@[simp]
lemma starFin3_starFin3 (x : Fin 3) : starFin3 (starFin3 x) = x := by
  fin_cases x <;> decide

/-- `starFin3 x = 0` iff `x = 0`. -/
@[simp]
lemma starFin3_eq_zero_iff {x : Fin 3} : starFin3 x = 0 ↔ x = 0 := by
  fin_cases x <;> decide

/-- Injectivity of `starFin3`. -/
lemma starFin3_injective : Function.Injective starFin3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [starFin3]

/-- Arithmetic formula for `starFin3`: `0` maps to `0` and nonzero `x` maps to `3 - x`. -/
lemma starFin3_val (x : Fin 3) :
    (starFin3 x : ℕ) = if x = 0 then 0 else 3 - x.1 := by
  fin_cases x <;> decide

/-- `IsClashCoord` is invariant under `starFin3`. -/
@[simp]
lemma isClashCoord_starFin3_iff (a b c : Fin 3) :
    IsClashCoord (starFin3 a) (starFin3 b) (starFin3 c) ↔ IsClashCoord a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Coordinatewise starred vector $v^*$: replaces `1 ↔ 2` and fixes `0`. -/
def starVec {m : ℕ} (v : Fin m → Fin 3) : Fin m → Fin 3 :=
  fun i ↦ starFin3 (v i)

/-- Definitional equality for `starVec`. -/
lemma starVec_def {m : ℕ} (v : Fin m → Fin 3) :
    starVec v = fun i ↦ starFin3 (v i) := rfl

/-- Evaluation of `starVec`. -/
@[simp, grind =]
lemma starVec_apply {m : ℕ} (v : Fin m → Fin 3) (i : Fin m) :
    starVec v i = starFin3 (v i) := rfl

/-- Involution law `starVec (starVec v) = v`. -/
@[simp]
lemma starVec_starVec {m : ℕ} (v : Fin m → Fin 3) : starVec (starVec v) = v := by
  funext i
  simp

/-- Injectivity of `starVec`. -/
lemma starVec_injective {m : ℕ} : Function.Injective (starVec (m := m)) := by
  intro u v huv
  funext i
  exact starFin3_injective (congrFun huv i)

/-- `starVec` preserves support. -/
@[simp]
lemma vecSupp_starVec {m : ℕ} (v : Fin m → Fin 3) : vecSupp (starVec v) = vecSupp v := by
  ext i
  simp

/-- `starVec` preserves three-element clashes. -/
lemma isThreeClash_starVec_iff {m : ℕ} (v₁ v₂ v₃ : Fin m → Fin 3) :
    IsThreeClash (starVec v₁) (starVec v₂) (starVec v₃) ↔ IsThreeClash v₁ v₂ v₃ := by
  simp [IsThreeClash, starVec_injective.ne_iff]

/-- Restriction of a vector `v : Fin m → Fin 3` along an order embedding `e : Fin k ↪o Fin m`. -/
def restrictVec {k m : ℕ} (e : Fin k ↪o Fin m) (v : Fin m → Fin 3) : Fin k → Fin 3 :=
  v ∘ e

/-- Definitional equality for `restrictVec`. -/
lemma restrictVec_def {k m : ℕ} (e : Fin k ↪o Fin m) (v : Fin m → Fin 3) :
    restrictVec e v = v ∘ e := rfl

/-- Evaluation of `restrictVec`. -/
@[simp, grind =]
lemma restrictVec_apply {k m : ℕ} (e : Fin k ↪o Fin m) (v : Fin m → Fin 3) (i : Fin k) :
    restrictVec e v i = v (e i) := rfl

/-- Support of `restrictVec e v` when `vecSupp v ⊆ Finset.univ.map e.toEmbedding`. -/
lemma vecSupp_restrictVec {k m : ℕ} (e : Fin k ↪o Fin m) (v : Fin m → Fin 3) :
    (vecSupp (restrictVec e v)).map e.toEmbedding =
      vecSupp v ∩ Finset.univ.map e.toEmbedding := by
  ext j
  simp only [Finset.mem_map, mem_vecSupp, restrictVec_apply, Finset.mem_inter,
    Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hj, i, rfl⟩
    exact ⟨i, hj, rfl⟩

/-- If `vecSupp v₁, vecSupp v₂` are both contained in the image of `e` and
`restrictVec e v₁ = restrictVec e v₂`, then `v₁ = v₂`. -/
lemma eq_of_restrictVec_eq {k m : ℕ} (e : Fin k ↪o Fin m) {v₁ v₂ : Fin m → Fin 3}
    (h₁ : vecSupp v₁ ⊆ Finset.univ.map e.toEmbedding)
    (h₂ : vecSupp v₂ ⊆ Finset.univ.map e.toEmbedding)
    (heq : restrictVec e v₁ = restrictVec e v₂) :
    v₁ = v₂ := by
  funext j
  by_cases hj : j ∈ Finset.univ.map e.toEmbedding
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact congrFun heq i
  · have h1 : v₁ j = 0 := by by_contra hne; exact hj (h₁ (mem_vecSupp.mpr hne))
    have h2 : v₂ j = 0 := by by_contra hne; exact hj (h₂ (mem_vecSupp.mpr hne))
    exact h1.trans h2.symm

/-- If `restrictVec e v₁`, `restrictVec e v₂`, `restrictVec e v₃` form a three-element clash and
their supports lie in the image of `e`, then `v₁, v₂, v₃` form a three-element clash. -/
lemma isThreeClash_of_restrictVec {k m : ℕ} (e : Fin k ↪o Fin m) {v₁ v₂ v₃ : Fin m → Fin 3}
    (h₁ : vecSupp v₁ ⊆ Finset.univ.map e.toEmbedding)
    (h₂ : vecSupp v₂ ⊆ Finset.univ.map e.toEmbedding)
    (h₃ : vecSupp v₃ ⊆ Finset.univ.map e.toEmbedding)
    (hc : IsThreeClash (restrictVec e v₁) (restrictVec e v₂) (restrictVec e v₃)) :
    IsThreeClash v₁ v₂ v₃ := by
  refine ⟨fun h ↦ hc.1 (congrArg (restrictVec e) h),
    fun h ↦ hc.2.1 (congrArg (restrictVec e) h),
    fun h ↦ hc.2.2.1 (congrArg (restrictVec e) h), fun j ↦ ?_⟩
  by_cases hj : j ∈ Finset.univ.map e.toEmbedding
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact hc.2.2.2 i
  · have hv₁ : v₁ j = 0 := by by_contra hne; exact hj (h₁ (mem_vecSupp.mpr hne))
    have hv₂ : v₂ j = 0 := by by_contra hne; exact hj (h₂ (mem_vecSupp.mpr hne))
    have hv₃ : v₃ j = 0 := by by_contra hne; exact hj (h₃ (mem_vecSupp.mpr hne))
    rw [hv₁, hv₂, hv₃]
    decide

/-- Restriction of a subset `A ⊆ {0, 1, 2}^m` to the coordinates in a `k`-element subset
`T : Finset (Fin m)`. -/
def restrictSub {k m : ℕ} (T : Finset (Fin m)) (hT : T.card = k)
    (A : Finset (Fin m → Fin 3)) : Finset (Fin k → Fin 3) :=
  (A.filter (fun v ↦ vecSupp v ⊆ T)).image (restrictVec (T.orderEmbOfFin hT))

/-- Definitional equality for `restrictSub`. -/
lemma restrictSub_def {k m : ℕ} (T : Finset (Fin m)) (hT : T.card = k)
    (A : Finset (Fin m → Fin 3)) :
    restrictSub T hT A =
      (A.filter (fun v ↦ vecSupp v ⊆ T)).image (restrictVec (T.orderEmbOfFin hT)) := rfl

/-- Membership characterization for `restrictSub`. -/
@[simp, grind =]
lemma mem_restrictSub {k m : ℕ} {T : Finset (Fin m)} {hT : T.card = k}
    {A : Finset (Fin m → Fin 3)} {u : Fin k → Fin 3} :
    u ∈ restrictSub T hT A ↔
      ∃ v ∈ A, vecSupp v ⊆ T ∧ restrictVec (T.orderEmbOfFin hT) v = u := by
  rw [restrictSub_def, Finset.mem_image]
  simp only [Finset.mem_filter, and_assoc]

private lemma range_orderEmbOfFin {k m : ℕ} (T : Finset (Fin m)) (hT : T.card = k) :
    Finset.univ.map (T.orderEmbOfFin hT).toEmbedding = T := by
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.orderEmbOfFin_mem T hT i
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hT]

/-- Restricting an `I(m, w)` admissible set to a `k`-element coordinate subset `T` yields an
`I(k, w)` admissible set. -/
theorem isIAdmissible_restrictSub {k m w : ℕ} {T : Finset (Fin m)} (hT : T.card = k)
    {A : Finset (Fin m → Fin 3)} (hA : IsIAdmissible m w A) :
    IsIAdmissible k w (restrictSub T hT A) := by
  let e := T.orderEmbOfFin hT
  have hrange : Finset.univ.map e.toEmbedding = T := range_orderEmbOfFin T hT
  have hI : IsI k w (restrictSub T hT A) := by
    rw [isI_iff]
    constructor
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hvA, hvT⟩
      have hmap := vecSupp_restrictVec e v
      rw [hrange, Finset.inter_eq_left.mpr hvT] at hmap
      rw [← Finset.card_map e.toEmbedding, hmap]
      exact hA.1.1 v hvA
    · intro S hS
      let S' : Finset (Fin m) := S.map e.toEmbedding
      have hS'card : S'.card = w := (Finset.card_map e.toEmbedding).trans hS
      have hS'T : S' ⊆ T := by
        rw [← hrange]
        exact Finset.map_subset_map.mpr (Finset.subset_univ S)
      obtain ⟨v, ⟨hvA, hvS'⟩, hvuniq⟩ := hA.1.2 S' hS'card
      have hvT : vecSupp v ⊆ T := hvS'.symm ▸ hS'T
      have hu_mem : restrictVec e v ∈ restrictSub T hT A :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hvT⟩, rfl⟩
      have hu_supp : vecSupp (restrictVec e v) = S := by
        apply Finset.map_injective e.toEmbedding
        have hmap := vecSupp_restrictVec e v
        rw [hrange, Finset.inter_eq_left.mpr hvT] at hmap
        exact hmap.trans hvS'
      refine ⟨restrictVec e v, ⟨hu_mem, hu_supp⟩, ?_⟩
      rintro u ⟨huA, huS⟩
      rcases Finset.mem_image.mp huA with ⟨v', hv', rfl⟩
      rcases Finset.mem_filter.mp hv' with ⟨hv'A, hv'T⟩
      have hv'S' : vecSupp v' = S' := by
        have hmap := vecSupp_restrictVec e v'
        rw [hrange, Finset.inter_eq_left.mpr hv'T] at hmap
        rw [← hmap, huS]
      have hv'eq : v' = v := hvuniq v' ⟨hv'A, hv'S'⟩
      rw [hv'eq]
  rw [isIAdmissible_iff_no_threeClash hI]
  intro u₁ hu₁ u₂ hu₂ u₃ hu₃ hc
  rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
  rcases Finset.mem_image.mp hu₃ with ⟨v₃, hv₃, rfl⟩
  rcases Finset.mem_filter.mp hv₁ with ⟨hv₁A, hv₁T⟩
  rcases Finset.mem_filter.mp hv₂ with ⟨hv₂A, hv₂T⟩
  rcases Finset.mem_filter.mp hv₃ with ⟨hv₃A, hv₃T⟩
  exact hA.2.2 v₁ hv₁A v₂ hv₂A v₃ hv₃A
    (isThreeClash_of_restrictVec e (hrange.symm ▸ hv₁T) (hrange.symm ▸ hv₂T)
      (hrange.symm ▸ hv₃T) hc)

end InvolutionAndRestriction

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Explicit `I(3, 2)` admissible set of type `12`. -/
def exI32 : Finset (Fin 3 → Fin 3) :=
  {![1, 2, 0], ![1, 0, 2], ![0, 1, 2]}

/-- Definitional equality for `exI32`. -/
lemma exI32_def : exI32 = {![1, 2, 0], ![1, 0, 2], ![0, 1, 2]} := rfl

private lemma vecSupp_120 : vecSupp ![1, 2, 0] = {0, 1} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_102 : vecSupp ![1, 0, 2] = {0, 2} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_012 : vecSupp ![0, 1, 2] = {1, 2} := by
  ext i; fin_cases i <;> decide

private lemma isI_three_two_triple {a b c : Fin 3 → Fin 3}
    (ha : vecSupp a = {0, 1}) (hb : vecSupp b = {0, 2}) (hc : vecSupp c = {1, 2}) :
    IsI 3 2 {a, b, c} := by
  rw [isI_iff]
  constructor
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [ha]; decide
    · rw [hb]; decide
    · rw [hc]; decide
  · intro S hS
    have hsub : S ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
    have huniv : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) =
        {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [huniv] at hsub
    have uniq : ∀ x ∈ ({a, b, c} : Finset (Fin 3 → Fin 3)), S = vecSupp x →
        ∃! v, v ∈ ({a, b, c} : Finset (Fin 3 → Fin 3)) ∧ vecSupp v = S := by
      rintro x hx rfl
      refine ⟨x, ⟨hx, rfl⟩, fun u ⟨hu, huS⟩ ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hu
      rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> try rfl
      all_goals
        try rw [ha] at huS
        try rw [hb] at huS
        try rw [hc] at huS
        exact absurd huS (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl | rfl
    · exact uniq a (by simp) ha.symm
    · exact uniq b (by simp) hb.symm
    · exact uniq c (by simp) hc.symm

/-- Positive non-vacuity check: `exI32` is an explicit $I(3, 2)$ admissible set. -/
theorem isIAdmissible_exI32 : IsIAdmissible 3 2 exI32 := by
  have hI : IsI 3 2 exI32 := isI_three_two_triple vecSupp_120 vecSupp_102 vecSupp_012
  rw [isIAdmissible_iff_no_threeClash hI]
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ hc
  simp only [exI32, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂ hv₃
  rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl <;>
    rcases hv₃ with rfl | rfl | rfl <;>
    simp only [isThreeClash_iff] at hc <;>
    first
    | exact hc.1 rfl
    | exact hc.2.1 rfl
    | exact hc.2.2.1 rfl
    | exact (by decide : ¬ ∀ i : Fin 3, IsClashCoord _ _ _) hc.2.2.2

/-- Explicit `I(3, 2)` set that is not admissible (all three elements clash). -/
def exNonAdmI32 : Finset (Fin 3 → Fin 3) :=
  {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}

/-- Definitional equality for `exNonAdmI32`. -/
lemma exNonAdmI32_def : exNonAdmI32 = {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := rfl

private lemma vecSupp_110 : vecSupp ![1, 1, 0] = {0, 1} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_101 : vecSupp ![1, 0, 1] = {0, 2} := by
  ext i; fin_cases i <;> decide

private lemma vecSupp_011 : vecSupp ![0, 1, 1] = {1, 2} := by
  ext i; fin_cases i <;> decide

/-- Negative sanity check: `exNonAdmI32` is an $I(3, 2)$ set that is not admissible. -/
theorem not_isIAdmissible_exNonAdmI32 :
    IsI 3 2 exNonAdmI32 ∧ ¬ IsAdmissible exNonAdmI32 := by
  refine ⟨isI_three_two_triple vecSupp_110 vecSupp_101 vecSupp_011, fun hadm ↦ ?_⟩
  refine hadm.2 ![1, 1, 0] (by simp [exNonAdmI32]) ![1, 0, 1] (by simp [exNonAdmI32])
    ![0, 1, 1] (by simp [exNonAdmI32]) ?_
  refine ⟨by decide, by decide, by decide, fun i ↦ ?_⟩
  fin_cases i <;> decide

end NonVacuity

end Papers.arxiv_2403_00478
