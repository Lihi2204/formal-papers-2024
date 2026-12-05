module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Prod

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weakly $n$-ary $S$-Primary Hyperideals: Core Definitions

This module formalizes the foundational definitions and structural equivalences for weakly
$n$-ary $S$-primary hyperideals in a commutative Krasner $(m, n)$-hyperring
(`CommKrasnerMNHyperring A m n`), following Mahdi Anbarloei, *"On weakly $S$-primary
hyperideals"* (`arXiv:2408.01758v1`, Section 3):

1. **Weakly $n$-ary $S$-primary hyperideals (`IsWeaklyNArySPrimary`,
   `IsStrictWeaklyNArySPrimary`)**: existential and universal (strict) variants requiring
   `Disjoint (Q : Set A) S` and an element `s ∈ S` witnessing the weakly $S$-primary condition on
   nonzero $n$-ary products `hmul a ∈ Q`, together with their two-slot `mulTwo` characterizations
   (`isWeaklyNArySPrimary_iff_mulTwo_of_eq_two` and `isStrictWeaklyNArySPrimary_iff_mulTwo`).
2. **Weakly $n$-ary primary and weakly $n$-ary $S$-prime hyperideals (`IsWeaklyNAryPrimary`,
   `IsStrictWeaklyNAryPrimary`, `IsWeaklyNArySPrime`)**: unlocalized ($S = \{1\}$) and prime
   counterparts, two-slot characterizations, and implications from non-weak $n$-ary primary and
   $S$-primary hyperideals.
3. **Strongly weakly $n$-ary $S$-primary hyperideals (`IsStronglyWeaklySPrimaryElem`,
   `IsStronglyWeaklyNArySPrimary`)**: the hyperideal-product variant via `MNHyperideal.naryProd`,
   its elementwise characterization `isStronglyWeaklySPrimaryElem_iff_forall_mem`, and the
   implication `IsStronglyWeaklyNArySPrimary.isWeaklyNArySPrimary`.
4. **Concrete witnesses over discrete $(m, n)$-hyperrings**: nontrivial examples separating
   weakly $n$-ary $S$-primary, weakly $n$-ary $S$-prime, and $n$-ary primary hyperideals.

## Main declarations

- `Papers.arxiv_2408_01758.IsWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_def`,
  `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_iff`,
  `Papers.arxiv_2408_01758.IsWeaklyNArySPrimary.disjoint`,
  `Papers.arxiv_2408_01758.IsWeaklyNArySPrimary.ne_top`,
  `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_iff_mulTwo_of_eq_two`
- `Papers.arxiv_2408_01758.IsStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_def`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_iff`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_iff_mulTwo`,
  `Papers.arxiv_2408_01758.IsStrictWeaklyNArySPrimary.isWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.IsWeaklyNAryPrimary`,
  `Papers.arxiv_2408_01758.IsStrictWeaklyNAryPrimary`,
  `Papers.arxiv_2408_01758.IsWeaklyNArySPrime`,
  `Papers.arxiv_2408_01758.IsWeaklyNArySPrime.isWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.IsInvertibleElem`,
  `Papers.arxiv_2408_01758.IsInvertibleSubset`
- `Papers.arxiv_2408_01758.IsStronglyWeaklySPrimaryElem`,
  `Papers.arxiv_2408_01758.IsStronglyWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.isStronglyWeaklySPrimaryElem_iff_forall_mem`,
  `Papers.arxiv_2408_01758.IsStronglyWeaklyNArySPrimary.isWeaklyNArySPrimary`

## Source correspondence

- `main.tex`: Section 2 (preliminary definitions, lines 101–190)
  and Section 3 (core definitions of weakly $n$-ary $S$-primary, weakly $n$-ary $S$-prime, and
  strongly weakly $n$-ary $S$-primary hyperideals).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01758

open CanonicalNAryHypergroup CommKrasnerMNHyperring MNHyperideal

/-! ### Section 0: Preliminary Invertibility Definitions -/

section Invertibility
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]

/-- An element `x : A` of a commutative Krasner `(m, n)`-hyperring is invertible if there exists
`y : A` such that `1 = hmul (NAry.twoSlot n x y 1)`. -/
def IsInvertibleElem (x : A) : Prop :=
  ∃ y : A, (1 : A) = hmul (NAry.twoSlot n x y 1)

/-- Characterization of `IsInvertibleElem` via binary multiplication `mulTwo`. -/
@[simp, grind =] theorem isInvertibleElem_iff (x : A) :
    IsInvertibleElem x ↔ ∃ y : A, mulTwo x y = 1 := by
  simp only [IsInvertibleElem, mulTwo_def, eq_comm]

/-- Definitional unfolding of `IsInvertibleElem`. -/
lemma isInvertibleElem_def (x : A) :
    IsInvertibleElem x = (∃ y : A, (1 : A) = hmul (NAry.twoSlot n x y 1)) := by
  exact propext (by simp [isInvertibleElem_iff, mulTwo_def, eq_comm])

/-- The multiplicative identity `1` is invertible. -/
theorem isInvertibleElem_one : IsInvertibleElem (1 : A) :=
  (isInvertibleElem_iff 1).mpr ⟨1, mulTwo_one 1⟩

/-- A subset `U : Set A` is invertible if every element of `U` is invertible. -/
def IsInvertibleSubset (U : Set A) : Prop :=
  ∀ x ∈ U, IsInvertibleElem x

/-- Characterization of `IsInvertibleSubset`. -/
@[simp, grind =] theorem isInvertibleSubset_iff (U : Set A) :
    IsInvertibleSubset U ↔ ∀ x ∈ U, IsInvertibleElem x := Iff.rfl

/-- Definitional unfolding of `IsInvertibleSubset`. -/
lemma isInvertibleSubset_def (U : Set A) :
    IsInvertibleSubset U = ∀ x ∈ U, IsInvertibleElem x :=
  propext (isInvertibleSubset_iff U)

end Invertibility

/-! ### Section 1: Weakly $n$-ary $S$-Primary Hyperideals -/

section WeaklyNArySPrimary
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {S : Set A}

/-- A hyperideal `Q` is (existentially) `n`-ary weakly `S`-primary if `Disjoint (Q : Set A) S` and
there exists `s ∈ S` such that whenever `hmul a ≠ 0` and `hmul a ∈ Q`, some index `i : Fin n`
satisfies `mulTwo s (a i) ∈ Q` or `hmul (Function.update a i s) ∈ Q.rad`. -/
def IsWeaklyNArySPrimary (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧
    ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
      ∃ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad

/-- Characterization of `IsWeaklyNArySPrimary`. -/
@[grind =] theorem isWeaklyNArySPrimary_iff :
    IsWeaklyNArySPrimary Q S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
          ∃ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad := Iff.rfl

/-- Definitional unfolding of `IsWeaklyNArySPrimary`. -/
lemma isWeaklyNArySPrimary_def (Q : MNHyperideal A) (S : Set A) :
    IsWeaklyNArySPrimary Q S =
      (Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
          ∃ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad) :=
  propext isWeaklyNArySPrimary_iff

/-- A weakly `n`-ary `S`-primary hyperideal is disjoint from `S`. -/
theorem IsWeaklyNArySPrimary.disjoint (hQ : IsWeaklyNArySPrimary Q S) :
    Disjoint (Q : Set A) S := hQ.1

private lemma ne_top_of_disjoint_of_mem {Q : MNHyperideal A} {S : Set A}
    (hdisj : Disjoint (Q : Set A) S) {s : A} (hs : s ∈ S) : Q ≠ ⊤ :=
  fun h ↦ Set.disjoint_left.mp hdisj (h ▸ mem_top s) hs

/-- A weakly `n`-ary `S`-primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsWeaklyNArySPrimary.ne_top (hQ : IsWeaklyNArySPrimary Q S) : Q ≠ ⊤ :=
  let ⟨_, hs, _⟩ := hQ.2
  ne_top_of_disjoint_of_mem hQ.1 hs

/-- A hyperideal `Q` is strictly (universally) `n`-ary weakly `S`-primary if
`Disjoint (Q : Set A) S` and there exists `s ∈ S` such that whenever `hmul a ≠ 0` and
`hmul a ∈ Q`, every index `i : Fin n` satisfies `mulTwo s (a i) ∈ Q` or
`hmul (Function.update a i s) ∈ Q.rad`. -/
def IsStrictWeaklyNArySPrimary (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧
    ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
      ∀ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad

/-- Characterization of `IsStrictWeaklyNArySPrimary`. -/
@[grind =] theorem isStrictWeaklyNArySPrimary_iff :
    IsStrictWeaklyNArySPrimary Q S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
          ∀ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad := Iff.rfl

/-- Definitional unfolding of `IsStrictWeaklyNArySPrimary`. -/
lemma isStrictWeaklyNArySPrimary_def (Q : MNHyperideal A) (S : Set A) :
    IsStrictWeaklyNArySPrimary Q S =
      (Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
          ∀ i : Fin n, mulTwo s (a i) ∈ Q ∨ hmul (Function.update a i s) ∈ Q.rad) :=
  propext isStrictWeaklyNArySPrimary_iff

/-- A strictly weakly `n`-ary `S`-primary hyperideal is disjoint from `S`. -/
theorem IsStrictWeaklyNArySPrimary.disjoint (hQ : IsStrictWeaklyNArySPrimary Q S) :
    Disjoint (Q : Set A) S := hQ.1

/-- A strictly weakly `n`-ary `S`-primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsStrictWeaklyNArySPrimary.ne_top (hQ : IsStrictWeaklyNArySPrimary Q S) : Q ≠ ⊤ :=
  let ⟨_, hs, _⟩ := hQ.2
  ne_top_of_disjoint_of_mem hQ.1 hs

/-- Every strictly weakly `n`-ary `S`-primary hyperideal is weakly `n`-ary `S`-primary. -/
theorem IsStrictWeaklyNArySPrimary.isWeaklyNArySPrimary
    (hQ : IsStrictWeaklyNArySPrimary Q S) : IsWeaklyNArySPrimary Q S :=
  ⟨hQ.1, let ⟨s, hs, h⟩ := hQ.2
    let hn : 2 ≤ n := two_le_mul A
    ⟨s, hs, fun a ha0 haQ ↦ ⟨⟨0, by omega⟩, h a ha0 haQ ⟨0, by omega⟩⟩⟩⟩

private lemma update_twoSlot_zero {k : ℕ} (hk : 0 < k) (a b s : A) :
    Function.update (NAry.twoSlot k a b 1) ⟨0, hk⟩ s = NAry.twoSlot k s b 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨0, hk⟩ with rfl | hj
  · simp
  · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj']

private lemma update_twoSlot2_one (a b s : A) :
    Function.update (NAry.twoSlot 2 a b 1) ⟨1, by omega⟩ s = NAry.twoSlot 2 a s 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
  · simp
  · have hj' : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
    have hj0 : j.val = 0 := by omega
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj0]

private lemma fin2_eq_twoSlot (v : Fin 2 → A) :
    v = NAry.twoSlot 2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · simp [(Fin.ext hj0 : j = ⟨0, by omega⟩)]
  · have hj1 : j.val = 1 := by omega
    simp [(Fin.ext hj1 : j = ⟨1, by omega⟩)]

/-- For binary multiplication (`n = 2`), `Q` is weakly `2`-ary `S`-primary if and only if
`Disjoint (Q : Set A) S` and there exists `s ∈ S` such that `mulTwo a b ≠ 0` and
`mulTwo a b ∈ Q` imply `mulTwo s a ∈ Q.rad ∨ mulTwo s b ∈ Q.rad`. -/
theorem isWeaklyNArySPrimary_iff_mulTwo_of_eq_two (hn : n = 2) :
    IsWeaklyNArySPrimary Q S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a b : A, mulTwo a b ≠ 0 → mulTwo a b ∈ Q →
          mulTwo s a ∈ Q.rad ∨ mulTwo s b ∈ Q.rad := by
  subst hn
  refine ⟨fun ⟨hdisj, s, hs, h⟩ ↦ ⟨hdisj, s, hs, fun a b hab0 habQ ↦ ?_⟩,
    fun ⟨hdisj, s, hs, h2⟩ ↦ ⟨hdisj, s, hs, fun v hv0 hvQ ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := h (NAry.twoSlot 2 a b 1) (mulTwo_def a b ▸ hab0) (mulTwo_def a b ▸ habQ)
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq, NAry.twoSlot_mk_zero, update_twoSlot_zero, ← mulTwo_def] at hi
      exact hi.imp (fun ha ↦ le_rad Q ha) id
    · have hi1 : i.val = 1 := by omega
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hieq, NAry.twoSlot_mk_one, update_twoSlot2_one, ← mulTwo_def, mulTwo_comm a s] at hi
      exact hi.elim (fun hb ↦ Or.inr (le_rad Q hb)) Or.inl
  · have hmul0 : mulTwo (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ≠ 0 := by
      rw [mulTwo_def, ← fin2_eq_twoSlot v]; exact hv0
    have hmulQ : mulTwo (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ∈ Q := by
      rw [mulTwo_def, ← fin2_eq_twoSlot v]; exact hvQ
    rcases h2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) hmul0 hmulQ with h0 | h1
    · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨1, by omega⟩ s =
          NAry.twoSlot 2 (v ⟨0, by omega⟩) s 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot2_one _ _ _
      rwa [hupd, ← mulTwo_def, mulTwo_comm _ s]
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨0, by omega⟩ s =
          NAry.twoSlot 2 s (v ⟨1, by omega⟩) 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot_zero (k := 2) (by omega) _ _ _
      rwa [hupd, ← mulTwo_def]

/-- Two-slot characterization of strictly weakly `n`-ary `S`-primary hyperideals. -/
theorem isStrictWeaklyNArySPrimary_iff_mulTwo :
    IsStrictWeaklyNArySPrimary Q S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a b : A, mulTwo a b ≠ 0 → mulTwo a b ∈ Q →
          mulTwo s a ∈ Q ∨ mulTwo s b ∈ Q.rad := by
  refine ⟨fun ⟨hdisj, s, hs, h⟩ ↦ ⟨hdisj, s, hs, fun a b hab0 habQ ↦ ?_⟩,
    fun ⟨hdisj, s, hs, h2⟩ ↦ ⟨hdisj, s, hs, fun v hv0 hvQ i ↦ ?_⟩⟩
  · have hn : 2 ≤ n := two_le_mul A
    have h0 := h (NAry.twoSlot n a b 1)
      (mulTwo_def a b ▸ hab0) (mulTwo_def a b ▸ habQ) ⟨0, by omega⟩
    rwa [NAry.twoSlot_mk_zero, update_twoSlot_zero, ← mulTwo_def] at h0
  · have hmul_eq : mulTwo (v i) (hmul (Function.update v i 1)) = hmul v := by
      rw [← hmul_update v i (v i), Function.update_eq_self]
    exact (h2 (v i) (hmul (Function.update v i 1)) (hmul_eq ▸ hv0) (hmul_eq ▸ hvQ)).imp id
      fun hR ↦ (hmul_update v i s).symm ▸ hR

/-- Every `n`-ary `S`-primary hyperideal is weakly `n`-ary `S`-primary. -/
theorem MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary
    (hQ : MNHyperideal.IsNArySPrimary Q S) : IsWeaklyNArySPrimary Q S :=
  ⟨hQ.1, let ⟨s, hs, h⟩ := hQ.2; ⟨s, hs, fun a _ haQ ↦ h a haQ⟩⟩

/-- Every strictly `n`-ary `S`-primary hyperideal is strictly weakly `n`-ary `S`-primary. -/
theorem MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary
    (hQ : MNHyperideal.IsStrictNArySPrimary Q S) : IsStrictWeaklyNArySPrimary Q S :=
  ⟨hQ.1, let ⟨s, hs, h⟩ := hQ.2; ⟨s, hs, fun a _ haQ ↦ h a haQ⟩⟩

end WeaklyNArySPrimary

/-! ### Section 2: Weakly $n$-ary Primary and Weakly $n$-ary $S$-Prime Hyperideals -/

section WeaklyPrimaryAndSPrime
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {S : Set A}

/-- A hyperideal `Q` is (existentially) weakly `n`-ary primary if `Q ≠ ⊤` and whenever
`hmul a ≠ 0` and `hmul a ∈ Q`, some index `i : Fin n` satisfies `a i ∈ Q` or
`hmul (Function.update a i 1) ∈ Q.rad`. -/
def IsWeaklyNAryPrimary (Q : MNHyperideal A) : Prop :=
  Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
    ∃ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad

/-- Characterization of `IsWeaklyNAryPrimary`. -/
@[grind =] theorem isWeaklyNAryPrimary_iff :
    IsWeaklyNAryPrimary Q ↔
      Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
        ∃ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad := Iff.rfl

/-- Definitional unfolding of `IsWeaklyNAryPrimary`. -/
lemma isWeaklyNAryPrimary_def (Q : MNHyperideal A) :
    IsWeaklyNAryPrimary Q =
      (Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
        ∃ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad) :=
  propext isWeaklyNAryPrimary_iff

/-- A weakly `n`-ary primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsWeaklyNAryPrimary.ne_top (hQ : IsWeaklyNAryPrimary Q) : Q ≠ ⊤ := hQ.1

/-- A hyperideal `Q` is strictly (universally) weakly `n`-ary primary if `Q ≠ ⊤` and whenever
`hmul a ≠ 0` and `hmul a ∈ Q`, every index `i : Fin n` satisfies `a i ∈ Q` or
`hmul (Function.update a i 1) ∈ Q.rad`. -/
def IsStrictWeaklyNAryPrimary (Q : MNHyperideal A) : Prop :=
  Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
    ∀ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad

/-- Characterization of `IsStrictWeaklyNAryPrimary`. -/
@[grind =] theorem isStrictWeaklyNAryPrimary_iff :
    IsStrictWeaklyNAryPrimary Q ↔
      Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
        ∀ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad := Iff.rfl

/-- Definitional unfolding of `IsStrictWeaklyNAryPrimary`. -/
lemma isStrictWeaklyNAryPrimary_def (Q : MNHyperideal A) :
    IsStrictWeaklyNAryPrimary Q =
      (Q ≠ ⊤ ∧ ∀ a : Fin n → A, hmul a ≠ 0 → hmul a ∈ Q →
        ∀ i : Fin n, a i ∈ Q ∨ hmul (Function.update a i 1) ∈ Q.rad) :=
  propext isStrictWeaklyNAryPrimary_iff

/-- A strictly weakly `n`-ary primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsStrictWeaklyNAryPrimary.ne_top (hQ : IsStrictWeaklyNAryPrimary Q) : Q ≠ ⊤ := hQ.1

/-- Every strictly weakly `n`-ary primary hyperideal is weakly `n`-ary primary. -/
theorem IsStrictWeaklyNAryPrimary.isWeaklyNAryPrimary
    (hQ : IsStrictWeaklyNAryPrimary Q) : IsWeaklyNAryPrimary Q :=
  let hn : 2 ≤ n := two_le_mul A
  ⟨hQ.1, fun a ha0 haQ ↦ ⟨⟨0, by omega⟩, hQ.2 a ha0 haQ ⟨0, by omega⟩⟩⟩

/-- `IsWeaklyNAryPrimary Q` coincides with `IsWeaklyNArySPrimary Q {1}`. -/
theorem isWeaklyNAryPrimary_iff_isWeaklyNArySPrimary_singleton :
    IsWeaklyNAryPrimary Q ↔ IsWeaklyNArySPrimary Q {1} := by
  rw [isWeaklyNAryPrimary_iff, isWeaklyNArySPrimary_iff, Set.disjoint_singleton_right,
    SetLike.mem_coe, ← eq_top_iff_one_mem]
  simp [one_mulTwo]

/-- `IsStrictWeaklyNAryPrimary Q` coincides with `IsStrictWeaklyNArySPrimary Q {1}`. -/
theorem isStrictWeaklyNAryPrimary_iff_isStrictWeaklyNArySPrimary_singleton :
    IsStrictWeaklyNAryPrimary Q ↔ IsStrictWeaklyNArySPrimary Q {1} := by
  rw [isStrictWeaklyNAryPrimary_iff, isStrictWeaklyNArySPrimary_iff, Set.disjoint_singleton_right,
    SetLike.mem_coe, ← eq_top_iff_one_mem]
  simp [one_mulTwo]

/-- For binary multiplication (`n = 2`), `Q` is weakly `2`-ary primary if and only if `Q ≠ ⊤` and
`mulTwo a b ≠ 0` and `mulTwo a b ∈ Q` imply `a ∈ Q.rad ∨ b ∈ Q.rad`. -/
theorem isWeaklyNAryPrimary_iff_mulTwo_of_eq_two (hn : n = 2) :
    IsWeaklyNAryPrimary Q ↔
      Q ≠ ⊤ ∧ ∀ a b : A, mulTwo a b ≠ 0 → mulTwo a b ∈ Q → a ∈ Q.rad ∨ b ∈ Q.rad := by
  rw [isWeaklyNAryPrimary_iff_isWeaklyNArySPrimary_singleton,
    isWeaklyNArySPrimary_iff_mulTwo_of_eq_two hn, Set.disjoint_singleton_right, SetLike.mem_coe,
    ← eq_top_iff_one_mem]
  simp [one_mulTwo]

/-- Two-slot characterization of strictly weakly `n`-ary primary hyperideals. -/
theorem isStrictWeaklyNAryPrimary_iff_mulTwo :
    IsStrictWeaklyNAryPrimary Q ↔
      Q ≠ ⊤ ∧ ∀ a b : A, mulTwo a b ≠ 0 → mulTwo a b ∈ Q → a ∈ Q ∨ b ∈ Q.rad := by
  rw [isStrictWeaklyNAryPrimary_iff_isStrictWeaklyNArySPrimary_singleton,
    isStrictWeaklyNArySPrimary_iff_mulTwo, Set.disjoint_singleton_right, SetLike.mem_coe,
    ← eq_top_iff_one_mem]
  simp [one_mulTwo]

/-- Every `n`-ary primary hyperideal is weakly `n`-ary primary. -/
theorem MNHyperideal.IsNAryPrimary.isWeaklyNAryPrimary (hQ : MNHyperideal.IsNAryPrimary Q) :
    IsWeaklyNAryPrimary Q :=
  ⟨hQ.1, fun a _ haQ ↦ hQ.2 a haQ⟩

/-- Every strictly `n`-ary primary hyperideal is strictly weakly `n`-ary primary. -/
theorem MNHyperideal.IsStrictNAryPrimary.isStrictWeaklyNAryPrimary
    (hQ : MNHyperideal.IsStrictNAryPrimary Q) : IsStrictWeaklyNAryPrimary Q :=
  ⟨hQ.1, fun a _ haQ ↦ hQ.2 a haQ⟩

/-- Any weakly `n`-ary primary hyperideal disjoint from a nonempty set `S` is weakly
`n`-ary `S`-primary. -/
theorem IsWeaklyNAryPrimary.isWeaklyNArySPrimary (hQ : IsWeaklyNAryPrimary Q)
    (hdisj : Disjoint (Q : Set A) S) (hS : S.Nonempty) : IsWeaklyNArySPrimary Q S := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨hdisj, s, hs, fun a ha0 haQ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hQ.2 a ha0 haQ
  exact ⟨i, hi.imp (fun hai ↦ Q.mulTwo_mem s hai)
    fun hrad ↦ (hmul_update a i s).symm ▸ Q.rad.mulTwo_mem s hrad⟩

/-- Any strictly weakly `n`-ary primary hyperideal disjoint from a nonempty set `S` is strictly
weakly `n`-ary `S`-primary. -/
theorem IsStrictWeaklyNAryPrimary.isStrictWeaklyNArySPrimary
    (hQ : IsStrictWeaklyNAryPrimary Q) (hdisj : Disjoint (Q : Set A) S) (hS : S.Nonempty) :
    IsStrictWeaklyNArySPrimary Q S := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨hdisj, s, hs, fun a ha0 haQ i ↦ ?_⟩
  exact (hQ.2 a ha0 haQ i).imp (fun hai ↦ Q.mulTwo_mem s hai)
    fun hrad ↦ (hmul_update a i s).symm ▸ Q.rad.mulTwo_mem s hrad

/-- A hyperideal `Q` is weakly `n`-ary `S`-prime if `Disjoint (Q : Set A) S` and there exists
`s ∈ S` such that whenever `hmul x ≠ 0` and `hmul x ∈ Q`, some index `i : Fin n` satisfies
`mulTwo s (x i) ∈ Q`. -/
def IsWeaklyNArySPrime (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧
    ∃ s ∈ S, ∀ x : Fin n → A, hmul x ≠ 0 → hmul x ∈ Q →
      ∃ i : Fin n, mulTwo s (x i) ∈ Q

/-- Characterization of `IsWeaklyNArySPrime`. -/
@[grind =] theorem isWeaklyNArySPrime_iff :
    IsWeaklyNArySPrime Q S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ x : Fin n → A, hmul x ≠ 0 → hmul x ∈ Q →
          ∃ i : Fin n, mulTwo s (x i) ∈ Q := Iff.rfl

/-- Definitional unfolding of `IsWeaklyNArySPrime`. -/
lemma isWeaklyNArySPrime_def (Q : MNHyperideal A) (S : Set A) :
    IsWeaklyNArySPrime Q S =
      (Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ x : Fin n → A, hmul x ≠ 0 → hmul x ∈ Q →
          ∃ i : Fin n, mulTwo s (x i) ∈ Q) :=
  propext isWeaklyNArySPrime_iff

/-- A weakly `n`-ary `S`-prime hyperideal is disjoint from `S`. -/
theorem IsWeaklyNArySPrime.disjoint (hQ : IsWeaklyNArySPrime Q S) :
    Disjoint (Q : Set A) S := hQ.1

/-- A weakly `n`-ary `S`-prime hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsWeaklyNArySPrime.ne_top (hQ : IsWeaklyNArySPrime Q S) : Q ≠ ⊤ :=
  let ⟨_, hs, _⟩ := hQ.2
  ne_top_of_disjoint_of_mem hQ.1 hs

/-- Every weakly `n`-ary `S`-prime hyperideal is weakly `n`-ary `S`-primary. -/
theorem IsWeaklyNArySPrime.isWeaklyNArySPrimary (hQ : IsWeaklyNArySPrime Q S) :
    IsWeaklyNArySPrimary Q S :=
  let ⟨s, hs, h⟩ := hQ.2
  ⟨hQ.1, ⟨s, hs, fun a ha0 haQ ↦ let ⟨i, hi⟩ := h a ha0 haQ; ⟨i, Or.inl hi⟩⟩⟩

/-- Every `n`-ary `S`-prime hyperideal is weakly `n`-ary `S`-prime. -/
theorem MNHyperideal.IsNArySPrime.isWeaklyNArySPrime (hQ : MNHyperideal.IsNArySPrime Q S) :
    IsWeaklyNArySPrime Q S :=
  ⟨hQ.1, let ⟨s, hs, h⟩ := hQ.2; ⟨s, hs, fun x _ hxQ ↦ h x hxQ⟩⟩

/-- Two-slot necessary condition for `IsWeaklyNArySPrime`. -/
theorem IsWeaklyNArySPrime.mulTwo_or_mulTwo (hQ : IsWeaklyNArySPrime Q S) :
    ∃ s ∈ S, ∀ a b : A, mulTwo a b ≠ 0 → mulTwo a b ∈ Q →
      mulTwo s a ∈ Q ∨ mulTwo s b ∈ Q := by
  rcases hQ with ⟨hdisj, s, hs, h⟩
  refine ⟨s, hs, fun a b hab0 habQ ↦ ?_⟩
  rw [mulTwo_def] at hab0 habQ
  obtain ⟨i, hi⟩ := h (NAry.twoSlot n a b 1) hab0 habQ
  rw [NAry.twoSlot_apply] at hi
  split_ifs at hi with hi0 hi1
  · exact Or.inl hi
  · exact Or.inr hi
  · rw [mulTwo_one] at hi
    exact absurd hs (Set.disjoint_left.mp hdisj hi)

end WeaklyPrimaryAndSPrime

/-! ### Section 3: Strongly Weakly $n$-ary $S$-Primary Hyperideals -/

section StronglyWeaklyNArySPrimary
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {S : Set A} {s : A}

/-- Element `s : A` is a strongly weakly `S`-primary element for `Q` if for every `n`-tuple of
hyperideals `Qs : Fin n → MNHyperideal A` with `MNHyperideal.naryProd Qs ≠ ⊥` and
`MNHyperideal.naryProd Qs ≤ Q`, some index `i : Fin n` satisfies either `∀ x ∈ Qs i, mulTwo s x ∈ Q`
or `MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q.rad`. -/
def IsStronglyWeaklySPrimaryElem (Q : MNHyperideal A) (s : A) : Prop :=
  ∀ Qs : Fin n → MNHyperideal A,
    MNHyperideal.naryProd Qs ≠ ⊥ →
    MNHyperideal.naryProd Qs ≤ Q →
    ∃ i : Fin n,
      (∀ x ∈ Qs i, mulTwo s x ∈ Q) ∨
      MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q.rad

/-- Characterization of `IsStronglyWeaklySPrimaryElem`. -/
@[grind =] theorem isStronglyWeaklySPrimaryElem_iff :
    IsStronglyWeaklySPrimaryElem Q s ↔
      ∀ Qs : Fin n → MNHyperideal A,
        MNHyperideal.naryProd Qs ≠ ⊥ →
        MNHyperideal.naryProd Qs ≤ Q →
        ∃ i : Fin n,
          (∀ x ∈ Qs i, mulTwo s x ∈ Q) ∨
          MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q.rad := Iff.rfl

/-- Definitional unfolding of `IsStronglyWeaklySPrimaryElem`. -/
lemma isStronglyWeaklySPrimaryElem_def (Q : MNHyperideal A) (s : A) :
    IsStronglyWeaklySPrimaryElem Q s =
      (∀ Qs : Fin n → MNHyperideal A,
        MNHyperideal.naryProd Qs ≠ ⊥ →
        MNHyperideal.naryProd Qs ≤ Q →
        ∃ i : Fin n,
          (∀ x ∈ Qs i, mulTwo s x ∈ Q) ∨
          MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q.rad) :=
  propext isStronglyWeaklySPrimaryElem_iff

/-- A hyperideal `Q` is strongly weakly `n`-ary `S`-primary if `Disjoint (Q : Set A) S` and there
exists `s ∈ S` such that `IsStronglyWeaklySPrimaryElem Q s`. -/
def IsStronglyWeaklyNArySPrimary (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧ ∃ s ∈ S, IsStronglyWeaklySPrimaryElem Q s

/-- Characterization of `IsStronglyWeaklyNArySPrimary`. -/
@[grind =] theorem isStronglyWeaklyNArySPrimary_iff :
    IsStronglyWeaklyNArySPrimary Q S ↔
      Disjoint (Q : Set A) S ∧ ∃ s ∈ S, IsStronglyWeaklySPrimaryElem Q s := Iff.rfl

/-- Definitional unfolding of `IsStronglyWeaklyNArySPrimary`. -/
lemma isStronglyWeaklyNArySPrimary_def (Q : MNHyperideal A) (S : Set A) :
    IsStronglyWeaklyNArySPrimary Q S =
      (Disjoint (Q : Set A) S ∧ ∃ s ∈ S, IsStronglyWeaklySPrimaryElem Q s) :=
  propext isStronglyWeaklyNArySPrimary_iff

/-- A strongly weakly `n`-ary `S`-primary hyperideal is disjoint from `S`. -/
theorem IsStronglyWeaklyNArySPrimary.disjoint (hQ : IsStronglyWeaklyNArySPrimary Q S) :
    Disjoint (Q : Set A) S := hQ.1

/-- A strongly weakly `n`-ary `S`-primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsStronglyWeaklyNArySPrimary.ne_top (hQ : IsStronglyWeaklyNArySPrimary Q S) : Q ≠ ⊤ :=
  let ⟨_, hs, _⟩ := hQ.2
  ne_top_of_disjoint_of_mem hQ.1 hs

/-- Containment of an `n`-ary hyperideal product `MNHyperideal.naryProd Qs ≤ Q` in terms of
generator tuples. -/
theorem naryProd_le_iff {Qs : Fin n → MNHyperideal A} {Q : MNHyperideal A} :
    MNHyperideal.naryProd Qs ≤ Q ↔
      ∀ v : Fin n → A, (∀ i, v i ∈ Qs i) → hmul v ∈ Q := by
  rw [naryProd_def, span_le]
  refine ⟨fun h v hv ↦ h ⟨v, hv, rfl⟩, ?_⟩
  rintro h y ⟨v, hv, rfl⟩
  exact h v hv

/-- Non-vanishing of an `n`-ary hyperideal product `MNHyperideal.naryProd Qs ≠ ⊥` in terms of
generator tuples. -/
theorem naryProd_ne_bot_iff {Qs : Fin n → MNHyperideal A} :
    MNHyperideal.naryProd Qs ≠ ⊥ ↔
      ∃ v : Fin n → A, (∀ i, v i ∈ Qs i) ∧ hmul v ≠ 0 := by
  rw [ne_eq, ← le_bot_iff, naryProd_le_iff]
  simp

/-- Containment `MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q` in
terms of generator tuples of `Qs`. -/
theorem naryProd_update_principal_le_iff {Qs : Fin n → MNHyperideal A} {i : Fin n} {s : A}
    {Q : MNHyperideal A} :
    MNHyperideal.naryProd (Function.update Qs i (MNHyperideal.principal s)) ≤ Q ↔
      ∀ v : Fin n → A, (∀ j, v j ∈ Qs j) → hmul (Function.update v i s) ∈ Q := by
  rw [naryProd_le_iff]
  refine ⟨fun h v hv ↦ h (Function.update v i s) fun j ↦ ?_, fun h w hw ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using mem_principal_self s
    · simpa [hj] using hv j
  · have hwi0 : w i ∈ MNHyperideal.principal s := by simpa using hw i
    obtain ⟨r, hwi⟩ := mem_principal_iff.mp hwi0
    let v : Fin n → A := Function.update w i 0
    have hv : ∀ j, v j ∈ Qs j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp [v]
      · simpa [v, hj] using hw j
    have hupd : Function.update v i s = Function.update w i s := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [v]
      · simp [v, hj]
    have hmul_w : hmul w = mulTwo r (hmul (Function.update w i s)) := by
      conv_lhs => rw [← Function.update_eq_self i w, hwi]
      rw [hmul_update, mulTwo_assoc, ← hmul_update]
    rw [hmul_w]
    exact Q.mulTwo_mem r (hupd ▸ h v hv)

/-- Elementwise characterization of `IsStronglyWeaklySPrimaryElem`. -/
theorem isStronglyWeaklySPrimaryElem_iff_forall_mem :
    IsStronglyWeaklySPrimaryElem Q s ↔
      ∀ Qs : Fin n → MNHyperideal A,
        (∃ v : Fin n → A, (∀ j, v j ∈ Qs j) ∧ hmul v ≠ 0) →
        (∀ v : Fin n → A, (∀ j, v j ∈ Qs j) → hmul v ∈ Q) →
        ∃ i : Fin n,
          (∀ x ∈ Qs i, mulTwo s x ∈ Q) ∨
          (∀ v : Fin n → A, (∀ j, v j ∈ Qs j) → hmul (Function.update v i s) ∈ Q.rad) := by
  rw [isStronglyWeaklySPrimaryElem_iff]
  simp_rw [naryProd_ne_bot_iff, naryProd_update_principal_le_iff, naryProd_le_iff]

/-- Every strongly weakly `n`-ary `S`-primary hyperideal is weakly `n`-ary `S`-primary. -/
theorem IsStronglyWeaklyNArySPrimary.isWeaklyNArySPrimary
    (hQ : IsStronglyWeaklyNArySPrimary Q S) : IsWeaklyNArySPrimary Q S := by
  rcases hQ with ⟨hdisj, s, hs, hsElem⟩
  refine ⟨hdisj, s, hs, fun a ha0 haQ ↦ ?_⟩
  let Qs : Fin n → MNHyperideal A := fun j ↦ MNHyperideal.principal (a j)
  have hne : MNHyperideal.naryProd Qs ≠ ⊥ := by
    rw [naryProd_ne_bot_iff]
    exact ⟨a, fun j ↦ mem_principal_self (a j), ha0⟩
  have hle : MNHyperideal.naryProd Qs ≤ Q := by
    rw [naryProd_le_iff]
    intro v hv
    choose r hr using fun j ↦ mem_principal_iff.mp (hv j)
    have hveq : v = fun j ↦ mulTwo (r j) (a j) := funext hr
    rw [hveq, hmul_mulTwo]
    exact Q.mulTwo_mem (hmul r) haQ
  obtain ⟨i, hi | hi⟩ := hsElem Qs hne hle
  · exact ⟨i, Or.inl (hi (a i) (mem_principal_self (a i)))⟩
  · rw [naryProd_update_principal_le_iff] at hi
    exact ⟨i, Or.inr (hi a fun j ↦ mem_principal_self (a j))⟩

end StronglyWeaklyNArySPrimary

/-! ### Section 4: Zero-Hyperideal Property and Concrete Benchmark Witnesses -/

section ConcreteWitnesses

/-- In any commutative Krasner `(m, n)`-hyperring, the zero hyperideal `⊥` is strongly weakly
`n`-ary `S`-primary for every nonempty subset `S` not containing `0`. -/
theorem bot_isStronglyWeaklyNArySPrimary {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {S : Set A} (h0 : (0 : A) ∉ S) (hS : S.Nonempty) :
    IsStronglyWeaklyNArySPrimary (⊥ : MNHyperideal A) S := by
  obtain ⟨s, hs⟩ := hS
  refine ⟨Set.disjoint_left.mpr fun x hx hxS ↦ h0 (mem_bot.mp hx ▸ hxS), s, hs,
    fun Qs hne hle ↦ absurd (le_bot_iff.mp hle) hne⟩

private lemma mulTwo_mk_int {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : R) :
    mulTwo (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ = ⟨a * b⟩ := by
  have hn : 2 ≤ n := Fact.out
  rw [mulTwo_def, DiscreteMN.hmul_apply]; ext
  have hn2 : n = 2 + (n - 2) := by omega
  let g : Fin n → R := fun i ↦ (NAry.twoSlot n (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ 1 i).val
  change (∏ i : Fin n, g i) = a * b
  rw [← Equiv.prod_comp (finCongr hn2).symm g, Fin.prod_univ_add, Fin.prod_univ_two]
  have h0 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 0)) = a := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have h1 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 1)) = b := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have htail : (∏ r : Fin (n - 2), g ((finCongr hn2).symm (Fin.natAdd 2 r))) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    dsimp only [g]; rw [NAry.twoSlot_apply]
    split_ifs with h1 h2
    · exfalso; simp at h1
    · exfalso; simp at h2; omega
    · rfl
  rw [h0, h1, htail, mul_one]

private lemma mem_principal_mk_iff {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (x y : ℤ) :
    (⟨y⟩ : DiscreteMN ℤ m n) ∈ principal (⟨x⟩ : DiscreteMN ℤ m n) ↔ ∃ r : ℤ, y = x * r := by
  rw [mem_principal_iff]
  refine ⟨fun ⟨⟨r⟩, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r⟩, ?_⟩⟩
  · rw [mulTwo_mk_int, DiscreteMN.ext_iff] at hr; exact hr.trans (mul_comm r x)
  · rw [mulTwo_mk_int, DiscreteMN.ext_iff]; exact hr.trans (mul_comm x r)

private lemma pow2_ne_three_mul (k : ℕ) (r : ℤ) : (2 : ℤ) ^ k ≠ 3 * r := by
  intro hkr
  have hmod : ((2 : ℤ) ^ k) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨r, hkr⟩
  have hcases : ∀ t : ℕ, ((2 : ℤ) ^ t) % 3 = 1 ∨ ((2 : ℤ) ^ t) % 3 = 2 := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => rcases ih with h | h <;> rw [pow_succ, Int.mul_emod, h] <;> decide
  rcases hcases k with h | h <;> omega

private lemma dvd_three_of_mul_dvd_three {a b q : ℤ} (hq : a * b = 3 * q)
    (ha : ¬ ∃ r, a = 3 * r) : b = 3 * (b / 3) := by
  have hmod : ((a % 3) * (b % 3)) % 3 = 0 := by
    rw [← Int.mul_emod, hq]; exact Int.emod_eq_zero_of_dvd ⟨q, rfl⟩
  have ha0 : a % 3 ≠ 0 := fun h ↦ ha ⟨a / 3, by omega⟩
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    simp only [h] at ha0 hmod
  · exact absurd rfl ha0
  all_goals
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
      rw [hb] at hmod <;> first | (exfalso; revert hmod; decide) | omega

private lemma dvd_three_of_mul_dvd_nine {a b q : ℤ} (hq : a * b = 9 * q)
    (ha : ¬ ∃ r, a = 9 * r) : b = 3 * (b / 3) := by
  by_cases hb3 : b = 3 * (b / 3)
  · exact hb3
  · have hab3 : a * b = 3 * (3 * q) := hq.trans (by rw [← Int.mul_assoc]; rfl)
    have ha3 : a = 3 * (a / 3) := by
      by_contra ha3'
      exact hb3 (dvd_three_of_mul_dvd_three hab3 fun ⟨r, hr⟩ ↦ ha3' (by omega))
    have h1 : (a / 3) * b = 3 * q :=
      Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) (by rw [← Int.mul_assoc, ← ha3, hab3])
    exact dvd_three_of_mul_dvd_three h1 fun ⟨r, hr⟩ ↦ ha ⟨r, by omega⟩

private def pow2Set (m n : ℕ) : Set (DiscreteMN ℤ m n) := {z | ∃ k : ℕ, z.val = (2 : ℤ) ^ k}

/-- In `DiscreteMN ℤ m n`, for the `n`-ary multiplicative set `S = {⟨2 ^ k⟩ | k : ℕ}`, the
nonzero principal hyperideal `principal ⟨36⟩` is strictly weakly `n`-ary `S`-primary and weakly
`n`-ary `S`-primary, yet not weakly `n`-ary `S`-prime. -/
theorem exists_strictWeaklyNArySPrimary_not_weaklyNArySPrime
    (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ∃ S : Set (DiscreteMN ℤ m n), IsNAryMultiplicative S ∧
      ∃ Q : MNHyperideal (DiscreteMN ℤ m n),
        Q ≠ ⊥ ∧ IsStrictWeaklyNArySPrimary Q S ∧ IsWeaklyNArySPrimary Q S ∧
          ¬ IsWeaklyNArySPrime Q S := by
  have hS : IsNAryMultiplicative (pow2Set m n) := by
    refine ⟨⟨⟨1⟩, 0, rfl⟩, fun v hv ↦ ?_⟩
    choose k hk using hv
    refine ⟨∑ i : Fin n, k i, ?_⟩
    rw [DiscreteMN.hmul_apply]
    change (∏ i : Fin n, (v i).val) = (2 : ℤ) ^ ∑ i : Fin n, k i
    simp_rw [hk]; rw [Finset.prod_pow_eq_pow_sum]
  let Q : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨36⟩
  have hdisj : Disjoint (Q : Set (DiscreteMN ℤ m n)) (pow2Set m n) := by
    rw [Set.disjoint_left]; rintro ⟨z⟩ hz ⟨k, hzk⟩
    obtain ⟨r, rfl⟩ := (mem_principal_mk_iff (m := m) (n := n) 36 z).mp hz
    exact pow2_ne_three_mul k (12 * r) (by dsimp at hzk; omega)
  have hQstrict : IsStrictWeaklyNArySPrimary Q (pow2Set m n) := by
    rw [isStrictWeaklyNArySPrimary_iff_mulTwo]
    refine ⟨hdisj, ⟨4⟩, ⟨2, rfl⟩, fun ⟨a⟩ ⟨b⟩ _ hab ↦ ?_⟩
    rw [mulTwo_mk_int, mem_principal_mk_iff] at hab
    rw [mulTwo_mk_int, mulTwo_mk_int, mem_principal_mk_iff]
    rcases hab with ⟨q, hq⟩
    by_cases ha9 : ∃ r : ℤ, a = 9 * r
    · rcases ha9 with ⟨r, rfl⟩; exact Or.inl ⟨r, by omega⟩
    · have hab9 : a * b = 9 * (4 * q) := hq.trans (by rw [← Int.mul_assoc]; rfl)
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 3 * k := ⟨b / 3, dvd_three_of_mul_dvd_nine hab9 ha9⟩
      refine Or.inr (mem_rad_iff.mpr ⟨2, by omega, ?_⟩)
      rw [mpow_succ, mpow_one, mulTwo_mk_int, mem_principal_mk_iff]
      refine ⟨4 * (k * k), ?_⟩
      have hnum : (3 : ℤ) * (3 * (4 * 4)) = 4 * 36 := rfl
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, hnum]
  refine ⟨pow2Set m n, hS, Q, fun hbot ↦ ?_, hQstrict, hQstrict.isWeaklyNArySPrimary,
    fun hwsprime ↦ ?_⟩
  · have h36 : (⟨36⟩ : DiscreteMN ℤ m n) ∈ (⊥ : MNHyperideal (DiscreteMN ℤ m n)) :=
      hbot ▸ mem_principal_self (⟨36⟩ : DiscreteMN ℤ m n)
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at h36
    simp at h36
  · obtain ⟨⟨s⟩, ⟨k, hk⟩, h2⟩ := hwsprime.mulTwo_or_mulTwo
    have h66_ne : mulTwo (⟨6⟩ : DiscreteMN ℤ m n) ⟨6⟩ ≠ 0 := by
      rw [mulTwo_mk_int, ne_eq, DiscreteMN.ext_iff, DiscreteMN.val_zero]; simp
    have h66_mem : mulTwo (⟨6⟩ : DiscreteMN ℤ m n) ⟨6⟩ ∈ Q := by
      rw [mulTwo_mk_int, mem_principal_mk_iff]; exact ⟨1, rfl⟩
    rcases h2 ⟨6⟩ ⟨6⟩ h66_ne h66_mem with h6 | h6 <;>
      · rw [mulTwo_mk_int, mem_principal_mk_iff] at h6
        obtain ⟨r, hr⟩ := h6
        exact pow2_ne_three_mul k (2 * r) (by dsimp at hk; omega)

private lemma mulTwo_mk_ofNsmul {R : Type*} {m n : ℕ} [CommRing R] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hreg : ∀ e : R, (m - 1) • e = 0 → e = 0) (a b : R) :
    let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
      DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
    mulTwo (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ = ⟨a * b⟩ := by
  dsimp only
  let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
    DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
  rw [mulTwo_def]
  apply DiscreteMN.ext
  have hn2 : n = 2 + (n - 2) := by omega
  let g : Fin n → R := fun i ↦ (NAry.twoSlot n (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ 1 i).val
  change (∏ i : Fin n, g i) = a * b
  rw [← Equiv.prod_comp (finCongr hn2).symm g, Fin.prod_univ_add, Fin.prod_univ_two]
  have h0 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 0)) = a := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have h1 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 1)) = b := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have htail : (∏ r : Fin (n - 2), g ((finCongr hn2).symm (Fin.natAdd 2 r))) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    dsimp only [g]; rw [NAry.twoSlot_apply]
    split_ifs with h1' h2'
    · exfalso; simp at h1'
    · exfalso; simp at h2'; omega
    · rfl
  rw [h0, h1, htail, mul_one]

/-- In `DiscreteMN (ℤ × ℤ) m n`, the zero hyperideal `⊥` is strongly weakly `n`-ary
`{1}`-primary and weakly `n`-ary primary, while not strictly `n`-ary primary. -/
theorem exists_stronglyWeaklyNArySPrimary_not_strictNAryPrimary
    (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    let _ : CommKrasnerMNHyperring (DiscreteMN (ℤ × ℤ) m n) m n :=
      DiscreteMN.commKrasnerMNHyperringOfNsmul Fact.out Fact.out fun e he ↦ by
        rcases e with ⟨a, b⟩
        simp only [Prod.smul_mk, Prod.mk_eq_zero, nsmul_eq_mul] at he
        have hm : 2 ≤ m := Fact.out
        have hm0 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by omega
        exact Prod.ext (mul_left_cancel₀ hm0 (by simpa using he.1))
          (mul_left_cancel₀ hm0 (by simpa using he.2))
    ∃ Q : MNHyperideal (DiscreteMN (ℤ × ℤ) m n),
      IsStronglyWeaklyNArySPrimary Q {1} ∧ IsWeaklyNAryPrimary Q ∧
        ¬ MNHyperideal.IsStrictNAryPrimary Q := by
  have hreg : ∀ e : ℤ × ℤ, (m - 1) • e = 0 → e = 0 := fun e he ↦ by
    rcases e with ⟨a, b⟩
    simp only [Prod.smul_mk, Prod.mk_eq_zero, nsmul_eq_mul] at he
    have hm : 2 ≤ m := Fact.out
    have hm0 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact Prod.ext (mul_left_cancel₀ hm0 (by simpa using he.1))
      (mul_left_cancel₀ hm0 (by simpa using he.2))
  let _ : CommKrasnerMNHyperring (DiscreteMN (ℤ × ℤ) m n) m n :=
    DiscreteMN.commKrasnerMNHyperringOfNsmul Fact.out Fact.out hreg
  have hbot : IsStronglyWeaklyNArySPrimary (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)) {1} :=
    bot_isStronglyWeaklyNArySPrimary
      (fun h ↦ by rw [Set.mem_singleton_iff, DiscreteMN.ext_iff] at h; simp at h)
      ⟨1, Set.mem_singleton 1⟩
  refine ⟨⊥, hbot,
    isWeaklyNAryPrimary_iff_isWeaklyNArySPrimary_singleton.mpr hbot.isWeaklyNArySPrimary,
    fun hstrict ↦ ?_⟩
  rw [isStrictNAryPrimary_iff_mulTwo] at hstrict
  have hmul0 : mulTwo (⟨(1, 0)⟩ : DiscreteMN (ℤ × ℤ) m n) ⟨(0, 1)⟩ ∈
      (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)) := by
    rw [mulTwo_mk_ofNsmul Fact.out Fact.out hreg, mem_bot, DiscreteMN.ext_iff]; simp
  rcases hstrict.2 ⟨(1, 0)⟩ ⟨(0, 1)⟩ hmul0 with h1 | h2
  · rw [mem_bot, DiscreteMN.ext_iff] at h1; simp at h1
  · obtain ⟨u, hu, hu2⟩ := mem_rad_iff.mp h2
    have hpow : ∀ t : ℕ, 1 ≤ t →
        mpow (⟨(0, 1)⟩ : DiscreteMN (ℤ × ℤ) m n) t = ⟨(0, 1)⟩ := fun t ht ↦ by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      induction t' with
      | zero => rw [show Nat.succ 0 = 1 from rfl, mpow_one]
      | succ t' ih =>
          rw [mpow_succ, ih (by omega), mulTwo_mk_ofNsmul Fact.out Fact.out hreg]
          simp
    rw [hpow u hu, mem_bot, DiscreteMN.ext_iff] at hu2
    simp at hu2

end ConcreteWitnesses

end Papers.arxiv_2408_01758
