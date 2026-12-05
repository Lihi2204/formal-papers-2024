module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hünkar Can Tunç, Ameya Prashant Deshmukh,
   Berk Çirisci, Constantin Enea, Andreas Pavlogiannis, "CSSTs: A Dynamic Data Structure for
   Partial Orders in Concurrent Execution Analysis", arXiv:2403.17818,
   https://arxiv.org/abs/2403.17818. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

/-!
# Dynamic Suffix Minima Arrays

This module formalizes finite suffix minima arrays `A : Fin m → ℕ∞` and their operations
`suffixMin` (`min(A, i)`), `argleq` (`argleq(A, a)`), and `arrayDensity` used in Section
`sec:incremental_ds` of `arXiv:2403.17818`
(*CSSTs: A Dynamic Data Structure for Partial Orders in Concurrent Execution Analysis*,
`main.tex`).

## Main definitions

- `arraySupport`, `arrayDensity`: finite support and number of non-`⊤` entries of `A`.
- `suffixMin`: suffix minimum `min_{i ≤ j < m} A[j]` in `ℕ∞`.
- `argleq`: largest index `j : Fin m` with `A[j] ≤ a` (`none` if no such index exists).
-/

public section

namespace Papers.arxiv_2403_17818

/-- The support of `A : Fin m → ℕ∞` as a `Finset (Fin m)`. -/
def arraySupport {m : ℕ} (A : Fin m → ℕ∞) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ A j ≠ ⊤

/-- Density of an array `A : Fin m → ℕ∞`: the number of finite (non-`⊤`) entries. -/
def arrayDensity {m : ℕ} (A : Fin m → ℕ∞) : ℕ :=
  (arraySupport A).card

/-- `arrayDensity A` equals the cardinality of `arraySupport A`. -/
theorem arrayDensity_eq_card_support {m : ℕ} (A : Fin m → ℕ∞) :
    arrayDensity A = (arraySupport A).card := by
  rfl

/-- Membership characterization of `arraySupport A`. -/
theorem mem_arraySupport_iff {m : ℕ} {A : Fin m → ℕ∞} {j : Fin m} :
    j ∈ arraySupport A ↔ A j ≠ ⊤ := by
  simp [arraySupport]

/-- If every finite entry of `A` lies in `S : Finset (Fin m)`, then `arrayDensity A ≤ S.card`. -/
theorem arrayDensity_le_of_subset {m : ℕ} {A : Fin m → ℕ∞} {S : Finset (Fin m)}
    (h : ∀ j : Fin m, A j ≠ ⊤ → j ∈ S) : arrayDensity A ≤ S.card := by
  refine Finset.card_le_card ?_
  intro j hj
  exact h j (mem_arraySupport_iff.mp hj)

/-- If every element of `S : Finset (Fin m)` has a finite entry in `A`, then
`S.card ≤ arrayDensity A`. -/
theorem card_le_arrayDensity_of_subset {m : ℕ} {A : Fin m → ℕ∞} {S : Finset (Fin m)}
    (h : ∀ j ∈ S, A j ≠ ⊤) : S.card ≤ arrayDensity A := by
  refine Finset.card_le_card ?_
  intro j hj
  exact mem_arraySupport_iff.mpr (h j hj)

/-- Suffix minimum `min(A, i) = min_{i ≤ j < m} A[j]` in `ℕ∞`. -/
noncomputable def suffixMin {m : ℕ} (A : Fin m → ℕ∞) (i : Fin m) : ℕ∞ :=
  (Finset.univ.filter fun j : Fin m ↦ i ≤ j).inf A

/-- Every suffix entry `A j` (`i ≤ j`) is at least `suffixMin A i`. -/
theorem suffixMin_le {m : ℕ} {A : Fin m → ℕ∞} {i j : Fin m} (hij : i ≤ j) :
    suffixMin A i ≤ A j :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

/-- Any lower bound for all suffix entries `A j` (`i ≤ j`) is a lower bound for `suffixMin A i`. -/
theorem le_suffixMin {m : ℕ} {A : Fin m → ℕ∞} {i : Fin m} {b : ℕ∞}
    (h : ∀ j : Fin m, i ≤ j → b ≤ A j) : b ≤ suffixMin A i :=
  Finset.le_inf fun j hj ↦ h j (Finset.mem_filter.mp hj).2

private theorem succ_le_of_lt_enat {a : ℕ} {x : ℕ∞} (h : (a : ℕ∞) < x) :
    ((a + 1 : ℕ) : ℕ∞) ≤ x := by
  by_cases htop : x = ⊤
  · rw [htop]
    exact le_top
  · rw [← ENat.natCast_toNat htop] at h ⊢
    exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp h))

/-- `suffixMin A i ≤ a` iff some suffix index `j ≥ i` has `A j ≤ a`. -/
theorem suffixMin_le_coe_iff {m : ℕ} {A : Fin m → ℕ∞} {i : Fin m} {a : ℕ} :
    suffixMin A i ≤ (a : ℕ∞) ↔ ∃ j : Fin m, i ≤ j ∧ A j ≤ (a : ℕ∞) := by
  constructor
  · intro hle
    by_contra hnone
    have hsucc : ((a + 1 : ℕ) : ℕ∞) ≤ suffixMin A i := by
      refine le_suffixMin fun j hij ↦ ?_
      have hnot : ¬ (A j ≤ (a : ℕ∞)) := fun hj ↦ hnone ⟨j, hij, hj⟩
      exact succ_le_of_lt_enat (lt_of_not_ge hnot)
    have hbad : a + 1 ≤ a := ENat.natCast_le_natCast.mp (hsucc.trans hle)
    omega
  · rintro ⟨j, hij, hj⟩
    exact (suffixMin_le hij).trans hj

/-- `suffixMin A i = a` iff `a` is attained on the suffix `j ≥ i` and bounds all suffix entries. -/
theorem suffixMin_eq_coe_iff {m : ℕ} {A : Fin m → ℕ∞} {i : Fin m} {a : ℕ} :
    suffixMin A i = (a : ℕ∞) ↔
      (∃ j : Fin m, i ≤ j ∧ A j = (a : ℕ∞)) ∧ ∀ j : Fin m, i ≤ j → (a : ℕ∞) ≤ A j := by
  constructor
  · intro heq
    obtain ⟨j, hij, hjle⟩ := suffixMin_le_coe_iff.mp (le_of_eq heq)
    have hge : (a : ℕ∞) ≤ A j := heq ▸ suffixMin_le hij
    exact ⟨⟨j, hij, le_antisymm hjle hge⟩, fun j' hij' ↦ heq ▸ suffixMin_le hij'⟩
  · rintro ⟨⟨j, hij, hj⟩, hall⟩
    exact le_antisymm ((suffixMin_le hij).trans (le_of_eq hj)) (le_suffixMin hall)

/-- `suffixMin A i = ⊤` iff every suffix entry `A j` (`i ≤ j`) is `⊤`. -/
theorem suffixMin_eq_top_iff {m : ℕ} {A : Fin m → ℕ∞} {i : Fin m} :
    suffixMin A i = ⊤ ↔ ∀ j : Fin m, i ≤ j → A j = ⊤ := by
  constructor
  · intro htop j hij
    exact le_antisymm le_top (htop ▸ suffixMin_le hij)
  · intro hall
    exact le_antisymm le_top (le_suffixMin fun j hij ↦ le_of_eq (hall j hij).symm)

private def leqSet {m : ℕ} (A : Fin m → ℕ∞) (a : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ A j ≤ (a : ℕ∞)

private theorem mem_leqSet_iff {m : ℕ} {A : Fin m → ℕ∞} {a : ℕ} {j : Fin m} :
    j ∈ leqSet A a ↔ A j ≤ (a : ℕ∞) := by
  simp [leqSet]

/-- Largest index `j : Fin m` with `A j ≤ a`, or `none` if no such index exists. -/
def argleq {m : ℕ} (A : Fin m → ℕ∞) (a : ℕ) : Option (Fin m) :=
  if h : (leqSet A a).Nonempty then some ((leqSet A a).max' h) else none

/-- Characterization of `argleq A a = some j`. -/
theorem argleq_eq_some_iff {m : ℕ} {A : Fin m → ℕ∞} {a : ℕ} {j : Fin m} :
    argleq A a = some j ↔ A j ≤ (a : ℕ∞) ∧ ∀ j' : Fin m, A j' ≤ (a : ℕ∞) → j' ≤ j := by
  unfold argleq
  split_ifs with h
  · constructor
    · intro heq
      have hval : (leqSet A a).max' h = j := Option.some.inj heq
      refine ⟨?_, ?_⟩
      · rw [← hval]
        exact mem_leqSet_iff.mp (Finset.max'_mem _ h)
      · intro j' hj'
        rw [← hval]
        exact Finset.le_max' _ j' (mem_leqSet_iff.mpr hj')
    · rintro ⟨hj, hmax⟩
      apply congrArg some
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun j' hj' ↦ hmax j' (mem_leqSet_iff.mp hj')
      · exact Finset.le_max' _ j (mem_leqSet_iff.mpr hj)
  · constructor
    · intro hne
      cases hne
    · rintro ⟨hj, _⟩
      exact (h ⟨j, mem_leqSet_iff.mpr hj⟩).elim

/-- Characterization of `argleq A a = none`. -/
theorem argleq_eq_none_iff {m : ℕ} {A : Fin m → ℕ∞} {a : ℕ} :
    argleq A a = none ↔ ∀ j : Fin m, ¬ (A j ≤ (a : ℕ∞)) := by
  unfold argleq
  split_ifs with h
  · constructor
    · intro hne
      cases hne
    · intro hno
      rcases h with ⟨j, hj⟩
      exact (hno j (mem_leqSet_iff.mp hj)).elim
  · constructor
    · intro _ j hj
      exact h ⟨j, mem_leqSet_iff.mpr hj⟩
    · intro _
      rfl

end Papers.arxiv_2403_17818

end
