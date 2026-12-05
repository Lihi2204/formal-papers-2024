module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Unions of intervals in codes
   based on powers of sets", arXiv:2408.15144, https://arxiv.org/abs/2408.15144, DOI:
   https://doi.org/10.1016/j.ejc.2026.104350. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PowerDifference
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2408_15144.OneInterval
public import Papers.arxiv_2408_15144.SeveralIntervals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorems, Interval-Tightening Refutations, Odd-Cycle Obstructions, and Final Comments

This module completes the formalization under standard Lean axioms of Thomas Karam,
*"Unions of intervals in codes based on powers of sets"* (`arXiv:2408.15144`), establishing the
main set-power code theorem, the Section 1 conjecture bridges and interval-tightening refutations,
the Section 3 `(2 ^ (d + 1) - 1)`-cycle obstruction above `k = ⌊d / 2⌋`, the Section 4
equivalences (for set powers and general nested operators), and intended-domain witnesses.

## Main declarations

* **Main code theorem and Section 1 bridges**: `exists_code_no_intervalUnion_pow_symmDiff`,
  `exists_code_no_intervalUnion_pow_symmDiff_full`, `powerDifferenceConjectureIntervalOneAt`,
  `symmPowerDifferenceConjectureIntervalOneAt`, `PolyDHJSpaceIntervalOne`,
  `IsPolyDHJSubspacePointIntervalOne`, `polyDHJConjectureIntervalOneAt`,
  `powerDifferenceConjectureIntervalOneAt_iff`, `symmPowerDifferenceConjectureIntervalOneAt_iff`,
  `polyDHJConjectureIntervalOneAt_iff`, `not_symmPowerDifference_intervalUnion_at_half`,
  `not_powerDifference_intervalUnion_at_half`, `not_polyDHJ_two_intervalUnion_at_half`.
* **Section 3 odd-cycle obstruction (`k > ⌊d / 2⌋`)**:
  `exists_odd_isCycle_two_pow_succ_sub_one`,
  `not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt`,
  `oddGirth_symmDiffGraph_intervalUnionPowFamily_pos`,
  `oddGirth_symmDiffGraph_intervalUnionPowFamily_le`.
* **Section 4 equivalences and nested operators**: `HasUnrestrictedPowerSymmDiff`,
  `HasBoundedIntervalsPowerSymmDiff`, `HasBoundedCardPowerSymmDiff`, `powerSymmDiff_tfae`,
  `powerSymmDiff_quantitative`, `IsNestedSetOperator`, `isNestedSetOperator_setPow`,
  `HasUnrestrictedNestedSymmDiff`, `HasBoundedIntervalsNestedSymmDiff`,
  `HasBoundedCardNestedSymmDiff`, `nestedSymmDiff_tfae`.
* **Intended-domain non-vacuity suite**: `witness_n4_d2_cards`, `exists_witness_code_n4_d2`,
  `witness_n5_d4_family`, `exists_witness_code_n5_d4`, `exists_witness_odd_cycle_31_n5_d4`,
  `witness_nested_setPow_two`.

## Source correspondence

* Section 1 (`\label{polynomial density Hales-Jewett conjecture}`, `main.tex`
  lines 82, 95–124): `exists_code_no_intervalUnion_pow_symmDiff`,
  `powerDifferenceConjectureIntervalOneAt_iff`, `symmPowerDifferenceConjectureIntervalOneAt_iff`,
  `polyDHJConjectureIntervalOneAt_iff`, and `not_*_intervalUnion_at_half`.
* Section 3 (`main.tex` line 287): `exists_odd_isCycle_two_pow_succ_sub_one`,
  `not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt`, `oddGirth_*`.
* Section 4 (`\label{equivalence between three statements}`, `main.tex` lines 293–320):
  `powerSymmDiff_tfae`, `powerSymmDiff_quantitative`, `IsNestedSetOperator`, `nestedSymmDiff_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15144

/-! ### 1. Main Code Theorem and Section 1 Conjecture Bridges -/

/-- **Main set-power code theorem (full form)**: for all integers `2 ≤ d ≤ n`, there exists
`𝒜 ⊆ gridPowerset n d` of cardinality `(gridPowerset n d).card / 2` (and relative density `1 / 2`)
such that no two sets `A, B ∈ 𝒜` have symmetric difference equal to `setPow S d` for any non-empty
`S ⊆ intervalOne n` expressible as a union of at most `d / 2` intervals. -/
theorem exists_code_no_intervalUnion_pow_symmDiff_full {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ 𝒜 ⊆ gridPowerset n d,
      𝒜.card = (gridPowerset n d).card / 2 ∧ 2 * 𝒜.card = (gridPowerset n d).card ∧
      density 𝒜 (gridPowerset n d) = 1 / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S : Finset ℕ,
        S ⊆ intervalOne n → S.Nonempty → IsUnionAtMostIntervals (d / 2) S →
          symmDiff A B ≠ setPow S d := by
  obtain ⟨𝒜, hsub, hdiv, hmul, havoid⟩ := exists_gridPowerset_eq_half_avoids_intervalUnion hd hdn
  exact ⟨𝒜, hsub, hdiv, hmul, (density_eq_one_half_iff (gridPowerset_nonempty n d)).mpr hmul,
    fun A hA B hB S hSn hSne hSint ↦
      havoid A hA B hB S (mem_intervalUnionFamily.mpr ⟨hSn, hSne, hSint⟩)⟩

/-- **Main set-power code theorem**: for all integers `2 ≤ d ≤ n`, there exists
`𝒜 ⊆ gridPowerset n d` with `𝒜.card = (gridPowerset n d).card / 2` such that no pair
`(A, B) ∈ 𝒜 × 𝒜` satisfies `symmDiff A B = setPow S d` for any non-empty `S ⊆ intervalOne n`
that is a union of at most `d / 2` intervals. -/
theorem exists_code_no_intervalUnion_pow_symmDiff {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ 𝒜 ⊆ gridPowerset n d, 𝒜.card = (gridPowerset n d).card / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S : Finset ℕ,
        S ⊆ intervalOne n → S.Nonempty → IsUnionAtMostIntervals (d / 2) S →
          symmDiff A B ≠ setPow S d := by
  obtain ⟨𝒜, hsub, hdiv, _, _, havoid⟩ := exists_code_no_intervalUnion_pow_symmDiff_full hd hdn
  exact ⟨𝒜, hsub, hdiv, havoid⟩

private def finToIntervalOne (n : ℕ) (i : Fin n) : ℕ := (finOrderIsoIntervalOne n i : ℕ)

private lemma finToIntervalOne_injective (n : ℕ) : Function.Injective (finToIntervalOne n) :=
  fun _ _ h ↦ (finOrderIsoIntervalOne n).injective (Subtype.ext h)

private lemma image_finToIntervalOne_subset (n : ℕ) (S₀ : Finset (Fin n)) :
    S₀.image (finToIntervalOne n) ⊆ intervalOne n := fun _ hx ↦ by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (finOrderIsoIntervalOne n i).2

private lemma exists_preimage_finToIntervalOne {n : ℕ} {S : Finset ℕ} (hS : S ⊆ intervalOne n) :
    ∃ S₀ : Finset (Fin n), S₀.image (finToIntervalOne n) = S := by
  refine ⟨Finset.univ.filter fun i ↦ finToIntervalOne n i ∈ S, ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hiS, hix⟩ ↦ hix ▸ hiS, fun hxS ↦ ?_⟩
  let i := (finOrderIsoIntervalOne n).symm ⟨x, hS hxS⟩
  have hxi : finToIntervalOne n i = x :=
    congrArg Subtype.val ((finOrderIsoIntervalOne n).apply_symm_apply ⟨x, hS hxS⟩)
  exact ⟨i, hxi.symm ▸ hxS, hxi⟩

private def gridPointEquiv (n d : ℕ) : (Fin d → Fin n) ≃ grid n d where
  toFun u := ⟨fun j ↦ finToIntervalOne n (u j),
    mem_grid.mpr fun j ↦ (finOrderIsoIntervalOne n (u j)).2⟩
  invFun v := fun j ↦ (finOrderIsoIntervalOne n).symm ⟨v.1 j, mem_grid.mp v.2 j⟩
  left_inv u := funext fun j ↦ (finOrderIsoIntervalOne n).symm_apply_apply (u j)
  right_inv v := Subtype.ext <| funext fun j ↦
    congrArg Subtype.val ((finOrderIsoIntervalOne n).apply_symm_apply ⟨v.1 j, mem_grid.mp v.2 j⟩)

private lemma gridPointEquiv_val_injective (n d : ℕ) :
    Function.Injective fun u : Fin d → Fin n ↦ (gridPointEquiv n d u).1 :=
  fun _ _ h ↦ (gridPointEquiv n d).injective (Subtype.ext h)

private def finsetGridEquiv (n d : ℕ) : Finset (Fin d → Fin n) ≃ gridPowerset n d where
  toFun A := ⟨A.image (fun u ↦ (gridPointEquiv n d u).1), mem_gridPowerset.mpr fun _ hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (gridPointEquiv n d u).2⟩
  invFun B := Finset.univ.filter fun u ↦ (gridPointEquiv n d u).1 ∈ B.1
  left_inv A := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (gridPointEquiv_val_injective n d).mem_finset_image
  right_inv B := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, huB, hux⟩ ↦ hux ▸ huB, fun hxB ↦ ?_⟩
    have hxg : x ∈ grid n d := mem_gridPowerset.mp B.2 hxB
    let u := (gridPointEquiv n d).symm ⟨x, hxg⟩
    have hux : (gridPointEquiv n d u).1 = x :=
      congrArg Subtype.val ((gridPointEquiv n d).apply_symm_apply ⟨x, hxg⟩)
    exact ⟨u, hux.symm ▸ hxB, hux⟩

private lemma finsetGridEquiv_sdiff {n d : ℕ} (A B : Finset (Fin d → Fin n)) :
    (finsetGridEquiv n d (B \ A)).1 = (finsetGridEquiv n d B).1 \ (finsetGridEquiv n d A).1 := by
  ext x; change x ∈ (B \ A).image (fun u ↦ (gridPointEquiv n d u).1) ↔
    x ∈ B.image (fun u ↦ (gridPointEquiv n d u).1) \ A.image (fun u ↦ (gridPointEquiv n d u).1)
  simp only [Finset.mem_image, Finset.mem_sdiff]; have hinj := gridPointEquiv_val_injective n d
  constructor
  · rintro ⟨u, ⟨huB, huA⟩, rfl⟩
    exact ⟨⟨u, huB, rfl⟩, fun ⟨v, hvA, huv⟩ ↦ huA (hinj huv ▸ hvA)⟩
  · rintro ⟨⟨u, huB, rfl⟩, hnot⟩; exact ⟨u, ⟨huB, fun huA ↦ hnot ⟨u, huA, rfl⟩⟩, rfl⟩

private lemma finsetGridEquiv_symmDiff {n d : ℕ} (A B : Finset (Fin d → Fin n)) :
    (finsetGridEquiv n d (symmDiff A B)).1 =
      symmDiff (finsetGridEquiv n d A).1 (finsetGridEquiv n d B).1 := by
  ext x; simp only [Finset.mem_symmDiff]
  change x ∈ (symmDiff A B).image (fun u ↦ (gridPointEquiv n d u).1) ↔
    x ∈ A.image (fun u ↦ (gridPointEquiv n d u).1) ∧
      x ∉ B.image (fun u ↦ (gridPointEquiv n d u).1) ∨
    x ∈ B.image (fun u ↦ (gridPointEquiv n d u).1) ∧
      x ∉ A.image (fun u ↦ (gridPointEquiv n d u).1)
  simp only [Finset.mem_image, Finset.mem_symmDiff]; have hinj := gridPointEquiv_val_injective n d
  constructor
  · rintro ⟨u, (⟨huA, huB⟩ | ⟨huB, huA⟩), rfl⟩
    · exact Or.inl ⟨⟨u, huA, rfl⟩, fun ⟨v, hvB, huv⟩ ↦ huB (hinj huv ▸ hvB)⟩
    · exact Or.inr ⟨⟨u, huB, rfl⟩, fun ⟨v, hvA, huv⟩ ↦ huA (hinj huv ▸ hvA)⟩
  · rintro (⟨⟨u, huA, rfl⟩, hnot⟩ | ⟨⟨u, huB, rfl⟩, hnot⟩)
    · exact ⟨u, Or.inl ⟨huA, fun huB ↦ hnot ⟨u, huB, rfl⟩⟩, rfl⟩
    · exact ⟨u, Or.inr ⟨huB, fun huA ↦ hnot ⟨u, huA, rfl⟩⟩, rfl⟩

private lemma finsetGridEquiv_piFinset {n d : ℕ} (S₀ : Finset (Fin n)) :
    (finsetGridEquiv n d (Fintype.piFinset fun _ : Fin d ↦ S₀)).1 =
      setPow (S₀.image (finToIntervalOne n)) d := by
  ext x; change x ∈ (Fintype.piFinset fun _ : Fin d ↦ S₀).image (fun u ↦ (gridPointEquiv n d u).1) ↔
    x ∈ setPow (S₀.image (finToIntervalOne n)) d
  simp only [Finset.mem_image, Fintype.mem_piFinset, mem_setPow]
  refine ⟨fun ⟨u, hu, hux⟩ j ↦ hux ▸ ⟨u j, hu j, rfl⟩, fun hx ↦ ?_⟩
  choose u hu using fun j : Fin d ↦ (hx j : ∃ a ∈ S₀, finToIntervalOne n a = x j)
  exact ⟨u, fun j ↦ (hu j).1, funext fun j ↦ (hu j).2⟩

private lemma gridPowerset_finset_transport_iff {n d : ℕ} {δ : ℝ}
    (P' : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → Finset ℕ → Prop)
    (P : Finset (Fin d → Fin n) → Finset (Fin d → Fin n) → Finset (Fin n) → Prop)
    (h1 : ∀ A B S₀, P' (finsetGridEquiv n d A).1 (finsetGridEquiv n d B).1
      (S₀.image (finToIntervalOne n)) → P A B S₀)
    (h2 : ∀ A B S₀, P A B S₀ → P' (finsetGridEquiv n d A).1 (finsetGridEquiv n d B).1
      (S₀.image (finToIntervalOne n))) :
    (∀ 𝒜' ⊆ gridPowerset n d, δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜'.card : ℝ) →
      ∃ A ∈ 𝒜', ∃ B ∈ 𝒜', ∃ S ⊆ intervalOne n, P' A B S) ↔
    (∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
      δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S₀ : Finset (Fin n), P A B S₀) := by
  let e := finsetGridEquiv n d
  have hcard_eq : Fintype.card (Finset (Fin d → Fin n)) = (gridPowerset n d).card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  constructor
  · intro h 𝒜 hdens
    let 𝒜' : Finset (Finset (Fin d → ℕ)) := 𝒜.image fun A ↦ (e A).1
    have h𝒜'_sub : 𝒜' ⊆ gridPowerset n d := fun _ hA ↦ by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hA; exact (e A).2
    have h𝒜'_card : 𝒜'.card = 𝒜.card :=
      Finset.card_image_of_injective 𝒜 fun _ _ heq ↦ e.injective (Subtype.ext heq)
    obtain ⟨A', hA', B', hB', S, hSn, hP'⟩ :=
      h 𝒜' h𝒜'_sub (by rwa [h𝒜'_card, ← hcard_eq])
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨S₀, rfl⟩ := exists_preimage_finToIntervalOne hSn
    exact ⟨A, hA, B, hB, S₀, h1 A B S₀ hP'⟩
  · intro h 𝒜' h𝒜'_sub hdens'
    let 𝒜 : Finset (Finset (Fin d → Fin n)) := Finset.univ.filter fun A ↦ (e A).1 ∈ 𝒜'
    have hcard : 𝒜.card = 𝒜'.card := by
      refine Finset.card_bij (fun A _ ↦ (e A).1) (fun _ hA ↦ (Finset.mem_filter.mp hA).2)
        (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq)) fun B' hB' ↦ ?_
      let B : gridPowerset n d := ⟨B', h𝒜'_sub hB'⟩
      have hB_eq : (e (e.symm B)).1 = B' := congrArg Subtype.val (e.apply_symm_apply B)
      exact ⟨e.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_eq.symm ▸ hB'⟩, hB_eq⟩
    obtain ⟨A, hA, B, hB, S₀, hP⟩ := h 𝒜 (by rwa [hcard_eq, hcard])
    exact ⟨(e A).1, (Finset.mem_filter.mp hA).2, (e B).1, (Finset.mem_filter.mp hB).2,
      S₀.image (finToIntervalOne n), image_finToIntervalOne_subset n S₀, h2 A B S₀ hP⟩

/-- Power-difference conjecture at degree `d` formulated in `[1..n]` notation on `gridPowerset`.
-/
def powerDifferenceConjectureIntervalOneAt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧ ∃ S ⊆ intervalOne n, B \ A = setPow S d
/-- Definitional expansion of `powerDifferenceConjectureIntervalOneAt`. -/
theorem powerDifferenceConjectureIntervalOneAt_def (d : ℕ) :
    powerDifferenceConjectureIntervalOneAt d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧ ∃ S ⊆ intervalOne n, B \ A = setPow S d) := by rfl
/-- Logical unfolding of `powerDifferenceConjectureIntervalOneAt`. -/
@[simp, grind =] theorem powerDifferenceConjectureIntervalOneAt_iff_forall (d : ℕ) :
    powerDifferenceConjectureIntervalOneAt d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧ ∃ S ⊆ intervalOne n, B \ A = setPow S d := by rfl

/-- Equivalence between `powerDifferenceConjectureIntervalOneAt d` and
`Combinatorics.PowerDifferenceConjectureAt d`. -/
theorem powerDifferenceConjectureIntervalOneAt_iff (d : ℕ) :
    powerDifferenceConjectureIntervalOneAt d ↔ Combinatorics.PowerDifferenceConjectureAt d := by
  rw [powerDifferenceConjectureIntervalOneAt_iff_forall,
    Combinatorics.powerDifferenceConjectureAt_iff]
  refine forall₂_congr fun δ _ ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  let e := finsetGridEquiv n d
  have htr := gridPowerset_finset_transport_iff (n := n) (d := d) (δ := δ)
    (fun A B S ↦ A ≠ B ∧ A ⊆ B ∧ B \ A = setPow S d)
    (fun A B S₀ ↦ A ≠ B ∧ A ⊆ B ∧ B \ A = Fintype.piFinset fun _ : Fin d ↦ S₀)
    (fun A B S₀ ⟨hne, hsub, hdiff⟩ ↦ ⟨fun h ↦ hne (congrArg (fun X ↦ (e X).1) h),
      Finset.image_subset_image_iff (gridPointEquiv_val_injective n d) |>.mp hsub,
      e.injective <| Subtype.ext <| by rw [finsetGridEquiv_sdiff, hdiff, finsetGridEquiv_piFinset]⟩)
    (fun A B S₀ ⟨hne, hsub, hdiff⟩ ↦ ⟨fun h ↦ hne (e.injective (Subtype.ext h)),
      Finset.image_subset_image_iff (gridPointEquiv_val_injective n d) |>.mpr hsub,
      by rw [← finsetGridEquiv_sdiff, hdiff, finsetGridEquiv_piFinset]⟩)
  refine (forall₂_congr fun 𝒜' _ ↦ forall_congr' fun _ ↦ ?_).trans
    (htr.trans (forall₂_congr fun 𝒜 _ ↦ ?_))
  · exact ⟨fun ⟨A, hA, B, hB, hne, hsub, S, hSn, hdiff⟩ ↦ ⟨A, hA, B, hB, S, hSn, hne, hsub, hdiff⟩,
      fun ⟨A, hA, B, hB, S, hSn, hne, hsub, hdiff⟩ ↦ ⟨A, hA, B, hB, hne, hsub, S, hSn, hdiff⟩⟩
  · exact ⟨fun ⟨A, hA, B, hB, S₀, hne, hsub, hdiff⟩ ↦ ⟨A, hA, B, hB, hne, hsub, S₀, hdiff⟩,
      fun ⟨A, hA, B, hB, hne, hsub, S₀, hdiff⟩ ↦ ⟨A, hA, B, hB, S₀, hne, hsub, hdiff⟩⟩

/-- Symmetric-difference power-difference conjecture at degree `d` in `[1..n]` notation on
`gridPowerset`. -/
def symmPowerDifferenceConjectureIntervalOneAt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d
/-- Definitional expansion of `symmPowerDifferenceConjectureIntervalOneAt`. -/
theorem symmPowerDifferenceConjectureIntervalOneAt_def (d : ℕ) :
    symmPowerDifferenceConjectureIntervalOneAt d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d) := by rfl
/-- Logical unfolding of `symmPowerDifferenceConjectureIntervalOneAt`. -/
@[simp, grind =] theorem symmPowerDifferenceConjectureIntervalOneAt_iff_forall (d : ℕ) :
    symmPowerDifferenceConjectureIntervalOneAt d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d := by rfl

/-- Equivalence between `symmPowerDifferenceConjectureIntervalOneAt d` and
`Combinatorics.SymmPowerDifferenceConjectureAt d`. -/
theorem symmPowerDifferenceConjectureIntervalOneAt_iff (d : ℕ) :
    symmPowerDifferenceConjectureIntervalOneAt d ↔
      Combinatorics.SymmPowerDifferenceConjectureAt d := by
  rw [symmPowerDifferenceConjectureIntervalOneAt_iff_forall,
    Combinatorics.symmPowerDifferenceConjectureAt_iff]
  refine forall₂_congr fun δ _ ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  let e := finsetGridEquiv n d
  exact gridPowerset_finset_transport_iff (n := n) (d := d) (δ := δ)
    (fun A B S ↦ S.Nonempty ∧ symmDiff A B = setPow S d)
    (fun A B S₀ ↦ S₀.Nonempty ∧ symmDiff A B = Fintype.piFinset fun _ : Fin d ↦ S₀)
    (fun A B S₀ ⟨hSne, hsymm⟩ ↦ ⟨Finset.image_nonempty.mp hSne, e.injective <| Subtype.ext <| by
      rw [finsetGridEquiv_symmDiff, hsymm, finsetGridEquiv_piFinset]⟩)
    (fun A B S₀ ⟨hS₀_ne, hsymm⟩ ↦ ⟨Finset.image_nonempty.mpr hS₀_ne,
      by rw [← finsetGridEquiv_symmDiff, hsymm, finsetGridEquiv_piFinset]⟩)

/-- Ambient product space `∏_{m = 1}^d [k]^{[n]^m}` in `[1..n]` / `[1..k]` notation. -/
abbrev PolyDHJSpaceIntervalOne (k d n : ℕ) : Type :=
  ∀ m : Fin d, grid n (m.1 + 1) → intervalOne k
/-- Definitional expansion of `PolyDHJSpaceIntervalOne`. -/
theorem PolyDHJSpaceIntervalOne_def (k d n : ℕ) :
    PolyDHJSpaceIntervalOne k d n = (∀ m : Fin d, grid n (m.1 + 1) → intervalOne k) := by rfl

private def polyDHJSpaceEquiv (k d n : ℕ) :
    Combinatorics.PolyDHJSpace k d n ≃ PolyDHJSpaceIntervalOne k d n where
  toFun x m v := finOrderIsoIntervalOne k (x m ((gridPointEquiv n (m.1 + 1)).symm v))
  invFun x' m u := (finOrderIsoIntervalOne k).symm (x' m (gridPointEquiv n (m.1 + 1) u))
  left_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ funext fun _ ↦ by simp

private lemma fintype_polyDHJSpaceIntervalOne_card (k d n : ℕ) :
    Fintype.card (PolyDHJSpaceIntervalOne k d n) =
      Fintype.card (Combinatorics.PolyDHJSpace k d n) :=
  Fintype.card_congr (polyDHJSpaceEquiv k d n).symm

/-- Exact cardinality of `PolyDHJSpaceIntervalOne k d n`. -/
theorem card_polyDHJSpaceIntervalOne (k d n : ℕ) :
    Fintype.card (PolyDHJSpaceIntervalOne k d n) = ∏ m : Fin d, k ^ (n ^ (m.1 + 1)) := by
  rw [fintype_polyDHJSpaceIntervalOne_card, Combinatorics.card_polyDHJSpace]

/-- Predicate asserting that `x` lies in the polynomial-DHJ subspace determined by wildcard set
`S ⊆ [n]` and exterior assignment `y` on `[n]^m \ S^m`. -/
def IsPolyDHJSubspacePointIntervalOne {k d n : ℕ} (S : Finset ℕ)
    (y : ∀ m : Fin d, {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k)
    (x : PolyDHJSpaceIntervalOne k d n) : Prop :=
  (∀ m : Fin d, ∃ c : intervalOne k,
    ∀ v : grid n (m.1 + 1), v.1 ∈ setPow S (m.1 + 1) → x m v = c) ∧
  (∀ (m : Fin d) (v : grid n (m.1 + 1)) (hv : v.1 ∉ setPow S (m.1 + 1)), x m v = y m ⟨v, hv⟩)
/-- Definitional expansion of `IsPolyDHJSubspacePointIntervalOne`. -/
theorem isPolyDHJSubspacePointIntervalOne_def {k d n : ℕ} (S : Finset ℕ)
    (y : ∀ m : Fin d, {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k)
    (x : PolyDHJSpaceIntervalOne k d n) :
    IsPolyDHJSubspacePointIntervalOne S y x =
      ((∀ m : Fin d, ∃ c : intervalOne k,
        ∀ v : grid n (m.1 + 1), v.1 ∈ setPow S (m.1 + 1) → x m v = c) ∧
      (∀ (m : Fin d) (v : grid n (m.1 + 1)) (hv : v.1 ∉ setPow S (m.1 + 1)),
        x m v = y m ⟨v, hv⟩)) := by rfl
/-- Logical characterization of `IsPolyDHJSubspacePointIntervalOne`. -/
@[simp, grind =] theorem isPolyDHJSubspacePointIntervalOne_iff {k d n : ℕ} (S : Finset ℕ)
    (y : ∀ m : Fin d, {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k)
    (x : PolyDHJSpaceIntervalOne k d n) :
    IsPolyDHJSubspacePointIntervalOne S y x ↔
      (∀ m : Fin d, ∃ c : intervalOne k,
        ∀ v : grid n (m.1 + 1), v.1 ∈ setPow S (m.1 + 1) → x m v = c) ∧
      (∀ (m : Fin d) (v : grid n (m.1 + 1)) (hv : v.1 ∉ setPow S (m.1 + 1)),
        x m v = y m ⟨v, hv⟩) := by rfl

/-- Polynomial density Hales–Jewett conjecture at alphabet `k` and degree `d` formulated in
`[1..k]^{[1..n]^m}` notation. -/
def polyDHJConjectureIntervalOneAt (k d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 : Finset (PolyDHJSpaceIntervalOne k d n),
    δ * (Fintype.card (PolyDHJSpaceIntervalOne k d n) : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ S ⊆ intervalOne n, S.Nonempty ∧
      ∃ y : (∀ m : Fin d, {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k),
        ∀ x, IsPolyDHJSubspacePointIntervalOne S y x → x ∈ 𝒜
/-- Definitional expansion of `polyDHJConjectureIntervalOneAt`. -/
theorem polyDHJConjectureIntervalOneAt_def (k d : ℕ) :
    polyDHJConjectureIntervalOneAt k d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (PolyDHJSpaceIntervalOne k d n),
          δ * (Fintype.card (PolyDHJSpaceIntervalOne k d n) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S ⊆ intervalOne n, S.Nonempty ∧
            ∃ y : (∀ m : Fin d,
              {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k),
              ∀ x, IsPolyDHJSubspacePointIntervalOne S y x → x ∈ 𝒜) := by rfl
/-- Logical unfolding of `polyDHJConjectureIntervalOneAt`. -/
@[simp, grind =] theorem polyDHJConjectureIntervalOneAt_iff_forall (k d : ℕ) :
    polyDHJConjectureIntervalOneAt k d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (PolyDHJSpaceIntervalOne k d n),
          δ * (Fintype.card (PolyDHJSpaceIntervalOne k d n) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S ⊆ intervalOne n, S.Nonempty ∧
            ∃ y : (∀ m : Fin d,
              {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k),
              ∀ x, IsPolyDHJSubspacePointIntervalOne S y x → x ∈ 𝒜 := by rfl

private lemma polyDHJ_equiv_subspace {d n : ℕ} (S₀ : Finset (Fin n)) :
    ∀ {m : Fin d} {u : Fin (m.1 + 1) → Fin n},
      (∀ i, u i ∈ S₀) ↔
        (gridPointEquiv n (m.1 + 1) u).1 ∈ setPow (S₀.image (finToIntervalOne n)) (m.1 + 1) :=
  fun {_} {u} ↦ by
    rw [mem_setPow]
    exact (forall_congr' fun j ↦ (finToIntervalOne_injective n).mem_finset_image).symm

/-- Equivalence between `polyDHJConjectureIntervalOneAt k d` and
`Combinatorics.PolynomialDensityHalesJewettConjectureAt k d`. -/
theorem polyDHJConjectureIntervalOneAt_iff (k d : ℕ) :
    polyDHJConjectureIntervalOneAt k d ↔
      Combinatorics.PolynomialDensityHalesJewettConjectureAt k d := by
  rw [polyDHJConjectureIntervalOneAt_iff_forall,
    Combinatorics.polynomialDensityHalesJewettConjectureAt_iff]
  refine forall₂_congr fun δ _ ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  let ψ := polyDHJSpaceEquiv k d n
  constructor
  · intro h 𝒜 hdens
    let 𝒜' := 𝒜.map ψ.toEmbedding
    obtain ⟨S, hSn, hSne, y', hy'⟩ := h 𝒜'
      (by simpa only [𝒜', Finset.card_map, fintype_polyDHJSpaceIntervalOne_card] using hdens)
    obtain ⟨S₀, rfl⟩ := exists_preimage_finToIntervalOne hSn
    let y : ∀ m : Fin d, {u : Fin (m.1 + 1) → Fin n // ¬ ∀ i, u i ∈ S₀} → Fin k :=
      fun m ⟨u, hu⟩ ↦ (finOrderIsoIntervalOne k).symm
        (y' m ⟨gridPointEquiv n (m.1 + 1) u, fun hmem ↦ hu ((polyDHJ_equiv_subspace S₀).mpr hmem)⟩)
    refine ⟨S₀, Finset.image_nonempty.mp hSne, y, fun x hx ↦ ?_⟩
    rw [Combinatorics.isPolyDHJSubspacePoint_iff] at hx
    have hx' : IsPolyDHJSubspacePointIntervalOne (S₀.image (finToIntervalOne n)) y' (ψ x) := by
      rw [isPolyDHJSubspacePointIntervalOne_iff]; refine ⟨fun m ↦ ?_, fun m v hv ↦ ?_⟩
      · obtain ⟨c, hc⟩ := hx.1 m; refine ⟨finOrderIsoIntervalOne k c, fun v hv ↦ ?_⟩
        have hv_pre : ∀ i, ((gridPointEquiv n (m.1 + 1)).symm v) i ∈ S₀ := by
          rw [polyDHJ_equiv_subspace S₀]; simpa using hv
        change finOrderIsoIntervalOne k (x m ((gridPointEquiv n (m.1 + 1)).symm v)) = _
        rw [hc _ hv_pre]
      · have hv_not : ¬ ∀ i, ((gridPointEquiv n (m.1 + 1)).symm v) i ∈ S₀ := fun hmem ↦ by
          apply hv; have hmem' := (polyDHJ_equiv_subspace S₀).mp hmem; simpa using hmem'
        change finOrderIsoIntervalOne k (x m ((gridPointEquiv n (m.1 + 1)).symm v)) = y' m ⟨v, hv⟩
        rw [hx.2 m _ hv_not]; dsimp [y]; rw [(finOrderIsoIntervalOne k).apply_symm_apply]
        congr 2; ext1; simp
    exact Finset.mem_map.mp (hy' (ψ x) hx') |>.elim fun z ⟨hz, hzx⟩ ↦ ψ.injective hzx ▸ hz
  · intro h 𝒜' hdens'
    let 𝒜 := 𝒜'.map ψ.symm.toEmbedding
    obtain ⟨S₀, hS₀_ne, y, hy⟩ := h 𝒜
      (by simpa only [𝒜, Finset.card_map, fintype_polyDHJSpaceIntervalOne_card] using hdens')
    let S := S₀.image (finToIntervalOne n)
    let y' : ∀ m : Fin d, {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne k :=
      fun m ⟨v, hv⟩ ↦ finOrderIsoIntervalOne k
        (y m ⟨(gridPointEquiv n (m.1 + 1)).symm v, fun hmem ↦ by
          apply hv; have hmem' := (polyDHJ_equiv_subspace S₀).mp hmem
          rw [congrArg Subtype.val ((gridPointEquiv n (m.1 + 1)).apply_symm_apply v)] at hmem'
          exact hmem'⟩)
    refine ⟨S, image_finToIntervalOne_subset n S₀, Finset.image_nonempty.mpr hS₀_ne, y',
      fun x' hx' ↦ ?_⟩
    rw [isPolyDHJSubspacePointIntervalOne_iff] at hx'
    have hx : Combinatorics.IsPolyDHJSubspacePoint S₀ y (ψ.symm x') := by
      rw [Combinatorics.isPolyDHJSubspacePoint_iff]; refine ⟨fun m ↦ ?_, fun m u hu ↦ ?_⟩
      · obtain ⟨c, hc⟩ := hx'.1 m; refine ⟨(finOrderIsoIntervalOne k).symm c, fun u hu ↦ ?_⟩
        change (finOrderIsoIntervalOne k).symm (x' m (gridPointEquiv n (m.1 + 1) u)) = _
        rw [hc _ ((polyDHJ_equiv_subspace S₀).mp hu)]
      · have hu_not : (gridPointEquiv n (m.1 + 1) u).1 ∉ setPow S (m.1 + 1) :=
          fun hmem ↦ hu ((polyDHJ_equiv_subspace S₀).mpr hmem)
        change (finOrderIsoIntervalOne k).symm (x' m (gridPointEquiv n (m.1 + 1) u)) = y m ⟨u, hu⟩
        rw [hx'.2 m _ hu_not]; dsimp [y']; rw [(finOrderIsoIntervalOne k).symm_apply_apply]
        congr 2; ext1; simp
    exact Finset.mem_map.mp (hy (ψ.symm x') hx) |>.elim fun z ⟨hz, hzx⟩ ↦
      ψ.symm.injective hzx ▸ hz

/-- Unconditional degree-`1` case of `powerDifferenceConjectureIntervalOneAt`. -/
theorem powerDifferenceConjectureIntervalOneAt_one : powerDifferenceConjectureIntervalOneAt 1 :=
  (powerDifferenceConjectureIntervalOneAt_iff 1).mpr Combinatorics.powerDifferenceConjectureAt_one

/-- Unconditional degree-`1` case of `symmPowerDifferenceConjectureIntervalOneAt`. -/
theorem symmPowerDifferenceConjectureIntervalOneAt_one :
    symmPowerDifferenceConjectureIntervalOneAt 1 :=
  (symmPowerDifferenceConjectureIntervalOneAt_iff 1).mpr
    Combinatorics.symmPowerDifferenceConjectureAt_one

/-- Unconditional `k = 1` case of `polyDHJConjectureIntervalOneAt`. -/
theorem polyDHJConjectureIntervalOneAt_one_left (d : ℕ) : polyDHJConjectureIntervalOneAt 1 d :=
  (polyDHJConjectureIntervalOneAt_iff 1 d).mpr
    (Combinatorics.polynomialDensityHalesJewettConjectureAt_one_left d)

/-- Unconditional `k = 2, d = 1` case of `polyDHJConjectureIntervalOneAt`. -/
theorem polyDHJConjectureIntervalOneAt_two_one : polyDHJConjectureIntervalOneAt 2 1 :=
  (polyDHJConjectureIntervalOneAt_iff 2 1).mpr
    Combinatorics.polynomialDensityHalesJewettConjectureAt_two_one

/-- Sharpness at `d = 0` for `powerDifferenceConjectureIntervalOneAt`. -/
theorem not_powerDifferenceConjectureIntervalOneAt_zero :
    ¬ powerDifferenceConjectureIntervalOneAt 0 := by
  rw [powerDifferenceConjectureIntervalOneAt_iff]
  exact Combinatorics.not_powerDifferenceConjectureAt_zero

/-- Sharpness at `d = 0` for `symmPowerDifferenceConjectureIntervalOneAt`. -/
theorem not_symmPowerDifferenceConjectureIntervalOneAt_zero :
    ¬ symmPowerDifferenceConjectureIntervalOneAt 0 := by
  rw [symmPowerDifferenceConjectureIntervalOneAt_iff]
  exact Combinatorics.not_symmPowerDifferenceConjectureAt_zero

/-- **Interval-tightening refutation for the symmetric power-difference conjecture**: for every
`d ≥ 2`, at density `δ = 1 / 2`, requiring `S` to lie in `intervalUnionFamily n (d / 2)` fails
for arbitrarily large `n`. -/
theorem not_symmPowerDifference_intervalUnion_at_half {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
      (1 / 2 : ℝ) * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ∈ intervalUnionFamily n (d / 2), symmDiff A B = setPow S d := by
  rintro ⟨N, hN⟩; let n : ℕ := max N d
  obtain ⟨𝒜, hsub, _, h2mul, _, havoid⟩ :=
    exists_code_no_intervalUnion_pow_symmDiff_full hd (le_max_right N d)
  have hle : (1 / 2 : ℝ) * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) := by
    have hcast : (2 : ℝ) * (𝒜.card : ℝ) = ((gridPowerset n d).card : ℝ) := by exact_mod_cast h2mul
    linarith
  obtain ⟨A, hA, B, hB, S, hS, hsymm⟩ := hN n (le_max_left N d) 𝒜 hsub hle
  obtain ⟨hSn, hSne, hSint⟩ := mem_intervalUnionFamily.mp hS
  exact havoid A hA B hB S hSn hSne hSint hsymm

/-- **Interval-tightening refutation for the power-difference conjecture**: for every `d ≥ 2`, at
density `δ = 1 / 2`, requiring `S` to lie in `intervalUnionFamily n (d / 2)` fails for
arbitrarily large `n`. -/
theorem not_powerDifference_intervalUnion_at_half {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
      (1 / 2 : ℝ) * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧ ∃ S ∈ intervalUnionFamily n (d / 2),
        B \ A = setPow S d := by
  rintro ⟨N, hN⟩
  refine not_symmPowerDifference_intervalUnion_at_half hd ⟨N, fun n hn 𝒜 hsub hdens ↦ ?_⟩
  obtain ⟨A, hA, B, hB, _, hAB, S, hS, hdiff⟩ := hN n hn 𝒜 hsub hdens
  exact ⟨A, hA, B, hB, S, hS, (symmDiff_of_le hAB).trans hdiff⟩

private lemma card_filter_prod_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (Q : β → Prop) [DecidablePred Q]
    [DecidablePred fun x : α ↦ Q (e x).1] :
    (Finset.univ.filter fun x : α ↦ Q (e x).1).card =
      (Finset.univ.filter Q).card * Fintype.card γ := by
  classical
  rw [← Finset.card_univ (α := γ), ← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ e x)
    (fun _ hx ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective h) fun p hp ↦ ?_
  obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
  exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa using (Finset.mem_filter.mp hp1).2⟩, e.apply_symm_apply p⟩

/-- **Interval-tightening refutation for `k = 2` polynomial density Hales–Jewett**: for every
`d ≥ 2`, at density `δ = 1 / 2`, requiring the wildcard set `S` to be a union of at most `d / 2`
intervals fails for arbitrarily large `n`. -/
theorem not_polyDHJ_two_intervalUnion_at_half {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒜 : Finset (PolyDHJSpaceIntervalOne 2 d n),
        (1 / 2 : ℝ) * (Fintype.card (PolyDHJSpaceIntervalOne 2 d n) : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ S ∈ intervalUnionFamily n (d / 2),
          ∃ y : (∀ m : Fin d,
            {v : grid n (m.1 + 1) // v.1 ∉ setPow S (m.1 + 1)} → intervalOne 2),
            ∀ x, IsPolyDHJSubspacePointIntervalOne S y x → x ∈ 𝒜 := by
  classical
  rintro ⟨N, hN⟩
  refine not_powerDifference_intervalUnion_at_half hd ⟨N, fun n hn 𝒜' h𝒜'_sub hdens' ↦ ?_⟩
  have hd1 : 1 ≤ d := by omega
  let mLast : Fin d := ⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩
  let σ : Fin (mLast.1 + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd1)
  let c1 : intervalOne 2 := ⟨1, mem_intervalOne.mpr ⟨le_rfl, by omega⟩⟩
  let c2 : intervalOne 2 := ⟨2, mem_intervalOne.mpr ⟨by omega, le_rfl⟩⟩
  have hc12 : c1 ≠ c2 := fun h ↦ by have := congrArg Subtype.val h; dsimp [c1, c2] at this; omega
  let toSet : (grid n (mLast.1 + 1) → intervalOne 2) → Finset (Fin d → ℕ) := fun f ↦
    (grid n d).filter fun u ↦ ∃ hu : u ∘ σ ∈ grid n (mLast.1 + 1), f ⟨u ∘ σ, hu⟩ = c2
  let ofSet : Finset (Fin d → ℕ) → (grid n (mLast.1 + 1) → intervalOne 2) :=
    fun A v ↦ if v.1 ∘ σ.symm ∈ A then c2 else c1
  have hof_mem : ∀ {A : Finset (Fin d → ℕ)}, A ⊆ grid n d → toSet (ofSet A) = A := by
    intro A hA; ext u; simp only [toSet, ofSet, Finset.mem_filter]
    have hcomp : (u ∘ σ) ∘ σ.symm = u := funext fun j ↦ by simp
    refine ⟨fun ⟨_, _, hif⟩ ↦ ?_, fun huA ↦ ?_⟩
    · split_ifs at hif with hmem
      · rwa [hcomp] at hmem
      · exact absurd hif hc12
    · exact ⟨hA huA, mem_grid.mpr fun i ↦ mem_grid.mp (hA huA) (σ i), by simp [hcomp, huA]⟩
  have hto_of : ∀ (f : grid n (mLast.1 + 1) → intervalOne 2), ofSet (toSet f) = f := by
    intro f; ext v; dsimp [ofSet]
    have hcomp : (v.1 ∘ σ.symm) ∘ σ = v.1 := funext fun i ↦ by simp
    by_cases hfc : f v = c2
    · have hmem : v.1 ∘ σ.symm ∈ toSet f := Finset.mem_filter.mpr
        ⟨mem_grid.mpr fun j ↦ mem_grid.mp v.2 (σ.symm j), hcomp ▸ v.2,
          by rwa [show (⟨(v.1 ∘ σ.symm) ∘ σ, hcomp ▸ v.2⟩ : grid n (mLast.1 + 1)) = v from
            Subtype.ext hcomp]⟩
      simp only [hmem, ↓reduceIte, hfc]
    · have hnot : v.1 ∘ σ.symm ∉ toSet f := by
        rw [Finset.mem_filter]; rintro ⟨_, hu, hval⟩
        exact hfc ((Subtype.ext hcomp :
          (⟨(v.1 ∘ σ.symm) ∘ σ, hu⟩ : grid n (mLast.1 + 1)) = v) ▸ hval)
      have hv_val := mem_intervalOne.mp (f v).2
      have h12 : (f v).1 = 1 ∨ (f v).1 = 2 := by omega
      rcases h12 with hv1 | hv2
      · simp only [hnot, ↓reduceIte]; exact hv1.symm
      · have hfeq : f v = c2 := Subtype.ext hv2
        exact absurd hfeq hfc
  let eLast : (grid n (mLast.1 + 1) → intervalOne 2) ≃ gridPowerset n d :=
    { toFun := fun f ↦ ⟨toSet f, mem_gridPowerset.mpr (Finset.filter_subset _ _)⟩
      invFun := fun A ↦ ofSet A.1, left_inv := hto_of,
      right_inv := fun A ↦ Subtype.ext (hof_mem (mem_gridPowerset.mp A.2)) }
  let Rest := ∀ m : {m : Fin d // m ≠ mLast}, grid n (m.1.1 + 1) → intervalOne 2
  let Ψ : PolyDHJSpaceIntervalOne 2 d n ≃ gridPowerset n d × Rest :=
    (Equiv.piSplitAt mLast (fun m : Fin d ↦ grid n (m.1 + 1) → intervalOne 2)).trans
      (Equiv.prodCongr eLast (Equiv.refl Rest))
  let Q : gridPowerset n d → Prop := fun B ↦ B.1 ∈ 𝒜'
  let 𝒜 : Finset (PolyDHJSpaceIntervalOne 2 d n) := Finset.univ.filter fun x ↦ Q (Ψ x).1
  have hQ_card : (Finset.univ.filter Q).card = 𝒜'.card :=
    Finset.card_bij (fun B _ ↦ B.1) (fun _ hB ↦ (Finset.mem_filter.mp hB).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun B' hB' ↦
        ⟨⟨B', h𝒜'_sub hB'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩, rfl⟩
  have h𝒜_card : 𝒜.card = 𝒜'.card * Fintype.card Rest := by
    rw [← hQ_card]; exact card_filter_prod_fst Ψ Q
  have hcard_all : Fintype.card (PolyDHJSpaceIntervalOne 2 d n) =
      (gridPowerset n d).card * Fintype.card Rest := by
    rw [Fintype.card_congr Ψ, Fintype.card_prod, Fintype.card_coe]
  have hRest_ne : Nonempty Rest := ⟨fun _ _ ↦ c1⟩
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdens : (1 / 2 : ℝ) * (Fintype.card (PolyDHJSpaceIntervalOne 2 d n) : ℝ) ≤
      (𝒜.card : ℝ) := by
    rw [hcard_all, h𝒜_card]; push_cast; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdens' hRest_pos.le
  obtain ⟨S, hS, y, hy⟩ := hN n hn 𝒜 hdens
  obtain ⟨hSn, hSne, _⟩ := mem_intervalUnionFamily.mp hS
  let mkPt (c : intervalOne 2) : PolyDHJSpaceIntervalOne 2 d n :=
    fun m v ↦ if hv : v.1 ∈ setPow S (m.1 + 1) then c else y m ⟨v, hv⟩
  have hmk_sub : ∀ c, IsPolyDHJSubspacePointIntervalOne S y (mkPt c) := fun c ↦ by
    rw [isPolyDHJSubspacePointIntervalOne_iff]
    exact ⟨fun m ↦ ⟨c, fun v hv ↦ by simp only [mkPt]; split_ifs; rfl⟩,
      fun m v hv ↦ by simp only [mkPt]; split_ifs; rfl⟩
  let A := toSet (mkPt c1 mLast); let B := toSet (mkPt c2 mLast)
  have hA : A ∈ 𝒜' := (Finset.mem_filter.mp (hy (mkPt c1) (hmk_sub c1))).2
  have hB : B ∈ 𝒜' := (Finset.mem_filter.mp (hy (mkPt c2) (hmk_sub c2))).2
  have hsub : A ⊆ B := fun u hu ↦ by
    obtain ⟨hug, hu_grid, heq1⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hug, hu_grid, ?_⟩
    dsimp [mkPt] at heq1 ⊢; split_ifs at heq1 ⊢ <;> [rfl; exact heq1]
  have hdiff : B \ A = setPow S d := by
    ext u; simp only [B, A, toSet, Finset.mem_sdiff, Finset.mem_filter]; constructor
    · rintro ⟨⟨hug, hu_grid, heq2⟩, hnotA⟩
      dsimp [mkPt] at heq2; split_ifs at heq2 with hpow
      · rw [mem_setPow] at hpow ⊢; intro j
        have := hpow (σ.symm j); simpa [Function.comp_apply] using this
      · exfalso; exact hnotA ⟨hug, hu_grid, by dsimp [mkPt]; split_ifs; exact heq2⟩
    · intro huS
      have hug : u ∈ grid n d := setPow_subset_grid hSn huS
      have hu_grid : u ∘ σ ∈ grid n (mLast.1 + 1) := mem_grid.mpr fun i ↦ mem_grid.mp hug (σ i)
      have hpow : u ∘ σ ∈ setPow S (mLast.1 + 1) := mem_setPow.mpr fun i ↦ mem_setPow.mp huS (σ i)
      refine ⟨⟨hug, hu_grid, by dsimp [mkPt]; split_ifs; rfl⟩, ?_⟩
      rintro ⟨_, _, heq1⟩; dsimp [mkPt] at heq1; split_ifs at heq1; exact hc12 heq1
  have hne : A ≠ B := fun heq ↦ by
    obtain ⟨s₀, hs₀⟩ := hSne
    have hmem : (fun _ : Fin d ↦ s₀) ∈ B \ A := hdiff ▸ mem_setPow.mpr fun _ ↦ hs₀
    rw [heq, Finset.sdiff_self] at hmem; simp at hmem
  exact ⟨A, hA, B, hB, hne, hsub, S, hS, hdiff⟩

/-! ### 2. Odd `(2^(d+1) - 1)`-Cycle Obstruction Above Threshold `k > ⌊d / 2⌋` -/

private def nonEmptySubsetsNext (d : ℕ) : Finset (Finset ℕ) :=
  (intervalOne (d + 1)).powerset.filter Finset.Nonempty

private lemma card_nonEmptySubsetsNext (d : ℕ) :
    (nonEmptySubsetsNext d).card = 2 ^ (d + 1) - 1 := by
  have heq : nonEmptySubsetsNext d = (intervalOne (d + 1)).powerset.erase ∅ := by
    ext S; simp only [nonEmptySubsetsNext, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
      Finset.nonempty_iff_ne_empty]; tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    Finset.card_powerset, card_intervalOne]

private lemma sum_nonEmptySubsetsNext_zmod_two {d : ℕ} (hd : 1 ≤ d) :
    ∑ S ∈ nonEmptySubsetsNext d, setIndicator (ZMod 2) (setPow S d) = 0 := by
  have h0 := sum_neg_one_pow_card_setIndicator_setPow_eq_zero (ZMod 2) hd
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  rw [← h0]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hneg1, one_pow, one_smul]

private lemma const_of_sum_zmod_two_eq_zero {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (c : nonEmptySubsetsNext d → ZMod 2)
    (hc : ∑ S : nonEmptySubsetsNext d, c S • setIndicator (ZMod 2) (setPow S.1 d) = 0) :
    ∀ S₁ S₂ : nonEmptySubsetsNext d, c S₁ = c S₂ := by
  classical
  let top : nonEmptySubsetsNext d := ⟨intervalOne (d + 1),
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, intervalOne_nonempty (by omega)⟩⟩
  have htop_sum : ∑ S : nonEmptySubsetsNext d, setIndicator (ZMod 2) (setPow S.1 d) = 0 := by
    have hbij : ∑ S : nonEmptySubsetsNext d, setIndicator (ZMod 2) (setPow S.1 d) =
        ∑ S ∈ nonEmptySubsetsNext d, setIndicator (ZMod 2) (setPow S d) :=
      Finset.sum_bij (fun S _ ↦ S.1) (fun S _ ↦ S.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, hS⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbij, sum_nonEmptySubsetsNext_zmod_two hd]
  let c0 := c top
  have hdiff : ∑ S : nonEmptySubsetsNext d,
      (c S - c0) • setIndicator (ZMod 2) (setPow S.1 d) = 0 := by
    have hsmul : ∑ S : nonEmptySubsetsNext d, c0 • setIndicator (ZMod 2) (setPow S.1 d) = 0 := by
      rw [← Finset.smul_sum, htop_sum, smul_zero]
    simp only [sub_smul, Finset.sum_sub_distrib, hc, hsmul, sub_zero]
  have hzero : ∀ S : nonEmptySubsetsNext d, c S - c0 = 0 := by
    by_contra hnot; push Not at hnot
    let Bad : Finset (nonEmptySubsetsNext d) := Finset.univ.filter fun S ↦ c S - c0 ≠ 0
    obtain ⟨S₀, hS₀⟩ := hnot
    obtain ⟨S, hS_bad, hmax⟩ := Finset.exists_max_image Bad (fun T ↦ T.1.card)
      ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
    have hSc : c S - c0 ≠ 0 := (Finset.mem_filter.mp hS_bad).2
    have hSne_top : S ≠ top := fun heq ↦ hSc (by rw [heq]; exact sub_self c0)
    obtain ⟨hS_sub, hS_ne⟩ := by simpa [nonEmptySubsetsNext] using S.2
    have hS_ssub : S.1 ⊂ intervalOne (d + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun heq ↦ hSne_top (Subtype.ext heq)⟩
    have hS_card_le : S.1.card ≤ d := by
      have := Finset.card_lt_card hS_ssub; rw [card_intervalOne] at this; omega
    obtain ⟨x, hx⟩ := (valueSet_nonempty_iff hd).mpr
      ⟨hS_sub.trans (intervalOne_mono hdn), Finset.card_pos.mpr hS_ne, hS_card_le⟩
    have hcoord : coordValues x = S.1 := (mem_valueSet.mp hx).2
    have heval := congr_fun hdiff x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Fintype.sum_eq_single S] at heval
    · have hxS : x ∈ setPow S.1 d := coordValues_subset_iff_mem_setPow.mp (by rw [hcoord])
      rw [setIndicator_of_mem (ZMod 2) hxS, mul_one] at heval; exact hSc heval
    · intro T hTS
      by_cases hTc : c T - c0 = 0
      · rw [hTc, zero_mul]
      · have hT_not : x ∉ setPow T.1 d := fun hxT ↦ by
          have hST : S.1 ⊆ T.1 := by
            rw [← hcoord]; exact coordValues_subset_iff_mem_setPow.mpr hxT
          exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hST
            (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc⟩))).symm)
        rw [setIndicator_of_notMem (ZMod 2) hT_not, mul_zero]
  intro S₁ S₂; exact (sub_eq_zero.mp (hzero S₁)).trans (sub_eq_zero.mp (hzero S₂)).symm

private lemma sum_setIndicator_setPow_ne_zero_of_ssubset {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d + 1 ≤ n) {ℳ : Finset (Finset ℕ)} (hM_sub : ℳ ⊆ nonEmptySubsetsNext d)
    (hM_ne : ℳ.Nonempty) (hM_strict : ℳ ≠ nonEmptySubsetsNext d) :
    ∑ S ∈ ℳ, setIndicator (ZMod 2) (setPow S d) ≠ 0 := by
  classical
  intro hsum0
  let c : nonEmptySubsetsNext d → ZMod 2 := fun S ↦ if S.1 ∈ ℳ then 1 else 0
  have hc_sum : ∑ S : nonEmptySubsetsNext d,
      c S • setIndicator (ZMod 2) (setPow S.1 d) = 0 := by
    let ℳ' : Finset (nonEmptySubsetsNext d) := Finset.univ.filter fun S ↦ S.1 ∈ ℳ
    have hbij : ∑ S ∈ ℳ', c S • setIndicator (ZMod 2) (setPow S.1 d) =
        ∑ S ∈ ℳ, setIndicator (ZMod 2) (setPow S d) :=
      Finset.sum_bij (fun S _ ↦ S.1) (fun _ hS ↦ (Finset.mem_filter.mp hS).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, hM_sub hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)
        (fun S hS ↦ by simp [c, (Finset.mem_filter.mp hS).2])
    rw [← Finset.sum_subset (Finset.subset_univ ℳ'), hbij, hsum0]
    intro S _ hnot
    simp [c, show S.1 ∉ ℳ from fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
  have hconst := const_of_sum_zmod_two_eq_zero hd hdn c hc_sum
  obtain ⟨S₁, hS₁⟩ := hM_ne
  have hdiff_ne : (nonEmptySubsetsNext d \ ℳ).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hM_strict (Finset.Subset.antisymm hM_sub hemp)
  obtain ⟨S₂, hS₂⟩ := hdiff_ne
  have h12 := hconst ⟨S₁, hM_sub hS₁⟩ ⟨S₂, (Finset.mem_sdiff.mp hS₂).1⟩
  have hS₂_not : S₂ ∉ ℳ := (Finset.mem_sdiff.mp hS₂).2
  simp only [c, hS₁, hS₂_not, ↓reduceIte] at h12; exact one_ne_zero h12

private def partialSymmDiff (L : List (Finset ℕ)) (d : ℕ) : ℕ → Finset (Fin d → ℕ)
  | 0 => ∅
  | r + 1 =>
    if _ : r < L.length then symmDiff (partialSymmDiff L d r) (setPow L[r] d)
    else partialSymmDiff L d r

private lemma partialSymmDiff_subset_grid {L : List (Finset ℕ)} {d n : ℕ}
    (hL : ∀ S ∈ L, S ⊆ intervalOne n) (r : ℕ) : partialSymmDiff L d r ⊆ grid n d := by
  induction r with
  | zero => exact Finset.empty_subset _
  | succ r ih =>
    by_cases hr : r < L.length
    · simp only [partialSymmDiff, hr, ↓reduceDIte]
      exact Finset.symmDiff_subset_union.trans
        (Finset.union_subset ih (setPow_subset_grid (hL L[r] (List.getElem_mem hr))))
    · simp only [partialSymmDiff, hr, ↓reduceDIte]; exact ih

private def listPrefixFinset {α : Type*} [DecidableEq α] (L : List α) (r : ℕ) : Finset α :=
  (L.take r).toFinset

private lemma listPrefixFinset_succ {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {r : ℕ} (hr : r < L.length) :
    listPrefixFinset L (r + 1) = insert L[r] (listPrefixFinset L r) ∧
      L[r] ∉ listPrefixFinset L r := by
  have htake : L.take (r + 1) = L.take r ++ [L[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr]; rfl
  refine ⟨?_, ?_⟩
  · ext x; simp only [listPrefixFinset, List.mem_toFinset, htake, List.mem_append,
      List.mem_singleton, Finset.mem_insert]; tauto
  · simp only [listPrefixFinset, List.mem_toFinset]
    intro hmem; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take_of_le hr.le] at hi; rw [List.getElem_take] at heq
    have hir : (⟨i, hi.trans hr⟩ : Fin L.length).val = (⟨r, hr⟩ : Fin L.length).val :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL) heq)
    dsimp at hir; omega

private lemma card_listPrefixFinset {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {r : ℕ} (hr : r ≤ L.length) : (listPrefixFinset L r).card = r := by
  induction r with
  | zero => simp [listPrefixFinset]
  | succ r ih =>
    have hr' : r < L.length := by omega
    obtain ⟨hins, hnot⟩ := listPrefixFinset_succ hL hr'
    rw [hins, Finset.card_insert_of_notMem hnot, ih hr'.le]

private lemma setIndicator_partialSymmDiff_zmod_two {L : List (Finset ℕ)} (hL : L.Nodup)
    (d : ℕ) {r : ℕ} (hr : r ≤ L.length) :
    setIndicator (ZMod 2) (partialSymmDiff L d r) =
      ∑ S ∈ listPrefixFinset L r, setIndicator (ZMod 2) (setPow S d) := by
  induction r with
  | zero => simp [partialSymmDiff, listPrefixFinset]
  | succ r ih =>
    have hrlt : r < L.length := by omega
    obtain ⟨hins, hnot⟩ := listPrefixFinset_succ hL hrlt
    simp only [partialSymmDiff, hrlt, ↓reduceDIte]
    rw [setIndicator_symmDiff_zmod_two, ih hrlt.le, hins, Finset.sum_insert hnot, add_comm]

private lemma isCycle_of_odd_length_of_nodup_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa using hnodup)
    rw [SimpleGraph.Walk.cons_isCycle_iff]; refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (SimpleGraph.Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h; exact h.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (SimpleGraph.Walk.cons h₃ q'').support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges (SimpleGraph.Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h; exact h.1 hx_in

private def walkSuffix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) :
    ∀ (r : ℕ) (_ : r ≤ m), G.Walk (v (m - r)) (v m)
  | 0, _ => SimpleGraph.Walk.nil
  | r + 1, hr =>
    have hstep : G.Adj (v (m - (r + 1))) (v (m - r)) :=
      (show m - (r + 1) + 1 = m - r by omega) ▸ hadj (m - (r + 1)) (by omega)
    SimpleGraph.Walk.cons hstep (walkSuffix G m v hadj r (by omega))

private lemma length_and_support_walkSuffix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (r : ℕ) (hr : r ≤ m) :
    (walkSuffix G m v hadj r hr).length = r ∧
    (walkSuffix G m v hadj r hr).support = (List.range (r + 1)).map fun j ↦ v (m - r + j) := by
  induction r with
  | zero => simp [walkSuffix]
  | succ r ih =>
    obtain ⟨ih_len, ih_supp⟩ := ih (by omega)
    refine ⟨by simp [walkSuffix, ih_len], ?_⟩
    rw [walkSuffix, SimpleGraph.Walk.support_cons, ih_supp]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.cons_eq_cons.mpr ⟨rfl, List.map_congr_left fun j _ ↦ ?_⟩; congr 1; omega

/-- **Section 3 odd-cycle obstruction above threshold**: whenever `1 ≤ d`, `d + 1 ≤ n`, and
`d / 2 < k`, the symmetric-difference graph
`symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)` contains a simple cycle
(`SimpleGraph.Walk.IsCycle`) of exact odd length `2 ^ (d + 1) - 1`. -/
theorem exists_odd_isCycle_two_pow_succ_sub_one {k d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hk : d / 2 < k) :
    ∃ (A : (grid n d).powerset)
      (w : (symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)).Walk A A),
      w.IsCycle ∧ w.length = 2 ^ (d + 1) - 1 ∧ Odd w.length := by
  classical
  let 𝒲 := nonEmptySubsetsNext d; let L := 𝒲.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList 𝒲
  have hL_len : L.length = 2 ^ (d + 1) - 1 := by
    rw [Finset.length_toList, card_nonEmptySubsetsNext]
  have hL_mem_𝒲 : ∀ S ∈ L, S ∈ 𝒲 := fun S hS ↦ Finset.mem_toList.mp hS
  have h𝒲_sub : 𝒲 ⊆ intervalUnionFamily n k := fun S hS ↦ by
    obtain ⟨hS_sub, hS_ne⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hS_sub
    exact mem_intervalUnionFamily_iff_consecutiveIntervalCount.mpr
      ⟨hS_sub.trans (intervalOne_mono hdn), hS_ne,
        (consecutiveIntervalCount_le_div_two_add_one hS_sub).trans hk⟩
  have hL_sub_grid : ∀ S ∈ L, S ⊆ intervalOne n := fun S hS ↦
    (mem_intervalUnionFamily.mp (h𝒲_sub (hL_mem_𝒲 S hS))).1
  have hL_toFinset : L.toFinset = 𝒲 := by ext S; simp [L]
  let v : ℕ → (grid n d).powerset := fun r ↦
    ⟨partialSymmDiff L d r, Finset.mem_powerset.mpr (partialSymmDiff_subset_grid hL_sub_grid r)⟩
  let G := symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)
  have hv_end : v L.length = v 0 := by
    apply Subtype.ext; change partialSymmDiff L d L.length = partialSymmDiff L d 0
    apply setIndicator_injective (ZMod 2)
    rw [partialSymmDiff, setIndicator_empty,
      setIndicator_partialSymmDiff_zmod_two hL_nodup d le_rfl]
    have hpref : listPrefixFinset L L.length = 𝒲 := by simp [listPrefixFinset, hL_toFinset]
    rw [hpref]; exact sum_nonEmptySubsetsNext_zmod_two hd
  have hv_ne : ∀ i j : ℕ, i < j → j < L.length → v i ≠ v j := by
    intro i j hij hjl heq
    let ℳ := listPrefixFinset L j \ listPrefixFinset L i
    have hM_sub : ℳ ⊆ 𝒲 := Finset.sdiff_subset.trans fun _ hx ↦ by
      simp only [listPrefixFinset, List.mem_toFinset] at hx ⊢
      exact hL_toFinset ▸ List.mem_toFinset.mpr (List.mem_of_mem_take hx)
    have hsub_ij : listPrefixFinset L i ⊆ listPrefixFinset L j := fun _ hx ↦ by
      simp only [listPrefixFinset, List.mem_toFinset] at hx ⊢
      exact (List.take_prefix_take_left hij.le).subset hx
    have hM_card : ℳ.card = j - i := by
      rw [Finset.card_sdiff_of_subset hsub_ij, card_listPrefixFinset hL_nodup (by omega),
        card_listPrefixFinset hL_nodup (by omega)]
    have hM_strict : ℳ ≠ 𝒲 := fun h ↦ by
      have hc := congrArg Finset.card h; rw [hM_card, card_nonEmptySubsetsNext] at hc; omega
    have hsum0 : ∑ S ∈ ℳ, setIndicator (ZMod 2) (setPow S d) = 0 := by
      have hadd := Finset.sum_sdiff (f := fun S ↦ setIndicator (ZMod 2) (setPow S d)) hsub_ij
      change ∑ S ∈ ℳ, setIndicator (ZMod 2) (setPow S d) +
          ∑ S ∈ listPrefixFinset L i, setIndicator (ZMod 2) (setPow S d) =
          ∑ S ∈ listPrefixFinset L j, setIndicator (ZMod 2) (setPow S d) at hadd
      have hveq : partialSymmDiff L d i = partialSymmDiff L d j := congrArg Subtype.val heq
      rw [← setIndicator_partialSymmDiff_zmod_two hL_nodup d (by omega),
        ← setIndicator_partialSymmDiff_zmod_two hL_nodup d (by omega), hveq] at hadd
      have h2 := congrArg (fun f ↦ f + setIndicator (ZMod 2) (partialSymmDiff L d j)) hadd
      have hz : ∀ f : (Fin d → ℕ) → ZMod 2, f + f = 0 := fun f ↦ by
        ext y; simp only [Pi.add_apply, Pi.zero_apply]
        exact (by decide : ∀ a : ZMod 2, a + a = 0) (f y)
      rw [add_assoc, hz, add_zero] at h2
      exact h2
    exact sum_setIndicator_setPow_ne_zero_of_ssubset hd hdn hM_sub
      (Finset.card_pos.mp (by omega)) hM_strict hsum0
  have hadj : ∀ i < L.length, G.Adj (v i) (v (i + 1)) := fun i hi ↦ by
    rw [symmDiffGraph_adj]
    have hS_𝒲 : L[i] ∈ 𝒲 := hL_mem_𝒲 L[i] (List.getElem_mem hi)
    have hsymm : symmDiff (v i).1 (v (i + 1)).1 = setPow L[i] d := by
      change symmDiff (partialSymmDiff L d i) (partialSymmDiff L d (i + 1)) = setPow L[i] d
      simp only [partialSymmDiff, hi, ↓reduceDIte, symmDiff_symmDiff_cancel_left]
    refine ⟨fun heq ↦ ?_, hsymm ▸ mem_intervalUnionPowFamily.mpr ⟨L[i], h𝒲_sub hS_𝒲, rfl⟩⟩
    have h1 : symmDiff (v i).1 (v (i + 1)).1 = ∅ := by rw [heq, symmDiff_self, Finset.bot_eq_empty]
    rw [hsymm] at h1
    exact ((Finset.mem_filter.mp hS_𝒲).2).ne_empty ((setPow_eq_empty_iff hd).mp h1)
  let w₀ : G.Walk (v (L.length - L.length)) (v L.length) :=
    walkSuffix G L.length v hadj L.length le_rfl
  let w : G.Walk (v 0) (v 0) := w₀.copy (congrArg v (Nat.sub_self L.length)) hv_end
  obtain ⟨hw_len, hw_supp⟩ := length_and_support_walkSuffix G L.length v hadj L.length le_rfl
  have hlen_w : w.length = 2 ^ (d + 1) - 1 := by
    rw [SimpleGraph.Walk.length_copy, hw_len, hL_len]
  have hodd : Odd w.length := by
    rw [hlen_w]; have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    refine ⟨2 ^ d - 1, ?_⟩; rw [pow_succ]; omega
  have hnodup_tail : w.support.tail.Nodup := by
    rw [SimpleGraph.Walk.support_copy, hw_supp, List.range_succ_eq_map,
      List.map_cons, List.tail_cons, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    change v (L.length - L.length + (a + 1)) = v (L.length - L.length + (b + 1)) at hab
    simp only [Nat.sub_self, zero_add] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      rcases lt_or_eq_of_le (show b + 1 ≤ L.length from hb) with hb_lt | hb_eq
      · exact hv_ne (a + 1) (b + 1) (by omega) hb_lt hab
      · rw [hb_eq, hv_end] at hab; exact hv_ne 0 (a + 1) (by omega) (by omega) hab.symm
    · rfl
    · exfalso
      rcases lt_or_eq_of_le (show a + 1 ≤ L.length from ha) with ha_lt | ha_eq
      · exact hv_ne (b + 1) (a + 1) (by omega) ha_lt hab.symm
      · rw [ha_eq, hv_end] at hab; exact hv_ne 0 (b + 1) (by omega) (by omega) hab
  exact ⟨v 0, w, isCycle_of_odd_length_of_nodup_tail hodd hnodup_tail, hlen_w, hodd⟩

/-- **Section 3 non-bipartiteness above threshold**: whenever `1 ≤ d`, `d + 1 ≤ n`, and
`d / 2 < k`, `symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)` is not bipartite. -/
theorem not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt {k d n : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hk : d / 2 < k) :
    ¬ (symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]; push Not
  obtain ⟨A, w, hcyc, _, hodd⟩ := exists_odd_isCycle_two_pow_succ_sub_one hd hdn hk
  exact ⟨A, w, hcyc, hodd⟩

/-- Whenever `1 ≤ d`, `d + 1 ≤ n`, and `d / 2 < k`, the odd girth of
`symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)` is positive. -/
theorem oddGirth_symmDiffGraph_intervalUnionPowFamily_pos {k d n : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hk : d / 2 < k) :
    0 < (symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)).oddGirth :=
  SimpleGraph.oddGirth_pos.mpr
    (not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt hd hdn hk)

/-- Whenever `1 ≤ d`, `d + 1 ≤ n`, and `d / 2 < k`, the odd girth of
`symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)` is at most `2 ^ (d + 1) - 1`. -/
theorem oddGirth_symmDiffGraph_intervalUnionPowFamily_le {k d n : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) (hk : d / 2 < k) :
    (symmDiffGraph (grid n d) (intervalUnionPowFamily n d k)).oddGirth ≤ 2 ^ (d + 1) - 1 := by
  obtain ⟨_, w, hcyc, hlen, hodd⟩ := exists_odd_isCycle_two_pow_succ_sub_one hd hdn hk
  exact hlen ▸ hcyc.oddGirth_le_length hodd

/-! ### 3. Section 4 Equivalences and Nested Set-Operator Generalization -/

private lemma exists_sdiff_slice_card_ge {α : Type*} [DecidableEq α] {W V : Finset α}
    (hWV : W ⊆ V) {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ V.powerset) {δ : ℝ}
    (hdens : δ * (V.powerset.card : ℝ) ≤ (𝒜.card : ℝ)) :
    ∃ U ∈ (V \ W).powerset,
      δ * (W.powerset.card : ℝ) ≤ ((W.powerset.filter fun A' ↦ A' ∪ U ∈ 𝒜).card : ℝ) := by
  let C := (V \ W).powerset
  let slice : Finset α → Finset (Finset α) := fun U ↦ W.powerset.filter fun A' ↦ A' ∪ U ∈ 𝒜
  have hC_ne : C.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hdisj : ∀ {A' U : Finset α}, A' ⊆ W → U ⊆ V \ W →
      (A' ∪ U) ∩ W = A' ∧ (A' ∪ U) \ W = U := fun hA' hU ↦ by
    refine ⟨?_, ?_⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim id (fun hxU ↦ absurd hxW (Finset.mem_sdiff.mp (hU hxU)).2),
        fun hxA' ↦ ⟨Or.inl hxA', hA' hxA'⟩⟩
    · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim (fun hxA' ↦ absurd (hA' hxA') hxW) id,
        fun hxU ↦ ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hU hxU)).2⟩⟩
  have h𝒜_sum : 𝒜.card = ∑ U ∈ C, (slice U).card := by
    rw [← Finset.card_sigma]; symm
    refine Finset.card_bij (fun p _ ↦ p.2 ∪ p.1)
      (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2) ?_ fun A hA ↦ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hdisj (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1)
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).1)
      have h2 := hdisj (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1)
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).1)
      exact Sigma.ext (by rw [← h1.2, ← h2.2, heq]) (heq_of_eq (by rw [← h1.1, ← h2.1, heq]))
    · have hunion : (A ∩ W) ∪ (A \ W) = A := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ W <;> simp [hx]
      exact ⟨⟨A \ W, A ∩ W⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (h𝒜 hA)) (Finset.Subset.refl _)),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          by rw [hunion]; exact hA⟩⟩, hunion⟩
  have hV_card : V.powerset.card = C.card * W.powerset.card := by
    simp only [C, Finset.card_powerset, ← pow_add, Finset.card_sdiff_add_card_eq_card hWV]
  have hsum_le : ∑ U ∈ C, δ * (W.powerset.card : ℝ) ≤ ∑ U ∈ C, ((slice U).card : ℝ) := by
    calc ∑ _U ∈ C, δ * (W.powerset.card : ℝ)
        = (C.card : ℝ) * (δ * (W.powerset.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = δ * (V.powerset.card : ℝ) := by rw [hV_card]; push_cast; ring
      _ ≤ (𝒜.card : ℝ) := hdens
      _ = ∑ U ∈ C, ((slice U).card : ℝ) := by rw [h𝒜_sum]; push_cast; rfl
  by_contra hno; push Not at hno
  exact (Finset.sum_lt_sum_of_nonempty hC_ne fun U hU ↦ hno U hU).not_ge hsum_le

private lemma slice_union_props {α : Type*} [DecidableEq α] {W A' B' U : Finset α}
    (hA' : A' ⊆ W) (hB' : B' ⊆ W) (hU : Disjoint W U) :
    symmDiff (A' ∪ U) (B' ∪ U) = symmDiff A' B' ∧ (A' ≠ B' → A' ∪ U ≠ B' ∪ U) := by
  refine ⟨?_, fun hne heq ↦ hne ?_⟩
  · ext x; simp only [Finset.mem_symmDiff, Finset.mem_union]
    by_cases hxU : x ∈ U
    · have hxA : x ∉ A' := fun h ↦ Finset.disjoint_left.mp hU (hA' h) hxU
      have hxB : x ∉ B' := fun h ↦ Finset.disjoint_left.mp hU (hB' h) hxU
      simp [hxU, hxA, hxB]
    · simp [hxU]
  · have hinter := congrArg (· ∩ W) heq
    have h1 : (A' ∪ U) ∩ W = A' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim id (fun hxU ↦ absurd hxU (Finset.disjoint_left.mp hU hxW)),
        fun hxA' ↦ ⟨Or.inl hxA', hA' hxA'⟩⟩
    have h2 : (B' ∪ U) ∩ W = B' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxW⟩ ↦ hx.elim id (fun hxU ↦ absurd hxU (Finset.disjoint_left.mp hU hxW)),
        fun hxB' ↦ ⟨Or.inl hxB', hB' hxB'⟩⟩
    rwa [h1, h2] at hinter

private lemma tfae_three {P Q R : Prop} (hPQ : P → Q) (hQR : Q → R) (hRP : R → P) :
    [P, Q, R].TFAE :=
  List.tfae_of_forall fun _ h ↦ by
    rcases List.mem_cons.mp h with rfl | h
    · exact Iff.rfl
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hRP ∘ hQR, hPQ⟩
      · rw [List.mem_singleton.mp h]; exact ⟨hRP, hQR ∘ hPQ⟩

/-- Unrestricted symmetric-difference power property at degree `d`, density `δ`, and threshold
`N₁`. -/
def HasUnrestrictedPowerSymmDiff (d : ℕ) (δ : ℝ) (N₁ : ℕ) : Prop :=
  ∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d
/-- Definitional expansion of `HasUnrestrictedPowerSymmDiff`. -/
theorem hasUnrestrictedPowerSymmDiff_def (d : ℕ) (δ : ℝ) (N₁ : ℕ) :
    HasUnrestrictedPowerSymmDiff d δ N₁ =
      (∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d) := by rfl
/-- Logical characterization of `HasUnrestrictedPowerSymmDiff`. -/
@[simp, grind =] theorem hasUnrestrictedPowerSymmDiff_iff (d : ℕ) (δ : ℝ) (N₁ : ℕ) :
    HasUnrestrictedPowerSymmDiff d δ N₁ ↔
      ∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n, S.Nonempty ∧ symmDiff A B = setPow S d := by rfl

/-- Bounded-interval-count symmetric-difference power property at degree `d`, density `δ`,
threshold `N₂`, and interval bound `T₂`. -/
def HasBoundedIntervalsPowerSymmDiff (d : ℕ) (δ : ℝ) (N₂ T₂ : ℕ) : Prop :=
  ∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
      S.Nonempty ∧ IsUnionAtMostIntervals T₂ S ∧ symmDiff A B = setPow S d
/-- Definitional expansion of `HasBoundedIntervalsPowerSymmDiff`. -/
theorem hasBoundedIntervalsPowerSymmDiff_def (d : ℕ) (δ : ℝ) (N₂ T₂ : ℕ) :
    HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂ =
      (∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
          S.Nonempty ∧ IsUnionAtMostIntervals T₂ S ∧ symmDiff A B = setPow S d) := by rfl
/-- Logical characterization of `HasBoundedIntervalsPowerSymmDiff`. -/
@[simp, grind =] theorem hasBoundedIntervalsPowerSymmDiff_iff (d : ℕ) (δ : ℝ) (N₂ T₂ : ℕ) :
    HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂ ↔
      ∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
          S.Nonempty ∧ IsUnionAtMostIntervals T₂ S ∧ symmDiff A B = setPow S d := by rfl

/-- Bounded-cardinality symmetric-difference power property at degree `d`, density `δ`, threshold
`N₃`, and size bound `T₃`. -/
def HasBoundedCardPowerSymmDiff (d : ℕ) (δ : ℝ) (N₃ T₃ : ℕ) : Prop :=
  ∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
      S.Nonempty ∧ S.card ≤ T₃ ∧ symmDiff A B = setPow S d
/-- Definitional expansion of `HasBoundedCardPowerSymmDiff`. -/
theorem hasBoundedCardPowerSymmDiff_def (d : ℕ) (δ : ℝ) (N₃ T₃ : ℕ) :
    HasBoundedCardPowerSymmDiff d δ N₃ T₃ =
      (∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
          S.Nonempty ∧ S.card ≤ T₃ ∧ symmDiff A B = setPow S d) := by rfl
/-- Logical characterization of `HasBoundedCardPowerSymmDiff`. -/
@[simp, grind =] theorem hasBoundedCardPowerSymmDiff_iff (d : ℕ) (δ : ℝ) (N₃ T₃ : ℕ) :
    HasBoundedCardPowerSymmDiff d δ N₃ T₃ ↔
      ∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S ⊆ intervalOne n,
          S.Nonempty ∧ S.card ≤ T₃ ∧ symmDiff A B = setPow S d := by rfl

/-- Quantitative implication `(ii) → (i)` with `N₁ = N₂`. -/
theorem HasBoundedIntervalsPowerSymmDiff.to_unrestricted {d : ℕ} {δ : ℝ} {N₂ T₂ : ℕ}
    (h : HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂) : HasUnrestrictedPowerSymmDiff d δ N₂ := by
  rw [hasUnrestrictedPowerSymmDiff_iff]; intro n hn 𝒜 hsub hdens
  obtain ⟨A, hA, B, hB, S, hSn, hSne, _, hsymm⟩ := h n hn 𝒜 hsub hdens
  exact ⟨A, hA, B, hB, S, hSn, hSne, hsymm⟩

/-- Quantitative implication `(iii) → (ii)` with `N₂ = N₃` and `T₂ = T₃`. -/
theorem HasBoundedCardPowerSymmDiff.to_boundedIntervals {d : ℕ} {δ : ℝ} {N₃ T₃ : ℕ}
    (h : HasBoundedCardPowerSymmDiff d δ N₃ T₃) :
    HasBoundedIntervalsPowerSymmDiff d δ N₃ T₃ := by
  rw [hasBoundedIntervalsPowerSymmDiff_iff]; intro n hn 𝒜 hsub hdens
  obtain ⟨A, hA, B, hB, S, hSn, hSne, hcard, hsymm⟩ := h n hn 𝒜 hsub hdens
  exact ⟨A, hA, B, hB, S, hSn, hSne, isUnionAtMostIntervals_of_card_le hcard, hsymm⟩

/-- Quantitative implication `(i) → (iii)` with `N₃ = N₁` and `T₃ = N₁` by averaging over cosets
of `[N₁]^d` inside `[n]^d`. -/
theorem HasUnrestrictedPowerSymmDiff.to_boundedCard {d : ℕ} {δ : ℝ} {N₁ : ℕ}
    (h : HasUnrestrictedPowerSymmDiff d δ N₁) : HasBoundedCardPowerSymmDiff d δ N₁ N₁ := by
  rw [hasBoundedCardPowerSymmDiff_iff]; intro n hn 𝒜 hsub hdens
  rw [gridPowerset_def] at hsub hdens
  obtain ⟨U, hU, hU_dens⟩ := exists_sdiff_slice_card_ge (grid_mono (d := d) hn) hsub hdens
  let 𝒜' : Finset (Finset (Fin d → ℕ)) := (gridPowerset N₁ d).filter fun A' ↦ A' ∪ U ∈ 𝒜
  have h𝒜'_sub : 𝒜' ⊆ gridPowerset N₁ d := Finset.filter_subset _ _
  obtain ⟨A', hA', B', hB', S, hSN₁, hSne, hsymm'⟩ := h N₁ le_rfl 𝒜' h𝒜'_sub
    (by simpa only [gridPowerset_def, 𝒜'] using hU_dens)
  have hdisj : Disjoint (grid N₁ d) U := Finset.disjoint_right.mpr fun _ hxU ↦
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2
  have hS_card : S.card ≤ N₁ := by
    have hc := Finset.card_le_card hSN₁; rwa [card_intervalOne] at hc
  exact ⟨A' ∪ U, (Finset.mem_filter.mp hA').2, B' ∪ U, (Finset.mem_filter.mp hB').2, S,
    hSN₁.trans (intervalOne_mono hn), hSne, hS_card,
    (slice_union_props (mem_gridPowerset.mp (h𝒜'_sub hA'))
      (mem_gridPowerset.mp (h𝒜'_sub hB')) hdisj).1.trans hsymm'⟩

/-- **Three-way equivalence (for all `d : ℕ` and `δ : ℝ`, in particular `1 ≤ d` and `0 < δ`)**:
unrestricted `S ⊆ [n]`, bounded interval count `≤ T₂`, and bounded cardinality `|S| ≤ T₃` are
equivalent conditions for `symmDiff A B = setPow S d`. -/
theorem powerSymmDiff_tfae (d : ℕ) (δ : ℝ) :
    [∃ N₁ : ℕ, HasUnrestrictedPowerSymmDiff d δ N₁,
     ∃ N₂ T₂ : ℕ, HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂,
     ∃ N₃ T₃ : ℕ, HasBoundedCardPowerSymmDiff d δ N₃ T₃].TFAE :=
  tfae_three
    (fun ⟨N₁, h₁⟩ ↦ ⟨N₁, N₁, h₁.to_boundedCard.to_boundedIntervals⟩)
    (fun ⟨N₂, _, h₂⟩ ↦ ⟨N₂, N₂, h₂.to_unrestricted.to_boundedCard⟩)
    (fun ⟨N₃, _, h₃⟩ ↦ ⟨N₃, h₃.to_boundedIntervals.to_unrestricted⟩)

/-- Quantitative summary of the three-way equivalence, recording the exact parameter bounds
`N₁ ≤ N₂`, `(N₂, T₂) ≤ (N₃, T₃)`, and `(N₃, T₃) ≤ (N₁, N₁)`. -/
theorem powerSymmDiff_quantitative (d : ℕ) (δ : ℝ) :
    (∀ {N₂ T₂ : ℕ}, HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂ →
      ∃ N₁ ≤ N₂, HasUnrestrictedPowerSymmDiff d δ N₁) ∧
    (∀ {N₃ T₃ : ℕ}, HasBoundedCardPowerSymmDiff d δ N₃ T₃ →
      ∃ N₂ ≤ N₃, ∃ T₂ ≤ T₃, HasBoundedIntervalsPowerSymmDiff d δ N₂ T₂) ∧
    (∀ {N₁ : ℕ}, HasUnrestrictedPowerSymmDiff d δ N₁ →
      ∃ N₃ ≤ N₁, ∃ T₃ ≤ N₁, HasBoundedCardPowerSymmDiff d δ N₃ T₃) :=
  ⟨fun {N₂ _} h ↦ ⟨N₂, le_rfl, h.to_unrestricted⟩,
   fun {N₃ T₃} h ↦ ⟨N₃, le_rfl, T₃, le_rfl, h.to_boundedIntervals⟩,
   fun {N₁} h ↦ ⟨N₁, le_rfl, N₁, le_rfl, h.to_boundedCard⟩⟩

/-- Nested sequence of `a`-ary set-pattern operators `F_n : 𝒫([n])^a → 𝒫([n]^d)` satisfying
`F_n(S) ⊆ [n]^d` and `F_{n₁}(S) = F_{n₂}(S)` whenever `1 ≤ n₁ ≤ n₂` and `S_j ⊆ [n₁]`. -/
def IsNestedSetOperator (d a : ℕ) (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) : Prop :=
  (∀ (n : ℕ) (S : Fin a → Finset ℕ), (∀ j : Fin a, S j ⊆ intervalOne n) → F n S ⊆ grid n d) ∧
  (∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → ∀ S : Fin a → Finset ℕ,
    (∀ j : Fin a, S j ⊆ intervalOne n₁) → F n₁ S = F n₂ S)
/-- Definitional expansion of `IsNestedSetOperator`. -/
theorem isNestedSetOperator_def (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) :
    IsNestedSetOperator d a F =
      ((∀ (n : ℕ) (S : Fin a → Finset ℕ),
        (∀ j : Fin a, S j ⊆ intervalOne n) → F n S ⊆ grid n d) ∧
      (∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → ∀ S : Fin a → Finset ℕ,
        (∀ j : Fin a, S j ⊆ intervalOne n₁) → F n₁ S = F n₂ S)) := by rfl
/-- Logical characterization of `IsNestedSetOperator`. -/
@[simp, grind =] theorem isNestedSetOperator_iff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) :
    IsNestedSetOperator d a F ↔
      ((∀ (n : ℕ) (S : Fin a → Finset ℕ),
        (∀ j : Fin a, S j ⊆ intervalOne n) → F n S ⊆ grid n d) ∧
      (∀ ⦃n₁ n₂ : ℕ⦄, 1 ≤ n₁ → n₁ ≤ n₂ → ∀ S : Fin a → Finset ℕ,
        (∀ j : Fin a, S j ⊆ intervalOne n₁) → F n₁ S = F n₂ S)) := by rfl

/-- The `1`-ary `d`-th Cartesian power operator `S ↦ (S 0)^d` is a nested set operator. -/
theorem isNestedSetOperator_setPow (d : ℕ) :
    IsNestedSetOperator d 1 (fun _ (S : Fin 1 → Finset ℕ) ↦ setPow (S 0) d) :=
  ⟨fun _ _ hS ↦ setPow_subset_grid (hS 0), fun _ _ _ _ _ _ ↦ rfl⟩

/-- Unrestricted symmetric-difference property for a sequence of `a`-ary operators `F`. -/
def HasUnrestrictedNestedSymmDiff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₁ : ℕ) : Prop :=
  ∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧
      ∃ S : Fin a → Finset ℕ, (∀ j : Fin a, S j ⊆ intervalOne n) ∧ symmDiff A B = F n S
/-- Definitional expansion of `HasUnrestrictedNestedSymmDiff`. -/
theorem hasUnrestrictedNestedSymmDiff_def (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₁ : ℕ) :
    HasUnrestrictedNestedSymmDiff d a F δ N₁ =
      (∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n) ∧ symmDiff A B = F n S) := by rfl
/-- Logical characterization of `HasUnrestrictedNestedSymmDiff`. -/
@[simp, grind =] theorem hasUnrestrictedNestedSymmDiff_iff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₁ : ℕ) :
    HasUnrestrictedNestedSymmDiff d a F δ N₁ ↔
      ∀ n : ℕ, N₁ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n) ∧ symmDiff A B = F n S := by rfl

/-- Bounded-interval-count symmetric-difference property for a sequence of `a`-ary operators `F`. -/
def HasBoundedIntervalsNestedSymmDiff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₂ T₂ : ℕ) : Prop :=
  ∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
      (∀ j : Fin a, S j ⊆ intervalOne n ∧ IsUnionAtMostIntervals T₂ (S j)) ∧ symmDiff A B = F n S
/-- Definitional expansion of `HasBoundedIntervalsNestedSymmDiff`. -/
theorem hasBoundedIntervalsNestedSymmDiff_def (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₂ T₂ : ℕ) :
    HasBoundedIntervalsNestedSymmDiff d a F δ N₂ T₂ =
      (∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n ∧ IsUnionAtMostIntervals T₂ (S j)) ∧
            symmDiff A B = F n S) := by rfl
/-- Logical characterization of `HasBoundedIntervalsNestedSymmDiff`. -/
@[simp, grind =] theorem hasBoundedIntervalsNestedSymmDiff_iff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₂ T₂ : ℕ) :
    HasBoundedIntervalsNestedSymmDiff d a F δ N₂ T₂ ↔
      ∀ n : ℕ, N₂ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n ∧ IsUnionAtMostIntervals T₂ (S j)) ∧
            symmDiff A B = F n S := by rfl

/-- Bounded-cardinality symmetric-difference property for a sequence of `a`-ary operators `F`. -/
def HasBoundedCardNestedSymmDiff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₃ T₃ : ℕ) : Prop :=
  ∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
    δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
    ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
      (∀ j : Fin a, S j ⊆ intervalOne n ∧ (S j).card ≤ T₃) ∧ symmDiff A B = F n S
/-- Definitional expansion of `HasBoundedCardNestedSymmDiff`. -/
theorem hasBoundedCardNestedSymmDiff_def (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₃ T₃ : ℕ) :
    HasBoundedCardNestedSymmDiff d a F δ N₃ T₃ =
      (∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n ∧ (S j).card ≤ T₃) ∧
            symmDiff A B = F n S) := by rfl
/-- Logical characterization of `HasBoundedCardNestedSymmDiff`. -/
@[simp, grind =] theorem hasBoundedCardNestedSymmDiff_iff (d a : ℕ)
    (F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)) (δ : ℝ) (N₃ T₃ : ℕ) :
    HasBoundedCardNestedSymmDiff d a F δ N₃ T₃ ↔
      ∀ n : ℕ, N₃ ≤ n → ∀ 𝒜 ⊆ gridPowerset n d,
        δ * ((gridPowerset n d).card : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ ∃ S : Fin a → Finset ℕ,
          (∀ j : Fin a, S j ⊆ intervalOne n ∧ (S j).card ≤ T₃) ∧
            symmDiff A B = F n S := by rfl

/-- Quantitative implication `(ii) → (i)` for general operators `F`. -/
theorem HasBoundedIntervalsNestedSymmDiff.to_unrestricted {d a : ℕ}
    {F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)} {δ : ℝ} {N₂ T₂ : ℕ}
    (h : HasBoundedIntervalsNestedSymmDiff d a F δ N₂ T₂) :
    HasUnrestrictedNestedSymmDiff d a F δ N₂ := by
  rw [hasUnrestrictedNestedSymmDiff_iff]; intro n hn 𝒜 hsub hdens
  obtain ⟨A, hA, B, hB, hne, S, hS, hsymm⟩ := h n hn 𝒜 hsub hdens
  exact ⟨A, hA, B, hB, hne, S, fun j ↦ (hS j).1, hsymm⟩

/-- Quantitative implication `(iii) → (ii)` for general operators `F`. -/
theorem HasBoundedCardNestedSymmDiff.to_boundedIntervals {d a : ℕ}
    {F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)} {δ : ℝ} {N₃ T₃ : ℕ}
    (h : HasBoundedCardNestedSymmDiff d a F δ N₃ T₃) :
    HasBoundedIntervalsNestedSymmDiff d a F δ N₃ T₃ := by
  rw [hasBoundedIntervalsNestedSymmDiff_iff]; intro n hn 𝒜 hsub hdens
  obtain ⟨A, hA, B, hB, hne, S, hS, hsymm⟩ := h n hn 𝒜 hsub hdens
  exact ⟨A, hA, B, hB, hne, S,
    fun j ↦ ⟨(hS j).1, isUnionAtMostIntervals_of_card_le (hS j).2⟩, hsymm⟩

/-- Quantitative implication `(i) → (iii)` for any nested operator `F`, with threshold and
cardinality bound `M := max N₁ 1` (equal to `N₁` when `1 ≤ N₁`). -/
theorem HasUnrestrictedNestedSymmDiff.to_boundedCard {d a : ℕ}
    {F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)}
    (hF : IsNestedSetOperator d a F) {δ : ℝ} {N₁ : ℕ}
    (h : HasUnrestrictedNestedSymmDiff d a F δ N₁) :
    HasBoundedCardNestedSymmDiff d a F δ (max N₁ 1) (max N₁ 1) := by
  rw [hasBoundedCardNestedSymmDiff_iff]; let M : ℕ := max N₁ 1
  intro n hn 𝒜 hsub hdens; rw [gridPowerset_def] at hsub hdens
  obtain ⟨U, hU, hU_dens⟩ := exists_sdiff_slice_card_ge (grid_mono (d := d) hn) hsub hdens
  let 𝒜' : Finset (Finset (Fin d → ℕ)) := (gridPowerset M d).filter fun A' ↦ A' ∪ U ∈ 𝒜
  have h𝒜'_sub : 𝒜' ⊆ gridPowerset M d := Finset.filter_subset _ _
  obtain ⟨A', hA', B', hB', hne', S, hSM, hsymm'⟩ := h M (le_max_left N₁ 1) 𝒜' h𝒜'_sub
    (by simpa only [gridPowerset_def, 𝒜'] using hU_dens)
  have hdisj : Disjoint (grid M d) U := Finset.disjoint_right.mpr fun _ hxU ↦
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2
  have hpr := slice_union_props (mem_gridPowerset.mp (h𝒜'_sub hA'))
    (mem_gridPowerset.mp (h𝒜'_sub hB')) hdisj
  refine ⟨A' ∪ U, (Finset.mem_filter.mp hA').2, B' ∪ U, (Finset.mem_filter.mp hB').2,
    hpr.2 hne', S, fun j ↦ ⟨(hSM j).trans (intervalOne_mono hn), ?_⟩,
    hpr.1.trans (hsymm'.trans (hF.2 (le_max_right N₁ 1) hn S hSM))⟩
  have hc := Finset.card_le_card (hSM j); rwa [card_intervalOne] at hc

/-- **Three-way equivalence for general nested operators `F`**: unrestricted `S_1, ..., S_a ⊆ [n]`,
bounded interval counts, and bounded cardinalities are equivalent. -/
theorem nestedSymmDiff_tfae {d a : ℕ}
    {F : ℕ → (Fin a → Finset ℕ) → Finset (Fin d → ℕ)}
    (hF : IsNestedSetOperator d a F) (δ : ℝ) :
    [∃ N₁ : ℕ, HasUnrestrictedNestedSymmDiff d a F δ N₁,
     ∃ N₂ T₂ : ℕ, HasBoundedIntervalsNestedSymmDiff d a F δ N₂ T₂,
     ∃ N₃ T₃ : ℕ, HasBoundedCardNestedSymmDiff d a F δ N₃ T₃].TFAE :=
  tfae_three
    (fun ⟨N₁, h₁⟩ ↦ ⟨max N₁ 1, max N₁ 1, (h₁.to_boundedCard hF).to_boundedIntervals⟩)
    (fun ⟨N₂, _, h₂⟩ ↦ ⟨max N₂ 1, max N₂ 1, h₂.to_unrestricted.to_boundedCard hF⟩)
    (fun ⟨N₃, _, h₃⟩ ↦ ⟨N₃, h₃.to_boundedIntervals.to_unrestricted⟩)

/-- For `1 ≤ d`, `A ≠ B ∧ symmDiff A B = setPow S d` is equivalent to
`S.Nonempty ∧ symmDiff A B = setPow S d`, reconciling the nested `a = 1` formulation with the
set-power equivalence. -/
theorem exists_distinct_symmDiff_setPow_iff_exists_nonempty {d : ℕ} (hd : 1 ≤ d)
    {A B : Finset (Fin d → ℕ)} {S : Finset ℕ} :
    (A ≠ B ∧ symmDiff A B = setPow S d) ↔ (S.Nonempty ∧ symmDiff A B = setPow S d) := by
  refine ⟨fun ⟨hne, hsymm⟩ ↦ ⟨?_, hsymm⟩, fun ⟨hSne, hsymm⟩ ↦ ⟨?_, hsymm⟩⟩
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, setPow_empty_of_pos hd] at hsymm; exact hne (symmDiff_eq_bot.mp hsymm)
  · intro heq; rw [heq, symmDiff_self, Finset.bot_eq_empty] at hsymm
    exact hSne.ne_empty ((setPow_eq_empty_iff hd).mp hsymm.symm)

/-! ### 4. Intended-Domain Non-Vacuity and Concrete Verification Suite -/

/-- Exact cardinalities at `n = 4, d = 2`: `|𝒫([4]^2)| = 65536` and `|ℐ_1([4])| = 10`. -/
theorem witness_n4_d2_cards :
    (gridPowerset 4 2).card = 65536 ∧ (subintervalFamily 4).card = 10 ∧
      (intervalUnionFamily 4 (2 / 2)).card = 10 := by
  rw [card_gridPowerset, card_subintervalFamily, ← subintervalFamily_eq_intervalUnionFamily_one 4,
    card_subintervalFamily]; norm_num

/-- Concrete `n = 4, d = 2` intended-domain code witness: `𝒜 ⊆ gridPowerset 4 2` of exact
cardinality `32768` (density `1 / 2`) avoiding all `10` interval squares. -/
theorem exists_witness_code_n4_d2 :
    ∃ 𝒜 ⊆ gridPowerset 4 2, 𝒜.card = 32768 ∧ density 𝒜 (gridPowerset 4 2) = 1 / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S : Finset ℕ,
        S ⊆ intervalOne 4 → S.Nonempty → IsUnionAtMostIntervals 1 S →
          symmDiff A B ≠ setPow S 2 := by
  obtain ⟨𝒜, hsub, hcard, _, hdens, havoid⟩ :=
    exists_code_no_intervalUnion_pow_symmDiff_full (n := 4) (d := 2) le_rfl (by omega)
  have h65536 : (gridPowerset 4 2).card = 65536 := witness_n4_d2_cards.1
  rw [h65536] at hcard; exact ⟨𝒜, hsub, by omega, hdens, havoid⟩

/-- Concrete multi-interval `n = 5, d = 4` family check: `intervalUnionFamily 5 2` has exact
cardinality `30` (matching `coordSetFamily 5 4`), contains disconnected `2`-interval unions such
as `{1, 3}` and `{1, 2, 4, 5}`, excludes the `3`-interval set `{1, 3, 5}`, and has `ZMod 2`
linearly independent `4`th-power indicators. -/
theorem witness_n5_d4_family :
    (intervalUnionFamily 5 2).card = 30 ∧ (coordSetFamily 5 4).card = 30 ∧
    ({1, 3} : Finset ℕ) ∈ intervalUnionFamily 5 2 ∧
    ({1, 2, 4, 5} : Finset ℕ) ∈ intervalUnionFamily 5 2 ∧
    ({1, 3, 5} : Finset ℕ) ∉ intervalUnionFamily 5 2 ∧
    LinearIndependent (ZMod 2)
      (fun S : intervalUnionFamily 5 2 ↦ setIndicator (ZMod 2) (setPow S.1 4)) := by
  have hcard_iu : (intervalUnionFamily 5 2).card = 30 := by
    rw [card_intervalUnionFamily_eq_sum_choose_succ]; decide
  have hcard_co : (coordSetFamily 5 4).card = 30 := by
    rw [← card_intervalUnionFamily_eq_card_coordSetFamily (k := 2) (d := 4) (n := 5) rfl]
    exact hcard_iu
  have h13 : ({1, 3} : Finset ℕ) ∈ intervalUnionFamily 5 2 := by
    rw [mem_intervalUnionFamily]
    exact ⟨by intro x hx; rw [mem_intervalOne]; simp at hx; omega,
      ⟨1, by decide⟩, isUnionAtMostIntervals_of_card_le (by decide)⟩
  have h1245 : ({1, 2, 4, 5} : Finset ℕ) ∈ intervalUnionFamily 5 2 := by
    rw [mem_intervalUnionFamily]
    refine ⟨by intro x hx; rw [mem_intervalOne]; simp at hx; omega, ⟨1, by decide⟩, ?_⟩
    rw [isUnionAtMostIntervals_def]
    refine ⟨{Finset.Icc 1 2, Finset.Icc 4 5}, by decide, fun I hI ↦ ?_, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> exact Finset.isConsecutiveInterval_Icc (by decide)
  have h135 : ({1, 3, 5} : Finset ℕ) ∉ intervalUnionFamily 5 2 := by
    rw [mem_intervalUnionFamily_iff_consecutiveIntervalCount]
    intro ⟨_, _, hle⟩
    have hc : ({1, 3, 5} : Finset ℕ).consecutiveIntervalCount = 3 := by decide
    omega
  exact ⟨hcard_iu, hcard_co, h13, h1245, h135,
    linearIndependent_setIndicator_intervalUnionFamily (k := 2) (d := 4) (n := 5)
      (by decide) (by omega) rfl⟩

/-- Concrete `n = 5, d = 4` multi-interval code witness: `𝒜 ⊆ gridPowerset 5 4` of exact
cardinality `2 ^ 624` and density `1 / 2` avoiding all `30` fourth powers in
`intervalUnionFamily 5 2`. -/
theorem exists_witness_code_n5_d4 :
    ∃ 𝒜 ⊆ gridPowerset 5 4, 𝒜.card = 2 ^ 624 ∧ density 𝒜 (gridPowerset 5 4) = 1 / 2 ∧
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ S ∈ intervalUnionFamily 5 2, symmDiff A B ≠ setPow S 4 := by
  obtain ⟨𝒜, hsub, _, h2mul, havoid⟩ :=
    exists_gridPowerset_eq_half_avoids_intervalUnion (d := 4) (n := 5) (by omega) (by omega)
  have hpow : 5 ^ 4 = 625 := by norm_num
  have hgrid : (gridPowerset 5 4).card = 2 * 2 ^ 624 := by
    rw [card_gridPowerset, hpow, pow_succ']
  exact ⟨𝒜, hsub, by omega, (density_eq_one_half_iff (gridPowerset_nonempty 5 4)).mpr h2mul, havoid⟩

/-- Concrete odd-cycle witness above threshold at `n = 5, d = 4, k = 3`:
`symmDiffGraph (grid 5 4) (intervalUnionPowFamily 5 4 3)` contains a simple cycle of length `31`
and is not bipartite. -/
theorem exists_witness_odd_cycle_31_n5_d4 :
    (∃ (A : (grid 5 4).powerset)
      (w : (symmDiffGraph (grid 5 4) (intervalUnionPowFamily 5 4 3)).Walk A A),
      w.IsCycle ∧ w.length = 31 ∧ Odd w.length) ∧
    ¬ (symmDiffGraph (grid 5 4) (intervalUnionPowFamily 5 4 3)).IsBipartite := by
  obtain ⟨A, w, hcyc, hlen, hodd⟩ :=
    exists_odd_isCycle_two_pow_succ_sub_one (k := 3) (d := 4) (n := 5)
      (by decide) (by omega) (by decide)
  have h31 : 2 ^ (4 + 1) - 1 = 31 := by norm_num
  exact ⟨⟨A, w, hcyc, hlen.trans h31, hodd⟩,
    not_isBipartite_symmDiffGraph_intervalUnionPowFamily_of_lt (k := 3) (d := 4) (n := 5)
      (by decide) (by omega) (by decide)⟩

/-- Concrete non-vacuity check for Section 4 objects: `S ↦ (S 0)^2` is a nested operator and the
degree-`1` power-difference conjectures hold on `intervalOne`. -/
theorem witness_nested_setPow_two :
    IsNestedSetOperator 2 1 (fun _ (S : Fin 1 → Finset ℕ) ↦ setPow (S 0) 2) ∧
    powerDifferenceConjectureIntervalOneAt 1 ∧ symmPowerDifferenceConjectureIntervalOneAt 1 :=
  ⟨isNestedSetOperator_setPow 2, powerDifferenceConjectureIntervalOneAt_one,
   symmPowerDifferenceConjectureIntervalOneAt_one⟩

end Papers.arxiv_2408_15144
