module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2412_07873.DyckPeaks
public import Papers.arxiv_2412_07873.ParkingProcess

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lucky Cars and Lucky Spots in Weakly-Decreasing Parking Functions

Formalization of Section 4.2 (Subsection *Weakly-decreasing*, `lucky.tex:453-645`) of Steve
Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars and
lucky spots in parking functions* (`lucky.tex`, `arXiv:2412.07873v1`,
lines 424–426 and 453–645):

- Characterization of lucky cars and lucky spots in weakly-decreasing parking functions, and
  maximality of lucky cars/spots over all permutations of a weakly-decreasing preference vector.
- Joint car-spot counts `weaklyDecLuckyCarSpotCount n i j` (`q_n^{\mathrm{d}}(i, j)`), the
  ballot-product formula (Lemma 4.3, `Eq. (3)`, `lucky.tex:504-513`), anti-diagonal symmetry,
  and row/column marginals (`Eq. (4)`, `lucky.tex:539-544`).
- Catalan convolution and central-binomial sum formulas (Theorem 4.1, `Eq. (5)`,
  `lucky.tex:548-553`).
- Total lucky spots `(2 * n).choose n / 2` and expected number of lucky cars/spots `(n + 1) / 2`
  for a uniform weakly-decreasing parking function of length `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2412_07873.isLuckyCar_iff_of_mem_weaklyDec`,
  `Papers.arxiv_2412_07873.isLuckySpot_iff_of_mem_weaklyDec`,
  `Papers.arxiv_2412_07873.luckySpots_eq_image_univ_of_mem_weaklyDec`,
  `Papers.arxiv_2412_07873.luckySpots_comp_equiv_subset_of_mem_weaklyDec`,
  `Papers.arxiv_2412_07873.card_luckyCars_comp_equiv_le_of_mem_weaklyDec`.
- `Papers.arxiv_2412_07873.weaklyDecLuckyCarSpotCount`,
  `Papers.arxiv_2412_07873.weaklyDecLuckyCarSpotCount_def`,
  `Papers.arxiv_2412_07873.weaklyDecLuckyCarSpotCount_eq_rat`,
  `Papers.arxiv_2412_07873.weaklyDecLuckyCarSpotCount_symm`,
  `Papers.arxiv_2412_07873.weaklyDecLuckyCarCount`,
  `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount`,
  `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount_eq_weaklyDecLuckyCarCount`,
  `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount_eq_sum_rat`.
- `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount_eq_sum_catalan`,
  `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount_eq_sum_centralBinom_rat`.
- `Papers.arxiv_2412_07873.two_mul_sum_card_luckySpots_weaklyDec`,
  `Papers.arxiv_2412_07873.sum_card_luckySpots_weaklyDec`,
  `Papers.arxiv_2412_07873.sum_card_luckySpots_weaklyDec_rat`,
  `Papers.arxiv_2412_07873.expectation_luckySpots_weaklyDec`,
  `Papers.arxiv_2412_07873.expectation_luckyCars_weaklyDec`.
- `Papers.arxiv_2412_07873.card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana`,
  `Papers.arxiv_2412_07873.card_weaklyDecParkingFunctions_filter_luckySpots_eq_narayana`,
  `Papers.arxiv_2412_07873.mul_card_weaklyDecParkingFunctions_luckyCars`,
  `Papers.arxiv_2412_07873.mul_card_weaklyDecParkingFunctions_luckySpots`,
  `Papers.arxiv_2412_07873.card_weaklyDecParkingFunctions_luckyCars_rat`,
  `Papers.arxiv_2412_07873.card_weaklyDecParkingFunctions_luckySpots_rat`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 4.2,
lines 424–426 and 453–645):
- Definition 4.2 (`q_n^d(i, j)`): `weaklyDecLuckyCarSpotCount`.
- Characterization and maximality (lines 454–460): `isLuckyCar_iff_of_mem_weaklyDec`,
  `isLuckySpot_iff_of_mem_weaklyDec`, `luckySpots_comp_equiv_subset_of_mem_weaklyDec`,
  `card_luckyCars_comp_equiv_le_of_mem_weaklyDec`.
- Remark 4.1 (Narayana numbers, lines 482–484):
  `card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana`,
  `card_weaklyDecParkingFunctions_filter_luckySpots_eq_narayana`,
  `mul_card_weaklyDecParkingFunctions_luckyCars`,
  `mul_card_weaklyDecParkingFunctions_luckySpots`,
  `card_weaklyDecParkingFunctions_luckyCars_rat`,
  `card_weaklyDecParkingFunctions_luckySpots_rat`.
- Lemma 4.3 (`Eq. (3)`, lines 504–513): `weaklyDecLuckyCarSpotCount_eq_rat`.
- Anti-diagonal symmetry & Corollary 4.2 (`Eq. (4)`, lines 539–544):
  `weaklyDecLuckyCarSpotCount_symm`,
  `weaklyDecLuckySpotCount_eq_weaklyDecLuckyCarCount`, `weaklyDecLuckySpotCount_eq_sum_rat`.
- Theorem 4.1 (`Eq. (5)`, lines 548–553):
  `weaklyDecLuckySpotCount_eq_sum_catalan`,
  `weaklyDecLuckySpotCount_eq_sum_centralBinom_rat`.
- Theorem 4.2 (lines 621–644): `two_mul_sum_card_luckySpots_weaklyDec`,
  `sum_card_luckySpots_weaklyDec`, `expectation_luckySpots_weaklyDec`,
  `expectation_luckyCars_weaklyDec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics PaperLib.CylindricPartition

/-! ### 1. Lucky Cars, Lucky Spots, and Maximality for Weakly-Decreasing Parking Functions -/

section WeaklyDecreasingChar

/-- In a weakly-decreasing parking function `x`, car `i` is lucky if and only if no earlier car
`r < i` prefers `x i`. -/
theorem isLuckyCar_iff_of_mem_weaklyDec {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyDecParkingFunctions n) (i : Fin n) :
    IsLuckyCar x i ↔ ∀ r < i, x r ≠ x i := by
  have hxpf : IsParkingFunction x := (mem_weaklyDecParkingFunctions.mp hx).1
  have hxanti : Antitone x := (mem_weaklyDecParkingFunctions.mp hx).2
  rw [isLuckyCar_iff_forall_lt_parkedSpot_ne hxpf i]
  constructor
  · intro h r hr hxeq
    rcases eq_or_lt_of_le (le_parkedSpot x r) with hpark | hlt
    · exact h r hr (hpark.symm.trans hxeq)
    · obtain ⟨_, _, hprev⟩ := (parkedSpot_eq_iff hxpf r (parkedSpot x r)).mp rfl
      obtain ⟨r', hr', hpark'⟩ := hprev (x r) le_rfl hlt
      exact h r' (lt_trans hr' hr) (hpark'.trans hxeq)
  · intro h r hr hpark
    have hle : x i ≤ x r := hxanti (le_of_lt hr)
    have hlt : x i < x r := lt_of_le_of_ne hle (Ne.symm (h r hr))
    exact not_lt_of_ge (hpark ▸ le_parkedSpot x r) hlt

/-- In a weakly-decreasing parking function `x`, spot `j` is lucky if and only if at least one
car prefers spot `j`. -/
theorem isLuckySpot_iff_of_mem_weaklyDec {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyDecParkingFunctions n) (j : Fin n) :
    IsLuckySpot x j ↔ ∃ i : Fin n, x i = j := by
  constructor
  · intro h
    obtain ⟨i, _, hxi⟩ := (isLuckySpot_iff_exists_isLuckyCar x j).mp h
    exact ⟨i, hxi⟩
  · rintro ⟨i, hxi⟩
    let S := Finset.univ.filter fun r : Fin n ↦ x r = j
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    let i₀ := S.min' hSne
    have hxi₀ : x i₀ = j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlucky : IsLuckyCar x i₀ := (isLuckyCar_iff_of_mem_weaklyDec hx i₀).mpr fun r hr hreq ↦ by
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hreq.trans hxi₀⟩
      exact not_lt_of_ge (Finset.min'_le S r hrS) hr
    exact (isLuckySpot_iff_exists_isLuckyCar x j).mpr ⟨i₀, hlucky, hxi₀⟩

/-- In a weakly-decreasing parking function `x`, `luckySpots x` equals the full image of `x`. -/
theorem luckySpots_eq_image_univ_of_mem_weaklyDec {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyDecParkingFunctions n) :
    luckySpots x = Finset.univ.image x := by
  ext j
  simp [mem_luckySpots, isLuckySpot_iff_of_mem_weaklyDec hx]

/-- Every lucky spot of any rearrangement `x ∘ σ` is already a lucky spot of the
weakly-decreasing parking function `x`. -/
theorem luckySpots_comp_equiv_subset_of_mem_weaklyDec {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyDecParkingFunctions n) (σ : Equiv.Perm (Fin n)) :
    luckySpots (x ∘ σ) ⊆ luckySpots x := by
  intro j hj
  obtain ⟨i, _, hxi⟩ := (isLuckySpot_iff_exists_isLuckyCar (x ∘ σ) j).mp (mem_luckySpots.mp hj)
  exact mem_luckySpots.mpr ((isLuckySpot_iff_of_mem_weaklyDec hx j).mpr ⟨σ i, hxi⟩)

/-- Weakly-decreasing order maximizes the number of lucky cars (and lucky spots) over all
rearrangements `x ∘ σ`. -/
theorem card_luckyCars_comp_equiv_le_of_mem_weaklyDec {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyDecParkingFunctions n) (σ : Equiv.Perm (Fin n)) :
    (luckyCars (x ∘ σ)).card ≤ (luckyCars x).card := by
  rw [card_luckyCars_eq_card_luckySpots (x ∘ σ), card_luckyCars_eq_card_luckySpots x]
  exact Finset.card_le_card (luckySpots_comp_equiv_subset_of_mem_weaklyDec hx σ)

end WeaklyDecreasingChar

/-! ### 2. Joint Counts `q_n^d(i, j)`, Ballot Formula, and Anti-Diagonal Symmetry -/

section JointCounts

/-- The number of weakly-decreasing parking functions of length `n` in which car `i` prefers
spot `j` and is lucky (`q_n^{\mathrm{d}}(i, j)`). -/
@[nolint defsWithUnderscore]
def weaklyDecLuckyCarSpotCount (n : ℕ) (i j : Fin n) : ℕ :=
  ((weaklyDecParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyDecLuckyCarSpotCount`. -/
theorem weaklyDecLuckyCarSpotCount_def (n : ℕ) (i j : Fin n) :
    weaklyDecLuckyCarSpotCount n i j =
      ((weaklyDecParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card := by
  rw [weaklyDecLuckyCarSpotCount]

/-- `weaklyDecLuckyCarSpotCount n i j` counts size-`n` Dyck paths having a peak at `(j, i.rev)`. -/
theorem weaklyDecLuckyCarSpotCount_eq_card_hasPeakAt (n : ℕ) (i j : Fin n) :
    weaklyDecLuckyCarSpotCount n i j =
      Fintype.card {P : NorthEastDyckPath n // HasPeakAt P j i.rev} := by
  have hcard :
      weaklyDecLuckyCarSpotCount n i j =
        Fintype.card {x : {x : Fin n → Fin n // x ∈ weaklyDecParkingFunctions n} //
          x.1 i = j ∧ IsLuckyCar x.1 i} := by
    rw [weaklyDecLuckyCarSpotCount_def]
    refine Finset.card_bij
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun y ↦ y.1.1) h)
      (fun y _ ↦ ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2⟩, by ext; rfl⟩)
  rw [hcard]
  refine (Fintype.card_congr ?_).symm
  refine Equiv.subtypeEquiv (dyckEquivWeaklyDecPF n) fun P ↦ ?_
  rw [hasPeakAt_iff_weaklyDec P i j]
  refine ⟨fun ⟨hxi, hprev⟩ ↦ ⟨hxi, (isLuckyCar_iff_of_mem_weaklyDec
      (dyckEquivWeaklyDecPF n P).2 i).mpr fun r hr hreq ↦ hprev r hr (hreq.trans hxi)⟩,
    fun ⟨hxi, hl⟩ ↦ ⟨hxi, fun r hr hreq ↦
      ((isLuckyCar_iff_of_mem_weaklyDec (dyckEquivWeaklyDecPF n P).2 i).mp hl r hr)
        (hreq.trans hxi.symm)⟩⟩

/-- Closed-form rational formula for `weaklyDecLuckyCarSpotCount n i j`
(Lemma 4.3, `Eq. (3)`, `lucky.tex:504-513`). -/
theorem weaklyDecLuckyCarSpotCount_eq_rat (n : ℕ) (i j : Fin n) :
    (weaklyDecLuckyCarSpotCount n i j : ℚ) =
      if i.1 + j.1 + 1 ≤ n then
        ((((n - i.1 - j.1 : ℕ) : ℚ) ^ 2) / (((n - i.1 : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
          (((n - 1 - i.1 + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i.1).choose i.1 : ℚ))
      else 0 := by
  rw [weaklyDecLuckyCarSpotCount_eq_card_hasPeakAt]
  split_ifs with hle
  · have hrev1 : i.rev.1 = n - 1 - i.1 := by rw [Fin.val_rev]; omega
    have hjy : j.1 ≤ i.rev.1 := by omega
    rw [Fintype.card_congr (peakSplitEquiv j i.rev hjy), Fintype.card_prod, Nat.cast_mul,
      card_aboveDiagPath_rat hjy]
    have hki : i.1 ≤ n - 1 - j.1 := by omega
    have hrev2 : n - 1 - i.rev.1 = i.1 := by omega
    rw [hrev2, hrev1, card_aboveDiagPath_rat hki]
    have hsub1 : (n - 1 - i.1) - j.1 + 1 = n - i.1 - j.1 := by omega
    have hsub2 : (n - 1 - j.1) - i.1 + 1 = n - i.1 - j.1 := by omega
    have hadd1 : (n - 1 - i.1) + 1 = n - i.1 := by omega
    have hadd2 : (n - 1 - j.1) + 1 = n - j.1 := by omega
    have hch1 : j.1 + (n - 1 - i.1) = n - 1 - i.1 + j.1 := by omega
    have hch2 : i.1 + (n - 1 - j.1) = n - 1 - j.1 + i.1 := by omega
    have hcast1 : ((n - 1 - i.1 : ℕ) : ℚ) - (j.1 : ℚ) + 1 = ((n - i.1 - j.1 : ℕ) : ℚ) := by
      have : (((n - 1 - i.1) - j.1 + 1 : ℕ) : ℚ) = ((n - i.1 - j.1 : ℕ) : ℚ) := by
        exact_mod_cast hsub1
      have hj_le : j.1 ≤ n - 1 - i.1 := by omega
      rwa [Nat.cast_add, Nat.cast_sub hj_le, Nat.cast_one] at this
    have hcast2 : ((n - 1 - j.1 : ℕ) : ℚ) - (i.1 : ℚ) + 1 = ((n - i.1 - j.1 : ℕ) : ℚ) := by
      have : (((n - 1 - j.1) - i.1 + 1 : ℕ) : ℚ) = ((n - i.1 - j.1 : ℕ) : ℚ) := by
        exact_mod_cast hsub2
      rwa [Nat.cast_add, Nat.cast_sub hki, Nat.cast_one] at this
    have hden1 : ((n - 1 - i.1 : ℕ) : ℚ) + 1 = ((n - i.1 : ℕ) : ℚ) := by exact_mod_cast hadd1
    have hden2 : ((n - 1 - j.1 : ℕ) : ℚ) + 1 = ((n - j.1 : ℕ) : ℚ) := by exact_mod_cast hadd2
    rw [hcast1, hcast2, hden1, hden2, hch1, hch2]
    ring
  · have hemp : IsEmpty {P : NorthEastDyckPath n // HasPeakAt P j i.rev} :=
      ⟨fun P ↦ by
        have h := hasPeakAt_imp_le P.2
        simp only [Fin.val_rev] at h
        omega⟩
    simp

/-- Anti-diagonal reflection symmetry: `weaklyDecLuckyCarSpotCount n i j =
weaklyDecLuckyCarSpotCount n j i`. -/
theorem weaklyDecLuckyCarSpotCount_symm (n : ℕ) (i j : Fin n) :
    weaklyDecLuckyCarSpotCount n i j = weaklyDecLuckyCarSpotCount n j i := by
  rw [weaklyDecLuckyCarSpotCount_eq_card_hasPeakAt n i j,
    weaklyDecLuckyCarSpotCount_eq_card_hasPeakAt n j i]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquiv (antiDiagReflect n) fun P ↦ ?_
  simpa [Fin.rev_rev] using (hasPeakAt_antiDiagReflect P j i.rev).symm

/-- The number of weakly-decreasing parking functions of length `n` in which car `i` is lucky. -/
@[nolint defsWithUnderscore]
def weaklyDecLuckyCarCount (n : ℕ) (i : Fin n) : ℕ :=
  ((weaklyDecParkingFunctions n).filter fun x ↦ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyDecLuckyCarCount`. -/
theorem weaklyDecLuckyCarCount_def (n : ℕ) (i : Fin n) :
    weaklyDecLuckyCarCount n i =
      ((weaklyDecParkingFunctions n).filter fun x ↦ IsLuckyCar x i).card := by
  rw [weaklyDecLuckyCarCount]

/-- Summing `weaklyDecLuckyCarSpotCount n i j` over `j` gives `weaklyDecLuckyCarCount n i`. -/
theorem sum_weaklyDecLuckyCarSpotCount_right (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, weaklyDecLuckyCarSpotCount n i j = weaklyDecLuckyCarCount n i := by
  simp only [weaklyDecLuckyCarSpotCount_def, weaklyDecLuckyCarCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun j ↦ (weaklyDecParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i) := by
    intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, hx, _, hl⟩ ↦ ⟨hx, hl⟩, fun ⟨hx, hl⟩ ↦ ⟨x i, hx, rfl, hl⟩⟩

/-- The number of weakly-decreasing parking functions of length `n` in which spot `j` is lucky. -/
@[nolint defsWithUnderscore]
def weaklyDecLuckySpotCount (n : ℕ) (j : Fin n) : ℕ :=
  ((weaklyDecParkingFunctions n).filter fun x ↦ IsLuckySpot x j).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyDecLuckySpotCount`. -/
theorem weaklyDecLuckySpotCount_def (n : ℕ) (j : Fin n) :
    weaklyDecLuckySpotCount n j =
      ((weaklyDecParkingFunctions n).filter fun x ↦ IsLuckySpot x j).card := by
  rw [weaklyDecLuckySpotCount]

/-- Summing `weaklyDecLuckyCarSpotCount n i j` over `i` gives `weaklyDecLuckySpotCount n j`. -/
theorem sum_weaklyDecLuckyCarSpotCount_left (n : ℕ) (j : Fin n) :
    ∑ i : Fin n, weaklyDecLuckyCarSpotCount n i j = weaklyDecLuckySpotCount n j := by
  simp only [weaklyDecLuckyCarSpotCount_def, weaklyDecLuckySpotCount_def]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i ↦ (weaklyDecParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨_, hxi₁, hl₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hxi₂, hl₂⟩ := Finset.mem_filter.mp hx₂
    exact injOn_luckyCars x (mem_luckyCars.mpr hl₁) (mem_luckyCars.mpr hl₂) (hxi₁.trans hxi₂.symm)
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
    isLuckySpot_iff_exists_isLuckyCar]
  exact ⟨fun ⟨i, hx, hxi, hl⟩ ↦ ⟨hx, ⟨i, hl, hxi⟩⟩, fun ⟨hx, ⟨i, hl, hxi⟩⟩ ↦ ⟨i, hx, hxi, hl⟩⟩

/-- By anti-diagonal symmetry, the number of weakly-decreasing parking functions where spot `j` is
lucky equals the number where car `j` is lucky. -/
theorem weaklyDecLuckySpotCount_eq_weaklyDecLuckyCarCount (n : ℕ) (j : Fin n) :
    weaklyDecLuckySpotCount n j = weaklyDecLuckyCarCount n j := by
  rw [← sum_weaklyDecLuckyCarSpotCount_left, ← sum_weaklyDecLuckyCarSpotCount_right]
  exact Finset.sum_congr rfl fun i _ ↦ weaklyDecLuckyCarSpotCount_symm n i j

/-- Corollary 4.2 (`Eq. (4)`, `lucky.tex:539-544`): explicit ballot-product sum for
`weaklyDecLuckySpotCount n j`. -/
theorem weaklyDecLuckySpotCount_eq_sum_rat (n : ℕ) (j : Fin n) :
    (weaklyDecLuckySpotCount n j : ℚ) =
      ∑ i ∈ Finset.range (n - j.1),
        ((((n - i - j.1 : ℕ) : ℚ) ^ 2) / (((n - i : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
          (((n - 1 - i + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i).choose i : ℚ)) := by
  rw [← sum_weaklyDecLuckyCarSpotCount_left, Nat.cast_sum]
  simp only [weaklyDecLuckyCarSpotCount_eq_rat]
  rw [Fin.sum_univ_eq_sum_range fun i ↦
    if i + j.1 + 1 ≤ n then
      ((((n - i - j.1 : ℕ) : ℚ) ^ 2) / (((n - i : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
        (((n - 1 - i + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i).choose i : ℚ))
    else 0]
  have hsub : n - j.1 ≤ n := Nat.sub_le n j.1
  rw [← Finset.sum_range_add_sum_Ico _ hsub]
  have h1 :
      ∑ i ∈ Finset.range (n - j.1),
        (if i + j.1 + 1 ≤ n then
          ((((n - i - j.1 : ℕ) : ℚ) ^ 2) / (((n - i : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
            (((n - 1 - i + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i).choose i : ℚ))
        else 0) =
      ∑ i ∈ Finset.range (n - j.1),
        ((((n - i - j.1 : ℕ) : ℚ) ^ 2) / (((n - i : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
          (((n - 1 - i + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i).choose i : ℚ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < n - j.1 := Finset.mem_range.mp hi
    exact ite_eq_left (by omega)
  have h2 :
      ∑ i ∈ Finset.Ico (n - j.1) n,
        (if i + j.1 + 1 ≤ n then
          ((((n - i - j.1 : ℕ) : ℚ) ^ 2) / (((n - i : ℕ) : ℚ) * ((n - j.1 : ℕ) : ℚ))) *
            (((n - 1 - i + j.1).choose j.1 : ℚ) * ((n - 1 - j.1 + i).choose i : ℚ))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hige : n - j.1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact ite_eq_right (by omega)
  rw [h1, h2, add_zero]

end JointCounts

/-! ### 3. Column-`j` Peak-Splitting Bijection and Catalan Convolution Formula (Theorem 4.1) -/

section ColPeakSplit

private theorem dyck_count_false {m : ℕ} (P : NorthEastDyckPath m) : P.1.steps.count false = m := by
  have h := P.1.count_false; dsimp only at h; omega

private theorem dyck_count_true {m : ℕ} (P : NorthEastDyckPath m) : P.1.steps.count true = m := by
  have h := P.1.count_true; dsimp only at h; omega

private theorem dyck_length {m : ℕ} (P : NorthEastDyckPath m) : P.1.steps.length = 2 * m := by
  have h := P.1.length_eq; dsimp only at h; omega

private theorem count_take_mono (s : List Bool) (b : Bool) {m n : ℕ} (h : m ≤ n) :
    (s.take m).count b ≤ (s.take n).count b :=
  (List.take_prefix_take_left (l := s) (h := h)).sublist.count_le b

private theorem length_bool_eq_count (s : List Bool) :
    s.length = s.count false + s.count true := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [ih] <;> omega

private theorem exists_take_count_false (s : List Bool) {j : ℕ} (hj : j ≤ s.count false) :
    ∃ r ≤ s.length, (s.take r).count false = j := by
  induction s generalizing j with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hj
    exact ⟨0, le_rfl, by simp [hj]⟩
  | cons b s ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · cases b
      · have hj' : j - 1 ≤ s.count false := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hj; omega
        obtain ⟨r, hr, hcnt⟩ := ih hj'
        refine ⟨r + 1, by simp; omega, ?_⟩
        simp [hcnt]; omega
      · have hj' : j ≤ s.count false := by
          simpa only [List.count_cons, Bool.true_beq, Bool.false_eq_true, ↓reduceIte, add_zero]
            using hj
        obtain ⟨r, hr, hcnt⟩ := ih hj'
        refine ⟨r + 1, by simp; omega, ?_⟩
        simp [hcnt]

private noncomputable def firstCountFalseIdx (s : List Bool) (j : ℕ) (hj : j ≤ s.count false) :
    ℕ :=
  Nat.find (exists_take_count_false s hj)

private theorem firstCountFalseIdx_spec (s : List Bool) (j : ℕ) (hj : j ≤ s.count false) :
    firstCountFalseIdx s j hj ≤ s.length ∧
      (s.take (firstCountFalseIdx s j hj)).count false = j ∧
      ∀ i < firstCountFalseIdx s j hj, (s.take i).count false < j := by
  have hsp := Nat.find_spec (exists_take_count_false s hj)
  change firstCountFalseIdx s j hj ≤ s.length ∧
    (s.take (firstCountFalseIdx s j hj)).count false = j at hsp
  refine ⟨hsp.1, hsp.2, fun i hi ↦ ?_⟩
  have hne : (s.take i).count false ≠ j := fun heq ↦
    Nat.find_min (exists_take_count_false s hj) hi ⟨by omega, heq⟩
  have hle : (s.take i).count false ≤ (s.take (firstCountFalseIdx s j hj)).count false :=
    count_take_mono s false (le_of_lt hi)
  omega

private theorem firstCountFalseIdx_eq_of_spec (s : List Bool) (j : ℕ) {r : ℕ}
    (hj : j ≤ s.count false) (hr : r ≤ s.length) (hcnt : (s.take r).count false = j)
    (hmin : ∀ i < r, (s.take i).count false < j) :
    firstCountFalseIdx s j hj = r := by
  rw [firstCountFalseIdx, Nat.find_eq_iff]
  exact ⟨⟨hr, hcnt⟩, fun i hi hbad ↦ Nat.lt_irrefl _ (hbad.2 ▸ hmin i hi)⟩

private theorem firstCountFalseIdx_append (s C : List Bool) (j : ℕ)
    (hj : j ≤ s.count false) (hAC : j ≤ (s.take (firstCountFalseIdx s j hj) ++ C).count false) :
    firstCountFalseIdx (s.take (firstCountFalseIdx s j hj) ++ C) j hAC =
      firstCountFalseIdx s j hj := by
  have hsp := firstCountFalseIdx_spec s j hj
  have hlenA : (s.take (firstCountFalseIdx s j hj)).length = firstCountFalseIdx s j hj :=
    List.length_take_of_le hsp.1
  refine firstCountFalseIdx_eq_of_spec _ j hAC (by simp [hlenA]) ?_ fun i hi ↦ ?_
  · rw [List.take_append_of_le_length hlenA.ge, List.take_of_length_le hlenA.le]
    exact hsp.2.1
  · rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (le_of_lt hi)]
    exact hsp.2.2 i hi

private theorem exists_return_idx_aux (R : List Bool)
    (hgt1 : (R.take 1).count false < (R.take 1).count true) (k : ℕ) (hk : 1 + k ≤ R.length)
    (hle : (R.take (1 + k)).count true ≤ (R.take (1 + k)).count false) :
    ∃ p, 1 ≤ p ∧ p ≤ 1 + k ∧ (R.take p).count false = (R.take p).count true := by
  induction k with
  | zero => simp only [Nat.add_zero] at hle; omega
  | succ k ih =>
    rcases le_or_gt ((R.take (1 + k)).count true) ((R.take (1 + k)).count false) with hprev | hlt
    · obtain ⟨p, hp1, hpk, heq⟩ := ih (by omega) hprev
      exact ⟨p, hp1, by omega, heq⟩
    · have htake : R.take (1 + (k + 1)) = R.take (1 + k) ++ [R[1 + k]'(by omega)] := by
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
        exact List.take_succ_eq_append_getElem (by omega)
      refine ⟨1 + (k + 1), by omega, le_rfl, ?_⟩
      rw [htake, List.count_append, List.count_append] at hle ⊢
      rcases hb : R[1 + k]'(by omega) with _ | _ <;> simp_all <;> omega

private theorem exists_return_idx (R : List Bool) (h1 : 1 ≤ R.length)
    (hgt1 : (R.take 1).count false < (R.take 1).count true) (hend : R.count true ≤ R.count false) :
    ∃ p, 1 ≤ p ∧ p ≤ R.length ∧ (R.take p).count false = (R.take p).count true := by
  obtain ⟨p, hp1, hpk, heq⟩ := exists_return_idx_aux R hgt1 (R.length - 1) (by omega)
    (by rw [show 1 + (R.length - 1) = R.length by omega, List.take_of_length_le le_rfl]; exact hend)
  exact ⟨p, hp1, by omega, heq⟩

private noncomputable def firstReturnIdx (R : List Bool) (h1 : 1 ≤ R.length)
    (hgt1 : (R.take 1).count false < (R.take 1).count true) (hend : R.count true ≤ R.count false) :
    ℕ :=
  Nat.find (exists_return_idx R h1 hgt1 hend)

private theorem firstReturnIdx_spec (R : List Bool) (h1 : 1 ≤ R.length)
    (hgt1 : (R.take 1).count false < (R.take 1).count true) (hend : R.count true ≤ R.count false) :
    2 ≤ firstReturnIdx R h1 hgt1 hend ∧
      firstReturnIdx R h1 hgt1 hend ≤ R.length ∧
      (R.take (firstReturnIdx R h1 hgt1 hend)).count false =
        (R.take (firstReturnIdx R h1 hgt1 hend)).count true ∧
      ∀ q, 1 ≤ q → q < firstReturnIdx R h1 hgt1 hend →
        (R.take q).count false < (R.take q).count true := by
  have hsp := Nat.find_spec (exists_return_idx R h1 hgt1 hend)
  change 1 ≤ firstReturnIdx R h1 hgt1 hend ∧ firstReturnIdx R h1 hgt1 hend ≤ R.length ∧
    (R.take (firstReturnIdx R h1 hgt1 hend)).count false =
      (R.take (firstReturnIdx R h1 hgt1 hend)).count true at hsp
  have hp2 : 2 ≤ firstReturnIdx R h1 hgt1 hend := by
    by_contra hlt2
    have hp1 : firstReturnIdx R h1 hgt1 hend = 1 := by omega
    rw [hp1] at hsp
    omega
  refine ⟨hp2, hsp.2.1, hsp.2.2, fun q hq1 hqp ↦ ?_⟩
  have hlen_p : firstReturnIdx R h1 hgt1 hend ≤ R.length := hsp.2.1
  by_contra hnot
  obtain ⟨q', hq'1, hq'q, heq⟩ := exists_return_idx_aux R hgt1 (q - 1) (by omega)
    (by rw [show 1 + (q - 1) = q by omega]; exact not_lt.mp hnot)
  have hq'_lt : q' < Nat.find (exists_return_idx R h1 hgt1 hend) := by
    change q < Nat.find (exists_return_idx R h1 hgt1 hend) at hqp
    omega
  exact Nat.find_min (exists_return_idx R h1 hgt1 hend) hq'_lt ⟨hq'1, by omega, heq⟩

private theorem firstReturnIdx_eq_of_spec (R : List Bool) (h1 : 1 ≤ R.length)
    (hgt1 : (R.take 1).count false < (R.take 1).count true) (hend : R.count true ≤ R.count false)
    {p : ℕ} (hp1 : 1 ≤ p) (hplen : p ≤ R.length)
    (heq : (R.take p).count false = (R.take p).count true)
    (hmin : ∀ q, 1 ≤ q → q < p → (R.take q).count false < (R.take q).count true) :
    firstReturnIdx R h1 hgt1 hend = p := by
  rw [firstReturnIdx, Nat.find_eq_iff]
  exact ⟨⟨hp1, hplen, heq⟩, fun q hqp hbad ↦ Nat.lt_irrefl _ (hbad.2.2 ▸ hmin q hbad.1 hqp)⟩

attribute [local irreducible] firstCountFalseIdx firstReturnIdx

private theorem colPeak_drop_first_step_true {n : ℕ} {P : NorthEastDyckPath n} {j : Fin n}
    (hcol : ∃ y : Fin n, HasPeakAt P j y) :
    let m₁ := firstCountFalseIdx P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
    1 ≤ (P.1.steps.drop m₁).length ∧
      ((P.1.steps.drop m₁).take 1).count false < ((P.1.steps.drop m₁).take 1).count true ∧
      (P.1.steps.drop m₁).count true ≤ (P.1.steps.drop m₁).count false := by
  dsimp only
  obtain ⟨y, hpeak⟩ := hcol
  rw [hasPeakAt_iff] at hpeak
  have hlenP := dyck_length P
  have hcfP := dyck_count_false P
  have hctP := dyck_count_true P
  set m₁ := firstCountFalseIdx P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
  have hm₁ := firstCountFalseIdx_spec P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
  have hv1 := hpeak.1; have hv2 := hpeak.2.1
  rw [vertex_origin] at hv1 hv2
  have hcf1 : (P.1.steps.take (y.1 + j.1)).count false = j.1 := by
    have := congrArg Prod.fst hv1; dsimp only at this; omega
  have hcf2 : (P.1.steps.take (y.1 + j.1 + 1)).count false = j.1 := by
    have := congrArg Prod.fst hv2; dsimp only at this; omega
  have hm₁_le : m₁ ≤ y.1 + j.1 := by
    by_contra hgt; have := hm₁.2.2 (y.1 + j.1) (by omega); omega
  have hm₁_lt : m₁ < P.1.steps.length := by omega
  have hb_true : P.1.steps[m₁]'hm₁_lt = true := by
    cases hb : P.1.steps[m₁]'hm₁_lt
    · exfalso
      have htake1 : P.1.steps.take (m₁ + 1) = P.1.steps.take m₁ ++ [false] := by
        rw [List.take_succ_eq_append_getElem hm₁_lt, hb]
      have hle_sub := count_take_mono P.1.steps false (show m₁ + 1 ≤ y.1 + j.1 + 1 by omega)
      rw [htake1, List.count_append, hm₁.2.1, hcf2] at hle_sub
      simp at hle_sub
    · rfl
  have hdrop1 : (P.1.steps.drop m₁).take 1 = [true] := by
    have h1 := List.take_succ_eq_append_getElem (l := P.1.steps.drop m₁) (i := 0)
      (by simp [List.length_drop]; omega)
    simp only [List.take_zero, List.nil_append, List.getElem_drop, add_zero, hb_true] at h1
    exact h1
  have hm₁_cf : (P.1.steps.take m₁).count false = j.1 := hm₁.2.1
  have hdiag1 := (isAboveDiag_origin_iff P.1).mp P.2 m₁ hm₁.1
  have hsplit := P.1.steps.take_append_drop m₁
  have hcf_drop : (P.1.steps.drop m₁).count false = n - j.1 := by
    have : P.1.steps.count false =
        (P.1.steps.take m₁).count false + (P.1.steps.drop m₁).count false := by
      conv_lhs => rw [← hsplit, List.count_append]
    omega
  have hct_drop : (P.1.steps.drop m₁).count true = n - (P.1.steps.take m₁).count true := by
    have : P.1.steps.count true =
        (P.1.steps.take m₁).count true + (P.1.steps.drop m₁).count true := by
      conv_lhs => rw [← hsplit, List.count_append]
    omega
  refine ⟨by simp [List.length_drop]; omega, ?_, by omega⟩
  rw [hdrop1]; simp

private theorem colPeak_decompose_steps {n : ℕ} {P : NorthEastDyckPath n} {j : Fin n}
    (hcol : ∃ y : Fin n, HasPeakAt P j y) :
    let m₁ := firstCountFalseIdx P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
    let R := P.1.steps.drop m₁
    let hR := colPeak_drop_first_step_true hcol
    let p₀ := firstReturnIdx R hR.1 hR.2.1 hR.2.2
    let A := P.1.steps.take m₁
    let B := (R.drop 1).take (p₀ - 2)
    let C := R.drop p₀
    P.1.steps = A ++ [true] ++ B ++ [false] ++ C ∧
      B.count false = B.count true ∧
      (∀ m ≤ B.length, (B.take m).count false ≤ (B.take m).count true) ∧
      B.count false < n - j.1 ∧
      (A ++ C).count false = n - 1 - B.count false ∧
      (A ++ C).count true = n - 1 - B.count false ∧
      ∀ m ≤ (A ++ C).length, ((A ++ C).take m).count false ≤ ((A ++ C).take m).count true := by
  dsimp only
  have hlenP := dyck_length P
  have hcfP := dyck_count_false P
  have hctP := dyck_count_true P
  set m₁ := firstCountFalseIdx P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
  have hm₁ := firstCountFalseIdx_spec P.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
  set R := P.1.steps.drop m₁
  have hR := colPeak_drop_first_step_true hcol
  set p₀ := firstReturnIdx R hR.1 hR.2.1 hR.2.2
  have hp₀ := firstReturnIdx_spec R hR.1 hR.2.1 hR.2.2
  set A := P.1.steps.take m₁
  set B := (R.drop 1).take (p₀ - 2)
  set C := R.drop p₀
  have hR0 : R[0]'(by omega) = true := by
    have h1 := List.take_succ_eq_append_getElem (l := R) (i := 0) (by omega)
    have hgt1 := hR.2.1
    rw [h1] at hgt1
    cases hb : R[0]'(by omega) <;> rw [hb] at hgt1; simp at hgt1
  have hR_cons : R = true :: R.drop 1 := by
    have h1 := List.take_succ_eq_append_getElem (l := R) (i := 0) (by omega)
    have hsplitR := List.take_append_drop 1 R
    rw [h1, hR0] at hsplitR; exact hsplitR.symm
  have hRp : R[p₀ - 1]'(by omega) = false := by
    have htake : R.take p₀ = R.take (p₀ - 1) ++ [R[p₀ - 1]'(by omega)] := by
      conv_lhs => rw [show p₀ = (p₀ - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have hlt_prev := hp₀.2.2.2 (p₀ - 1) (by omega) (by omega)
    have heq_p := hp₀.2.2.1
    rw [htake, List.count_append, List.count_append] at heq_p
    cases hb : R[p₀ - 1]'(by omega) <;> rw [hb] at heq_p; simp at heq_p; omega
  have hR_take_p₀ : R.take p₀ = [true] ++ B ++ [false] := by
    have htake1 : R.take p₀ = R.take (p₀ - 1) ++ [false] := by
      conv_lhs => rw [show p₀ = (p₀ - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by omega), hRp]
    have htake2 : R.take (p₀ - 1) = [true] ++ B := by
      conv_lhs => rw [hR_cons, show p₀ - 1 = (p₀ - 2) + 1 by omega]
      rfl
    rw [htake1, htake2]
  have hP_eq : P.1.steps = A ++ [true] ++ B ++ [false] ++ C := by
    have hs1 : P.1.steps = A ++ R := (List.take_append_drop m₁ P.1.steps).symm
    have hs2 : R = R.take p₀ ++ C := (List.take_append_drop p₀ R).symm
    rw [hs1, hs2, hR_take_p₀]; simp [List.append_assoc]
  have hB_cnt : B.count false = B.count true := by
    have heq := hp₀.2.2.1
    rw [hR_take_p₀, List.count_append, List.count_append] at heq
    simp at heq; omega
  have hB_diag : ∀ m ≤ B.length, (B.take m).count false ≤ (B.take m).count true := by
    intro m hm
    have hlenB : B.length = p₀ - 2 := by
      simp only [B, List.length_take, List.length_drop]; omega
    have hlt := hp₀.2.2.2 (1 + m) (by omega) (by omega)
    have htake_m : R.take (1 + m) = [true] ++ B.take m := by
      conv_lhs => rw [hR_cons, show 1 + m = m + 1 by omega]
      simp [B, List.take_take, Nat.min_eq_left (show m ≤ p₀ - 2 by omega)]
    rw [htake_m, List.count_append] at hlt
    simp at hlt; omega
  have hcf_tot : P.1.steps.count false = j.1 + B.count false + 1 + C.count false := by
    conv_lhs => rw [hP_eq]
    simp only [List.count_append, hm₁.2.1]; simp
  have hct_tot : P.1.steps.count true = A.count true + 1 + B.count true + C.count true := by
    conv_lhs => rw [hP_eq]
    simp only [List.count_append]; simp
  have hAC_diag : ∀ m ≤ (A ++ C).length,
      ((A ++ C).take m).count false ≤ ((A ++ C).take m).count true := by
    intro m hm
    have hlenA : A.length = m₁ := List.length_take_of_le hm₁.1
    rcases le_or_gt m A.length with hmA | hmA
    · have htakeA : (A ++ C).take m = P.1.steps.take m := by
        rw [List.take_append_of_le_length hmA]
        simp [A, List.take_take, Nat.min_eq_left (show m ≤ m₁ by omega)]
      rw [htakeA]
      exact (isAboveDiag_origin_iff P.1).mp P.2 m (by omega)
    · set d := m - A.length
      have hd_le : d ≤ C.length := by rw [List.length_append] at hm; omega
      have htakeAC : (A ++ C).take m = A ++ C.take d := by
        rw [List.take_append, List.take_of_length_le (le_of_lt hmA)]
      have hlen_pref : (A ++ [true] ++ B ++ [false]).length + d ≤ P.1.steps.length := by
        have hlen_eq : P.1.steps.length = (A ++ [true] ++ B ++ [false]).length + C.length := by
          conv_lhs => rw [hP_eq, List.length_append]
        omega
      have htakeP : P.1.steps.take ((A ++ [true] ++ B ++ [false]).length + d) =
          A ++ [true] ++ B ++ [false] ++ C.take d := by
        conv_lhs => rw [hP_eq, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      have hdiag := (isAboveDiag_origin_iff P.1).mp P.2 _ hlen_pref
      rw [htakeP] at hdiag
      simp only [List.count_append, List.count_singleton] at hdiag
      simp at hdiag
      rw [htakeAC, List.count_append, List.count_append]
      omega
  have hAC_cf : (A ++ C).count false = n - 1 - B.count false := by
    rw [List.count_append, hm₁.2.1]; omega
  have hAC_ct : (A ++ C).count true = n - 1 - B.count false := by
    rw [List.count_append]; omega
  exact ⟨hP_eq, hB_cnt, hB_diag, by omega, hAC_cf, hAC_ct, hAC_diag⟩

private theorem colPeak_merge_endPoint {n : ℕ} (j : Fin n) (k : Fin (n - j.1))
    (Q₁ : NorthEastDyckPath (n - 1 - k.1)) (Q₂ : NorthEastDyckPath k.1) :
    let m₁ := firstCountFalseIdx Q₁.1.steps j.1
      (by rw [dyck_count_false]; have := k.2; omega)
    endPoint (0, 0) (Q₁.1.steps.take m₁ ++ [true] ++ Q₂.1.steps ++ [false] ++
      Q₁.1.steps.drop m₁) = ((n : ℤ), (n : ℤ)) := by
  dsimp only
  have hj_le : j.1 ≤ n - 1 - k.1 := by have := k.2; omega
  have hcf1 := dyck_count_false Q₁
  have hct1 := dyck_count_true Q₁
  have hcf2 := dyck_count_false Q₂
  have hct2 := dyck_count_true Q₂
  set m₁ := firstCountFalseIdx Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  have hAC := List.take_append_drop m₁ Q₁.1.steps
  rw [endPoint_origin]
  have hsf : (Q₁.1.steps.take m₁ ++ [true] ++ Q₂.1.steps ++ [false] ++
      Q₁.1.steps.drop m₁).count false = n := by
    simp only [List.count_append]
    have : (Q₁.1.steps.take m₁).count false + (Q₁.1.steps.drop m₁).count false = n - 1 - k.1 := by
      rw [← List.count_append, hAC]; exact hcf1
    simp; omega
  have hst : (Q₁.1.steps.take m₁ ++ [true] ++ Q₂.1.steps ++ [false] ++
      Q₁.1.steps.drop m₁).count true = n := by
    simp only [List.count_append]
    have : (Q₁.1.steps.take m₁).count true + (Q₁.1.steps.drop m₁).count true = n - 1 - k.1 := by
      rw [← List.count_append, hAC]; exact hct1
    simp; omega
  rw [hsf, hst]

private theorem colPeak_merge_aboveDiag {n : ℕ} (j : Fin n) (k : Fin (n - j.1))
    (Q₁ : NorthEastDyckPath (n - 1 - k.1)) (Q₂ : NorthEastDyckPath k.1) :
    let m₁ := firstCountFalseIdx Q₁.1.steps j.1
      (by rw [dyck_count_false]; have := k.2; omega)
    IsAboveDiag (⟨Q₁.1.steps.take m₁ ++ [true] ++ Q₂.1.steps ++ [false] ++ Q₁.1.steps.drop m₁,
      colPeak_merge_endPoint j k Q₁ Q₂⟩ : LatticePath (0, 0) ((n : ℤ), (n : ℤ))) := by
  dsimp only
  have hj_le : j.1 ≤ n - 1 - k.1 := by have := k.2; omega
  have hcf1 := dyck_count_false Q₁
  have hlen1 := dyck_length Q₁
  have hlen2 := dyck_length Q₂
  have hcf2 := dyck_count_false Q₂
  have hct2 := dyck_count_true Q₂
  set m₁ := firstCountFalseIdx Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  have hm₁ := firstCountFalseIdx_spec Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  have hdiagA := (isAboveDiag_origin_iff Q₁.1).mp Q₁.2 m₁ hm₁.1
  set A := Q₁.1.steps.take m₁
  set C := Q₁.1.steps.drop m₁
  have hAC : A ++ C = Q₁.1.steps := List.take_append_drop m₁ Q₁.1.steps
  have hlenA : A.length = m₁ := List.length_take_of_le hm₁.1
  have hlenC : C.length = Q₁.1.steps.length - m₁ := List.length_drop
  have hlenQ1 : Q₁.1.steps.length = m₁ + C.length := by
    conv_lhs => rw [← hAC, List.length_append, hlenA]
  rw [isAboveDiag_origin_iff]; intro m hm
  change ((A ++ [true] ++ Q₂.1.steps ++ [false] ++ C).take m).count false ≤
    ((A ++ [true] ++ Q₂.1.steps ++ [false] ++ C).take m).count true
  simp only [List.length_append, List.length_singleton, hlen2] at hm
  rw [hlenA] at hm
  rcases le_or_gt m m₁ with hm1 | hm1
  · have htake : (A ++ [true] ++ Q₂.1.steps ++ [false] ++ C).take m = Q₁.1.steps.take m := by
      simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by omega)]
      simp [A, List.take_take, Nat.min_eq_left hm1]
    rw [htake]; exact (isAboveDiag_origin_iff Q₁.1).mp Q₁.2 m (by omega)
  · rcases le_or_gt m (m₁ + 1 + 2 * k.1) with hm2 | hm2
    · set d := m - (m₁ + 1)
      have htake : (A ++ [true] ++ Q₂.1.steps ++ [false] ++ C).take m =
          A ++ [true] ++ Q₂.1.steps.take d := by
        simp only [List.append_assoc]
        rw [List.take_append, List.take_of_length_le (by omega), hlenA,
          show m - m₁ = d + 1 by omega]
        change A ++ ([true] ++ (Q₂.1.steps ++ ([false] ++ C)).take d) =
          A ++ ([true] ++ Q₂.1.steps.take d)
        rw [List.take_append_of_le_length (by omega)]
      rw [htake, List.count_append, List.count_append]
      have hdiag2 := (isAboveDiag_origin_iff Q₂.1).mp Q₂.2 d (by dsimp only [d]; omega)
      simp; omega
    · set d := m - (m₁ + 1 + 2 * k.1 + 1)
      have hlen_pref : (A ++ [true] ++ Q₂.1.steps ++ [false]).length = m₁ + 1 + 2 * k.1 + 1 := by
        simp [List.length_append, hlenA, hlen2]; omega
      have htake : (A ++ [true] ++ Q₂.1.steps ++ [false] ++ C).take m =
          A ++ [true] ++ Q₂.1.steps ++ [false] ++ C.take d := by
        rw [List.take_append, List.take_of_length_le (by rw [hlen_pref]; omega), hlen_pref]
      have htakeQ1 : Q₁.1.steps.take (m₁ + d) = A ++ C.take d := by
        conv_lhs => rw [← hAC, List.take_append, List.take_of_length_le (by rw [hlenA]; omega),
          hlenA, Nat.add_sub_cancel_left]
      have hdiag1 := (isAboveDiag_origin_iff Q₁.1).mp Q₁.2 (m₁ + d) (by
        dsimp only [d, m₁]; have := hlenQ1; dsimp only [C, m₁] at this; omega)
      rw [htakeQ1] at hdiag1
      simp only [List.count_append] at hdiag1
      rw [htake]; simp only [List.count_append, List.count_singleton]; simp; omega

private noncomputable def colPeakMergePath {n : ℕ} (j : Fin n) (k : Fin (n - j.1))
    (Q₁ : NorthEastDyckPath (n - 1 - k.1)) (Q₂ : NorthEastDyckPath k.1) :
    NorthEastDyckPath n :=
  let m₁ := firstCountFalseIdx Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  ⟨⟨Q₁.1.steps.take m₁ ++ [true] ++ Q₂.1.steps ++ [false] ++ Q₁.1.steps.drop m₁,
    colPeak_merge_endPoint j k Q₁ Q₂⟩, colPeak_merge_aboveDiag j k Q₁ Q₂⟩

private theorem colPeak_merge_hasPeakAt {n : ℕ} (j : Fin n) (k : Fin (n - j.1))
    (Q₁ : NorthEastDyckPath (n - 1 - k.1)) (Q₂ : NorthEastDyckPath k.1) :
    ∃ y : Fin n, HasPeakAt (colPeakMergePath j k Q₁ Q₂) j y := by
  have hj_le : j.1 ≤ n - 1 - k.1 := by have := k.2; omega
  have hcf1 := dyck_count_false Q₁
  have hcf2 := dyck_count_false Q₂
  set m₁ := firstCountFalseIdx Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  have hm₁ := firstCountFalseIdx_spec Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
  set A := Q₁.1.steps.take m₁
  set C := Q₁.1.steps.drop m₁
  let P : NorthEastDyckPath n := colPeakMergePath j k Q₁ Q₂
  change ∃ y : Fin n, HasPeakAt P j y
  let mid := [true] ++ Q₂.1.steps ++ [false]
  have hmid_cf : 1 ≤ mid.count false := by simp [mid, hcf2]
  set r₀ := firstCountFalseIdx mid 1 hmid_cf
  have hr₀ := firstCountFalseIdx_spec mid 1 hmid_cf
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0; have hz : r₀ = 0 := by omega
    have h0' := hr₀.2.1; change (mid.take r₀).count false = 1 at h0'
    rw [hz] at h0'; simp at h0'
  have hprev_cf : (mid.take (r₀ - 1)).count false = 0 := by
    have := hr₀.2.2 (r₀ - 1) (by omega); omega
  have hprev_ct : (mid.take (r₀ - 1)).count true = r₀ - 1 := by
    have hlen_t : (mid.take (r₀ - 1)).length = r₀ - 1 := List.length_take_of_le (by omega)
    have hsum := length_bool_eq_count (mid.take (r₀ - 1))
    omega
  have hr₀_step : mid[r₀ - 1]'(by omega) = false := by
    have htake : mid.take r₀ = mid.take (r₀ - 1) ++ [mid[r₀ - 1]'(by omega)] := by
      conv_lhs => rw [show r₀ = (r₀ - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have heq := hr₀.2.1
    rw [htake, List.count_append, hprev_cf] at heq
    cases hb : mid[r₀ - 1]'(by omega) <;> rw [hb] at heq; simp at heq
  have hr₀_ge2 : 2 ≤ r₀ := by
    by_contra hlt2
    have hr₀1 : r₀ = 1 := by omega
    have h0 := hr₀_step
    simp only [hr₀1, Nat.sub_self] at h0
    cases h0
  have hprev2_step : mid[r₀ - 2]'(by omega) = true := by
    have htake : mid.take (r₀ - 1) = mid.take (r₀ - 2) ++ [mid[r₀ - 2]'(by omega)] := by
      conv_lhs => rw [show r₀ - 1 = (r₀ - 2) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have heq := hprev_cf
    rw [htake, List.count_append] at heq
    cases hb : mid[r₀ - 2]'(by omega) <;> rw [hb] at heq; simp at heq
  have hlenA : A.length = m₁ := List.length_take_of_le hm₁.1
  have hP_steps : P.1.steps = A ++ (mid ++ C) := by
    simp [P, colPeakMergePath, A, C, m₁, mid, List.append_assoc]
  have hlenP : P.1.steps.length = m₁ + mid.length + C.length := by
    rw [hP_steps, List.length_append, List.length_append, hlenA]; omega
  have htake_r₀ : P.1.steps.take (m₁ + r₀) = A ++ mid.take r₀ := by
    rw [hP_steps, List.take_append, List.take_of_length_le (by omega), hlenA,
      Nat.add_sub_cancel_left, List.take_append_of_le_length hr₀.1]
  have hmid_take_r₀ : mid.take r₀ = mid.take (r₀ - 2) ++ [true, false] := by
    have h1 : mid.take r₀ = mid.take (r₀ - 1) ++ [false] := by
      conv_lhs => rw [show r₀ = (r₀ - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by omega), hr₀_step]
    have h2 : mid.take (r₀ - 1) = mid.take (r₀ - 2) ++ [true] := by
      conv_lhs => rw [show r₀ - 1 = (r₀ - 2) + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by omega), hprev2_step]
    rw [h1, h2, List.append_assoc]; rfl
  have hprev2_cf : (mid.take (r₀ - 2)).count false = 0 := by
    have hle := count_take_mono mid false (show r₀ - 2 ≤ r₀ - 1 by omega); omega
  have hprev2_ct : (mid.take (r₀ - 2)).count true = r₀ - 2 := by
    have hlen_t : (mid.take (r₀ - 2)).length = r₀ - 2 := List.length_take_of_le (by omega)
    have hsum := length_bool_eq_count (mid.take (r₀ - 2))
    omega
  have hy_lt : A.count true + (r₀ - 2) < n := by
    have hct_le : (P.1.steps.take (m₁ + r₀)).count true ≤ P.1.steps.count true :=
      (List.take_sublist _ _).count_le true
    have hctP := dyck_count_true P
    rw [htake_r₀, hmid_take_r₀, List.count_append, List.count_append, hprev2_ct] at hct_le
    simp at hct_le; omega
  let y : Fin n := ⟨A.count true + (r₀ - 2), hy_lt⟩
  refine ⟨y, ?_⟩
  rw [hasPeakAt_iff]
  have hm₁_eq : m₁ = A.count true + j.1 := by
    have hsum := length_bool_eq_count A
    rw [hlenA, hm₁.2.1] at hsum; omega
  have hyj : y.1 + j.1 = m₁ + (r₀ - 2) := by dsimp [y]; omega
  have htake0 : P.1.steps.take (m₁ + (r₀ - 2)) = A ++ mid.take (r₀ - 2) := by
    rw [hP_steps, List.take_append, List.take_of_length_le (by omega), hlenA,
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
  have htake1 : P.1.steps.take (m₁ + (r₀ - 2) + 1) = A ++ mid.take (r₀ - 2) ++ [true] := by
    have hstep1 : m₁ + (r₀ - 2) + 1 = m₁ + (r₀ - 1) := by omega
    have h2 : mid.take (r₀ - 1) = mid.take (r₀ - 2) ++ [true] := by
      conv_lhs => rw [show r₀ - 1 = (r₀ - 2) + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by omega), hprev2_step]
    rw [hstep1, hP_steps, List.take_append, List.take_of_length_le (by omega), hlenA,
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega), h2, List.append_assoc]
  have htake2 : P.1.steps.take (m₁ + (r₀ - 2) + 2) = A ++ mid.take (r₀ - 2) ++ [true, false] := by
    rw [show m₁ + (r₀ - 2) + 2 = m₁ + r₀ by omega, htake_r₀, hmid_take_r₀, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hyj, vertex_origin, htake0, List.count_append, List.count_append, hm₁.2.1, hprev2_cf,
      hprev2_ct]
    dsimp [y]
  · rw [hyj, vertex_origin, htake1, List.count_append, List.count_append,
      List.count_append, List.count_append, hm₁.2.1, hprev2_cf, hprev2_ct]
    dsimp [y]; simp
  · rw [hyj, vertex_origin, htake2, List.count_append, List.count_append,
      List.count_append, List.count_append, hm₁.2.1, hprev2_cf, hprev2_ct]
    have htf : ([true, false] : List Bool).count false = 1 := by decide
    have htt : ([true, false] : List Bool).count true = 1 := by decide
    rw [htf, htt]; dsimp [y]

private noncomputable def colPeakSplitFn {n : ℕ} (j : Fin n)
    (P : {P : NorthEastDyckPath n // ∃ y : Fin n, HasPeakAt P j y}) :
    Σ k : Fin (n - j.1), NorthEastDyckPath (n - 1 - k.1) × NorthEastDyckPath k.1 :=
  have hd := colPeak_decompose_steps P.2
  let m₁ := firstCountFalseIdx P.1.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
  let R := P.1.1.steps.drop m₁
  let hR := colPeak_drop_first_step_true P.2
  let p₀ := firstReturnIdx R hR.1 hR.2.1 hR.2.2
  let A := P.1.1.steps.take m₁
  let B := (R.drop 1).take (p₀ - 2)
  let C := R.drop p₀
  have hB_cnt : B.count false = B.count true := hd.2.1
  have hAC_cf : (A ++ C).count false = n - 1 - B.count false := hd.2.2.2.2.1
  have hAC_ct : (A ++ C).count true = n - 1 - B.count false := hd.2.2.2.2.2.1
  ⟨⟨B.count false, hd.2.2.2.1⟩,
    ⟨⟨A ++ C, by
        rw [endPoint_origin]
        exact Prod.ext (congrArg (fun m : ℕ ↦ (m : ℤ)) hAC_cf)
          (congrArg (fun m : ℕ ↦ (m : ℤ)) hAC_ct)⟩,
      by rw [isAboveDiag_origin_iff]; exact hd.2.2.2.2.2.2⟩,
    ⟨⟨B, by
        rw [endPoint_origin]
        exact Prod.ext rfl (congrArg (fun m : ℕ ↦ (m : ℤ)) hB_cnt.symm)⟩,
      by rw [isAboveDiag_origin_iff]; exact hd.2.2.1⟩⟩

private theorem sigma_prod_ext {α : Type*} {P Q : α → Type*}
    {x y : Σ a, P a × Q a} (h1 : x.1 = y.1)
    (h2 : x.2.1 ≍ y.2.1) (h3 : x.2.2 ≍ y.2.2) :
    x = y := by
  rcases x with ⟨a, p₁, q₁⟩; rcases y with ⟨b, p₂, q₂⟩
  dsimp only at h1 h2 h3; subst h1; cases h2; cases h3; rfl

private theorem northEastDyckPath_heq {m₁ m₂ : ℕ} {P₁ : NorthEastDyckPath m₁}
    {P₂ : NorthEastDyckPath m₂} (hm : m₁ = m₂) (hsteps : P₁.1.steps = P₂.1.steps) :
    P₁ ≍ P₂ := by
  subst hm; exact heq_of_eq (Subtype.ext (LatticePath.ext hsteps))

/-- Column-`j` peak-splitting bijection (Theorem 4.1):
size-`n` Dyck paths with a peak in column `j` correspond bijectively to pairs of Dyck paths of
sizes `n - 1 - k` and `k` for `0 ≤ k < n - j`. -/
private noncomputable def colPeakSplitEquiv {n : ℕ} (j : Fin n) :
    {P : NorthEastDyckPath n // ∃ y : Fin n, HasPeakAt P j y} ≃
      Σ k : Fin (n - j.1), NorthEastDyckPath (n - 1 - k.1) × NorthEastDyckPath k.1 where
  toFun := colPeakSplitFn j
  invFun x := ⟨colPeakMergePath j x.1 x.2.1 x.2.2, colPeak_merge_hasPeakAt j x.1 x.2.1 x.2.2⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply LatticePath.ext
    dsimp only [colPeakSplitFn, colPeakMergePath]
    have hd := colPeak_decompose_steps P.2
    set m₁ := firstCountFalseIdx P.1.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)
    set R := P.1.1.steps.drop m₁
    have hR := colPeak_drop_first_step_true P.2
    set p₀ := firstReturnIdx R hR.1 hR.2.1 hR.2.2
    set A := P.1.1.steps.take m₁
    set B := (R.drop 1).take (p₀ - 2)
    set C := R.drop p₀
    have hAC_hj : j.1 ≤ (A ++ C).count false := by
      have h1 : B.count false < n - j.1 := hd.2.2.2.1
      have h2 : (A ++ C).count false = n - 1 - B.count false := hd.2.2.2.2.1
      omega
    have hm₁_eq : firstCountFalseIdx (A ++ C) j.1 hAC_hj = m₁ :=
      firstCountFalseIdx_append P.1.1.steps C j.1 _ hAC_hj
    have hlenA : A.length = m₁ := List.length_take_of_le
      (firstCountFalseIdx_spec P.1.1.steps j.1 (by rw [dyck_count_false]; exact le_of_lt j.2)).1
    have htakeA : (A ++ C).take (firstCountFalseIdx (A ++ C) j.1 hAC_hj) = A := by
      rw [hm₁_eq, List.take_append_of_le_length hlenA.ge, List.take_of_length_le hlenA.le]
    have hdropC : (A ++ C).drop (firstCountFalseIdx (A ++ C) j.1 hAC_hj) = C := by
      rw [hm₁_eq, List.drop_append, List.drop_of_length_le hlenA.le, hlenA, Nat.sub_self,
        List.drop_zero, List.nil_append]
    rw [htakeA, hdropC]
    exact hd.1.symm
  right_inv x := by
    rcases x with ⟨k, Q₁, Q₂⟩
    set m₁ := firstCountFalseIdx Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)
    set A := Q₁.1.steps.take m₁
    set C := Q₁.1.steps.drop m₁
    set s := A ++ [true] ++ Q₂.1.steps ++ [false] ++ C
    let P : {P : NorthEastDyckPath n // ∃ y : Fin n, HasPeakAt P j y} :=
      ⟨colPeakMergePath j k Q₁ Q₂, colPeak_merge_hasPeakAt j k Q₁ Q₂⟩
    have hP_steps : P.1.1.steps = s := rfl
    have hs_hj : j.1 ≤ s.count false := by
      have h := dyck_count_false P.1; rw [hP_steps] at h; omega
    have hm₁_s : firstCountFalseIdx s j.1 hs_hj = m₁ := by
      have heq : s = A ++ ([true] ++ Q₂.1.steps ++ [false] ++ C) := by
        simp [s, List.append_assoc]
      have h1 := firstCountFalseIdx_append Q₁.1.steps ([true] ++ Q₂.1.steps ++ [false] ++ C) j.1
        (by rw [dyck_count_false]; have := k.2; omega)
        (by rw [← heq]; exact hs_hj)
      simpa only [heq] using h1
    have hlenA : A.length = m₁ := List.length_take_of_le
      (firstCountFalseIdx_spec Q₁.1.steps j.1 (by rw [dyck_count_false]; have := k.2; omega)).1
    have hdrop_s : s.drop (firstCountFalseIdx s j.1 hs_hj) =
        [true] ++ Q₂.1.steps ++ [false] ++ C := by
      rw [hm₁_s]
      simp only [s, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le hlenA.le, hlenA, Nat.sub_self,
        List.drop_zero, List.nil_append]
    have hlen2 := dyck_length Q₂
    have hcf2 := dyck_count_false Q₂
    have hct2 := dyck_count_true Q₂
    set R := s.drop (firstCountFalseIdx s j.1 hs_hj)
    have hR := colPeak_drop_first_step_true P.2
    have hp₀_s : firstReturnIdx R hR.1 hR.2.1 hR.2.2 = 2 * k.1 + 2 := by
      refine firstReturnIdx_eq_of_spec R hR.1 hR.2.1 hR.2.2 (by omega)
        (by rw [hdrop_s]; simp [List.length_append, hlen2]) ?_ fun q hq1 hqp ↦ ?_
      · rw [hdrop_s]
        have htake : ([true] ++ Q₂.1.steps ++ [false] ++ C).take (2 * k.1 + 2) =
            [true] ++ Q₂.1.steps ++ [false] := by
          rw [List.take_append_of_le_length (by simp [List.length_append, hlen2]),
            List.take_of_length_le (by simp [List.length_append, hlen2])]
        rw [htake]; simp [List.count_append, hcf2, hct2]
      · rw [hdrop_s]
        rcases eq_or_lt_of_le hq1 with rfl | hq2
        · simp
        · have htake : ([true] ++ Q₂.1.steps ++ [false] ++ C).take q =
              [true] ++ Q₂.1.steps.take (q - 1) := by
            simp only [List.append_assoc]
            rw [show q = (q - 1) + 1 by omega, List.singleton_append, List.take_cons,
              List.take_append_of_le_length (by omega), List.singleton_append]
            omega
          rw [htake, List.count_append]
          have hdiag2 := (isAboveDiag_origin_iff Q₂.1).mp Q₂.2 (q - 1) (by omega)
          simp; omega
    have hB_eq : (R.drop 1).take (firstReturnIdx R hR.1 hR.2.1 hR.2.2 - 2) = Q₂.1.steps := by
      rw [hp₀_s, hdrop_s]
      simp only [List.append_assoc]
      change (Q₂.1.steps ++ ([false] ++ C)).take (2 * k.1 + 2 - 2) = Q₂.1.steps
      rw [show 2 * k.1 + 2 - 2 = 2 * k.1 by omega,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hC_eq : R.drop (firstReturnIdx R hR.1 hR.2.1 hR.2.2) = C := by
      rw [hp₀_s, hdrop_s]
      have hlen_p : ([true] ++ Q₂.1.steps ++ [false]).length = 2 * k.1 + 2 := by
        simp [List.length_append, hlen2]
      rw [List.drop_append, List.drop_of_length_le hlen_p.le, hlen_p, Nat.sub_self,
        List.drop_zero, List.nil_append]
    have hA_eq : s.take (firstCountFalseIdx s j.1 hs_hj) = A := by
      rw [hm₁_s]
      simp only [s, List.append_assoc]
      rw [List.take_append_of_le_length hlenA.ge, List.take_of_length_le hlenA.le]
    have hk_eq : (colPeakSplitFn j P).1 = k := by
      apply Fin.ext
      dsimp only [colPeakSplitFn]
      change ((R.drop 1).take (firstReturnIdx R hR.1 hR.2.1 hR.2.2 - 2)).count false = k.1
      rw [hB_eq, hcf2]
    refine sigma_prod_ext hk_eq
      (northEastDyckPath_heq (by rw [hk_eq]) ?_)
      (northEastDyckPath_heq (by rw [hk_eq]) ?_)
    · dsimp only [colPeakSplitFn]
      change s.take (firstCountFalseIdx s j.1 hs_hj) ++
        R.drop (firstReturnIdx R hR.1 hR.2.1 hR.2.2) = Q₁.1.steps
      rw [hA_eq, hC_eq]
      exact List.take_append_drop m₁ Q₁.1.steps
    · dsimp only [colPeakSplitFn]
      exact hB_eq

/-- Theorem 4.1 (Catalan convolution form, `lucky.tex:548-553`): the number of weakly-decreasing
parking functions of length `n` where spot `j` (or car `j`) is lucky equals
`∑ k ∈ Finset.range (n - j.1), catalan (n - 1 - k) * catalan k`. -/
theorem weaklyDecLuckySpotCount_eq_sum_catalan (n : ℕ) (j : Fin n) :
    weaklyDecLuckySpotCount n j =
      ∑ k ∈ Finset.range (n - j.1), catalan (n - 1 - k) * catalan k := by
  have hcard :
      weaklyDecLuckySpotCount n j =
        Fintype.card {P : NorthEastDyckPath n // ∃ y : Fin n, HasPeakAt P j y} := by
    rw [weaklyDecLuckySpotCount_def]
    refine Finset.card_bij
      (fun x hx ↦ ⟨(dyckEquivWeaklyDecPF n).symm ⟨x, (Finset.mem_filter.mp hx).1⟩, by
        obtain ⟨i, hl, hxi⟩ := (isLuckySpot_iff_exists_isLuckyCar x j).mp
          (Finset.mem_filter.mp hx).2
        refine ⟨i.rev, (hasPeakAt_iff_weaklyDec _ i j).mpr ?_⟩
        have happly : (dyckEquivWeaklyDecPF n
            ((dyckEquivWeaklyDecPF n).symm ⟨x, (Finset.mem_filter.mp hx).1⟩)).1 = x :=
          congrArg Subtype.val ((dyckEquivWeaklyDecPF n).apply_symm_apply _)
        rw [happly]
        exact ⟨hxi, fun r hr hreq ↦
          ((isLuckyCar_iff_of_mem_weaklyDec (Finset.mem_filter.mp hx).1 i).mp hl r hr)
            (hreq.trans hxi.symm)⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by
        have h1 : (dyckEquivWeaklyDecPF n).symm ⟨x₁, _⟩ =
            (dyckEquivWeaklyDecPF n).symm ⟨x₂, _⟩ := congrArg Subtype.val h
        exact congrArg Subtype.val ((dyckEquivWeaklyDecPF n).symm.injective h1))
      (fun P _ ↦ ⟨(dyckEquivWeaklyDecPF n P.1).1, Finset.mem_filter.mpr
        ⟨(dyckEquivWeaklyDecPF n P.1).2, by
          obtain ⟨y, hy⟩ := P.2
          have hy' : HasPeakAt P.1 j y.rev.rev := by rwa [Fin.rev_rev]
          obtain ⟨hxi, hprev⟩ := (hasPeakAt_iff_weaklyDec P.1 y.rev j).mp hy'
          refine (isLuckySpot_iff_exists_isLuckyCar _ j).mpr ⟨y.rev, ?_, hxi⟩
          exact (isLuckyCar_iff_of_mem_weaklyDec (dyckEquivWeaklyDecPF n P.1).2 y.rev).mpr
            fun r hr hreq ↦ hprev r hr (hreq.trans hxi)⟩,
        Subtype.ext ((dyckEquivWeaklyDecPF n).symm_apply_apply P.1)⟩)
  rw [hcard, Fintype.card_congr (colPeakSplitEquiv j), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range fun k ↦
      Fintype.card (NorthEastDyckPath (n - 1 - k) × NorthEastDyckPath k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, card_northEastDyckPath, card_northEastDyckPath]

/-- Theorem 4.1 (central-binomial rational form, `Eq. (5)`, `lucky.tex:548-553`):
`(weaklyDecLuckySpotCount n j : ℚ)` expressed in terms of central binomial coefficients. -/
theorem weaklyDecLuckySpotCount_eq_sum_centralBinom_rat (n : ℕ) (j : Fin n) :
    (weaklyDecLuckySpotCount n j : ℚ) =
      ∑ k ∈ Finset.range (n - j.1),
        (1 / (((n - k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ))) *
          (((2 * (n - 1 - k)).choose (n - 1 - k) : ℚ) * ((2 * k).choose k : ℚ)) := by
  rw [weaklyDecLuckySpotCount_eq_sum_catalan, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < n - j.1 := Finset.mem_range.mp hk
  have h1 : (n - k) * catalan (n - 1 - k) = (2 * (n - 1 - k)).choose (n - 1 - k) := by
    have h := succ_mul_catalan_eq_centralBinom (n - 1 - k)
    rw [show n - 1 - k + 1 = n - k by omega, Nat.centralBinom_eq_two_mul_choose] at h
    exact h
  have h2 : (k + 1) * catalan k = (2 * k).choose k := by
    have h := succ_mul_catalan_eq_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact h
  have hq1 : ((n - k : ℕ) : ℚ) * (catalan (n - 1 - k) : ℚ) =
      ((2 * (n - 1 - k)).choose (n - 1 - k) : ℚ) := by exact_mod_cast h1
  have hq2 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = ((2 * k).choose k : ℚ) := by exact_mod_cast h2
  have hne1 : ((n - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul, ← hq1, ← hq2]
  field_simp [hne1, hne2]

end ColPeakSplit

/-! ### 4. Total Lucky Spots and Expected Number of Lucky Cars/Spots (Theorem 4.2) -/

section Expectation

/-- Twice the total number of lucky spots across all weakly-decreasing parking functions of
length `n ≥ 1` equals `(n + 1) * catalan n`. -/
theorem two_mul_sum_card_luckySpots_weaklyDec {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ x ∈ weaklyDecParkingFunctions n, (luckySpots x).card = (n + 1) * catalan n := by
  have hdouble :
      ∑ x ∈ weaklyDecParkingFunctions n, (luckySpots x).card =
        ∑ j : Fin n, weaklyDecLuckySpotCount n j := by
    simp only [luckySpots_def, Finset.card_filter, weaklyDecLuckySpotCount_def]
    rw [Finset.sum_comm]
  rw [hdouble]
  simp only [weaklyDecLuckySpotCount_eq_sum_catalan]
  rw [Fin.sum_univ_eq_sum_range fun j ↦
    ∑ k ∈ Finset.range (n - j), catalan (n - 1 - k) * catalan k]
  have hswap :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), catalan (n - 1 - k) * catalan k) =
        ∑ k ∈ Finset.range n, (n - k) * (catalan (n - 1 - k) * catalan k) := by
    have hite :
        ∀ j ∈ Finset.range n,
          (∑ k ∈ Finset.range (n - j), catalan (n - 1 - k) * catalan k) =
            ∑ k ∈ Finset.range n, if j < n - k then catalan (n - 1 - k) * catalan k else 0 := by
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      have hsub : n - j ≤ n := Nat.sub_le n j
      rw [← Finset.sum_range_add_sum_Ico _ hsub]
      have ha :
          ∑ k ∈ Finset.range (n - j),
            (if j < n - k then catalan (n - 1 - k) * catalan k else 0) =
          ∑ k ∈ Finset.range (n - j), catalan (n - 1 - k) * catalan k :=
        Finset.sum_congr rfl fun k hk ↦
          ite_eq_left (by have := Finset.mem_range.mp hk; omega)
      have hb :
          ∑ k ∈ Finset.Ico (n - j) n,
            (if j < n - k then catalan (n - 1 - k) * catalan k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          ite_eq_right (by have := (Finset.mem_Ico.mp hk).1; omega)
      rw [ha, hb, add_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hsub : n - k ≤ n := Nat.sub_le n k
    rw [← Finset.sum_range_add_sum_Ico _ hsub]
    have ha :
        ∑ j ∈ Finset.range (n - k),
          (if j < n - k then catalan (n - 1 - k) * catalan k else 0) =
        (n - k) * (catalan (n - 1 - k) * catalan k) := by
      have heq :
          ∑ j ∈ Finset.range (n - k),
            (if j < n - k then catalan (n - 1 - k) * catalan k else 0) =
          ∑ _ ∈ Finset.range (n - k), catalan (n - 1 - k) * catalan k :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
      rw [heq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hb :
        ∑ j ∈ Finset.Ico (n - k) n,
          (if j < n - k then catalan (n - 1 - k) * catalan k else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right (by have := (Finset.mem_Ico.mp hj).1; omega)
    rw [ha, hb, add_zero]
  rw [hswap]
  have hrefl :
      (∑ k ∈ Finset.range n, (n - k) * (catalan (n - 1 - k) * catalan k)) =
        ∑ k ∈ Finset.range n, (k + 1) * (catalan (n - 1 - k) * catalan k) := by
    rw [← Finset.sum_range_reflect
      (fun k ↦ (n - k) * (catalan (n - 1 - k) * catalan k)) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have h1 : n - (n - 1 - k) = k + 1 := by omega
    have h2 : n - 1 - (n - 1 - k) = k := by omega
    rw [h1, h2, mul_comm (catalan k)]
  have htwo :
      2 * ∑ k ∈ Finset.range n, (n - k) * (catalan (n - 1 - k) * catalan k) =
        ∑ k ∈ Finset.range n, (n + 1) * (catalan (n - 1 - k) * catalan k) := by
    calc 2 * ∑ k ∈ Finset.range n, (n - k) * (catalan (n - 1 - k) * catalan k)
        = (∑ k ∈ Finset.range n, (n - k) * (catalan (n - 1 - k) * catalan k)) +
            ∑ k ∈ Finset.range n, (k + 1) * (catalan (n - 1 - k) * catalan k) := by
          rw [two_mul]; congr 1
      _ = ∑ k ∈ Finset.range n,
            ((n - k) * (catalan (n - 1 - k) * catalan k) +
              (k + 1) * (catalan (n - 1 - k) * catalan k)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.range n, (n + 1) * (catalan (n - 1 - k) * catalan k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hklt : k < n := Finset.mem_range.mp hk
          rw [← add_mul, show n - k + (k + 1) = n + 1 by omega]
  rw [htwo, ← Finset.mul_sum]
  congr 1
  have hcat : catalan n = ∑ k ∈ Finset.range n, catalan k * catalan (n - 1 - k) := by
    have h := catalan_succ' (n - 1)
    rw [show n - 1 + 1 = n by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ catalan x * catalan y) (n - 1),
      Nat.succ_eq_add_one, show n - 1 + 1 = n by omega] at h
    exact h
  rw [hcat]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Total number of lucky spots across all weakly-decreasing parking functions of length `n ≥ 1`
equals `(2 * n).choose n / 2`. -/
theorem sum_card_luckySpots_weaklyDec {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ weaklyDecParkingFunctions n, (luckySpots x).card = (2 * n).choose n / 2 := by
  have h2 := two_mul_sum_card_luckySpots_weaklyDec hn
  have hcb := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at hcb
  omega

/-- Rational total number of lucky spots across all weakly-decreasing parking functions of
length `n ≥ 1`: `(1 / 2 : ℚ) * ((2 * n).choose n : ℚ)`. -/
theorem sum_card_luckySpots_weaklyDec_rat {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ weaklyDecParkingFunctions n, ((luckySpots x).card : ℚ)) =
      (1 / 2 : ℚ) * ((2 * n).choose n : ℚ) := by
  have h2 := two_mul_sum_card_luckySpots_weaklyDec hn
  have hcb := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at hcb
  have hq : (2 : ℚ) * (∑ x ∈ weaklyDecParkingFunctions n, ((luckySpots x).card : ℚ)) =
      ((2 * n).choose n : ℚ) := by
    have hnat : 2 * ∑ x ∈ weaklyDecParkingFunctions n, (luckySpots x).card = (2 * n).choose n := by
      omega
    exact_mod_cast hnat
  linarith

/-- Theorem 4.2: for `1 ≤ n`, the expected number of lucky spots
for a uniform weakly-decreasing parking function of length `n` is `(n + 1) / 2`. -/
theorem expectation_luckySpots_weaklyDec {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ weaklyDecParkingFunctions n, ((luckySpots x).card : ℚ)) /
        ((weaklyDecParkingFunctions n).card : ℚ) =
      ((n : ℚ) + 1) / 2 := by
  rw [← Nat.cast_sum, card_weaklyDecParkingFunctions]
  have h2 : (2 : ℚ) * ((∑ x ∈ weaklyDecParkingFunctions n, (luckySpots x).card : ℕ) : ℚ) =
      ((n : ℚ) + 1) * (catalan n : ℚ) := by
    have hnat := two_mul_sum_card_luckySpots_weaklyDec hn
    exact_mod_cast hnat
  have hpos : 0 < catalan n := by
    have hcb := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb
    have hch : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    nlinarith
  have hcat_pos : (catalan n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp [hcat_pos]
  linarith

/-- Theorem 4.2 for lucky cars: for `1 ≤ n`, the expected number of lucky cars for a uniform
weakly-decreasing parking function of length `n` is `(n + 1) / 2`. -/
theorem expectation_luckyCars_weaklyDec {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ weaklyDecParkingFunctions n, ((luckyCars x).card : ℚ)) /
        ((weaklyDecParkingFunctions n).card : ℚ) =
      ((n : ℚ) + 1) / 2 := by
  simp only [card_luckyCars_eq_card_luckySpots]
  exact expectation_luckySpots_weaklyDec hn

end Expectation

/-! ### 5. Narayana Enumeration of Weakly-Decreasing Parking Functions (Remark 4.1) -/

section NarayanaWeaklyDec

/-- For any size-`n` Dyck path `P`, its number of peaks `peakCount P` equals the number of lucky
cars in the corresponding weakly-decreasing parking function `dyckEquivWeaklyDecPF n P`. -/
theorem peakCount_eq_card_luckyCars_dyckEquivWeaklyDecPF {n : ℕ} (P : NorthEastDyckPath n) :
    peakCount P = (luckyCars (dyckEquivWeaklyDecPF n P).1).card := by
  rw [peakCount_def, peakFinset_def]
  refine Finset.card_bij (fun p _ ↦ p.2.rev) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun i hi ↦ ?_)
  · have hpk : HasPeakAt P p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hpk' : HasPeakAt P p.1 p.2.rev.rev := by simpa [Fin.rev_rev] using hpk
    obtain ⟨hxi, hprev⟩ := (hasPeakAt_iff_weaklyDec P p.2.rev p.1).mp hpk'
    rw [mem_luckyCars]
    exact (isLuckyCar_iff_of_mem_weaklyDec (dyckEquivWeaklyDecPF n P).2 p.2.rev).mpr
      fun r hr hreq ↦ hprev r hr (hreq.trans hxi)
  · have hy : p₁.2 = p₂.2 := by simpa [Fin.rev_rev] using congrArg Fin.rev heq
    have hpk₁ : HasPeakAt P p₁.1 p₁.2.rev.rev := by
      simpa [Fin.rev_rev] using (Finset.mem_filter.mp hp₁).2
    have hpk₂ : HasPeakAt P p₂.1 p₂.2.rev.rev := by
      simpa [Fin.rev_rev] using (Finset.mem_filter.mp hp₂).2
    have hx₁ := ((hasPeakAt_iff_weaklyDec P p₁.2.rev p₁.1).mp hpk₁).1
    have hx₂ := ((hasPeakAt_iff_weaklyDec P p₂.2.rev p₂.1).mp hpk₂).1
    rw [heq] at hx₁
    exact Prod.ext (hx₁.symm.trans hx₂) hy
  · rw [mem_luckyCars] at hi
    have hprev := (isLuckyCar_iff_of_mem_weaklyDec (dyckEquivWeaklyDecPF n P).2 i).mp hi
    have hpk := (hasPeakAt_iff_weaklyDec P i ((dyckEquivWeaklyDecPF n P).1 i)).mpr
      ⟨rfl, fun r hr heq ↦ hprev r hr heq⟩
    exact ⟨((dyckEquivWeaklyDecPF n P).1 i, i.rev),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk⟩, Fin.rev_rev i⟩

/-- **Remark 4.1 (Narayana numbers, weakly-decreasing lucky-car form)**: the number of
weakly-decreasing parking functions of length `n` with exactly `k` lucky cars equals
`PaperLib.Nat.narayanaNumber n k`. -/
theorem card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana (n k : ℕ) :
    ((weaklyDecParkingFunctions n).filter fun x ↦ (luckyCars x).card = k).card =
      PaperLib.Nat.narayanaNumber n k := by
  have heq := Finset.card_bij
    (s := Finset.univ.filter fun P : NorthEastDyckPath n ↦ peakCount P = k)
    (t := (weaklyDecParkingFunctions n).filter fun x ↦ (luckyCars x).card = k)
    (fun P _ ↦ (dyckEquivWeaklyDecPF n P).1)
    (fun P hP ↦ Finset.mem_filter.mpr ⟨(dyckEquivWeaklyDecPF n P).2, by
      rw [← peakCount_eq_card_luckyCars_dyckEquivWeaklyDecPF]
      exact (Finset.mem_filter.mp hP).2⟩)
    (fun P₁ _ P₂ _ h ↦ (dyckEquivWeaklyDecPF n).injective (Subtype.ext h))
    (fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxmem, hxcard⟩
      refine ⟨(dyckEquivWeaklyDecPF n).symm ⟨x, hxmem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [peakCount_eq_card_luckyCars_dyckEquivWeaklyDecPF]
        simpa using hxcard
      · exact congrArg Subtype.val ((dyckEquivWeaklyDecPF n).apply_symm_apply ⟨x, hxmem⟩))
  rw [← heq, card_northEastDyckPath_peaks_eq_narayana]

/-- **Remark 4.1 (Narayana numbers, weakly-decreasing lucky-spot form)**: the number of
weakly-decreasing parking functions of length `n` with exactly `k` lucky spots equals
`PaperLib.Nat.narayanaNumber n k`. -/
theorem card_weaklyDecParkingFunctions_filter_luckySpots_eq_narayana (n k : ℕ) :
    ((weaklyDecParkingFunctions n).filter fun x ↦ (luckySpots x).card = k).card =
      PaperLib.Nat.narayanaNumber n k := by
  simp_rw [← card_luckyCars_eq_card_luckySpots]
  exact card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana n k

/-- **Remark 4.1 (cleared-denominator lucky-car form)**: for `1 ≤ n` and `1 ≤ k`,
`k * #{x ∈ weaklyDecParkingFunctions n | (luckyCars x).card = k} =
(n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem mul_card_weaklyDecParkingFunctions_luckyCars {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * ((weaklyDecParkingFunctions n).filter fun x ↦ (luckyCars x).card = k).card =
      (n - 1).choose (k - 1) * n.choose (k - 1) := by
  rw [card_weaklyDecParkingFunctions_filter_luckyCars_eq_narayana,
    ← card_northEastDyckPath_peaks_eq_narayana]
  exact mul_card_northEastDyckPath_peaks hn hk

/-- **Remark 4.1 (cleared-denominator lucky-spot form)**: for `1 ≤ n` and `1 ≤ k`,
`k * #{x ∈ weaklyDecParkingFunctions n | (luckySpots x).card = k} =
(n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem mul_card_weaklyDecParkingFunctions_luckySpots {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * ((weaklyDecParkingFunctions n).filter fun x ↦ (luckySpots x).card = k).card =
      (n - 1).choose (k - 1) * n.choose (k - 1) := by
  simp_rw [← card_luckyCars_eq_card_luckySpots]
  exact mul_card_weaklyDecParkingFunctions_luckyCars hn hk

/-- **Remark 4.1 (rational lucky-car form)**: for `1 ≤ n` and `1 ≤ k`, the number of
weakly-decreasing parking functions of length `n` with `k` lucky cars equals
`(1 / k) * (n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem card_weaklyDecParkingFunctions_luckyCars_rat {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (((weaklyDecParkingFunctions n).filter fun x ↦ (luckyCars x).card = k).card : ℚ) =
      (1 / (k : ℚ)) * ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) := by
  have hmul : (k : ℚ) * (((weaklyDecParkingFunctions n).filter fun x ↦
      (luckyCars x).card = k).card : ℚ) =
      ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) := by
    exact_mod_cast mul_card_weaklyDecParkingFunctions_luckyCars hn hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]
  linarith

/-- **Remark 4.1 (rational lucky-spot form)**: for `1 ≤ n` and `1 ≤ k`, the number of
weakly-decreasing parking functions of length `n` with `k` lucky spots equals
`(1 / k) * (n - 1).choose (k - 1) * n.choose (k - 1)`. -/
theorem card_weaklyDecParkingFunctions_luckySpots_rat {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (((weaklyDecParkingFunctions n).filter fun x ↦ (luckySpots x).card = k).card : ℚ) =
      (1 / (k : ℚ)) * ((n - 1).choose (k - 1) : ℚ) * (n.choose (k - 1) : ℚ) := by
  simp_rw [← card_luckyCars_eq_card_luckySpots]
  exact card_weaklyDecParkingFunctions_luckyCars_rat hn hk

end NarayanaWeaklyDec

end Papers.arxiv_2412_07873
