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

public import Papers.arxiv_2412_07873.DyckBijection
public import Papers.arxiv_2412_07873.ParkingProcess

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lucky Cars and Lucky Spots in Weakly-Increasing Parking Functions

Formalization of Section 4.1 (Subsection *Weakly-increasing*, `lucky.tex:428-452`) of Steve
Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars and
lucky spots in parking functions* (`lucky.tex`, `arXiv:2412.07873v1`,
lines 422–452):

- Exact parking outcome `parkedSpot x i = i` for weakly-increasing parking functions `x`.
- Joint car-spot counts `weaklyIncLuckyCarSpotCount n i j` (`q_n^{\mathrm{i}}(i, j)`), diagonal
  Catalan formula `catalan i.1 * catalan (n - i.1)` when `i = j` and `0` otherwise, and row/column
  marginals.
- Exact expected number of lucky cars/spots `3 * n / (n + 2)` for a uniform weakly-increasing
  parking function of length `n ≥ 1`.
- Minimality of lucky spots under weakly-increasing order: every lucky spot of a weakly-increasing
  parking function `x` remains lucky in every rearrangement `x ∘ σ`.

## Main declarations

- `Papers.arxiv_2412_07873.parkedSpot_eq_of_mem_weaklyIncParkingFunctions`,
  `Papers.arxiv_2412_07873.isLuckyCar_iff_eq_of_mem_weaklyInc`,
  `Papers.arxiv_2412_07873.isLuckySpot_iff_eq_of_mem_weaklyInc`,
  `Papers.arxiv_2412_07873.isLuckyCar_iff_isLuckySpot_of_mem_weaklyInc`.
- `Papers.arxiv_2412_07873.weaklyIncLuckyCarSpotCount`,
  `Papers.arxiv_2412_07873.weaklyIncLuckyCarSpotCount_def`,
  `Papers.arxiv_2412_07873.weaklyIncLuckyCarSpotCount_eq`,
  `Papers.arxiv_2412_07873.weaklyIncLuckyCarCount`,
  `Papers.arxiv_2412_07873.weaklyIncLuckyCarCount_eq`,
  `Papers.arxiv_2412_07873.weaklyIncLuckySpotCount`,
  `Papers.arxiv_2412_07873.weaklyIncLuckySpotCount_eq`.
- `Papers.arxiv_2412_07873.sum_card_luckyCars_weaklyInc`,
  `Papers.arxiv_2412_07873.expectation_luckyCars_weaklyInc`,
  `Papers.arxiv_2412_07873.expectation_luckySpots_weaklyInc`.
- `Papers.arxiv_2412_07873.isLuckySpot_comp_equiv_of_mem_weaklyInc`,
  `Papers.arxiv_2412_07873.luckySpots_subset_comp_equiv_of_mem_weaklyInc`,
  `Papers.arxiv_2412_07873.card_luckyCars_le_comp_equiv_of_mem_weaklyInc`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 4.1,
lines 422–452):
- Definition 4.2 (`q_n^i(i, j)`): `weaklyIncLuckyCarSpotCount`.
- Lemma 4.1 (lines 433–442): `weaklyIncLuckyCarSpotCount_eq`, `weaklyIncLuckyCarCount_eq`,
  `weaklyIncLuckySpotCount_eq`.
- Corollary 4.1 (lines 444–449): `expectation_luckyCars_weaklyInc`,
  `expectation_luckySpots_weaklyInc`.
- Minimality of lucky spots under weakly-increasing order (lines 451–452):
  `isLuckySpot_comp_equiv_of_mem_weaklyInc`, `luckySpots_subset_comp_equiv_of_mem_weaklyInc`,
  `card_luckyCars_le_comp_equiv_of_mem_weaklyInc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics PaperLib.CylindricPartition

section WeaklyIncreasing

/-- In a weakly-increasing parking function `x`, car `i` parks in spot `i`. -/
theorem parkedSpot_eq_of_mem_weaklyIncParkingFunctions {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (i : Fin n) :
    parkedSpot x i = i := by
  have hxpf : IsParkingFunction x := (mem_weaklyIncParkingFunctions.mp hx).1
  have hle : ∀ k : Fin n, x k ≤ k := (mem_weaklyIncParkingFunctions_iff.mp hx).2
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, ∃ hk : k < n, i = ⟨k, hk⟩ := ⟨i.1, i.2, rfl⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [parkedSpot_eq_iff hxpf ⟨k, hk⟩ ⟨k, hk⟩]
    refine ⟨fun r hr hreq ↦ ?_, hle ⟨k, hk⟩, fun j _ hjk ↦ ?_⟩
    · have hrk : r.1 < k := hr
      have hpr : parkedSpot x r = r := ih r.1 hrk r.2
      rw [hpr] at hreq
      exact ne_of_lt hr hreq
    · have hjk' : j.1 < k := hjk
      exact ⟨⟨j.1, lt_trans hjk' hk⟩, hjk', ih j.1 hjk' (lt_trans hjk' hk)⟩

/-- In a weakly-increasing parking function `x`, car `i` is lucky iff `x i = i`. -/
theorem isLuckyCar_iff_eq_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (i : Fin n) :
    IsLuckyCar x i ↔ x i = i := by
  have hxpf : IsParkingFunction x := (mem_weaklyIncParkingFunctions.mp hx).1
  rw [isLuckyCar_iff_parkedSpot_eq hxpf i, parkedSpot_eq_of_mem_weaklyIncParkingFunctions hx i]
  exact eq_comm

/-- In a weakly-increasing parking function `x`, spot `j` is lucky iff `x j = j`. -/
theorem isLuckySpot_iff_eq_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (j : Fin n) :
    IsLuckySpot x j ↔ x j = j := by
  have hxpf : IsParkingFunction x := (mem_weaklyIncParkingFunctions.mp hx).1
  rw [isLuckySpot_iff_exists_parkedSpot hxpf j]
  constructor
  · rintro ⟨i, hpark, hxi⟩
    rw [parkedSpot_eq_of_mem_weaklyIncParkingFunctions hx i] at hpark
    exact hpark ▸ hxi
  · intro hxj
    exact ⟨j, parkedSpot_eq_of_mem_weaklyIncParkingFunctions hx j, hxj⟩

/-- In a weakly-increasing parking function `x`, car `i` is lucky iff spot `i` is lucky. -/
theorem isLuckyCar_iff_isLuckySpot_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (i : Fin n) :
    IsLuckyCar x i ↔ IsLuckySpot x i := by
  rw [isLuckyCar_iff_eq_of_mem_weaklyInc hx i, isLuckySpot_iff_eq_of_mem_weaklyInc hx i]

/-- The number of weakly-increasing parking functions of length `n` in which car `i` prefers
spot `j` and is lucky (`q_n^{\mathrm{i}}(i, j)`). -/
@[nolint defsWithUnderscore]
def weaklyIncLuckyCarSpotCount (n : ℕ) (i j : Fin n) : ℕ :=
  ((weaklyIncParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyIncLuckyCarSpotCount`. -/
theorem weaklyIncLuckyCarSpotCount_def (n : ℕ) (i j : Fin n) :
    weaklyIncLuckyCarSpotCount n i j =
      ((weaklyIncParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i).card := by
  rw [weaklyIncLuckyCarSpotCount]

/-- Characterization of `northAbscissa P i = i` via the diagonal vertex `(i, i)`. -/
theorem northAbscissa_eq_self_iff_vertex {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n) :
    northAbscissa P i = i ↔
      P.1.vertex (2 * i.1) = ((i.1 : ℤ), (i.1 : ℤ)) ∧
        P.1.vertex (2 * i.1 + 1) = ((i.1 : ℤ), (i.1 : ℤ) + 1) := by
  have h1 : (northAbscissa P i = i) ↔ i.1 = (northAbscissa P i).1 :=
    ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
  rw [h1, eq_northAbscissa_iff P i i.1, show i.1 + i.1 = 2 * i.1 by omega]

/-- Endpoint of the prefix of a size-`n` Dyck path up to `(i, i)`. -/
theorem dyckDiagonalSplit_fst_endPoint {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n)
    (hv : P.1.vertex (2 * i.1) = ((i.1 : ℤ), (i.1 : ℤ))) :
    endPoint (0, 0) (P.1.steps.take (2 * i.1)) = ((i.1 : ℤ), (i.1 : ℤ)) := by
  rw [← P.1.vertex_def]; exact hv

/-- Above-diagonal invariant for the prefix of a size-`n` Dyck path up to `(i, i)`. -/
theorem dyckDiagonalSplit_fst_aboveDiag {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n)
    (hv : P.1.vertex (2 * i.1) = ((i.1 : ℤ), (i.1 : ℤ))) :
    IsAboveDiag (⟨P.1.steps.take (2 * i.1), dyckDiagonalSplit_fst_endPoint P i hv⟩ :
      LatticePath (0, 0) ((i.1 : ℤ), (i.1 : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
  have hm_2i : m ≤ 2 * i.1 := by
    have ht := List.length_take_le (2 * i.1) P.1.steps
    change m ≤ (P.1.steps.take (2 * i.1)).length at hm
    omega
  rw [List.take_take, Nat.min_eq_left hm_2i]
  exact (isAboveDiag_origin_iff P.1).mp P.2 m (by omega)

/-- Endpoint of the suffix of a size-`n` Dyck path after `(i, i)`. -/
theorem dyckDiagonalSplit_snd_endPoint {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n)
    (hv : P.1.vertex (2 * i.1) = ((i.1 : ℤ), (i.1 : ℤ))) :
    endPoint (0, 0) (P.1.steps.drop (2 * i.1)) = (((n - i.1 : ℕ) : ℤ), ((n - i.1 : ℕ) : ℤ)) := by
  have hsplit := P.1.steps.take_append_drop (2 * i.1)
  have hcf := P.1.count_false; have hct := P.1.count_true
  have hv0 := hv; rw [P.1.vertex_def, endPoint_origin] at hv0
  have htf : (P.1.steps.take (2 * i.1)).count false = i.1 := by
    have := congrArg Prod.fst hv0; dsimp only at this; omega
  have htt : (P.1.steps.take (2 * i.1)).count true = i.1 := by
    have := congrArg Prod.snd hv0; dsimp only at this; omega
  have hdf : (P.1.steps.drop (2 * i.1)).count false = n - i.1 := by
    have hs : P.1.steps.count false =
        (P.1.steps.take (2 * i.1)).count false + (P.1.steps.drop (2 * i.1)).count false := by
      conv_lhs => rw [← hsplit, List.count_append]
    omega
  have hdt : (P.1.steps.drop (2 * i.1)).count true = n - i.1 := by
    have hs : P.1.steps.count true =
        (P.1.steps.take (2 * i.1)).count true + (P.1.steps.drop (2 * i.1)).count true := by
      conv_lhs => rw [← hsplit, List.count_append]
    omega
  rw [endPoint_origin, hdf, hdt]

/-- Above-diagonal invariant for the suffix of a size-`n` Dyck path after `(i, i)`. -/
theorem dyckDiagonalSplit_snd_aboveDiag {n : ℕ} (P : NorthEastDyckPath n) (i : Fin n)
    (hv : P.1.vertex (2 * i.1) = ((i.1 : ℤ), (i.1 : ℤ))) :
    IsAboveDiag (⟨P.1.steps.drop (2 * i.1), dyckDiagonalSplit_snd_endPoint P i hv⟩ :
      LatticePath (0, 0) (((n - i.1 : ℕ) : ℤ), ((n - i.1 : ℕ) : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  have hlen : P.1.steps.length = 2 * n := by have := P.1.length_eq; omega
  have hm_le : 2 * i.1 + m ≤ P.1.steps.length := by
    change m ≤ (P.1.steps.drop (2 * i.1)).length at hm
    rw [List.length_drop, hlen] at hm
    omega
  have hsplit := P.1.steps.take_append_drop (2 * i.1)
  have hv0 := hv; rw [P.1.vertex_def, endPoint_origin] at hv0
  have htf : (P.1.steps.take (2 * i.1)).count false = i.1 := by
    have := congrArg Prod.fst hv0; dsimp only at this; omega
  have htt : (P.1.steps.take (2 * i.1)).count true = i.1 := by
    have := congrArg Prod.snd hv0; dsimp only at this; omega
  have htake : P.1.steps.take (2 * i.1 + m) =
      P.1.steps.take (2 * i.1) ++ (P.1.steps.drop (2 * i.1)).take m := by
    conv_lhs => rw [← hsplit, List.take_append]
    have hlen_take : (P.1.steps.take (2 * i.1)).length = 2 * i.1 :=
      List.length_take_of_le (by omega)
    rw [List.take_of_length_le (by omega), hlen_take, Nat.add_sub_cancel_left]
  have hdiag := (isAboveDiag_origin_iff P.1).mp P.2 (2 * i.1 + m) hm_le
  rw [htake, List.count_append, List.count_append, htf, htt] at hdiag
  dsimp only
  omega

/-- Endpoint of concatenating two Dyck paths of sizes `i` and `n - i`. -/
theorem dyckDiagonalMerge_endPoint {n : ℕ} (i : Fin n)
    (P₁ : NorthEastDyckPath i.1) (P₂ : NorthEastDyckPath (n - i.1)) :
    endPoint (0, 0) (P₁.1.steps ++ P₂.1.steps) = ((n : ℤ), (n : ℤ)) := by
  have h1f := P₁.1.count_false; have h1t := P₁.1.count_true
  have h2f := P₂.1.count_false; have h2t := P₂.1.count_true
  rw [endPoint_origin, List.count_append, List.count_append]
  ext <;> dsimp only <;> omega

/-- Above-diagonal invariant for concatenating two Dyck paths of sizes `i` and `n - i`. -/
theorem dyckDiagonalMerge_aboveDiag {n : ℕ} (i : Fin n)
    (P₁ : NorthEastDyckPath i.1) (P₂ : NorthEastDyckPath (n - i.1)) :
    IsAboveDiag (⟨P₁.1.steps ++ P₂.1.steps, dyckDiagonalMerge_endPoint i P₁ P₂⟩ :
      LatticePath (0, 0) ((n : ℤ), (n : ℤ))) := by
  rw [isAboveDiag_origin_iff]; intro m hm
  have hlen1 : P₁.1.steps.length = 2 * i.1 := by have := P₁.1.length_eq; omega
  have h1f := P₁.1.count_false; have h1t := P₁.1.count_true
  rcases le_or_gt m (2 * i.1) with hm1 | hm2
  · rw [List.take_append_of_le_length (by omega)]
    exact (isAboveDiag_origin_iff P₁.1).mp P₁.2 m (by omega)
  · have hm_le : m - 2 * i.1 ≤ P₂.1.steps.length := by
      change m ≤ (P₁.1.steps ++ P₂.1.steps).length at hm
      rw [List.length_append, hlen1] at hm
      omega
    rw [List.take_append, List.take_of_length_le (by omega), hlen1,
      List.count_append, List.count_append]
    have hdiag2 := (isAboveDiag_origin_iff P₂.1).mp P₂.2 (m - 2 * i.1) hm_le
    omega

/-- Splitting a size-`n` Dyck path whose `i`-th North step lies on the main diagonal `x = i`
into a pair of Dyck paths of sizes `i` and `n - i`. -/
@[nolint defsWithUnderscore]
def dyckDiagonalSplitEquiv {n : ℕ} (i : Fin n) :
    {P : NorthEastDyckPath n // northAbscissa P i = i} ≃
      NorthEastDyckPath i.1 × NorthEastDyckPath (n - i.1) where
  toFun P :=
    have hv := ((northAbscissa_eq_self_iff_vertex P.1 i).mp P.2).1
    (⟨⟨P.1.1.steps.take (2 * i.1), dyckDiagonalSplit_fst_endPoint P.1 i hv⟩,
        dyckDiagonalSplit_fst_aboveDiag P.1 i hv⟩,
      ⟨⟨P.1.1.steps.drop (2 * i.1), dyckDiagonalSplit_snd_endPoint P.1 i hv⟩,
        dyckDiagonalSplit_snd_aboveDiag P.1 i hv⟩)
  invFun Q :=
    ⟨⟨⟨Q.1.1.steps ++ Q.2.1.steps, dyckDiagonalMerge_endPoint i Q.1 Q.2⟩,
        dyckDiagonalMerge_aboveDiag i Q.1 Q.2⟩, by
      rw [northAbscissa_eq_self_iff_vertex]
      have hlen1 : Q.1.1.steps.length = 2 * i.1 := by have := Q.1.1.length_eq; omega
      have h1f := Q.1.1.count_false; have h1t := Q.1.1.count_true
      have h2pos : 0 < Q.2.1.steps.length := by have := Q.2.1.length_eq; have := i.isLt; omega
      have h2take1 : Q.2.1.steps.take 1 = [Q.2.1.steps[0]'h2pos] := by
        simpa using List.take_succ_eq_append_getElem h2pos
      have h2first : Q.2.1.steps[0]'h2pos = true := by
        cases hb : Q.2.1.steps[0]'h2pos
        · exfalso
          have hdiag := (isAboveDiag_origin_iff Q.2.1).mp Q.2.2 1 h2pos
          rw [h2take1, hb] at hdiag
          simp at hdiag
        · rfl
      have htake0 : (Q.1.1.steps ++ Q.2.1.steps).take (2 * i.1) = Q.1.1.steps := by
        rw [List.take_append_of_le_length hlen1.ge, List.take_of_length_le hlen1.le]
      have htake1 : (Q.1.1.steps ++ Q.2.1.steps).take (2 * i.1 + 1) = Q.1.1.steps ++ [true] := by
        rw [List.take_append, List.take_of_length_le (by omega), hlen1, Nat.add_sub_cancel_left,
          h2take1, h2first]
      refine ⟨?_, ?_⟩
      · rw [vertex_origin, htake0]; ext <;> dsimp only <;> omega
      · rw [vertex_origin, htake1, List.count_append, List.count_append]; simp; omega⟩
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext; apply LatticePath.ext; dsimp only
    exact List.take_append_drop (2 * i.1) P.1.1.steps
  right_inv Q := by
    have hlen1 : Q.1.1.steps.length = 2 * i.1 := by have := Q.1.1.length_eq; omega
    ext1
    · apply Subtype.ext; apply LatticePath.ext; dsimp only
      rw [List.take_append_of_le_length hlen1.ge, List.take_of_length_le hlen1.le]
    · apply Subtype.ext; apply LatticePath.ext; dsimp only
      rw [List.drop_append, List.drop_of_length_le hlen1.le, hlen1, Nat.sub_self, List.drop_zero,
        List.nil_append]

/-- Closed-form formula for `weaklyIncLuckyCarSpotCount n i j` (Lemma 4.1 of the paper):
`catalan i.1 * catalan (n - i.1)` when `i = j`, and `0` otherwise. -/
theorem weaklyIncLuckyCarSpotCount_eq (n : ℕ) (i j : Fin n) :
    weaklyIncLuckyCarSpotCount n i j =
      if i = j then catalan i.1 * catalan (n - i.1) else 0 := by
  split_ifs with hij
  · subst hij
    let W := {x : Fin n → Fin n // x ∈ weaklyIncParkingFunctions n}
    have hcard :
        weaklyIncLuckyCarSpotCount n i i = Fintype.card {x : W // x.1 i = i} := by
      rw [weaklyIncLuckyCarSpotCount_def]
      refine Finset.card_bij
        (fun x hx ↦ (⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2.1⟩ :
          {x : W // x.1 i = i}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg (fun y : {x : W // x.1 i = i} ↦ y.1.1) h)
        (fun y _ ↦ ⟨y.1.1, Finset.mem_filter.mpr ⟨y.1.2, y.2,
          (isLuckyCar_iff_eq_of_mem_weaklyInc y.1.2 i).mpr y.2⟩, Subtype.ext (Subtype.ext rfl)⟩)
    rw [hcard]
    let e : {P : NorthEastDyckPath n // northAbscissa P i = i} ≃ {x : W // x.1 i = i} :=
      Equiv.subtypeEquiv (dyckEquivWeaklyIncPF n) fun _ ↦ by rw [dyckEquivWeaklyIncPF_apply]
    rw [← Fintype.card_congr e, Fintype.card_congr (dyckDiagonalSplitEquiv i),
      Fintype.card_prod, card_northEastDyckPath, card_northEastDyckPath]
  · rw [weaklyIncLuckyCarSpotCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hcond
    have hxi := (isLuckyCar_iff_eq_of_mem_weaklyInc hx i).mp hcond.2
    exact hij (hxi.symm.trans hcond.1)

/-- The number of weakly-increasing parking functions of length `n` in which car `i` is lucky. -/
@[nolint defsWithUnderscore]
def weaklyIncLuckyCarCount (n : ℕ) (i : Fin n) : ℕ :=
  ((weaklyIncParkingFunctions n).filter fun x ↦ IsLuckyCar x i).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyIncLuckyCarCount`. -/
theorem weaklyIncLuckyCarCount_def (n : ℕ) (i : Fin n) :
    weaklyIncLuckyCarCount n i =
      ((weaklyIncParkingFunctions n).filter fun x ↦ IsLuckyCar x i).card := by
  rw [weaklyIncLuckyCarCount]

/-- Closed-form formula for `weaklyIncLuckyCarCount n i`. -/
theorem weaklyIncLuckyCarCount_eq (n : ℕ) (i : Fin n) :
    weaklyIncLuckyCarCount n i = catalan i.1 * catalan (n - i.1) := by
  have hsum : ∑ j : Fin n, weaklyIncLuckyCarSpotCount n i j = weaklyIncLuckyCarCount n i := by
    simp only [weaklyIncLuckyCarSpotCount_def, weaklyIncLuckyCarCount_def]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun j ↦ (weaklyIncParkingFunctions n).filter fun x ↦ x i = j ∧ IsLuckyCar x i) := by
      intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hx, _, hl⟩ ↦ ⟨hx, hl⟩, fun ⟨hx, hl⟩ ↦ ⟨x i, hx, rfl, hl⟩⟩
  rw [← hsum]
  simp [weaklyIncLuckyCarSpotCount_eq]

/-- The number of weakly-increasing parking functions of length `n` in which spot `j` is lucky. -/
@[nolint defsWithUnderscore]
def weaklyIncLuckySpotCount (n : ℕ) (j : Fin n) : ℕ :=
  ((weaklyIncParkingFunctions n).filter fun x ↦ IsLuckySpot x j).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.weaklyIncLuckySpotCount`. -/
theorem weaklyIncLuckySpotCount_def (n : ℕ) (j : Fin n) :
    weaklyIncLuckySpotCount n j =
      ((weaklyIncParkingFunctions n).filter fun x ↦ IsLuckySpot x j).card := by
  rw [weaklyIncLuckySpotCount]

/-- Closed-form formula for `weaklyIncLuckySpotCount n j`. -/
theorem weaklyIncLuckySpotCount_eq (n : ℕ) (j : Fin n) :
    weaklyIncLuckySpotCount n j = catalan j.1 * catalan (n - j.1) := by
  have heq : weaklyIncLuckySpotCount n j = weaklyIncLuckyCarCount n j := by
    rw [weaklyIncLuckySpotCount_def, weaklyIncLuckyCarCount_def]
    congr 1; ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hl⟩ ↦ ⟨hx, (isLuckyCar_iff_isLuckySpot_of_mem_weaklyInc hx j).mpr hl⟩,
      fun ⟨hx, hl⟩ ↦ ⟨hx, (isLuckyCar_iff_isLuckySpot_of_mem_weaklyInc hx j).mp hl⟩⟩
  rw [heq, weaklyIncLuckyCarCount_eq]

/-- Total number of lucky cars across all weakly-increasing parking functions of length `n`:
`catalan (n + 1) - catalan n`. -/
theorem sum_card_luckyCars_weaklyInc (n : ℕ) :
    ∑ x ∈ weaklyIncParkingFunctions n, (luckyCars x).card = catalan (n + 1) - catalan n := by
  have hdouble :
      ∑ x ∈ weaklyIncParkingFunctions n, (luckyCars x).card =
        ∑ i : Fin n, weaklyIncLuckyCarCount n i := by
    simp only [luckyCars_def, Finset.card_filter, weaklyIncLuckyCarCount_def]
    rw [Finset.sum_comm]
  rw [hdouble]
  simp only [weaklyIncLuckyCarCount_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (n - k))]
  have hcat : catalan (n + 1) = ∑ k ∈ Finset.range (n + 1), catalan k * catalan (n - k) := by
    rw [catalan_succ n, Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (n - k))]
  rw [hcat, Finset.sum_range_succ, Nat.sub_self, catalan_zero, mul_one, Nat.add_sub_cancel]

private theorem catalan_pos_aux (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => rw [catalan_zero]; exact Nat.one_pos
  | succ m ih =>
    rw [catalan_succ m, Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (m - k)),
      Finset.sum_range_succ, Nat.sub_self, catalan_zero, mul_one]
    exact Nat.add_pos_right _ ih

private theorem succ_mul_catalan_aux (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have h2 : (n + 2) * catalan (n + 1) = (2 * (n + 1)).choose (n + 1) := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (n + 1))
  have hcb : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    have hs1 : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
      Nat.choose_succ_succ (2 * n + 1) n
    have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      rw [← Nat.choose_symm (by omega)]
      congr 1; omega
    have hs2 : (2 * n + 1) * (2 * n).choose n = (2 * n + 1).choose n * (n + 1) := by
      have hA := Nat.choose_succ_succ (2 * n) n
      have hB := Nat.choose_succ_right_eq (2 * n) n
      rw [show 2 * n - n = n by omega] at hB
      rw [← hsym, hA]
      linarith
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, hs1, hsym]
    linarith
  rw [h2]
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) ?_
  rw [Nat.succ_eq_add_one]
  nlinarith

/-- Corollary 4.1: for `1 ≤ n`, the expected number of lucky cars for a uniform weakly-increasing
parking function of length `n` is `3 * n / (n + 2)`. -/
theorem expectation_luckyCars_weaklyInc {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ weaklyIncParkingFunctions n, ((luckyCars x).card : ℚ)) /
        ((weaklyIncParkingFunctions n).card : ℚ) =
      3 * (n : ℚ) / ((n : ℚ) + 2) := by
  rw [← Nat.cast_sum, sum_card_luckyCars_weaklyInc, card_weaklyIncParkingFunctions]
  have hle : catalan n ≤ catalan (n + 1) := by
    rw [catalan_succ n, Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (n - k)),
      Finset.sum_range_succ, Nat.sub_self, catalan_zero, mul_one]
    exact Nat.le_add_left _ _
  rw [Nat.cast_sub hle]
  have hsucc : ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) =
      (2 * (2 * (n : ℚ) + 1)) * (catalan n : ℚ) := by
    have hq : (((n + 2) * catalan (n + 1) : ℕ) : ℚ) = ((2 * (2 * n + 1) * catalan n : ℕ) : ℚ) :=
      by exact_mod_cast succ_mul_catalan_aux n
    push_cast at hq
    exact hq
  have hcat_pos : (catalan n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (catalan_pos_aux n))
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  field_simp [hcat_pos, hn2]
  linarith

/-- Corollary 4.1 for lucky spots: for `1 ≤ n`, the expected number of lucky spots for a uniform
weakly-increasing parking function of length `n` is `3 * n / (n + 2)`. -/
theorem expectation_luckySpots_weaklyInc {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ weaklyIncParkingFunctions n, ((luckySpots x).card : ℚ)) /
        ((weaklyIncParkingFunctions n).card : ℚ) =
      3 * (n : ℚ) / ((n : ℚ) + 2) := by
  have hcard : ∀ x : Fin n → Fin n, (luckySpots x).card = (luckyCars x).card :=
    fun x ↦ (card_luckyCars_eq_card_luckySpots x).symm
  simp only [hcard]
  exact expectation_luckyCars_weaklyInc hn

/-- Minimality of lucky spots under weakly-increasing order: if spot `j` is lucky in a
weakly-increasing parking function `x`, then spot `j` is lucky in `x ∘ σ` for every permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem isLuckySpot_comp_equiv_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (σ : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : IsLuckySpot x j) : IsLuckySpot (x ∘ σ) j := by
  have hxpf : IsParkingFunction x := (mem_weaklyIncParkingFunctions.mp hx).1
  have hxmono : Monotone x := (mem_weaklyIncParkingFunctions.mp hx).2
  have hxj : x j = j := (isLuckySpot_iff_eq_of_mem_weaklyInc hx j).mp hj
  have hxpf' : IsParkingFunction (x ∘ σ) := (isParkingFunction_comp_equiv x σ).mpr hxpf
  have hlt_j : ∀ r : Fin n, r < j → x r < j := by
    intro r hr
    by_contra hnot
    have hge : j ≤ x r := not_lt.mp hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ j ≤ k) ⊆
        Finset.univ.filter fun k : Fin n ↦ j ≤ x k := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases eq_or_lt_of_le hk with rfl | hjk
      · exact hxj.ge
      · exact (hxmono (by omega : r ≤ k)).trans' hge
    have hins : r ∈ (Finset.univ.filter fun k : Fin n ↦ j ≤ x k) \
        (Finset.univ.filter fun k : Fin n ↦ j ≤ k) := by
      simp [Finset.mem_sdiff, hge, not_le.mpr hr]
    have hcard_lt : (Finset.univ.filter fun k : Fin n ↦ j ≤ k).card <
        (Finset.univ.filter fun k : Fin n ↦ j ≤ x k).card :=
      Finset.card_lt_card ⟨hsub, fun hsub' ↦ by
        have := hsub' (Finset.mem_sdiff.mp hins).1
        exact (Finset.mem_sdiff.mp hins).2 this⟩
    have hpart := (isPartialParkingFunction_iff_card_ge_le x).mp
      ((isPartialParkingFunction_iff_isParkingFunction x).mpr hxpf) j
    have hge_card : (Finset.univ.filter fun k : Fin n ↦ j ≤ k).card = n - j.1 := by
      rw [← Finset.card_range (n - j.1)]
      refine Finset.card_bij (fun k _ ↦ k.1 - j.1)
        (fun k hk ↦ Finset.mem_range.mpr (by
          have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
          exact Fin.ext (by omega))
        (fun a ha ↦ ⟨⟨j.1 + a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.1 ≤ j.1 + a; omega⟩,
          by dsimp only; omega⟩)
    omega
  have hlt_bij : (Finset.univ.filter fun u : Fin n ↦ x u < j).card = j.1 := by
    have heq_set : (Finset.univ.filter fun u : Fin n ↦ x u < j) =
        Finset.univ.filter fun u : Fin n ↦ u < j := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxu ↦ by
        by_contra hnot'
        exact not_lt_of_ge (hxj ▸ hxmono (not_lt.mp hnot')) hxu, hlt_j u⟩
    rw [heq_set, ← Finset.card_range j.1]
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  have hcard_pref : (Finset.univ.filter fun m : Fin n ↦ (x ∘ σ) m < j).card = j.1 := by
    rw [← hlt_bij]
    exact Finset.card_equiv σ fun m ↦ by simp
  have hcard_park : (Finset.univ.filter fun m : Fin n ↦ parkedSpot (x ∘ σ) m < j).card = j.1 := by
    rw [← Finset.card_range j.1]
    refine Finset.card_bij (fun m _ ↦ (parkedSpot (x ∘ σ) m).1)
      (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun m₁ _ m₂ _ h ↦ parkedSpot_injective hxpf' (Fin.ext h))
      (fun a ha ↦ by
        obtain ⟨m, hm⟩ :=
          (parkedSpot_bijective hxpf').2 ⟨a, (Finset.mem_range.mp ha).trans j.isLt⟩
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hm]; exact Finset.mem_range.mp ha⟩, congrArg Fin.val hm⟩)
  have heq_sets : (Finset.univ.filter fun m : Fin n ↦ parkedSpot (x ∘ σ) m < j) =
      Finset.univ.filter fun m : Fin n ↦ (x ∘ σ) m < j := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (le_parkedSpot (x ∘ σ) m) (Finset.mem_filter.mp hm).2⟩
  let S := Finset.univ.filter fun r : Fin n ↦ (x ∘ σ) r = j
  have hSne : S.Nonempty := ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxj]⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hxi₀ : (x ∘ σ) i₀ = j := (Finset.mem_filter.mp hi₀_mem).2
  refine (isLuckySpot_iff_exists_parkedSpot hxpf' j).mpr ⟨i₀, ?_, hxi₀⟩
  rw [parkedSpot_eq_iff hxpf' i₀ j]
  refine ⟨fun r hr hpark ↦ ?_, hxi₀.le, fun z hle hlt ↦
    absurd (hlt.trans_le (hxi₀ ▸ hle)) (lt_irrefl _)⟩
  have hxr_le : (x ∘ σ) r ≤ j := hpark ▸ le_parkedSpot (x ∘ σ) r
  rcases lt_or_eq_of_le hxr_le with hlt | heq
  · have hr_in : r ∈ Finset.univ.filter fun m : Fin n ↦ (x ∘ σ) m < j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← heq_sets, Finset.mem_filter] at hr_in
    rw [hpark] at hr_in
    exact lt_irrefl j hr_in.2
  · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    exact not_lt_of_ge (Finset.min'_le S r hrS) hr

/-- Every lucky spot of a weakly-increasing parking function `x` is also a lucky spot of `x ∘ σ`
for every permutation `σ : Equiv.Perm (Fin n)`. -/
theorem luckySpots_subset_comp_equiv_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (σ : Equiv.Perm (Fin n)) :
    luckySpots x ⊆ luckySpots (x ∘ σ) := fun _ hj ↦
  mem_luckySpots.mpr (isLuckySpot_comp_equiv_of_mem_weaklyInc hx σ (mem_luckySpots.mp hj))

/-- Weakly-increasing order minimizes the number of lucky cars (and lucky spots) across all
rearrangements `x ∘ σ` of a weakly-increasing parking function `x`. -/
theorem card_luckyCars_le_comp_equiv_of_mem_weaklyInc {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncParkingFunctions n) (σ : Equiv.Perm (Fin n)) :
    (luckyCars x).card ≤ (luckyCars (x ∘ σ)).card := by
  rw [card_luckyCars_eq_card_luckySpots x, card_luckyCars_eq_card_luckySpots (x ∘ σ)]
  exact Finset.card_le_card (luckySpots_subset_comp_equiv_of_mem_weaklyInc hx σ)

end WeaklyIncreasing

end Papers.arxiv_2412_07873
