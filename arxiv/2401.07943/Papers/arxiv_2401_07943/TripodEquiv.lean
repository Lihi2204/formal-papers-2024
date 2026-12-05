module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Papers.arxiv_2401_07943.ArrayBands
public import Papers.arxiv_2401_07943.TripodTrivial

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# The Two-Five Equivalence and Near Equivalence of Tripod Nim Centers

This module formalizes Section 7.2 (*The two-five equivalence* and *Near equivalence*) of Aidan
Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`), under standard Lean axioms:

1. **Lower-Box Threshold Barriers (`geLowerBarrier`)**:
   - Generic threshold barrier on `NimWorld U d` (`1 ≤ M`) whose lower set consists of all
     strictly positive lattice positions `x` satisfying `∀ i, M ≤ x.1 i`, specialized to
     `twoEightBarrier` and `fiveEightBarrier` at threshold `M = 8`.
2. **Two-Five Barrier Isometry (`two_five_barrierIsometry`)**:
   - Proves `IsBarrierIsometry twoEightBarrier fiveEightBarrier 0` combining
     `tripodMexArray_two_lt_eight_iff_five`, `isP_tripodWorld_pos_iff`, and exterior 3-stack
     End-Nim reduction, deducing `isP_tripodWorld_two_iff_five` for `a, b, d ≥ 8`,
     `tripodCompletion_two_eq_five_of_ge_eight`, and concrete differences
     (`tripodMexArray_two_five_diff_24_22`, `tripodMexArray_two_five_diff_two_two`).
3. **Near Equivalence (`NearlyEquivalent`)**:
   - Defines `NearlyEquivalent c₁ c₂ hc₁ hc₂` via existence of a barrier isomorphism
     `(B₁, B₂, t)` with nonempty lower set `B₁.lower.Nonempty`, proves `NearlyEquivalent.refl`,
     `NearlyEquivalent.symm`, `NearlyEquivalent.trans` (via upward closure of nonempty lower sets
     and ray `pCompletion` uniqueness on the intersected lower set), and `nearlyEquivalentEquiv`.
   - Proves `nearlyEquivalent_trivialCenters`, `nearlyEquivalent_two_five`, and the sharpness
     separation theorem `not_nearlyEquivalent_one_two` across all integer shifts `t : Fin 3 → ℤ`.

## Main declarations

- `geLowerBarrier`, `twoEightBarrier`, `fiveEightBarrier`
- `two_five_barrierIsometry`, `isP_tripodWorld_two_iff_five`,
  `tripodCompletion_two_eq_five_of_ge_eight`, `tripodMexArray_two_five_diff_24_22`,
  `tripodMexArray_two_five_diff_two_two`
- `NearlyEquivalent`, `nearlyEquivalent_iff`, `NearlyEquivalent.refl`, `NearlyEquivalent.symm`,
  `NearlyEquivalent.trans`, `nearlyEquivalentEquiv`, `exists_isBarrierIsometry_zero_inter`
- `nearlyEquivalent_trivialCenters`, `nearlyEquivalent_two_five`, `not_nearlyEquivalent_one_two`

## Source correspondence

- Section 7.2 (`main.tex`, lines 885–901, `arXiv:2401.07943v1`): threshold-`8` barrier
  isomorphism between centers `2` and `5`, consequence on `[8, ∞)^3`, near equivalence as an
  equivalence relation via intersected lower sets `L_ab ∩ L_bc`, trivial-center class, `(2, 5)`
  equivalence, and non-equivalence of centers `1` and `2`.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Threshold Barriers `geLowerBarrier` and Coordinate Helpers -/

private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private def posTriple' {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) : LatticeCoords 3 :=
  ⟨![a, b, d], atMostOneZero_of_pos fun i ↦ by
    fin_cases i <;> first | exact ha | exact hb | exact hd⟩

private lemma mem_exterior_of_adj' {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    {p q : ForestNimPos U} (hp : p ∈ W.exterior) (hq : q ∈ W.world)
    (hadj : (forestNimDigraph U).Adj p q) : q ∈ W.exterior := by
  classical
  refine W.mem_exterior_iff.mpr ⟨hq, fun hq_int ↦ ?_⟩
  obtain ⟨x, rfl⟩ : p ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ W.exterior_subset_world hp
  obtain ⟨i, hi⟩ := W.posOf_mem_exterior_iff.mp hp
  obtain ⟨y, hy, rfl⟩ := W.mem_interior_iff_exists_pos.mp hq_int
  have hcp := W.card_verts_posOf_of_eq_zero hi; have hcq := W.card_verts_posOf_of_pos hy
  obtain ⟨v, hv_play, m, _, hmove⟩ := forestNimDigraph_adj.mp hadj
  have hv_mem : v ∈ (W.posOf x).verts := (ForestNimPos.isPlayable_iff.mp hv_play).1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hlt := (hmove ▸ ForestNimPos.move_verts_zero (W.posOf x) v) ▸
      Finset.card_erase_lt_of_mem hv_mem
    omega
  · have hv := hmove ▸ ForestNimPos.move_verts_of_pos (W.posOf x) v hm_pos
    rw [Finset.insert_eq_of_mem hv_mem] at hv; have := congrArg Finset.card hv; omega

/-- Threshold-box barrier on `W` (`1 ≤ M`): `lower` consists of all interior positions whose leaf
coordinates all lie in `[M, ∞)`, and `upper` is `W.exterior ∪ {posOf x | ∃ i, x.1 i < M}`. -/
def geLowerBarrier {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) (M : ℕ) : Barrier W where
  upper := W.exterior ∪ {p | ∃ x : LatticeCoords d, (∃ i : Fin d, x.1 i < M) ∧ W.posOf x = p}
  upper_subset := Set.union_subset W.exterior_subset_world fun _ ⟨x, _, hp⟩ ↦
    hp ▸ W.posOf_mem_world x
  exterior_subset := Set.subset_union_left
  adj_mem_upper p q hp hq hadj := by
    rcases hp with hp_ext | ⟨x, ⟨i₀, hi₀⟩, rfl⟩
    · exact Or.inl (mem_exterior_of_adj' W hp_ext hq hadj)
    · by_cases hx_pos : ∀ i : Fin d, 0 < x.1 i
      · obtain ⟨j, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos hx_pos).mp hadj
        refine Or.inr ⟨⟨Function.update x.1 j m, atMostOneZero_update hx_pos j m⟩, ⟨i₀, ?_⟩, rfl⟩
        by_cases hij : i₀ = j
        · subst hij; simpa using lt_trans hm hi₀
        · simpa [hij] using hi₀
      · push Not at hx_pos; obtain ⟨j, hj⟩ := hx_pos
        exact Or.inl (mem_exterior_of_adj' W
          (W.posOf_mem_exterior_iff.mpr ⟨j, Nat.eq_zero_of_le_zero hj⟩) hq hadj)

@[simp]
theorem posOf_mem_geLowerBarrier_upper_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    (M : ℕ) {x : LatticeCoords d} :
    W.posOf x ∈ (geLowerBarrier W M).upper ↔ ∃ i : Fin d, x.1 i < M ∨ x.1 i = 0 := by
  rw [geLowerBarrier, Set.mem_union, W.posOf_mem_exterior_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩)
      fun ⟨_, ⟨i, hi⟩, heq⟩ ↦ ⟨i, Or.inl (W.posOf_injective heq ▸ hi)⟩,
    fun ⟨i, hi⟩ ↦ hi.elim (fun h ↦ Or.inr ⟨x, ⟨i, h⟩, rfl⟩) fun h ↦ Or.inl ⟨i, h⟩⟩

theorem posOf_mem_geLowerBarrier_lower_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    (M : ℕ) {x : LatticeCoords d} :
    W.posOf x ∈ (geLowerBarrier W M).lower ↔ ∀ i : Fin d, 0 < x.1 i ∧ M ≤ x.1 i := by
  rw [Barrier.mem_lower_iff, posOf_mem_geLowerBarrier_upper_iff]
  simp only [W.posOf_mem_world, true_and, not_exists, not_or, not_lt]
  exact ⟨fun h i ↦ ⟨Nat.pos_of_ne_zero (h i).2, (h i).1⟩, fun h i ↦ ⟨(h i).2, (h i).1.ne'⟩⟩

private lemma isShadowed_geLowerBarrier_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    {M : ℕ} (hM : 1 ≤ M) (L : LatticeRay d) :
    (geLowerBarrier W M).IsShadowed L ↔
      (∀ j : Fin d, j ≠ L.axis → M ≤ L.coords j) ∧
        ∃ m : ℕ, m < M ∧ (W.posOf (L.point m)).IsP := by
  rw [Barrier.isShadowed_iff]
  have hlow_iff : (∃ n, (W.rayOf L).seq n ∈ (geLowerBarrier W M).lower) ↔
      ∀ j : Fin d, j ≠ L.axis → M ≤ L.coords j := by
    refine ⟨fun ⟨n, hn⟩ j hj ↦ ?_, fun hcoords ↦ ⟨M, ?_⟩⟩
    · rw [W.rayOf_seq, posOf_mem_geLowerBarrier_lower_iff] at hn
      simpa [L.point_apply_of_ne hj n] using (hn j).2
    · rw [W.rayOf_seq, posOf_mem_geLowerBarrier_lower_iff]
      intro i; by_cases hia : i = L.axis
      · subst hia; rw [L.point_apply_axis]; exact ⟨hM, le_rfl⟩
      · rw [L.point_apply_of_ne hia]; exact ⟨L.coords_pos i hia, hcoords i hia⟩
  have hP_comp : (W.posOf (L.point (W.rayOf L).pCompletion)).IsP := by
    simpa [W.rayOf_seq] using (W.rayOf L).isP_seq_pCompletion
  refine ⟨fun ⟨hlow, hup⟩ ↦ ?_, fun ⟨hcoords, m, hm, hisP⟩ ↦ ?_⟩
  · have hcoords := hlow_iff.mp hlow
    rw [W.rayOf_seq, posOf_mem_geLowerBarrier_upper_iff] at hup
    obtain ⟨i, hi | hi⟩ := hup <;> by_cases hia : i = L.axis
    · rw [hia, L.point_apply_axis] at hi; exact ⟨hcoords, _, hi, hP_comp⟩
    · have := hcoords i hia; rw [L.point_apply_of_ne hia] at hi; omega
    · rw [hia, L.point_apply_axis] at hi; exact ⟨hcoords, _, hi ▸ hM, hP_comp⟩
    · exact absurd hi (L.point_apply_of_ne hia _ ▸ (L.coords_pos i hia).ne')
  · have hm_eq := ((W.rayOf L).isP_seq_iff_eq_pCompletion).mp (by simpa [W.rayOf_seq] using hisP)
    refine ⟨hlow_iff.mpr hcoords, ?_⟩
    rw [W.rayOf_seq, ← hm_eq, posOf_mem_geLowerBarrier_upper_iff]
    exact ⟨L.axis, Or.inl (by simp [hm])⟩

/-! ### 2. Two-Five Barrier Isometry (`[8, ∞)^3`) -/

/-- Threshold-`8` barrier for center `2` Tripod Nim (`lower = [8, ∞)³`). -/
noncomputable def twoEightBarrier : Barrier (tripodWorld 2 (by decide)) :=
  geLowerBarrier (tripodWorld 2 (by decide)) 8

/-- Threshold-`8` barrier for center `5` Tripod Nim (`lower = [8, ∞)³`). -/
noncomputable def fiveEightBarrier : Barrier (tripodWorld 5 (by decide)) :=
  geLowerBarrier (tripodWorld 5 (by decide)) 8

private lemma isP_tripodWorld_ray_point_iff {c : ℕ} (hc : 0 < c) (L : LatticeRay 3) (m : ℕ) :
    ((tripodWorld c hc).posOf (L.point m)).IsP ↔
      let u := if L.axis = 0 then L.coords 1 else L.coords 0
      let v := if L.axis = 2 then L.coords 1 else L.coords 2
      (m = 0 ∧ u = v ∧ u ≠ c) ∨ (0 < m ∧ tripodMexArray c u v = m) := by
  let u := if L.axis = 0 then L.coords 1 else L.coords 0
  let v := if L.axis = 2 then L.coords 1 else L.coords 2
  have hu_pos : 0 < u := by
    dsimp [u]; split_ifs with h
    · exact L.coords_pos 1 (by rw [h]; decide)
    · exact L.coords_pos 0 (fun h0 ↦ h h0.symm)
  have hv_pos : 0 < v := by
    dsimp [v]; split_ifs with h
    · exact L.coords_pos 1 (by rw [h]; decide)
    · exact L.coords_pos 2 (fun h2 ↦ h h2.symm)
  let σ : Equiv.Perm (Fin 3) :=
    if L.axis = 0 then (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
    else if L.axis = 1 then Equiv.swap 1 2 else 1
  have hperm : (⟨(L.point m).1 ∘ σ, atMostOneZero_comp_perm (L.point m).2 σ⟩ :
      LatticeCoords 3) = ⟨![u, v, m], atMostOneZero_triple (Or.inl ⟨hu_pos, hv_pos⟩)⟩ := by
    ext j; dsimp [u, v, σ]
    rcases fin3_cases' L.axis with hax | hax | hax
    · simp only [hax, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide]
      fin_cases j
      · have h : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 1 := rfl
        change (L.point m).1 (((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 0) = L.coords 1
        rw [h]; exact L.point_apply_of_ne (by rw [hax]; decide) m
      · have h : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 2 := rfl
        change (L.point m).1 (((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 1) = L.coords 2
        rw [h]; exact L.point_apply_of_ne (by rw [hax]; decide) m
      · have h : ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 0 := rfl
        change (L.point m).1 (((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)) 2) = m
        rw [h, ← hax, L.point_apply_axis m]
    · simp only [hax, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      fin_cases j
      · have h : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
        change (L.point m).1 (Equiv.swap (1 : Fin 3) 2 0) = L.coords 0
        rw [h]; exact L.point_apply_of_ne (by rw [hax]; decide) m
      · have h : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
        change (L.point m).1 (Equiv.swap (1 : Fin 3) 2 1) = L.coords 2
        rw [h]; exact L.point_apply_of_ne (by rw [hax]; decide) m
      · have h : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl
        change (L.point m).1 (Equiv.swap (1 : Fin 3) 2 2) = m
        rw [h, ← hax, L.point_apply_axis m]
    · simp only [hax, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      fin_cases j
      · exact L.point_apply_of_ne (by rw [hax]; decide) m
      · exact L.point_apply_of_ne (by rw [hax]; decide) m
      · change (L.point m).1 2 = m; rw [← hax, L.point_apply_axis m]
  rw [← tripodWorld_posOf_perm_isP_iff c hc (L.point m) σ, hperm]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [isP_tripodWorld_zero_third_iff hc hu_pos hv_pos]
    exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim (fun h' ↦ h'.2) (fun h' ↦ by omega)⟩
  · rw [isP_tripodWorld_pos_iff hc hu_pos hv_pos hm0]
    exact ⟨fun h ↦ Or.inr ⟨hm0, h⟩, fun h ↦ h.elim (fun h' ↦ by omega) (fun h' ↦ h'.2)⟩

private lemma exists_lt_isP_ray_iff_mex_lt {c M : ℕ} (hc : 0 < c) (hcM : c < M) (hM : 1 ≤ M)
    (L : LatticeRay 3) (hcoords : ∀ j : Fin 3, j ≠ L.axis → M ≤ L.coords j) :
    (∃ m < M, ((tripodWorld c hc).posOf (L.point m)).IsP) ↔
      (if L.axis = 0 then tripodMexArray c (L.coords 1) (L.coords 2)
       else if L.axis = 1 then tripodMexArray c (L.coords 0) (L.coords 2)
       else tripodMexArray c (L.coords 0) (L.coords 1)) < M := by
  let u := if L.axis = 0 then L.coords 1 else L.coords 0
  let v := if L.axis = 2 then L.coords 1 else L.coords 2
  have hu : M ≤ u := by
    dsimp [u]; split_ifs with h
    · exact hcoords 1 (by rw [h]; decide)
    · exact hcoords 0 (fun h0 ↦ h h0.symm)
  have hv : M ≤ v := by
    dsimp [v]; split_ifs with h
    · exact hcoords 1 (by rw [h]; decide)
    · exact hcoords 2 (fun h2 ↦ h h2.symm)
  have hgoal : (if L.axis = 0 then tripodMexArray c (L.coords 1) (L.coords 2)
      else if L.axis = 1 then tripodMexArray c (L.coords 0) (L.coords 2)
      else tripodMexArray c (L.coords 0) (L.coords 1)) = tripodMexArray c u v := by
    dsimp [u, v]; rcases fin3_cases' L.axis with hax | hax | hax <;> simp [hax]
  rw [hgoal]; simp_rw [isP_tripodWorld_ray_point_iff hc L]
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨m, hmM, ⟨rfl, huv, _⟩ | ⟨_, rfl⟩⟩
    · have huv' : u = v := huv
      rw [huv', (tripodMexArray_diag_eq_zero_iff hc (by omega)).mpr (by omega)]; exact hM
    · exact hmM
  · refine ⟨tripodMexArray c u v, hlt, ?_⟩
    rcases Nat.eq_zero_or_pos (tripodMexArray c u v) with h0 | hpos
    · have hcu : tripodMexArray c v 0 = u := (tripodMexArray_eq_iff_cycle hc u v 0).mp h0
      rw [tripodMexArray_zero_right c (by omega)] at hcu
      split_ifs at hcu <;> [omega; exact Or.inl ⟨h0, hcu.symm, by omega⟩]
    · exact Or.inr ⟨hpos, rfl⟩

/-- **Two-Five Barrier Isometry (`main.tex`, lines 885–897)**: `twoEightBarrier` (`lower = [8, ∞)³`
for center `2`) and `fiveEightBarrier` (`lower = [8, ∞)³` for center `5`) are zero-shift
isometric. -/
theorem two_five_barrierIsometry :
    IsBarrierIsometry twoEightBarrier fiveEightBarrier 0 where
  map_fwd x hx := ⟨x, (posOf_mem_geLowerBarrier_lower_iff _ _).mpr
    ((posOf_mem_geLowerBarrier_lower_iff _ _).mp hx),
    LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  map_bwd y hy := ⟨y, (posOf_mem_geLowerBarrier_lower_iff _ _).mpr
    ((posOf_mem_geLowerBarrier_lower_iff _ _).mp hy),
    LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  shadow_iff L₁ L₂ hsh := by
    obtain rfl := LatticeRay.isShift_zero_iff.mp hsh
    rw [twoEightBarrier, fiveEightBarrier,
      isShadowed_geLowerBarrier_iff _ (by omega), isShadowed_geLowerBarrier_iff _ (by omega)]
    refine and_congr_right fun hc ↦ ?_
    rw [exists_lt_isP_ray_iff_mex_lt (by decide) (by decide) (by decide) L₁ hc,
      exists_lt_isP_ray_iff_mex_lt (by decide) (by decide) (by decide) L₁ hc]
    rcases fin3_cases' L₁.axis with hax | hax | hax <;> simp only [hax]
    · exact tripodMexArray_two_lt_eight_iff_five
        (hc 1 (by rw [hax]; decide)) (hc 2 (by rw [hax]; decide))
    · exact tripodMexArray_two_lt_eight_iff_five
        (hc 0 (by rw [hax]; decide)) (hc 2 (by rw [hax]; decide))
    · exact tripodMexArray_two_lt_eight_iff_five
        (hc 0 (by rw [hax]; decide)) (hc 1 (by rw [hax]; decide))

/-- For all leaf stacks `a, b, d ≥ 8`, `(2, (a, b, d))` is a P-position in `tripodWorld 2` if
and only if `(5, (a, b, d))` is a P-position in `tripodWorld 5`. -/
theorem isP_tripodWorld_two_iff_five {a b d : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b) (hd : 8 ≤ d) :
    ((tripodWorld 2 (by decide)).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩).IsP ↔
    ((tripodWorld 5 (by decide)).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩).IsP := by
  let x := posTriple' (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < d)
  have hx₂ : (tripodWorld 2 (by decide)).posOf x ∈ twoEightBarrier.lower :=
    (posOf_mem_geLowerBarrier_lower_iff _ _).mpr fun i ↦ by
      fin_cases i <;> simp [x, posTriple', ha, hb, hd] <;> omega
  have hx₅ : (tripodWorld 5 (by decide)).posOf x ∈ fiveEightBarrier.lower :=
    (posOf_mem_geLowerBarrier_lower_iff _ _).mpr fun i ↦ by
      fin_cases i <;> simp [x, posTriple', ha, hb, hd] <;> omega
  exact two_five_barrierIsometry.isP_iff hx₂ hx₅ (LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp)

/-- For `a, b ≥ 8`, whenever `tripodCompletion 2 _ a b ≥ 8`, centers `2` and `5` agree:
`tripodCompletion 2 _ a b = tripodCompletion 5 _ a b`. -/
theorem tripodCompletion_two_eq_five_of_ge_eight {a b : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b)
    (hge : 8 ≤ tripodCompletion 2 (by decide) a b) :
    tripodCompletion 2 (by decide) a b = tripodCompletion 5 (by decide) a b := by
  rw [tripodCompletion_eq_tripodMexArray] at hge ⊢; rw [tripodCompletion_eq_tripodMexArray]
  set d := tripodMexArray 2 a b
  have hisP₂ : ((tripodWorld 2 (by decide)).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩).IsP :=
    (isP_tripodWorld_pos_iff (by decide) (by omega) (by omega) (by omega)).mpr rfl
  have hisP₅ := (isP_tripodWorld_two_iff_five ha hb hge).mp hisP₂
  exact ((isP_tripodWorld_pos_iff (by decide) (by omega) (by omega) (by omega)).mp hisP₅).symm

/-- Even for `a, b ≥ 8` outside the threshold-`8` lower box (specifically in the diagonal band),
`tripodMexArray 2 a b` and `tripodMexArray 5 a b` can differ:
`C_2(24, 22) = 5 ≠ 4 = C_5(24, 22)`. -/
theorem tripodMexArray_two_five_diff_24_22 :
    tripodMexArray 2 24 22 = 5 ∧ tripodMexArray 5 24 22 = 4 := by
  have h25 : tripodMexArray 2 5 24 = 22 := by rw [tripodMexArray_two_five (by omega)]; rfl
  have h54 : tripodMexArray 5 4 24 = 22 := by rw [tripodMexArray_five_four (by omega)]; decide
  exact ⟨(tripodMexArray_eq_iff_cycle (by decide : 0 < 2) 5 24 22).mp h25,
    (tripodMexArray_eq_iff_cycle (by decide : 0 < 5) 4 24 22).mp h54⟩

/-- Small-coordinate difference between centers `2` and `5`: `C_2(2, 2) = 1 ≠ 0 = C_5(2, 2)`. -/
theorem tripodMexArray_two_five_diff_two_two :
    tripodMexArray 2 2 2 = 1 ∧ tripodMexArray 5 2 2 = 0 := by
  have hnot : ¬ ∃ k ≥ 1, 2 = 2 ^ k - 1 := by
    rintro ⟨k, hk, h2⟩
    rcases eq_or_lt_of_le hk with rfl | hgt
    · norm_num at h2
    · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt; omega
  have hdiag2 :=
    ((tripodMexArray_center_diag (by decide : 0 < 2)).2 hnot 0 (by decide) (by decide)).1
  exact ⟨by simpa using hdiag2,
    (tripodMexArray_diag_eq_zero_iff (by decide : 0 < 5) (by decide)).mpr (by decide)⟩

/-! ### 3. Near Equivalence of Tripod Nim Centers -/

/-- Two Tripod Nim centers `c₁, c₂ > 0` are **nearly equivalent** (`main.tex`, line 898) if there
exist barriers `B₁` on `tripodWorld c₁ hc₁` and `B₂` on `tripodWorld c₂ hc₂` with nonempty lower
sets and an integer translation `t : Fin 3 → ℤ` giving `IsBarrierIsometry B₁ B₂ t`. -/
def NearlyEquivalent (c₁ c₂ : ℕ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : Prop :=
  ∃ (B₁ : Barrier (tripodWorld c₁ hc₁)) (B₂ : Barrier (tripodWorld c₂ hc₂)) (t : Fin 3 → ℤ),
    B₁.lower.Nonempty ∧ IsBarrierIsometry B₁ B₂ t

@[simp]
theorem nearlyEquivalent_iff (c₁ c₂ : ℕ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    NearlyEquivalent c₁ c₂ hc₁ hc₂ ↔
      ∃ (B₁ : Barrier (tripodWorld c₁ hc₁)) (B₂ : Barrier (tripodWorld c₂ hc₂)) (t : Fin 3 → ℤ),
        B₁.lower.Nonempty ∧ IsBarrierIsometry B₁ B₂ t := Iff.rfl

private lemma mem_barrier_lower_of_le_coord {U : Type*} [Fintype U] {d : ℕ} {W : NimWorld U d}
    {B : Barrier W} {x y : LatticeCoords d} (hxy : ∀ i : Fin d, x.1 i ≤ y.1 i)
    (hx : W.posOf x ∈ B.lower) : W.posOf y ∈ B.lower := by
  have hx_pos := W.posOf_mem_interior_iff.mp (B.lower_subset_interior hx)
  suffices ∀ (k : ℕ) (hk : k ≤ d) (z : LatticeCoords d), (∀ i : Fin d, i.1 < k → z.1 i = y.1 i) →
      (∀ i : Fin d, k ≤ i.1 → z.1 i = x.1 i) → W.posOf z ∈ B.lower from
    this d le_rfl y (fun _ _ ↦ rfl) (fun i hi ↦ (not_le_of_gt i.2 hi).elim)
  intro k; induction k with
  | zero => intro _ z _ hge; exact (show z = x from by ext i; exact hge i (Nat.zero_le _)) ▸ hx
  | succ k ih =>
    intro hk z hz_lt hz_ge
    let kfin : Fin d := ⟨k, hk⟩
    have hprev_pos : ∀ i : Fin d, 0 < (Function.update z.1 kfin (x.1 kfin)) i := fun i ↦ by
      by_cases hik : i = kfin
      · subst hik; simpa using hx_pos kfin
      · rw [Function.update_of_ne hik]; have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
        by_cases hilt : i.1 < k
        · rw [hz_lt i (Nat.lt_succ_of_lt hilt)]; exact lt_of_lt_of_le (hx_pos i) (hxy i)
        · rw [hz_ge i (by omega)]; exact hx_pos i
    let zprev : LatticeCoords d :=
      ⟨Function.update z.1 kfin (x.1 kfin), atMostOneZero_of_pos hprev_pos⟩
    have hzprev_mem : W.posOf zprev ∈ B.lower := by
      refine ih (Nat.le_of_succ_le hk) zprev (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · change Function.update z.1 kfin (x.1 kfin) i = y.1 i
        rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hi)),
          hz_lt i (Nat.lt_succ_of_lt hi)]
      · by_cases hik : i = kfin
        · subst hik; simp [zprev]
        · have hne : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
          change Function.update z.1 kfin (x.1 kfin) i = x.1 i
          rw [Function.update_of_ne hik, hz_ge i (by omega)]
    let L := LatticeRay.through kfin zprev.1 (fun j _ ↦ hprev_pos j)
    have hs1 : (W.rayOf L).seq (x.1 kfin) = W.posOf zprev := by
      rw [W.rayOf_seq]; congr 1; ext i; by_cases hik : i = kfin <;> simp [L, zprev, hik]
    have hs2 : (W.rayOf L).seq (z.1 kfin) = W.posOf z := by
      rw [W.rayOf_seq]; congr 1; ext i; by_cases hik : i = kfin <;> simp [L, zprev, hik]
    exact hs2 ▸ B.seq_mem_lower_of_le L (by rw [hz_lt kfin (by simp [kfin])]; exact hxy kfin)
      (hs1.symm ▸ hzprev_mem)

private lemma barrierIsometry_symm {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d : ℕ}
    {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d} {B₁ : Barrier W₁} {B₂ : Barrier W₂}
    {t : Fin d → ℤ} (h : IsBarrierIsometry B₁ B₂ t) : IsBarrierIsometry B₂ B₁ (-t) where
  map_fwd x₂ hx₂ := by
    obtain ⟨x₁, hx₁, hsh⟩ := h.map_bwd x₂ hx₂; rw [LatticeRay.shiftCoords_iff] at hsh
    exact ⟨x₁, hx₁, LatticeRay.shiftCoords_iff.mpr fun i ↦ by
      have := hsh i; simp only [Pi.neg_apply]; omega⟩
  map_bwd x₁ hx₁ := by
    obtain ⟨x₂, hx₂, hsh⟩ := h.map_fwd x₁ hx₁; rw [LatticeRay.shiftCoords_iff] at hsh
    exact ⟨x₂, hx₂, LatticeRay.shiftCoords_iff.mpr fun i ↦ by
      have := hsh i; simp only [Pi.neg_apply]; omega⟩
  shadow_iff L₂ L₁ hsh :=
    (h.shadow_iff L₁ L₂ (by simpa using LatticeRay.isShift_symm hsh)).symm

private lemma barrierIsometry_trans {U₁ U₂ U₃ : Type*} [Fintype U₁] [Fintype U₂] [Fintype U₃]
    {d : ℕ} {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d} {W₃ : NimWorld U₃ d}
    {B₁ : Barrier W₁} {B₂ : Barrier W₂} {B₃ : Barrier W₃} {t₁₂ t₂₃ : Fin d → ℤ}
    (h₁₂ : IsBarrierIsometry B₁ B₂ t₁₂) (h₂₃ : IsBarrierIsometry B₂ B₃ t₂₃) :
    IsBarrierIsometry B₁ B₃ (t₁₂ + t₂₃) where
  map_fwd x₁ hx₁ := by
    obtain ⟨x₂, hx₂, h1⟩ := h₁₂.map_fwd x₁ hx₁; obtain ⟨x₃, hx₃, h2⟩ := h₂₃.map_fwd x₂ hx₂
    rw [LatticeRay.shiftCoords_iff] at h1 h2
    exact ⟨x₃, hx₃, LatticeRay.shiftCoords_iff.mpr fun i ↦ by
      have := h1 i; have := h2 i; simp only [Pi.add_apply]; omega⟩
  map_bwd x₃ hx₃ := by
    obtain ⟨x₂, hx₂, h2⟩ := h₂₃.map_bwd x₃ hx₃; obtain ⟨x₁, hx₁, h1⟩ := h₁₂.map_bwd x₂ hx₂
    rw [LatticeRay.shiftCoords_iff] at h1 h2
    exact ⟨x₁, hx₁, LatticeRay.shiftCoords_iff.mpr fun i ↦ by
      have := h1 i; have := h2 i; simp only [Pi.add_apply]; omega⟩
  shadow_iff L₁ L₃ hsh := by
    rw [LatticeRay.isShift_iff] at hsh
    by_cases hmid : ∀ j : Fin d, j ≠ L₁.axis → 0 < (L₁.coords j : ℤ) + t₁₂ j
    · let L₂ : LatticeRay d :=
        { axis := L₁.axis
          coords := fun j ↦ if j = L₁.axis then 0 else ((L₁.coords j : ℤ) + t₁₂ j).toNat
          coords_axis := by simp
          coords_pos := fun j hj ↦ by simp only [hj, ↓reduceIte]; have := hmid j hj; omega }
      have h12 : LatticeRay.IsShift t₁₂ L₁ L₂ := LatticeRay.isShift_iff.mpr ⟨rfl, fun j hj ↦ by
        simp only [L₂, hj, ↓reduceIte]; have := hmid j hj; omega⟩
      have h23 : LatticeRay.IsShift t₂₃ L₂ L₃ := LatticeRay.isShift_iff.mpr ⟨hsh.1, fun j hj ↦ by
        have := hsh.2 j hj; have := (LatticeRay.isShift_iff.mp h12).2 j hj
        simp only [Pi.add_apply] at *; omega⟩
      exact (h₁₂.shadow_iff L₁ L₂ h12).trans (h₂₃.shadow_iff L₂ L₃ h23)
    · push Not at hmid; obtain ⟨j₀, hj₀_ne, hj₀_le⟩ := hmid
      refine iff_of_false (fun hs ↦ ?_) (fun hs ↦ ?_)
      · obtain ⟨⟨n, hn⟩, _⟩ := (B₁.isShadowed_iff L₁).mp hs; rw [W₁.rayOf_seq] at hn
        obtain ⟨x₂, hx₂, hshx⟩ := h₁₂.map_fwd (L₁.point n) hn
        have := W₂.posOf_mem_interior_iff.mp (B₂.lower_subset_interior hx₂) j₀
        have := (LatticeRay.shiftCoords_iff.mp hshx) j₀
        rw [L₁.point_apply_of_ne hj₀_ne] at this; omega
      · obtain ⟨⟨n, hn⟩, _⟩ := (B₃.isShadowed_iff L₃).mp hs; rw [W₃.rayOf_seq] at hn
        obtain ⟨x₂, hx₂, hshx⟩ := h₂₃.map_bwd (L₃.point n) hn
        have := W₂.posOf_mem_interior_iff.mp (B₂.lower_subset_interior hx₂) j₀
        have h1 := (LatticeRay.shiftCoords_iff.mp hshx) j₀; have h2 := hsh.2 j₀ hj₀_ne
        rw [L₃.point_apply_of_ne (hsh.1 ▸ hj₀_ne)] at h1; simp only [Pi.add_apply] at h2; omega

private lemma latticeCoords_eq_point_of_shift {d : ℕ} {t : Fin d → ℤ} {L₁ L₂ : LatticeRay d}
    (hsh : LatticeRay.IsShift t L₁ L₂) {x₁ x₂ : LatticeCoords d}
    (hshx : LatticeRay.ShiftCoords t x₁.1 x₂.1)
    (hx₁ : ∃ n, x₁ = L₁.point n) : x₂ = L₂.point (x₂.1 L₂.axis) := by
  obtain ⟨n, rfl⟩ := hx₁
  rw [LatticeRay.isShift_iff] at hsh; rw [LatticeRay.shiftCoords_iff] at hshx
  ext j; by_cases hj : j = L₂.axis
  · rw [hj, L₂.point_apply_axis]
  · rw [L₂.point_apply_of_ne hj]
    have h1 := hshx j; have h2 := hsh.2 j (hsh.1 ▸ hj)
    rw [L₁.point_apply_of_ne (hsh.1 ▸ hj)] at h1; omega

private def pullbackBarrier {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d : ℕ}
    {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d} (B₁ : Barrier W₁) (B : Barrier W₂) (t : Fin d → ℤ) :
    Barrier W₁ where
  upper := W₁.world \ {p | ∃ x₁ x₂ : LatticeCoords d,
    W₁.posOf x₁ = p ∧ W₁.posOf x₁ ∈ B₁.lower ∧ W₂.posOf x₂ ∈ B.lower ∧
      LatticeRay.ShiftCoords t x₁.1 x₂.1}
  upper_subset := Set.sdiff_subset
  exterior_subset p hp := ⟨W₁.exterior_subset_world hp, fun ⟨_, _, h1, h2, _⟩ ↦
    (W₁.mem_exterior_iff.mp hp).2 (B₁.lower_subset_interior (h1 ▸ h2))⟩
  adj_mem_upper p q hp hq hadj := by
    refine ⟨hq, ?_⟩; rintro ⟨xq, yq, rfl, hxq₁, hyq₂, hshq⟩
    have hshq' := LatticeRay.shiftCoords_iff.mp hshq
    by_cases hp_int : p ∈ W₁.interior
    · obtain ⟨xp, hxp_pos, rfl⟩ := W₁.mem_interior_iff_exists_pos.mp hp_int
      obtain ⟨i, m, hm, hq_eq⟩ := (W₁.adj_posOf_iff_of_pos hxp_pos).mp hadj
      have hxq_eq : xq = ⟨Function.update xp.1 i m, atMostOneZero_update hxp_pos i m⟩ :=
        W₁.posOf_injective hq_eq
      have hle_x : ∀ j : Fin d, xq.1 j ≤ xp.1 j := fun j ↦ by
        rw [hxq_eq]; by_cases hji : j = i
        · subst hji; simp [hm.le]
        · simp [hji]
      have hyq_pos := W₂.posOf_mem_interior_iff.mp (B.lower_subset_interior hyq₂)
      have hyp_pos : ∀ j : Fin d, 0 < ((xp.1 j : ℤ) + t j).toNat := fun j ↦ by
        have := hshq' j; have := hle_x j; have := hyq_pos j; omega
      let yp : LatticeCoords d := ⟨fun j ↦ ((xp.1 j : ℤ) + t j).toNat, atMostOneZero_of_pos hyp_pos⟩
      have hle_y : ∀ j : Fin d, yq.1 j ≤ yp.1 j := fun j ↦ by
        have := hshq' j; have := hle_x j; have := hyq_pos j; dsimp [yp]; omega
      have hsh_p : LatticeRay.ShiftCoords t xp.1 yp.1 := LatticeRay.shiftCoords_iff.mpr fun j ↦ by
        have := hshq' j; have := hle_x j; have := hyq_pos j; dsimp [yp]; omega
      exact hp.2 ⟨xp, yp, rfl, mem_barrier_lower_of_le_coord hle_x hxq₁,
        mem_barrier_lower_of_le_coord hle_y hyq₂, hsh_p⟩
    · have hq_ext := mem_exterior_of_adj' W₁ (W₁.mem_exterior_iff.mpr ⟨hp.1, hp_int⟩) hq hadj
      exact (W₁.mem_exterior_iff.mp hq_ext).2 (B₁.lower_subset_interior hxq₁)

private lemma mem_pullbackBarrier_lower_iff {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d : ℕ}
    {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d} (B₁ : Barrier W₁) (B : Barrier W₂) (t : Fin d → ℤ)
    {x₁ : LatticeCoords d} :
    W₁.posOf x₁ ∈ (pullbackBarrier B₁ B t).lower ↔
      W₁.posOf x₁ ∈ B₁.lower ∧
        ∃ x₂ : LatticeCoords d, W₂.posOf x₂ ∈ B.lower ∧ LatticeRay.ShiftCoords t x₁.1 x₂.1 := by
  rw [Barrier.mem_lower_iff, pullbackBarrier]
  change (W₁.posOf x₁ ∈ W₁.world ∧ ¬ (W₁.posOf x₁ ∈ W₁.world ∧
    ¬ ∃ a x₂, W₁.posOf a = W₁.posOf x₁ ∧ W₁.posOf a ∈ B₁.lower ∧ W₂.posOf x₂ ∈ B.lower ∧
      LatticeRay.ShiftCoords t a.1 x₂.1)) ↔ _
  simp only [W₁.posOf_mem_world, true_and, not_not]
  constructor
  · rintro ⟨a, x₂, ha, h1, h2, hsh⟩; obtain rfl := W₁.posOf_injective ha; exact ⟨h1, x₂, h2, hsh⟩
  · rintro ⟨h1, x₂, h2, hsh⟩; exact ⟨x₁, x₂, rfl, h1, h2, hsh⟩

private lemma pullbackBarrier_isBarrierIsometry {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d : ℕ}
    {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d} {B₁ : Barrier W₁} {B₂ B' : Barrier W₂}
    {t : Fin d → ℤ} (hiso : IsBarrierIsometry B₁ B₂ t) (hsub : B'.lower ⊆ B₂.lower) :
    IsBarrierIsometry (pullbackBarrier B₁ B' t) B' t where
  map_fwd x₁ hx₁ := let ⟨_, x₂, hx₂, hsh⟩ := (mem_pullbackBarrier_lower_iff B₁ B' t).mp hx₁
    ⟨x₂, hx₂, hsh⟩
  map_bwd x₂ hx₂ := by
    obtain ⟨x₁, hx₁, hsh⟩ := hiso.map_bwd x₂ (hsub hx₂)
    exact ⟨x₁, (mem_pullbackBarrier_lower_iff B₁ B' t).mpr ⟨hx₁, x₂, hx₂, hsh⟩, hsh⟩
  shadow_iff L₁ L₂ hsh := by
    rw [Barrier.isShadowed_iff, Barrier.isShadowed_iff]
    have hsh_sym := LatticeRay.isShift_symm hsh
    have hex_iff : (∃ n, (W₁.rayOf L₁).seq n ∈ (pullbackBarrier B₁ B' t).lower) ↔
        (∃ m, (W₂.rayOf L₂).seq m ∈ B'.lower) := by
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · rw [W₁.rayOf_seq, mem_pullbackBarrier_lower_iff] at hn; obtain ⟨_, x₂, hx₂, hshx⟩ := hn
        have hx₂_eq := latticeCoords_eq_point_of_shift hsh hshx ⟨n, rfl⟩
        exact ⟨x₂.1 L₂.axis, by rw [W₂.rayOf_seq, ← hx₂_eq]; exact hx₂⟩
      · rw [W₂.rayOf_seq] at hm
        obtain ⟨x₁, hx₁, hshx⟩ := hiso.map_bwd (L₂.point m) (hsub hm)
        have hshx' : LatticeRay.ShiftCoords (-t) (L₂.point m).1 x₁.1 :=
          LatticeRay.shiftCoords_iff.mpr fun i ↦ by
            have := LatticeRay.shiftCoords_iff.mp hshx i; simp only [Pi.neg_apply]; omega
        have hx₁_eq := latticeCoords_eq_point_of_shift hsh_sym hshx' ⟨m, rfl⟩
        refine ⟨x₁.1 L₁.axis, ?_⟩; rw [W₁.rayOf_seq, mem_pullbackBarrier_lower_iff]
        exact ⟨hx₁_eq ▸ hx₁, L₂.point m, hm, hx₁_eq ▸ hshx⟩
    refine ⟨fun ⟨h1, hup₁⟩ ↦ ⟨hex_iff.mp h1, ?_⟩, fun ⟨h2, hup₂⟩ ↦ ⟨hex_iff.mpr h2, ?_⟩⟩
    · by_contra hnot₂
      have hlow₂ : W₂.posOf (L₂.point (W₂.rayOf L₂).pCompletion) ∈ B'.lower :=
        (Barrier.mem_lower_iff B').mpr ⟨W₂.posOf_mem_world _, by simpa [W₂.rayOf_seq] using hnot₂⟩
      obtain ⟨x₁, hx₁, hshx⟩ := hiso.map_bwd (L₂.point (W₂.rayOf L₂).pCompletion) (hsub hlow₂)
      have hshx' : LatticeRay.ShiftCoords (-t) (L₂.point (W₂.rayOf L₂).pCompletion).1 x₁.1 :=
        LatticeRay.shiftCoords_iff.mpr fun i ↦ by
          have := LatticeRay.shiftCoords_iff.mp hshx i; simp only [Pi.neg_apply]; omega
      have hx₁_eq := latticeCoords_eq_point_of_shift hsh_sym hshx' ⟨_, rfl⟩
      have hP₂ : (W₂.posOf (L₂.point (W₂.rayOf L₂).pCompletion)).IsP := by
        simpa [W₂.rayOf_seq] using (W₂.rayOf L₂).isP_seq_pCompletion
      have hp₁_eq : x₁.1 L₁.axis = (W₁.rayOf L₁).pCompletion :=
        ((W₁.rayOf L₁).isP_seq_iff_eq_pCompletion).mp (by
          simpa [W₁.rayOf_seq, ← hx₁_eq] using (hiso.isP_iff hx₁ (hsub hlow₂) hshx).mpr hP₂)
      have hlow₁ : (W₁.rayOf L₁).seq (W₁.rayOf L₁).pCompletion ∈
          (pullbackBarrier B₁ B' t).lower := by
        rw [W₁.rayOf_seq, ← hp₁_eq, ← hx₁_eq, mem_pullbackBarrier_lower_iff]
        exact ⟨hx₁, L₂.point (W₂.rayOf L₂).pCompletion, hlow₂, hshx⟩
      exact ((Barrier.mem_lower_iff _).mp hlow₁).2 hup₁
    · by_contra hnot₁
      have hlow₁ : W₁.posOf (L₁.point (W₁.rayOf L₁).pCompletion) ∈
          (pullbackBarrier B₁ B' t).lower :=
        (Barrier.mem_lower_iff _).mpr ⟨W₁.posOf_mem_world _, by simpa [W₁.rayOf_seq] using hnot₁⟩
      obtain ⟨hx₁, x₂, hx₂, hshx⟩ := (mem_pullbackBarrier_lower_iff B₁ B' t).mp hlow₁
      have hx₂_eq := latticeCoords_eq_point_of_shift hsh hshx ⟨_, rfl⟩
      have hP₁ : (W₁.posOf (L₁.point (W₁.rayOf L₁).pCompletion)).IsP := by
        simpa [W₁.rayOf_seq] using (W₁.rayOf L₁).isP_seq_pCompletion
      have hp₂_eq : x₂.1 L₂.axis = (W₂.rayOf L₂).pCompletion :=
        ((W₂.rayOf L₂).isP_seq_iff_eq_pCompletion).mp (by
          simpa [W₂.rayOf_seq, ← hx₂_eq] using (hiso.isP_iff hx₁ (hsub hx₂) hshx).mp hP₁)
      have hlow₂ : (W₂.rayOf L₂).seq (W₂.rayOf L₂).pCompletion ∈ B'.lower := by
        rw [W₂.rayOf_seq, ← hp₂_eq, ← hx₂_eq]; exact hx₂
      exact ((Barrier.mem_lower_iff B').mp hlow₂).2 hup₂

/-- Reflexivity of near equivalence (`main.tex`, line 898). -/
theorem NearlyEquivalent.refl {c : ℕ} (hc : 0 < c) : NearlyEquivalent c c hc hc := by
  let B := exteriorBarrier (tripodWorld c hc)
  refine ⟨B, B, 0, ?_, ⟨fun x hx ↦ ⟨x, hx, LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩,
    fun y hy ↦ ⟨y, hy, LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩,
    fun L₁ L₂ hsh ↦ by rw [LatticeRay.isShift_zero_iff.mp hsh]⟩⟩
  refine ⟨(tripodWorld c hc).posOf (posTriple' Nat.one_pos Nat.one_pos Nat.one_pos), ?_⟩
  simp only [B, exteriorBarrier_lower, NimWorld.posOf_mem_interior_iff]
  intro i; fin_cases i <;> decide

/-- Symmetry of near equivalence (`main.tex`, line 898). -/
theorem NearlyEquivalent.symm {c₁ c₂ : ℕ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    (h : NearlyEquivalent c₁ c₂ hc₁ hc₂) : NearlyEquivalent c₂ c₁ hc₂ hc₁ := by
  obtain ⟨B₁, B₂, t, ⟨p, hp⟩, hiso⟩ := h
  obtain ⟨x, rfl⟩ : p ∈ Set.range (tripodWorld c₁ hc₁).posOf :=
    (tripodWorld c₁ hc₁).world_eq_range_posOf ▸ ((Barrier.mem_lower_iff B₁).mp hp).1
  obtain ⟨y, hy, _⟩ := hiso.map_fwd x hp
  exact ⟨B₂, B₁, -t, ⟨_, hy⟩, barrierIsometry_symm hiso⟩

private lemma trans_of_isometry {c₁ c₂ c₃ : ℕ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂} {hc₃ : 0 < c₃}
    {B₁ : Barrier (tripodWorld c₁ hc₁)} {B₂ B₂' : Barrier (tripodWorld c₂ hc₂)}
    {B₃ : Barrier (tripodWorld c₃ hc₃)} {t₁₂ t₂₃ : Fin 3 → ℤ}
    (h₁₂ : IsBarrierIsometry B₁ B₂ t₁₂) (h₂₃ : IsBarrierIsometry B₂' B₃ t₂₃)
    (hne₁ : B₁.lower.Nonempty) (hne₂ : B₂'.lower.Nonempty) :
    ∃ (B₁' : Barrier (tripodWorld c₁ hc₁)) (B₃' : Barrier (tripodWorld c₃ hc₃)),
      B₁'.lower.Nonempty ∧ IsBarrierIsometry B₁' B₃' (t₁₂ + t₂₃) := by
  obtain ⟨p₁, hp₁⟩ := hne₁; obtain ⟨p₂', hp₂'⟩ := hne₂
  obtain ⟨x₁, rfl⟩ : p₁ ∈ Set.range (tripodWorld c₁ hc₁).posOf :=
    (tripodWorld c₁ hc₁).world_eq_range_posOf ▸ ((Barrier.mem_lower_iff B₁).mp hp₁).1
  obtain ⟨x₂, hx₂, _⟩ := h₁₂.map_fwd x₁ hp₁
  obtain ⟨x₂', rfl⟩ : p₂' ∈ Set.range (tripodWorld c₂ hc₂).posOf :=
    (tripodWorld c₂ hc₂).world_eq_range_posOf ▸ ((Barrier.mem_lower_iff B₂').mp hp₂').1
  let B := B₂.sup B₂'
  have hx₂_pos := (tripodWorld c₂ hc₂).posOf_mem_interior_iff.mp (B₂.lower_subset_interior hx₂)
  let z : LatticeCoords 3 := ⟨fun i ↦ max (x₂.1 i) (x₂'.1 i), atMostOneZero_of_pos fun i ↦
    lt_of_lt_of_le (hx₂_pos i) (le_max_left _ _)⟩
  have hz_mem : (tripodWorld c₂ hc₂).posOf z ∈ B.lower := by
    rw [Barrier.sup_lower]
    exact ⟨mem_barrier_lower_of_le_coord (fun i ↦ le_max_left _ _) hx₂,
      mem_barrier_lower_of_le_coord (fun i ↦ le_max_right _ _) hp₂'⟩
  have hsub₁ : B.lower ⊆ B₂.lower := by rw [Barrier.sup_lower]; exact Set.inter_subset_left
  have hsub₂ : B.lower ⊆ B₂'.lower := by rw [Barrier.sup_lower]; exact Set.inter_subset_right
  have isoA := pullbackBarrier_isBarrierIsometry h₁₂ hsub₁
  have isoB :=
    barrierIsometry_symm (pullbackBarrier_isBarrierIsometry (barrierIsometry_symm h₂₃) hsub₂)
  obtain ⟨x₁z, hx₁z, _⟩ := isoA.map_bwd z hz_mem
  exact ⟨pullbackBarrier B₁ B t₁₂, pullbackBarrier B₃ B (-t₂₃), ⟨_, hx₁z⟩,
    by simpa [sub_eq_add_neg] using barrierIsometry_trans isoA isoB⟩

/-- Transitivity of near equivalence (`main.tex`, lines 898–899): intersect the middle-world
barrier lower sets `L_ab ∩ L_bc` (`(B₂.sup B₂').lower`, shown nonempty by upward closure on
`ℕ_{>0}³`) and pull back / push forward the barrier isomorphisms. -/
theorem NearlyEquivalent.trans {c₁ c₂ c₃ : ℕ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂} {hc₃ : 0 < c₃}
    (h₁₂ : NearlyEquivalent c₁ c₂ hc₁ hc₂) (h₂₃ : NearlyEquivalent c₂ c₃ hc₂ hc₃) :
    NearlyEquivalent c₁ c₃ hc₁ hc₃ := by
  obtain ⟨_, _, _, hne₁, hiso₁₂⟩ := h₁₂; obtain ⟨_, _, _, hne₂, hiso₂₃⟩ := h₂₃
  obtain ⟨B₁', B₃', hne, hiso⟩ := trans_of_isometry hiso₁₂ hiso₂₃ hne₁ hne₂
  exact ⟨B₁', B₃', _, hne, hiso⟩

/-- Zero-shift transitivity specialization matching `main.tex` lines 898–899: when `h₁₂` and `h₂₃`
have zero shift on `B₁, B₂` and `B₂', B₃`, their intersected middle barrier `B₂.sup B₂'` gives
a zero-shift barrier isomorphism directly. -/
theorem exists_isBarrierIsometry_zero_inter {c₁ c₂ c₃ : ℕ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {hc₃ : 0 < c₃} {B₁ : Barrier (tripodWorld c₁ hc₁)} {B₂ B₂' : Barrier (tripodWorld c₂ hc₂)}
    {B₃ : Barrier (tripodWorld c₃ hc₃)} (h₁₂ : IsBarrierIsometry B₁ B₂ 0)
    (h₂₃ : IsBarrierIsometry B₂' B₃ 0) (hne₁ : B₁.lower.Nonempty) (hne₂ : B₂'.lower.Nonempty) :
    ∃ (B₁' : Barrier (tripodWorld c₁ hc₁)) (B₃' : Barrier (tripodWorld c₃ hc₃)),
      B₁'.lower.Nonempty ∧ IsBarrierIsometry B₁' B₃' 0 := by
  simpa using trans_of_isometry h₁₂ h₂₃ hne₁ hne₂

/-- Bundled `Equivalence` instance for `NearlyEquivalent` on positive centers `{c : ℕ // 0 < c}`. -/
theorem nearlyEquivalentEquiv :
    Equivalence (fun a b : {c : ℕ // 0 < c} ↦ NearlyEquivalent a.1 b.1 a.2 b.2) where
  refl a := NearlyEquivalent.refl a.2
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

private lemma trivialCenter_geLowerBarrier_isometry {c₁ k₁ c₂ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ = 2 ^ k₁ - 1) (hk₂ : 1 ≤ k₂) (hc₂_pos : 0 < c₂)
    (hc₂ : c₂ = 2 ^ k₂ - 1) :
    IsBarrierIsometry
      (geLowerBarrier (tripodWorld c₁ hc₁_pos) (max c₁ c₂ + 1))
      (geLowerBarrier (tripodWorld c₂ hc₂_pos) (max c₁ c₂ + 1)) 0 := by
  let M := max c₁ c₂ + 1
  have isP_lt_iff : ∀ {c k : ℕ} (hk : 1 ≤ k) (hc_pos : 0 < c) (hc : c = 2 ^ k - 1) (hcM : c < M)
      (L : LatticeRay 3) (hcoords : ∀ j : Fin 3, j ≠ L.axis → M ≤ L.coords j) (m : ℕ),
      ((tripodWorld c hc_pos).posOf (L.point m)).IsP ↔
        (L.point m).1 0 ^^^ (L.point m).1 1 ^^^ (L.point m).1 2 = 0 := by
    intro c k hk hc_pos hc hcM L hcoords m
    let u := if L.axis = 0 then L.coords 1 else L.coords 0
    let v := if L.axis = 2 then L.coords 1 else L.coords 2
    have hu : M ≤ u := by
      dsimp [u]; split_ifs with h
      · exact hcoords 1 (by rw [h]; decide)
      · exact hcoords 0 (fun h0 ↦ h h0.symm)
    have hxor_pt : (L.point m).1 0 ^^^ (L.point m).1 1 ^^^ (L.point m).1 2 = u ^^^ v ^^^ m := by
      dsimp [u, v]
      rcases fin3_cases' L.axis with hax | hax | hax <;> rw [hax]
      · simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide]
        rw [(congrArg (fun a ↦ (L.point m).1 a) hax).symm.trans (L.point_apply_axis m),
          L.point_apply_of_ne (by rw [hax]; decide), L.point_apply_of_ne (by rw [hax]; decide),
          Nat.xor_assoc m, Nat.xor_comm m]
      · simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
        rw [(congrArg (fun a ↦ (L.point m).1 a) hax).symm.trans (L.point_apply_axis m),
          L.point_apply_of_ne (by rw [hax]; decide), L.point_apply_of_ne (by rw [hax]; decide),
          Nat.xor_assoc (L.coords 0), Nat.xor_comm m, ← Nat.xor_assoc]
      · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        rw [(congrArg (fun a ↦ (L.point m).1 a) hax).symm.trans (L.point_apply_axis m),
          L.point_apply_of_ne (by rw [hax]; decide), L.point_apply_of_ne (by rw [hax]; decide)]
    rw [isP_tripodWorld_ray_point_iff hc_pos L m, hxor_pt]
    change (m = 0 ∧ u = v ∧ u ≠ c) ∨ (0 < m ∧ tripodMexArray c u v = m) ↔ u ^^^ v ^^^ m = 0
    rw [tripodMexArray_trivialCenter hk hc]
    have hnot : ¬ ((u = 0 ∨ u = c) ∧ (v = 0 ∨ v = c)) := by omega
    simp only [hnot, ↓reduceIte]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have huc : u ≠ c := by omega
      simp [huc, Nat.xor_eq_zero_iff]
    · simp only [hm0.ne', false_and, false_or]
      rw [Nat.xor_eq_zero_iff, eq_comm]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm0, h⟩⟩
  refine ⟨fun x hx ↦ ⟨x, (posOf_mem_geLowerBarrier_lower_iff _ _).mpr
      ((posOf_mem_geLowerBarrier_lower_iff _ _).mp hx),
      LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩,
    fun y hy ↦ ⟨y, (posOf_mem_geLowerBarrier_lower_iff _ _).mpr
      ((posOf_mem_geLowerBarrier_lower_iff _ _).mp hy),
      LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩,
    fun L₁ L₂ hsh ↦ ?_⟩
  obtain rfl := LatticeRay.isShift_zero_iff.mp hsh
  rw [isShadowed_geLowerBarrier_iff _ (by omega), isShadowed_geLowerBarrier_iff _ (by omega)]
  exact and_congr_right fun hcoords ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ by
    rw [isP_lt_iff hk₁ hc₁_pos hc₁ (by omega) L₁ hcoords m,
      isP_lt_iff hk₂ hc₂_pos hc₂ (by omega) L₁ hcoords m]

/-- Any two trivial centers `c₁ = 2 ^ k₁ - 1` and `c₂ = 2 ^ k₂ - 1` (`k₁, k₂ ≥ 1`) are nearly
equivalent (`main.tex`, line 900). -/
theorem nearlyEquivalent_trivialCenters {c₁ k₁ c₂ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hc₁_pos : 0 < c₁)
    (hc₁ : c₁ = 2 ^ k₁ - 1) (hk₂ : 1 ≤ k₂) (hc₂_pos : 0 < c₂) (hc₂ : c₂ = 2 ^ k₂ - 1) :
    NearlyEquivalent c₁ c₂ hc₁_pos hc₂_pos := by
  let M := max c₁ c₂ + 1
  have hM : 0 < M := Nat.succ_pos _
  refine ⟨geLowerBarrier (tripodWorld c₁ hc₁_pos) M,
    geLowerBarrier (tripodWorld c₂ hc₂_pos) M, 0, ?_,
    trivialCenter_geLowerBarrier_isometry hk₁ hc₁_pos hc₁ hk₂ hc₂_pos hc₂⟩
  refine ⟨(tripodWorld c₁ hc₁_pos).posOf (posTriple' hM hM hM), ?_⟩
  rw [posOf_mem_geLowerBarrier_lower_iff]
  intro i; fin_cases i <;> simp [posTriple', M]

/-- Centers `2` and `5` are nearly equivalent (`main.tex`, line 900). -/
theorem nearlyEquivalent_two_five : NearlyEquivalent 2 5 (by decide) (by decide) := by
  refine ⟨twoEightBarrier, fiveEightBarrier, 0, ?_, two_five_barrierIsometry⟩
  refine ⟨(tripodWorld 2 (by decide)).posOf
    (posTriple' (by decide : 0 < 8) (by decide : 0 < 8) (by decide : 0 < 8)), ?_⟩
  rw [twoEightBarrier, posOf_mem_geLowerBarrier_lower_iff]
  intro i; fin_cases i <;> decide

private lemma two_pow_le_of_testBit_true {z m : ℕ} (hz : z.testBit m = true) : 2 ^ m ≤ z := by
  by_contra hlt; push Not at hlt
  exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt hlt).symm.trans hz)

private lemma testBit_add_lt_pow {m d : ℕ} (hd : d < 2 ^ m) : (2 ^ m + d).testBit m = true := by
  rw [show 2 ^ m + d = 2 ^ m * 1 + d by rw [Nat.mul_one], Nat.testBit_two_pow_mul_add 1 hd]; simp

/-- Sharpness theorem (`main.tex`, line 900): centers `1` and `2` are **not** nearly equivalent
for any nonempty lower-set barriers and any integer translation `t : Fin 3 → ℤ`. -/
theorem not_nearlyEquivalent_one_two : ¬ NearlyEquivalent 1 2 Nat.one_pos (by decide) := by
  rintro ⟨B₁, B₂, t, ⟨p₀, hp₀⟩, hiso⟩
  obtain ⟨x₀, rfl⟩ : p₀ ∈ Set.range (tripodWorld 1 Nat.one_pos).posOf :=
    (tripodWorld 1 Nat.one_pos).world_eq_range_posOf ▸ ((Barrier.mem_lower_iff B₁).mp hp₀).1
  obtain ⟨y₀, hy₀, hsh₀⟩ := hiso.map_fwd x₀ hp₀
  have hsh₀' := LatticeRay.shiftCoords_iff.mp hsh₀
  have hx₀_pos :=
    (tripodWorld 1 Nat.one_pos).posOf_mem_interior_iff.mp (B₁.lower_subset_interior hp₀)
  have hy₀_pos :=
    (tripodWorld 2 (by decide)).posOf_mem_interior_iff.mp (B₂.lower_subset_interior hy₀)
  let m := x₀.1 0 + x₀.1 1 + x₀.1 2 + (t 0).natAbs + (t 1).natAbs + (t 2).natAbs + 32
  have hm_big : m < 2 ^ m := Nat.lt_two_pow_self
  have eval_pair : ∀ (x y z : ℕ), x₀.1 0 ≤ x → x₀.1 1 ≤ y → x₀.1 2 ≤ z → x ^^^ y ^^^ z = 0 →
      ∀ (u v w : ℕ), (u : ℤ) = (x : ℤ) + t 0 → (v : ℤ) = (y : ℤ) + t 1 →
        (w : ℤ) = (z : ℤ) + t 2 → tripodMexArray 2 u v = w := by
    intro x y z hx hy hz hxor u v w hu hv hw
    have hxp : 0 < x := lt_of_lt_of_le (hx₀_pos 0) hx
    have hyp : 0 < y := lt_of_lt_of_le (hx₀_pos 1) hy
    have hzp : 0 < z := lt_of_lt_of_le (hx₀_pos 2) hz
    let px := posTriple' hxp hyp hzp
    have hpx_mem : (tripodWorld 1 Nat.one_pos).posOf px ∈ B₁.lower :=
      mem_barrier_lower_of_le_coord (fun i ↦ by fin_cases i <;> assumption) hp₀
    have hup : 0 < u := by
      have := hsh₀' 0; have := hy₀_pos 0; change (y₀.1 0 : ℤ) = (x₀.1 0 : ℤ) + t 0 at *; omega
    have hvp : 0 < v := by
      have := hsh₀' 1; have := hy₀_pos 1; change (y₀.1 1 : ℤ) = (x₀.1 1 : ℤ) + t 1 at *; omega
    have hwp : 0 < w := by
      have := hsh₀' 2; have := hy₀_pos 2; change (y₀.1 2 : ℤ) = (x₀.1 2 : ℤ) + t 2 at *; omega
    obtain ⟨py, hpy_mem, hshy⟩ := hiso.map_fwd px hpx_mem
    have hshy' := LatticeRay.shiftCoords_iff.mp hshy
    have hpy_eq : py = posTriple' hup hvp hwp := by
      ext i; fin_cases i <;> [have := hshy' 0; have := hshy' 1; have := hshy' 2] <;>
        [change (py.1 0 : ℤ) = (x : ℤ) + t 0 at *;
          change (py.1 1 : ℤ) = (y : ℤ) + t 1 at *;
          change (py.1 2 : ℤ) = (z : ℤ) + t 2 at *] <;>
        [change py.1 0 = u; change py.1 1 = v; change py.1 2 = w] <;> omega
    have hisP₁ : ((tripodWorld 1 Nat.one_pos).posOf px).IsP :=
      (isP_tripodWorld_one_pos_iff hxp hyp hzp).mpr (Or.inl hxor)
    have hisP₂ := (hiso.isP_iff hpx_mem hpy_mem hshy).mp hisP₁
    rwa [hpy_eq, posTriple', isP_tripodWorld_pos_iff (by decide) hup hvp hwp] at hisP₂
  have diag_contra : ∀ (x y : ℕ), 2 ^ m - 1 ≤ x → 2 ^ m - 1 ≤ y →
      (x : ℤ) + t 0 = (y : ℤ) + t 1 → (x ^^^ y).testBit m = true → False := by
    intro x y hx_ge hy_ge hxy hbit
    set z := x ^^^ y; have hz_ge : 2 ^ m ≤ z := two_pow_le_of_testBit_true hbit
    set u := ((x : ℤ) + t 0).toNat; set v := ((y : ℤ) + t 1).toNat; set w := ((z : ℤ) + t 2).toNat
    have hu_eq : u = v := by omega
    have hu_ge : 24 ≤ u := by omega
    have hw_ge : 1 ≤ w := by omega
    have hmex := eval_pair x y z (by omega) (by omega) (by omega) (by simp [z, Nat.xor_self])
      u v w (by omega) (by omega) (by omega)
    rw [← hu_eq, (tripodMexArray_diag_eq_zero_iff (by decide : 0 < 2) (by omega : 0 < u)).mpr
      (by omega)] at hmex
    omega
  rcases lt_trichotomy (t 0) (t 1) with h01 | h01 | h10
  · let δ := (t 1 - t 0).natAbs
    have hδ_lt : δ < 2 ^ m := by omega
    let x := 2 ^ m - 1 + δ; let y := 2 ^ m - 1
    have hx_bit : x.testBit m = true := by
      rw [show x = 2 ^ m + (δ - 1) by omega]; exact testBit_add_lt_pow (by omega)
    have hy_bit : y.testBit m = false :=
      Nat.testBit_eq_false_of_lt (Nat.sub_one_lt (Nat.two_pow_pos m).ne')
    exact diag_contra x y (by dsimp [x]; omega) le_rfl (by dsimp [x, y, δ]; omega)
      (by simp [hx_bit, hy_bit])
  · let x := 2 ^ m - 1; let y := 2 ^ m + 2; set z := x ^^^ y
    have hx_bit : x.testBit m = false :=
      Nat.testBit_eq_false_of_lt (Nat.sub_one_lt (Nat.two_pow_pos m).ne')
    have hy_bit : y.testBit m = true := testBit_add_lt_pow (by omega : 2 < 2 ^ m)
    have hz_ge : 2 ^ m ≤ z := two_pow_le_of_testBit_true (by simp [z, hx_bit, hy_bit])
    set u := ((x : ℤ) + t 0).toNat; set v := ((y : ℤ) + t 1).toNat; set w := ((z : ℤ) + t 2).toNat
    have hv_eq : v = u + 3 := by
      have hx' : x = 2 ^ m - 1 := rfl; have hy' : y = 2 ^ m + 2 := rfl; omega
    have hu_ge : 24 ≤ u := by have hx' : x = 2 ^ m - 1 := rfl; omega
    have hw_ge : 7 ≤ w := by omega
    have hmex := eval_pair x y z (by dsimp [x]; omega) (by dsimp [y]; omega) (by omega)
      (by simp [z, Nat.xor_self]) u v w (by omega) (by omega) (by omega)
    have hle6 : tripodMexArray 2 u v ≤ 6 :=
      (tripodMexArray_two_le_six_iff hu_ge (b := v)).mpr ⟨by omega, by omega⟩
    omega
  · let δ := (t 0 - t 1).natAbs
    have hδ_lt : δ < 2 ^ m := by omega
    let x := 2 ^ m - 1; let y := 2 ^ m - 1 + δ
    have hx_bit : x.testBit m = false :=
      Nat.testBit_eq_false_of_lt (Nat.sub_one_lt (Nat.two_pow_pos m).ne')
    have hy_bit : y.testBit m = true := by
      rw [show y = 2 ^ m + (δ - 1) by omega]; exact testBit_add_lt_pow (by omega)
    exact diag_contra x y le_rfl (by dsimp [y]; omega) (by dsimp [x, y, δ]; omega)
      (by simp [hx_bit, hy_bit])

end Papers.arxiv_2401_07943
