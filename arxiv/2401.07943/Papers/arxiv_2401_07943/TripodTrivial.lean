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

public import Mathlib.Data.Nat.Size
public import Papers.arxiv_2401_07943.MisereNim
public import Papers.arxiv_2401_07943.TripodNim

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Tripod Nim Trivial Centers, Partial Barrier Isometry, and Row Periods

This module formalizes Section 7.1 (*Trivial Centers*) and the trivial-center row period theorem of
Section 8 of Aidan Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`), under standard Lean
axioms:
1. Center `1` Tripod Nim identified with 3-stack Misère Nim (`tripodWorld_one_posOf`,
   `isP_tripodWorld_one_iff`, `isP_tripodWorld_one_pos_iff`).
2. Exterior barrier `exteriorBarrier`, sub-center middle set `subCenterMiddleSet`, partial barrier
   isometry `subCenter_partialBarrierIsometry`, and `isP_tripodWorld_subCenter_iff` for all `n > 0`.
3. Proposition 7.1 (`isP_tripodWorld_all_eq_iff`) and explicit Figure 7 winning move
   (`exists_lt_xor_of_not_two_pow_sub_one`, `winning_move_tripodWorld_all_eq`).
4. Theorem 6 (`leBarrier`, `trivialCenter_barrierIsometry`, `isP_tripodWorld_trivialCenter_iff`)
   and closed-form mex array (`tripodMexArray_trivialCenter`, `tripodMexArray_trivialCenter_of_gt`).
5. Minimal positive eventual additive row period `2 ^ d.size` for trivial centers
   (`two_pow_size_gt_and_minimal`, `tripodMexArray_trivialCenter_add_period`,
   `two_pow_size_dvd_of_tripodMexArray_trivialCenter_period`,
   `tripodRay_pCompletion_trivialCenter_period`).

## Main declarations

- `tripodWorld_one_posOf`, `isP_tripodWorld_one_iff`, `isP_tripodWorld_one_pos_iff`
- `exteriorBarrier`, `subCenterMiddleSet`, `subCenter_partialBarrierIsometry`,
  `isP_tripodWorld_subCenter_iff`
- `isP_tripodWorld_all_eq_iff`, `exists_lt_xor_of_not_two_pow_sub_one`,
  `winning_move_tripodWorld_all_eq`
- `leBarrier`, `trivialCenter_barrierIsometry`, `isP_tripodWorld_trivialCenter_iff`,
  `tripodMexArray_trivialCenter`, `tripodMexArray_trivialCenter_of_gt`
- `two_pow_size_gt_and_minimal`, `tripodMexArray_trivialCenter_add_period`,
  `two_pow_size_dvd_of_tripodMexArray_trivialCenter_period`,
  `tripodRay_pCompletion_trivialCenter_period`

## Source correspondence

- Section 7.1 (`main.tex`, lines 805–884, `arXiv:2401.07943v1`): center-`1` misère Nim equivalence,
  Theorem 6 (*Analysis of Trivial Centers*), sub-center partial barrier isomorphism,
  Proposition 7.1, Figure 7 winning response, and full barrier isomorphism on `leBarrier`.
- Section 8 (`main.tex`, line 906, `arXiv:2401.07943v1`): minimal positive eventual additive period
  `2 ^ d.size` of row `d` for trivial centers `n = 2 ^ k - 1`.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Three-Stack Nim Helpers and Center `1` = 3-Stack Misère Nim -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private def posTriple {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    LatticeCoords 3 :=
  ⟨![a, b, d], atMostOneZero_of_pos fun i ↦ by
    fin_cases i <;> first | exact ha | exact hb | exact hd⟩

private lemma nimSum_vec3 (a b d : ℕ) : nimSum ![a, b, d] = a ^^^ b ^^^ d := by
  rw [nimSum_cons, nimSum_cons, nimSum_cons, nimSum_zero_stacks]; simp [Nat.xor_assoc]

private lemma isP_normalNimWorld_vec3_iff (x : LatticeCoords 3) :
    ((normalNimWorld 3).posOf x).IsP ↔ x.1 0 ^^^ x.1 1 ^^^ x.1 2 = 0 := by
  have heq : x.1 = ![x.1 0, x.1 1, x.1 2] := by ext i; fin_cases i <;> rfl
  rw [normalNimWorld_posOf, isP_ofNimStacks_iff, isPPosition_nimDigraph_iff,
    congrArg nimSum heq, nimSum_vec3]

private lemma isP_tripodWorld_point_zero_iff {c : ℕ} (hc : 0 < c) (L : LatticeRay 3) :
    ((tripodWorld c hc).posOf (L.point 0)).IsP ↔
      ((normalNimWorld 3).posOf (L.point 0)).IsP ∧ ∃ j : Fin 3, j ≠ L.axis ∧ L.coords j ≠ c := by
  rw [isP_normalNimWorld_vec3_iff]
  have hax0 : (L.point 0).1 L.axis = 0 := L.point_apply_axis 0
  have hp0 : ∀ {i : Fin 3}, i ≠ L.axis → (L.point 0).1 i = L.coords i := fun h ↦
    L.point_apply_of_ne h 0
  have hcpos : ∀ {i : Fin 3}, i ≠ L.axis → 0 < L.coords i := L.coords_pos _
  rcases fin3_cases L.axis with hax | hax | hax
  · have hz : (L.point 0).1 0 = 0 := hax ▸ hax0
    have hpt : L.point 0 = ⟨![0, L.coords 1, L.coords 2], atMostOneZero_triple
        (Or.inr (Or.inr ⟨hcpos (by rw [hax]; decide), hcpos (by rw [hax]; decide)⟩))⟩ := by
      ext j; fin_cases j <;> simp [hz, hax, hp0]
    rw [hpt, isP_tripodWorld_zero_first_iff hc (hcpos (by rw [hax]; decide))
      (hcpos (by rw [hax]; decide))]
    change (L.coords 1 = L.coords 2 ∧ L.coords 1 ≠ c) ↔
      (0 ^^^ L.coords 1 ^^^ L.coords 2 = 0 ∧ ∃ j : Fin 3, j ≠ L.axis ∧ L.coords j ≠ c)
    rw [Nat.zero_xor, Nat.xor_eq_zero_iff, hax]
    refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, 1, by decide, hne⟩, fun ⟨heq, j, hj, hne⟩ ↦ ⟨heq, ?_⟩⟩
    rcases fin3_cases j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | exact hne | rwa [heq]
  · have hz : (L.point 0).1 1 = 0 := hax ▸ hax0
    have hpt : L.point 0 = ⟨![L.coords 0, 0, L.coords 2], atMostOneZero_triple
        (Or.inr (Or.inl ⟨hcpos (by rw [hax]; decide), hcpos (by rw [hax]; decide)⟩))⟩ := by
      ext j; fin_cases j <;> simp [hz, hax, hp0]
    rw [hpt, isP_tripodWorld_zero_second_iff hc (hcpos (by rw [hax]; decide))
      (hcpos (by rw [hax]; decide))]
    change (L.coords 0 = L.coords 2 ∧ L.coords 0 ≠ c) ↔
      (L.coords 0 ^^^ 0 ^^^ L.coords 2 = 0 ∧ ∃ j : Fin 3, j ≠ L.axis ∧ L.coords j ≠ c)
    rw [Nat.xor_zero, Nat.xor_eq_zero_iff, hax]
    refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, 0, by decide, hne⟩, fun ⟨heq, j, hj, hne⟩ ↦ ⟨heq, ?_⟩⟩
    rcases fin3_cases j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | exact hne | rwa [heq]
  · have hz : (L.point 0).1 2 = 0 := hax ▸ hax0
    have hpt : L.point 0 = ⟨![L.coords 0, L.coords 1, 0], atMostOneZero_triple
        (Or.inl ⟨hcpos (by rw [hax]; decide), hcpos (by rw [hax]; decide)⟩)⟩ := by
      ext j; fin_cases j <;> simp [hz, hax, hp0]
    rw [hpt, isP_tripodWorld_zero_third_iff hc (hcpos (by rw [hax]; decide))
      (hcpos (by rw [hax]; decide))]
    change (L.coords 0 = L.coords 1 ∧ L.coords 0 ≠ c) ↔
      (L.coords 0 ^^^ L.coords 1 ^^^ 0 = 0 ∧ ∃ j : Fin 3, j ≠ L.axis ∧ L.coords j ≠ c)
    rw [Nat.xor_zero, Nat.xor_eq_zero_iff, hax]
    refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, 0, by decide, hne⟩, fun ⟨heq, j, hj, hne⟩ ↦ ⟨heq, ?_⟩⟩
    rcases fin3_cases j with rfl | rfl | rfl <;> first | exact (hj rfl).elim | exact hne | rwa [heq]

/-- Every world position of `tripodWorld 1 Nat.one_pos` coincides with the corresponding 3-stack
misère Nim star position in `misereStarWorld 3`. -/
@[simp]
theorem tripodWorld_one_posOf (x : LatticeCoords 3) :
    (tripodWorld 1 Nat.one_pos).posOf x = (misereStarWorld 3 (by decide)).posOf x := by
  rw [misereStarWorld_posOf]; ext u w
  · cases u <;> simp
  · by_cases hx : ∀ i : Fin 3, 0 < x.1 i
    · rw [(tripodWorld 1 Nat.one_pos).posOf_graph_of_pos hx, tripodWorld_graph]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some i | some i, none => simp [hx i]
    · push Not at hx; obtain ⟨i₀, hi₀_le⟩ := hx
      have hi₀ : x.1 i₀ = 0 := Nat.eq_zero_of_le_zero hi₀_le
      have hpos_ne : ∀ j : Fin 3, j ≠ i₀ → 0 < x.1 j := fun j hj ↦
        Nat.pos_of_ne_zero fun h0 ↦ hj (mem_atMostOneZero_iff.mp x.2 j i₀ h0 hi₀)
      rw [(tripodWorld 1 Nat.one_pos).posOf_graph_of_eq_zero hi₀, tripodWorld_graph,
        tripodWorld_leaf, SimpleGraph.deleteIncidenceSet_adj]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some j | some j, none =>
        by_cases hji : j = i₀; · subst hji; simp [hi₀]
        · simp [hji, hpos_ne j hji]

/-- The world of `tripodWorld 1 Nat.one_pos` equals `(misereStarWorld 3 (by decide)).world`. -/
theorem tripodWorld_one_world :
    (tripodWorld 1 Nat.one_pos).world = (misereStarWorld 3 (by decide)).world := by
  rw [NimWorld.world_eq_range_posOf, NimWorld.world_eq_range_posOf]; ext p; simp

/-- The interior of `tripodWorld 1 Nat.one_pos` equals
`(misereStarWorld 3 (by decide)).interior`. -/
theorem tripodWorld_one_interior :
    (tripodWorld 1 Nat.one_pos).interior = (misereStarWorld 3 (by decide)).interior := by
  ext p; rw [NimWorld.mem_interior_iff_exists_pos, NimWorld.mem_interior_iff_exists_pos]; simp

/-- The exterior of `tripodWorld 1 Nat.one_pos` equals
`(misereStarWorld 3 (by decide)).exterior`. -/
theorem tripodWorld_one_exterior :
    (tripodWorld 1 Nat.one_pos).exterior = (misereStarWorld 3 (by decide)).exterior := by
  ext p; rw [NimWorld.mem_exterior_iff, NimWorld.mem_exterior_iff, tripodWorld_one_world,
    tripodWorld_one_interior]

/-- A position in `tripodWorld 1 Nat.one_pos` is a normal-play P-position if and only if its leaf
tuple is a 3-stack misère Nim P-position. -/
theorem isP_tripodWorld_one_iff (x : LatticeCoords 3) :
    ((tripodWorld 1 Nat.one_pos).posOf x).IsP ↔
      IsMiserePPosition (nimDigraph 3) (wellFounded_nimDigraph 3) x.1 := by
  rw [tripodWorld_one_posOf, misereStarWorld_posOf, isP_starMiserePos_iff]

/-- Interior P-position characterization of center-`1` Tripod Nim deduced from 3-stack misère Nim:
`(1, (a, b, d))` (`0 < a, b, d`) is a P-position iff `a ^^^ b ^^^ d = 0` or
`a = 1 ∧ b = 1 ∧ d = 1`. -/
theorem isP_tripodWorld_one_pos_iff {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ((tripodWorld 1 Nat.one_pos).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [ha, hb, hd])⟩).IsP ↔
      a ^^^ b ^^^ d = 0 ∨ (a = 1 ∧ b = 1 ∧ d = 1) := by
  rw [isP_tripodWorld_one_iff, isMiserePPosition_nimDigraph_iff_nimSum, nimSum_vec3]
  by_cases hall : a = 1 ∧ b = 1 ∧ d = 1
  · rcases hall with ⟨rfl, rfl, rfl⟩
    have hnot : ¬ ∃ i : Fin 3, 1 < (![1, 1, 1] : Fin 3 → ℕ) i := by
      rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
    simp [hnot]
  · have hex : ∃ i : Fin 3, 1 < (![a, b, d] : Fin 3 → ℕ) i := by
      by_contra hno; push Not at hno
      have h0 : a ≤ 1 := by simpa using hno 0
      have h1 : b ≤ 1 := by simpa using hno 1
      have h2 : d ≤ 1 := by simpa using hno 2
      exact hall ⟨by omega, by omega, by omega⟩
    simp [hex, hall]

/-! ### 2. Exterior Barrier and Sub-Center Partial Barrier Isometry -/

private lemma mem_exterior_of_adj {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    {p q : ForestNimPos U} (hp : p ∈ W.exterior) (hq : q ∈ W.world)
    (hadj : (forestNimDigraph U).Adj p q) : q ∈ W.exterior := by
  classical
  refine W.mem_exterior_iff.mpr ⟨hq, fun hq_int ↦ ?_⟩
  obtain ⟨x, rfl⟩ : p ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ W.exterior_subset_world hp
  obtain ⟨i, hi⟩ := W.posOf_mem_exterior_iff.mp hp
  obtain ⟨y, hy, rfl⟩ := W.mem_interior_iff_exists_pos.mp hq_int
  have hcard_p := W.card_verts_posOf_of_eq_zero hi
  have hcard_q := W.card_verts_posOf_of_pos hy
  obtain ⟨v, hv_play, m, _, hmove⟩ := forestNimDigraph_adj.mp hadj
  have hv_mem : v ∈ (W.posOf x).verts := (ForestNimPos.isPlayable_iff.mp hv_play).1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hverts := hmove ▸ ForestNimPos.move_verts_zero (W.posOf x) v
    have hlt := hverts ▸ Finset.card_erase_lt_of_mem hv_mem; omega
  · have hverts := hmove ▸ ForestNimPos.move_verts_of_pos (W.posOf x) v hm_pos
    rw [Finset.insert_eq_of_mem hv_mem] at hverts
    have := congrArg Finset.card hverts; omega

/-- Minimal barrier on `W` with `upper = W.exterior` and `lower = W.interior`. -/
def exteriorBarrier {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) : Barrier W where
  upper := W.exterior
  upper_subset := W.exterior_subset_world
  exterior_subset := Subset.rfl
  adj_mem_upper _ _ hp hq hadj := mem_exterior_of_adj W hp hq hadj

@[simp]
theorem exteriorBarrier_upper {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) :
    (exteriorBarrier W).upper = W.exterior := by rfl

@[simp]
theorem exteriorBarrier_lower {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) :
    (exteriorBarrier W).lower = W.interior := by
  ext p; rw [Barrier.mem_lower_iff, exteriorBarrier_upper, W.mem_exterior_iff]
  have : p ∈ W.interior → p ∈ W.world := fun h ↦ W.mem_world_iff.mpr (Or.inl h)
  tauto

/-- A ray `L` is shadowed by `exteriorBarrier W` iff its endpoint `L.point 0` is `IsP`. -/
theorem isShadowed_exteriorBarrier_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    (L : LatticeRay d) :
    (exteriorBarrier W).IsShadowed L ↔ (W.posOf (L.point 0)).IsP := by
  rw [Barrier.isShadowed_iff, exteriorBarrier_lower, exteriorBarrier_upper]
  have h1 : (W.rayOf L).seq 1 ∈ W.interior := by
    rw [W.rayOf_seq, W.posOf_mem_interior_iff]; exact L.point_pos_of_pos Nat.one_pos
  have hext : ∀ k : ℕ, W.posOf (L.point k) ∈ W.exterior ↔ k = 0 := fun k ↦ by
    rw [W.posOf_mem_exterior_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h ▸ ⟨L.axis, by simp⟩⟩
    by_cases hia : i = L.axis; · subst hia; simpa using hi
    · exact absurd hi (L.point_apply_of_ne hia k ▸ Nat.ne_of_gt (L.coords_pos i hia))
  rw [W.rayOf_seq, hext]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun hP ↦ ⟨⟨1, h1⟩, ?_⟩⟩
  · have := (W.rayOf L).isP_seq_pCompletion; rwa [h0, W.rayOf_seq] at this
  · symm; rwa [← (W.rayOf L).isP_seq_iff_eq_pCompletion, W.rayOf_seq]

/-- Sub-center middle set `l_W⁻¹([1, n - 1] × [1, n - 1] × [1, n])` on a 3-dimensional world `W`. -/
def subCenterMiddleSet {U : Type*} [Fintype U] (W : NimWorld U 3) (n : ℕ) :
    Set (ForestNimPos U) :=
  {p | ∃ x : LatticeCoords 3,
    (1 ≤ x.1 0 ∧ x.1 0 < n) ∧ (1 ≤ x.1 1 ∧ x.1 1 < n) ∧ (1 ≤ x.1 2 ∧ x.1 2 ≤ n) ∧
    W.posOf x = p}

@[simp]
theorem posOf_mem_subCenterMiddleSet_iff {U : Type*} [Fintype U] (W : NimWorld U 3) (n : ℕ)
    {x : LatticeCoords 3} :
    W.posOf x ∈ subCenterMiddleSet W n ↔
      (1 ≤ x.1 0 ∧ x.1 0 < n) ∧ (1 ≤ x.1 1 ∧ x.1 1 < n) ∧ (1 ≤ x.1 2 ∧ x.1 2 ≤ n) :=
  ⟨fun ⟨_, h0, h1, h2, hy⟩ ↦ W.posOf_injective hy ▸ ⟨h0, h1, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨x, h0, h1, h2, rfl⟩⟩

/-- `subCenterMiddleSet W n` is a valid middle set for `exteriorBarrier W`. -/
theorem isMiddleSet_subCenterMiddleSet {U : Type*} [Fintype U] (W : NimWorld U 3) (n : ℕ) :
    (exteriorBarrier W).IsMiddleSet (subCenterMiddleSet W n) := by
  rw [Barrier.isMiddleSet_iff, exteriorBarrier_lower, exteriorBarrier_upper]
  refine ⟨fun p ⟨x, h0, h1, h2, hp⟩ ↦ ?_, fun p q ⟨x, h0, h1, h2, hp⟩ _ hadj ↦ ?_⟩
  · subst hp; rw [W.posOf_mem_interior_iff]; intro i; fin_cases i <;> simp <;> omega
  · subst hp
    have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by fin_cases i <;> simp <;> omega
    obtain ⟨i, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos hx_pos).mp hadj
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Or.inl (W.posOf_mem_exterior_iff.mpr ⟨i, by simp⟩)
    · refine Or.inr ((posOf_mem_subCenterMiddleSet_iff W n).mpr ?_)
      rcases fin3_cases i with rfl | rfl | rfl <;> simp_all <;> omega

/-- For **any** positive center `n > 0`, `normalNimWorld 3` and `tripodWorld n hn` admit a
zero-shift partial barrier isometry on `[1, n - 1] × [1, n - 1] × [1, n]`. -/
theorem subCenter_partialBarrierIsometry {n : ℕ} (hn : 0 < n) :
    IsPartialBarrierIsometry
      (exteriorBarrier (normalNimWorld 3)) (subCenterMiddleSet (normalNimWorld 3) n)
      (exteriorBarrier (tripodWorld n hn)) (subCenterMiddleSet (tripodWorld n hn) n) 0 where
  middle₁ := isMiddleSet_subCenterMiddleSet (normalNimWorld 3) n
  middle₂ := isMiddleSet_subCenterMiddleSet (tripodWorld n hn) n
  map_fwd x hx := ⟨x, (posOf_mem_subCenterMiddleSet_iff _ _).mpr
    ((posOf_mem_subCenterMiddleSet_iff _ _).mp hx), LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  map_bwd y hy := ⟨y, (posOf_mem_subCenterMiddleSet_iff _ _).mpr
    ((posOf_mem_subCenterMiddleSet_iff _ _).mp hy), LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  shadow_iff L L₂ hex hsh := by
    obtain rfl := LatticeRay.isShift_zero_iff.mp hsh
    obtain ⟨m, hm⟩ := hex
    rw [NimWorld.rayOf_seq, posOf_mem_subCenterMiddleSet_iff] at hm
    rw [isShadowed_exteriorBarrier_iff, isShadowed_exteriorBarrier_iff,
      isP_tripodWorld_point_zero_iff hn]
    have hex_ne : ∃ j : Fin 3, j ≠ L.axis ∧ L.coords j ≠ n := by
      by_cases h0 : (0 : Fin 3) ≠ L.axis
      · exact ⟨0, h0, by have := L.point_apply_of_ne h0 m; omega⟩
      · have h1 : (1 : Fin 3) ≠ L.axis := by push Not at h0; rw [← h0]; decide
        exact ⟨1, h1, by have := L.point_apply_of_ne h1 m; omega⟩
    exact ⟨fun h ↦ ⟨h, hex_ne⟩, fun h ↦ h.1⟩

/-- Sub-center P-position theorem: for **any** center `n > 0` and leaf sizes `1 ≤ a < n`,
`1 ≤ b < n`, `1 ≤ d ≤ n`, `(n, (a, b, d))` is a P-position iff `a ^^^ b ^^^ d = 0`. -/
theorem isP_tripodWorld_subCenter_iff {n a b d : ℕ} (hn : 0 < n) (ha₁ : 1 ≤ a) (ha₂ : a < n)
    (hb₁ : 1 ≤ b) (hb₂ : b < n) (hd₁ : 1 ≤ d) (hd₂ : d ≤ n) :
    ((tripodWorld n hn).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩).IsP ↔
      a ^^^ b ^^^ d = 0 := by
  have hx₁ := (posOf_mem_subCenterMiddleSet_iff (normalNimWorld 3) n
    (x := posTriple ha₁ hb₁ hd₁)).mpr ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, ⟨hd₁, hd₂⟩⟩
  have hx₂ := (posOf_mem_subCenterMiddleSet_iff (tripodWorld n hn) n
    (x := posTriple ha₁ hb₁ hd₁)).mpr ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, ⟨hd₁, hd₂⟩⟩
  change ((tripodWorld n hn).posOf (posTriple ha₁ hb₁ hd₁)).IsP ↔ a ^^^ b ^^^ d = 0
  rw [← (subCenter_partialBarrierIsometry hn).isP_iff hx₁ hx₂
    (LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp), isP_normalNimWorld_vec3_iff]
  rfl

/-! ### 3. All-Equal Tripod Nim Position and Explicit Winning First Move -/

private lemma two_pow_sub_one_xor_eq_sub :
    ∀ s d : ℕ, d < 2 ^ s → (2 ^ s - 1) ^^^ d = 2 ^ s - 1 - d
  | 0, d, hd => by
    have hd0 : d = 0 := by simp only [pow_zero] at hd; omega
    subst hd0; rfl
  | s + 1, d, hd => by
    have hd_div : d / 2 < 2 ^ s := by rw [Nat.pow_succ] at hd; omega
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hdiv_lhs : (2 ^ (s + 1) - 1) / 2 = 2 ^ s - 1 := by rw [Nat.pow_succ]; omega
    have hdiv_rhs : (2 ^ (s + 1) - 1 - d) / 2 = 2 ^ s - 1 - d / 2 := by
      rw [Nat.pow_succ] at hd ⊢; omega
    apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      have hm1 : (2 ^ (s + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      have hm2 : (2 ^ (s + 1) - 1 - d) % 2 = 1 - d % 2 := by rw [Nat.pow_succ] at hd ⊢; omega
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hm1, hm2]
      rcases Nat.mod_two_eq_zero_or_one d with hm | hm <;> simp [hm]
    | succ i =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        hdiv_lhs, hdiv_rhs, ← two_pow_sub_one_xor_eq_sub s (d / 2) hd_div, Nat.testBit_xor]

private lemma xor_lt_of_two_pow_sub_one {n k m : ℕ} (hn : n = 2 ^ k - 1) (hm₁ : 1 ≤ m)
    (hm₂ : m < n) : 1 ≤ n ^^^ m ∧ n ^^^ m < n := by
  rw [hn, two_pow_sub_one_xor_eq_sub k m (by omega)]; omega

/-- When `n > 0` is not one less than a power of two, `k = n ^^^ (2 ^ n.size - 1)` satisfies
`1 ≤ k < n` and `n < n ^^^ k`. -/
theorem exists_lt_xor_of_not_two_pow_sub_one {n : ℕ} (hn : 0 < n)
    (hnot : ¬ ∃ k ≥ 1, n = 2 ^ k - 1) :
    let k := n ^^^ (2 ^ n.size - 1)
    1 ≤ k ∧ k < n ∧ n < n ^^^ k := by
  dsimp only
  have hsize_pos : 1 ≤ n.size := Nat.size_pos.mpr hn
  have hn_lt : n < 2 ^ n.size := Nat.lt_size_self n
  have hn_ge : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have hne : n ≠ 2 ^ n.size - 1 := fun heq ↦ hnot ⟨n.size, hsize_pos, heq⟩
  have hk_eq : n ^^^ (2 ^ n.size - 1) = 2 ^ n.size - 1 - n := by
    rw [Nat.xor_comm, two_pow_sub_one_xor_eq_sub n.size n hn_lt]
  have hpow_split : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hsize_pos, Nat.pow_succ, Nat.mul_comm]
  have hcancel : n ^^^ (n ^^^ (2 ^ n.size - 1)) = 2 ^ n.size - 1 := Nat.xor_xor_cancel_left _ _
  exact ⟨by rw [hk_eq]; omega, by rw [hk_eq]; omega, by rw [hcancel]; omega⟩

/-- Proposition 7.1: for `n > 0`, `(n, (n, n, n))` is a P-position in `tripodWorld n hn` iff
`n = 2 ^ k - 1` for some `k ≥ 1`. -/
theorem isP_tripodWorld_all_eq_iff {n : ℕ} (hn : 0 < n) :
    ((tripodWorld n hn).posOf
      ⟨![n, n, n], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [hn])⟩).IsP ↔
      ∃ k ≥ 1, n = 2 ^ k - 1 := by
  let x := posTriple hn hn hn
  have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by fin_cases i <;> exact hn
  constructor
  · intro hisP; by_contra hnot
    have hisP' : tripodMexArray n n n = n := (isP_tripodWorld_pos_iff hn hn hn hn).mp hisP
    have hex_val : ∃ j, 2 ^ j ∣ n + 1 ∧ ¬ 2 ^ (j + 1) ∣ n + 1 := by
      suffices ∀ m : ℕ, 0 < m → ∃ j, 2 ^ j ∣ m ∧ ¬ 2 ^ (j + 1) ∣ m from this (n + 1) (by omega)
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm; by_cases hodd : m % 2 = 1
        · exact ⟨0, ⟨m, by simp⟩, fun ⟨q, hq⟩ ↦ by omega⟩
        · obtain ⟨j, ⟨q, hq⟩, hndvd⟩ := ih (m / 2) (by omega) (by omega)
          exact ⟨j + 1, ⟨q, by rw [Nat.pow_succ, Nat.mul_right_comm]; omega⟩,
            fun ⟨r, hr⟩ ↦ hndvd ⟨r, by
              rw [Nat.pow_succ (2 : ℕ) (j + 1), Nat.mul_right_comm] at hr; omega⟩⟩
    obtain ⟨j, hdvd, hndvd⟩ := hex_val
    have hdiag := (tripodMexArray_center_diag hn).2 hnot j hdvd hndvd; omega
  · rintro ⟨k, _, hnk⟩; rw [ForestNimPos.isP_iff]; intro q hadj
    obtain ⟨i, m, hm, rfl⟩ := ((tripodWorld n hn).adj_posOf_iff_of_pos hx_pos).mp hadj
    have hmn : m < n := by fin_cases i <;> exact hm
    let σ : Equiv.Perm (Fin 3) :=
      if i = 0 then 1 else if i = 1 then Equiv.swap 0 1 else Equiv.swap 0 2
    let y : LatticeCoords 3 := ⟨Function.update x.1 i m, atMostOneZero_update hx_pos i m⟩
    have hyσ : (⟨y.1 ∘ σ, atMostOneZero_comp_perm y.2 σ⟩ : LatticeCoords 3) =
        ⟨![m, n, n], atMostOneZero_triple (Or.inr (Or.inr ⟨hn, hn⟩))⟩ := by
      ext j; rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;> rfl
    rw [← tripodWorld_posOf_perm_isP_iff n hn y σ, hyσ]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [isP_tripodWorld_zero_first_iff hn hn hn]; simp
    · obtain ⟨hxor_ge, hxor_lt⟩ := xor_lt_of_two_pow_sub_one hnk hm_pos hmn
      let z := posTriple hm_pos hn hn; let w := posTriple hm_pos hxor_ge hn
      have hz_pos : ∀ j : Fin 3, 0 < z.1 j := fun j ↦ by
        fin_cases j <;> first | exact hm_pos | exact hn
      have hadj_reply : (forestNimDigraph (Option (Fin 3))).Adj
          ((tripodWorld n hn).posOf z) ((tripodWorld n hn).posOf w) := by
        rw [(tripodWorld n hn).adj_posOf_iff_of_pos hz_pos]
        refine ⟨1, n ^^^ m, by exact hxor_lt, congrArg (tripodWorld n hn).posOf ?_⟩
        ext j; fin_cases j <;> rfl
      have hw_isP : ((tripodWorld n hn).posOf w).IsP := by
        change ((tripodWorld n hn).posOf
          ⟨![m, n ^^^ m, n], (posTriple hm_pos hxor_ge hn).2⟩).IsP
        rw [isP_tripodWorld_subCenter_iff hn hm_pos hmn hxor_ge hxor_lt hn le_rfl,
          Nat.xor_comm n m, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_self]
      exact fun hzP ↦ ForestNimPos.isP_iff.mp hzP _ hadj_reply hw_isP

/-- Explicit winning first move from `(n, (n, n, n))` when `¬ ∃ k ≥ 1, n = 2 ^ k - 1`: if `j` is
the 2-adic valuation of `n + 1`, then `2 ^ j` is the least `m ≥ 1` with `n < n ^^^ m`, and reducing
the third leaf from `n` to `2 ^ j` is a legal move landing on a P-position. -/
theorem winning_move_tripodWorld_all_eq {n j : ℕ} (hn : 0 < n)
    (hnot : ¬ ∃ k ≥ 1, n = 2 ^ k - 1) (hdvd : 2 ^ j ∣ n + 1) (hndvd : ¬ 2 ^ (j + 1) ∣ n + 1) :
    (1 ≤ 2 ^ j ∧ 2 ^ j < n) ∧
    (n < n ^^^ (2 ^ j) ∧ ∀ m, 1 ≤ m → m < 2 ^ j → n ^^^ m < n) ∧
    (forestNimDigraph (Option (Fin 3))).Adj
      ((tripodWorld n hn).posOf
        ⟨![n, n, n], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [hn])⟩)
      ((tripodWorld n hn).posOf
        ⟨![n, n, 2 ^ j], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [hn])⟩) ∧
    ((tripodWorld n hn).posOf
      ⟨![n, n, 2 ^ j], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [hn])⟩).IsP := by
  obtain ⟨hdiag_eq, hge1, hlt_n⟩ := (tripodMexArray_center_diag hn).2 hnot j hdvd hndvd
  rw [hdiag_eq] at hge1 hlt_n
  obtain ⟨q, hq⟩ := hdvd
  have hq_odd : q % 2 = 1 := by
    by_contra hq_even; obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0)
    exact hndvd ⟨r, by rw [hq, Nat.pow_succ, Nat.mul_assoc]⟩
  have hn_split : n = 2 ^ (j + 1) * (q / 2) + (2 ^ j - 1) := by
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hmul : 2 ^ j * q = 2 ^ (j + 1) * (q / 2) + 2 ^ j :=
      calc 2 ^ j * q = 2 ^ j * (2 * (q / 2) + 1) := congrArg (2 ^ j * ·) hq_eq
        _ = (2 ^ j * 2) * (q / 2) + 2 ^ j := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
        _ = 2 ^ (j + 1) * (q / 2) + 2 ^ j := by rw [Nat.pow_succ]
    omega
  have hrem_lt : 2 ^ j - 1 < 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
  have hbit_j : n.testBit j = false := by
    rw [hn_split, Nat.testBit_two_pow_mul_add (q / 2) hrem_lt]; simp [Nat.testBit_two_pow_sub_one]
  have hgt_pow : n < n ^^^ (2 ^ j) :=
    Nat.lt_of_testBit j hbit_j (by simp [hbit_j]) fun i hi ↦ by
      have hfalse : (2 ^ j).testBit i = false := by simp [Nat.ne_of_lt hi]
      simp [hfalse]
  have hlt_below : ∀ m, 1 ≤ m → m < 2 ^ j → n ^^^ m < n := fun m hm₁ hm₂ ↦ by
    obtain ⟨i, hi_true, hi_max⟩ := Nat.exists_most_significant_bit (by omega : m ≠ 0)
    have hij : i < j := by
      by_contra hji
      have hfalse := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by omega) (not_lt.mp hji)))
      exact Bool.false_ne_true (hfalse.symm.trans hi_true)
    have hn_i : n.testBit i = true := by
      rw [hn_split, Nat.testBit_two_pow_mul_add (q / 2) hrem_lt]
      simp [Nat.lt_trans hij (Nat.lt_succ_self j), hij, Nat.testBit_two_pow_sub_one]
    exact Nat.lt_of_testBit i (by simp [hn_i, hi_true]) hn_i fun r hr ↦ by simp [hi_max r hr]
  let x := posTriple hn hn hn
  have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by fin_cases i <;> exact hn
  have hadj : (forestNimDigraph (Option (Fin 3))).Adj ((tripodWorld n hn).posOf x)
      ((tripodWorld n hn).posOf (posTriple hn hn (Nat.two_pow_pos j))) := by
    rw [(tripodWorld n hn).adj_posOf_iff_of_pos hx_pos]
    refine ⟨2, 2 ^ j, by simpa [x, posTriple] using hlt_n, congrArg (tripodWorld n hn).posOf ?_⟩
    ext i; fin_cases i <;> simp [x, posTriple]
  exact ⟨⟨hge1, hlt_n⟩, ⟨hgt_pow, hlt_below⟩, hadj,
    (isP_tripodWorld_pos_iff hn hn hn (Nat.two_pow_pos j)).mpr hdiag_eq⟩

/-! ### 4. Analysis of Trivial Centers (`n = 2 ^ k - 1`) and Closed-Form Mex Array -/

private lemma not_isP_tripodWorld_two_eq_center {n k d : ℕ} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn : n = 2 ^ k - 1) (hd₁ : 0 < d) (hd₂ : d < n) :
    ¬ ((tripodWorld n hn_pos).posOf (posTriple hn_pos hn_pos hd₁)).IsP := by
  have hall_P := (isP_tripodWorld_all_eq_iff hn_pos).mpr ⟨k, hk, hn⟩
  let x := posTriple hn_pos hn_pos hn_pos
  have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by fin_cases i <;> exact hn_pos
  have hadj : (forestNimDigraph (Option (Fin 3))).Adj ((tripodWorld n hn_pos).posOf x)
      ((tripodWorld n hn_pos).posOf (posTriple hn_pos hn_pos hd₁)) := by
    rw [(tripodWorld n hn_pos).adj_posOf_iff_of_pos hx_pos]
    refine ⟨2, d, by simpa [x, posTriple] using hd₂, congrArg (tripodWorld n hn_pos).posOf ?_⟩
    ext i; fin_cases i <;> simp [x, posTriple]
  exact ForestNimPos.isP_iff.mp hall_P _ hadj

private lemma pos3_perm_isP_iff {n a b d : ℕ} (hn_pos : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (σ : Equiv.Perm (Fin 3)) :
    ((tripodWorld n hn_pos).posOf (posTriple ha hb hd)).IsP ↔
    ((tripodWorld n hn_pos).posOf
      ⟨(posTriple ha hb hd).1 ∘ σ,
        atMostOneZero_comp_perm (posTriple ha hb hd).2 σ⟩).IsP :=
  (tripodWorld_posOf_perm_isP_iff n hn_pos (posTriple ha hb hd) σ).symm

private lemma xor3_12 (a b d : ℕ) : a ^^^ d ^^^ b = 0 ↔ a ^^^ b ^^^ d = 0 := by
  rw [Nat.xor_assoc, Nat.xor_comm d b, ← Nat.xor_assoc]

private lemma xor3_02 (a b d : ℕ) : d ^^^ b ^^^ a = 0 ↔ a ^^^ b ^^^ d = 0 := by
  rw [Nat.xor_comm (d ^^^ b) a, Nat.xor_comm d b, ← Nat.xor_assoc]

/-- Small-position P-position characterization for trivial centers `n = 2 ^ k - 1` (`1 ≤ k`) when
all three leaf stacks satisfy `1 ≤ a, b, d ≤ n`. -/
theorem isP_tripodWorld_trivialCenter_le_iff {n k a b d : ℕ} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn : n = 2 ^ k - 1) (ha₁ : 1 ≤ a) (ha₂ : a ≤ n) (hb₁ : 1 ≤ b) (hb₂ : b ≤ n)
    (hd₁ : 1 ≤ d) (hd₂ : d ≤ n) :
    ((tripodWorld n hn_pos).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩).IsP ↔
      a ^^^ b ^^^ d = 0 ∨ (a = n ∧ b = n ∧ d = n) := by
  have hx_eq : (⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp <;> omega)⟩ :
      LatticeCoords 3) = posTriple ha₁ hb₁ hd₁ := rfl
  rw [hx_eq]
  obtain ha_lt | ha_eq := lt_or_eq_of_le ha₂ <;>
    obtain hb_lt | hb_eq := lt_or_eq_of_le hb₂ <;>
    obtain hd_lt | hd_eq := lt_or_eq_of_le hd₂
  · rw [posTriple, isP_tripodWorld_subCenter_iff hn_pos ha₁ ha_lt hb₁ hb_lt hd₁ hd₂]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ by omega⟩
  · rw [posTriple, isP_tripodWorld_subCenter_iff hn_pos ha₁ ha_lt hb₁ hb_lt hd₁ hd₂]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ by omega⟩
  · rw [pos3_perm_isP_iff hn_pos ha₁ hb₁ hd₁ (Equiv.swap 1 2)]
    have heq : (⟨(posTriple ha₁ hb₁ hd₁).1 ∘ Equiv.swap 1 2,
        atMostOneZero_comp_perm (posTriple ha₁ hb₁ hd₁).2 (Equiv.swap 1 2)⟩ :
        LatticeCoords 3) = posTriple ha₁ hd₁ hn_pos := by
      ext i; fin_cases i <;> first | rfl | exact hb_eq
    rw [heq, posTriple, isP_tripodWorld_subCenter_iff hn_pos ha₁ ha_lt hd₁ hd_lt hn_pos le_rfl,
      ← hb_eq, xor3_12]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ by omega⟩
  · rw [pos3_perm_isP_iff hn_pos ha₁ hb₁ hd₁ (Equiv.swap 0 2)]
    have heq : (⟨(posTriple ha₁ hb₁ hd₁).1 ∘ Equiv.swap 0 2,
        atMostOneZero_comp_perm (posTriple ha₁ hb₁ hd₁).2 (Equiv.swap 0 2)⟩ :
        LatticeCoords 3) = posTriple hn_pos hn_pos ha₁ := by
      ext i; fin_cases i <;> first | rfl | exact hb_eq | exact hd_eq
    rw [heq, hb_eq, hd_eq]
    exact iff_of_false (not_isP_tripodWorld_two_eq_center hk hn_pos hn ha₁ ha_lt)
      (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega)
  · rw [pos3_perm_isP_iff hn_pos ha₁ hb₁ hd₁ (Equiv.swap 0 2)]
    have heq : (⟨(posTriple ha₁ hb₁ hd₁).1 ∘ Equiv.swap 0 2,
        atMostOneZero_comp_perm (posTriple ha₁ hb₁ hd₁).2 (Equiv.swap 0 2)⟩ :
        LatticeCoords 3) = posTriple hd₁ hb₁ hn_pos := by
      ext i; fin_cases i <;> first | rfl | exact ha_eq
    rw [heq, posTriple, isP_tripodWorld_subCenter_iff hn_pos hd₁ hd_lt hb₁ hb_lt hn_pos le_rfl,
      ← ha_eq, xor3_02]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, h1, _⟩ ↦ by omega⟩
  · rw [pos3_perm_isP_iff hn_pos ha₁ hb₁ hd₁ (Equiv.swap 1 2)]
    have heq : (⟨(posTriple ha₁ hb₁ hd₁).1 ∘ Equiv.swap 1 2,
        atMostOneZero_comp_perm (posTriple ha₁ hb₁ hd₁).2 (Equiv.swap 1 2)⟩ :
        LatticeCoords 3) = posTriple hn_pos hn_pos hb₁ := by
      ext i; fin_cases i <;> first | rfl | exact ha_eq | exact hd_eq
    rw [heq, ha_eq, hd_eq]
    exact iff_of_false (not_isP_tripodWorld_two_eq_center hk hn_pos hn hb₁ hb_lt)
      (by rw [Nat.xor_comm n b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega)
  · have heq : posTriple ha₁ hb₁ hd₁ = posTriple hn_pos hn_pos hd₁ := by
      ext i; fin_cases i <;> first | rfl | exact ha_eq | exact hb_eq
    rw [heq, ha_eq, hb_eq]
    exact iff_of_false (not_isP_tripodWorld_two_eq_center hk hn_pos hn hd₁ hd_lt)
      (by rw [Nat.xor_self, Nat.zero_xor]; omega)
  · have heq : posTriple ha₁ hb₁ hd₁ = posTriple hn_pos hn_pos hn_pos := by
      ext i; fin_cases i <;> first | exact ha_eq | exact hb_eq | exact hd_eq
    rw [heq, posTriple, ha_eq, hb_eq, hd_eq]
    exact iff_of_true ((isP_tripodWorld_all_eq_iff hn_pos).mpr ⟨k, hk, hn⟩)
      (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Bounded-box barrier on `W` whose upper set is `W.exterior ∪ {posOf x | ∀ i, x.1 i ≤ n}`. -/
def leBarrier {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) (n : ℕ) : Barrier W where
  upper := W.exterior ∪ {p | ∃ x : LatticeCoords d, (∀ i : Fin d, x.1 i ≤ n) ∧ W.posOf x = p}
  upper_subset := Set.union_subset W.exterior_subset_world fun _ ⟨x, _, hp⟩ ↦
    hp ▸ W.posOf_mem_world x
  exterior_subset := Set.subset_union_left
  adj_mem_upper p q hp hq hadj := by
    rcases hp with hp_ext | ⟨x, hx_le, rfl⟩
    · exact Or.inl (mem_exterior_of_adj W hp_ext hq hadj)
    · by_cases hx_pos : ∀ i : Fin d, 0 < x.1 i
      · obtain ⟨i, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos hx_pos).mp hadj
        refine Or.inr ⟨⟨Function.update x.1 i m, atMostOneZero_update hx_pos i m⟩, fun j ↦ ?_, rfl⟩
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; exact le_trans (Nat.le_of_lt hm) (hx_le j)
        · simp only [Function.update_of_ne hji]; exact hx_le j
      · push Not at hx_pos; obtain ⟨i, hi⟩ := hx_pos
        exact Or.inl (mem_exterior_of_adj W
          (W.posOf_mem_exterior_iff.mpr ⟨i, Nat.eq_zero_of_le_zero hi⟩) hq hadj)

@[simp]
theorem posOf_mem_leBarrier_upper_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) (n : ℕ)
    {x : LatticeCoords d} :
    W.posOf x ∈ (leBarrier W n).upper ↔
      (∃ i : Fin d, x.1 i = 0) ∨ ∀ i : Fin d, x.1 i ≤ n := by
  rw [leBarrier, Set.mem_union, W.posOf_mem_exterior_iff]
  exact or_congr_right ⟨fun ⟨_, hy, heq⟩ ↦ W.posOf_injective heq ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

theorem posOf_mem_leBarrier_lower_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) (n : ℕ)
    {x : LatticeCoords d} :
    W.posOf x ∈ (leBarrier W n).lower ↔
      (∀ i : Fin d, 0 < x.1 i) ∧ ∃ i : Fin d, n < x.1 i := by
  rw [Barrier.mem_lower_iff, posOf_mem_leBarrier_upper_iff]
  simp only [W.posOf_mem_world, true_and, not_or, not_exists, not_forall, not_le]
  exact ⟨fun ⟨hnez, hgt⟩ ↦ ⟨fun i ↦ Nat.pos_of_ne_zero (hnez i), hgt⟩,
    fun ⟨hpos, hgt⟩ ↦ ⟨fun i ↦ Nat.ne_of_gt (hpos i), hgt⟩⟩

private lemma isShadowed_leBarrier_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) (n : ℕ)
    (L : LatticeRay d) :
    (leBarrier W n).IsShadowed L ↔
      ∃ m : ℕ, W.posOf (L.point m) ∈ (leBarrier W n).upper ∧ (W.posOf (L.point m)).IsP := by
  rw [Barrier.isShadowed_iff]
  have hlow : (W.rayOf L).seq (n + 1) ∈ (leBarrier W n).lower := by
    rw [W.rayOf_seq, posOf_mem_leBarrier_lower_iff]
    exact ⟨L.point_pos_of_pos (Nat.succ_pos n), L.axis, by simp⟩
  refine ⟨fun ⟨_, hup⟩ ↦ ⟨(W.rayOf L).pCompletion, by simpa [W.rayOf_seq] using hup,
      by simpa [W.rayOf_seq] using (W.rayOf L).isP_seq_pCompletion⟩, fun ⟨m, hup, hisP⟩ ↦ ?_⟩
  have hm_eq := ((W.rayOf L).isP_seq_iff_eq_pCompletion).mp (by simpa [W.rayOf_seq] using hisP)
  exact ⟨⟨n + 1, hlow⟩, by simpa [W.rayOf_seq, ← hm_eq] using hup⟩

private lemma posOf_mem_leBarrier_upper_gt_iff {U : Type*} [Fintype U] (W : NimWorld U 3) {n : ℕ}
    {L : LatticeRay 3} {j₀ : Fin 3} (hj₀_ne : j₀ ≠ L.axis) (hj₀_gt : n < L.coords j₀) (m : ℕ) :
    W.posOf (L.point m) ∈ (leBarrier W n).upper ↔ m = 0 := by
  rw [posOf_mem_leBarrier_upper_iff]
  refine ⟨?_, fun hm0 ↦ hm0 ▸ Or.inl ⟨L.axis, by simp⟩⟩
  rintro (⟨i, hi0⟩ | hall_le)
  · by_cases hia : i = L.axis; · subst hia; simpa using hi0
    · exact absurd hi0 (L.point_apply_of_ne hia m ▸ Nat.ne_of_gt (L.coords_pos i hia))
  · have := hall_le j₀; rw [L.point_apply_of_ne hj₀_ne] at this; omega

/-- Full zero-shift barrier isometry between `(normalNimWorld 3, leBarrier _ n)` and
`(tripodWorld n hn_pos, leBarrier _ n)` for any trivial center `n = 2 ^ k - 1` (`1 ≤ k`). -/
theorem trivialCenter_barrierIsometry {n k : ℕ} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn : n = 2 ^ k - 1) :
    IsBarrierIsometry (leBarrier (normalNimWorld 3) n) (leBarrier (tripodWorld n hn_pos) n) 0 where
  map_fwd x hx := ⟨x, (posOf_mem_leBarrier_lower_iff _ _).mpr
    ((posOf_mem_leBarrier_lower_iff _ _).mp hx), LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  map_bwd y hy := ⟨y, (posOf_mem_leBarrier_lower_iff _ _).mpr
    ((posOf_mem_leBarrier_lower_iff _ _).mp hy), LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  shadow_iff L L₂ hsh := by
    obtain rfl := LatticeRay.isShift_zero_iff.mp hsh
    rw [isShadowed_leBarrier_iff, isShadowed_leBarrier_iff]
    by_cases hgt : ∃ j : Fin 3, j ≠ L.axis ∧ n < L.coords j
    · obtain ⟨j₀, hj₀_ne, hj₀_gt⟩ := hgt
      have h1 := fun m ↦ posOf_mem_leBarrier_upper_gt_iff (normalNimWorld 3) hj₀_ne hj₀_gt m
      have h2 := fun m ↦ posOf_mem_leBarrier_upper_gt_iff (tripodWorld n hn_pos) hj₀_ne hj₀_gt m
      simp only [h1, h2, exists_eq_left, isP_tripodWorld_point_zero_iff hn_pos]
      exact ⟨fun h ↦ ⟨h, j₀, hj₀_ne, hj₀_gt.ne'⟩, fun h ↦ h.1⟩
    · push Not at hgt
      by_cases hall_n : ∀ j : Fin 3, j ≠ L.axis → L.coords j = n
      · refine iff_of_true ?_ ?_
        · refine ⟨0, (posOf_mem_leBarrier_upper_iff _ _).mpr (Or.inl ⟨L.axis, by simp⟩), ?_⟩
          rw [isP_normalNimWorld_vec3_iff]
          have hp0 : ∀ {i : Fin 3}, i ≠ L.axis → (L.point 0).1 i = n := fun h ↦
            (L.point_apply_of_ne h 0).trans (hall_n _ h)
          have hax0 : (L.point 0).1 L.axis = 0 := L.point_apply_axis 0
          rcases fin3_cases L.axis with hax | hax | hax
          · have hz : (L.point 0).1 0 = 0 := hax ▸ hax0
            rw [hz, hp0 (by rw [hax]; decide), hp0 (by rw [hax]; decide),
              Nat.zero_xor, Nat.xor_self]
          · have hz : (L.point 0).1 1 = 0 := hax ▸ hax0
            rw [hp0 (by rw [hax]; decide), hz, hp0 (by rw [hax]; decide),
              Nat.xor_zero, Nat.xor_self]
          · have hz : (L.point 0).1 2 = 0 := hax ▸ hax0
            rw [hp0 (by rw [hax]; decide), hp0 (by rw [hax]; decide), hz,
              Nat.xor_zero, Nat.xor_self]
        · have hpt_n : L.point n = posTriple hn_pos hn_pos hn_pos := by
            ext i; by_cases hia : i = L.axis
            · rw [hia, L.point_apply_axis]; generalize L.axis = a; fin_cases a <;> rfl
            · rw [L.point_apply_of_ne hia, hall_n i hia]; fin_cases i <;> rfl
          refine ⟨n, (posOf_mem_leBarrier_upper_iff _ _).mpr (Or.inr fun i ↦ ?_), ?_⟩
          · rw [hpt_n]; fin_cases i <;> exact le_rfl
          · rw [hpt_n]; exact (isP_tripodWorld_all_eq_iff hn_pos).mpr ⟨k, hk, hn⟩
      · push Not at hall_n; obtain ⟨j₁, hj₁_ne, hj₁_ne_n⟩ := hall_n
        let m := (L.point 0).1 0 ^^^ (L.point 0).1 1 ^^^ (L.point 0).1 2
        have hlt_pow : ∀ i : Fin 3, (L.point 0).1 i < 2 ^ k := fun i ↦ by
          by_cases hia : i = L.axis; · subst hia; simp
          · rw [L.point_apply_of_ne hia]; have := hgt i hia; omega
        have hm_le_n : m ≤ n := by
          have := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hlt_pow 0) (hlt_pow 1)) (hlt_pow 2); omega
        have hpt_le : ∀ i : Fin 3, (L.point m).1 i ≤ n := fun i ↦ by
          by_cases hia : i = L.axis; · subst hia; simpa using hm_le_n
          · rw [L.point_apply_of_ne hia]; exact hgt i hia
        have hnim_zero : (L.point m).1 0 ^^^ (L.point m).1 1 ^^^ (L.point m).1 2 = 0 := by
          have hupd : (L.point m).1 = Function.update (L.point 0).1 L.axis m := by
            ext i; by_cases hi : i = L.axis; · subst hi; simp
            · rw [L.point_apply_of_ne hi, Function.update_of_ne hi, L.point_apply_of_ne hi]
          have hns0 : nimSum (L.point 0).1 = m := by
            have heq : (L.point 0).1 = ![(L.point 0).1 0, (L.point 0).1 1, (L.point 0).1 2] := by
              ext i; fin_cases i <;> rfl
            rw [congrArg nimSum heq, nimSum_vec3]
          have hns_m : nimSum (L.point m).1 = 0 := by
            rw [hupd, nimSum_update, hns0, show (L.point 0).1 L.axis = 0 by simp, Nat.xor_zero,
              Nat.xor_self]
          have heq_m : (L.point m).1 = ![(L.point m).1 0, (L.point m).1 1, (L.point m).1 2] := by
            ext i; fin_cases i <;> rfl
          rwa [congrArg nimSum heq_m, nimSum_vec3] at hns_m
        refine iff_of_true
          ⟨m, (posOf_mem_leBarrier_upper_iff _ _).mpr (Or.inr hpt_le),
            (isP_normalNimWorld_vec3_iff _).mpr hnim_zero⟩
          ⟨m, (posOf_mem_leBarrier_upper_iff _ _).mpr (Or.inr hpt_le), ?_⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0] at hnim_zero ⊢; rw [isP_tripodWorld_point_zero_iff hn_pos]
          exact ⟨(isP_normalNimWorld_vec3_iff _).mpr hnim_zero, j₁, hj₁_ne, hj₁_ne_n⟩
        · have hpt_pos := L.point_pos_of_pos hm_pos
          have hpt_eq : L.point m = posTriple (hpt_pos 0) (hpt_pos 1) (hpt_pos 2) := by
            ext i; fin_cases i <;> rfl
          rw [hpt_eq, posTriple, isP_tripodWorld_trivialCenter_le_iff hk hn_pos hn
            (hpt_pos 0) (hpt_le 0) (hpt_pos 1) (hpt_le 1) (hpt_pos 2) (hpt_le 2)]
          exact Or.inl hnim_zero

/-- **Theorem 6 (Analysis of Trivial Centers)**: for `n = 2 ^ k - 1` (`1 ≤ k`, `0 < n`) and
positive leaf sizes `0 < a, b, d`, `(n, (a, b, d))` is a P-position iff `a ^^^ b ^^^ d = 0` or
`a = n ∧ b = n ∧ d = n`. -/
theorem isP_tripodWorld_trivialCenter_iff {n k a b d : ℕ} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn : n = 2 ^ k - 1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ((tripodWorld n hn_pos).posOf
      ⟨![a, b, d], atMostOneZero_of_pos (fun i ↦ by fin_cases i <;> simp [ha, hb, hd])⟩).IsP ↔
      a ^^^ b ^^^ d = 0 ∨ (a = n ∧ b = n ∧ d = n) := by
  by_cases hle : a ≤ n ∧ b ≤ n ∧ d ≤ n
  · exact isP_tripodWorld_trivialCenter_le_iff hk hn_pos hn ha hle.1 hb hle.2.1 hd hle.2.2
  · let x := posTriple ha hb hd
    have hgt : ∃ i : Fin 3, n < x.1 i := by
      by_contra hno; push Not at hno; exact hle ⟨hno 0, hno 1, hno 2⟩
    have hx_pos : ∀ i : Fin 3, 0 < x.1 i := fun i ↦ by
      fin_cases i <;> first | exact ha | exact hb | exact hd
    have hx_nim := (posOf_mem_leBarrier_lower_iff (normalNimWorld 3) n (x := x)).mpr ⟨hx_pos, hgt⟩
    have hx_tri :=
      (posOf_mem_leBarrier_lower_iff (tripodWorld n hn_pos) n (x := x)).mpr ⟨hx_pos, hgt⟩
    rw [show (⟨![a, b, d], _⟩ : LatticeCoords 3) = x from rfl,
      ← (trivialCenter_barrierIsometry hk hn_pos hn).isP_iff hx_nim hx_tri
      (LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp), isP_normalNimWorld_vec3_iff]
    change (a ^^^ b ^^^ d = 0) ↔ a ^^^ b ^^^ d = 0 ∨ (a = n ∧ b = n ∧ d = n)
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, h2, h3⟩ ↦ (hle ⟨h1.le, h2.le, h3.le⟩).elim⟩

/-- Closed-form evaluation of `tripodMexArray n a b` for any trivial center `n = 2 ^ k - 1`
(`1 ≤ k`) across all `(a, b) : ℕ × ℕ`. -/
theorem tripodMexArray_trivialCenter {n k : ℕ} (hk : 1 ≤ k) (hn : n = 2 ^ k - 1) (a b : ℕ) :
    tripodMexArray n a b =
      if (a = 0 ∨ a = n) ∧ (b = 0 ∨ b = n) then
        if a = b then n else 0
      else
        a ^^^ b := by
  have hpow : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hn_pos : 0 < n := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · by_cases hbn : b = n
      · rw [hbn]; simp [hn_pos, hn_pos.ne']
      · simp [hb, hbn, hb.ne']
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · by_cases han : a = n
      · rw [han]; simp [hn_pos, hn_pos.ne']
      · simp [ha, han, ha.ne']
    · split_ifs with hcond hab
      · have han := hcond.1.resolve_left ha.ne'; have hbn := hcond.2.resolve_left hb.ne'
        rw [han, hbn, tripodMexArray_center_diag_of_two_pow_sub_one hk hn]
      · exfalso
        exact hab ((hcond.1.resolve_left ha.ne').trans (hcond.2.resolve_left hb.ne').symm)
      · by_cases hab : a = b
        · rw [← hab, Nat.xor_self]
          exact (tripodMexArray_diag_eq_zero_iff hn_pos ha).mpr fun h ↦
            hcond ⟨Or.inr h, Or.inr (hab.symm.trans h)⟩
        · have hxor_pos : 0 < a ^^^ b := Nat.pos_of_ne_zero (mt Nat.xor_eq_zero_iff.mp hab)
          rw [← isP_tripodWorld_pos_iff hn_pos ha hb hxor_pos,
            isP_tripodWorld_trivialCenter_iff hk hn_pos hn ha hb hxor_pos]
          exact Or.inl (Nat.xor_self (a ^^^ b))

/-- Beyond column `n`, row `d` of `tripodMexArray n` (`n = 2 ^ k - 1`, `1 ≤ k`) equals `d ^^^ b`. -/
theorem tripodMexArray_trivialCenter_of_gt {n k d b : ℕ} (hk : 1 ≤ k) (hn : n = 2 ^ k - 1)
    (hb : n < b) :
    tripodMexArray n d b = d ^^^ b := by
  rw [tripodMexArray_trivialCenter hk hn]
  split_ifs <;> first | exfalso; omega | rfl

/-! ### 5. Trivial-Center Row Periods (`2 ^ d.size`) -/

private lemma xor_two_pow_mul_add {s d r : ℕ} (hd : d < 2 ^ s) (hr : r < 2 ^ s) (q : ℕ) :
    d ^^^ (2 ^ s * q + r) = 2 ^ s * q + (d ^^^ r) := by
  have hxr : d ^^^ r < 2 ^ s := Nat.xor_lt_two_pow hd hr
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add q hr, Nat.testBit_two_pow_mul_add q hxr]
  by_cases his : i < s; · simp [his]
  · have hd_false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega : s ≤ i)))
    simp [his, hd_false]

private lemma xor_add_two_pow_size (d b : ℕ) :
    d ^^^ (b + 2 ^ d.size) = (d ^^^ b) + 2 ^ d.size := by
  have hd : d < 2 ^ d.size := Nat.lt_size_self d
  set q := b / 2 ^ d.size; set r := b % 2 ^ d.size
  have hr : r < 2 ^ d.size := Nat.mod_lt b (Nat.two_pow_pos d.size)
  have hb_split : b = 2 ^ d.size * q + r := (Nat.div_add_mod b _).symm
  have hb_add : b + 2 ^ d.size = 2 ^ d.size * (q + 1) + r := by
    rw [hb_split, Nat.mul_add_one]; omega
  rw [hb_add, xor_two_pow_mul_add hd hr]
  conv_rhs => rw [hb_split, xor_two_pow_mul_add hd hr]
  rw [Nat.mul_add_one]; omega

/-- `2 ^ d.size` is the smallest power of two strictly greater than `d`. -/
theorem two_pow_size_gt_and_minimal (d : ℕ) :
    d < 2 ^ d.size ∧ ∀ m : ℕ, d < 2 ^ m → 2 ^ d.size ≤ 2 ^ m :=
  ⟨Nat.lt_size_self d, fun _ hm ↦ Nat.pow_le_pow_right (by decide) (Nat.size_le.mpr hm)⟩

/-- For any trivial center `n = 2 ^ k - 1` (`1 ≤ k`) and row `d : ℕ`, `2 ^ d.size` is an eventual
additive period of `tripodMexArray n d` for all `b > max n d`. -/
theorem tripodMexArray_trivialCenter_add_period {n k : ℕ} (hk : 1 ≤ k) (hn : n = 2 ^ k - 1)
    (d : ℕ) :
    ∀ b > max n d, tripodMexArray n d (b + 2 ^ d.size) = tripodMexArray n d b + 2 ^ d.size := by
  intro b hb
  have hbn : n < b := lt_of_le_of_lt (le_max_left n d) hb
  rw [tripodMexArray_trivialCenter_of_gt hk hn (lt_of_lt_of_le hbn (Nat.le_add_right b _)),
    tripodMexArray_trivialCenter_of_gt hk hn hbn, xor_add_two_pow_size]

/-- Every positive eventual additive period `π > 0` of row `d` of `tripodMexArray n` for a trivial
center `n = 2 ^ k - 1` (`1 ≤ k`) is divisible by `2 ^ d.size`. -/
theorem two_pow_size_dvd_of_tripodMexArray_trivialCenter_period {n k d : ℕ} (hk : 1 ≤ k)
    (hn : n = 2 ^ k - 1) :
    ∀ N π : ℕ, 0 < π → (∀ b > N, tripodMexArray n d (b + π) = tripodMexArray n d b + π) →
      2 ^ d.size ∣ π := by
  intro N π hπ hper
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos; · simp
  set s := d.size
  have hs_pos : 1 ≤ s := Nat.size_pos.mpr hd_pos
  have hd_lt : d < 2 ^ s := Nat.lt_size_self d
  have hd_ge : 2 ^ (s - 1) ≤ d := Nat.lt_size.mp (by omega)
  have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have htwo_d : 2 ^ s ≤ 2 * d := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, Nat.pow_succ, Nat.mul_comm]
    omega
  by_contra hndvd
  set r := π % 2 ^ s; set q := π / 2 ^ s
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : r < 2 ^ s := Nat.mod_lt π hpow_pos
  have hπ_eq : π = 2 ^ s * q + r := (Nat.div_add_mod π (2 ^ s)).symm
  let Q := max N n + 1; let B := 2 ^ s * Q
  have hB_gt : max N n < B :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left Q hpow_pos)
  have hdr_lt : d + r < 2 ^ s := by
    by_contra hdr_ge
    have hb₁_gt : max N n < B + d := lt_of_lt_of_le hB_gt (Nat.le_add_right B d)
    have hb₁_n : n < B + d := lt_of_le_of_lt (le_max_right N n) hb₁_gt
    have heq₁ := hper (B + d) (lt_of_le_of_lt (le_max_left N n) hb₁_gt)
    rw [tripodMexArray_trivialCenter_of_gt hk hn (lt_of_lt_of_le hb₁_n (Nat.le_add_right _ _)),
      tripodMexArray_trivialCenter_of_gt hk hn hb₁_n] at heq₁
    have hxb₁ : d ^^^ (B + d) = B := by
      dsimp [B]; rw [xor_two_pow_mul_add hd_lt hd_lt Q, Nat.xor_self, Nat.add_zero]
    have hrem_lt : d + r - 2 ^ s < 2 ^ s := by omega
    have hmul : 2 ^ s * (Q + q + 1) = B + 2 ^ s * q + 2 ^ s := by
      dsimp [B]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hsum_eq : B + d + π = 2 ^ s * (Q + q + 1) + (d + r - 2 ^ s) := by omega
    rw [hxb₁, hsum_eq, xor_two_pow_mul_add hd_lt hrem_lt, hmul, hπ_eq] at heq₁; omega
  have hr_lt_d : r < d := by omega
  let v := 2 ^ s - 1 - d
  have hv_lt : v < 2 ^ s := by dsimp [v]; omega
  have hvr_lt : v + r < 2 ^ s := by dsimp [v]; omega
  have hdv : d ^^^ v = 2 ^ s - 1 := by
    have h2 := congrArg (d ^^^ ·) (two_pow_sub_one_xor_eq_sub s d hd_lt)
    rw [Nat.xor_comm (2 ^ s - 1) d, Nat.xor_xor_cancel_left] at h2; exact h2.symm
  have hb₂_gt : max N n < B + v := lt_of_lt_of_le hB_gt (Nat.le_add_right B v)
  have hb₂_n : n < B + v := lt_of_le_of_lt (le_max_right N n) hb₂_gt
  have heq₂ := hper (B + v) (lt_of_le_of_lt (le_max_left N n) hb₂_gt)
  rw [tripodMexArray_trivialCenter_of_gt hk hn (lt_of_lt_of_le hb₂_n (Nat.le_add_right _ _)),
    tripodMexArray_trivialCenter_of_gt hk hn hb₂_n] at heq₂
  have hxb₂ : d ^^^ (B + v) = B + (2 ^ s - 1) := by
    dsimp [B]; rw [xor_two_pow_mul_add hd_lt hv_lt Q, hdv]
  have hmul₂ : 2 ^ s * (Q + q) = B + 2 ^ s * q := by dsimp [B]; rw [Nat.mul_add]
  have hsum_eq₂ : B + v + π = 2 ^ s * (Q + q) + (v + r) := by omega
  rw [hxb₂, hsum_eq₂, xor_two_pow_mul_add hd_lt hvr_lt, hmul₂, hπ_eq] at heq₂
  have hlt_lhs : d ^^^ (v + r) < 2 ^ s := Nat.xor_lt_two_pow hd_lt hvr_lt
  omega

/-- Biray / world-ray P-completion formulation of the trivial-center row period theorem. -/
theorem tripodRay_pCompletion_trivialCenter_period {n k d : ℕ} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn : n = 2 ^ k - 1) (hd : 0 < d) :
    (∀ (b : ℕ) (hb : max n d < b),
      (tripodRay n hn_pos hd (Nat.add_pos_right b (Nat.two_pow_pos d.size))).pCompletion =
        (tripodRay n hn_pos hd (lt_of_le_of_lt (Nat.zero_le _) hb)).pCompletion + 2 ^ d.size) ∧
    ∀ (N π : ℕ) (hπ : 0 < π),
      (∀ (b : ℕ) (hb : N < b),
        (tripodRay n hn_pos hd (Nat.add_pos_right b hπ)).pCompletion =
          (tripodRay n hn_pos hd (lt_of_le_of_lt (Nat.zero_le N) hb)).pCompletion + π) →
      2 ^ d.size ∣ π := by
  have hray_eq : ∀ (b : ℕ) (hb : 0 < b),
      (tripodRay n hn_pos hd hb).pCompletion = tripodMexArray n d b := fun b hb ↦ by
    rw [← tripodCompletionPos_def, ← tripodCompletion_of_pos n hn_pos hd hb,
      tripodCompletion_eq_tripodMexArray]
  refine ⟨fun b hb ↦ ?_, fun N π hπ hper ↦ ?_⟩
  · rw [hray_eq, hray_eq]; exact tripodMexArray_trivialCenter_add_period hk hn d b hb
  · refine two_pow_size_dvd_of_tripodMexArray_trivialCenter_period hk hn N π hπ fun b hb ↦ ?_
    have h := hper b hb
    rw [hray_eq (b + π) _, hray_eq b _] at h
    exact h

end Papers.arxiv_2401_07943
