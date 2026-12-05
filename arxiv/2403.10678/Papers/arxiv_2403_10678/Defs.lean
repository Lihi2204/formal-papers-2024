module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for the $N$-set occupancy problem

This module formalizes the foundational definitions and basic properties from Section 1 of
*On the $N$-set occupancy problem* (Demeter–Zhang), using standard Lean axioms:

* `occupancyConstant`: the $N$-set occupancy constant $C(\mathcal{S})$ for a collection
  $\mathcal{S}$ of subsets of $[N^2]$, together with characterization, monotonicity, and extreme
  cases (`occupancyConstant_all`, `occupancyConstant_eq_zero_of_card_lt`, and
  `exists_large_disjoint_family`).
* `gridEquiv`, `gridSquare`, `openGridSquare`, `gridSquareIdx`, and `gridSquareCenter`:
  the $N \times N$ grid partition of $[0, 1]^2 \subset \mathbb{R}^2$ into closed and open squares
  of side length $1/N$.
* `tubeOfSegment`, `tubeFamily`, `tubeOccupancyConstant`, `steepTubeFamily`,
  `uniformSteepTubeFamily`, and `Question14`: the family $\mathcal{T}_N$ of segment tubes,
  the tube length bound `card_tubeOfSegment_le`, the uniform $O(1)$-occupancy steep-tube family
  (angle $\ge \pi/4$), and the open boundedness question for $C(\mathcal{T}_N)$.
-/

public section

namespace Papers.arxiv_2403_10678

/-! ### Abstract occupancy constant -/

private lemma le_sq_self (N : ℕ) : N ≤ N ^ 2 := by
  rcases N with _ | n
  · simp
  · rw [sq]
    exact Nat.le_mul_self _

private lemma powersetCard_univ_nonempty (N : ℕ) :
    ((Finset.univ : Finset (Fin (N ^ 2))).powersetCard N).Nonempty := by
  rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
  exact le_sq_self N

/-- The $N$-set occupancy constant $C(\mathcal{S})$ of a collection $\mathcal{S}$ of subsets of
`Fin (N ^ 2)`, defined as the minimum over all $N$-element subsets $S'$ of `Fin (N ^ 2)` of
$\max_{S \in \mathcal{S}} |S \cap S'|$. -/
noncomputable def occupancyConstant (N : ℕ) (𝒮 : Finset (Finset (Fin (N ^ 2)))) : ℕ :=
  sInf {m : ℕ | ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
    ∀ S ∈ 𝒮, (S ∩ S').card ≤ m}

/-- Definitional unfolding lemma for `occupancyConstant`. -/
theorem occupancyConstant_def (N : ℕ) (𝒮 : Finset (Finset (Fin (N ^ 2)))) :
    occupancyConstant N 𝒮 =
      sInf {m : ℕ | ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
        ∀ S ∈ 𝒮, (S ∩ S').card ≤ m} := by
  rfl

/-- There exists an $N$-element subset `S'` whose intersection with every `S ∈ 𝒮` has cardinality
at most `occupancyConstant N 𝒮`. -/
theorem exists_nSet_card_inter_le_occupancyConstant (N : ℕ)
    (𝒮 : Finset (Finset (Fin (N ^ 2)))) :
    ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
      ∀ S ∈ 𝒮, (S ∩ S').card ≤ occupancyConstant N 𝒮 := by
  have hne : {m : ℕ | ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
      ∀ S ∈ 𝒮, (S ∩ S').card ≤ m}.Nonempty := by
    obtain ⟨S', hS'⟩ := powersetCard_univ_nonempty N
    refine ⟨N, S', hS', fun S _ ↦ ?_⟩
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.mem_powersetCard.mp hS').2.le
  have hmem := Nat.sInf_mem hne
  rwa [Set.mem_ofPred_eq, ← occupancyConstant_def] at hmem

/-- Characterization of `occupancyConstant N 𝒮 ≤ m`. -/
theorem occupancyConstant_le_iff {N m : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))} :
    occupancyConstant N 𝒮 ≤ m ↔
      ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
        ∀ S ∈ 𝒮, (S ∩ S').card ≤ m := by
  constructor
  · intro hm
    obtain ⟨S', hS', hbound⟩ := exists_nSet_card_inter_le_occupancyConstant N 𝒮
    exact ⟨S', hS', fun S hS ↦ (hbound S hS).trans hm⟩
  · intro hm
    rw [occupancyConstant_def]
    exact Nat.sInf_le hm

/-- Characterization of `m < occupancyConstant N 𝒮`. -/
theorem lt_occupancyConstant_iff {N m : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))} :
    m < occupancyConstant N 𝒮 ↔
      ∀ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
        ∃ S ∈ 𝒮, m < (S ∩ S').card := by
  rw [← not_le, occupancyConstant_le_iff]
  push Not
  rfl

/-- An upper bound on `occupancyConstant N 𝒮` from a single $N$-element subset `S'`. -/
theorem occupancyConstant_le_of_forall {N m : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    {S' : Finset (Fin (N ^ 2))} (hS' : S'.card = N)
    (hm : ∀ S ∈ 𝒮, (S ∩ S').card ≤ m) :
    occupancyConstant N 𝒮 ≤ m :=
  occupancyConstant_le_iff.mpr ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩, hm⟩

/-- A lower bound on `occupancyConstant N 𝒮` when every $N$-element subset intersects some
member of `𝒮` in at least `m` elements. -/
theorem le_occupancyConstant_of_forall {N m : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    (hm : ∀ S' : Finset (Fin (N ^ 2)), S'.card = N → ∃ S ∈ 𝒮, m ≤ (S ∩ S').card) :
    m ≤ occupancyConstant N 𝒮 := by
  obtain ⟨S', hS', hbound⟩ := exists_nSet_card_inter_le_occupancyConstant N 𝒮
  obtain ⟨S, hS, hle⟩ := hm S' (Finset.mem_powersetCard.mp hS').2
  exact hle.trans (hbound S hS)

/-- Monotonicity of `occupancyConstant` with respect to inclusion of families. -/
theorem occupancyConstant_mono {N : ℕ} {𝒮₁ 𝒮₂ : Finset (Finset (Fin (N ^ 2)))}
    (h : 𝒮₁ ⊆ 𝒮₂) : occupancyConstant N 𝒮₁ ≤ occupancyConstant N 𝒮₂ := by
  obtain ⟨S', hS', hbound⟩ := exists_nSet_card_inter_le_occupancyConstant N 𝒮₂
  exact occupancyConstant_le_iff.mpr ⟨S', hS', fun S hS ↦ hbound S (h hS)⟩

/-- For every family `𝒮`, `occupancyConstant N 𝒮 ≤ N`. -/
theorem occupancyConstant_le_N (N : ℕ) (𝒮 : Finset (Finset (Fin (N ^ 2)))) :
    occupancyConstant N 𝒮 ≤ N := by
  obtain ⟨S', hS'⟩ := powersetCard_univ_nonempty N
  refine occupancyConstant_le_of_forall (Finset.mem_powersetCard.mp hS').2 fun S _ ↦ ?_
  exact (Finset.card_le_card Finset.inter_subset_right).trans
    (Finset.mem_powersetCard.mp hS').2.le

/-- The occupancy constant of the empty collection is `0`. -/
@[simp]
theorem occupancyConstant_empty (N : ℕ) : occupancyConstant N ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  obtain ⟨S', hS'⟩ := powersetCard_univ_nonempty N
  exact occupancyConstant_le_of_forall (Finset.mem_powersetCard.mp hS').2 fun S hS ↦ by simp at hS

/-- If `𝒮` consists of all $N$-element subsets of `Fin (N ^ 2)`, then
`occupancyConstant N 𝒮 = N`. -/
@[simp]
theorem occupancyConstant_all (N : ℕ) :
    occupancyConstant N (Finset.univ.powersetCard N) = N := by
  apply le_antisymm (occupancyConstant_le_N N _)
  apply le_occupancyConstant_of_forall
  intro S' hS'
  refine ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩, ?_⟩
  simp [hS']

/-- Any family of fewer than `N` $N$-element subsets of `Fin (N ^ 2)` has occupancy constant
`0`. -/
theorem occupancyConstant_eq_zero_of_card_lt {N : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    (hcard : ∀ S ∈ 𝒮, S.card = N) (hlt : 𝒮.card < N) :
    occupancyConstant N 𝒮 = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  let U : Finset (Fin (N ^ 2)) := 𝒮.biUnion id
  have hU_le : U.card ≤ 𝒮.card * N := by
    calc U.card ≤ ∑ S ∈ 𝒮, S.card := Finset.card_biUnion_le
      _ = ∑ _S ∈ 𝒮, N := Finset.sum_congr rfl fun S hS ↦ hcard S hS
      _ = 𝒮.card * N := by simp
  have hUN : U.card + N ≤ N ^ 2 := by
    have hlt1 : 𝒮.card + 1 ≤ N := hlt
    calc U.card + N ≤ 𝒮.card * N + N := Nat.add_le_add_right hU_le N
      _ = (𝒮.card + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N hlt1
      _ = N ^ 2 := (sq N).symm
  let R : Finset (Fin (N ^ 2)) := Finset.univ \ U
  have hR : N ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S', hS'R, hS'card⟩ := Finset.exists_subset_card_eq hR
  refine occupancyConstant_le_of_forall hS'card fun S hS ↦ ?_
  have hSU : S ⊆ U := Finset.subset_biUnion_of_mem id hS
  have hdisj : Disjoint S S' :=
    Finset.disjoint_left.mpr fun x hxS hxS' ↦ (Finset.mem_sdiff.mp (hS'R hxS')).2 (hSU hxS)
  simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]

/-- There exists a collection of `(N ^ 2 - N).choose N` $N$-element subsets of `Fin (N ^ 2)`
whose occupancy constant is `0`, obtained by taking all $N$-element subsets disjoint from a fixed
$N$-element subset. -/
theorem exists_large_disjoint_family (N : ℕ) :
    ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) ∧ 𝒮.card = (N ^ 2 - N).choose N ∧ occupancyConstant N 𝒮 = 0 := by
  classical
  obtain ⟨S', hS'⟩ := powersetCard_univ_nonempty N
  have hS'card : S'.card = N := (Finset.mem_powersetCard.mp hS').2
  let 𝒮 : Finset (Finset (Fin (N ^ 2))) := (Finset.univ \ S').powersetCard N
  refine ⟨𝒮, fun S hS ↦ (Finset.mem_powersetCard.mp hS).2, ?_, ?_⟩
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S'),
      Finset.card_univ, Fintype.card_fin, hS'card]
  · apply Nat.eq_zero_of_le_zero
    refine occupancyConstant_le_of_forall hS'card fun S hS ↦ ?_
    have hdisj : Disjoint S S' :=
      Finset.disjoint_left.mpr fun x hxS hxS' ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS).1 hxS)).2 hxS'
    simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]

/-! ### Grid squares and tubes in `[0, 1]^2` -/

/-- Canonical bijection identifying `Fin (N ^ 2)` with the $N \times N$ grid `Fin N × Fin N`. -/
def gridEquiv (N : ℕ) : Fin (N ^ 2) ≃ Fin N × Fin N :=
  (finCongr (sq N)).trans finProdFinEquiv.symm

/-- Definitional unfolding lemma for `gridEquiv`. -/
theorem gridEquiv_def (N : ℕ) :
    gridEquiv N = (finCongr (sq N)).trans finProdFinEquiv.symm := by
  rfl

/-- The closed grid square of side length `1 / N` indexed by `p : Fin N × Fin N` inside
`[0, 1]^2 ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def gridSquare (N : ℕ) (p : Fin N × Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (p.1 : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) / N ∧
    (p.2 : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) / N}

/-- Definitional unfolding lemma for `gridSquare`. -/
theorem gridSquare_def (N : ℕ) (p : Fin N × Fin N) :
    gridSquare N p =
      {x | (p.1 : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) / N ∧
        (p.2 : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) / N} := by
  rfl

/-- Membership characterization for `gridSquare`. -/
@[simp]
theorem mem_gridSquare {N : ℕ} {p : Fin N × Fin N} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gridSquare N p ↔
      (p.1 : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((p.1 : ℝ) + 1) / N ∧
        (p.2 : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((p.2 : ℝ) + 1) / N :=
  Iff.rfl

/-- Any point in `gridSquare N p` lies in `[0, 1]^2`. -/
theorem mem_unit_of_mem_gridSquare {N : ℕ} {p : Fin N × Fin N} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridSquare N p) :
    0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [mem_gridSquare] at hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt p.1.isLt)
  have h1 : ((p.1 : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (p.1.isLt : (p.1 : ℕ) + 1 ≤ N)
  have h2 : ((p.2 : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (p.2.isLt : (p.2 : ℕ) + 1 ≤ N)
  refine ⟨?_, hx.2.1.trans h1, ?_, hx.2.2.2.trans h2⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) hx.1
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) hx.2.2.1

/-- The open grid square of side length `1 / N` indexed by `p : Fin N × Fin N`. -/
def openGridSquare (N : ℕ) (p : Fin N × Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (p.1 : ℝ) / N < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) / N ∧
    (p.2 : ℝ) / N < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) / N}

/-- Definitional unfolding lemma for `openGridSquare`. -/
theorem openGridSquare_def (N : ℕ) (p : Fin N × Fin N) :
    openGridSquare N p =
      {x | (p.1 : ℝ) / N < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) / N ∧
        (p.2 : ℝ) / N < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) / N} := by
  rfl

/-- Membership characterization for `openGridSquare`. -/
@[simp]
theorem mem_openGridSquare {N : ℕ} {p : Fin N × Fin N} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openGridSquare N p ↔
      (p.1 : ℝ) / N < x 0 ∧ x 0 < ((p.1 : ℝ) + 1) / N ∧
        (p.2 : ℝ) / N < x 1 ∧ x 1 < ((p.2 : ℝ) + 1) / N :=
  Iff.rfl

/-- Each open grid square is contained in the corresponding closed grid square. -/
theorem openGridSquare_subset_gridSquare (N : ℕ) (p : Fin N × Fin N) :
    openGridSquare N p ⊆ gridSquare N p := by
  intro x hx
  rw [mem_openGridSquare] at hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

/-- Distinct open grid squares are disjoint. -/
theorem openGridSquare_pairwise_disjoint (N : ℕ) :
    Pairwise fun p q ↦ Disjoint (openGridSquare N p) (openGridSquare N q) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  rw [mem_openGridSquare] at hxp hxq
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt p.1.isLt)
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h2) with hlt | hlt
    · have hle : ((p.2 : ℝ) + 1) / N ≤ (q.2 : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNpos.le
      linarith [hxp.2.2.2, hxq.2.2.1]
    · have hle : ((q.2 : ℝ) + 1) / N ≤ (p.2 : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNpos.le
      linarith [hxq.2.2.2, hxp.2.2.1]
  · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
    · have hle : ((p.1 : ℝ) + 1) / N ≤ (q.1 : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNpos.le
      linarith [hxp.2.1, hxq.1]
    · have hle : ((q.1 : ℝ) + 1) / N ≤ (p.1 : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNpos.le
      linarith [hxq.2.1, hxp.1]

/-- The closed grid square indexed by `idx : Fin (N ^ 2)` via `gridEquiv N`. -/
def gridSquareIdx (N : ℕ) (idx : Fin (N ^ 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gridSquare N (gridEquiv N idx)

/-- Definitional unfolding lemma for `gridSquareIdx`. -/
theorem gridSquareIdx_def (N : ℕ) (idx : Fin (N ^ 2)) :
    gridSquareIdx N idx = gridSquare N (gridEquiv N idx) := by
  rfl

/-- Simplification of `gridSquareIdx` in terms of `gridSquare` and `gridEquiv`. -/
@[simp]
theorem gridSquareIdx_apply (N : ℕ) (idx : Fin (N ^ 2)) :
    gridSquareIdx N idx = gridSquare N (gridEquiv N idx) := by
  rfl

/-- Evaluating `gridSquareIdx` on `(gridEquiv N).symm p` recovers `gridSquare N p`. -/
theorem gridSquareIdx_symm (N : ℕ) (p : Fin N × Fin N) :
    gridSquareIdx N ((gridEquiv N).symm p) = gridSquare N p := by
  simp [gridSquareIdx_apply]

/-- Membership characterization for `gridSquareIdx`. -/
theorem mem_gridSquareIdx {N : ℕ} {idx : Fin (N ^ 2)} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ gridSquareIdx N idx ↔ x ∈ gridSquare N (gridEquiv N idx) :=
  Iff.rfl

/-- The Euclidean center of the grid square indexed by `p : Fin N × Fin N`. -/
noncomputable def gridSquareCenter (N : ℕ) (p : Fin N × Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((p.1 : ℝ) + 1 / 2) / N, ((p.2 : ℝ) + 1 / 2) / N]

/-- Definitional unfolding lemma for `gridSquareCenter`. -/
theorem gridSquareCenter_def (N : ℕ) (p : Fin N × Fin N) :
    gridSquareCenter N p =
      WithLp.toLp 2 ![((p.1 : ℝ) + 1 / 2) / N, ((p.2 : ℝ) + 1 / 2) / N] := by
  rfl

/-- The first coordinate of `gridSquareCenter N p`. -/
@[simp]
theorem gridSquareCenter_apply_zero (N : ℕ) (p : Fin N × Fin N) :
    gridSquareCenter N p 0 = ((p.1 : ℝ) + 1 / 2) / N := by
  rfl

/-- The second coordinate of `gridSquareCenter N p`. -/
@[simp]
theorem gridSquareCenter_apply_one (N : ℕ) (p : Fin N × Fin N) :
    gridSquareCenter N p 1 = ((p.2 : ℝ) + 1 / 2) / N := by
  rfl

/-- The center of a grid square lies in the corresponding open grid square. -/
theorem gridSquareCenter_mem_openGridSquare (N : ℕ) (p : Fin N × Fin N) :
    gridSquareCenter N p ∈ openGridSquare N p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt p.1.isLt)
  rw [mem_openGridSquare, gridSquareCenter_apply_zero, gridSquareCenter_apply_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact div_lt_div_of_pos_right (by linarith) hNpos

/-- The center of a grid square lies in the corresponding closed grid square. -/
theorem gridSquareCenter_mem_gridSquare (N : ℕ) (p : Fin N × Fin N) :
    gridSquareCenter N p ∈ gridSquare N p :=
  openGridSquare_subset_gridSquare N p (gridSquareCenter_mem_openGridSquare N p)

/-- Different grid squares have different centers. -/
theorem gridSquareCenter_injective (N : ℕ) : Function.Injective (gridSquareCenter N) := by
  intro p q hpq
  have hNne : (N : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt p.1.isLt)).ne'
  have h0 : ((p.1 : ℝ) + 1 / 2) / N = ((q.1 : ℝ) + 1 / 2) / N := by
    simpa only [gridSquareCenter_apply_zero] using congrFun (congrArg WithLp.ofLp hpq) 0
  have h1 : ((p.2 : ℝ) + 1 / 2) / N = ((q.2 : ℝ) + 1 / 2) / N := by
    simpa only [gridSquareCenter_apply_one] using congrFun (congrArg WithLp.ofLp hpq) 1
  field_simp at h0 h1
  have hp1 : p.1 = q.1 := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have hp2 : p.2 = q.2 := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  exact Prod.ext hp1 hp2

/-! ### Tubes and the tube occupancy problem -/

/-- The tube associated to the closed line segment joining `a` and `b` in `ℝ^2`, consisting of
all grid-square indices `idx : Fin (N ^ 2)` whose closed grid square intersects `segment ℝ a b`.
-/
noncomputable def tubeOfSegment (N : ℕ) (a b : EuclideanSpace ℝ (Fin 2)) :
    Finset (Fin (N ^ 2)) :=
  @Finset.filter _ (fun idx ↦ (gridSquareIdx N idx ∩ segment ℝ a b).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding lemma for `tubeOfSegment`. -/
theorem tubeOfSegment_def (N : ℕ) (a b : EuclideanSpace ℝ (Fin 2)) :
    tubeOfSegment N a b =
      @Finset.filter _ (fun idx ↦ (gridSquareIdx N idx ∩ segment ℝ a b).Nonempty)
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `tubeOfSegment`. -/
@[simp]
theorem mem_tubeOfSegment {N : ℕ} {a b : EuclideanSpace ℝ (Fin 2)} {idx : Fin (N ^ 2)} :
    idx ∈ tubeOfSegment N a b ↔ (gridSquareIdx N idx ∩ segment ℝ a b).Nonempty := by
  classical
  simp [tubeOfSegment_def]

/-- Symmetry of `tubeOfSegment` in the segment endpoints. -/
theorem tubeOfSegment_symm (N : ℕ) (a b : EuclideanSpace ℝ (Fin 2)) :
    tubeOfSegment N a b = tubeOfSegment N b a := by
  ext idx
  simp only [mem_tubeOfSegment, segment_symm]

private lemma card_grid_hit_monotone_le {N : ℕ} (hN : 1 ≤ N)
    {fx fy : ℝ → ℝ} (hfx : Monotone fx) (hfy : Monotone fy)
    {S : Finset (Fin N × Fin N)}
    (hS : ∀ p ∈ S, ∃ t : ℝ,
      (p.1 : ℝ) / N ≤ fx t ∧ fx t ≤ ((p.1 : ℝ) + 1) / N ∧
      (p.2 : ℝ) / N ≤ fy t ∧ fy t ≤ ((p.2 : ℝ) + 1) / N) :
    S.card ≤ 4 * N := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : S ⊆ (Finset.range (2 * N)).biUnion
      fun d ↦ S.filter fun p ↦ p.1.1 + p.2.1 = d := by
    intro p hp
    refine Finset.mem_biUnion.mpr ⟨p.1.1 + p.2.1, ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    rw [Finset.mem_range, two_mul]
    exact Nat.add_lt_add p.1.isLt p.2.isLt
  have hcard_sum :
      S.card ≤ ∑ d ∈ Finset.range (2 * N),
        (S.filter fun p ↦ p.1.1 + p.2.1 = d).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfiber : ∀ d ∈ Finset.range (2 * N),
      (S.filter fun p ↦ p.1.1 + p.2.1 = d).card ≤ 2 := by
    intro d _
    let Fd := S.filter fun p ↦ p.1.1 + p.2.1 = d
    change Fd.card ≤ 2
    by_cases hne : Fd.Nonempty
    · let I : Finset ℕ := Fd.image (fun p ↦ p.1.1)
      have hIne : I.Nonempty := hne.image _
      let m := I.min' hIne
      obtain ⟨q, hqFd, hqm⟩ := Finset.mem_image.mp (Finset.min'_mem I hIne)
      have hqS : q ∈ S := (Finset.mem_filter.mp hqFd).1
      have hqd : q.1.1 + q.2.1 = d := (Finset.mem_filter.mp hqFd).2
      have hIsub : I ⊆ {m, m + 1} := by
        intro k hk
        obtain ⟨p, hpFd, rfl⟩ := Finset.mem_image.mp hk
        have hmp : m ≤ p.1.1 := Finset.min'_le I p.1.1 (Finset.mem_image_of_mem _ hpFd)
        have hpS : p ∈ S := (Finset.mem_filter.mp hpFd).1
        have hpd : p.1.1 + p.2.1 = d := (Finset.mem_filter.mp hpFd).2
        obtain ⟨t₁, hx₁l, _, _, hy₁u⟩ := hS p hpS
        obtain ⟨t₂, _, hx₂u, hy₂l, _⟩ := hS q hqS
        have hpm : p.1.1 ≤ m + 1 := by
          rcases le_total t₁ t₂ with ht | ht
          · have hfxle : (p.1 : ℝ) / N ≤ ((q.1 : ℝ) + 1) / N :=
              hx₁l.trans ((hfx ht).trans hx₂u)
            have hleR : (p.1 : ℝ) ≤ (q.1 : ℝ) + 1 :=
              (div_le_div_iff_of_pos_right hNpos).mp hfxle
            have hleN : p.1.1 ≤ q.1.1 + 1 := by exact_mod_cast hleR
            omega
          · have hfyle : (q.2 : ℝ) / N ≤ ((p.2 : ℝ) + 1) / N :=
              hy₂l.trans ((hfy ht).trans hy₁u)
            have hleR : (q.2 : ℝ) ≤ (p.2 : ℝ) + 1 :=
              (div_le_div_iff_of_pos_right hNpos).mp hfyle
            have hleN : q.2.1 ≤ p.2.1 + 1 := by exact_mod_cast hleR
            omega
        have hcases : p.1.1 = m ∨ p.1.1 = m + 1 := by omega
        rcases hcases with h1 | h1 <;> simp [h1]
      have hinj : (Fd : Set (Fin N × Fin N)).InjOn (fun p ↦ p.1.1) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hd₁ : p₁.1.1 + p₁.2.1 = d := (Finset.mem_filter.mp hp₁).2
        have hd₂ : p₂.1.1 + p₂.2.1 = d := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
      calc Fd.card = I.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({m, m + 1} : Finset ℕ).card := Finset.card_le_card hIsub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc S.card ≤ ∑ d ∈ Finset.range (2 * N),
        (S.filter fun p ↦ p.1.1 + p.2.1 = d).card := hcard_sum
    _ ≤ ∑ _d ∈ Finset.range (2 * N), 2 := Finset.sum_le_sum hfiber
    _ = 4 * N := by simp [Finset.sum_const]; ring

private lemma rev_mem_interval {N : ℕ} (k : Fin N) {u : ℝ}
    (hl : (k : ℝ) / N ≤ u) (hu : u ≤ ((k : ℝ) + 1) / N) :
    ((Fin.rev k : ℕ) : ℝ) / N ≤ 1 - u ∧ 1 - u ≤ (((Fin.rev k : ℕ) : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt k.isLt)
  have hlt : k.1 + 1 ≤ N := k.isLt
  have hcast : ((Fin.rev k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast]
  have h1 : ((N : ℝ) - 1 - (k : ℝ)) / N = 1 - ((k : ℝ) + 1) / N := by field_simp; ring
  have h2 : (((N : ℝ) - 1 - (k : ℝ)) + 1) / N = 1 - (k : ℝ) / N := by field_simp; ring
  rw [h1, h2]
  exact ⟨by linarith, by linarith⟩

/-- Every tube of closed grid squares intersecting a line segment in `ℝ^2` contains at most
`4 * N` squares. -/
theorem card_tubeOfSegment_le (N : ℕ) (hN : 1 ≤ N) (a b : EuclideanSpace ℝ (Fin 2)) :
    (tubeOfSegment N a b).card ≤ 4 * N := by
  classical
  let flip0 : Equiv.Perm (Fin N) := if a 0 ≤ b 0 then Equiv.refl _ else Fin.revPerm
  let flip1 : Equiv.Perm (Fin N) := if a 1 ≤ b 1 then Equiv.refl _ else Fin.revPerm
  let e : Fin (N ^ 2) ≃ Fin N × Fin N := (gridEquiv N).trans (Equiv.prodCongr flip0 flip1)
  let S : Finset (Fin N × Fin N) := (tubeOfSegment N a b).map e.toEmbedding
  have hScard : (tubeOfSegment N a b).card = S.card := (Finset.card_map _).symm
  rw [hScard]
  let fx : ℝ → ℝ := fun t ↦
    if a 0 ≤ b 0 then (1 - t) * a 0 + t * b 0 else 1 - ((1 - t) * a 0 + t * b 0)
  let fy : ℝ → ℝ := fun t ↦
    if a 1 ≤ b 1 then (1 - t) * a 1 + t * b 1 else 1 - ((1 - t) * a 1 + t * b 1)
  have hfx : Monotone fx := by
    intro t₁ t₂ ht
    dsimp only [fx]
    split_ifs with h
    · have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
      linarith
    · have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h))
      linarith
  have hfy : Monotone fy := by
    intro t₁ t₂ ht
    dsimp only [fy]
    split_ifs with h
    · have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
      linarith
    · have := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h))
      linarith
  refine card_grid_hit_monotone_le hN hfx hfy fun p hp ↦ ?_
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨x, hxsq, hxseg⟩ := mem_tubeOfSegment.mp hidx
  rw [gridSquareIdx_apply, mem_gridSquare] at hxsq
  rw [segment_eq_image] at hxseg
  obtain ⟨t, _, hx_eq⟩ := hxseg
  have hx0 : (1 - t) * a 0 + t * b 0 = x 0 := by
    have := congrFun (congrArg WithLp.ofLp hx_eq) 0
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hx1 : (1 - t) * a 1 + t * b 1 = x 1 := by
    have := congrFun (congrArg WithLp.ofLp hx_eq) 1
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hcx : ((e idx).1 : ℝ) / N ≤ fx t ∧ fx t ≤ (((e idx).1 : ℝ) + 1) / N := by
    by_cases h0 : a 0 ≤ b 0
    · simp only [e, fx, flip0, h0, ↓reduceIte, Equiv.trans_apply, Equiv.prodCongr_apply, hx0]
      exact ⟨hxsq.1, hxsq.2.1⟩
    · simp only [e, fx, flip0, h0, ↓reduceIte, Equiv.trans_apply, Equiv.prodCongr_apply, hx0]
      exact rev_mem_interval (gridEquiv N idx).1 hxsq.1 hxsq.2.1
  have hcy : ((e idx).2 : ℝ) / N ≤ fy t ∧ fy t ≤ (((e idx).2 : ℝ) + 1) / N := by
    by_cases h1 : a 1 ≤ b 1
    · simp only [e, fy, flip1, h1, ↓reduceIte, Equiv.trans_apply, Equiv.prodCongr_apply, hx1]
      exact ⟨hxsq.2.2.1, hxsq.2.2.2⟩
    · simp only [e, fy, flip1, h1, ↓reduceIte, Equiv.trans_apply, Equiv.prodCongr_apply, hx1]
      exact rev_mem_interval (gridEquiv N idx).2 hxsq.2.2.1 hxsq.2.2.2
  exact ⟨t, hcx.1, hcx.2, hcy.1, hcy.2⟩

/-- The family $\mathcal{T}_N$ of all tubes `tubeOfSegment N a b` as `a, b` range over
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def tubeFamily (N : ℕ) : Finset (Finset (Fin (N ^ 2))) :=
  @Finset.filter _ (fun T ↦ ∃ a b : EuclideanSpace ℝ (Fin 2), T = tubeOfSegment N a b)
    (Classical.decPred _) Finset.univ.powerset

/-- Definitional unfolding lemma for `tubeFamily`. -/
theorem tubeFamily_def (N : ℕ) :
    tubeFamily N =
      @Finset.filter _ (fun T ↦ ∃ a b : EuclideanSpace ℝ (Fin 2), T = tubeOfSegment N a b)
        (Classical.decPred _) Finset.univ.powerset := by
  rfl

/-- Membership characterization for `tubeFamily`. -/
@[simp]
theorem mem_tubeFamily {N : ℕ} {T : Finset (Fin (N ^ 2))} :
    T ∈ tubeFamily N ↔ ∃ a b : EuclideanSpace ℝ (Fin 2), T = tubeOfSegment N a b := by
  classical
  simp [tubeFamily_def]

/-- Every segment tube `tubeOfSegment N a b` belongs to `tubeFamily N`. -/
theorem tubeOfSegment_mem_tubeFamily (N : ℕ) (a b : EuclideanSpace ℝ (Fin 2)) :
    tubeOfSegment N a b ∈ tubeFamily N :=
  mem_tubeFamily.mpr ⟨a, b, rfl⟩

/-- The tube occupancy constant $C(\mathcal{T}_N)$. -/
noncomputable def tubeOccupancyConstant (N : ℕ) : ℕ :=
  occupancyConstant N (tubeFamily N)

/-- Definitional unfolding lemma for `tubeOccupancyConstant`. -/
theorem tubeOccupancyConstant_def (N : ℕ) :
    tubeOccupancyConstant N = occupancyConstant N (tubeFamily N) := by
  rfl

/-- Characterization of `tubeOccupancyConstant N ≤ m`. -/
theorem tubeOccupancyConstant_le_iff {N m : ℕ} :
    tubeOccupancyConstant N ≤ m ↔
      ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
        ∀ a b : EuclideanSpace ℝ (Fin 2), (tubeOfSegment N a b ∩ S').card ≤ m := by
  rw [tubeOccupancyConstant_def, occupancyConstant_le_iff]
  constructor
  · rintro ⟨S', hS', hbound⟩
    exact ⟨S', hS', fun a b ↦ hbound _ (tubeOfSegment_mem_tubeFamily N a b)⟩
  · rintro ⟨S', hS', hbound⟩
    refine ⟨S', hS', fun T hT ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := mem_tubeFamily.mp hT
    exact hbound a b

/-- There exists an $N$-element subset `S'` intersecting every segment tube in at most
`tubeOccupancyConstant N` squares. -/
theorem exists_nSet_tubeOccupancyConstant (N : ℕ) :
    ∃ S' ∈ (Finset.univ : Finset (Fin (N ^ 2))).powersetCard N,
      ∀ a b : EuclideanSpace ℝ (Fin 2),
        (tubeOfSegment N a b ∩ S').card ≤ tubeOccupancyConstant N :=
  tubeOccupancyConstant_le_iff.mp le_rfl

/-- An upper bound on `tubeOccupancyConstant N` from a single $N$-element subset `S'`. -/
theorem tubeOccupancyConstant_le_of_forall {N m : ℕ} {S' : Finset (Fin (N ^ 2))}
    (hS' : S'.card = N)
    (hm : ∀ a b : EuclideanSpace ℝ (Fin 2), (tubeOfSegment N a b ∩ S').card ≤ m) :
    tubeOccupancyConstant N ≤ m :=
  tubeOccupancyConstant_le_iff.mpr
    ⟨S', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩, hm⟩

/-- A lower bound on `tubeOccupancyConstant N` when every $N$-element subset meets some
segment tube in at least `m` squares. -/
theorem le_tubeOccupancyConstant_of_forall {N m : ℕ}
    (hm : ∀ S' : Finset (Fin (N ^ 2)), S'.card = N →
      ∃ a b : EuclideanSpace ℝ (Fin 2), m ≤ (tubeOfSegment N a b ∩ S').card) :
    m ≤ tubeOccupancyConstant N := by
  obtain ⟨S', hS', hbound⟩ := exists_nSet_tubeOccupancyConstant N
  obtain ⟨a, b, hle⟩ := hm S' (Finset.mem_powersetCard.mp hS').2
  exact hle.trans (hbound a b)

/-- For every `N`, `tubeOccupancyConstant N ≤ N`. -/
theorem tubeOccupancyConstant_le_N (N : ℕ) : tubeOccupancyConstant N ≤ N := by
  rw [tubeOccupancyConstant_def]
  exact occupancyConstant_le_N N _

/-! ### Steep-tube families and uniform `O(1)` example -/

/-- A segment `(a, b)` makes angle at least `π / 4` with the horizontal axis when its horizontal
displacement is at most its vertical displacement: `|b 0 - a 0| ≤ |b 1 - a 1|`. -/
def IsSteepSegment (a b : EuclideanSpace ℝ (Fin 2)) : Prop :=
  |b 0 - a 0| ≤ |b 1 - a 1|

/-- Definitional characterization of `IsSteepSegment`. -/
theorem isSteepSegment_def (a b : EuclideanSpace ℝ (Fin 2)) :
    IsSteepSegment a b ↔ |b 0 - a 0| ≤ |b 1 - a 1| :=
  Iff.rfl

/-- Equivalence between `IsSteepSegment a b` and `‖b - a‖ ≤ √2 * |b 1 - a 1|`
(i.e. `|sin θ| ≥ 1 / √2`, angle at least `π / 4` from horizontal). -/
theorem isSteepSegment_iff_norm (a b : EuclideanSpace ℝ (Fin 2)) :
    IsSteepSegment a b ↔ ‖b - a‖ ≤ Real.sqrt 2 * |b 1 - a 1| := by
  have hsq : ‖b - a‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hle_iff : |b 0 - a 0| ≤ |b 1 - a 1| ↔ (b 0 - a 0) ^ 2 ≤ (b 1 - a 1) ^ 2 := by
    rw [← sq_abs (b 0 - a 0), ← sq_abs (b 1 - a 1)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).symm
  have hnorm_iff :
      ‖b - a‖ ≤ Real.sqrt 2 * |b 1 - a 1| ↔
        ‖b - a‖ ^ 2 ≤ (Real.sqrt 2 * |b 1 - a 1|) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).symm
  have hrhs : (Real.sqrt 2 * |b 1 - a 1|) ^ 2 = 2 * (b 1 - a 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  rw [isSteepSegment_def, hle_iff, hnorm_iff, hsq, hrhs]
  constructor <;> intro h <;> linarith

/-- The family of all segment tubes whose defining segment makes angle at least `π / 4` with the
horizontal axis (`IsSteepSegment a b`). -/
noncomputable def steepTubeFamily (N : ℕ) : Finset (Finset (Fin (N ^ 2))) :=
  @Finset.filter _ (fun T ↦ ∃ a b : EuclideanSpace ℝ (Fin 2),
    IsSteepSegment a b ∧ T = tubeOfSegment N a b)
    (Classical.decPred _) (tubeFamily N)

/-- Definitional unfolding lemma for `steepTubeFamily`. -/
theorem steepTubeFamily_def (N : ℕ) :
    steepTubeFamily N =
      @Finset.filter _ (fun T ↦ ∃ a b : EuclideanSpace ℝ (Fin 2),
        IsSteepSegment a b ∧ T = tubeOfSegment N a b)
        (Classical.decPred _) (tubeFamily N) := by
  rfl

/-- Membership characterization for `steepTubeFamily`. -/
@[simp]
theorem mem_steepTubeFamily {N : ℕ} {T : Finset (Fin (N ^ 2))} :
    T ∈ steepTubeFamily N ↔
      ∃ a b : EuclideanSpace ℝ (Fin 2), IsSteepSegment a b ∧ T = tubeOfSegment N a b := by
  classical
  simp only [steepTubeFamily_def, Finset.mem_filter, mem_tubeFamily]
  exact ⟨fun h ↦ h.2, fun ⟨a, b, hsteep, hT⟩ ↦ ⟨⟨a, b, hT⟩, a, b, hsteep, hT⟩⟩

private def rowSquares (N : ℕ) (j : Fin N) : Finset (Fin (N ^ 2)) :=
  Finset.univ.image fun i : Fin N ↦ (gridEquiv N).symm (i, j)

private lemma card_rowSquares (N : ℕ) (j : Fin N) : (rowSquares N j).card = N := by
  rw [rowSquares, Finset.card_image_of_injective _ (fun i₁ i₂ h ↦
    (Prod.ext_iff.mp ((gridEquiv N).symm.injective h)).1), Finset.card_univ, Fintype.card_fin]

private lemma card_inter_rowSquares_le_of_isSteepSegment {N : ℕ} (hN : 1 ≤ N)
    {a b : EuclideanSpace ℝ (Fin 2)} (hsteep : IsSteepSegment a b) (j : Fin N) :
    (tubeOfSegment N a b ∩ rowSquares N j).card ≤ 3 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let F := tubeOfSegment N a b ∩ rowSquares N j
  let I : Finset ℕ := F.image fun q ↦ (gridEquiv N q).1.1
  have hinj : (F : Set (Fin (N ^ 2))).InjOn fun q ↦ (gridEquiv N q).1.1 := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₁).2
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₂).2
    simp only [Equiv.apply_symm_apply] at heq
    exact congrArg (gridEquiv N).symm (Prod.ext (Fin.ext heq) rfl)
  have hcard : F.card = I.card := (Finset.card_image_of_injOn hinj).symm
  change F.card ≤ 3
  rw [hcard]
  by_cases hIne : I.Nonempty
  · let i₀ := I.min' hIne
    have hIsub : I ⊆ Finset.Icc i₀ (i₀ + 2) := by
      intro i hi
      have hi₀ : i₀ ≤ i := Finset.min'_le I i hi
      rw [Finset.mem_Icc]
      refine ⟨hi₀, ?_⟩
      by_contra hgt
      have hi3 : i₀ + 3 ≤ i := by omega
      obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem I hIne)
      obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hi
      obtain ⟨x₀, hx₀sq, hx₀seg⟩ := mem_tubeOfSegment.mp (Finset.mem_inter.mp hq₀).1
      obtain ⟨x, hxsq, hxseg⟩ := mem_tubeOfSegment.mp (Finset.mem_inter.mp hq).1
      obtain ⟨i₀', _, hq₀r⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₀).2
      obtain ⟨i', _, hqr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq).2
      have hp₀2 : (gridEquiv N q₀).2 = j := by rw [← hq₀r, Equiv.apply_symm_apply]
      have hp2 : (gridEquiv N q).2 = j := by rw [← hqr, Equiv.apply_symm_apply]
      rw [gridSquareIdx_apply, mem_gridSquare] at hx₀sq hxsq
      rw [segment_eq_image] at hx₀seg hxseg
      obtain ⟨t₀, _, rfl⟩ := hx₀seg
      obtain ⟨t, _, rfl⟩ := hxseg
      have hx₀0 : (1 - t₀) * a 0 + t₀ * b 0 ≤ ((i₀ : ℝ) + 1) / N := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₀_eq] using hx₀sq.2.1
      have hx0 : (i : ℝ) / N ≤ (1 - t) * a 0 + t * b 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq_eq] using hxsq.1
      have hx₀1_l : (j : ℝ) / N ≤ (1 - t₀) * a 1 + t₀ * b 1 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp₀2] using hx₀sq.2.2.1
      have hx₀1_u : (1 - t₀) * a 1 + t₀ * b 1 ≤ ((j : ℝ) + 1) / N := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp₀2] using hx₀sq.2.2.2
      have hx1_l : (j : ℝ) / N ≤ (1 - t) * a 1 + t * b 1 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2] using hxsq.2.2.1
      have hx1_u : (1 - t) * a 1 + t * b 1 ≤ ((j : ℝ) + 1) / N := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp2] using hxsq.2.2.2
      have hdx_ge : 2 / (N : ℝ) ≤ |t - t₀| * |b 0 - a 0| := by
        have h1 : 2 / (N : ℝ) ≤ ((i : ℝ) - ((i₀ : ℝ) + 1)) / N := by
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          have : (i₀ : ℝ) + 3 ≤ i := by exact_mod_cast hi3
          linarith
        have h2 : ((i : ℝ) - ((i₀ : ℝ) + 1)) / N ≤
            ((1 - t) * a 0 + t * b 0) - ((1 - t₀) * a 0 + t₀ * b 0) := by
          rw [sub_div]
          linarith
        have h3 : ((1 - t) * a 0 + t * b 0) - ((1 - t₀) * a 0 + t₀ * b 0) =
            (t - t₀) * (b 0 - a 0) := by ring
        rw [h3] at h2
        exact (h1.trans h2).trans ((le_abs_self _).trans_eq (abs_mul _ _))
      have hdy_le : |t - t₀| * |b 1 - a 1| ≤ 1 / (N : ℝ) := by
        have h1 : |((1 - t) * a 1 + t * b 1) - ((1 - t₀) * a 1 + t₀ * b 1)| ≤ 1 / (N : ℝ) := by
          have hj1 : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := add_div (j : ℝ) 1 N
          rw [hj1] at hx₀1_u hx1_u
          rw [abs_sub_le_iff]
          constructor <;> linarith
        have h2 : ((1 - t) * a 1 + t * b 1) - ((1 - t₀) * a 1 + t₀ * b 1) =
            (t - t₀) * (b 1 - a 1) := by ring
        rwa [h2, abs_mul] at h1
      have hsteep_mul := mul_le_mul_of_nonneg_left (isSteepSegment_def a b |>.mp hsteep)
        (abs_nonneg (t - t₀))
      have hcontra : 2 / (N : ℝ) ≤ 1 / (N : ℝ) := hdx_ge.trans (hsteep_mul.trans hdy_le)
      have := (div_le_div_iff_of_pos_right hNpos).mp hcontra
      linarith
    calc I.card ≤ (Finset.Icc i₀ (i₀ + 2)).card := Finset.card_le_card hIsub
      _ = 3 := by simp [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hIne]
    simp

/-- Steep tubes making angle at least `π / 4` with the horizontal axis have uniformly bounded
occupancy constant at most `3`. -/
theorem occupancyConstant_steepTubeFamily_le (N : ℕ) (hN : 1 ≤ N) :
    occupancyConstant N (steepTubeFamily N) ≤ 3 := by
  let j₀ : Fin N := ⟨0, hN⟩
  refine occupancyConstant_le_of_forall (card_rowSquares N j₀) fun T hT ↦ ?_
  obtain ⟨a, b, hsteep, rfl⟩ := mem_steepTubeFamily.mp hT
  exact card_inter_rowSquares_le_of_isSteepSegment hN hsteep j₀

/-- A concrete finite family of full-span steep tubes crossing `[0, 1]^2` with horizontal angle
at least `π / 4` (`|s| ≤ N`). -/
noncomputable def uniformSteepTubeFamily (N : ℕ) : Finset (Finset (Fin (N ^ 2))) :=
  ((Finset.Icc (-2 * (N : ℤ)) (2 * N)) ×ˢ (Finset.Icc (-(N : ℤ)) N)).image fun p ↦
    tubeOfSegment N
      (WithLp.toLp 2 ![(p.1 : ℝ) / N, 0])
      (WithLp.toLp 2 ![((p.1 + p.2 : ℤ) : ℝ) / N, 1])

/-- Every member of `uniformSteepTubeFamily N` belongs to `steepTubeFamily N`. -/
theorem uniformSteepTubeFamily_subset_steepTubeFamily (N : ℕ) :
    uniformSteepTubeFamily N ⊆ steepTubeFamily N := by
  intro T hT
  obtain ⟨⟨u, s⟩, hp, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨_, hs⟩ := Finset.mem_product.mp hp
  rw [Finset.mem_Icc] at hs
  refine mem_steepTubeFamily.mpr ⟨_, _, ?_, rfl⟩
  rw [isSteepSegment_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, abs_one]
  push_cast
  have hsub : ((u : ℝ) + (s : ℝ)) / N - (u : ℝ) / N = (s : ℝ) / N := by ring
  rw [hsub]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hNpos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [abs_div, abs_of_pos hNpos_r, div_le_one hNpos_r]
    have hs_abs : |s| ≤ (N : ℤ) := abs_le.mpr ⟨hs.1, hs.2⟩
    exact_mod_cast hs_abs

/-- The uniform steep-tube family has occupancy constant at most `3`. -/
theorem occupancyConstant_uniformSteepTubeFamily_le (N : ℕ) (hN : 1 ≤ N) :
    occupancyConstant N (uniformSteepTubeFamily N) ≤ 3 :=
  (occupancyConstant_mono (uniformSteepTubeFamily_subset_steepTubeFamily N)).trans
    (occupancyConstant_steepTubeFamily_le N hN)

/-- Cardinality upper bound for `uniformSteepTubeFamily N`. -/
theorem card_uniformSteepTubeFamily_le (N : ℕ) (hN : 1 ≤ N) :
    (uniformSteepTubeFamily N).card ≤ 15 * N ^ 2 := by
  have hsub : (uniformSteepTubeFamily N).card ≤
      ((Finset.Icc (-2 * (N : ℤ)) (2 * N)) ×ˢ (Finset.Icc (-(N : ℤ)) N)).card :=
    Finset.card_image_le
  have h1 : (Finset.Icc (-2 * (N : ℤ)) (2 * N)).card ≤ 5 * N := by
    rw [Int.card_Icc]
    omega
  have h2 : (Finset.Icc (-(N : ℤ)) N).card ≤ 3 * N := by
    rw [Int.card_Icc]
    omega
  have h3 :
      ((Finset.Icc (-2 * (N : ℤ)) (2 * N)) ×ˢ (Finset.Icc (-(N : ℤ)) N)).card ≤
        15 * N ^ 2 := by
    rw [Finset.card_product]
    nlinarith
  exact hsub.trans h3

/-- Every grid square belongs to at most `9 * N` tubes of `uniformSteepTubeFamily N`. -/
theorem card_uniformSteepTubeFamily_filter_le (N : ℕ) (hN : 1 ≤ N) (q : Fin (N ^ 2)) :
    ((uniformSteepTubeFamily N).filter (q ∈ ·)).card ≤ 9 * N := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p₀ := gridEquiv N q
  let a₀ : ℕ := p₀.1.1
  let b₀ : ℕ := p₀.2.1
  let L : ℤ → ℝ := fun s ↦ (a₀ : ℝ) - (((b₀ : ℝ) + 1 / 2) / N) * (s : ℝ)
  let cand : Finset (Finset (Fin (N ^ 2))) :=
    (Finset.Icc (-(N : ℤ)) N).biUnion fun s ↦
      (Finset.Icc (Int.ceil (L s - 1 / 2)) (Int.floor (L s + 3 / 2))).image fun u : ℤ ↦
        tubeOfSegment N
          (WithLp.toLp 2 ![(u : ℝ) / N, 0])
          (WithLp.toLp 2 ![((u + s : ℤ) : ℝ) / N, 1])
  have hsub : (uniformSteepTubeFamily N).filter (q ∈ ·) ⊆ cand := by
    intro T hT
    obtain ⟨hTmem, hqT⟩ := Finset.mem_filter.mp hT
    obtain ⟨⟨u, s⟩, hprod, rfl⟩ := Finset.mem_image.mp hTmem
    obtain ⟨_, hs⟩ := Finset.mem_product.mp hprod
    rw [Finset.mem_Icc] at hs
    obtain ⟨x, hxsq, hxseg⟩ := mem_tubeOfSegment.mp hqT
    rw [gridSquareIdx_apply, mem_gridSquare] at hxsq
    rw [segment_eq_image] at hxseg
    obtain ⟨t, _, htx⟩ := hxseg
    have hx0 : x 0 = ((u : ℝ) + t * (s : ℝ)) / N := by
      have := congrFun (congrArg WithLp.ofLp htx) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
      rw [← this]; push_cast; ring
    have hx1 : x 1 = t := by
      have := congrFun (congrArg WithLp.ofLp htx) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at this
      linarith
    change (a₀ : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((a₀ : ℝ) + 1) / N ∧
      (b₀ : ℝ) / N ≤ x 1 ∧ x 1 ≤ ((b₀ : ℝ) + 1) / N at hxsq
    rw [hx0, hx1] at hxsq
    have hmul0_l : (a₀ : ℝ) ≤ (u : ℝ) + t * (s : ℝ) :=
      (div_le_div_iff_of_pos_right hNpos).mp hxsq.1
    have hmul0_u : (u : ℝ) + t * (s : ℝ) ≤ (a₀ : ℝ) + 1 :=
      (div_le_div_iff_of_pos_right hNpos).mp hxsq.2.1
    have ht_diff : |t - ((b₀ : ℝ) + 1 / 2) / N| ≤ 1 / (2 * N) := by
      rw [abs_sub_le_iff]
      have hbl : ((b₀ : ℝ) + 1 / 2) / N - 1 / (2 * N) = (b₀ : ℝ) / N := by field_simp; ring
      have hbu : ((b₀ : ℝ) + 1 / 2) / N + 1 / (2 * N) = ((b₀ : ℝ) + 1) / N := by
        field_simp; ring
      constructor <;> linarith [hxsq.2.2.1, hxsq.2.2.2]
    have hs_abs : |(s : ℝ)| ≤ N := by
      exact_mod_cast (abs_le.mpr ⟨hs.1, hs.2⟩ : |s| ≤ N)
    have hts : |t * (s : ℝ) - (((b₀ : ℝ) + 1 / 2) / N) * (s : ℝ)| ≤ 1 / 2 := by
      have hid : t * (s : ℝ) - (((b₀ : ℝ) + 1 / 2) / N) * (s : ℝ) =
          (t - ((b₀ : ℝ) + 1 / 2) / N) * (s : ℝ) := by ring
      rw [hid, abs_mul]
      calc |t - ((b₀ : ℝ) + 1 / 2) / N| * |(s : ℝ)|
          ≤ (1 / (2 * N)) * (N : ℝ) := mul_le_mul ht_diff hs_abs (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
    have hu_l : L s - 1 / 2 ≤ (u : ℝ) := by
      have := (abs_sub_le_iff.mp hts).1
      dsimp only [L]; linarith
    have hu_u : (u : ℝ) ≤ L s + 3 / 2 := by
      have := (abs_sub_le_iff.mp hts).2
      dsimp only [L]; linarith
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr hs, Finset.mem_image.mpr ⟨u, ?_, rfl⟩⟩
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hu_l, Int.le_floor.mpr hu_u⟩
  have hcand_card : cand.card ≤ ∑ _s ∈ Finset.Icc (-(N : ℤ)) N, 3 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have ha : L s - 1 / 2 ≤ (Int.ceil (L s - 1 / 2) : ℝ) := Int.le_ceil _
    have hb : (Int.floor (L s + 3 / 2) : ℝ) ≤ L s + 3 / 2 := Int.floor_le _
    have hreal : ((Int.floor (L s + 3 / 2) + 1 - Int.ceil (L s - 1 / 2) : ℤ) : ℝ) ≤ 3 := by
      push_cast; linarith
    have hint : Int.floor (L s + 3 / 2) + 1 - Int.ceil (L s - 1 / 2) ≤ 3 := by exact_mod_cast hreal
    omega
  refine (Finset.card_le_card hsub).trans (hcand_card.trans ?_)
  rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  have hlen : (N + 1 - -(N : ℤ)).toNat ≤ 3 * N := by omega
  nlinarith

private lemma floor_xMid_diff_le {N : ℕ} (hN : 1 ≤ N) (xMid yMid : ℝ) (s : ℤ) :
    |(Int.floor (N * (xMid - (s : ℝ) / N * yMid) + 1 / 2) : ℝ) / N +
        (s : ℝ) / N * yMid - xMid| ≤ 1 / (2 * N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfl1 := Int.floor_le (N * (xMid - (s : ℝ) / N * yMid) + 1 / 2)
  have hfl2 := Int.lt_floor_add_one (N * (xMid - (s : ℝ) / N * yMid) + 1 / 2)
  have hid : (Int.floor (N * (xMid - (s : ℝ) / N * yMid) + 1 / 2) : ℝ) / N +
      (s : ℝ) / N * yMid - xMid =
      ((Int.floor (N * (xMid - (s : ℝ) / N * yMid) + 1 / 2) : ℝ) -
        (N * (xMid - (s : ℝ) / N * yMid))) / N := by
    field_simp; ring
  rw [hid, abs_div, abs_of_pos hNpos, show 1 / (2 * (N : ℝ)) = (1 / 2) / N by ring,
    div_le_div_iff_of_pos_right hNpos, abs_le]
  constructor <;> linarith

private lemma col_sub_le_two_of_mem_row {N : ℕ} (hN : 1 ≤ N) {u s : ℤ} (hs : |s| ≤ N)
    {j : Fin N} {q₁ q₂ : Fin (N ^ 2)}
    (hq₁ : q₁ ∈ tubeOfSegment N (WithLp.toLp 2 ![(u : ℝ) / N, 0])
      (WithLp.toLp 2 ![((u + s : ℤ) : ℝ) / N, 1]) ∩ rowSquares N j)
    (hq₂ : q₂ ∈ tubeOfSegment N (WithLp.toLp 2 ![(u : ℝ) / N, 0])
      (WithLp.toLp 2 ![((u + s : ℤ) : ℝ) / N, 1]) ∩ rowSquares N j) :
    |(gridEquiv N q₁).1.1 - ((gridEquiv N q₂).1.1 : ℤ)| ≤ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_contra hgt
  have hge3 : 3 ≤ |(gridEquiv N q₁).1.1 - ((gridEquiv N q₂).1.1 : ℤ)| := by omega
  obtain ⟨x₁, hx₁sq, hx₁seg⟩ := mem_tubeOfSegment.mp (Finset.mem_inter.mp hq₁).1
  obtain ⟨x₂, hx₂sq, hx₂seg⟩ := mem_tubeOfSegment.mp (Finset.mem_inter.mp hq₂).1
  obtain ⟨i₁, _, hr₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₁).2
  obtain ⟨i₂, _, hr₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₂).2
  have hp12 : (gridEquiv N q₁).2 = j := by rw [← hr₁, Equiv.apply_symm_apply]
  have hp22 : (gridEquiv N q₂).2 = j := by rw [← hr₂, Equiv.apply_symm_apply]
  rw [gridSquareIdx_apply, mem_gridSquare] at hx₁sq hx₂sq
  rw [segment_eq_image] at hx₁seg hx₂seg
  obtain ⟨t₁, _, rfl⟩ := hx₁seg
  obtain ⟨t₂, _, rfl⟩ := hx₂seg
  have hsteep : IsSteepSegment (WithLp.toLp 2 ![(u : ℝ) / N, 0])
      (WithLp.toLp 2 ![((u + s : ℤ) : ℝ) / N, 1]) := by
    rw [isSteepSegment_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      abs_one]
    push_cast
    have hsub : ((u : ℝ) + (s : ℝ)) / N - (u : ℝ) / N = (s : ℝ) / N := by ring
    rw [hsub, abs_div, abs_of_pos hNpos, div_le_one hNpos]
    exact_mod_cast hs
  have hdy : |((1 - t₂) * 0 + t₂ * 1) - ((1 - t₁) * 0 + t₁ * 1)| ≤ 1 / (N : ℝ) := by
    have h1l : (j : ℝ) / N ≤ (1 - t₁) * 0 + t₁ * 1 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp12] using hx₁sq.2.2.1
    have h1u : (1 - t₁) * 0 + t₁ * 1 ≤ ((j : ℝ) + 1) / N := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp12] using hx₁sq.2.2.2
    have h2l : (j : ℝ) / N ≤ (1 - t₂) * 0 + t₂ * 1 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp22] using hx₂sq.2.2.1
    have h2u : (1 - t₂) * 0 + t₂ * 1 ≤ ((j : ℝ) + 1) / N := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp22] using hx₂sq.2.2.2
    have hj1 : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := add_div (j : ℝ) 1 N
    rw [hj1] at h1u h2u
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hdx : 2 / (N : ℝ) ≤
      |((1 - t₂) * ((u : ℝ) / N) + t₂ * (((u + s : ℤ) : ℝ) / N)) -
        ((1 - t₁) * ((u : ℝ) / N) + t₁ * (((u + s : ℤ) : ℝ) / N))| := by
    have h1l := hx₁sq.1; have h1u := hx₁sq.2.1; have h2l := hx₂sq.1; have h2u := hx₂sq.2.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      at h1l h1u h2l h2u
    rcases abs_cases ((gridEquiv N q₁).1.1 - ((gridEquiv N q₂).1.1 : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩
    · have hge3' : ((gridEquiv N q₂).1.1 : ℝ) + 3 ≤ ((gridEquiv N q₁).1.1 : ℝ) := by
        exact_mod_cast (by omega : (gridEquiv N q₂).1.1 + 3 ≤ (gridEquiv N q₁).1.1)
      have hle : ((gridEquiv N q₂).1.1 + 1 : ℝ) / N + 2 / N ≤ ((gridEquiv N q₁).1.1 : ℝ) / N := by
        rw [← add_div]; refine div_le_div_of_nonneg_right (by linarith) hNpos.le
      have hdiff : 2 / (N : ℝ) ≤
          ((1 - t₁) * ((u : ℝ) / N) + t₁ * (((u + s : ℤ) : ℝ) / N)) -
          ((1 - t₂) * ((u : ℝ) / N) + t₂ * (((u + s : ℤ) : ℝ) / N)) := by linarith
      rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
    · have hge3' : ((gridEquiv N q₁).1.1 : ℝ) + 3 ≤ ((gridEquiv N q₂).1.1 : ℝ) := by
        exact_mod_cast (by omega : (gridEquiv N q₁).1.1 + 3 ≤ (gridEquiv N q₂).1.1)
      have hle : ((gridEquiv N q₁).1.1 + 1 : ℝ) / N + 2 / N ≤ ((gridEquiv N q₂).1.1 : ℝ) / N := by
        rw [← add_div]; refine div_le_div_of_nonneg_right (by linarith) hNpos.le
      have hdiff : 2 / (N : ℝ) ≤
          ((1 - t₂) * ((u : ℝ) / N) + t₂ * (((u + s : ℤ) : ℝ) / N)) -
          ((1 - t₁) * ((u : ℝ) / N) + t₁ * (((u + s : ℤ) : ℝ) / N)) := by linarith
      exact hdiff.trans (le_abs_self _)
  have hsteep_mul := mul_le_mul_of_nonneg_left (isSteepSegment_def _ _ |>.mp hsteep)
    (abs_nonneg (t₂ - t₁))
  have hxid :
      ((1 - t₂) * ((u : ℝ) / N) + t₂ * (((u + s : ℤ) : ℝ) / N)) -
      ((1 - t₁) * ((u : ℝ) / N) + t₁ * (((u + s : ℤ) : ℝ) / N)) =
      (t₂ - t₁) * ((((u + s : ℤ) : ℝ) / N) - (u : ℝ) / N) := by ring
  have hyid : ((1 - t₂) * (0 : ℝ) + t₂ * 1) - ((1 - t₁) * 0 + t₁ * 1) = (t₂ - t₁) * (1 - 0) := by
    ring
  rw [hxid, abs_mul] at hdx
  rw [hyid, abs_mul] at hdy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsteep_mul
  have hcontra := (hdx.trans hsteep_mul).trans hdy
  have := (div_le_div_iff_of_pos_right hNpos).mp hcontra
  linarith

/-- Every grid square belongs to at least `N / 32` tubes of `uniformSteepTubeFamily N` when
`32 ≤ N`. -/
theorem card_uniformSteepTubeFamily_filter_ge (N : ℕ) (hN : 32 ≤ N) (q : Fin (N ^ 2)) :
    N / 32 ≤ ((uniformSteepTubeFamily N).filter (q ∈ ·)).card := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let p₀ := gridEquiv N q
  let a₀ : ℕ := p₀.1.1
  let b₀ : ℕ := p₀.2.1
  let sgn : ℤ := if (a₀ < N / 2) = (b₀ < N / 2) then 16 else -16
  let sOf : ℕ → ℤ := fun v ↦ sgn * (v : ℤ)
  let xMid : ℝ := ((a₀ : ℝ) + 1 / 2) / N
  let yMid : ℝ := ((b₀ : ℝ) + 1 / 2) / N
  let uOf : ℕ → ℤ := fun v ↦ Int.floor (N * (xMid - (sOf v : ℝ) / N * yMid) + 1 / 2)
  let TOf : ℕ → Finset (Fin (N ^ 2)) := fun v ↦
    tubeOfSegment N
      (WithLp.toLp 2 ![(uOf v : ℝ) / N, 0])
      (WithLp.toLp 2 ![((uOf v + sOf v : ℤ) : ℝ) / N, 1])
  have hxMid_mem : 0 ≤ xMid ∧ xMid ≤ 1 := by
    have ha : (a₀ : ℝ) + 1 ≤ N := by exact_mod_cast p₀.1.isLt
    constructor <;> [positivity; exact (div_le_one hNpos).mpr (by linarith)]
  have hyMid_mem : 0 ≤ yMid ∧ yMid ≤ 1 := by
    have hb : (b₀ : ℝ) + 1 ≤ N := by exact_mod_cast p₀.2.isLt
    constructor <;> [positivity; exact (div_le_one hNpos).mpr (by linarith)]
  have hs_bound : ∀ v ∈ Finset.range (N / 32),
      |(sOf v : ℝ)| ≤ (N : ℝ) / 2 - 16 ∧ -(N : ℤ) ≤ sOf v ∧ sOf v ≤ (N : ℤ) := by
    intro v hv
    have hv_lt : v < N / 32 := Finset.mem_range.mp hv
    have hv16 : 16 * (v + 1) ≤ N / 2 := by omega
    have hv_real : 16 * (v : ℝ) ≤ (N : ℝ) / 2 - 16 := by
      have h1 : (16 * v + 16 : ℕ) ≤ N / 2 := by omega
      have h2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        rw [le_div_iff₀ two_pos]
        exact_mod_cast Nat.div_mul_le_self N 2
      have h3 : ((16 * v + 16 : ℕ) : ℝ) ≤ (N : ℝ) / 2 :=
        (by exact_mod_cast h1 : ((16 * v + 16 : ℕ) : ℝ) ≤ (N / 2 : ℕ)).trans h2
      push_cast at h3; linarith
    have hsabs : |(sOf v : ℝ)| = 16 * (v : ℝ) := by
      dsimp only [sOf, sgn]
      split_ifs
      · push_cast; rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (Nat.cast_nonneg v)]
      · push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num),
          abs_of_nonneg (Nat.cast_nonneg v)]
    have hsint : |sOf v| ≤ (N : ℤ) := by
      rw [abs_le]
      dsimp only [sOf, sgn]
      split_ifs <;> constructor <;> omega
    exact ⟨hsabs.le.trans hv_real, (abs_le.mp hsint).1, (abs_le.mp hsint).2⟩
  have hu_mem : ∀ v ∈ Finset.range (N / 32), uOf v ∈ Finset.Icc (-2 * (N : ℤ)) (2 * N) := by
    intro v hv
    have hs1 := (hs_bound v hv).1
    have hN2 : |(sOf v : ℝ)| ≤ (N : ℝ) / 2 := by linarith
    have hmul : |(sOf v : ℝ) / N * yMid| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_of_pos hNpos, abs_of_nonneg hyMid_mem.1]
      calc (|(sOf v : ℝ)| / N) * yMid ≤ ((N / 2) / N) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hN2 hNpos.le) hyMid_mem.2 hyMid_mem.1
              (by positivity)
        _ = 1 / 2 := by field_simp
    have harg_u : N * (xMid - (sOf v : ℝ) / N * yMid) + 1 / 2 ≤ 3 / 2 * N + 1 / 2 := by
      have := (abs_le.mp hmul).1; nlinarith [hxMid_mem.2]
    have harg_l : -(1 / 2 : ℝ) * N - 1 / 2 ≤ N * (xMid - (sOf v : ℝ) / N * yMid) + 1 / 2 := by
      have := (abs_le.mp hmul).2; nlinarith [hxMid_mem.1]
    have hu_le : (uOf v : ℝ) ≤ (2 * (N : ℤ) : ℤ) := by
      have := Int.floor_le (N * (xMid - (sOf v : ℝ) / N * yMid) + 1 / 2)
      push_cast; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
    have hu_ge : (-2 * (N : ℤ) : ℤ) ≤ uOf v := by
      have := Int.lt_floor_add_one (N * (xMid - (sOf v : ℝ) / N * yMid) + 1 / 2)
      have hreal : (-2 * (N : ℤ) : ℝ) - 1 < (uOf v : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
      have hint : -2 * (N : ℤ) - 1 < uOf v := by exact_mod_cast hreal
      omega
    exact Finset.mem_Icc.mpr ⟨hu_ge, by exact_mod_cast hu_le⟩
  have hTOf_mem :
      ∀ v ∈ Finset.range (N / 32), TOf v ∈ (uniformSteepTubeFamily N).filter (q ∈ ·) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(uOf v, sOf v), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hu_mem v hv
      · exact Finset.mem_Icc.mpr ⟨(hs_bound v hv).2.1, (hs_bound v hv).2.2⟩
    · rw [mem_tubeOfSegment]
      let xpt : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(uOf v : ℝ) / N + (sOf v : ℝ) / N * yMid, yMid]
      refine ⟨xpt, ?_, ?_⟩
      · rw [gridSquareIdx_apply, mem_gridSquare]
        have hdiff := floor_xMid_diff_le hN1 xMid yMid (sOf v)
        change (a₀ : ℝ) / N ≤ xpt 0 ∧ xpt 0 ≤ ((a₀ : ℝ) + 1) / N ∧
          (b₀ : ℝ) / N ≤ xpt 1 ∧ xpt 1 ≤ ((b₀ : ℝ) + 1) / N
        have hx0_eq : xpt 0 = (uOf v : ℝ) / N + (sOf v : ℝ) / N * yMid := rfl
        have hx1_eq : xpt 1 = yMid := rfl
        rw [hx0_eq, hx1_eq]
        have h1 : (a₀ : ℝ) / N = xMid - 1 / (2 * N) := by dsimp only [xMid]; field_simp; ring
        have h2 : ((a₀ : ℝ) + 1) / N = xMid + 1 / (2 * N) := by dsimp only [xMid]; field_simp; ring
        have h3 : (b₀ : ℝ) / N = yMid - 1 / (2 * N) := by dsimp only [yMid]; field_simp; ring
        have h4 : ((b₀ : ℝ) + 1) / N = yMid + 1 / (2 * N) := by dsimp only [yMid]; field_simp; ring
        have hsub_le := abs_le.mp hdiff
        refine ⟨by linarith, by linarith, by linarith [show 0 ≤ 1 / (2 * N) by positivity],
          by linarith [show 0 ≤ 1 / (2 * N) by positivity]⟩
      · rw [segment_eq_image]
        refine ⟨yMid, ⟨hyMid_mem.1, hyMid_mem.2⟩, ?_⟩
        ext k
        fin_cases k
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, xpt]
          push_cast; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, xpt]
          ring
  let jFar : Fin N := if h : b₀ < N / 2 then ⟨N - 1, by omega⟩ else ⟨0, hN1⟩
  let yFar : ℝ := ((jFar : ℝ) + 1 / 2) / N
  have hyFar_mem : 0 ≤ yFar ∧ yFar ≤ 1 := by
    have hj : (jFar : ℝ) + 1 ≤ N := by exact_mod_cast jFar.isLt
    constructor <;> [positivity; exact (div_le_one hNpos).mpr (by linarith)]
  have hdy_ge : 7 / 16 ≤ |yFar - yMid| := by
    dsimp only [yFar, yMid, jFar]
    split_ifs with hb
    · have hb1 : (b₀ : ℝ) + 1 ≤ (N : ℝ) / 2 := by
        have h1 : (b₀ + 1) * 2 ≤ N := by omega
        rw [le_div_iff₀ two_pos]; exact_mod_cast h1
      have hnum : (7 : ℝ) / 16 * N ≤ (N - 1 : ℕ) - (b₀ : ℝ) := by
        have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
        rw [hN_cast]
        have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hsub_eq : (((N - 1 : ℕ) : ℝ) + 1 / 2) / N - ((b₀ : ℝ) + 1 / 2) / N =
          (((N - 1 : ℕ) : ℝ) - (b₀ : ℝ)) / N := by ring
      rw [hsub_eq, abs_of_nonneg (div_nonneg (by linarith) hNpos.le), le_div_iff₀ hNpos]
      exact hnum
    · have hb2 : (N : ℝ) / 2 - 1 / 2 ≤ (b₀ : ℝ) := by
        have h1 : N ≤ 2 * b₀ + 1 := by omega
        have h2 : (N : ℝ) ≤ 2 * (b₀ : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hnum : (7 : ℝ) / 16 * N ≤ (b₀ : ℝ) := by
        have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hsub_eq : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
      have hdiff_eq : (1 / 2 : ℝ) / N - ((b₀ : ℝ) + 1 / 2) / N = -(b₀ : ℝ) / N := by ring
      simp only [Nat.cast_zero, zero_add]
      rw [hdiff_eq, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hNpos,
        le_div_iff₀ hNpos]
      exact hnum
  have hTOf_inj : ((Finset.range (N / 32)) : Set ℕ).InjOn TOf := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    wlog hlt : v₁ < v₂ generalizing v₁ v₂
    · exact this hv₂ hv₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let xFar : ℕ → ℝ := fun v ↦ (uOf v : ℝ) / N + (sOf v : ℝ) / N * yFar
    have hxFar_mem : ∀ v ∈ Finset.range (N / 32), 0 ≤ xFar v ∧ xFar v ≤ 1 := by
      intro v hv
      have hdiff_mid := floor_xMid_diff_le hN1 xMid yMid (sOf v)
      have hxFar_id : xFar v = ((uOf v : ℝ) / N + (sOf v : ℝ) / N * yMid) +
          (sOf v : ℝ) / N * (yFar - yMid) := by dsimp only [xFar]; ring
      have hshift_bound : |(sOf v : ℝ) / N * (yFar - yMid)| ≤ 1 / 2 - 16 / (N : ℝ) := by
        have hs1 := (hs_bound v hv).1
        have hdy1 : |yFar - yMid| ≤ 1 := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hyFar_mem.1, hyFar_mem.2, hyMid_mem.1,
            hyMid_mem.2]
        have hN32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
        have hN2_16 : 0 ≤ (N : ℝ) / 2 - 16 := by linarith
        rw [abs_mul, abs_div, abs_of_pos hNpos]
        calc (|(sOf v : ℝ)| / N) * |yFar - yMid|
            ≤ (((N : ℝ) / 2 - 16) / N) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hs1 hNpos.le) hdy1 (abs_nonneg _)
                (div_nonneg hN2_16 hNpos.le)
          _ = 1 / 2 - 16 / (N : ℝ) := by field_simp
      have hmid_l := (abs_sub_le_iff.mp hdiff_mid).2
      have hmid_u := (abs_sub_le_iff.mp hdiff_mid).1
      have hshift_nonneg : ∀ ha : a₀ < N / 2, 0 ≤ (sOf v : ℝ) / N * (yFar - yMid) := by
        intro ha
        by_cases hb : b₀ < N / 2
        · have hsgn : sgn = 16 := by dsimp only [sgn]; simp [ha, hb]
          have hj : (jFar : ℝ) = (N : ℝ) - 1 := by
            dsimp only [jFar]; simp only [hb, ↓reduceDIte]
            rw [Nat.cast_sub hN1, Nat.cast_one]
          have hb_le : (b₀ : ℝ) ≤ (N : ℝ) - 1 := by
            have : b₀ + 1 ≤ N := p₀.2.isLt; exact_mod_cast (by omega : b₀ ≤ N - 1)
          have h1 : 0 ≤ (sOf v : ℝ) / N := by
            dsimp only [sOf]; rw [hsgn]; push_cast; positivity
          have h2 : 0 ≤ yFar - yMid := by
            dsimp only [yFar, yMid]; rw [hj, ← sub_div]
            exact div_nonneg (by linarith) hNpos.le
          exact mul_nonneg h1 h2
        · have hsgn : sgn = -16 := by dsimp only [sgn]; simp [ha, hb]
          have hj : (jFar : ℝ) = 0 := by dsimp only [jFar]; simp [hb]
          have h1 : (sOf v : ℝ) / N ≤ 0 := by
            dsimp only [sOf]; rw [hsgn]; push_cast
            rw [neg_mul, neg_div, neg_nonpos]; positivity
          have h2 : yFar - yMid ≤ 0 := by
            dsimp only [yFar, yMid]; rw [hj, ← sub_div]
            exact div_nonpos_of_nonpos_of_nonneg
              (by linarith [Nat.cast_nonneg (α := ℝ) b₀]) hNpos.le
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      have hshift_nonpos : ∀ ha : ¬ (a₀ < N / 2), (sOf v : ℝ) / N * (yFar - yMid) ≤ 0 := by
        intro ha
        by_cases hb : b₀ < N / 2
        · have hsgn : sgn = -16 := by dsimp only [sgn]; simp [ha, hb]
          have hj : (jFar : ℝ) = (N : ℝ) - 1 := by
            dsimp only [jFar]; simp only [hb, ↓reduceDIte]
            rw [Nat.cast_sub hN1, Nat.cast_one]
          have hb_le : (b₀ : ℝ) ≤ (N : ℝ) - 1 := by
            have : b₀ + 1 ≤ N := p₀.2.isLt; exact_mod_cast (by omega : b₀ ≤ N - 1)
          have h1 : (sOf v : ℝ) / N ≤ 0 := by
            dsimp only [sOf]; rw [hsgn]; push_cast
            rw [neg_mul, neg_div, neg_nonpos]; positivity
          have h2 : 0 ≤ yFar - yMid := by
            dsimp only [yFar, yMid]; rw [hj, ← sub_div]
            exact div_nonneg (by linarith) hNpos.le
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
        · have hsgn : sgn = 16 := by dsimp only [sgn]; simp [ha, hb]
          have hj : (jFar : ℝ) = 0 := by dsimp only [jFar]; simp [hb]
          have h1 : 0 ≤ (sOf v : ℝ) / N := by
            dsimp only [sOf]; rw [hsgn]; push_cast; positivity
          have h2 : yFar - yMid ≤ 0 := by
            dsimp only [yFar, yMid]; rw [hj, ← sub_div]
            exact div_nonpos_of_nonpos_of_nonneg
              (by linarith [Nat.cast_nonneg (α := ℝ) b₀]) hNpos.le
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      have hsb := abs_le.mp hshift_bound
      have h16_nn : 0 ≤ 16 / (N : ℝ) := by positivity
      have h16 : 1 / (2 * (N : ℝ)) ≤ 16 / (N : ℝ) := by
        rw [show 1 / (2 * (N : ℝ)) = (1 / 2) / N by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
      by_cases ha : a₀ < N / 2
      · have hxMid_u : xMid ≤ 1 / 2 - 1 / (2 * N) := by
          have : 2 * (a₀ + 1) ≤ N := by omega
          have : 2 * ((a₀ : ℝ) + 1) ≤ N := by exact_mod_cast this
          dsimp only [xMid]; rw [le_sub_iff_add_le]; field_simp; linarith
        have hxMid_l : 1 / (2 * N) ≤ xMid := by
          dsimp only [xMid]; rw [show 1 / (2 * (N : ℝ)) = (1 / 2) / N by ring]
          exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) a₀]) hNpos.le
        have hsn := hshift_nonneg ha
        constructor <;> [rw [hxFar_id]; rw [hxFar_id]] <;> linarith
      · have hxMid_l : 1 / 2 ≤ xMid := by
          have : N ≤ 2 * a₀ + 1 := by omega
          have : (N : ℝ) ≤ 2 * (a₀ : ℝ) + 1 := by exact_mod_cast this
          dsimp only [xMid]; rw [le_div_iff₀ hNpos]; linarith
        have hxMid_u : xMid ≤ 1 - 1 / (2 * N) := by
          have : a₀ + 1 ≤ N := p₀.1.isLt
          have : (a₀ : ℝ) + 1 ≤ N := by exact_mod_cast this
          dsimp only [xMid]; rw [le_sub_iff_add_le]; field_simp; linarith
        have hsn := hshift_nonpos ha
        constructor <;> [rw [hxFar_id]; rw [hxFar_id]] <;> linarith
    have hfar_in : ∀ v ∈ Finset.range (N / 32),
        ∃ qf ∈ TOf v ∩ rowSquares N jFar,
          ((gridEquiv N qf).1 : ℝ) / N ≤ xFar v ∧
          xFar v ≤ (((gridEquiv N qf).1 : ℝ) + 1) / N := by
      intro v hv
      have hxf := hxFar_mem v hv
      let i : ℕ := min (N - 1) (Nat.floor (N * xFar v))
      have hi_lt : i < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN1 zero_lt_one)
      let iFin : Fin N := ⟨i, hi_lt⟩
      let qf : Fin (N ^ 2) := (gridEquiv N).symm (iFin, jFar)
      have hix_l : (i : ℝ) / N ≤ xFar v := by
        rcases le_total (N * xFar v) (N - 1 : ℕ) with hle | hge
        · have hfl : (Nat.floor (N * xFar v) : ℝ) ≤ N * xFar v :=
            Nat.floor_le (mul_nonneg hNpos.le hxf.1)
          have hmin : (i : ℝ) ≤ Nat.floor (N * xFar v) := by exact_mod_cast min_le_right _ _
          exact (div_le_iff₀ hNpos).mpr (by linarith)
        · have hmin : (i : ℝ) ≤ N - 1 := by exact_mod_cast min_le_left _ _
          have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
          rw [hN_cast] at hge
          exact (div_le_iff₀ hNpos).mpr (by linarith)
      have hix_u : xFar v ≤ ((i : ℝ) + 1) / N := by
        rcases lt_or_ge (Nat.floor (N * xFar v)) (N - 1) with hlt' | hge'
        · have hmin : i = Nat.floor (N * xFar v) := min_eq_right hlt'.le
          have hfl := Nat.lt_floor_add_one (N * xFar v)
          rw [hmin]
          exact (le_div_iff₀ hNpos).mpr (by linarith)
        · have hmin : i = N - 1 := min_eq_left hge'
          have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
          rw [hmin, hN_cast]
          have hxfN : xFar v * N ≤ N := by nlinarith [hxf.2]
          exact (le_div_iff₀ hNpos).mpr (by linarith)
      refine ⟨qf, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [mem_tubeOfSegment]
        let xpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xFar v, yFar]
        refine ⟨xpt, ?_, ?_⟩
        · rw [gridSquareIdx_symm, mem_gridSquare]
          have hjl : (jFar : ℝ) / N ≤ yFar := by
            dsimp only [yFar]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          have hju : yFar ≤ ((jFar : ℝ) + 1) / N := by
            dsimp only [yFar]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          exact ⟨hix_l, hix_u, hjl, hju⟩
        · rw [segment_eq_image]
          refine ⟨yFar, hyFar_mem, ?_⟩
          ext k
          fin_cases k
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
              Matrix.cons_val_zero, xpt, xFar]
            push_cast; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, xpt]
            ring
      · exact Finset.mem_image.mpr ⟨iFin, Finset.mem_univ _, rfl⟩
      · simpa [qf, iFin] using hix_l
      · simpa [qf, iFin] using hix_u
    obtain ⟨q₁, hq₁, hq₁l, hq₁u⟩ := hfar_in v₁ hv₁
    obtain ⟨q₂, hq₂, hq₂l, hq₂u⟩ := hfar_in v₂ hv₂
    have hq₂' : q₂ ∈ TOf v₁ ∩ rowSquares N jFar := heq ▸ hq₂
    have hd_x : |xFar v₂ - xFar v₁| ≤ 3 / (N : ℝ) := by
      have hi12 : |(gridEquiv N q₁).1.1 - ((gridEquiv N q₂).1.1 : ℤ)| ≤ 2 :=
        col_sub_le_two_of_mem_row hN1
          (abs_le.mpr ⟨(hs_bound v₁ hv₁).2.1, (hs_bound v₁ hv₁).2.2⟩) hq₁ hq₂'
      have h1 : |((gridEquiv N q₁).1 : ℝ) - ((gridEquiv N q₂).1 : ℝ)| ≤ 2 := by
        exact_mod_cast hi12
      rw [abs_sub_le_iff]
      have hdiv_le :
          |((gridEquiv N q₁).1 : ℝ) / N - ((gridEquiv N q₂).1 : ℝ) / N| ≤ 2 / (N : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right h1 hNpos.le
      have hdiv1 := (abs_sub_le_iff.mp hdiv_le).1
      have hdiv2 := (abs_sub_le_iff.mp hdiv_le).2
      have hq1u' : xFar v₁ ≤ ((gridEquiv N q₁).1 : ℝ) / N + 1 / N := by
        simpa only [add_div] using hq₁u
      have hq2u' : xFar v₂ ≤ ((gridEquiv N q₂).1 : ℝ) / N + 1 / N := by
        simpa only [add_div] using hq₂u
      have h3N : (2 : ℝ) / N + 1 / N = 3 / N := by ring
      constructor <;> linarith
    have hd_lb : 6 / (N : ℝ) ≤ |xFar v₂ - xFar v₁| := by
      have hdiff_mid1 := floor_xMid_diff_le hN1 xMid yMid (sOf v₁)
      have hdiff_mid2 := floor_xMid_diff_le hN1 xMid yMid (sOf v₂)
      have hid : xFar v₂ - xFar v₁ =
          (((uOf v₂ : ℝ) / N + (sOf v₂ : ℝ) / N * yMid - xMid) -
            ((uOf v₁ : ℝ) / N + (sOf v₁ : ℝ) / N * yMid - xMid)) +
          ((sOf v₂ : ℝ) - (sOf v₁ : ℝ)) / N * (yFar - yMid) := by
        dsimp only [xFar]; ring
      have herr_le : |((uOf v₂ : ℝ) / N + (sOf v₂ : ℝ) / N * yMid - xMid) -
          ((uOf v₁ : ℝ) / N + (sOf v₁ : ℝ) / N * yMid - xMid)| ≤ 1 / (N : ℝ) := by
        calc _ ≤ |(uOf v₂ : ℝ) / N + (sOf v₂ : ℝ) / N * yMid - xMid| +
              |(uOf v₁ : ℝ) / N + (sOf v₁ : ℝ) / N * yMid - xMid| := abs_sub _ _
          _ ≤ 1 / (2 * N) + 1 / (2 * N) := add_le_add hdiff_mid2 hdiff_mid1
          _ = 1 / (N : ℝ) := by field_simp; norm_num
      have hslope_diff : |(sOf v₂ : ℝ) - (sOf v₁ : ℝ)| ≥ 16 := by
        have hdv : (1 : ℝ) ≤ (v₂ : ℝ) - (v₁ : ℝ) := by
          have : (v₁ : ℝ) + 1 ≤ v₂ := by exact_mod_cast hlt
          linarith
        dsimp only [sOf, sgn]
        by_cases hsgn : (a₀ < N / 2) = (b₀ < N / 2)
        · simp only [hsgn, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
          linarith
        · simp only [hsgn, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
            Int.cast_natCast]
          rw [show (-16 : ℝ) * v₂ - -16 * v₁ = -(16 * ((v₂ : ℝ) - v₁)) by ring, abs_neg,
            abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
          linarith
      have hterm2 : 7 / (N : ℝ) ≤ |((sOf v₂ : ℝ) - (sOf v₁ : ℝ)) / N * (yFar - yMid)| := by
        rw [abs_mul, abs_div, abs_of_pos hNpos]
        calc 7 / (N : ℝ) = (16 / N) * (7 / 16) := by ring
          _ ≤ (|(sOf v₂ : ℝ) - (sOf v₁ : ℝ)| / N) * |yFar - yMid| :=
            mul_le_mul (div_le_div_of_nonneg_right hslope_diff hNpos.le) hdy_ge (by norm_num)
              (by positivity)
      have hrev := abs_sub_abs_le_abs_sub
        (((sOf v₂ : ℝ) - (sOf v₁ : ℝ)) / N * (yFar - yMid))
        (-(((uOf v₂ : ℝ) / N + (sOf v₂ : ℝ) / N * yMid - xMid) -
          ((uOf v₁ : ℝ) / N + (sOf v₁ : ℝ) / N * yMid - xMid)))
      have hid2 : xFar v₂ - xFar v₁ =
          ((sOf v₂ : ℝ) - (sOf v₁ : ℝ)) / N * (yFar - yMid) -
          (-(((uOf v₂ : ℝ) / N + (sOf v₂ : ℝ) / N * yMid - xMid) -
            ((uOf v₁ : ℝ) / N + (sOf v₁ : ℝ) / N * yMid - xMid))) := by
        rw [hid]; ring
      rw [← hid2, abs_neg] at hrev
      have h6N : (7 : ℝ) / N - 1 / N = 6 / N := by ring
      linarith
    have := (div_le_div_iff_of_pos_right hNpos).mp (hd_lb.trans hd_x)
    linarith
  have hcard_range : N / 32 ≤ ((Finset.range (N / 32)).image TOf).card := by
    rw [Finset.card_image_of_injOn hTOf_inj, Finset.card_range]
  refine hcard_range.trans (Finset.card_le_card ?_)
  intro T hT
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
  exact hTOf_mem v hv

/-- Degree uniformity for `uniformSteepTubeFamily N`: for `32 ≤ N`, every grid square belongs
to within a constant factor of `|uniformSteepTubeFamily N| / N` sets of the family. -/
theorem uniformSteepTubeFamily_degree_bounds (N : ℕ) (hN : 32 ≤ N) (q : Fin (N ^ 2)) :
    ((uniformSteepTubeFamily N).card : ℝ) / (960 * N) ≤
      (((uniformSteepTubeFamily N).filter (q ∈ ·)).card : ℝ) ∧
    (((uniformSteepTubeFamily N).filter (q ∈ ·)).card : ℝ) ≤
      2304 * ((uniformSteepTubeFamily N).card : ℝ) / N := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hdeg_le : (((uniformSteepTubeFamily N).filter (q ∈ ·)).card : ℝ) ≤ 9 * N := by
    exact_mod_cast card_uniformSteepTubeFamily_filter_le N hN1 q
  have hdeg_ge : (N : ℝ) / 64 ≤ (((uniformSteepTubeFamily N).filter (q ∈ ·)).card : ℝ) := by
    have h1 : N ≤ (N / 32) * 64 := by omega
    have h2 : (N : ℝ) / 64 ≤ (N / 32 : ℕ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast h1
    exact h2.trans (by exact_mod_cast card_uniformSteepTubeFamily_filter_ge N hN q)
  have hcard_le : ((uniformSteepTubeFamily N).card : ℝ) ≤ 15 * N ^ 2 := by
    exact_mod_cast card_uniformSteepTubeFamily_le N hN1
  have hcard_ge : (N : ℝ) ^ 2 / 256 ≤ ((uniformSteepTubeFamily N).card : ℝ) := by
    have hsum_eq :
        ∑ q' : Fin (N ^ 2), ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card =
          ∑ T ∈ uniformSteepTubeFamily N, T.card := by
      have hterm : ∀ q' : Fin (N ^ 2),
          ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card =
            ∑ T ∈ uniformSteepTubeFamily N, if q' ∈ T then 1 else 0 :=
        fun q' ↦ Finset.card_filter _ _
      rw [Finset.sum_congr rfl fun q' _ ↦ hterm q', Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hT_le : ∀ T ∈ uniformSteepTubeFamily N, T.card ≤ 4 * N := by
      intro T hT
      obtain ⟨_, _, _, rfl⟩ :=
        mem_steepTubeFamily.mp (uniformSteepTubeFamily_subset_steepTubeFamily N hT)
      exact card_tubeOfSegment_le N hN1 _ _
    have hsum_ub : (∑ q' : Fin (N ^ 2), ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card : ℝ) ≤
        ((uniformSteepTubeFamily N).card : ℝ) * (4 * N) := by
      have hnat : ∑ q' : Fin (N ^ 2), ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card ≤
          (uniformSteepTubeFamily N).card * (4 * N) := by
        rw [hsum_eq]
        calc ∑ T ∈ uniformSteepTubeFamily N, T.card
            ≤ ∑ _T ∈ uniformSteepTubeFamily N, 4 * N := Finset.sum_le_sum hT_le
          _ = (uniformSteepTubeFamily N).card * (4 * N) := by simp
      exact_mod_cast hnat
    have hsum_lb : (N : ℝ) ^ 2 * ((N : ℝ) / 64) ≤
        (∑ q' : Fin (N ^ 2), ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card : ℝ) := by
      have hnat : N ^ 2 * (N / 32) ≤
          ∑ q' : Fin (N ^ 2), ((uniformSteepTubeFamily N).filter (q' ∈ ·)).card := by
        calc N ^ 2 * (N / 32)
            = ∑ _q' : Fin (N ^ 2), (N / 32) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun q' _ ↦ card_uniformSteepTubeFamily_filter_ge N hN q'
      have h1 : N ≤ 64 * (N / 32) := by omega
      have h2 : (N : ℝ) ^ 2 * ((N : ℝ) / 64) ≤ ((N ^ 2 * (N / 32) : ℕ) : ℝ) := by
        push_cast; rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
        have : (N ^ 2 * N : ℕ) ≤ (N ^ 2 * (N / 32)) * 64 := by
          calc N ^ 2 * N ≤ N ^ 2 * (64 * (N / 32)) := Nat.mul_le_mul_left _ h1
            _ = (N ^ 2 * (N / 32)) * 64 := by ring
        exact_mod_cast this
      exact h2.trans (by exact_mod_cast hnat)
    have h4N : (0 : ℝ) < 4 * N := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
    nlinarith
  constructor
  · calc ((uniformSteepTubeFamily N).card : ℝ) / (960 * N)
        ≤ (15 * N ^ 2) / (960 * N) := div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = (N : ℝ) / 64 := by field_simp; ring
      _ ≤ _ := hdeg_ge
  · calc (((uniformSteepTubeFamily N).filter (q ∈ ·)).card : ℝ) ≤ 9 * N := hdeg_le
      _ = 2304 * ((N : ℝ) ^ 2 / 256) / N := by field_simp; ring
      _ ≤ 2304 * ((uniformSteepTubeFamily N).card : ℝ) / N := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_ge (by norm_num))
            hNpos.le

/-- The open boundedness question asking whether `tubeOccupancyConstant N` is uniformly
bounded as `N` grows. -/
def Question14 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → tubeOccupancyConstant N ≤ C

/-- Definitional characterization of `Question14`. -/
theorem question14_def :
    Question14 ↔ ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → tubeOccupancyConstant N ≤ C :=
  Iff.rfl

end Papers.arxiv_2403_10678
