module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort

/-!
# Interval Partitions and Mesh Size

This module formalizes finite partitions `a = x_0 < ... < x_n = b` of closed real intervals
`[a, b] ⊆ ℝ`, open and closed partition cells, finite node sets, constructors (`ofFinset`,
`trivial`, `uniform`), and mesh size for David Cruz-Uribe, OFS and Jacob Glidewell, *The
Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.IntervalPartition`: strictly increasing finite partitions of `[a, b]`
  with `0 < n`, `openCell`, `closedCell`, `pointSet`, `ofFinset`, `trivial`, `uniform`, and `mesh`.

## Source correspondence

* Section 2, Definition 2.1: `IntervalPartition`, `openCell`, `mesh`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

/-- A partition `a = x_0 < x_1 < ... < x_n = b` of a closed interval `[a, b]` into `n > 0`
subintervals. -/
@[ext]
structure IntervalPartition (a b : ℝ) where
  /-- Number of subintervals (`0 < n`). -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  hn : 0 < n
  /-- Strictly increasing partition nodes `a = x_0 < x_1 < ... < x_n = b`. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the node sequence. -/
  strictMono : StrictMono pts
  /-- Left endpoint `pts 0 = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint `pts (Fin.last n) = b`. -/
  pts_last : pts (Fin.last n) = b

namespace IntervalPartition

attribute [simp, grind =] pts_zero pts_last

section Basic

variable {a b : ℝ}

/-- Any partitioned interval `[a, b]` has `a < b`. -/
theorem lt_endpoints (P : IntervalPartition a b) : a < b := by
  simpa using P.strictMono (show (0 : Fin (P.n + 1)) < Fin.last P.n from P.hn)

/-- Every partition node lies in `[a, b]`. -/
theorem pts_mem_Icc (P : IntervalPartition a b) (i : Fin (P.n + 1)) : P.pts i ∈ Set.Icc a b :=
  ⟨by simpa using P.strictMono.monotone (Fin.zero_le i),
    by simpa using P.strictMono.monotone (Fin.le_last i)⟩

/-- Adjacent partition nodes satisfy `pts i.castSucc < pts i.succ`. -/
theorem pts_castSucc_lt_succ (P : IntervalPartition a b) (i : Fin P.n) :
    P.pts i.castSucc < P.pts i.succ :=
  P.strictMono Fin.castSucc_lt_succ

/-- The `i`-th open subinterval `(x_i, x_{i+1})` of `P`. -/
def openCell (P : IntervalPartition a b) (i : Fin P.n) : Set ℝ :=
  Set.Ioo (P.pts i.castSucc) (P.pts i.succ)
theorem openCell_def (P : IntervalPartition a b) (i : Fin P.n) :
    P.openCell i = Set.Ioo (P.pts i.castSucc) (P.pts i.succ) := rfl
@[simp, grind =] theorem mem_openCell {P : IntervalPartition a b} {i : Fin P.n} {x : ℝ} :
    x ∈ P.openCell i ↔ P.pts i.castSucc < x ∧ x < P.pts i.succ := Iff.rfl
/-- Every open partition cell is nonempty. -/
theorem openCell_nonempty (P : IntervalPartition a b) (i : Fin P.n) : (P.openCell i).Nonempty :=
  Set.nonempty_Ioo.mpr (P.pts_castSucc_lt_succ i)

/-- Every open partition cell is contained in `(a, b)`. -/
theorem openCell_subset_Ioo (P : IntervalPartition a b) (i : Fin P.n) :
    P.openCell i ⊆ Set.Ioo a b := fun _ hx ↦
  ⟨(P.pts_mem_Icc i.castSucc).1.trans_lt hx.1, hx.2.trans_le (P.pts_mem_Icc i.succ).2⟩

/-- Distinct open partition cells are pairwise disjoint. -/
theorem pairwiseDisjoint_openCell (P : IntervalPartition a b) :
    (Set.univ : Set (Fin P.n)).PairwiseDisjoint P.openCell := by
  intro i _ j _ hij; change Disjoint (P.openCell i) (P.openCell j); rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases hij.lt_or_gt with hlt | hgt
  · linarith [hxi.2, hxj.1, P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hxj.2, hxi.1, P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Partition nodes never belong to any open partition cell. -/
theorem pts_notMem_openCell (P : IntervalPartition a b) (i : Fin (P.n + 1)) (j : Fin P.n) :
    P.pts i ∉ P.openCell j := by
  rintro ⟨h1, h2⟩
  have hi1 : j.castSucc < i := P.strictMono.lt_iff_lt.mp h1
  have hi2 : i < j.succ := P.strictMono.lt_iff_lt.mp h2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi1 hi2; omega

/-- The `i`-th closed subinterval `[x_i, x_{i+1}]` of `P`. -/
def closedCell (P : IntervalPartition a b) (i : Fin P.n) : Set ℝ :=
  Set.Icc (P.pts i.castSucc) (P.pts i.succ)
theorem closedCell_def (P : IntervalPartition a b) (i : Fin P.n) :
    P.closedCell i = Set.Icc (P.pts i.castSucc) (P.pts i.succ) := rfl
@[simp, grind =] theorem mem_closedCell {P : IntervalPartition a b} {i : Fin P.n} {x : ℝ} :
    x ∈ P.closedCell i ↔ P.pts i.castSucc ≤ x ∧ x ≤ P.pts i.succ := Iff.rfl

/-- Every closed partition cell is nonempty. -/
theorem closedCell_nonempty (P : IntervalPartition a b) (i : Fin P.n) :
    (P.closedCell i).Nonempty := Set.nonempty_Icc.mpr (P.pts_castSucc_lt_succ i).le

/-- Every closed partition cell is contained in `[a, b]`. -/
theorem closedCell_subset_Icc (P : IntervalPartition a b) (i : Fin P.n) :
    P.closedCell i ⊆ Set.Icc a b := fun _ hx ↦
  ⟨(P.pts_mem_Icc i.castSucc).1.trans hx.1, hx.2.trans (P.pts_mem_Icc i.succ).2⟩

/-- Each open partition cell is contained in the corresponding closed partition cell. -/
theorem openCell_subset_closedCell (P : IntervalPartition a b) (i : Fin P.n) :
    P.openCell i ⊆ P.closedCell i := Set.Ioo_subset_Icc_self

/-- The finite set of partition nodes `{x_0, ..., x_n}` of `P`. -/
def pointSet (P : IntervalPartition a b) : Finset ℝ := Finset.univ.image P.pts
theorem pointSet_def (P : IntervalPartition a b) : P.pointSet = Finset.univ.image P.pts := rfl
@[simp, grind =] theorem mem_pointSet {P : IntervalPartition a b} {x : ℝ} :
    x ∈ P.pointSet ↔ ∃ i : Fin (P.n + 1), P.pts i = x := by simp [pointSet]
theorem pts_mem_pointSet (P : IntervalPartition a b) (i : Fin (P.n + 1)) :
    P.pts i ∈ P.pointSet := mem_pointSet.mpr ⟨i, rfl⟩

/-- The left endpoint `a` belongs to `P.pointSet`. -/
theorem left_mem_pointSet (P : IntervalPartition a b) : a ∈ P.pointSet :=
  mem_pointSet.mpr ⟨0, P.pts_zero⟩

/-- The right endpoint `b` belongs to `P.pointSet`. -/
theorem right_mem_pointSet (P : IntervalPartition a b) : b ∈ P.pointSet :=
  mem_pointSet.mpr ⟨Fin.last P.n, P.pts_last⟩

/-- The cardinality of `P.pointSet` is `P.n + 1`. -/
theorem card_pointSet (P : IntervalPartition a b) : P.pointSet.card = P.n + 1 := by
  rw [pointSet, Finset.card_image_of_injective _ P.strictMono.injective, Finset.card_fin]

/-- Every element of `P.pointSet` belongs to `[a, b]`. -/
theorem pointSet_subset_Icc (P : IntervalPartition a b) : (P.pointSet : Set ℝ) ⊆ Set.Icc a b := by
  rintro x hx; rcases mem_pointSet.mp hx with ⟨i, rfl⟩; exact P.pts_mem_Icc i

/-- No point of `P.pointSet` lies in any open cell of `P`. -/
theorem notMem_openCell_of_mem_pointSet {P : IntervalPartition a b} {x : ℝ}
    (hx : x ∈ P.pointSet) (j : Fin P.n) : x ∉ P.openCell j := by
  rcases mem_pointSet.mp hx with ⟨i, rfl⟩; exact P.pts_notMem_openCell i j

/-- Two partitions of `[a, b]` with the same `pointSet` are equal. -/
theorem eq_of_pointSet_eq {P Q : IntervalPartition a b} (h : P.pointSet = Q.pointSet) : P = Q := by
  have hn : P.n = Q.n := Nat.add_right_cancel (by rw [← P.card_pointSet, h, Q.card_pointSet])
  cases P with
  | mk nP hnP ptsP monoP zP lP =>
    cases Q with
    | mk nQ hnQ ptsQ monoQ zQ lQ =>
      dsimp only [pointSet] at hn h
      subst hn
      simp only [mk.injEq, heq_eq_eq, true_and]
      have hcard : (Finset.univ.image ptsP).card = nP + 1 := by
        rw [Finset.card_image_of_injective _ monoP.injective, Finset.card_fin]
      have hP := Finset.orderEmbOfFin_unique hcard
        (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) monoP
      have hQ := Finset.orderEmbOfFin_unique hcard
        (fun j ↦ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) monoQ
      exact hP.trans hQ.symm

/-- Construct an `IntervalPartition a b` from any finite subset `S ⊆ [a, b]` containing `a` and `b`
when `a < b`. -/
def ofFinset (hab : a < b) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Icc a b)
    (ha : a ∈ S) (hb : b ∈ S) : IntervalPartition a b :=
  have hpair : ({a, b} : Finset ℝ) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hb
  have hcard2 : 2 ≤ S.card := Finset.card_pair hab.ne ▸ Finset.card_le_card hpair
  have hcard : S.card = (S.card - 1) + 1 := by omega
  { n := S.card - 1
    hn := by omega
    pts := S.orderEmbOfFin hcard
    strictMono := (S.orderEmbOfFin hcard).strictMono
    pts_zero := (S.orderEmbOfFin_zero hcard (by omega)).trans
      (le_antisymm (Finset.min'_le S a ha) (Finset.le_min' S _ _ fun y hy ↦ (hS hy).1))
    pts_last := by
      have hl := S.orderEmbOfFin_last hcard (by omega)
      have hidx : (⟨(S.card - 1 + 1) - 1, by omega⟩ : Fin (S.card - 1 + 1)) =
          Fin.last (S.card - 1) := by ext; simp
      exact (hidx ▸ hl).trans
        (le_antisymm (Finset.max'_le S _ _ fun y hy ↦ (hS hy).2) (Finset.le_max' S b hb)) }

@[simp, grind =] theorem pointSet_ofFinset (hab : a < b) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Set.Icc a b) (ha : a ∈ S) (hb : b ∈ S) :
    (ofFinset hab S hS ha hb).pointSet = S := S.image_orderEmbOfFin_univ _

/-- The trivial one-cell partition `{a, b}` of `[a, b]` for `a < b`. -/
def trivial (hab : a < b) : IntervalPartition a b where
  n := 1
  hn := Nat.one_pos
  pts i := if i = 0 then a else b
  strictMono i j hij := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (lt_irrefl _ hij).elim
      · simpa using hab
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (Nat.not_lt_zero _ hij).elim
      · exact (lt_irrefl _ (Subsingleton.elim i' j' ▸ hij)).elim
  pts_zero := rfl
  pts_last := by simp
@[simp] theorem trivial_n (hab : a < b) : (trivial hab).n = 1 := rfl
@[simp] theorem trivial_pts_one (hab : a < b) : (trivial hab).pts 1 = b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change (if (1 : Fin 2) = 0 then a else b) = b; simp [h10]
@[simp, grind =] theorem pointSet_trivial (hab : a < b) : (trivial hab).pointSet = {a, b} := by
  ext x; simp only [mem_pointSet, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact Or.inl (trivial hab).pts_zero
    · have hi'lt : i'.val < 1 := i'.isLt
      have hi' : i'.succ = 1 := Fin.ext (by simp only [Fin.val_succ]; change i'.val + 1 = 1; omega)
      exact Or.inr (hi'.symm ▸ trivial_pts_one hab)
  · rintro (rfl | rfl)
    · exact ⟨0, (trivial hab).pts_zero⟩
    · exact ⟨1, trivial_pts_one hab⟩

/-- The uniform `N`-subinterval partition `a + (b - a) / N * i` of `[a, b]`. -/
def uniform (hab : a < b) (N : ℕ) (hN : 0 < N) : IntervalPartition a b where
  n := N
  hn := hN
  pts i := a + (b - a) / (N : ℝ) * (i : ℝ)
  strictMono i j hij := by
    have hstep : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    linarith [mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij : (i : ℝ) < (j : ℝ)) hstep]
  pts_zero := by simp
  pts_last := by rw [Fin.val_last, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring

@[simp] theorem uniform_n (hab : a < b) (N : ℕ) (hN : 0 < N) : (uniform hab N hN).n = N := rfl
@[simp, grind =] theorem uniform_pts (hab : a < b) (N : ℕ) (hN : 0 < N) (i : Fin (N + 1)) :
    (uniform hab N hN).pts i = a + (b - a) / (N : ℝ) * (i : ℝ) := rfl

/-- The mesh size `max_i (x_{i+1} - x_i)` of a partition `P`. -/
def mesh (P : IntervalPartition a b) : ℝ :=
  (Finset.univ.image fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc).max'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hn⟩⟩).image
      fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc)
theorem mesh_def (P : IntervalPartition a b) :
    P.mesh = (Finset.univ.image fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc).max'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hn⟩⟩).image
        fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc) := rfl

/-- Every cell length `pts i.succ - pts i.castSucc` is bounded by `P.mesh`. -/
theorem sub_le_mesh (P : IntervalPartition a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
  rw [mesh_def]
  exact Finset.le_max' _ (P.pts i.succ - P.pts i.castSucc)
    (Finset.mem_image_of_mem (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc)
      (Finset.mem_univ i))

/-- The mesh size of any partition is strictly positive. -/
theorem mesh_pos (P : IntervalPartition a b) : 0 < P.mesh :=
  (sub_pos.mpr (P.pts_castSucc_lt_succ ⟨0, P.hn⟩)).trans_le (P.sub_le_mesh ⟨0, P.hn⟩)

/-- `P.mesh < δ` holds if and only if every cell has length `< δ`. -/
theorem mesh_lt_iff {P : IntervalPartition a b} {δ : ℝ} :
    P.mesh < δ ↔ ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc < δ := by
  simp [mesh, Finset.max'_lt_iff]

/-- `P.mesh ≤ δ` holds if and only if every cell has length `≤ δ`. -/
theorem mesh_le_iff {P : IntervalPartition a b} {δ : ℝ} :
    P.mesh ≤ δ ↔ ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ δ := by
  simp [mesh, Finset.max'_le_iff]

/-- The mesh size of the uniform `N`-subinterval partition is `(b - a) / N`. -/
theorem mesh_uniform (hab : a < b) (N : ℕ) (hN : 0 < N) :
    (uniform hab N hN).mesh = (b - a) / (N : ℝ) := by
  have hcell : ∀ i : Fin N,
      (uniform hab N hN).pts i.succ - (uniform hab N hN).pts i.castSucc = (b - a) / (N : ℝ) := by
    intro i
    simp only [uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  exact le_antisymm (mesh_le_iff.mpr fun i ↦ (hcell i).le)
    ((hcell ⟨0, hN⟩).symm.le.trans ((uniform hab N hN).sub_le_mesh ⟨0, hN⟩))

/-- Any point of `[a, b]` outside `P.pointSet` belongs to `(a, b)`. -/
theorem mem_Ioo_of_mem_Icc_of_notMem_pointSet {P : IntervalPartition a b} {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxP : x ∉ P.pointSet) : x ∈ Set.Ioo a b :=
  ⟨hx.1.lt_of_ne fun h ↦ hxP (h ▸ P.left_mem_pointSet),
    hx.2.lt_of_ne fun h ↦ hxP (h.symm ▸ P.right_mem_pointSet)⟩

/-- Every point of `[a, b]` not in `P.pointSet` belongs to a unique open cell of `P`. -/
theorem existsUnique_mem_openCell_of_notMem_pointSet {P : IntervalPartition a b} {x : ℝ}
    (hx : x ∈ Set.Icc a b) (hxP : x ∉ P.pointSet) : ∃! j : Fin P.n, x ∈ P.openCell j := by
  have hxIoo := P.mem_Ioo_of_mem_Icc_of_notMem_pointSet hx hxP
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter fun i ↦ P.pts i < x
  have h0S : (0 : Fin (P.n + 1)) ∈ S := by simp [S, hxIoo.1]
  let k : Fin (P.n + 1) := S.max' ⟨0, h0S⟩
  have hk_lt_x : P.pts k < x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hk_ne_last : k ≠ Fin.last P.n := fun hlast ↦ by
    rw [hlast, P.pts_last] at hk_lt_x
    exact lt_irrefl x (hxIoo.2.trans hk_lt_x)
  have hk_val_lt : k.val < P.n := by
    have hne : k.val ≠ P.n := fun h ↦ hk_ne_last (Fin.ext h)
    omega
  let j : Fin P.n := ⟨k.val, hk_val_lt⟩
  have hj_cast : j.castSucc = k := Fin.ext rfl
  have hj_succ_notMem : j.succ ∉ S := fun hmem ↦ by
    have hle := Finset.le_max' S j.succ hmem
    simp only [Fin.le_def, Fin.val_succ, j] at hle; omega
  have hx_lt_succ : x < P.pts j.succ :=
    (show x ≤ P.pts j.succ by simpa [S] using hj_succ_notMem).lt_of_ne
      fun h ↦ hxP (h ▸ P.pts_mem_pointSet j.succ)
  refine ⟨j, ⟨hj_cast ▸ hk_lt_x, hx_lt_succ⟩, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp
    (P.pairwiseDisjoint_openCell (Set.mem_univ j') (Set.mem_univ j) hne)
    hj' ⟨hj_cast ▸ hk_lt_x, hx_lt_succ⟩

/-- Every point of `[a, b]` is either a partition node or lies in a unique open cell of `P`. -/
theorem mem_pointSet_or_existsUnique_mem_openCell {P : IntervalPartition a b} {x : ℝ}
    (hx : x ∈ Set.Icc a b) : x ∈ P.pointSet ∨ ∃! j : Fin P.n, x ∈ P.openCell j := by
  by_cases hxP : x ∈ P.pointSet
  · exact Or.inl hxP
  · exact Or.inr (P.existsUnique_mem_openCell_of_notMem_pointSet hx hxP)

end Basic

end IntervalPartition

end Papers.arxiv_2405_18341
