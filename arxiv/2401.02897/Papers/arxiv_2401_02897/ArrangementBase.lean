module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.ZoneTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Clipped Line Arrangement Data Structures, Bounding Box, and Invariants

This module defines the clipped planar line-arrangement data structures, `O(N²)` bounding-box
computation, and geometric invariants used to build `A(B*)`, `A(R*)`, and `A(B* ∪ R*)`
incrementally in `O(N²)` time for Section 7 (`main.tex:885, 953`) of *Robust Bichromatic
Classification using Two Lines* (`arXiv:2401.02897`).

## Main definitions

- `LinesGP`: general-position assumption for a list of non-vertical lines (distinct slopes, no 3
  concurrent).
- `BoundingBox`, `computeBoundingBoxM`: `O(N²)` bounding rectangle `[-M, M] × [-Y, Y]` containing
  all pairwise intersections strictly inside `(-M, M)` with all lines entering the left wall and
  exiting the right wall.
- `Wall`, `EdgeTag`, `ArrHalfEdge`, `ArrFace`, `Arrangement`, `initArrangement`: clipped
  planar arrangement representation with `nextSub`/`splitBy` subdivision pointers.
- `ArrInvWith`, `ArrInv`: complete geometric and combinatorial invariant for an arrangement.

## Main results

- `dualLines_linesGP`: dual lines of general-position points satisfy `LinesGP`.
- `computeBoundingBoxM_spec`: correctness and `O(N²)` time bound of `computeBoundingBoxM`.
- `arrInv_init`: the empty-line box arrangement satisfies `ArrInv`.
- `orient2D_nonneg_of_edgeGeom`, `orient2D_line_crossing`: halfplane and crossing identities.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: General Position for Non-Vertical Lines and Bounding Box -/

/-- General position for a list `L` of non-vertical lines `y = l.1 * x + l.2`: pairwise distinct
slopes and no three concurrent lines. -/
structure LinesGP (L : List (ℝ × ℝ)) : Prop where
  /-- All lines have pairwise distinct slopes. -/
  distinctSlopes : ∀ (i j : Fin L.length), i ≠ j → L[i].1 ≠ L[j].1
  /-- No three distinct lines pass through a common point. -/
  noThreeConcurrent : ∀ (i j k : Fin L.length), i ≠ j → i ≠ k → j ≠ k →
    ∀ p : ℝ × ℝ, ¬ (affEval L[i] p.1 = p.2 ∧ affEval L[j] p.1 = p.2 ∧ affEval L[k] p.1 = p.2)

/-- `LinesGP` is preserved by prefixes `L.take k`. -/
theorem LinesGP.take {L : List (ℝ × ℝ)} (hgp : LinesGP L) (k : ℕ) : LinesGP (L.take k) where
  distinctSlopes := fun i j hij ↦ by
    have htake : (L.take k).length ≤ L.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hi : i.1 < L.length := lt_of_lt_of_le i.2 htake
    have hj : j.1 < L.length := lt_of_lt_of_le j.2 htake
    simpa [List.getElem_take] using
      hgp.distinctSlopes ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
  noThreeConcurrent := fun i j l hij hil hjl p ↦ by
    have htake : (L.take k).length ≤ L.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hi : i.1 < L.length := lt_of_lt_of_le i.2 htake
    have hj : j.1 < L.length := lt_of_lt_of_le j.2 htake
    have hl : l.1 < L.length := lt_of_lt_of_le l.2 htake
    simpa [List.getElem_take] using
      hgp.noThreeConcurrent ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩
        (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
        (fun h ↦ hil (Fin.ext (Fin.mk.inj h)))
        (fun h ↦ hjl (Fin.ext (Fin.mk.inj h))) p

/-- `LinesGP` on `L₁ ++ L₂` restricts to `L₁`. -/
theorem LinesGP.of_append_left {L₁ L₂ : List (ℝ × ℝ)} (hgp : LinesGP (L₁ ++ L₂)) :
    LinesGP L₁ := by
  have h := hgp.take L₁.length
  simpa [List.take_left] using h

/-- If `L ++ [ℓ]` is in `LinesGP`, then `ℓ` is non-parallel to every `l ∈ L` and meets `L` at
pairwise distinct `x`-coordinates (matching the hypotheses of `zone_theorem`). -/
theorem LinesGP.zone_hyps {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} (hgp : LinesGP (L ++ [ℓ])) :
    (∀ l ∈ L, l.1 ≠ ℓ.1) ∧
    (∀ (i j : Fin L.length), i ≠ j →
      (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1) ≠ (ℓ.2 - L[j].2) / (L[j].1 - ℓ.1)) := by
  have hlen : (L ++ [ℓ]).length = L.length + 1 := by simp
  have hlast : (L ++ [ℓ])[L.length]'(by omega) = ℓ := by simp
  have hslope_ne : ∀ (i : ℕ) (hi : i < L.length), L[i].1 ≠ ℓ.1 := fun i hi ↦ by
    have h := hgp.distinctSlopes ⟨i, by omega⟩ ⟨L.length, by omega⟩ (by intro h; simp at h; omega)
    have hli : (L ++ [ℓ])[i]'(by omega) = L[i] := List.getElem_append_left hi
    simpa only [Fin.getElem_fin, hli, hlast] using h
  constructor
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact hslope_ne i hi
  · intro i j hij heq
    have hi : i.1 < L.length := i.2
    have hj : j.1 < L.length := j.2
    have hne_i : L[i].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hslope_ne i.1 hi)
    have hne_j : L[j].1 - ℓ.1 ≠ 0 := sub_ne_zero.mpr (hslope_ne j.1 hj)
    set x := (ℓ.2 - L[i].2) / (L[i].1 - ℓ.1)
    set p : ℝ × ℝ := (x, affEval ℓ x)
    have hpi : affEval L[i] p.1 = p.2 := by
      simp only [p, x, affEval_eq_mul_add]; field_simp [hne_i]; ring
    have hpj : affEval L[j] p.1 = p.2 := by
      simp only [p, affEval_eq_mul_add]; rw [heq]; field_simp [hne_j]; ring
    have hpℓ : affEval ℓ p.1 = p.2 := rfl
    have h3 := hgp.noThreeConcurrent ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨L.length, by omega⟩
      (by intro h; apply hij; exact Fin.ext (Fin.mk.inj h))
      (by intro h; simp at h; omega)
      (by intro h; simp at h; omega) p
    apply h3
    have hli : (L ++ [ℓ])[i.1]'(by omega) = L[i.1] := List.getElem_append_left hi
    have hlj : (L ++ [ℓ])[j.1]'(by omega) = L[j.1] := List.getElem_append_left hj
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Fin.getElem_fin, hli] using hpi
    · simpa only [Fin.getElem_fin, hlj] using hpj
    · simpa only [Fin.getElem_fin, hlast] using hpℓ

/-- Dual lines `(p.1, -p.2)` of any duplicate-free list `P` contained in `B ∪ R` under
`GeneralPosition B R` satisfy `LinesGP`. -/
theorem dualLines_linesGP {B R : Finset (ℝ × ℝ)} (hgp : GeneralPosition B R)
    {P : List (ℝ × ℝ)} (hnd : P.Nodup) (hsub : ∀ p ∈ P, p ∈ B ∪ R) :
    LinesGP (P.map (fun p ↦ (p.1, -p.2))) where
  distinctSlopes := fun i j hij ↦ by
    have hi : i.1 < P.length := by simpa using i.2
    have hj : j.1 < P.length := by simpa using j.2
    have hne : P[i.1]'hi ≠ P[j.1]'hj :=
      fun h ↦ hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    simpa [List.getElem_map] using
      hgp.distinctX (P[i.1]'hi) (hsub _ (List.getElem_mem hi))
        (P[j.1]'hj) (hsub _ (List.getElem_mem hj)) hne
  noThreeConcurrent := fun i j k hij hik hjk v ⟨h1, h2, h3⟩ ↦ by
    have hi : i.1 < P.length := by simpa using i.2
    have hj : j.1 < P.length := by simpa using j.2
    have hk : k.1 < P.length := by simpa using k.2
    have hne_ij : P[i.1]'hi ≠ P[j.1]'hj :=
      fun h ↦ hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    have hne_ik : P[i.1]'hi ≠ P[k.1]'hk :=
      fun h ↦ hik (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    have hne_jk : P[j.1]'hj ≠ P[k.1]'hk :=
      fun h ↦ hjk (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    simp only [Fin.getElem_fin, List.getElem_map, affEval_eq_mul_add] at h1 h2 h3
    exact hgp.not_three_dual_concurrent
      (hsub _ (List.getElem_mem hi)) (hsub _ (List.getElem_mem hj)) (hsub _ (List.getElem_mem hk))
      hne_ij hne_ik hne_jk v
      ⟨by simp only [dualEval_eq_mul_sub]; linarith, by simp only [dualEval_eq_mul_sub]; linarith,
        by simp only [dualEval_eq_mul_sub]; linarith⟩

/-- Axis-aligned clipping rectangle `[-M, M] × [-Y, Y]` for an arrangement of non-vertical lines. -/
structure BoundingBox where
  /-- Half-width `M ≥ 1` exceeding the absolute `x`-coordinate of every pairwise intersection. -/
  M : ℝ
  /-- Half-height `Y ≥ 1` exceeding `|m| * M + |q|` for every line `y = m x + q`. -/
  Y : ℝ

/-- Validity of `box` for a line set `L`: all pairwise intersections lie strictly in `(-M, M)` and
every line stays strictly inside `(-Y, Y)` over `[-M, M]`. -/
structure BoundingBox.Valid (L : List (ℝ × ℝ)) (box : BoundingBox) : Prop where
  /-- Half-width is at least `1`. -/
  hM : 1 ≤ box.M
  /-- Half-height is at least `1`. -/
  hY : 1 ≤ box.Y
  /-- All pairwise intersections of distinct lines lie strictly inside `(-M, M)`. -/
  hinter : ∀ (i j : Fin L.length), i ≠ j →
    |(L[j].2 - L[i].2) / (L[i].1 - L[j].1)| < box.M
  /-- Every line satisfies `|m| * M + |q| < Y`. -/
  hbound : ∀ l ∈ L, |l.1| * box.M + |l.2| < box.Y

/-- `BoundingBox.Valid` is inherited by prefixes `L.take k`. -/
theorem BoundingBox.Valid.take {L : List (ℝ × ℝ)} {box : BoundingBox}
    (hv : box.Valid L) (k : ℕ) : box.Valid (L.take k) where
  hM := hv.hM
  hY := hv.hY
  hinter := fun i j hij ↦ by
    have htake : (L.take k).length ≤ L.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    have hi : i.1 < L.length := lt_of_lt_of_le i.2 htake
    have hj : j.1 < L.length := lt_of_lt_of_le j.2 htake
    simpa [List.getElem_take] using
      hv.hinter ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
  hbound := fun l hl ↦ hv.hbound l (List.mem_of_mem_take hl)

/-- `BoundingBox.Valid` on `L₁ ++ L₂` restricts to `L₁`. -/
theorem BoundingBox.Valid.of_append_left {L₁ L₂ : List (ℝ × ℝ)} {box : BoundingBox}
    (hv : box.Valid (L₁ ++ L₂)) : box.Valid L₁ := by
  have h := hv.take L₁.length
  simpa [List.take_left] using h

/-- For any line `l ∈ L` and any `x ∈ [-M, M]`, `|affEval l x| < box.Y`. -/
theorem BoundingBox.Valid.eval_abs_lt {L : List (ℝ × ℝ)} {box : BoundingBox}
    (hv : box.Valid L) {l : ℝ × ℝ} (hl : l ∈ L) {x : ℝ} (hx : |x| ≤ box.M) :
    |affEval l x| < box.Y := by
  have hb := hv.hbound l hl
  have h1 : |l.1 * x + l.2| ≤ |l.1| * |x| + |l.2| := by
    calc |l.1 * x + l.2| ≤ |l.1 * x| + |l.2| := abs_add_le _ _
      _ = |l.1| * |x| + |l.2| := by rw [abs_mul]
  have h2 : |l.1| * |x| ≤ |l.1| * box.M := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  simp only [affEval_eq_mul_add]; linarith

private noncomputable def maxInterXInnerM (l₁ : ℝ × ℝ) : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], acc => pure acc
  | l₂ :: rest, acc => do
    tick1
    let acc' :=
      if decProp (l₁.1 ≠ l₂.1) then max acc (|(l₂.2 - l₁.2) / (l₁.1 - l₂.1)| + 1) else acc
    maxInterXInnerM l₁ rest acc'

private lemma maxInterXInnerM_spec (l₁ : ℝ × ℝ) (ls : List (ℝ × ℝ)) (acc : ℝ) :
    let res := maxInterXInnerM l₁ ls acc
    acc ≤ res.ret ∧
    (∀ l₂ ∈ ls, l₁.1 ≠ l₂.1 → |(l₂.2 - l₁.2) / (l₁.1 - l₂.1)| < res.ret) ∧
    res.time = ls.length := by
  induction ls generalizing acc with
  | nil => simp [maxInterXInnerM]
  | cons l₂ rest ih =>
    simp only [maxInterXInnerM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
      List.length_cons]
    set acc' :=
      if decProp (l₁.1 ≠ l₂.1) then max acc (|(l₂.2 - l₁.2) / (l₁.1 - l₂.1)| + 1) else acc
    have hacc_le : acc ≤ acc' := by
      dsimp only [acc']; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hih := ih acc'
    refine ⟨le_trans hacc_le hih.1, ?_, by omega⟩
    intro l hl hne
    rcases List.mem_cons.mp hl with rfl | hmem
    · have hlt : |(l.2 - l₁.2) / (l₁.1 - l.1)| < acc' := by
        dsimp only [acc']
        simp only [(decProp_eq_true _).mpr hne, ↓reduceIte]
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact lt_of_lt_of_le hlt hih.1
    · exact hih.2.1 l hmem hne

private noncomputable def maxInterXOuterM (all : List (ℝ × ℝ)) : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], acc => pure acc
  | l₁ :: rest, acc => do
    let acc' ← maxInterXInnerM l₁ all acc
    maxInterXOuterM all rest acc'

private lemma maxInterXOuterM_spec (all ls : List (ℝ × ℝ)) (acc : ℝ) :
    let res := maxInterXOuterM all ls acc
    acc ≤ res.ret ∧
    (∀ l₁ ∈ ls, ∀ l₂ ∈ all, l₁.1 ≠ l₂.1 → |(l₂.2 - l₁.2) / (l₁.1 - l₂.1)| < res.ret) ∧
    res.time = ls.length * all.length := by
  induction ls generalizing acc with
  | nil => simp [maxInterXOuterM]
  | cons l₁ rest ih =>
    simp only [maxInterXOuterM, TimeM.ret_bind, TimeM.time_bind, List.length_cons]
    have h1 := maxInterXInnerM_spec l₁ all acc
    have h2 := ih (maxInterXInnerM l₁ all acc).ret
    refine ⟨le_trans h1.1 h2.1, ?_, ?_⟩
    · intro x hx y hy hne
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact lt_of_lt_of_le (h1.2.1 y hy hne) h2.1
      · exact h2.2.1 x hmem y hy hne
    · rw [h1.2.2, h2.2.2]; ring

private noncomputable def maxBoxYM (M : ℝ) : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], acc => pure acc
  | l :: rest, acc => do
    tick1
    maxBoxYM M rest (max acc (|l.1| * M + |l.2| + 1))

private lemma maxBoxYM_spec (M : ℝ) (ls : List (ℝ × ℝ)) (acc : ℝ) :
    let res := maxBoxYM M ls acc
    acc ≤ res.ret ∧
    (∀ l ∈ ls, |l.1| * M + |l.2| < res.ret) ∧
    res.time = ls.length := by
  induction ls generalizing acc with
  | nil => simp [maxBoxYM]
  | cons l rest ih =>
    simp only [maxBoxYM, TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    have hih := ih (max acc (|l.1| * M + |l.2| + 1))
    refine ⟨le_trans (le_max_left _ _) hih.1, ?_, by omega⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hih.1
    · exact hih.2.1 x hmem

/-- Computes a valid clipping bounding box `[-M, M] × [-Y, Y]` for `L` in `O(|L|²)` time. -/
noncomputable def computeBoundingBoxM (L : List (ℝ × ℝ)) : TimeM ℕ BoundingBox := do
  let M ← maxInterXOuterM L L 1
  let Y ← maxBoxYM M L 1
  pure ⟨M, Y⟩

/-- Correctness and `O(|L|²)` time bound for `computeBoundingBoxM`. -/
theorem computeBoundingBoxM_spec {L : List (ℝ × ℝ)} (hgp : LinesGP L) :
    let res := computeBoundingBoxM L
    res.ret.Valid L ∧ res.time = L.length * L.length + L.length := by
  dsimp only
  simp only [computeBoundingBoxM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
    add_zero]
  have hM := maxInterXOuterM_spec L L 1
  have hY := maxBoxYM_spec (maxInterXOuterM L L 1).ret L 1
  refine ⟨⟨hM.1, hY.1, fun i j hij ↦ ?_, hY.2.1⟩, by rw [hM.2.2, hY.2.2]⟩
  exact hM.2.1 L[i] (List.getElem_mem i.2) L[j] (List.getElem_mem j.2) (hgp.distinctSlopes i j hij)

/-! ### Section 2: Clipped Planar Arrangement Data Structures -/

/-- The four walls of the clipping bounding box `[-M, M] × [-Y, Y]` in CCW order. -/
inductive Wall where
  /-- Bottom wall `y = -Y` (oriented left-to-right). -/
  | bot : Wall
  /-- Right wall `x = M` (oriented bottom-to-top). -/
  | right : Wall
  /-- Top wall `y = Y` (oriented right-to-left). -/
  | top : Wall
  /-- Left wall `x = -M` (oriented top-to-bottom). -/
  | left : Wall
  deriving DecidableEq

/-- Carrier tag of an arrangement half-edge: either a box wall or the `idx`-th input line. -/
inductive EdgeTag where
  /-- Half-edge along bounding-box wall `w`. -/
  | wall (w : Wall) : EdgeTag
  /-- Half-edge along input line `L[idx]`. -/
  | line (idx : ℕ) : EdgeTag
  deriving DecidableEq

/-- A directed CCW half-edge in the clipped line arrangement, carrying twin/face links as well as
`nextSub`/`splitBy` subdivision pointers so earlier edges can be walked in `O(1 + #crossings)`
after extending the arrangement with additional lines. -/
structure ArrHalfEdge where
  /-- Wall or line carrier of this half-edge. -/
  tag : EdgeTag
  /-- Start vertex of the directed half-edge. -/
  pStart : ℝ × ℝ
  /-- End vertex of the directed half-edge. -/
  pEnd : ℝ × ℝ
  /-- Twin half-edge ID (opposite orientation on the adjacent face), or `none` on box walls. -/
  twin : Option ℕ
  /-- Face ID lying to the left of `pStart → pEnd`. -/
  face : ℕ
  /-- Next sub-segment ID along this directed edge if it was split by a subsequent line. -/
  nextSub : Option ℕ
  /-- Index of the line that split this edge at `pEnd` (present when `nextSub = some _`). -/
  splitBy : Option ℕ

/-- Default placeholder half-edge for totalized array lookups. -/
def defaultHalfEdge : ArrHalfEdge :=
  ⟨.wall .bot, (0, 0), (0, 0), none, 0, none, none⟩

/-- A convex bounded face of the clipped line arrangement, storing its CCW half-edge IDs. -/
structure ArrFace where
  /-- Half-edge IDs bounding this face in counterclockwise order. -/
  edges : List ℕ

/-- Clipped planar line arrangement inside `[-M, M] × [-Y, Y]`. -/
structure Arrangement where
  /-- Array of all convex faces of the clipped arrangement. -/
  faces : Array ArrFace
  /-- Array of all live directed half-edges. -/
  edges : Array ArrHalfEdge
  /-- Half-edge IDs along the left wall `x = -M` ordered top-to-bottom (`Y` down to `-Y`). -/
  leftWall : List ℕ
  /-- Half-edge IDs along the right wall `x = M` ordered bottom-to-top (`-Y` up to `Y`). -/
  rightWall : List ℕ
  /-- The unique top-wall half-edge ID `(M, Y) → (-M, Y)`. -/
  topWall : ℕ
  /-- The unique bottom-wall half-edge ID `(-M, -Y) → (M, -Y)`. -/
  botWall : ℕ

/-- Safe half-edge lookup with `defaultHalfEdge` fallback. -/
@[expose]
def getEdge (arr : Arrangement) (e : ℕ) : ArrHalfEdge :=
  arr.edges.getD e defaultHalfEdge

/-- Underlying array lookup formula for `getEdge`. -/
theorem getEdge_eq_getD (arr : Arrangement) (e : ℕ) :
    getEdge arr e = arr.edges.getD e defaultHalfEdge := rfl

/-- When `e < arr.edges.size`, `getEdge arr e = arr.edges[e]`. -/
theorem getEdge_eq (arr : Arrangement) {e : ℕ} (he : e < arr.edges.size) :
    getEdge arr e = arr.edges[e] := by
  simp [getEdge, he]

/-- Initial empty-line arrangement consisting solely of the bounding box `[-M, M] × [-Y, Y]`. -/
def initArrangement (box : BoundingBox) : Arrangement :=
  let pBL : ℝ × ℝ := (-box.M, -box.Y)
  let pBR : ℝ × ℝ := (box.M, -box.Y)
  let pTR : ℝ × ℝ := (box.M, box.Y)
  let pTL : ℝ × ℝ := (-box.M, box.Y)
  { faces := #[⟨[0, 1, 2, 3]⟩]
    edges := #[
      ⟨.wall .bot, pBL, pBR, none, 0, none, none⟩,
      ⟨.wall .right, pBR, pTR, none, 0, none, none⟩,
      ⟨.wall .top, pTR, pTL, none, 0, none, none⟩,
      ⟨.wall .left, pTL, pBL, none, 0, none, none⟩]
    leftWall := [3]
    rightWall := [1]
    topWall := 2
    botWall := 0 }

/-! ### Section 3: Geometric Predicates and Arrangement Invariants -/

/-- Open interior `(-M, M) × (-Y, Y)` of the bounding box. -/
@[expose]
def openBox (box : BoundingBox) (p : ℝ × ℝ) : Prop :=
  -box.M < p.1 ∧ p.1 < box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y

/-- Coordinate characterization of `openBox`. -/
theorem openBox_iff (box : BoundingBox) (p : ℝ × ℝ) :
    openBox box p ↔ -box.M < p.1 ∧ p.1 < box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y := Iff.rfl

/-- Closed bounding box `[-M, M] × [-Y, Y]`. -/
@[expose]
def closedBox (box : BoundingBox) (p : ℝ × ℝ) : Prop :=
  -box.M ≤ p.1 ∧ p.1 ≤ box.M ∧ -box.Y ≤ p.2 ∧ p.2 ≤ box.Y

/-- Coordinate characterization of `closedBox`. -/
theorem closedBox_iff (box : BoundingBox) (p : ℝ × ℝ) :
    closedBox box p ↔ -box.M ≤ p.1 ∧ p.1 ≤ box.M ∧ -box.Y ≤ p.2 ∧ p.2 ≤ box.Y := Iff.rfl

/-- Open interior of wall `w` on `∂B_box` (excluding the 4 box corners). -/
@[expose]
def onOpenWall (box : BoundingBox) (w : Wall) (p : ℝ × ℝ) : Prop :=
  match w with
  | .bot => p.2 = -box.Y ∧ -box.M < p.1 ∧ p.1 < box.M
  | .right => p.1 = box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y
  | .top => p.2 = box.Y ∧ -box.M < p.1 ∧ p.1 < box.M
  | .left => p.1 = -box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y

/-- Characterization of `onOpenWall` on the bottom wall. -/
theorem onOpenWall_bot (box : BoundingBox) (p : ℝ × ℝ) :
    onOpenWall box .bot p ↔ p.2 = -box.Y ∧ -box.M < p.1 ∧ p.1 < box.M := Iff.rfl

/-- Characterization of `onOpenWall` on the right wall. -/
theorem onOpenWall_right (box : BoundingBox) (p : ℝ × ℝ) :
    onOpenWall box .right p ↔ p.1 = box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y := Iff.rfl

/-- Characterization of `onOpenWall` on the top wall. -/
theorem onOpenWall_top (box : BoundingBox) (p : ℝ × ℝ) :
    onOpenWall box .top p ↔ p.2 = box.Y ∧ -box.M < p.1 ∧ p.1 < box.M := Iff.rfl

/-- Characterization of `onOpenWall` on the left wall. -/
theorem onOpenWall_left (box : BoundingBox) (p : ℝ × ℝ) :
    onOpenWall box .left p ↔ p.1 = -box.M ∧ -box.Y < p.2 ∧ p.2 < box.Y := Iff.rfl

/-- Point `p` lies on the open straight-line segment strictly between `a` and `b`. -/
@[expose]
def onOpenSeg (a b p : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

/-- Point `p` lies in the closed arrangement cell `closure(C(σ))`. -/
@[expose]
def InClosedCell (L : List (ℝ × ℝ)) (σ : Fin L.length → Bool) (p : ℝ × ℝ) : Prop :=
  ∀ i : Fin L.length, if σ i then affEval L[i] p.1 ≤ p.2 else p.2 ≤ affEval L[i] p.1

/-- Signed vertical offset `p.2 - affEval ℓ p.1` of `p` relative to `ℓ` (`> 0` strictly above,
`< 0` strictly below). -/
@[expose]
def lineSign (ℓ p : ℝ × ℝ) : ℝ :=
  p.2 - affEval ℓ p.1

/-- Subtraction formula for `lineSign ℓ p`. -/
theorem lineSign_eq_sub (ℓ p : ℝ × ℝ) : lineSign ℓ p = p.2 - affEval ℓ p.1 := rfl

/-- Exact intersection point of segment `p₀ -- p₁` with non-vertical line `ℓ`. -/
noncomputable def segCrossPt (p₀ p₁ ℓ : ℝ × ℝ) : ℝ × ℝ :=
  let s₀ := lineSign ℓ p₀
  let s₁ := lineSign ℓ p₁
  let t := -s₀ / (s₁ - s₀)
  (p₀.1 + t * (p₁.1 - p₀.1), p₀.2 + t * (p₁.2 - p₀.2))

/-- When `p₀` and `p₁` lie strictly on opposite sides of `ℓ`, `segCrossPt p₀ p₁ ℓ` lies strictly
on the open segment `p₀ -- p₁` and on `ℓ`. -/
theorem segCrossPt_spec {p₀ p₁ ℓ : ℝ × ℝ}
    (hdiff : (lineSign ℓ p₀ < 0 ∧ 0 < lineSign ℓ p₁) ∨
             (0 < lineSign ℓ p₀ ∧ lineSign ℓ p₁ < 0)) :
    onOpenSeg p₀ p₁ (segCrossPt p₀ p₁ ℓ) ∧ lineSign ℓ (segCrossPt p₀ p₁ ℓ) = 0 := by
  have hne : lineSign ℓ p₁ - lineSign ℓ p₀ ≠ 0 := by
    rcases hdiff with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
  set t := -lineSign ℓ p₀ / (lineSign ℓ p₁ - lineSign ℓ p₀)
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases hdiff with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases hdiff with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
  refine ⟨⟨t, ht0, ht1, rfl⟩, ?_⟩
  unfold segCrossPt; simp only [lineSign_eq_sub, affEval_eq_mul_add]
  have hne' : (p₁.2 - (ℓ.1 * p₁.1 + ℓ.2)) - (p₀.2 - (ℓ.1 * p₀.1 + ℓ.2)) ≠ 0 := by
    simp only [lineSign_eq_sub, affEval_eq_mul_add] at hne; exact hne
  field_simp [hne']
  ring

/-- Every point on the open segment between `a` and `b` stays inside `closedBox` if `a, b` do. -/
theorem closedBox_of_onOpenSeg {box : BoundingBox} {a b p : ℝ × ℝ}
    (ha : closedBox box a) (hb : closedBox box b) (hp : onOpenSeg a b p) :
    closedBox box p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

/-- Every point on the open segment between `a` and `b` stays in `InClosedCell` if `a, b` do. -/
theorem inClosedCell_of_onOpenSeg {L : List (ℝ × ℝ)} {σ : Fin L.length → Bool} {a b p : ℝ × ℝ}
    (ha : InClosedCell L σ a) (hb : InClosedCell L σ b) (hp : onOpenSeg a b p) :
    InClosedCell L σ p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hp
  intro i
  have hai := ha i
  have hbi := hb i
  cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
    affEval_eq_mul_add] at hai hbi ⊢ <;>
    nlinarith

/-- Strict convexity of `openBox` on open segments. -/
theorem openBox_of_onOpenSeg {box : BoundingBox} {a b p : ℝ × ℝ}
    (ha : openBox box a) (hb : openBox box b) (hp : onOpenSeg a b p) :
    openBox box p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

/-- Strict convexity of `InCell` on open segments. -/
theorem inCell_of_onOpenSeg {L : List (ℝ × ℝ)} {σ : Fin L.length → Bool} {a b p : ℝ × ℝ}
    (ha : InCell L σ a) (hb : InCell L σ b) (hp : onOpenSeg a b p) :
    InCell L σ p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hp
  intro i
  have hai := ha i
  have hbi := hb i
  cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
    affEval_eq_mul_add] at hai hbi ⊢ <;>
    nlinarith

/-- Direction and carrier-incidence invariant for a CCW half-edge of cell `σ`. -/
@[expose]
def EdgeDirOK (L : List (ℝ × ℝ)) (box : BoundingBox) (σ : Fin L.length → Bool)
    (he : ArrHalfEdge) : Prop :=
  match he.tag with
  | .wall .bot => he.pStart.1 < he.pEnd.1 ∧ he.pStart.2 = -box.Y ∧ he.pEnd.2 = -box.Y
  | .wall .right => he.pStart.1 = box.M ∧ he.pEnd.1 = box.M ∧ he.pStart.2 < he.pEnd.2
  | .wall .top => he.pEnd.1 < he.pStart.1 ∧ he.pStart.2 = box.Y ∧ he.pEnd.2 = box.Y
  | .wall .left => he.pStart.1 = -box.M ∧ he.pEnd.1 = -box.M ∧ he.pEnd.2 < he.pStart.2
  | .line i => ∃ hi : i < L.length,
      affEval L[i] he.pStart.1 = he.pStart.2 ∧
      affEval L[i] he.pEnd.1 = he.pEnd.2 ∧
      (if σ ⟨i, hi⟩ then he.pStart.1 < he.pEnd.1 else he.pEnd.1 < he.pStart.1)

/-- `EdgeDirOK` characterization on a bottom-wall half-edge. -/
theorem edgeDirOK_of_wall_bot {L : List (ℝ × ℝ)} {box : BoundingBox} {σ : Fin L.length → Bool}
    {he : ArrHalfEdge} (h : he.tag = .wall .bot) :
    EdgeDirOK L box σ he ↔
      he.pStart.1 < he.pEnd.1 ∧ he.pStart.2 = -box.Y ∧ he.pEnd.2 = -box.Y := by
  unfold EdgeDirOK; rw [h]

/-- `EdgeDirOK` characterization on a right-wall half-edge. -/
theorem edgeDirOK_of_wall_right {L : List (ℝ × ℝ)} {box : BoundingBox} {σ : Fin L.length → Bool}
    {he : ArrHalfEdge} (h : he.tag = .wall .right) :
    EdgeDirOK L box σ he ↔
      he.pStart.1 = box.M ∧ he.pEnd.1 = box.M ∧ he.pStart.2 < he.pEnd.2 := by
  unfold EdgeDirOK; rw [h]

/-- `EdgeDirOK` characterization on a top-wall half-edge. -/
theorem edgeDirOK_of_wall_top {L : List (ℝ × ℝ)} {box : BoundingBox} {σ : Fin L.length → Bool}
    {he : ArrHalfEdge} (h : he.tag = .wall .top) :
    EdgeDirOK L box σ he ↔
      he.pEnd.1 < he.pStart.1 ∧ he.pStart.2 = box.Y ∧ he.pEnd.2 = box.Y := by
  unfold EdgeDirOK; rw [h]

/-- `EdgeDirOK` characterization on a left-wall half-edge. -/
theorem edgeDirOK_of_wall_left {L : List (ℝ × ℝ)} {box : BoundingBox} {σ : Fin L.length → Bool}
    {he : ArrHalfEdge} (h : he.tag = .wall .left) :
    EdgeDirOK L box σ he ↔
      he.pStart.1 = -box.M ∧ he.pEnd.1 = -box.M ∧ he.pEnd.2 < he.pStart.2 := by
  unfold EdgeDirOK; rw [h]

/-- `EdgeDirOK` characterization on a line-carrier half-edge. -/
theorem edgeDirOK_of_line {L : List (ℝ × ℝ)} {box : BoundingBox} {σ : Fin L.length → Bool}
    {he : ArrHalfEdge} {i : ℕ} (h : he.tag = .line i) :
    EdgeDirOK L box σ he ↔
      ∃ hi : i < L.length,
        affEval L[i] he.pStart.1 = he.pStart.2 ∧
        affEval L[i] he.pEnd.1 = he.pEnd.2 ∧
        (if σ ⟨i, hi⟩ then he.pStart.1 < he.pEnd.1 else he.pEnd.1 < he.pStart.1) := by
  unfold EdgeDirOK; rw [h]

/-- Full geometric invariant for a CCW half-edge `he` of face with sign vector `σ`. -/
structure EdgeGeom (L : List (ℝ × ℝ)) (box : BoundingBox) (σ : Fin L.length → Bool)
    (he : ArrHalfEdge) : Prop where
  /-- Start vertex lies in the closed bounding box. -/
  start_box : closedBox box he.pStart
  /-- End vertex lies in the closed bounding box. -/
  end_box : closedBox box he.pEnd
  /-- Start vertex lies in the closed cell `closure(C(σ))`. -/
  start_cell : InClosedCell L σ he.pStart
  /-- End vertex lies in the closed cell `closure(C(σ))`. -/
  end_cell : InClosedCell L σ he.pEnd
  /-- Carrier incidence and CCW orientation. -/
  dir : EdgeDirOK L box σ he
  /-- Every interior point of the edge satisfies all strict inequalities of all other carriers. -/
  interior_strict : ∀ q : ℝ × ℝ, onOpenSeg he.pStart he.pEnd q →
    match he.tag with
    | .wall w => onOpenWall box w q ∧ InCell L σ q
    | .line i => ∃ hi : i < L.length, openBox box q ∧
        ∀ j : Fin L.length, j ≠ ⟨i, hi⟩ →
          if σ j then affEval L[j] q.1 < q.2 else q.2 < affEval L[j] q.1

/-- Every point `p` in `closedBox box ∧ InClosedCell L σ p` lies on the nonnegative (left) side of
any half-edge satisfying `EdgeGeom L box σ he`. -/
theorem orient2D_nonneg_of_edgeGeom {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he : ArrHalfEdge}
    (hg : EdgeGeom L box σ he) {p : ℝ × ℝ}
    (hpBox : closedBox box p) (hpCell : InClosedCell L σ p) :
    0 ≤ orient2D he.pStart he.pEnd p := by
  simp only [orient2D_eq_det]
  have hd := hg.dir
  unfold EdgeDirOK at hd
  cases htag : he.tag with
  | wall w =>
    rw [htag] at hd
    cases w with
    | bot =>
      rcases hd with ⟨hlt, hs, he'⟩
      rw [hs, he']; nlinarith [hpBox.2.2.1]
    | right =>
      rcases hd with ⟨hs, he', hlt⟩
      rw [hs, he']; nlinarith [hpBox.2.1]
    | top =>
      rcases hd with ⟨hlt, hs, he'⟩
      rw [hs, he']; nlinarith [hpBox.2.2.2]
    | left =>
      rcases hd with ⟨hs, he', hlt⟩
      rw [hs, he']; nlinarith [hpBox.1]
  | line i =>
    rw [htag] at hd
    obtain ⟨hi, hs, he', hdir⟩ := hd
    have hpi := hpCell ⟨i, hi⟩
    have hfactor : (he.pEnd.1 - he.pStart.1) * (p.2 - he.pStart.2) -
        (he.pEnd.2 - he.pStart.2) * (p.1 - he.pStart.1) =
        (he.pEnd.1 - he.pStart.1) * (p.2 - affEval L[i] p.1) := by
      rw [← hs, ← he']; simp only [affEval_eq_mul_add]; ring
    rw [hfactor]
    cases hσ : σ ⟨i, hi⟩ <;>
      simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hdir hpi
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (sub_neg.mpr hdir)) (sub_nonpos.mpr hpi)
    · exact mul_nonneg (le_of_lt (sub_pos.mpr hdir)) (sub_nonneg.mpr hpi)

/-- Key algebraic identity: if `q` lies on the open segment `p₀ -- p₁` AND on line `ℓ`, then for
every point `p` on `ℓ`, `orient2D p₀ p₁ p = -(p.1 - q.1) * (lineSign ℓ p₁ - lineSign ℓ p₀)`. -/
theorem orient2D_line_crossing {p₀ p₁ q p ℓ : ℝ × ℝ}
    (hq_seg : onOpenSeg p₀ p₁ q) (hq_on : lineSign ℓ q = 0) (hp_on : lineSign ℓ p = 0) :
    orient2D p₀ p₁ p = -(p.1 - q.1) * (lineSign ℓ p₁ - lineSign ℓ p₀) := by
  obtain ⟨t, _, _, hq_eq⟩ := hq_seg
  simp only [lineSign_eq_sub, affEval_eq_mul_add] at hq_on hp_on ⊢
  have hq1 : q.1 = p₀.1 + t * (p₁.1 - p₀.1) := congrArg Prod.fst hq_eq
  have hq2 : q.2 = p₀.2 + t * (p₁.2 - p₀.2) := congrArg Prod.snd hq_eq
  have hp2 : p.2 = ℓ.1 * p.1 + ℓ.2 := by linarith
  have hq2' : q.2 = ℓ.1 * q.1 + ℓ.2 := by linarith
  have h0 : p₀.2 + t * (p₁.2 - p₀.2) = ℓ.1 * (p₀.1 + t * (p₁.1 - p₀.1)) + ℓ.2 := by
    rw [← hq1, ← hq2]; exact hq2'
  simp only [orient2D_eq_det]
  rw [hp2, hq1]
  have hcomb : (p₁.1 - p₀.1) * (ℓ.1 * p.1 + ℓ.2 - p₀.2) -
      (p₁.2 - p₀.2) * (p.1 - p₀.1) +
      (p.1 - (p₀.1 + t * (p₁.1 - p₀.1))) *
        ((p₁.2 - (ℓ.1 * p₁.1 + ℓ.2)) - (p₀.2 - (ℓ.1 * p₀.1 + ℓ.2))) =
      (p₁.1 - p₀.1) * (ℓ.1 * (p₀.1 + t * (p₁.1 - p₀.1)) + ℓ.2 - (p₀.2 + t * (p₁.2 - p₀.2))) := by
    ring
  rw [← h0, sub_self, mul_zero] at hcomb
  have hneg : -(p.1 - (p₀.1 + t * (p₁.1 - p₀.1))) *
      (p₁.2 - (ℓ.1 * p₁.1 + ℓ.2) - (p₀.2 - (ℓ.1 * p₀.1 + ℓ.2))) =
      -((p.1 - (p₀.1 + t * (p₁.1 - p₀.1))) *
        (p₁.2 - (ℓ.1 * p₁.1 + ℓ.2) - (p₀.2 - (ℓ.1 * p₀.1 + ℓ.2)))) := by ring
  linarith

/-- Cyclic endpoint-matching invariant on a list of half-edge IDs. -/
@[expose]
def CyclicEdges (arr : Arrangement) (es : List ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k < es.length),
    (getEdge arr es[k]).pEnd =
      (getEdge arr (es[(k + 1) % es.length]'(Nat.mod_lt _ (by omega)))).pStart

/-- Twin consistency for half-edge `e` in `arr` with face signs `σ`. -/
@[expose]
def TwinOK (L : List (ℝ × ℝ)) (arr : Arrangement) (σ : ℕ → (Fin L.length → Bool))
    (e : ℕ) (he : e < arr.edges.size) : Prop :=
  match arr.edges[e].tag with
  | .wall _ => arr.edges[e].twin = none
  | .line i => ∃ e', ∃ he' : e' < arr.edges.size,
      arr.edges[e].twin = some e' ∧
      arr.edges[e'].twin = some e ∧
      arr.edges[e'].tag = .line i ∧
      arr.edges[e'].pStart = arr.edges[e].pEnd ∧
      arr.edges[e'].pEnd = arr.edges[e].pStart ∧
      (∀ j : Fin L.length,
        if j.1 = i then σ arr.edges[e'].face j = !σ arr.edges[e].face j
        else σ arr.edges[e'].face j = σ arr.edges[e].face j)

/-- `TwinOK` characterization on a wall half-edge. -/
theorem twinOK_of_wall {L : List (ℝ × ℝ)} {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    {e : ℕ} {he : e < arr.edges.size} {w : Wall} (htag : arr.edges[e].tag = .wall w) :
    TwinOK L arr σ e he ↔ arr.edges[e].twin = none := by
  unfold TwinOK; rw [htag]

/-- `TwinOK` characterization on a line half-edge. -/
theorem twinOK_of_line {L : List (ℝ × ℝ)} {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    {e : ℕ} {he : e < arr.edges.size} {i : ℕ} (htag : arr.edges[e].tag = .line i) :
    TwinOK L arr σ e he ↔
      ∃ e', ∃ he' : e' < arr.edges.size,
        arr.edges[e].twin = some e' ∧
        arr.edges[e'].twin = some e ∧
        arr.edges[e'].tag = .line i ∧
        arr.edges[e'].pStart = arr.edges[e].pEnd ∧
        arr.edges[e'].pEnd = arr.edges[e].pStart ∧
        (∀ j : Fin L.length,
          if j.1 = i then σ arr.edges[e'].face j = !σ arr.edges[e].face j
          else σ arr.edges[e'].face j = σ arr.edges[e].face j) := by
  unfold TwinOK; rw [htag]

/-- Ordered chain invariant for the left wall (`x = -M`, `Y` down to `-Y`) or right wall
(`x = M`, `-Y` up to `Y`). -/
structure WallChainOK (arr : Arrangement) (w : Wall) (pFirst pLast : ℝ × ℝ)
    (es : List ℕ) : Prop where
  /-- The wall chain is nonempty. -/
  ne_nil : es ≠ []
  /-- Wall edge IDs are pairwise distinct. -/
  nodup : es.Nodup
  /-- Every edge ID is in bounds and tagged with wall `w`. -/
  mem_ok : ∀ e ∈ es, ∃ he : e < arr.edges.size, arr.edges[e].tag = .wall w
  /-- First edge starts at `pFirst`. -/
  first_start : (getEdge arr (es[0]'(List.length_pos_of_ne_nil ne_nil))).pStart = pFirst
  /-- Last edge ends at `pLast`. -/
  last_end :
    (getEdge arr (es[es.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) one_pos))).pEnd =
      pLast
  /-- Consecutive wall edges share endpoints. -/
  chain : ∀ (k : ℕ) (hk : k + 1 < es.length),
    (getEdge arr es[k]).pEnd = (getEdge arr es[k + 1]).pStart

/-- Complete arrangement invariant for `arr` relative to lines `L`, bounding box `box`, and face
sign assignment `σ`. -/
structure ArrInvWith (L : List (ℝ × ℝ)) (box : BoundingBox) (arr : Arrangement)
    (σ : ℕ → (Fin L.length → Bool)) : Prop where
  /-- At least one face exists. -/
  faces_pos : 0 < arr.faces.size
  /-- Every face has a nonempty edge cycle. -/
  face_edges_ne : ∀ f (hf : f < arr.faces.size), arr.faces[f].edges ≠ []
  /-- Edge IDs around each face are pairwise distinct. -/
  face_edges_nodup : ∀ f (hf : f < arr.faces.size), arr.faces[f].edges.Nodup
  /-- All edge IDs in every face are valid indices into `arr.edges`. -/
  face_edges_lt : ∀ f (hf : f < arr.faces.size), ∀ e ∈ arr.faces[f].edges, e < arr.edges.size
  /-- Every half-edge in `f.edges` records `face = f`. -/
  face_edges_owner : ∀ f (hf : f < arr.faces.size),
    ∀ e ∈ arr.faces[f].edges, (getEdge arr e).face = f
  /-- Every live half-edge points to a valid face index. -/
  edge_face_lt : ∀ e (he : e < arr.edges.size), arr.edges[e].face < arr.faces.size
  /-- Every live half-edge appears in its owner face's edge list. -/
  edge_in_owner : ∀ e (he : e < arr.edges.size),
    e ∈ (arr.faces[arr.edges[e].face]'(edge_face_lt e he)).edges
  /-- Carrier tags around each convex face are pairwise distinct (at most one per line/wall). -/
  face_tags_nodup : ∀ f (hf : f < arr.faces.size),
    (arr.faces[f].edges.map (fun e ↦ (getEdge arr e).tag)).Nodup
  /-- Half-edges around every face form a closed endpoint-matching cycle. -/
  face_cyc : ∀ f (hf : f < arr.faces.size), CyclicEdges arr arr.faces[f].edges
  /-- Distinct faces have distinct sign vectors. -/
  face_sign_inj : ∀ f₁ (_ : f₁ < arr.faces.size) f₂ (_ : f₂ < arr.faces.size),
    σ f₁ = σ f₂ → f₁ = f₂
  /-- Every nonempty open cell of `A(L)` inside `box` is represented by a face of `arr`. -/
  face_sign_cov : ∀ τ : Fin L.length → Bool, (∃ p, openBox box p ∧ InCell L τ p) →
    ∃ f, ∃ _ : f < arr.faces.size, σ f = τ
  /-- Every half-edge satisfies `EdgeGeom` for its owner face. -/
  edge_geom : ∀ e (he : e < arr.edges.size),
    EdgeGeom L box (σ arr.edges[e].face) arr.edges[e]
  /-- Every half-edge satisfies twin consistency. -/
  edge_twin : ∀ e (he : e < arr.edges.size), TwinOK L arr σ e he
  /-- Left-wall chain has length `L.length + 1` from `(-M, Y)` down to `(-M, -Y)`. -/
  leftWall_ok : WallChainOK arr .left (-box.M, box.Y) (-box.M, -box.Y) arr.leftWall
  /-- Exact left-wall segment count. -/
  leftWall_len : arr.leftWall.length = L.length + 1
  /-- Every left-wall half-edge belongs to `arr.leftWall`. -/
  leftWall_cov : ∀ e (he : e < arr.edges.size), arr.edges[e].tag = .wall .left → e ∈ arr.leftWall
  /-- Right-wall chain has length `L.length + 1` from `(M, -Y)` up to `(M, Y)`. -/
  rightWall_ok : WallChainOK arr .right (box.M, -box.Y) (box.M, box.Y) arr.rightWall
  /-- Exact right-wall segment count. -/
  rightWall_len : arr.rightWall.length = L.length + 1
  /-- Every right-wall half-edge belongs to `arr.rightWall`. -/
  rightWall_cov : ∀ e (he : e < arr.edges.size), arr.edges[e].tag = .wall .right → e ∈ arr.rightWall
  /-- Top wall is a single valid half-edge `(M, Y) → (-M, Y)`. -/
  topWall_ok : ∃ h : arr.topWall < arr.edges.size,
    arr.edges[arr.topWall].tag = .wall .top ∧
    arr.edges[arr.topWall].pStart = (box.M, box.Y) ∧
    arr.edges[arr.topWall].pEnd = (-box.M, box.Y)
  /-- Bottom wall is a single valid half-edge `(-M, -Y) → (M, -Y)`. -/
  botWall_ok : ∃ h : arr.botWall < arr.edges.size,
    arr.edges[arr.botWall].tag = .wall .bot ∧
    arr.edges[arr.botWall].pStart = (-box.M, -box.Y) ∧
    arr.edges[arr.botWall].pEnd = (box.M, -box.Y)

/-- Existential arrangement invariant `ArrInv L box arr`. -/
@[expose]
def ArrInv (L : List (ℝ × ℝ)) (box : BoundingBox) (arr : Arrangement) : Prop :=
  ∃ σ : ℕ → (Fin L.length → Bool), ArrInvWith L box arr σ

/-- The initial bounding-box arrangement satisfies `ArrInv [] box (initArrangement box)`. -/
theorem arrInv_init {box : BoundingBox} (hv : box.Valid []) :
    ArrInv [] box (initArrangement box) := by
  refine ⟨fun _ i ↦ Fin.elim0 i, ?_⟩
  have hM : 0 < box.M := by linarith [hv.hM]
  have hY : 0 < box.Y := by linarith [hv.hY]
  refine
    { faces_pos := by simp [initArrangement]
      face_edges_ne := fun f hf ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this; simp [initArrangement]
      face_edges_nodup := fun f hf ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this; simp [initArrangement]
      face_edges_lt := fun f hf e he ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this
        simp only [initArrangement, List.getElem_toArray, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [initArrangement]
      face_edges_owner := fun f hf e he ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this
        simp only [initArrangement, List.getElem_toArray, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [getEdge, initArrangement]
      edge_face_lt := fun e he ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [initArrangement]
      edge_in_owner := fun e he ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [initArrangement]
      face_tags_nodup := fun f hf ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this; simp [getEdge, initArrangement]
      face_cyc := fun f hf k hk ↦ by
        simp only [initArrangement] at hf
        have : f = 0 := by simpa using hf
        subst this
        have hk4 : k < 4 := by simpa [initArrangement] using hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [getEdge, initArrangement]
      face_sign_inj := fun f₁ hf₁ f₂ hf₂ _ ↦ by
        have h1 : f₁ = 0 := by simpa [initArrangement] using hf₁
        have h2 : f₂ = 0 := by simpa [initArrangement] using hf₂
        omega
      face_sign_cov := fun τ _ ↦ ⟨0, by simp [initArrangement], funext fun i ↦ Fin.elim0 i⟩
      edge_geom := fun e he ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · refine ⟨?_, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, EdgeDirOK]; linarith
          · intro q hq
            simp only [initArrangement, onOpenSeg, List.getElem_toArray,
              List.getElem_cons_zero] at hq ⊢
            obtain ⟨t, ht0, ht1, rfl⟩ := hq
            refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, fun i ↦ Fin.elim0 i⟩
        · refine ⟨?_, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, EdgeDirOK]; linarith
          · intro q hq
            simp only [initArrangement, onOpenSeg, List.getElem_toArray, List.getElem_cons_succ,
              List.getElem_cons_zero] at hq ⊢
            obtain ⟨t, ht0, ht1, rfl⟩ := hq
            refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, fun i ↦ Fin.elim0 i⟩
        · refine ⟨?_, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, EdgeDirOK]; linarith
          · intro q hq
            simp only [initArrangement, onOpenSeg, List.getElem_toArray, List.getElem_cons_succ,
              List.getElem_cons_zero] at hq ⊢
            obtain ⟨t, ht0, ht1, rfl⟩ := hq
            refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, fun i ↦ Fin.elim0 i⟩
        · refine ⟨?_, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, closedBox]; constructor <;> linarith
          · simp [initArrangement, EdgeDirOK]; linarith
          · intro q hq
            simp only [initArrangement, onOpenSeg, List.getElem_toArray, List.getElem_cons_succ,
              List.getElem_cons_zero] at hq ⊢
            obtain ⟨t, ht0, ht1, rfl⟩ := hq
            refine ⟨⟨by ring, by nlinarith, by nlinarith⟩, fun i ↦ Fin.elim0 i⟩
      edge_twin := fun e he ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [TwinOK, initArrangement]
      leftWall_ok :=
        { ne_nil := by simp [initArrangement]
          nodup := by simp [initArrangement]
          mem_ok := fun e he ↦ by
            simp only [initArrangement, List.mem_singleton] at he
            subst he; exact ⟨by simp [initArrangement], rfl⟩
          first_start := by simp [getEdge, initArrangement]
          last_end := by simp [getEdge, initArrangement]
          chain := fun k hk ↦ by simp [initArrangement] at hk }
      leftWall_len := by simp [initArrangement]
      leftWall_cov := fun e he htag ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [initArrangement] at htag ⊢
      rightWall_ok :=
        { ne_nil := by simp [initArrangement]
          nodup := by simp [initArrangement]
          mem_ok := fun e he ↦ by
            simp only [initArrangement, List.mem_singleton] at he
            subst he; exact ⟨by simp [initArrangement], rfl⟩
          first_start := by simp [getEdge, initArrangement]
          last_end := by simp [getEdge, initArrangement]
          chain := fun k hk ↦ by simp [initArrangement] at hk }
      rightWall_len := by simp [initArrangement]
      rightWall_cov := fun e he htag ↦ by
        have he4 : e < 4 := by simpa [initArrangement] using he
        have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [initArrangement] at htag ⊢
      topWall_ok := ⟨by simp [initArrangement], rfl, rfl, rfl⟩
      botWall_ok := ⟨by simp [initArrangement], rfl, rfl, rfl⟩ }

/-- Size and empty-refinement properties of `initArrangement box`. -/
theorem initArrangement_props (box : BoundingBox) :
    (initArrangement box).faces.size = 1 ∧
    (initArrangement box).edges.size = 4 ∧
    (∀ e < (initArrangement box).edges.size, (getEdge (initArrangement box) e).nextSub = none) ∧
    (∀ e < (initArrangement box).edges.size,
      (getEdge (initArrangement box) e).splitBy = none) := by
  refine ⟨by simp [initArrangement], by simp [initArrangement], ?_, ?_⟩ <;>
  · intro e he
    have he4 : e < 4 := by simpa [initArrangement] using he
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [getEdge, initArrangement]

end Papers.arxiv_2401_02897
