module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02424.TypeBMahonian
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Ring

/-!
# Type-$B$ North–East Lattice Paths and the Bijection with Signed Permutations

This module formalizes the lattice-path interpretation of Mahonian numbers of type $B$ from
Section 3.3 and the area weight $\omega t(P)$ from
Section 4.2 of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`):

- North–East unit steps `NEStep`, lattice paths `GridPath y₀ n k`, vertex traces
  `GridPath.vertices`, levelwise North-step counts `GridPath.northCountAt`, heights
  `GridPath.heightAfterEast`, and type-$B$ vertical-step bounds `GridPath.IsTypeBBounded` /
  `TypeBLatticePath n k` ($\mathcal{P}^B_{n, k}$).
- Area weight `GridPath.boxesAboveSet`, `GridPath.weight`, and the weighted-level identity
  `GridPath.weight_eq_sum : P.weight = ∑ j : Fin n, (j.1 + 1) * P.northCountAt (j.1 + 1)`.
- Level-count equivalence `typeBLatticePathEquivVec`, the paper's explicit step-by-step path-to-
  permutation builder `pathStepNorth` / `pathBuildFromVec` (following the proof of Theorem
  `\label{thib}` and Figure `\label{fg3}`), the bijection `signedPermTypeBInvEquivLatticePath`
  between `{π : SignedPerm n // typeBInv π = k}` and `TypeBLatticePath n k`, and Theorem
  `\label{thib}` (`card_typeBLatticePath_eq_typeBMahonian`).
- Concrete witnesses `figFgfPath` (Figure `\label{fgf}` / `\label{fg3}`) and `figFg1Path`
  (Figure `\label{fg1}`), including verification that `pathBuildFromVec` maps `figFgfPath` to
  `longestTypeBElem 3` (`[-1, -2, -3]`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`):
- Section 3.3 (`\label{fgf}`, lines 700–722): `NEStep`, `GridPath`, `TypeBLatticePath`,
  `ofNorthCounts`, `typeBLatticePathEquivVec`, `figFgfPath`.
- Theorem `\label{thib}` and Figure `\label{fg3}` (lines 727–784): `pathStepNorth`,
  `pathBuildFromVec`, `signedPermTypeBInvEquivLatticePath`,
  `card_typeBLatticePath_eq_typeBMahonian`, `figFg3_spec`.
- Section 4.2 area weight (`\label{fg1}`, lines 1070–1115): `GridPath.boxesAboveSet`,
  `GridPath.weight`, `GridPath.weight_eq_sum`, `sum_typeBLatticePath_weight_eq_sum_vec`,
  `figFg1Path`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

/-! ### 1. North–East Lattice Paths (`GridPath` & `TypeBLatticePath`) -/

/-- A unit step of a North–East lattice path on `ℕ × ℕ`: `.east` advances horizontally by `(1, 0)`
and `.north` advances vertically by `(0, 1)`. -/
inductive NEStep
  | east
  | north
  deriving DecidableEq, Repr

/-- Finite enumeration of the two unit lattice-path steps `.east` and `.north`. -/
instance instFintypeNEStep : Fintype NEStep where
  elems := {.east, .north}
  complete s := by cases s <;> simp

namespace NEStep

@[simp]
theorem count_east_add_count_north (l : List NEStep) :
    l.count .east + l.count .north = l.length := by
  induction l with
  | nil => simp
  | cons s tl ih =>
    cases s <;> simp <;> omega

/-- The sequence of lattice points visited starting at `p` and following `l` step by step. -/
@[expose] def scanVertices : ℕ × ℕ → List NEStep → List (ℕ × ℕ)
  | p, [] => [p]
  | (x, y), .east :: s => (x, y) :: scanVertices (x + 1, y) s
  | (x, y), .north :: s => (x, y) :: scanVertices (x, y + 1) s

@[simp]
theorem length_scanVertices (p : ℕ × ℕ) (l : List NEStep) :
    (scanVertices p l).length = l.length + 1 := by
  induction l generalizing p with
  | nil => rfl
  | cons s tl ih =>
    rcases p with ⟨x, y⟩
    cases s <;> simp [scanVertices, ih]

theorem getElem_scanVertices (p : ℕ × ℕ) (l : List NEStep) (i : ℕ) (hi : i < l.length + 1) :
    (scanVertices p l)[i]'(by simpa using hi) =
      (p.1 + (l.take i).count .east, p.2 + (l.take i).count .north) := by
  induction l generalizing p i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [scanVertices]
  | cons s tl ih =>
    rcases p with ⟨x, y⟩
    cases i with
    | zero =>
      cases s <;> simp [scanVertices]
    | succ i =>
      have hi' : i < tl.length + 1 := by simpa using hi
      cases s with
      | east =>
        simp only [scanVertices, List.getElem_cons_succ, ih (x + 1, y) i hi', List.take_succ_cons,
          List.count_cons_self, List.count_cons_of_ne (by decide : NEStep.east ≠ .north)]
        ext <;> simp; omega
      | north =>
        simp only [scanVertices, List.getElem_cons_succ, ih (x, y + 1) i hi', List.take_succ_cons,
          List.count_cons_self, List.count_cons_of_ne (by decide : NEStep.north ≠ .east)]
        ext <;> simp; omega

/-- Number of `.north` steps in `l` occurring on the `j`-th vertical line (after exactly `j`
preceding `.east` steps). -/
@[expose] def northCountAt : List NEStep → ℕ → ℕ
  | [], _ => 0
  | .north :: s, 0 => northCountAt s 0 + 1
  | .north :: s, j + 1 => northCountAt s (j + 1)
  | .east :: _, 0 => 0
  | .east :: s, j + 1 => northCountAt s j

@[simp]
theorem northCountAt_nil (j : ℕ) : northCountAt [] j = 0 := by rfl

@[simp]
theorem northCountAt_north_zero (s : List NEStep) :
    northCountAt (.north :: s) 0 = northCountAt s 0 + 1 := by rfl

@[simp]
theorem northCountAt_north_succ (s : List NEStep) (j : ℕ) :
    northCountAt (.north :: s) (j + 1) = northCountAt s (j + 1) := by rfl

@[simp]
theorem northCountAt_east_zero (s : List NEStep) :
    northCountAt (.east :: s) 0 = 0 := by rfl

@[simp]
theorem northCountAt_east_succ (s : List NEStep) (j : ℕ) :
    northCountAt (.east :: s) (j + 1) = northCountAt s j := by rfl

theorem northCountAt_eq_zero_of_gt {l : List NEStep} {j : ℕ} (hj : l.count .east < j) :
    northCountAt l j = 0 := by
  induction l generalizing j with
  | nil => rfl
  | cons s tl ih =>
    cases s with
    | north =>
      cases j with
      | zero => simp at hj
      | succ j => exact ih (by simpa using hj)
    | east =>
      cases j with
      | zero => rfl
      | succ j => exact ih (by simpa using hj)

theorem sum_northCountAt (l : List NEStep) :
    ∑ j ∈ Finset.range (l.count .east + 1), northCountAt l j = l.count .north := by
  induction l with
  | nil => simp
  | cons s tl ih =>
    cases s with
    | north =>
      rw [List.count_cons_of_ne (by decide : NEStep.north ≠ .east), List.count_cons_self,
        Finset.sum_range_succ']
      rw [Finset.sum_range_succ'] at ih
      simp only [northCountAt_north_succ, northCountAt_north_zero]
      omega
    | east =>
      rw [List.count_cons_self, List.count_cons_of_ne (by decide : NEStep.east ≠ .north),
        Finset.sum_range_succ']
      simp [ih]

/-- Canonical step list having `n` `.east` steps and `c i` `.north` steps on vertical line `i`
for each `i : Fin (n + 1)`. -/
@[expose] def stepsOfLevelCounts : (n : ℕ) → (Fin (n + 1) → ℕ) → List NEStep
  | 0, c => List.replicate (c 0) .north
  | n + 1, c => List.replicate (c 0) .north ++ .east :: stepsOfLevelCounts n (c ∘ Fin.succ)

@[simp]
theorem count_east_stepsOfLevelCounts (n : ℕ) (c : Fin (n + 1) → ℕ) :
    (stepsOfLevelCounts n c).count .east = n := by
  induction n with
  | zero => simp [stepsOfLevelCounts, List.count_replicate]
  | succ n ih => simp [stepsOfLevelCounts, List.count_replicate, ih]

@[simp]
theorem count_north_stepsOfLevelCounts (n : ℕ) (c : Fin (n + 1) → ℕ) :
    (stepsOfLevelCounts n c).count .north = ∑ i : Fin (n + 1), c i := by
  induction n with
  | zero => simp [stepsOfLevelCounts]
  | succ n ih => simp [stepsOfLevelCounts, ih, Fin.sum_univ_succ]

@[simp]
theorem northCountAt_replicate_north_append_zero (m : ℕ) (s : List NEStep) :
    northCountAt (List.replicate m .north ++ s) 0 = m + northCountAt s 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, ih]
    omega

@[simp]
theorem northCountAt_replicate_north_append_succ (m : ℕ) (s : List NEStep) (j : ℕ) :
    northCountAt (List.replicate m .north ++ s) (j + 1) = northCountAt s (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

@[simp]
theorem northCountAt_stepsOfLevelCounts (n : ℕ) (c : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    northCountAt (stepsOfLevelCounts n c) i.1 = c i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by
      ext
      omega
    simpa [stepsOfLevelCounts] using northCountAt_replicate_north_append_zero (c 0) []
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp [stepsOfLevelCounts]
    · intro j
      simpa [stepsOfLevelCounts] using ih (c ∘ Fin.succ) j

theorem stepsOfLevelCounts_northCountAt (l : List NEStep) :
    stepsOfLevelCounts (l.count .east) (fun i ↦ northCountAt l i.1) = l := by
  induction l with
  | nil => simp [stepsOfLevelCounts]
  | cons s tl ih =>
    cases s with
    | north =>
      have hcnt : (NEStep.north :: tl).count .east = tl.count .east := by simp
      rw [hcnt]
      generalize hm : tl.count .east = m at ih ⊢
      cases m with
      | zero =>
        simp only [stepsOfLevelCounts, Fin.val_zero, northCountAt_north_zero, List.replicate_succ]
        exact congrArg (NEStep.north :: ·) ih
      | succ n =>
        simp only [stepsOfLevelCounts, Fin.val_zero, northCountAt_north_zero, List.replicate_succ,
          List.cons_append]
        have hcomp : ((fun i : Fin (n + 2) ↦ northCountAt (.north :: tl) i.1) ∘ Fin.succ) =
            ((fun i : Fin (n + 2) ↦ northCountAt tl i.1) ∘ Fin.succ) := by
          funext j; simp
        rw [hcomp]
        exact congrArg (NEStep.north :: ·) ih
    | east =>
      have hcnt : (NEStep.east :: tl).count .east = tl.count .east + 1 := by simp
      rw [hcnt]
      simp only [stepsOfLevelCounts, Fin.val_zero, northCountAt_east_zero, List.replicate_zero,
        List.nil_append]
      have hcomp : ((fun i : Fin (tl.count .east + 2) ↦ northCountAt (.east :: tl) i.1) ∘
          Fin.succ) = fun i : Fin (tl.count .east + 1) ↦ northCountAt tl i.1 := by
        funext j; simp
      rw [hcomp, ih]

end NEStep

/-- A North–East lattice path on `ℕ × ℕ` starting at `(0, y₀)` and ending at `(n, y₀ + k)`,
consisting of `n` East steps and `k` North steps. -/
@[ext]
structure GridPath (y₀ n k : ℕ) where
  /-- The ordered sequence of unit East and North steps forming the path. -/
  steps : List NEStep
  /-- The path contains exactly `n` East steps. -/
  count_east : steps.count .east = n
  /-- The path contains exactly `k` North steps. -/
  count_north : steps.count .north = k
  deriving DecidableEq, Repr

namespace GridPath

@[simp]
theorem count_east_steps {y₀ n k : ℕ} (P : GridPath y₀ n k) : P.steps.count .east = n :=
  P.count_east

@[simp]
theorem count_north_steps {y₀ n k : ℕ} (P : GridPath y₀ n k) : P.steps.count .north = k :=
  P.count_north

@[simp]
theorem length_steps {y₀ n k : ℕ} (P : GridPath y₀ n k) : P.steps.length = n + k := by
  rw [← NEStep.count_east_add_count_north, P.count_east, P.count_north]

/-- Equivalence between `GridPath y₀ n k` and step functions `Fin (n + k) → NEStep` with `n` East
steps and `k` North steps. -/
def equivStepFn (y₀ n k : ℕ) :
    GridPath y₀ n k ≃
      {f : Fin (n + k) → NEStep //
        (List.ofFn f).count .east = n ∧ (List.ofFn f).count .north = k} where
  toFun P :=
    ⟨fun i ↦ P.steps[i.1]'(by simp), by
      have hfn : (List.ofFn fun i : Fin (n + k) ↦ P.steps[i.1]'(by simp)) = P.steps :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      simp [hfn]⟩
  invFun f := ⟨List.ofFn f.1, f.2.1, f.2.2⟩
  left_inv P := by
    ext1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  right_inv f := by
    ext i
    simp

/-- Finite enumeration of North–East lattice paths from `(0, y₀)` to `(n, y₀ + k)`. -/
instance instFintype (y₀ n k : ℕ) : Fintype (GridPath y₀ n k) :=
  Fintype.ofEquiv _ (equivStepFn y₀ n k).symm

/-- The list of `(n + k + 1)` lattice vertices visited by `P`, from `(0, y₀)` to `(n, y₀ + k)`. -/
@[expose] def vertices {y₀ n k : ℕ} (P : GridPath y₀ n k) : List (ℕ × ℕ) :=
  NEStep.scanVertices (0, y₀) P.steps

theorem vertices_def {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.vertices = NEStep.scanVertices (0, y₀) P.steps := by rfl

@[simp]
theorem length_vertices {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.vertices.length = n + k + 1 := by
  simp [vertices]

theorem getElem_vertices {y₀ n k : ℕ} (P : GridPath y₀ n k) (i : ℕ) (hi : i < n + k + 1) :
    P.vertices[i]'(by simpa using hi) =
      ((P.steps.take i).count .east, y₀ + (P.steps.take i).count .north) := by
  simpa [vertices] using NEStep.getElem_scanVertices (0, y₀) P.steps i (by simpa using hi)

@[simp]
theorem vertices_zero {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.vertices[0]'(by simp) = (0, y₀) := by
  simp [getElem_vertices]

@[simp]
theorem vertices_last {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.vertices[n + k]'(by simp) = (n, y₀ + k) := by
  rw [getElem_vertices _ _ (by omega)]
  have htake : P.steps.take (n + k) = P.steps := List.take_of_length_le (by simp)
  simp [htake]

/-- Number of North steps taken by `P` on vertical line `x = j` (after `j` East steps). -/
@[expose] def northCountAt {y₀ n k : ℕ} (P : GridPath y₀ n k) (j : ℕ) : ℕ :=
  NEStep.northCountAt P.steps j

theorem northCountAt_def {y₀ n k : ℕ} (P : GridPath y₀ n k) (j : ℕ) :
    P.northCountAt j = NEStep.northCountAt P.steps j := by rfl

theorem northCountAt_eq_zero_of_gt {y₀ n k : ℕ} (P : GridPath y₀ n k) {j : ℕ} (hj : n < j) :
    P.northCountAt j = 0 :=
  NEStep.northCountAt_eq_zero_of_gt (by simpa using hj)

theorem sum_northCountAt {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    ∑ j ∈ Finset.range (n + 1), P.northCountAt j = k := by
  simpa [northCountAt, P.count_east, P.count_north] using NEStep.sum_northCountAt P.steps

theorem sum_fin_northCountAt {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    ∑ i : Fin (n + 1), P.northCountAt i.1 = k := by
  rw [Fin.sum_univ_eq_sum_range]
  exact P.sum_northCountAt

theorem sum_northCountAt_succ_of_zero {y₀ n k : ℕ} {P : GridPath y₀ n k}
    (h0 : P.northCountAt 0 = 0) :
    ∑ j : Fin n, P.northCountAt (j.1 + 1) = k := by
  have h := P.sum_fin_northCountAt
  rw [Fin.sum_univ_succ, Fin.val_zero, h0, zero_add] at h
  exact h

/-- Height (`y`-coordinate) of `P` immediately after its `j`-th East step (`y₀` for `j = 0`). -/
@[expose] def heightAfterEast {y₀ n k : ℕ} (P : GridPath y₀ n k) (j : ℕ) : ℕ :=
  y₀ + ∑ i ∈ Finset.range j, P.northCountAt i

theorem heightAfterEast_def {y₀ n k : ℕ} (P : GridPath y₀ n k) (j : ℕ) :
    P.heightAfterEast j = y₀ + ∑ i ∈ Finset.range j, P.northCountAt i := by rfl

@[simp]
theorem heightAfterEast_zero {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.heightAfterEast 0 = y₀ := by
  simp [heightAfterEast]

@[simp]
theorem heightAfterEast_succ {y₀ n k : ℕ} (P : GridPath y₀ n k) (j : ℕ) :
    P.heightAfterEast (j + 1) = P.heightAfterEast j + P.northCountAt j := by
  simp [heightAfterEast, Finset.sum_range_succ, Nat.add_assoc]

theorem heightAfterEast_succ_last {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.heightAfterEast (n + 1) = y₀ + k := by
  simp [heightAfterEast, P.sum_northCountAt]

/-- Type `B` vertical-step bound on `P`: zero North steps on `x = 0` and at most `2 * j + 1`
North steps on vertical line `x = j + 1` for each `j : Fin n`. -/
@[expose] def IsTypeBBounded {y₀ n k : ℕ} (P : GridPath y₀ n k) : Prop :=
  P.northCountAt 0 = 0 ∧ ∀ j : Fin n, P.northCountAt (j.1 + 1) ≤ 2 * j.1 + 1

@[simp, grind =]
theorem isTypeBBounded_iff {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.IsTypeBBounded ↔
      P.northCountAt 0 = 0 ∧ ∀ j : Fin n, P.northCountAt (j.1 + 1) ≤ 2 * j.1 + 1 := by
  rfl

/-- Decidability of the type `B` vertical-step bound on `GridPath y₀ n k`. -/
instance instDecidablePredIsTypeBBounded (y₀ n k : ℕ) :
    DecidablePred (@IsTypeBBounded y₀ n k) :=
  fun P ↦ inferInstanceAs (Decidable (P.northCountAt 0 = 0 ∧ _))

/-- The finite set of unit boxes `(c, r)` in `[0, n] × [y₀, y₀ + k]` lying above and to the left
of `P`, i.e., those columns `c` and rows `r` where `P` reaches the `(c + 1)`-th vertical line at
height at most `y₀ + r`. -/
@[expose] def boxesAboveSet {y₀ n k : ℕ} (P : GridPath y₀ n k) : Finset (Fin n × Fin k) :=
  Finset.univ.filter fun b ↦ P.heightAfterEast (b.1.1 + 1) ≤ y₀ + b.2.1

theorem boxesAboveSet_def {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.boxesAboveSet = Finset.univ.filter fun b ↦ P.heightAfterEast (b.1.1 + 1) ≤ y₀ + b.2.1 := by
  rfl

@[simp, grind =]
theorem mem_boxesAboveSet {y₀ n k : ℕ} {P : GridPath y₀ n k} {b : Fin n × Fin k} :
    b ∈ P.boxesAboveSet ↔ P.heightAfterEast (b.1.1 + 1) ≤ y₀ + b.2.1 := by
  simp [boxesAboveSet]

theorem mem_boxesAboveSet_iff_sum_le {y₀ n k : ℕ} {P : GridPath y₀ n k} {c : Fin n} {r : Fin k} :
    (c, r) ∈ P.boxesAboveSet ↔ ∑ i ∈ Finset.range (c.1 + 1), P.northCountAt i ≤ r.1 := by
  simp [heightAfterEast]

/-- The area weight `ωt(P)` of a lattice path `P`, defined as the cardinality of the set of unit
boxes in `[0, n] × [y₀, y₀ + k]` lying above and to the left of `P`. -/
@[expose] def weight {y₀ n k : ℕ} (P : GridPath y₀ n k) : ℕ :=
  #(P.boxesAboveSet)

theorem weight_def {y₀ n k : ℕ} (P : GridPath y₀ n k) : P.weight = #(P.boxesAboveSet) := by rfl

private theorem card_fin_ge {k a : ℕ} (_ha : a ≤ k) :
    #{r : Fin k | a ≤ r.1} = k - a := by
  have himg :
      (Finset.univ.filter (fun r : Fin k ↦ a ≤ r.1)).map Fin.valEmbedding = Finset.Ico a k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, r.2⟩
    · rintro ⟨ham, hmk⟩
      exact ⟨⟨m, hmk⟩, ham, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, himg, Nat.card_Ico]

private theorem sum_range_succ_eq_add_sum_lt {n : ℕ} (f : ℕ → ℕ) :
    ∀ m ≤ n,
      ∑ i ∈ Finset.range (m + 1), f i =
        f 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), f (j.1 + 1)
  | 0, _ => by simp
  | m + 1, hm => by
    have hm' : m ≤ n := by omega
    rw [Finset.sum_range_succ, sum_range_succ_eq_add_sum_lt f m hm']
    let idx : Fin n := ⟨m, hm⟩
    have hfilt :
        Finset.univ.filter (fun j : Fin n ↦ j.1 < m + 1) =
          insert idx (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr hlt
        · left
          ext
          exact heq
      · rintro (rfl | hlt)
        · simp [idx]
        · omega
    rw [hfilt, Finset.sum_insert (by simp [idx])]
    dsimp [idx]
    omega

private theorem sum_range_sub_eq_sum_fin {n : ℕ} (f : ℕ → ℕ) (c : Fin n) :
    (∑ i ∈ Finset.range (n + 1), f i) - (∑ i ∈ Finset.range (c.1 + 1), f i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ c ≤ j), f (j.1 + 1) := by
  have hn := sum_range_succ_eq_add_sum_lt (n := n) f n le_rfl
  have hc := sum_range_succ_eq_add_sum_lt (n := n) f c.1 (le_of_lt c.2)
  have huniv :
      Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j
    simp
  have hnot :
      Finset.univ.filter (fun j : Fin n ↦ j.1 < c.1) =
        Finset.univ.filter (fun j : Fin n ↦ ¬ c ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def]
  rw [huniv] at hn
  rw [hnot] at hc
  have hpart :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j ↦ c ≤ j) (f := fun j ↦ f (j.1 + 1))
  omega

/-- The grid-box weight `P.weight` equals `∑ j : Fin n, (j + 1) * P.northCountAt (j + 1)`: each
North step on vertical line `x = j + 1` bounds `j + 1` unit boxes to its left in its row, while
North steps on `x = 0` bound `0` columns to their left. -/
theorem weight_eq_sum {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    P.weight = ∑ j : Fin n, (j.1 + 1) * P.northCountAt (j.1 + 1) := by
  rw [weight, boxesAboveSet]
  have hprod :
      #(Finset.univ.filter fun b : Fin n × Fin k ↦ P.heightAfterEast (b.1.1 + 1) ≤ y₀ + b.2.1) =
        ∑ c : Fin n, #{r : Fin k | ∑ i ∈ Finset.range (c.1 + 1), P.northCountAt i ≤ r.1} := by
    rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [heightAfterEast]
  rw [hprod]
  have hcol : ∀ c : Fin n,
      #{r : Fin k | ∑ i ∈ Finset.range (c.1 + 1), P.northCountAt i ≤ r.1} =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ c ≤ j), P.northCountAt (j.1 + 1) := by
    intro c
    have hle : ∑ i ∈ Finset.range (c.1 + 1), P.northCountAt i ≤ k :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans P.sum_northCountAt.le
    rw [card_fin_ge hle]
    have hsub := sum_range_sub_eq_sum_fin P.northCountAt c
    rw [P.sum_northCountAt] at hsub
    exact hsub
  simp_rw [hcol, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hIic : Finset.univ.filter (fun c : Fin n ↦ c ≤ j) = Finset.Iic j := by
    ext c
    simp
  rw [hIic, Fin.card_Iic]

/-- Construct a `GridPath y₀ n k` from its vector of North-step counts on all `n + 1` vertical
lines `0, 1, ..., n`. -/
@[expose] def ofLevelCounts (y₀ : ℕ) {n k : ℕ} (c : Fin (n + 1) → ℕ) (hc : ∑ i, c i = k) :
    GridPath y₀ n k where
  steps := NEStep.stepsOfLevelCounts n c
  count_east := NEStep.count_east_stepsOfLevelCounts n c
  count_north := (NEStep.count_north_stepsOfLevelCounts n c).trans hc

@[simp]
theorem northCountAt_ofLevelCounts (y₀ : ℕ) {n k : ℕ} (c : Fin (n + 1) → ℕ) (hc : ∑ i, c i = k)
    (i : Fin (n + 1)) :
    (ofLevelCounts y₀ c hc).northCountAt i.1 = c i :=
  NEStep.northCountAt_stepsOfLevelCounts n c i

@[simp]
theorem ofLevelCounts_northCountAt {y₀ n k : ℕ} (P : GridPath y₀ n k) :
    ofLevelCounts y₀ (fun i ↦ P.northCountAt i.1) P.sum_fin_northCountAt = P := by
  obtain ⟨steps, rfl, rfl⟩ := P
  ext1
  exact NEStep.stepsOfLevelCounts_northCountAt steps

end GridPath

/-- The set `𝒫^B_{n, k}` of type `B` lattice paths from `(0, 0)` to `(n, k)` taking `0` North steps
at `x = 0` and at most `2 * j - 1` North steps on vertical line `x = j` for `1 ≤ j ≤ n`. -/
abbrev TypeBLatticePath (n k : ℕ) :=
  {P : GridPath 0 n k // P.IsTypeBBounded}

/-- Construct a `GridPath y₀ n k` having `0` North steps at `x = 0` and `c j` North steps on
vertical line `x = j + 1` for each `j : Fin n`. -/
@[expose] def ofNorthCounts (y₀ : ℕ) {n k : ℕ} (c : Fin n → ℕ) (hc : ∑ j, c j = k) :
    GridPath y₀ n k :=
  GridPath.ofLevelCounts y₀ (Fin.cons 0 c) (by simp [Fin.sum_univ_succ, hc])

@[simp]
theorem northCountAt_ofNorthCounts_zero (y₀ : ℕ) {n k : ℕ} (c : Fin n → ℕ) (hc : ∑ j, c j = k) :
    (ofNorthCounts y₀ c hc).northCountAt 0 = 0 := by
  simpa [ofNorthCounts] using
    GridPath.northCountAt_ofLevelCounts y₀ (Fin.cons 0 c) (by simp [Fin.sum_univ_succ, hc]) 0

@[simp]
theorem northCountAt_ofNorthCounts_succ (y₀ : ℕ) {n k : ℕ} (c : Fin n → ℕ) (hc : ∑ j, c j = k)
    (j : Fin n) :
    (ofNorthCounts y₀ c hc).northCountAt (j.1 + 1) = c j := by
  simpa [ofNorthCounts] using
    GridPath.northCountAt_ofLevelCounts y₀ (Fin.cons 0 c) (by simp [Fin.sum_univ_succ, hc]) j.succ

theorem isTypeBBounded_ofNorthCounts (y₀ : ℕ) {n k : ℕ} (c : Fin n → ℕ) (hc : ∑ j, c j = k) :
    (ofNorthCounts y₀ c hc).IsTypeBBounded ↔ ∀ j : Fin n, c j ≤ 2 * j.1 + 1 := by
  simp [GridPath.IsTypeBBounded, northCountAt_ofNorthCounts_zero]

/-- Equivalence between `TypeBLatticePath n k` and bounded level-count vectors
`v : (j : Fin n) → Fin (2 * j.1 + 2)` summing to `k`. -/
@[expose] def typeBLatticePathEquivVec (n k : ℕ) :
    TypeBLatticePath n k ≃ {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k} where
  toFun P :=
    ⟨fun j ↦ ⟨P.1.northCountAt (j.1 + 1), Nat.lt_succ_of_le (P.2.2 j)⟩,
      P.1.sum_northCountAt_succ_of_zero P.2.1⟩
  invFun v :=
    ⟨ofNorthCounts 0 (fun j ↦ (v.1 j).1) v.2, by
      rw [isTypeBBounded_ofNorthCounts]
      intro j
      exact Nat.le_of_lt_succ (v.1 j).2⟩
  left_inv P := by
    ext1
    have hcons :
        Fin.cons 0 (fun j : Fin n ↦ P.1.northCountAt (j.1 + 1)) =
          fun i ↦ P.1.northCountAt i.1 := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [P.2.1]
      · intro j
        simp
    simp [ofNorthCounts, hcons]
  right_inv v := by
    ext j
    simp

@[simp]
theorem typeBLatticePathEquivVec_apply_val {n k : ℕ} (P : TypeBLatticePath n k) (j : Fin n) :
    ((typeBLatticePathEquivVec n k P).1 j).1 = P.1.northCountAt (j.1 + 1) := by rfl

@[simp]
theorem northCountAt_typeBLatticePathEquivVec_symm_zero {n k : ℕ}
    (v : {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k}) :
    ((typeBLatticePathEquivVec n k).symm v).1.northCountAt 0 = 0 :=
  northCountAt_ofNorthCounts_zero 0 (fun j ↦ (v.1 j).1) v.2

@[simp]
theorem northCountAt_typeBLatticePathEquivVec_symm_succ {n k : ℕ}
    (v : {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k}) (j : Fin n) :
    ((typeBLatticePathEquivVec n k).symm v).1.northCountAt (j.1 + 1) = (v.1 j).1 :=
  northCountAt_ofNorthCounts_succ 0 (fun j ↦ (v.1 j).1) v.2 j

private lemma sum_range_two_mul_add_one : ∀ d : ℕ, ∑ i ∈ Finset.range d, (2 * i + 1) = d ^ 2
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_one d]
    ring

/-- Every `P : TypeBLatticePath n k` satisfies `k ≤ n ^ 2`. -/
theorem TypeBLatticePath.le_sq {n k : ℕ} (P : TypeBLatticePath n k) : k ≤ n ^ 2 := by
  rw [← P.1.sum_northCountAt_succ_of_zero P.2.1]
  calc
    ∑ j : Fin n, P.1.northCountAt (j.1 + 1) ≤ ∑ j : Fin n, (2 * j.1 + 1) :=
      Finset.sum_le_sum fun j _ ↦ P.2.2 j
    _ = ∑ i ∈ Finset.range n, (2 * i + 1) := Fin.sum_univ_eq_sum_range (fun i ↦ 2 * i + 1) n
    _ = n ^ 2 := sum_range_two_mul_add_one n

/-! ### 2. Bijection with `I_B(n, k)` and Step-by-Step Construction -/

/-- Exact bijection between signed permutations in `SignedPerm n` with `typeBInv π = k` and
type-$B$ lattice paths `TypeBLatticePath n k` ($\mathcal{P}^B_{n, k}$), identifying
`typeBInvAtPos π j` with the number of North steps on vertical line `x = j + 1`. -/
def signedPermTypeBInvEquivLatticePath (n k : ℕ) :
    {π : SignedPerm n // typeBInv π = k} ≃ TypeBLatticePath n k :=
  let e1 : {π : SignedPerm n // typeBInv π = k} ≃
      {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k} :=
    Equiv.subtypeEquiv (typeBInvTableEquiv n) fun π ↦ by
      simp [typeBInv_def]
  e1.trans (typeBLatticePathEquivVec n k).symm

@[simp]
theorem northCountAt_signedPermTypeBInvEquivLatticePath {n k : ℕ}
    (π : {π : SignedPerm n // typeBInv π = k}) (j : Fin n) :
    (signedPermTypeBInvEquivLatticePath n k π).1.northCountAt (j.1 + 1) =
      typeBInvAtPos π.1 j := by
  simp [signedPermTypeBInvEquivLatticePath]

@[simp]
theorem typeBInvAtPos_signedPermTypeBInvEquivLatticePath_symm {n k : ℕ}
    (P : TypeBLatticePath n k) (j : Fin n) :
    typeBInvAtPos ((signedPermTypeBInvEquivLatticePath n k).symm P).1 j =
      P.1.northCountAt (j.1 + 1) := by
  simp [signedPermTypeBInvEquivLatticePath]

/-- The Mahonian number of type $B$ counts type-$B$ North–East lattice paths from `(0, 0)` to
`(n, k)`: $i_B(n, k) = |\mathcal{P}^B_{n, k}|$. -/
theorem card_typeBLatticePath_eq_typeBMahonian (n k : ℕ) :
    Fintype.card (TypeBLatticePath n k) = typeBMahonian n k := by
  rw [← Fintype.card_congr (signedPermTypeBInvEquivLatticePath n k),
    typeBMahonian_def, typeBInvSet_def, Fintype.card_subtype]
  congr 1
  ext π
  simp

/-- One North step of the constructive path-to-permutation builder: given `π : SignedPerm (m + 1)`,
advances `typeBInvAtPos π (Fin.last m)` by `1` while preserving `deleteLast π`:
- if `π(m + 1) = 1` (positive, value `0`), negates the last sign to `-1`;
- if `π(m + 1) > 1` (positive, value `p > 0`), swaps unsigned values `p` and `p - 1` while keeping
  every coordinate's sign fixed;
- if `π(m + 1) < 0` with `|π(m + 1)| < m + 1`, swaps unsigned values `p` and `p + 1` while keeping
  every coordinate's sign fixed. -/
@[expose] def pathStepNorth {m : ℕ} (π : SignedPerm (m + 1)) : SignedPerm (m + 1) :=
  let p := π.perm (Fin.last m)
  if π.sign (Fin.last m) = false then
    if h0 : p.1 = 0 then
      ⟨π.perm, Function.update π.sign (Fin.last m) true⟩
    else
      ⟨Equiv.swap ⟨p.1 - 1, by omega⟩ p * π.perm, π.sign⟩
  else
    if hlast : p.1 = m then
      π
    else
      ⟨Equiv.swap ⟨p.1 + 1, by omega⟩ p * π.perm, π.sign⟩

/-- `pathStepNorth` preserves `deleteLast π` for every signed permutation `π`. -/
theorem deleteLast_pathStepNorth {m : ℕ} (π : SignedPerm (m + 1)) :
    deleteLast (pathStepNorth π) = deleteLast π := by
  unfold pathStepNorth
  dsimp only
  split_ifs with hs hp0 hplast
  · apply SignedPerm.ext
    · refine Equiv.Perm.ext fun i ↦ Fin.succAbove_right_injective (p := π.perm (Fin.last m)) ?_
      have h1 := succAbove_deleteLast_perm
        (⟨π.perm, Function.update π.sign (Fin.last m) true⟩ : SignedPerm (m + 1)) i
      have h2 := succAbove_deleteLast_perm π i
      exact h1.trans h2.symm
    · funext i
      simp [deleteLast_sign, Fin.castSucc_ne_last]
  · let p := π.perm (Fin.last m)
    let q : Fin (m + 1) := ⟨p.1 - 1, by omega⟩
    apply SignedPerm.ext
    · refine Equiv.Perm.ext fun i ↦ Fin.succAbove_right_injective (p := q) ?_
      have hperm_last : (Equiv.swap q p * π.perm) (Fin.last m) = q := by
        simp [Equiv.Perm.mul_apply, p]
      have hsucc := succAbove_deleteLast_perm
        (⟨Equiv.swap q p * π.perm, π.sign⟩ : SignedPerm (m + 1)) i
      dsimp only at hsucc
      rw [hperm_last] at hsucc
      rw [hsucc, Equiv.Perm.mul_apply]
      have hi_ne : π.perm i.castSucc ≠ p := fun h ↦
        Fin.castSucc_ne_last i (π.perm.injective h)
      have hi_eq := succAbove_deleteLast_perm π i
      change p.succAbove ((deleteLast π).perm i) = π.perm i.castSucc at hi_eq
      by_cases hqi : π.perm i.castSucc = q
      · rw [hqi, Equiv.swap_apply_left]
        have hval_del : ((deleteLast π).perm i).1 = q.1 := by
          have hsc : p.succAbove ((deleteLast π).perm i) = q := hi_eq.trans hqi
          by_cases hcmp : ((deleteLast π).perm i).castSucc < p
          · rw [Fin.succAbove_of_castSucc_lt _ _ hcmp] at hsc
            exact congrArg Fin.val hsc
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hcmp)] at hsc
            have hge_val : p.1 ≤ ((deleteLast π).perm i).1 := not_lt.mp hcmp
            have := congrArg Fin.val hsc
            simp [q] at this; omega
        have hle_q : q ≤ ((deleteLast π).perm i).castSucc := by
          rw [Fin.le_def, Fin.val_castSucc, hval_del]
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q]
        apply Fin.ext
        simp only [Fin.val_succ, hval_del, q]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hqi hi_ne, ← hi_eq]
        by_cases hcmp : ((deleteLast π).perm i).castSucc < p
        · rw [Fin.succAbove_of_castSucc_lt _ _ hcmp]
          have hltq : ((deleteLast π).perm i).castSucc < q := by
            have hne_q : ((deleteLast π).perm i).castSucc ≠ q := by
              intro h; apply hqi; rw [← hi_eq, Fin.succAbove_of_castSucc_lt _ _ hcmp, h]
            have h1 : ((deleteLast π).perm i).1 < p.1 := hcmp
            have h2 : ((deleteLast π).perm i).1 ≠ p.1 - 1 := fun h ↦ hne_q (Fin.ext h)
            rw [Fin.lt_def, Fin.val_castSucc]; dsimp [q]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hltq]
        · have hge_p : p ≤ ((deleteLast π).perm i).castSucc := not_lt.mp hcmp
          have hge_q : q ≤ ((deleteLast π).perm i).castSucc := by
            have hge_val : p.1 ≤ ((deleteLast π).perm i).1 := hge_p
            rw [Fin.le_def, Fin.val_castSucc]; dsimp [q]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge_p, Fin.succAbove_of_le_castSucc _ _ hge_q]
    · funext i
      simp [deleteLast_sign]
  · rfl
  · let p := π.perm (Fin.last m)
    let hp_lt := p.isLt
    let q : Fin (m + 1) := ⟨p.1 + 1, by omega⟩
    apply SignedPerm.ext
    · refine Equiv.Perm.ext fun i ↦ Fin.succAbove_right_injective (p := q) ?_
      have hperm_last : (Equiv.swap q p * π.perm) (Fin.last m) = q := by
        simp [Equiv.Perm.mul_apply, p]
      have hsucc := succAbove_deleteLast_perm
        (⟨Equiv.swap q p * π.perm, π.sign⟩ : SignedPerm (m + 1)) i
      dsimp only at hsucc
      rw [hperm_last] at hsucc
      rw [hsucc, Equiv.Perm.mul_apply]
      have hi_ne : π.perm i.castSucc ≠ p := fun h ↦
        Fin.castSucc_ne_last i (π.perm.injective h)
      have hi_eq := succAbove_deleteLast_perm π i
      change p.succAbove ((deleteLast π).perm i) = π.perm i.castSucc at hi_eq
      by_cases hqi : π.perm i.castSucc = q
      · rw [hqi, Equiv.swap_apply_left]
        have hval_del : ((deleteLast π).perm i).1 = p.1 := by
          have hsc : p.succAbove ((deleteLast π).perm i) = q := hi_eq.trans hqi
          by_cases hcmp : ((deleteLast π).perm i).castSucc < p
          · rw [Fin.succAbove_of_castSucc_lt _ _ hcmp] at hsc
            have hlt_val : ((deleteLast π).perm i).1 < p.1 := hcmp
            have := congrArg Fin.val hsc; simp [q] at this; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hcmp)] at hsc
            have := congrArg Fin.val hsc; simp [q] at this; omega
        have hlt_q : ((deleteLast π).perm i).castSucc < q := by
          rw [Fin.lt_def, Fin.val_castSucc, hval_del]; dsimp [q]; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q]
        apply Fin.ext
        simp [hval_del]
      · rw [Equiv.swap_apply_of_ne_of_ne hqi hi_ne, ← hi_eq]
        by_cases hcmp : ((deleteLast π).perm i).castSucc < p
        · have hlt_q : ((deleteLast π).perm i).castSucc < q := by
            have hcmp_val : ((deleteLast π).perm i).1 < p.1 := hcmp
            rw [Fin.lt_def, Fin.val_castSucc]; dsimp [q]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hcmp, Fin.succAbove_of_castSucc_lt _ _ hlt_q]
        · have hge_p : p ≤ ((deleteLast π).perm i).castSucc := not_lt.mp hcmp
          have hne_p : ((deleteLast π).perm i).1 ≠ p.1 := by
            intro h; apply hqi
            rw [← hi_eq, Fin.succAbove_of_le_castSucc _ _ hge_p]
            ext; simp [q, h]
          have hge_q : q ≤ ((deleteLast π).perm i).castSucc := by
            have hge_val : p.1 ≤ ((deleteLast π).perm i).1 := hge_p
            rw [Fin.le_def, Fin.val_castSucc]; dsimp [q]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge_p, Fin.succAbove_of_le_castSucc _ _ hge_q]
    · funext i
      simp [deleteLast_sign]

/-- Each North step increments the last-coordinate type-$B$ inversion count by `1` whenever
`typeBInvAtPos π (Fin.last m) < 2 * m + 1`. -/
theorem typeBInvAtPos_last_pathStepNorth {m : ℕ} {π : SignedPerm (m + 1)}
    (h : typeBInvAtPos π (Fin.last m) < 2 * m + 1) :
    typeBInvAtPos (pathStepNorth π) (Fin.last m) = typeBInvAtPos π (Fin.last m) + 1 := by
  rw [typeBInvAtPos_last] at h ⊢
  rw [typeBInvAtPos_last]
  unfold pathStepNorth
  dsimp only
  cases hs : π.sign (Fin.last m)
  · rw [hs] at h
    simp only [↓reduceIte] at h ⊢
    by_cases hp0 : (π.perm (Fin.last m)).1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte, hs, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hp := (π.perm (Fin.last m)).isLt
      change m - ((π.perm (Fin.last m)).1 - 1) = m - (π.perm (Fin.last m)).1 + 1
      omega
  · rw [hs] at h
    simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
    have hplast : (π.perm (Fin.last m)).1 ≠ m := by omega
    simp only [hplast, ↓reduceDIte, hs, Bool.true_eq_false, ↓reduceIte,
      Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    change m + 1 + ((π.perm (Fin.last m)).1 + 1) = m + 1 + (π.perm (Fin.last m)).1 + 1
    omega

/-- Each North step increments `typeBInv` by `1` whenever
`typeBInvAtPos π (Fin.last m) < 2 * m + 1`. -/
theorem typeBInv_pathStepNorth {m : ℕ} {π : SignedPerm (m + 1)}
    (h : typeBInvAtPos π (Fin.last m) < 2 * m + 1) :
    typeBInv (pathStepNorth π) = typeBInv π + 1 := by
  rw [typeBInv_eq_deleteLast_add, deleteLast_pathStepNorth, typeBInvAtPos_last_pathStepNorth h,
    typeBInv_eq_deleteLast_add]
  omega

/-- Iterative step-by-step builder from a bounded level-count vector
`v : (j : Fin n) → Fin (2 * j + 2)`: at each East step `j`, appends `+(j + 1)` via
`embedCastSucc` and applies `pathStepNorth` `(v j).1` times. -/
@[expose] def pathBuildFromVec : (n : ℕ) → ((j : Fin n) → Fin (2 * j.1 + 2)) → SignedPerm n
  | 0, _ => 1
  | d + 1, v =>
    pathStepNorth^[ (v (Fin.last d)).1 ]
      (embedCastSucc (pathBuildFromVec d (fun i ↦ v i.castSucc)))

private lemma deleteLast_iter_pathStepNorth {m : ℕ} (r : ℕ) (π : SignedPerm (m + 1)) :
    deleteLast (pathStepNorth^[r] π) = deleteLast π := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', deleteLast_pathStepNorth, ih]

private lemma typeBInvAtPos_last_iter_pathStepNorth {m : ℕ} (π : SignedPerm (m + 1))
    (h0 : typeBInvAtPos π (Fin.last m) = 0) :
    ∀ r ≤ 2 * m + 1, typeBInvAtPos (pathStepNorth^[r] π) (Fin.last m) = r
  | 0, _ => h0
  | r + 1, hr => by
    rw [Function.iterate_succ_apply']
    have ih := typeBInvAtPos_last_iter_pathStepNorth π h0 r (by omega)
    rw [typeBInvAtPos_last_pathStepNorth (by omega), ih]

/-- The step-by-step path builder `pathBuildFromVec` agrees identically with the inverse of
`typeBInvTableEquiv` (and hence with `(signedPermTypeBInvEquivLatticePath n k).symm`). -/
theorem pathBuildFromVec_eq_typeBInvTableEquiv_symm :
    ∀ (n : ℕ) (v : (j : Fin n) → Fin (2 * j.1 + 2)),
      pathBuildFromVec n v = (typeBInvTableEquiv n).symm v
  | 0, v => SignedPerm.ext (Equiv.Perm.ext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
  | d + 1, v => by
    apply (typeBInvTableEquiv (d + 1)).injective
    funext m
    apply Fin.ext
    rw [typeBInvTableEquiv_apply_val, Equiv.apply_symm_apply]
    simp only [pathBuildFromVec]
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · have h0 : typeBInvAtPos (embedCastSucc (pathBuildFromVec d fun i ↦ v i.castSucc))
          (Fin.last d) = 0 := by
        rw [typeBInvAtPos_last, embedCastSucc_sign_last, embedCastSucc_perm_last]
        simp
      exact typeBInvAtPos_last_iter_pathStepNorth _ h0 (v (Fin.last d)).1
        (Nat.le_of_lt_succ (v (Fin.last d)).2)
    · rw [← typeBInvAtPos_deleteLast, deleteLast_iter_pathStepNorth, deleteLast_embedCastSucc,
        pathBuildFromVec_eq_typeBInvTableEquiv_symm d (fun j ↦ v j.castSucc),
        typeBInvAtPos_typeBInvTableEquiv_symm]

/-! ### 3. Weight Enumerator over `TypeBLatticePath` and Worked Figures -/

/-- Weight-enumerator identity identifying the sum of `f P.1.weight` over `TypeBLatticePath n k`
with the sum over bounded level-count vectors `v` of `f (∑ j, (j + 1) * v j)`. -/
theorem sum_typeBLatticePath_weight_eq_sum_vec {M : Type*} [AddCommMonoid M]
    (n k : ℕ) (f : ℕ → M) :
    (∑ P : TypeBLatticePath n k, f P.1.weight) =
      ∑ v : {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k},
        f (∑ j : Fin n, (j.1 + 1) * (v.1 j).1) := by
  rw [← Equiv.sum_comp (typeBLatticePathEquivVec n k).symm]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg f ?_
  rw [GridPath.weight_eq_sum]
  simp

/-- The lattice path `P ∈ 𝒫^B_{3, 9}` from `(0, 0)` to `(3, 9)` taking `1`, `3`, and `5` North
steps at levels `1`, `2`, and `3` respectively (corresponding to `[-1, -2, -3] ∈ I_B(3, 9)`). -/
@[expose] def figFgfPath : TypeBLatticePath 3 9 :=
  ⟨⟨[.east, .north, .east, .north, .north, .north, .east, .north, .north, .north, .north, .north],
      by decide, by decide⟩,
    by decide⟩

/-- Level counts and weight of `figFgfPath`. -/
theorem figFgfPath_spec :
    figFgfPath.1.northCountAt 1 = 1 ∧
      figFgfPath.1.northCountAt 2 = 3 ∧
      figFgfPath.1.northCountAt 3 = 5 ∧
      figFgfPath.1.weight = 22 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [GridPath.weight_eq_sum]
  decide

/-- Verification that `signedPermTypeBInvEquivLatticePath 3 9` maps the longest element
`[-1, -2, -3]` (`longestTypeBElem 3`) to `figFgfPath`, and `pathBuildFromVec` recovers
`longestTypeBElem 3` from `figFgfPath`'s level counts `(1, 3, 5)`. -/
theorem figFg3_spec :
    signedPermTypeBInvEquivLatticePath 3 9 ⟨longestTypeBElem 3, by simp⟩ = figFgfPath ∧
      pathBuildFromVec 3 (typeBLatticePathEquivVec 3 9 figFgfPath).1 = longestTypeBElem 3 := by
  have h1 : signedPermTypeBInvEquivLatticePath 3 9 ⟨longestTypeBElem 3, by simp⟩ = figFgfPath := by
    apply (typeBLatticePathEquivVec 3 9).injective
    ext j
    simp only [typeBLatticePathEquivVec_apply_val, northCountAt_signedPermTypeBInvEquivLatticePath,
      typeBInvAtPos_longestTypeBElem]
    fin_cases j <;> decide
  refine ⟨h1, ?_⟩
  rw [pathBuildFromVec_eq_typeBInvTableEquiv_symm, ← h1]
  have h2 : (typeBLatticePathEquivVec 3 9
      (signedPermTypeBInvEquivLatticePath 3 9 ⟨longestTypeBElem 3, by simp⟩)).1 =
      typeBInvTableEquiv 3 (longestTypeBElem 3) := by
    funext j; apply Fin.ext
    simp [typeBLatticePathEquivVec_apply_val, northCountAt_signedPermTypeBInvEquivLatticePath]
  rw [h2, Equiv.symm_apply_apply]

/-- The lattice path `P ∈ 𝒫^B_{3, 6}` taking `1`, `2`, and `3` North steps at levels `1`, `2`,
and `3` respectively, with grid-box weight `1 * 1 + 2 * 2 + 3 * 3 = 14`. -/
@[expose] def figFg1Path : TypeBLatticePath 3 6 :=
  ⟨⟨[.east, .north, .east, .north, .north, .east, .north, .north, .north],
      by decide, by decide⟩,
    by decide⟩

/-- Verification that `figFg1Path` has weight `14`. -/
theorem figFg1Path_weight : figFg1Path.1.weight = 14 := by
  decide

end Papers.arxiv_2408_02424
