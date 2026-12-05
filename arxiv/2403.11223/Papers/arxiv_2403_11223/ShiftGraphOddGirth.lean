module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "Obligatory hypergraphs",
   arXiv:2403.11223, https://arxiv.org/abs/2403.11223v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2403_11223.Defs

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Shift Graphs on Linear Orders, Odd Girth, and Uncountable Chromatic Number

This module formalizes the Erdős–Hajnal shift graph construction on arbitrary linear orders for
Christian Reiher's *"Obligatory hypergraphs"* (`arXiv:2403.11223v1`), establishing both its large
odd girth and its uncountable cardinal chromatic number on sufficiently large linear orders:

1. **Shift graph on a linear order** (`ShiftDir`, `ShiftAdj`, `shiftGraph`): for `k : ℕ` and a
   linearly ordered type `α`, the vertices of `shiftGraph k α` are the strictly increasing tuples
   `{x : Fin k → α // StrictMono x}`, with `x` and `y` adjacent when `x ≠ y` and one tuple shifts
   into the other (`y (j + 1) = x j` for all `j < k - 1`, or `x (j + 1) = y j` for all
   `j < k - 1`).
2. **Odd-walk and odd-girth lower bound** (`shiftGraph_odd_walk_length_ge`,
   `shiftGraph_no_odd_cycle_lt`, `two_mul_add_one_le_eoddGirth_shiftGraph`,
   `shiftGraph_isBipartite_of_odd_le`): for `1 ≤ k`, every closed walk of odd length in
   `shiftGraph k α` has length at least `2 * k + 1`, proved by walk reversal and cyclic rotation
   to minimum cumulative shift height. Consequently, every finite induced subgraph of
   `shiftGraph k α` on at most `2 * k` vertices is bipartite.
3. **Countable-color Erdős–Rado theorem and uncountable chromatic number**
   (`erdos_rado_countable`, `aleph_one_le_chromaticNumber_shiftGraph`): if
   `Order.succ (Cardinal.beth r) ≤ #α`, every `ℕ`-coloring of the `(r + 1)`-element subsets of `α`
   admits a monochromatic subset of cardinality at least `ℵ₁`. Applying this at `r = k - 1` shows
   that `ℵ₁ ≤ cardinalChromaticNumber (shiftGraph k α).toHypergraph` whenever `1 ≤ k` and
   `Order.succ (Cardinal.beth ↑(k - 1)) ≤ #α`.

## Main declarations

- `Papers.arxiv_2403_11223.ShiftDir`, `Papers.arxiv_2403_11223.ShiftAdj`,
  `Papers.arxiv_2403_11223.shiftGraph`
- `Papers.arxiv_2403_11223.shiftGraph_odd_walk_length_ge`,
  `Papers.arxiv_2403_11223.shiftGraph_no_odd_cycle_lt`,
  `Papers.arxiv_2403_11223.two_mul_add_one_le_eoddGirth_shiftGraph`,
  `Papers.arxiv_2403_11223.shiftGraph_isBipartite_of_odd_le`
- `Papers.arxiv_2403_11223.erdos_rado_countable`,
  `Papers.arxiv_2403_11223.aleph_one_le_chromaticNumber_shiftGraph`

## Source correspondence

- `main.tex` L344–349 (`Theorem thm:11`, Erdős–Hajnal shift-graph
  ingredient showing non-bipartite finite graphs are not obligatory): `shiftGraph`,
  `shiftGraph_odd_walk_length_ge`, `erdos_rado_countable`,
  `aleph_one_le_chromaticNumber_shiftGraph`.

## Formalization Notes

None.
-/

public section

open Cardinal Order Ordinal Set SimpleGraph
open scoped Cardinal Hypergraph

namespace Papers.arxiv_2403_11223

/-! ### 1. Shift Graph on Strictly Increasing Tuples -/

section ShiftGraphDef

/-- Edge orientation in the shift graph: `.up` shifts coordinates forward (`y (j + 1) = x j`),
whereas `.down` shifts coordinates backward (`x (j + 1) = y j`). -/
inductive ShiftDir : Type
  | up
  | down
  deriving DecidableEq, Repr

private def ShiftDir.flip : ShiftDir → ShiftDir
  | .up => .down
  | .down => .up

private def IsShiftStep {k : ℕ} {α : Type*} [LinearOrder α]
    (d : ShiftDir) (x y : {x : Fin k → α // StrictMono x}) : Prop :=
  match d with
  | .up => ∀ j : Fin (k - 1), y.1 ⟨j.1 + 1, by omega⟩ = x.1 ⟨j.1, by omega⟩
  | .down => ∀ j : Fin (k - 1), x.1 ⟨j.1 + 1, by omega⟩ = y.1 ⟨j.1, by omega⟩

private lemma isShiftStep_flip {k : ℕ} {α : Type*} [LinearOrder α]
    (d : ShiftDir) (x y : {x : Fin k → α // StrictMono x}) :
    IsShiftStep d.flip y x ↔ IsShiftStep d x y := by
  cases d <;> rfl

/-- Shift-graph adjacency on strictly increasing `k`-tuples in a linear order `α`: `x` and `y` are
adjacent when `x ≠ y` and there is a direction `d : ShiftDir` witnessing either
`∀ j : Fin (k - 1), y (j + 1) = x j` (`.up`) or `∀ j : Fin (k - 1), x (j + 1) = y j` (`.down`). -/
@[expose] def ShiftAdj (k : ℕ) {α : Type*} [LinearOrder α]
    (x y : {x : Fin k → α // StrictMono x}) : Prop :=
  x ≠ y ∧ ∃ d : ShiftDir, match d with
    | .up => ∀ j : Fin (k - 1), y.1 ⟨j.1 + 1, by omega⟩ = x.1 ⟨j.1, by omega⟩
    | .down => ∀ j : Fin (k - 1), x.1 ⟨j.1 + 1, by omega⟩ = y.1 ⟨j.1, by omega⟩

/-- Definitional unfolding of `ShiftAdj`. -/
theorem shiftAdj_def (k : ℕ) {α : Type*} [LinearOrder α]
    (x y : {x : Fin k → α // StrictMono x}) :
    ShiftAdj k x y =
      (x ≠ y ∧ ∃ d : ShiftDir, match d with
        | .up => ∀ j : Fin (k - 1), y.1 ⟨j.1 + 1, by omega⟩ = x.1 ⟨j.1, by omega⟩
        | .down => ∀ j : Fin (k - 1), x.1 ⟨j.1 + 1, by omega⟩ = y.1 ⟨j.1, by omega⟩) := rfl

@[simp, grind =]
theorem shiftAdj_iff {k : ℕ} {α : Type*} [LinearOrder α]
    {x y : {x : Fin k → α // StrictMono x}} :
    ShiftAdj k x y ↔
      x ≠ y ∧ ∃ d : ShiftDir, match d with
        | .up => ∀ j : Fin (k - 1), y.1 ⟨j.1 + 1, by omega⟩ = x.1 ⟨j.1, by omega⟩
        | .down => ∀ j : Fin (k - 1), x.1 ⟨j.1 + 1, by omega⟩ = y.1 ⟨j.1, by omega⟩ := Iff.rfl

/-- For `2 ≤ k`, any shift witness automatically forces `x ≠ y` by strict monotonicity. -/
theorem shiftAdj_iff_of_two_le {k : ℕ} {α : Type*} [LinearOrder α] (hk : 2 ≤ k)
    {x y : {x : Fin k → α // StrictMono x}} :
    ShiftAdj k x y ↔ ∃ d : ShiftDir, match d with
      | .up => ∀ j : Fin (k - 1), y.1 ⟨j.1 + 1, by omega⟩ = x.1 ⟨j.1, by omega⟩
      | .down => ∀ j : Fin (k - 1), x.1 ⟨j.1 + 1, by omega⟩ = y.1 ⟨j.1, by omega⟩ := by
  refine ⟨fun h ↦ h.2, fun ⟨d, hd⟩ ↦ ⟨?_, d, hd⟩⟩
  rintro rfl
  have hlt : x.1 ⟨0, by omega⟩ < x.1 ⟨1, by omega⟩ := x.2 (Fin.mk_lt_mk.mpr (by omega))
  cases d with
  | up => exact hlt.ne (hd ⟨0, by omega⟩).symm
  | down => exact hlt.ne (hd ⟨0, by omega⟩).symm

/-- Symmetry of `ShiftAdj`, swapping `.up` and `.down`. -/
theorem ShiftAdj.symm {k : ℕ} {α : Type*} [LinearOrder α]
    {x y : {x : Fin k → α // StrictMono x}} (h : ShiftAdj k x y) : ShiftAdj k y x := by
  obtain ⟨hne, d, hd⟩ := h
  exact ⟨hne.symm, d.flip, (isShiftStep_flip d x y).mpr hd⟩

/-- Irreflexivity of `ShiftAdj`. -/
theorem ShiftAdj.ne {k : ℕ} {α : Type*} [LinearOrder α]
    {x y : {x : Fin k → α // StrictMono x}} (h : ShiftAdj k x y) : x ≠ y :=
  h.1

/-- The Erdős–Hajnal shift graph on strictly increasing `k`-tuples in a linear order `α`. -/
@[expose] def shiftGraph (k : ℕ) (α : Type*) [LinearOrder α] :
    SimpleGraph {x : Fin k → α // StrictMono x} where
  Adj := ShiftAdj k
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional unfolding of `shiftGraph`. -/
theorem shiftGraph_def (k : ℕ) (α : Type*) [LinearOrder α] :
    shiftGraph k α =
      { Adj := ShiftAdj k
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := rfl

@[simp, grind =]
theorem shiftGraph_adj {k : ℕ} {α : Type*} [LinearOrder α]
    {x y : {x : Fin k → α // StrictMono x}} :
    (shiftGraph k α).Adj x y ↔ ShiftAdj k x y := Iff.rfl

end ShiftGraphDef

/-! ### 2. Odd-Walk Lower Bound and Odd Girth of `shiftGraph` -/

section OddGirth

private def stepSign : ShiftDir → ℤ
  | .up => 1
  | .down => -1

private lemma stepSign_flip (d : ShiftDir) : stepSign d.flip = -stepSign d := by
  cases d <;> rfl

private def shiftHeight (dir : ℕ → ShiftDir) : ℕ → ℤ
  | 0 => 0
  | i + 1 => shiftHeight dir i + stepSign (dir i)

private lemma shiftHeight_parity (dir : ℕ → ShiftDir) :
    ∀ n : ℕ, (shiftHeight dir n + (n : ℤ)) % 2 = 0
  | 0 => rfl
  | n + 1 => by
      have ih := shiftHeight_parity dir n
      simp only [shiftHeight, Nat.cast_add, Nat.cast_one]
      cases dir n <;> simp only [stepSign] <;> omega

private lemma shiftHeight_ne_zero_of_odd (dir : ℕ → ShiftDir) {L : ℕ} (hodd : Odd L) :
    shiftHeight dir L ≠ 0 := by
  obtain ⟨m, rfl⟩ := hodd
  have hp := shiftHeight_parity dir (2 * m + 1)
  omega

private lemma shiftHeight_rev (dir : ℕ → ShiftDir) (L : ℕ) :
    ∀ n ≤ L, shiftHeight (fun i ↦ (dir (L - 1 - i)).flip) n =
      shiftHeight dir (L - n) - shiftHeight dir L
  | 0, _ => by simp [shiftHeight]
  | n + 1, hn => by
      have ih := shiftHeight_rev dir L n (by omega)
      have hsub : L - n = (L - 1 - n) + 1 := by omega
      have hsub' : L - (n + 1) = L - 1 - n := by omega
      simp only [shiftHeight, ih, stepSign_flip]
      rw [hsub', hsub, shiftHeight]
      omega

private lemma shiftHeight_rot (dir : ℕ → ShiftDir) {L m : ℕ} (hm : m < L) :
    ∀ n ≤ L, shiftHeight (fun i ↦ dir ((m + i) % L)) n =
      if m + n ≤ L then shiftHeight dir (m + n) - shiftHeight dir m
      else shiftHeight dir L + shiftHeight dir (m + n - L) - shiftHeight dir m
  | 0, _ => by
      simp [shiftHeight, hm.le]
  | n + 1, hn => by
      have ih := shiftHeight_rot dir hm n (by omega)
      rw [shiftHeight, ih]
      by_cases h1 : m + (n + 1) ≤ L
      · have h0 : m + n ≤ L := by omega
        have hmod : (m + n) % L = m + n := Nat.mod_eq_of_lt (by omega)
        have hsh : shiftHeight dir (m + (n + 1)) =
            shiftHeight dir (m + n) + stepSign (dir (m + n)) := by
          rw [show m + (n + 1) = (m + n) + 1 by omega, shiftHeight]
        rw [hmod]
        split_ifs
        omega
      · by_cases h2 : m + n ≤ L
        · have heq : m + n = L := by omega
          have hmod : (m + n) % L = 0 := by rw [heq, Nat.mod_self]
          have hdiff : m + (n + 1) - L = 1 := by omega
          have hsh1 : shiftHeight dir 1 = stepSign (dir 0) := by simp [shiftHeight]
          rw [hmod]
          split_ifs
          rw [heq, hdiff, hsh1]
          omega
        · have hlt2 : m + n - L < L := by omega
          have hmod : (m + n) % L = m + n - L := by
            conv_lhs => rw [show m + n = (m + n - L) + L by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          have hsh : shiftHeight dir (m + (n + 1) - L) =
              shiftHeight dir (m + n - L) + stepSign (dir (m + n - L)) := by
            rw [show m + (n + 1) - L = (m + n - L) + 1 by omega, shiftHeight]
          rw [hmod]
          split_ifs
          omega

private lemma exists_nonneg_pos_shift_loop {k L : ℕ} {α : Type*} [LinearOrder α]
    (hodd : Odd L) (x : ℕ → {x : Fin k → α // StrictMono x}) (dir : ℕ → ShiftDir)
    (hclose : x L = x 0) (hstep : ∀ i < L, IsShiftStep (dir i) (x i) (x (i + 1))) :
    ∃ (x' : ℕ → {x : Fin k → α // StrictMono x}) (dir' : ℕ → ShiftDir),
      x' L = x' 0 ∧
      (∀ i < L, IsShiftStep (dir' i) (x' i) (x' (i + 1))) ∧
      (∀ i ≤ L, 0 ≤ shiftHeight dir' i) ∧
      1 ≤ shiftHeight dir' L := by
  have hLpos : 0 < L := hodd.pos
  have hwlog : ∃ (x₁ : ℕ → {x : Fin k → α // StrictMono x}) (dir₁ : ℕ → ShiftDir),
      x₁ L = x₁ 0 ∧ (∀ i < L, IsShiftStep (dir₁ i) (x₁ i) (x₁ (i + 1))) ∧
      1 ≤ shiftHeight dir₁ L := by
    have hne : shiftHeight dir L ≠ 0 := shiftHeight_ne_zero_of_odd dir hodd
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨fun i ↦ x (L - i), fun i ↦ (dir (L - 1 - i)).flip, ?_, ?_, ?_⟩
      · simp [hclose]
      · intro i hi
        dsimp only
        have h1 : L - i = (L - 1 - i) + 1 := by omega
        have h2 : L - (i + 1) = L - 1 - i := by omega
        rw [h1, h2, isShiftStep_flip]
        exact hstep (L - 1 - i) (by omega)
      · have hrev := shiftHeight_rev dir L L le_rfl
        simp only [Nat.sub_self, shiftHeight] at hrev
        omega
    · exact ⟨x, dir, hclose, hstep, by omega⟩
  obtain ⟨x₁, dir₁, hclose₁, hstep₁, hpos₁⟩ := hwlog
  obtain ⟨m, hm_mem, hm_min⟩ :=
    Finset.exists_min_image (Finset.range L) (shiftHeight dir₁) ⟨0, Finset.mem_range.mpr hLpos⟩
  have hm_lt : m < L := Finset.mem_range.mp hm_mem
  have hm_le_zero : shiftHeight dir₁ m ≤ 0 := by
    simpa [shiftHeight] using hm_min 0 (Finset.mem_range.mpr hLpos)
  refine ⟨fun i ↦ x₁ ((m + i) % L), fun i ↦ dir₁ ((m + i) % L), ?_, ?_, ?_, ?_⟩
  · simp [Nat.add_mod_right]
  · intro i _
    let r := (m + i) % L
    have hr_lt : r < L := Nat.mod_lt _ hLpos
    have hmod_succ : (m + (i + 1)) % L = (r + 1) % L := by
      have lhs_eq : (m + (i + 1)) % L = (r + 1 % L) % L := by
        rw [← Nat.add_assoc, Nat.add_mod]
      have rhs_eq : (r + 1) % L = (r + 1 % L) % L := by
        conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt]
      exact lhs_eq.trans rhs_eq.symm
    change IsShiftStep (dir₁ r) (x₁ r) (x₁ ((m + (i + 1)) % L))
    rw [hmod_succ]
    by_cases hr1 : r + 1 < L
    · rw [Nat.mod_eq_of_lt hr1]
      exact hstep₁ r hr_lt
    · have hr_eq : r + 1 = L := by omega
      rw [hr_eq, Nat.mod_self, ← hclose₁, ← hr_eq]
      exact hstep₁ r hr_lt
  · intro i hi
    rw [shiftHeight_rot dir₁ hm_lt i hi]
    split_ifs with hle
    · by_cases hlt : m + i < L
      · have := hm_min (m + i) (Finset.mem_range.mpr hlt)
        omega
      · have heq : m + i = L := by omega
        rw [heq]
        omega
    · have hlt : m + i - L < L := by omega
      have := hm_min (m + i - L) (Finset.mem_range.mpr hlt)
      omega
  · rw [shiftHeight_rot dir₁ hm_lt L le_rfl]
    split_ifs with hle
    · have hm0 : m = 0 := by omega
      subst hm0
      simpa [shiftHeight] using hpos₁
    · have hdiff : m + L - L = m := by omega
      rw [hdiff]
      omega

private lemma shift_loop_coord_eq_zero {k L : ℕ} {α : Type*} [LinearOrder α] (hk : 2 ≤ k)
    {x : ℕ → {x : Fin k → α // StrictMono x}} {dir : ℕ → ShiftDir}
    (hstep : ∀ i < L, IsShiftStep (dir i) (x i) (x (i + 1)))
    (hnonneg : ∀ i ≤ L, 0 ≤ shiftHeight dir i) :
    ∀ n, n ≤ L → ∀ (hbound : ∀ i ≤ n, (shiftHeight dir i).toNat < k),
      (x n).1 ⟨(shiftHeight dir n).toNat, hbound n le_rfl⟩ = (x 0).1 ⟨0, by omega⟩
  | 0, _, _ => by simp [shiftHeight]
  | n + 1, hn1, hbound => by
      have ih := shift_loop_coord_eq_zero hk hstep hnonneg n (by omega)
        (fun i hi ↦ hbound i (by omega))
      have h0 : 0 ≤ shiftHeight dir n := hnonneg n (by omega)
      have h1 : 0 ≤ shiftHeight dir (n + 1) := hnonneg (n + 1) hn1
      have hlt_n : (shiftHeight dir n).toNat < k := hbound n (by omega)
      have hlt_n1 : (shiftHeight dir (n + 1)).toNat < k := hbound (n + 1) le_rfl
      have hst := hstep n (by omega)
      have hsh : shiftHeight dir (n + 1) = shiftHeight dir n + stepSign (dir n) := rfl
      cases hd : dir n with
      | up =>
        rw [hd] at hst
        rw [hd, stepSign] at hsh
        have htoNat : (shiftHeight dir (n + 1)).toNat = (shiftHeight dir n).toNat + 1 := by omega
        have hj : (shiftHeight dir n).toNat < k - 1 := by omega
        have heq := hst ⟨(shiftHeight dir n).toNat, hj⟩
        have hfin : (⟨(shiftHeight dir (n + 1)).toNat, hlt_n1⟩ : Fin k) =
            ⟨(shiftHeight dir n).toNat + 1, by omega⟩ := Fin.ext htoNat
        rw [hfin, heq]
        exact ih
      | down =>
        rw [hd] at hst
        rw [hd, stepSign] at hsh
        have htoNat : (shiftHeight dir n).toNat = (shiftHeight dir (n + 1)).toNat + 1 := by omega
        have hj : (shiftHeight dir (n + 1)).toNat < k - 1 := by omega
        have heq := hst ⟨(shiftHeight dir (n + 1)).toNat, hj⟩
        have hfin : (⟨(shiftHeight dir n).toNat, hlt_n⟩ : Fin k) =
            ⟨(shiftHeight dir (n + 1)).toNat + 1, by omega⟩ := Fin.ext htoNat
        rw [← heq, ← hfin]
        exact ih

private lemma shiftHeight_toNat_le (dir : ℕ → ShiftDir) :
    ∀ n : ℕ, (shiftHeight dir n).toNat ≤ n
  | 0 => by simp [shiftHeight]
  | n + 1 => by
      have ih := shiftHeight_toNat_le dir n
      simp only [shiftHeight]
      cases dir n <;> simp only [stepSign] <;> omega

private lemma shift_loop_tail_le {k L r₀ : ℕ} {α : Type*} [LinearOrder α] (hk : 2 ≤ k)
    {x : ℕ → {x : Fin k → α // StrictMono x}} {dir : ℕ → ShiftDir}
    (hstep : ∀ i < L, IsShiftStep (dir i) (x i) (x (i + 1)))
    (hr₀ : r₀ ≤ L) (hrem : L - r₀ ≤ k - 1) :
    ∀ s, s ≤ L - r₀ → ∀ (j : ℕ) (hj : j ≤ k - 1 - s),
      (x (r₀ + s)).1 ⟨j, by omega⟩ ≤ (x r₀).1 ⟨k - 1, by omega⟩
  | 0, _, j, hj => by
      simp only [Nat.add_zero]
      exact (x r₀).2.monotone (Fin.mk_le_mk.mpr (by omega))
  | s + 1, hs1, j, hj => by
      have ih := shift_loop_tail_le hk hstep hr₀ hrem s (by omega)
      have hst := hstep (r₀ + s) (by omega)
      have hidx : r₀ + (s + 1) = r₀ + s + 1 := by omega
      rw [hidx]
      cases hd : dir (r₀ + s) with
      | up =>
        rw [hd] at hst
        have hlt : (x (r₀ + s + 1)).1 ⟨j, by omega⟩ < (x (r₀ + s + 1)).1 ⟨j + 1, by omega⟩ :=
          (x (r₀ + s + 1)).2 (Fin.mk_lt_mk.mpr (by omega))
        have heq : (x (r₀ + s + 1)).1 ⟨j + 1, by omega⟩ = (x (r₀ + s)).1 ⟨j, by omega⟩ :=
          hst ⟨j, by omega⟩
        exact (hlt.trans_eq heq).le.trans (ih j (by omega))
      | down =>
        rw [hd] at hst
        have heq : (x (r₀ + s)).1 ⟨j + 1, by omega⟩ = (x (r₀ + s + 1)).1 ⟨j, by omega⟩ :=
          hst ⟨j, by omega⟩
        exact heq.symm.le.trans (ih (j + 1) (by omega))

private lemma walk_to_shift_seq {k : ℕ} {α : Type*} [LinearOrder α]
    {u w : {x : Fin k → α // StrictMono x}} (p : (shiftGraph k α).Walk u w) :
    ∃ (x : ℕ → {x : Fin k → α // StrictMono x}) (dir : ℕ → ShiftDir),
      x 0 = u ∧ x p.length = w ∧ ∀ i < p.length, IsShiftStep (dir i) (x i) (x (i + 1)) := by
  induction p with
  | @nil v₀ => exact ⟨fun _ ↦ v₀, fun _ ↦ .up, rfl, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | @cons a b c hadj q ih =>
    obtain ⟨d₀, hd₀⟩ := hadj.2
    obtain ⟨x, dir, hx0, hxlen, hstep⟩ := ih
    refine ⟨fun i ↦ match i with | 0 => a | j + 1 => x j,
      fun i ↦ match i with | 0 => d₀ | j + 1 => dir j, rfl, hxlen, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change IsShiftStep d₀ a (x 0)
      rw [hx0]
      exact hd₀
    | succ j => exact hstep j (Nat.lt_of_succ_lt_succ hi)

/-- Every closed walk of odd length in `shiftGraph k α` (`1 ≤ k`) has length at least
`2 * k + 1`. -/
theorem shiftGraph_odd_walk_length_ge {k : ℕ} {α : Type*} [LinearOrder α] (hk : 1 ≤ k)
    {v : {x : Fin k → α // StrictMono x}} (p : (shiftGraph k α).Walk v v)
    (hodd : Odd p.length) : 2 * k + 1 ≤ p.length := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · cases p with
    | nil => simp at hodd
    | @cons _ b _ hadj q =>
      cases q with
      | nil => exact absurd rfl hadj.ne
      | @cons _ c _ _ q' =>
        simp only [Walk.length_cons] at hodd ⊢
        obtain ⟨m, hm⟩ := hodd
        omega
  · classical
    have hk2' : 2 ≤ k := hk2
    obtain ⟨x₀, dir₀, hx0, hxlen, hstep₀⟩ := walk_to_shift_seq p
    obtain ⟨x, dir, hclose, hstep, hnonneg, hposL⟩ :=
      exists_nonneg_pos_shift_loop hodd x₀ dir₀ (hxlen.trans hx0.symm) hstep₀
    set L := p.length
    by_contra! hlt_len
    obtain ⟨m_odd, hm_odd⟩ := hodd
    have hL_le : L ≤ 2 * k - 1 := by omega
    by_cases hcase1 : ∀ i ≤ L, (shiftHeight dir i).toNat < k
    · have hend := shift_loop_coord_eq_zero hk2' hstep hnonneg L le_rfl hcase1
      have hHL_pos : 0 < (shiftHeight dir L).toNat := by omega
      have hstrict : (x L).1 ⟨0, by omega⟩ < (x L).1 ⟨(shiftHeight dir L).toNat, hcase1 L le_rfl⟩ :=
        (x L).2 (Fin.mk_lt_mk.mpr hHL_pos)
      rw [hend, hclose] at hstrict
      exact lt_irrefl _ hstrict
    · push Not at hcase1
      have hr₀_spec := Nat.find_spec hcase1
      set r₀ := Nat.find hcase1 with hr₀_def
      obtain ⟨hr₀_le, hr₀_ge⟩ := hr₀_spec
      have hr₀_min : ∀ i < r₀, (shiftHeight dir i).toNat < k := fun i hi ↦ by
        by_contra! hge
        exact Nat.find_min hcase1 hi ⟨by omega, hge⟩
      have hr₀_pos : 1 ≤ r₀ := by
        by_contra! hr0
        have hr0' : r₀ = 0 := by omega
        have hge0 : k ≤ (shiftHeight dir 0).toNat := hr0' ▸ hr₀_ge
        simp only [shiftHeight, Int.toNat_zero] at hge0
        omega
      have hprev_lt : (shiftHeight dir (r₀ - 1)).toNat < k := hr₀_min (r₀ - 1) (by omega)
      have hstep_r₀ : r₀ = (r₀ - 1) + 1 := by omega
      have h0_prev : 0 ≤ shiftHeight dir (r₀ - 1) := hnonneg (r₀ - 1) (by omega)
      have h0_r₀ : 0 ≤ shiftHeight dir r₀ := hnonneg r₀ hr₀_le
      have hd_up : dir (r₀ - 1) = .up ∧ (shiftHeight dir (r₀ - 1)).toNat = k - 1 ∧
          (shiftHeight dir r₀).toNat = k := by
        have hsh : shiftHeight dir r₀ = shiftHeight dir (r₀ - 1) + stepSign (dir (r₀ - 1)) := by
          conv_lhs => rw [hstep_r₀, shiftHeight]
        cases hd : dir (r₀ - 1) with
        | up =>
          rw [hd, stepSign] at hsh
          exact ⟨rfl, by omega, by omega⟩
        | down =>
          rw [hd, stepSign] at hsh
          omega
      have hk_le_r₀ : k ≤ r₀ := by
        have := shiftHeight_toNat_le dir r₀
        omega
      have hrem : L - r₀ ≤ k - 1 := by omega
      have hprev_eq : (x (r₀ - 1)).1 ⟨k - 1, by omega⟩ = (x 0).1 ⟨0, by omega⟩ := by
        have heq := shift_loop_coord_eq_zero hk2' hstep hnonneg (r₀ - 1) (by omega)
          (fun i hi ↦ hr₀_min i (by omega))
        have hfin : (⟨(shiftHeight dir (r₀ - 1)).toNat, hprev_lt⟩ : Fin k) =
            ⟨k - 1, by omega⟩ := Fin.ext hd_up.2.1
        rwa [hfin] at heq
      have hr₀_lt_zero : (x r₀).1 ⟨k - 1, by omega⟩ < (x 0).1 ⟨0, by omega⟩ := by
        have hst := hstep (r₀ - 1) (by omega)
        rw [← hstep_r₀, hd_up.1] at hst
        have heq := hst ⟨k - 2, by omega⟩
        have hfin : (⟨k - 2 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at heq
        have hlt_prev : (x (r₀ - 1)).1 ⟨k - 2, by omega⟩ < (x (r₀ - 1)).1 ⟨k - 1, by omega⟩ :=
          (x (r₀ - 1)).2 (Fin.mk_lt_mk.mpr (by omega))
        exact heq.trans_lt (hlt_prev.trans_eq hprev_eq)
      have htail := shift_loop_tail_le hk2' hstep hr₀_le hrem (L - r₀) le_rfl 0 (by omega)
      have hadd : r₀ + (L - r₀) = L := by omega
      rw [hadd, hclose] at htail
      exact lt_irrefl _ (htail.trans_lt hr₀_lt_zero)

/-- For `1 ≤ k`, `shiftGraph k α` contains no odd cycle of length strictly less than
`2 * k + 1`. -/
theorem shiftGraph_no_odd_cycle_lt {k : ℕ} {α : Type*} [LinearOrder α] (hk : 1 ≤ k)
    {v : {x : Fin k → α // StrictMono x}} (c : (shiftGraph k α).Walk v v)
    (hodd : Odd c.length) : ¬ c.length < 2 * k + 1 :=
  not_lt.mpr (shiftGraph_odd_walk_length_ge hk c hodd)

/-- For `1 ≤ k`, the extended odd girth of `shiftGraph k α` is at least `2 * k + 1`. -/
theorem two_mul_add_one_le_eoddGirth_shiftGraph {k : ℕ} {α : Type*} [LinearOrder α] (hk : 1 ≤ k) :
    ((2 * k + 1 : ℕ) : ℕ∞) ≤ (shiftGraph k α).eoddGirth := by
  rw [SimpleGraph.le_eoddGirth]
  intro v w _ hodd
  exact ENat.natCast_le_natCast.mpr (shiftGraph_odd_walk_length_ge hk w hodd)

/-- Every finite induced subgraph of `shiftGraph k α` (`1 ≤ k`) on at most `2 * k` vertices is
bipartite. -/
theorem shiftGraph_isBipartite_of_odd_le {k : ℕ} {α : Type*} [LinearOrder α] (hk : 1 ≤ k)
    {s : Set {x : Fin k → α // StrictMono x}} [Finite s] (hs : s.ncard ≤ 2 * k) :
    ((shiftGraph k α).induce s).IsBipartite := by
  refine SimpleGraph.isBipartite_induce_of_ncard_lt_eoddGirth ?_
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hs)).trans_le
    (two_mul_add_one_le_eoddGirth_shiftGraph hk)

end OddGirth

/-! ### 3. Countable-Color Erdős–Rado Theorem and Uncountable Chromatic Number -/

section ErdosRado

universe u

private lemma card_fin_arrow_le {X : Type u} {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hX : #X ≤ θ) :
    ∀ m : ℕ, #(Fin m → X) ≤ θ
  | 0 => (Cardinal.mk_eq_one (Fin 0 → X)).trans_le (one_le_aleph0.trans hθ)
  | m + 1 => by
      let e : (Fin (m + 1) → X) ≃ X × (Fin m → X) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun _ ↦ rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact (mul_le_mul' hX (card_fin_arrow_le hθ hX m)).trans_eq (Cardinal.mul_eq_self hθ)

private lemma card_bounded_finset_arrow_nat_le {I : Type u} [LinearOrder I] {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) {γ : I} (hγ : #(Set.Iio γ) ≤ θ) (m : ℕ) :
    #({u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m} → ℕ) ≤ (2 : Cardinal.{u}) ^ θ := by
  have hsub : #{u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m} ≤ θ := by
    let f : {u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m} → (Fin m → Set.Iio γ) :=
      fun u i ↦ ⟨u.1.orderEmbOfFin u.2.2 i, u.2.1 _ (u.1.orderEmbOfFin_mem u.2.2 i)⟩
    have hinj : Function.Injective f := fun u₁ u₂ heq ↦ by
      have h1 : u₁.1.orderEmbOfFin u₁.2.2 = u₂.1.orderEmbOfFin u₂.2.2 :=
        DFunLike.ext _ _ fun i ↦ congrArg Subtype.val (congrFun heq i)
      exact Subtype.ext (by
        rw [← Finset.map_orderEmbOfFin_univ u₁.1 u₁.2.2,
          ← Finset.map_orderEmbOfFin_univ u₂.1 u₂.2.2, h1])
    exact (Cardinal.mk_le_of_injective hinj).trans (card_fin_arrow_le hθ hγ m)
  let e : ({u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m} → ℕ) ≃
      ({u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m} → ULift.{u} ℕ) :=
    Equiv.piCongrRight fun _ ↦ Equiv.ulift.symm
  simp only [Cardinal.mk_congr e, Cardinal.mk_arrow, Cardinal.mk_uLift, Cardinal.mk_nat,
    Cardinal.lift_aleph0, Cardinal.lift_id]
  calc (ℵ₀ : Cardinal.{u}) ^ #{u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = m}
      ≤ ℵ₀ ^ θ := Cardinal.power_le_power_left Cardinal.aleph0_ne_zero hsub
    _ ≤ ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) ^ θ :=
        Cardinal.power_le_power_right (Cardinal.cantor ℵ₀).le
    _ = 2 ^ (ℵ₀ * θ) := Cardinal.power_mul.symm
    _ = 2 ^ θ := by rw [Cardinal.mul_eq_right hθ hθ Cardinal.aleph0_ne_zero]

private lemma card_Iio_ord_toType_succ_le (θ : Cardinal.{u})
    (γ : (Order.succ θ).ord.ToType) : #(Set.Iio γ) ≤ θ := by
  let e := (Ordinal.ToType.mk (o := (Order.succ θ).ord)).symm
  have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio γ) ↦
      (⟨(e p.down.1).1, e.strictMono p.down.2⟩ : Set.Iio (e γ).1)) := fun _ _ h ↦
    ULift.ext (Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun q : Set.Iio (e γ).1 ↦ q.1) h))))
  exact Cardinal.lift_le.mp <| (Cardinal.mk_le_of_injective hinj).trans <|
    (Ordinal.cardinalMk_Iio (e γ).1).trans_le <|
      Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (e γ).2))

private lemma erdos_rado_step {T : Type u} [LinearOrder T] [WellFoundedLT T] {r : ℕ}
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hT : Order.succ ((2 : Cardinal.{u}) ^ θ) ≤ #T)
    (cT : {s : Finset T // s.card = r + 2} → ℕ) :
    ∃ (I : Type u) (b : I ↪ T) (c' : {u : Finset I // u.card = r + 1} → ℕ),
      #I = Order.succ θ ∧
      ∀ (s : Finset I) (hs : s.card = r + 2),
        ∃ (u : Finset I) (hu : u.card = r + 1), u ⊆ s ∧
          cT ⟨s.map b, by rw [Finset.card_map, hs]⟩ = c' ⟨u, hu⟩ := by
  classical
  let κ : Cardinal.{u} := Order.succ θ
  let I : Type u := κ.ord.ToType
  let Subsets (γ : I) : Type u := {u : Finset I // (∀ δ ∈ u, δ < γ) ∧ u.card = r + 1}
  let restrict {γ δ : I} (t : Subsets γ → ℕ) (h : δ < γ) : Subsets δ → ℕ :=
    fun u ↦ t ⟨u.1, ⟨fun ε hε ↦ (u.2.1 ε hε).trans h, u.2.2⟩⟩
  let setColor (S : Finset T) (z : T) : ℕ :=
    if hz : z ∉ S ∧ S.card = r + 1 then
      cT ⟨insert z S, by rw [Finset.card_insert_of_notMem hz.1, hz.2]⟩
    else 0
  let step : ∀ γ : I, (∀ δ : I, δ < γ → (Subsets δ → ℕ) → Option T) →
      (Subsets γ → ℕ) → Option T := fun γ rec t ↦
    let S : Set T := {x : T |
      (∀ (δ : I) (h : δ < γ), ∃ y : T, rec δ h (restrict t h) = some y ∧ y < x) ∧
      (∀ u : Subsets γ,
        setColor (u.1.attach.image fun ε ↦
          (rec ε.1 (u.2.1 ε.1 ε.2) (restrict t (u.2.1 ε.1 ε.2))).getD x) x = t u)}
    if hS : S.Nonempty then some (wellFounded_lt.min S hS) else none
  let v : ∀ γ : I, (Subsets γ → ℕ) → Option T := wellFounded_lt.fix step
  let cand (γ : I) (t : Subsets γ → ℕ) : Set T :=
    {x : T |
      (∀ (δ : I) (h : δ < γ), ∃ y : T, v δ (restrict t h) = some y ∧ y < x) ∧
      (∀ u : Subsets γ,
        setColor (u.1.attach.image fun ε ↦
          (v ε.1 (restrict t (u.2.1 ε.1 ε.2))).getD x) x = t u)}
  have hv_eq : ∀ γ (t : Subsets γ → ℕ),
      v γ t = if hS : (cand γ t).Nonempty then some (wellFounded_lt.min (cand γ t) hS) else none :=
    fun γ t ↦ congrFun (WellFounded.fix_eq wellFounded_lt step γ) t
  let V : Set T := {x : T | ∃ (γ : I) (t : Subsets γ → ℕ), v γ t = some x}
  have hV_le : #V ≤ (2 : Cardinal.{u}) ^ θ := by
    let nodes : Set (Σ γ : I, Subsets γ → ℕ) := {p | (v p.1 p.2).isSome}
    let proj : ↥nodes → ↥V := fun p ↦
      ⟨Option.get (v p.1.1 p.1.2) p.2, p.1.1, p.1.2, (Option.some_get p.2).symm⟩
    have hprojsurj : Function.Surjective proj := fun ⟨x, γ, t, hvt⟩ ↦
      have hsome : (v γ t).isSome := by simp [hvt]
      ⟨⟨⟨γ, t⟩, hsome⟩, Subtype.ext
        (by simpa [proj] using Option.some_injective _ ((Option.some_get hsome).trans hvt))⟩
    have hpow : ∀ γ : I, #(Subsets γ → ℕ) ≤ (2 : Cardinal.{u}) ^ θ := fun γ ↦
      card_bounded_finset_arrow_nat_le hθ (card_Iio_ord_toType_succ_le θ γ) (r + 1)
    have hsum := Cardinal.sum_le_lift_mk_mul_iSup (fun γ : I ↦ #(Subsets γ → ℕ))
    rw [Cardinal.lift_id] at hsum
    have h2 : #(Σ γ : I, Subsets γ → ℕ) ≤ κ * (2 : Cardinal.{u}) ^ θ :=
      (Cardinal.mk_sigma _).trans_le <| hsum.trans <|
        (by rw [Cardinal.mk_ord_toType] : #I * ⨆ γ : I, #(Subsets γ → ℕ) =
          κ * ⨆ γ : I, #(Subsets γ → ℕ)).trans_le (mul_le_mul_right (ciSup_le' hpow) _)
    exact (((Cardinal.mk_le_of_surjective hprojsurj).trans (Cardinal.mk_set_le nodes)).trans
      h2).trans ((mul_le_mul_left (Order.succ_le_of_lt (Cardinal.cantor θ)) _).trans_eq
        (Cardinal.mul_eq_self (hθ.trans (Cardinal.cantor θ).le)))
  obtain ⟨xstar, hxstar⟩ : ∃ x : T, x ∉ V := by
    by_contra! hall
    exact not_le_of_gt (Order.lt_succ ((2 : Cardinal.{u}) ^ θ))
      (hT.trans (by simpa [Set.eq_univ_iff_forall.mpr hall] using hV_le))
  let b : I → T := wellFounded_lt.fix fun γ rec ↦
    (v γ (fun u ↦ setColor (u.1.attach.image fun ε ↦ rec ε.1 (u.2.1 ε.1 ε.2)) xstar)).getD xstar
  let tStar (γ : I) : Subsets γ → ℕ :=
    fun u ↦ setColor (u.1.attach.image fun ε ↦ b ε.1) xstar
  have hb_eq : ∀ γ : I, b γ = (v γ (tStar γ)).getD xstar :=
    fun γ ↦ WellFounded.fix_eq wellFounded_lt _ γ
  have hbranch : ∀ γ : I, v γ (tStar γ) = some (b γ) ∧ b γ < xstar := fun γ ↦
    wellFounded_lt.induction
      (C := fun γ ↦ v γ (tStar γ) = some (b γ) ∧ b γ < xstar) γ fun γ ih ↦ by
      have hcand : xstar ∈ cand γ (tStar γ) :=
        ⟨fun δ hδ ↦ ⟨b δ, (ih δ hδ).1, (ih δ hδ).2⟩, fun u ↦ by
          have himg : (u.1.attach.image fun ε ↦
              (v ε.1 (restrict (tStar γ) (u.2.1 ε.1 ε.2))).getD xstar) =
              u.1.attach.image fun ε ↦ b ε.1 :=
            Finset.image_congr fun ε _ ↦ by rw [(ih ε.1 (u.2.1 ε.1 ε.2)).1]; rfl
          dsimp only [tStar]; rw [himg]⟩
      have hne : (cand γ (tStar γ)).Nonempty := ⟨xstar, hcand⟩
      let y₀ : T := wellFounded_lt.min (cand γ (tStar γ)) hne
      have hvy₀ : v γ (tStar γ) = some y₀ := by rw [hv_eq]; simp only [hne, ↓reduceDIte, y₀]
      have hby₀ : b γ = y₀ := by rw [hb_eq, hvy₀]; rfl
      rw [hby₀]
      exact ⟨hvy₀, lt_of_le_of_ne (not_lt.mp (wellFounded_lt.not_lt_min (cand γ (tStar γ)) hcand))
        (fun heq ↦ hxstar ⟨γ, tStar γ, heq ▸ hvy₀⟩)⟩
  have hb_mem : ∀ γ : I, b γ ∈ cand γ (tStar γ) := fun γ ↦ by
    have hne : (cand γ (tStar γ)).Nonempty := by
      by_contra h
      have hnone : v γ (tStar γ) = none := by rw [hv_eq]; simp only [h, ↓reduceDIte]
      cases (hbranch γ).1.symm.trans hnone
    have hv_min : v γ (tStar γ) = some (wellFounded_lt.min (cand γ (tStar γ)) hne) := by
      rw [hv_eq]; simp only [hne, ↓reduceDIte]
    have hbeq : b γ = wellFounded_lt.min (cand γ (tStar γ)) hne :=
      Option.some_injective _ ((hbranch γ).1.symm.trans hv_min)
    exact hbeq ▸ wellFounded_lt.min_mem (cand γ (tStar γ)) hne
  have hb_strict : StrictMono b := fun δ γ hlt ↦ by
    obtain ⟨y, hvy, hylt⟩ := (hb_mem γ).1 δ hlt
    exact (Option.some_injective _ (hvy.symm.trans (hbranch δ).1)).symm ▸ hylt
  let bEmb : I ↪ T := ⟨b, hb_strict.injective⟩
  let c' : {u : Finset I // u.card = r + 1} → ℕ := fun u ↦
    cT ⟨insert xstar (u.1.map bEmb), by
      have hnotMem : xstar ∉ u.1.map bEmb := by
        rw [Finset.mem_map]; rintro ⟨δ, -, hEq⟩; exact ((hbranch δ).2).ne hEq
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, u.2]⟩
  refine ⟨I, bEmb, c', Cardinal.mk_ord_toType κ, fun s hs ↦ ?_⟩
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let γ : I := s.max' hs_ne
  have hγ_mem : γ ∈ s := s.max'_mem hs_ne
  have herase_card : (s.erase γ).card = r + 1 := by
    have := Finset.card_erase_add_one hγ_mem; omega
  let u₀ : Finset I := s.erase γ
  have hu₀_lt : ∀ δ ∈ u₀, δ < γ := fun δ hδ ↦
    lt_of_le_of_ne (s.le_max' δ (Finset.mem_of_mem_erase hδ)) (Finset.ne_of_mem_erase hδ)
  have heq_cand := (hb_mem γ).2 ⟨u₀, ⟨hu₀_lt, herase_card⟩⟩
  have himg_attach : ∀ z₀ : T,
      (u₀.attach.image fun ε ↦
        (v ε.1 (restrict (tStar γ) (hu₀_lt ε.1 ε.2))).getD z₀) = u₀.map bEmb := fun z₀ ↦ by
    ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_map]
    refine ⟨fun ⟨ε, hz⟩ ↦ ⟨ε.1, ε.2, ?_⟩, fun ⟨δ, hδ, hz⟩ ↦ ⟨⟨δ, hδ⟩, ?_⟩⟩
    · change (v ε.1 (tStar ε.1)).getD z₀ = z at hz; rwa [(hbranch ε.1).1] at hz
    · change (v δ (tStar δ)).getD z₀ = z; rw [(hbranch δ).1]; exact hz
  have himg_b : (u₀.attach.image fun ε ↦ b ε.1) = u₀.map bEmb := by
    ext z; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_map]
    exact ⟨fun ⟨ε, hz⟩ ↦ ⟨ε.1, ε.2, hz⟩, fun ⟨δ, hδ, hz⟩ ↦ ⟨⟨δ, hδ⟩, hz⟩⟩
  change setColor _ (b γ) = setColor (u₀.attach.image fun ε ↦ b ε.1) xstar at heq_cand
  rw [himg_attach (b γ), himg_b] at heq_cand
  have hbγ_notMem : b γ ∉ u₀.map bEmb := by
    rw [Finset.mem_map]; rintro ⟨δ, hδ, hEq⟩
    exact (Finset.ne_of_mem_erase hδ) (hb_strict.injective hEq)
  have hxstar_notMem : xstar ∉ u₀.map bEmb := by
    rw [Finset.mem_map]; rintro ⟨δ, -, hEq⟩; exact ((hbranch δ).2).ne hEq
  have hcard_map : (u₀.map bEmb).card = r + 1 := by rw [Finset.card_map, herase_card]
  have hL_color : setColor (u₀.map bEmb) (b γ) =
      cT ⟨s.map bEmb, by rw [Finset.card_map, hs]⟩ := by
    dsimp only [setColor]; split_ifs with hcond
    · refine congrArg cT (Subtype.ext ?_)
      change insert (bEmb γ) (u₀.map bEmb) = s.map bEmb
      rw [← Finset.map_insert, Finset.insert_erase hγ_mem]
    · exact absurd ⟨hbγ_notMem, hcard_map⟩ hcond
  have hR_color : setColor (u₀.map bEmb) xstar = c' ⟨u₀, herase_card⟩ := by
    dsimp only [setColor, c']; split_ifs with hcond
    · rfl
    · exact absurd ⟨hxstar_notMem, hcard_map⟩ hcond
  exact ⟨u₀, herase_card, Finset.erase_subset γ s, hL_color.symm.trans (heq_cand.trans hR_color)⟩

/-- **Countable-color Erdős–Rado partition theorem** ($\beth_r^+ \to (\aleph_1)^{r+1}_{\aleph_0}$):
if `Order.succ (Cardinal.beth r) ≤ #α`, then every `ℕ`-coloring of the `(r + 1)`-element subsets of
`α` admits a monochromatic subset `H : Set α` of cardinality `ℵ₁ ≤ #H`. -/
theorem erdos_rado_countable {α : Type u} (r : ℕ)
    (hα : Order.succ (Cardinal.beth (r : Ordinal.{u})) ≤ #α)
    (c : {s : Finset α // s.card = r + 1} → ℕ) :
    ∃ (H : Set α) (a : ℕ), ℵ₁ ≤ #H ∧
      ∀ (s : Finset α) (hs : s.card = r + 1), (↑s : Set α) ⊆ H → c ⟨s, hs⟩ = a := by
  induction r generalizing α with
  | zero =>
    rw [Nat.cast_zero, Cardinal.beth_zero, ← Cardinal.aleph_zero, Cardinal.succ_aleph,
      zero_add] at hα
    obtain ⟨E, hE⟩ := Cardinal.le_mk_iff_exists_set.mp hα
    let f : E → ULift.{u} ℕ := fun x ↦ ULift.up (c ⟨{x.1}, Finset.card_singleton x.1⟩)
    have hE_inf : ℵ₀ ≤ #E := hE.symm ▸ Cardinal.aleph0_lt_aleph_one.le
    have hcof : #(ULift.{u} ℕ) < (#E).ord.cof := by
      rw [hE, Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_uLift, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
      exact Cardinal.aleph0_lt_aleph_one
    obtain ⟨a₀, ha₀⟩ := Cardinal.infinite_pigeonhole f hE_inf hcof
    let emb : E ↪ α := Function.Embedding.subtype (· ∈ E)
    refine ⟨emb '' (f ⁻¹' {a₀}), a₀.down, ?_, fun s hs hsub ↦ ?_⟩
    · rw [Cardinal.mk_image_eq emb.injective, ha₀, hE]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
      obtain ⟨y, hy, rfl⟩ := hsub (Finset.mem_singleton_self _)
      exact congrArg ULift.down hy
  | succ r ih =>
    let θ : Cardinal.{u} := Cardinal.beth (r : Ordinal.{u})
    have hbeth : Cardinal.beth ((r + 1 : ℕ) : Ordinal.{u}) = (2 : Cardinal.{u}) ^ θ := by
      rw [Nat.cast_add, Nat.cast_one, Cardinal.beth_add_one]
    rw [hbeth] at hα
    obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.mp hα
    let T : Type u := (Order.succ ((2 : Cardinal.{u}) ^ θ)).ord.ToType
    let eTA : T ≃ A := (Cardinal.eq.mp ((Cardinal.mk_ord_toType _).trans hA.symm)).some
    let embT : T ↪ α := eTA.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
    let cT : {s : Finset T // s.card = r + 2} → ℕ :=
      fun s ↦ c ⟨s.1.map embT, by rw [Finset.card_map, s.2]⟩
    obtain ⟨I, bEmb, c', hIcard, hstep_col⟩ :=
      erdos_rado_step (Cardinal.aleph0_le_beth _) (Cardinal.mk_ord_toType _).ge cT
    obtain ⟨HI, a, hHI_card, hHI_mono⟩ := ih hIcard.ge c'
    let fullEmb : I ↪ α := bEmb.trans embT
    have hmono_I : Set.IsMonochromatic (r + 2)
        (fun s ↦ c ⟨s.1.map fullEmb, by rw [Finset.card_map, s.2]⟩) HI := by
      rw [Set.isMonochromatic_iff]
      refine ⟨a, fun ⟨s, hs⟩ hsub ↦ ?_⟩
      obtain ⟨u, hu, hus, hcol⟩ := hstep_col s hs
      have hsub_eq :
          (⟨s.map fullEmb, by rw [Finset.card_map, hs]⟩ : {t : Finset α // t.card = r + 2}) =
          ⟨(s.map bEmb).map embT, by rw [Finset.card_map, Finset.card_map, hs]⟩ :=
        Subtype.ext (by ext z; simp [fullEmb])
      rw [hsub_eq]
      exact hcol.trans (hHI_mono u hu ((Finset.coe_subset.mpr hus).trans hsub))
    obtain ⟨a', ha'⟩ := Set.isMonochromatic_iff.mp (hmono_I.image_embedding fullEmb)
    refine ⟨fullEmb '' HI, a', ?_, fun s hs hsub ↦ ha' ⟨s, hs⟩ hsub⟩
    rwa [Cardinal.mk_image_eq fullEmb.injective]

/-- **Uncountable chromatic number of shift graphs**: for every `1 ≤ k` and linearly ordered type
`α` with `Order.succ (Cardinal.beth ↑(k - 1)) ≤ #α`, the shift graph `shiftGraph k α` has cardinal
chromatic number at least `ℵ₁`. -/
theorem aleph_one_le_chromaticNumber_shiftGraph {α : Type u} [LinearOrder α] {k : ℕ}
    (hk : 1 ≤ k) (hα : Order.succ (Cardinal.beth ((k - 1 : ℕ) : Ordinal.{u})) ≤ #α) :
    ℵ₁ ≤ cardinalChromaticNumber (shiftGraph k α).toHypergraph := by
  by_contra! hlt
  have hle0 : cardinalChromaticNumber (shiftGraph k α).toHypergraph ≤ (ℵ₀ : Cardinal.{u}) :=
    Cardinal.lt_aleph_one_iff.mp hlt
  obtain ⟨C⟩ := simpleGraph_cardinalChromaticNumber_le_aleph0_iff.mp hle0
  have hk_eq : k - 1 + 1 = k := by omega
  let c : {s : Finset α // s.card = k - 1 + 1} → ℕ := fun s ↦
    let emb := s.1.orderEmbOfFin (s.2.trans hk_eq)
    C ⟨emb, emb.strictMono⟩
  obtain ⟨H, a, hH_card, hH_mono⟩ := erdos_rado_countable (k - 1) hα c
  have hH_inf : H.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff]
    exact Cardinal.aleph0_lt_aleph_one.le.trans hH_card
  obtain ⟨t, htH, ht_card⟩ := hH_inf.exists_subset_card_eq (k + 1)
  let v : Fin (k + 1) ↪o α := t.orderEmbOfFin ht_card
  let x : {x : Fin k → α // StrictMono x} :=
    ⟨fun i ↦ v i.castSucc, fun _ _ hij ↦ v.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
  let y : {x : Fin k → α // StrictMono x} :=
    ⟨fun i ↦ v i.succ, fun _ _ hij ↦ v.strictMono (Fin.succ_lt_succ_iff.mpr hij)⟩
  have hadj : (shiftGraph k α).Adj x y := by
    rw [shiftGraph_adj, shiftAdj_iff]
    refine ⟨?_, .down, fun j ↦ ?_⟩
    · intro hxy
      have h0 : x.1 ⟨0, hk⟩ = y.1 ⟨0, hk⟩ := congrFun (congrArg Subtype.val hxy) ⟨0, hk⟩
      have hlt0 : v ⟨0, by omega⟩ < v ⟨1, by omega⟩ := v.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact hlt0.ne h0
    · exact congrArg v (Fin.ext rfl)
  have hcol_eq : ∀ z : {x : Fin k → α // StrictMono x},
      (∀ i : Fin k, z.1 i ∈ H) → C z = a := by
    intro z hz
    let sz : Finset α := Finset.univ.map ⟨z.1, z.2.injective⟩
    have hsz_card : sz.card = k - 1 + 1 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    have hsz_sub : (↑sz : Set α) ⊆ H := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_map] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact hz i
    have hmono_z := hH_mono sz hsz_card hsz_sub
    have hemb : sz.orderEmbOfFin (hsz_card.trans hk_eq) =
        OrderEmbedding.ofStrictMono z.1 z.2 :=
      (Finset.orderEmbOfFin_unique' (hsz_card.trans hk_eq) fun i ↦
        Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩).symm
    have hvert : (⟨sz.orderEmbOfFin (hsz_card.trans hk_eq),
        (sz.orderEmbOfFin (hsz_card.trans hk_eq)).strictMono⟩ :
          {x : Fin k → α // StrictMono x}) = z := by
      apply Subtype.ext
      rw [hemb]
      rfl
    simpa [c, hvert] using hmono_z
  have hCx : C x = a := hcol_eq x fun i ↦ htH (t.orderEmbOfFin_mem ht_card i.castSucc)
  have hCy : C y = a := hcol_eq y fun i ↦ htH (t.orderEmbOfFin_mem ht_card i.succ)
  exact C.valid hadj (hCx.trans hCy.symm)

end ErdosRado

end Papers.arxiv_2403_11223
