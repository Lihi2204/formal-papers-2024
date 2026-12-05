module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BlockCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Demarcation Lines, Subgrid Bounds, and Point-Population Analysis (Sections 3.2–3.3)

This module formalizes the geometric core of Sections 3.2 and 3.3 (`\label{sec42}`,
`\label{sec43}`, `main.tex:538-638`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge
Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `cmpCol`, `cmpRow`: the threshold indices $\mathrm{cmp}(j, q, r)$ where $\delta_{q, r}$ first
  becomes strictly positive (`main.tex:542`).
- `IsPierced`: a cell $(\hat{i}, \hat{j})$ pierced by demarcation line $q$ (`main.tex:586`).
- `subgridBound`, `InSubgrid`, `SubgridIntersected`, `SubgridHasInteresting`: subgrid coordinates,
  intersection, and interesting-cell predicates (`main.tex:586-592`).
- `RowPiercedInSubgrid`, `ColPiercedInSubgrid`, `PointAddedToSubgrid`: exact formalization of the
  demarcation-line point-population procedure (`main.tex:627`).

## Main results

- `blockOpt_eq_iff_cmpCol`, `blockOpt_eq_iff_cmpRow`: `opt(*, j)` and `opt(i, *)` are completely
  determined by the `O(H^2)` values `cmpCol`/`cmpRow` (`main.tex:542`).
- `lemma_subgrid_trivial` (`\label{lem:subgrid_trivial}`, `main.tex:590-595`): at most
  `(H - 1) * (2 * M - 1)` subgrids contain an interesting point.
- `rowPiercedInSubgrid_iff`, `colPiercedInSubgrid_iff`: pierced rows and columns inside any
  subgrid are contiguous intervals determined solely by subgrid boundary `opt` values.
- `total_added_points_le`: sharp Case-1 repair of `main.tex:629-634` showing that at most
  `4 * (H * B) + 2 * (H - 1) * (2 * M - 1)` total `(point, subgrid)` insertions occur across an
  `M × M` grid (see `SubgridCounterexample.lean` for the disproof of the literal per-point bound
  `≤ 4`).
-/

public section

namespace Papers.arxiv_2404_13486

section Section32Cmp

variable {H B : ℕ}

/-- The first row index `i ∈ [0..n]` where `δ_{q, r}(i, j) > 0`, or `n + 1` if none
(`cmp(j, q, r)` in `main.tex:542`). -/
def cmpCol (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) (q r : Fin H) : ℕ :=
  match Fin.find? fun i : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r i j) with
  | some i => i.val
  | none => H * B + 1

/-- Upper bound `cmpCol hB σA σB j q r ≤ H * B + 1`. -/
theorem cmpCol_le (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) (q r : Fin H) :
    cmpCol hB σA σB j q r ≤ H * B + 1 := by
  unfold cmpCol
  cases Fin.find? (fun i : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r i j)) with
  | none => exact le_rfl
  | some i => exact le_of_lt i.isLt

/-- For `q < r`, `i < cmpCol j q r` iff `δ_{q, r}(i, j) ≤ 0`. -/
theorem lt_cmpCol_iff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (j : Fin (H * B + 1)) {q r : Fin H} (hqr : q < r) (i : Fin (H * B + 1)) :
    i.val < cmpCol hB σA σB j q r ↔ blockDelta hB σA σB q r i j ≤ 0 := by
  unfold cmpCol
  cases hf : Fin.find? (fun x : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r x j)) with
  | none =>
    have hnone : ∀ x : Fin (H * B + 1), ¬ (0 < blockDelta hB σA σB q r x j) := by
      intro x hx
      have hne : (Fin.find? fun y : Fin (H * B + 1) ↦
          decide (0 < blockDelta hB σA σB q r y j)).isSome := by
        rw [Fin.isSome_find?_iff]
        exact ⟨x, decide_eq_true hx⟩
      rw [hf] at hne
      simp at hne
    have h1 : i.val < H * B + 1 := i.isLt
    have h2 : blockDelta hB σA σB q r i j ≤ 0 := not_lt.mp (hnone i)
    simp [h1, h2]
  | some x =>
    have hmem : x ∈ Fin.find? (fun y : Fin (H * B + 1) ↦
        decide (0 < blockDelta hB σA σB q r y j)) := hf
    rw [Fin.mem_find?_iff] at hmem
    have hx_pos : 0 < blockDelta hB σA σB q r x j := of_decide_eq_true hmem.1
    constructor
    · intro hlt
      have hnot := hmem.2 i hlt
      simp only [decide_eq_true_eq, not_lt] at hnot
      exact hnot
    · intro hle
      by_contra hge
      push Not at hge
      have hmono := blockDelta_mono_row hB σA σB hqr (show x ≤ i from hge) j
      omega

/-- Exact reconstruction of `opt(i, j)` from the `cmpCol j q r` table (`main.tex:542`):
`opt(i, j)` is the unique `q` with `∀ p < q, cmpCol j p q ≤ i` and `∀ r > q, i < cmpCol j q r`. -/
theorem blockOpt_eq_iff_cmpCol (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) (q : Fin H) :
    blockOpt hH hB σA σB i j = q ↔
      (∀ p : Fin H, p < q → cmpCol hB σA σB j p q ≤ i.val) ∧
      (∀ r : Fin H, q < r → i.val < cmpCol hB σA σB j q r) := by
  rw [blockOpt_eq_iff hH hB σA σB i j q]
  constructor
  · rintro ⟨hlt, hle⟩
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
    · by_contra hlt'
      push Not at hlt'
      have h1 := (lt_cmpCol_iff hB σA σB j hp i).mp hlt'
      have h2 := hlt p hp
      rw [blockDelta_eq_sub] at h1
      omega
    · rw [lt_cmpCol_iff hB σA σB j hr i, blockDelta_eq_sub]
      have h2 := hle r hr
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
    · have hnot : ¬ (i.val < cmpCol hB σA σB j p q) := Nat.not_lt.mpr (h1 p hp)
      rw [lt_cmpCol_iff hB σA σB j hp i, blockDelta_eq_sub] at hnot
      omega
    · have hle := (lt_cmpCol_iff hB σA σB j hr i).mp (h2 r hr)
      rw [blockDelta_eq_sub] at hle
      omega

/-- The first column index `j ∈ [0..n]` where `δ_{q, r}(i, j) > 0`, or `n + 1` if none
(transposed version of `cmpCol` for row lines `opt(iG, *)`, `main.tex:581`). -/
def cmpRow (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (q r : Fin H) : ℕ :=
  match Fin.find? fun j : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r i j) with
  | some j => j.val
  | none => H * B + 1

/-- Upper bound `cmpRow hB σA σB i q r ≤ H * B + 1`. -/
theorem cmpRow_le (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) (q r : Fin H) :
    cmpRow hB σA σB i q r ≤ H * B + 1 := by
  unfold cmpRow
  cases Fin.find? (fun j : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r i j)) with
  | none => exact le_rfl
  | some j => exact le_of_lt j.isLt

/-- For `q < r`, `j < cmpRow i q r` iff `δ_{q, r}(i, j) ≤ 0`. -/
theorem lt_cmpRow_iff (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i : Fin (H * B + 1)) {q r : Fin H} (hqr : q < r) (j : Fin (H * B + 1)) :
    j.val < cmpRow hB σA σB i q r ↔ blockDelta hB σA σB q r i j ≤ 0 := by
  unfold cmpRow
  cases hf : Fin.find? (fun y : Fin (H * B + 1) ↦ decide (0 < blockDelta hB σA σB q r i y)) with
  | none =>
    have hnone : ∀ y : Fin (H * B + 1), ¬ (0 < blockDelta hB σA σB q r i y) := by
      intro y hy
      have hne : (Fin.find? fun z : Fin (H * B + 1) ↦
          decide (0 < blockDelta hB σA σB q r i z)).isSome := by
        rw [Fin.isSome_find?_iff]
        exact ⟨y, decide_eq_true hy⟩
      rw [hf] at hne
      simp at hne
    have h1 : j.val < H * B + 1 := j.isLt
    have h2 : blockDelta hB σA σB q r i j ≤ 0 := not_lt.mp (hnone j)
    simp [h1, h2]
  | some y =>
    have hmem : y ∈ Fin.find? (fun z : Fin (H * B + 1) ↦
        decide (0 < blockDelta hB σA σB q r i z)) := hf
    rw [Fin.mem_find?_iff] at hmem
    have hy_pos : 0 < blockDelta hB σA σB q r i y := of_decide_eq_true hmem.1
    constructor
    · intro hlt
      have hnot := hmem.2 j hlt
      simp only [decide_eq_true_eq, not_lt] at hnot
      exact hnot
    · intro hle
      by_contra hge
      push Not at hge
      have hmono := blockDelta_mono_col hB σA σB hqr i (show y ≤ j from hge)
      omega

/-- Exact reconstruction of `opt(i, j)` from the `cmpRow i q r` table (`main.tex:581`). -/
theorem blockOpt_eq_iff_cmpRow (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (i j : Fin (H * B + 1)) (q : Fin H) :
    blockOpt hH hB σA σB i j = q ↔
      (∀ p : Fin H, p < q → cmpRow hB σA σB i p q ≤ j.val) ∧
      (∀ r : Fin H, q < r → j.val < cmpRow hB σA σB i q r) := by
  rw [blockOpt_eq_iff hH hB σA σB i j q]
  constructor
  · rintro ⟨hlt, hle⟩
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
    · by_contra hlt'
      push Not at hlt'
      have h1 := (lt_cmpRow_iff hB σA σB i hp j).mp hlt'
      have h2 := hlt p hp
      rw [blockDelta_eq_sub] at h1
      omega
    · rw [lt_cmpRow_iff hB σA σB i hr j, blockDelta_eq_sub]
      have h2 := hle r hr
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩
    · have hnot : ¬ (j.val < cmpRow hB σA σB i p q) := Nat.not_lt.mpr (h1 p hp)
      rw [lt_cmpRow_iff hB σA σB i hp j, blockDelta_eq_sub] at hnot
      omega
    · have hle := (lt_cmpRow_iff hB σA σB i hr j).mp (h2 r hr)
      rw [blockDelta_eq_sub] at hle
      omega

end Section32Cmp

section Section33Subgrids

variable {H B : ℕ}

/-- Cell $(\hat{i}, \hat{j})$ is **pierced** by demarcation line `q` (`main.tex:586`) iff
not all four corners `{opt(i, j), opt(i+1, j), opt(i, j+1), opt(i+1, j+1)}` are `≤ q`, and
not all four are `> q`. -/
def IsPierced (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B)) : Prop :=
  ¬ (blockOpt hH hB σA σB i.castSucc j.castSucc ≤ q ∧
     blockOpt hH hB σA σB i.succ j.castSucc ≤ q ∧
     blockOpt hH hB σA σB i.castSucc j.succ ≤ q ∧
     blockOpt hH hB σA σB i.succ j.succ ≤ q) ∧
  ¬ (q < blockOpt hH hB σA σB i.castSucc j.castSucc ∧
     q < blockOpt hH hB σA σB i.succ j.castSucc ∧
     q < blockOpt hH hB σA σB i.castSucc j.succ ∧
     q < blockOpt hH hB σA σB i.succ j.succ)

/-- Clean corner characterization of `IsPierced`:
`IsPierced q i j ↔ opt(i, j) ≤ q ∧ q < opt(i + 1, j + 1)`. -/
theorem isPierced_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B)) :
    IsPierced hH hB σA σB q i j ↔
      blockOpt hH hB σA σB i.castSucc j.castSucc ≤ q ∧
      q < blockOpt hH hB σA σB i.succ j.succ := by
  have h1 : blockOpt hH hB σA σB i.castSucc j.castSucc ≤ blockOpt hH hB σA σB i.succ j.castSucc :=
    lemma_opt1 hH hB σA σB i j.castSucc
  have h2 : blockOpt hH hB σA σB i.castSucc j.castSucc ≤ blockOpt hH hB σA σB i.castSucc j.succ :=
    lemma_opt2 hH hB σA σB i.castSucc j
  have h3 : blockOpt hH hB σA σB i.succ j.castSucc ≤ blockOpt hH hB σA σB i.succ j.succ :=
    lemma_opt2 hH hB σA σB i.succ j
  have h4 : blockOpt hH hB σA σB i.castSucc j.succ ≤ blockOpt hH hB σA σB i.succ j.succ :=
    lemma_opt1 hH hB σA σB i j.succ
  unfold IsPierced
  constructor
  · rintro ⟨hnotLe, hnotGt⟩
    constructor
    · by_contra hgt
      push Not at hgt
      exact hnotGt ⟨hgt, lt_of_lt_of_le hgt h1, lt_of_lt_of_le hgt h2,
        lt_of_lt_of_le hgt (le_trans h1 h3)⟩
    · by_contra hle
      push Not at hle
      exact hnotLe ⟨le_trans (le_trans h1 h3) hle, le_trans h3 hle, le_trans h4 hle, hle⟩
  · rintro ⟨hle, hgt⟩
    exact ⟨fun h ↦ not_lt_of_ge h.2.2.2 hgt, fun h ↦ not_lt_of_ge hle h.1⟩

/-- Computable decidability of `IsPierced`. -/
instance instDecidableIsPierced (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q : Fin H) (i j : Fin (H * B)) : Decidable (IsPierced hH hB σA σB q i j) :=
  decidable_of_iff' _ (isPierced_iff hH hB σA σB q i j)

/-- Every interesting cell `(i, j)` is pierced by demarcation line `q = opt(i, j)` (which has
`q.val + 1 < H`). -/
theorem isPierced_of_isInteresting (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    {i j : Fin (H * B)} (hi : IsInteresting hH hB σA σB i j) :
    let q := blockOpt hH hB σA σB i.castSucc j.castSucc
    q.val + 1 < H ∧ IsPierced hH hB σA σB q i j := by
  intro q
  rw [isInteresting_iff] at hi
  have hle : q ≤ blockOpt hH hB σA σB i.succ j.succ :=
    le_trans (lemma_opt1 hH hB σA σB i j.castSucc) (lemma_opt2 hH hB σA σB i.succ j)
  have hlt : q < blockOpt hH hB σA σB i.succ j.succ := lt_of_le_of_ne hle hi.2.2
  have hq : q.val + 1 < H := by
    have h1 : q.val < (blockOpt hH hB σA σB i.succ j.succ).val := hlt
    have h2 : (blockOpt hH hB σA σB i.succ j.succ).val < H :=
      (blockOpt hH hB σA σB i.succ j.succ).isLt
    omega
  exact ⟨hq, (isPierced_iff hH hB σA σB q i j).mpr ⟨le_rfl, hlt⟩⟩

/-- Subgrid row/column boundary endpoint `min (k * G) n` as an element of `Fin (n + 1)`. -/
def subgridBound (n G k : ℕ) : Fin (n + 1) :=
  ⟨min (k * G) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Underlying value of `subgridBound`. -/
@[simp]
theorem subgridBound_val (n G k : ℕ) : (subgridBound n G k).val = min (k * G) n := by rfl

/-- A cell `(r, c)` belongs to subgrid `(I, J)` of side length `G` iff
`I * G ≤ r < (I + 1) * G` and `J * G ≤ c < (J + 1) * G` (`main.tex:586`). -/
def InSubgrid (G I J : ℕ) (r c : Fin (H * B)) : Prop :=
  I * G ≤ r.val ∧ r.val < (I + 1) * G ∧ J * G ≤ c.val ∧ c.val < (J + 1) * G

/-- Defining characterization of `InSubgrid`. -/
theorem inSubgrid_iff (G I J : ℕ) (r c : Fin (H * B)) :
    InSubgrid G I J r c ↔
      I * G ≤ r.val ∧ r.val < (I + 1) * G ∧ J * G ≤ c.val ∧ c.val < (J + 1) * G := by
  rfl

/-- Computable decidability of `InSubgrid`. -/
instance instDecidableInSubgrid (G I J : ℕ) (r c : Fin (H * B)) :
    Decidable (InSubgrid G I J r c) :=
  decidable_of_iff' _ (inSubgrid_iff G I J r c)

/-- Subgrid `(I, J)` is intersected by demarcation line `q` iff it contains a cell pierced
by `q`. -/
def SubgridIntersected (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) : Prop :=
  ∃ r c : Fin (H * B), InSubgrid G I J r c ∧ IsPierced hH hB σA σB q r c

/-- Subgrid `(I, J)` contains at least one interesting cell (`main.tex:592`). -/
def SubgridHasInteresting (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G I J : ℕ) : Prop :=
  ∃ r c : Fin (H * B), InSubgrid G I J r c ∧ IsInteresting hH hB σA σB r c

/-- Defining characterization of `SubgridHasInteresting`. -/
theorem subgridHasInteresting_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G I J : ℕ) :
    SubgridHasInteresting hH hB σA σB G I J ↔
      ∃ r c : Fin (H * B), InSubgrid G I J r c ∧ IsInteresting hH hB σA σB r c := by
  rfl

/-- Computable decidability of `SubgridHasInteresting`. -/
instance instDecidableSubgridHasInteresting (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G I J : ℕ) :
    Decidable (SubgridHasInteresting hH hB σA σB G I J) :=
  decidable_of_iff' _ (subgridHasInteresting_iff hH hB σA σB G I J)

/-- Row `r` is pierced by demarcation line `q` inside subgrid `(I, J)`. -/
def RowPiercedInSubgrid (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (r : Fin (H * B)) : Prop :=
  ∃ c : Fin (H * B), InSubgrid G I J r c ∧ IsPierced hH hB σA σB q r c

/-- Column `c` is pierced by demarcation line `q` inside subgrid `(I, J)`. -/
def ColPiercedInSubgrid (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (c : Fin (H * B)) : Prop :=
  ∃ r : Fin (H * B), InSubgrid G I J r c ∧ IsPierced hH hB σA σB q r c

/-- Defining characterization of `RowPiercedInSubgrid`. -/
theorem rowPiercedInSubgrid_def (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (r : Fin (H * B)) :
    RowPiercedInSubgrid hH hB σA σB G q I J r ↔
      ∃ c : Fin (H * B), InSubgrid G I J r c ∧ IsPierced hH hB σA σB q r c := by
  rfl

/-- Defining characterization of `ColPiercedInSubgrid`. -/
theorem colPiercedInSubgrid_def (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (c : Fin (H * B)) :
    ColPiercedInSubgrid hH hB σA σB G q I J c ↔
      ∃ r : Fin (H * B), InSubgrid G I J r c ∧ IsPierced hH hB σA σB q r c := by
  rfl

/-- Boundary characterization of `RowPiercedInSubgrid`:
row `r` in `[I * G, (I + 1) * G)` is pierced by `q` in subgrid `(I, J)` iff
`J * G < min ((J + 1) * G) n` and `opt(r, J * G) ≤ q < opt(r + 1, min ((J + 1) * G) n)`. -/
theorem rowPiercedInSubgrid_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (r : Fin (H * B)) :
    RowPiercedInSubgrid hH hB σA σB G q I J r ↔
      I * G ≤ r.val ∧ r.val < (I + 1) * G ∧
      (subgridBound (H * B) G J).val < (subgridBound (H * B) G (J + 1)).val ∧
      blockOpt hH hB σA σB r.castSucc (subgridBound (H * B) G J) ≤ q ∧
      q < blockOpt hH hB σA σB r.succ (subgridBound (H * B) G (J + 1)) := by
  set c₀ := subgridBound (H * B) G J
  set c₁ := subgridBound (H * B) G (J + 1)
  constructor
  · rintro ⟨c, ⟨hr1, hr2, hc1, hc2⟩, hp⟩
    rw [isPierced_iff] at hp
    have hc₀ : c₀ ≤ c.castSucc := by
      change min (J * G) (H * B) ≤ c.val; exact le_trans (min_le_left _ _) hc1
    have hc₁ : c.succ ≤ c₁ := by
      change c.val + 1 ≤ min ((J + 1) * G) (H * B)
      exact le_min hc2 c.isLt
    have hc_lt : c₀.val < c₁.val := by
      have h1 : c₀.val ≤ c.val := hc₀
      have h2 : c.val + 1 ≤ c₁.val := hc₁
      omega
    exact ⟨hr1, hr2, hc_lt,
      le_trans (blockOpt_mono_col hH hB σA σB r.castSucc hc₀) hp.1,
      lt_of_lt_of_le hp.2 (blockOpt_mono_col hH hB σA σB r.succ hc₁)⟩
  · rintro ⟨hr1, hr2, hclt, hle, hgt⟩
    have hex : ∃ t : Fin (H * B), c₀.val ≤ t.val ∧ t.val < c₁.val ∧
        blockOpt hH hB σA σB r.castSucc t.castSucc ≤ q := by
      have hc0lt : c₀.val < H * B := lt_of_lt_of_le hclt (Nat.le_of_lt_succ c₁.isLt)
      let t₀ : Fin (H * B) := ⟨c₀.val, hc0lt⟩
      have ht₀ : t₀.castSucc = c₀ := Fin.ext rfl
      exact ⟨t₀, le_rfl, hclt, ht₀ ▸ hle⟩
    let S := Finset.univ.filter fun t : Fin (H * B) ↦
      c₀.val ≤ t.val ∧ t.val < c₁.val ∧ blockOpt hH hB σA σB r.castSucc t.castSucc ≤ q
    have hSne : S.Nonempty := by
      rcases hex with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let c := S.max' hSne
    have hcMem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hc_in : InSubgrid G I J r c := by
      have hc0_min : c₀.val = min (J * G) (H * B) := subgridBound_val _ _ _
      have hc0lt : c₀.val < H * B := lt_of_lt_of_le hclt (Nat.le_of_lt_succ c₁.isLt)
      have hc0val : c₀.val = J * G := by omega
      have hc1le : c₁.val ≤ (J + 1) * G := min_le_left _ _
      exact ⟨hr1, hr2, by omega, by omega⟩
    refine ⟨c, hc_in, (isPierced_iff hH hB σA σB q r c).mpr ⟨hcMem.2.2.2, ?_⟩⟩
    by_cases hlast : c.val + 1 = c₁.val
    · have hsucc : c.succ = c₁ := Fin.ext hlast
      rw [hsucc]; exact hgt
    · have hlt1 : c.val + 1 < c₁.val := by omega
      have hltN : c.val + 1 < H * B := lt_of_lt_of_le hlt1 (Nat.le_of_lt_succ c₁.isLt)
      let c' : Fin (H * B) := ⟨c.val + 1, hltN⟩
      have hnotS : c' ∉ S := by
        intro hmem
        have hle' : c' ≤ c := Finset.le_max' S c' hmem
        have : c.val + 1 ≤ c.val := hle'
        omega
      have hgt_r : q < blockOpt hH hB σA σB r.castSucc c'.castSucc := by
        by_contra hle'
        push Not at hle'
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ c', by simp [c']; omega, hlt1, hle'⟩)
      have hcs : c'.castSucc = c.succ := Fin.ext rfl
      rw [hcs] at hgt_r
      exact lt_of_lt_of_le hgt_r (lemma_opt1 hH hB σA σB r c.succ)

/-- Computable decidability of `RowPiercedInSubgrid`. -/
instance instDecidableRowPiercedInSubgrid (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (q : Fin H) (I J : ℕ) (r : Fin (H * B)) :
    Decidable (RowPiercedInSubgrid hH hB σA σB G q I J r) :=
  decidable_of_iff' _ (rowPiercedInSubgrid_iff hH hB σA σB G q I J r)

/-- Boundary characterization of `ColPiercedInSubgrid`:
column `c` in `[J * G, (J + 1) * G)` is pierced by `q` in subgrid `(I, J)` iff
`I * G < min ((I + 1) * G) n` and `opt(I * G, c) ≤ q < opt(min ((I + 1) * G) n, c + 1)`. -/
theorem colPiercedInSubgrid_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) (c : Fin (H * B)) :
    ColPiercedInSubgrid hH hB σA σB G q I J c ↔
      J * G ≤ c.val ∧ c.val < (J + 1) * G ∧
      (subgridBound (H * B) G I).val < (subgridBound (H * B) G (I + 1)).val ∧
      blockOpt hH hB σA σB (subgridBound (H * B) G I) c.castSucc ≤ q ∧
      q < blockOpt hH hB σA σB (subgridBound (H * B) G (I + 1)) c.succ := by
  set r₀ := subgridBound (H * B) G I
  set r₁ := subgridBound (H * B) G (I + 1)
  constructor
  · rintro ⟨r, ⟨hr1, hr2, hc1, hc2⟩, hp⟩
    rw [isPierced_iff] at hp
    have hr₀ : r₀ ≤ r.castSucc := by
      change min (I * G) (H * B) ≤ r.val; exact le_trans (min_le_left _ _) hr1
    have hr₁ : r.succ ≤ r₁ := by
      change r.val + 1 ≤ min ((I + 1) * G) (H * B)
      exact le_min hr2 r.isLt
    have hr_lt : r₀.val < r₁.val := by
      have h1 : r₀.val ≤ r.val := hr₀
      have h2 : r.val + 1 ≤ r₁.val := hr₁
      omega
    exact ⟨hc1, hc2, hr_lt,
      le_trans (blockOpt_mono_row hH hB σA σB hr₀ c.castSucc) hp.1,
      lt_of_lt_of_le hp.2 (blockOpt_mono_row hH hB σA σB hr₁ c.succ)⟩
  · rintro ⟨hc1, hc2, hrlt, hle, hgt⟩
    have hex : ∃ t : Fin (H * B), r₀.val ≤ t.val ∧ t.val < r₁.val ∧
        blockOpt hH hB σA σB t.castSucc c.castSucc ≤ q := by
      have hr0lt : r₀.val < H * B := lt_of_lt_of_le hrlt (Nat.le_of_lt_succ r₁.isLt)
      let t₀ : Fin (H * B) := ⟨r₀.val, hr0lt⟩
      have ht₀ : t₀.castSucc = r₀ := Fin.ext rfl
      exact ⟨t₀, le_rfl, hrlt, ht₀ ▸ hle⟩
    let S := Finset.univ.filter fun t : Fin (H * B) ↦
      r₀.val ≤ t.val ∧ t.val < r₁.val ∧ blockOpt hH hB σA σB t.castSucc c.castSucc ≤ q
    have hSne : S.Nonempty := by
      rcases hex with ⟨t, ht⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let r := S.max' hSne
    have hrMem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hr_in : InSubgrid G I J r c := by
      have hr0_min : r₀.val = min (I * G) (H * B) := subgridBound_val _ _ _
      have hr0lt : r₀.val < H * B := lt_of_lt_of_le hrlt (Nat.le_of_lt_succ r₁.isLt)
      have hr0val : r₀.val = I * G := by omega
      have hr1le : r₁.val ≤ (I + 1) * G := min_le_left _ _
      exact ⟨by omega, by omega, hc1, hc2⟩
    refine ⟨r, hr_in, (isPierced_iff hH hB σA σB q r c).mpr ⟨hrMem.2.2.2, ?_⟩⟩
    by_cases hlast : r.val + 1 = r₁.val
    · have hsucc : r.succ = r₁ := Fin.ext hlast
      rw [hsucc]; exact hgt
    · have hlt1 : r.val + 1 < r₁.val := by omega
      have hltN : r.val + 1 < H * B := lt_of_lt_of_le hlt1 (Nat.le_of_lt_succ r₁.isLt)
      let r' : Fin (H * B) := ⟨r.val + 1, hltN⟩
      have hnotS : r' ∉ S := by
        intro hmem
        have hle' : r' ≤ r := Finset.le_max' S r' hmem
        have : r.val + 1 ≤ r.val := hle'
        omega
      have hgt_c : q < blockOpt hH hB σA σB r'.castSucc c.castSucc := by
        by_contra hle'
        push Not at hle'
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ r', by simp [r']; omega, hlt1, hle'⟩)
      have hcs : r'.castSucc = r.succ := Fin.ext rfl
      rw [hcs] at hgt_c
      exact lt_of_lt_of_le hgt_c (lemma_opt2 hH hB σA σB r.succ c)

/-- Contiguity of pierced rows in a subgrid (`main.tex:627`): if `r₁ ≤ r ≤ r₂` and both `r₁` and
`r₂` are pierced by `q` in subgrid `(I, J)`, then `r` is also pierced by `q` in subgrid `(I, J)`. -/
theorem rowPiercedInSubgrid_convex (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) {r₁ r r₂ : Fin (H * B)} (h1 : r₁ ≤ r) (h2 : r ≤ r₂)
    (hp₁ : RowPiercedInSubgrid hH hB σA σB G q I J r₁)
    (hp₂ : RowPiercedInSubgrid hH hB σA σB G q I J r₂) :
    RowPiercedInSubgrid hH hB σA σB G q I J r := by
  rw [rowPiercedInSubgrid_iff] at hp₁ hp₂ ⊢
  refine ⟨le_trans hp₁.1 h1, lt_of_le_of_lt h2 hp₂.2.1, hp₁.2.2.1, ?_, ?_⟩
  · exact le_trans (blockOpt_mono_row hH hB σA σB (show r.castSucc ≤ r₂.castSucc from h2) _)
      hp₂.2.2.2.1
  · exact lt_of_lt_of_le hp₁.2.2.2.2
      (blockOpt_mono_row hH hB σA σB (show r₁.succ ≤ r.succ from Nat.succ_le_succ h1) _)

/-- Contiguity of pierced columns in a subgrid (`main.tex:627`). -/
theorem colPiercedInSubgrid_convex (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) {c₁ c c₂ : Fin (H * B)} (h1 : c₁ ≤ c) (h2 : c ≤ c₂)
    (hp₁ : ColPiercedInSubgrid hH hB σA σB G q I J c₁)
    (hp₂ : ColPiercedInSubgrid hH hB σA σB G q I J c₂) :
    ColPiercedInSubgrid hH hB σA σB G q I J c := by
  rw [colPiercedInSubgrid_iff] at hp₁ hp₂ ⊢
  refine ⟨le_trans hp₁.1 h1, lt_of_le_of_lt h2 hp₂.2.1, hp₁.2.2.1, ?_, ?_⟩
  · exact le_trans (blockOpt_mono_col hH hB σA σB _ (show c.castSucc ≤ c₂.castSucc from h2))
      hp₂.2.2.2.1
  · exact lt_of_lt_of_le hp₁.2.2.2.2
      (blockOpt_mono_col hH hB σA σB _ (show c₁.succ ≤ c.succ from Nat.succ_le_succ h1))

/-- Boundary characterization of `SubgridIntersected`: subgrid `(I, J)` is intersected by
demarcation line `q` iff it is nonempty and
`opt(I * G, J * G) ≤ q < opt(min ((I + 1) * G) n, min ((J + 1) * G) n)`. -/
theorem subgridIntersected_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) (I J : ℕ) :
    SubgridIntersected hH hB σA σB G q I J ↔
      (subgridBound (H * B) G I).val < (subgridBound (H * B) G (I + 1)).val ∧
      (subgridBound (H * B) G J).val < (subgridBound (H * B) G (J + 1)).val ∧
      blockOpt hH hB σA σB (subgridBound (H * B) G I) (subgridBound (H * B) G J) ≤ q ∧
      q < blockOpt hH hB σA σB
        (subgridBound (H * B) G (I + 1)) (subgridBound (H * B) G (J + 1)) := by
  set r₀ := subgridBound (H * B) G I
  set r₁ := subgridBound (H * B) G (I + 1)
  set c₀ := subgridBound (H * B) G J
  set c₁ := subgridBound (H * B) G (J + 1)
  constructor
  · rintro ⟨r, c, ⟨hr1, hr2, hc1, hc2⟩, hp⟩
    rw [isPierced_iff] at hp
    have hr₀ : r₀ ≤ r.castSucc := by
      change min (I * G) (H * B) ≤ r.val; exact le_trans (min_le_left _ _) hr1
    have hr₁ : r.succ ≤ r₁ := by
      change r.val + 1 ≤ min ((I + 1) * G) (H * B); exact le_min hr2 r.isLt
    have hc₀ : c₀ ≤ c.castSucc := by
      change min (J * G) (H * B) ≤ c.val; exact le_trans (min_le_left _ _) hc1
    have hc₁ : c.succ ≤ c₁ := by
      change c.val + 1 ≤ min ((J + 1) * G) (H * B); exact le_min hc2 c.isLt
    have hrlt : r₀.val < r₁.val := by
      have h1 : r₀.val ≤ r.val := hr₀
      have h2 : r.val + 1 ≤ r₁.val := hr₁; omega
    have hclt : c₀.val < c₁.val := by
      have h1 : c₀.val ≤ c.val := hc₀
      have h2 : c.val + 1 ≤ c₁.val := hc₁; omega
    refine ⟨hrlt, hclt, ?_, ?_⟩
    · exact le_trans (le_trans (blockOpt_mono_row hH hB σA σB hr₀ c₀)
        (blockOpt_mono_col hH hB σA σB r.castSucc hc₀)) hp.1
    · exact lt_of_lt_of_le hp.2 (le_trans (blockOpt_mono_row hH hB σA σB hr₁ c.succ)
        (blockOpt_mono_col hH hB σA σB r₁ hc₁))
  · rintro ⟨hrlt, hclt, hle, hgt⟩
    let S := Finset.univ.filter fun t : Fin (H * B) ↦
      r₀.val ≤ t.val ∧ t.val < r₁.val ∧ blockOpt hH hB σA σB t.castSucc c₀ ≤ q
    have hSne : S.Nonempty := by
      have hr0lt : r₀.val < H * B := lt_of_lt_of_le hrlt (Nat.le_of_lt_succ r₁.isLt)
      let t₀ : Fin (H * B) := ⟨r₀.val, hr0lt⟩
      have ht₀ : t₀.castSucc = r₀ := Fin.ext rfl
      exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, le_rfl, hrlt, ht₀ ▸ hle⟩⟩
    let r := S.max' hSne
    have hrMem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hr0_min : r₀.val = min (I * G) (H * B) := subgridBound_val _ _ _
    have hr0lt : r₀.val < H * B := lt_of_lt_of_le hrlt (Nat.le_of_lt_succ r₁.isLt)
    have hr0val : r₀.val = I * G := by omega
    have hr1le : r₁.val ≤ (I + 1) * G := min_le_left _ _
    have hgt_r : q < blockOpt hH hB σA σB r.succ c₁ := by
      by_cases hlast : r.val + 1 = r₁.val
      · have hsucc : r.succ = r₁ := Fin.ext hlast
        rw [hsucc]; exact hgt
      · have hlt1 : r.val + 1 < r₁.val := by omega
        have hltN : r.val + 1 < H * B := lt_of_lt_of_le hlt1 (Nat.le_of_lt_succ r₁.isLt)
        let r' : Fin (H * B) := ⟨r.val + 1, hltN⟩
        have hnotS : r' ∉ S := by
          intro hmem
          have hle' : r' ≤ r := Finset.le_max' S r' hmem
          have : r.val + 1 ≤ r.val := hle'
          omega
        have hgt' : q < blockOpt hH hB σA σB r'.castSucc c₀ := by
          by_contra hle'
          push Not at hle'
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ r', by simp [r']; omega, hlt1, hle'⟩)
        have hcs : r'.castSucc = r.succ := Fin.ext rfl
        rw [hcs] at hgt'
        exact lt_of_lt_of_le hgt' (blockOpt_mono_col hH hB σA σB r.succ (le_of_lt hclt))
    have hrp : RowPiercedInSubgrid hH hB σA σB G q I J r :=
      (rowPiercedInSubgrid_iff hH hB σA σB G q I J r).mpr
        ⟨by omega, by omega, hclt, hrMem.2.2.2, hgt_r⟩
    rcases hrp with ⟨c, hin, hp⟩
    exact ⟨r, c, hin, hp⟩

/-- Computable decidability of `ColPiercedInSubgrid`. -/
instance instDecidableColPiercedInSubgrid (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (q : Fin H) (I J : ℕ) (c : Fin (H * B)) :
    Decidable (ColPiercedInSubgrid hH hB σA σB G q I J c) :=
  decidable_of_iff' _ (colPiercedInSubgrid_iff hH hB σA σB G q I J c)

/-- Computable decidability of `SubgridIntersected`. -/
instance instDecidableSubgridIntersected (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (q : Fin H) (I J : ℕ) :
    Decidable (SubgridIntersected hH hB σA σB G q I J) :=
  decidable_of_iff' _ (subgridIntersected_iff hH hB σA σB G q I J)

/-- Anti-diagonal uniqueness: on any fixed diagonal `I - J = d`, at most one subgrid `(I, J)`
can be intersected by a given demarcation line `q`. -/
theorem subgridIntersected_diag_inj (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (q : Fin H) {I₁ J₁ I₂ J₂ : ℕ}
    (h1 : SubgridIntersected hH hB σA σB G q I₁ J₁)
    (h2 : SubgridIntersected hH hB σA σB G q I₂ J₂)
    (hdiag : (I₁ : ℤ) - J₁ = (I₂ : ℤ) - J₂) : I₁ = I₂ ∧ J₁ = J₂ := by
  rw [subgridIntersected_iff] at h1 h2
  by_contra hne
  have hneI : I₁ ≠ I₂ := fun h ↦ hne ⟨h, by omega⟩
  have hmonoBound : ∀ a b : ℕ, a ≤ b → subgridBound (H * B) G a ≤ subgridBound (H * B) G b := by
    intro a b hab
    change min (a * G) (H * B) ≤ min (b * G) (H * B)
    exact min_le_min_right _ (Nat.mul_le_mul_right G hab)
  rcases lt_or_gt_of_ne hneI with hlt | hgt
  · have hI : I₁ + 1 ≤ I₂ := hlt
    have hJ : J₁ + 1 ≤ J₂ := by omega
    have hcmp := le_trans (blockOpt_mono_row hH hB σA σB (hmonoBound _ _ hI) _)
      (blockOpt_mono_col hH hB σA σB _ (hmonoBound _ _ hJ))
    exact not_lt_of_ge (le_trans hcmp h2.2.2.1) h1.2.2.2
  · have hI : I₂ + 1 ≤ I₁ := hgt
    have hJ : J₂ + 1 ≤ J₁ := by omega
    have hcmp := le_trans (blockOpt_mono_row hH hB σA σB (hmonoBound _ _ hI) _)
      (blockOpt_mono_col hH hB σA σB _ (hmonoBound _ _ hJ))
    exact not_lt_of_ge (le_trans hcmp h1.2.2.1) h2.2.2.2

/-- A single demarcation line `q` intersects at most `2 * M - 1` subgrids in an `M × M` grid
(proof of `lem:subgrid_trivial`, `main.tex:594`). -/
theorem card_subgridIntersected_le (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G M : ℕ) (q : Fin H) :
    (Finset.univ.filter fun p : Fin M × Fin M ↦
      SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card ≤ 2 * M - 1 := by
  cases M with
  | zero => simp
  | succ M' =>
    have hcard : (Finset.univ.filter fun p : Fin (M' + 1) × Fin (M' + 1) ↦
        SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card ≤
        (Finset.range (2 * M' + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.val + M' - p.2.val) ?_ ?_
      · intro p _
        simp only [Finset.mem_coe, Finset.mem_range]
        have h1 : p.1.val ≤ M' := Nat.le_of_lt_succ p.1.isLt
        have h2 : p.2.val ≤ M' := Nat.le_of_lt_succ p.2.isLt
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        dsimp only at heq
        have h1a : p₁.2.val ≤ M' := Nat.le_of_lt_succ p₁.2.isLt
        have h2a : p₂.2.val ≤ M' := Nat.le_of_lt_succ p₂.2.isLt
        have hdiag : (p₁.1.val : ℤ) - p₁.2.val = (p₂.1.val : ℤ) - p₂.2.val := by omega
        have ⟨hI, hJ⟩ := subgridIntersected_diag_inj hH hB σA σB G q hp₁ hp₂ hdiag
        exact Prod.ext (Fin.ext hI) (Fin.ext hJ)
    rw [Finset.card_range] at hcard
    omega

/-- **Lemma `lem:subgrid_trivial`** (`main.tex:590-595`):
in an `M × M` subgrid partition of side length `G`, at most `(H - 1) * (2 * M - 1)` subgrids
contain at least one interesting point (in particular `≤ 2 * M * H = 2 * n * H / G`). -/
theorem lemma_subgrid_trivial (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G M : ℕ) :
    (Finset.univ.filter fun p : Fin M × Fin M ↦
      SubgridHasInteresting hH hB σA σB G p.1.val p.2.val).card ≤
      (H - 1) * (2 * M - 1) := by
  let Q := Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H
  have hQcard : Q.card = H - 1 := by
    have hbij : Q.card = (Finset.range (H - 1)).card := by
      refine Finset.card_bij (fun q _ ↦ q.val) ?_ ?_ ?_
      · intro q hq
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [Finset.mem_range]; omega
      · intro q₁ _ q₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hsub :
      (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridHasInteresting hH hB σA σB G p.1.val p.2.val) ⊆
      Q.biUnion fun q ↦ Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridIntersected hH hB σA σB G q p.1.val p.2.val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨r, c, hin, hint⟩
    obtain ⟨hq, hpierced⟩ := isPierced_of_isInteresting hH hB σA σB hint
    rw [Finset.mem_biUnion]
    exact ⟨blockOpt hH hB σA σB r.castSucc c.castSucc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, c, hin, hpierced⟩⟩⟩
  calc (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridHasInteresting hH hB σA σB G p.1.val p.2.val).card
      ≤ (Q.biUnion fun q ↦ Finset.univ.filter fun p : Fin M × Fin M ↦
          SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Q, (Finset.univ.filter fun p : Fin M × Fin M ↦
          SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, (2 * M - 1) :=
        Finset.sum_le_sum fun q _ ↦ card_subgridIntersected_le hH hB σA σB G M q
    _ = Q.card * (2 * M - 1) := by simp
    _ = (H - 1) * (2 * M - 1) := by rw [hQcard]

/-- Exact formalization of the point-addition procedure in `main.tex:627`:
point `(r, unionPerm r)` (of color `rowColor σA r`) is added to subgrid `(I, J)` iff there exists
a demarcation line `q` (`q + 1 < H`) with `rowColor σA r ∈ {q, q + 1}` such that either row `r`
or column `unionPerm r` lies in the pierced interval of demarcation line `q` in subgrid `(I, J)`.
(By `rowPiercedInSubgrid_convex` / `colPiercedInSubgrid_convex`, lying in the interval spanned by
the extreme pierced points of line `q` in subgrid `(I, J)` is equivalent to being pierced.) -/
def PointAddedToSubgrid (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (r : Fin (H * B)) (I J : ℕ) : Prop :=
  ∃ q : Fin H, q.val + 1 < H ∧
    ((rowColor σA r).val = q.val ∨ (rowColor σA r).val = q.val + 1) ∧
    (RowPiercedInSubgrid hH hB σA σB G q I J r ∨
     ColPiercedInSubgrid hH hB σA σB G q I J (unionPerm hB σA σB r))

/-- Defining characterization of `PointAddedToSubgrid`. -/
theorem pointAddedToSubgrid_iff (hH : 0 < H) (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (G : ℕ) (r : Fin (H * B)) (I J : ℕ) :
    PointAddedToSubgrid hH hB σA σB G r I J ↔
      ∃ q : Fin H, q.val + 1 < H ∧
        ((rowColor σA r).val = q.val ∨ (rowColor σA r).val = q.val + 1) ∧
        (RowPiercedInSubgrid hH hB σA σB G q I J r ∨
         ColPiercedInSubgrid hH hB σA σB G q I J (unionPerm hB σA σB r)) := by
  rfl

/-- Computable decidability of `PointAddedToSubgrid`. -/
instance instDecidablePointAddedToSubgrid (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (r : Fin (H * B)) (I J : ℕ) :
    Decidable (PointAddedToSubgrid hH hB σA σB G r I J) :=
  decidable_of_iff' _ (pointAddedToSubgrid_iff hH hB σA σB G r I J)

/-- Key geometric separation lemma for pierced rows: if row `r` is pierced by demarcation line `q`
in subgrid `(I₂, J₂)` with `J₁ < J₂`, then every row pierced by `q` in `(I₁, J₁)` is `≥ r`. -/
theorem rowPiercedInSubgrid_eq_min_of_lt (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (q : Fin H) {I₁ J₁ I₂ J₂ : ℕ}
    {r : Fin (H * B)} (hJ : J₁ < J₂)
    (hp₂ : RowPiercedInSubgrid hH hB σA σB G q I₂ J₂ r) :
    ∀ r' : Fin (H * B), RowPiercedInSubgrid hH hB σA σB G q I₁ J₁ r' → r ≤ r' := by
  intro r' hp'
  rw [rowPiercedInSubgrid_iff] at hp₂ hp'
  by_contra hlt
  push Not at hlt
  have hle_row : r'.succ ≤ r.castSucc := hlt
  have hle_col : subgridBound (H * B) G (J₁ + 1) ≤ subgridBound (H * B) G J₂ := by
    change min ((J₁ + 1) * G) (H * B) ≤ min (J₂ * G) (H * B)
    exact min_le_min_right _ (Nat.mul_le_mul_right G hJ)
  have h1 : q < blockOpt hH hB σA σB r'.succ (subgridBound (H * B) G (J₁ + 1)) := hp'.2.2.2.2
  have h2 : blockOpt hH hB σA σB r.castSucc (subgridBound (H * B) G J₂) ≤ q := hp₂.2.2.2.1
  have h3 := le_trans (blockOpt_mono_row hH hB σA σB hle_row _)
    (blockOpt_mono_col hH hB σA σB _ hle_col)
  exact not_lt_of_ge (le_trans h3 h2) h1

/-- Symmetric geometric separation lemma for pierced columns: if column `c` is pierced by
demarcation line `q` in subgrid `(I₂, J₂)` with `I₁ < I₂`, then every column pierced by `q` in
`(I₁, J₁)` is `≥ c`. -/
theorem colPiercedInSubgrid_eq_min_of_lt (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G : ℕ) (q : Fin H) {I₁ J₁ I₂ J₂ : ℕ}
    {c : Fin (H * B)} (hI : I₁ < I₂)
    (hp₂ : ColPiercedInSubgrid hH hB σA σB G q I₂ J₂ c) :
    ∀ c' : Fin (H * B), ColPiercedInSubgrid hH hB σA σB G q I₁ J₁ c' → c ≤ c' := by
  intro c' hp'
  rw [colPiercedInSubgrid_iff] at hp₂ hp'
  by_contra hlt
  push Not at hlt
  have hle_col : c'.succ ≤ c.castSucc := hlt
  have hle_row : subgridBound (H * B) G (I₁ + 1) ≤ subgridBound (H * B) G I₂ := by
    change min ((I₁ + 1) * G) (H * B) ≤ min (I₂ * G) (H * B)
    exact min_le_min_right _ (Nat.mul_le_mul_right G hI)
  have h1 : q < blockOpt hH hB σA σB (subgridBound (H * B) G (I₁ + 1)) c'.succ := hp'.2.2.2.2
  have h2 : blockOpt hH hB σA σB (subgridBound (H * B) G I₂) c.castSucc ≤ q := hp₂.2.2.2.1
  have h3 := le_trans (blockOpt_mono_row hH hB σA σB hle_row _)
    (blockOpt_mono_col hH hB σA σB _ hle_col)
  exact not_lt_of_ge (le_trans h3 h2) h1

/-- **Sharp Repair of Unlabeled Lemma (`main.tex:629-634`)**:
while a single point may be added to more than `4` subgrid instances (see
`SubgridCounterexample.lean`), the **total** number of `(point, subgrid)` insertions produced by
the procedure of `main.tex:627` across an `M × M` grid of side length `G` is at most
`4 * (H * B) + 2 * (H - 1) * (2 * M - 1)` — in particular `O(n)` whenever `H ≤ G`. -/
theorem total_added_points_le (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G M : ℕ) :
    (Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
      PointAddedToSubgrid hH hB σA σB G x.1 x.2.1.val x.2.2.val).card ≤
      4 * (H * B) + 2 * (H - 1) * (2 * M - 1) := by
  let Q := Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H
  have hQcard : Q.card = H - 1 := by
    have hbij : Q.card = (Finset.range (H - 1)).card := by
      refine Finset.card_bij (fun q _ ↦ q.val) ?_ ?_ ?_
      · intro q hq
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [Finset.mem_range]; omega
      · intro q₁ _ q₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  let Rnon := Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
    ∃ q ∈ Q, ((rowColor σA x.1).val = q.val ∨ (rowColor σA x.1).val = q.val + 1) ∧
      RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val x.1 ∧
      ∃ r' : Fin (H * B), r' < x.1 ∧ RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r'
  let Rmin := Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
    ∃ q ∈ Q, ((rowColor σA x.1).val = q.val ∨ (rowColor σA x.1).val = q.val + 1) ∧
      RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val x.1 ∧
      ∀ r' : Fin (H * B), RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r' → x.1 ≤ r'
  let Cnon := Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
    ∃ q ∈ Q, ((rowColor σA x.1).val = q.val ∨ (rowColor σA x.1).val = q.val + 1) ∧
      ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val (unionPerm hB σA σB x.1) ∧
      ∃ c' : Fin (H * B), c' < unionPerm hB σA σB x.1 ∧
        ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c'
  let Cmin := Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
    ∃ q ∈ Q, ((rowColor σA x.1).val = q.val ∨ (rowColor σA x.1).val = q.val + 1) ∧
      ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val (unionPerm hB σA σB x.1) ∧
      ∀ c' : Fin (H * B),
        ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c' → unionPerm hB σA σB x.1 ≤ c'
  have hcover :
      (Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
        PointAddedToSubgrid hH hB σA σB G x.1 x.2.1.val x.2.2.val) ⊆
      (Rnon ∪ Rmin) ∪ (Cnon ∪ Cmin) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨q, hq, hcol, hrow | hcolP⟩
    · have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      by_cases hmin : ∀ r' : Fin (H * B),
          RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r' → x.1 ≤ r'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqQ, hcol, hrow, hmin⟩))
      · push Not at hmin
        rcases hmin with ⟨r', hr'p, hr'lt⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqQ, hcol, hrow, ⟨r', hr'lt, hr'p⟩⟩))
    · have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      by_cases hmin : ∀ c' : Fin (H * B),
          ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c' →
            unionPerm hB σA σB x.1 ≤ c'
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqQ, hcol, hcolP, hmin⟩))
      · push Not at hmin
        rcases hmin with ⟨c', hc'p, hc'lt⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqQ, hcol, hcolP, ⟨c', hc'lt, hc'p⟩⟩))
  have hRnon : Rnon.card ≤ 2 * (H * B) := by
    have hcard : Rnon.card ≤ (Finset.univ : Finset (Fin (H * B) × Bool)).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ (x.1, decide (∃ q ∈ Q, (rowColor σA x.1).val = q.val ∧
          RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val x.1 ∧
          ∃ r' : Fin (H * B), r' < x.1 ∧
            RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r')))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hrEq, hbEq⟩
      simp only [Rnon, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hsame_q : ∃ q ∈ Q,
          RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val x₁.1 ∧
          (∃ r' < x₁.1, RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val r') ∧
          RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val x₁.1 ∧
          (∃ r' < x₁.1, RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val r') := by
        by_cases hb : ∃ q ∈ Q, (rowColor σA x₁.1).val = q.val ∧
            RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val x₁.1 ∧
            ∃ r' : Fin (H * B), r' < x₁.1 ∧
              RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val r'
        · have hb2 : ∃ q ∈ Q, (rowColor σA x₂.1).val = q.val ∧
              RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val x₂.1 ∧
              ∃ r' : Fin (H * B), r' < x₂.1 ∧
                RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val r' := by
            have := decide_eq_true hb; rw [hbEq] at this; exact of_decide_eq_true this
          rcases hb with ⟨q₁, hq₁, hc₁, hp₁, hr₁⟩
          rcases hb2 with ⟨q₂, hq₂, hc₂, hp₂, hr₂⟩
          have hqEq : q₁ = q₂ := Fin.ext (by rw [← hc₁, hrEq, hc₂])
          subst hqEq; rw [← hrEq] at hp₂ hr₂
          exact ⟨q₁, hq₁, hp₁, hr₁, hp₂, hr₂⟩
        · have hb2 : ¬ ∃ q ∈ Q, (rowColor σA x₂.1).val = q.val ∧
              RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val x₂.1 ∧
              ∃ r' : Fin (H * B), r' < x₂.1 ∧
                RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val r' := by
            intro h; have := decide_eq_true h; rw [← hbEq] at this
            exact hb (of_decide_eq_true this)
          rcases hx₁ with ⟨q₁, hq₁, hc₁ | hc₁, hp₁, hr₁⟩
          · exact absurd ⟨q₁, hq₁, hc₁, hp₁, hr₁⟩ hb
          · rcases hx₂ with ⟨q₂, hq₂, hc₂ | hc₂, hp₂, hr₂⟩
            · exact absurd ⟨q₂, hq₂, hc₂, hp₂, hr₂⟩ hb2
            · have hqEq : q₁ = q₂ := Fin.ext (by rw [hrEq] at hc₁; omega)
              subst hqEq; rw [← hrEq] at hp₂ hr₂
              exact ⟨q₁, hq₁, hp₁, hr₁, hp₂, hr₂⟩
      rcases hsame_q with ⟨q, _, hp₁, ⟨r₁', hr₁'lt, hr₁'p⟩, hp₂, ⟨r₂', hr₂'lt, hr₂'p⟩⟩
      have hIeq : x₁.2.1 = x₂.2.1 := by
        rw [rowPiercedInSubgrid_iff] at hp₁ hp₂
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (x₁.2.1.val + 1) * G ≤ x₂.2.1.val * G := Nat.mul_le_mul_right G hlt
          omega
        · have : (x₂.2.1.val + 1) * G ≤ x₁.2.1.val * G := Nat.mul_le_mul_right G hgt
          omega
      have hJeq : x₁.2.2 = x₂.2.2 := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := rowPiercedInSubgrid_eq_min_of_lt hH hB σA σB G q hlt hp₂ r₁' hr₁'p
          exact not_lt_of_ge hle hr₁'lt
        · have hle := rowPiercedInSubgrid_eq_min_of_lt hH hB σA σB G q hgt hp₁ r₂' hr₂'p
          exact not_lt_of_ge hle hr₂'lt
      exact Prod.ext hrEq (Prod.ext hIeq hJeq)
    simpa [mul_comm] using hcard
  have hCnon : Cnon.card ≤ 2 * (H * B) := by
    have hcard : Cnon.card ≤ (Finset.univ : Finset (Fin (H * B) × Bool)).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ (x.1, decide (∃ q ∈ Q, (rowColor σA x.1).val = q.val ∧
          ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val (unionPerm hB σA σB x.1) ∧
          ∃ c' : Fin (H * B), c' < unionPerm hB σA σB x.1 ∧
            ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c')))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hrEq, hbEq⟩
      simp only [Cnon, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hsame_q : ∃ q ∈ Q,
          ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val (unionPerm hB σA σB x₁.1) ∧
          (∃ c' < unionPerm hB σA σB x₁.1,
            ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val c') ∧
          ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val (unionPerm hB σA σB x₁.1) ∧
          (∃ c' < unionPerm hB σA σB x₁.1,
            ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val c') := by
        by_cases hb : ∃ q ∈ Q, (rowColor σA x₁.1).val = q.val ∧
            ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val (unionPerm hB σA σB x₁.1) ∧
            ∃ c' : Fin (H * B), c' < unionPerm hB σA σB x₁.1 ∧
              ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val c'
        · have hb2 : ∃ q ∈ Q, (rowColor σA x₂.1).val = q.val ∧
              ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val (unionPerm hB σA σB x₂.1) ∧
              ∃ c' : Fin (H * B), c' < unionPerm hB σA σB x₂.1 ∧
                ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val c' := by
            have := decide_eq_true hb; rw [hbEq] at this; exact of_decide_eq_true this
          rcases hb with ⟨q₁, hq₁, hc₁, hp₁, hr₁⟩
          rcases hb2 with ⟨q₂, hq₂, hc₂, hp₂, hr₂⟩
          have hqEq : q₁ = q₂ := Fin.ext (by rw [← hc₁, hrEq, hc₂])
          subst hqEq; rw [← hrEq] at hp₂ hr₂
          exact ⟨q₁, hq₁, hp₁, hr₁, hp₂, hr₂⟩
        · have hb2 : ¬ ∃ q ∈ Q, (rowColor σA x₂.1).val = q.val ∧
              ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val (unionPerm hB σA σB x₂.1) ∧
              ∃ c' : Fin (H * B), c' < unionPerm hB σA σB x₂.1 ∧
                ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val c' := by
            intro h; have := decide_eq_true h; rw [← hbEq] at this
            exact hb (of_decide_eq_true this)
          rcases hx₁ with ⟨q₁, hq₁, hc₁ | hc₁, hp₁, hr₁⟩
          · exact absurd ⟨q₁, hq₁, hc₁, hp₁, hr₁⟩ hb
          · rcases hx₂ with ⟨q₂, hq₂, hc₂ | hc₂, hp₂, hr₂⟩
            · exact absurd ⟨q₂, hq₂, hc₂, hp₂, hr₂⟩ hb2
            · have hqEq : q₁ = q₂ := Fin.ext (by rw [hrEq] at hc₁; omega)
              subst hqEq; rw [← hrEq] at hp₂ hr₂
              exact ⟨q₁, hq₁, hp₁, hr₁, hp₂, hr₂⟩
      rcases hsame_q with ⟨q, _, hp₁, ⟨c₁', hc₁'lt, hc₁'p⟩, hp₂, ⟨c₂', hc₂'lt, hc₂'p⟩⟩
      have hJeq : x₁.2.2 = x₂.2.2 := by
        rw [colPiercedInSubgrid_iff] at hp₁ hp₂
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (x₁.2.2.val + 1) * G ≤ x₂.2.2.val * G := Nat.mul_le_mul_right G hlt
          omega
        · have : (x₂.2.2.val + 1) * G ≤ x₁.2.2.val * G := Nat.mul_le_mul_right G hgt
          omega
      have hIeq : x₁.2.1 = x₂.2.1 := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := colPiercedInSubgrid_eq_min_of_lt hH hB σA σB G q hlt hp₂ c₁' hc₁'p
          exact not_lt_of_ge hle hc₁'lt
        · have hle := colPiercedInSubgrid_eq_min_of_lt hH hB σA σB G q hgt hp₁ c₂' hc₂'p
          exact not_lt_of_ge hle hc₂'lt
      exact Prod.ext hrEq (Prod.ext hIeq hJeq)
    simpa [mul_comm] using hcard
  have hRmin : Rmin.card ≤ (H - 1) * (2 * M - 1) := by
    let T := Q.biUnion fun q ↦
      (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p)
    have hTcard : T.card ≤ (H - 1) * (2 * M - 1) := by
      calc T.card
          ≤ ∑ q ∈ Q, ((Finset.univ.filter fun p : Fin M × Fin M ↦
              SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Q, (Finset.univ.filter fun p : Fin M × Fin M ↦
              SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _q ∈ Q, (2 * M - 1) :=
            Finset.sum_le_sum fun q _ ↦ card_subgridIntersected_le hH hB σA σB G M q
        _ = (H - 1) * (2 * M - 1) := by simp [hQcard]
    have hle : Rmin.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦
          if hx : ∃ q ∈ Q, RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val x.1 ∧
            ∀ r' : Fin (H * B),
              RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r' → x.1 ≤ r'
          then (hx.choose, x.2) else (⟨0, hH⟩, x.2)) ?_ ?_
      · intro x hx
        simp only [Rmin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨q, hq, _, hp, hmin⟩
        have hex : ∃ q ∈ Q, RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val x.1 ∧
            ∀ r' : Fin (H * B),
              RowPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val r' → x.1 ≤ r' :=
          ⟨q, hq, hp, hmin⟩
        simp only [hex, ↓reduceDIte, T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hex.choose_spec with ⟨hq', hp', _⟩
        rcases hp' with ⟨c, hin, hpierced⟩
        exact ⟨hex.choose, hq', x.2, ⟨x.1, c, hin, hpierced⟩, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Rmin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have hex₁ : ∃ q ∈ Q, RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val x₁.1 ∧
            ∀ r' : Fin (H * B),
              RowPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val r' → x₁.1 ≤ r' := by
          rcases hx₁ with ⟨q, hq, _, hp, hmin⟩; exact ⟨q, hq, hp, hmin⟩
        have hex₂ : ∃ q ∈ Q, RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val x₂.1 ∧
            ∀ r' : Fin (H * B),
              RowPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val r' → x₂.1 ≤ r' := by
          rcases hx₂ with ⟨q, hq, _, hp, hmin⟩; exact ⟨q, hq, hp, hmin⟩
        simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hqEq, hpEq⟩
        rcases hex₁.choose_spec with ⟨_, hp₁, hmin₁⟩
        rcases hex₂.choose_spec with ⟨_, hp₂, hmin₂⟩
        rw [← hqEq, ← hpEq] at hp₂ hmin₂
        exact Prod.ext (le_antisymm (hmin₁ x₂.1 hp₂) (hmin₂ x₁.1 hp₁)) hpEq
    exact le_trans hle hTcard
  have hCmin : Cmin.card ≤ (H - 1) * (2 * M - 1) := by
    let T := Q.biUnion fun q ↦
      (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p)
    have hTcard : T.card ≤ (H - 1) * (2 * M - 1) := by
      calc T.card
          ≤ ∑ q ∈ Q, ((Finset.univ.filter fun p : Fin M × Fin M ↦
              SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Q, (Finset.univ.filter fun p : Fin M × Fin M ↦
              SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _q ∈ Q, (2 * M - 1) :=
            Finset.sum_le_sum fun q _ ↦ card_subgridIntersected_le hH hB σA σB G M q
        _ = (H - 1) * (2 * M - 1) := by simp [hQcard]
    have hle : Cmin.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦
          if hx : ∃ q ∈ Q,
            ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val (unionPerm hB σA σB x.1) ∧
            ∀ c' : Fin (H * B),
              ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c' →
                unionPerm hB σA σB x.1 ≤ c'
          then (hx.choose, x.2) else (⟨0, hH⟩, x.2)) ?_ ?_
      · intro x hx
        simp only [Cmin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨q, hq, _, hp, hmin⟩
        have hex : ∃ q ∈ Q,
            ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val (unionPerm hB σA σB x.1) ∧
            ∀ c' : Fin (H * B),
              ColPiercedInSubgrid hH hB σA σB G q x.2.1.val x.2.2.val c' →
                unionPerm hB σA σB x.1 ≤ c' :=
          ⟨q, hq, hp, hmin⟩
        simp only [hex, ↓reduceDIte, T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hex.choose_spec with ⟨hq', hp', _⟩
        rcases hp' with ⟨r, hin, hpierced⟩
        exact ⟨hex.choose, hq', x.2, ⟨r, unionPerm hB σA σB x.1, hin, hpierced⟩, rfl⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Cmin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have hex₁ : ∃ q ∈ Q,
            ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val (unionPerm hB σA σB x₁.1) ∧
            ∀ c' : Fin (H * B),
              ColPiercedInSubgrid hH hB σA σB G q x₁.2.1.val x₁.2.2.val c' →
                unionPerm hB σA σB x₁.1 ≤ c' := by
          rcases hx₁ with ⟨q, hq, _, hp, hmin⟩; exact ⟨q, hq, hp, hmin⟩
        have hex₂ : ∃ q ∈ Q,
            ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val (unionPerm hB σA σB x₂.1) ∧
            ∀ c' : Fin (H * B),
              ColPiercedInSubgrid hH hB σA σB G q x₂.2.1.val x₂.2.2.val c' →
                unionPerm hB σA σB x₂.1 ≤ c' := by
          rcases hx₂ with ⟨q, hq, _, hp, hmin⟩; exact ⟨q, hq, hp, hmin⟩
        simp only [hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hqEq, hpEq⟩
        rcases hex₁.choose_spec with ⟨_, hp₁, hmin₁⟩
        rcases hex₂.choose_spec with ⟨_, hp₂, hmin₂⟩
        rw [← hqEq, ← hpEq] at hp₂ hmin₂
        have hcEq : unionPerm hB σA σB x₁.1 = unionPerm hB σA σB x₂.1 :=
          le_antisymm (hmin₁ _ hp₂) (hmin₂ _ hp₁)
        exact Prod.ext ((unionPerm hB σA σB).injective hcEq) hpEq
    exact le_trans hle hTcard
  have hU1 := Finset.card_union_le (Rnon ∪ Rmin) (Cnon ∪ Cmin)
  have hU2 := Finset.card_union_le Rnon Rmin
  have hU3 := Finset.card_union_le Cnon Cmin
  have hle0 := Finset.card_le_card hcover
  linarith

end Section33Subgrids

end Papers.arxiv_2404_13486
