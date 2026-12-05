module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Crista Arangala, Stephen Bailey, Kristen
   Mazur, "Winning Lights Out with Fibonacci", arXiv:2409.02946 (v1),
   https://arxiv.org/abs/2409.02946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Defs
public import PaperLib.Combinatorics.SimpleGraph.LightsOut.Neighborhood
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# One-Pass Light Chasing on Cylindrical Lights Out Boards

This module formalizes the cylindrical Lights Out board, the one-pass light-chasing strategy,
and the recursive state model from Sections 2 and 3 of Arangala, Bailey, and Mazur
(`arXiv:2409.02946v1`):

1. **Cylindrical board and neighborhood toggling**: an `m × n` cylindrical grid of lights with
   `k` states (`ZMod k`) is modeled as the Cartesian (box) product
   `SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n` equipped with
   `SimpleGraph.neighborhoodToggle` and `SimpleGraph.neighborhoodPlay`.
2. **State recurrence `lightSeq`**: the sequence `S_0 = 0`, `S_1 = -q`,
   `S_{i+2} = -q - S_i - 3 * S_{i+1}` tracking the uniform state of row `i` after turning off
   row `i - 1` during one-pass chasing from uniform initial state `-q (mod k)`.
3. **Key Fact**: for every cylindrical board with `i` rows, `n ≥ 3`
   columns, and `k ≥ 1` states starting uniformly at `-q (mod k)`, one-pass light chasing turns
   off all lights if and only if `(k : ℤ) ∣ lightSeq q i` (equivalently
   `(lightSeq q i : ZMod k) = 0`).

## Main declarations

* `Papers.arxiv_2409_02946.cylinderBoard`: the `m × n` cylindrical grid graph.
* `Papers.arxiv_2409_02946.lightSeq`: the recursive row-state sequence `S_i`.
* `Papers.arxiv_2409_02946.uniformBoard`: the uniform initial configuration `-q (mod k)`.
* `Papers.arxiv_2409_02946.onePassChasingMoves`: the one-pass chasing button-press sequence.
* `Papers.arxiv_2409_02946.onePassChasingResult`: the terminal configuration after one-pass
  chasing.
* `Papers.arxiv_2409_02946.IsOnePassSolvable`: predicate asserting all lights end at `0`.
* `Papers.arxiv_2409_02946.onePassChasingResult_apply`: exact row-by-row terminal state formula.
* `Papers.arxiv_2409_02946.keyFact_onePassSolvable_iff`: Key Fact.

## Source correspondence

* `ArxivVersion1.tex`:
  * Section 2 (lines 68–96) and Figures 1–2:
    `cylinderBoard`, `uniformBoard`, `onePassChasingMoves`, `onePassChasingResult`,
    `IsOnePassSolvable`.
  * Section 3 (lines 100–136) and Table 1:
    `lightSeq`, `lightSeq_zero`, `lightSeq_one`, `lightSeq_add_two`, `lightSeq_one_table`.
  * Key Fact (lines 134–135): `keyFact_onePassSolvable_iff` and
    `keyFact_onePassSolvable_iff_zmod`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02946

open SimpleGraph PaperLib.SimpleGraph Finset

section BoardAndRecurrence

/-- The cylindrical Lights Out board with `m` rows and `n` columns, formed by identifying the
left and right edges of an `m × n` grid (`SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n`). -/
def cylinderBoard (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n

/-- Definitional unfolding of `cylinderBoard`. -/
theorem cylinderBoard_def (m n : ℕ) :
    cylinderBoard m n = SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n :=
  rfl

/-- The row-state recurrence `S_i` for one-pass chasing on a cylindrical Lights Out board when all
lights start in state `-q (mod k)`: `S_0 = 0`, `S_1 = -q`, and
`S_{i+2} = -q - S_i - 3 * S_{i+1}`. -/
def lightSeq (q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => -q
  | i + 2 => -q - lightSeq q i - 3 * lightSeq q (i + 1)

/-- Initial value `lightSeq q 0 = 0`. -/
@[simp, grind =]
theorem lightSeq_zero (q : ℤ) : lightSeq q 0 = 0 :=
  rfl

/-- Initial value `lightSeq q 1 = -q`. -/
@[simp, grind =]
theorem lightSeq_one (q : ℤ) : lightSeq q 1 = -q :=
  rfl

/-- Recurrence relation `lightSeq q (i + 2) = -q - lightSeq q i - 3 * lightSeq q (i + 1)`. -/
@[simp, grind =]
theorem lightSeq_add_two (q : ℤ) (i : ℕ) :
    lightSeq q (i + 2) = -q - lightSeq q i - 3 * lightSeq q (i + 1) :=
  rfl

/-- Verification of Table 1 for `q = 1` and `0 ≤ i ≤ 10`. -/
theorem lightSeq_one_table :
    lightSeq 1 0 = 0 ∧ lightSeq 1 1 = -1 ∧ lightSeq 1 2 = 2 ∧ lightSeq 1 3 = -6 ∧
      lightSeq 1 4 = 15 ∧ lightSeq 1 5 = -40 ∧ lightSeq 1 6 = 104 ∧ lightSeq 1 7 = -273 ∧
      lightSeq 1 8 = 714 ∧ lightSeq 1 9 = -1870 ∧ lightSeq 1 10 = 4895 := by
  decide

/-- The uniform initial light configuration on an `m × n` board with `k` states in which every
light starts in state `k - q ≡ -q (mod k)`. -/
def uniformBoard (m n k : ℕ) (q : ℤ) : Fin m × Fin n → ZMod k :=
  fun _ ↦ -(q : ZMod k)

/-- Evaluation of `uniformBoard` at any cell. -/
@[simp, grind =]
theorem uniformBoard_apply (m n k : ℕ) (q : ℤ) (v : Fin m × Fin n) :
    uniformBoard m n k q v = -(q : ZMod k) :=
  rfl

/-- The list of all vertices in row `r` of an `m × n` board. -/
def rowVertices (m n : ℕ) (r : Fin m) : List (Fin m × Fin n) :=
  (List.finRange n).map fun c ↦ (r, c)

/-- The button-press sequence pressing every button in row `r` `a.val` times (`a : ZMod k`). -/
def rowPress (m n k : ℕ) (r : Fin m) (a : ZMod k) : List (Fin m × Fin n) :=
  (List.range a.val).flatMap fun _ ↦ rowVertices m n r

/-- The full one-pass light-chasing move sequence on an `m × n` cylindrical board with `k` states
starting from uniform state `-q (mod k)`: for each row `r = 1, ..., m - 1`, every button in row
`r` is pressed `-S_r (mod k)` times to extinguish row `r - 1`. -/
def onePassChasingMoves (m n k : ℕ) (q : ℤ) : List (Fin m × Fin n) :=
  (List.range (m - 1)).flatMap fun j ↦
    if hj : j + 1 < m then
      rowPress m n k ⟨j + 1, hj⟩ (-(lightSeq q (j + 1) : ZMod k))
    else []

/-- The terminal light configuration after executing one-pass light chasing on `cylinderBoard m n`
starting from `uniformBoard m n k q`. -/
noncomputable def onePassChasingResult (m n k : ℕ) (q : ℤ) : Fin m × Fin n → ZMod k :=
  neighborhoodPlay (cylinderBoard m n) (onePassChasingMoves m n k q) (uniformBoard m n k q)

/-- Definitional unfolding of `onePassChasingResult`. -/
theorem onePassChasingResult_def (m n k : ℕ) (q : ℤ) :
    onePassChasingResult m n k q =
      neighborhoodPlay (cylinderBoard m n) (onePassChasingMoves m n k q) (uniformBoard m n k q) :=
  rfl

/-- A cylindrical Lights Out game with `m` rows, `n` columns, and `k` states starting uniformly at
`-q (mod k)` is one-pass solvable if one-pass light chasing turns off all lights. -/
def IsOnePassSolvable (m n k : ℕ) (q : ℤ) : Prop :=
  onePassChasingResult m n k q = 0

/-- Definitional characterization of `IsOnePassSolvable`. -/
theorem isOnePassSolvable_def (m n k : ℕ) (q : ℤ) :
    IsOnePassSolvable m n k q ↔ onePassChasingResult m n k q = 0 :=
  Iff.rfl

/-- Every one-pass solvable board configuration is winnable in the neighborhood Lights Out game on
`cylinderBoard m n`. -/
theorem IsOnePassSolvable.isNeighborhoodWinnable {m n k : ℕ} {q : ℤ}
    (h : IsOnePassSolvable m n k q) :
    IsNeighborhoodWinnable (cylinderBoard m n) (uniformBoard m n k q) :=
  ⟨onePassChasingMoves m n k q, h⟩

end BoardAndRecurrence

section RowChasingAnalysis

private lemma count_rowVertices {m n : ℕ} (r : Fin m) (v : Fin m × Fin n) :
    (rowVertices m n r).count v = if v.1 = r then 1 else 0 := by
  rcases v with ⟨r', c'⟩
  rw [rowVertices, List.count_eq_countP, List.countP_map]
  by_cases hr : r' = r
  · subst hr
    simp only [↓reduceIte]
    have hpred :
        ((fun x : Fin m × Fin n ↦ x == (r', c')) ∘ fun c : Fin n ↦ (r', c)) =
          (fun c : Fin n ↦ c == c') := by
      funext c
      simp
    rw [hpred, ← List.count_eq_countP, List.count_finRange]
  · simp only [hr, ↓reduceIte]
    rw [List.countP_eq_zero]
    intro c _
    simp [Ne.symm hr]

private lemma count_rowPress {m n k : ℕ} (r : Fin m) (a : ZMod k) (v : Fin m × Fin n) :
    (rowPress m n k r a).count v = if v.1 = r then a.val else 0 := by
  simp [rowPress, List.count_flatMap, Function.comp_def, count_rowVertices]

private lemma fin_add_one_val {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    (c + ⟨1, by omega⟩).val = if c.val + 1 = n then 0 else c.val + 1 := by
  have hc := c.isLt
  simp only [Fin.val_add]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.val_sub]
  split_ifs with h
  · have heq : n - b.val + a.val = n + (a.val - b.val) := by omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_one_val {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    (c - ⟨1, by omega⟩).val = if c.val = 0 then n - 1 else c.val - 1 := by
  have hc := c.isLt
  rw [fin_sub_val]
  dsimp only
  split_ifs <;> omega

private lemma cycleGraph_three_le_neighbors {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    (cycleGraph n).neighborFinset c = {c - ⟨1, by omega⟩, c + ⟨1, by omega⟩} := by
  have hc := c.isLt
  ext c'
  have hc' := c'.isLt
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, cycleGraph_adj',
    Fin.ext_iff, Fin.ext_iff]
  simp only [fin_sub_val, fin_sub_one_val hn c, fin_add_one_val hn c]
  split_ifs <;> omega

private lemma cycleGraph_sub_one_ne_add_one {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    c - ⟨1, by omega⟩ ≠ c + ⟨1, by omega⟩ := by
  have hc := c.isLt
  intro h
  have hval := congrArg Fin.val h
  rw [fin_sub_one_val hn c, fin_add_one_val hn c] at hval
  split_ifs at hval <;> omega

private lemma cylinderBoard_mulVec_rowIndicator {m n k : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cylinderBoard m n).Adj] (r : Fin m) (a : ZMod k) (v : Fin m × Fin n) :
    (neighborhoodMatrix (cylinderBoard m n) (ZMod k)).mulVec
        (fun u : Fin m × Fin n ↦ if u.1 = r then a else 0) v =
      if v.1 = r then 3 * a
      else if v.1.val + 1 = r.val ∨ r.val + 1 = v.1.val then a
      else 0 := by
  classical
  rcases v with ⟨r', c'⟩
  rw [neighborhoodMatrix_mulVec_apply]
  let x : Fin m × Fin n → ZMod k := fun u ↦ if u.1 = r then a else 0
  have hsplit :
      (cylinderBoard m n).neighborFinset (r', c') =
        ((pathGraph m).neighborFinset r' ×ˢ {c'}) ∪ ({r'} ×ˢ (cycleGraph n).neighborFinset c') := by
    ext ⟨r'', c''⟩
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    rw [cylinderBoard_def, SimpleGraph.boxProd_adj]
    tauto
  have hdisj :
      Disjoint ((pathGraph m).neighborFinset r' ×ˢ {c'})
        ({r'} ×ˢ (cycleGraph n).neighborFinset c') := by
    rw [Finset.disjoint_left]
    intro ⟨r'', c''⟩ h1 h2
    simp only [Finset.mem_product, mem_neighborFinset, Finset.mem_singleton] at h1 h2
    rcases h2 with ⟨hr2, _⟩
    subst hr2
    exact SimpleGraph.irrefl _ h1.1
  rw [hsplit, Finset.sum_union hdisj]
  have hhoriz :
      ∑ u ∈ {r'} ×ˢ (cycleGraph n).neighborFinset c', x u =
        if r' = r then 2 * a else 0 := by
    rw [Finset.sum_product, Finset.sum_singleton, cycleGraph_three_le_neighbors hn c',
      Finset.sum_pair (cycleGraph_sub_one_ne_add_one hn c')]
    dsimp [x]
    split_ifs <;> ring
  have hvert :
      ∑ u ∈ (pathGraph m).neighborFinset r' ×ˢ {c'}, x u =
        if r'.val + 1 = r.val ∨ r.val + 1 = r'.val then a else 0 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_singleton]
    by_cases hadj : r'.val + 1 = r.val ∨ r.val + 1 = r'.val
    · have hmem : r ∈ (pathGraph m).neighborFinset r' := by
        rw [mem_neighborFinset, pathGraph_adj]
        exact hadj
      simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [x]
      · intro r'' _ hne
        simp [x, hne]
      · intro hnot
        exact absurd hmem hnot
    · simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro r'' hr''
      rw [mem_neighborFinset, pathGraph_adj] at hr''
      have hne : r'' ≠ r := by
        intro hEq
        subst hEq
        exact hadj hr''
      simp [x, hne]
  rw [hvert, hhoriz]
  dsimp [x]
  split_ifs <;> first | omega | ring

private lemma neighborhoodPlay_rowPress {m n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (r : Fin m) (a : ZMod k) (lam : Fin m × Fin n → ZMod k) (v : Fin m × Fin n) :
    (neighborhoodPlay (cylinderBoard m n) (rowPress m n k r a) lam) v =
      lam v +
        if v.1 = r then 3 * a
        else if v.1.val + 1 = r.val ∨ r.val + 1 = v.1.val then a
        else 0 := by
  classical
  have : NeZero k := ⟨by omega⟩
  rw [neighborhoodPlay_eq_add_neighborhoodMatrix_mulVec, Pi.add_apply]
  have hvec :
      (fun u : Fin m × Fin n ↦ (((rowPress m n k r a).count u : ℕ) : ZMod k)) =
        (fun u : Fin m × Fin n ↦ if u.1 = r then a else 0) := by
    funext u
    rw [count_rowPress]
    split_ifs
    · exact ZMod.natCast_zmod_val a
    · simp
  rw [hvec, cylinderBoard_mulVec_rowIndicator hn r a v]

private def chasingPrefix (m n k : ℕ) (q : ℤ) (s : ℕ) : List (Fin m × Fin n) :=
  (List.range s).flatMap fun j ↦
    if hj : j + 1 < m then
      rowPress m n k ⟨j + 1, hj⟩ (-(lightSeq q (j + 1) : ZMod k))
    else []

private lemma chasingPrefix_succ {m n k : ℕ} (q : ℤ) {s : ℕ} (hs : s + 1 < m) :
    chasingPrefix m n k q (s + 1) =
      chasingPrefix m n k q s ++
        rowPress m n k ⟨s + 1, hs⟩ (-(lightSeq q (s + 1) : ZMod k)) := by
  simp [chasingPrefix, List.range_succ, List.flatMap_append, hs]

private lemma chasingPrefix_invariant {m n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (q : ℤ)
    {s : ℕ} (hs : s < m) (v : Fin m × Fin n) :
    (neighborhoodPlay (cylinderBoard m n) (chasingPrefix m n k q s) (uniformBoard m n k q)) v =
      if v.1.val < s then 0
      else if v.1.val = s then (lightSeq q (s + 1) : ZMod k)
      else if v.1.val = s + 1 then -(q : ZMod k) - (lightSeq q s : ZMod k)
      else -(q : ZMod k) := by
  induction s with
  | zero =>
    simp only [chasingPrefix, List.range_zero, List.flatMap_nil, neighborhoodPlay_nil,
      uniformBoard_apply, lightSeq_zero, Int.cast_zero, sub_zero]
    split_ifs <;> first | omega | simp [lightSeq_one]
  | succ s ih =>
    have hs_lt : s < m := by omega
    rw [chasingPrefix_succ q hs, neighborhoodPlay_append,
      neighborhoodPlay_rowPress hn hk ⟨s + 1, hs⟩ (-(lightSeq q (s + 1) : ZMod k)), ih hs_lt]
    simp only [Fin.ext_iff]
    have hrec : (lightSeq q (s + 2) : ZMod k) =
        -(q : ZMod k) - (lightSeq q s : ZMod k) - 3 * (lightSeq q (s + 1) : ZMod k) := by
      rw [lightSeq_add_two]
      push_cast
      rfl
    split_ifs <;>
      first
      | omega
      | (rw [show s + 1 + 1 = s + 2 by omega, hrec]; ring)
      | ring

/-- Exact cell-by-cell state of the cylindrical board after one-pass light chasing (`n ≥ 3` columns
and `k ≥ 1` states): every row above the bottom row is `0`, and every light in the bottom row
(`r.val = i - 1`) has state `(lightSeq q i : ZMod k)`. -/
theorem onePassChasingResult_apply {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (q : ℤ)
    (v : Fin i × Fin n) :
    onePassChasingResult i n k q v =
      if v.1.val + 1 = i then (lightSeq q i : ZMod k) else 0 := by
  have hi : 1 ≤ i := Nat.lt_of_le_of_lt (Nat.zero_le _) v.1.isLt
  change (neighborhoodPlay (cylinderBoard i n) (chasingPrefix i n k q (i - 1))
    (uniformBoard i n k q)) v = _
  rw [chasingPrefix_invariant hn hk q (by omega : i - 1 < i)]
  have hv_lt : v.1.val < i := v.1.isLt
  split_ifs <;> first | omega | (rw [show i - 1 + 1 = i by omega]) | rfl

/-- **Key Fact, modular form.** A cylindrical Lights Out game with `i`
rows, `n ≥ 3` columns, and `k ≥ 1` states starting uniformly at `-q (mod k)` is one-pass solvable
if and only if `(lightSeq q i : ZMod k) = 0`. -/
theorem keyFact_onePassSolvable_iff_zmod {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (q : ℤ) :
    IsOnePassSolvable i n k q ↔ (lightSeq q i : ZMod k) = 0 := by
  rw [isOnePassSolvable_def, funext_iff]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · constructor
    · intro h
      have hv := h (⟨i - 1, by omega⟩, ⟨0, by omega⟩)
      rw [onePassChasingResult_apply hn hk q] at hv
      simpa [show i - 1 + 1 = i by omega] using hv
    · intro h0 v
      rw [onePassChasingResult_apply hn hk q, Pi.zero_apply]
      split_ifs
      · exact h0
      · rfl

/-- **Key Fact.** A cylindrical Lights Out game with `i` rows, `n ≥ 3`
columns, and `k ≥ 1` states starting uniformly at `-q (mod k)` is one-pass solvable if and only
if `k ∣ S_i`, i.e. `S_i ≡ 0 (mod k)`. -/
theorem keyFact_onePassSolvable_iff {i n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (q : ℤ) :
    IsOnePassSolvable i n k q ↔ (k : ℤ) ∣ lightSeq q i := by
  rw [keyFact_onePassSolvable_iff_zmod hn hk q, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Concrete verification of Figure 2 and Section 2 (line 85): a `5 × 4`
cylindrical board with `4` states starting at `3 ≡ -1 (mod 4)` (`q = 1`) is one-pass solvable;
a `6 × 4` board is also one-pass solvable since `S_6 = 104 = 4 * 26`, whereas a `7 × 4` board
(`S_7 = -273`) is not one-pass solvable. -/
theorem fourStates_fiveRows_sixRows_solvable_sevenRows_not :
    IsOnePassSolvable 5 4 4 1 ∧ IsOnePassSolvable 6 4 4 1 ∧ ¬ IsOnePassSolvable 7 4 4 1 := by
  simp only [keyFact_onePassSolvable_iff (by decide : 3 ≤ 4) (by decide : 1 ≤ 4)]
  decide

/-- Concrete verification from Section 3 (line 136): with `5` states and brightest start (`q = 1`),
boards of `4`, `5`, `9`, or `10` rows (`n ≥ 3` columns) are one-pass solvable, while with `2`
states, boards of `4` or `7` rows are not one-pass solvable. -/
theorem sectionThree_smallBoard_examples {n : ℕ} (hn : 3 ≤ n) :
    (IsOnePassSolvable 4 n 5 1 ∧ IsOnePassSolvable 5 n 5 1 ∧
      IsOnePassSolvable 9 n 5 1 ∧ IsOnePassSolvable 10 n 5 1) ∧
    (¬ IsOnePassSolvable 4 n 2 1 ∧ ¬ IsOnePassSolvable 7 n 2 1) := by
  simp only [keyFact_onePassSolvable_iff hn (by decide : 1 ≤ 5),
    keyFact_onePassSolvable_iff hn (by decide : 1 ≤ 2)]
  decide

end RowChasingAnalysis

end Papers.arxiv_2409_02946
