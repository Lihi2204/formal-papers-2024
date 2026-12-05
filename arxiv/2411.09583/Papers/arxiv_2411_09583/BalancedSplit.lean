module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09583.BlockDefs

import Mathlib.Tactic.Linarith

/-!
# Balanced Midpoint-and-Boundary Split for Adaptive NUFHT Subdivision

Single-box balanced midpoint-and-boundary splitting of rectangular matrix index blocks with respect
to sorted frequency/spatial nodes `ω`, `r`, asymptotic threshold `z`, and direct-evaluation area
threshold `minSize`. All results are proved under standard Lean axioms.

## Main declarations

* `findColSplit`, `findRowSplit`: Exact boundary split indices along a row or column.
* `balancedBoundarySplit`: Single-box adaptive split returning local, asymptotic, direct, and
  remaining mixed subblocks.
* `balancedBoundarySplit_spec`: Partition, subblock containment, area, dimension-halving,
  disjointness, and monotonicity classification invariants for a single split.
* `balancedBoundarySplit_spaceFreq_le`: Space-frequency area subadditivity across asymptotic and
  mixed children.
* `balancedBoundarySplit_of_le`, `balancedBoundarySplit_of_lt`: Pure-local and pure-asymptotic
  base-case evaluations.

## Source correspondence

* `src/methods.tex` (lines 9–43, 96–100, 134–166) and `src/subdiv-algo.tex` (lines 1–14) of
  `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

public section

/-! ## Boundary Search and Single-Box Splitting -/

private def mkBlock? {m n : ℕ} (rs re cs ce : ℕ) (hrm : re ≤ m) (hcm : ce ≤ n) :
    Option (IndexBlock m n) :=
  if h : rs < re ∧ cs < ce then some ⟨rs, re, cs, ce, h.1, hrm, h.2, hcm⟩ else none

private lemma mkBlock?_def {m n : ℕ} (rs re cs ce : ℕ) (hrm : re ≤ m) (hcm : ce ≤ n) :
    mkBlock? rs re cs ce hrm hcm =
      if h : rs < re ∧ cs < ce then some ⟨rs, re, cs, ce, h.1, hrm, h.2, hcm⟩ else none := by rfl

private lemma mkBlock?_eq_some_iff {m n : ℕ} {rs re cs ce : ℕ} {hrm : re ≤ m} {hcm : ce ≤ n}
    {b : IndexBlock m n} : mkBlock? rs re cs ce hrm hcm = some b ↔
      ∃ h : rs < re ∧ cs < ce, b = ⟨rs, re, cs, ce, h.1, hrm, h.2, hcm⟩ := by
  rw [mkBlock?_def]; split_ifs with h <;> simp [h, eq_comm]

private lemma mem_mkBlock?_toList {m n : ℕ} {rs re cs ce : ℕ} {hrm : re ≤ m} {hcm : ce ≤ n}
    {b : IndexBlock m n} : b ∈ (mkBlock? rs re cs ce hrm hcm).toList ↔
      ∃ h : rs < re ∧ cs < ce, b = ⟨rs, re, cs, ce, h.1, hrm, h.2, hcm⟩ :=
  Option.mem_toList.trans mkBlock?_eq_some_iff

private noncomputable def boundaryFinset (lo hi : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  insert hi (@Finset.filter ℕ P (Classical.decPred P) (Finset.Ico lo hi))

private noncomputable def findBoundary (lo hi : ℕ) (_hlo : lo < hi) (P : ℕ → Prop) : ℕ :=
  (boundaryFinset lo hi P).min' (Finset.insert_nonempty _ _)

private lemma le_findBoundary (lo hi : ℕ) (hlo : lo < hi) (P : ℕ → Prop) :
    lo ≤ findBoundary lo hi hlo P := by
  classical
  rcases Finset.mem_insert.mp
      (Finset.min'_mem (boundaryFinset lo hi P) (Finset.insert_nonempty _ _)) with h | h
  · change findBoundary lo hi hlo P = hi at h; rw [h]; exact le_of_lt hlo
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1

private lemma findBoundary_le (lo hi : ℕ) (hlo : lo < hi) (P : ℕ → Prop) :
    findBoundary lo hi hlo P ≤ hi :=
  Finset.min'_le (boundaryFinset lo hi P) hi (Finset.mem_insert_self _ _)

private lemma prop_of_findBoundary_lt {lo hi : ℕ} {hlo : lo < hi} {P : ℕ → Prop}
    (hlt : findBoundary lo hi hlo P < hi) : P (findBoundary lo hi hlo P) := by
  classical
  exact (Finset.mem_filter.mp ((Finset.mem_insert.mp
    (Finset.min'_mem (boundaryFinset lo hi P) (Finset.insert_nonempty _ _))).resolve_left
    (ne_of_lt hlt))).2

private lemma not_prop_of_lt_findBoundary {lo hi : ℕ} {hlo : lo < hi} {P : ℕ → Prop}
    {k : ℕ} (hk₀ : lo ≤ k) (hk₁ : k < findBoundary lo hi hlo P) : ¬ P k := by
  classical
  intro hpk; have hlt : k < hi := lt_of_lt_of_le hk₁ (findBoundary_le lo hi hlo P)
  have hle : findBoundary lo hi hlo P ≤ k := Finset.min'_le (boundaryFinset lo hi P) k
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk₀, hlt⟩, hpk⟩))
  omega

private lemma lt_findBoundary_of_not {lo hi : ℕ} {hlo : lo < hi} {P : ℕ → Prop} (hn : ¬ P lo) :
    lo < findBoundary lo hi hlo P := by
  have hle := le_findBoundary lo hi hlo P; by_contra hnot
  exact hn ((show findBoundary lo hi hlo P = lo by omega) ▸ prop_of_findBoundary_lt (by omega))

private lemma findBoundary_lt_of_prop {lo hi : ℕ} {hlo : lo < hi} {P : ℕ → Prop}
    (hp : P (hi - 1)) : findBoundary lo hi hlo P < hi := by
  classical
  have hle : findBoundary lo hi hlo P ≤ hi - 1 :=
    Finset.min'_le (boundaryFinset lo hi P) (hi - 1) (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩))
  omega

/-- Smallest column index in `[b.colStart, b.colEnd]` where `ω j * r k > z` (or `b.colEnd`). -/
noncomputable def findColSplit {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (b : IndexBlock m n) (j : Fin m) : ℕ :=
  findBoundary b.colStart b.colEnd b.hCol
    (fun k ↦ ∃ hk : k < b.colEnd, z < ω j * r ⟨k, lt_of_lt_of_le hk b.hColMax⟩)

/-- Smallest row index in `[b.rowStart, b.rowEnd]` where `ω j * r k > z` (or `b.rowEnd`). -/
noncomputable def findRowSplit {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (b : IndexBlock m n) (k : Fin n) : ℕ :=
  findBoundary b.rowStart b.rowEnd b.hRow
    (fun j ↦ ∃ hj : j < b.rowEnd, z < ω ⟨j, lt_of_lt_of_le hj b.hRowMax⟩ * r k)

private lemma lt_of_findColSplit_lt {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ} {z : ℝ}
    {b : IndexBlock m n} {j : Fin m} (hk : findColSplit ω r z b j < b.colEnd) :
    z < ω j * r ⟨findColSplit ω r z b j, lt_of_lt_of_le hk b.hColMax⟩ :=
  (prop_of_findBoundary_lt hk).2

private lemma le_of_lt_findColSplit {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ} {z : ℝ}
    {b : IndexBlock m n} {j : Fin m} {k : Fin n}
    (hk₀ : b.colStart ≤ (k : ℕ)) (hk₁ : (k : ℕ) < findColSplit ω r z b j) : ω j * r k ≤ z := by
  by_contra hnot; push Not at hnot
  exact not_prop_of_lt_findBoundary hk₀ hk₁
    ⟨lt_of_lt_of_le hk₁ (findBoundary_le _ _ _ _), by simpa using hnot⟩

private lemma lt_of_findRowSplit_lt {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ} {z : ℝ}
    {b : IndexBlock m n} {k : Fin n} (hj : findRowSplit ω r z b k < b.rowEnd) :
    z < ω ⟨findRowSplit ω r z b k, lt_of_lt_of_le hj b.hRowMax⟩ * r k :=
  (prop_of_findBoundary_lt hj).2

private lemma le_of_lt_findRowSplit {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ} {z : ℝ}
    {b : IndexBlock m n} {k : Fin n} {j : Fin m}
    (hj₀ : b.rowStart ≤ (j : ℕ)) (hj₁ : (j : ℕ) < findRowSplit ω r z b k) : ω j * r k ≤ z := by
  by_contra hnot; push Not at hnot
  exact not_prop_of_lt_findBoundary hj₀ hj₁
    ⟨lt_of_lt_of_le hj₁ (findBoundary_le _ _ _ _), by simpa using hnot⟩

private def childDirects {m n : ℕ} (minSize : ℕ) (c : Option (IndexBlock m n)) :
    List (IndexBlock m n) :=
  match c with | none => [] | some b => if b.area ≤ minSize then [b] else []

private def childMixed {m n : ℕ} (minSize : ℕ) (c : Option (IndexBlock m n)) :
    List (IndexBlock m n) :=
  match c with | none => [] | some b => if b.area ≤ minSize then [] else [b]

private lemma childDM_perm {m n : ℕ} (minSize : ℕ) (c : Option (IndexBlock m n)) :
    (childDirects minSize c ++ childMixed minSize c).Perm c.toList := by
  cases c with
  | none => simp [childDirects, childMixed]
  | some b => dsimp only [childDirects, childMixed]; split_ifs <;> simp

private lemma mem_childDirects_iff {m n : ℕ} {minSize : ℕ} {c : Option (IndexBlock m n)}
    {b : IndexBlock m n} : b ∈ childDirects minSize c ↔ c = some b ∧ b.area ≤ minSize := by
  cases c with
  | none => simp [childDirects]
  | some x =>
    dsimp only [childDirects]; split_ifs with h
    · simp only [List.mem_singleton, Option.some.injEq]
      exact ⟨fun hx ↦ ⟨hx.symm, hx ▸ h⟩, fun ⟨hx, _⟩ ↦ hx.symm⟩
    · simp only [List.not_mem_nil, Option.some.injEq, false_iff, not_and]; rintro rfl; exact h

private lemma mem_childMixed_iff {m n : ℕ} {minSize : ℕ} {c : Option (IndexBlock m n)}
    {b : IndexBlock m n} : b ∈ childMixed minSize c ↔ c = some b ∧ ¬ b.area ≤ minSize := by
  cases c with
  | none => simp [childMixed]
  | some x =>
    dsimp only [childMixed]; split_ifs with h
    · simp only [List.not_mem_nil, Option.some.injEq, false_iff, not_and]
      rintro rfl hn; exact hn h
    · simp only [List.mem_singleton, Option.some.injEq]
      exact ⟨fun hx ↦ ⟨hx.symm, hx ▸ h⟩, fun ⟨hx, _⟩ ↦ hx.symm⟩

private def quadSplit {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    (jCut kCut : ℕ) (hj : jCut ≤ b.rowEnd) (hk : kCut ≤ b.colEnd) : SplitOutcome m n :=
  let ul? :=
    mkBlock? b.rowStart jCut b.colStart kCut (le_trans hj b.hRowMax) (le_trans hk b.hColMax)
  let lr? := mkBlock? jCut b.rowEnd kCut b.colEnd b.hRowMax b.hColMax
  let ur? := mkBlock? b.rowStart jCut kCut b.colEnd (le_trans hj b.hRowMax) b.hColMax
  let ll? := mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax (le_trans hk b.hColMax)
  { locs := ul?.toList, asys := lr?.toList
    directs := childDirects minSize ur? ++ childDirects minSize ll?
    mixed := childMixed minSize ur? ++ childMixed minSize ll? }

/-- Balanced midpoint-and-boundary split of box `b` relative to `ω`, `r`, `z`, and `minSize`. -/
noncomputable def balancedBoundarySplit {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n) : SplitOutcome m n := by
  classical
  exact
    if h1 : ω b.lastRow * r b.lastCol ≤ z then ⟨[b], [], [], []⟩
    else if h2 : z < ω b.firstRow * r b.firstCol then ⟨[], [b], [], []⟩
    else if hRow1 : b.numRows = 1 then
      let kSplit := findColSplit ω r z b b.firstRow
      have hcol₀ : (⟨b.colStart, lt_of_lt_of_le b.hCol b.hColMax⟩ : Fin n) = b.firstCol :=
        Fin.ext (IndexBlock.firstCol_val b).symm
      have hkc : b.colStart < kSplit :=
        lt_findBoundary_of_not fun ⟨_, hx⟩ ↦ h2 (by rwa [← hcol₀])
      have hke : kSplit < b.colEnd := findBoundary_lt_of_prop ⟨by have := b.hCol; omega, by
        have hfr : b.firstRow = b.lastRow := by
          ext; simp only [IndexBlock.firstRow_val, IndexBlock.lastRow_val]
          rw [IndexBlock.numRows_def] at hRow1; omega
        have hcol₁ : (⟨b.colEnd - 1, by have := b.hCol; have := b.hColMax; omega⟩ : Fin n) =
            b.lastCol := Fin.ext (IndexBlock.lastCol_val b).symm
        rw [hfr, hcol₁]; exact lt_of_not_ge h1⟩
      ⟨[⟨b.rowStart, b.rowEnd, b.colStart, kSplit, b.hRow, b.hRowMax, hkc,
          le_trans (findBoundary_le _ _ _ _) b.hColMax⟩],
       [⟨b.rowStart, b.rowEnd, kSplit, b.colEnd, b.hRow, b.hRowMax, hke, b.hColMax⟩], [], []⟩
    else if hCol1 : b.numCols = 1 then
      let jSplit := findRowSplit ω r z b b.firstCol
      have hrow₀ : (⟨b.rowStart, lt_of_lt_of_le b.hRow b.hRowMax⟩ : Fin m) = b.firstRow :=
        Fin.ext (IndexBlock.firstRow_val b).symm
      have hjr : b.rowStart < jSplit :=
        lt_findBoundary_of_not fun ⟨_, hx⟩ ↦ h2 (by rwa [← hrow₀])
      have hje : jSplit < b.rowEnd := findBoundary_lt_of_prop ⟨by have := b.hRow; omega, by
        have hfc : b.firstCol = b.lastCol := by
          ext; simp only [IndexBlock.firstCol_val, IndexBlock.lastCol_val]
          rw [IndexBlock.numCols_def] at hCol1; omega
        have hrow₁ : (⟨b.rowEnd - 1, by have := b.hRow; have := b.hRowMax; omega⟩ : Fin m) =
            b.lastRow := Fin.ext (IndexBlock.lastRow_val b).symm
        rw [hfc, hrow₁]; exact lt_of_not_ge h1⟩
      ⟨[⟨b.rowStart, jSplit, b.colStart, b.colEnd, hjr,
          le_trans (findBoundary_le _ _ _ _) b.hRowMax, b.hCol, b.hColMax⟩],
       [⟨jSplit, b.rowEnd, b.colStart, b.colEnd, hje, b.hRowMax, b.hCol, b.hColMax⟩], [], []⟩
    else if b.numRows ≤ b.numCols then
      let jMid := b.rowStart + b.numRows / 2
      have hjMid : jMid < b.rowEnd := by
        dsimp only [jMid]; have := b.numRows_pos; have := b.numRows_def; omega
      quadSplit minSize b jMid (findColSplit ω r z b ⟨jMid, lt_of_lt_of_le hjMid b.hRowMax⟩)
        (le_of_lt hjMid) (findBoundary_le _ _ _ _)
    else
      let kMid := b.colStart + b.numCols / 2
      have hkMid : kMid < b.colEnd := by
        dsimp only [kMid]; have := b.numCols_pos; have := b.numCols_def; omega
      quadSplit minSize b (findRowSplit ω r z b ⟨kMid, lt_of_lt_of_le hkMid b.hColMax⟩) kMid
        (findBoundary_le _ _ _ _) (le_of_lt hkMid)

/-- When the largest corner product is at most `z`, `balancedBoundarySplit` emits `[b]` as local. -/
theorem balancedBoundarySplit_of_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n) (h : ω b.lastRow * r b.lastCol ≤ z) :
    balancedBoundarySplit ω r z minSize b = ⟨[b], [], [], []⟩ := by
  classical
  unfold balancedBoundarySplit
  split_ifs
  rfl

/-- When the largest corner exceeds `z` and the smallest corner strictly exceeds `z`,
`balancedBoundarySplit` emits `[b]` as asymptotic. -/
theorem balancedBoundarySplit_of_lt {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n)
    (h1 : ¬ (ω b.lastRow * r b.lastCol ≤ z)) (h2 : z < ω b.firstRow * r b.firstCol) :
    balancedBoundarySplit ω r z minSize b = ⟨[], [b], [], []⟩ := by
  classical
  unfold balancedBoundarySplit
  split_ifs
  rfl

private def allOut {m n : ℕ} (o : SplitOutcome m n) : List (IndexBlock m n) :=
  o.locs ++ o.asys ++ o.directs ++ o.mixed

private lemma quadSplit_dm_perm {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₁ : jCut ≤ b.rowEnd) (hk₁ : kCut ≤ b.colEnd) :
    let q := quadSplit minSize b jCut kCut hj₁ hk₁
    (q.directs ++ q.mixed).Perm
      ((mkBlock? b.rowStart jCut kCut b.colEnd (le_trans hj₁ b.hRowMax) b.hColMax).toList ++
       (mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax (le_trans hk₁ b.hColMax)).toList) := by
  intro q
  let ur? := mkBlock? b.rowStart jCut kCut b.colEnd (le_trans hj₁ b.hRowMax) b.hColMax
  let ll? := mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax (le_trans hk₁ b.hColMax)
  have hmid : (childDirects minSize ur? ++ childDirects minSize ll? ++
      (childMixed minSize ur? ++ childMixed minSize ll?)).Perm
      ((childDirects minSize ur? ++ childMixed minSize ur?) ++
       (childDirects minSize ll? ++ childMixed minSize ll?)) := by
    simp only [List.append_assoc]; refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  exact hmid.trans ((childDM_perm minSize ur?).append (childDM_perm minSize ll?))

private lemma quadSplit_rowColDisjoint {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₁ : jCut ≤ b.rowEnd) (hk₁ : kCut ≤ b.colEnd) :
    let q := quadSplit minSize b jCut kCut hj₁ hk₁
    (q.directs ++ q.mixed).Pairwise
      (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
  intro q; refine List.Perm.pairwise (quadSplit_dm_perm minSize b hj₁ hk₁).symm ?_
    (fun h ↦ ⟨IndexBlock.rowDisjoint_symm h.1, IndexBlock.colDisjoint_symm h.2⟩)
  rw [List.pairwise_append]
  refine ⟨by cases mkBlock? _ _ _ _ _ _ <;> simp, by cases mkBlock? _ _ _ _ _ _ <;> simp, ?_⟩
  intro u hu l hl; rcases mem_mkBlock?_toList.mp hu with ⟨_, rfl⟩
  rcases mem_mkBlock?_toList.mp hl with ⟨_, rfl⟩
  rw [IndexBlock.rowDisjoint_def, IndexBlock.colDisjoint_def]
  exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

private lemma quadSplit_rectDisjoint {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₁ : jCut ≤ b.rowEnd) (hk₁ : kCut ≤ b.colEnd) :
    (allOut (quadSplit minSize b jCut kCut hj₁ hk₁)).Pairwise IndexBlock.RectDisjoint := by
  let q := quadSplit minSize b jCut kCut hj₁ hk₁
  let ul? :=
    mkBlock? b.rowStart jCut b.colStart kCut (le_trans hj₁ b.hRowMax) (le_trans hk₁ b.hColMax)
  let lr? := mkBlock? jCut b.rowEnd kCut b.colEnd b.hRowMax b.hColMax
  let ur? := mkBlock? b.rowStart jCut kCut b.colEnd (le_trans hj₁ b.hRowMax) b.hColMax
  let ll? := mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax (le_trans hk₁ b.hColMax)
  have hdm := quadSplit_dm_perm minSize b hj₁ hk₁
  have hperm : (allOut q).Perm (ul?.toList ++ lr?.toList ++ (ur?.toList ++ ll?.toList)) := by
    simp only [allOut, q, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ hdm)
  refine List.Perm.pairwise hperm.symm ?_ IndexBlock.rectDisjoint_symm
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨by cases ul? <;> simp, by cases lr? <;> simp, ?_⟩, ?_, ?_⟩
  · intro u hu l hl; rcases mem_mkBlock?_toList.mp hu with ⟨_, rfl⟩
    rcases mem_mkBlock?_toList.mp hl with ⟨_, rfl⟩
    rw [IndexBlock.rectDisjoint_def, IndexBlock.rowDisjoint_def]
    exact Or.inl (Or.inl le_rfl)
  · exact (List.Perm.pairwise hdm (quadSplit_rowColDisjoint minSize b hj₁ hk₁)
      (fun h ↦ ⟨IndexBlock.rowDisjoint_symm h.1, IndexBlock.colDisjoint_symm h.2⟩)).imp fun h ↦
        (IndexBlock.rectDisjoint_def _ _).mpr (Or.inl h.1)
  · intro a ha c hc; simp only [List.mem_append] at ha hc
    rcases ha with ha | ha <;> rcases hc with hc | hc <;>
      rcases mem_mkBlock?_toList.mp ha with ⟨_, rfl⟩ <;>
      rcases mem_mkBlock?_toList.mp hc with ⟨_, rfl⟩ <;>
      rw [IndexBlock.rectDisjoint_def, IndexBlock.rowDisjoint_def, IndexBlock.colDisjoint_def]
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inl (Or.inl le_rfl)
    · exact Or.inl (Or.inr le_rfl)
    · exact Or.inr (Or.inr le_rfl)

private lemma quadSplit_subBlock {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₀ : b.rowStart ≤ jCut) (hj₁ : jCut ≤ b.rowEnd)
    (hk₀ : b.colStart ≤ kCut) (hk₁ : kCut ≤ b.colEnd) :
    ∀ c ∈ allOut (quadSplit minSize b jCut kCut hj₁ hk₁), IndexBlock.SubBlock c b := by
  intro c hc; simp only [allOut, quadSplit, List.mem_append] at hc
  rcases hc with ((hc | hc) | (hc | hc)) | (hc | hc)
  · rcases mem_mkBlock?_toList.mp hc with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, hj₁, le_rfl, hk₁⟩
  · rcases mem_mkBlock?_toList.mp hc with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨hj₀, le_rfl, hk₀, le_rfl⟩
  · rcases mkBlock?_eq_some_iff.mp (mem_childDirects_iff.mp hc).1 with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, hj₁, hk₀, le_rfl⟩
  · rcases mkBlock?_eq_some_iff.mp (mem_childDirects_iff.mp hc).1 with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨hj₀, le_rfl, le_rfl, hk₁⟩
  · rcases mkBlock?_eq_some_iff.mp (mem_childMixed_iff.mp hc).1 with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, hj₁, hk₀, le_rfl⟩
  · rcases mkBlock?_eq_some_iff.mp (mem_childMixed_iff.mp hc).1 with ⟨_, rfl⟩
    exact (IndexBlock.subBlock_def _ _).mpr ⟨hj₀, le_rfl, le_rfl, hk₁⟩

private lemma quadSplit_covers {m n : ℕ} (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₀ : b.rowStart ≤ jCut) (hj₁ : jCut ≤ b.rowEnd)
    (hk₀ : b.colStart ≤ kCut) (hk₁ : kCut ≤ b.colEnd) {p : Fin m × Fin n} (hp : p ∈ b) :
    ∃ c ∈ allOut (quadSplit minSize b jCut kCut hj₁ hk₁), p ∈ c := by
  rw [IndexBlock.mem_iff] at hp; rcases hp with ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩
  by_cases hj : (p.1 : ℕ) < jCut <;> by_cases hk : (p.2 : ℕ) < kCut
  · have hlt : b.rowStart < jCut ∧ b.colStart < kCut := ⟨by omega, by omega⟩
    exact ⟨⟨b.rowStart, jCut, b.colStart, kCut, hlt.1, le_trans hj₁ b.hRowMax,
      hlt.2, le_trans hk₁ b.hColMax⟩, by simp [allOut, quadSplit, mkBlock?, hlt],
      by simp [hp1l, hj, hp2l, hk]⟩
  · have hlt : b.rowStart < jCut ∧ kCut < b.colEnd := ⟨by omega, by omega⟩
    let c : IndexBlock m n :=
      ⟨b.rowStart, jCut, kCut, b.colEnd, hlt.1, le_trans hj₁ b.hRowMax, hlt.2, b.hColMax⟩
    have hopt : mkBlock? b.rowStart jCut kCut b.colEnd
        (le_trans hj₁ b.hRowMax) b.hColMax = some c := by simp [mkBlock?, hlt, c]
    refine ⟨c, ?_, by simp [c, hp1l, hj, hp2u]; omega⟩
    simp only [allOut, quadSplit, List.mem_append, or_assoc]
    by_cases ha : c.area ≤ minSize
    · exact Or.inr (Or.inr (Or.inl (mem_childDirects_iff.mpr ⟨hopt, ha⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_childMixed_iff.mpr ⟨hopt, ha⟩)))))
  · have hlt : jCut < b.rowEnd ∧ b.colStart < kCut := ⟨by omega, by omega⟩
    let c : IndexBlock m n :=
      ⟨jCut, b.rowEnd, b.colStart, kCut, hlt.1, b.hRowMax, hlt.2, le_trans hk₁ b.hColMax⟩
    have hopt : mkBlock? jCut b.rowEnd b.colStart kCut
        b.hRowMax (le_trans hk₁ b.hColMax) = some c := by simp [mkBlock?, hlt, c]
    refine ⟨c, ?_, by simp [c, hp1u, hp2l, hk]; omega⟩
    simp only [allOut, quadSplit, List.mem_append, or_assoc]
    by_cases ha : c.area ≤ minSize
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_childDirects_iff.mpr ⟨hopt, ha⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_childMixed_iff.mpr ⟨hopt, ha⟩)))))
  · have hlt : jCut < b.rowEnd ∧ kCut < b.colEnd := ⟨by omega, by omega⟩
    exact ⟨⟨jCut, b.rowEnd, kCut, b.colEnd, hlt.1, b.hRowMax, hlt.2, b.hColMax⟩,
      by simp [allOut, quadSplit, mkBlock?, hlt], by simp [hp1u, hp2u]; omega⟩

/-! ## Single-Box Specification and Space-Frequency Bound -/

/-- Complete structural, geometric, disjointness, covering, and monotonicity specification of
`balancedBoundarySplit`. -/
theorem balancedBoundarySplit_spec {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n) :
    let o := balancedBoundarySplit ω r z minSize b
    let all := o.locs ++ o.asys ++ o.directs ++ o.mixed
    (∀ c ∈ all, IndexBlock.SubBlock c b) ∧ (∀ c ∈ o.directs, c.area ≤ minSize) ∧
    (min b.numRows b.numCols = 1 → o.mixed = []) ∧
    (2 ≤ min b.numRows b.numCols →
      ∀ c ∈ o.mixed, min c.numRows c.numCols ≤ (min b.numRows b.numCols + 1) / 2) ∧
    (o.locs.Pairwise (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) ∧
     o.asys.Pairwise (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) ∧
     (o.directs ++ o.mixed).Pairwise
       (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂)) ∧
    all.Pairwise IndexBlock.RectDisjoint ∧
    (∀ p : Fin m × Fin n, p ∈ b → ∃ c ∈ all, p ∈ c) ∧
    (Monotone ω → Monotone r → (∀ j, 0 ≤ ω j) → (∀ k, 0 ≤ r k) →
      (∀ c ∈ o.locs, ∀ (j : Fin m) (k : Fin n), (j, k) ∈ c → ω j * r k ≤ z) ∧
      (∀ c ∈ o.asys, ∀ (j : Fin m) (k : Fin n), (j, k) ∈ c → z < ω j * r k)) := by
  classical
  dsimp only
  change (∀ c ∈ allOut (balancedBoundarySplit ω r z minSize b), IndexBlock.SubBlock c b) ∧ _
  unfold balancedBoundarySplit; split_ifs with h1 h2 h3 h4 h5
  · refine ⟨fun c hc ↦ ?_, by simp, fun _ ↦ rfl, fun _ c hc ↦ by simp at hc,
      ⟨by simp, by simp, by simp⟩, by simp, fun p hp ↦ ⟨b, by simp, hp⟩,
      fun hω hr hω₀ hr₀ ↦ ⟨fun c hc j k hmem ↦ ?_, fun c hc ↦ by simp at hc⟩⟩
    · simp only [allOut, List.append_nil, List.mem_singleton] at hc
      exact hc ▸ IndexBlock.subBlock_refl b
    · rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem; dsimp only at hmem
      have hj : j ≤ b.lastRow := by
        change (j : ℕ) ≤ (b.lastRow : ℕ); rw [IndexBlock.lastRow_val]; omega
      have hk : k ≤ b.lastCol := by
        change (k : ℕ) ≤ (b.lastCol : ℕ); rw [IndexBlock.lastCol_val]; omega
      exact le_trans (mul_le_mul (hω hj) (hr hk) (hr₀ k) (hω₀ b.lastRow)) h1
  · refine ⟨fun c hc ↦ ?_, by simp, fun _ ↦ rfl, fun _ c hc ↦ by simp at hc,
      ⟨by simp, by simp, by simp⟩, by simp, fun p hp ↦ ⟨b, by simp, hp⟩,
      fun hω hr hω₀ hr₀ ↦ ⟨fun c hc ↦ by simp at hc, fun c hc j k hmem ↦ ?_⟩⟩
    · simp only [allOut, List.nil_append, List.append_nil, List.mem_singleton] at hc
      exact hc ▸ IndexBlock.subBlock_refl b
    · rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem; dsimp only at hmem
      have hj : b.firstRow ≤ j := by
        change (b.firstRow : ℕ) ≤ (j : ℕ); rw [IndexBlock.firstRow_val]; exact hmem.1.1
      have hk : b.firstCol ≤ k := by
        change (b.firstCol : ℕ) ≤ (k : ℕ); rw [IndexBlock.firstCol_val]; exact hmem.2.1
      exact lt_of_lt_of_le h2 (mul_le_mul (hω hj) (hr hk) (hr₀ b.firstCol) (hω₀ j))
  · have hlo : b.colStart ≤ findColSplit ω r z b b.firstRow := le_findBoundary _ _ _ _
    have hhi : findColSplit ω r z b b.firstRow ≤ b.colEnd := findBoundary_le _ _ _ _
    have hcol₀ : (⟨b.colStart, lt_of_lt_of_le b.hCol b.hColMax⟩ : Fin n) = b.firstCol :=
      Fin.ext (IndexBlock.firstCol_val b).symm
    have hkc : b.colStart < findColSplit ω r z b b.firstRow :=
      lt_findBoundary_of_not fun ⟨_, hx⟩ ↦ h2 (by rwa [← hcol₀])
    have hfr : b.firstRow = b.lastRow := by
      ext; simp only [IndexBlock.firstRow_val, IndexBlock.lastRow_val]
      rw [IndexBlock.numRows_def] at h3; omega
    have hcol₁ : (⟨b.colEnd - 1, by have := b.hCol; have := b.hColMax; omega⟩ : Fin n) =
        b.lastCol := Fin.ext (IndexBlock.lastCol_val b).symm
    have hke : findColSplit ω r z b b.firstRow < b.colEnd :=
      findBoundary_lt_of_prop ⟨by have := b.hCol; omega, by
        rw [hfr, hcol₁]; exact lt_of_not_ge h1⟩
    refine ⟨fun c hc ↦ ?_, by simp, fun _ ↦ rfl, fun _ c hc ↦ by simp at hc,
      ⟨by simp, by simp, by simp⟩, ?_, fun p hp ↦ ?_, fun _ hr hω₀ _ ↦ ⟨?_, ?_⟩⟩
    · simp only [allOut, List.append_nil, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, le_rfl, le_rfl, hhi⟩
      · exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, le_rfl, hlo, le_rfl⟩
    · simp only [List.append_nil, List.singleton_append]
      refine List.pairwise_cons.mpr ⟨fun _ hx ↦ (List.mem_singleton.mp hx) ▸ ?_,
        List.pairwise_singleton _ _⟩
      rw [IndexBlock.rectDisjoint_def, IndexBlock.colDisjoint_def]
      exact Or.inr (Or.inl le_rfl)
    · rw [IndexBlock.mem_iff] at hp
      by_cases hk : (p.2 : ℕ) < findColSplit ω r z b b.firstRow
      · exact ⟨⟨b.rowStart, b.rowEnd, b.colStart, findColSplit ω r z b b.firstRow,
          b.hRow, b.hRowMax, hkc, le_trans hhi b.hColMax⟩, by simp,
          by simp [hp.1, hp.2.1, hk]⟩
      · exact ⟨⟨b.rowStart, b.rowEnd, findColSplit ω r z b b.firstRow, b.colEnd,
          b.hRow, b.hRowMax, hke, b.hColMax⟩, by simp, by simp [hp.1, hp.2.2]; omega⟩
    · intro c hc j k hmem; rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem
      dsimp only at hmem
      have hj : j = b.firstRow := by
        ext; rw [IndexBlock.firstRow_val]; rw [IndexBlock.numRows_def] at h3; omega
      rw [hj]; exact le_of_lt_findColSplit hmem.2.1 hmem.2.2
    · intro c hc j k hmem; rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem
      dsimp only at hmem
      have hj : j = b.firstRow := by
        ext; rw [IndexBlock.firstRow_val]; rw [IndexBlock.numRows_def] at h3; omega
      have hlt := lt_of_findColSplit_lt (ω := ω) (r := r) (z := z) (b := b) (j := b.firstRow) hke
      rw [hj]; exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left (hr hmem.2.1) (hω₀ b.firstRow))
  · have hlo : b.rowStart ≤ findRowSplit ω r z b b.firstCol := le_findBoundary _ _ _ _
    have hhi : findRowSplit ω r z b b.firstCol ≤ b.rowEnd := findBoundary_le _ _ _ _
    have hrow₀ : (⟨b.rowStart, lt_of_lt_of_le b.hRow b.hRowMax⟩ : Fin m) = b.firstRow :=
      Fin.ext (IndexBlock.firstRow_val b).symm
    have hjr : b.rowStart < findRowSplit ω r z b b.firstCol :=
      lt_findBoundary_of_not fun ⟨_, hx⟩ ↦ h2 (by rwa [← hrow₀])
    have hfc : b.firstCol = b.lastCol := by
      ext; simp only [IndexBlock.firstCol_val, IndexBlock.lastCol_val]
      rw [IndexBlock.numCols_def] at h4; omega
    have hrow₁ : (⟨b.rowEnd - 1, by have := b.hRow; have := b.hRowMax; omega⟩ : Fin m) =
        b.lastRow := Fin.ext (IndexBlock.lastRow_val b).symm
    have hje : findRowSplit ω r z b b.firstCol < b.rowEnd :=
      findBoundary_lt_of_prop ⟨by have := b.hRow; omega, by
        rw [hfc, hrow₁]; exact lt_of_not_ge h1⟩
    refine ⟨fun c hc ↦ ?_, by simp, fun _ ↦ rfl, fun _ c hc ↦ by simp at hc,
      ⟨by simp, by simp, by simp⟩, ?_, fun p hp ↦ ?_, fun hω _ _ hr₀ ↦ ⟨?_, ?_⟩⟩
    · simp only [allOut, List.append_nil, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact (IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, hhi, le_rfl, le_rfl⟩
      · exact (IndexBlock.subBlock_def _ _).mpr ⟨hlo, le_rfl, le_rfl, le_rfl⟩
    · simp only [List.append_nil, List.singleton_append]
      refine List.pairwise_cons.mpr ⟨fun _ hx ↦ (List.mem_singleton.mp hx) ▸ ?_,
        List.pairwise_singleton _ _⟩
      rw [IndexBlock.rectDisjoint_def, IndexBlock.rowDisjoint_def]
      exact Or.inl (Or.inl le_rfl)
    · rw [IndexBlock.mem_iff] at hp
      by_cases hj : (p.1 : ℕ) < findRowSplit ω r z b b.firstCol
      · exact ⟨⟨b.rowStart, findRowSplit ω r z b b.firstCol, b.colStart, b.colEnd,
          hjr, le_trans hhi b.hRowMax, b.hCol, b.hColMax⟩, by simp,
          by simp [hp.1.1, hj, hp.2]⟩
      · exact ⟨⟨findRowSplit ω r z b b.firstCol, b.rowEnd, b.colStart, b.colEnd,
          hje, b.hRowMax, b.hCol, b.hColMax⟩, by simp, by simp [hp.1.2, hp.2]; omega⟩
    · intro c hc j k hmem; rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem
      dsimp only at hmem
      have hk : k = b.firstCol := by
        ext; rw [IndexBlock.firstCol_val]; rw [IndexBlock.numCols_def] at h4; omega
      rw [hk]; exact le_of_lt_findRowSplit hmem.1.1 hmem.1.2
    · intro c hc j k hmem; rw [List.mem_singleton.mp hc, IndexBlock.mem_iff] at hmem
      dsimp only at hmem
      have hk : k = b.firstCol := by
        ext; rw [IndexBlock.firstCol_val]; rw [IndexBlock.numCols_def] at h4; omega
      have hlt := lt_of_findRowSplit_lt (ω := ω) (r := r) (z := z) (b := b) (k := b.firstCol) hje
      rw [hk]
      exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right (hω hmem.1.1) (hr₀ b.firstCol))
  · have hrm := b.numRows_def
    let jMid := b.rowStart + b.numRows / 2
    have hjMid : jMid < b.rowEnd := by dsimp only [jMid]; have := b.numRows_pos; omega
    let jMidFin : Fin m := ⟨jMid, lt_of_lt_of_le hjMid b.hRowMax⟩
    refine ⟨quadSplit_subBlock minSize b (by omega) _ (le_findBoundary _ _ _ _) _, ?_,
      fun _ ↦ by exfalso; have := b.numRows_pos; have := b.numCols_pos; omega, ?_,
      ⟨by simp only [quadSplit]; cases mkBlock? _ _ _ _ _ _ <;> simp,
       by simp only [quadSplit]; cases mkBlock? _ _ _ _ _ _ <;> simp,
       quadSplit_rowColDisjoint minSize b _ _⟩, quadSplit_rectDisjoint minSize b _ _,
      fun p hp ↦ quadSplit_covers minSize b (by omega) _ (le_findBoundary _ _ _ _) _ hp,
      fun hω hr hω₀ hr₀ ↦ ⟨?_, ?_⟩⟩
    · intro c hc; simp only [quadSplit, List.mem_append] at hc
      rcases hc with hc | hc <;> exact (mem_childDirects_iff.mp hc).2
    · intro _ c hc; simp only [quadSplit, List.mem_append] at hc; rw [min_eq_left h5]
      rcases hc with hc | hc <;>
        rcases mkBlock?_eq_some_iff.mp (mem_childMixed_iff.mp hc).1 with ⟨_, rfl⟩ <;>
        exact le_trans (min_le_left _ _) (by simp only [IndexBlock.numRows_def]; omega)
    · intro c hc j k hmem; simp only [quadSplit] at hc
      rcases mem_mkBlock?_toList.mp hc with ⟨_, rfl⟩
      rw [IndexBlock.mem_iff] at hmem; dsimp only at hmem
      exact le_trans (mul_le_mul_of_nonneg_right (hω (le_of_lt hmem.1.2)) (hr₀ k))
        (le_of_lt_findColSplit (j := jMidFin) hmem.2.1 hmem.2.2)
    · intro c hc j k hmem; simp only [quadSplit] at hc
      rcases mem_mkBlock?_toList.mp hc with ⟨hlt_blk, rfl⟩
      rw [IndexBlock.mem_iff] at hmem; dsimp only at hmem
      have hlt :=
        lt_of_findColSplit_lt (ω := ω) (r := r) (z := z) (b := b) (j := jMidFin) hlt_blk.2
      exact lt_of_lt_of_le hlt (mul_le_mul (hω hmem.1.1) (hr hmem.2.1) (hr₀ _) (hω₀ j))
  · have h5' : b.numCols < b.numRows := Nat.lt_of_not_le h5; have hcm := b.numCols_def
    let kMid := b.colStart + b.numCols / 2
    have hkMid : kMid < b.colEnd := by dsimp only [kMid]; have := b.numCols_pos; omega
    let kMidFin : Fin n := ⟨kMid, lt_of_lt_of_le hkMid b.hColMax⟩
    refine ⟨quadSplit_subBlock minSize b (le_findBoundary _ _ _ _) _ (by omega) _, ?_,
      fun _ ↦ by exfalso; have := b.numRows_pos; have := b.numCols_pos; omega, ?_,
      ⟨by simp only [quadSplit]; cases mkBlock? _ _ _ _ _ _ <;> simp,
       by simp only [quadSplit]; cases mkBlock? _ _ _ _ _ _ <;> simp,
       quadSplit_rowColDisjoint minSize b _ _⟩, quadSplit_rectDisjoint minSize b _ _,
      fun p hp ↦ quadSplit_covers minSize b (le_findBoundary _ _ _ _) _ (by omega) _ hp,
      fun hω hr hω₀ hr₀ ↦ ⟨?_, ?_⟩⟩
    · intro c hc; simp only [quadSplit, List.mem_append] at hc
      rcases hc with hc | hc <;> exact (mem_childDirects_iff.mp hc).2
    · intro _ c hc; simp only [quadSplit, List.mem_append] at hc
      rw [min_eq_right (le_of_lt h5')]
      rcases hc with hc | hc <;>
        rcases mkBlock?_eq_some_iff.mp (mem_childMixed_iff.mp hc).1 with ⟨_, rfl⟩ <;>
        exact le_trans (min_le_right _ _) (by simp only [IndexBlock.numCols_def]; omega)
    · intro c hc j k hmem; simp only [quadSplit] at hc
      rcases mem_mkBlock?_toList.mp hc with ⟨_, rfl⟩
      rw [IndexBlock.mem_iff] at hmem; dsimp only at hmem
      exact le_trans (mul_le_mul_of_nonneg_left (hr (le_of_lt hmem.2.2)) (hω₀ j))
        (le_of_lt_findRowSplit (k := kMidFin) hmem.1.1 hmem.1.2)
    · intro c hc j k hmem; simp only [quadSplit] at hc
      rcases mem_mkBlock?_toList.mp hc with ⟨hlt_blk, rfl⟩
      rw [IndexBlock.mem_iff] at hmem; dsimp only at hmem
      have hlt :=
        lt_of_findRowSplit_lt (ω := ω) (r := r) (z := z) (b := b) (k := kMidFin) hlt_blk.1
      exact lt_of_lt_of_le hlt (mul_le_mul (hω hmem.1.1) (hr hmem.2.1) (hr₀ kMidFin) (hω₀ j))

private lemma spaceFreqProduct_option_eq {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    {rs re cs ce : ℕ} {hrm : re ≤ m} {hcm : ce ≤ n} :
    ((mkBlock? rs re cs ce hrm hcm).toList.map (spaceFreqProduct ω r)).sum =
      if h : rs < re ∧ cs < ce then
        (ω ⟨re - 1, lt_of_lt_of_le (by omega) hrm⟩ - ω ⟨rs, lt_of_lt_of_le h.1 hrm⟩) *
          (r ⟨ce - 1, lt_of_lt_of_le (by omega) hcm⟩ - r ⟨cs, lt_of_lt_of_le h.2 hcm⟩)
      else 0 := by
  rw [mkBlock?_def]; split_ifs with h
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, spaceFreqProduct_def]
    congr 1
    · congr 1
      · congr 1; exact Fin.ext (IndexBlock.lastRow_val _)
      · congr 1; exact Fin.ext (IndexBlock.firstRow_val _)
    · congr 1
      · congr 1; exact Fin.ext (IndexBlock.lastCol_val _)
      · congr 1; exact Fin.ext (IndexBlock.firstCol_val _)
  · simp

private lemma split_seg_le {k : ℕ} (f : Fin k → ℝ) (hf : Monotone f) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) (hbm : b ≤ k) :
    let d₁ := if h : a < c then f ⟨c - 1, by omega⟩ - f ⟨a, by omega⟩ else 0
    let d₂ := if h : c < b then f ⟨b - 1, by omega⟩ - f ⟨c, by omega⟩ else 0
    0 ≤ d₁ ∧ 0 ≤ d₂ ∧ d₁ + d₂ ≤ f ⟨b - 1, by omega⟩ - f ⟨a, by omega⟩ := by
  dsimp only
  by_cases ha : a < c <;> by_cases hb : c < b <;> simp only [ha, hb, ↓reduceDIte]
  · refine ⟨sub_nonneg.mpr (hf (by change a ≤ c - 1; omega)),
      sub_nonneg.mpr (hf (by change c ≤ b - 1; omega)), ?_⟩
    have := hf (show (⟨c - 1, by omega⟩ : Fin k) ≤ ⟨c, by omega⟩ by change c - 1 ≤ c; omega)
    linarith
  · refine ⟨sub_nonneg.mpr (hf (by change a ≤ c - 1; omega)), le_rfl, ?_⟩
    have := hf (show (⟨c - 1, by omega⟩ : Fin k) ≤ ⟨b - 1, by omega⟩ by
      change c - 1 ≤ b - 1; omega)
    linarith
  · refine ⟨le_rfl, sub_nonneg.mpr (hf (by change c ≤ b - 1; omega)), ?_⟩
    have := hf (show (⟨a, by omega⟩ : Fin k) ≤ ⟨c, by omega⟩ by change a ≤ c; exact hac)
    linarith
  · refine ⟨le_rfl, le_rfl, ?_⟩; rw [add_zero]
    exact sub_nonneg.mpr (hf (by change a ≤ b - 1; omega))

private lemma quadSplit_spaceFreq_le {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) (minSize : ℕ) (b : IndexBlock m n)
    {jCut kCut : ℕ} (hj₀ : b.rowStart ≤ jCut) (hj₁ : jCut ≤ b.rowEnd)
    (hk₀ : b.colStart ≤ kCut) (hk₁ : kCut ≤ b.colEnd) :
    let q := quadSplit minSize b jCut kCut hj₁ hk₁
    (q.asys.map (spaceFreqProduct ω r)).sum + (q.mixed.map (spaceFreqProduct ω r)).sum ≤
      spaceFreqProduct ω r b := by
  intro q
  let ur? := mkBlock? b.rowStart jCut kCut b.colEnd (le_trans hj₁ b.hRowMax) b.hColMax
  let ll? := mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax (le_trans hk₁ b.hColMax)
  have hsub : ∀ c, ((childMixed minSize c).map (spaceFreqProduct ω r)).sum ≤
      (c.toList.map (spaceFreqProduct ω r)).sum := fun c ↦ by
    cases c with
    | none => simp [childMixed]
    | some x =>
      dsimp only [childMixed]; split_ifs
      · simpa using spaceFreqProduct_nonneg hω hr x
      · simp
  have hmix : (q.mixed.map (spaceFreqProduct ω r)).sum ≤
      (ur?.toList.map (spaceFreqProduct ω r)).sum +
        (ll?.toList.map (spaceFreqProduct ω r)).sum := by
    simp only [q, quadSplit, List.map_append, List.sum_append]
    exact add_le_add (hsub ur?) (hsub ll?)
  obtain ⟨hdω₁, hdω₂, hω_sum⟩ := split_seg_le ω hω hj₀ hj₁ b.hRow b.hRowMax
  obtain ⟨hdr₁, hdr₂, hr_sum⟩ := split_seg_le r hr hk₀ hk₁ b.hCol b.hColMax
  set dω₁ : ℝ := if h : b.rowStart < jCut then ω ⟨jCut - 1, _⟩ - ω ⟨b.rowStart, _⟩ else 0
  set dω₂ : ℝ := if h : jCut < b.rowEnd then ω ⟨b.rowEnd - 1, _⟩ - ω ⟨jCut, _⟩ else 0
  set dr₁ : ℝ := if h : b.colStart < kCut then r ⟨kCut - 1, _⟩ - r ⟨b.colStart, _⟩ else 0
  set dr₂ : ℝ := if h : kCut < b.colEnd then r ⟨b.colEnd - 1, _⟩ - r ⟨kCut, _⟩ else 0
  have hlr : (q.asys.map (spaceFreqProduct ω r)).sum = dω₂ * dr₂ := by
    change ((mkBlock? jCut b.rowEnd kCut b.colEnd b.hRowMax b.hColMax).toList.map _).sum = _
    rw [spaceFreqProduct_option_eq]
    by_cases ha : jCut < b.rowEnd <;> by_cases hb : kCut < b.colEnd <;> simp [dω₂, dr₂, ha, hb]
  have hur : (ur?.toList.map (spaceFreqProduct ω r)).sum = dω₁ * dr₂ := by
    change ((mkBlock? b.rowStart jCut kCut b.colEnd _ b.hColMax).toList.map _).sum = _
    rw [spaceFreqProduct_option_eq]
    by_cases ha : b.rowStart < jCut <;> by_cases hb : kCut < b.colEnd <;> simp [dω₁, dr₂, ha, hb]
  have hll : (ll?.toList.map (spaceFreqProduct ω r)).sum = dω₂ * dr₁ := by
    change ((mkBlock? jCut b.rowEnd b.colStart kCut b.hRowMax _).toList.map _).sum = _
    rw [spaceFreqProduct_option_eq]
    by_cases ha : jCut < b.rowEnd <;> by_cases hb : b.colStart < kCut <;> simp [dω₂, dr₁, ha, hb]
  have hbox : (dω₁ + dω₂) * (dr₁ + dr₂) ≤ spaceFreqProduct ω r b := by
    rw [spaceFreqProduct_def]
    have hω_eq : ω ⟨b.rowEnd - 1, by have := b.hRow; have := b.hRowMax; omega⟩ -
        ω ⟨b.rowStart, lt_of_lt_of_le b.hRow b.hRowMax⟩ = ω b.lastRow - ω b.firstRow := by
      congr 1
      · congr 1; exact Fin.ext (IndexBlock.lastRow_val b).symm
      · congr 1; exact Fin.ext (IndexBlock.firstRow_val b).symm
    have hr_eq : r ⟨b.colEnd - 1, by have := b.hCol; have := b.hColMax; omega⟩ -
        r ⟨b.colStart, lt_of_lt_of_le b.hCol b.hColMax⟩ = r b.lastCol - r b.firstCol := by
      congr 1
      · congr 1; exact Fin.ext (IndexBlock.lastCol_val b).symm
      · congr 1; exact Fin.ext (IndexBlock.firstCol_val b).symm
    rw [← hω_eq, ← hr_eq]
    exact mul_le_mul hω_sum hr_sum (add_nonneg hdr₁ hdr₂)
      (by rw [hω_eq]; exact sub_nonneg.mpr (hω b.firstRow_le_lastRow))
  nlinarith [mul_nonneg hdω₁ hdr₁]

/-- Space-frequency product subadditivity for asymptotic and mixed children of a single split. -/
theorem balancedBoundarySplit_spaceFreq_le {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) (z : ℝ) (minSize : ℕ) (b : IndexBlock m n) :
    let o := balancedBoundarySplit ω r z minSize b
    (o.asys.map (spaceFreqProduct ω r)).sum + (o.mixed.map (spaceFreqProduct ω r)).sum ≤
      spaceFreqProduct ω r b := by
  classical
  unfold balancedBoundarySplit; split_ifs with h1 h2 h3 h4 h5
  · simp only [List.map_nil, List.sum_nil, add_zero]; exact spaceFreqProduct_nonneg hω hr b
  · simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact spaceFreqProduct_mono hω hr
      ((IndexBlock.subBlock_def _ _).mpr ⟨le_rfl, le_rfl, le_findBoundary _ _ b.hCol _, le_rfl⟩)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact spaceFreqProduct_mono hω hr
      ((IndexBlock.subBlock_def _ _).mpr ⟨le_findBoundary _ _ b.hRow _, le_rfl, le_rfl, le_rfl⟩)
  · exact quadSplit_spaceFreq_le hω hr minSize b (by omega) _ (le_findBoundary _ _ b.hCol _) _
  · exact quadSplit_spaceFreq_le hω hr minSize b (le_findBoundary _ _ b.hRow _) _ (by omega) _

end

end Papers.arxiv_2411_09583
