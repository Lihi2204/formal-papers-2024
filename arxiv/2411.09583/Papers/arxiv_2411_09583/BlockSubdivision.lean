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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2411_09583.BalancedSplit
public import Papers.arxiv_2411_09583.BlockDefs

import Mathlib.Tactic.Linarith

/-!
# Adaptive Matrix Block Subdivision Driver and Complexity Invariants

Level-indexed adaptive matrix subdivision driver built on `BlockDefs` and `BalancedSplit`:
exact matrix partition, local/asymptotic/direct block classification, levelwise row/column
disjointness for both active mixed boxes and emitted local/asymptotic boxes, `min m n` direct-block
bound, `Nat.clog 2 (min m n) + 1` depth bound, and space-frequency area Hölder inequality under
standard Lean axioms.

## Main declarations

* `subdivideBlocks`: Complete adaptive subdivision of `Fin m × Fin n` into local, asymptotic,
  direct, and level-indexed active/emitted blocks.
* `subdivideBlocks_exact_partition`: Unique block membership for every entry `(j, k)`.
* `subdivideBlocks_local_correct`, `subdivideBlocks_asy_correct`,
  `subdivideBlocks_direct_area_le`: Classification guarantees for all output blocks.
* `subdivideBlocks_numLevels_le`: Logarithmic level bound `numLevels ≤ Nat.clog 2 (min m n) + 1`.
* `subdivideBlocks_activeAtLevel_sum_numRows_le`, `subdivideBlocks_localAtLevel_sum_numRows_le`,
  `subdivideBlocks_asyAtLevel_sum_numRows_le`, `subdivideBlocks_directBlocks_length_le_min`:
  Levelwise and direct-block size bounds entering `thm:complexity`.
* `subdivideBlocks_asy_spaceFreq_holder_posLog`, `subdivideBlocks_asy_spaceFreq_holder_max_one`,
  `subdivideBlocks_asy_spaceFreq_holder_log`: Space-frequency `p log p` complexity bounds.

## Source correspondence

* `src/overview.tex` (lines 39–88), `src/methods.tex` (lines 9–43, 96–186), and
  `src/subdiv-algo.tex` (lines 1–14) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

public section

/-! ## Level-Indexed Subdivision Driver -/

private def allOut {m n : ℕ} (o : SplitOutcome m n) : List (IndexBlock m n) :=
  o.locs ++ o.asys ++ o.directs ++ o.mixed

private structure LevelStep (m n : ℕ) where
  active : List (IndexBlock m n)
  locs : List (IndexBlock m n)
  asys : List (IndexBlock m n)
  directs : List (IndexBlock m n)

private noncomputable def stepLevels {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (active : List (IndexBlock m n)) : LevelStep m n × List (IndexBlock m n) :=
  let outs := active.map (balancedBoundarySplit ω r z minSize)
  (⟨active, outs.flatMap SplitOutcome.locs, outs.flatMap SplitOutcome.asys,
    outs.flatMap SplitOutcome.directs⟩,
   active.flatMap (fun x ↦ (balancedBoundarySplit ω r z minSize x).mixed))

private def maxMinDim {m n : ℕ} (L : List (IndexBlock m n)) : ℕ :=
  L.foldr (fun b acc ↦ max (min b.numRows b.numCols) acc) 0

private lemma maxMinDim_le_iff {m n : ℕ} {L : List (IndexBlock m n)} {k : ℕ} :
    maxMinDim L ≤ k ↔ ∀ b ∈ L, min b.numRows b.numCols ≤ k := by
  induction L with
  | nil => simp [maxMinDim]
  | cons b bs ih =>
    simp only [maxMinDim, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mpr h2⟩⟩

private lemma maxMinDim_pos_of_ne_nil {m n : ℕ} {L : List (IndexBlock m n)} (hL : L ≠ []) :
    0 < maxMinDim L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b _ =>
    simp only [maxMinDim, List.foldr_cons]; have := b.numRows_pos; have := b.numCols_pos; omega

private lemma maxMinDim_step_le_half {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (L : List (IndexBlock m n)) :
    maxMinDim (stepLevels ω r z minSize L).2 ≤ (maxMinDim L + 1) / 2 := by
  rw [maxMinDim_le_iff]; intro c hc; simp only [stepLevels, List.mem_flatMap] at hc
  rcases hc with ⟨x, hx, hcx⟩; have hx_le := maxMinDim_le_iff.mp le_rfl x hx
  by_cases hx1 : min x.numRows x.numCols = 1
  · rw [(balancedBoundarySplit_spec ω r z minSize x).2.2.1 hx1] at hcx; simp at hcx
  · have hx2 : 2 ≤ min x.numRows x.numCols := by
      have := x.numRows_pos; have := x.numCols_pos; omega
    have := (balancedBoundarySplit_spec ω r z minSize x).2.2.2.1 hx2 c hcx; omega

private lemma maxMinDim_step_lt {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n) (bs : List (IndexBlock m n)) :
    maxMinDim (stepLevels ω r z minSize (b :: bs)).2 < maxMinDim (b :: bs) := by
  have hpos : 0 < maxMinDim (b :: bs) := maxMinDim_pos_of_ne_nil (by simp)
  by_cases hs : maxMinDim (b :: bs) = 1
  · have hnil : (stepLevels ω r z minSize (b :: bs)).2 = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; intro c hc
      simp only [stepLevels, List.mem_flatMap] at hc; rcases hc with ⟨x, hx, hcx⟩
      have hx_le := hs ▸ maxMinDim_le_iff.mp le_rfl x hx
      have hx_eq : min x.numRows x.numCols = 1 := by
        have := x.numRows_pos; have := x.numCols_pos; omega
      rw [(balancedBoundarySplit_spec ω r z minSize x).2.2.1 hx_eq] at hcx; simp at hcx
    rw [hnil, hs]; simp [maxMinDim]
  · have := maxMinDim_step_le_half ω r z minSize (b :: bs); omega

private noncomputable def subdivideLevels {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) : List (IndexBlock m n) → List (LevelStep m n)
  | [] => []
  | b :: bs =>
    let res := stepLevels ω r z minSize (b :: bs)
    have : maxMinDim res.2 < maxMinDim (b :: bs) := maxMinDim_step_lt ω r z minSize b bs
    res.1 :: subdivideLevels ω r z minSize res.2
termination_by active => maxMinDim active

private lemma subdivideLevels_cons {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (b : IndexBlock m n) (bs : List (IndexBlock m n)) :
    subdivideLevels ω r z minSize (b :: bs) =
      (stepLevels ω r z minSize (b :: bs)).1 ::
        subdivideLevels ω r z minSize (stepLevels ω r z minSize (b :: bs)).2 := by
  conv_lhs => unfold subdivideLevels

private def levelsToResult {m n : ℕ} (levels : List (LevelStep m n)) :
    SubdivisionResult m n where
  localBlocks := levels.flatMap LevelStep.locs
  asyBlocks := levels.flatMap LevelStep.asys
  directBlocks := levels.flatMap LevelStep.directs
  activeAtLevel ℓ := match levels[ℓ]? with | some st => st.active | none => []
  localAtLevel ℓ := match levels[ℓ]? with | some st => st.locs | none => []
  asyAtLevel ℓ := match levels[ℓ]? with | some st => st.asys | none => []
  numLevels := levels.length

/-- Execute balanced adaptive block subdivision on the full `m × n` matrix. -/
noncomputable def subdivideBlocks {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) : SubdivisionResult m n :=
  levelsToResult (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])

/-- Beyond `numLevels`, `activeAtLevel`, `localAtLevel`, and `asyAtLevel` are empty. -/
theorem subdivideBlocks_activeAtLevel_eq_nil_of_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) {ℓ : ℕ}
    (hℓ : (subdivideBlocks ω r z minSize hm hn).numLevels ≤ ℓ) :
    (subdivideBlocks ω r z minSize hm hn).activeAtLevel ℓ = [] := by
  simp only [subdivideBlocks, levelsToResult] at hℓ ⊢; rw [List.getElem?_eq_none hℓ]

/-- Beyond `numLevels`, `localAtLevel` is empty. -/
theorem subdivideBlocks_localAtLevel_eq_nil_of_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) {ℓ : ℕ}
    (hℓ : (subdivideBlocks ω r z minSize hm hn).numLevels ≤ ℓ) :
    (subdivideBlocks ω r z minSize hm hn).localAtLevel ℓ = [] := by
  simp only [subdivideBlocks, levelsToResult] at hℓ ⊢; rw [List.getElem?_eq_none hℓ]

/-- Beyond `numLevels`, `asyAtLevel` is empty. -/
theorem subdivideBlocks_asyAtLevel_eq_nil_of_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) {ℓ : ℕ}
    (hℓ : (subdivideBlocks ω r z minSize hm hn).numLevels ≤ ℓ) :
    (subdivideBlocks ω r z minSize hm hn).asyAtLevel ℓ = [] := by
  simp only [subdivideBlocks, levelsToResult] at hℓ ⊢; rw [List.getElem?_eq_none hℓ]

private lemma list_flatMap_eq_range_flatMap {α β : Type*} (f : α → List β) :
    ∀ L : List α, L.flatMap f =
      (List.range L.length).flatMap (fun i ↦ match L[i]? with | some a => f a | none => [])
  | [] => by simp
  | a :: as => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map]
    congr 1; exact list_flatMap_eq_range_flatMap f as

/-- `localBlocks` equals the concatenation of `localAtLevel` over `List.range numLevels`. -/
theorem subdivideBlocks_localBlocks_eq_flatMap {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let res := subdivideBlocks ω r z minSize hm hn
    res.localBlocks = (List.range res.numLevels).flatMap res.localAtLevel := by
  intro res; dsimp only [res, subdivideBlocks, levelsToResult]
  rw [list_flatMap_eq_range_flatMap LevelStep.locs]
  congr 1; funext ℓ
  cases (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])[ℓ]? <;> rfl

/-- `asyBlocks` equals the concatenation of `asyAtLevel` over `List.range numLevels`. -/
theorem subdivideBlocks_asyBlocks_eq_flatMap {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let res := subdivideBlocks ω r z minSize hm hn
    res.asyBlocks = (List.range res.numLevels).flatMap res.asyAtLevel := by
  intro res; dsimp only [res, subdivideBlocks, levelsToResult]
  rw [list_flatMap_eq_range_flatMap LevelStep.asys]
  congr 1; funext ℓ
  cases (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])[ℓ]? <;> rfl

/-- Pure-local base case: when `ω (m - 1) * r (n - 1) ≤ z`, `subdivideBlocks` emits a single
local block equal to `fullBlock`, zero asymptotic or direct blocks, and `numLevels = 1`. -/
theorem subdivideBlocks_of_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : ω (IndexBlock.fullBlock hm hn).lastRow * r (IndexBlock.fullBlock hm hn).lastCol ≤ z) :
    let res := subdivideBlocks ω r z minSize hm hn
    res.localBlocks = [IndexBlock.fullBlock hm hn] ∧ res.asyBlocks = [] ∧
      res.directBlocks = [] ∧ res.numLevels = 1 := by
  have hstep : stepLevels ω r z minSize [IndexBlock.fullBlock hm hn] =
      (⟨[IndexBlock.fullBlock hm hn], [IndexBlock.fullBlock hm hn], [], []⟩, []) := by
    simp [stepLevels, balancedBoundarySplit_of_le ω r z minSize _ h]
  have hlev : subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn] =
      [⟨[IndexBlock.fullBlock hm hn], [IndexBlock.fullBlock hm hn], [], []⟩] := by
    rw [subdivideLevels_cons, hstep]; simp [subdivideLevels]
  simp [subdivideBlocks, levelsToResult, hlev]

/-- Pure-asymptotic base case: when the full matrix lies strictly above `z`, `subdivideBlocks`
emits a single asymptotic block equal to `fullBlock`, zero local or direct blocks, and
`numLevels = 1`. -/
theorem subdivideBlocks_of_lt {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h1 : ¬ (ω (IndexBlock.fullBlock hm hn).lastRow *
        r (IndexBlock.fullBlock hm hn).lastCol ≤ z))
    (h2 : z < ω (IndexBlock.fullBlock hm hn).firstRow *
        r (IndexBlock.fullBlock hm hn).firstCol) :
    let res := subdivideBlocks ω r z minSize hm hn
    res.localBlocks = [] ∧ res.asyBlocks = [IndexBlock.fullBlock hm hn] ∧
      res.directBlocks = [] ∧ res.numLevels = 1 := by
  have hstep : stepLevels ω r z minSize [IndexBlock.fullBlock hm hn] =
      (⟨[IndexBlock.fullBlock hm hn], [], [IndexBlock.fullBlock hm hn], []⟩, []) := by
    simp [stepLevels, balancedBoundarySplit_of_lt ω r z minSize _ h1 h2]
  have hlev : subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn] =
      [⟨[IndexBlock.fullBlock hm hn], [], [IndexBlock.fullBlock hm hn], []⟩] := by
    rw [subdivideLevels_cons, hstep]; simp [subdivideLevels]
  simp [subdivideBlocks, levelsToResult, hlev]

/-! ## Core Partition, Classification, Disjointness, and Depth Theorems -/

private lemma perm_interleave2 {α β : Type*} (f₁ f₂ : α → List β) :
    ∀ L : List α, (L.flatMap f₁ ++ L.flatMap f₂).Perm (L.flatMap (fun x ↦ f₁ x ++ f₂ x))
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons]
    have hp : (f₁ x ++ xs.flatMap f₁ ++ (f₂ x ++ xs.flatMap f₂)).Perm
        ((f₁ x ++ f₂ x) ++ (xs.flatMap f₁ ++ xs.flatMap f₂)) := by
      simpa [List.append_assoc] using List.Perm.append_left (f₁ x)
        (List.Perm.append_right (xs.flatMap f₂) List.perm_append_comm)
    exact hp.trans (List.Perm.append_left _ (perm_interleave2 f₁ f₂ xs))

private lemma perm_interleave4 {α β : Type*} (f₁ f₂ f₃ f₄ : α → List β) (L : List α) :
    (L.flatMap f₁ ++ L.flatMap f₂ ++ L.flatMap f₃ ++ L.flatMap f₄).Perm
      (L.flatMap (fun x ↦ f₁ x ++ f₂ x ++ f₃ x ++ f₄ x)) :=
  (((perm_interleave2 f₁ f₂ L).append_right _).trans
    (perm_interleave2 (fun x ↦ f₁ x ++ f₂ x) f₃ L) |>.append_right _).trans
    (perm_interleave2 (fun x ↦ f₁ x ++ f₂ x ++ f₃ x) f₄ L)

private lemma flatMap_pairwise_of_subBlock {m n : ℕ}
    (R : IndexBlock m n → IndexBlock m n → Prop)
    (hR_sub : ∀ a₁ a₂ b₁ b₂, IndexBlock.SubBlock a₁ b₁ → IndexBlock.SubBlock a₂ b₂ →
      R b₁ b₂ → R a₁ a₂)
    (f : IndexBlock m n → List (IndexBlock m n))
    (hf_sub : ∀ b, ∀ c ∈ f b, IndexBlock.SubBlock c b) (hf_pw : ∀ b, (f b).Pairwise R) :
    ∀ L : List (IndexBlock m n), L.Pairwise R → (L.flatMap f).Pairwise R
  | [], _ => by simp
  | b :: bs, hL => by
    rw [List.pairwise_cons] at hL; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf_pw b, flatMap_pairwise_of_subBlock R hR_sub f hf_sub hf_pw bs hL.2, ?_⟩
    intro c hc d hd; rw [List.mem_flatMap] at hd; rcases hd with ⟨b', hb', hd'⟩
    exact hR_sub c d b b' (hf_sub b c hc) (hf_sub b' d hd') (hL.1 b' hb')

private def allLevelBlocks {m n : ℕ} (levels : List (LevelStep m n)) : List (IndexBlock m n) :=
  levels.flatMap (fun st ↦ st.locs ++ st.asys ++ st.directs)

private lemma allLevelBlocks_perm {m n : ℕ} (levels : List (LevelStep m n)) :
    ((levelsToResult levels).allBlocks).Perm (allLevelBlocks levels) := by
  simp only [SubdivisionResult.allBlocks_def, levelsToResult, allLevelBlocks]
  exact ((perm_interleave2 LevelStep.locs LevelStep.asys levels).append_right _).trans
    (perm_interleave2 (fun st : LevelStep m n ↦ st.locs ++ st.asys) LevelStep.directs levels)

private lemma subdivideLevels_inv {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) :
    ∀ active : List (IndexBlock m n),
      (∀ st ∈ subdivideLevels ω r z minSize active, ∀ b ∈ st.directs, b.area ≤ minSize) ∧
      (Monotone ω → Monotone r → (∀ j, 0 ≤ ω j) → (∀ k, 0 ≤ r k) →
        ∀ st ∈ subdivideLevels ω r z minSize active,
          (∀ b ∈ st.locs, ∀ j k, (j, k) ∈ b → ω j * r k ≤ z) ∧
          (∀ b ∈ st.asys, ∀ j k, (j, k) ∈ b → z < ω j * r k)) ∧
      ((subdivideLevels ω r z minSize active).length ≤
        if active = [] then 0 else Nat.clog 2 (maxMinDim active) + 1) ∧
      (active.Pairwise IndexBlock.RectDisjoint →
        (∀ c ∈ allLevelBlocks (subdivideLevels ω r z minSize active),
          ∃ b ∈ active, IndexBlock.SubBlock c b) ∧
        (allLevelBlocks (subdivideLevels ω r z minSize active)).Pairwise
          IndexBlock.RectDisjoint ∧
        (∀ p : Fin m × Fin n, (∃ b ∈ active, p ∈ b) →
          ∃ c ∈ allLevelBlocks (subdivideLevels ω r z minSize active), p ∈ c)) ∧
      (active.Pairwise (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) →
        (∀ st ∈ subdivideLevels ω r z minSize active,
          st.active.Pairwise
            (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) ∧
          st.locs.Pairwise
            (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) ∧
          st.asys.Pairwise
            (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂)) ∧
        (∀ d ∈ (subdivideLevels ω r z minSize active).flatMap LevelStep.directs,
          ∃ b ∈ active, IndexBlock.SubBlock d b) ∧
        ((subdivideLevels ω r z minSize active).flatMap LevelStep.directs).Pairwise
          (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂))
  | [] => by simp [subdivideLevels, allLevelBlocks]
  | b :: bs => by
    have hterm : maxMinDim (stepLevels ω r z minSize (b :: bs)).2 < maxMinDim (b :: bs) :=
      maxMinDim_step_lt ω r z minSize b bs
    have ih := subdivideLevels_inv ω r z minSize (stepLevels ω r z minSize (b :: bs)).2
    rw [subdivideLevels_cons]
    have hRC_sub : ∀ a₁ a₂ b₁ b₂ : IndexBlock m n,
        IndexBlock.SubBlock a₁ b₁ → IndexBlock.SubBlock a₂ b₂ →
        (IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) →
        (IndexBlock.RowDisjoint a₁ a₂ ∧ IndexBlock.ColDisjoint a₁ a₂) :=
      fun _ _ _ _ ha hb h ↦ ⟨IndexBlock.rowDisjoint_of_subBlock ha hb h.1,
        IndexBlock.colDisjoint_of_subBlock ha hb h.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs d hd; rcases List.mem_cons.mp hs with rfl | hs
      · simp only [stepLevels, List.mem_flatMap, List.mem_map] at hd
        rcases hd with ⟨_, ⟨x, _, rfl⟩, hdo⟩
        exact (balancedBoundarySplit_spec ω r z minSize x).2.1 d hdo
      · exact ih.1 s hs d hd
    · intro hω hr hω₀ hr₀ s hs; rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨fun d hd j k hmem ↦ ?_, fun d hd j k hmem ↦ ?_⟩ <;>
          simp only [stepLevels, List.mem_flatMap, List.mem_map] at hd <;>
          rcases hd with ⟨_, ⟨x, _, rfl⟩, hdo⟩
        · exact ((balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.2.2.2
            hω hr hω₀ hr₀).1 d hdo j k hmem
        · exact ((balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.2.2.2
            hω hr hω₀ hr₀).2 d hdo j k hmem
      · exact ih.2.1 hω hr hω₀ hr₀ s hs
    · rw [List.length_cons, ite_eq_right_iff.mpr fun h ↦ absurd h (List.cons_ne_nil b bs)]
      have hlen := ih.2.2.1
      by_cases hnext : (stepLevels ω r z minSize (b :: bs)).2 = []
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnext h)] at hlen; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnext)] at hlen
        have hpos : 0 < maxMinDim (stepLevels ω r z minSize (b :: bs)).2 :=
          maxMinDim_pos_of_ne_nil hnext
        have h2 : 2 ≤ maxMinDim (b :: bs) := by omega
        have hclog : Nat.clog 2 (maxMinDim (stepLevels ω r z minSize (b :: bs)).2) + 1 ≤
            Nat.clog 2 (maxMinDim (b :: bs)) := by
          rw [Nat.clog_of_two_le (by decide) h2,
            show (maxMinDim (b :: bs) + 2 - 1) / 2 = (maxMinDim (b :: bs) + 1) / 2 by omega]
          exact Nat.add_le_add_right
            (Nat.clog_mono_right 2 (maxMinDim_step_le_half ω r z minSize (b :: bs))) 1
        omega
    · intro hact
      have hperm : ((stepLevels ω r z minSize (b :: bs)).1.locs ++
          (stepLevels ω r z minSize (b :: bs)).1.asys ++
          (stepLevels ω r z minSize (b :: bs)).1.directs ++
          (stepLevels ω r z minSize (b :: bs)).2).Perm
          ((b :: bs).flatMap (fun x ↦ allOut (balancedBoundarySplit ω r z minSize x))) := by
        simpa [stepLevels, List.flatMap_map, allOut] using perm_interleave4
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).locs)
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).asys)
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).directs)
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).mixed) (b :: bs)
      have hstep_pw := flatMap_pairwise_of_subBlock _
        (fun _ _ _ _ ↦ IndexBlock.rectDisjoint_of_subBlock) _
        (fun x ↦ (balancedBoundarySplit_spec ω r z minSize x).1)
        (fun x ↦ (balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.2.1) (b :: bs) hact
      have hpw_split := List.pairwise_append.mp (List.Perm.pairwise hperm.symm hstep_pw
        fun h ↦ IndexBlock.rectDisjoint_symm h)
      have ih_part := ih.2.2.2.1 hpw_split.2.1
      simp only [allLevelBlocks, List.flatMap_cons, List.mem_append]; refine ⟨?_, ?_, ?_⟩
      · intro c hc; rcases hc with hc | hc
        · have hc_mem : c ∈ (stepLevels ω r z minSize (b :: bs)).1.locs ++
              (stepLevels ω r z minSize (b :: bs)).1.asys ++
              (stepLevels ω r z minSize (b :: bs)).1.directs := by
            simp only [List.mem_append]; tauto
          rcases List.mem_flatMap.mp (hperm.subset (List.mem_append_left _ hc_mem)) with
            ⟨x, hx, hcx⟩
          exact ⟨x, hx, (balancedBoundarySplit_spec ω r z minSize x).1 c hcx⟩
        · rcases ih_part.1 c hc with ⟨y, hy, hcy⟩
          simp only [stepLevels, List.mem_flatMap] at hy; rcases hy with ⟨x, hx, hyx⟩
          exact ⟨x, hx, IndexBlock.subBlock_trans hcy
            ((balancedBoundarySplit_spec ω r z minSize x).1 y (by simp [hyx]))⟩
      · rw [List.pairwise_append]; refine ⟨hpw_split.1, ih_part.2.1, fun c hc d hd ↦ ?_⟩
        rcases ih_part.1 d hd with ⟨y, hy, hdy⟩
        exact IndexBlock.rectDisjoint_of_subBlock (IndexBlock.subBlock_refl c) hdy
          (hpw_split.2.2 c hc y hy)
      · intro p ⟨x, hx, hpx⟩
        obtain ⟨y, hy, hpy⟩ := (balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.2.2.1 p hpx
        rcases List.mem_append.mp (hperm.symm.subset (List.mem_flatMap.mpr ⟨x, hx, hy⟩)) with
          hy_cur | hy_next
        · refine ⟨y, Or.inl ?_, hpy⟩; simp only [List.mem_append] at hy_cur; tauto
        · exact (ih_part.2.2 p ⟨y, hy_next, hpy⟩).imp fun c ⟨hc, hpc⟩ ↦ ⟨Or.inr hc, hpc⟩
    · intro hact
      have hlocs_pw : (stepLevels ω r z minSize (b :: bs)).1.locs.Pairwise
          (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
        simp only [stepLevels, List.flatMap_map]
        exact flatMap_pairwise_of_subBlock _ hRC_sub _
          (fun x c hc ↦ (balancedBoundarySplit_spec ω r z minSize x).1 c (by simp [hc]))
          (fun x ↦ (balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.1.1) (b :: bs) hact
      have hasys_pw : (stepLevels ω r z minSize (b :: bs)).1.asys.Pairwise
          (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
        simp only [stepLevels, List.flatMap_map]
        exact flatMap_pairwise_of_subBlock _ hRC_sub _
          (fun x c hc ↦ (balancedBoundarySplit_spec ω r z minSize x).1 c (by simp [hc]))
          (fun x ↦ (balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.1.2.1) (b :: bs) hact
      have hperm_dm : ((stepLevels ω r z minSize (b :: bs)).1.directs ++
          (stepLevels ω r z minSize (b :: bs)).2).Perm ((b :: bs).flatMap fun x ↦
          (balancedBoundarySplit ω r z minSize x).directs ++
            (balancedBoundarySplit ω r z minSize x).mixed) := by
        simpa [stepLevels, List.flatMap_map] using perm_interleave2
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).directs)
          (fun x ↦ (balancedBoundarySplit ω r z minSize x).mixed) (b :: bs)
      have hdm_pw_base := flatMap_pairwise_of_subBlock _ hRC_sub _
        (fun x c hc ↦ (balancedBoundarySplit_spec ω r z minSize x).1 c (by
          simp only [List.mem_append] at hc ⊢; tauto))
        (fun x ↦ (balancedBoundarySplit_spec ω r z minSize x).2.2.2.2.1.2.2) (b :: bs) hact
      have hdm_split := List.pairwise_append.mp (List.Perm.pairwise hperm_dm.symm hdm_pw_base
        fun h ↦ ⟨IndexBlock.rowDisjoint_symm h.1, IndexBlock.colDisjoint_symm h.2⟩)
      have ih_rc := ih.2.2.2.2 hdm_split.2.1
      refine ⟨fun s hs ↦ ?_, fun d hd ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨hact, hlocs_pw, hasys_pw⟩
        · exact ih_rc.1 s hs
      · rw [List.flatMap_cons, List.mem_append] at hd; rcases hd with hd | hd
        · simp only [stepLevels, List.mem_flatMap, List.mem_map] at hd
          rcases hd with ⟨_, ⟨x, hx, rfl⟩, hdo⟩
          exact ⟨x, hx, (balancedBoundarySplit_spec ω r z minSize x).1 d (by simp [hdo])⟩
        · rcases ih_rc.2.1 d hd with ⟨y, hy, hdy⟩
          simp only [stepLevels, List.mem_flatMap] at hy; rcases hy with ⟨x, hx, hyx⟩
          exact ⟨x, hx, IndexBlock.subBlock_trans hdy
            ((balancedBoundarySplit_spec ω r z minSize x).1 y (by simp [hyx]))⟩
      · rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hdm_split.1, ih_rc.2.2, fun d₁ hd₁ d₂ hd₂ ↦ ?_⟩
        rcases ih_rc.2.1 d₂ hd₂ with ⟨y, hy, hdy⟩
        exact hRC_sub d₁ d₂ d₁ y (IndexBlock.subBlock_refl d₁) hdy (hdm_split.2.2 d₁ hd₁ y hy)
termination_by active => maxMinDim active

/-- Every entry `(j, k) ∈ Fin m × Fin n` belongs to a unique block in `res.allBlocks`. -/
theorem subdivideBlocks_exact_partition {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (j : Fin m) (k : Fin n) :
    ∃! b ∈ (subdivideBlocks ω r z minSize hm hn).allBlocks, (j, k) ∈ b := by
  let levels := subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn]
  have hinv := (subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.1 (by simp)
  have hperm := allLevelBlocks_perm levels
  have hpw := List.Perm.pairwise hperm.symm hinv.2.1 fun h ↦ IndexBlock.rectDisjoint_symm h
  obtain ⟨b, hb_all, hmem⟩ :=
    hinv.2.2 (j, k) ⟨IndexBlock.fullBlock hm hn, by simp, IndexBlock.mem_fullBlock hm hn (j, k)⟩
  have hb : b ∈ (subdivideBlocks ω r z minSize hm hn).allBlocks := hperm.symm.subset hb_all
  refine ⟨b, ⟨hb, hmem⟩, fun b' ⟨hb', hmem'⟩ ↦ ?_⟩; by_contra hne
  rcases (subdivideBlocks ω r z minSize hm hn).allBlocks.mem_iff_getElem.mp hb' with ⟨i₁, hi₁, h1⟩
  rcases (subdivideBlocks ω r z minSize hm hn).allBlocks.mem_iff_getElem.mp hb with ⟨i₂, hi₂, h2⟩
  have hdisj : IndexBlock.RectDisjoint b' b := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
    · rw [← h1, ← h2]; exact List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt
    · exact absurd (h1.symm.trans h2) hne
    · rw [← h1, ← h2]
      exact IndexBlock.rectDisjoint_symm (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hlt)
  exact (IndexBlock.rectDisjoint_iff_disjoint_mem b' b).mp hdisj (j, k) ⟨hmem', hmem⟩

/-- Every block in `(subdivideBlocks ...).allBlocks` is pairwise `RectDisjoint` from the others. -/
theorem subdivideBlocks_allBlocks_pairwise_rectDisjoint {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (subdivideBlocks ω r z minSize hm hn).allBlocks.Pairwise IndexBlock.RectDisjoint := by
  let levels := subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn]
  have hinv := (subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.1 (by simp)
  exact List.Perm.pairwise (allLevelBlocks_perm levels).symm hinv.2.1
    fun h ↦ IndexBlock.rectDisjoint_symm h

/-- Every entry inside any local block emitted by `subdivideBlocks` satisfies `ω j * r k ≤ z`. -/
theorem subdivideBlocks_local_correct {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r)
    (hω₀ : ∀ j, 0 ≤ ω j) (hr₀ : ∀ k, 0 ≤ r k) :
    ∀ b ∈ (subdivideBlocks ω r z minSize hm hn).localBlocks,
      ∀ (j : Fin m) (k : Fin n), (j, k) ∈ b → ω j * r k ≤ z := by
  intro b hb j k hmem; simp only [subdivideBlocks, levelsToResult, List.mem_flatMap] at hb
  rcases hb with ⟨st, hst, hbst⟩
  exact ((subdivideLevels_inv ω r z minSize
    [IndexBlock.fullBlock hm hn]).2.1 hω hr hω₀ hr₀ st hst).1 b hbst j k hmem

/-- Every entry inside any asymptotic block emitted by `subdivideBlocks` satisfies
`z < ω j * r k`. -/
theorem subdivideBlocks_asy_correct {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r)
    (hω₀ : ∀ j, 0 ≤ ω j) (hr₀ : ∀ k, 0 ≤ r k) :
    ∀ b ∈ (subdivideBlocks ω r z minSize hm hn).asyBlocks,
      ∀ (j : Fin m) (k : Fin n), (j, k) ∈ b → z < ω j * r k := by
  intro b hb j k hmem; simp only [subdivideBlocks, levelsToResult, List.mem_flatMap] at hb
  rcases hb with ⟨st, hst, hbst⟩
  exact ((subdivideLevels_inv ω r z minSize
    [IndexBlock.fullBlock hm hn]).2.1 hω hr hω₀ hr₀ st hst).2 b hbst j k hmem

/-- Every direct block emitted by `subdivideBlocks` has area at most `minSize`. -/
theorem subdivideBlocks_direct_area_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∀ b ∈ (subdivideBlocks ω r z minSize hm hn).directBlocks, b.area ≤ minSize := by
  intro b hb; simp only [subdivideBlocks, levelsToResult, List.mem_flatMap] at hb
  rcases hb with ⟨st, hst, hbst⟩
  exact (subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).1 st hst b hbst

/-- Active mixed blocks at each level `ℓ` are pairwise row- and column-disjoint. -/
theorem subdivideBlocks_activeAtLevel_rowColDisjoint {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    ((subdivideBlocks ω r z minSize hm hn).activeAtLevel ℓ).Pairwise
      (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
  simp only [subdivideBlocks, levelsToResult]
  cases h : (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])[ℓ]? with
  | none => simp
  | some st =>
    exact ((subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.2
      (by simp)).1 st (List.mem_of_getElem? h) |>.1

/-- Local blocks emitted at each level `ℓ` are pairwise row- and column-disjoint. -/
theorem subdivideBlocks_localAtLevel_rowColDisjoint {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    ((subdivideBlocks ω r z minSize hm hn).localAtLevel ℓ).Pairwise
      (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
  simp only [subdivideBlocks, levelsToResult]
  cases h : (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])[ℓ]? with
  | none => simp
  | some st =>
    exact ((subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.2
      (by simp)).1 st (List.mem_of_getElem? h) |>.2.1

/-- Asymptotic blocks emitted at each level `ℓ` are pairwise row- and column-disjoint. -/
theorem subdivideBlocks_asyAtLevel_rowColDisjoint {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    ((subdivideBlocks ω r z minSize hm hn).asyAtLevel ℓ).Pairwise
      (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
  simp only [subdivideBlocks, levelsToResult]
  cases h : (subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn])[ℓ]? with
  | none => simp
  | some st =>
    exact ((subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.2
      (by simp)).1 st (List.mem_of_getElem? h) |>.2.2

/-- Total row count across active mixed blocks at level `ℓ` is at most `m`. -/
theorem subdivideBlocks_activeAtLevel_sum_numRows_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).activeAtLevel ℓ).map IndexBlock.numRows).sum ≤ m :=
  IndexBlock.sum_numRows_le_of_pairwise_rowDisjoint
    ((subdivideBlocks_activeAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.1)

/-- Total column count across active mixed blocks at level `ℓ` is at most `n`. -/
theorem subdivideBlocks_activeAtLevel_sum_numCols_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).activeAtLevel ℓ).map IndexBlock.numCols).sum ≤ n :=
  IndexBlock.sum_numCols_le_of_pairwise_colDisjoint
    ((subdivideBlocks_activeAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.2)

/-- Total row count across local blocks emitted at level `ℓ` is at most `m`. -/
theorem subdivideBlocks_localAtLevel_sum_numRows_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).localAtLevel ℓ).map IndexBlock.numRows).sum ≤ m :=
  IndexBlock.sum_numRows_le_of_pairwise_rowDisjoint
    ((subdivideBlocks_localAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.1)

/-- Total column count across local blocks emitted at level `ℓ` is at most `n`. -/
theorem subdivideBlocks_localAtLevel_sum_numCols_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).localAtLevel ℓ).map IndexBlock.numCols).sum ≤ n :=
  IndexBlock.sum_numCols_le_of_pairwise_colDisjoint
    ((subdivideBlocks_localAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.2)

/-- Total row count across asymptotic blocks emitted at level `ℓ` is at most `m`. -/
theorem subdivideBlocks_asyAtLevel_sum_numRows_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).asyAtLevel ℓ).map IndexBlock.numRows).sum ≤ m :=
  IndexBlock.sum_numRows_le_of_pairwise_rowDisjoint
    ((subdivideBlocks_asyAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.1)

/-- Total column count across asymptotic blocks emitted at level `ℓ` is at most `n`. -/
theorem subdivideBlocks_asyAtLevel_sum_numCols_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (ℓ : ℕ) :
    (((subdivideBlocks ω r z minSize hm hn).asyAtLevel ℓ).map IndexBlock.numCols).sum ≤ n :=
  IndexBlock.sum_numCols_le_of_pairwise_colDisjoint
    ((subdivideBlocks_asyAtLevel_rowColDisjoint ω r z minSize hm hn ℓ).imp fun h ↦ h.2)

/-- Direct blocks across all levels are pairwise row- and column-disjoint. -/
theorem subdivideBlocks_directBlocks_rowColDisjoint {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (subdivideBlocks ω r z minSize hm hn).directBlocks.Pairwise
      (fun b₁ b₂ ↦ IndexBlock.RowDisjoint b₁ b₂ ∧ IndexBlock.ColDisjoint b₁ b₂) := by
  simp only [subdivideBlocks, levelsToResult]
  exact ((subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.2 (by simp)).2.2

/-- Total row count across all direct blocks is at most `m`. -/
theorem subdivideBlocks_directBlocks_sum_numRows_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ((subdivideBlocks ω r z minSize hm hn).directBlocks.map IndexBlock.numRows).sum ≤ m :=
  IndexBlock.sum_numRows_le_of_pairwise_rowDisjoint
    ((subdivideBlocks_directBlocks_rowColDisjoint ω r z minSize hm hn).imp fun h ↦ h.1)

/-- Total column count across all direct blocks is at most `n`. -/
theorem subdivideBlocks_directBlocks_sum_numCols_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ((subdivideBlocks ω r z minSize hm hn).directBlocks.map IndexBlock.numCols).sum ≤ n :=
  IndexBlock.sum_numCols_le_of_pairwise_colDisjoint
    ((subdivideBlocks_directBlocks_rowColDisjoint ω r z minSize hm hn).imp fun h ↦ h.2)

/-- Total number of direct blocks is at most `min m n`. -/
theorem subdivideBlocks_directBlocks_length_le_min {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (subdivideBlocks ω r z minSize hm hn).directBlocks.length ≤ min m n :=
  IndexBlock.length_le_min_of_pairwise_rowColDisjoint
    (subdivideBlocks_directBlocks_rowColDisjoint ω r z minSize hm hn)

/-- Total number of direct blocks is at most `m + n`. -/
theorem subdivideBlocks_directBlocks_length_le_add {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (subdivideBlocks ω r z minSize hm hn).directBlocks.length ≤ m + n :=
  le_trans (subdivideBlocks_directBlocks_length_le_min ω r z minSize hm hn)
    (le_trans (min_le_left _ _) (Nat.le_add_right _ _))

/-- Logarithmic depth bound `numLevels ≤ Nat.clog 2 (min m n) + 1`. -/
theorem subdivideBlocks_numLevels_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (subdivideBlocks ω r z minSize hm hn).numLevels ≤ Nat.clog 2 (min m n) + 1 := by
  simp only [subdivideBlocks, levelsToResult]
  have h := (subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.1
  simp only [List.cons_ne_nil, ↓reduceIte, maxMinDim, List.foldr_cons, List.foldr_nil,
    IndexBlock.numRows_full, IndexBlock.numCols_full] at h
  rwa [Nat.max_zero] at h

/-! ## Space-Frequency Area Disjointness and Hölder Inequality -/

private lemma subdivideLevels_spaceFreq_le {m n : ℕ} {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) (z : ℝ) (minSize : ℕ) :
    ∀ active : List (IndexBlock m n),
      (((subdivideLevels ω r z minSize active).flatMap LevelStep.asys).map
        (spaceFreqProduct ω r)).sum ≤ (active.map (spaceFreqProduct ω r)).sum
  | [] => by simp [subdivideLevels]
  | b :: bs => by
    have hterm : maxMinDim (stepLevels ω r z minSize (b :: bs)).2 < maxMinDim (b :: bs) :=
      maxMinDim_step_lt ω r z minSize b bs
    have ih := subdivideLevels_spaceFreq_le hω hr z minSize (stepLevels ω r z minSize (b :: bs)).2
    rw [subdivideLevels_cons, List.flatMap_cons, List.map_append, List.sum_append]
    have hstep : ((stepLevels ω r z minSize (b :: bs)).1.asys.map (spaceFreqProduct ω r)).sum +
        ((stepLevels ω r z minSize (b :: bs)).2.map (spaceFreqProduct ω r)).sum ≤
          ((b :: bs).map (spaceFreqProduct ω r)).sum := by
      simp only [stepLevels]; clear ih hterm
      induction (b :: bs) with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.flatMap_cons, List.sum_cons, List.map_append,
          List.sum_append]
        have hx := balancedBoundarySplit_spaceFreq_le hω hr z minSize x; linarith
    linarith
termination_by active => maxMinDim active

/-- Disjointness of asymptotic space-frequency areas: the sum of `spaceFreqProduct` over all
emitted asymptotic blocks is at most `totalSpaceFreq ω r hm hn`. -/
theorem subdivideBlocks_asy_spaceFreq_sum_le {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r) :
    ((subdivideBlocks ω r z minSize hm hn).asyBlocks.map (spaceFreqProduct ω r)).sum ≤
      totalSpaceFreq ω r hm hn := by
  simp only [subdivideBlocks, levelsToResult, totalSpaceFreq_def]
  simpa using subdivideLevels_spaceFreq_le hω hr z minSize [IndexBlock.fullBlock hm hn]

/-- Every asymptotic block emitted by `subdivideBlocks` is a sub-block of `fullBlock`. -/
theorem subdivideBlocks_asy_subBlock {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) (z : ℝ)
    (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∀ b ∈ (subdivideBlocks ω r z minSize hm hn).asyBlocks,
      IndexBlock.SubBlock b (IndexBlock.fullBlock hm hn) := by
  intro b hb
  let levels := subdivideLevels ω r z minSize [IndexBlock.fullBlock hm hn]
  have hinv := (subdivideLevels_inv ω r z minSize [IndexBlock.fullBlock hm hn]).2.2.2.1 (by simp)
  have hperm := allLevelBlocks_perm levels
  have hb_all : b ∈ (subdivideBlocks ω r z minSize hm hn).allBlocks := by
    simp only [SubdivisionResult.allBlocks_def, List.mem_append]; exact Or.inl (Or.inr hb)
  rcases hinv.1 b (hperm.subset hb_all) with ⟨x, hx, hbx⟩
  simp only [List.mem_singleton] at hx; rwa [hx] at hbx

private lemma sum_map_le_of_forall {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => add_le_add (h x (by simp))
      (sum_map_le_of_forall f g xs fun y hy ↦ h y (by simp [hy]))

/-- Hölder-type space-frequency complexity inequality with `posLog`. -/
theorem subdivideBlocks_asy_spaceFreq_holder_posLog {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r) :
    ((subdivideBlocks ω r z minSize hm hn).asyBlocks.map
      (fun b ↦ spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b))).sum ≤
      totalSpaceFreq ω r hm hn * posLog (totalSpaceFreq ω r hm hn) := by
  let p := totalSpaceFreq ω r hm hn
  let L := (subdivideBlocks ω r z minSize hm hn).asyBlocks
  have hsum_pt := sum_map_le_of_forall
    (fun b ↦ spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b))
    (fun b ↦ spaceFreqProduct ω r b * posLog p) L fun b hb ↦
      mul_le_mul_of_nonneg_left (posLog_mono_on (spaceFreqProduct_nonneg hω hr b)
        ((spaceFreqProduct_mono hω hr
          (subdivideBlocks_asy_subBlock ω r z minSize hm hn b hb)).trans_eq
            (totalSpaceFreq_def ω r hm hn).symm))
        (spaceFreqProduct_nonneg hω hr b)
  have hfactor : (L.map (fun b ↦ spaceFreqProduct ω r b * posLog p)).sum =
      (L.map (spaceFreqProduct ω r)).sum * posLog p := by
    induction L with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
  exact le_trans hsum_pt (hfactor ▸ mul_le_mul_of_nonneg_right
    (subdivideBlocks_asy_spaceFreq_sum_le ω r z minSize hm hn hω hr) (posLog_nonneg p))

/-- Hölder-type space-frequency complexity inequality with `Real.log (max 1 _)`. -/
theorem subdivideBlocks_asy_spaceFreq_holder_max_one {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r) :
    ((subdivideBlocks ω r z minSize hm hn).asyBlocks.map
      (fun b ↦ spaceFreqProduct ω r b * Real.log (max 1 (spaceFreqProduct ω r b)))).sum ≤
      totalSpaceFreq ω r hm hn * Real.log (max 1 (totalSpaceFreq ω r hm hn)) := by
  have h := subdivideBlocks_asy_spaceFreq_holder_posLog ω r z minSize hm hn hω hr
  rw [← posLog_eq_log_max_one (totalSpaceFreq_nonneg hω hr hm hn)]
  refine le_trans (le_of_eq ?_) h
  rw [List.map_congr_left]
  intro b _; rw [posLog_eq_log_max_one (spaceFreqProduct_nonneg hω hr b)]

/-- Hölder-type space-frequency complexity inequality with `Real.log` when `1 ≤ totalSpaceFreq`. -/
theorem subdivideBlocks_asy_spaceFreq_holder_log {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (z : ℝ) (minSize : ℕ) (hm : 0 < m) (hn : 0 < n) (hω : Monotone ω) (hr : Monotone r)
    (hp : 1 ≤ totalSpaceFreq ω r hm hn) :
    ((subdivideBlocks ω r z minSize hm hn).asyBlocks.map
      (fun b ↦ spaceFreqProduct ω r b * Real.log (spaceFreqProduct ω r b))).sum ≤
      totalSpaceFreq ω r hm hn * Real.log (totalSpaceFreq ω r hm hn) := by
  have h := subdivideBlocks_asy_spaceFreq_holder_posLog ω r z minSize hm hn hω hr
  rw [posLog_def, max_eq_right (Real.log_nonneg hp)] at h
  exact le_trans (sum_map_le_of_forall _ _ _ fun b _ ↦
    mul_le_mul_of_nonneg_left (by rw [posLog_def]; exact le_max_right 0 _)
      (spaceFreqProduct_nonneg hω hr b)) h

end

end Papers.arxiv_2411_09583
