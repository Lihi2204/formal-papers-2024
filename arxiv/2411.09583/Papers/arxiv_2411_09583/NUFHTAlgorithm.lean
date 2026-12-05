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

public import PaperLib.NumericalAnalysis.FastFourier.Basic
public import Papers.arxiv_2411_09583.BlockDefs
public import Papers.arxiv_2411_09583.BlockSubdivision
public import Papers.arxiv_2411_09583.DiscreteHankel
public import Papers.arxiv_2411_09583.HankelAsyExpansion
public import Papers.arxiv_2411_09583.WimpLocalExpansion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Nonuniform Fast Hankel Transform Algorithm and Complexity Analysis

This module synthesizes the full Nonuniform Fast Hankel Transform (`alg:nufht`) from adaptive
block subdivision (`subdivideBlocks`), local Wimp low-rank evaluation (`wimpBlockMatVec`),
asymptotic Hankel Type-III NUDFT evaluation (`hankelAsyBlockMatVec`), and direct dense block
evaluation (`discreteHankelTransform`), proving uniform entrywise (`ℓ^∞`) and Euclidean (`ℓ^2`)
`ε`-accuracy guarantees together with the main complexity bounds (`thm:complexity` and
`cor:complexity`) built on `Fourier.cooleyTukeyFFT1DOps`, all under standard Lean axioms.

## Main declarations

* `nufhtAsyTerms`, `nufhtCrossover`, `nufhtWimpTerms`, `nufhtSubdivision`: Parameter selection
  and adaptive block partition for Algorithm `NUFHT`.
* `nufhtEval`: Full NUFHT matrix-vector evaluation accumulating scattered local, asymptotic, and
  direct block contributions.
* `nufhtEval_error_bounds`: End-to-end `ℓ^∞` and `ℓ^2` `ε`-accuracy relative to the exact
  Discrete Hankel Transform.
* `typeIIINufftOps`, `nufhtTotalOps`: Concrete operation-count model incorporating spreading,
  Cooley–Tukey FFT grid size `Nat.clog 2 ⌈p_b⌉`, deconvolution, Wimp rank-`(L + 1)` applies,
  adaptive subdivision, and direct blocks.
* `thm_complexity`, `thm_complexity_of_one_le_spaceFreq`, `cor_complexity`: Formalizations of
  `thm:complexity` and `cor:complexity`.

## Source correspondence

* `src/nufht-algo.tex` (Algorithm `NUFHT`, lines 1–14) and `src/methods.tex` (Section 4.2,
  `thm:complexity`, `cor:complexity`, lines 81–199) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

public section

/-! ## Algorithm NUFHT Synthesis and `ε`-Accuracy (`alg:nufht`) -/

/-- Number of asymptotic Hankel expansion terms `M` selected for integer order `ν : ℤ` and
tolerance `ε > 0`. -/
noncomputable def nufhtAsyTerms (ν : ℤ) (ε : ℝ) : ℕ :=
  asyNumTerms (ν.natAbs : ℝ) ε

theorem nufhtAsyTerms_def (ν : ℤ) (ε : ℝ) :
    nufhtAsyTerms ν ε = asyNumTerms (ν.natAbs : ℝ) ε := by rfl

theorem nufhtAsyTerms_of_nonneg {ν : ℤ} (hν : 0 ≤ ν) (ε : ℝ) :
    nufhtAsyTerms ν ε = asyNumTerms (ν : ℝ) ε := by
  rw [nufhtAsyTerms_def]
  congr 1
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hν]

theorem one_le_nufhtAsyTerms (ν : ℤ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ nufhtAsyTerms ν ε :=
  one_le_asyNumTerms (Nat.cast_nonneg ν.natAbs) hε0 hε1

theorem nufhtAsyTerms_le_twenty (ν : ℤ) (ε : ℝ) :
    nufhtAsyTerms ν ε ≤ 20 :=
  asyNumTerms_le_twenty (ν.natAbs : ℝ) ε

/-- Crossover point `z_{ν, ε}^M` for the NUFHT parameter choice `M = nufhtAsyTerms ν ε`. -/
noncomputable def nufhtCrossover (ν : ℤ) (ε : ℝ) : ℝ :=
  hankelCrossoverPoint ν (nufhtAsyTerms ν ε) ε

theorem nufhtCrossover_def (ν : ℤ) (ε : ℝ) :
    nufhtCrossover ν ε = hankelCrossoverPoint ν (nufhtAsyTerms ν ε) ε := by rfl

/-- Minimal local Wimp expansion order `L_{ν, ε}^M` at `z = nufhtCrossover ν ε`. -/
noncomputable def nufhtWimpTerms (ν : ℤ) (ε : ℝ) : ℕ :=
  wimpNumTerms ν (nufhtAsyTerms ν ε) ε

theorem nufhtWimpTerms_def (ν : ℤ) (ε : ℝ) :
    nufhtWimpTerms ν ε = wimpNumTerms ν (nufhtAsyTerms ν ε) ε := by rfl

/-- Adaptive matrix block subdivision invoked by Algorithm `NUFHT`. -/
noncomputable def nufhtSubdivision (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ}
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) : SubdivisionResult m n :=
  subdivideBlocks ω r (nufhtCrossover ν ε) minSize hm hn

theorem nufhtSubdivision_def (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ}
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (hm : 0 < m) (hn : 0 < n) :
    nufhtSubdivision ν ε minSize ω r hm hn =
      subdivideBlocks ω r (nufhtCrossover ν ε) minSize hm hn := by rfl

/-- Low-rank Wimp block matrix-vector evaluation on a local block `b`. -/
noncomputable def nufhtLocalBlockEval (ν : ℤ) (L : ℕ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) : Fin b.numRows → ℝ :=
  wimpBlockMatVec ν L (blockRowCoords b ω) (blockColCoords b r) (r b.lastCol)
    (blockRestrictVec b c)

theorem nufhtLocalBlockEval_def (ν : ℤ) (L : ℕ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) :
    nufhtLocalBlockEval ν L ω r c b =
      wimpBlockMatVec ν L (blockRowCoords b ω) (blockColCoords b r) (r b.lastCol)
        (blockRestrictVec b c) := by rfl

/-- Type-III NUDFT Hankel asymptotic evaluation on an asymptotic block `b`. -/
noncomputable def nufhtAsyBlockEval (ν : ℤ) (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) : Fin b.numRows → ℝ :=
  hankelAsyBlockMatVec (ν : ℝ) M (blockRowCoords b ω) (blockColCoords b r)
    (blockRestrictVec b c)

theorem nufhtAsyBlockEval_def (ν : ℤ) (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) :
    nufhtAsyBlockEval ν M ω r c b =
      hankelAsyBlockMatVec (ν : ℝ) M (blockRowCoords b ω) (blockColCoords b r)
        (blockRestrictVec b c) := by rfl

/-- Exact direct evaluation on a small mixed block `b`. -/
noncomputable def nufhtDirectBlockEval (ν : ℤ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) : Fin b.numRows → ℝ :=
  discreteHankelTransform (ν : ℝ) (blockRowCoords b ω) (blockColCoords b r)
    (blockRestrictVec b c)

theorem nufhtDirectBlockEval_def (ν : ℤ) {m n : ℕ} (ω : Fin m → ℝ)
    (r : Fin n → ℝ) (c : Fin n → ℝ) (b : IndexBlock m n) :
    nufhtDirectBlockEval ν ω r c b =
      discreteHankelTransform (ν : ℝ) (blockRowCoords b ω) (blockColCoords b r)
        (blockRestrictVec b c) := by rfl

/-- Algorithm `NUFHT` (`alg:nufht`): select parameters `(M, L, z)`, adaptively subdivide the
kernel matrix into local, asymptotic, and direct blocks, and scatter-add each block evaluation
into the output vector `g : Fin m → ℝ`. -/
noncomputable def nufhtEval (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (c : Fin n → ℝ) : Fin m → ℝ :=
  let M := nufhtAsyTerms ν ε
  let L := nufhtWimpTerms ν ε
  let res := nufhtSubdivision ν ε minSize ω r hm hn
  (res.localBlocks.map fun b ↦ scatterBlockVec b (nufhtLocalBlockEval ν L ω r c b)).sum +
    (res.asyBlocks.map fun b ↦ scatterBlockVec b (nufhtAsyBlockEval ν M ω r c b)).sum +
    (res.directBlocks.map fun b ↦ scatterBlockVec b (nufhtDirectBlockEval ν ω r c b)).sum

theorem nufhtEval_def (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (c : Fin n → ℝ) :
    nufhtEval ν ε minSize hm hn ω r c =
      let M := nufhtAsyTerms ν ε
      let L := nufhtWimpTerms ν ε
      let res := nufhtSubdivision ν ε minSize ω r hm hn
      (res.localBlocks.map fun b ↦ scatterBlockVec b (nufhtLocalBlockEval ν L ω r c b)).sum +
        (res.asyBlocks.map fun b ↦ scatterBlockVec b (nufhtAsyBlockEval ν M ω r c b)).sum +
        (res.directBlocks.map fun b ↦ scatterBlockVec b (nufhtDirectBlockEval ν ω r c b)).sum := by
  rfl

private lemma map_sum_append3_eq_ite {α V : Type*} [DecidableEq α] [AddCommMonoid V]
    {L₁ L₂ L₃ : List α} (hnd : (L₁ ++ L₂ ++ L₃).Nodup) (f₁ f₂ f₃ : α → V) :
    ((L₁ ++ L₂ ++ L₃).map fun x ↦
        if x ∈ L₁ then f₁ x else if x ∈ L₂ then f₂ x else f₃ x).sum =
      (L₁.map f₁).sum + (L₂.map f₂).sum + (L₃.map f₃).sum := by
  have h12 : (L₁ ++ L₂).Nodup := (List.nodup_append.mp hnd).1
  have h13 : L₁.Disjoint L₃ := fun x hx1 hx3 ↦
    (List.nodup_append.mp hnd).2.2 x (List.mem_append_left L₂ hx1) x hx3 rfl
  have h23 : L₂.Disjoint L₃ := fun x hx2 hx3 ↦
    (List.nodup_append.mp hnd).2.2 x (List.mem_append_right L₁ hx2) x hx3 rfl
  have hd12 : L₁.Disjoint L₂ := fun x hx1 hx2 ↦
    (List.nodup_append.mp h12).2.2 x hx1 x hx2 rfl
  have hm1 : L₁.map (fun x ↦ if x ∈ L₁ then f₁ x else if x ∈ L₂ then f₂ x else f₃ x) =
      L₁.map f₁ := by
    refine List.map_congr_left fun x hx ↦ ?_
    simp [hx]
  have hm2 : L₂.map (fun x ↦ if x ∈ L₁ then f₁ x else if x ∈ L₂ then f₂ x else f₃ x) =
      L₂.map f₂ := by
    refine List.map_congr_left fun x hx ↦ ?_
    have hn1 : x ∉ L₁ := fun h ↦ hd12 h hx
    simp [hn1, hx]
  have hm3 : L₃.map (fun x ↦ if x ∈ L₁ then f₁ x else if x ∈ L₂ then f₂ x else f₃ x) =
      L₃.map f₃ := by
    refine List.map_congr_left fun x hx ↦ ?_
    have hn1 : x ∉ L₁ := fun h ↦ h13 h hx
    have hn2 : x ∉ L₂ := fun h ↦ h23 h hx
    simp [hn1, hn2]
  rw [List.map_append, List.map_append, hm1, hm2, hm3, List.sum_append, List.sum_append]

private lemma mem_rowEmbed {m n : ℕ} (b : IndexBlock m n) (j' : Fin b.numRows) :
    b.memRow (b.rowEmbed j') :=
  b.memRow_rowEmbed j'

private lemma rowEmbed_le_lastRow {m n : ℕ} (b : IndexBlock m n) (j' : Fin b.numRows) :
    b.rowEmbed j' ≤ b.lastRow := by
  change (b.rowEmbed j' : ℕ) ≤ (b.lastRow : ℕ)
  rw [IndexBlock.rowEmbed_val, IndexBlock.lastRow_val]
  have hj : j'.1 < b.rowEnd - b.rowStart := by
    rw [← IndexBlock.numRows_def]; exact j'.isLt
  omega

private lemma colEmbed_le_lastCol {m n : ℕ} (b : IndexBlock m n) (k' : Fin b.numCols) :
    b.colEmbed k' ≤ b.lastCol := by
  change (b.colEmbed k' : ℕ) ≤ (b.lastCol : ℕ)
  rw [IndexBlock.colEmbed_val, IndexBlock.lastCol_val]
  have hk : k'.1 < b.colEnd - b.colStart := by
    rw [← IndexBlock.numCols_def]; exact k'.isLt
  omega

private lemma lastRow_lastCol_mem {m n : ℕ} (b : IndexBlock m n) :
    (b.lastRow, b.lastCol) ∈ b := by
  rw [IndexBlock.mem_iff, IndexBlock.lastRow_val, IndexBlock.lastCol_val]
  have hr := b.hRow
  have hc := b.hCol
  omega

private lemma blockEmbed_mem {m n : ℕ} (b : IndexBlock m n) (j' : Fin b.numRows)
    (k' : Fin b.numCols) : (b.rowEmbed j', b.colEmbed k') ∈ b := by
  rw [IndexBlock.mem_iff]
  exact ⟨(IndexBlock.memRow_iff _ _).mp (b.memRow_rowEmbed j'),
    (IndexBlock.memCol_iff _ _).mp (b.memCol_colEmbed k')⟩

/-- End-to-end entrywise (`ℓ^∞`) and Euclidean (`ℓ^2`) `ε`-accuracy of `nufhtEval` relative to the
exact Discrete Hankel Transform `discreteHankelTransform` on sorted nonnegative frequency and
spatial nodes. -/
theorem nufhtEval_error_bounds (ν : ℤ) {ε : ℝ} (hε : 0 < ε) (minSize : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {ω : Fin m → ℝ} {r : Fin n → ℝ} (hω : Monotone ω) (hr : Monotone r)
    (hω₀ : ∀ j, 0 ≤ ω j) (hr₀ : ∀ k, 0 ≤ r k) (c : Fin n → ℝ) :
    (∀ j : Fin m,
      |nufhtEval ν ε minSize hm hn ω r c j - discreteHankelTransform (ν : ℝ) ω r c j| ≤
        ε * ∑ k : Fin n, |c k|) ∧
    Real.sqrt (∑ j : Fin m,
      (nufhtEval ν ε minSize hm hn ω r c j - discreteHankelTransform (ν : ℝ) ω r c j) ^ 2) ≤
        ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
  classical
  let M := nufhtAsyTerms ν ε
  let L := nufhtWimpTerms ν ε
  let z := nufhtCrossover ν ε
  let res := nufhtSubdivision ν ε minSize ω r hm hn
  let approxEval : ∀ b : IndexBlock m n, Fin b.numRows → ℝ := fun b ↦
    if b ∈ res.localBlocks then nufhtLocalBlockEval ν L ω r c b
    else if b ∈ res.asyBlocks then nufhtAsyBlockEval ν M ω r c b
    else nufhtDirectBlockEval ν ω r c b
  have hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ res.allBlocks, (j, k) ∈ b :=
    subdivideBlocks_exact_partition ω r z minSize hm hn
  have hpw : res.allBlocks.Pairwise IndexBlock.RectDisjoint :=
    subdivideBlocks_allBlocks_pairwise_rectDisjoint ω r z minSize hm hn
  have hnd : res.allBlocks.Nodup := nodup_of_pairwise_rectDisjoint hpw
  have hperm_eq : nufhtEval ν ε minSize hm hn ω r c =
      (res.allBlocks.map fun b ↦ scatterBlockVec b (approxEval b)).sum := by
    rw [nufhtEval_def]
    dsimp only
    rw [SubdivisionResult.allBlocks_def] at hnd ⊢
    symm
    have hmap := map_sum_append3_eq_ite hnd
      (fun b ↦ scatterBlockVec b (nufhtLocalBlockEval ν L ω r c b))
      (fun b ↦ scatterBlockVec b (nufhtAsyBlockEval ν M ω r c b))
      (fun b ↦ scatterBlockVec b (nufhtDirectBlockEval ν ω r c b))
    refine (Eq.trans ?_ hmap)
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    dsimp only [approxEval]
    split_ifs with h1 h2 <;> rfl
  have hloc_spec : ∀ b ∈ res.localBlocks, ∀ (j : Fin m) (k : Fin n), (j, k) ∈ b → ω j * r k ≤ z :=
    subdivideBlocks_local_correct ω r z minSize hm hn hω hr hω₀ hr₀
  have hasy_spec : ∀ b ∈ res.asyBlocks, ∀ (j : Fin m) (k : Fin n), (j, k) ∈ b → z < ω j * r k :=
    subdivideBlocks_asy_correct ω r z minSize hm hn hω hr hω₀ hr₀
  have hz_pos : 0 < z := hankelCrossoverPoint_pos ν M hε
  have hz_eq : hankelErrorBound (ν : ℝ) M z = ε := hankelCrossoverPoint_spec ν M hε
  have hwimp_spec := wimpNumTerms_spec ν M hε
  have herr : ∀ b ∈ res.allBlocks, ∀ j' : Fin b.numRows,
      |approxEval b j' -
        discreteHankelTransform (ν : ℝ) (blockRowCoords b ω) (blockColCoords b r)
          (blockRestrictVec b c) j'| ≤
        ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'| := by
    intro b _ j'
    dsimp only [approxEval]
    by_cases hloc : b ∈ res.localBlocks
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hloc h), nufhtLocalBlockEval_def]
      have hωR_le : ω b.lastRow * r b.lastCol ≤ z :=
        hloc_spec b hloc b.lastRow b.lastCol (lastRow_lastCol_mem b)
      have hω_mem : ∀ j₀ : Fin b.numRows, blockRowCoords b ω j₀ ∈ Set.Icc 0 (ω b.lastRow) :=
        fun j₀ ↦ by rw [blockRowCoords_apply]; exact ⟨hω₀ _, hω (rowEmbed_le_lastRow b j₀)⟩
      have hr_mem : ∀ k₀ : Fin b.numCols, blockColCoords b r k₀ ∈ Set.Icc 0 (r b.lastCol) :=
        fun k₀ ↦ by rw [blockColCoords_apply]; exact ⟨hr₀ _, hr (colEmbed_le_lastCol b k₀)⟩
      have hbd := wimpBlockMatVec_error_le_of_mul_le ν L (hr₀ b.lastCol) hz_pos hωR_le
        hwimp_spec.1 hω_mem hr_mem (blockRestrictVec b c) j'
      simp only [discreteHankelTransform_apply]
      have hsum_nn : 0 ≤ ∑ k' : Fin b.numCols, |blockRestrictVec b c k'| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact hbd.trans (mul_le_mul_of_nonneg_right hwimp_spec.2.le hsum_nn)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hloc)]
      by_cases hasy : b ∈ res.asyBlocks
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hasy h), nufhtAsyBlockEval_def]
        have hgt : ∀ j₀ k₀, z < blockRowCoords b ω j₀ * blockColCoords b r k₀ := by
          intro j₀ k₀
          rw [blockRowCoords_apply, blockColCoords_apply]
          exact hasy_spec b hasy _ _ (blockEmbed_mem b j₀ k₀)
        have hω_pos : ∀ j₀ : Fin b.numRows, 0 < blockRowCoords b ω j₀ := by
          intro j₀
          have h0 : 0 ≤ blockRowCoords b ω j₀ := by
            rw [blockRowCoords_apply]; exact hω₀ _
          have hr0 : 0 ≤ blockColCoords b r ⟨0, b.numCols_pos⟩ := by
            rw [blockColCoords_apply]; exact hr₀ _
          have hprod : 0 < blockRowCoords b ω j₀ * blockColCoords b r ⟨0, b.numCols_pos⟩ :=
            hz_pos.trans (hgt j₀ ⟨0, b.numCols_pos⟩)
          exact lt_of_le_of_ne h0 fun h ↦ by
            rw [← h, zero_mul] at hprod
            exact lt_irrefl 0 hprod
        have hr_pos : ∀ k₀ : Fin b.numCols, 0 < blockColCoords b r k₀ := by
          intro k₀
          have h0 : 0 ≤ blockColCoords b r k₀ := by
            rw [blockColCoords_apply]; exact hr₀ _
          have hprod : 0 < blockRowCoords b ω ⟨0, b.numRows_pos⟩ * blockColCoords b r k₀ :=
            hz_pos.trans (hgt ⟨0, b.numRows_pos⟩ k₀)
          exact lt_of_le_of_ne h0 fun h ↦ by
            rw [← h, mul_zero] at hprod
            exact lt_irrefl 0 hprod
        have hbd := hankelAsyBlockMatVec_error_le M (Or.inr ⟨ν, rfl⟩) hω_pos hr_pos hz_pos
          (fun j₀ k₀ ↦ (hgt j₀ k₀).le) (blockRestrictVec b c) j'
        rw [hz_eq] at hbd
        simpa only [discreteHankelTransform_apply] using hbd
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hasy), nufhtDirectBlockEval_def,
          sub_self, abs_zero]
        exact mul_nonneg hε.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmain := discreteHankelTransform_blockApprox_bounds (ν : ℝ) ω r c hcov hpw approxEval hε.le
    herr
  simpa only [← hperm_eq] using hmain

/-! ## Operation-Count Model and Complexity Theorems (`thm:complexity`, `cor:complexity`) -/

/-- Type-III NUFFT operation count on an `m_b × n_b` asymptotic block with space-frequency
product `p_b`: `n_b` input-spreading ops, `cooleyTukeyFFT1DOps (Nat.clog 2 ⌈p_b⌉)` fine-grid
FFT ops, and `m_b` output-deconvolution ops (`src/methods.tex` lines 94–100). -/
noncomputable def typeIIINufftOps (m_b n_b : ℕ) (p_b : ℝ) : ℝ :=
  (n_b : ℝ) + (Fourier.cooleyTukeyFFT1DOps (Nat.clog 2 (Nat.ceil p_b)) : ℝ) + (m_b : ℝ)

theorem typeIIINufftOps_def (m_b n_b : ℕ) (p_b : ℝ) :
    typeIIINufftOps m_b n_b p_b =
      (n_b : ℝ) + (Fourier.cooleyTukeyFFT1DOps (Nat.clog 2 (Nat.ceil p_b)) : ℝ) + (m_b : ℝ) := by
  rfl

/-- Adaptive subdivision operation count across all levels: `O(numRows + numCols)` per active
mixed box (`src/methods.tex` lines 125–129). -/
def nufhtSubdivOps {m n : ℕ} (res : SubdivisionResult m n) : ℕ :=
  ((List.range res.numLevels).map fun ℓ ↦
    ((res.activeAtLevel ℓ).map fun b ↦ b.numRows + b.numCols).sum).sum

theorem nufhtSubdivOps_def {m n : ℕ} (res : SubdivisionResult m n) :
    nufhtSubdivOps res = ((List.range res.numLevels).map fun ℓ ↦
      ((res.activeAtLevel ℓ).map fun b ↦ b.numRows + b.numCols).sum).sum := by rfl

/-- Total local Wimp rank-`(L + 1)` matrix-vector operation count across `res.localBlocks`. -/
def nufhtLocalOps (L : ℕ) {m n : ℕ} (res : SubdivisionResult m n) : ℕ :=
  (res.localBlocks.map fun b ↦ wimpBlockOps L b.numRows b.numCols).sum

theorem nufhtLocalOps_def (L : ℕ) {m n : ℕ} (res : SubdivisionResult m n) :
    nufhtLocalOps L res =
      (res.localBlocks.map fun b ↦ wimpBlockOps L b.numRows b.numCols).sum := by rfl

/-- Asymptotic evaluation operation count on a single block `b`: `2 M` calls to `typeIIINufftOps`
plus diagonal scalings (`src/approx.tex` lines 154–170, `src/methods.tex` lines 166–179). -/
noncomputable def nufhtAsyBlockOps (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (b : IndexBlock m n) : ℝ :=
  (2 * M : ℝ) * (typeIIINufftOps b.numRows b.numCols (spaceFreqProduct ω r b) +
    ((b.numRows : ℝ) + b.numCols))

theorem nufhtAsyBlockOps_def (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (b : IndexBlock m n) :
    nufhtAsyBlockOps M ω r b =
      (2 * M : ℝ) * (typeIIINufftOps b.numRows b.numCols (spaceFreqProduct ω r b) +
        ((b.numRows : ℝ) + b.numCols)) := by rfl

/-- Total asymptotic block evaluation cost across `res.asyBlocks`. -/
noncomputable def nufhtAsyOps (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (res : SubdivisionResult m n) : ℝ :=
  (res.asyBlocks.map (nufhtAsyBlockOps M ω r)).sum

theorem nufhtAsyOps_def (M : ℕ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (res : SubdivisionResult m n) :
    nufhtAsyOps M ω r res = (res.asyBlocks.map (nufhtAsyBlockOps M ω r)).sum := by rfl

/-- Total dense direct evaluation cost `∑ b ∈ res.directBlocks, b.area`. -/
def nufhtDirectOps {m n : ℕ} (res : SubdivisionResult m n) : ℕ :=
  (res.directBlocks.map IndexBlock.area).sum

theorem nufhtDirectOps_def {m n : ℕ} (res : SubdivisionResult m n) :
    nufhtDirectOps res = (res.directBlocks.map IndexBlock.area).sum := by rfl

/-- Total computational operation count of Algorithm `NUFHT` (`alg:nufht`) summing subdivision,
local Wimp, asymptotic Type-III NUFFT, and direct block evaluations. -/
noncomputable def nufhtTotalOps (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (ω : Fin m → ℝ) (r : Fin n → ℝ) : ℝ :=
  let M := nufhtAsyTerms ν ε
  let L := nufhtWimpTerms ν ε
  let res := nufhtSubdivision ν ε minSize ω r hm hn
  (nufhtSubdivOps res : ℝ) + (nufhtLocalOps L res : ℝ) + nufhtAsyOps M ω r res +
    (nufhtDirectOps res : ℝ)

theorem nufhtTotalOps_def (ν : ℤ) (ε : ℝ) (minSize : ℕ) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (ω : Fin m → ℝ) (r : Fin n → ℝ) :
    nufhtTotalOps ν ε minSize hm hn ω r =
      let M := nufhtAsyTerms ν ε
      let L := nufhtWimpTerms ν ε
      let res := nufhtSubdivision ν ε minSize ω r hm hn
      (nufhtSubdivOps res : ℝ) + (nufhtLocalOps L res : ℝ) + nufhtAsyOps M ω r res +
        (nufhtDirectOps res : ℝ) := by
  rfl

private lemma clog_two_spec {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ Nat.clog 2 k ∧ 2 ^ (Nat.clog 2 k - 1) < k := by
  have hc0 : ¬ Nat.clog 2 k ≤ 0 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]; omega
  have hlt : ¬ Nat.clog 2 k ≤ Nat.clog 2 k - 1 := by omega
  rw [Nat.clog_le_iff_le_pow (by decide)] at hlt
  exact ⟨by omega, lt_of_not_ge hlt⟩

private lemma clog_two_add_one_le_five_mul_log {k : ℕ} (hk : 2 ≤ k) :
    ((Nat.clog 2 k + 1 : ℕ) : ℝ) ≤ 5 * Real.log (k : ℝ) := by
  obtain ⟨hc1, hpow⟩ := clog_two_spec hk
  let c : ℕ := Nat.clog 2 k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2pow_pos : (0 : ℝ) < ((2 ^ (c - 1) : ℕ) : ℝ) := by positivity
  have hlog_pow : Real.log ((2 ^ (c - 1) : ℕ) : ℝ) < Real.log (k : ℝ) :=
    Real.log_lt_log h2pow_pos (by exact_mod_cast hpow)
  rw [Nat.cast_pow, Real.log_pow] at hlog_pow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_logk : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hc_real : ((c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (k : ℝ) := by simpa using hlog_pow
  have hc_bound : (c : ℝ) + 1 ≤ 2 + Real.log (k : ℝ) / Real.log 2 := by
    have hc1_cast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hc1_cast] at hc_real
    have hdiv := (lt_div_iff₀ hlog2_pos).mpr hc_real
    linarith
  have hlog2_d9 : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3_le : 2 + Real.log (k : ℝ) / Real.log 2 ≤ 3 * (Real.log (k : ℝ) / Real.log 2) := by
    have h1_le : 1 ≤ Real.log (k : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le_logk
    linarith
  have hdiv_le : 3 * (Real.log (k : ℝ) / Real.log 2) ≤ 5 * Real.log (k : ℝ) := by
    have h5 : (3 : ℝ) / Real.log 2 ≤ 5 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
    calc 3 * (Real.log (k : ℝ) / Real.log 2) = (3 / Real.log 2) * Real.log (k : ℝ) := by ring
      _ ≤ 5 * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right h5 (hlog2_pos.le.trans hlog2_le_logk)
  exact_mod_cast hc_bound.trans (h3_le.trans hdiv_le)

private lemma typeIIINufftOps_le {m_b n_b : ℕ} (hm : 1 ≤ m_b) (hn : 1 ≤ n_b) {p_b : ℝ}
    (hp : 0 ≤ p_b) :
    typeIIINufftOps m_b n_b p_b ≤ 3 * ((m_b : ℝ) + n_b) + 45 * (p_b * posLog p_b) := by
  rw [typeIIINufftOps_def]
  have hfft_le : (Fourier.cooleyTukeyFFT1DOps (Nat.clog 2 (Nat.ceil p_b)) : ℝ) ≤
      2 * ((m_b : ℝ) + n_b) + 45 * (p_b * posLog p_b) := by
    by_cases hp1 : p_b ≤ 1
    · have hceil : Nat.ceil p_b ≤ 1 := Nat.ceil_le.mpr (by simpa using hp1)
      have hclog : Nat.clog 2 (Nat.ceil p_b) = 0 := by
        rw [← Nat.le_zero, Nat.clog_le_iff_le_pow (by decide)]
        simpa using hceil
      rw [hclog, Fourier.cooleyTukeyFFT1DOps_zero]
      have hpos : 0 ≤ 45 * (p_b * posLog p_b) :=
        mul_nonneg (by norm_num) (mul_nonneg hp (posLog_nonneg p_b))
      have hmn : (0 : ℝ) ≤ 2 * ((m_b : ℝ) + n_b) := by positivity
      simp only [Nat.cast_zero]
      linarith
    · push Not at hp1
      by_cases hp2 : p_b ≤ 2
      · have hceil_le : Nat.ceil p_b ≤ 2 := Nat.ceil_le.mpr (by simpa using hp2)
        have hclog_le : Nat.clog 2 (Nat.ceil p_b) ≤ 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hceil_le)
        have hclog_ge : 1 ≤ Nat.clog 2 (Nat.ceil p_b) := by
          have h1lt : 1 < Nat.ceil p_b := by
            by_contra hle
            have hle1 : Nat.ceil p_b ≤ 1 := by omega
            have hpr : p_b ≤ (1 : ℕ) := Nat.ceil_le.mp hle1
            norm_num at hpr
            linarith
          by_contra hnot
          have h0 : Nat.clog 2 (Nat.ceil p_b) ≤ 0 := by omega
          rw [Nat.clog_le_iff_le_pow (by decide)] at h0
          omega
        have hclog : Nat.clog 2 (Nat.ceil p_b) = 1 := by omega
        have hops1 : (Fourier.cooleyTukeyFFT1DOps 1 : ℝ) = 3 := by
          have h := Fourier.cooleyTukeyFFT1DOps_eq 1
          exact_mod_cast (by omega : Fourier.cooleyTukeyFFT1DOps 1 = 3)
        rw [hclog, hops1]
        have hpos : 0 ≤ 45 * (p_b * posLog p_b) :=
          mul_nonneg (by norm_num) (mul_nonneg hp (posLog_nonneg p_b))
        have hmn : (2 : ℝ) ≤ (m_b : ℝ) + n_b := by
          exact_mod_cast (show 2 ≤ m_b + n_b by omega)
        linarith
      · push Not at hp2
        have hceil_ge3 : 3 ≤ Nat.ceil p_b := by
          by_contra hnot
          have h2 : Nat.ceil p_b ≤ 2 := by omega
          have h2r : p_b ≤ (2 : ℕ) := Nat.ceil_le.mp h2
          norm_num at h2r
          linarith
        let K := Nat.clog 2 (Nat.ceil p_b)
        obtain ⟨hK1, hpow_lt⟩ := clog_two_spec (by omega : 2 ≤ Nat.ceil p_b)
        have hceil_lt : (Nat.ceil p_b : ℝ) < p_b + 1 := Nat.ceil_lt_add_one hp
        have h2K_lt : (2 ^ K : ℝ) < 3 * p_b := by
          have h2K_eq : (2 ^ K : ℝ) = 2 * ((2 ^ (K - 1) : ℕ) : ℝ) := by
            have : K = K - 1 + 1 := by omega
            conv_lhs => rw [this, pow_succ']
            push_cast; ring
          have hpow_r : ((2 ^ (K - 1) : ℕ) : ℝ) < (Nat.ceil p_b : ℝ) := by exact_mod_cast hpow_lt
          linarith
        have hK_le : (K : ℝ) ≤ 5 * Real.log p_b := by
          have h2pow_r : (2 : ℝ) ^ (K - 1) < 2 * p_b := by
            have hpow_r : ((2 ^ (K - 1) : ℕ) : ℝ) < (Nat.ceil p_b : ℝ) := by
              exact_mod_cast hpow_lt
            exact_mod_cast hpow_r.trans (by linarith)
          have hlog_pow := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ (K - 1)) h2pow_r
          rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog_pow
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog2_le : Real.log 2 ≤ Real.log p_b := Real.log_le_log (by norm_num) hp2.le
          have hK_bound : (K : ℝ) ≤ 2 + Real.log p_b / Real.log 2 := by
            have hK1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
              rw [Nat.cast_sub hK1, Nat.cast_one]
            have hdiv : (K : ℝ) - 1 < (Real.log 2 + Real.log p_b) / Real.log 2 :=
              (lt_div_iff₀ hlog2_pos).mpr (by
                have : ((K : ℝ) - 1) * Real.log 2 < Real.log 2 + Real.log p_b := by
                  simpa [hK1_cast] using hlog_pow
                exact this)
            rw [add_div, div_self hlog2_pos.ne'] at hdiv
            linarith
          have hlog2_d9 : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h3_le : 2 + Real.log p_b / Real.log 2 ≤ 3 * (Real.log p_b / Real.log 2) := by
            have h1_le : 1 ≤ Real.log p_b / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
            linarith
          have h5_le : 3 * (Real.log p_b / Real.log 2) ≤ 5 * Real.log p_b := by
            have h5 : (3 : ℝ) / Real.log 2 ≤ 5 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
            calc 3 * (Real.log p_b / Real.log 2) = (3 / Real.log 2) * Real.log p_b := by ring
              _ ≤ 5 * Real.log p_b := mul_le_mul_of_nonneg_right h5 (hlog2_pos.le.trans hlog2_le)
          exact hK_bound.trans (h3_le.trans h5_le)
        have hfft_nat : (Fourier.cooleyTukeyFFT1DOps K : ℝ) ≤ 3 * (2 ^ K : ℝ) * (K : ℝ) := by
          exact_mod_cast Fourier.cooleyTukeyFFT1DOps_le K
        have hlog_pos : 0 ≤ Real.log p_b := Real.log_nonneg (by linarith)
        have hposLog_eq : posLog p_b = Real.log p_b := by
          rw [posLog_def, max_eq_right hlog_pos]
        rw [hposLog_eq]
        have hmul : 3 * (2 ^ K : ℝ) * (K : ℝ) ≤ 3 * (3 * p_b) * (5 * Real.log p_b) := by
          gcongr
        have h45 : 3 * (3 * p_b) * (5 * Real.log p_b) = 45 * (p_b * Real.log p_b) := by ring
        have hmn : (0 : ℝ) ≤ 2 * ((m_b : ℝ) + n_b) := by positivity
        linarith
  linarith

private lemma list_sum_flatMap_nat {α β : Type*} (h : α → List β) (g : β → ℕ) :
    ∀ L : List α, ((L.flatMap h).map g).sum = (L.map fun x ↦ ((h x).map g).sum).sum
  | [] => by simp
  | x :: xs => by simp [list_sum_flatMap_nat h g xs]

private lemma list_sum_flatMap_real {α β : Type*} (h : α → List β) (g : β → ℝ) :
    ∀ L : List α, ((L.flatMap h).map g).sum = (L.map fun x ↦ ((h x).map g).sum).sum
  | [] => by simp
  | x :: xs => by simp [list_sum_flatMap_real h g xs]

private lemma list_sum_map_le_const_nat {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ B) → (L.map f).sum ≤ L.length * B
  | [], _ => Nat.zero_le _
  | x :: xs, hx => by
    have h1 := hx x List.mem_cons_self
    have h2 := list_sum_map_le_const_nat f B xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma list_sum_map_le_const_real {α : Type*} (f : α → ℝ) (B : ℝ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ B) → (L.map f).sum ≤ (L.length : ℝ) * B
  | [], _ => by simp
  | x :: xs, hx => by
    have h1 := hx x List.mem_cons_self
    have h2 := list_sum_map_le_const_real f B xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    linarith

private lemma list_sum_map_le_nat {α : Type*} (f g : α → ℕ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => Nat.zero_le _
  | x :: xs, h => Nat.add_le_add (h x List.mem_cons_self)
      (list_sum_map_le_nat f g xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma list_sum_map_le_real {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => add_le_add (h x List.mem_cons_self)
      (list_sum_map_le_real f g xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma list_map_add_nat {α : Type*} (f g : α → ℕ) :
    ∀ L : List α, (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_nat f g xs]; omega

private lemma list_map_add_real {α : Type*} (f g : α → ℝ) :
    ∀ L : List α, (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_add_real f g xs]; ring

private lemma list_map_mul_left_nat {α : Type*} (c : ℕ) (f : α → ℕ) :
    ∀ L : List α, (L.map fun x ↦ c * f x).sum = c * (L.map f).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_mul_left_nat c f xs]; ring

private lemma list_map_mul_left_real {α : Type*} (c : ℝ) (f : α → ℝ) :
    ∀ L : List α, (L.map fun x ↦ c * f x).sum = c * (L.map f).sum
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, list_map_mul_left_real c f xs]; ring

/-- Non-asymptotic complexity bound valid for all `m, n ≥ 1` and `1 ≤ M`:
`nufhtTotalOps ≤ (90 + minSize) * ((L + M)(m + n)(Nat.clog 2 (min m n) + 1) + M p posLog p)`. -/
theorem nufhtTotalOps_le (ν : ℤ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (minSize : ℕ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {ω : Fin m → ℝ} {r : Fin n → ℝ}
    (hω : Monotone ω) (hr : Monotone r) :
    let L := nufhtWimpTerms ν ε
    let M := nufhtAsyTerms ν ε
    let p := totalSpaceFreq ω r hm hn
    nufhtTotalOps ν ε minSize hm hn ω r ≤
      (90 + (minSize : ℝ)) * (((L : ℝ) + M) * ((m : ℝ) + n) *
          ((Nat.clog 2 (min m n) + 1 : ℕ) : ℝ) +
        (M : ℝ) * p * posLog p) := by
  intro L M p
  let z := nufhtCrossover ν ε
  let res := nufhtSubdivision ν ε minSize ω r hm hn
  let D : ℕ := Nat.clog 2 (min m n) + 1
  have hD : res.numLevels ≤ D := subdivideBlocks_numLevels_le ω r z minSize hm hn
  have hM1 : 1 ≤ M := one_le_nufhtAsyTerms ν hε0 hε1
  have hsubdiv : nufhtSubdivOps res ≤ D * (m + n) := by
    rw [nufhtSubdivOps_def]
    have h1 := list_sum_map_le_const_nat
      (fun ℓ ↦ ((res.activeAtLevel ℓ).map fun b ↦ b.numRows + b.numCols).sum) (m + n)
      (List.range res.numLevels) fun ℓ _ ↦ by
        rw [list_map_add_nat]
        exact Nat.add_le_add (subdivideBlocks_activeAtLevel_sum_numRows_le ω r z minSize hm hn ℓ)
          (subdivideBlocks_activeAtLevel_sum_numCols_le ω r z minSize hm hn ℓ)
    rw [List.length_range] at h1
    exact h1.trans (Nat.mul_le_mul_right (m + n) hD)
  have hlocal : nufhtLocalOps L res ≤ (L + 1) * D * (m + n) := by
    rw [nufhtLocalOps_def]
    have hcongr : (res.localBlocks.map fun b ↦ wimpBlockOps L b.numRows b.numCols).sum =
        (res.localBlocks.map fun b ↦ (L + 1) * (b.numRows + b.numCols)).sum := by
      congr 1; refine List.map_congr_left fun b _ ↦ wimpBlockOps_eq L b.numRows b.numCols
    rw [hcongr]
    dsimp only [res]
    rw [nufhtSubdivision_def, subdivideBlocks_localBlocks_eq_flatMap, list_sum_flatMap_nat]
    have h1 := list_sum_map_le_const_nat
      (fun ℓ ↦ ((res.localAtLevel ℓ).map fun b ↦ (L + 1) * (b.numRows + b.numCols)).sum)
      ((L + 1) * (m + n)) (List.range res.numLevels) fun ℓ _ ↦ by
        rw [list_map_mul_left_nat, list_map_add_nat]
        exact Nat.mul_le_mul_left (L + 1)
          (Nat.add_le_add (subdivideBlocks_localAtLevel_sum_numRows_le ω r z minSize hm hn ℓ)
            (subdivideBlocks_localAtLevel_sum_numCols_le ω r z minSize hm hn ℓ))
    rw [List.length_range] at h1
    calc ((List.range res.numLevels).map fun ℓ ↦
            ((res.localAtLevel ℓ).map fun b ↦ (L + 1) * (b.numRows + b.numCols)).sum).sum
        ≤ res.numLevels * ((L + 1) * (m + n)) := h1
      _ ≤ D * ((L + 1) * (m + n)) := Nat.mul_le_mul_right _ hD
      _ = (L + 1) * D * (m + n) := by ring
  have hasy : nufhtAsyOps M ω r res ≤
      8 * (M : ℝ) * ((m : ℝ) + n) * (D : ℝ) + 90 * (M : ℝ) * p * posLog p := by
    rw [nufhtAsyOps_def]
    have hpt := list_sum_map_le_real (nufhtAsyBlockOps M ω r)
      (fun b ↦ 8 * (M : ℝ) * ((b.numRows : ℝ) + b.numCols) +
        90 * (M : ℝ) * (spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b)))
      res.asyBlocks fun b _ ↦ by
        rw [nufhtAsyBlockOps_def]
        have hbd := typeIIINufftOps_le b.numRows_pos b.numCols_pos
          (spaceFreqProduct_nonneg hω hr b)
        have hM_nn : (0 : ℝ) ≤ (2 * M : ℝ) := by positivity
        have h1 : (2 * M : ℝ) * (typeIIINufftOps b.numRows b.numCols (spaceFreqProduct ω r b) +
              ((b.numRows : ℝ) + b.numCols)) ≤
            (2 * M : ℝ) * ((3 * ((b.numRows : ℝ) + b.numCols) +
                45 * (spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b))) +
                ((b.numRows : ℝ) + b.numCols)) :=
          mul_le_mul_of_nonneg_left (by linarith [hbd]) hM_nn
        calc (2 * M : ℝ) * (typeIIINufftOps b.numRows b.numCols (spaceFreqProduct ω r b) +
              ((b.numRows : ℝ) + b.numCols))
            ≤ (2 * M : ℝ) * ((3 * ((b.numRows : ℝ) + b.numCols) +
                45 * (spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b))) +
                ((b.numRows : ℝ) + b.numCols)) := h1
          _ = 8 * (M : ℝ) * ((b.numRows : ℝ) + b.numCols) +
              90 * (M : ℝ) * (spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b)) := by ring
    rw [list_map_add_real, list_map_mul_left_real, list_map_mul_left_real] at hpt
    have hdim_sum : (res.asyBlocks.map fun b ↦ (b.numRows : ℝ) + b.numCols).sum ≤
        (D : ℝ) * ((m : ℝ) + n) := by
      have hnat : (res.asyBlocks.map fun b ↦ b.numRows + b.numCols).sum ≤ D * (m + n) := by
        dsimp only [res]
        rw [nufhtSubdivision_def, subdivideBlocks_asyBlocks_eq_flatMap, list_sum_flatMap_nat]
        have h1 := list_sum_map_le_const_nat
          (fun ℓ ↦ ((res.asyAtLevel ℓ).map fun b ↦ b.numRows + b.numCols).sum) (m + n)
          (List.range res.numLevels) fun ℓ _ ↦ by
            rw [list_map_add_nat]
            exact Nat.add_le_add (subdivideBlocks_asyAtLevel_sum_numRows_le ω r z minSize hm hn ℓ)
              (subdivideBlocks_asyAtLevel_sum_numCols_le ω r z minSize hm hn ℓ)
        rw [List.length_range] at h1
        exact h1.trans (Nat.mul_le_mul_right (m + n) hD)
      have hcast : ∀ L : List (IndexBlock m n),
          (L.map fun b ↦ (b.numRows : ℝ) + b.numCols).sum =
            (((L.map fun b ↦ b.numRows + b.numCols).sum : ℕ) : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [hcast]
      exact_mod_cast hnat
    have hholder := subdivideBlocks_asy_spaceFreq_holder_posLog ω r z minSize hm hn hω hr
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hlin : 8 * (M : ℝ) * (res.asyBlocks.map fun b ↦ (b.numRows : ℝ) + b.numCols).sum ≤
        8 * (M : ℝ) * ((D : ℝ) * ((m : ℝ) + n)) :=
      mul_le_mul_of_nonneg_left hdim_sum (by positivity)
    have hsf : 90 * (M : ℝ) * (res.asyBlocks.map fun b ↦
        spaceFreqProduct ω r b * posLog (spaceFreqProduct ω r b)).sum ≤
        90 * (M : ℝ) * (p * posLog p) :=
      mul_le_mul_of_nonneg_left hholder (by positivity)
    linarith
  have hdirect : nufhtDirectOps res ≤ minSize * (m + n) := by
    rw [nufhtDirectOps_def]
    have h1 := list_sum_map_le_const_nat IndexBlock.area minSize res.directBlocks
      (subdivideBlocks_direct_area_le ω r z minSize hm hn)
    have hlen := subdivideBlocks_directBlocks_length_le_add ω r z minSize hm hn
    exact h1.trans (Nat.mul_le_mul_right minSize hlen |>.trans_eq (Nat.mul_comm _ _))
  rw [nufhtTotalOps_def]
  dsimp only [M, L, res] at hsubdiv hlocal hasy hdirect ⊢
  have hsubdiv_r : (nufhtSubdivOps res : ℝ) ≤ (D : ℝ) * ((m : ℝ) + n) := by exact_mod_cast hsubdiv
  have hlocal_r : (nufhtLocalOps L res : ℝ) ≤
      ((L : ℝ) + 1) * (D : ℝ) * ((m : ℝ) + n) := by exact_mod_cast hlocal
  have hdirect_r : (nufhtDirectOps res : ℝ) ≤ (minSize : ℝ) * ((m : ℝ) + n) := by
    exact_mod_cast hdirect
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hLM_ge1 : (1 : ℝ) ≤ (L : ℝ) + M := by
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hmn_nn : (0 : ℝ) ≤ (m : ℝ) + n := by positivity
  have hDM_le : (D : ℝ) * ((m : ℝ) + n) ≤ ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) := by
    calc (D : ℝ) * ((m : ℝ) + n) = 1 * ((m : ℝ) + n) * (D : ℝ) := by ring
      _ ≤ ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLM_ge1 hmn_nn) (by positivity)
  have hL1_le : ((L : ℝ) + 1) * (D : ℝ) * ((m : ℝ) + n) ≤
      ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) := by
    have hle : (L : ℝ) + 1 ≤ (L : ℝ) + M := by linarith
    calc ((L : ℝ) + 1) * (D : ℝ) * ((m : ℝ) + n) = ((L : ℝ) + 1) * (((m : ℝ) + n) * (D : ℝ)) :=
          by ring
      _ ≤ ((L : ℝ) + M) * (((m : ℝ) + n) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) := by ring
  have hM_le : (M : ℝ) * ((m : ℝ) + n) * (D : ℝ) ≤
      ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) := by
    have hle : (M : ℝ) ≤ (L : ℝ) + M := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hmn_nn) (by positivity)
  have hdir_le : (minSize : ℝ) * ((m : ℝ) + n) ≤
      (minSize : ℝ) * (((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ)) := by
    have h1 : (m : ℝ) + n ≤ ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) := by
      calc (m : ℝ) + n = 1 * ((m : ℝ) + n) * 1 := by ring
        _ ≤ ((L : ℝ) + M) * ((m : ℝ) + n) * (D : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hLM_ge1 hmn_nn) hD_ge1 zero_le_one
              (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hp_nn : 0 ≤ (M : ℝ) * p * posLog p :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (totalSpaceFreq_nonneg hω hr hm hn))
      (posLog_nonneg p)
  have hms_nn : (0 : ℝ) ≤ (minSize : ℝ) := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left hp_nn hms_nn]

/-- **Theorem 1 (`thm:complexity`)**: For any direct threshold `minSize`, there exists a uniform
constant `C > 0` such that for all orders `ν : ℤ`, tolerances `0 < ε ≤ 1`, sizes `m, n ≥ 2`,
and strictly increasing nonnegative nodes `ω : Fin m → ℝ`, `r : Fin n → ℝ`,
`nufhtTotalOps ≤ C * ((L + M)(m + n) log min(m, n) + M p posLog p)`. -/
theorem thm_complexity (minSize : ℕ) :
    ∃ C > 0, ∀ (ν : ℤ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ω : Fin m → ℝ) (r : Fin n → ℝ),
        StrictMono ω → StrictMono r → (∀ j, 0 ≤ ω j) → (∀ k, 0 ≤ r k) →
        let L := nufhtWimpTerms ν ε
        let M := nufhtAsyTerms ν ε
        let p := totalSpaceFreq ω r (by omega) (by omega)
        nufhtTotalOps ν ε minSize (by omega) (by omega) ω r ≤
          C * (((L : ℝ) + M) * ((m : ℝ) + n) * Real.log (min m n : ℝ) +
            (M : ℝ) * p * posLog p) := by
  refine ⟨5 * (90 + (minSize : ℝ)), by positivity, fun ν ε hε0 hε1 m n hm hn ω r hω hr _ _ ↦ ?_⟩
  intro L M p
  have hmain := nufhtTotalOps_le ν hε0 hε1 minSize (by omega) (by omega) hω.monotone hr.monotone
  have hlog_bd : ((Nat.clog 2 (min m n) + 1 : ℕ) : ℝ) ≤ 5 * Real.log (min m n : ℝ) := by
    have hmin2 : 2 ≤ min m n := le_min hm hn
    simpa [Nat.cast_min] using clog_two_add_one_le_five_mul_log hmin2
  have hcoef_nn : 0 ≤ ((L : ℝ) + M) * ((m : ℝ) + n) := by positivity
  have hterm1 : ((L : ℝ) + M) * ((m : ℝ) + n) * ((Nat.clog 2 (min m n) + 1 : ℕ) : ℝ) ≤
      5 * (((L : ℝ) + M) * ((m : ℝ) + n) * Real.log (min m n : ℝ)) := by
    calc ((L : ℝ) + M) * ((m : ℝ) + n) * ((Nat.clog 2 (min m n) + 1 : ℕ) : ℝ)
        ≤ ((L : ℝ) + M) * ((m : ℝ) + n) * (5 * Real.log (min m n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd hcoef_nn
      _ = 5 * (((L : ℝ) + M) * ((m : ℝ) + n) * Real.log (min m n : ℝ)) := by ring
  have hp_nn : 0 ≤ (M : ℝ) * p * posLog p :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (totalSpaceFreq_nonneg hω.monotone hr.monotone (by omega) (by omega))) (posLog_nonneg p)
  have hcomb : (((L : ℝ) + M) * ((m : ℝ) + n) * ((Nat.clog 2 (min m n) + 1 : ℕ) : ℝ) +
      (M : ℝ) * p * posLog p) ≤
      5 * (((L : ℝ) + M) * ((m : ℝ) + n) * Real.log (min m n : ℝ) + (M : ℝ) * p * posLog p) := by
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_left hcomb (by positivity) |>.trans_eq (by ring))

/-- Specialization of `thm_complexity` when `1 ≤ totalSpaceFreq ω r`, matching the exact
logarithm formula `O((L + M)(m + n) log min(m, n) + M p log p)`. -/
theorem thm_complexity_of_one_le_spaceFreq (minSize : ℕ) :
    ∃ C > 0, ∀ (ν : ℤ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (ω : Fin m → ℝ) (r : Fin n → ℝ),
        StrictMono ω → StrictMono r → (∀ j, 0 ≤ ω j) → (∀ k, 0 ≤ r k) →
        let p := totalSpaceFreq ω r (by omega) (by omega)
        1 ≤ p →
        let L := nufhtWimpTerms ν ε
        let M := nufhtAsyTerms ν ε
        nufhtTotalOps ν ε minSize (by omega) (by omega) ω r ≤
          C * (((L : ℝ) + M) * ((m : ℝ) + n) * Real.log (min m n : ℝ) +
            (M : ℝ) * p * Real.log p) := by
  obtain ⟨C, hC, hthm⟩ := thm_complexity minSize
  refine ⟨C, hC, fun ν ε hε0 hε1 m n hm hn ω r hω hr hω₀ hr₀ ↦ ?_⟩
  intro p hp L M
  have h := hthm ν hε0 hε1 hm hn ω r hω hr hω₀ hr₀
  have hpl : posLog p = Real.log p := by
    rw [posLog_def, max_eq_right (Real.log_nonneg hp)]
  dsimp only [p, L, M] at hpl ⊢
  dsimp only at h
  simpa only [hpl] using h

/-- **Corollary 1 (`cor:complexity`)**: For fixed `ν : ℤ`, `0 < ε ≤ 1`, `minSize`, and positive
linear space-frequency growth `p ≤ K_p * n` (`0 < K_p`), Algorithm `NUFHT` achieves `O(n log n)`
total complexity. -/
theorem cor_complexity (ν : ℤ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (minSize : ℕ)
    {Kp : ℝ} (hKp : 0 < Kp) :
    ∃ C > 0, ∀ {n : ℕ} (hn : 2 ≤ n) (ω r : Fin n → ℝ),
      StrictMono ω → StrictMono r → (∀ j, 0 ≤ ω j) → (∀ k, 0 ≤ r k) →
      totalSpaceFreq ω r (by omega) (by omega) ≤ Kp * (n : ℝ) →
      nufhtTotalOps ν ε minSize (by omega) (by omega) ω r ≤
        C * ((n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hthm⟩ := thm_complexity minSize
  let L := nufhtWimpTerms ν ε
  let M := nufhtAsyTerms ν ε
  let K1 : ℝ := max 1 Kp
  have hK1 : 1 ≤ K1 := le_max_left 1 Kp
  have hK1_nn : 0 ≤ Real.log K1 := Real.log_nonneg hK1
  let B : ℝ := Real.log K1 / Real.log 2 + 1
  have hB_pos : 0 < B := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C₀ * (2 * ((L : ℝ) + M) + (M : ℝ) * Kp * B) + 1, by positivity,
    fun {n} hn ω r hω hr hω₀ hr₀ hp_le ↦ ?_⟩
  have hmain := hthm ν hε0 hε1 hn hn ω r hω hr hω₀ hr₀
  dsimp only at hmain
  set p := totalSpaceFreq ω r (by omega) (by omega)
  have hp_nn : 0 ≤ p := totalSpaceFreq_nonneg hω.monotone hr.monotone (by omega) (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  have hp_le_K1n : p ≤ K1 * (n : ℝ) := hp_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Kp)
    hn_pos.le)
  have hposLog_le : posLog p ≤ B * Real.log (n : ℝ) := by
    rw [posLog_eq_log_max_one hp_nn]
    have hmax_le : max 1 p ≤ K1 * (n : ℝ) := max_le (by nlinarith) hp_le_K1n
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < max 1 p) hmax_le
    rw [Real.log_mul (by linarith) hn_pos.ne'] at hlog_le
    have hdiv : Real.log K1 ≤ (Real.log K1 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
      calc Real.log K1 = Real.log K1 * 1 := by ring
        _ ≤ Real.log K1 * (Real.log (n : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 hK1_nn
        _ = (Real.log K1 / Real.log 2) * Real.log (n : ℝ) := by ring
    dsimp only [B]
    linarith
  have hp_term : (M : ℝ) * p * posLog p ≤
      ((M : ℝ) * Kp * B) * ((n : ℝ) * Real.log (n : ℝ)) := by
    have hpl_nn : 0 ≤ posLog p := posLog_nonneg p
    calc (M : ℝ) * p * posLog p ≤ (M : ℝ) * (Kp * (n : ℝ)) * (B * Real.log (n : ℝ)) := by
          gcongr
      _ = ((M : ℝ) * Kp * B) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have hmin_eq : Real.log (min (n : ℕ) n : ℝ) = Real.log (n : ℝ) := by simp
  have hlin_term : ((L : ℝ) + M) * ((n : ℝ) + n) * Real.log (min (n : ℕ) n : ℝ) =
      2 * ((L : ℝ) + M) * ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [hmin_eq]; ring
  have hcomb : ((L : ℝ) + M) * ((n : ℝ) + n) * Real.log (min (n : ℕ) n : ℝ) +
      (M : ℝ) * p * posLog p ≤
      (2 * ((L : ℝ) + M) + (M : ℝ) * Kp * B) * ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [hlin_term]
    linarith
  have hfinal := hmain.trans (mul_le_mul_of_nonneg_left hcomb hC₀.le)
  have hnn_nlog : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hn_pos.le hlogn_pos.le
  nlinarith

/-- Non-vacuity witness for `cor_complexity`: for every `Kp > 0` and `n ≥ 2`, there exist strictly
increasing nonnegative sequences `ω, r : Fin n → ℝ` with `totalSpaceFreq ω r ≤ Kp * n`. -/
theorem cor_complexity_nonvacuous {Kp : ℝ} (hKp : 0 < Kp) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω r : Fin n → ℝ, StrictMono ω ∧ StrictMono r ∧ (∀ j, 0 ≤ ω j) ∧ (∀ k, 0 ≤ r k) ∧
      totalSpaceFreq ω r (by omega) (by omega) ≤ Kp * (n : ℝ) := by
  let ω : Fin n → ℝ := fun j ↦ (j : ℝ)
  let r : Fin n → ℝ := fun k ↦ (Kp / (n : ℝ)) * (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hω : StrictMono ω := fun a b hab ↦ by dsimp only [ω]; exact_mod_cast hab
  have hr : StrictMono r := fun a b hab ↦ by
    dsimp only [r]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) (div_pos hKp hn_pos)
  refine ⟨ω, r, hω, hr, fun j ↦ Nat.cast_nonneg j.1,
    fun k ↦ mul_nonneg (div_nonneg hKp.le hn_pos.le) (Nat.cast_nonneg k.1), ?_⟩
  rw [totalSpaceFreq_eq]
  simp only [ω, r, Nat.cast_zero, sub_zero, mul_zero]
  have hm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ((n - 1 : ℕ) : ℝ) * (Kp / (n : ℝ) * ((n - 1 : ℕ) : ℝ))
      ≤ (n : ℝ) * (Kp / (n : ℝ) * (n : ℝ)) := by gcongr
    _ = Kp * (n : ℝ) := by field_simp [hn_pos.ne']

end

end Papers.arxiv_2411_09583
