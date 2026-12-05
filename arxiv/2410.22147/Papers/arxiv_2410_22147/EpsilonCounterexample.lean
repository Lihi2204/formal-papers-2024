module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Timm Oertel, Dieter
   Weninger, "Exact Decomposition Branching exploiting Lattice Structures", arXiv:2410.22147,
   https://arxiv.org/abs/2410.22147. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22147.DecompositionBranching

/-!
# $\varepsilon$-Reformulation Drawbacks and $3$-Regular Resolution (`arXiv:2410.22147v1`, §§4.1–4.2)

This module formalizes the two-block, one-linking-row mixed-integer linear optimization example
`(eq:example:epsilon)`, Figure 2 (`fig:example:epsilon`), Remark 4.1 (`remark:DB:epsilon`), and its
one-step exact resolution via $3$-regularity in Halbig, Oertel, and Weninger (`arXiv:2410.22147v1`,
Sections 4.1 and 4.2):

- **Two-block MIP instance `(eq:example:epsilon)`**: `epsExampleMIP : DecomposedMIP 2 ...` with
  Block 1 (`3 x₁ + y₁ ≥ 2`, `-3 x₁ - 2 y₁ ≥ -3`, `-x₁ + 3 y₁ ≥ 0`), Block 2 (`x₂ ≥ 0`,
  `-3 x₂ + y₂ ≥ -2`, `y₂ ≥ 0`, `-y₂ ≥ -1`), linking constraint `x₁ + x₂ ≥ 1`, and objective
  `y₁ + y₂`, together with Figure 2 block polyhedron vertices (`fig2_block1_vertices`,
  `fig2_block2_vertices`).
- **Complete MIP solution characterization**: every MIP-feasible solution has `x₁ = 1/3` and
  `y₁ = 1`; the unique MIP optimal solution is `(x₁*, x₂*, y₁*, y₂*) = (1/3, 2/3, 1, 0)` with
  optimal objective `1`, while `y₂ = 1` yields suboptimal feasible solutions `(1/3, x₂, 1, 1)` for
  `x₂ ∈ [2/3, 1]` of objective `2`.
- **Root LP relaxation & infeasible Block 1 subproblem**: `(3/5, 2/5, 1/5, 0)` is an optimal
  solution of the root LP relaxation with value `1/5`, and Block 1's branching subproblem at
  `x₁^{LP} = 3/5` is infeasible (`subproblemFeasibleSet = ∅`).
- **$\varepsilon$-reformulation iteration trajectory & Remark 4.1 (`remark:DB:epsilon`)**: after
  `t` iterations adding `x₁ ≤ 3/5 - t ε` (while `1/3 ≤ 3/5 - t ε`), the child LP optimum
  `(3/5 - t ε, 2/5 + t ε, 1/5 + 3 t ε, 0)` stays non-integral in `y₁` whenever `3/5 - t ε > 1/3`
  (requiring at least `⌈4 / (15 ε)⌉` iterations — Remark 4.1(i)); moreover, when
  `4 / (15 ε) ∉ ℤ`, iteration `t = ⌊4 / (15 ε)⌋ + 1` enforces `x₁ < 1/3`, cutting off every
  MIP-feasible solution on Block 1, while cutting `x₂ > 2/3` on Block 2 cuts off the unique
  optimal solution `(1/3, 2/3, 1, 0)` while leaving suboptimal `y₂ = 1` solutions — Remark 4.1(ii).
- **Minimal $3$-regularity & one-iteration exact termination**: the `8 × 2` continuous constraint
  matrix `A` of `(eq:example:epsilon)` is minimal `3`-regular, rounding `x₁ < 3/5` at `Δ = 3` gives
  `x₁ ≤ (⌈3 · (3/5)⌉ - 1) / 3 = 1/3`, and the single child node LP has unique optimal solution
  `(1/3, 2/3, 1, 0)` which is integer-feasible and MIP-optimal after 1 iteration.

## Main declarations

- `Papers.arxiv_2410_22147.epsExampleMIP`, `Papers.arxiv_2410_22147.epsExamplePoint`:
  `(eq:example:epsilon)` as a `DecomposedMIP 2 ...` and coordinate helper.
- `Papers.arxiv_2410_22147.mem_epsExampleMIP_feasibleSet_iff`,
  `Papers.arxiv_2410_22147.epsExampleMIP_isOptimal_iff`: exact description of MIP-feasible
  and MIP-optimal solutions, proving uniqueness of `(1/3, 2/3, 1, 0)`.
- `Papers.arxiv_2410_22147.epsExampleMIP_root_lp_opt`,
  `Papers.arxiv_2410_22147.epsExampleMIP_root_subproblem0_empty`: root LP optimum
  `(3/5, 2/5, 1/5, 0)` and infeasibility of Block 1's subproblem.
- `Papers.arxiv_2410_22147.epsExampleMIP_iter_lp_opt`,
  `Papers.arxiv_2410_22147.epsExampleMIP_remark_many_iterations`,
  `Papers.arxiv_2410_22147.epsExampleMIP_remark_block1_infeasible_cutoff`,
  `Papers.arxiv_2410_22147.epsExampleMIP_remark_block2_suboptimal_cutoff`: `t`-step
  `ε`-reformulation trajectory and Remark 4.1(i)–(ii).
- `Papers.arxiv_2410_22147.isMinimalDeltaRegular_epsExampleMIP`,
  `Papers.arxiv_2410_22147.epsExampleMIP_delta3_rounded_cut_rhs`,
  `Papers.arxiv_2410_22147.epsExampleMIP_delta3_child_lp_unique_opt`: minimal `3`-regularity and
  exact 1-iteration termination.

## Source correspondence

Formalizes `section_decbranching.tex` (lines 114–282 and 373–383,
`arXiv:2410.22147v1`):

- `\label{eq:example:epsilon}`, `\label{fig:example:epsilon}` (`section_decbranching.tex:116-252`):
  `epsExampleMIP`, `fig2_block1_vertices`, `fig2_block2_vertices`,
  `mem_epsExampleMIP_lpRelaxation_iff`, `mem_epsExampleMIP_feasibleSet_iff`,
  `epsExampleMIP_isOptimal_iff`.
- Initial DB root iteration (`section_decbranching.tex:254-262`):
  `epsExampleMIP_root_lp_opt`, `epsExampleMIP_root_subproblem0_empty`,
  `epsExampleMIP_iter_lp_opt`.
- `\label{remark:DB:epsilon}` (`section_decbranching.tex:263-281`):
  `epsExampleMIP_remark_many_iterations`,
  `epsExampleMIP_remark_block1_infeasible_cutoff`,
  `epsExampleMIP_remark_block2_suboptimal_cutoff`.
- $3$-regular exact resolution (`section_decbranching.tex:373-383`):
  `isMinimalDeltaRegular_epsExampleMIP`, `epsExampleMIP_delta3_rounded_cut_rhs`,
  `epsExampleMIP_delta3_child_lp_unique_opt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_22147

open Matrix

/-! ### Definition of the 2-block MIP instance `(eq:example:epsilon)` -/

/-- The 2-block, 1-linking-row mixed-integer linear problem `(eq:example:epsilon)`
(`section_decbranching.tex:116-173`) with `m 0 = Fin 3` (Block 1) and `m 1 = Fin 4` (Block 2). -/
def epsExampleMIP :
    DecomposedMIP 2 (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)
      (fun q ↦ Fin (if q.val = 0 then 3 else 4)) (Fin 1) where
  c _ _ := 0
  d _ _ := 1
  A q := Matrix.of fun i _ ↦ match q.val, i.val with
    | 0, 0 => 3 | 0, 1 => -3 | 0, _ => -1
    | _, 0 => 1 | _, 1 => -3 | _, _ => 0
  B q := Matrix.of fun i _ ↦ match q.val, i.val with
    | 0, 0 => 1 | 0, 1 => -2 | 0, _ => 3
    | _, 0 => 0 | _, 1 => 1 | _, 2 => 1 | _, _ => -1
  g q i := match q.val, i.val with
    | 0, 0 => 2 | 0, 1 => -3 | 0, _ => 0
    | _, 0 => 0 | _, 1 => -2 | _, 2 => 0 | _, _ => -1
  A_row _ := Matrix.of fun _ _ ↦ 1
  B_row _ := Matrix.of fun _ _ ↦ 0
  g_row _ := 1

/-- Assemble scalar coordinates `(x₁, x₂, y₁, y₂)` into a candidate solution pair of
`epsExampleMIP`. -/
def epsExamplePoint (x₁ x₂ y₁ y₂ : ℝ) :
    (∀ _ : Fin 2, Fin 1 → ℝ) × (∀ _ : Fin 2, Fin 1 → ℝ) :=
  (fun q _ ↦ match q with | 0 => x₁ | 1 => x₂,
   fun q _ ↦ match q with | 0 => y₁ | 1 => y₂)

lemma epsExamplePoint_def (x₁ x₂ y₁ y₂ : ℝ) :
    epsExamplePoint x₁ x₂ y₁ y₂ =
      (fun q _ ↦ match q with | 0 => x₁ | 1 => x₂,
       fun q _ ↦ match q with | 0 => y₁ | 1 => y₂) := by
  rfl

@[simp]
lemma epsExamplePoint_fst_zero (x₁ x₂ y₁ y₂ : ℝ) :
    (epsExamplePoint x₁ x₂ y₁ y₂).1 0 0 = x₁ := by
  rfl

@[simp]
lemma epsExamplePoint_fst_one (x₁ x₂ y₁ y₂ : ℝ) :
    (epsExamplePoint x₁ x₂ y₁ y₂).1 1 0 = x₂ := by
  rfl

@[simp]
lemma epsExamplePoint_snd_zero (x₁ x₂ y₁ y₂ : ℝ) :
    (epsExamplePoint x₁ x₂ y₁ y₂).2 0 0 = y₁ := by
  rfl

@[simp]
lemma epsExamplePoint_snd_one (x₁ x₂ y₁ y₂ : ℝ) :
    (epsExamplePoint x₁ x₂ y₁ y₂).2 1 0 = y₂ := by
  rfl

private lemma epsExample_pair_eq (uv : (∀ _ : Fin 2, Fin 1 → ℝ) × (∀ _ : Fin 2, Fin 1 → ℝ)) :
    uv = epsExamplePoint (uv.1 0 0) (uv.1 1 0) (uv.2 0 0) (uv.2 1 0) := by
  ext q j
  · fin_cases q <;> fin_cases j <;> rfl
  · fin_cases q <;> fin_cases j <;> rfl

/-- Objective value of `epsExampleMIP` at `(x₁, x₂, y₁, y₂)` equals `y₁ + y₂`. -/
@[simp]
theorem epsExampleMIP_objective_eq (x₁ x₂ y₁ y₂ : ℝ) :
    epsExampleMIP.objective (epsExamplePoint x₁ x₂ y₁ y₂).1
      (epsExamplePoint x₁ x₂ y₁ y₂).2 = y₁ + y₂ := by
  rw [DecomposedMIP.objective_def, Fin.sum_univ_two]
  simp [epsExampleMIP, epsExamplePoint, dotProduct]

/-- Evaluation of Block 0's linking-row linear form on `epsExampleMIP`. -/
lemma epsExampleMIP_blockRowVal_zero (xq yq : Fin 1 → ℝ) (j : Fin 1) :
    epsExampleMIP.blockRowVal 0 xq yq j = xq 0 := by
  fin_cases j
  simp [epsExampleMIP, mulVec, dotProduct]

/-- Evaluation of Block 1's linking-row linear form on `epsExampleMIP`. -/
lemma epsExampleMIP_blockRowVal_one (xq yq : Fin 1 → ℝ) (j : Fin 1) :
    epsExampleMIP.blockRowVal 1 xq yq j = xq 0 := by
  fin_cases j
  simp [epsExampleMIP, mulVec, dotProduct]

/-- Explicit linear inequality characterization of Block 0's branching subproblem feasible set
in `epsExampleMIP`. -/
lemma mem_epsExampleMIP_subproblemFeasibleSet_zero_iff {xLPq yLPq uv : Fin 1 → ℝ}
    {yq : Fin 1 → ℝ} :
    (uv, yq) ∈ epsExampleMIP.subproblemFeasibleSet 0 xLPq yLPq ↔
      (2 ≤ 3 * uv 0 + yq 0 ∧ -3 ≤ -3 * uv 0 - 2 * yq 0 ∧ 0 ≤ -uv 0 + 3 * yq 0) ∧
      xLPq 0 ≤ uv 0 ∧ 0 ≤ uv 0 ∧ 0 ≤ yq 0 ∧ yq ∈ intPoints (Fin 1) := by
  rw [DecomposedMIP.mem_subproblemFeasibleSet_iff]
  constructor
  · rintro ⟨hblk, hrow, hx0, hy0, hint⟩
    have hb0 := hblk 0
    have hb1 := hblk 1
    have hb2 := hblk 2
    have hr0 := hrow 0
    simp only [epsExampleMIP, mulVec, dotProduct,
      Fin.sum_univ_one, map_apply, of_apply] at hb0 hb1 hb2
    norm_num at hb0 hb1 hb2
    rw [epsExampleMIP_blockRowVal_zero, epsExampleMIP_blockRowVal_zero] at hr0
    exact ⟨⟨by linarith, by linarith, by linarith⟩, hr0, hx0 0, hy0 0, hint⟩
  · rintro ⟨⟨h0, h1, h2⟩, hr, hx, hy, hint⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ by fin_cases j; exact hx,
      fun j ↦ by fin_cases j; exact hy, hint⟩
    · fin_cases i <;>
        (simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
         norm_num
         linarith)
    · fin_cases j
      rw [epsExampleMIP_blockRowVal_zero, epsExampleMIP_blockRowVal_zero]
      exact hr

/-- Explicit linear inequality characterization of Block 1's branching subproblem feasible set
in `epsExampleMIP`. -/
lemma mem_epsExampleMIP_subproblemFeasibleSet_one_iff {xLPq yLPq uv : Fin 1 → ℝ}
    {yq : Fin 1 → ℝ} :
    (uv, yq) ∈ epsExampleMIP.subproblemFeasibleSet 1 xLPq yLPq ↔
      (-2 ≤ -3 * uv 0 + yq 0 ∧ yq 0 ≤ 1) ∧
      xLPq 0 ≤ uv 0 ∧ 0 ≤ uv 0 ∧ 0 ≤ yq 0 ∧ yq ∈ intPoints (Fin 1) := by
  rw [DecomposedMIP.mem_subproblemFeasibleSet_iff]
  constructor
  · rintro ⟨hblk, hrow, hx0, hy0, hint⟩
    have hb1 := hblk 1
    have hb3 := hblk 3
    have hr0 := hrow 0
    simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
      at hb1 hb3
    norm_num at hb1 hb3
    rw [epsExampleMIP_blockRowVal_one, epsExampleMIP_blockRowVal_one] at hr0
    exact ⟨⟨by linarith, by linarith⟩, hr0, hx0 0, hy0 0, hint⟩
  · rintro ⟨⟨h1, h3⟩, hr, hx, hy, hint⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ by fin_cases j; exact hx,
      fun j ↦ by fin_cases j; exact hy, hint⟩
    · fin_cases i
      · simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
        norm_num
        exact hx
      · simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
        norm_num
        linarith
      · simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
        norm_num
        exact hy
      · simp only [epsExampleMIP, mulVec, dotProduct, Fin.sum_univ_one, map_apply, of_apply]
        norm_num
        linarith
    · fin_cases j
      rw [epsExampleMIP_blockRowVal_one, epsExampleMIP_blockRowVal_one]
      exact hr

/-- Explicit linear inequality characterization of `epsExampleMIP.lpRelaxation`
(`section_decbranching.tex:119-171`). -/
theorem mem_epsExampleMIP_lpRelaxation_iff {x₁ x₂ y₁ y₂ : ℝ} :
    epsExamplePoint x₁ x₂ y₁ y₂ ∈ epsExampleMIP.lpRelaxation ↔
      2 ≤ 3 * x₁ + y₁ ∧
      -3 ≤ -3 * x₁ - 2 * y₁ ∧
      0 ≤ -x₁ + 3 * y₁ ∧
      -2 ≤ -3 * x₂ + y₂ ∧
      y₂ ≤ 1 ∧
      1 ≤ x₁ + x₂ ∧
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ := by
  rw [DecomposedMIP.mem_lpRelaxation_iff]
  constructor
  · rintro ⟨hblk, hrow, hx0, hy0⟩
    have hb00 := hblk 0 0
    have hb01 := hblk 0 1
    have hb02 := hblk 0 2
    have hb11 := hblk 1 1
    have hb13 := hblk 1 3
    have hr0 := hrow 0
    have hx00 := hx0 0 0
    have hx10 := hx0 1 0
    have hy00 := hy0 0 0
    have hy10 := hy0 1 0
    simp only [epsExampleMIP, epsExamplePoint, mulVec, dotProduct, Fin.sum_univ_one,
      map_apply, of_apply, Fin.sum_univ_two]
      at hb00 hb01 hb02 hb11 hb13 hr0 hx00 hx10 hy00 hy10
    norm_num at hb00 hb01 hb02 hb11 hb13 hr0
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      hx00, hx10, hy00, hy10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hx1, hx2, hy1, hy2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q
      fin_cases q
      · intro i
        fin_cases i <;>
          simp [epsExampleMIP, epsExamplePoint, mulVec, dotProduct] <;>
          linarith
      · intro i
        fin_cases i <;>
          simp [epsExampleMIP, epsExamplePoint, mulVec, dotProduct] <;>
          linarith
    · intro j
      fin_cases j
      simp [epsExampleMIP, epsExamplePoint, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · intro q j
      fin_cases q <;> fin_cases j <;> simp [epsExamplePoint, hx1, hx2]
    · intro q j
      fin_cases q <;> fin_cases j <;> simp [epsExamplePoint, hy1, hy2]

/-! ### Figure 2 (`fig:example:epsilon`): Block 1 & Block 2 polyhedron vertices -/

/-- Block 1 LP polyhedron from Figure 2(a) (`section_decbranching.tex:210-212`): the three
plotted vertices `(1/3, 1)`, `(9/11, 3/11)`, and `(3/5, 1/5)` satisfy all Block 1 constraints. -/
theorem fig2_block1_vertices :
    let P₁ : Set (ℝ × ℝ) :=
      {p | 2 ≤ 3 * p.1 + p.2 ∧ -3 ≤ -3 * p.1 - 2 * p.2 ∧ 0 ≤ -p.1 + 3 * p.2 ∧
        0 ≤ p.1 ∧ 0 ≤ p.2}
    ((1 / 3 : ℝ), (1 : ℝ)) ∈ P₁ ∧
    ((9 / 11 : ℝ), (3 / 11 : ℝ)) ∈ P₁ ∧
    ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ P₁ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Block 2 LP polyhedron from Figure 2(b) (`section_decbranching.tex:236-238`): the four
plotted vertices `(0, 1)`, `(1, 1)`, `(2/3, 0)`, and `(0, 0)` satisfy all Block 2 constraints. -/
theorem fig2_block2_vertices :
    let P₂ : Set (ℝ × ℝ) :=
      {p | 0 ≤ p.1 ∧ -2 ≤ -3 * p.1 + p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
    ((0 : ℝ), (1 : ℝ)) ∈ P₂ ∧
    ((1 : ℝ), (1 : ℝ)) ∈ P₂ ∧
    ((2 / 3 : ℝ), (0 : ℝ)) ∈ P₂ ∧
    ((0 : ℝ), (0 : ℝ)) ∈ P₂ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Complete MIP feasible set and unique optimal solution `(1/3, 2/3, 1, 0)` -/

/-- Any Block 1 integer-feasible pair `(x₁, y₁)` satisfies `x₁ = 1/3` and `y₁ = 1` uniquely
(`section_decbranching.tex:215, 268`). -/
theorem epsExample_block1_int_unique {x₁ y₁ : ℝ}
    (h1 : 2 ≤ 3 * x₁ + y₁) (h2 : -3 ≤ -3 * x₁ - 2 * y₁) (h3 : 0 ≤ -x₁ + 3 * y₁)
    (_hx1 : 0 ≤ x₁) (hy1 : 0 ≤ y₁) (hint : ∃ z₁ : ℤ, (z₁ : ℝ) = y₁) :
    x₁ = 1 / 3 ∧ y₁ = 1 := by
  obtain ⟨z₁, rfl⟩ := hint
  have hz1_nonneg : 0 ≤ z₁ := Int.cast_nonneg_iff.mp hy1
  have hz1_le_one : z₁ ≤ 1 := by
    have h2' : 2 * (z₁ : ℝ) ≤ 3 := by linarith
    have h2_int : 2 * z₁ ≤ 3 := by exact_mod_cast h2'
    omega
  have hz1_eq : z₁ = 1 := by
    have hcases : z₁ = 0 ∨ z₁ = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at h1 h3
      linarith
    · rfl
  subst hz1_eq
  norm_num at h1 h2 ⊢
  linarith

/-- Complete characterization of `epsExampleMIP.feasibleSet` (`section_decbranching.tex:264-270`):
every MIP-feasible point has `x₁ = 1/3`, `y₁ = 1`, and either `(x₂ = 2/3, y₂ = 0)` (objective `1`)
or `(x₂ ∈ [2/3, 1], y₂ = 1)` (objective `2`). -/
theorem mem_epsExampleMIP_feasibleSet_iff {x₁ x₂ y₁ y₂ : ℝ} :
    epsExamplePoint x₁ x₂ y₁ y₂ ∈ epsExampleMIP.feasibleSet ↔
      x₁ = 1 / 3 ∧ y₁ = 1 ∧
      ((x₂ = 2 / 3 ∧ y₂ = 0) ∨ (2 / 3 ≤ x₂ ∧ x₂ ≤ 1 ∧ y₂ = 1)) := by
  rw [DecomposedMIP.mem_feasibleSet_iff, mem_epsExampleMIP_lpRelaxation_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, hx1, _, hy1, hy2⟩, hint⟩
    obtain ⟨z₁, hz₁⟩ := mem_intPoints_iff.mp (hint 0) 0
    obtain ⟨z₂, hz₂⟩ := mem_intPoints_iff.mp (hint 1) 0
    simp only [epsExamplePoint_snd_zero, epsExamplePoint_snd_one] at hz₁ hz₂
    obtain ⟨hx1_eq, hy1_eq⟩ := epsExample_block1_int_unique h1 h2 h3 hx1 hy1 ⟨z₁, hz₁⟩
    subst hx1_eq hy1_eq
    subst hz₂
    have hz2_nonneg : 0 ≤ z₂ := Int.cast_nonneg_iff.mp hy2
    have hz2_le_one : z₂ ≤ 1 := by exact_mod_cast h5
    have hz2_cases : z₂ = 0 ∨ z₂ = 1 := by omega
    refine ⟨rfl, rfl, ?_⟩
    rcases hz2_cases with rfl | rfl
    · left
      norm_num at h4 h6 ⊢
      linarith
    · right
      norm_num at h4 h6 ⊢
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨hx2_ge, hx2_le, rfl⟩⟩
    · refine ⟨by norm_num, fun q ↦ mem_intPoints_iff.mpr fun j ↦ ?_⟩
      fin_cases q <;> fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by linarith, by norm_num, by linarith,
        by norm_num, by linarith, by norm_num, by norm_num⟩,
        fun q ↦ mem_intPoints_iff.mpr fun j ↦ ?_⟩
      fin_cases q <;> fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩

/-- **Unique MIP optimal solution of `(eq:example:epsilon)` (`section_decbranching.tex:264-270`)**:
`(x₁, x₂, y₁, y₂)` is MIP-optimal if and only if `(x₁, x₂, y₁, y₂) = (1/3, 2/3, 1, 0)` (with
optimal objective value `1`). -/
theorem epsExampleMIP_isOptimal_iff {x₁ x₂ y₁ y₂ : ℝ} :
    epsExampleMIP.IsOptimal (epsExamplePoint x₁ x₂ y₁ y₂) ↔
      x₁ = 1 / 3 ∧ x₂ = 2 / 3 ∧ y₁ = 1 ∧ y₂ = 0 := by
  rw [DecomposedMIP.isOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩⟩ :=
      mem_epsExampleMIP_feasibleSet_iff.mp hfeas
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exfalso
      have hcand : epsExamplePoint (1 / 3) (2 / 3) 1 0 ∈ epsExampleMIP.feasibleSet :=
        mem_epsExampleMIP_feasibleSet_iff.mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      have hle := hopt _ hcand
      simp only [epsExampleMIP_objective_eq] at hle
      norm_num at hle
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨mem_epsExampleMIP_feasibleSet_iff.mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, fun uv huv ↦ ?_⟩
    rw [epsExample_pair_eq uv] at huv ⊢
    obtain ⟨_, hy1, ⟨_, hy2⟩ | ⟨_, _, hy2⟩⟩ := mem_epsExampleMIP_feasibleSet_iff.mp huv <;>
      simp [hy1, hy2]

/-! ### Root LP relaxation & infeasibility of Block 1's subproblem -/

/-- **Root LP optimal solution (`section_decbranching.tex:255`)**:
`(3/5, 2/5, 1/5, 0) = (0.6, 0.4, 0.2, 0)` is an optimal solution of `epsExampleMIP.lpRelaxation`
with LP optimal value `1/5 = 0.2`, and every LP-optimal solution satisfies `x₁ = 3/5`,
`y₁ = 1/5`, `y₂ = 0`, and `x₂ ∈ [2/5, 2/3]`. -/
theorem epsExampleMIP_root_lp_opt :
    let xyLP := epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0
    xyLP ∈ epsExampleMIP.lpRelaxation ∧
    epsExampleMIP.objective xyLP.1 xyLP.2 = 1 / 5 ∧
    ∀ uv ∈ epsExampleMIP.lpRelaxation,
      1 / 5 ≤ epsExampleMIP.objective uv.1 uv.2 ∧
      (epsExampleMIP.objective uv.1 uv.2 ≤ 1 / 5 →
        uv.1 0 0 = 3 / 5 ∧ 2 / 5 ≤ uv.1 1 0 ∧ uv.1 1 0 ≤ 2 / 3 ∧
        uv.2 0 0 = 1 / 5 ∧ uv.2 1 0 = 0) := by
  dsimp only
  refine ⟨mem_epsExampleMIP_lpRelaxation_iff.mpr (by norm_num), by norm_num, fun uv huv ↦ ?_⟩
  have huv_eq := epsExample_pair_eq uv
  rw [huv_eq] at huv
  obtain ⟨h1, _, h3, h4, _, h6, _, _, _, hy2⟩ := mem_epsExampleMIP_lpRelaxation_iff.mp huv
  have hobj_uv : epsExampleMIP.objective uv.1 uv.2 = uv.2 0 0 + uv.2 1 0 := by
    conv_lhs => rw [huv_eq]
    exact epsExampleMIP_objective_eq _ _ _ _
  rw [hobj_uv]
  have hy1_lb : 1 / 5 ≤ uv.2 0 0 := by linarith
  refine ⟨by linarith, fun hobj ↦ ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Infeasibility of Block 1's branching subproblem at root**
(`section_decbranching.tex:256-257`): at `x₁^{LP} = 3/5`, `y₁^{LP} = 1/5`, Block 1's subproblem
`(eq:DB:subproblem)` (which imposes `x₁ ≥ 3/5` together with `y₁ ∈ ℤ`) has empty feasible set. -/
theorem epsExampleMIP_root_subproblem0_empty :
    epsExampleMIP.subproblemFeasibleSet 0
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).1 0)
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).2 0) = ∅ := by
  ext xyq
  rw [Set.mem_empty_iff_false, iff_false, DecomposedMIP.mem_subproblemFeasibleSet_iff]
  rintro ⟨hblk, hrow, hx0, hy0, hint⟩
  have hb0 := hblk 0
  have hb1 := hblk 1
  have hb2 := hblk 2
  have hr0 := hrow 0
  have hx00 := hx0 0
  have hy00 := hy0 0
  obtain ⟨z₁, hz₁⟩ := mem_intPoints_iff.mp hint 0
  simp only [epsExampleMIP, epsExamplePoint, DecomposedMIP.blockRowVal_apply, mulVec, dotProduct,
    Fin.sum_univ_one, map_apply, of_apply] at hb0 hb1 hb2 hr0
  norm_num at hb0 hb1 hb2 hr0
  obtain ⟨hx1_eq, _⟩ := epsExample_block1_int_unique
    (by linarith) (by linarith) (by linarith) hx00 hy00 ⟨z₁, hz₁⟩
  linarith

/-! ### `ε`-reformulation trajectory & Remark 4.1 (`remark:DB:epsilon`) -/

/-- **Iteration `t` LP optimum under `ε`-reformulation (`section_decbranching.tex:259-262`)**:
for any cut bound `u = 3/5 - t * ε` satisfying `1/3 ≤ u ≤ 3/5` (i.e., after `t` iterations of
adding `x₁ ≤ x₁^{LP} - ε` starting from `3/5`), `(3/5 - t * ε, 2/5 + t * ε, 1/5 + 3 * t * ε, 0)`
is an optimal solution of the child LP relaxation `{xy ∈ lpRelaxation | x₁ ≤ 3/5 - t * ε}` with
LP value `1/5 + 3 * t * ε`, and every optimal solution of that child LP satisfies
`x₁ = 3/5 - t * ε`, `y₁ = 1/5 + 3 * t * ε`, `y₂ = 0`, and `x₂ ∈ [2/5 + t * ε, 2/3]`. -/
theorem epsExampleMIP_iter_lp_opt {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ)
    (ht : (1 / 3 : ℝ) ≤ 3 / 5 - (t : ℝ) * ε) :
    let xy_t := epsExamplePoint (3 / 5 - (t : ℝ) * ε) (2 / 5 + (t : ℝ) * ε)
      (1 / 5 + 3 * (t : ℝ) * ε) 0
    (xy_t ∈ epsExampleMIP.lpRelaxation ∧ xy_t.1 0 0 ≤ 3 / 5 - (t : ℝ) * ε) ∧
    epsExampleMIP.objective xy_t.1 xy_t.2 = 1 / 5 + 3 * (t : ℝ) * ε ∧
    ∀ uv ∈ epsExampleMIP.lpRelaxation, uv.1 0 0 ≤ 3 / 5 - (t : ℝ) * ε →
      1 / 5 + 3 * (t : ℝ) * ε ≤ epsExampleMIP.objective uv.1 uv.2 ∧
      (epsExampleMIP.objective uv.1 uv.2 ≤ 1 / 5 + 3 * (t : ℝ) * ε →
        uv.1 0 0 = 3 / 5 - (t : ℝ) * ε ∧ 2 / 5 + (t : ℝ) * ε ≤ uv.1 1 0 ∧
        uv.1 1 0 ≤ 2 / 3 ∧ uv.2 0 0 = 1 / 5 + 3 * (t : ℝ) * ε ∧ uv.2 1 0 = 0) := by
  dsimp only
  have ht_nonneg : 0 ≤ (t : ℝ) * ε := mul_nonneg (Nat.cast_nonneg t) hε
  refine ⟨⟨mem_epsExampleMIP_lpRelaxation_iff.mpr ?_, le_rfl⟩, by simp, fun uv huv hcut ↦ ?_⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num, by linarith,
      by linarith, by linarith, by linarith, by norm_num⟩
  · have huv_eq := epsExample_pair_eq uv
    rw [huv_eq] at huv
    obtain ⟨h1, _, _, h4, _, h6, _, _, _, hy2⟩ := mem_epsExampleMIP_lpRelaxation_iff.mp huv
    have hobj_uv : epsExampleMIP.objective uv.1 uv.2 = uv.2 0 0 + uv.2 1 0 := by
      conv_lhs => rw [huv_eq]
      exact epsExampleMIP_objective_eq _ _ _ _
    rw [hobj_uv]
    have hy1_lb : 1 / 5 + 3 * (t : ℝ) * ε ≤ uv.2 0 0 := by linarith
    refine ⟨by linarith, fun hobj ↦ ?_⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Remark 4.1(i): Arbitrarily many iterations for small `ε > 0`
(`section_decbranching.tex:264, 278`)**:
for every iteration `t : ℕ` strictly before `⌈(3/5 - 1/3) / ε⌉ = ⌈4 / (15 * ε)⌉`, we have
`1/3 < 3/5 - t * ε`, and the child LP solution `(3/5 - t * ε, 2/5 + t * ε, 1/5 + 3 * t * ε, 0)`
at iteration `t` has `0 < y₁^{LP} < 1`, so `y₁^{LP} ∉ ℤ` and DB cannot terminate yet. -/
theorem epsExampleMIP_remark_many_iterations {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : (t : ℤ) < ⌈((3 / 5 - 1 / 3 : ℝ) / ε)⌉) :
    let xy_t := epsExamplePoint (3 / 5 - (t : ℝ) * ε) (2 / 5 + (t : ℝ) * ε)
      (1 / 5 + 3 * (t : ℝ) * ε) 0
    (1 / 3 : ℝ) < 3 / 5 - (t : ℝ) * ε ∧
    xy_t.2 0 ∉ intPoints (Fin 1) := by
  dsimp only
  have hlt_div : (t : ℝ) < (3 / 5 - 1 / 3 : ℝ) / ε := by
    simpa using Int.lt_ceil.mp ht
  have hmul : (t : ℝ) * ε < 3 / 5 - 1 / 3 := (lt_div_iff₀ hε).mp hlt_div
  have hx1_gt : (1 / 3 : ℝ) < 3 / 5 - (t : ℝ) * ε := by linarith
  refine ⟨hx1_gt, fun hint ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
  simp only [epsExamplePoint_snd_zero] at hz
  have ht_nonneg : 0 ≤ (t : ℝ) * ε := mul_nonneg (Nat.cast_nonneg t) hε.le
  have hz_gt : (0 : ℝ) < (z : ℝ) := by linarith
  have hz_lt : (z : ℝ) < (1 : ℝ) := by linarith
  have hz_gt' : 0 < z := Int.cast_pos.mp hz_gt
  have hz_lt' : z < 1 := by exact_mod_cast hz_lt
  omega

/-- **Remark 4.1(ii), Part A: Non-integral step count cuts off all MIP solutions on Block 1
(`section_decbranching.tex:265-268, 279`)**:
when `(3/5 - 1/3) / ε = 4 / (15 * ε)` is not an integer, at iteration `t₀ = ⌊4 / (15 * ε)⌋.toNat`
the LP solution is still non-integral (`y₁^{LP} ∉ ℤ`), and at the very next iteration `t₀ + 1`
the added `ε`-cut `x₁ ≤ 3/5 - (t₀ + 1) * ε` eliminates **every** MIP-feasible solution of
`epsExampleMIP`. -/
theorem epsExampleMIP_remark_block1_infeasible_cutoff {ε : ℝ} (hε : 0 < ε)
    (hnot_int : ∀ k : ℤ, (k : ℝ) ≠ (3 / 5 - 1 / 3 : ℝ) / ε) :
    let t₀ : ℕ := ⌊((3 / 5 - 1 / 3 : ℝ) / ε)⌋.toNat
    (epsExamplePoint (3 / 5 - (t₀ : ℝ) * ε) (2 / 5 + (t₀ : ℝ) * ε)
      (1 / 5 + 3 * (t₀ : ℝ) * ε) 0).2 0 ∉ intPoints (Fin 1) ∧
    {uv ∈ epsExampleMIP.feasibleSet | uv.1 0 0 ≤ 3 / 5 - ((t₀ + 1 : ℕ) : ℝ) * ε} = ∅ := by
  dsimp only
  set r : ℝ := (3 / 5 - 1 / 3 : ℝ) / ε
  have hr_pos : 0 < r := div_pos (by norm_num) hε
  have hfl_nonneg : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr_pos.le
  have ht₀_cast : ((⌊r⌋.toNat : ℕ) : ℤ) = ⌊r⌋ := Int.toNat_of_nonneg hfl_nonneg
  have hfl_lt_r : (⌊r⌋ : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (hnot_int ⌊r⌋)
  have ht₀_lt_ceil : ((⌊r⌋.toNat : ℕ) : ℤ) < ⌈r⌉ := by
    rw [ht₀_cast]
    exact Int.lt_ceil.mpr hfl_lt_r
  have hnonint := (epsExampleMIP_remark_many_iterations hε ⌊r⌋.toNat ht₀_lt_ceil).2
  refine ⟨hnonint, ?_⟩
  ext uv
  rw [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hfeas, hcut⟩
  rw [epsExample_pair_eq uv] at hfeas
  obtain ⟨hx1, _, _⟩ := mem_epsExampleMIP_feasibleSet_iff.mp hfeas
  have hr_lt_succ : r < ((⌊r⌋.toNat + 1 : ℕ) : ℝ) := by
    have hcast : ((⌊r⌋.toNat + 1 : ℕ) : ℝ) = (⌊r⌋ : ℝ) + 1 := by
      exact_mod_cast congrArg (· + 1) ht₀_cast
    rw [hcast]
    exact Int.lt_floor_add_one r
  have hmul : 3 / 5 - 1 / 3 < ((⌊r⌋.toNat + 1 : ℕ) : ℝ) * ε := by
    have h1 := (div_lt_iff₀ hε).mp hr_lt_succ
    linarith
  linarith

/-- **Remark 4.1(ii), Part B: Over-cutting on Block 2 cuts off the optimal solution while leaving
suboptimal feasible solutions (`section_decbranching.tex:269-270, 279`)**:
adding an overshot Block 2 bound `x₂ ≥ 2/3 + δ` (`0 < δ ≤ 1/3`) cuts off the unique MIP optimal
solution `(1/3, 2/3, 1, 0)` (value `1`) while retaining feasible solutions (e.g. `(1/3, 1, 1, 1)`)
whose objective value is at least `2`. -/
theorem epsExampleMIP_remark_block2_suboptimal_cutoff {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 3) :
    (epsExamplePoint (1 / 3) (2 / 3) 1 0).1 1 0 < 2 / 3 + δ ∧
    (epsExamplePoint (1 / 3) 1 1 1 ∈ epsExampleMIP.feasibleSet ∧
      2 / 3 + δ ≤ (epsExamplePoint (1 / 3) 1 1 1).1 1 0) ∧
    ∀ uv ∈ epsExampleMIP.feasibleSet, 2 / 3 + δ ≤ uv.1 1 0 →
      2 ≤ epsExampleMIP.objective uv.1 uv.2 := by
  refine ⟨by simp; linarith, ⟨mem_epsExampleMIP_feasibleSet_iff.mpr
    ⟨rfl, rfl, Or.inr ⟨by norm_num, by norm_num, rfl⟩⟩, by simp; linarith⟩,
    fun uv huv hcut ↦ ?_⟩
  have huv_eq := epsExample_pair_eq uv
  rw [huv_eq] at huv
  obtain ⟨_, hy1, ⟨hx2, _⟩ | ⟨_, _, hy2⟩⟩ := mem_epsExampleMIP_feasibleSet_iff.mp huv
  · exfalso
    linarith
  · have hobj_uv : epsExampleMIP.objective uv.1 uv.2 = uv.2 0 0 + uv.2 1 0 := by
      conv_lhs => rw [huv_eq]
      exact epsExampleMIP_objective_eq _ _ _ _
    rw [hobj_uv, hy1, hy2]
    norm_num

/-! ### Section 4.2: `3`-regularity and 1-iteration exact termination -/

/-- Base `8 × 2` totally unimodular (`{-1, 0, 1}`) matrix obtained from `epsExampleFlatA` by
replacing `±3` entries with `±1`, so that scaling by `3` and dividing selected rows by `3`
recovers `epsExampleFlatA` via Appa–Kotnyek row-division closure. -/
private def epsExampleUnitA : Matrix (Fin 8) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1  | 0, 1 => 0
    | 1, 0 => -1 | 1, 1 => 0
    | 2, 0 => -1 | 2, 1 => 0
    | 3, 0 => 0  | 3, 1 => 1
    | 4, 0 => 0  | 4, 1 => -1
    | 5, 0 => 0  | 5, 1 => 0
    | 6, 0 => 0  | 6, 1 => 0
    | 7, 0 => 1  | 7, 1 => 1

private def epsExampleFlatA : Matrix (Fin 8) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3  | 0, 1 => 0
    | 1, 0 => -3 | 1, 1 => 0
    | 2, 0 => -1 | 2, 1 => 0
    | 3, 0 => 0  | 3, 1 => 1
    | 4, 0 => 0  | 4, 1 => -3
    | 5, 0 => 0  | 5, 1 => 0
    | 6, 0 => 0  | 6, 1 => 0
    | 7, 0 => 1  | 7, 1 => 1

private def epsExampleRowEquiv :
    ((Σ q : Fin 2, Fin (if q.val = 0 then 3 else 4)) ⊕ Fin 1) ≃ Fin 8 where
  toFun
    | Sum.inl ⟨⟨0, _⟩, 0⟩ => 0
    | Sum.inl ⟨⟨0, _⟩, 1⟩ => 1
    | Sum.inl ⟨⟨0, _⟩, 2⟩ => 2
    | Sum.inl ⟨⟨1, _⟩, 0⟩ => 3
    | Sum.inl ⟨⟨1, _⟩, 1⟩ => 4
    | Sum.inl ⟨⟨1, _⟩, 2⟩ => 5
    | Sum.inl ⟨⟨1, _⟩, 3⟩ => 6
    | Sum.inr 0 => 7
  invFun
    | 0 => Sum.inl ⟨0, 0⟩
    | 1 => Sum.inl ⟨0, 1⟩
    | 2 => Sum.inl ⟨0, 2⟩
    | 3 => Sum.inl ⟨1, 0⟩
    | 4 => Sum.inl ⟨1, 1⟩
    | 5 => Sum.inl ⟨1, 2⟩
    | 6 => Sum.inl ⟨1, 3⟩
    | 7 => Sum.inr 0
  left_inv x := by
    rcases x with ⟨q, i⟩ | j
    · fin_cases q <;> fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv i := by
    fin_cases i <;> rfl

private def epsExampleColEquiv : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 where
  toFun p := p.1
  invFun q := ⟨q, 0⟩
  left_inv p := by
    rcases p with ⟨q, j⟩
    fin_cases j
    rfl
  right_inv _ := rfl

private lemma epsExampleMIP_A_reindex_eq :
    epsExampleMIP.toMixedIntegerProblem.A.reindex epsExampleRowEquiv epsExampleColEquiv =
      epsExampleFlatA := by
  ext i j
  rw [reindex_apply, submatrix_apply]
  fin_cases i <;> fin_cases j
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (0 : Fin 2) ≠ 1) 0 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (0 : Fin 2) ≠ 1) 1 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (0 : Fin 2) ≠ 1) 2 0
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (1 : Fin 2) ≠ 0) 0 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (1 : Fin 2) ≠ 0) 1 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (1 : Fin 2) ≠ 0) 2 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · exact epsExampleMIP.toMixedIntegerProblem_A_inl_ne (by decide : (1 : Fin 2) ≠ 0) 3 0
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]
  · simp [epsExampleRowEquiv, epsExampleColEquiv, epsExampleMIP, epsExampleFlatA]

private lemma isDeltaRegular_one_epsExampleUnitA :
    (epsExampleUnitA.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 := by
  apply Matrix.isDeltaRegular_of_submatrix_det_dvd Nat.one_pos epsExampleUnitA
  intro k
  match k with
  | 0 =>
    intro _ _ _
    simp
  | 1 =>
    intro r c hdet_ne
    have hdet1 : (epsExampleUnitA.submatrix r c).det = epsExampleUnitA (r 0) (c 0) :=
      Matrix.det_fin_one _
    rw [hdet1] at hdet_ne ⊢
    revert hdet_ne
    generalize r 0 = i₀
    generalize c 0 = j₀
    fin_cases i₀ <;> fin_cases j₀ <;> decide
  | 2 =>
    intro r c hdet_ne
    have hdet2 : (epsExampleUnitA.submatrix r c).det =
        epsExampleUnitA (r 0) (c 0) * epsExampleUnitA (r 1) (c 1) -
        epsExampleUnitA (r 0) (c 1) * epsExampleUnitA (r 1) (c 0) :=
      Matrix.det_fin_two _
    rw [hdet2] at hdet_ne ⊢
    revert hdet_ne
    generalize r 0 = i₀
    generalize r 1 = i₁
    generalize c 0 = j₀
    generalize c 1 = j₁
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
  | k' + 3 =>
    intro r c hdet_ne
    exfalso
    apply hdet_ne
    obtain ⟨a, b, hab, hc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact Matrix.det_zero_of_column_eq hab fun i ↦ by simp [hc_eq]

/-- **Minimal `3`-regularity of `(eq:example:epsilon)` (`section_decbranching.tex:374-375`)**:
the `8 × 2` continuous constraint matrix `A` of `epsExampleMIP.toMixedIntegerProblem` is
minimal `3`-regular. -/
theorem isMinimalDeltaRegular_epsExampleMIP :
    (epsExampleMIP.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 3 := by
  have hscaled : ((3 : ℚ) • epsExampleUnitA.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 3 := by
    simpa using isDeltaRegular_one_epsExampleUnitA.smul_nat (by decide : 0 < 3)
  let M₁ : Matrix (Fin 8) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 2 then (epsExampleFlatA i j : ℚ)
      else ((3 : ℚ) • epsExampleUnitA.map (Int.cast : ℤ → ℚ)) i j
  have hM₁ : M₁.IsDeltaRegular 3 := by
    refine hscaled.div_row_nat (by decide : 0 < 3) 2 fun i j ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · subst hi; fin_cases j <;> norm_num [M₁, epsExampleFlatA, epsExampleUnitA]
    · simp [M₁, hi]
  let M₂ : Matrix (Fin 8) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 3 then (epsExampleFlatA i j : ℚ) else M₁ i j
  have hM₂ : M₂.IsDeltaRegular 3 := by
    refine hM₁.div_row_nat (by decide : 0 < 3) 3 fun i j ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · subst hi; fin_cases j <;> norm_num [M₂, M₁, epsExampleFlatA, epsExampleUnitA]
    · simp [M₂, hi]
  have hflat_reg : (epsExampleFlatA.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 3 := by
    refine hM₂.div_row_nat (by decide : 0 < 3) 7 fun i j ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · subst hi; fin_cases j <;> norm_num [M₂, M₁, epsExampleFlatA, epsExampleUnitA]
    · fin_cases i <;> fin_cases j <;>
        simp [M₂, M₁, epsExampleFlatA, epsExampleUnitA] at hi ⊢
  have hreidx :
      (epsExampleMIP.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).reindex
        epsExampleRowEquiv epsExampleColEquiv = epsExampleFlatA.map (Int.cast : ℤ → ℚ) := by
    rw [← epsExampleMIP_A_reindex_eq]
    ext i j
    rfl
  have hreg3 : (epsExampleMIP.toMixedIntegerProblem.A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 3 :=
    (Matrix.reindex_isDeltaRegular_iff _ epsExampleRowEquiv epsExampleColEquiv).mp
      (hreidx.symm ▸ hflat_reg)
  rw [Matrix.isMinimalDeltaRegular_iff]
  refine ⟨hreg3, fun s hs hreg ↦ ?_⟩
  let i₀ : (Σ q : Fin 2, Fin (if q.val = 0 then 3 else 4)) ⊕ Fin 1 := Sum.inl ⟨0, 0⟩
  let j₀ : Σ _ : Fin 2, Fin 1 := ⟨0, 0⟩
  have hentry : epsExampleMIP.toMixedIntegerProblem.A i₀ j₀ = 3 := by
    simp [i₀, j₀, epsExampleMIP]
  have hdvd := Matrix.natAbs_entry_dvd_of_isDeltaRegular hreg (i := i₀) (j := j₀)
    (by rw [hentry]; decide)
  have hdvd3 : 3 ∣ s := by
    rwa [hentry] at hdvd
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd3)

/-- **Rounded `Δ = 3` cut at root (`section_decbranching.tex:376-379`)**:
at `Δ = 3` and root LP linking value `x₁^{LP} = 3/5`, the rounded DB right-hand side
`(⌈3 · (3/5)⌉ - 1) / 3` equals `1/3`, so `RoundedInfeasibleSubproblemBranchDisj` on Block 1
is equivalent to `x₁ ≤ 1/3`. -/
theorem epsExampleMIP_delta3_rounded_cut_rhs (xq yq : Fin 1 → ℝ) :
    ((⌈(3 : ℝ) * (3 / 5 : ℝ)⌉ - 1 : ℤ) : ℝ) / (3 : ℝ) = 1 / 3 ∧
    (epsExampleMIP.RoundedInfeasibleSubproblemBranchDisj 3 0
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).1 0)
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).2 0) xq yq ↔ xq 0 ≤ 1 / 3) := by
  have hceil : (⌈(3 : ℝ) * (3 / 5 : ℝ)⌉ : ℤ) = 2 := by
    rw [Int.ceil_eq_iff]
    norm_num
  have hrhs : ((⌈(3 : ℝ) * (3 / 5 : ℝ)⌉ - 1 : ℤ) : ℝ) / (3 : ℝ) = 1 / 3 := by
    rw [hceil]
    norm_num
  refine ⟨hrhs, ?_⟩
  rw [DecomposedMIP.roundedInfeasibleSubproblemBranchDisj_iff]
  have hval_lp : ∀ j : Fin 1, epsExampleMIP.blockRowVal 0
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).1 0)
      ((epsExamplePoint (3 / 5) (2 / 5) (1 / 5) 0).2 0) j = 3 / 5 := by
    intro j; fin_cases j; simp [epsExampleMIP, epsExamplePoint, mulVec, dotProduct]
  have hval_xy : ∀ j : Fin 1, epsExampleMIP.blockRowVal 0 xq yq j = xq 0 := by
    intro j; fin_cases j; simp [epsExampleMIP, mulVec, dotProduct]
  constructor
  · rintro ⟨j, hj⟩
    rw [hval_lp j, hval_xy j] at hj
    norm_num [hceil] at hj
    exact hj
  · intro hle
    refine ⟨0, ?_⟩
    rw [hval_lp 0, hval_xy 0]
    norm_num [hceil]
    exact hle

/-- **One-iteration exact termination under `3`-regularity (`section_decbranching.tex:379-382`)**:
in the single child node `{xy ∈ lpRelaxation | x₁ ≤ 1/3}` produced by the `Δ = 3` rounded cut,
`(1/3, 2/3, 1, 0)` is the unique LP optimal solution, is integral in `y`, and is the global MIP
optimal solution of `epsExampleMIP`. -/
theorem epsExampleMIP_delta3_child_lp_unique_opt :
    let xyStar := epsExamplePoint (1 / 3) (2 / 3) 1 0
    (xyStar ∈ epsExampleMIP.lpRelaxation ∧ xyStar.1 0 0 ≤ 1 / 3) ∧
    (∀ q, xyStar.2 q ∈ intPoints (Fin 1)) ∧
    epsExampleMIP.IsOptimal xyStar ∧
    ∀ uv ∈ epsExampleMIP.lpRelaxation, uv.1 0 0 ≤ 1 / 3 →
      epsExampleMIP.objective xyStar.1 xyStar.2 ≤ epsExampleMIP.objective uv.1 uv.2 ∧
      (epsExampleMIP.objective uv.1 uv.2 ≤ epsExampleMIP.objective xyStar.1 xyStar.2 →
        uv = xyStar) := by
  dsimp only
  have hopt_mip : epsExampleMIP.IsOptimal (epsExamplePoint (1 / 3) (2 / 3) 1 0) :=
    epsExampleMIP_isOptimal_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
  have hfeas_mip := (epsExampleMIP.isOptimal_iff.mp hopt_mip).1
  obtain ⟨hlp_star, hint_star⟩ := epsExampleMIP.mem_feasibleSet_iff.mp hfeas_mip
  refine ⟨⟨hlp_star, by simp⟩, hint_star, hopt_mip, fun uv huv hcut ↦ ?_⟩
  have huv_eq := epsExample_pair_eq uv
  rw [huv_eq] at huv
  obtain ⟨h1, _, _, h4, _, h6, _, _, _, hy2⟩ := mem_epsExampleMIP_lpRelaxation_iff.mp huv
  have hobj_uv : epsExampleMIP.objective uv.1 uv.2 = uv.2 0 0 + uv.2 1 0 := by
    conv_lhs => rw [huv_eq]
    exact epsExampleMIP_objective_eq _ _ _ _
  rw [epsExampleMIP_objective_eq, add_zero, hobj_uv]
  have hy1_lb : 1 ≤ uv.2 0 0 := by linarith
  refine ⟨by linarith, fun hobj ↦ ?_⟩
  have hy2_eq : uv.2 1 0 = 0 := by linarith
  have hy1_eq : uv.2 0 0 = 1 := by linarith
  have hx1_eq : uv.1 0 0 = 1 / 3 := by linarith
  have hx2_eq : uv.1 1 0 = 2 / 3 := by linarith
  rw [huv_eq, hx1_eq, hx2_eq, hy1_eq, hy2_eq]

end Papers.arxiv_2410_22147
