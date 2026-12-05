module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fouilhoux, Lucas Létocart, Yue Zhang,
   "A generic Branch-and-Cut algorithm for bi-objective binary linear programs",
   arXiv:2410.08722 (v1), https://arxiv.org/abs/2410.08722v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4, no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08722.CuttingPlanes

/-!
# Concrete Benchmark Witnesses and Edge-Case Counterexamples (`arXiv:2410.08722`)

This module provides concrete, kernel-verified `BOBLP` benchmark witnesses instantiating the
definitions, bound-set updates, cover inequalities, halfspace intersections, and `BOBLB&B` /
`BOBLB&C` solvers of `arXiv:2410.08722`, alongside compiling counterexamples for every subtle
edge case documented in `Papers/arxiv_2410_08722/README.md` (`## Formalization Notes`):

1. **Concrete 3-variable bi-objective knapsack witness (`knapsack3BOBLP`,
   `knapsack3_witness_bundle`)**: exhibits an unsupported efficient binary point $(-7/5, -7/5)$
   recovered by `bobbRun`, simultaneous multi-point cover-cut separation of fractional `BOLP`
   extreme points, and both Cases 1 and 2 of Algorithm 7 (`lbsIntersectHyperplane`, Figure 4).
2. **Local nadir boundary-sentinel counterexample (`interior_nadir_empty_counterexample`)**:
   shows that interior-only consecutive pairs (`interiorLocalNadirPoints`) are empty when
   $|\mathcal{U}| \le 1$, vacuously triggering dominance fathoming on efficient nodes unless
   boundary sentinels (`sentinelLocalNadirPoints`) are included.
3. **Algorithm 2 loop/strictness counterexample (`algorithm2_verbatim_counterexample`)**: exhibits
   both a point outside $\mathcal{L} + \mathbb{R}^2_{\ge 0}$ satisfying one segment's strict
   inequality and a point on $\mathcal{L} \subseteq \mathcal{L} + \mathbb{R}^2_{\ge 0}$ where
   strict `>` fails, contrasted with exact `inLowerBoundaryUpperImage`.
4. **Lemma 2.1 single-witness integrity counterexample
   (`lemma_2_1_single_witness_counterexample`, `sections/BOBB.tex:L196`)**: exhibits a `BOBLP`
   with linearly independent objectives where $|\widetilde{\mathcal{Y}}_N| = 1$ has two distinct
   efficient binary preimages $x^{(a)} \neq x^{(b)}$, showing that single-witness $|\mathcal{L}|=1$
   pruning yields $\mathcal{U} = \mathcal{Y}_N$ but $\mathcal{S}(\mathcal{U}) \subsetneq
   \mathcal{X}_E$.
5. **Lemma 3.2 `(1)` literal $\lambda^\perp$ & non-unique minimizer counterexamples
   (`lemma_3_2_perp_and_nonunique_counterexample`)**: refutes literal orthogonal-vector validity
   for both planar rotations of $\lambda$ and refutes strict inequality
   $\lambda \cdot \tilde{y} < \lambda \cdot \hat{y}$ when
   $\arg\min_{x \in \mathcal{X}'} \lambda \cdot z(x)$ is not disjoint from $\widehat{\mathcal{X}}$.
6. **Test problem 4 non-equivalence counterexample
   (`multipoint_criteria_vs_solution_counterexample`)**: constructs a 4-variable knapsack `BOBLP`
   where a single valid cover inequality separates $S(\tilde{y}^L) \cup S(\tilde{y}^R)$ in solution
   space while no single valid criteria-space linear inequality can separate
   $\{\tilde{y}^L, \tilde{y}^R\}$ from $\mathcal{Y}$.
7. **Section 3.3.1 suboptimal heuristic primal counterexample
   (`suboptimal_primal_limit_counterexample`)**: shows that an uncertified heuristic primal
   solution $x^\lambda_{\mathrm{limit}} \in \mathcal{X}$ violates `IsValidCriteriaCut`.
-/

@[expose] public section

namespace Papers.arxiv_2410_08722

open scoped Matrix Pointwise

/-! ### 1. Concrete 3-Variable Bi-Objective Knapsack Witness -/

/-- Concrete 3-variable bi-objective binary knapsack instance:
$2 x_1 + 2 x_2 + 2 x_3 \le 3$, $c_1 = (-3, 0, -7/5)$, $c_2 = (0, -3, -7/5)$, exhibiting two
extreme supported efficient solutions $e_1 = (1, 0, 0)$ and $e_2 = (0, 1, 0)$, an **unsupported**
efficient binary solution $e_3 = (0, 0, 1)$ with $z(e_3) = (-7/5, -7/5)$, and fractional `BOLP`
solutions $(1, 0, 1/2)$ and $(0, 1, 1/2)$ simultaneously separated by the cover cut
$x_1 + x_2 + x_3 \le 1$. -/
noncomputable def knapsack3BOBLP : BOBLP 1 3 where
  A := Matrix.of fun _ _ ↦ 2
  b := fun _ ↦ 3
  C := Matrix.of ![![(-3 : ℝ), 0, -7 / 5], ![0, -3, -7 / 5]]

/-- Helper characterizing binary feasible solutions of single-row weight-2 capacity-3 knapsack:
at most one coordinate can equal `1`. -/
private lemma knapsack_wt2_cap3_sum_le_one {n : ℕ} {x : Fin n → ℝ}
    (hbin : Optimization.IsBinaryVec x)
    (hrow : ∑ j : Fin n, (2 : ℝ) * x j ≤ 3) :
    ∑ j : Fin n, x j ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨j₁, _, hj₁_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)), 0 < x j := by
    by_contra hall_nonpos
    push Not at hall_nonpos
    have hle0 : ∑ j : Fin n, x j ≤ 0 := Finset.sum_nonpos hall_nonpos
    linarith
  have hj₁_one : x j₁ = 1 := by
    rcases hbin j₁ with h0 | h1
    · linarith
    · exact h1
  have hrest_pos : 0 < ∑ j ∈ Finset.univ.erase j₁, x j := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) x (Finset.mem_univ j₁)
    linarith
  obtain ⟨j₂, hj₂_mem, hj₂_pos⟩ : ∃ j ∈ Finset.univ.erase j₁, 0 < x j := by
    by_contra hall_nonpos
    push Not at hall_nonpos
    have hle0 : ∑ j ∈ Finset.univ.erase j₁, x j ≤ 0 := Finset.sum_nonpos hall_nonpos
    linarith
  have hj₂_one : x j₂ = 1 := by
    rcases hbin j₂ with h0 | h1
    · linarith
    · exact h1
  have hj₁₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
  have hpair : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hge4 : (4 : ℝ) ≤ ∑ j : Fin n, (2 : ℝ) * x j := by
    calc
      (4 : ℝ) = ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), (2 : ℝ) * x j := by
        rw [Finset.sum_pair hj₁₂_ne.symm, hj₁_one, hj₂_one]
        norm_num
      _ ≤ ∑ j : Fin n, (2 : ℝ) * x j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦
          mul_nonneg (by norm_num) (hbin j).mem_Icc.1
  linarith

/-- End-to-end witness bundle on `knapsack3BOBLP` verifying:
1. $e_3 = (0, 0, 1) \in \mathcal{X}_E$ is globally efficient yet **unsupported** (no nonnegative
   nonzero weight vector $\lambda$ minimizes $\lambda \cdot y$ at $z(e_3) = (-7/5, -7/5)$ over
   $\mathcal{Y}$), and `bobbRun` recovers $e_3$ inside `allSolutions`;
2. `Finset.univ` is a valid knapsack cover (`IsKnapsackCover`), and its cover cut
   $x_1 + x_2 + x_3 \le 2$ (as well as pair covers $\{0, 2\}$ and $\{1, 2\}$) is valid, while the
   pair cover $\{0, 2\}$ separates $(1, 0, 1/2) \in \widetilde{\mathcal{X}}$;
3. Both Case 1 ($y^\lambda \in \mathrm{upperImage}(L)$) and Case 2 ($y^\lambda \notin
   \mathrm{upperImage}(L)$) of Algorithm 7 (`lbsIntersectHyperplane`, Figure 4) occur
   non-vacuously. -/
theorem knapsack3_witness_bundle :
    let P := knapsack3BOBLP
    let e₃ : Fin 3 → ℝ := ![0, 0, 1]
    (e₃ ∈ P.efficientSet ∧
      (∀ lam : Fin 2 → ℝ, 0 ≤ lam → lam ≠ 0 →
        ¬ IsMinOn (fun y ↦ lam ⬝ᵥ y) P.imageSet (P.obj e₃)) ∧
      e₃ ∈
        (bobbRun P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P)
          (depthFirstSelector 3)).state.incumbent.allSolutions) ∧
    (IsKnapsackCover P 0 ({0, 2} : Finset (Fin 3)) ∧
      IsValidSolutionCut P (knapsackCoverCut ({0, 2} : Finset (Fin 3))) ∧
      (![1, 0, (1 / 2 : ℝ)] : Fin 3 → ℝ) ∈ P.relaxedSet ∧
      (knapsackCoverCut ({0, 2} : Finset (Fin 3))).rhs <
        (knapsackCoverCut ({0, 2} : Finset (Fin 3))).coeffs ⬝ᵥ
          (![1, 0, (1 / 2 : ℝ)] : Fin 3 → ℝ)) ∧
    (∃ (L : Set (Fin 2 → ℝ)) (lam yCase1 yCase2 : Fin 2 → ℝ),
      IsValidLowerBoundSet P.imageSet L ∧
      (∀ k, 0 < lam k) ∧
      (∀ y ∈ P.imageSet, lam ⬝ᵥ yCase1 ≤ lam ⬝ᵥ y) ∧
      (∀ y ∈ P.imageSet, lam ⬝ᵥ yCase2 ≤ lam ⬝ᵥ y) ∧
      yCase1 ∈ upperImage L ∧
      yCase1 ∈ Multiobjective.paretoFrontSet (lbsIntersectHyperplane L lam yCase1) ∧
      yCase2 ∉ upperImage L ∧
      yCase2 ∉ lbsIntersectHyperplane L lam yCase2) := by
  let P := knapsack3BOBLP
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]
  let e₂ : Fin 3 → ℝ := ![0, 1, 0]
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  have he₁_feas : e₁ ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_zero
    · fin_cases i
      simp [P, knapsack3BOBLP, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have he₂_feas : e₂ ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · fin_cases i
      simp [P, knapsack3BOBLP, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have he₃_feas : e₃ ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
    · fin_cases i
      simp [P, knapsack3BOBLP, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have he₃_obj : P.obj e₃ = ![-7 / 5, -7 / 5] := by
    ext k
    fin_cases k
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he₁_obj : P.obj e₁ = ![-3, 0] := by
    ext k
    fin_cases k
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he₂_obj : P.obj e₂ = ![0, -3] := by
    ext k
    fin_cases k
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hfeas_cases : ∀ x ∈ P.feasibleSet,
      x = 0 ∨ x = e₁ ∨ x = e₂ ∨ x = e₃ := by
    intro x hx
    have hsum1 : x 0 + x 1 + x 2 ≤ 1 := by
      have hrow : ∑ j : Fin 3, (2 : ℝ) * x j ≤ 3 := by
        simpa [P, knapsack3BOBLP, Matrix.mulVec, dotProduct] using hx.2 0
      have hs := knapsack_wt2_cap3_sum_le_one hx.1 hrow
      simpa [Fin.sum_univ_three, add_assoc] using hs
    rcases hx.1 0 with h0_0 | h0_1
    · rcases hx.1 1 with h1_0 | h1_1
      · rcases hx.1 2 with h2_0 | h2_1
        · left
          ext j
          fin_cases j
          · exact h0_0
          · exact h1_0
          · exact h2_0
        · right
          right
          right
          ext j
          fin_cases j
          · exact h0_0
          · exact h1_0
          · exact h2_1
      · have h2_0 : x 2 = 0 := by
          rcases hx.1 2 with h2_0 | h2_1
          · exact h2_0
          · linarith
        right
        right
        left
        ext j
        fin_cases j
        · exact h0_0
        · exact h1_1
        · exact h2_0
    · have h1_0 : x 1 = 0 := by
        rcases hx.1 1 with h1_0 | h1_1
        · exact h1_0
        · linarith [ (hx.1 2).mem_Icc.1 ]
      have h2_0 : x 2 = 0 := by
        rcases hx.1 2 with h2_0 | h2_1
        · exact h2_0
        · linarith
      right
      left
      ext j
      fin_cases j
      · exact h0_1
      · exact h1_0
      · exact h2_0
  have he₃_eff : e₃ ∈ P.efficientSet := by
    refine ⟨he₃_feas, fun x' hx' hlt ↦ ?_⟩
    obtain ⟨hle, k₀, hk₀⟩ := Pi.lt_def.mp hlt
    have hle0 := hle 0
    have hle1 := hle 1
    rw [he₃_obj] at hle0 hle1
    rcases hfeas_cases x' hx' with rfl | rfl | rfl | rfl
    · simp [P, knapsack3BOBLP, Matrix.mulVec] at hle0
      linarith
    · rw [he₁_obj] at hle1
      norm_num at hle1
    · rw [he₂_obj] at hle0
      norm_num at hle0
    · exact lt_irrefl _ hk₀
  have he₃_unsup : ∀ lam : Fin 2 → ℝ, 0 ≤ lam → lam ≠ 0 →
      ¬ IsMinOn (fun y ↦ lam ⬝ᵥ y) P.imageSet (P.obj e₃) := by
    intro lam hnn hne hmin
    have h1 : lam ⬝ᵥ P.obj e₃ ≤ lam ⬝ᵥ P.obj e₁ := hmin ⟨e₁, he₁_feas, rfl⟩
    have h2 : lam ⬝ᵥ P.obj e₃ ≤ lam ⬝ᵥ P.obj e₂ := hmin ⟨e₂, he₂_feas, rfl⟩
    rw [he₃_obj, he₁_obj] at h1
    rw [he₃_obj, he₂_obj] at h2
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hnn0 : 0 ≤ lam 0 := hnn 0
    have hnn1 : 0 ≤ lam 1 := hnn 1
    have h0_zero : lam 0 = 0 := by linarith
    have h1_zero : lam 1 = 0 := by linarith
    apply hne
    ext k
    fin_cases k
    · exact h0_zero
    · exact h1_zero
  have he₃_in_bobb :
      e₃ ∈
        (bobbRun P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P)
          (depthFirstSelector 3)).state.incumbent.allSolutions := by
    have heq := (bobb_bolp_exact P (depthFirstSelector 3)).1
    have hmem : e₃ ∈
        ((bobbRun P (bolpNodeEvaluator P) (isSoundNodeEvaluator_bolp P)
          (depthFirstSelector 3)).state.incumbent.allSolutions : Set (Fin 3 → ℝ)) := by
      rw [heq]
      exact he₃_eff
    exact Finset.mem_coe.mp hmem
  have hcov : IsKnapsackCover P 0 ({0, 2} : Finset (Fin 3)) := by
    refine ⟨fun _ ↦ by simp [P, knapsack3BOBLP], ?_⟩
    have hne02 : (0 : Fin 3) ≠ 2 := by decide
    simp only [P, knapsack3BOBLP, Matrix.of_apply, Finset.sum_pair hne02]
    norm_num
  have ⟨hcov_valid, hcov_sep⟩ := knapsackCoverCut_valid_and_separates hcov
  have hfrac_rel : (![1, 0, (1 / 2 : ℝ)] : Fin 3 → ℝ) ∈ P.relaxedSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · norm_num
      · norm_num
      · norm_num
    · fin_cases i
      simp [P, knapsack3BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hfrac_viol :
      (knapsackCoverCut ({0, 2} : Finset (Fin 3))).rhs <
        (knapsackCoverCut ({0, 2} : Finset (Fin 3))).coeffs ⬝ᵥ
          (![1, 0, (1 / 2 : ℝ)] : Fin 3 → ℝ) := by
    apply hcov_sep
    have hne02 : (0 : Fin 3) ≠ 2 := by decide
    rw [Finset.card_pair hne02, Finset.sum_pair hne02]
    norm_num
  refine ⟨⟨he₃_eff, he₃_unsup, he₃_in_bobb⟩, ⟨hcov, hcov_valid, hfrac_rel, hfrac_viol⟩, ?_⟩
  let L : Set (Fin 2 → ℝ) := {y | (-4 : ℝ) ≤ y 0 ∧ (-4 : ℝ) ≤ y 1 ∧ (-5 : ℝ) ≤ y 0 + y 1}
  let lam : Fin 2 → ℝ := ![1, 1]
  let yCase1 : Fin 2 → ℝ := ![-2, -2]
  let yCase2 : Fin 2 → ℝ := ![-5, 1]
  have hL_valid : IsValidLowerBoundSet P.imageSet L := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_upperImage_iff.mpr ⟨P.obj x, ?_, le_rfl⟩
    rcases hfeas_cases x hx with rfl | rfl | rfl | rfl
    · simp [L, P, knapsack3BOBLP]
    · rw [he₁_obj]
      simp [L]
      norm_num
    · rw [he₂_obj]
      simp [L]
      norm_num
    · rw [he₃_obj]
      simp [L]
      norm_num
  have hlam_pos : ∀ k : Fin 2, 0 < lam k := by
    intro k
    fin_cases k
    · simp [lam]
    · simp [lam]
  have hsum_ge_neg3 : ∀ y ∈ P.imageSet, (-3 : ℝ) ≤ y 0 + y 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hfeas_cases x hx with rfl | rfl | rfl | rfl
    · simp [P, knapsack3BOBLP, BOBLP.obj_apply, Matrix.mulVec]
    · rw [he₁_obj]
      norm_num
    · rw [he₂_obj]
      norm_num
    · rw [he₃_obj]
      norm_num
  have hy1_valid : ∀ y ∈ P.imageSet, lam ⬝ᵥ yCase1 ≤ lam ⬝ᵥ y := by
    intro y hy
    have hs := hsum_ge_neg3 y hy
    simp only [lam, yCase1, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hy2_valid : ∀ y ∈ P.imageSet, lam ⬝ᵥ yCase2 ≤ lam ⬝ᵥ y := by
    intro y hy
    have hs := hsum_ge_neg3 y hy
    simp only [lam, yCase2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hy1_in : yCase1 ∈ upperImage L := by
    refine mem_upperImage_iff.mpr ⟨yCase1, ?_, le_rfl⟩
    simp [L, yCase1]
    norm_num
  have hy2_notIn : yCase2 ∉ upperImage L := by
    intro hmem
    obtain ⟨s, hs, hle⟩ := mem_upperImage_iff.mp hmem
    have hs0 : (-4 : ℝ) ≤ s 0 := hs.1
    have hle0 : s 0 ≤ -5 := hle 0
    linarith
  have hcases1 := lbsIntersectHyperplane_two_cases hL_valid hlam_pos hy1_valid
  have hcases2 := lbsIntersectHyperplane_two_cases hL_valid hlam_pos hy2_valid
  exact ⟨L, lam, yCase1, yCase2, hL_valid, hlam_pos, hy1_valid, hy2_valid,
    hy1_in, hcases1.2.2.2.1 hy1_in, hy2_notIn, hcases2.2.2.2.2 hy2_notIn⟩

/-! ### 2. Counterexample 1: Interior-Only Local Nadir Points for $|\mathcal{U}| \le 1$ -/

/-- **Counterexample 1 (Boundary sentinels in $\mathcal{N}(\mathcal{U})$, Section 2.1.1 & 2.1.2)**:
when $|\mathcal{U}| = 0$ or $|\mathcal{U}| = 1$, consecutive-pair `interiorLocalNadirPoints`
is empty (`[]`), making `IsDominatedByUpperSet [] L` vacuously `True` even on the root node of
`knapsack3BOBLP` whose efficient set is nonempty; by contrast, `sentinelLocalNadirPoints` is
nonempty and rejects premature fathoming. -/
theorem interior_nadir_empty_counterexample :
    let P := knapsack3BOBLP
    let hanti0 : ∀ u₁ ∈ (∅ : Finset (Fin 2 → ℝ)), ∀ u₂ ∈ (∅ : Finset (Fin 2 → ℝ)), ¬ u₁ < u₂ :=
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    let u₀ : Fin 2 → ℝ := ![-3, 0]
    let hanti1 : ∀ u₁ ∈ ({u₀} : Finset (Fin 2 → ℝ)), ∀ u₂ ∈ ({u₀} : Finset (Fin 2 → ℝ)),
        ¬ u₁ < u₂ := by
      intro u₁ hu₁ u₂ hu₂
      rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
      exact lt_irrefl _
    interiorLocalNadirPoints ∅ hanti0 = [] ∧
      interiorLocalNadirPoints {u₀} hanti1 = [] ∧
      IsDominatedByUpperSet (interiorLocalNadirPoints {u₀} hanti1) P.relaxedNondominatedSet ∧
      (![0, 1, 0] : Fin 3 → ℝ) ∈ P.efficientSet ∧
      ¬ IsDominatedByUpperSet
          (sentinelLocalNadirPoints P.strictGlobalUpper {u₀} hanti1)
          P.relaxedNondominatedSet := by
  let P := knapsack3BOBLP
  let u₀ : Fin 2 → ℝ := ![-3, 0]
  have hanti0 : ∀ u₁ ∈ (∅ : Finset (Fin 2 → ℝ)), ∀ u₂ ∈ (∅ : Finset (Fin 2 → ℝ)), ¬ u₁ < u₂ :=
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  have hanti1 : ∀ u₁ ∈ ({u₀} : Finset (Fin 2 → ℝ)), ∀ u₂ ∈ ({u₀} : Finset (Fin 2 → ℝ)),
      ¬ u₁ < u₂ := by
    intro u₁ hu₁ u₂ hu₂
    rw [Finset.mem_singleton.mp hu₁, Finset.mem_singleton.mp hu₂]
    exact lt_irrefl _
  have hint0 : interiorLocalNadirPoints ∅ hanti0 = [] := by
    rw [interiorLocalNadirPoints_def]
    have hlen : (List.ofFn (sortedUpperEnum ∅ hanti0)).length = 0 := by
      rw [List.length_ofFn, Finset.card_empty]
    rw [List.length_eq_zero_iff.mp hlen]
    rfl
  have hint1 : interiorLocalNadirPoints {u₀} hanti1 = [] := by
    rw [interiorLocalNadirPoints_def]
    rcases hlist : List.ofFn (sortedUpperEnum {u₀} hanti1) with _ | ⟨_, _ | ⟨_, tl⟩⟩
    · rfl
    · rfl
    · have hlen := congrArg List.length hlist
      simp only [List.length_ofFn, Finset.card_singleton, List.length_cons] at hlen
      omega
  have hvac :
      IsDominatedByUpperSet (interiorLocalNadirPoints {u₀} hanti1) P.relaxedNondominatedSet := by
    rw [hint1]
    intro _ h
    cases h
  let e₂ : Fin 3 → ℝ := ![0, 1, 0]
  have he₂_feas : e₂ ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · fin_cases i
      simp [P, knapsack3BOBLP, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have he₂_eff : e₂ ∈ P.efficientSet := by
    refine ⟨he₂_feas, fun x' hx' hlt ↦ ?_⟩
    rw [Pi.lt_def] at hlt
    obtain ⟨hle, k₀, hlt_k₀⟩ := hlt
    have hrow : ∑ j : Fin 3, (2 : ℝ) * x' j ≤ 3 := by
      simpa [P, knapsack3BOBLP, Matrix.mulVec, dotProduct] using hx'.2 0
    have hsum1 : x' 0 + x' 1 + x' 2 ≤ 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using knapsack_wt2_cap3_sum_le_one hx'.1 hrow
    have hx0 : 0 ≤ x' 0 := (hx'.1 0).mem_Icc.1
    have hx1 : 0 ≤ x' 1 := (hx'.1 1).mem_Icc.1
    have hx2 : 0 ≤ x' 2 := (hx'.1 2).mem_Icc.1
    have h1_bound : (-3 : ℝ) ≤ P.obj x' 1 := by
      simp [P, knapsack3BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    have he₂_1 : P.obj e₂ 1 = -3 := by
      simp [P, knapsack3BOBLP, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have he₂_0 : P.obj e₂ 0 = 0 := by
      simp [P, knapsack3BOBLP, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hx'1_eq : x' 1 = 1 ∧ x' 2 = 0 ∧ x' 0 = 0 := by
      have hle1 := hle 1
      rw [he₂_1] at hle1
      simp [P, knapsack3BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hle1
      exact ⟨by linarith, by linarith, by linarith⟩
    have hx'_eq : x' = e₂ := by
      ext j
      fin_cases j
      · exact hx'1_eq.2.2
      · exact hx'1_eq.1
      · exact hx'1_eq.2.1
    subst hx'_eq
    exact lt_irrefl _ hlt_k₀
  have hu₀_valid : IsValidUpperBoundSet P ({u₀} : Finset (Fin 2 → ℝ)) := by
    refine ⟨?_, fun u₁ hu₁ u₂ hu₂ ↦ hanti1 u₁ hu₁ u₂ hu₂⟩
    intro z hz
    have hz_eq : z = u₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp hz)
    subst hz_eq
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · exact Optimization.isBinary_one
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_zero
      · fin_cases i
        simp [P, knapsack3BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
    · ext k
      fin_cases k
      · simp [P, knapsack3BOBLP, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [P, knapsack3BOBLP, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnot_dom :
      ¬ IsDominatedByUpperSet
          (sentinelLocalNadirPoints P.strictGlobalUpper {u₀} hanti1)
          P.relaxedNondominatedSet := by
    intro hdom
    have hL_root :
        IsValidLowerBoundSet (P.nodeImageSet (SubNode.root 3)) P.relaxedNondominatedSet := by
      have hroot_eq : P.nodeImageSet (SubNode.root 3) = P.imageSet := by
        rw [BOBLP.nodeImageSet_def, (P.nodeSets_root).1, ← P.imageSet_def]
      rw [hroot_eq]
      exact P.isValidLowerBoundSet_relaxedNondominatedSet.2.1
    have he₂_root : e₂ ∈ P.nodeFeasibleSet (SubNode.root 3) := by
      rw [(P.nodeSets_root).1]
      exact he₂_feas
    exact
      (fathom_by_dominance_sound hL_root hu₀_valid
        (fun _ hy ↦ P.le_strictGlobalUpper_of_mem_imageSet hy) hdom).2
        e₂ he₂_root he₂_eff
  exact ⟨hint0, hint1, hvac, he₂_eff, hnot_dom⟩

/-! ### 3. Counterexample 2: Algorithm 2 Loop & Strictness -/

/-- **Counterexample 2 (Algorithm 2 `\label{algo:dominance_test}`, Section 2.1.2)**:
For the sorted 3-point frontier $e = ((0, 4), (1, 1), (4, 0))$ with two segments:
1. $u_{\mathrm{out}} = (1/2, 2) \notin \mathrm{upperImage}(\mathrm{lowerBoundarySet}(e))$ (violates
   segment 1: $3(1/2) + 2 = 7/2 < 4$), yet satisfies segment 2 strictly ($1/2 + 3(2) = 13/2 > 4$),
   so returning `False` as soon as one segment satisfies $\lambda_j \cdot u > \lambda_j \cdot e_j$
   misses dominated points (`inLowerBoundaryUpperImage e u_out = false`);
2. $u_{\mathrm{on}} = (1, 1) \in \mathrm{lowerBoundarySet}(e) \subseteq
   \mathrm{upperImage}(\mathrm{lowerBoundarySet}(e))$ satisfies equality $\lambda_j \cdot u =
   \lambda_j \cdot e_j$ (not strict `>`) on both segments, while `inLowerBoundaryUpperImage e u_on
   = true`. -/
theorem algorithm2_verbatim_counterexample :
    let e : Fin 3 → Fin 2 → ℝ := ![![0, 4], ![1, 1], ![4, 0]]
    let uOut : Fin 2 → ℝ := ![1 / 2, 2]
    let uOn : Fin 2 → ℝ := ![1, 1]
    uOut ∉ upperImage (Multiobjective.lowerBoundarySet e) ∧
      Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ e 1 <
        Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ uOut ∧
      inLowerBoundaryUpperImage e uOut = false ∧
      uOn ∈ upperImage (Multiobjective.lowerBoundarySet e) ∧
      ¬ (Multiobjective.chordNormal (e 0) (e 1) ⬝ᵥ e 0 <
          Multiobjective.chordNormal (e 0) (e 1) ⬝ᵥ uOn) ∧
      ¬ (Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ e 1 <
          Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ uOn) ∧
      inLowerBoundaryUpperImage e uOn = true := by
  let e : Fin 3 → Fin 2 → ℝ := ![![0, 4], ![1, 1], ![4, 0]]
  let uOut : Fin 2 → ℝ := ![1 / 2, 2]
  let uOn : Fin 2 → ℝ := ![1, 1]
  have huOut_notMem : uOut ∉ upperImage (Multiobjective.lowerBoundarySet e) := by
    intro hmem
    obtain ⟨w, hw, hwu⟩ := mem_upperImage_iff.mp hmem
    obtain ⟨j, hj, hw_seg⟩ :=
      (Multiobjective.mem_lowerBoundarySet_iff_of_two_le (by decide : 2 ≤ 3)).mp hw
    rw [segment_eq_image] at hw_seg
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw_seg
    have h0 := hwu 0
    have h1 := hwu 1
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp [e, uOut] at h0 h1
      linarith
    · simp [e, uOut] at h0
      linarith
  have hseg2_gt :
      Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ e 1 <
        Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ uOut := by
    simp [e, uOut, dotProduct, Fin.sum_univ_two]
    norm_num
  have htest_out : inLowerBoundaryUpperImage e uOut = false := by
    rw [inLowerBoundaryUpperImage_eq_false_def (by decide)]
    rintro ⟨_, _, hsegs⟩
    have hs0 := hsegs 0 (by decide)
    simp [e, uOut, dotProduct, Fin.sum_univ_two] at hs0
    linarith
  have huOn_mem : uOn ∈ upperImage (Multiobjective.lowerBoundarySet e) := by
    have hself : e 1 ∈ Multiobjective.lowerBoundarySet e :=
      Multiobjective.mem_lowerBoundarySet_self e 1
    exact subset_upperImage _ hself
  have hnot_gt0 :
      ¬ (Multiobjective.chordNormal (e 0) (e 1) ⬝ᵥ e 0 <
          Multiobjective.chordNormal (e 0) (e 1) ⬝ᵥ uOn) := by
    simp [e, uOn, dotProduct, Fin.sum_univ_two]
  have hnot_gt1 :
      ¬ (Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ e 1 <
          Multiobjective.chordNormal (e 1) (e 2) ⬝ᵥ uOn) := by
    simp [e, uOn, dotProduct, Fin.sum_univ_two]
  have htest_on : inLowerBoundaryUpperImage e uOn = true := by
    rw [inLowerBoundaryUpperImage_eq_true_def (by decide)]
    refine ⟨by simp [e, uOn], by simp [e, uOn], fun j hj ↦ ?_⟩
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · simp [e, uOn, dotProduct, Fin.sum_univ_two]
    · simp [e, uOn, dotProduct, Fin.sum_univ_two]
  exact ⟨huOut_notMem, hseg2_gt, htest_out, huOn_mem, hnot_gt0, hnot_gt1, htest_on⟩

/-! ### 4. Counterexample 3: Lemma 2.1 (`sections/BOBB.tex:L196`) Single-Witness Integrity -/

/-- Concrete `BOBLP 2 3` with linearly independent objective rows $c_1 = (1, 1, 1)$ and
$c_2 = (1, 1, -1)$ under $-x_1 - x_2 \le -1$ and $x_3 \le 0$. -/
def equivEfficientBOBLP : BOBLP 2 3 where
  A := Matrix.of ![![(-1 : ℝ), -1, 0], ![0, 0, 1]]
  b := ![-1, 0]
  C := Matrix.of ![![(1 : ℝ), 1, 1], ![1, 1, -1]]

/-- **Counterexample 3 (Lemma 2.1 `sections/BOBB.tex:L196` under single-witness $|\mathcal{L}| = 1$
fathoming)**: on `equivEfficientBOBLP`, the root `BOLP` relaxation has singleton non-dominated
boundary $\widetilde{\mathcal{Y}}_N = \{(1, 1)\}$ ($|\mathcal{L}| = 1$) attained at binary basic
solution $x^{(a)} = (1, 0, 0) \in \mathcal{X}_E$, while $x^{(b)} = (0, 1, 0) \in \mathcal{X}_E$ is
a distinct globally efficient binary solution also achieving $(1, 1)$. Recording only $\{x^{(a)}\}$
at `(1, 1)` and pruning on $|\mathcal{L}| = 1$ yields $\mathcal{U} = \mathcal{Y}_N = \{(1, 1)\}$
in criteria space while $\mathcal{S}(\mathcal{U}) = \{x^{(a)}\} \subsetneq \mathcal{X}_E$. -/
theorem lemma_2_1_single_witness_counterexample :
    let P := equivEfficientBOBLP
    let xa : Fin 3 → ℝ := ![1, 0, 0]
    let xb : Fin 3 → ℝ := ![0, 1, 0]
    let stSingle := updateIncumbent (IncumbentState.empty 3) ![1, 1] {xa}
    P.C 0 ≠ P.C 1 ∧
      P.relaxedNondominatedSet = {![1, 1]} ∧
      xa ∈ P.efficientSet ∧
      xb ∈ P.efficientSet ∧
      xa ≠ xb ∧
      (stSingle.points : Set (Fin 2 → ℝ)) = P.nondominatedSet ∧
      xb ∉ stSingle.allSolutions := by
  let P := equivEfficientBOBLP
  let xa : Fin 3 → ℝ := ![1, 0, 0]
  let xb : Fin 3 → ℝ := ![0, 1, 0]
  have hC_indep : P.C 0 ≠ P.C 1 := by
    intro heq
    have h2 := congrFun heq 2
    simp [P, equivEfficientBOBLP] at h2
    norm_num at h2
  have hrel_ge : ∀ x ∈ P.relaxedSet, ![1, 1] ≤ P.obj x ∧ x 2 = 0 := by
    intro x hx
    have hx2_nn : 0 ≤ x 2 := (hx.1 2).1
    have hx2_le0 : x 2 ≤ 0 := by
      have hr1 := hx.2 1
      simpa [P, equivEfficientBOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hr1
    have hx2_zero : x 2 = 0 := le_antisymm hx2_le0 hx2_nn
    have hsum12 : 1 ≤ x 0 + x 1 := by
      have hr0 := hx.2 0
      simp [P, equivEfficientBOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr0
      linarith
    refine ⟨fun k ↦ ?_, hx2_zero⟩
    fin_cases k
    · simp [P, equivEfficientBOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2_zero]
      linarith
    · simp [P, equivEfficientBOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2_zero]
      linarith
  have hxa_feas : xa ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_zero
    · fin_cases i
      · simp [P, equivEfficientBOBLP, xa, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [P, equivEfficientBOBLP, xa, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxb_feas : xb ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
    · fin_cases i
      · simp [P, equivEfficientBOBLP, xb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [P, equivEfficientBOBLP, xb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxa_obj : P.obj xa = ![1, 1] := by
    ext k
    fin_cases k
    · simp [P, equivEfficientBOBLP, xa, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [P, equivEfficientBOBLP, xa, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxb_obj : P.obj xb = ![1, 1] := by
    ext k
    fin_cases k
    · simp [P, equivEfficientBOBLP, xb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [P, equivEfficientBOBLP, xb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrel_nd : P.relaxedNondominatedSet = {![1, 1]} := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy.1
      have hle := (hrel_ge x hx).1
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hy.2 ![1, 1] ⟨xa, P.feasibleSet_subset_relaxedSet hxa_feas, hxa_obj⟩
        (lt_of_le_of_ne hle (Ne.symm hne))
    · rw [Set.singleton_subset_iff]
      refine ⟨⟨xa, P.feasibleSet_subset_relaxedSet hxa_feas, hxa_obj⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ hlt
      exact not_lt_of_ge (hrel_ge x hx).1 hlt
  have hxa_eff : xa ∈ P.efficientSet := by
    refine ⟨hxa_feas, fun x' hx' hlt ↦ ?_⟩
    rw [hxa_obj] at hlt
    exact not_lt_of_ge (hrel_ge x' (P.feasibleSet_subset_relaxedSet hx')).1 hlt
  have hxb_eff : xb ∈ P.efficientSet := by
    refine ⟨hxb_feas, fun x' hx' hlt ↦ ?_⟩
    rw [hxb_obj] at hlt
    exact not_lt_of_ge (hrel_ge x' (P.feasibleSet_subset_relaxedSet hx')).1 hlt
  have hab_ne : xa ≠ xb := by
    intro heq
    have h0 := congrFun heq 0
    simp [xa, xb] at h0
  have hnd_eq : P.nondominatedSet = {![1, 1]} := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy.1
      have hle := (hrel_ge x (P.feasibleSet_subset_relaxedSet hx)).1
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hy.2 ![1, 1] ⟨xa, hxa_feas, hxa_obj⟩ (lt_of_le_of_ne hle (Ne.symm hne))
    · rw [Set.singleton_subset_iff]
      refine ⟨⟨xa, hxa_feas, hxa_obj⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ hlt
      exact not_lt_of_ge (hrel_ge x (P.feasibleSet_subset_relaxedSet hx)).1 hlt
  let stSingle := updateIncumbent (IncumbentState.empty 3) ![1, 1] {xa}
  have hst_pts : (stSingle.points : Set (Fin 2 → ℝ)) = P.nondominatedSet := by
    rw [hnd_eq]
    ext y
    simp [stSingle, (updateIncumbent_empty 3 ![1, 1] {xa}).1]
  have hxb_not_in : xb ∉ stSingle.allSolutions := by
    intro hmem
    obtain ⟨y, hy_pts, hx_dict⟩ := IncumbentState.mem_allSolutions_iff.mp hmem
    have hy_eq : y = ![1, 1] := by
      simpa [stSingle, (updateIncumbent_empty 3 ![1, 1] {xa}).1] using hy_pts
    subst hy_eq
    have hx_xa : xb ∈ ({xa} : Finset (Fin 3 → ℝ)) := by
      simpa [stSingle, (updateIncumbent_empty 3 ![1, 1] {xa}).2] using hx_dict
    exact hab_ne (Finset.mem_singleton.mp hx_xa).symm
  exact ⟨hC_indep, hrel_nd, hxa_eff, hxb_eff, hab_ne, hst_pts, hxb_not_in⟩

/-! ### 5. Counterexample 4: Lemma 3.2 -/

/-- **Counterexample 4 (Lemma 3.2 `\label{lem:lambda_valid_cut}`,
`sections/BOBC.tex:L165–177`)**:
1. (*Literal $\lambda^\perp$ invalidity*): on $\mathcal{X} = \{(1, 0), (0, 1)\} \subseteq
   \{0, 1\}^2$ with $z = \mathrm{id}$ and $\lambda = (1, 1) > 0$, both planar orthogonal vectors
   $\lambda^\perp_A = (-\lambda_2, \lambda_1) = (-1, 1)$ and
   $\lambda^\perp_B = (\lambda_2, -\lambda_1) = (1, -1)$ fail validity of $\lambda^\perp \cdot y
   \ge \lambda^\perp \cdot z(\hat{x})$ on $\mathcal{Y}$, whereas $\lambda \cdot y \ge \lambda \cdot
   z(\hat{x})$ (`lambdaCriteriaCut`) is valid and strictly separates $\tilde{y} = (0, 0)$.
2. (*Non-strict separation under non-unique $\lambda$-minimizer*): on $\mathcal{X} = \{(1, 0)\}$
   with $\lambda = (1, 1) > 0$, $\mathcal{X}' = \{x \in [0, 1]^2 : x_1 + x_2 \ge 1\}$,
   $\tilde{x} = (1/2, 1/2) \in \arg\min_{x \in \mathcal{X}'} \lambda \cdot z(x)$, and
   $\widehat{\mathcal{X}} = \{x \in \mathcal{X}' : x_2 \le 0\} = \{(1, 0)\}$, all hypotheses
   ($\mathrm{conv}(\mathcal{X}) \subseteq \widehat{\mathcal{X}} \subseteq \mathcal{X}'$,
   $\tilde{x} \notin \widehat{\mathcal{X}}$, $\hat{x} \in \arg\min_{\widehat{\mathcal{X}}}
   \lambda \cdot z$) hold yet $\lambda \cdot z(\tilde{x}) = 1 = \lambda \cdot z(\hat{x})$ (not
   `<`). -/
theorem lemma_3_2_perp_and_nonunique_counterexample :
    (∃ (P : BOBLP 1 2) (lam : Fin 2 → ℝ) (xHat : Fin 2 → ℝ),
      (∀ k, 0 < lam k) ∧
      xHat ∈ P.feasibleSet ∧
      IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) P.feasibleSet xHat ∧
      ¬ (∀ y ∈ P.imageSet, ![-lam 1, lam 0] ⬝ᵥ P.obj xHat ≤ ![-lam 1, lam 0] ⬝ᵥ y) ∧
      ∃ xHatB ∈ P.feasibleSet,
        IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) P.feasibleSet xHatB ∧
        ¬ (∀ y ∈ P.imageSet, ![lam 1, -lam 0] ⬝ᵥ P.obj xHatB ≤ ![lam 1, -lam 0] ⬝ᵥ y)) ∧
    (∃ (P : BOBLP 2 2) (lam : Fin 2 → ℝ) (X' XHat : Set (Fin 2 → ℝ)) (xTilde xHat : Fin 2 → ℝ),
      (∀ k, 0 < lam k) ∧
      convexHull ℝ P.feasibleSet ⊆ XHat ∧
      XHat ⊆ X' ∧
      X' ⊆ P.relaxedSet ∧
      xTilde ∈ X' ∧
      IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) X' xTilde ∧
      xTilde ∉ XHat ∧
      xHat ∈ XHat ∧
      IsMinOn (fun x ↦ lam ⬝ᵥ P.obj x) XHat xHat ∧
      ¬ (lam ⬝ᵥ P.obj xTilde < lam ⬝ᵥ P.obj xHat)) := by
  constructor
  · let P₁ : BOBLP 1 2 :=
      { A := Matrix.of ![![(-1 : ℝ), -1]]
        b := ![-1]
        C := Matrix.of ![![(1 : ℝ), 0], ![0, 1]] }
    let lam : Fin 2 → ℝ := ![1, 1]
    let xA : Fin 2 → ℝ := ![0, 1]
    let xB : Fin 2 → ℝ := ![1, 0]
    have hxA_feas : xA ∈ P₁.feasibleSet := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_one
      · fin_cases i
        simp [P₁, xA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hxB_feas : xB ∈ P₁.feasibleSet := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · exact Optimization.isBinary_one
        · exact Optimization.isBinary_zero
      · fin_cases i
        simp [P₁, xB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsum_ge1 : ∀ x ∈ P₁.feasibleSet, 1 ≤ lam ⬝ᵥ P₁.obj x := by
      intro x hx
      have hr := hx.2 0
      simp only [P₁, lam, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hr ⊢
      linarith
    have hxA_min : IsMinOn (fun x ↦ lam ⬝ᵥ P₁.obj x) P₁.feasibleSet xA := by
      intro x hx
      change lam ⬝ᵥ P₁.obj xA ≤ lam ⬝ᵥ P₁.obj x
      have hs := hsum_ge1 x hx
      have hval : lam ⬝ᵥ P₁.obj xA = 1 := by
        simp [P₁, lam, xA, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      exact hs
    have hxB_min : IsMinOn (fun x ↦ lam ⬝ᵥ P₁.obj x) P₁.feasibleSet xB := by
      intro x hx
      change lam ⬝ᵥ P₁.obj xB ≤ lam ⬝ᵥ P₁.obj x
      have hs := hsum_ge1 x hx
      have hval : lam ⬝ᵥ P₁.obj xB = 1 := by
        simp [P₁, lam, xB, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      exact hs
    refine ⟨P₁, lam, xA, ?_, hxA_feas, hxA_min, ?_, xB, hxB_feas, hxB_min, ?_⟩
    · intro k
      fin_cases k
      · simp [lam]
      · simp [lam]
    · intro hall
      have hfail := hall (P₁.obj xB) ⟨xB, hxB_feas, rfl⟩
      simp [P₁, lam, xA, xB, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hfail
      linarith
    · intro hall
      have hfail := hall (P₁.obj xA) ⟨xA, hxA_feas, rfl⟩
      simp [P₁, lam, xA, xB, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hfail
      linarith
  · let P₂ : BOBLP 2 2 :=
      { A := Matrix.of ![![(-1 : ℝ), -1], ![0, 2]]
        b := ![-1, 1]
        C := Matrix.of ![![(1 : ℝ), 0], ![0, 1]] }
    let lam : Fin 2 → ℝ := ![1, 1]
    let X' : Set (Fin 2 → ℝ) := P₂.relaxedSet
    let XHat : Set (Fin 2 → ℝ) := {x ∈ P₂.relaxedSet | x 1 ≤ 0}
    let xTilde : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xHat : Fin 2 → ℝ := ![1, 0]
    have hfeas_eq : P₂.feasibleSet = {xHat} := by
      apply Set.Subset.antisymm
      · intro x hx
        have hr0 := hx.2 0
        have hr1 := hx.2 1
        simp only [P₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 hr1
        have hx1_0 : x 1 = 0 := by
          rcases hx.1 1 with h0 | h1
          · exact h0
          · linarith
        have hx0_1 : x 0 = 1 := by
          rcases hx.1 0 with h0 | h1
          · linarith
          · exact h1
        rw [Set.mem_singleton_iff]
        ext j
        fin_cases j
        · exact hx0_1
        · exact hx1_0
      · rw [Set.singleton_subset_iff]
        refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
        · fin_cases j
          · exact Optimization.isBinary_one
          · exact Optimization.isBinary_zero
        · fin_cases i
          · simp [P₂, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · simp [P₂, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hxHat_XHat : xHat ∈ XHat :=
      ⟨P₂.feasibleSet_subset_relaxedSet (hfeas_eq ▸ Set.mem_singleton xHat), by simp [xHat]⟩
    have hconv_sub : convexHull ℝ P₂.feasibleSet ⊆ XHat := by
      rw [hfeas_eq, convexHull_singleton, Set.singleton_subset_iff]
      exact hxHat_XHat
    have hxTilde_X' : xTilde ∈ X' := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · norm_num [xTilde]
        · norm_num [xTilde]
      · fin_cases i
        · simp [P₂, xTilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          norm_num
        · simp [P₂, xTilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsum_X' : ∀ x ∈ X', 1 ≤ lam ⬝ᵥ P₂.obj x := by
      intro x hx
      have hr0 := hx.2 0
      simp only [P₂, lam, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 ⊢
      linarith
    have hxTilde_val : lam ⬝ᵥ P₂.obj xTilde = 1 := by
      simp [P₂, lam, xTilde, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hxHat_val : lam ⬝ᵥ P₂.obj xHat = 1 := by
      simp [P₂, lam, xHat, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨P₂, lam, X', XHat, xTilde, xHat, ?_, hconv_sub, Set.sep_subset _ _,
      Set.Subset.refl _, hxTilde_X', ?_, ?_, hxHat_XHat, ?_, ?_⟩
    · intro k
      fin_cases k
      · simp [lam]
      · simp [lam]
    · intro x hx
      change lam ⬝ᵥ P₂.obj xTilde ≤ lam ⬝ᵥ P₂.obj x
      rw [hxTilde_val]
      exact hsum_X' x hx
    · intro hmem
      have h1 : xTilde 1 ≤ 0 := hmem.2
      simp [xTilde] at h1
      linarith
    · intro x hx
      change lam ⬝ᵥ P₂.obj xHat ≤ lam ⬝ᵥ P₂.obj x
      rw [hxHat_val]
      exact hsum_X' x hx.1
    · rw [hxTilde_val, hxHat_val]
      exact lt_irrefl 1

/-! ### 6. Counterexample 5: Test Problem 4 Non-Equivalence -/

/-- Concrete 4-variable knapsack `BOBLP 1 4`: $2 x_1 + 2 x_2 + 2 x_3 + 3 x_4 \le 3$ with
$c_1 = (-3, 0, -2, -5/2)$ and $c_2 = (0, -3, -2, -5/2)$. -/
noncomputable def multiPoint4BOBLP : BOBLP 1 4 where
  A := Matrix.of ![![(2 : ℝ), 2, 2, 3]]
  b := ![3]
  C := Matrix.of ![![(-3 : ℝ), 0, -2, -5 / 2], ![0, -3, -2, -5 / 2]]

/-- **Counterexample 5 (Test problem 4 `\label{def:multi_point_sep}`,
`sections/BOBC.tex:L194–196`)**:
on `multiPoint4BOBLP`, let $\tilde{y}^L = (-4, -1)$ and $\tilde{y}^R = (-1, -4)$ with exact relaxed
preimage fibers $S(y) = \{x \in \widetilde{\mathcal{X}} \mid z(x) = y\}$. Then:
1. $\tilde{y}^L, \tilde{y}^R \in \widetilde{\mathcal{Y}}_N$, with singleton relaxed preimage fibers
   $S(\tilde{y}^L) = \{(1, 0, 1/2, 0)\}$ and $S(\tilde{y}^R) = \{(0, 1, 1/2, 0)\}$;
2. **Solution-space multi-point separation holds**: the single valid clique/cover inequality
   $x_1 + x_2 + x_3 + x_4 \le 1$ separates $S(\tilde{y}^L) \cup S(\tilde{y}^R)$ from $\mathcal{X}$;
3. **Criteria-space multi-point separation is `False`**: **no** single valid criteria-space
   inequality $\pi \cdot y \le \omega$ separates $\{\tilde{y}^L, \tilde{y}^R\}$ from $\mathcal{Y}$,
   because $\frac{1}{2}\tilde{y}^L + \frac{1}{2}\tilde{y}^R = (-5/2, -5/2) = z(0, 0, 0, 1) \in
   \mathcal{Y}$! -/
theorem multipoint_criteria_vs_solution_counterexample :
    let P := multiPoint4BOBLP
    let yL : Fin 2 → ℝ := ![-4, -1]
    let yR : Fin 2 → ℝ := ![-1, -4]
    let S : (Fin 2 → ℝ) → Set (Fin 4 → ℝ) := fun y ↦ {x ∈ P.relaxedSet | P.obj x = y}
    yL ∈ P.relaxedNondominatedSet ∧
      yR ∈ P.relaxedNondominatedSet ∧
      S yL = {![1, 0, 1 / 2, 0]} ∧
      S yR = {![0, 1, 1 / 2, 0]} ∧
      MultiPointSolutionSep P {yL, yR} S ∧
      ¬ MultiPointCriteriaSep P {yL, yR} := by
  let P := multiPoint4BOBLP
  let yL : Fin 2 → ℝ := ![-4, -1]
  let yR : Fin 2 → ℝ := ![-1, -4]
  let xL : Fin 4 → ℝ := ![1, 0, 1 / 2, 0]
  let xR : Fin 4 → ℝ := ![0, 1, 1 / 2, 0]
  let e₄ : Fin 4 → ℝ := ![0, 0, 0, 1]
  let S : (Fin 2 → ℝ) → Set (Fin 4 → ℝ) := fun y ↦ {x ∈ P.relaxedSet | P.obj x = y}
  have hxL_rel : xL ∈ P.relaxedSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · norm_num [xL]
      · norm_num [xL]
      · norm_num [xL]
      · norm_num [xL]
    · fin_cases i
      simp [P, multiPoint4BOBLP, xL, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
  have hxR_rel : xR ∈ P.relaxedSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · norm_num [xR]
      · norm_num [xR]
      · norm_num [xR]
      · norm_num [xR]
    · fin_cases i
      simp [P, multiPoint4BOBLP, xR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
  have hxL_obj : P.obj xL = yL := by
    ext k
    fin_cases k
    · simp [P, multiPoint4BOBLP, xL, yL, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
    · simp [P, multiPoint4BOBLP, xL, yL, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hxR_obj : P.obj xR = yR := by
    ext k
    fin_cases k
    · simp [P, multiPoint4BOBLP, xR, yR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [P, multiPoint4BOBLP, xR, yR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num
  have hbound_L : ∀ x ∈ P.relaxedSet,
      (-4 : ℝ) ≤ P.obj x 0 ∧ (P.obj x 0 ≤ -4 → x = xL) := by
    intro x hx
    have hx0_nn := (hx.1 0).1
    have hx0_le1 := (hx.1 0).2
    have hx1_nn := (hx.1 1).1
    have hx2_nn := (hx.1 2).1
    have hx3_nn := (hx.1 3).1
    have hcap : 2 * x 0 + 2 * x 1 + 2 * x 2 + 3 * x 3 ≤ 3 := by
      simpa [P, multiPoint4BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
        hx.2 0
    have hobj0 : P.obj x 0 = -3 * x 0 - 2 * x 2 - (5 / 2) * x 3 := by
      simp [P, multiPoint4BOBLP, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    refine ⟨by linarith, fun hle ↦ ?_⟩
    rw [hobj0] at hle
    have h0_eq : x 0 = 1 := by linarith
    have h1_eq : x 1 = 0 := by linarith
    have h3_eq : x 3 = 0 := by linarith
    have h2_eq : x 2 = 1 / 2 := by linarith
    ext j
    fin_cases j
    · exact h0_eq
    · exact h1_eq
    · exact h2_eq
    · exact h3_eq
  have hbound_R : ∀ x ∈ P.relaxedSet,
      (-4 : ℝ) ≤ P.obj x 1 ∧ (P.obj x 1 ≤ -4 → x = xR) := by
    intro x hx
    have hx0_nn := (hx.1 0).1
    have hx1_nn := (hx.1 1).1
    have hx1_le1 := (hx.1 1).2
    have hx2_nn := (hx.1 2).1
    have hx3_nn := (hx.1 3).1
    have hcap : 2 * x 0 + 2 * x 1 + 2 * x 2 + 3 * x 3 ≤ 3 := by
      simpa [P, multiPoint4BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
        hx.2 0
    have hobj1 : P.obj x 1 = -3 * x 1 - 2 * x 2 - (5 / 2) * x 3 := by
      simp [P, multiPoint4BOBLP, BOBLP.obj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    refine ⟨by linarith, fun hle ↦ ?_⟩
    rw [hobj1] at hle
    have h1_eq : x 1 = 1 := by linarith
    have h0_eq : x 0 = 0 := by linarith
    have h3_eq : x 3 = 0 := by linarith
    have h2_eq : x 2 = 1 / 2 := by linarith
    ext j
    fin_cases j
    · exact h0_eq
    · exact h1_eq
    · exact h2_eq
    · exact h3_eq
  have hyL_nd : yL ∈ P.relaxedNondominatedSet := by
    refine ⟨⟨xL, hxL_rel, hxL_obj⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hlt
    rw [Pi.lt_def] at hlt
    have hx_eq := (hbound_L x hx).2 (by simpa [yL] using hlt.1 0)
    subst hx_eq
    rw [hxL_obj] at hlt
    obtain ⟨_, k, hk⟩ := hlt
    exact lt_irrefl _ hk
  have hyR_nd : yR ∈ P.relaxedNondominatedSet := by
    refine ⟨⟨xR, hxR_rel, hxR_obj⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hlt
    rw [Pi.lt_def] at hlt
    have hx_eq := (hbound_R x hx).2 (by simpa [yR] using hlt.1 1)
    subst hx_eq
    rw [hxR_obj] at hlt
    obtain ⟨_, k, hk⟩ := hlt
    exact lt_irrefl _ hk
  have hSyL : S yL = {xL} := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_singleton_iff]
      apply (hbound_L x hx.1).2
      rw [hx.2]
      simp [yL]
    · rw [Set.singleton_subset_iff]
      exact ⟨hxL_rel, hxL_obj⟩
  have hSyR : S yR = {xR} := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_singleton_iff]
      apply (hbound_R x hx.1).2
      rw [hx.2]
      simp [yR]
    · rw [Set.singleton_subset_iff]
      exact ⟨hxR_rel, hxR_obj⟩
  have hsol_sep : MultiPointSolutionSep P {yL, yR} S := by
    let cut1 : LinearCut 4 := { coeffs := fun _ ↦ 1, rhs := 1 }
    have hvalid_cut1 : IsValidSolutionCut P cut1 := by
      intro x hx
      have hcap : 2 * x 0 + 2 * x 1 + 2 * x 2 + 3 * x 3 ≤ 3 := by
        simpa [P, multiPoint4BOBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using
          hx.2 0
      have h2le : ∑ j : Fin 4, (2 : ℝ) * x j ≤ 3 := by
        simp only [Fin.sum_univ_four]
        linarith [(hx.1 3).mem_Icc.1]
      have hs1 := knapsack_wt2_cap3_sum_le_one hx.1 h2le
      simpa [cut1, LinearCut.holds_iff, dotProduct] using hs1
    refine ⟨cut1, hvalid_cut1, fun y hy x hx ↦ ?_⟩
    rcases hy with rfl | hy
    · rw [hSyL, Set.mem_singleton_iff] at hx
      subst hx
      simp [cut1, xL, dotProduct, Fin.sum_univ_four]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [hSyR, Set.mem_singleton_iff] at hx
      subst hx
      simp [cut1, xR, dotProduct, Fin.sum_univ_four]
  have hnot_crit_sep : ¬ MultiPointCriteriaSep P {yL, yR} := by
    rintro ⟨d, hvalid_d, hsep_d⟩
    have he₄_feas : e₄ ∈ P.feasibleSet := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_zero
        · exact Optimization.isBinary_one
      · fin_cases i
        simp [P, multiPoint4BOBLP, e₄, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hd_e₄ : d.coeffs ⬝ᵥ P.obj e₄ ≤ d.rhs := hvalid_d e₄ he₄_feas
    have hl_gt : d.rhs < d.coeffs ⬝ᵥ yL := hsep_d yL (Or.inl rfl)
    have hr_gt : d.rhs < d.coeffs ⬝ᵥ yR := hsep_d yR (Or.inr rfl)
    have hmid :
        d.coeffs ⬝ᵥ P.obj e₄ =
          (1 / 2 : ℝ) * (d.coeffs ⬝ᵥ yL) + (1 / 2 : ℝ) * (d.coeffs ⬝ᵥ yR) := by
      simp [P, multiPoint4BOBLP, e₄, yL, yR, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    linarith
  exact ⟨hyL_nd, hyR_nd, hSyL, hSyR, hsol_sep, hnot_crit_sep⟩

/-! ### 7. Counterexample 6: Suboptimal Primal Limit Invalidates Criteria Cut (Section 3.3.1) -/

/-- **Counterexample 6 (`sections/BOBC.tex:L415` vs `sections/experiments.tex:L45`)**:
if `xLimit ∈ P.feasibleSet` is a suboptimal feasible binary primal solution found under a time/node
limit (rather than a dual / cut-strengthened LP relaxation lower bound), the hyperplane
$\lambda \cdot y \ge \lambda \cdot z(x_{\mathrm{limit}})$ cuts off true efficient points of
$\mathcal{Y}$ (`¬ IsValidCriteriaCut P (lambdaCriteriaCut P lam xLimit)`). -/
theorem suboptimal_primal_limit_counterexample :
    let P := knapsack3BOBLP
    let lam : Fin 2 → ℝ := ![1, 1]
    let xSubopt : Fin 3 → ℝ := 0
    xSubopt ∈ P.feasibleSet ∧
      ¬ IsValidCriteriaCut P (lambdaCriteriaCut P lam xSubopt) := by
  let P := knapsack3BOBLP
  let lam : Fin 2 → ℝ := ![1, 1]
  let xSubopt : Fin 3 → ℝ := 0
  have hx0_feas : xSubopt ∈ P.feasibleSet := by
    refine ⟨Optimization.isBinaryVec_zero, fun i ↦ ?_⟩
    fin_cases i
    simp [P, knapsack3BOBLP, xSubopt]
  refine ⟨hx0_feas, fun hvalid ↦ ?_⟩
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]
  have he₁_feas : e₁ ∈ P.feasibleSet := by
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · exact Optimization.isBinary_one
      · exact Optimization.isBinary_zero
      · exact Optimization.isBinary_zero
    · fin_cases i
      simp [P, knapsack3BOBLP, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hholds := hvalid e₁ he₁_feas
  rw [lambdaCriteriaCut_holds_iff] at hholds
  simp [knapsack3BOBLP, e₁, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two] at hholds
  linarith

end Papers.arxiv_2410_08722
