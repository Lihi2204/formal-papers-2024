module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.SimpleReduction

/-!
# Section 4.5 (Part 2): Theorem 4.14 Uniqueness, `2 × 2` L-Domain, and Small-Array Simplicity

This module formalizes in Lean with standard axioms Theorem 4.14, the worked `2 × 2` L-domain
exact solution (`eq_x37`–`eq_x40`), and the small-array simplicity classification
(`6v_perm4.tex:1061-1171`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Theorem 4.14 (`theorem_unique_case`, `6v_perm4.tex:1065-1115`)**: for any `r ≠ 0`, any simple
   convex `k × l` array `I`, and any `x : RealGrid k`, `y : RealGrid l` with
   `IsNonDegenerate x y I`, there exists a positive-cross-ratio solution `(φ, ψ)` to
   `IsAlgebraicCrossRatioSolution r x y I`, and any two solutions differ by a global Möbius
   transformation `M : MoebiusCoeff`.
2. **Exact `2 × 2` L-domain solution (`6v_perm4.tex:1119-1154`, `eq_x37`–`eq_x40`)**:
   non-degeneracy criterion `1 < a + b`, closed-form functions `lDomainPhi`, `lDomainPsi`,
   `lDomainPsiReal` solving `eq_x37`–`eq_x40` and `eq_poly_3`, and strict positivity of the cell
   ansatz density `g(x, y)` on all three active cells `(0, a) × (0, b)`, `(a, 1) × (0, b)`, and
   `(0, a) × (b, 1)`.
3. **Small-array simplicity classification (`6v_perm4.tex:1061-1062, 1168-1171`)**:
   * Disconnected block-diagonal `2 × 2` counterexample `diagTwoByTwo = ((1, 0), (0, 1))`: convex
     and non-degenerate for `x = y = (0, 1/2, 1)` yet not simple.
   * Every connected convex array (`IsConvexArray I ∧ HasAdjacentRowOverlap I`) of size `k × 1`,
     `1 × l`, `2 × 2`, `3 × 2`, or `2 × 3` (covering `2×1, 1×2, 3×1, 2×2, 1×3, 3×2, 2×3`) is
     simple.
   * For `3 × 3`, `simpleArray33_1` and `simpleArray33_2` are simple, whereas the two hexagonal
     7-entry convex arrays `hexArray₁` and `hexArray₂` are connected and convex yet not simple.

## Main declarations

* `Papers.arxiv_2408_14446.theorem_unique_case`: Theorem 4.14 (`Theorem_unique_case`).
* `Papers.arxiv_2408_14446.lDomain_isNonDegenerate_iff`,
  `Papers.arxiv_2408_14446.lDomain_exact_solution`,
  `Papers.arxiv_2408_14446.lDomain_density_pos`: worked `2 × 2` L-domain (`eq_x37`–`eq_x40`).
* `Papers.arxiv_2408_14446.diagTwoByTwo_convex_nonDegenerate_not_simple`,
  `Papers.arxiv_2408_14446.isSimpleConvexArray_of_col_one`,
  `Papers.arxiv_2408_14446.isSimpleConvexArray_of_row_one`,
  `Papers.arxiv_2408_14446.isSimpleConvexArray_two_by_two`,
  `Papers.arxiv_2408_14446.isSimpleConvexArray_three_by_two`,
  `Papers.arxiv_2408_14446.isSimpleConvexArray_two_by_three`,
  `Papers.arxiv_2408_14446.hexArray₁_convex_not_simple`,
  `Papers.arxiv_2408_14446.hexArray₂_convex_not_simple`: small-array simplicity classification.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 1. Theorem 4.14: Uniqueness up to Möbius Transformations (`6v_perm4.tex:1065-1115`) -/

private theorem theorem_unique_case_aux {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) {r : ℝ} (hr : r ≠ 0) :
    ∀ (x : RealGrid k) (y : RealGrid l), IsNonDegenerate x y I →
      (∃ φ ψ, IsAlgebraicCrossRatioSolution r x y I φ ψ ∧
        ∀ u v, I u v = true →
          0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)) ∧
      (∀ φ₁ ψ₁ φ₂ ψ₂,
        IsAlgebraicCrossRatioSolution r x y I φ₁ ψ₁ →
        IsAlgebraicCrossRatioSolution r x y I φ₂ ψ₂ →
        ∃ M : MoebiusCoeff,
          (∀ i, φ₂ i = M.act (φ₁ i)) ∧ (∀ j, ψ₂ j = M.act (ψ₁ j))) := by
  induction hs with
  | @base I h00 =>
    intro x y hnd
    have hstep_eq : x.step 0 = y.step 0 := by
      have ht := hnd.total_length_eq
      have hx := x.sum_step; have hy := y.sum_step
      simp only [Fin.sum_univ_one] at hx hy
      linarith
    have hexp_pos : 0 < Real.exp (r * x.step 0) := Real.exp_pos _
    have hexp_ne1 : Real.exp (r * x.step 0) ≠ 1 :=
      exp_ne_one_of_ne_zero (mul_ne_zero hr (x.step_pos 0).ne')
    refine ⟨?_, ?_⟩
    · let w₁ : ℝ := 1 - Real.exp (-r * x.step 0)
      have hw₁_ne1 : w₁ ≠ 1 := by
        dsimp [w₁]; intro h1; exact (Real.exp_pos _).ne' (by linarith)
      let φ : Fin 2 → OnePoint ℝ := ![((0 : ℝ) : OnePoint ℝ), (w₁ : OnePoint ℝ)]
      let ψ : Fin 2 → OnePoint ℝ := ![∞, ((1 : ℝ) : OnePoint ℝ)]
      have hcr : projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) = Real.exp (r * x.step 0) := by
        dsimp only [φ, ψ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [projCrossRatio_zero_coe_infty_one]
        dsimp only [w₁]
        have h1 : 1 - (1 - Real.exp (-r * x.step 0)) = Real.exp (-r * x.step 0) := by ring
        rw [h1, one_div, ← Real.exp_neg]; congr 1; ring
      refine ⟨φ, ψ, ⟨fun u v _ ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩, fun u v _ ↦ ?_⟩
      · fin_cases u; fin_cases v
        dsimp only [φ, ψ]
        simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨OnePoint.coe_ne_infty 0, mt OnePoint.coe_eq_coe.mp zero_ne_one,
          OnePoint.coe_ne_infty w₁, mt OnePoint.coe_eq_coe.mp hw₁_ne1⟩
      · fin_cases u; simp [h00, hcr]
      · fin_cases v; simp [h00, hcr, hstep_eq]
      · fin_cases u; fin_cases v
        simpa [Fin.zero_eta] using hcr.symm ▸ hexp_pos
    · intro φ₁ ψ₁ φ₂ ψ₂ hs₁ hs₂
      obtain ⟨h1_00, h1_01, _, _⟩ := hs₁.1 0 0 h00
      obtain ⟨h2_00, h2_01, _, _⟩ := hs₂.1 0 0 h00
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h1_00 h1_01 h2_00 h2_01
      have hcr₁ : Real.exp (r * x.step 0) = projCrossRatio (φ₁ 0) (φ₁ 1) (ψ₁ 0) (ψ₁ 1) := by
        simpa [h00] using hs₁.2.1 0
      have hcr₂ : Real.exp (r * x.step 0) = projCrossRatio (φ₂ 0) (φ₂ 1) (ψ₂ 0) (ψ₂ 1) := by
        simpa [h00] using hs₂.2.1 0
      have hψ₁_ne : ψ₁ 0 ≠ ψ₁ 1 := by
        intro heq
        rw [heq, projCrossRatio_def] at hcr₁
        have hd1 := projDet_ne_zero_iff.mpr h1_01.symm
        have hd2 := projDet_ne_zero_iff.mpr (hs₁.1 0 0 h00).2.2.2.symm
        exact hexp_ne1 (hcr₁.trans (div_self (mul_ne_zero hd1 hd2)))
      have hψ₂_ne : ψ₂ 0 ≠ ψ₂ 1 := by
        intro heq
        rw [heq, projCrossRatio_def] at hcr₂
        have hd1 := projDet_ne_zero_iff.mpr h2_01.symm
        have hd2 := projDet_ne_zero_iff.mpr (hs₂.1 0 0 h00).2.2.2.symm
        exact hexp_ne1 (hcr₂.trans (div_self (mul_ne_zero hd1 hd2)))
      obtain ⟨M₁, hM₁_0, hM₁_inf, hM₁_1⟩ :=
        MoebiusCoeff.exists_moebius_triple h1_00 hψ₁_ne h1_01
      obtain ⟨M₂, hM₂_0, hM₂_inf, hM₂_1⟩ :=
        MoebiusCoeff.exists_moebius_triple h2_00 hψ₂_ne h2_01
      let M := M₂.inv.mul M₁
      refine ⟨M, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i
        · dsimp only [M]; rw [MoebiusCoeff.act_mul, Fin.zero_eta, hM₁_0, ← hM₂_0,
            MoebiusCoeff.act_inv_left]
        · have huniq_z := (unique_single_crossRatio h2_00 hψ₂_ne h2_01 hexp_pos hexp_ne1).2
          have hM_cr : projCrossRatio (φ₂ 0) (M.act (φ₁ 1)) (ψ₂ 0) (ψ₂ 1) =
              Real.exp (r * x.step 0) := by
            have hm0 : φ₂ 0 = M.act (φ₁ 0) := by
              dsimp [M]; rw [MoebiusCoeff.act_mul, hM₁_0, ← hM₂_0, MoebiusCoeff.act_inv_left]
            have hminf : ψ₂ 0 = M.act (ψ₁ 0) := by
              dsimp [M]; rw [MoebiusCoeff.act_mul, hM₁_inf, ← hM₂_inf, MoebiusCoeff.act_inv_left]
            have hm1 : ψ₂ 1 = M.act (ψ₁ 1) := by
              dsimp [M]; rw [MoebiusCoeff.act_mul, hM₁_1, ← hM₂_1, MoebiusCoeff.act_inv_left]
            rw [hm0, hminf, hm1, M.projCrossRatio_act]
            exact hcr₁.symm
          exact huniq_z _ _ hcr₂.symm hM_cr
      · fin_cases j
        · dsimp only [M]; rw [MoebiusCoeff.act_mul, Fin.zero_eta, hM₁_inf, ← hM₂_inf,
            MoebiusCoeff.act_inv_left]
        · dsimp only [M]; rw [MoebiusCoeff.act_mul, Fin.mk_one, hM₁_1, ← hM₂_1,
            MoebiusCoeff.act_inv_left]
  | @removeLastCol k' l' I hconv v₀ huniq hrem ih =>
    exact step_removeLastCol hrem.isConvexArray_and_pos.2.1 hr hconv v₀ huniq
      hrem.isConvexArray ih
  | @removeFirstCol k' l' I hconv v₀ huniq hrem ih =>
    intro x y hnd
    have hk' : 0 < k' := hrem.isConvexArray_and_pos.2.1
    have hdel_eq : deleteCol (revBothMatrix I) (Fin.last k') = revBothMatrix (deleteCol I 0) := by
      ext u v
      simp only [deleteCol_apply, revBothMatrix_apply, Fin.succAbove_last,
        Fin.succAbove_zero, Fin.rev_castSucc]
    have huniq_rev : ∀ v : Fin l', revBothMatrix I (Fin.last k') v = true ↔ v = v₀.rev := by
      intro v
      simp only [revBothMatrix_apply, Fin.rev_last, huniq v.rev]
      exact ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    have hrem_rev_conv : IsConvexArray (deleteCol (revBothMatrix I) (Fin.last k')) := by
      rw [hdel_eq]; exact hrem.isConvexArray.revBoth
    have ih_rev : ∀ (x' : RealGrid k') (y' : RealGrid l'),
        IsNonDegenerate x' y' (deleteCol (revBothMatrix I) (Fin.last k')) →
        (∃ φ' ψ', IsAlgebraicCrossRatioSolution r x' y'
            (deleteCol (revBothMatrix I) (Fin.last k')) φ' ψ' ∧
          ∀ u v, deleteCol (revBothMatrix I) (Fin.last k') u v = true →
            0 < projCrossRatio (φ' u.castSucc) (φ' u.succ) (ψ' v.castSucc) (ψ' v.succ)) ∧
        (∀ φ₁' ψ₁' φ₂' ψ₂',
          IsAlgebraicCrossRatioSolution r x' y'
            (deleteCol (revBothMatrix I) (Fin.last k')) φ₁' ψ₁' →
          IsAlgebraicCrossRatioSolution r x' y'
            (deleteCol (revBothMatrix I) (Fin.last k')) φ₂' ψ₂' →
          ∃ M : MoebiusCoeff,
            (∀ i, φ₂' i = M.act (φ₁' i)) ∧ (∀ j, ψ₂' j = M.act (ψ₁' j))) := by
      intro x' y' hnd'
      rw [hdel_eq] at hnd' ⊢
      have hnd_unrev : IsNonDegenerate x'.rev y'.rev (deleteCol I 0) := by
        simpa only [revBothMatrix_revBothMatrix] using isNonDegenerate_revBoth hnd'
      obtain ⟨⟨φ₀, ψ₀, hs₀, hp₀⟩, hu₀⟩ := ih x'.rev y'.rev hnd_unrev
      refine ⟨⟨fun i ↦ φ₀ i.rev, fun j ↦ ψ₀ j.rev, ?_, fun u v hIu ↦ ?_⟩,
        fun φ₁' ψ₁' φ₂' ψ₂' hs₁' hs₂' ↦ ?_⟩
      · simpa only [RealGrid.rev_rev] using
          (isAlgebraicCrossRatioSolution_revBoth_iff r x'.rev y'.rev (deleteCol I 0) φ₀ ψ₀).mpr hs₀
      · dsimp only
        rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_succ, projCrossRatio_rev_both]
        exact hp₀ u.rev v.rev hIu
      · have s1 : IsAlgebraicCrossRatioSolution r x'.rev y'.rev (deleteCol I 0)
            (fun i ↦ φ₁' i.rev) (fun j ↦ ψ₁' j.rev) := by
          simpa only [revBothMatrix_revBothMatrix] using
            (isAlgebraicCrossRatioSolution_revBoth_iff r x' y'
              (revBothMatrix (deleteCol I 0)) φ₁' ψ₁').mpr hs₁'
        have s2 : IsAlgebraicCrossRatioSolution r x'.rev y'.rev (deleteCol I 0)
            (fun i ↦ φ₂' i.rev) (fun j ↦ ψ₂' j.rev) := by
          simpa only [revBothMatrix_revBothMatrix] using
            (isAlgebraicCrossRatioSolution_revBoth_iff r x' y'
              (revBothMatrix (deleteCol I 0)) φ₂' ψ₂').mpr hs₂'
        obtain ⟨M, hMφ, hMψ⟩ := hu₀ _ _ _ _ s1 s2
        exact ⟨M, fun i ↦ by simpa using hMφ i.rev, fun j ↦ by simpa using hMψ j.rev⟩
    obtain ⟨⟨φ_r, ψ_r, hs_r, hp_r⟩, hu_r⟩ := step_removeLastCol hk' hr hconv.revBoth v₀.rev
      huniq_rev hrem_rev_conv ih_rev x.rev y.rev (isNonDegenerate_revBoth hnd)
    refine ⟨⟨fun i ↦ φ_r i.rev, fun j ↦ ψ_r j.rev, ?_, fun u v hIuv ↦ ?_⟩,
      fun φ₁ ψ₁ φ₂ ψ₂ hs₁ hs₂ ↦ ?_⟩
    · exact (isAlgebraicCrossRatioSolution_revBoth_iff r x y I
        (fun i ↦ φ_r i.rev) (fun j ↦ ψ_r j.rev)).mp (by simpa [Fin.rev_rev] using hs_r)
    · dsimp only
      rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_succ, projCrossRatio_rev_both]
      exact hp_r u.rev v.rev (by simpa only [revBothMatrix_apply, Fin.rev_rev] using hIuv)
    · have s1 := (isAlgebraicCrossRatioSolution_revBoth_iff r x y I φ₁ ψ₁).mpr hs₁
      have s2 := (isAlgebraicCrossRatioSolution_revBoth_iff r x y I φ₂ ψ₂).mpr hs₂
      obtain ⟨M, hMφ, hMψ⟩ := hu_r _ _ _ _ s1 s2
      exact ⟨M, fun i ↦ by simpa using hMφ i.rev, fun j ↦ by simpa using hMψ j.rev⟩
  | @removeLastRow k' l' I hconv u₀ huniq hrem ih =>
    intro x y hnd
    have hl' : 0 < l' := hrem.isConvexArray_and_pos.2.2
    have ih_tr : ∀ (y' : RealGrid l') (x' : RealGrid k'),
        IsNonDegenerate y' x' (deleteCol I.transpose (Fin.last l')) →
        (∃ ψ' φ', IsAlgebraicCrossRatioSolution r y' x'
            (deleteCol I.transpose (Fin.last l')) ψ' φ' ∧
          ∀ v u, deleteCol I.transpose (Fin.last l') v u = true →
            0 < projCrossRatio (ψ' v.castSucc) (ψ' v.succ) (φ' u.castSucc) (φ' u.succ)) ∧
        (∀ ψ₁' φ₁' ψ₂' φ₂',
          IsAlgebraicCrossRatioSolution r y' x'
            (deleteCol I.transpose (Fin.last l')) ψ₁' φ₁' →
          IsAlgebraicCrossRatioSolution r y' x'
            (deleteCol I.transpose (Fin.last l')) ψ₂' φ₂' →
          ∃ M : MoebiusCoeff,
            (∀ j, ψ₂' j = M.act (ψ₁' j)) ∧ (∀ i, φ₂' i = M.act (φ₁' i))) := by
      intro y' x' hnd'
      obtain ⟨⟨φ₀, ψ₀, hs₀, hp₀⟩, hu₀⟩ := ih x' y' hnd'.transpose
      refine ⟨⟨ψ₀, φ₀, (isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₀ ψ₀).mpr hs₀,
        fun v u hvu ↦ projCrossRatio_swap_pairs _ _ _ _ ▸ hp₀ u v hvu⟩,
        fun ψ₁' φ₁' ψ₂' φ₂' s1 s2 ↦ ?_⟩
      obtain ⟨M, hMφ, hMψ⟩ := hu₀ φ₁' ψ₁' φ₂' ψ₂'
        ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₁' ψ₁').mp s1)
        ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₂' ψ₂').mp s2)
      exact ⟨M, hMψ, hMφ⟩
    obtain ⟨⟨ψ₀, φ₀, hs₀, hp₀⟩, hu₀⟩ := step_removeLastCol hl' hr hconv.transpose u₀ huniq
      hrem.isConvexArray.transpose ih_tr y x hnd.transpose
    refine ⟨⟨φ₀, ψ₀, (isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₀ ψ₀).mp hs₀,
      fun u v huv ↦ projCrossRatio_swap_pairs _ _ _ _ ▸ hp₀ v u huv⟩,
      fun φ₁ ψ₁ φ₂ ψ₂ s1 s2 ↦ ?_⟩
    obtain ⟨M, hMψ, hMφ⟩ := hu₀ ψ₁ φ₁ ψ₂ φ₂
      ((isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₁ ψ₁).mpr s1)
      ((isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₂ ψ₂).mpr s2)
    exact ⟨M, hMφ, hMψ⟩
  | @removeFirstRow k' l' I hconv u₀ huniq hrem ih =>
    intro x y hnd
    have hl' : 0 < l' := hrem.isConvexArray_and_pos.2.2
    let J := (revBothMatrix I).transpose
    have hJ_conv : IsConvexArray J := hconv.revBoth.transpose
    have hdel_J : deleteCol J (Fin.last l') = (revBothMatrix (deleteRow I 0)).transpose := by
      ext v u
      simp only [J, deleteCol_apply, Matrix.transpose_apply, revBothMatrix_apply,
        deleteRow_apply, Fin.succAbove_last, Fin.succAbove_zero, Fin.rev_castSucc]
    have huniq_J : ∀ u : Fin k', J (Fin.last l') u = true ↔ u = u₀.rev := by
      intro u
      simp only [J, Matrix.transpose_apply, revBothMatrix_apply, Fin.rev_last, huniq u.rev]
      exact ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    have hrem_J_conv : IsConvexArray (deleteCol J (Fin.last l')) := by
      rw [hdel_J]; exact hrem.isConvexArray.revBoth.transpose
    have ih_J : ∀ (y' : RealGrid l') (x' : RealGrid k'),
        IsNonDegenerate y' x' (deleteCol J (Fin.last l')) →
        (∃ ψ' φ', IsAlgebraicCrossRatioSolution r y' x' (deleteCol J (Fin.last l')) ψ' φ' ∧
          ∀ v u, deleteCol J (Fin.last l') v u = true →
            0 < projCrossRatio (ψ' v.castSucc) (ψ' v.succ) (φ' u.castSucc) (φ' u.succ)) ∧
        (∀ ψ₁' φ₁' ψ₂' φ₂',
          IsAlgebraicCrossRatioSolution r y' x' (deleteCol J (Fin.last l')) ψ₁' φ₁' →
          IsAlgebraicCrossRatioSolution r y' x' (deleteCol J (Fin.last l')) ψ₂' φ₂' →
          ∃ M : MoebiusCoeff,
            (∀ j, ψ₂' j = M.act (ψ₁' j)) ∧ (∀ i, φ₂' i = M.act (φ₁' i))) := by
      intro y' x' hnd'
      rw [hdel_J] at hnd' ⊢
      have hnd_orig : IsNonDegenerate x'.rev y'.rev (deleteRow I 0) := by
        have hmat : revBothMatrix (revBothMatrix (deleteRow I 0)).transpose.transpose =
            deleteRow I 0 := by ext; simp [revBothMatrix_apply, Fin.rev_rev]
        exact hmat ▸ isNonDegenerate_revBoth hnd'.transpose
      obtain ⟨⟨φ₀, ψ₀, hs₀, hp₀⟩, hu₀⟩ := ih x'.rev y'.rev hnd_orig
      refine ⟨⟨fun j ↦ ψ₀ j.rev, fun i ↦ φ₀ i.rev, ?_, fun v u hvu ↦ ?_⟩,
        fun ψ₁' φ₁' ψ₂' φ₂' s1 s2 ↦ ?_⟩
      · apply (isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ _ _).mpr
        simpa only [RealGrid.rev_rev] using
          (isAlgebraicCrossRatioSolution_revBoth_iff r x'.rev y'.rev (deleteRow I 0) φ₀ ψ₀).mpr hs₀
      · dsimp only
        rw [projCrossRatio_swap_pairs, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc,
          Fin.rev_succ, projCrossRatio_rev_both]
        exact hp₀ u.rev v.rev hvu
      · have s1' : IsAlgebraicCrossRatioSolution r x'.rev y'.rev (deleteRow I 0)
            (fun i ↦ φ₁' i.rev) (fun j ↦ ψ₁' j.rev) := by
          simpa only [revBothMatrix_revBothMatrix] using
            (isAlgebraicCrossRatioSolution_revBoth_iff r x' y'
              (revBothMatrix (deleteRow I 0)) φ₁' ψ₁').mpr
              ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₁' ψ₁').mp s1)
        have s2' : IsAlgebraicCrossRatioSolution r x'.rev y'.rev (deleteRow I 0)
            (fun i ↦ φ₂' i.rev) (fun j ↦ ψ₂' j.rev) := by
          simpa only [revBothMatrix_revBothMatrix] using
            (isAlgebraicCrossRatioSolution_revBoth_iff r x' y'
              (revBothMatrix (deleteRow I 0)) φ₂' ψ₂').mpr
              ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₂' ψ₂').mp s2)
        obtain ⟨M, hMφ, hMψ⟩ := hu₀ _ _ _ _ s1' s2'
        exact ⟨M, fun j ↦ by simpa using hMψ j.rev, fun i ↦ by simpa using hMφ i.rev⟩
    obtain ⟨⟨ψ_r, φ_r, hs_r, hp_r⟩, hu_r⟩ := step_removeLastCol hl' hr hJ_conv u₀.rev huniq_J
      hrem_J_conv ih_J y.rev x.rev (isNonDegenerate_revBoth hnd).transpose
    refine ⟨⟨fun i ↦ φ_r i.rev, fun j ↦ ψ_r j.rev, ?_, fun u v huv ↦ ?_⟩,
      fun φ₁ ψ₁ φ₂ ψ₂ s1 s2 ↦ ?_⟩
    · have ht := (isAlgebraicCrossRatioSolution_transpose_iff r x.rev y.rev _ φ_r ψ_r).mp hs_r
      exact (isAlgebraicCrossRatioSolution_revBoth_iff r x y I
        (fun i ↦ φ_r i.rev) (fun j ↦ ψ_r j.rev)).mp (by simpa [Fin.rev_rev] using ht)
    · dsimp only
      rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_succ, projCrossRatio_rev_both,
        ← projCrossRatio_swap_pairs]
      exact hp_r v.rev u.rev
        (by simpa only [J, Matrix.transpose_apply, revBothMatrix_apply, Fin.rev_rev] using huv)
    · have s1' := (isAlgebraicCrossRatioSolution_transpose_iff r x.rev y.rev _ _ _).mpr
        ((isAlgebraicCrossRatioSolution_revBoth_iff r x y I φ₁ ψ₁).mpr s1)
      have s2' := (isAlgebraicCrossRatioSolution_transpose_iff r x.rev y.rev _ _ _).mpr
        ((isAlgebraicCrossRatioSolution_revBoth_iff r x y I φ₂ ψ₂).mpr s2)
      obtain ⟨M, hMψ, hMφ⟩ := hu_r _ _ _ _ s1' s2'
      exact ⟨M, fun i ↦ by simpa using hMφ i.rev, fun j ↦ by simpa using hMψ j.rev⟩
  | @mergeFullCols k' l' I _ u₀ hfull₁ hfull₂ hrem ih =>
    exact step_mergeFullCols hrem.isConvexArray_and_pos.2.2 hr u₀ hfull₁ hfull₂ ih
  | @mergeFullRows k' l' I _ v₀ hfull₁ hfull₂ hrem ih =>
    intro x y hnd
    have hk' : 0 < k' := hrem.isConvexArray_and_pos.2.1
    have hdel_eq : deleteCol I.transpose v₀.succ = (deleteRow I v₀.castSucc).transpose := by
      ext v u
      simp only [deleteCol_apply, Matrix.transpose_apply, deleteRow_apply]
      rcases lt_trichotomy v v₀ with hlt | hv_eq | hgt
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
      · rw [hv_eq, Fin.succAbove_of_castSucc_lt _ _ v₀.castSucc_lt_succ,
          Fin.succAbove_of_le_castSucc _ _ le_rfl, hfull₁ u, hfull₂ u]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)]
    have ih_tr : ∀ (y' : RealGrid l') (x' : RealGrid k'),
        IsNonDegenerate y' x' (deleteCol I.transpose v₀.succ) →
        (∃ ψ' φ', IsAlgebraicCrossRatioSolution r y' x'
            (deleteCol I.transpose v₀.succ) ψ' φ' ∧
          ∀ v u, deleteCol I.transpose v₀.succ v u = true →
            0 < projCrossRatio (ψ' v.castSucc) (ψ' v.succ) (φ' u.castSucc) (φ' u.succ)) ∧
        (∀ ψ₁' φ₁' ψ₂' φ₂',
          IsAlgebraicCrossRatioSolution r y' x' (deleteCol I.transpose v₀.succ) ψ₁' φ₁' →
          IsAlgebraicCrossRatioSolution r y' x' (deleteCol I.transpose v₀.succ) ψ₂' φ₂' →
          ∃ M : MoebiusCoeff,
            (∀ j, ψ₂' j = M.act (ψ₁' j)) ∧ (∀ i, φ₂' i = M.act (φ₁' i))) := by
      intro y' x' hnd'
      rw [hdel_eq] at hnd' ⊢
      obtain ⟨⟨φ₀, ψ₀, hs₀, hp₀⟩, hu₀⟩ := ih x' y' hnd'.transpose
      refine ⟨⟨ψ₀, φ₀, (isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₀ ψ₀).mpr hs₀,
        fun v u hvu ↦ projCrossRatio_swap_pairs _ _ _ _ ▸ hp₀ u v hvu⟩,
        fun ψ₁' φ₁' ψ₂' φ₂' s1 s2 ↦ ?_⟩
      obtain ⟨M, hMφ, hMψ⟩ := hu₀ φ₁' ψ₁' φ₂' ψ₂'
        ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₁' ψ₁').mp s1)
        ((isAlgebraicCrossRatioSolution_transpose_iff r x' y' _ φ₂' ψ₂').mp s2)
      exact ⟨M, hMψ, hMφ⟩
    obtain ⟨⟨ψ₀, φ₀, hs₀, hp₀⟩, hu₀⟩ := step_mergeFullCols hk' hr v₀ hfull₁ hfull₂ ih_tr
      y x hnd.transpose
    refine ⟨⟨φ₀, ψ₀, (isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₀ ψ₀).mp hs₀,
      fun u v huv ↦ projCrossRatio_swap_pairs _ _ _ _ ▸ hp₀ v u huv⟩,
      fun φ₁ ψ₁ φ₂ ψ₂ s1 s2 ↦ ?_⟩
    obtain ⟨M, hMψ, hMφ⟩ := hu₀ ψ₁ φ₁ ψ₂ φ₂
      ((isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₁ ψ₁).mpr s1)
      ((isAlgebraicCrossRatioSolution_transpose_iff r x y I φ₂ ψ₂).mpr s2)
    exact ⟨M, hMφ, hMψ⟩

/-- **Theorem 4.14 (`Theorem_unique_case`, `6v_perm4.tex:1065-1115`)**: fix `r ≠ 0`, a simple convex
`k × l` array `I`, and strictly increasing grids `x : RealGrid k`, `y : RealGrid l` such that
`IsNonDegenerate x y I`. Then there exists a positive-cross-ratio solution `(φ, ψ)` to
`IsAlgebraicCrossRatioSolution r x y I`, and any two solutions differ by a global Möbius
transformation `M : MoebiusCoeff`. -/
theorem theorem_unique_case {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) {r : ℝ} (hr : r ≠ 0)
    (x : RealGrid k) (y : RealGrid l) (hnd : IsNonDegenerate x y I) :
    (∃ φ ψ, IsAlgebraicCrossRatioSolution r x y I φ ψ ∧
      ∀ u v, I u v = true →
        0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ)) ∧
    (∀ φ₁ ψ₁ φ₂ ψ₂,
      IsAlgebraicCrossRatioSolution r x y I φ₁ ψ₁ →
      IsAlgebraicCrossRatioSolution r x y I φ₂ ψ₂ →
      ∃ M : MoebiusCoeff,
        (∀ i, φ₂ i = M.act (φ₁ i)) ∧ (∀ j, ψ₂ j = M.act (ψ₁ j))) :=
  theorem_unique_case_aux hs hr x y hnd

/-! ### 2. Exact `2 × 2` L-Domain Solution (`eq_x37`–`eq_x40`, `6v_perm4.tex:1119-1154`) -/

/-- `2 × 2` L-shaped array active on `(0, a) × (0, b) ∪ (a, 1) × (0, b) ∪ (0, a) × (b, 1)`
(`I 0 0 = I 1 0 = I 0 1 = true`, `I 1 1 = false`, `6v_perm4.tex:1119, 1153`). -/
def lDomainArray : Matrix (Fin 2) (Fin 2) Bool :=
  Matrix.of fun u v ↦ !(u == 1 && v == 1)

/-- Two-interval `UnitGrid 2` with interior split `0 < a < 1` (`![0, a, 1]`). -/
def twoStepUnitGrid (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : UnitGrid 2 where
  toRealGrid :=
    { pts := ![0, a, 1]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith }
  pts_zero := rfl
  pts_last := rfl

theorem lDomainArray_isSimpleConvexArray : IsSimpleConvexArray lDomainArray := by
  have hconv : IsConvexArray lDomainArray := by
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u
      · exact ⟨⟨0, rfl⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
          fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
            revert h1 h2 hv1 hv2 <;> decide⟩
      · exact ⟨⟨0, rfl⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
          fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
            revert h1 h2 hv1 hv2 <;> decide⟩
    · fin_cases v
      · exact ⟨⟨0, rfl⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
          fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
            revert h1 h2 hu1 hu2 <;> decide⟩
      · exact ⟨⟨0, rfl⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
          fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
            revert h1 h2 hu1 hu2 <;> decide⟩
  refine IsSimpleConvexArray.removeLastCol hconv 0
    (fun v ↦ by fin_cases v <;> decide) ?_
  have hconv1 : IsConvexArray (deleteCol lDomainArray (Fin.last 1)) := by
    refine ⟨fun u ↦ ⟨⟨0, by fin_cases u; rfl⟩, fun _ v _ _ _ _ _ ↦ by
        fin_cases u; fin_cases v <;> rfl⟩,
      fun v ↦ ⟨⟨0, by fin_cases v <;> rfl⟩, fun _ u _ _ _ _ _ ↦ by
        fin_cases u; fin_cases v <;> rfl⟩⟩
  refine IsSimpleConvexArray.removeLastRow hconv1 0
    (fun u ↦ by fin_cases u; decide) ?_
  exact IsSimpleConvexArray.base rfl

/-- **Non-degeneracy criterion for the `2 × 2` L-domain (`6v_perm4.tex:1134`)**: for `0 < a < 1` and
`0 < b < 1`, `(twoStepUnitGrid a, twoStepUnitGrid b, lDomainArray)` is non-degenerate if and only if
`1 < a + b`. -/
theorem lDomain_isNonDegenerate_iff {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    IsNonDegenerate (twoStepUnitGrid a ha0 ha1).toRealGrid
      (twoStepUnitGrid b hb0 hb1).toRealGrid lDomainArray ↔ 1 < a + b := by
  have hx0 : (twoStepUnitGrid a ha0 ha1).toRealGrid.step 0 = a := by
    simp [RealGrid.step_def, twoStepUnitGrid]
  have hx1 : (twoStepUnitGrid a ha0 ha1).toRealGrid.step 1 = 1 - a := by
    simp [RealGrid.step_def, twoStepUnitGrid]
  have hy0 : (twoStepUnitGrid b hb0 hb1).toRealGrid.step 0 = b := by
    simp [RealGrid.step_def, twoStepUnitGrid]
  have hy1 : (twoStepUnitGrid b hb0 hb1).toRealGrid.step 1 = 1 - b := by
    simp [RealGrid.step_def, twoStepUnitGrid]
  refine ⟨fun ⟨B, hB0, hBpos, hrow, hcol⟩ ↦ ?_, fun hab ↦ ?_⟩
  · have h11_0 : B 1 1 = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ Bool.false_ne_true ((hBpos 1 1).mp hp)) (hB0 1 1)
    have hr1 := hrow 1; simp only [Fin.sum_univ_two, h11_0, add_zero, hx1] at hr1
    have hc1 := hcol 1; simp only [Fin.sum_univ_two, h11_0, add_zero, hy1] at hc1
    have hr0 := hrow 0; simp only [Fin.sum_univ_two, hc1, hx0] at hr0
    have h00_pos : 0 < B 0 0 := (hBpos 0 0).mpr rfl
    linarith
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun u v ↦
      if u = 0 ∧ v = 0 then a + b - 1
      else if u = 1 ∧ v = 0 then 1 - a
      else if u = 0 ∧ v = 1 then 1 - b
      else 0
    refine ⟨B, fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> dsimp [B] <;> linarith
    · fin_cases u <;> fin_cases v <;> simp [B, lDomainArray] <;> linarith
    · fin_cases u <;> simp [Fin.sum_univ_two, B, hx0, hx1]
    · fin_cases v <;> simp [Fin.sum_univ_two, B, hy0, hy1]

/-- Exact function `φ(x)` for the `2 × 2` L-domain (`6v_perm4.tex:1146-1147`). -/
def lDomainPhi (r a b x : ℝ) : ℝ :=
  if x ≤ a then
    ((1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a))) * (1 - Real.exp (-r * x))
  else
    1 - Real.exp (-r * (x + b - 1))

/-- Finite real formula for `ψ(y)` on `(0, 1]` (`6v_perm4.tex:1149-1151`). -/
def lDomainPsiReal (r a b y : ℝ) : ℝ :=
  if y ≤ b then
    (1 - Real.exp (-r * b)) / (1 - Real.exp (-r * y))
  else
    (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * (a + y - 1)))

/-- Exact projective function `ψ(y)` for the `2 × 2` L-domain (`6v_perm4.tex:1149-1151`, with
`ψ(0) = ∞`). -/
def lDomainPsi (r a b y : ℝ) : OnePoint ℝ :=
  if y = 0 then ∞ else ((lDomainPsiReal r a b y : ℝ) : OnePoint ℝ)

/-- **Exact `2 × 2` L-domain solution (`eq_x37`–`eq_x40`, `6v_perm4.tex:1119-1154`)**: for
`0 < a < 1`, `0 < b < 1`, `1 < a + b`, and `r ≠ 0`, `lDomainPhi` and `lDomainPsi` evaluate at the
grid points `(0, a, 1)` and `(0, b, 1)` to the exact values in `(4.29)–(4.30)`, solve `eq_x37`,
`eq_x38`, `eq_x39`, and `IsAlgebraicCrossRatioSolution`, and solve `eq_poly_3` at all intermediate
points `x ∈ [0, 1]` and `y ∈ [0, 1]`. -/
theorem lDomain_exact_solution {a b r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : 1 < a + b) (hr : r ≠ 0) :
    let xg := twoStepUnitGrid a ha0 ha1
    let yg := twoStepUnitGrid b hb0 hb1
    let φg : Fin 3 → OnePoint ℝ := fun i ↦ ((lDomainPhi r a b (xg i) : ℝ) : OnePoint ℝ)
    let ψg : Fin 3 → OnePoint ℝ := fun j ↦ lDomainPsi r a b (yg j)
    lDomainPhi r a b 0 = 0 ∧
    lDomainPhi r a b a = 1 - Real.exp (-r * (a + b - 1)) ∧
    lDomainPhi r a b 1 = 1 - Real.exp (-r * b) ∧
    lDomainPsi r a b 0 = ∞ ∧
    lDomainPsi r a b b = (1 : ℝ) ∧
    lDomainPsi r a b 1 =
      (((1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a)) : ℝ) : OnePoint ℝ) ∧
    projCrossRatio (φg 1) (φg 2) (ψg 0) (ψg 1) = Real.exp (r * (1 - a)) ∧
    projCrossRatio (φg 0) (φg 1) (ψg 1) (ψg 2) = Real.exp (r * (1 - b)) ∧
    projCrossRatio (φg 0) (φg 1) (ψg 0) (ψg 1) = Real.exp (r * (a + b - 1)) ∧
    IsAlgebraicCrossRatioSolution r xg.toRealGrid yg.toRealGrid lDomainArray φg ψg ∧
    (∀ s ∈ Set.Icc (0 : ℝ) a,
      Real.exp (r * s) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b s) ∞ (lDomainPsi r a b 1)) ∧
    (∀ s ∈ Set.Icc a 1,
      Real.exp (r * (s - a)) =
        projCrossRatio (lDomainPhi r a b a) (lDomainPhi r a b s) ∞ (1 : ℝ)) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) b,
      Real.exp (r * t) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b 1) ∞ (lDomainPsi r a b t)) ∧
    (∀ t ∈ Set.Icc b 1,
      Real.exp (r * (t - b)) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b a) (1 : ℝ) (lDomainPsi r a b t)) := by
  intro xg yg φg ψg
  have h1m_ea : 1 - Real.exp (-r * a) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr) ha0.ne')).symm
  have h1m_eb : 1 - Real.exp (-r * b) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr) hb0.ne')).symm
  have h1m_eab : 1 - Real.exp (-r * (a + b - 1)) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hr) (by linarith))).symm
  have hφ0 : lDomainPhi r a b 0 = 0 := by simp [lDomainPhi, ha0.le]
  have hφa : lDomainPhi r a b a = 1 - Real.exp (-r * (a + b - 1)) := by
    dsimp only [lDomainPhi]; rw [ite_eq_left le_rfl, div_mul_cancel₀ _ h1m_ea]
  have hφ1 : lDomainPhi r a b 1 = 1 - Real.exp (-r * b) := by
    dsimp only [lDomainPhi]; rw [ite_eq_right (not_le.mpr ha1)]; ring_nf
  have hψ0 : lDomainPsi r a b 0 = ∞ := by simp [lDomainPsi]
  have hψb : lDomainPsi r a b b = (1 : ℝ) := by
    dsimp only [lDomainPsi, lDomainPsiReal]
    rw [ite_eq_right hb0.ne', ite_eq_left le_rfl, div_self h1m_eb]
  have hψ1 : lDomainPsi r a b 1 =
      (((1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a)) : ℝ) : OnePoint ℝ) := by
    dsimp only [lDomainPsi, lDomainPsiReal]
    rw [ite_eq_right one_ne_zero, ite_eq_right (not_le.mpr hb1)]; ring_nf
  have hpoly3_x1 : ∀ s ∈ Set.Icc (0 : ℝ) a,
      Real.exp (r * s) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b s) ∞ (lDomainPsi r a b 1) := by
    intro s hs
    rw [hψ1, projCrossRatio_def]
    simp only [projDet_coe_coe, projDet_infty_coe, sub_zero, mul_one, one_mul]
    dsimp only [lDomainPhi]
    rw [ite_eq_left hs.2]
    set Q := (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a))
    have hQ_ne : Q ≠ 0 := div_ne_zero h1m_eab h1m_ea
    have hden : Q - Q * (1 - Real.exp (-r * s)) = Q * Real.exp (-r * s) := by ring
    have hdiv : Q / (Q * Real.exp (-r * s)) = 1 / Real.exp (-r * s) := by
      field_simp [hQ_ne]
    rw [hden, hdiv, one_div, ← Real.exp_neg]
    congr 1; ring
  have hpoly3_x2 : ∀ s ∈ Set.Icc a 1,
      Real.exp (r * (s - a)) =
        projCrossRatio (lDomainPhi r a b a) (lDomainPhi r a b s) ∞ (1 : ℝ) := by
    intro s hs
    have hφs_val : lDomainPhi r a b s = 1 - Real.exp (-r * (s + b - 1)) := by
      by_cases hsa : s = a
      · subst hsa; exact hφa
      · have hgt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
        dsimp only [lDomainPhi]; rw [ite_eq_right (not_le.mpr hgt)]
    rw [hφa, hφs_val, projCrossRatio_def]
    simp only [projDet_coe_coe, projDet_infty_coe, mul_one, one_mul]
    have h1 : (1 : ℝ) - (1 - Real.exp (-r * (a + b - 1))) = Real.exp (-r * (a + b - 1)) := by ring
    have h2 : (1 : ℝ) - (1 - Real.exp (-r * (s + b - 1))) = Real.exp (-r * (s + b - 1)) := by ring
    rw [h1, h2, ← Real.exp_sub]
    congr 1; ring
  have hpoly3_y1 : ∀ t ∈ Set.Ioc (0 : ℝ) b,
      Real.exp (r * t) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b 1) ∞ (lDomainPsi r a b t) := by
    intro t ht
    have hψt : lDomainPsi r a b t =
        (((1 - Real.exp (-r * b)) / (1 - Real.exp (-r * t)) : ℝ) : OnePoint ℝ) := by
      dsimp only [lDomainPsi, lDomainPsiReal]; rw [ite_eq_right ht.1.ne', ite_eq_left ht.2]
    rw [hφ1, hψt, projCrossRatio_def]
    simp only [projDet_coe_coe, projDet_infty_coe, sub_zero, mul_one, one_mul]
    have h1m_et : 1 - Real.exp (-r * t) ≠ 0 :=
      sub_ne_zero.mpr (exp_ne_one_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr) ht.1.ne')).symm
    set Eb := Real.exp (-r * b)
    set Et := Real.exp (-r * t)
    have hEt_ne : Et ≠ 0 := (Real.exp_pos (-r * t)).ne'
    have h1m_eb' : 1 - Eb ≠ 0 := h1m_eb
    have h1m_et' : 1 - Et ≠ 0 := h1m_et
    have hrew : ((1 - Eb) / (1 - Et)) / ((1 - Eb) / (1 - Et) - (1 - Eb)) = 1 / Et := by
      field_simp [h1m_eb', h1m_et', hEt_ne]; ring
    rw [hrew, one_div]; dsimp only [Et]; rw [← Real.exp_neg]; congr 1; ring
  have hpoly3_y2 : ∀ t ∈ Set.Icc b 1,
      Real.exp (r * (t - b)) =
        projCrossRatio (0 : ℝ) (lDomainPhi r a b a) (1 : ℝ) (lDomainPsi r a b t) := by
    intro t ht
    have hψt : lDomainPsi r a b t =
        (((1 - Real.exp (-r * (a + b - 1))) /
          (1 - Real.exp (-r * (a + t - 1))) : ℝ) : OnePoint ℝ) := by
      by_cases htb : t = b
      · subst htb; rw [hψb, div_self h1m_eab]
      · have hgt : b < t := lt_of_le_of_ne ht.1 (Ne.symm htb)
        dsimp only [lDomainPsi, lDomainPsiReal]
        rw [ite_eq_right (hb0.trans hgt).ne', ite_eq_right (not_le.mpr hgt)]
    rw [hφa, hψt, projCrossRatio_coe]
    have h1m_eat : 1 - Real.exp (-r * (a + t - 1)) ≠ 0 :=
      sub_ne_zero.mpr (exp_ne_one_of_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr hr) (by linarith [ht.1]))).symm
    set Eab := Real.exp (-r * (a + b - 1))
    set Eat := Real.exp (-r * (a + t - 1))
    have hEat_ne : Eat ≠ 0 := (Real.exp_pos (-r * (a + t - 1))).ne'
    have h1m_eab' : 1 - Eab ≠ 0 := h1m_eab
    have h1m_eat' : 1 - Eat ≠ 0 := h1m_eat
    have hrew : (((1 - Eab) / (1 - Eat) - 0) * (1 - (1 - Eab))) /
        ((1 - 0) * ((1 - Eab) / (1 - Eat) - (1 - Eab))) = Eab / Eat := by
      field_simp [h1m_eab', h1m_eat', hEat_ne]; ring
    rw [hrew]; dsimp only [Eab, Eat]; rw [← Real.exp_sub]; congr 1; ring
  have hφg0 : φg 0 = (0 : ℝ) := by simp [φg, xg, twoStepUnitGrid, hφ0]
  have hφg1 : φg 1 = (lDomainPhi r a b a : OnePoint ℝ) := by simp [φg, xg, twoStepUnitGrid]
  have hφg2 : φg 2 = (lDomainPhi r a b 1 : OnePoint ℝ) := by simp [φg, xg, twoStepUnitGrid]
  have hψg0 : ψg 0 = ∞ := by simp [ψg, yg, twoStepUnitGrid, hψ0]
  have hψg1 : ψg 1 = (1 : ℝ) := by simp [ψg, yg, twoStepUnitGrid, hψb]
  have hψg2 : ψg 2 = lDomainPsi r a b 1 := by simp [ψg, yg, twoStepUnitGrid]
  have heq_x37 : projCrossRatio (φg 1) (φg 2) (ψg 0) (ψg 1) = Real.exp (r * (1 - a)) := by
    rw [hφg1, hφg2, hψg0, hψg1]; exact (hpoly3_x2 1 ⟨ha1.le, le_rfl⟩).symm
  have heq_x38 : projCrossRatio (φg 0) (φg 1) (ψg 1) (ψg 2) = Real.exp (r * (1 - b)) := by
    rw [hφg0, hφg1, hψg1, hψg2]; exact (hpoly3_y2 1 ⟨hb1.le, le_rfl⟩).symm
  have heq_x39 : projCrossRatio (φg 0) (φg 1) (ψg 0) (ψg 1) = Real.exp (r * (a + b - 1)) := by
    rw [hφg0, hφg1, hψg0, hψg1, hφa, projCrossRatio_zero_coe_infty_one]
    have h1 : 1 - (1 - Real.exp (-r * (a + b - 1))) = Real.exp (-r * (a + b - 1)) := by ring
    rw [h1, one_div, ← Real.exp_neg]; congr 1; ring
  have hsol : IsAlgebraicCrossRatioSolution r xg.toRealGrid yg.toRealGrid lDomainArray φg ψg := by
    have hφa_ne1 : (lDomainPhi r a b a : OnePoint ℝ) ≠ (1 : ℝ) :=
      mt OnePoint.coe_eq_coe.mp fun h ↦
        (Real.exp_pos (-r * (a + b - 1))).ne' (by linarith [hφa])
    have hφ1_ne1 : (lDomainPhi r a b 1 : OnePoint ℝ) ≠ (1 : ℝ) :=
      mt OnePoint.coe_eq_coe.mp fun h ↦ (Real.exp_pos (-r * b)).ne' (by linarith [hφ1])
    have h0_ne_ψ2 : ((0 : ℝ) : OnePoint ℝ) ≠ ψg 2 := by
      rw [hψg2, hψ1]
      exact mt OnePoint.coe_eq_coe.mp (div_ne_zero h1m_eab h1m_ea).symm
    have hφa_ne_ψ2 : (lDomainPhi r a b a : OnePoint ℝ) ≠ ψg 2 := by
      rw [hψg2, hψ1, hφa]
      refine mt OnePoint.coe_eq_coe.mp fun heq ↦ ?_
      have hm := (eq_div_iff h1m_ea).mp heq
      have h1 : 1 - Real.exp (-r * a) = 1 := mul_left_cancel₀ h1m_eab (by linarith)
      exact (Real.exp_pos (-r * a)).ne' (by linarith)
    refine ⟨fun u v hIuv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          hφg0, hφg1, hψg0, hψg1]
        exact ⟨OnePoint.coe_ne_infty 0, mt OnePoint.coe_eq_coe.mp zero_ne_one,
          OnePoint.coe_ne_infty _, hφa_ne1⟩
      · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.mk_one,
          Fin.castSucc_one, Fin.succ_one_eq_two, hφg0, hφg1, hψg1]
        exact ⟨mt OnePoint.coe_eq_coe.mp zero_ne_one, h0_ne_ψ2, hφa_ne1, hφa_ne_ψ2⟩
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.castSucc_one, Fin.succ_one_eq_two,
          Fin.castSucc_zero, Fin.succ_zero_eq_one, hφg1, hφg2, hψg0, hψg1]
        exact ⟨OnePoint.coe_ne_infty _, hφa_ne1, OnePoint.coe_ne_infty _, hφ1_ne1⟩
      · exfalso; exact Bool.false_ne_true hIuv
    · fin_cases u
      · have hst : xg.toRealGrid.step 0 = a := by simp [RealGrid.step_def, xg, twoStepUnitGrid]
        rw [Fin.zero_eta, hst, Fin.prod_univ_two]
        change Real.exp (r * a) =
          (if lDomainArray 0 0 = true then projCrossRatio (φg 0) (φg 1) (ψg 0) (ψg 1) else 1) *
          (if lDomainArray 0 1 = true then projCrossRatio (φg 0) (φg 1) (ψg 1) (ψg 2) else 1)
        have h00 : lDomainArray 0 0 = true := rfl
        have h01 : lDomainArray 0 1 = true := rfl
        rw [h00, h01, ite_eq_left rfl, ite_eq_left rfl, heq_x39, heq_x38, ← Real.exp_add]
        congr 1; ring
      · have hst : xg.toRealGrid.step 1 = 1 - a := by simp [RealGrid.step_def, xg, twoStepUnitGrid]
        rw [Fin.mk_one, hst, Fin.prod_univ_two]
        change Real.exp (r * (1 - a)) =
          (if lDomainArray 1 0 = true then projCrossRatio (φg 1) (φg 2) (ψg 0) (ψg 1) else 1) *
          (if lDomainArray 1 1 = true then projCrossRatio (φg 1) (φg 2) (ψg 1) (ψg 2) else 1)
        have h10 : lDomainArray 1 0 = true := rfl
        have h11 : lDomainArray 1 1 = false := rfl
        rw [h10, h11, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one, heq_x37]
    · fin_cases v
      · have hst : yg.toRealGrid.step 0 = b := by simp [RealGrid.step_def, yg, twoStepUnitGrid]
        rw [Fin.zero_eta, hst, Fin.prod_univ_two]
        change Real.exp (r * b) =
          (if lDomainArray 0 0 = true then projCrossRatio (φg 0) (φg 1) (ψg 0) (ψg 1) else 1) *
          (if lDomainArray 1 0 = true then projCrossRatio (φg 1) (φg 2) (ψg 0) (ψg 1) else 1)
        have h00 : lDomainArray 0 0 = true := rfl
        have h10 : lDomainArray 1 0 = true := rfl
        rw [h00, h10, ite_eq_left rfl, ite_eq_left rfl, heq_x39, heq_x37, ← Real.exp_add]
        congr 1; ring
      · have hst : yg.toRealGrid.step 1 = 1 - b := by simp [RealGrid.step_def, yg, twoStepUnitGrid]
        rw [Fin.mk_one, hst, Fin.prod_univ_two]
        change Real.exp (r * (1 - b)) =
          (if lDomainArray 0 1 = true then projCrossRatio (φg 0) (φg 1) (ψg 1) (ψg 2) else 1) *
          (if lDomainArray 1 1 = true then projCrossRatio (φg 1) (φg 2) (ψg 1) (ψg 2) else 1)
        have h01 : lDomainArray 0 1 = true := rfl
        have h11 : lDomainArray 1 1 = false := rfl
        rw [h01, h11, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one, heq_x38]
  exact ⟨hφ0, hφa, hφ1, hψ0, hψb, hψ1, heq_x37, heq_x38, heq_x39, hsol,
    hpoly3_x1, hpoly3_x2, hpoly3_y1, hpoly3_y2⟩

/-- **Strict positivity of the `2 × 2` L-domain ansatz density (`6v_perm4.tex:1153`)**: on all
three active open cells `(0, a) × (0, b)`, `(a, 1) × (0, b)`, and `(0, a) × (b, 1)`,
`lDomainPhi r a b x ≠ lDomainPsiReal r a b y` and
`0 < -(1 / r) * (deriv (lDomainPhi r a b) x * deriv (lDomainPsiReal r a b) y) /
  (lDomainPhi r a b x - lDomainPsiReal r a b y) ^ 2`. -/
theorem lDomain_density_pos {a b r x y : ℝ} (ha0 : 0 < a) (_ha1 : a < 1)
    (hb0 : 0 < b) (_hb1 : b < 1) (hab : 1 < a + b) (hr : r ≠ 0)
    (hcell : (x ∈ Set.Ioo 0 a ∧ y ∈ Set.Ioo 0 b) ∨
      (x ∈ Set.Ioo a 1 ∧ y ∈ Set.Ioo 0 b) ∨
      (x ∈ Set.Ioo 0 a ∧ y ∈ Set.Ioo b 1)) :
    lDomainPhi r a b x ≠ lDomainPsiReal r a b y ∧
      0 < -(1 / r) * (deriv (lDomainPhi r a b) x * deriv (lDomainPsiReal r a b) y) /
        (lDomainPhi r a b x - lDomainPsiReal r a b y) ^ 2 := by
  have hQ_pos : 0 < (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a)) := by
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
        (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
    · exact div_pos
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hr_mul_pos : ∀ {d : ℝ}, 0 < d → 0 < r * (1 - Real.exp (-r * d)) := by
    intro d hd
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · exact mul_pos_of_neg_of_neg hr_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
    · exact mul_pos hr_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hderiv_φ_lt : ∀ {s : ℝ}, s ∈ Set.Ioo 0 a → 0 < r * deriv (lDomainPhi r a b) s := by
    intro s hs
    set Q := (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a))
    have hev : lDomainPhi r a b =ᶠ[𝓝 s] fun z ↦ Q * (1 - Real.exp (-r * z)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hs.2) fun z hz ↦ by
        dsimp only [lDomainPhi]; exact ite_eq_left (le_of_lt hz)
    have hd : HasDerivAt (fun z ↦ Q * (1 - Real.exp (-r * z))) (Q * (r * Real.exp (-r * s))) s := by
      have h1 : HasDerivAt (fun z ↦ -r * z) (-r) s := by
        simpa using (hasDerivAt_id s).const_mul (-r)
      convert ((hasDerivAt_const s (1 : ℝ)).sub (h1.exp)).const_mul Q using 1
      ring
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hpos : 0 < Q * r ^ 2 * Real.exp (-r * s) :=
      mul_pos (mul_pos hQ_pos (sq_pos_of_ne_zero hr)) (Real.exp_pos _)
    linarith [show r * (Q * (r * Real.exp (-r * s))) = Q * r ^ 2 * Real.exp (-r * s) by ring]
  have hderiv_φ_gt : ∀ {s : ℝ}, s ∈ Set.Ioo a 1 → 0 < r * deriv (lDomainPhi r a b) s := by
    intro s hs
    have hev : lDomainPhi r a b =ᶠ[𝓝 s] fun z ↦ 1 - Real.exp (-r * (z + b - 1)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun z hz ↦ by
        dsimp only [lDomainPhi]; exact ite_eq_right (not_le.mpr hz)
    have hd : HasDerivAt (fun z ↦ 1 - Real.exp (-r * (z + b - 1)))
        (r * Real.exp (-r * (s + b - 1))) s := by
      have h1 : HasDerivAt (fun z ↦ -r * (z + b - 1)) (-r) s := by
        simpa using (((hasDerivAt_id s).add_const b).sub_const 1).const_mul (-r)
      convert (hasDerivAt_const s (1 : ℝ)).sub h1.exp using 1
      ring
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hpos : 0 < r ^ 2 * Real.exp (-r * (s + b - 1)) :=
      mul_pos (sq_pos_of_ne_zero hr) (Real.exp_pos _)
    linarith [show r * (r * Real.exp (-r * (s + b - 1))) =
      r ^ 2 * Real.exp (-r * (s + b - 1)) by ring]
  have hderiv_ψ_lt : ∀ {t : ℝ}, t ∈ Set.Ioo 0 b → deriv (lDomainPsiReal r a b) t < 0 := by
    intro t ht
    have hev : lDomainPsiReal r a b =ᶠ[𝓝 t]
        fun z ↦ (1 - Real.exp (-r * b)) / (1 - Real.exp (-r * z)) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun z hz ↦ by
        dsimp only [lDomainPsiReal]; exact ite_eq_left (le_of_lt hz)
    have hden_ne : 1 - Real.exp (-r * t) ≠ 0 :=
      sub_ne_zero.mpr (exp_ne_one_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr) ht.1.ne')).symm
    have hd : HasDerivAt (fun z ↦ (1 - Real.exp (-r * b)) / (1 - Real.exp (-r * z)))
        (-(r * (1 - Real.exp (-r * b)) * Real.exp (-r * t)) / (1 - Real.exp (-r * t)) ^ 2) t := by
      have h1 : HasDerivAt (fun z ↦ 1 - Real.exp (-r * z)) (r * Real.exp (-r * t)) t := by
        have hlin : HasDerivAt (fun z ↦ -r * z) (-r) t := by
          simpa using (hasDerivAt_id t).const_mul (-r)
        convert (hasDerivAt_const t (1 : ℝ)).sub hlin.exp using 1; ring
      convert (hasDerivAt_const t (1 - Real.exp (-r * b))).div h1 hden_ne using 1
      ring
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (hr_mul_pos hb0) (Real.exp_pos _)))
      (sq_pos_of_ne_zero hden_ne)
  have hderiv_ψ_gt : ∀ {t : ℝ}, t ∈ Set.Ioo b 1 → deriv (lDomainPsiReal r a b) t < 0 := by
    intro t ht
    have hev : lDomainPsiReal r a b =ᶠ[𝓝 t]
        fun z ↦ (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * (a + z - 1))) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun z hz ↦ by
        dsimp only [lDomainPsiReal]; exact ite_eq_right (not_le.mpr hz)
    have hden_ne : 1 - Real.exp (-r * (a + t - 1)) ≠ 0 :=
      sub_ne_zero.mpr (exp_ne_one_of_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr hr) (by linarith [ht.1]))).symm
    have hd : HasDerivAt
        (fun z ↦ (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * (a + z - 1))))
        (-(r * (1 - Real.exp (-r * (a + b - 1))) * Real.exp (-r * (a + t - 1))) /
          (1 - Real.exp (-r * (a + t - 1))) ^ 2) t := by
      have h1 : HasDerivAt (fun z ↦ 1 - Real.exp (-r * (a + z - 1)))
          (r * Real.exp (-r * (a + t - 1))) t := by
        have hlin : HasDerivAt (fun z ↦ -r * (a + z - 1)) (-r) t := by
          simpa using (((hasDerivAt_id t).const_add a).sub_const 1).const_mul (-r)
        convert (hasDerivAt_const t (1 : ℝ)).sub hlin.exp using 1; ring
      convert (hasDerivAt_const t (1 - Real.exp (-r * (a + b - 1)))).div h1 hden_ne using 1
      ring
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (hr_mul_pos (by linarith)) (Real.exp_pos _)))
      (sq_pos_of_ne_zero hden_ne)
  -- Separate `lDomainPhi r a b x < lDomainPsiReal r a b y` across all 3 active cells!
  have hlt_φψ : lDomainPhi r a b x < lDomainPsiReal r a b y := by
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · have hφ_neg : lDomainPhi r a b x < 0 := by
        rcases hcell with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
        · dsimp only [lDomainPhi]; rw [ite_eq_left hx.2.le]
          exact mul_neg_of_pos_of_neg hQ_pos
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hx.1])))
        · dsimp only [lDomainPhi]; rw [ite_eq_right (not_le.mpr hx.1)]
          exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hx.1]))
        · dsimp only [lDomainPhi]; rw [ite_eq_left hx.2.le]
          exact mul_neg_of_pos_of_neg hQ_pos
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hx.1])))
      have hψ_pos : 0 < lDomainPsiReal r a b y := by
        rcases hcell with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
        · dsimp only [lDomainPsiReal]; rw [ite_eq_left hy.2.le]
          exact div_pos_of_neg_of_neg
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hy.1])))
        · dsimp only [lDomainPsiReal]; rw [ite_eq_left hy.2.le]
          exact div_pos_of_neg_of_neg
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hy.1])))
        · dsimp only [lDomainPsiReal]; rw [ite_eq_right (not_le.mpr hy.1)]
          exact div_pos_of_neg_of_neg
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)))
            (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hy.1])))
      exact hφ_neg.trans hψ_pos
    · rcases hcell with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hQ_lt1 : (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a)) < 1 :=
          (div_lt_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))).mpr
            (by linarith [Real.exp_lt_exp.mpr (show -r * a < -r * (a + b - 1) by nlinarith [hy.2])])
        have hφ_lt1 : lDomainPhi r a b x < 1 := by
          dsimp only [lDomainPhi]; rw [ite_eq_left hx.2.le]
          have h1 : 1 - Real.exp (-r * x) < 1 := by linarith [Real.exp_pos (-r * x)]
          have h0 : 0 < 1 - Real.exp (-r * x) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1]))
          nlinarith
        have h1_lt_ψ : 1 < lDomainPsiReal r a b y := by
          dsimp only [lDomainPsiReal]; rw [ite_eq_left hy.2.le]
          exact (one_lt_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1])))).mpr
            (by linarith [Real.exp_lt_exp.mpr (show -r * b < -r * y by nlinarith [hy.2])])
        exact hφ_lt1.trans h1_lt_ψ
      · have hφ_lt1 : lDomainPhi r a b x < 1 := by
          dsimp only [lDomainPhi]; rw [ite_eq_right (not_le.mpr hx.1)]
          linarith [Real.exp_pos (-r * (x + b - 1))]
        have h1_lt_ψ : 1 < lDomainPsiReal r a b y := by
          dsimp only [lDomainPsiReal]; rw [ite_eq_left hy.2.le]
          exact (one_lt_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1])))).mpr
            (by linarith [Real.exp_lt_exp.mpr (show -r * b < -r * y by nlinarith [hy.2])])
        exact hφ_lt1.trans h1_lt_ψ
      · set Q := (1 - Real.exp (-r * (a + b - 1))) / (1 - Real.exp (-r * a))
        have hφ_ltQ : lDomainPhi r a b x < Q := by
          dsimp only [lDomainPhi]; rw [ite_eq_left hx.2.le]
          have h1 : 1 - Real.exp (-r * x) < 1 := by linarith [Real.exp_pos (-r * x)]
          nlinarith [hQ_pos]
        have hQ_lt_ψ : Q < lDomainPsiReal r a b y := by
          dsimp only [lDomainPsiReal, Q]; rw [ite_eq_right (not_le.mpr hy.1)]
          have hnum : 0 < 1 - Real.exp (-r * (a + b - 1)) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
          have hden_y : 0 < 1 - Real.exp (-r * (a + y - 1)) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hy.1]))
          have hden_lt : 1 - Real.exp (-r * (a + y - 1)) < 1 - Real.exp (-r * a) := by
            linarith [Real.exp_lt_exp.mpr (show -r * a < -r * (a + y - 1) by nlinarith [hy.2])]
          exact div_lt_div_of_pos_left hnum hden_y hden_lt
        exact hφ_ltQ.trans hQ_lt_ψ
  have hrφ_pos : 0 < r * deriv (lDomainPhi r a b) x := by
    rcases hcell with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hderiv_φ_lt hx
    · exact hderiv_φ_gt hx
    · exact hderiv_φ_lt hx
  have hψ_neg : deriv (lDomainPsiReal r a b) y < 0 := by
    rcases hcell with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
    · exact hderiv_ψ_lt hy
    · exact hderiv_ψ_lt hy
    · exact hderiv_ψ_gt hy
  refine ⟨hlt_φψ.ne, div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt_φψ.ne))⟩
  have hnum_eq : -(1 / r) * (deriv (lDomainPhi r a b) x * deriv (lDomainPsiReal r a b) y) =
      ((r * deriv (lDomainPhi r a b) x) * (-deriv (lDomainPsiReal r a b) y)) / r ^ 2 := by
    field_simp [hr]
  rw [hnum_eq]
  exact div_pos (mul_pos hrφ_pos (neg_pos.mpr hψ_neg)) (sq_pos_of_ne_zero hr)

/-! ### 3. Small-Array Simplicity Classification (`6v_perm4.tex:1061-1062, 1168-1171`) -/

/-- Transpose symmetry of `IsSimpleConvexArray`. -/
theorem IsSimpleConvexArray.transpose {k l : ℕ} {I : Matrix (Fin k) (Fin l) Bool}
    (hs : IsSimpleConvexArray I) : IsSimpleConvexArray I.transpose := by
  induction hs with
  | base h00 => exact IsSimpleConvexArray.base h00
  | removeFirstCol hconv v₀ huniq _ ih =>
    exact IsSimpleConvexArray.removeFirstRow hconv.transpose v₀ huniq ih
  | removeLastCol hconv v₀ huniq _ ih =>
    exact IsSimpleConvexArray.removeLastRow hconv.transpose v₀ huniq ih
  | removeFirstRow hconv u₀ huniq _ ih =>
    exact IsSimpleConvexArray.removeFirstCol hconv.transpose u₀ huniq ih
  | removeLastRow hconv u₀ huniq _ ih =>
    exact IsSimpleConvexArray.removeLastCol hconv.transpose u₀ huniq ih
  | @mergeFullCols k' l' I hconv u₀ hfull₁ hfull₂ _ ih =>
    have hdel_eq : deleteRow I.transpose u₀.castSucc = (deleteCol I u₀.succ).transpose := by
      ext v u
      simp only [deleteRow_apply, Matrix.transpose_apply, deleteCol_apply]
      rcases lt_trichotomy u u₀ with hlt | hu_eq | hgt
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
      · rw [hu_eq, Fin.succAbove_of_le_castSucc _ _ le_rfl,
          Fin.succAbove_of_castSucc_lt _ _ u₀.castSucc_lt_succ, hfull₂ v, hfull₁ v]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
    exact IsSimpleConvexArray.mergeFullRows hconv.transpose u₀ hfull₁ hfull₂ (hdel_eq ▸ ih)
  | @mergeFullRows k' l' I hconv v₀ hfull₁ hfull₂ _ ih =>
    have hdel_eq : deleteCol I.transpose v₀.succ = (deleteRow I v₀.castSucc).transpose := by
      ext v u
      simp only [deleteCol_apply, Matrix.transpose_apply, deleteRow_apply]
      rcases lt_trichotomy v v₀ with hlt | hv_eq | hgt
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hlt.le),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
      · rw [hv_eq, Fin.succAbove_of_castSucc_lt _ _ v₀.castSucc_lt_succ,
          Fin.succAbove_of_le_castSucc _ _ le_rfl, hfull₁ u, hfull₂ u]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)]
    exact IsSimpleConvexArray.mergeFullCols hconv.transpose v₀ hfull₁ hfull₂ (hdel_eq ▸ ih)

/-- **Every `k × 1` convex array is simple** (`6v_perm4.tex:1168`: covers `2 × 1` and `3 × 1`). -/
theorem isSimpleConvexArray_of_col_one :
    ∀ {k : ℕ} {I : Matrix (Fin k) (Fin 1) Bool}, IsConvexArray I → IsSimpleConvexArray I
  | 0, _, hconv => by
    obtain ⟨u, _⟩ := hconv.exists_row 0
    exact Fin.elim0 u
  | 1, I, hconv => by
    obtain ⟨v, hv⟩ := hconv.exists_col 0
    fin_cases v
    exact IsSimpleConvexArray.base hv
  | k + 2, I, hconv => by
    have hall : ∀ u : Fin (k + 2), ∀ v : Fin 1, I u v = true := fun u v ↦ by
      obtain ⟨w, hw⟩ := hconv.exists_col u
      fin_cases v; fin_cases w; exact hw
    have hconv_rem : IsConvexArray (deleteCol I (0 : Fin (k + 1)).succ) :=
      ⟨fun u ↦ ⟨⟨0, hall _ 0⟩, fun _ v _ _ _ _ _ ↦ hall _ v⟩,
       fun v ↦ ⟨⟨0, hall _ v⟩, fun _ _ _ _ _ _ _ ↦ hall _ v⟩⟩
    exact IsSimpleConvexArray.mergeFullCols hconv 0 (hall 0) (hall 1)
      (isSimpleConvexArray_of_col_one hconv_rem)

/-- **Every `1 × l` convex array is simple** (`6v_perm4.tex:1168`: covers `1 × 2` and `1 × 3`). -/
theorem isSimpleConvexArray_of_row_one {l : ℕ} {I : Matrix (Fin 1) (Fin l) Bool}
    (hconv : IsConvexArray I) : IsSimpleConvexArray I :=
  (isSimpleConvexArray_of_col_one hconv.transpose).transpose

/-- Disconnected `2 × 2` block-diagonal array `((1, 0), (0, 1))` (`6v_perm4.tex:425` Footnote 3). -/
def diagTwoByTwo : Matrix (Fin 2) (Fin 2) Bool :=
  Matrix.of fun u v ↦ decide (u = v)

/-- **Counterexample to the literal disconnected `2 × 2` simplicity remark (`6v_perm4.tex:1061,
1168`)**: `diagTwoByTwo = ((1, 0), (0, 1))` is convex with a `1` in each row and column and is
non-degenerate for `x = y = (0, 1/2, 1)`, yet is **not** simple under Definition 4.13 because
simple arrays are connected (`IsSimpleConvexArray.hasAdjacentRowOverlap`). -/
theorem diagTwoByTwo_convex_nonDegenerate_not_simple :
    let g := twoStepUnitGrid (1 / 2 : ℝ) (by norm_num) (by norm_num)
    IsConvexArray diagTwoByTwo ∧
      IsNonDegenerate g.toRealGrid g.toRealGrid diagTwoByTwo ∧
      ¬ IsSimpleConvexArray diagTwoByTwo := by
  intro g
  refine ⟨⟨fun u ↦ ⟨⟨u, by simp [diagTwoByTwo]⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩,
      fun v ↦ ⟨⟨v, by simp [diagTwoByTwo]⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩⟩, ?_, fun hs ↦ ?_⟩
  · fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
      revert h1 h2 hv1 hv2 <;> decide
  · fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
      revert h1 h2 hu1 hu2 <;> decide
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun u v ↦ if u = v then 1 / 2 else 0
    refine ⟨B, fun u v ↦ by dsimp [B]; split_ifs <;> norm_num,
      fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [B, diagTwoByTwo],
      fun u ↦ ?_, fun v ↦ ?_⟩
    · (fin_cases u <;>
        (rw [Fin.sum_univ_two]; simp [B, RealGrid.step_def, g, twoStepUnitGrid])); norm_num
    · (fin_cases v <;>
        (rw [Fin.sum_univ_two]; simp [B, RealGrid.step_def, g, twoStepUnitGrid])); norm_num
  · obtain ⟨u, hu0, hu1⟩ := hs.hasAdjacentRowOverlap (v₁ := 0) (v₂ := 1) rfl
    fin_cases u <;> simp [diagTwoByTwo] at hu0 hu1

/-- **Every connected convex `2 × 2` array is simple** (`6v_perm4.tex:1061, 1168` under
`HasAdjacentRowOverlap`). -/
theorem isSimpleConvexArray_two_by_two {I : Matrix (Fin 2) (Fin 2) Bool}
    (hconv : IsConvexArray I) (hconn : HasAdjacentRowOverlap I) :
    IsSimpleConvexArray I := by
  obtain ⟨u_f, hf0, hf1⟩ := hconn (v₁ := 0) (v₂ := 1) rfl
  by_cases hall : ∀ u v : Fin 2, I u v = true
  · have hrem_conv : IsConvexArray (deleteCol I (0 : Fin 1).succ) :=
      ⟨fun u ↦ ⟨⟨0, hall _ _⟩, fun _ v _ _ _ _ _ ↦ hall _ v⟩,
       fun v ↦ ⟨⟨0, hall _ _⟩, fun _ _ _ _ _ _ _ ↦ hall _ v⟩⟩
    exact IsSimpleConvexArray.mergeFullCols hconv 0 (hall 0) (hall 1)
      (isSimpleConvexArray_of_row_one hrem_conv)
  · push Not at hall
    obtain ⟨u₀, v₀, hfalse⟩ := hall
    have hIf : I u₀ v₀ = false := Bool.eq_false_iff.mpr hfalse
    obtain ⟨v₁, hv₁⟩ := hconv.exists_col u₀
    have hv₁_ne : v₁ ≠ v₀ := fun h ↦ by rw [h, hIf] at hv₁; exact Bool.false_ne_true hv₁
    have huniq_u₀ : ∀ v : Fin 2, I u₀ v = true ↔ v = v₁ := fun v ↦ by
      fin_cases v <;> fin_cases v₁ <;> fin_cases v₀ <;>
        simp_all only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false] <;> decide
    have hu_f_ne : u_f ≠ u₀ := fun h ↦ by
      subst h; fin_cases v₀ <;> simp_all
    fin_cases u₀
    · have huf1 : u_f = 1 := by fin_cases u_f <;> simp_all
      subst huf1
      have hrem_conv : IsConvexArray (deleteCol I 0) :=
        ⟨fun u ↦ ⟨⟨0, by fin_cases u; exact hf0⟩, fun _ v _ _ _ _ _ ↦ by
            fin_cases u; fin_cases v <;> assumption⟩,
         fun v ↦ ⟨⟨0, by fin_cases v <;> assumption⟩, fun _ u _ _ _ _ _ ↦ by
            fin_cases u; fin_cases v <;> assumption⟩⟩
      exact IsSimpleConvexArray.removeFirstCol hconv v₁ huniq_u₀
        (isSimpleConvexArray_of_row_one hrem_conv)
    · have huf0 : u_f = 0 := by fin_cases u_f <;> simp_all
      subst huf0
      have hrem_conv : IsConvexArray (deleteCol I (Fin.last 1)) :=
        ⟨fun u ↦ ⟨⟨0, by fin_cases u; exact hf0⟩, fun _ v _ _ _ _ _ ↦ by
            fin_cases u; fin_cases v <;> assumption⟩,
         fun v ↦ ⟨⟨0, by fin_cases v <;> assumption⟩, fun _ u _ _ _ _ _ ↦ by
            fin_cases u; fin_cases v <;> assumption⟩⟩
      exact IsSimpleConvexArray.removeLastCol hconv v₁ huniq_u₀
        (isSimpleConvexArray_of_row_one hrem_conv)

/-- Helper: any `2 × 2` matrix having a `(true, true)` column and no all-false column satisfies
`IsConvexArray` and `HasAdjacentRowOverlap`, hence `IsSimpleConvexArray`. -/
private lemma isSimpleConvexArray_two_by_two_of_full_col {J : Matrix (Fin 2) (Fin 2) Bool}
    (hcol_ne : ∀ u : Fin 2, ∃ v : Fin 2, J u v = true)
    (hfull : ∃ u_f : Fin 2, J u_f 0 = true ∧ J u_f 1 = true) :
    IsSimpleConvexArray J := by
  obtain ⟨u_f, hf0, hf1⟩ := hfull
  have hconv : IsConvexArray J :=
    ⟨fun u ↦ ⟨hcol_ne u, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
        (fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          (revert h1 h2 hv1 hv2; simp)); tauto⟩,
     fun v ↦ ⟨⟨u_f, by fin_cases v; exacts [hf0, hf1]⟩,
       fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
        (fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          (revert h1 h2 hu1 hu2; simp)); tauto⟩⟩
  have hconn : HasAdjacentRowOverlap J := fun {v₁ v₂} hv12 ↦ by
    fin_cases v₁ <;> fin_cases v₂ <;> simp at hv12
    exact ⟨u_f, hf0, hf1⟩
  exact isSimpleConvexArray_two_by_two hconv hconn

/-- **Every connected convex `3 × 2` array is simple** (`6v_perm4.tex:1168`). -/
theorem isSimpleConvexArray_three_by_two {I : Matrix (Fin 3) (Fin 2) Bool}
    (hconv : IsConvexArray I) (hconn : HasAdjacentRowOverlap I) :
    IsSimpleConvexArray I := by
  obtain ⟨u_f, hf0, hf1⟩ := hconn (v₁ := 0) (v₂ := 1) rfl
  by_cases hc0 : I 0 0 = true ∧ I 0 1 = true
  · by_cases hc1 : I 1 0 = true ∧ I 1 1 = true
    · -- Columns `0` and `1` are both all-ones -> `mergeFullCols` at `u₀ = 0`!
      have hfull₁ : ∀ v : Fin 2, I (0 : Fin 2).castSucc v = true := fun v ↦ by
        fin_cases v; exacts [hc0.1, hc0.2]
      have hfull₂ : ∀ v : Fin 2, I (0 : Fin 2).succ v = true := fun v ↦ by
        fin_cases v; exacts [hc1.1, hc1.2]
      refine IsSimpleConvexArray.mergeFullCols hconv 0 hfull₁ hfull₂ ?_
      exact isSimpleConvexArray_two_by_two_of_full_col
        (fun u ↦ hconv.exists_col _) ⟨0, hc0.1, hc0.2⟩
    · -- Column `0` is `(1, 1)`, column `1` is not `(1, 1)` -> row-convexity forces column `2` to
      -- have a unique `1`!
      obtain ⟨v₁, hv₁⟩ := hconv.exists_col 1
      obtain ⟨v₂, hv₂⟩ := hconv.exists_col 2
      have huniq2 : ∀ v : Fin 2, I (Fin.last 2) v = true ↔ v = v₂ := by
        have hnot2_both : ¬ (I 2 0 = true ∧ I 2 1 = true) := fun hb ↦
          hc1 ⟨hconv.row_mem_of_le (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
              hc0.1 hb.1,
            hconv.row_mem_of_le (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
              hc0.2 hb.2⟩
        intro v
        fin_cases v <;> fin_cases v₂ <;> simp_all [Fin.last]
      refine IsSimpleConvexArray.removeLastCol hconv v₂ huniq2 ?_
      exact isSimpleConvexArray_two_by_two_of_full_col
        (fun u ↦ hconv.exists_col _) ⟨0, hc0.1, hc0.2⟩
  · -- Column `0` is not `(1, 1)`, so column `0` has a unique `1`, and `u_f ∈ {1, 2}`!
    obtain ⟨v₀, hv₀⟩ := hconv.exists_col 0
    have huniq0 : ∀ v : Fin 2, I 0 v = true ↔ v = v₀ := by
      intro v; fin_cases v <;> fin_cases v₀ <;> simp_all
    have huf_ne0 : u_f ≠ 0 := fun h ↦ hc0 (h ▸ ⟨hf0, hf1⟩)
    obtain ⟨u_f', rfl⟩ := Fin.eq_succ_of_ne_zero huf_ne0
    refine IsSimpleConvexArray.removeFirstCol hconv v₀ huniq0 ?_
    exact isSimpleConvexArray_two_by_two_of_full_col
      (fun u ↦ hconv.exists_col _) ⟨u_f', hf0, hf1⟩

/-- **Every connected convex `2 × 3` array is simple** (`6v_perm4.tex:1061, 1168`). -/
theorem isSimpleConvexArray_two_by_three {I : Matrix (Fin 2) (Fin 3) Bool}
    (hconv : IsConvexArray I) (hconn : HasAdjacentRowOverlap I) :
    IsSimpleConvexArray I := by
  have htr_conn : HasAdjacentRowOverlap I.transpose :=
    (hconv.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap).mp hconn
  exact (isSimpleConvexArray_three_by_two hconv.transpose htr_conn).transpose

/-- First simple `3 × 3` convex array from `6v_perm4.tex:1062` (Cartesian printed rows
bottom-to-top: `(1, 1, 0)`, `(1, 1, 1)`, `(0, 0, 1)`). -/
def simpleArray33_1 : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦
    (v == 0 && (u == 0 || u == 1)) || (v == 1) || (v == 2 && u == 2)

/-- Second simple `3 × 3` convex array from `6v_perm4.tex:1062` (Cartesian printed rows
bottom-to-top: `(1, 1, 0)`, `(1, 1, 1)`, `(1, 1, 1)`). -/
def simpleArray33_2 : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦ !(u == 2 && v == 0)

theorem simpleArray33_1_isSimpleConvexArray : IsSimpleConvexArray simpleArray33_1 := by
  have hconv : IsConvexArray simpleArray33_1 :=
    ⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
        fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide⟩,
     fun v ↦ ⟨⟨if v = 2 then 2 else 0, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide⟩⟩
  refine IsSimpleConvexArray.removeLastRow hconv 2 (fun u ↦ by fin_cases u <;> decide) ?_
  have hconv_rem : IsConvexArray (deleteRow simpleArray33_1 (Fin.last 2)) :=
    ⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
        fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide⟩,
     fun v ↦ ⟨⟨0, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide⟩⟩
  have hconn_rem : HasAdjacentRowOverlap (deleteRow simpleArray33_1 (Fin.last 2)) :=
    fun {v₁ v₂} hv12 ↦ by
      fin_cases v₁ <;> fin_cases v₂ <;> simp at hv12
      exact ⟨0, rfl, rfl⟩
  exact isSimpleConvexArray_three_by_two hconv_rem hconn_rem

theorem simpleArray33_2_isSimpleConvexArray : IsSimpleConvexArray simpleArray33_2 := by
  have hconv : IsConvexArray simpleArray33_2 :=
    ⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
        fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide⟩,
     fun v ↦ ⟨⟨0, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide⟩⟩
  refine IsSimpleConvexArray.mergeFullCols hconv 0
    (fun v ↦ by fin_cases v <;> decide) (fun v ↦ by fin_cases v <;> decide) ?_
  have hconv_rem : IsConvexArray (deleteCol simpleArray33_2 (0 : Fin 2).succ) :=
    ⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ by
        fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide⟩,
     fun v ↦ ⟨⟨0, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide⟩⟩
  have hconn_rem : HasAdjacentRowOverlap (deleteCol simpleArray33_2 (0 : Fin 2).succ) :=
    fun {v₁ v₂} hv12 ↦ ⟨0, by fin_cases v₁ <;> decide, by fin_cases v₂ <;> decide⟩
  exact isSimpleConvexArray_two_by_three hconv_rem hconn_rem

/-- First hexagonal `3 × 3` convex array from `6v_perm4.tex:1062, 1170`, with `0`s at `(u=0, v=2)`
and `(u=2, v=0)`. -/
def hexArray₁ : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦ !((u == 0 && v == 2) || (u == 2 && v == 0))

/-- Second hexagonal `3 × 3` convex array from `6v_perm4.tex:1170`, with `0`s at `(u=0, v=0)` and
`(u=2, v=2)`. -/
def hexArray₂ : Matrix (Fin 3) (Fin 3) Bool :=
  Matrix.of fun u v ↦ !((u == 0 && v == 0) || (u == 2 && v == 2))

/-- **`hexArray₁` is a connected convex `3 × 3` array that is NOT simple (`6v_perm4.tex:1062,
1170`)**. -/
theorem hexArray₁_convex_not_simple :
    IsConvexArray hexArray₁ ∧ HasAdjacentRowOverlap hexArray₁ ∧
      ¬ IsSimpleConvexArray hexArray₁ := by
  refine ⟨⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩,
      fun v ↦ ⟨⟨1, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩⟩,
    fun {v₁ v₂} _ ↦ ⟨1, by fin_cases v₁ <;> decide, by fin_cases v₂ <;> decide⟩, fun hs ↦ ?_⟩
  · fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
      revert h1 h2 hv1 hv2 <;> decide
  · fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
      revert h1 h2 hu1 hu2 <;> decide
  · cases hs with
    | removeFirstCol _ v₀ huniq _ =>
      have h0 : v₀ = 0 := ((huniq 0).mp rfl).symm
      have h1 : v₀ = 1 := ((huniq 1).mp rfl).symm
      exact absurd (h0.symm.trans h1) (by decide)
    | removeLastCol _ v₀ huniq _ =>
      have h1 : v₀ = 1 := ((huniq 1).mp rfl).symm
      have h2 : v₀ = 2 := ((huniq 2).mp rfl).symm
      exact absurd (h1.symm.trans h2) (by decide)
    | removeFirstRow _ u₀ huniq _ =>
      have h0 : u₀ = 0 := ((huniq 0).mp rfl).symm
      have h1 : u₀ = 1 := ((huniq 1).mp rfl).symm
      exact absurd (h0.symm.trans h1) (by decide)
    | removeLastRow _ u₀ huniq _ =>
      have h1 : u₀ = 1 := ((huniq 1).mp rfl).symm
      have h2 : u₀ = 2 := ((huniq 2).mp rfl).symm
      exact absurd (h1.symm.trans h2) (by decide)
    | mergeFullCols _ u₀ hfull₁ hfull₂ _ =>
      fin_cases u₀
      · exact Bool.false_ne_true (hfull₁ 2)
      · exact Bool.false_ne_true (hfull₂ 0)
    | mergeFullRows _ v₀ hfull₁ hfull₂ _ =>
      fin_cases v₀
      · exact Bool.false_ne_true (hfull₁ 2)
      · exact Bool.false_ne_true (hfull₂ 0)

/-- **`hexArray₂` is a connected convex `3 × 3` array that is NOT simple (`6v_perm4.tex:1170`)**. -/
theorem hexArray₂_convex_not_simple :
    IsConvexArray hexArray₂ ∧ HasAdjacentRowOverlap hexArray₂ ∧
      ¬ IsSimpleConvexArray hexArray₂ := by
  refine ⟨⟨fun u ↦ ⟨⟨1, by fin_cases u <;> decide⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩,
      fun v ↦ ⟨⟨1, by fin_cases v <;> decide⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩⟩,
    fun {v₁ v₂} _ ↦ ⟨1, by fin_cases v₁ <;> decide, by fin_cases v₂ <;> decide⟩, fun hs ↦ ?_⟩
  · fin_cases u <;> fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
      revert h1 h2 hv1 hv2 <;> decide
  · fin_cases v <;> fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
      revert h1 h2 hu1 hu2 <;> decide
  · cases hs with
    | removeFirstCol _ v₀ huniq _ =>
      have h1 : v₀ = 1 := ((huniq 1).mp rfl).symm
      have h2 : v₀ = 2 := ((huniq 2).mp rfl).symm
      exact absurd (h1.symm.trans h2) (by decide)
    | removeLastCol _ v₀ huniq _ =>
      have h0 : v₀ = 0 := ((huniq 0).mp rfl).symm
      have h1 : v₀ = 1 := ((huniq 1).mp rfl).symm
      exact absurd (h0.symm.trans h1) (by decide)
    | removeFirstRow _ u₀ huniq _ =>
      have h1 : u₀ = 1 := ((huniq 1).mp rfl).symm
      have h2 : u₀ = 2 := ((huniq 2).mp rfl).symm
      exact absurd (h1.symm.trans h2) (by decide)
    | removeLastRow _ u₀ huniq _ =>
      have h0 : u₀ = 0 := ((huniq 0).mp rfl).symm
      have h1 : u₀ = 1 := ((huniq 1).mp rfl).symm
      exact absurd (h0.symm.trans h1) (by decide)
    | mergeFullCols _ u₀ hfull₁ hfull₂ _ =>
      fin_cases u₀
      · exact Bool.false_ne_true (hfull₁ 0)
      · exact Bool.false_ne_true (hfull₂ 2)
    | mergeFullRows _ v₀ hfull₁ hfull₂ _ =>
      fin_cases v₀
      · exact Bool.false_ne_true (hfull₁ 0)
      · exact Bool.false_ne_true (hfull₂ 2)

end Papers.arxiv_2408_14446
