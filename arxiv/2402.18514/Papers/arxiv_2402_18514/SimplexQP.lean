module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Hough, Stephen A. Vavasis, "A
   Primal-Dual Frank-Wolfe Algorithm for Linear Programming", arXiv:2402.18514,
   https://arxiv.org/abs/2402.18514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18514.Defs
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Order.Interval.Finset.Fin

/-!
# Efficient Implementation, Unit Simplex-Corner QP, and Algorithm 3

Formalization under standard Lean axioms of Section 5 of Hough and Vavasis
(`arXiv:2402.18514v1`), covering incremental matrix-vector updates and safe dual-constraint
screening for FWLP, the unit-simplex quadratic subproblem and its KKT characterization, and the
linear-time (up to sorting) projection algorithm (`algRk1`) for FWLP-P.

## Main declarations

- `Papers.arxiv_2402_18514.toEuclideanLin_single_one_apply`,
  `Papers.arxiv_2402_18514.fwlp_toEuclideanLin_succ_eq`,
  `Papers.arxiv_2402_18514.fwlp_snd_succ_eq`,
  `Papers.arxiv_2402_18514.fwlpp_toEuclideanLin_succ_eq`,
  `Papers.arxiv_2402_18514.fwlp_dualSlack_screening_lt_of_l1Diff`,
  `Papers.arxiv_2402_18514.fwlp_dualSlack_screening_lt`,
  `Papers.arxiv_2402_18514.fwlpMinIndex_ne_of_dualSlack_screening_lt`:
  incremental columnwise primal-image updates and safe dual-constraint screening certificates.
- `Papers.arxiv_2402_18514.unitSimplexQPObj`,
  `Papers.arxiv_2402_18514.unitSimplexQPObj_sub_eq`,
  `Papers.arxiv_2402_18514.isMinOn_unitSimplexQPObj_iff_eq_projPrimalSimplex`,
  `Papers.arxiv_2402_18514.projPrimalSimplex_eq_smul_one`,
  `Papers.arxiv_2402_18514.onesVec`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.apply_eq`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.mul_eq_zero`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.eq_projPrimalSimplex`:
  unit simplex-corner QP, rescaling equivalence, KKT optimality system, and projection uniqueness.
- `Papers.arxiv_2402_18514.IsUnitSimplexKKT.exists_gt_of_sum_eq_one`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.pos_and_eq_zero_of_gt`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.eq_zero_and_pos_of_lt`,
  `Papers.arxiv_2402_18514.IsUnitSimplexKKT.eq_zero_of_eq`:
  coordinate sign classification relative to the Lagrange multiplier (Lemma 5).
- `Papers.arxiv_2402_18514.rk1SortPerm`, `Papers.arxiv_2402_18514.rk1Sorted`,
  `Papers.arxiv_2402_18514.antitone_rk1Sorted`, `Papers.arxiv_2402_18514.rk1Cumsum`,
  `Papers.arxiv_2402_18514.rk1Mu`, `Papers.arxiv_2402_18514.IsRk1BreakIndex`,
  `Papers.arxiv_2402_18514.exists_isRk1BreakIndex`, `Papers.arxiv_2402_18514.rk1BreakIndex`,
  `Papers.arxiv_2402_18514.algRk1`, `Papers.arxiv_2402_18514.sum_algRk1_eq_one_of_nonneg`,
  `Papers.arxiv_2402_18514.sum_algRk1_lt_one_of_neg`,
  `Papers.arxiv_2402_18514.isUnitSimplexKKT_algRk1`,
  `Papers.arxiv_2402_18514.algRk1_fst_eq_projPrimalSimplex`,
  `Papers.arxiv_2402_18514.exists_isUnitSimplexKKT_iff_eq_projPrimalSimplex`,
  `Papers.arxiv_2402_18514.fwlppR_succ_eq_smul_algRk1`,
  `Papers.arxiv_2402_18514.fwlppS_succ_apply`:
  finite termination and KKT correctness of Algorithm 3 (Theorem 4) and closed-form FWLP-P updates.

## Source correspondence

Anchored to `fwlp.tex` (`arXiv:2402.18514v1`), Section 5:
- Section 5.1 (lines 871–908): `fwlp_toEuclideanLin_succ_eq`, `fwlp_snd_succ_eq`,
  `fwlp_dualSlack_screening_lt`, `fwlpMinIndex_ne_of_dualSlack_screening_lt`.
- Section 5.2, `\eqref{eq:rk1_qp}` and `\eqref{eq:kkt_stat}`–`\eqref{eq:kkt_nn}` (lines 909–933):
  `unitSimplexQPObj`, `isMinOn_unitSimplexQPObj_iff_eq_projPrimalSimplex`,
  `projPrimalSimplex_eq_smul_one`, `onesVec`, `IsUnitSimplexKKT`,
  `IsUnitSimplexKKT.apply_eq`, `IsUnitSimplexKKT.mul_eq_zero`,
  `IsUnitSimplexKKT.eq_projPrimalSimplex`.
- Lemma 5 (`\label{lem:wcases}`, lines 934–962):
  `IsUnitSimplexKKT.exists_gt_of_sum_eq_one`, `IsUnitSimplexKKT.pos_and_eq_zero_of_gt`,
  `IsUnitSimplexKKT.eq_zero_and_pos_of_lt`, `IsUnitSimplexKKT.eq_zero_of_eq`.
- Algorithm 3 (`\label{alg:rk1}`, lines 965–1014), `\eqref{eq:rk1_sort}`,
  `\eqref{eq:construct_kkt_bdry}`, `\eqref{eq:construct_kkt_int}`, and Theorem 4 (lines 1017–1050):
  `rk1SortPerm`, `rk1Sorted`, `rk1Cumsum`, `rk1Mu`, `IsRk1BreakIndex`, `exists_isRk1BreakIndex`,
  `rk1BreakIndex`, `algRk1`, `isUnitSimplexKKT_algRk1`, `sum_algRk1_eq_one_of_nonneg`,
  `sum_algRk1_lt_one_of_neg`, `algRk1_fst_eq_projPrimalSimplex`, `fwlppR_succ_eq_smul_algRk1`.
- Closed-form dual box projection and incremental primal image (lines 1061–1066):
  `fwlppS_succ_apply`, `fwlpp_toEuclideanLin_succ_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_18514

/-! ### Incremental FWLP Updates and Safe Constraint Screening -/

section EfficientFWLP

/-- Applying `Matrix.toEuclideanLin A` to the `i`-th standard basis vector yields column `i` of
`A`. -/
theorem toEuclideanLin_single_one_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) (r : Fin m) :
    Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : ℝ)) r = A r i := by
  simp [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]

/-- Incremental `A x_{k+1}` update formula for FWLP: each step rescales `A x_k` and adds at most
one scaled column `A e_i` corresponding to the most violated dual constraint `i`. -/
theorem fwlp_toEuclideanLin_succ_eq {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : 1 ≤ k) :
    let x_k := (fwlpState A b c ξ η x₁ y₁ k).1
    let y_k := (fwlpState A b c ξ η x₁ y₁ k).2
    let i := fwlpMinIndex (c - Matrix.toEuclideanLin Aᵀ y_k)
    Matrix.toEuclideanLin A (fwlpState A b c ξ η x₁ y₁ (k + 1)).1 =
      if 0 ≤ (c - Matrix.toEuclideanLin Aᵀ y_k) i then
        ((k : ℝ) / ((k : ℝ) + 1)) • Matrix.toEuclideanLin A x_k
      else
        ((k : ℝ) / ((k : ℝ) + 1)) • Matrix.toEuclideanLin A x_k +
          (ξ / ((k : ℝ) + 1)) • Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : ℝ)) := by
  dsimp only
  rw [fwlpState_succ_eq hk, fwlpStep_fst_eq_ite, apply_ite (Matrix.toEuclideanLin A)]
  split_ifs <;> simp

/-- Incremental dual update formula for FWLP at step `k ≥ 1`. -/
theorem fwlp_snd_succ_eq {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) (ξ η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : 1 ≤ k) :
    (fwlpState A b c ξ η x₁ y₁ (k + 1)).2 =
      ((k : ℝ) / ((k : ℝ) + 1)) • (fwlpState A b c ξ η x₁ y₁ k).2 +
        (η / ((k : ℝ) + 1)) •
          signVec (b - Matrix.toEuclideanLin A (fwlpState A b c ξ η x₁ y₁ (k + 1)).1) := by
  rw [fwlpState_succ_eq hk, fwlpStep_snd_eq]

/-- Incremental primal-image update formula `A x_{k+1}` for FWLP-P at step `k ≥ 1`. -/
theorem fwlpp_toEuclideanLin_succ_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {ξ : ℝ} {hξ : 0 ≤ ξ}
    {η : ℝ} {hη : 0 ≤ η} (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) :
    Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1)) =
      ((k : ℝ) / ((k : ℝ) + 1)) • Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k) +
        (1 / ((k : ℝ) + 1)) •
          Matrix.toEuclideanLin A (fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1)) := by
  rw [fwlppX_succ_eq hk, map_add, map_smul, map_smul]

private lemma fwlpState_snd_sub_apply_abs_le {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} (hη : 0 ≤ η)
    {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ dualBox m η)
    {t : ℕ} (ht : 1 ≤ t) (r : Fin m) :
    |(fwlpState A b c ξ η x₁ y₁ (t + 1)).2 r - (fwlpState A b c ξ η x₁ y₁ t).2 r| ≤
      2 * η / ((t : ℝ) + 1) := by
  rw [fwlpState_succ_eq ht, fwlpStep_def]
  dsimp only
  set y_t := (fwlpState A b c ξ η x₁ y₁ t).2
  set s_next := fwlpDualAtom η
    (b - Matrix.toEuclideanLin A (((t : ℝ) / ((t : ℝ) + 1)) • (fwlpState A b c ξ η x₁ y₁ t).1 +
      (1 / ((t : ℝ) + 1)) • fwlpPrimalAtom ξ (c - Matrix.toEuclideanLin Aᵀ y_t)))
  have hy_t : y_t ∈ dualBox m η := fwlpState_snd_mem_dualBox hη hy₁ ht
  have hs_next : s_next ∈ dualBox m η := fwlpDualAtom_mem hη _
  have hwt : ((t : ℝ) / ((t : ℝ) + 1)) * y_t r + (1 / ((t : ℝ) + 1)) * s_next r - y_t r =
      (1 / ((t : ℝ) + 1)) * (s_next r - y_t r) := by
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ht1]; ring
  change |((t : ℝ) / ((t : ℝ) + 1)) * y_t r + (1 / ((t : ℝ) + 1)) * s_next r - y_t r| ≤ _
  rw [hwt, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / ((t : ℝ) + 1)) * |s_next r - y_t r|
      ≤ (1 / ((t : ℝ) + 1)) * (|s_next r| + |y_t r|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (1 / ((t : ℝ) + 1)) * (η + η) :=
        mul_le_mul_of_nonneg_left (add_le_add (hs_next r) (hy_t r)) (by positivity)
    _ = 2 * η / ((t : ℝ) + 1) := by ring

private lemma fwlpState_snd_telescope_abs_le {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} (hη : 0 ≤ η)
    {x₁ : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ dualBox m η)
    {k t : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (r : Fin m) :
    |(fwlpState A b c ξ η x₁ y₁ t).2 r - (fwlpState A b c ξ η x₁ y₁ k).2 r| ≤
      ∑ u ∈ Finset.Ico k t, (2 * η / ((u : ℝ) + 1)) := by
  induction t, hkt using Nat.le_induction with
  | base => simp
  | succ t hkt ih =>
    have ht : 1 ≤ t := hk.trans hkt
    rw [Finset.sum_Ico_succ_top hkt]
    calc |(fwlpState A b c ξ η x₁ y₁ (t + 1)).2 r - (fwlpState A b c ξ η x₁ y₁ k).2 r|
        ≤ |(fwlpState A b c ξ η x₁ y₁ (t + 1)).2 r - (fwlpState A b c ξ η x₁ y₁ t).2 r| +
            |(fwlpState A b c ξ η x₁ y₁ t).2 r - (fwlpState A b c ξ η x₁ y₁ k).2 r| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le
              ((fwlpState A b c ξ η x₁ y₁ (t + 1)).2 r - (fwlpState A b c ξ η x₁ y₁ t).2 r)
              ((fwlpState A b c ξ η x₁ y₁ t).2 r - (fwlpState A b c ξ η x₁ y₁ k).2 r)
      _ ≤ 2 * η / ((t : ℝ) + 1) + ∑ u ∈ Finset.Ico k t, (2 * η / ((u : ℝ) + 1)) :=
          add_le_add (fwlpState_snd_sub_apply_abs_le hη hy₁ ht r) ih
      _ = (∑ u ∈ Finset.Ico k t, (2 * η / ((u : ℝ) + 1))) + 2 * η / ((t : ℝ) + 1) :=
          add_comm _ _

private lemma l1Norm_toLp_col_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖WithLp.toLp 1 (fun r ↦ A r j)‖ = ∑ r : Fin m, |A r j| := by
  simpa [Real.norm_eq_abs] using PiLp.norm_eq_sum (p := 1) one_pos (WithLp.toLp 1 (fun r ↦ A r j))

/-- Sharp safe dual-constraint screening bound in terms of the $\ell_1$ norm of column difference
`∑ r, |A r j - A r j₀|`. -/
theorem fwlp_dualSlack_screening_lt_of_l1Diff {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ dualBox m η) {k k' : ℕ} (hk : 1 ≤ k)
    {j₀ j : Fin n}
    (hgap :
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j₀ +
          (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
            (∑ r : Fin m, |A r j - A r j₀|) <
        (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j) :
    ∀ t ∈ Finset.Ico k k',
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) j₀ <
        (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) j := by
  intro t ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : ∀ y : EuclideanSpace ℝ (Fin 0), Matrix.toEuclideanLin Aᵀ y = 0 := fun y ↦ by
      ext i; simp [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    simp only [hzero, sub_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      at hgap ⊢
    exact hgap
  · have hη : 0 ≤ η := (abs_nonneg _).trans (hy₁ ⟨0, hm⟩)
    obtain ⟨hkt, htk'⟩ := Finset.mem_Ico.mp ht
    set y_k := (fwlpState A b c ξ η x₁ y₁ k).2
    set y_t := (fwlpState A b c ξ η x₁ y₁ t).2
    set D : ℝ := ∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))
    have hdrift_le : ∀ r : Fin m, |y_t r - y_k r| ≤ D := fun r ↦
      (fwlpState_snd_telescope_abs_le hη hy₁ hk hkt r).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right htk'.le)
          fun _ _ _ ↦ by positivity)
    have hcol : ∀ (y : EuclideanSpace ℝ (Fin m)) (l : Fin n),
        Matrix.toEuclideanLin Aᵀ y l = ∑ r : Fin m, A r l * y r := fun y l ↦ by
      simp [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    have hdiff_eq :
        ((c - Matrix.toEuclideanLin Aᵀ y_k) j - (c - Matrix.toEuclideanLin Aᵀ y_k) j₀) -
          ((c - Matrix.toEuclideanLin Aᵀ y_t) j - (c - Matrix.toEuclideanLin Aᵀ y_t) j₀) =
          ∑ r : Fin m, (A r j - A r j₀) * (y_t r - y_k r) := by
      simp only [PiLp.sub_apply, hcol]
      calc (c j - ∑ r, A r j * y_k r - (c j₀ - ∑ r, A r j₀ * y_k r)) -
            (c j - ∑ r, A r j * y_t r - (c j₀ - ∑ r, A r j₀ * y_t r))
          = (∑ r, A r j * y_t r - ∑ r, A r j * y_k r) -
              (∑ r, A r j₀ * y_t r - ∑ r, A r j₀ * y_k r) := by ring
        _ = ∑ r, ((A r j * y_t r - A r j * y_k r) - (A r j₀ * y_t r - A r j₀ * y_k r)) := by
            simp only [← Finset.sum_sub_distrib]
        _ = ∑ r, (A r j - A r j₀) * (y_t r - y_k r) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
    have habs_diff :
        |((c - Matrix.toEuclideanLin Aᵀ y_k) j - (c - Matrix.toEuclideanLin Aᵀ y_k) j₀) -
            ((c - Matrix.toEuclideanLin Aᵀ y_t) j - (c - Matrix.toEuclideanLin Aᵀ y_t) j₀)| ≤
          D * ∑ r : Fin m, |A r j - A r j₀| := by
      rw [hdiff_eq]
      calc |∑ r : Fin m, (A r j - A r j₀) * (y_t r - y_k r)|
          ≤ ∑ r : Fin m, |(A r j - A r j₀) * (y_t r - y_k r)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin m, |A r j - A r j₀| * |y_t r - y_k r| :=
            Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
        _ ≤ ∑ r : Fin m, |A r j - A r j₀| * D :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hdrift_le r) (abs_nonneg _)
        _ = D * ∑ r : Fin m, |A r j - A r j₀| := by rw [← Finset.sum_mul, mul_comm]
    have hle := (abs_le.mp habs_diff).2
    linarith

/-- Safe dual-constraint screening certificate for FWLP: if the slack gap between `j` and `j₀` at
iteration `k` strictly exceeds the cumulative dual drift through iteration `k'` times
`2 * max ‖A_{·,j₀}‖₁ ‖A_{·,j}‖₁`, then `(c - Aᵀ y_t) j₀ < (c - Aᵀ y_t) j` for every intermediate
iteration `t ∈ Finset.Ico k k'`. -/
theorem fwlp_dualSlack_screening_lt {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ dualBox m η) {k k' : ℕ} (hk : 1 ≤ k)
    {j₀ j : Fin n}
    (hgap :
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j₀ +
          2 * (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
            max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ <
        (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j) :
    ∀ t ∈ Finset.Ico k k',
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) j₀ <
        (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) j := by
  refine fwlp_dualSlack_screening_lt_of_l1Diff hy₁ hk ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, l1Norm_toLp_col_eq, max_self]
      at hgap ⊢
    exact hgap
  · have hη : 0 ≤ η := (abs_nonneg _).trans (hy₁ ⟨0, hm⟩)
    have hD : 0 ≤ ∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hl1 :
        ∑ r : Fin m, |A r j - A r j₀| ≤
          2 * max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ := by
      calc ∑ r : Fin m, |A r j - A r j₀|
          ≤ ∑ r : Fin m, (|A r j₀| + |A r j|) :=
            Finset.sum_le_sum fun r _ ↦ by rw [add_comm]; exact abs_sub _ _
        _ = (∑ r : Fin m, |A r j₀|) + ∑ r : Fin m, |A r j| := Finset.sum_add_distrib
        _ = ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ + ‖WithLp.toLp 1 (fun r ↦ A r j)‖ := by
            rw [l1Norm_toLp_col_eq, l1Norm_toLp_col_eq]
        _ ≤ max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ +
              max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ :=
            (two_mul _).symm
    have hmul :
        (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) * (∑ r : Fin m, |A r j - A r j₀|) ≤
          2 * (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
            max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ := by
      calc (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) * (∑ r : Fin m, |A r j - A r j₀|)
          ≤ (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
              (2 * max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖) :=
            mul_le_mul_of_nonneg_left hl1 hD
        _ = 2 * (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
              max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ := by
            ring
    linarith

/-- Corollary of safe dual-constraint screening: constraint `j` cannot be selected as
`fwlpMinIndex` at any intermediate iteration `t ∈ Finset.Ico k k'`. -/
theorem fwlpMinIndex_ne_of_dualSlack_screening_lt {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {c : EuclideanSpace ℝ (Fin n)} {ξ η : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    {y₁ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ dualBox m η) {k k' : ℕ} (hk : 1 ≤ k)
    {j₀ j : Fin n}
    (hgap :
      (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j₀ +
          2 * (∑ u ∈ Finset.Ico k k', (2 * η / ((u : ℝ) + 1))) *
            max ‖WithLp.toLp 1 (fun r ↦ A r j₀)‖ ‖WithLp.toLp 1 (fun r ↦ A r j)‖ <
        (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ k).2) j) :
    ∀ t ∈ Finset.Ico k k',
      fwlpMinIndex (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) ≠ j := by
  intro t ht heq
  have hlt := fwlp_dualSlack_screening_lt hy₁ hk hgap t ht
  have hmin := fwlpMinIndex_le (c - Matrix.toEuclideanLin Aᵀ (fwlpState A b c ξ η x₁ y₁ t).2) j₀
  rw [heq] at hmin
  linarith

end EfficientFWLP

/-! ### Unit Simplex-Corner QP and KKT Conditions -/

section UnitSimplexQP

/-- Quadratic objective `-⟪w, x⟫ + ‖x‖ ^ 2 / 2` of the normalized unit simplex-corner QP. -/
noncomputable def unitSimplexQPObj {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪w, x⟫ + ‖x‖ ^ 2 / 2

lemma unitSimplexQPObj_def {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) :
    unitSimplexQPObj w x = -⟪w, x⟫ + ‖x‖ ^ 2 / 2 := rfl

/-- Exact quadratic-difference identity relating `unitSimplexQPObj` to the variational inequality
for `projPrimalSimplex 1 zero_le_one w`. -/
theorem unitSimplexQPObj_sub_eq {n : ℕ} (w x y : EuclideanSpace ℝ (Fin n)) :
    unitSimplexQPObj w y - unitSimplexQPObj w x = ‖y - x‖ ^ 2 / 2 - ⟪w - x, y - x⟫ := by
  rw [unitSimplexQPObj_def, unitSimplexQPObj_def]
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real y x
  have hinner : ⟪w - x, y - x⟫ = ⟪w, y⟫ - ⟪w, x⟫ - ⟪x, y⟫ + ⟪x, x⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hxy : ⟪x, y⟫ = ⟪y, x⟫ := real_inner_comm y x
  linarith

/-- Equivalence between minimizing `unitSimplexQPObj w` on `primalSimplex n 1` and
`projPrimalSimplex 1 zero_le_one w`. -/
theorem isMinOn_unitSimplexQPObj_iff_eq_projPrimalSimplex {n : ℕ}
    (w x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ primalSimplex n 1 ∧ IsMinOn (unitSimplexQPObj w) (primalSimplex n 1) x) ↔
      x = projPrimalSimplex 1 zero_le_one w := by
  set p := projPrimalSimplex 1 zero_le_one w
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩
  · have hle : unitSimplexQPObj w x ≤ unitSimplexQPObj w p :=
      hmin (projPrimalSimplex_mem 1 zero_le_one w)
    have hvi : ⟪w - p, x - p⟫ ≤ 0 := inner_sub_projPrimalSimplex_le_zero zero_le_one w hx
    have hdiff := unitSimplexQPObj_sub_eq w p x
    have hnorm_sq : ‖x - p‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - p)]))
  · rintro rfl
    refine ⟨projPrimalSimplex_mem 1 zero_le_one w, fun y hy ↦ ?_⟩
    have hvi : ⟪w - p, y - p⟫ ≤ 0 := inner_sub_projPrimalSimplex_le_zero zero_le_one w hy
    have hdiff := unitSimplexQPObj_sub_eq w p y
    have hnonneg : 0 ≤ ‖y - p‖ ^ 2 / 2 := by positivity
    change unitSimplexQPObj w p ≤ unitSimplexQPObj w y
    linarith

/-- Rescaling equivalence for Euclidean projection onto the truncated primal simplex: for `0 < ξ`,
`projPrimalSimplex ξ hξ w₀ = ξ • projPrimalSimplex 1 zero_le_one ((1 / ξ) • w₀)`. -/
theorem projPrimalSimplex_eq_smul_one {n : ℕ} {ξ : ℝ} {hξ : 0 ≤ ξ} (hξ_pos : 0 < ξ)
    (w₀ : EuclideanSpace ℝ (Fin n)) :
    projPrimalSimplex ξ hξ w₀ = ξ • projPrimalSimplex 1 zero_le_one ((1 / ξ) • w₀) := by
  symm
  rw [eq_projPrimalSimplex_iff hξ]
  set p₁ := projPrimalSimplex 1 zero_le_one ((1 / ξ) • w₀)
  have hp₁ : p₁ ∈ primalSimplex n 1 := projPrimalSimplex_mem 1 zero_le_one _
  refine ⟨⟨fun j ↦ mul_nonneg hξ (hp₁.1 j), ?_⟩, fun r hr ↦ ?_⟩
  · calc ∑ j, (ξ • p₁) j
        = ξ * ∑ j, p₁ j := by simp [Finset.mul_sum]
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left hp₁.2 hξ
      _ = ξ := mul_one ξ
  · have hr₁ : (1 / ξ) • r ∈ primalSimplex n 1 := by
      refine ⟨fun j ↦ mul_nonneg (by positivity) (hr.1 j), ?_⟩
      calc ∑ j, ((1 / ξ) • r) j
          = (1 / ξ) * ∑ j, r j := by simp [Finset.mul_sum]
        _ ≤ (1 / ξ) * ξ := mul_le_mul_of_nonneg_left hr.2 (by positivity)
        _ = 1 := one_div_mul_cancel hξ_pos.ne'
    have hvi := inner_sub_projPrimalSimplex_le_zero zero_le_one ((1 / ξ) • w₀) hr₁
    have hw : w₀ - ξ • p₁ = ξ • ((1 / ξ) • w₀ - p₁) := by
      rw [smul_sub, smul_smul, mul_one_div_cancel hξ_pos.ne', one_smul]
    have hr' : r - ξ • p₁ = ξ • ((1 / ξ) • r - p₁) := by
      rw [smul_sub, smul_smul, mul_one_div_cancel hξ_pos.ne', one_smul]
    rw [hw, hr', real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hξ (mul_nonpos_of_nonneg_of_nonpos hξ hvi)

/-- All-ones vector `e ∈ ℝⁿ`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

lemma onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- Inner product with `onesVec n` on the left computes the coordinate sum `∑ i, v i`. -/
theorem inner_onesVec_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVec n, v⟫ = ∑ i, v i := by
  simp [real_inner_eq_dotProduct, dotProduct]

/-- Inner product with `onesVec n` on the right computes the coordinate sum `∑ i, v i`. -/
theorem inner_onesVec_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, onesVec n⟫ = ∑ i, v i := by
  simp [real_inner_eq_dotProduct, dotProduct]

/-- KKT optimality conditions for the unit simplex-corner QP. -/
def IsUnitSimplexKKT {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  -w + x + μ • onesVec n - z = 0 ∧ ∑ i, x i ≤ 1 ∧ μ * (∑ i, x i - 1) = 0 ∧
    ⟪z, x⟫ = 0 ∧ (∀ i, 0 ≤ x i) ∧ 0 ≤ μ ∧ ∀ i, 0 ≤ z i

lemma isUnitSimplexKKT_def {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsUnitSimplexKKT w x μ z ↔
      -w + x + μ • onesVec n - z = 0 ∧ ∑ i, x i ≤ 1 ∧ μ * (∑ i, x i - 1) = 0 ∧
        ⟪z, x⟫ = 0 ∧ (∀ i, 0 ≤ x i) ∧ 0 ≤ μ ∧ ∀ i, 0 ≤ z i := Iff.rfl

@[simp, grind =] lemma isUnitSimplexKKT_iff {n : ℕ} (w x : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsUnitSimplexKKT w x μ z ↔
      -w + x + μ • onesVec n - z = 0 ∧ ∑ i, x i ≤ 1 ∧ μ * (∑ i, x i - 1) = 0 ∧
        ⟪z, x⟫ = 0 ∧ (∀ i, 0 ≤ x i) ∧ 0 ≤ μ ∧ ∀ i, 0 ≤ z i := Iff.rfl

/-- Primal feasibility of any KKT point `x` in `primalSimplex n 1`. -/
theorem IsUnitSimplexKKT.mem_primalSimplex {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) :
    x ∈ primalSimplex n 1 :=
  ⟨hkkt.2.2.2.2.1, hkkt.2.1⟩

/-- Coordinatewise stationarity `w i = x i - z i + μ` from the KKT stationarity equation. -/
theorem IsUnitSimplexKKT.apply_eq {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) (i : Fin n) :
    w i = x i - z i + μ := by
  have hi := congrFun (congrArg WithLp.ofLp hkkt.1) i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one, PiLp.zero_apply] at hi
  linarith

/-- Coordinatewise dual complementarity `z i * x i = 0` from `⟪z, x⟫ = 0` and `z, x ≥ 0`. -/
theorem IsUnitSimplexKKT.mul_eq_zero {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) (i : Fin n) :
    z i * x i = 0 := by
  have hsum : ∑ j, z j * x j = 0 := by
    rw [← dotProduct, ← real_inner_eq_dotProduct]
    exact hkkt.2.2.2.1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hkkt.2.2.2.2.2.2 j) (hkkt.2.2.2.2.1 j)).mp hsum i (Finset.mem_univ i)

/-- Global optimality of KKT points: if `(x, μ, z)` satisfies `IsUnitSimplexKKT w x μ z`, then
`x = projPrimalSimplex 1 zero_le_one w`. -/
theorem IsUnitSimplexKKT.eq_projPrimalSimplex {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) :
    x = projPrimalSimplex 1 zero_le_one w := by
  rw [eq_projPrimalSimplex_iff zero_le_one]
  refine ⟨hkkt.mem_primalSimplex, fun y hy ↦ ?_⟩
  have hwx : w - x = μ • onesVec n - z := by
    rw [← add_zero (w - x), ← hkkt.1]; abel
  have hzy : 0 ≤ ⟪z, y⟫ := by
    rw [real_inner_eq_dotProduct, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hkkt.2.2.2.2.2.2 i) (hy.1 i)
  have hzx : ⟪z, x⟫ = 0 := hkkt.2.2.2.1
  have hμ_le : μ * (∑ i, y i - ∑ i, x i) ≤ 0 := by
    have hsplit : μ * (∑ i, y i - ∑ i, x i) = μ * (∑ i, y i - 1) - μ * (∑ i, x i - 1) := by ring
    rw [hsplit, hkkt.2.2.1, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hkkt.2.2.2.2.2.1 (sub_nonpos.mpr hy.2)
  rw [hwx, inner_sub_left, real_inner_smul_left, inner_onesVec_left, inner_sub_right]
  have hsum_sub : ∑ i, (y - x) i = ∑ i, y i - ∑ i, x i := by
    simp [Finset.sum_sub_distrib]
  rw [hsum_sub]
  linarith

/-- Any KKT point minimizes `unitSimplexQPObj w` over `primalSimplex n 1`. -/
theorem IsUnitSimplexKKT.isMinOn_unitSimplexQPObj {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) :
    IsMinOn (unitSimplexQPObj w) (primalSimplex n 1) x :=
  ((isMinOn_unitSimplexQPObj_iff_eq_projPrimalSimplex w x).mpr hkkt.eq_projPrimalSimplex).2

end UnitSimplexQP

/-! ### Coordinate Sign Classification Relative to `μ` -/

section Lemma5

/-- Any KKT solution `(x, μ, z)` with `∑ i, x i = 1` admits an index `j : Fin n` such that
`μ < w j`. -/
theorem IsUnitSimplexKKT.exists_gt_of_sum_eq_one {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z)
    (hsum : ∑ i, x i = 1) : ∃ j : Fin n, μ < w j := by
  have hex : ∃ j : Fin n, 0 < x j := by
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin n, x j = 0 := fun j ↦ le_antisymm (h j) (hkkt.2.2.2.2.1 j)
    have : ∑ j, x j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith
  obtain ⟨j, hj⟩ := hex
  have hzj : z j = 0 := _root_.mul_eq_zero.mp (hkkt.mul_eq_zero j) |>.resolve_right hj.ne'
  refine ⟨j, ?_⟩
  have hstat := hkkt.apply_eq j
  linarith

/-- If `μ < w j` in a KKT triple `(x, μ, z)`, then `0 < x j` and `z j = 0`. -/
theorem IsUnitSimplexKKT.pos_and_eq_zero_of_gt {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) {j : Fin n}
    (hj : μ < w j) : 0 < x j ∧ z j = 0 := by
  have hstat := hkkt.apply_eq j
  have hzj_nonneg : 0 ≤ z j := hkkt.2.2.2.2.2.2 j
  have hxj : 0 < x j := by linarith
  have hzj : z j = 0 := _root_.mul_eq_zero.mp (hkkt.mul_eq_zero j) |>.resolve_right hxj.ne'
  exact ⟨hxj, hzj⟩

/-- If `w j < μ` in a KKT triple `(x, μ, z)`, then `x j = 0` and `0 < z j`. -/
theorem IsUnitSimplexKKT.eq_zero_and_pos_of_lt {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) {j : Fin n}
    (hj : w j < μ) : x j = 0 ∧ 0 < z j := by
  have hstat := hkkt.apply_eq j
  have hxj_nonneg : 0 ≤ x j := hkkt.2.2.2.2.1 j
  have hzj : 0 < z j := by linarith
  have hxj : x j = 0 := _root_.mul_eq_zero.mp (hkkt.mul_eq_zero j) |>.resolve_left hzj.ne'
  exact ⟨hxj, hzj⟩

/-- If `w j = μ` in a KKT triple `(x, μ, z)`, then `x j = 0` and `z j = 0`. -/
theorem IsUnitSimplexKKT.eq_zero_of_eq {n : ℕ} {w x : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hkkt : IsUnitSimplexKKT w x μ z) {j : Fin n}
    (hj : w j = μ) : x j = 0 ∧ z j = 0 := by
  have hstat := hkkt.apply_eq j
  have hxz : x j = z j := by linarith
  have hmul : x j * x j = 0 := by simpa only [hxz] using hkkt.mul_eq_zero j
  have hxj : x j = 0 := mul_self_eq_zero.mp hmul
  exact ⟨hxj, hxz.symm.trans hxj⟩

end Lemma5

/-! ### Projection Algorithm, Finite Termination, and KKT Optimality -/

section Algorithm3

/-- Descending sort permutation `σ : Equiv.Perm (Fin n)` for `w`. -/
noncomputable def rk1SortPerm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc w.ofLp

lemma rk1SortPerm_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    rk1SortPerm w = Tuple.sortDesc w.ofLp := rfl

/-- Sorted descending entries `w̄ := w ∘ σ`. -/
noncomputable def rk1Sorted {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  w.ofLp ∘ rk1SortPerm w

lemma rk1Sorted_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    rk1Sorted w = w.ofLp ∘ rk1SortPerm w := rfl

@[simp] lemma rk1Sorted_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rk1Sorted w j = w (rk1SortPerm w j) := rfl

/-- The sorted tuple `rk1Sorted w` is antitone (non-increasing). -/
theorem antitone_rk1Sorted {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Antitone (rk1Sorted w) :=
  Tuple.antitone_sortDesc w.ofLp

/-- Cumulative prefix sum `S(j) = ∑ i ≤ j, w̄_i` of the sorted vector. -/
noncomputable def rk1Cumsum {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic j, rk1Sorted w i

lemma rk1Cumsum_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rk1Cumsum w j = ∑ i ∈ Finset.Iic j, rk1Sorted w i := rfl

lemma rk1Cumsum_zero {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    rk1Cumsum w 0 = rk1Sorted w 0 := by
  rw [rk1Cumsum_def]
  have hIic : Finset.Iic (0 : Fin n) = {0} := by ext i; simp
  rw [hIic, Finset.sum_singleton]

lemma rk1Cumsum_succ {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (h : (j : ℕ) + 1 < n) :
    rk1Cumsum w ⟨(j : ℕ) + 1, h⟩ = rk1Cumsum w j + rk1Sorted w ⟨(j : ℕ) + 1, h⟩ := by
  rw [rk1Cumsum_def, rk1Cumsum_def]
  have hIic : Finset.Iic (⟨(j : ℕ) + 1, h⟩ : Fin n) =
      insert ⟨(j : ℕ) + 1, h⟩ (Finset.Iic j) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  have hnot : (⟨(j : ℕ) + 1, h⟩ : Fin n) ∉ Finset.Iic j := by
    simp [Finset.mem_Iic, Fin.le_def]
  rw [hIic, Finset.sum_insert hnot, add_comm]

/-- Candidate Lagrange multiplier `μ_j = (S(j) - 1) / (j + 1)` at `0`-based index `j : Fin n`. -/
noncomputable def rk1Mu {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  (rk1Cumsum w j - 1) / ((j : ℕ) + 1 : ℝ)

lemma rk1Mu_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    rk1Mu w j = (rk1Cumsum w j - 1) / ((j : ℕ) + 1 : ℝ) := rfl

/-- Break condition of the unit-simplex projection loop at `0`-based index `j : Fin n`:
`μ_j ≤ w̄_j` and either `j + 1 = n` or `w̄_{j+1} ≤ μ_j`. -/
def IsRk1BreakIndex {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Prop :=
  rk1Mu w j ≤ rk1Sorted w j ∧
    ∀ h : (j : ℕ) + 1 < n, rk1Sorted w ⟨(j : ℕ) + 1, h⟩ ≤ rk1Mu w j

lemma isRk1BreakIndex_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    IsRk1BreakIndex w j ↔
      rk1Mu w j ≤ rk1Sorted w j ∧
        ∀ h : (j : ℕ) + 1 < n, rk1Sorted w ⟨(j : ℕ) + 1, h⟩ ≤ rk1Mu w j := Iff.rfl

@[simp, grind =] lemma isRk1BreakIndex_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    IsRk1BreakIndex w j ↔
      rk1Mu w j ≤ rk1Sorted w j ∧
        ∀ h : (j : ℕ) + 1 < n, rk1Sorted w ⟨(j : ℕ) + 1, h⟩ ≤ rk1Mu w j := Iff.rfl

private lemma rk1Mu_lt_rk1Sorted_of_forall_lt_not_break {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (hk : k < n) (hnot : ∀ i : Fin n, (i : ℕ) < k → ¬ IsRk1BreakIndex w i) :
    rk1Mu w ⟨k, hk⟩ < rk1Sorted w ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have : NeZero n := ⟨Nat.ne_of_gt hk⟩
    have hzero : (⟨0, hk⟩ : Fin n) = (0 : Fin n) := rfl
    rw [rk1Mu_def, hzero, rk1Cumsum_zero]
    norm_num
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hprev := ih hk' fun i hi ↦ hnot i (Nat.lt_succ_of_lt hi)
    have hnb : ¬ IsRk1BreakIndex w ⟨k, hk'⟩ := hnot ⟨k, hk'⟩ (Nat.lt_succ_self k)
    rw [isRk1BreakIndex_iff] at hnb
    have hlt_next : rk1Mu w ⟨k, hk'⟩ < rk1Sorted w ⟨k + 1, hk⟩ := by
      by_contra hle
      push Not at hle
      refine hnb ⟨hprev.le, fun h ↦ ?_⟩
      simpa using hle
    rw [rk1Mu_def] at hlt_next ⊢
    rw [rk1Cumsum_succ w ⟨k, hk'⟩ hk]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk1_pos] at hlt_next
    refine (div_lt_iff₀ hk2_pos).mpr ?_
    push_cast
    linarith

/-- Finite termination of the projection search: for `[NeZero n]`, some index `j : Fin n`
satisfies `IsRk1BreakIndex w j`. -/
theorem exists_isRk1BreakIndex {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin n, IsRk1BreakIndex w j := by
  by_contra h
  push Not at h
  have hn : n - 1 < n := Nat.sub_lt (NeZero.pos n) one_pos
  have hlt := rk1Mu_lt_rk1Sorted_of_forall_lt_not_break w (n - 1) hn fun i _ ↦ h i
  refine h ⟨n - 1, hn⟩ ⟨hlt.le, fun hgt ↦ ?_⟩
  exfalso
  have h1 : 1 ≤ n := NeZero.pos n
  dsimp only at hgt
  omega

/-- First break index `J : Fin n` satisfying `IsRk1BreakIndex w J`. -/
noncomputable def rk1BreakIndex {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) : Fin n :=
  @Finset.min' (Fin n) _
    (@Finset.filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _) Finset.univ)
    (by
      obtain ⟨j, hj⟩ := exists_isRk1BreakIndex w
      exact ⟨j, (@Finset.mem_filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _)
        Finset.univ j).mpr ⟨Finset.mem_univ j, hj⟩⟩)

/-- The selected break index `rk1BreakIndex w` satisfies `IsRk1BreakIndex w`. -/
theorem isRk1BreakIndex_rk1BreakIndex {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    IsRk1BreakIndex w (rk1BreakIndex w) := by
  have hmem := @Finset.min'_mem (Fin n) _
    (@Finset.filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _) Finset.univ)
    (by
      obtain ⟨j, hj⟩ := exists_isRk1BreakIndex w
      exact ⟨j, (@Finset.mem_filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _)
        Finset.univ j).mpr ⟨Finset.mem_univ j, hj⟩⟩)
  exact ((@Finset.mem_filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _)
    Finset.univ (rk1BreakIndex w)).mp hmem).2

/-- Minimality of `rk1BreakIndex w`: no strictly smaller index `i < rk1BreakIndex w` satisfies
`IsRk1BreakIndex w i`. -/
theorem not_isRk1BreakIndex_of_lt_rk1BreakIndex {n : ℕ} [NeZero n]
    (w : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i < rk1BreakIndex w) :
    ¬ IsRk1BreakIndex w i := by
  intro hbi
  have hmem : i ∈ @Finset.filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _) Finset.univ :=
    (@Finset.mem_filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _)
      Finset.univ i).mpr ⟨Finset.mem_univ i, hbi⟩
  have hle : rk1BreakIndex w ≤ i :=
    @Finset.min'_le (Fin n) _
      (@Finset.filter (Fin n) (IsRk1BreakIndex w) (Classical.decPred _) Finset.univ) i hmem
  exact hi.not_ge hle

/-- Finite-step bound: `(rk1BreakIndex w : ℕ) < n`. -/
theorem rk1BreakIndex_lt {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    (rk1BreakIndex w : ℕ) < n :=
  (rk1BreakIndex w).isLt

/-- For every index `i ≤ rk1BreakIndex w`, `rk1Mu w i ≤ rk1Sorted w i`. -/
theorem rk1Mu_le_rk1Sorted_of_le_rk1BreakIndex {n : ℕ} [NeZero n]
    (w : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ≤ rk1BreakIndex w) :
    rk1Mu w i ≤ rk1Sorted w i := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact (isRk1BreakIndex_rk1BreakIndex w).1
  · exact (rk1Mu_lt_rk1Sorted_of_forall_lt_not_break w i.1 i.isLt fun p hp ↦
      not_isRk1BreakIndex_of_lt_rk1BreakIndex w (lt_trans hp hlt)).le

/-- For every index `i > rk1BreakIndex w`, `rk1Sorted w i ≤ rk1Mu w (rk1BreakIndex w)`. -/
theorem rk1Sorted_le_rk1Mu_of_rk1BreakIndex_lt {n : ℕ} [NeZero n]
    (w : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : rk1BreakIndex w < i) :
    rk1Sorted w i ≤ rk1Mu w (rk1BreakIndex w) := by
  set J := rk1BreakIndex w
  have hJ1 : (J : ℕ) + 1 < n := lt_of_le_of_lt hi i.isLt
  have hle : (⟨(J : ℕ) + 1, hJ1⟩ : Fin n) ≤ i := hi
  exact (antitone_rk1Sorted w hle).trans ((isRk1BreakIndex_rk1BreakIndex w).2 hJ1)

/-- Closed-form rank-1 simplex-corner QP solver: constructs a KKT triple `(x, μ, z)` for the unit
simplex-corner QP with objective coefficient `w`. -/
noncomputable def algRk1 {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) :=
  let J := rk1BreakIndex w
  let μ := rk1Mu w J
  if 0 ≤ μ then
    (WithLp.toLp 2 fun i ↦ if (rk1SortPerm w).symm i ≤ J then w i - μ else 0,
      μ,
      WithLp.toLp 2 fun i ↦ if (rk1SortPerm w).symm i ≤ J then 0 else μ - w i)
  else
    (WithLp.toLp 2 fun i ↦ max 0 (w i),
      0,
      WithLp.toLp 2 fun i ↦ max 0 (w i) - w i)

lemma algRk1_def {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    algRk1 w =
      let J := rk1BreakIndex w
      let μ := rk1Mu w J
      if 0 ≤ μ then
        (WithLp.toLp 2 fun i ↦ if (rk1SortPerm w).symm i ≤ J then w i - μ else 0,
          μ,
          WithLp.toLp 2 fun i ↦ if (rk1SortPerm w).symm i ≤ J then 0 else μ - w i)
      else
        (WithLp.toLp 2 fun i ↦ max 0 (w i),
          0,
          WithLp.toLp 2 fun i ↦ max 0 (w i) - w i) := rfl

/-- Boundary-branch formula for `algRk1 w` when `0 ≤ rk1Mu w (rk1BreakIndex w)`. -/
theorem algRk1_of_nonneg {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 ≤ rk1Mu w (rk1BreakIndex w)) :
    algRk1 w =
      (WithLp.toLp 2 fun i ↦
          if (rk1SortPerm w).symm i ≤ rk1BreakIndex w then
            w i - rk1Mu w (rk1BreakIndex w)
          else 0,
        rk1Mu w (rk1BreakIndex w),
        WithLp.toLp 2 fun i ↦
          if (rk1SortPerm w).symm i ≤ rk1BreakIndex w then 0
          else rk1Mu w (rk1BreakIndex w) - w i) := by
  rw [algRk1_def]; dsimp only
  split_ifs
  rfl

/-- Interior-branch formula for `algRk1 w` when `rk1Mu w (rk1BreakIndex w) < 0`. -/
theorem algRk1_of_neg {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)}
    (hμ : rk1Mu w (rk1BreakIndex w) < 0) :
    algRk1 w =
      (WithLp.toLp 2 fun i ↦ max 0 (w i), 0, WithLp.toLp 2 fun i ↦ max 0 (w i) - w i) := by
  rw [algRk1_def]; dsimp only
  split_ifs with h
  · exact absurd hμ h.not_gt
  · rfl

/-- In the boundary branch `0 ≤ rk1Mu w (rk1BreakIndex w)`, the primal output of `algRk1 w`
sums to `1`. -/
theorem sum_algRk1_eq_one_of_nonneg {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 ≤ rk1Mu w (rk1BreakIndex w)) : ∑ i, (algRk1 w).1 i = 1 := by
  rw [algRk1_of_nonneg hμ]
  set J := rk1BreakIndex w
  set μ := rk1Mu w J
  set σ := rk1SortPerm w
  calc ∑ i : Fin n, (WithLp.toLp 2 fun i ↦ if σ.symm i ≤ J then w i - μ else 0) i
      = ∑ i : Fin n, (if σ.symm i ≤ J then w i - μ else 0) := rfl
    _ = ∑ q : Fin n, (if σ.symm (σ q) ≤ J then w (σ q) - μ else 0) :=
        (Equiv.sum_comp σ fun i ↦ if σ.symm i ≤ J then w i - μ else 0).symm
    _ = ∑ q : Fin n, (if q ≤ J then rk1Sorted w q - μ else 0) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Equiv.symm_apply_apply]; rfl
    _ = ∑ q ∈ Finset.Iic J, (rk1Sorted w q - μ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun q _ ↦ rfl
        ext q; simp
    _ = (∑ q ∈ Finset.Iic J, rk1Sorted w q) - ∑ _q ∈ Finset.Iic J, μ := by
        simp only [Finset.sum_sub_distrib]
    _ = rk1Cumsum w J - ((J : ℕ) + 1 : ℝ) * μ := by
        rw [rk1Cumsum_def, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ = 1 := by
        have hden : ((J : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        dsimp only [μ]
        rw [rk1Mu_def, mul_div_cancel₀ _ hden]
        ring

/-- In the interior branch `rk1Mu w (rk1BreakIndex w) < 0`, the primal output of `algRk1 w`
satisfies `∑ i, (algRk1 w).1 i < 1`. -/
theorem sum_algRk1_lt_one_of_neg {n : ℕ} [NeZero n] {w : EuclideanSpace ℝ (Fin n)}
    (hμ : rk1Mu w (rk1BreakIndex w) < 0) : ∑ i, (algRk1 w).1 i < 1 := by
  classical
  rw [algRk1_of_neg hμ]
  set J := rk1BreakIndex w
  set σ := rk1SortPerm w
  have hsum_eq :
      ∑ i : Fin n, (WithLp.toLp 2 fun i ↦ max 0 (w i)) i =
        ∑ q ∈ Finset.Iic J, max 0 (rk1Sorted w q) := by
    calc ∑ i : Fin n, (WithLp.toLp 2 fun i ↦ max 0 (w i)) i
        = ∑ i : Fin n, max 0 (w i) := rfl
      _ = ∑ q : Fin n, max 0 (rk1Sorted w q) :=
          (Equiv.sum_comp σ fun i ↦ max 0 (w i)).symm
      _ = ∑ q ∈ Finset.Iic J, max 0 (rk1Sorted w q) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
          have hJq : J < q := not_le.mp (by simpa [Finset.mem_Iic] using hq)
          have hle : rk1Sorted w q ≤ 0 :=
            (rk1Sorted_le_rk1Mu_of_rk1BreakIndex_lt w hJq).trans hμ.le
          exact max_eq_left hle
  rw [hsum_eq]
  by_contra hge
  push Not at hge
  set S := (Finset.Iic J).filter fun q ↦ 0 < rk1Sorted w q
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∑ q ∈ Finset.Iic J, max 0 (rk1Sorted w q) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot : q ∉ S := by rw [hempty]; exact Finset.notMem_empty q
      have hle : rk1Sorted w q ≤ 0 := by
        by_contra hpos
        exact hnot (Finset.mem_filter.mpr ⟨hq, not_le.mp hpos⟩)
      exact max_eq_left hle
    linarith
  set p := S.max' hS
  have hp_mem : p ∈ S := Finset.max'_mem S hS
  have hpJ : p ≤ J := Finset.mem_Iic.mp (Finset.mem_filter.mp hp_mem).1
  have hp_pos : 0 < rk1Sorted w p := (Finset.mem_filter.mp hp_mem).2
  have hcumsum_eq : rk1Cumsum w p = ∑ q ∈ Finset.Iic J, max 0 (rk1Sorted w q) := by
    rw [rk1Cumsum_def]
    calc ∑ q ∈ Finset.Iic p, rk1Sorted w q
        = ∑ q ∈ Finset.Iic p, max 0 (rk1Sorted w q) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hpos_q : 0 < rk1Sorted w q :=
            lt_of_lt_of_le hp_pos (antitone_rk1Sorted w (Finset.mem_Iic.mp hq))
          exact (max_eq_right hpos_q.le).symm
      _ = ∑ q ∈ Finset.Iic J, max 0 (rk1Sorted w q) := by
          refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr hpJ) fun q hqJ hqp ↦ ?_
          have hpq : p < q := not_le.mp (by simpa [Finset.mem_Iic] using hqp)
          have hle : rk1Sorted w q ≤ 0 := by
            by_contra hpos_q
            have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqJ, not_le.mp hpos_q⟩
            exact hpq.not_ge (Finset.le_max' S q hqS)
          exact max_eq_left hle
  have hμp_nonneg : 0 ≤ rk1Mu w p := by
    rw [rk1Mu_def]
    refine div_nonneg (by linarith) (by positivity)
  rcases hpJ.eq_or_lt with hpeq | hpJ_lt
  · rw [hpeq] at hμp_nonneg
    exact absurd hμp_nonneg hμ.not_ge
  · have hp1 : (p : ℕ) + 1 < n := lt_of_le_of_lt hpJ_lt J.isLt
    have hnb : ¬ IsRk1BreakIndex w p := not_isRk1BreakIndex_of_lt_rk1BreakIndex w hpJ_lt
    have hle_p : rk1Mu w p ≤ rk1Sorted w p := rk1Mu_le_rk1Sorted_of_le_rk1BreakIndex w hpJ
    rw [isRk1BreakIndex_iff] at hnb
    have hlt_next : rk1Mu w p < rk1Sorted w ⟨(p : ℕ) + 1, hp1⟩ := by
      by_contra hle
      push Not at hle
      refine hnb ⟨hle_p, fun h ↦ ?_⟩
      simpa using hle
    have hnext_pos : 0 < rk1Sorted w ⟨(p : ℕ) + 1, hp1⟩ := lt_of_le_of_lt hμp_nonneg hlt_next
    have hnext_mem : (⟨(p : ℕ) + 1, hp1⟩ : Fin n) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hpJ_lt, hnext_pos⟩
    have hnext_le : (⟨(p : ℕ) + 1, hp1⟩ : Fin n) ≤ p := Finset.le_max' S _ hnext_mem
    exact Nat.not_succ_le_self (p : ℕ) hnext_le

/-- Correctness of the projection algorithm: for every `w : EuclideanSpace ℝ (Fin n)` with
`[NeZero n]`, `algRk1 w` satisfies all KKT optimality conditions `IsUnitSimplexKKT`. -/
theorem isUnitSimplexKKT_algRk1 {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    IsUnitSimplexKKT w (algRk1 w).1 (algRk1 w).2.1 (algRk1 w).2.2 := by
  set J := rk1BreakIndex w
  set μ := rk1Mu w J
  set σ := rk1SortPerm w
  rw [isUnitSimplexKKT_iff]
  rcases le_or_gt 0 μ with hμ | hμ
  · have hsum_one : ∑ i, (algRk1 w).1 i = 1 := sum_algRk1_eq_one_of_nonneg hμ
    rw [algRk1_of_nonneg hμ] at hsum_one ⊢
    refine ⟨?_, hsum_one.le, by rw [hsum_one, sub_self, mul_zero], ?_, ?_, hμ, ?_⟩
    · ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        onesVec_apply, mul_one, PiLp.zero_apply]
      split_ifs <;> ring
    · rw [real_inner_eq_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (if σ.symm i ≤ J then (0 : ℝ) else μ - w i) *
        (if σ.symm i ≤ J then w i - μ else (0 : ℝ)) = 0
      split_ifs <;> ring
    · intro i
      change 0 ≤ if σ.symm i ≤ J then w i - μ else 0
      split_ifs with hi
      · have hle : μ ≤ rk1Sorted w J := (isRk1BreakIndex_rk1BreakIndex w).1
        have hsort : rk1Sorted w J ≤ rk1Sorted w (σ.symm i) := antitone_rk1Sorted w hi
        have hwi : rk1Sorted w (σ.symm i) = w i := by
          rw [rk1Sorted_apply, Equiv.apply_symm_apply]
        linarith
      · exact le_rfl
    · intro i
      change 0 ≤ if σ.symm i ≤ J then 0 else μ - w i
      split_ifs with hi
      · exact le_rfl
      · have hgt : J < σ.symm i := not_le.mp hi
        have hle := rk1Sorted_le_rk1Mu_of_rk1BreakIndex_lt w hgt
        have hwi : rk1Sorted w (σ.symm i) = w i := by
          rw [rk1Sorted_apply, Equiv.apply_symm_apply]
        linarith
  · have hsum_lt : ∑ i, (algRk1 w).1 i < 1 := sum_algRk1_lt_one_of_neg hμ
    rw [algRk1_of_neg hμ] at hsum_lt ⊢
    refine ⟨?_, hsum_lt.le, zero_mul _, ?_, fun i ↦ le_max_left _ _, le_rfl,
      fun i ↦ sub_nonneg.mpr (le_max_right _ _)⟩
    · ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        onesVec_apply, zero_mul, add_zero, PiLp.zero_apply]
      ring
    · rw [real_inner_eq_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (max 0 (w i) - w i) * max 0 (w i) = 0
      rcases le_or_gt 0 (w i) with hwi | hwi
      · rw [max_eq_right hwi, sub_self, zero_mul]
      · rw [max_eq_left hwi.le, mul_zero]

/-- Exact projection correctness of `algRk1`: `(algRk1 w).1 = projPrimalSimplex 1 zero_le_one w`.
-/
theorem algRk1_fst_eq_projPrimalSimplex {n : ℕ} [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    (algRk1 w).1 = projPrimalSimplex 1 zero_le_one w :=
  (isUnitSimplexKKT_algRk1 w).eq_projPrimalSimplex

/-- Existence of KKT multipliers characterizes `projPrimalSimplex 1 zero_le_one w` for any
dimension `n`. -/
theorem exists_isUnitSimplexKKT_iff_eq_projPrimalSimplex {n : ℕ}
    (w x : EuclideanSpace ℝ (Fin n)) :
    (∃ μ z, IsUnitSimplexKKT w x μ z) ↔ x = projPrimalSimplex 1 zero_le_one w := by
  refine ⟨fun ⟨μ, z, hkkt⟩ ↦ hkkt.eq_projPrimalSimplex, ?_⟩
  rintro rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, ?_⟩
    rw [isUnitSimplexKKT_iff]
    refine ⟨?_, by simp, by simp, by simp, fun i ↦ Fin.elim0 i, le_rfl, fun i ↦ Fin.elim0 i⟩
    ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    refine ⟨(algRk1 w).2.1, (algRk1 w).2.2, ?_⟩
    simpa [algRk1_fst_eq_projPrimalSimplex] using isUnitSimplexKKT_algRk1 w

/-- Exact FWLP-P primal subproblem step via `algRk1` for `0 < ξ`:
`r_{k+1} = ξ • (algRk1 ((√k / ξ) • (Aᵀ y_k - c))).1`. -/
theorem fwlppR_succ_eq_smul_algRk1 {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {ξ : ℝ} {hξ : 0 ≤ ξ}
    (hξ_pos : 0 < ξ) {η : ℝ} {hη : 0 ≤ η} (x₁ : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    fwlppR A b c ξ hξ η hη x₁ y₁ (k + 1) =
      ξ • (algRk1 ((Real.sqrt k / ξ) •
        (Matrix.toEuclideanLin Aᵀ (fwlppY A b c ξ hξ η hη x₁ y₁ k) - c))).1 := by
  rw [fwlppR_succ_eq, projPrimalSimplex_eq_smul_one hξ_pos, smul_smul, one_div_mul_eq_div,
    algRk1_fst_eq_projPrimalSimplex]

/-- Closed-form coordinatewise formula for the FWLP-P dual subproblem update `s_{k+1}`:
`s_{k+1}(i) = max (-η) (min η (√k (b - A x_{k+1})_i))`. -/
theorem fwlppS_succ_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {ξ : ℝ} {hξ : 0 ≤ ξ}
    {η : ℝ} {hη : 0 ≤ η} (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (i : Fin m) :
    fwlppS A b c ξ hξ η hη x₁ y₁ (k + 1) i =
      max (-η) (min η (Real.sqrt k *
        (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ (k + 1))) i)) := by
  rw [fwlppS_succ_eq, projDualBox_apply, PiLp.smul_apply, smul_eq_mul]

/-- Shifted-index closed-form coordinatewise formula for `s_k` when `2 ≤ k`. -/
theorem fwlppS_eq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) {ξ : ℝ} {hξ : 0 ≤ ξ}
    {η : ℝ} {hη : 0 ≤ η} (x₁ : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 2 ≤ k) (i : Fin m) :
    fwlppS A b c ξ hξ η hη x₁ y₁ k i =
      max (-η) (min η (Real.sqrt ((k : ℝ) - 1) *
        (b - Matrix.toEuclideanLin A (fwlppX A b c ξ hξ η hη x₁ y₁ k)) i)) := by
  rw [fwlppS_eq hk, projDualBox_apply, PiLp.smul_apply, smul_eq_mul]

end Algorithm3

end Papers.arxiv_2402_18514
