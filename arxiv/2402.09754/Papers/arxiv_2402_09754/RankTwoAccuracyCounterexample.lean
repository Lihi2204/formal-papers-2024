module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09754.SpsvdBreakdown
public import Papers.arxiv_2402_09754.StatisticalAccuracy
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta

/-!
# Rank-2 SpSVD Counterexample to Unrestricted `Theorem 1` (`Eq. (5)`)

This module constructs a joint sample-matrix counterexample demonstrating that `Theorem 1`
(`\label{thm:finsamp}`) in Han, Kim, and Jung, *"Robust SVD Made Easy: A fast and reliable
algorithm for large-scale data analysis"* (`arXiv:2402.09754v1`), requires either canonical
descending right singular vector ordering or target rank `R = 1`: when `R = 2`, constant outlier
rows can align `U^2` with the outlier block and invert greedy `L₁` component selection.

## Main declarations

* `Papers.«arxiv-2402.09754».not_finite_sample_accuracy_spsvd_rankTwo`: for all positive constants
  `C, C', C'' > 0`, under all standing hypotheses (`0 < n₁`, `n₂ = max 3 ⌈3C⌉`, `p = 3`, i.i.d.
  elliptical Gaussian `N(0, diag(9, 4, 1))`, `n ≥ C * p / ε`), for `(spsvd Z 2 ...).v 0` (`R = 2`),
  constant outlier rows `Y k ω = (0, M, M)` force `colNormalize Z` to place `±q` with leading
  eigenvalue `2 > 1` in `U^2`, so greedy `L₁` deflation picks `(spsvd Z 2 ...).v 0 =`
  `rightSingularVec (rowNormalize Z) 1 ≈ ±e₁`, causing `∫ ω, min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖ ∂μ`
  to strictly exceed the `Theorem 1` bound `(1 / δ₀) * (C' * ε + C'' * √((1 - ε) * ε))`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_09754

noncomputable section

section RankTwoSpSVDCounterexample

private lemma abs_coord_le_of_min_sub_add_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (k : Fin d) {δ : ℝ}
    (h : min ‖v - EuclideanSpace.single k 1‖ ‖v + EuclideanSpace.single k 1‖ ≤ δ) :
    1 - δ ≤ |v.ofLp k| ∧ ∀ j : Fin d, j ≠ k → |v.ofLp j| ≤ δ := by
  have hsub : ‖v - EuclideanSpace.single k (1 : ℝ)‖ ≤ δ ∨
      ‖v + EuclideanSpace.single k (1 : ℝ)‖ ≤ δ := by
    rcases le_total ‖v - EuclideanSpace.single k (1 : ℝ)‖
        ‖v + EuclideanSpace.single k (1 : ℝ)‖ with hle | hle
    · left; rwa [min_eq_left hle] at h
    · right; rwa [min_eq_right hle] at h
  refine ⟨?_, fun j hjk ↦ ?_⟩
  · rcases hsub with h1 | h2
    · have hk := (PiLp.norm_apply_le (v - EuclideanSpace.single k (1 : ℝ)) k).trans h1
      rw [Real.norm_eq_abs, PiLp.sub_apply, PiLp.single_eq_same] at hk
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (v.ofLp k)
      rw [abs_one, abs_sub_comm] at htri
      linarith
    · have hk := (PiLp.norm_apply_le (v + EuclideanSpace.single k (1 : ℝ)) k).trans h2
      rw [Real.norm_eq_abs, PiLp.add_apply, PiLp.single_eq_same] at hk
      have htri := abs_sub_abs_le_abs_sub (-1 : ℝ) (v.ofLp k)
      rw [abs_neg, abs_one] at htri
      have hsub' : |(-1 : ℝ) - v.ofLp k| = |v.ofLp k + 1| := by rw [abs_sub_comm]; ring_nf
      rw [hsub'] at htri
      linarith
  · rcases hsub with h1 | h2
    · have hj := (PiLp.norm_apply_le (v - EuclideanSpace.single k (1 : ℝ)) j).trans h1
      rw [Real.norm_eq_abs, PiLp.sub_apply, PiLp.single_eq_of_ne 2 hjk, sub_zero] at hj
      exact hj
    · have hj := (PiLp.norm_apply_le (v + EuclideanSpace.single k (1 : ℝ)) j).trans h2
      rw [Real.norm_eq_abs, PiLp.add_apply, PiLp.single_eq_of_ne 2 hjk, add_zero] at hj
      exact hj

private lemma outlier_bad_v0_l1_ge {n₁ n₂ : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin 3))
    {M : ℝ} (hM : 0 ≤ M) (v₀ : EuclideanSpace ℝ (Fin 3))
    (hv0_near : min ‖v₀ - EuclideanSpace.single 0 1‖ ‖v₀ + EuclideanSpace.single 0 1‖ ≤ 1 / 10)
    (d : ℝ) (u : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    let Y : Fin n₂ → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
    let Z := contaminatedDataMatrix X Y
    2 * (n₂ : ℝ) * M ≤ entrywiseL1Norm (Z - d • rankOneMatrix u v₀) := by
  intro Y Z
  obtain ⟨hv0_0, hv0_ne⟩ := abs_coord_le_of_min_sub_add_single v₀ 0 hv0_near
  have hv0_0' : (9 / 10 : ℝ) ≤ |v₀.ofLp 0| := by norm_num at hv0_0; exact hv0_0
  have hv0_1 : |v₀.ofLp 1| ≤ 1 / 10 := hv0_ne 1 (by decide)
  have hv0_2 : |v₀.ofLp 2| ≤ 1 / 10 := hv0_ne 2 (by decide)
  have hout_row : ∀ r : Fin n₂,
      2 * M ≤ ∑ j : Fin 3, |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) j| := fun r ↦ by
    set a : ℝ := d * u.ofLp (Fin.natAdd n₁ r)
    have h0 : (9 / 10 : ℝ) * |a| ≤ |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) 0| := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      have hZ0 : Z (Fin.natAdd n₁ r) 0 = 0 := by
        simp [Z, contaminatedDataMatrix_apply, Fin.addCases_right, Y]
      rw [hZ0, zero_sub, abs_neg, ← mul_assoc, abs_mul, abs_mul]
      simpa [a, abs_mul, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hv0_0' (abs_nonneg a)
    have h1 : M - (1 / 10 : ℝ) * |a| ≤ |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) 1| := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      have hZ1 : Z (Fin.natAdd n₁ r) 1 = M := by
        simp [Z, contaminatedDataMatrix_apply, Fin.addCases_right, Y]
      rw [hZ1, ← mul_assoc]
      have htri := abs_sub_abs_le_abs_sub M (a * v₀.ofLp 1)
      have hbd : |a * v₀.ofLp 1| ≤ (1 / 10 : ℝ) * |a| := by
        rw [abs_mul, mul_comm |a|]; exact mul_le_mul_of_nonneg_right hv0_1 (abs_nonneg a)
      rw [abs_of_nonneg hM] at htri
      linarith
    have h2 : M - (1 / 10 : ℝ) * |a| ≤ |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) 2| := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      have hZ2 : Z (Fin.natAdd n₁ r) 2 = M := by
        simp [Z, contaminatedDataMatrix_apply, Fin.addCases_right, Y]
      rw [hZ2, ← mul_assoc]
      have htri := abs_sub_abs_le_abs_sub M (a * v₀.ofLp 2)
      have hbd : |a * v₀.ofLp 2| ≤ (1 / 10 : ℝ) * |a| := by
        rw [abs_mul, mul_comm |a|]; exact mul_le_mul_of_nonneg_right hv0_2 (abs_nonneg a)
      rw [abs_of_nonneg hM] at htri
      linarith
    rw [Fin.sum_univ_three]
    linarith [abs_nonneg a]
  rw [entrywiseL1Norm_def, Fin.sum_univ_add]
  have hclean_nn : 0 ≤ ∑ i : Fin n₁, ∑ j : Fin 3,
      |(Z - d • rankOneMatrix u v₀) (Fin.castAdd n₂ i) j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hout_sum : 2 * (n₂ : ℝ) * M ≤ ∑ r : Fin n₂, ∑ j : Fin 3,
      |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) j| := by
    calc 2 * (n₂ : ℝ) * M = ∑ _r : Fin n₂, (2 * M) := by simp; ring
      _ ≤ ∑ r : Fin n₂, ∑ j : Fin 3, |(Z - d • rankOneMatrix u v₀) (Fin.natAdd n₁ r) j| :=
          Finset.sum_le_sum fun r _ ↦ hout_row r
  linarith

private lemma spsvd_step0_colIdx_eq_one_of_gap {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (Z : Matrix (Fin n) (Fin p) ℝ) {B : ℝ}
    (hbest1 : ∃ (d : ℝ) (i : Fin 2),
      entrywiseL1Norm (Z - d • rankOneMatrix (leftSingularVec (colNormalize Z) ⟨i.1, by omega⟩)
        (rightSingularVec (rowNormalize Z) ⟨1, by omega⟩)) < B)
    (hbad0 : ∀ (d : ℝ) (i : Fin 2),
      B ≤ entrywiseL1Norm (Z - d • rankOneMatrix (leftSingularVec (colNormalize Z) ⟨i.1, by omega⟩)
        (rightSingularVec (rowNormalize Z) ⟨0, by omega⟩))) :
    (spsvd Z 2 hn hp).v 0 = rightSingularVec (rowNormalize Z) ⟨1, by omega⟩ := by
  have hv_step2 : (spsvd Z 2 hn hp).v 0 = (spsvdRun Z 2 hn hp 1).v 0 := by
    rw [spsvd_def]
    change (spsvdNext Z 2 hn hp 1 (spsvdRun Z 2 hn hp 1)).v 0 = (spsvdRun Z 2 hn hp 1).v 0
    rw [spsvdNext_def, dite_eq_left Nat.one_lt_two]
    split_ifs
    · dsimp only
      exact Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    · rfl
  rw [hv_step2]
  have hst0_u : (spsvdRun Z 2 hn hp 0).usedU = ∅ := rfl
  have hst0_v : (spsvdRun Z 2 hn hp 0).usedV = ∅ := rfl
  have hst0_res : (spsvdRun Z 2 hn hp 0).residual = Z := rfl
  have hrem : (Finset.univ \ (spsvdRun Z 2 hn hp 0).usedU).Nonempty ∧
      (Finset.univ \ (spsvdRun Z 2 hn hp 0).usedV).Nonempty := by
    rw [hst0_u, hst0_v, Finset.sdiff_empty]
    exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  change (spsvdNext Z 2 hn hp 0 (spsvdRun Z 2 hn hp 0)).v 0 = _
  set Ucand := fun i : Fin 2 ↦ leftSingularVec (colNormalize Z) (Fin.castLE hn i)
  set Vcand := fun j : Fin 2 ↦ rightSingularVec (rowNormalize Z) (Fin.castLE hp j)
  set t := spsvdStepTriple (spsvdRun Z 2 hn hp 0).residual Ucand Vcand
    (spsvdRun Z 2 hn hp 0).usedU (spsvdRun Z 2 hn hp 0).usedV ⟨0, Nat.zero_lt_two⟩
  have hst1_eq : spsvdNext Z 2 hn hp 0 (spsvdRun Z 2 hn hp 0) =
      { residual := (spsvdRun Z 2 hn hp 0).residual -
          |t.1| • rankOneMatrix ((if t.1 < 0 then (-1 : ℝ) else 1) • Ucand t.2.1) (Vcand t.2.2)
        usedU := insert t.2.1 (spsvdRun Z 2 hn hp 0).usedU
        usedV := insert t.2.2 (spsvdRun Z 2 hn hp 0).usedV
        d := Function.update (spsvdRun Z 2 hn hp 0).d ⟨0, Nat.zero_lt_two⟩ |t.1|
        u := Function.update (spsvdRun Z 2 hn hp 0).u ⟨0, Nat.zero_lt_two⟩
          ((if t.1 < 0 then (-1 : ℝ) else 1) • Ucand t.2.1)
        v := Function.update (spsvdRun Z 2 hn hp 0).v ⟨0, Nat.zero_lt_two⟩ (Vcand t.2.2)
        rowIdx := Function.update (spsvdRun Z 2 hn hp 0).rowIdx ⟨0, Nat.zero_lt_two⟩ t.2.1
        colIdx := Function.update (spsvdRun Z 2 hn hp 0).colIdx ⟨0, Nat.zero_lt_two⟩ t.2.2 } := by
    rw [spsvdNext_def, dite_eq_left Nat.zero_lt_two, ite_eq_left hrem]
  have hstep := spsvd_step_isMinOn Z 2 hn hp Nat.zero_lt_two
  have hd1_eq : (spsvdRun Z 2 hn hp (0 + 1)).d ⟨0, Nat.zero_lt_two⟩ = |t.1| := by
    change (spsvdNext Z 2 hn hp 0 (spsvdRun Z 2 hn hp 0)).d ⟨0, Nat.zero_lt_two⟩ = |t.1|
    rw [hst1_eq]; rfl
  have hu1_eq : (spsvdRun Z 2 hn hp (0 + 1)).u ⟨0, Nat.zero_lt_two⟩ =
      (if t.1 < 0 then (-1 : ℝ) else 1) • Ucand t.2.1 := by
    change (spsvdNext Z 2 hn hp 0 (spsvdRun Z 2 hn hp 0)).u ⟨0, Nat.zero_lt_two⟩ = _
    rw [hst1_eq]; rfl
  have hv1_eq : (spsvdRun Z 2 hn hp (0 + 1)).v ⟨0, Nat.zero_lt_two⟩ = Vcand t.2.2 := by
    change (spsvdNext Z 2 hn hp 0 (spsvdRun Z 2 hn hp 0)).v ⟨0, Nat.zero_lt_two⟩ = _
    rw [hst1_eq]; rfl
  have hj₀_eq : t.2.2 = 1 := by
    by_contra hne
    have hj0 : t.2.2 = 0 := Fin.ext (by
      have := t.2.2.isLt; have hne1 : t.2.2.1 ≠ 1 := fun h ↦ hne (Fin.ext h); omega)
    obtain ⟨d1, i1, hd1⟩ := hbest1
    have hnotU : i1 ∉ (spsvdRun Z 2 hn hp 0).usedU := by
      rw [spsvdRun_zero, (spsvdInit_used Z 2 hn hp).1]; exact Finset.notMem_empty i1
    have hnotV : (1 : Fin 2) ∉ (spsvdRun Z 2 hn hp 0).usedV := by
      rw [spsvdRun_zero, (spsvdInit_used Z 2 hn hp).2]; exact Finset.notMem_empty 1
    have hmin1 := hstep.2 d1 i1 1 hnotU hnotV
    rw [hst0_res, hd1_eq, hu1_eq, hv1_eq, hj0] at hmin1
    set s₀ : ℝ := if t.1 < 0 then -1 else 1
    have hrank_eq : |t.1| • rankOneMatrix (s₀ • Ucand t.2.1) (Vcand 0) =
        (|t.1| * s₀) • rankOneMatrix (leftSingularVec (colNormalize Z) ⟨t.2.1.1, by omega⟩)
          (rightSingularVec (rowNormalize Z) ⟨0, by omega⟩) := by
      rw [rankOneMatrix_smul_left, smul_smul]; rfl
    rw [hrank_eq] at hmin1
    change entrywiseL1Norm
        (Z - (|t.1| * s₀) • rankOneMatrix (leftSingularVec (colNormalize Z) ⟨t.2.1.1, by omega⟩)
          (rightSingularVec (rowNormalize Z) ⟨0, by omega⟩)) ≤
      entrywiseL1Norm
        (Z - d1 • rankOneMatrix (leftSingularVec (colNormalize Z) ⟨i1.1, by omega⟩)
          (rightSingularVec (rowNormalize Z) ⟨1, by omega⟩)) at hmin1
    have hbad := hbad0 (|t.1| * s₀) t.2.1
    linarith
  rw [hst1_eq]
  dsimp only
  change Function.update (spsvdRun Z 2 hn hp 0).v ⟨0, Nat.zero_lt_two⟩ (Vcand t.2.2)
      ⟨0, Nat.zero_lt_two⟩ = _
  rw [Function.update_self, hj₀_eq]
  rfl

private lemma min_norm_sub_add_e1_ge_of_e0_near {d : ℕ}
    {v0 v1 w : EuclideanSpace ℝ (Fin d)}
    (hv1 : ‖v1‖ = 1) (horth : ⟪v0, v1⟫_ℝ = 0)
    (hw : ‖w‖ = 1) (hnear : min ‖v0 - w‖ ‖v0 + w‖ ≤ 1 / 10) :
    5 / 4 ≤ min ‖v1 - w‖ ‖v1 + w‖ := by
  have hinner_abs : |⟪v1, w⟫_ℝ| ≤ 1 / 10 := by
    have hvw_le : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖s • v0 - w‖ ≤ 1 / 10 := by
      rcases le_total ‖v0 - w‖ ‖v0 + w‖ with hle | hle
      · exact ⟨1, Or.inl rfl, by simpa [min_eq_left hle] using hnear⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [min_eq_right hle] at hnear
        have hEq : (-1 : ℝ) • v0 - w = -(v0 + w) := by module
        rwa [hEq, norm_neg]
    obtain ⟨s, _, hdist⟩ := hvw_le
    have horth1 : ⟪v1, s • v0⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm v0 v1, horth, mul_zero]
    calc |⟪v1, w⟫_ℝ|
        = |⟪v1, w - s • v0⟫_ℝ| := by rw [inner_sub_right, horth1, sub_zero]
      _ ≤ ‖v1‖ * ‖w - s • v0‖ := abs_real_inner_le_norm _ _
      _ = ‖s • v0 - w‖ := by rw [hv1, one_mul, norm_sub_rev]
      _ ≤ 1 / 10 := hdist
  have hsub_sq : (5 / 4 : ℝ) ^ 2 ≤ ‖v1 - w‖ ^ 2 := by
    rw [norm_sub_sq_real, hv1, hw]
    have h1 : ⟪v1, w⟫_ℝ ≤ 1 / 10 := (abs_le.1 hinner_abs).2
    linarith
  have hadd_sq : (5 / 4 : ℝ) ^ 2 ≤ ‖v1 + w‖ ^ 2 := by
    rw [norm_add_sq_real, hv1, hw]
    have h1 : -(1 / 10) ≤ ⟪v1, w⟫_ℝ := (abs_le.1 hinner_abs).1
    linarith
  have hsq : (5 / 4 : ℝ) ^ 2 ≤ (min ‖v1 - w‖ ‖v1 + w‖) ^ 2 := by
    rcases min_cases ‖v1 - w‖ ‖v1 + w‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> · rw [hm]; linarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (le_min (norm_nonneg _) (norm_nonneg _))
    (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

private lemma gaussian3_posSemidef :
    (Matrix.diagonal ![9, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

private lemma antitone_941 : Antitone (![9, 4, 1] : Fin 3 → ℝ) := fun ⟨a, _⟩ ⟨b, _⟩ hab ↦ by
  have hval : a ≤ b := Fin.le_def.1 hab
  interval_cases a <;> interval_cases b <;> norm_num

private lemma gaussian3_basisFun_eig (i : Fin 3) :
    (Matrix.diagonal ![9, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ((![9, 4, 1] : Fin 3 → ℝ) i) • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext k; fin_cases i <;> fin_cases k <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma gaussian3_strictAnti :
    StrictAnti
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr gaussian3_posSemidef.isHermitian).eigenvalues
        finrank_euclideanSpace_fin) := by
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr gaussian3_posSemidef.isHermitian
  rw [hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
    (EuclideanSpace.basisFun (Fin 3) ℝ) antitone_941 gaussian3_basisFun_eig]
  rintro ⟨a, _⟩ ⟨b, _⟩ hab
  have hval : a < b := Fin.lt_def.1 hab
  interval_cases a <;> interval_cases b <;> norm_num

private lemma gaussian3_eigvec_mem (j : Fin 3) :
    let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      gaussian3_posSemidef.isHermitian).eigenvectorBasis finrank_euclideanSpace_fin
    v j = EuclideanSpace.single j 1 ∨ v j = -EuclideanSpace.single j 1 := by
  intro v
  have hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr gaussian3_posSemidef.isHermitian
  have heig : hSymm.eigenvalues finrank_euclideanSpace_fin j = (![9, 4, 1] : Fin 3 → ℝ) j :=
    congrFun (hSymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
      (EuclideanSpace.basisFun (Fin 3) ℝ) antitone_941 gaussian3_basisFun_eig) j
  have heig_vj := hSymm.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  rw [RCLike.ofReal_real_eq_id, id_eq, heig] at heig_vj
  have hcoord : ∀ k : Fin 3, k ≠ j → (v j).ofLp k = 0 := fun k hkj ↦ by
    have hlhs : ((Matrix.diagonal ![9, 4, 1] :
        Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (v j)).ofLp k =
        (![9, 4, 1] : Fin 3 → ℝ) k * (v j).ofLp k := by
      fin_cases k <;>
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    have hrhs : ((Matrix.diagonal ![9, 4, 1] :
        Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (v j)).ofLp k =
        (![9, 4, 1] : Fin 3 → ℝ) j * (v j).ofLp k :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp k) heig_vj
    have hdiff : ((![9, 4, 1] : Fin 3 → ℝ) k - (![9, 4, 1] : Fin 3 → ℝ) j) * (v j).ofLp k = 0 := by
      linarith
    have hne : (![9, 4, 1] : Fin 3 → ℝ) k - (![9, 4, 1] : Fin 3 → ℝ) j ≠ 0 := by
      fin_cases j <;> fin_cases k <;> first | exact absurd rfl hkj | norm_num
    exact (mul_eq_zero.1 hdiff).resolve_left hne
  have hns := congrArg (· ^ 2) ((hSymm.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 j)
  rw [EuclideanSpace.norm_sq_eq] at hns
  have hsum : ∑ k : Fin 3, ‖(v j).ofLp k‖ ^ 2 = (v j).ofLp j ^ 2 := by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hcoord k hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Real.norm_eq_abs, sq_abs]
  have hsq : (v j).ofLp j ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.1 hsq with hpos | hneg
  · left; ext k; by_cases hkj : k = j <;> simp [hkj, hpos, hcoord]
  · right; ext k; by_cases hkj : k = j <;> simp [hkj, hneg, hcoord]

private lemma gaussian3_isElliptical (n₁ : ℕ) (hn₁ : 0 < n₁) :
    let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![9, 4, 1])
    let μ : Measure (Fin n₁ → EuclideanSpace ℝ (Fin 3)) := Measure.pi (fun _ ↦ ν)
    let X : Fin n₁ → (Fin n₁ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ) ∧
      IsElliptical μ (X ⟨0, hn₁⟩) (Matrix.diagonal ![9, 4, 1]) ∧
      μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0 := by
  intro ν μ X
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_ind : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hX_law : ∀ i : Fin n₁, μ.map (X i) = ν := fun i ↦ by
    have h := Measure.pi_map_eval (μ := fun _ : Fin n₁ ↦ ν) i
    simp [μ, X, measure_univ, h]
  have hX_id : ∀ i, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas ⟨0, hn₁⟩).aemeasurable, by rw [hX_law i, hX_law ⟨0, hn₁⟩]⟩
  have hX_ell : IsElliptical μ (X ⟨0, hn₁⟩) (Matrix.diagonal ![9, 4, 1]) := by
    intro t₁ t₂ hq
    change MeasureTheory.charFun (μ.map (X ⟨0, hn₁⟩)) t₁ =
      MeasureTheory.charFun (μ.map (X ⟨0, hn₁⟩)) t₂
    rw [hX_law ⟨0, hn₁⟩, ProbabilityTheory.charFun_multivariateGaussian gaussian3_posSemidef,
      ProbabilityTheory.charFun_multivariateGaussian gaussian3_posSemidef]
    have hq_diag : ∀ t : EuclideanSpace ℝ (Fin 3),
        ⟪t, (Matrix.diagonal ![9, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin t⟫_ℝ =
          t.ofLp ⬝ᵥ (Matrix.diagonal ![9, 4, 1]) *ᵥ t.ofLp := fun t ↦ by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hq' : t₁.ofLp ⬝ᵥ (Matrix.diagonal ![9, 4, 1]) *ᵥ t₁.ofLp =
        t₂.ofLp ⬝ᵥ (Matrix.diagonal ![9, 4, 1]) *ᵥ t₂.ofLp := by
      linarith [hq_diag t₁, hq_diag t₂]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq']
  have hX0_zero : μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0 := by
    change μ (X ⟨0, hn₁⟩ ⁻¹' {(0 : EuclideanSpace ℝ (Fin 3))}) = 0
    rw [← Measure.map_apply (hX_meas ⟨0, hn₁⟩) (measurableSet_singleton 0), hX_law ⟨0, hn₁⟩]
    have hsub : {(0 : EuclideanSpace ℝ (Fin 3))} ⊆
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' {0} := fun x hx ↦ by simp_all
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      gaussian3_posSemidef (μ := (0 : EuclideanSpace ℝ (Fin 3))) (i := (0 : Fin 3))
    have hnull_sing : NullSingletonClass (ProbabilityTheory.gaussianReal (0 : ℝ)
        ((Matrix.diagonal ![9, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ) 0 0).toNNReal) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
    have hnull : ν ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' {0}) = 0 := by
      have hmp' : ν ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) ⁻¹' {0}) =
          (ProbabilityTheory.gaussianReal ((0 : EuclideanSpace ℝ (Fin 3)) 0)
            ((Matrix.diagonal ![9, 4, 1] : Matrix (Fin 3) (Fin 3) ℝ) 0 0).toNNReal) {0} := by
        rw [← hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      rw [hmp', show (0 : EuclideanSpace ℝ (Fin 3)) 0 = (0 : ℝ) from rfl]
      exact measure_singleton (0 : ℝ)
    exact measure_mono_null hsub hnull
  exact ⟨hprob_μ, hX_ind, hX_meas, hX_id, hX_ell, hX0_zero⟩

private lemma min_norm_sub_add_leftSingularVec_zero_le {n p : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.toEuclideanLin.IsSymmetric)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {d : Fin n → ℝ} (hd : Antitone d) (hb : ∀ k : Fin n, M₀.toEuclideanLin (b k) = d k • b k)
    (hn : 1 ≤ n) (hδ : 0 < eigengap d ⟨0, hn⟩) (A : Matrix (Fin n) (Fin p) ℝ) :
    min ‖leftSingularVec A ⟨0, hn⟩ - b ⟨0, hn⟩‖ ‖leftSingularVec A ⟨0, hn⟩ + b ⟨0, hn⟩‖ ≤
      (2 * √2 / eigengap d ⟨0, hn⟩) * ‖(A * Aᵀ - M₀).toEuclideanLin.toContinuousLinearMap‖ := by
  have hShat_symm : (A * Aᵀ).toEuclideanLin.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_iff_isSymm]
    change (A * Aᵀ)ᵀ = A * Aᵀ; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  let bL := orthonormalBasis_measurableRightSingularVec Aᵀ
  have hbL_eq : ∀ k : Fin n, bL k = leftSingularVec A k := fun k ↦ by
    simp [bL, leftSingularVec_def, rightSingularVec_def]
  let μ : Fin n → ℝ := fun k ↦ A.singularValue k ^ 2
  have hμ_anti : Antitone μ := fun a c hac ↦
    pow_le_pow_left₀ (Matrix.singularValue_nonneg A c) (Matrix.singularValue_antitone A hac) 2
  have hbL_eig : ∀ k : Fin n, (A * Aᵀ).toEuclideanLin (bL k) = μ k • bL k := fun k ↦ by
    rw [hbL_eq k]; simpa [μ] using mul_transpose_self_toEuclideanLin_leftSingularVec A k
  have heig_eq :=
    hShat_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin bL hμ_anti hbL_eig
  let e : Unit ↪ Fin n := ⟨fun _ ↦ ⟨0, hn⟩, fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _⟩
  have hframe : LinearMap.IsSymmetric.IsOrderedEigenframe hShat_symm finrank_euclideanSpace_fin
      e (fun _ ↦ leftSingularVec A ⟨0, hn⟩) :=
    LinearMap.IsSymmetric.isOrderedEigenframe_iff.2
      { orthonormal := orthonormal_subsingleton_iff.2 fun _ ↦ norm_leftSingularVec A ⟨0, hn⟩
        apply_eq := fun x ↦ by
          rw [show e x = ⟨0, hn⟩ from rfl, heig_eq]
          simpa [hbL_eq ⟨0, hn⟩, μ] using hbL_eig ⟨0, hn⟩ }
  exact min_norm_sub_add_le_of_orderedEigenframe hM₀ hShat_symm b hd hb ⟨0, hn⟩ hδ hframe

private lemma outlier_rankOne_symm_basis {n : ℕ} (hn : 2 ≤ n)
    (c q : EuclideanSpace ℝ (Fin n)) (hq_norm : ‖q‖ = 1) (hc_norm : ‖c‖ ≤ 1)
    (hcq_orth : ⟪c, q⟫_ℝ = 0) :
    let M₀ : Matrix (Fin n) (Fin n) ℝ := rankOneMatrix c c + (2 : ℝ) • rankOneMatrix q q
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (d : Fin n → ℝ),
      M₀.toEuclideanLin.IsSymmetric ∧ Antitone d ∧ b ⟨0, by omega⟩ = q ∧
      d ⟨0, by omega⟩ = 2 ∧ 1 ≤ eigengap d ⟨0, by omega⟩ ∧
      ∀ k : Fin n, M₀.toEuclideanLin (b k) = d k • b k := by
  intro M₀
  have hM₀_symm : M₀.IsSymm := by ext i j; simp [M₀, rankOneMatrix_apply]; ring
  have hL_symm : M₀.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hM₀_symm)
  have hrank_apply : ∀ u w x : EuclideanSpace ℝ (Fin n),
      (rankOneMatrix u w).toEuclideanLin x = ⟪w, x⟫_ℝ • u := fun u w x ↦ by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      rankOneMatrix_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hM₀_apply : ∀ x : EuclideanSpace ℝ (Fin n),
      M₀.toEuclideanLin x = ⟪c, x⟫_ℝ • c + (2 * ⟪q, x⟫_ℝ) • q := fun x ↦ by
    have hadd : M₀.toEuclideanLin x =
        (rankOneMatrix c c).toEuclideanLin x + (2 : ℝ) • (rankOneMatrix q q).toEuclideanLin x := by
      ext i; simp [M₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, mul_assoc]
    rw [hadd, hrank_apply c c x, hrank_apply q q x, smul_smul]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {q}
  have hfinrank_S : Module.finrank ℝ S = 1 :=
    finrank_span_singleton (fun hq0 ↦ by rw [hq0, norm_zero] at hq_norm; norm_num at hq_norm)
  have hfinrank_Sorth : Module.finrank ℝ Sᗮ = n - 1 := by
    have hsum := S.finrank_add_finrank_orthogonal
    rw [hfinrank_S, finrank_euclideanSpace_fin] at hsum; omega
  let M_orth : Sᗮ →ₗ[ℝ] Sᗮ :=
    { toFun := fun x ↦ ⟨M₀.toEuclideanLin x.1, by
        rw [Submodule.mem_orthogonal]; intro y hy
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have hqx : ⟪q, x.1⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal S x.1).1 x.2 q (Submodule.mem_span_singleton_self q)
        have hqc : ⟪q, c⟫_ℝ = 0 := by rw [real_inner_comm]; exact hcq_orth
        rw [hM₀_apply, inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_smul_right,
          inner_smul_right, hqc, hqx]; ring⟩
      map_add' := fun x y ↦ Subtype.ext (M₀.toEuclideanLin.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (M₀.toEuclideanLin.map_smul r x.1) }
  have hM_orth_symm : M_orth.IsSymmetric := fun x y ↦ hL_symm x.1 y.1
  let eOrth := hM_orth_symm.eigenvectorBasis hfinrank_Sorth
  let μOrth := hM_orth_symm.eigenvalues hfinrank_Sorth
  have heOrth_eig : ∀ r : Fin (n - 1), M₀.toEuclideanLin (eOrth r).1 = μOrth r • (eOrth r).1 :=
    fun r ↦ by
      simpa only [M_orth, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
        RCLike.ofReal_real_eq_id, id_eq] using
        congrArg Subtype.val (hM_orth_symm.apply_eigenvectorBasis hfinrank_Sorth r)
  have hμOrth_le : ∀ r : Fin (n - 1), 0 ≤ μOrth r ∧ μOrth r ≤ 1 := fun r ↦ by
    have hqx : ⟪q, (eOrth r).1⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal S (eOrth r).1).1 (eOrth r).2 q (Submodule.mem_span_singleton_self q)
    have he_norm : ‖(eOrth r).1‖ = 1 := eOrth.orthonormal.1 r
    have hinner := congrArg (fun w ↦ ⟪(eOrth r).1, w⟫_ℝ) (heOrth_eig r)
    rw [hM₀_apply, hqx, mul_zero, zero_smul, add_zero, inner_smul_right,
      real_inner_comm (eOrth r).1 c, ← sq, inner_smul_right, real_inner_self_eq_norm_sq, he_norm,
      one_pow, mul_one] at hinner
    have hcs : |⟪c, (eOrth r).1⟫_ℝ| ≤ ‖c‖ * ‖(eOrth r).1‖ := abs_real_inner_le_norm _ _
    rw [he_norm, mul_one] at hcs
    have hsq_le : ⟪c, (eOrth r).1⟫_ℝ ^ 2 ≤ 1 := by
      rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hcs.trans hc_norm) 2
    have hinner' : ⟪c, (eOrth r).1⟫_ℝ ^ 2 = μOrth r := by rwa [real_inner_comm] at hinner
    exact ⟨hinner' ▸ sq_nonneg _, hinner' ▸ hsq_le⟩
  let bVec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 = 0 then q else (eOrth ⟨k.1 - 1, by omega⟩).1
  let d : Fin n → ℝ := fun k ↦ if hk : k.1 = 0 then 2 else μOrth ⟨k.1 - 1, by omega⟩
  have hbVec_orth : Orthonormal ℝ bVec := by
    refine orthonormal_iff_ite.2 fun a b ↦ ?_; dsimp only [bVec]
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · rw [dite_eq_left ha, dite_eq_left hb, ite_eq_left (Fin.ext (ha.trans hb.symm)),
        real_inner_self_eq_norm_sq, hq_norm, one_pow]
    · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hab]
      exact (Submodule.mem_orthogonal S _).1 (eOrth ⟨b.1 - 1, by omega⟩).2 q
        (Submodule.mem_span_singleton_self q)
    · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hab, real_inner_comm]
      exact (Submodule.mem_orthogonal S _).1 (eOrth ⟨a.1 - 1, by omega⟩).2 q
        (Submodule.mem_span_singleton_self q)
    · rw [dite_eq_right ha, dite_eq_right hb]
      have hsub : ((⟨a.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨b.1 - 1, by omega⟩) ↔ a = b := by
        simp only [Fin.ext_iff]; omega
      simpa [hsub] using orthonormal_iff_ite.1 eOrth.orthonormal
        ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hbVec_orth (by
      have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range bVec)) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_span_eq_card hbVec_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin]
      exact (Submodule.eq_top_of_finrank_eq hfin).ge)
  refine ⟨b, d, hL_symm, ?_, ?_, rfl, ?_, ?_⟩
  · intro a c hac; dsimp only [d]
    by_cases ha : a.1 = 0 <;> by_cases hc : c.1 = 0
    · rw [dite_eq_left ha, dite_eq_left hc]
    · rw [dite_eq_left ha, dite_eq_right hc]
      exact (hμOrth_le ⟨c.1 - 1, by omega⟩).2.trans (by norm_num)
    · exact absurd (Nat.le_zero.1 (hc ▸ Fin.le_iff_val_le_val.1 hac)) ha
    · rw [dite_eq_right ha, dite_eq_right hc]
      exact hM_orth_symm.eigenvalues_antitone hfinrank_Sorth (Fin.mk_le_mk.2 (by omega))
  · simp [b, bVec]
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h_ne : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).Nonempty :=
      Finset.card_pos.1 (by simp; omega)
    rw [eigengap_def, dite_eq_left h_ne, Finset.le_inf'_iff]; intro k hk
    have hk_pos : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    have hdk : d k = μOrth ⟨k.1 - 1, by omega⟩ := by simp [d, hk_pos]
    have hd0 : d ⟨0, by omega⟩ = 2 := by simp [d]
    rw [hd0, hdk, abs_sub_comm, abs_of_nonneg (by linarith [(hμOrth_le ⟨k.1 - 1, by omega⟩).2])]
    linarith [(hμOrth_le ⟨k.1 - 1, by omega⟩).2]
  · intro k; rw [show b k = bVec k by simp [b]]; dsimp only [bVec, d]; split_ifs
    · rw [hM₀_apply, hcq_orth, zero_smul, zero_add, real_inner_self_eq_norm_sq, hq_norm,
        one_pow, mul_one]
    · exact heOrth_eig ⟨k.1 - 1, by omega⟩

private lemma outlier_good_v1_l1_lt {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 3 ≤ n₂) {B M : ℝ}
    (hB : 0 ≤ B) (hM_big : 9 * (n₁ : ℝ) * (B + 1) + 1 < M)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin 3)) (hX : ∀ i : Fin n₁, ‖X i‖ ≤ B)
    (u₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (v₁ : EuclideanSpace ℝ (Fin 3))
    (hv1_near : min ‖v₁ - EuclideanSpace.single 1 1‖ ‖v₁ + EuclideanSpace.single 1 1‖ ≤ 1 / 10)
    (hu0_near :
      let q : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
        WithLp.toLp 2 (Fin.addCases (fun _ : Fin n₁ ↦ (0 : ℝ)) (fun _ : Fin n₂ ↦ 1 / √(n₂ : ℝ)))
      min ‖u₀ - q‖ ‖u₀ + q‖ ≤ 1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ))) :
    let Y : Fin n₂ → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
    let Z := contaminatedDataMatrix X Y
    ∃ d : ℝ, entrywiseL1Norm (Z - d • rankOneMatrix u₀ v₁) < (2 * (n₂ : ℝ) - 1) * M := by
  intro Y Z
  let q : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
    WithLp.toLp 2 (Fin.addCases (fun _ : Fin n₁ ↦ (0 : ℝ)) (fun _ : Fin n₂ ↦ 1 / √(n₂ : ℝ)))
  have _ := hn₁
  have hn₂_r_ge3 : (3 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hn₂_pos : (0 : ℝ) < n₂ := by positivity
  have hM_pos : 0 < M := by
    have : 0 ≤ 9 * (n₁ : ℝ) * (B + 1) := by positivity
    linarith
  have hsqn₂_pos : 0 < √(n₂ : ℝ) := Real.sqrt_pos.2 hn₂_pos
  have hsqn₂_ge1 : (1 : ℝ) ≤ √(n₂ : ℝ) := Real.one_le_sqrt.2 (by linarith)
  obtain ⟨hv1_1, hv1_ne⟩ := abs_coord_le_of_min_sub_add_single v₁ 1 hv1_near
  have hv1_0 : |v₁.ofLp 0| ≤ 1 / 10 := hv1_ne 0 (by decide)
  have hv1_2 : |v₁.ofLp 2| ≤ 1 / 10 := hv1_ne 2 (by decide)
  have hv1_pos : (9 / 10 : ℝ) ≤ |v₁.ofLp 1| := by norm_num at hv1_1; exact hv1_1
  have hv1_ne0 : v₁.ofLp 1 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hv1_pos; norm_num at hv1_pos
  have hu0_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖u₀ - s • q‖ ≤ 1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)) := by
    rcases le_total ‖u₀ - q‖ ‖u₀ + q‖ with hle | hle
    · refine ⟨1, Or.inl rfl, ?_⟩; rw [one_smul]; exact (min_eq_left hle) ▸ hu0_near
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [show u₀ - (-1 : ℝ) • q = u₀ + q by module]; exact (min_eq_right hle) ▸ hu0_near
  obtain ⟨s, hs1, hu0_dist⟩ := hu0_ex
  have hs_abs : |s| = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  let rErr : EuclideanSpace ℝ (Fin (n₁ + n₂)) := u₀ - s • q
  have hr_abs : ∀ idx : Fin (n₁ + n₂),
      |rErr.ofLp idx| ≤ 1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)) := fun idx ↦ by
    have h1 := PiLp.norm_apply_le rErr idx
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hu0_dist
  have hr_le : ∀ idx : Fin (n₁ + n₂), |rErr.ofLp idx| ≤ 1 / (40 * √(n₂ : ℝ)) := fun idx ↦
    (hr_abs idx).trans <| one_div_le_one_div_of_le (by positivity) (by
      have hn_ge : (1 : ℝ) ≤ (n₁ : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg n₁]
      have hnb_ge : (1 : ℝ) ≤ ((n₁ : ℝ) + 1) * (B + 1) := by
        nlinarith [show (1 : ℝ) ≤ B + 1 by linarith]
      calc 40 * √(n₂ : ℝ) = 40 * 1 * √(n₂ : ℝ) := by ring
        _ ≤ 40 * (((n₁ : ℝ) + 1) * (B + 1)) * √(n₂ : ℝ) := by gcongr
        _ = 40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) := by ring)
  let d : ℝ := (s * M * √(n₂ : ℝ)) / v₁.ofLp 1
  refine ⟨d, ?_⟩
  have hd_abs : |d| ≤ (10 / 9 : ℝ) * √(n₂ : ℝ) * M := by
    dsimp [d]
    rw [abs_div, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hM_pos, abs_of_pos hsqn₂_pos]
    calc M * √(n₂ : ℝ) / |v₁.ofLp 1| ≤ M * √(n₂ : ℝ) / (9 / 10) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hv1_pos
      _ = (10 / 9 : ℝ) * √(n₂ : ℝ) * M := by ring
  have hnorm_v1_l1 : |v₁.ofLp 0| + |v₁.ofLp 1| + |v₁.ofLp 2| ≤ 2 := by
    have hv1_le_11 : |v₁.ofLp 1| ≤ 11 / 10 := by
      have hsub : |v₁.ofLp 1 - 1| ≤ 1 / 10 ∨ |v₁.ofLp 1 + 1| ≤ 1 / 10 := by
        rcases le_total ‖v₁ - EuclideanSpace.single 1 (1 : ℝ)‖
          ‖v₁ + EuclideanSpace.single 1 (1 : ℝ)‖ with hle | hle
        · left; rw [min_eq_left hle] at hv1_near
          simpa [Real.norm_eq_abs, PiLp.sub_apply, PiLp.single_apply] using
            (PiLp.norm_apply_le (v₁ - EuclideanSpace.single 1 (1 : ℝ)) 1).trans hv1_near
        · right; rw [min_eq_right hle] at hv1_near
          simpa [Real.norm_eq_abs, PiLp.add_apply, PiLp.single_apply] using
            (PiLp.norm_apply_le (v₁ + EuclideanSpace.single 1 (1 : ℝ)) 1).trans hv1_near
      rcases hsub with h | h
      · have ht := abs_sub_abs_le_abs_sub (v₁.ofLp 1) 1; rw [abs_one] at ht; linarith
      · have ht := abs_sub_abs_le_abs_sub (v₁.ofLp 1) (-1)
        rw [abs_neg, abs_one, sub_neg_eq_add] at ht; linarith
    linarith
  have hclean_row : ∀ i : Fin n₁,
      ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j| ≤
        3 * B + M / (9 * ((n₁ : ℝ) + 1) * (B + 1)) := fun i ↦ by
    have hu0_i : u₀.ofLp (Fin.castAdd n₂ i) = rErr.ofLp (Fin.castAdd n₂ i) := by
      dsimp [rErr, q]; simp [Fin.addCases_left]
    have hterm : ∀ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j| ≤
        B + |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * |v₁.ofLp j| := fun j ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      have hZ_eq : Z (Fin.castAdd n₂ i) j = (X i).ofLp j := by
        simp [Z, contaminatedDataMatrix_apply, Fin.addCases_left]
      rw [hZ_eq, hu0_i]
      have hX_j : |(X i).ofLp j| ≤ B := by
        have h1 := PiLp.norm_apply_le (X i) j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (hX i)
      have htri := abs_sub ((X i).ofLp j) (d * (rErr.ofLp (Fin.castAdd n₂ i) * v₁.ofLp j))
      rw [abs_mul, abs_mul] at htri; linarith
    have hsum_le : ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j| ≤
        3 * B + |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * 2 :=
      calc ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j|
          ≤ ∑ j : Fin 3, (B + |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * |v₁.ofLp j|) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 3 * B + |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * (∑ j : Fin 3, |v₁.ofLp j|) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
        _ ≤ 3 * B + |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * 2 := by
            gcongr; rw [Fin.sum_univ_three]; exact hnorm_v1_l1
    have hdr : |d| * |rErr.ofLp (Fin.castAdd n₂ i)| * 2 ≤
        ((10 / 9 : ℝ) * √(n₂ : ℝ) * M) *
          (1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ))) * 2 := by
      gcongr; exact hr_abs _
    have hnum : ((10 / 9 : ℝ) * √(n₂ : ℝ) * M) *
          (1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ))) * 2 ≤
        M / (9 * ((n₁ : ℝ) + 1) * (B + 1)) := by
      have hpos_den : 0 < 9 * ((n₁ : ℝ) + 1) * (B + 1) := by positivity
      calc ((10 / 9 : ℝ) * √(n₂ : ℝ) * M) *
              (1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ))) * 2
          = (1 / 2 : ℝ) * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) := by
              field_simp [hsqn₂_pos.ne']; ring
        _ ≤ 1 * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) := by gcongr; norm_num
        _ = M / (9 * ((n₁ : ℝ) + 1) * (B + 1)) := one_mul _
    linarith
  have hout_row : ∀ r : Fin n₂,
      ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) j| ≤ 3 / 2 * M := fun r ↦ by
    have hu0_r : u₀.ofLp (Fin.natAdd n₁ r) = s / √(n₂ : ℝ) + rErr.ofLp (Fin.natAdd n₁ r) := by
      dsimp [rErr, q]; simp [Fin.addCases_right]; ring
    have hdu0_bound : |d * u₀.ofLp (Fin.natAdd n₁ r)| ≤ 3 / 2 * M := by
      have hu_abs : |u₀.ofLp (Fin.natAdd n₁ r)| ≤ 1 / √(n₂ : ℝ) + 1 / (40 * √(n₂ : ℝ)) := by
        rw [hu0_r]
        calc |s / √(n₂ : ℝ) + rErr.ofLp (Fin.natAdd n₁ r)|
            ≤ |s / √(n₂ : ℝ)| + |rErr.ofLp (Fin.natAdd n₁ r)| := abs_add_le _ _
          _ = 1 / √(n₂ : ℝ) + |rErr.ofLp (Fin.natAdd n₁ r)| := by
              rw [abs_div, hs_abs, abs_of_pos hsqn₂_pos]
          _ ≤ 1 / √(n₂ : ℝ) + 1 / (40 * √(n₂ : ℝ)) := add_le_add le_rfl (hr_le _)
      rw [abs_mul]
      calc |d| * |u₀.ofLp (Fin.natAdd n₁ r)|
          ≤ ((10 / 9 : ℝ) * √(n₂ : ℝ) * M) * (1 / √(n₂ : ℝ) + 1 / (40 * √(n₂ : ℝ))) :=
            mul_le_mul hd_abs hu_abs (abs_nonneg _) (by positivity)
        _ = (41 / 36 : ℝ) * M := by field_simp [hsqn₂_pos.ne']; ring
        _ ≤ 3 / 2 * M := by nlinarith [hM_pos]
    have h0 : |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) 0| ≤ (3 / 20 : ℝ) * M := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      rw [show Z (Fin.natAdd n₁ r) 0 = 0 by simp [Z, contaminatedDataMatrix_apply,
        Fin.addCases_right, Y], zero_sub, abs_neg, ← mul_assoc, abs_mul]
      calc |d * u₀.ofLp (Fin.natAdd n₁ r)| * |v₁.ofLp 0|
          ≤ (3 / 2 * M) * (1 / 10) := mul_le_mul hdu0_bound hv1_0 (abs_nonneg _) (by positivity)
        _ = (3 / 20 : ℝ) * M := by ring
    have h1 : |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) 1| ≤ (1 / 10 : ℝ) * M := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      rw [show Z (Fin.natAdd n₁ r) 1 = M by simp [Z, contaminatedDataMatrix_apply,
        Fin.addCases_right, Y]]
      have hval : M - d * (u₀.ofLp (Fin.natAdd n₁ r) * v₁.ofLp 1) =
          -(s * M * √(n₂ : ℝ) * rErr.ofLp (Fin.natAdd n₁ r)) := by
        rw [hu0_r]; dsimp [d]; field_simp [hv1_ne0]
        have hs1_eq : s * s = 1 := by rw [← sq]; exact sq_eq_one_iff.2 hs1
        nlinarith [hs1_eq]
      rw [hval, abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hM_pos,
        abs_of_pos hsqn₂_pos]
      calc M * √(n₂ : ℝ) * |rErr.ofLp (Fin.natAdd n₁ r)|
          ≤ M * √(n₂ : ℝ) * (1 / (40 * √(n₂ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hr_le _) (by positivity)
        _ = (1 / 40 : ℝ) * M := by field_simp [hsqn₂_pos.ne']
        _ ≤ (1 / 10 : ℝ) * M := by linarith
    have h2 : |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) 2| ≤ (23 / 20 : ℝ) * M := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
      rw [show Z (Fin.natAdd n₁ r) 2 = M by simp [Z, contaminatedDataMatrix_apply,
        Fin.addCases_right, Y]]
      calc |M - d * (u₀.ofLp (Fin.natAdd n₁ r) * v₁.ofLp 2)|
          ≤ |M| + |d * u₀.ofLp (Fin.natAdd n₁ r)| * |v₁.ofLp 2| := by
            rw [← mul_assoc, ← abs_mul (d * u₀.ofLp (Fin.natAdd n₁ r)) (v₁.ofLp 2)]
            exact abs_sub _ _
        _ ≤ M + (3 / 2 * M) * (1 / 10) := by rw [abs_of_pos hM_pos]; gcongr
        _ = (23 / 20 : ℝ) * M := by ring
    rw [Fin.sum_univ_three]; linarith
  rw [entrywiseL1Norm_def, Fin.sum_univ_add]
  have hclean_sum : ∑ i : Fin n₁, ∑ j : Fin 3,
      |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j| < 1 / 2 * M := by
    have hle : ∑ i : Fin n₁, ∑ j : Fin 3,
        |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j| ≤
        3 * (n₁ : ℝ) * B + (n₁ : ℝ) * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) :=
      calc ∑ i : Fin n₁, ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.castAdd n₂ i) j|
          ≤ ∑ _i : Fin n₁, (3 * B + M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) :=
            Finset.sum_le_sum fun i _ ↦ hclean_row i
        _ = 3 * (n₁ : ℝ) * B + (n₁ : ℝ) * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have h1 : 3 * (n₁ : ℝ) * B < 1 / 3 * M := by
      have : 3 * (n₁ : ℝ) * B ≤ 3 * (n₁ : ℝ) * (B + 1) := by
        nlinarith [show (0 : ℝ) ≤ n₁ from Nat.cast_nonneg _]
      linarith [hM_big]
    have h2 : (n₁ : ℝ) * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1))) ≤ 1 / 9 * M := by
      have hpos_n : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
      have hpos_B : (1 : ℝ) ≤ B + 1 := by linarith
      have hdiv : (n₁ : ℝ) / ((n₁ : ℝ) + 1) ≤ 1 := (div_le_one hpos_n).2 (by linarith)
      calc (n₁ : ℝ) * (M / (9 * ((n₁ : ℝ) + 1) * (B + 1)))
          = ((n₁ : ℝ) / ((n₁ : ℝ) + 1)) * ((1 / (B + 1)) * (1 / 9 * M)) := by field_simp
        _ ≤ 1 * (1 * (1 / 9 * M)) := by gcongr; exact (div_le_one (by linarith)).2 hpos_B
        _ = 1 / 9 * M := by ring
    linarith
  have hout_sum : ∑ r : Fin n₂, ∑ j : Fin 3,
      |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) j| ≤ 3 / 2 * (n₂ : ℝ) * M :=
    calc ∑ r : Fin n₂, ∑ j : Fin 3, |(Z - d • rankOneMatrix u₀ v₁) (Fin.natAdd n₁ r) j|
        ≤ ∑ _r : Fin n₂, (3 / 2 * M) := Finset.sum_le_sum fun r _ ↦ hout_row r
      _ = 3 / 2 * (n₂ : ℝ) * M := by simp; ring
  have hn₂_gap : 3 / 2 * (n₂ : ℝ) * M + 1 / 2 * M ≤ (2 * (n₂ : ℝ) - 1) * M := by
    have : 3 / 2 * (n₂ : ℝ) + 1 / 2 ≤ 2 * (n₂ : ℝ) - 1 := by linarith [hn₂_r_ge3]
    nlinarith [hM_pos]
  linarith

private lemma colNormalize_outlier_leftSingularVec_near {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 1 ≤ n₂)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin 3)) (hX : ∀ i : Fin n₁, ‖X i‖ ≤ B) :
    let Y : Fin n₂ → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
    let Z := contaminatedDataMatrix X Y
    let q : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
      WithLp.toLp 2 (Fin.addCases (fun _ : Fin n₁ ↦ (0 : ℝ)) (fun _ : Fin n₂ ↦ 1 / √(n₂ : ℝ)))
    min ‖leftSingularVec (colNormalize Z) ⟨0, by omega⟩ - q‖
        ‖leftSingularVec (colNormalize Z) ⟨0, by omega⟩ + q‖ ≤
      2 * √2 * (8 * (√(n₁ : ℝ) * B + 1) / M) := by
  intro Y Z q
  let A := colNormalize Z
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hn₂_r_ge1 : (1 : ℝ) ≤ n₂ := Nat.one_le_cast.2 hn₂
  have hn₂_pos : (0 : ℝ) < n₂ := by positivity
  have hsqn₂_pos : 0 < √(n₂ : ℝ) := Real.sqrt_pos.2 hn₂_pos
  have hsqn₂_ge1 : (1 : ℝ) ≤ √(n₂ : ℝ) := Real.one_le_sqrt.2 hn₂_r_ge1
  have hq_norm : ‖q‖ = 1 := by
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      have h1 : ∑ i : Fin n₁, ‖q.ofLp (Fin.castAdd n₂ i)‖ ^ 2 = 0 := by simp [q, Fin.addCases_left]
      have h2 : ∑ r : Fin n₂, ‖q.ofLp (Fin.natAdd n₁ r)‖ ^ 2 = 1 := by
        simp only [q, Fin.addCases_right, Real.norm_eq_abs, sq_abs, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt hn₂_pos.le]
        exact mul_one_div_cancel hn₂_pos.ne'
      linarith
    nlinarith [norm_nonneg q]
  let c₀ : EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (fun idx ↦ A idx 0)
  let c₁ : EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (fun idx ↦ A idx 1)
  let c₂ : EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (fun idx ↦ A idx 2)
  have hc₀_norm : ‖c₀‖ ≤ 1 := norm_colNormalize_col_le_one Z 0
  have hc₀_out : ∀ r : Fin n₂, c₀.ofLp (Fin.natAdd n₁ r) = 0 := fun r ↦ by
    have hZ0 : Z (Fin.natAdd n₁ r) 0 = 0 := by simp [Z, contaminatedDataMatrix_apply,
      Fin.addCases_right, Y]
    simp [c₀, A, colNormalize_apply, normalizeVec_def, hZ0]
  have hc₀_orth : ⟪c₀, q⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    have h1 : ∑ i : Fin n₁, ⟪c₀.ofLp (Fin.castAdd n₂ i), q.ofLp (Fin.castAdd n₂ i)⟫_ℝ = 0 := by
      simp [q, Fin.addCases_left]
    have h2 : ∑ r : Fin n₂, ⟪c₀.ofLp (Fin.natAdd n₁ r), q.ofLp (Fin.natAdd n₁ r)⟫_ℝ = 0 := by
      simp [hc₀_out]
    linarith
  have hcol_close : ∀ {j : Fin 3}, j ∈ ({1, 2} : Finset (Fin 3)) →
      ‖WithLp.toLp 2 (fun idx ↦ A idx j) - q‖ ≤
        2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := fun {j} hj ↦ by
    let zcol : EuclideanSpace ℝ (Fin (n₁ + n₂)) := WithLp.toLp 2 (fun idx ↦ Z idx j)
    have hjne : j ≠ 0 := by
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · decide
      · rw [Finset.mem_singleton.1 hj2]; decide
    have hZ_out : ∀ r : Fin n₂, Z (Fin.natAdd n₁ r) j = M := fun r ↦ by
      simp [Z, contaminatedDataMatrix_apply, Fin.addCases_right, Y, hjne]
    have hz_ge : √(n₂ : ℝ) * M ≤ ‖zcol‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      rw [mul_pow, Real.sq_sqrt hn₂_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      have h1 : 0 ≤ ∑ i : Fin n₁, ‖zcol.ofLp (Fin.castAdd n₂ i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : ∑ r : Fin n₂, ‖zcol.ofLp (Fin.natAdd n₁ r)‖ ^ 2 = (n₂ : ℝ) * M ^ 2 := by
        simp only [zcol, hZ_out, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      linarith
    have hdiff_le : ‖zcol - (√(n₂ : ℝ) * M) • q‖ ≤ √(n₁ : ℝ) * B := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      have hout0 : ∑ r : Fin n₂, ‖(zcol - (√(n₂ : ℝ) * M) • q).ofLp (Fin.natAdd n₁ r)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hval : (zcol - (√(n₂ : ℝ) * M) • q).ofLp (Fin.natAdd n₁ r) = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zcol, q,
            Fin.addCases_right, hZ_out r]
          field_simp [hsqn₂_pos.ne']; ring
        rw [hval, norm_zero, zero_pow two_ne_zero]
      have hclean_le : ∑ i : Fin n₁, ‖(zcol - (√(n₂ : ℝ) * M) • q).ofLp (Fin.castAdd n₂ i)‖ ^ 2 ≤
          (n₁ : ℝ) * B ^ 2 :=
        calc ∑ i : Fin n₁, ‖(zcol - (√(n₂ : ℝ) * M) • q).ofLp (Fin.castAdd n₂ i)‖ ^ 2
            ≤ ∑ _i : Fin n₁, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hval : (zcol - (√(n₂ : ℝ) * M) • q).ofLp (Fin.castAdd n₂ i) =
                  Z (Fin.castAdd n₂ i) j := by
                simp [zcol, q, Fin.addCases_left]
              have hZ_c : |Z (Fin.castAdd n₂ i) j| ≤ B := by
                simpa [Z, contaminatedDataMatrix_apply, Fin.addCases_left, Real.norm_eq_abs] using
                  (PiLp.norm_apply_le (X i) j).trans (hX i)
              rw [hval, Real.norm_eq_abs, ← sq_abs, abs_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hZ_c 2
          _ = (n₁ : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
      linarith
    have hz_pos : 0 < ‖zcol‖ := lt_of_lt_of_le (by positivity) hz_ge
    have hnorm_eq : WithLp.toLp 2 (fun idx ↦ A idx j) = (‖zcol‖⁻¹ : ℝ) • zcol := by
      ext idx
      simp only [A, colNormalize_apply, normalizeVec_def, PiLp.smul_apply, smul_eq_mul]; rfl
    rw [hnorm_eq]
    have hnorm1 : ‖(‖zcol‖⁻¹ : ℝ) • zcol‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    let w : EuclideanSpace ℝ (Fin (n₁ + n₂)) := ((√(n₂ : ℝ) * M)⁻¹ : ℝ) • zcol
    have h1 : ‖(‖zcol‖⁻¹ : ℝ) • zcol - w‖ = |1 - ‖w‖| := by
      have hw_norm : ‖w‖ = (√(n₂ : ℝ) * M)⁻¹ * ‖zcol‖ := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hw_eq : w = (‖w‖ : ℝ) • ((‖zcol‖⁻¹ : ℝ) • zcol) := by
        rw [hw_norm, smul_smul, mul_assoc, mul_inv_cancel₀ hz_pos.ne', mul_one]
      calc ‖(‖zcol‖⁻¹ : ℝ) • zcol - w‖
          = ‖(1 : ℝ) • ((‖zcol‖⁻¹ : ℝ) • zcol) - (‖w‖ : ℝ) • ((‖zcol‖⁻¹ : ℝ) • zcol)‖ := by
            rw [one_smul]; conv_lhs => rw [hw_eq]
        _ = ‖(1 - ‖w‖) • ((‖zcol‖⁻¹ : ℝ) • zcol)‖ := by rw [← sub_smul]
        _ = |1 - ‖w‖| * ‖(‖zcol‖⁻¹ : ℝ) • zcol‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |1 - ‖w‖| := by rw [hnorm1, mul_one]
    have h2 : |1 - ‖w‖| ≤ ‖q - w‖ := by rw [← hq_norm]; exact abs_norm_sub_norm_le q w
    have h3 : ‖w - q‖ ≤ √(n₁ : ℝ) * B / (√(n₂ : ℝ) * M) := by
      have heq : w - q = ((√(n₂ : ℝ) * M)⁻¹ : ℝ) • (zcol - (√(n₂ : ℝ) * M) • q) := by
        dsimp [w]; rw [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hdiff_le (by positivity)
    calc ‖(‖zcol‖⁻¹ : ℝ) • zcol - q‖
        ≤ ‖(‖zcol‖⁻¹ : ℝ) • zcol - w‖ + ‖w - q‖ := norm_sub_le_norm_sub_add_norm_sub _ w _
      _ ≤ ‖w - q‖ + ‖w - q‖ := by rw [h1]; exact add_le_add (h2.trans (by rw [norm_sub_rev])) le_rfl
      _ = 2 * ‖w - q‖ := by ring
      _ ≤ 2 * (√(n₁ : ℝ) * B / (√(n₂ : ℝ) * M)) := by linarith
      _ = 2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := by ring
  have hc₁_close : ‖c₁ - q‖ ≤ 2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := hcol_close (j := 1) (by simp)
  have hc₂_close : ‖c₂ - q‖ ≤ 2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := hcol_close (j := 2) (by simp)
  have hc₁_norm : ‖c₁‖ ≤ 1 := norm_colNormalize_col_le_one Z 1
  have hc₂_norm : ‖c₂‖ ≤ 1 := norm_colNormalize_col_le_one Z 2
  let M₀ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
    rankOneMatrix c₀ c₀ + (2 : ℝ) • rankOneMatrix q q
  obtain ⟨b, d, hL₀, hd_anti, hb0, _, hgap, hb_eig⟩ :=
    outlier_rankOne_symm_basis (by omega : 2 ≤ n₁ + n₂) c₀ q hq_norm hc₀_norm hc₀_orth
  have hpert := min_norm_sub_add_leftSingularVec_zero_le hL₀ b hd_anti hb_eig
    (by omega : 1 ≤ n₁ + n₂) (lt_of_lt_of_le zero_lt_one hgap) A
  rw [hb0] at hpert
  have hdiff_eq : A * Aᵀ - M₀ =
      (rankOneMatrix c₁ c₁ - rankOneMatrix q q) + (rankOneMatrix c₂ c₂ - rankOneMatrix q q) := by
    have hAA_eq : A * Aᵀ = rankOneMatrix c₀ c₀ + rankOneMatrix c₁ c₁ + rankOneMatrix c₂ c₂ := by
      ext a b'; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
        rankOneMatrix_apply, Fin.sum_univ_three, c₀, c₁, c₂]
    rw [hAA_eq]; dsimp [M₀]; ext a b'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      rankOneMatrix_apply]; ring
  have hrank_diff_norm : ∀ c : EuclideanSpace ℝ (Fin (n₁ + n₂)), ‖c‖ ≤ 1 →
      ‖(rankOneMatrix c c - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap‖ ≤
        2 * ‖c - q‖ := fun c hc ↦ by
    change Matrix.spectralNorm (rankOneMatrix c c - rankOneMatrix q q) ≤ _
    rw [Matrix.spectralNorm_le_iff (by positivity)]; intro x
    have happly : (rankOneMatrix c c - rankOneMatrix q q).toEuclideanLin x =
        ⟪c, x⟫_ℝ • (c - q) + ⟪c - q, x⟫_ℝ • q := by
      ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, rankOneMatrix_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ j, x.ofLp j * c.ofLp j = ∑ j, c.ofLp j * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have h2 : ∑ j, x.ofLp j * q.ofLp j = ∑ j, q.ofLp j * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [h1, h2]; ring
    rw [happly]
    calc ‖⟪c, x⟫_ℝ • (c - q) + ⟪c - q, x⟫_ℝ • q‖
        ≤ ‖⟪c, x⟫_ℝ • (c - q)‖ + ‖⟪c - q, x⟫_ℝ • q‖ := norm_add_le _ _
      _ = |⟪c, x⟫_ℝ| * ‖c - q‖ + |⟪c - q, x⟫_ℝ| * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖c‖ * ‖x‖) * ‖c - q‖ + (‖c - q‖ * ‖x‖) * 1 := by
          rw [hq_norm]
          exact add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
      _ ≤ (1 * ‖x‖) * ‖c - q‖ + (‖c - q‖ * ‖x‖) := by
          rw [mul_one]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (norm_nonneg x)) (norm_nonneg _)) le_rfl
      _ = (2 * ‖c - q‖) * ‖x‖ := by ring
  have hspec_le : ‖(A * Aᵀ - M₀).toEuclideanLin.toContinuousLinearMap‖ ≤
      8 * (√(n₁ : ℝ) * B + 1) / M := by
    rw [hdiff_eq]
    have hadd_eq : ((rankOneMatrix c₁ c₁ - rankOneMatrix q q) +
          (rankOneMatrix c₂ c₂ - rankOneMatrix q q)).toEuclideanLin.toContinuousLinearMap =
        (rankOneMatrix c₁ c₁ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap +
          (rankOneMatrix c₂ c₂ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap := by
      ext1; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hc1_bd : ‖(rankOneMatrix c₁ c₁ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap‖ ≤
        4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) :=
      (hrank_diff_norm c₁ hc₁_norm).trans (by
        calc 2 * ‖c₁ - q‖ ≤ 2 * (2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M)) := by gcongr
          _ = 4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := by ring)
    have hc2_bd : ‖(rankOneMatrix c₂ c₂ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap‖ ≤
        4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) :=
      (hrank_diff_norm c₂ hc₂_norm).trans (by
        calc 2 * ‖c₂ - q‖ ≤ 2 * (2 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M)) := by gcongr
          _ = 4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := by ring)
    have hnum_le : 8 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) ≤ 8 * (√(n₁ : ℝ) * B + 1) / M := by
      have h1 : 8 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) ≤ 8 * (√(n₁ : ℝ) * B) / (1 * M) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos zero_lt_one hM_pos) (by nlinarith)
      rw [one_mul] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
    calc ‖((rankOneMatrix c₁ c₁ - rankOneMatrix q q) +
            (rankOneMatrix c₂ c₂ - rankOneMatrix q q)).toEuclideanLin.toContinuousLinearMap‖
        ≤ ‖(rankOneMatrix c₁ c₁ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap‖ +
          ‖(rankOneMatrix c₂ c₂ - rankOneMatrix q q).toEuclideanLin.toContinuousLinearMap‖ := by
          rw [hadd_eq]; exact norm_add_le _ _
      _ ≤ 4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) + 4 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) :=
          add_le_add hc1_bd hc2_bd
      _ = 8 * (√(n₁ : ℝ) * B) / (√(n₂ : ℝ) * M) := by ring
      _ ≤ 8 * (√(n₁ : ℝ) * B + 1) / M := hnum_le
  calc min ‖leftSingularVec A ⟨0, by omega⟩ - q‖ ‖leftSingularVec A ⟨0, by omega⟩ + q‖
      ≤ (2 * √2 / eigengap d ⟨0, by omega⟩) *
          ‖(A * Aᵀ - M₀).toEuclideanLin.toContinuousLinearMap‖ := hpert
    _ ≤ (2 * √2) * (8 * (√(n₁ : ℝ) * B + 1) / M) :=
        mul_le_mul (div_le_self (by positivity) hgap) hspec_le (norm_nonneg _) (by positivity)
    _ = 2 * √2 * (8 * (√(n₁ : ℝ) * B + 1) / M) := rfl

private lemma exists_radius_measureReal_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n₁ p : ℕ} (hn₁ : 0 < n₁)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin p)) :
    ∃ B : ℝ, 1 ≤ B ∧ (3 / 4 : ℝ) ≤ μ.real {ω | ∀ i : Fin n₁, ‖X i ω‖ ≤ B} := by
  have : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.1 hn₁
  let S : ℕ → Set Ω := fun m ↦ {ω | ∀ i : Fin n₁, ‖X i ω‖ ≤ (m : ℝ) + 1}
  have huniv : (⋃ m : ℕ, S m) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n₁ ↦ ‖X i ω‖))
    exact ⟨m, fun i ↦ (Finset.le_sup' (f := fun j : Fin n₁ ↦ ‖X j ω‖)
      (Finset.mem_univ i)).trans (by linarith)⟩
  have htend : Filter.Tendsto (fun m ↦ μ (S m)) Filter.atTop (nhds 1) := by
    have hmono : Monotone S := fun a b hab ω hω i ↦ (hω i).trans (by gcongr)
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [huniv, measure_univ] at h
  have htend_real : Filter.Tendsto (fun m ↦ μ.real (S m)) Filter.atTop (nhds 1) :=
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (htend_real.eventually (Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 5 / 4)))
  exact ⟨(m : ℝ) + 1, by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m], (hm m le_rfl).1.le⟩

private lemma normalizedSecondMoment_eq_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {p : ℕ}
    {X₁ : Ω₁ → EuclideanSpace ℝ (Fin p)} {X₂ : Ω₂ → EuclideanSpace ℝ (Fin p)}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hlaw : μ₁.map X₁ = μ₂.map X₂) :
    normalizedSecondMoment μ₁ X₁ = normalizedSecondMoment μ₂ X₂ := by
  ext i j; simp only [normalizedSecondMoment_def, Matrix.of_apply]
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ (normalizeVec x).ofLp i * (normalizeVec x).ofLp j
  have hf_meas : Measurable f := by
    have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
      (measurable_inv.comp continuous_norm.measurable).smul measurable_id
    exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.comp hnv).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hnv)
  change ∫ ω, f (X₁ ω) ∂μ₁ = ∫ ω, f (X₂ ω) ∂μ₂
  rw [← integral_map hX₁.aemeasurable hf_meas.aestronglyMeasurable, hlaw,
    integral_map hX₂.aemeasurable hf_meas.aestronglyMeasurable]

private lemma good_sample_spsvd_rankTwo_err_ge {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 3 ≤ n₂)
    {B M u_good : ℝ} (hB : 0 ≤ B) (hM1 : 1 ≤ M) (hM_big : 9 * (n₁ : ℝ) * (B + 1) + 1 < M)
    (hM_small : 2 * √2 * (8 * (√(n₁ : ℝ) * B + 1) / M) ≤
      1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)))
    {S₀ : Matrix (Fin 3) (Fin 3) ℝ} (hS₀_norm : Matrix.spectralNorm S₀ ≤ 1)
    (hS₀_symm : S₀.IsSymm) (v : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {d0 : Fin 3 → ℝ} (hd_anti : Antitone d0)
    (hv_diag : ∀ j : Fin 3, S₀.toEuclideanLin (v j) = d0 j • v j)
    (hgap0 : 0 < eigengap d0 0) (hgap1 : 0 < eigengap d0 1)
    (hv0_e0 : v 0 = EuclideanSpace.single 0 1 ∨ v 0 = -EuclideanSpace.single 0 1)
    (hv1_e1 : v 1 = EuclideanSpace.single 1 1 ∨ v 1 = -EuclideanSpace.single 1 1)
    (hgap_bd : (2 * √2 / min (eigengap d0 0) (eigengap d0 1)) *
      (u_good + 2 * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ))) ≤ 1 / 10)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin 3))
    (hspec_clean : Matrix.spectralNorm (sampleSecondMoment X - S₀) ≤ u_good)
    (hX_bd : ∀ i : Fin n₁, ‖X i‖ ≤ B) :
    let Y : Fin n₂ → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
    let Z := contaminatedDataMatrix X Y
    let vhat := (spsvd Z 2 (by omega) (by omega)).v 0
    5 / 4 ≤ min ‖vhat - v 0‖ ‖vhat + v 0‖ := by
  intro Y Z vhat
  let δmin : ℝ := min (eigengap d0 0) (eigengap d0 1)
  have hδmin_pos : 0 < δmin := lt_min hgap0 hgap1
  have hspec : Matrix.spectralNorm
      (sampleSecondMoment (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin 3)) X Y) - S₀) ≤
      u_good + 2 * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) := by
    have h1 := sampleSecondMoment_contaminated_sub_le hn₁ X Y hS₀_norm
    have h1eps_le1 : 1 - (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by positivity
      linarith [div_nonneg (Nat.cast_nonneg n₂) this.le]
    nlinarith [Matrix.spectralNorm_nonneg (sampleSecondMoment X - S₀)]
  have hvhat_close : ∀ j : Fin 3, (j = 0 ∨ j = 1) →
      min ‖rightSingularVec (rowNormalize Z) j - v j‖
          ‖rightSingularVec (rowNormalize Z) j + v j‖ ≤ 1 / 10 := fun j hj ↦ by
    have hgj : 0 < eigengap d0 j := by rcases hj with rfl | rfl <;> assumption
    have hdet := min_norm_sub_add_rightSingularVec_of_gram_le
      (Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hS₀_symm))
      v hd_anti hv_diag j hgj (rowNormalize Z)
    have hgram : (1 / ((n₁ + n₂ : ℕ) : ℝ)) • ((rowNormalize Z)ᵀ * rowNormalize Z) =
        sampleSecondMoment (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin 3)) X Y) := rfl
    rw [hgram] at hdet
    have hgap_ge : δmin ≤ eigengap d0 j := by
      rcases hj with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    calc min ‖rightSingularVec (rowNormalize Z) j - v j‖
            ‖rightSingularVec (rowNormalize Z) j + v j‖
        ≤ (2 * √2 / eigengap d0 j) *
            ‖(sampleSecondMoment (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin 3)) X Y) -
              S₀).toEuclideanLin.toContinuousLinearMap‖ := hdet
      _ ≤ (2 * √2 / δmin) * (u_good + 2 * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ))) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hδmin_pos hgap_ge) hspec
            (norm_nonneg _) (by positivity)
      _ ≤ 1 / 10 := hgap_bd
  have hv0_e0 : min ‖rightSingularVec (rowNormalize Z) 0 - EuclideanSpace.single 0 1‖
      ‖rightSingularVec (rowNormalize Z) 0 + EuclideanSpace.single 0 1‖ ≤ 1 / 10 := by
    rcases hv0_e0 with hpos | hneg
    · simpa [hpos] using hvhat_close 0 (Or.inl rfl)
    · rw [show min ‖rightSingularVec (rowNormalize Z) 0 - EuclideanSpace.single 0 1‖
          ‖rightSingularVec (rowNormalize Z) 0 + EuclideanSpace.single 0 1‖ =
          min ‖rightSingularVec (rowNormalize Z) 0 - v 0‖
            ‖rightSingularVec (rowNormalize Z) 0 + v 0‖ by
        rw [hneg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]]
      exact hvhat_close 0 (Or.inl rfl)
  have hv1_e1 : min ‖rightSingularVec (rowNormalize Z) 1 - EuclideanSpace.single 1 1‖
      ‖rightSingularVec (rowNormalize Z) 1 + EuclideanSpace.single 1 1‖ ≤ 1 / 10 := by
    rcases hv1_e1 with hpos | hneg
    · simpa [hpos] using hvhat_close 1 (Or.inr rfl)
    · rw [show min ‖rightSingularVec (rowNormalize Z) 1 - EuclideanSpace.single 1 1‖
          ‖rightSingularVec (rowNormalize Z) 1 + EuclideanSpace.single 1 1‖ =
          min ‖rightSingularVec (rowNormalize Z) 1 - v 1‖
            ‖rightSingularVec (rowNormalize Z) 1 + v 1‖ by
        rw [hneg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]]
      exact hvhat_close 1 (Or.inr rfl)
  have hu0_near :
      let q : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
        WithLp.toLp 2 (Fin.addCases (fun _ : Fin n₁ ↦ (0 : ℝ)) (fun _ : Fin n₂ ↦ 1 / √(n₂ : ℝ)))
      min ‖leftSingularVec (colNormalize Z) ⟨0, by omega⟩ - q‖
          ‖leftSingularVec (colNormalize Z) ⟨0, by omega⟩ + q‖ ≤
        1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)) :=
    (colNormalize_outlier_leftSingularVec_near hn₁ (by omega) hB hM1 X hX_bd).trans hM_small
  obtain ⟨dBest, hdBest⟩ := outlier_good_v1_l1_lt hn₁ hn₂ hB hM_big X hX_bd
    (leftSingularVec (colNormalize Z) ⟨0, by omega⟩) (rightSingularVec (rowNormalize Z) 1)
    hv1_e1 hu0_near
  have hbad0 : ∀ (d : ℝ) (i : Fin 2),
      (2 * (n₂ : ℝ) - 1) * M ≤ entrywiseL1Norm (Z - d • rankOneMatrix
        (leftSingularVec (colNormalize Z) ⟨i.1, by omega⟩)
        (rightSingularVec (rowNormalize Z) ⟨0, by omega⟩)) := fun d i ↦
    (by linarith [show 0 ≤ M by linarith] : (2 * (n₂ : ℝ) - 1) * M ≤ 2 * (n₂ : ℝ) * M).trans
      (outlier_bad_v0_l1_ge X (by linarith) (rightSingularVec (rowNormalize Z) 0) hv0_e0 d
        (leftSingularVec (colNormalize Z) ⟨i.1, by omega⟩))
  have hvhat_eq : vhat = rightSingularVec (rowNormalize Z) ⟨1, by omega⟩ :=
    spsvd_step0_colIdx_eq_one_of_gap (by omega) (by decide) Z ⟨dBest, 0, hdBest⟩ hbad0
  rw [hvhat_eq]
  exact min_norm_sub_add_e1_ge_of_e0_near (norm_rightSingularVec (rowNormalize Z) 1)
    (by rw [inner_rightSingularVec]; simp) (v.orthonormal.1 0) (hvhat_close 0 (Or.inl rfl))

private lemma sampleSecondMoment3_meas {n₁ : ℕ} :
    Measurable (sampleSecondMoment : (Fin n₁ → EuclideanSpace ℝ (Fin 3)) →
      Matrix (Fin 3) (Fin 3) ℝ) := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  change Measurable (fun (X : Fin n₁ → EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) ↦
    sampleSecondMoment X j k)
  rw [measurable_pi_iff]; intro j; rw [measurable_pi_iff]; intro k
  simp only [sampleSecondMoment_eq_smul_sum_rankOne, Matrix.smul_apply, Matrix.sum_apply,
    rankOneMatrix_apply, smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp
    (hnv.comp (measurable_pi_apply i))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable.comp
      (hnv.comp (measurable_pi_apply i)))

private def gaussian3S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![9, 4, 1]

private lemma gaussian3Nu_props :
    let ν := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![9, 4, 1])
    IsProbabilityMeasure ν ∧ IsElliptical ν id gaussian3S ∧ ν {x | id x = 0} = 0 := by
  intro ν
  have hEll1 := gaussian3_isElliptical 1 Nat.zero_lt_one
  let μ₁ : Measure (Fin 1 → EuclideanSpace ℝ (Fin 3)) := Measure.pi (fun _ ↦ ν)
  have hmp1 : MeasurePreserving (fun ω : Fin 1 → EuclideanSpace ℝ (Fin 3) ↦ ω 0) μ₁ ν := by
    refine ⟨measurable_pi_apply 0, ?_⟩
    simpa [μ₁, measure_univ] using Measure.pi_map_eval (μ := fun _ : Fin 1 ↦ ν) 0
  refine ⟨inferInstance, fun t₁ t₂ hq ↦ ?_, ?_⟩
  · change MeasureTheory.charFun (ν.map id) t₁ = MeasureTheory.charFun (ν.map id) t₂
    rw [Measure.map_id, ← hmp1.map_eq]; exact hEll1.2.2.2.2.1 t₁ t₂ hq
  · exact (show {x : EuclideanSpace ℝ (Fin 3) | id x = 0} = {0} from rfl) ▸
      (hmp1.measure_preimage
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).nullMeasurableSet).symm.trans
        hEll1.2.2.2.2.2

private lemma rankTwo_tail_event_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n₁ : ℕ} (hn₁ : 0 < n₁) (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin 3))
    (hX_ind : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    {S₀_unit : Matrix (Fin 3) (Fin 3) ℝ} (hS₀_eq : normalizedSecondMoment μ (X ⟨0, hn₁⟩) = S₀_unit)
    {u_good B : ℝ} (hu_good_pos : 0 < u_good) (hE2_ge : (3 / 4 : ℝ) ≤ μ.real {ω | ∀ i, ‖X i ω‖ ≤ B})
    (hn₁_tail : Real.log 48 / (u_good ^ 2 / (8 + 4 * u_good / 3)) ≤ n₁) :
    let W : Ω → ℝ := fun ω ↦
      ‖(sampleSecondMoment (fun i ↦ X i ω) - S₀_unit).toEuclideanLin.toContinuousLinearMap‖
    let E : Set Ω := {ω | W ω ≤ u_good} ∩ {ω | ∀ i : Fin n₁, ‖X i ω‖ ≤ B}
    MeasurableSet E ∧ (1 / 2 : ℝ) ≤ μ.real E := by
  intro W E
  let E₁ : Set Ω := {ω | W ω ≤ u_good}
  let E₂ : Set Ω := {ω | ∀ i : Fin n₁, ‖X i ω‖ ≤ B}
  have hW_meas : Measurable W := by
    have h2 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        ‖(M - S₀_unit).toEuclideanLin.toContinuousLinearMap‖) := by
      have heq : (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          ‖(M - S₀_unit).toEuclideanLin.toContinuousLinearMap‖) =
          fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖M - S₀_unit‖ :=
        funext fun M ↦ (Matrix.spectralNorm_eq_l2OpNorm (M - S₀_unit)).symm
      rw [heq]; exact (continuous_id.sub continuous_const).norm
    exact h2.measurable.comp (sampleSecondMoment3_meas.comp (measurable_pi_iff.2 hX_meas))
  have hE1_meas : MeasurableSet E₁ := hW_meas measurableSet_Iic
  have hE2_meas : MeasurableSet E₂ := by
    rw [show E₂ = ⋂ i : Fin n₁, {ω | ‖X i ω‖ ≤ B} by ext ω; simp [E₂]]
    exact MeasurableSet.iInter fun i ↦
      (continuous_norm.measurable.comp (hX_meas i)) measurableSet_Iic
  have hE1_ge : (3 / 4 : ℝ) ≤ μ.real E₁ := by
    let c_tail : ℝ := u_good ^ 2 / (8 + 4 * u_good / 3)
    have hc_tail_pos : 0 < c_tail := by positivity
    have htail := sampleSecondMoment_tail_le μ hn₁ (by decide) X hX_ind hX_meas hX_id hu_good_pos
    rw [hS₀_eq] at htail
    have htail_le : μ.real {ω | u_good ≤ W ω} ≤ 1 / 4 := by
      rw [show -((n₁ : ℝ) * u_good ^ 2) / (8 + 4 * u_good / 3) = -c_tail * (n₁ : ℝ) by
        dsimp [c_tail]; ring] at htail
      have h_log : Real.log 48 ≤ c_tail * (n₁ : ℝ) := by
        calc Real.log 48 = c_tail * (Real.log 48 / c_tail) := by field_simp [hc_tail_pos.ne']
          _ ≤ c_tail * (n₁ : ℝ) := mul_le_mul_of_nonneg_left hn₁_tail hc_tail_pos.le
      have hexp_le : Real.exp (-c_tail * (n₁ : ℝ)) ≤ 1 / 48 := by
        rw [show -c_tail * (n₁ : ℝ) = -(c_tail * (n₁ : ℝ)) by ring, Real.exp_neg,
          show (1 / 48 : ℝ) = 48⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) (by
          calc (48 : ℝ) = Real.exp (Real.log 48) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (c_tail * (n₁ : ℝ)) := Real.exp_le_exp.2 h_log)
      calc μ.real {ω | u_good ≤ W ω}
          ≤ 4 * ((3 : ℕ) : ℝ) * Real.exp (-c_tail * (n₁ : ℝ)) := htail
        _ ≤ 12 * (1 / 48) := by
            rw [show (4 : ℝ) * ((3 : ℕ) : ℝ) = 12 by norm_num]
            exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 1 / 4 := by norm_num
    have hE1_compl : E₁ᶜ ⊆ {ω | u_good ≤ W ω} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E₁] at hω; exact hω.le
    have hcompl_le : μ.real E₁ᶜ ≤ 1 / 4 := (measureReal_mono hE1_compl).trans htail_le
    have hadd : μ.real E₁ + μ.real E₁ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hE1_meas, probReal_univ]
    linarith
  refine ⟨hE1_meas.inter hE2_meas, ?_⟩
  have hunion : μ.real (E₁ ∪ E₂) ≤ 1 := measureReal_le_one
  have hadd := measureReal_union_add_inter (μ := μ) (s := E₁) hE2_meas
  linarith

private lemma rankTwo_rhs_bound {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂_pos : 0 < n₂)
    {C C' C'' δ₀ δmin : ℝ} (hC' : 0 < C') (hC'' : 0 < C'') (hδ₀ : 0 < δ₀) (hδmin : 0 < δmin)
    (hn₂_C : 3 * C ≤ n₂)
    (hrhs : (2 * (C' + C'') * √(n₂ : ℝ) / δ₀) ^ 2 + (80 * √2 * (n₂ : ℝ) / δmin) ≤ n₁) :
    let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
    (C * (3 : ℝ) / ε ≤ ((n₁ + n₂ : ℕ) : ℝ)) ∧
      ((1 / δ₀) * (C' * ε + C'' * √((1 - ε) * ε)) < 5 / 8) ∧
      ((2 * √2 / δmin) * (min (1 / 4) (δmin / (40 * √2)) + 2 * ε) ≤ 1 / 10) := by
  intro ε
  have hε_pos : 0 < ε := by positivity
  have hn_pos : (0 : ℝ) < (n₁ + n₂ : ℕ) := by positivity
  have hn₁_pos_r : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hn₂_pos_r : (0 : ℝ) < n₂ := Nat.cast_pos.2 hn₂_pos
  have hC_cond : C * (3 : ℝ) / ε ≤ ((n₁ + n₂ : ℕ) : ℝ) := by
    dsimp [ε]
    rw [div_div_eq_mul_div, div_le_iff₀ hn₂_pos_r, mul_comm (C * 3)]
    exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
  have hε_le_sqrt : ε ≤ √ε := by
    have hε_le1 : ε ≤ 1 := by
      dsimp [ε]; rw [div_le_one hn_pos]; exact_mod_cast Nat.le_add_left n₂ n₁
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ 1 * √ε := by gcongr; rw [Real.sqrt_le_one]; exact hε_le1
      _ = √ε := one_mul _
  have hε_sqrt_le : √ε ≤ √((n₂ : ℝ) / (n₁ : ℝ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hn₂_pos_r.le hn₁_pos_r ?_)
    exact_mod_cast Nat.le_add_right n₁ n₂
  have h_n1_ge_inv : √((n₂ : ℝ) / (n₁ : ℝ)) ≤ δ₀ / (2 * (C' + C'')) := by
    have h1 : (2 * (C' + C'') * √(n₂ : ℝ) / δ₀) ^ 2 ≤ (n₁ : ℝ) := by
      have hsq : 0 ≤ 80 * √2 * (n₂ : ℝ) / δmin := by positivity
      linarith
    have h2 : 2 * (C' + C'') * √(n₂ : ℝ) / δ₀ ≤ √(n₁ : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (C' + C'') * √(n₂ : ℝ) / δ₀)]
      exact Real.sqrt_le_sqrt h1
    have h3 : √(n₂ : ℝ) * (2 * (C' + C'')) ≤ √(n₁ : ℝ) * δ₀ := by
      have hmul := mul_le_mul_of_nonneg_right h2 hδ₀.le
      rw [div_mul_cancel₀ _ hδ₀.ne'] at hmul
      linarith
    rw [Real.sqrt_div hn₂_pos_r.le, div_le_div_iff₀ (Real.sqrt_pos.2 hn₁_pos_r) (by positivity)]
    exact h3.trans_eq (mul_comm _ _)
  have hε_rhs_lt : (1 / δ₀) * (C' * ε + C'' * √((1 - ε) * ε)) < 5 / 8 := by
    have h1eps_le1 : 1 - ε ≤ 1 := by linarith
    have hsqrt_1eps : √((1 - ε) * ε) ≤ √ε := Real.sqrt_le_sqrt (by nlinarith [hε_pos.le])
    have hsum_le : C' * ε + C'' * √((1 - ε) * ε) ≤ (C' + C'') * √((n₂ : ℝ) / (n₁ : ℝ)) :=
      calc C' * ε + C'' * √((1 - ε) * ε)
          ≤ C' * √ε + C'' * √ε := by gcongr
        _ = (C' + C'') * √ε := by ring
        _ ≤ (C' + C'') * √((n₂ : ℝ) / (n₁ : ℝ)) := by gcongr
    calc (1 / δ₀) * (C' * ε + C'' * √((1 - ε) * ε))
        ≤ (1 / δ₀) * ((C' + C'') * √((n₂ : ℝ) / (n₁ : ℝ))) := by gcongr
      _ ≤ (1 / δ₀) * ((C' + C'') * (δ₀ / (2 * (C' + C'')))) := by gcongr
      _ = 1 / 2 := by
          have hCC : C' + C'' ≠ 0 := by linarith
          field_simp [hδ₀.ne', hCC]
      _ < 5 / 8 := by norm_num
  have hε_small : (2 * √2 / δmin) * (2 * ε) ≤ 1 / 20 := by
    have h1 : 80 * √2 * (n₂ : ℝ) / δmin ≤ (n₁ : ℝ) := by
      have hsq : 0 ≤ (2 * (C' + C'') * √(n₂ : ℝ) / δ₀) ^ 2 := sq_nonneg _; linarith
    have h6 : 80 * √2 * (n₂ : ℝ) / δmin ≤ ((n₁ + n₂ : ℕ) : ℝ) := by
      refine h1.trans ?_; exact_mod_cast Nat.le_add_right n₁ n₂
    dsimp [ε]
    have h7 : 2 * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ≤
        (2 * (n₂ : ℝ)) / (80 * √2 * (n₂ : ℝ) / δmin) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h6
    have h8 : (2 * √2 / δmin) * ((2 * (n₂ : ℝ)) / (80 * √2 * (n₂ : ℝ) / δmin)) = 1 / 20 := by
      have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hδmin.ne', hsqrt2_ne, hn₂_pos_r.ne']; norm_num
    exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq h8
  have hgood_gap : (2 * √2 / δmin) * (min (1 / 4) (δmin / (40 * √2)) + 2 * ε) ≤ 1 / 10 := by
    have h1 : (2 * √2 / δmin) * min (1 / 4) (δmin / (40 * √2)) ≤ 1 / 20 := by
      calc (2 * √2 / δmin) * min (1 / 4) (δmin / (40 * √2))
          ≤ (2 * √2 / δmin) * (δmin / (40 * √2)) := by gcongr; exact min_le_right _ _
        _ = 1 / 20 := by
            have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
            field_simp [hδmin.ne', hsqrt2_ne]; norm_num
    rw [mul_add]; linarith
  exact ⟨hC_cond, hε_rhs_lt, hgood_gap⟩

private lemma rankTwo_vhat_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n₁ : ℕ} (n₂ : ℕ) (hn₂ : 2 ≤ n₂) (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin 3))
    (hX_meas : ∀ i : Fin n₁, Measurable (X i)) (M : ℝ) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    let Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin 3) :=
      fun _ _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
    let vhat : Ω → EuclideanSpace ℝ (Fin 3) :=
      fun ω ↦ (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 2
        (hn₂.trans (Nat.le_add_left n₂ n₁)) (by omega)).v 0
    Integrable (fun ω ↦ min ‖vhat ω - v₀‖ ‖vhat ω + v₀‖) μ := by
  intro Y vhat
  have hY_meas : ∀ k : Fin n₂, Measurable (Y k) := fun _ ↦ measurable_const
  let Zfn : Ω → Matrix (Fin (n₁ + n₂)) (Fin 3) ℝ :=
    fun ω ↦ contaminatedDataMatrix (X · ω) (Y · ω)
  have hZ_meas : Measurable Zfn := by
    change Measurable (fun ω (i : Fin (n₁ + n₂)) (j : Fin 3) ↦ Zfn ω i j)
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
    simp only [Zfn, contaminatedDataMatrix_apply]
    refine (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp ?_
    exact Fin.addCases (motive := fun idx ↦ Measurable fun ω ↦
      Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin 3)) (X · ω) (Y · ω) idx)
      (fun i₁ ↦ by simpa [Fin.addCases_left] using hX_meas i₁)
      (fun k₂ ↦ by simpa [Fin.addCases_right] using hY_meas k₂) i
  have hvhat_meas : Measurable vhat :=
    measurable_spsvd_v hZ_meas (hn₂.trans (Nat.le_add_left n₂ n₁)) (by omega) 0
  have herr_meas : Measurable (fun ω ↦ min ‖vhat ω - v₀‖ ‖vhat ω + v₀‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).min
      (continuous_norm.comp (continuous_id.add continuous_const))).measurable.comp hvhat_meas
  refine Integrable.of_bound herr_meas.aestronglyMeasurable (1 + ‖v₀‖)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ min ‖vhat ω - v₀‖ ‖vhat ω + v₀‖ := le_min (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  exact (min_le_left _ _).trans ((norm_sub_le _ _).trans (by rw [spsvd_norm_v]))

private lemma integral_ge_five_eighths_of_set_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} {f : Ω → ℝ}
    (hE : MeasurableSet E) (hE_ge : (1 / 2 : ℝ) ≤ μ.real E) (hf_int : Integrable f μ)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_ge : ∀ ω ∈ E, (5 / 4 : ℝ) ≤ f ω) :
    (5 / 8 : ℝ) ≤ ∫ ω, f ω ∂μ := by
  have hint_set : (5 / 8 : ℝ) ≤ ∫ ω in E, f ω ∂μ := by
    calc (5 / 8 : ℝ) = (1 / 2 : ℝ) * (5 / 4) := by norm_num
      _ ≤ μ.real E * (5 / 4) := mul_le_mul_of_nonneg_right hE_ge (by norm_num)
      _ = ∫ _ in E, (5 / 4 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in E, f ω ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
            hf_int.integrableOn hE hf_ge
  exact hint_set.trans (setIntegral_le_integral hf_int (Eventually.of_forall hf_nn))

private lemma rankTwo_counterexample_tail_and_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 3 ≤ n₂)
    {C C' C'' : ℝ} (hC' : 0 < C') (hC'' : 0 < C'') (hn₂_C : 3 * C ≤ n₂)
    (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin 3))
    (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i : Fin n₁, Measurable (X i))
    (hX_id : ∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ)
    {S₀_unit : Matrix (Fin 3) (Fin 3) ℝ} (hS₀_eq : normalizedSecondMoment μ (X ⟨0, hn₁⟩) = S₀_unit)
    (hS₀_norm : Matrix.spectralNorm S₀_unit ≤ 1) (hS₀_symm : S₀_unit.IsSymm)
    (v : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {d0 : Fin 3 → ℝ} (hd_strict : StrictAnti d0)
    (hdiag0 : ∀ j : Fin 3, S₀_unit.toEuclideanLin (v j) = d0 j • v j)
    (hgap0 : 0 < eigengap d0 0) (hgap1 : 0 < eigengap d0 1)
    (hv0_e0 : v 0 = EuclideanSpace.single 0 1 ∨ v 0 = -EuclideanSpace.single 0 1)
    (hv1_e1 : v 1 = EuclideanSpace.single 1 1 ∨ v 1 = -EuclideanSpace.single 1 1)
    (hn₁_rhs : (2 * (C' + C'') * √(n₂ : ℝ) / eigengap d0 0) ^ 2 +
      (80 * √2 * (n₂ : ℝ) / min (eigengap d0 0) (eigengap d0 1)) ≤ n₁)
    (hn₁_tail : Real.log 48 /
      ((min (1 / 4) (min (eigengap d0 0) (eigengap d0 1) / (40 * √2))) ^ 2 /
        (8 + 4 * min (1 / 4) (min (eigengap d0 0) (eigengap d0 1) / (40 * √2)) / 3)) ≤ n₁) :
    ∃ (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin 3)),
      (∀ k : Fin n₂, Measurable (Y k)) ∧
      let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
      let vhat : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦
        (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 2 (by omega) (by omega)).v 0
      (C * (3 : ℝ) / ε ≤ ((n₁ + n₂ : ℕ) : ℝ)) ∧
        Integrable (fun ω ↦ min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖) μ ∧
        (1 / eigengap d0 0) * (C' * ε + C'' * √((1 - ε) * ε)) <
          ∫ ω, min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖ ∂μ := by
  let δmin : ℝ := min (eigengap d0 0) (eigengap d0 1)
  have hδmin_pos : 0 < δmin := lt_min hgap0 hgap1
  let u_good : ℝ := min (1 / 4) (δmin / (40 * √2))
  have hu_good_pos : 0 < u_good := by positivity
  obtain ⟨B, _, hE2_ge⟩ := exists_radius_measureReal_ge μ hn₁ X
  have hB_nonneg : 0 ≤ B := by linarith
  let M : ℝ := 9 * (n₁ : ℝ) * (B + 1) +
    40 * 16 * √2 * (√(n₁ : ℝ) * B + 1) * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) + 2
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ 9 * (n₁ : ℝ) * (B + 1) +
        40 * 16 * √2 * (√(n₁ : ℝ) * B + 1) * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) := by positivity
    linarith
  have hM_big : 9 * (n₁ : ℝ) * (B + 1) + 1 < M := by
    have : 0 ≤ 40 * 16 * √2 * (√(n₁ : ℝ) * B + 1) * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) := by
      positivity
    dsimp [M]; linarith
  have hM_small : 2 * √2 * (8 * (√(n₁ : ℝ) * B + 1) / M) ≤
      1 / (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
    have h1 : 2 * √2 * (8 * (√(n₁ : ℝ) * B + 1)) * (40 * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ)) =
        40 * 16 * √2 * (√(n₁ : ℝ) * B + 1) * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) := by ring
    have h2 : 40 * 16 * √2 * (√(n₁ : ℝ) * B + 1) * ((n₁ : ℝ) + 1) * (B + 1) * √(n₂ : ℝ) ≤ M := by
      dsimp [M]; linarith [show 0 ≤ 9 * (n₁ : ℝ) * (B + 1) + 2 by positivity]
    nlinarith
  let Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then 0 else M)
  obtain ⟨hC_cond, hε_rhs_lt, hgood_gap⟩ :=
    rankTwo_rhs_bound hn₁ (by omega) hC' hC'' hgap0 hδmin_pos hn₂_C hn₁_rhs
  have hE12 := rankTwo_tail_event_prob_ge μ hn₁ X hX_ind hX_meas hX_id hS₀_eq
    hu_good_pos hE2_ge hn₁_tail
  have herr_int := rankTwo_vhat_integrable μ n₂ (by omega) X hX_meas M (v 0)
  let vhat : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦
    (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 2 (by omega) (by omega)).v 0
  have hgood : ∀ ω,
      (‖(sampleSecondMoment (fun i ↦ X i ω) - S₀_unit).toEuclideanLin.toContinuousLinearMap‖ ≤
        u_good ∧ ∀ i : Fin n₁, ‖X i ω‖ ≤ B) →
      (5 / 4 : ℝ) ≤ min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖ := fun ω ⟨hω1, hω2⟩ ↦
    good_sample_spsvd_rankTwo_err_ge hn₁ hn₂ hB_nonneg hM_ge1 hM_big hM_small
      hS₀_norm hS₀_symm v hd_strict.antitone hdiag0 hgap0 hgap1 hv0_e0 hv1_e1 hgood_gap
      (X · ω) hω1 hω2
  have hint_ge : (5 / 8 : ℝ) ≤ ∫ ω, min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖ ∂μ :=
    integral_ge_five_eighths_of_set_ge μ hE12.1 hE12.2 herr_int
      (fun _ ↦ le_min (norm_nonneg _) (norm_nonneg _)) hgood
  exact ⟨Y, fun _ ↦ measurable_const, hC_cond, herr_int, lt_of_lt_of_le hε_rhs_lt hint_ge⟩

/-- **Rank-2 SpSVD counterexample to the unrestricted `Theorem 1` (`Eq. (5)`)**:
for every triple of constants `C, C', C'' > 0`, under all standing hypotheses (`0 < n₁`,
`n₂ = max 3 ⌈3C⌉`, `p = 3`, Gaussian `N(0, diag(9, 4, 1))`, `n ≥ C * p / ε`), for `R = 2`,
constant outlier rows `Y k _ = (0, M, M)` make
`(spsvd Z 2 ...).v 0 = rightSingularVec (rowNormalize Z) 1 ≈ ±e₁`, strictly exceeding the
`Theorem 1` expectation bound `(1 / δ₀) * (C' * ε + C'' * √((1 - ε) * ε))`. -/
theorem not_finite_sample_accuracy_spsvd_rankTwo :
    ∀ (C C' C'' : ℝ), 0 < C → 0 < C' → 0 < C'' →
    ∃ (Ω : Type) (instM : MeasurableSpace Ω) (μ : Measure Ω)
      (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
      (X : Fin n₁ → Ω → EuclideanSpace ℝ (Fin 3))
      (Y : Fin n₂ → Ω → EuclideanSpace ℝ (Fin 3))
      (S : Matrix (Fin 3) (Fin 3) ℝ),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i : Fin n₁, Measurable (X i)) ∧
      (∀ i : Fin n₁, IdentDistrib (X i) (X ⟨0, hn₁⟩) μ μ) ∧
      (∀ k : Fin n₂, Measurable (Y k)) ∧
      IsElliptical μ (X ⟨0, hn₁⟩) S ∧
      μ {ω | X ⟨0, hn₁⟩ ω = 0} = 0 ∧
      (∃ hS : S.PosSemidef,
        StrictAnti
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvalues
            finrank_euclideanSpace_fin) ∧
        let v := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian).eigenvectorBasis
          finrank_euclideanSpace_fin
        let S₀ := normalizedSecondMoment μ (X ⟨0, hn₁⟩)
        let δ := eigengap (fun k : Fin 3 ↦ ⟪v k, S₀.toEuclideanLin (v k)⟫_ℝ) 0
        let ε : ℝ := (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)
        let vhat : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦
          (spsvd (contaminatedDataMatrix (X · ω) (Y · ω)) 2 (by omega) (by omega)).v 0
        0 < δ ∧
          (C * (3 : ℝ) / ε ≤ ((n₁ + n₂ : ℕ) : ℝ)) ∧
          Integrable (fun ω ↦ min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖) μ ∧
          (1 / δ) * (C' * ε + C'' * √((1 - ε) * ε)) <
            ∫ ω, min ‖vhat ω - v 0‖ ‖vhat ω + v 0‖ ∂μ) := by
  intro C C' C'' hC hC' hC''
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![9, 4, 1])
  let S₀_unit : Matrix (Fin 3) (Fin 3) ℝ := normalizedSecondMoment ν id
  obtain ⟨_, hS_unit_ell, hX0_unit⟩ := gaussian3Nu_props
  obtain ⟨_, hS₀_symm, hdiag0, hd_strict, hgap_pos⟩ :=
    elliptical_normalized_second_moment ν id measurable_id hS_unit_ell hX0_unit
      gaussian3_posSemidef gaussian3_strictAnti
  let hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr gaussian3_posSemidef.isHermitian
  let v := hSymm.eigenvectorBasis finrank_euclideanSpace_fin
  let d0 : Fin 3 → ℝ := fun k ↦ ⟪v k, S₀_unit.toEuclideanLin (v k)⟫_ℝ
  have hδ₀_pos : 0 < eigengap d0 0 := hgap_pos (by decide) 0
  have hδ₁_pos : 0 < eigengap d0 1 := hgap_pos (by decide) 1
  let δmin : ℝ := min (eigengap d0 0) (eigengap d0 1)
  have hδmin_pos : 0 < δmin := lt_min hδ₀_pos hδ₁_pos
  let u_good : ℝ := min (1 / 4) (δmin / (40 * √2))
  have hu_good_pos : 0 < u_good := by positivity
  let c_tail : ℝ := u_good ^ 2 / (8 + 4 * u_good / 3)
  have hc_tail_pos : 0 < c_tail := by positivity
  let n₂ : ℕ := max 3 (Nat.ceil (3 * C))
  have hn₂_ge3 : 3 ≤ n₂ := le_max_left _ _
  have hn₂_pos : 0 < n₂ := by omega
  have hn₂_C : 3 * C ≤ n₂ := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  obtain ⟨K_rhs, hK_rhs⟩ := exists_nat_gt
    ((2 * (C' + C'') * √(n₂ : ℝ) / eigengap d0 0) ^ 2 + (80 * √2 * (n₂ : ℝ) / δmin))
  obtain ⟨K_tail, hK_tail⟩ := exists_nat_gt ((Real.log 48 / c_tail) + 1)
  let n₁ : ℕ := max 1 (max K_rhs K_tail); have hn₁ : 0 < n₁ := by positivity
  have hn₁_rhs : (2 * (C' + C'') * √(n₂ : ℝ) / eigengap d0 0) ^ 2 +
      (80 * √2 * (n₂ : ℝ) / δmin) ≤ n₁ :=
    hK_rhs.le.trans (Nat.cast_le.2 ((le_max_left K_rhs K_tail).trans (le_max_right _ _)))
  have hn₁_tail : Real.log 48 / c_tail ≤ n₁ :=
    (by linarith : Real.log 48 / c_tail ≤ K_tail).trans
      (Nat.cast_le.2 ((le_max_right K_rhs K_tail).trans (le_max_right _ _)))
  let μ : Measure (Fin n₁ → EuclideanSpace ℝ (Fin 3)) := Measure.pi (fun _ ↦ ν)
  let X : Fin n₁ → (Fin n₁ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) := fun i ω ↦ ω i
  obtain ⟨hprob_μ, hX_ind, hX_meas, hX_id, hX_ell, hX0_zero⟩ := gaussian3_isElliptical n₁ hn₁
  have hS₀_eq : normalizedSecondMoment μ (X ⟨0, hn₁⟩) = S₀_unit := by
    have hlaw : μ.map (X ⟨0, hn₁⟩) = ν.map id := by
      have h := Measure.pi_map_eval (μ := fun _ : Fin n₁ ↦ ν) ⟨0, hn₁⟩
      simp only [measure_univ, Finset.prod_const_one, one_smul] at h
      rw [Measure.map_id]; exact h
    exact normalizedSecondMoment_eq_of_map_eq (hX_meas ⟨0, hn₁⟩) measurable_id hlaw
  have hS₀_norm : Matrix.spectralNorm S₀_unit ≤ 1 :=
    spectralNorm_normalizedSecondMoment_le_one ν id measurable_id.aemeasurable
  obtain ⟨Y, hY_meas, hC_cond, herr_int, hlt⟩ := rankTwo_counterexample_tail_and_integral
    μ hn₁ hn₂_ge3 hC' hC'' hn₂_C X hX_ind hX_meas hX_id hS₀_eq hS₀_norm hS₀_symm v hd_strict
    hdiag0 hδ₀_pos hδ₁_pos (gaussian3_eigvec_mem 0) (gaussian3_eigvec_mem 1) hn₁_rhs hn₁_tail
  refine ⟨Fin n₁ → EuclideanSpace ℝ (Fin 3), inferInstance, μ, n₁, n₂, hn₁, hn₂_pos, X, Y,
    gaussian3S, hprob_μ, hX_ind, hX_meas, hX_id, hY_meas, hX_ell, hX0_zero, gaussian3_posSemidef,
    gaussian3_strictAnti, ?_, hC_cond, herr_int, ?_⟩
  · rw [hS₀_eq]; exact hδ₀_pos
  · have hLHS : (1 / eigengap (fun k : Fin 3 ↦
        ⟪v k, (normalizedSecondMoment μ (X ⟨0, hn₁⟩)).toEuclideanLin (v k)⟫_ℝ) 0) *
        (C' * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) +
          C'' * √((1 - (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)))) =
        (1 / eigengap d0 0) *
          (C' * ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) +
            C'' * √((1 - (n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
              ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)))) := by
      rw [hS₀_eq]
    exact hLHS.trans_lt hlt

end RankTwoSpSVDCounterexample

end

end Papers.arxiv_2402_09754
