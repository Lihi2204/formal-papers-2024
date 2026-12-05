module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Cover
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Net
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.HansonWright
import TauCeti.Probability.Moments.SubGaussian

/-!
# Preliminaries for Residual Error Estimation (`arXiv:2408.08494`)

This module formalizes Section 2 of Li–Lin–Woodruff (`arXiv:2408.08494`):
matrix rank-`k` Frobenius residual error, vector `k`-sparse `ℓ_p` residual error,
sphere covering bounds, Lemma 2.1 (extreme singular values of Gaussian random matrices,
Vershynin Theorem 4.6.1), and Lemma 2.2 (Weyl's singular-value inequality).

## Main definitions

* `Papers.arxiv_2408_08494.rankKResidualSq`: squared rank-`k` Frobenius residual error
  `‖A - A_k‖_F^2`.
* `Papers.arxiv_2408_08494.rankKResidual`: rank-`k` Frobenius residual error `‖A - A_k‖_F`.
* `Papers.arxiv_2408_08494.lpNormPow`, `Papers.arxiv_2408_08494.lpNorm`: vector `ℓ_p` norm
  and `p`-th power.
* `Papers.arxiv_2408_08494.IsKSparse`, `Papers.arxiv_2408_08494.IsTopKSet`,
  `Papers.arxiv_2408_08494.bestKSparse`, `Papers.arxiv_2408_08494.tailVec`: best `k`-sparse
  approximation `x_k` and residual vector `x_{-k} = x - x_k`.

## Main results

* `Papers.arxiv_2408_08494.lem_weyl`: Weyl's inequality for singular values (Lemma 2.2).
* `Papers.arxiv_2408_08494.exists_sphere_net_card_le`: volumetric `η`-net on the unit sphere
  in `ℝ^d` of size at most `(1 + 2 / η)^d`.
* `Papers.arxiv_2408_08494.lem_gaussian_singular_values`: extreme singular values of an `m × n`
  (`m ≥ n`) i.i.d. `N(0, 1)` Gaussian random matrix (Lemma 2.1 / Vershynin Theorem 4.6.1).
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

/-! ### Matrix rank-`k` Frobenius residual error -/

/-- Squared rank-`k` Frobenius residual error `‖A - A_k‖_F^2 = ∑_{i ≥ k} σ_i(A)^2`. -/
@[expose] noncomputable def rankKResidualSq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (min n d), if k ≤ (i : ℕ) then singVal A i ^ 2 else 0

/-- Rank-`k` Frobenius residual error `‖A - A_k‖_F = √(∑_{i ≥ k} σ_i(A)^2)`. -/
@[expose] noncomputable def rankKResidual {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (rankKResidualSq A k)

/-- Sum of squared tail singular values characterizing `rankKResidualSq`. -/
theorem rankKResidualSq_eq_sum {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidualSq A k = ∑ i : Fin (min n d), if k ≤ (i : ℕ) then singVal A i ^ 2 else 0 := rfl

/-- Square-root characterization of `rankKResidual`. -/
theorem rankKResidual_eq_sqrt {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidual A k = Real.sqrt (rankKResidualSq A k) := rfl

theorem rankKResidualSq_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    0 ≤ rankKResidualSq A k :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem rankKResidual_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    0 ≤ rankKResidual A k :=
  Real.sqrt_nonneg _

theorem rankKResidual_sq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidual A k ^ 2 = rankKResidualSq A k :=
  Real.sq_sqrt (rankKResidualSq_nonneg A k)

open scoped Matrix.Norms.Frobenius in
theorem rankKResidualSq_eq_frobenius_sub_truncSVD_sq {n d : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidualSq A k = ‖A - truncSVD A k‖ ^ 2 :=
  (frobenius_norm_sub_truncSVD_sq A k).symm

open scoped Matrix.Norms.Frobenius in
theorem rankKResidualSq_isLeast {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    IsLeast { t : ℝ | ∃ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k ∧ t = ‖A - B‖ ^ 2 }
      (rankKResidualSq A k) :=
  eckart_young_frobenius A k

open scoped Matrix.Norms.Frobenius in
theorem rankKResidual_isLeast {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    IsLeast { t : ℝ | ∃ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k ∧ t = ‖A - B‖ }
      (rankKResidual A k) :=
  eckart_young_frobenius_norm A k

theorem rankKResidualSq_transpose {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidualSq Aᵀ k = rankKResidualSq A k := by
  unfold rankKResidualSq
  refine Finset.sum_equiv (finCongr (Nat.min_comm d n)) (fun _ ↦ by simp) fun i _ ↦ ?_
  have hval : ((finCongr (Nat.min_comm d n) i : Fin (min n d)) : ℕ) = (i : ℕ) := rfl
  rw [hval]
  split_ifs
  · have hs := singVal_transpose A i
    have hidx : Fin.cast (Nat.min_comm d n) i = finCongr (Nat.min_comm d n) i := Fin.ext rfl
    rw [hidx] at hs
    rw [hs]
  · rfl

theorem rankKResidual_transpose {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    rankKResidual Aᵀ k = rankKResidual A k := by
  rw [rankKResidual, rankKResidual, rankKResidualSq_transpose]

theorem rankKResidual_eq_minSingVal_of_le {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (A : Matrix (Fin m) (Fin k) ℝ) :
    rankKResidual A (k - 1) = singVal A ⟨k - 1, by omega⟩ := by
  have hmin : min m k = k := Nat.min_eq_right hkm
  have hsq : rankKResidualSq A (k - 1) = singVal A ⟨k - 1, by omega⟩ ^ 2 := by
    unfold rankKResidualSq
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp
    · intro i _ hne
      have hi : (i : ℕ) < k := by omega
      have hne' : (i : ℕ) ≠ k - 1 := fun h ↦ hne (Fin.ext h)
      have hlt : ¬ k - 1 ≤ (i : ℕ) := by omega
      simp [hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [rankKResidual, hsq, Real.sqrt_sq (singVal_nonneg A _)]

/-- Zero-padding a matrix on the right does not change its singular values. -/
theorem singVal_padRight_zero {m k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin (min m k)) :
    singVal (Matrix.of fun r (c : Fin n) ↦ if hc : (c : ℕ) < k then A r ⟨c, hc⟩ else 0)
      ⟨(i : ℕ), by omega⟩ = singVal A i := by
  let B : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun r (c : Fin n) ↦ if hc : (c : ℕ) < k then A r ⟨c, hc⟩ else 0
  let W_lin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun c : Fin n ↦ if hc : (c : ℕ) < k then v ⟨c, hc⟩ else 0
      map_add' := fun u v ↦ by ext c; dsimp; split_ifs <;> simp
      map_smul' := fun r v ↦ by ext c; dsimp; split_ifs <;> simp }
  let W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := W_lin
      norm_map' := fun v ↦ by
        have hsq : ‖W_lin v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ (c : ℕ) < k)]
          have hz : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ (c : ℕ) < k),
              ‖W_lin v c‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by simp [W_lin, (Finset.mem_filter.mp hc).2]
          rw [hz, add_zero]
          refine Finset.sum_bij (fun c hc ↦ ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
            fun c hc ↦ by simp [W_lin, (Finset.mem_filter.mp hc).2]
        nlinarith [norm_nonneg (W_lin v), norm_nonneg v] }
  have hcomp : Matrix.toEuclideanLin Bᵀ = W.toLinearMap ∘ₗ Matrix.toEuclideanLin Aᵀ := by
    ext x c
    simp only [LinearMap.comp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      W, W_lin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hc : (c : ℕ) < k
    · simp [Matrix.mulVec, dotProduct, B, hc]
    · simp [Matrix.mulVec, dotProduct, B, hc]
  have hsing := LinearMap.singularValues_linearIsometry_comp W (Matrix.toEuclideanLin Aᵀ)
  rw [← hcomp] at hsing
  have h1 : singVal B ⟨(i : ℕ), by omega⟩ = singVal Bᵀ ⟨(i : ℕ), by omega⟩ := by
    have hs := singVal_transpose B ⟨(i : ℕ), by omega⟩
    have hidx : Fin.cast (Nat.min_comm n m) ⟨(i : ℕ), by omega⟩ =
        (⟨(i : ℕ), by omega⟩ : Fin (min m n)) := Fin.ext rfl
    rw [hidx] at hs
    exact hs.symm
  have h2 : singVal A i = singVal Aᵀ ⟨(i : ℕ), by omega⟩ := by
    have hs := singVal_transpose A ⟨(i : ℕ), by omega⟩
    have hidx : Fin.cast (Nat.min_comm k m) ⟨(i : ℕ), by omega⟩ = i := Fin.ext rfl
    rw [hidx] at hs
    exact hs.symm
  rw [h1, h2, singVal_def, singVal_def]
  exact congrArg (fun f : ℕ →₀ ℝ ↦ f (i : ℕ)) hsing

/-- Zero-padding a matrix on the right preserves its rank-`r` Frobenius residual error. -/
theorem rankKResidualSq_padRight_zero {m k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin m) (Fin k) ℝ)
    (r : ℕ) :
    rankKResidualSq
      (Matrix.of fun row (col : Fin n) ↦ if hc : (col : ℕ) < k then A row ⟨col, hc⟩ else 0) r =
      rankKResidualSq A r := by
  let B : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun row (col : Fin n) ↦ if hc : (col : ℕ) < k then A row ⟨col, hc⟩ else 0
  have hrank : B.rank ≤ k := by
    let P : Matrix (Fin k) (Fin n) ℝ :=
      Matrix.of fun j c ↦ if (j : ℕ) = (c : ℕ) then 1 else 0
    have hB_eq : B = A * P := by
      ext row col
      simp only [B, P, Matrix.mul_apply, Matrix.of_apply]
      by_cases hc : (col : ℕ) < k
      · simp only [hc, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨col.val, hc⟩]
        · simp
        · intro j _ hne
          have hne' : (j : ℕ) ≠ (col : ℕ) := fun h ↦ hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hc, ↓reduceDIte]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        have hne' : (j : ℕ) ≠ (col : ℕ) := fun h ↦ hc (h ▸ j.isLt)
        simp [hne']
    calc B.rank = (A * P).rank := by rw [hB_eq]
      _ ≤ A.rank := Matrix.rank_mul_le_left A P
      _ ≤ k := (Matrix.rank_le_width A).trans (by simp)
  unfold rankKResidualSq
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (min m n) ↦ (i : ℕ) < min m k)]
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬ (i : ℕ) < min m k),
      (if r ≤ (i : ℕ) then singVal B i ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hge : min m k ≤ (i : ℕ) := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
    have hle : B.rank ≤ (i : ℕ) := by
      have hm : B.rank ≤ m := (Matrix.rank_le_height B).trans (by simp)
      omega
    have h0 : singVal B i = 0 := (singVal_eq_zero_iff_rank_le B i).mpr hle
    simp [h0]
  rw [htail, add_zero]
  refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨(j : ℕ), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    fun i hi ↦ ?_
  have hlt : (i : ℕ) < min m k := (Finset.mem_filter.mp hi).2
  have hs := singVal_padRight_zero hkn A ⟨(i : ℕ), hlt⟩
  have heq : (⟨(i : ℕ), by omega⟩ : Fin (min m n)) = i := Fin.ext rfl
  rw [heq] at hs
  simp [hs]

theorem rankKResidual_padRight_zero {m k n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin m) (Fin k) ℝ)
    (r : ℕ) :
    rankKResidual
      (Matrix.of fun row (col : Fin n) ↦ if hc : (col : ℕ) < k then A row ⟨col, hc⟩ else 0) r =
      rankKResidual A r := by
  rw [rankKResidual, rankKResidual, rankKResidualSq_padRight_zero hkn A r]

/-- Zero-padding a matrix on the bottom preserves its rank-`r` Frobenius residual error. -/
theorem rankKResidual_padBottom_zero {k m n : ℕ} (hkn : k ≤ n) (A : Matrix (Fin k) (Fin m) ℝ)
    (r : ℕ) :
    rankKResidual
      (Matrix.of fun (row : Fin n) col ↦ if hr : (row : ℕ) < k then A ⟨row, hr⟩ col else 0) r =
      rankKResidual A r := by
  have hT : (Matrix.of fun (row : Fin n) col ↦
      if hr : (row : ℕ) < k then A ⟨row, hr⟩ col else 0)ᵀ =
      Matrix.of fun col (row : Fin n) ↦
        if hr : (row : ℕ) < k then Aᵀ col ⟨row, hr⟩ else 0 := by
    ext col row; simp
  rw [← rankKResidual_transpose, hT, rankKResidual_padRight_zero hkn Aᵀ r, rankKResidual_transpose]

/-! ### Lemma 2.2: Weyl's inequality for singular values -/

/-- **Lemma 2.2** (`lem:weyl`, Horn–Johnson (7.3.13)): Weyl's additive inequality for ordered
singular values (0-indexed: `σ_{i+j}(A + B) ≤ σ_i(A) + σ_j(B)`). -/
theorem lem_weyl {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    {i j : Fin (min m n)} (hij : (i : ℕ) + (j : ℕ) < min m n) :
    singVal (A + B) ⟨(i : ℕ) + (j : ℕ), hij⟩ ≤ singVal A i + singVal B j :=
  weyl_singVal_add_le A B hij

/-- **Lemma 2.2** in 1-indexed form matching `main.tex:377-379`: for `m ≤ n` and
`1 ≤ i, j` with `i + j - 1 ≤ m`, `σ_{i+j-1}(A + B) ≤ σ_i(A) + σ_j(B)`. -/
theorem lem_weyl_one_indexed {m n : ℕ} (hmn : m ≤ n) (A B : Matrix (Fin m) (Fin n) ℝ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j - 1 ≤ m) :
    singVal (A + B) ⟨(i + j - 1) - 1, by omega⟩ ≤
      singVal A ⟨i - 1, by omega⟩ + singVal B ⟨j - 1, by omega⟩ := by
  have hlt : (i - 1) + (j - 1) < min m n := by omega
  have h := weyl_singVal_add_le A B (i := ⟨i - 1, by omega⟩) (j := ⟨j - 1, by omega⟩) hlt
  have hidx : (⟨(i - 1) + (j - 1), hlt⟩ : Fin (min m n)) = ⟨(i + j - 1) - 1, by omega⟩ := by
    ext; dsimp; omega
  rwa [hidx] at h

/-! ### Vector `ℓ_p` norms and best `k`-sparse approximation -/

/-- The `p`-th power of the `ℓ_p` norm: `‖x‖_p^p = ∑ i, |x i|^p`. -/
@[expose] noncomputable def lpNormPow {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i| ^ p

/-- The `ℓ_p` norm of `x : Fin n → ℝ`: `‖x‖_p = (∑ i, |x i|^p)^(1/p)`. -/
@[expose] noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (lpNormPow p x) ^ (1 / p)

/-- A vector `x : Fin n → ℝ` is `k`-sparse if at most `k` entries are nonzero. -/
@[expose] def IsKSparse {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Prop :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ k

/-- Restrict a vector `x` to a coordinate subset `S`, zeroing coordinates outside `S`. -/
@[expose] def restrictFinset {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then x i else 0

/-- Coordinate sum formula for `lpNormPow`. -/
theorem lpNormPow_eq_sum {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNormPow p x = ∑ i : Fin n, |x i| ^ p := rfl

/-- Power characterization of `lpNorm` in terms of `lpNormPow`. -/
theorem lpNorm_eq_rpow {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNorm p x = (lpNormPow p x) ^ (1 / p) := rfl

/-- Coordinatewise evaluation of `restrictFinset`. -/
theorem restrictFinset_apply {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    restrictFinset x S i = if i ∈ S then x i else 0 := rfl

/-- `I` is a top-`k` coordinate set of `x` if `|I| = min k n` and every coordinate in `I` has
absolute value at least every coordinate outside `I`. -/
@[expose] def IsTopKSet {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  I.card = min k n ∧ ∀ i ∈ I, ∀ j ∉ I, |x j| ≤ |x i|

theorem lpNormPow_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNormPow p x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem lpNorm_nonneg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (lpNormPow_nonneg p x) _

theorem lpNorm_rpow {n : ℕ} {p : ℝ} (hp : p ≠ 0) (x : Fin n → ℝ) :
    lpNorm p x ^ p = lpNormPow p x := by
  unfold lpNorm
  rw [← Real.rpow_mul (lpNormPow_nonneg p x), one_div_mul_cancel hp, Real.rpow_one]

theorem lpNormPow_sub_restrictFinset {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ)
    (S : Finset (Fin n)) :
    lpNormPow p (x - restrictFinset x S) = ∑ i ∈ Sᶜ, |x i| ^ p := by
  unfold lpNormPow restrictFinset
  rw [← Finset.sum_compl_add_sum S
    (f := fun i : Fin n ↦ |(x - fun j ↦ if j ∈ S then x j else 0) i| ^ p)]
  have hS : ∑ i ∈ S, |(x - fun j ↦ if j ∈ S then x j else 0) i| ^ p = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [hi, Real.zero_rpow hp.ne']
  rw [hS, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hnot : i ∉ S := Finset.mem_compl.mp hi
  simp [hnot]

/-- Every vector `x : Fin n → ℝ` admits a top-`k` coordinate set `I`. -/
theorem exists_isTopKSet {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    ∃ I : Finset (Fin n), IsTopKSet k x I := by
  induction k with
  | zero => exact ⟨∅, by simp [IsTopKSet]⟩
  | succ k ih =>
    rcases ih with ⟨I, hI_card, hI_top⟩
    by_cases hkn : k < n
    · have hne : Iᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hc : I.card = n := by
          have := Finset.card_compl I
          rw [h, Finset.card_empty, Fintype.card_fin] at this
          omega
        omega
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image Iᶜ (fun i ↦ |x i|) hne
      have hj₀_not : j₀ ∉ I := Finset.mem_compl.mp hj₀_mem
      refine ⟨insert j₀ I, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj₀_not, hI_card]; omega
      · intro i hi j hj
        have hj_not : j ∉ I := fun h ↦ hj (Finset.mem_insert_of_mem h)
        have hj_ne : j ≠ j₀ := fun h ↦ hj (h ▸ Finset.mem_insert_self j₀ I)
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact hj₀_max j (Finset.mem_compl.mpr hj_not)
        · exact hI_top i hiI j hj_not
    · refine ⟨I, ?_, hI_top⟩
      rw [hI_card]; omega

/-- Canonical choice of a top-`k` coordinate set of `x`. -/
noncomputable def topKSet {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  (exists_isTopKSet k x).choose

theorem topKSet_spec {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : IsTopKSet k x (topKSet k x) :=
  (exists_isTopKSet k x).choose_spec

/-- Best `k`-sparse approximation `x_k` of `x`. -/
noncomputable def bestKSparse {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  restrictFinset x (topKSet k x)

/-- Residual tail vector `x_{-k} = x - x_k`. -/
noncomputable def tailVec {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - bestKSparse k x

theorem isKSparse_restrictFinset {n : ℕ} (x : Fin n → ℝ) {S : Finset (Fin n)} {k : ℕ}
    (hS : S.card ≤ k) : IsKSparse k (restrictFinset x S) := by
  unfold IsKSparse restrictFinset
  calc (Finset.univ.filter fun i : Fin n ↦ (if i ∈ S then x i else 0) ≠ 0).card
      ≤ S.card := Finset.card_le_card fun i hi ↦ by
        have h := (Finset.mem_filter.mp hi).2
        by_contra hnot
        simp [hnot] at h
    _ ≤ k := hS

theorem isKSparse_bestKSparse {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    IsKSparse k (bestKSparse k x) :=
  isKSparse_restrictFinset x ((topKSet_spec k x).1.le.trans (Nat.min_le_left k n))

theorem lpNormPow_tailVec_eq_sum_compl {n : ℕ} {p : ℝ} (hp : 0 < p) (k : ℕ) (x : Fin n → ℝ) :
    lpNormPow p (tailVec k x) = ∑ i ∈ (topKSet k x)ᶜ, |x i| ^ p :=
  lpNormPow_sub_restrictFinset hp x (topKSet k x)

/-- Any two top-`k` coordinate sets of `x` have the same sum of `|x_i|^p`. -/
theorem sum_rpow_eq_of_isTopKSet {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {k : ℕ} {x : Fin n → ℝ}
    {I J : Finset (Fin n)} (hI : IsTopKSet k x I) (hJ : IsTopKSet k x J) :
    ∑ i ∈ I, |x i| ^ p = ∑ j ∈ J, |x j| ^ p := by
  have hle : ∀ {A B : Finset (Fin n)}, IsTopKSet k x A → IsTopKSet k x B →
      ∑ i ∈ A, |x i| ^ p ≤ ∑ j ∈ B, |x j| ^ p := by
    intro A B hA hB
    have hcard : (A \ B).card = (B \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 := Finset.card_sdiff_add_card_inter B A
      have hA1 := hA.1
      have hB1 := hB.1
      rw [Finset.inter_comm] at h2
      omega
    let e := Finset.equivOfCardEq hcard
    have hsumB : ∑ j ∈ B, |x j| ^ p = ∑ j ∈ A ∩ B, |x j| ^ p + ∑ j ∈ B \ A, |x j| ^ p := by
      have : B = (A ∩ B) ∪ (B \ A) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).1)]
    have hsumA' : ∑ i ∈ A, |x i| ^ p = ∑ i ∈ A ∩ B, |x i| ^ p + ∑ i ∈ A \ B, |x i| ^ p := by
      have : A = (A ∩ B) ∪ (A \ B) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2)]
    rw [hsumA', hsumB]
    refine add_le_add le_rfl ?_
    calc ∑ i ∈ A \ B, |x i| ^ p
        ≤ ∑ i ∈ A \ B, |x (if hi : i ∈ A \ B then (e ⟨i, hi⟩).1 else i)| ^ p :=
          Finset.sum_le_sum fun i hi ↦ by
            simp only [hi, ↓reduceDIte]
            have hi' : i ∈ A ∧ i ∉ B := Finset.mem_sdiff.mp hi
            have hj : (e ⟨i, hi⟩).1 ∈ B ∧ (e ⟨i, hi⟩).1 ∉ A := Finset.mem_sdiff.mp (e ⟨i, hi⟩).2
            exact Real.rpow_le_rpow (abs_nonneg _) (hB.2 (e ⟨i, hi⟩).1 hj.1 i hi'.2) hp
      _ = ∑ j ∈ B \ A, |x j| ^ p :=
          Finset.sum_bij (fun i hi ↦ (e ⟨i, hi⟩).1)
            (fun i hi ↦ (e ⟨i, hi⟩).2)
            (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun j hj ↦ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp⟩)
            fun i hi ↦ by simp [hi]
  exact le_antisymm (hle hI hJ) (hle hJ hI)

/-- Any top-`k` set `I` gives the exact same `ℓ_p` residual error `‖x - x_I‖_p^p = ‖x_{-k}‖_p^p`. -/
theorem lpNormPow_sub_restrict_eq_tailVec {n : ℕ} {p : ℝ} (hp : 0 < p) {k : ℕ} {x : Fin n → ℝ}
    {I : Finset (Fin n)} (hI : IsTopKSet k x I) :
    lpNormPow p (x - restrictFinset x I) = lpNormPow p (tailVec k x) := by
  rw [lpNormPow_sub_restrictFinset hp x I, lpNormPow_tailVec_eq_sum_compl hp k x]
  have htot1 := Finset.sum_compl_add_sum I (f := fun i : Fin n ↦ |x i| ^ p)
  have htot2 := Finset.sum_compl_add_sum (topKSet k x) (f := fun i : Fin n ↦ |x i| ^ p)
  have heq := sum_rpow_eq_of_isTopKSet hp.le hI (topKSet_spec k x)
  linarith

/-- For every `k`-sparse vector `y`, `‖x_{-k}‖_p^p ≤ ‖x - y‖_p^p` (`bestKSparse` is optimal). -/
theorem lpNormPow_tailVec_le_of_isKSparse {n : ℕ} {p : ℝ} (hp : 0 < p) {k : ℕ}
    (x y : Fin n → ℝ) (hy : IsKSparse k y) :
    lpNormPow p (tailVec k x) ≤ lpNormPow p (x - y) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ y i ≠ 0
  have hScard : S.card ≤ k := hy
  have h1 : ∑ i ∈ Sᶜ, |x i| ^ p ≤ lpNormPow p (x - y) := by
    unfold lpNormPow
    calc ∑ i ∈ Sᶜ, |x i| ^ p
        = ∑ i ∈ Sᶜ, |x i - y i| ^ p := Finset.sum_congr rfl fun i hi ↦ by
          have hy0 : y i = 0 := by
            have hnot : i ∉ S := Finset.mem_compl.mp hi
            simpa [S] using hnot
          simp [hy0]
      _ ≤ ∑ i : Fin n, |x i - y i| ^ p :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine le_trans ?_ h1
  rw [lpNormPow_tailVec_eq_sum_compl hp k x]
  let I := topKSet k x
  have hI := topKSet_spec k x
  have hScard_le : S.card ≤ I.card := by
    rw [hI.1]
    exact le_min hScard ((Finset.card_le_univ S).trans (by simp))
  have hdiff_le : (S \ I).card ≤ (I \ S).card := by
    have hA := Finset.card_sdiff_add_card_inter S I
    have hB := Finset.card_sdiff_add_card_inter I S
    rw [Finset.inter_comm] at hB
    omega
  have hSI : ∑ i ∈ S, |x i| ^ p ≤ ∑ i ∈ I, |x i| ^ p := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
    let e := Finset.equivOfCardEq hTcard.symm
    have hS_decomp : ∑ i ∈ S, |x i| ^ p = ∑ i ∈ S ∩ I, |x i| ^ p + ∑ i ∈ S \ I, |x i| ^ p := by
      have : S = (S ∩ I) ∪ (S \ I) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2)]
    have hI_decomp : ∑ i ∈ I, |x i| ^ p = ∑ i ∈ S ∩ I, |x i| ^ p + ∑ i ∈ I \ S, |x i| ^ p := by
      have : I = (S ∩ I) ∪ (I \ S) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).1)]
    rw [hS_decomp, hI_decomp]
    refine add_le_add le_rfl ?_
    calc ∑ i ∈ S \ I, |x i| ^ p
        ≤ ∑ i ∈ S \ I, |x (if hi : i ∈ S \ I then (e ⟨i, hi⟩).1 else i)| ^ p :=
          Finset.sum_le_sum fun i hi ↦ by
            simp only [hi, ↓reduceDIte]
            have hfi := Finset.mem_sdiff.mp (hTsub (e ⟨i, hi⟩).2)
            have hi' := Finset.mem_sdiff.mp hi
            exact Real.rpow_le_rpow (abs_nonneg _) (hI.2 (e ⟨i, hi⟩).1 hfi.1 i hi'.2) hp.le
      _ = ∑ j ∈ T, |x j| ^ p :=
          Finset.sum_bij (fun i hi ↦ (e ⟨i, hi⟩).1)
            (fun i hi ↦ (e ⟨i, hi⟩).2)
            (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun j hj ↦ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp⟩)
            fun i hi ↦ by simp [hi]
      _ ≤ ∑ j ∈ I \ S, |x j| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hTsub
            fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htotS := Finset.sum_compl_add_sum S (f := fun i : Fin n ↦ |x i| ^ p)
  have htotI := Finset.sum_compl_add_sum I (f := fun i : Fin n ↦ |x i| ^ p)
  linarith

/-- Hölder's inequality for `p > 2`:
`∑_{i ∈ S} |x_i|^2 ≤ (∑_{i ∈ S} |x_i|^p)^(2/p) * |S|^(1-2/p)`. -/
theorem sum_sq_le_sum_rpow_mul_card {n : ℕ} {p : ℝ} (hp : 2 < p)
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i ∈ S, |x i| ^ (2 : ℝ) ≤
      (∑ i ∈ S, |x i| ^ p) ^ (2 / p) * (S.card : ℝ) ^ (1 - 2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 < p / 2 := by rw [one_lt_div (by norm_num : (0 : ℝ) < 2)]; exact hp
  let q : ℝ := p / 2
  let r : ℝ := p / (p - 2)
  have hconj : Real.HolderConjugate q r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp2, ?_⟩
    have hpm2 : p - 2 ≠ 0 := by linarith
    dsimp [q, r]
    field_simp
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) (f := fun i ↦ |x i| ^ (2 : ℝ))
    (g := fun _ ↦ (1 : ℝ)) hconj
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ by norm_num)
  have h1 : (∑ i ∈ S, |x i| ^ (2 : ℝ) * (1 : ℝ)) = ∑ i ∈ S, |x i| ^ (2 : ℝ) := by simp
  have h2 : (∑ i ∈ S, (|x i| ^ (2 : ℝ)) ^ q) = ∑ i ∈ S, |x i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp [q]; field_simp
  have h3 : (1 / q : ℝ) = 2 / p := by dsimp [q]; field_simp
  have h4 : (1 / r : ℝ) = 1 - 2 / p := by
    have hpm2 : p - 2 ≠ 0 := by linarith
    dsimp [r]; field_simp
  have h5 : (∑ _i ∈ S, (1 : ℝ) ^ r) = (S.card : ℝ) := by simp
  rw [h1, h2, h3, h4, h5] at h
  exact h

/-! ### Volumetric `η`-nets on the Euclidean unit sphere -/

/-- Any `η`-separated finite subset `N` of the unit sphere in `ℝ^d` (`d ≥ 1`) has cardinality at
most `(1 + 2 / η)^d`. -/
private theorem card_le_of_separated_sphere {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η)
    (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hNsub : ∀ x ∈ N, ‖x‖ = 1)
    (hNsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → η < dist x y) :
    (N.card : ℝ) ≤ (1 + 2 / η) ^ d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hdisj : (N : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      fun x ↦ Metric.ball x (η / 2) := by
    intro x hx y hy hxy
    change Disjoint (Metric.ball x (η / 2)) (Metric.ball y (η / 2))
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hlt := hNsep x hx y hy hxy
    have htri := dist_triangle_right x y z
    rw [Metric.mem_ball, dist_comm] at hzx hzy
    linarith
  have hsub : (⋃ x ∈ N, Metric.ball x (η / 2)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
      (1 + η / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
    rcases hz with ⟨x, hxN, hzx⟩
    calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ < η / 2 + 1 := by
        rw [dist_zero_right, hNsub x hxN]; linarith
      _ = 1 + η / 2 := add_comm _ _
  have hvol_le : μ (⋃ x ∈ N, Metric.ball x (η / 2)) ≤ μ (Metric.ball 0 (1 + η / 2)) :=
    measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)] at hvol_le
  have hball_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      μ (Metric.ball x (η / 2)) =
        ENNReal.ofReal ((η / 2) ^ d) * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro x
    simpa [hfin] using Measure.addHaar_ball_of_pos (μ := μ) x (by positivity : 0 < η / 2)
  have hbig_eq : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 + η / 2)) =
      ENNReal.ofReal ((1 + η / 2) ^ d) * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa [hfin] using Measure.addHaar_ball_of_pos (μ := μ) (0 : EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 1 + η / 2)
  simp_rw [hball_eq] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, hbig_eq, ← mul_assoc] at hvol_le
  have hpos : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
  have htop : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    (measure_ball_lt_top (μ := μ) (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  have hcancel : (N.card : ℝ≥0∞) * ENNReal.ofReal ((η / 2) ^ d) ≤
      ENNReal.ofReal ((1 + η / 2) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hpos htop).mp hvol_le
  have hreal : (N.card : ℝ) * (η / 2) ^ d ≤ (1 + η / 2) ^ d := by
    have hL : ENNReal.ofReal ((N.card : ℝ) * (η / 2) ^ d) =
        (N.card : ℝ≥0∞) * ENNReal.ofReal ((η / 2) ^ d) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← hL] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have hdiv : (1 + η / 2) / (η / 2) = 1 + 2 / η := by field_simp; ring
  have hpow : (1 + η / 2) ^ d / (η / 2) ^ d = (1 + 2 / η) ^ d := by
    rw [← div_pow, hdiv]
  rw [← hpow]
  exact (le_div_iff₀ (by positivity)).mpr hreal

/-- Existence of a volumetric `η`-net of the unit sphere in `ℝ^d` of size at most
`(1 + 2 / η)^d`. -/
theorem exists_sphere_net_card_le (d : ℕ) {η : ℝ≥0} (hη : 0 < η) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N ∧
      (N.card : ℝ) ≤ (1 + 2 / (η : ℝ)) ^ d := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨∅, by simp, ?_, by simp⟩
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0] at hx
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    have hηR : 0 < (η : ℝ) := hη
    let B : ℕ := Nat.floor ((1 + 2 / (η : ℝ)) ^ d)
    let P : ℕ → Prop := fun m ↦ ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.card = m ∧ (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → (η : ℝ) < dist x y
    have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
    have hPbdd : ∀ m, P m → m ≤ B := by
      rintro m ⟨N, rfl, hNsub, hNsep⟩
      exact Nat.le_floor (card_le_of_separated_sphere hd1 hηR N hNsub hNsep)
    classical
    let mMax := Nat.findGreatest P B
    have hmMax : P mMax := Nat.findGreatest_spec (Nat.zero_le B) hP0
    rcases hmMax with ⟨N, hNcard, hNsub, hNsep⟩
    refine ⟨N, ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_sphere_zero_iff_norm]
      exact hNsub x hx
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      by_contra hnot
      have hfar : ∀ y ∈ N, (η : ℝ) < dist x y := by
        intro y hy
        by_contra hle
        push Not at hle
        exact hnot ⟨y, hy, by
          change edist x y ≤ (η : ℝ≥0∞)
          rw [edist_dist]
          exact ENNReal.ofReal_le_of_le_toReal (by simpa using hle)⟩
      have hx_not : x ∉ N := fun hxN ↦ hηR.not_ge (le_of_lt (by simpa [dist_self] using hfar x hxN))
      let N' : Finset (EuclideanSpace ℝ (Fin d)) := insert x N
      have hPsucc : P (mMax + 1) := by
        refine ⟨N', by rw [Finset.card_insert_of_notMem hx_not, hNcard], ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyN
          · exact hx
          · exact hNsub y hyN
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haN <;>
            rcases Finset.mem_insert.mp hb with rfl | hbN
          · exact absurd rfl hab
          · exact hfar b hbN
          · rw [dist_comm]; exact hfar a haN
          · exact hNsep a haN b hbN hab
      have hleB : mMax + 1 ≤ B := hPbdd (mMax + 1) hPsucc
      have hgt := Nat.le_findGreatest hleB hPsucc
      omega
    · exact card_le_of_separated_sphere hd1 hηR N hNsub hNsep

/-! ### Lemma 2.1: Extreme singular values of Gaussian random matrices -/

/-- Auxiliary elementary implication (Vershynin Lemma 4.6.2): `|z^2 - 1| ≤ max δ (δ^2)` for
`z ≥ 0, δ ≥ 0` implies `|z - 1| ≤ δ`. -/
private theorem abs_sub_one_le_of_abs_sq_sub_one_le {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ)
    (h : |z ^ 2 - 1| ≤ max δ (δ ^ 2)) : |z - 1| ≤ δ := by
  have hfac : |z ^ 2 - 1| = |z - 1| * (z + 1) := by
    have h1 : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [h1, abs_mul, abs_of_nonneg (show 0 ≤ z + 1 by linarith)]
  rw [hfac] at h
  by_cases hδ1 : δ ≤ 1
  · have hmax : max δ (δ ^ 2) = δ := max_eq_left (by nlinarith)
    rw [hmax] at h
    have h1 : |z - 1| * 1 ≤ |z - 1| * (z + 1) := by
      gcongr; linarith
    linarith
  · push Not at hδ1
    have hmax : max δ (δ ^ 2) = δ ^ 2 := max_eq_right (by nlinarith)
    rw [hmax] at h
    rw [abs_le]
    constructor
    · linarith
    · by_contra hgt
      push Not at hgt
      have hpos : 0 < z - 1 := by linarith
      rw [abs_of_pos hpos] at h
      nlinarith

/-- For a fixed unit vector `x ∈ ℝ^n`, `G ↦ G *ᵥ x` pushes the standard `m × n` Gaussian matrix
law forward to standard `N(0, I_m)` and satisfies the Hanson–Wright concentration tail for
`‖G x‖^2 / m - 1`. -/
private theorem gaussian_fixed_vec_tail {m n : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1).real
      { G | max δ (δ ^ 2) < |((m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2) - 1| } ≤
      2 * Real.exp (-(1 / 3200 : ℝ) * (m : ℝ) * δ ^ 2) := by
  let μ := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ ↦ x j
  have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
    (M := (0 : Matrix (Fin m) (Fin n) ℝ)) (U := (1 : Matrix (Fin m) (Fin m) ℝ))
    (V := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one Matrix.PosSemidef.one
    (1 : Matrix (Fin m) (Fin m) ℝ) B (0 : Matrix (Fin m) (Fin 1) ℝ)
  have hBtB : Bᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * B = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, B]
    have hnorm := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at hnorm
    simpa [Real.norm_eq_abs, sq_abs, sq] using hnorm.symm
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.transpose_one,
    hBtB] at hmap
  let Y : Fin m → Matrix (Fin m) (Fin n) ℝ → ℝ := fun i G ↦ (G * B) i 0
  have hGB_col : ∀ G : Matrix (Fin m) (Fin n) ℝ,
      ‖Matrix.toEuclideanLin G x‖ ^ 2 = ∑ i : Fin m, Y i G ^ 2 := by
    intro G
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Y, Matrix.mul_apply, B]
  have hY_meas : ∀ i : Fin m, Measurable (Y i) := fun i ↦ by
    have hcont : Continuous (Y i) := by
      simp only [Y, Matrix.mul_apply, B, Matrix.of_apply]; fun_prop
    exact hcont.measurable
  have hY_map_all : μ.map (fun G (i : Fin m) ↦ Y i G) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
    have hcol := TauCeti.Probability.map_col_matrixNormalMeasure
      (M := (0 : Matrix (Fin m) (Fin 1) ℝ)) Matrix.PosSemidef.one Matrix.PosSemidef.one (0 : Fin 1)
    simp only [Matrix.zero_apply, Matrix.one_apply_eq, one_smul] at hcol
    have hpi := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin m))
    have hzero : WithLp.toLp 2 (fun _ : Fin m ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin m)) := rfl
    rw [hzero, hpi] at hcol
    have hmeas1 : Measurable fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * B :=
      (by fun_prop : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * B).measurable
    have hmeas2 : Measurable fun M : Matrix (Fin m) (Fin 1) ℝ ↦
        WithLp.toLp 2 (fun i : Fin m ↦ M i 0) :=
      (by fun_prop : Continuous fun M : Matrix (Fin m) (Fin 1) ℝ ↦
        WithLp.toLp 2 (fun i : Fin m ↦ M i 0)).measurable
    have hmeas3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → Fin m → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable
    have hcomp : (fun G (i : Fin m) ↦ Y i G) =
        (WithLp.ofLp (p := 2)) ∘ (fun M : Matrix (Fin m) (Fin 1) ℝ ↦
          WithLp.toLp 2 (fun i : Fin m ↦ M i 0)) ∘ (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * B) :=
      rfl
    rw [hcomp, ← Measure.map_map hmeas3 (hmeas2.comp hmeas1),
      ← Measure.map_map hmeas2 hmeas1, hmap, hcol,
      Measure.map_map hmeas3 (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable]
    have hid : (WithLp.ofLp (p := 2) ∘ WithLp.toLp (p := 2) (V := Fin m → ℝ)) = id := rfl
    rw [hid, Measure.map_id]
    rfl
  have hY_coord : ∀ i : Fin m, HasLaw (Y i) (gaussianReal 0 1) μ := by
    intro i
    refine ⟨(hY_meas i).aemeasurable, ?_⟩
    have hcomp : Y i = (fun v : Fin m → ℝ ↦ v i) ∘ (fun G (j : Fin m) ↦ Y j G) := rfl
    have hpi_meas : Measurable (fun G (j : Fin m) ↦ Y j G) := Measurable.of_eval hY_meas
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hpi_meas, hY_map_all]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).map_eq
  have hY_indep : iIndepFun Y μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable]
    rw [hY_map_all]
    have heq : (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) = fun i : Fin m ↦ μ.map (Y i) :=
      funext fun i ↦ (hY_coord i).map_eq.symm
    rw [heq]
  have hY_subG : ∀ i : Fin m, HasSubgaussianMGF (Y i) 1 μ := fun i ↦ (hY_coord i).hasSubgaussianMGF
  have hY_sq_int : ∀ i : Fin m, ∫ G, Y i G ^ 2 ∂μ = 1 := by
    intro i
    have hcomp := (hY_coord i).integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop)
    change ∫ G, ((fun z : ℝ ↦ z ^ 2) ∘ Y i) G ∂μ = 1
    rw [hcomp]
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
  have hHW := hY_indep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hY_subG
    (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (t := (m : ℝ) * max δ (δ ^ 2)) (by positivity)
  have hdot : ∀ G, (fun i ↦ Y i G) ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (fun i ↦ Y i G) =
      ∑ i : Fin m, Y i G ^ 2 := by
    intro G; simp [Matrix.one_mulVec, dotProduct, sq]
  have hint_eq : ∫ G, (fun i ↦ Y i G) ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (fun i ↦ Y i G) ∂μ =
      (m : ℝ) := by
    rw [(hY_indep.integral_dotProduct_mulVec_eq_sum_diag hY_subG 1).2]
    simp [hY_sq_int]
  have hfrob : ∑ i : Fin m, ∑ j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 = (m : ℝ) := by
    simp [Matrix.one_apply]
  have hop : open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 :=
    Matrix.l2_opNorm_one_le
  have hset : { G : Matrix (Fin m) (Fin n) ℝ |
      max δ (δ ^ 2) < |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| } =
      { G : Matrix (Fin m) (Fin n) ℝ |
      (m : ℝ) * max δ (δ ^ 2) < |(fun i ↦ Y i G) ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        (fun i ↦ Y i G) -
        ∫ G', (fun i ↦ Y i G') ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ (fun i ↦ Y i G') ∂μ| } := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [hint_eq, hGB_col, hdot]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have heq : |(m : ℝ)⁻¹ * ∑ i : Fin m, Y i G ^ 2 - 1| =
        (m : ℝ)⁻¹ * |∑ i : Fin m, Y i G ^ 2 - (m : ℝ)| := by
      have hfactor : (m : ℝ)⁻¹ * ∑ i : Fin m, Y i G ^ 2 - 1 =
          (m : ℝ)⁻¹ * (∑ i : Fin m, Y i G ^ 2 - (m : ℝ)) := by field_simp
      rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    rw [heq, lt_inv_mul_iff₀' hm_pos, mul_comm]
  rw [hset]
  refine hHW.trans ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmin_ge : (m : ℝ) * δ ^ 2 ≤
      min (((m : ℝ) * max δ (δ ^ 2)) ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 *
          ∑ i : Fin m, ∑ j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2))
        ((m : ℝ) * max δ (δ ^ 2) /
          (((1 : ℝ≥0) : ℝ) * (open scoped Matrix.Norms.L2Operator in
            ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖))) := by
    rw [hfrob]
    simp only [NNReal.coe_one, one_pow, one_mul]
    refine le_min ?_ ?_
    · have h1 : δ ≤ max δ (δ ^ 2) := le_max_left _ _
      have hsq : δ ^ 2 ≤ (max δ (δ ^ 2)) ^ 2 := pow_le_pow_left₀ hδ h1 2
      rw [le_div_iff₀ hm_pos]
      calc (m : ℝ) * δ ^ 2 * (m : ℝ) = (m : ℝ) ^ 2 * δ ^ 2 := by ring
        _ ≤ (m : ℝ) ^ 2 * (max δ (δ ^ 2)) ^ 2 := by gcongr
        _ = ((m : ℝ) * max δ (δ ^ 2)) ^ 2 := by ring
    · have h2 : δ ^ 2 ≤ max δ (δ ^ 2) := le_max_right _ _
      have hop_pos : 0 <
          (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖) := by
        open scoped Matrix.Norms.L2Operator in
        have h1ne : (1 : Matrix (Fin m) (Fin m) ℝ) ≠ 0 := by
          intro h0
          have := congrFun (congrFun h0 ⟨0, hm⟩) ⟨0, hm⟩
          simp at this
        exact norm_pos_iff.mpr h1ne
      rw [le_div_iff₀ hop_pos]
      calc (m : ℝ) * δ ^ 2 *
            (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖)
          ≤ (m : ℝ) * δ ^ 2 * 1 := by gcongr
        _ = (m : ℝ) * δ ^ 2 := mul_one _
        _ ≤ (m : ℝ) * max δ (δ ^ 2) := by gcongr
  have hexp_le : -(1 / 3200 : ℝ) *
      min (((m : ℝ) * max δ (δ ^ 2)) ^ 2 / (((1 : ℝ≥0) : ℝ) ^ 2 *
          ∑ i : Fin m, ∑ j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2))
        ((m : ℝ) * max δ (δ ^ 2) /
          (((1 : ℝ≥0) : ℝ) * (open scoped Matrix.Norms.L2Operator in
            ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖))) ≤
      -(1 / 3200 : ℝ) * (m : ℝ) * δ ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- **Lemma 2.1** (`lem:gaussian_singular_values`, Vershynin Theorem 4.6.1):
Let `G` be an `m × n` (`m ≥ n ≥ 1`) Gaussian random matrix of i.i.d. `N(0, 1)` entries.
There exist absolute constants `C, c > 0` such that for all `t ≥ 0`, with probability at least
`1 - exp(-c t^2)`,
`√m - C √n - t ≤ σ_min(G) ≤ σ_max(G) ≤ √m + C √n + t`. -/
theorem lem_gaussian_singular_values :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {m n : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) {t : ℝ} (ht : 0 ≤ t),
        1 - Real.exp (-c * t ^ 2) ≤
          (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1).real
            { G | Real.sqrt m - C * Real.sqrt n - t ≤ singVal G ⟨n - 1, by omega⟩ ∧
                  singVal G ⟨n - 1, by omega⟩ ≤ singVal G ⟨0, by omega⟩ ∧
                  singVal G ⟨0, by omega⟩ ≤ Real.sqrt m + C * Real.sqrt n + t } := by
  -- Use `c = 1 / 12800` and `C = 200` (so `c * C^2 = 40000 / 12800 = 3.125 > log 18 ≈ 2.89`).
  refine ⟨200, 1 / 12800, by norm_num, by norm_num, ?_⟩
  intro m n hn hmn t ht
  have hm : 1 ≤ m := le_trans hn hmn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let μ := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin n) ℝ) 1 1
  -- Obtain a `1/4`-net of `S^{n-1}` of size `≤ 9^n`.
  obtain ⟨N, hNsub, hNcov, hNcard⟩ := exists_sphere_net_card_le n (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNcard9 : (N.card : ℝ) ≤ (9 : ℝ) ^ n := by
    have h9 : (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 := by norm_num
    rwa [h9] at hNcard
  let δ : ℝ := (200 * Real.sqrt n + t) / Real.sqrt m
  have hδ : 0 ≤ δ := by positivity
  let η : ℝ := δ / 2
  have hη : 0 ≤ η := by positivity
  -- Good event on the net: `|‖G x‖^2 / m - 1| ≤ max η (η^2)` for all `x ∈ N`.
  let E_good : Set (Matrix (Fin m) (Fin n) ℝ) :=
    { G | Real.sqrt m - 200 * Real.sqrt n - t ≤ singVal G ⟨n - 1, by omega⟩ ∧
          singVal G ⟨n - 1, by omega⟩ ≤ singVal G ⟨0, by omega⟩ ∧
          singVal G ⟨0, by omega⟩ ≤ Real.sqrt m + 200 * Real.sqrt n + t }
  let E_bad : Set (Matrix (Fin m) (Fin n) ℝ) :=
    ⋃ x ∈ N, { G | max η (η ^ 2) < |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| }
  -- Deterministic implication: if `G ∉ E_bad`, then `G ∈ E_good`.
  have hcompl_sub : E_badᶜ ⊆ E_good := by
    intro G hG
    have hnet : ∀ x ∈ N, |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| ≤ max η (η ^ 2) := by
      intro x hx
      by_contra hlt
      push Not at hlt
      exact hG (Set.mem_biUnion hx hlt)
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanLin ((m : ℝ)⁻¹ • (Gᵀ * G) - 1)).toContinuousLinearMap
    have hTsym : T.IsSymmetric := by
      intro u v
      have hH : ((m : ℝ)⁻¹ • (Gᵀ * G) - (1 : Matrix (Fin n) (Fin n) ℝ))ᴴ =
          (m : ℝ)⁻¹ • (Gᵀ * G) - 1 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_one]
        simp [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint
        ((m : ℝ)⁻¹ • (Gᵀ * G) - (1 : Matrix (Fin n) (Fin n) ℝ))
      rw [hH] at hadj
      change ⟪Matrix.toEuclideanLin ((m : ℝ)⁻¹ • (Gᵀ * G) - 1) u, v⟫ =
        ⟪u, Matrix.toEuclideanLin ((m : ℝ)⁻¹ • (Gᵀ * G) - 1) v⟫
      rw [← LinearMap.adjoint_inner_right, ← hadj]
    have hquad : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
        ⟪T u, u⟫ = (m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G u‖ ^ 2 - 1 := by
      intro u hu
      have h1 : ⟪T u, u⟫ = ⟪u, Matrix.toEuclideanLin ((m : ℝ)⁻¹ • (Gᵀ * G) - 1) u⟫ :=
        real_inner_comm _ _
      have hone : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) u = u := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [h1, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
        inner_smul_right, hone, real_inner_self_eq_norm_sq, hu, one_pow]
      have hGG : ⟪u, Matrix.toEuclideanLin (Gᵀ * G) u⟫ = ‖Matrix.toEuclideanLin G u‖ ^ 2 := by
        have h' := Matrix.inner_toEuclideanLin_toEuclideanLin G (1 : Matrix (Fin m) (Fin m) ℝ) u
        have honeM : Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ)
            (Matrix.toEuclideanLin G u) = Matrix.toEuclideanLin G u := by
          ext i; simp [Matrix.toEuclideanLin]
        simp only [honeM, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at h'
        rw [← h', real_inner_self_eq_norm_sq]
      rw [hGG]
    have hTnorm : ‖T‖ ≤ 2 * max η (η ^ 2) := by
      have hbound :=
        ContinuousLinearMap.norm_le_of_isSymmetric_of_abs_re_inner_map_self_le_of_isCover
        T hTsym (η := (1 / 4 : ℝ≥0)) (by norm_num) (M := max η (η ^ 2)) (by positivity)
        (fun x hx ↦ Metric.sphere_subset_closedBall (hNsub hx))
        (fun x hx ↦ by
          have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hNsub hx)
          simpa [RCLike.re_to_real, hquad x hx1] using hnet x hx)
        hNcov
      have hcoeff : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
      rwa [hcoeff] at hbound
    have hmax_le : 2 * max η (η ^ 2) ≤ max δ (δ ^ 2) := by
      dsimp [η]
      rcases le_total δ 1 with hδ1 | hδ1
      · have : max (δ / 2) ((δ / 2) ^ 2) = δ / 2 := max_eq_left (by nlinarith)
        rw [this]
        exact le_trans (by linarith) (le_max_left δ (δ ^ 2))
      · have h1 : 2 * (δ / 2) ≤ δ ^ 2 := by nlinarith
        have h2 : 2 * (δ / 2) ^ 2 ≤ δ ^ 2 := by nlinarith
        have h3 : max (δ / 2) ((δ / 2) ^ 2) ≤ δ ^ 2 / 2 := max_le (by linarith) (by linarith)
        have h4 : 2 * max (δ / 2) ((δ / 2) ^ 2) ≤ δ ^ 2 := by linarith
        exact h4.trans (le_max_right δ (δ ^ 2))
    have hunit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
        Real.sqrt m - 200 * Real.sqrt n - t ≤ ‖Matrix.toEuclideanLin G u‖ ∧
          ‖Matrix.toEuclideanLin G u‖ ≤ Real.sqrt m + 200 * Real.sqrt n + t := by
      intro u hu
      have hinner : |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G u‖ ^ 2 - 1| ≤ max δ (δ ^ 2) := by
        rw [← hquad u hu]
        calc |⟪T u, u⟫| ≤ ‖T u‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖u‖) * ‖u‖ := by gcongr; exact T.le_opNorm u
          _ = ‖T‖ := by simp [hu]
          _ ≤ 2 * max η (η ^ 2) := hTnorm
          _ ≤ max δ (δ ^ 2) := hmax_le
      have hz : ((‖Matrix.toEuclideanLin G u‖ / Real.sqrt m) ^ 2) =
          (m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G u‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_eq_inv_mul]
      rw [← hz] at hinner
      have habs := abs_sub_one_le_of_abs_sq_sub_one_le (by positivity) hδ hinner
      rw [abs_le] at habs
      have hδm : δ * Real.sqrt m = 200 * Real.sqrt n + t :=
        div_mul_cancel₀ _ hsqrt_m_pos.ne'
      have hlo : (1 - δ) * Real.sqrt m ≤ ‖Matrix.toEuclideanLin G u‖ := by
        have h1 : 1 - δ ≤ ‖Matrix.toEuclideanLin G u‖ / Real.sqrt m := by linarith [habs.1]
        have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_m_pos.le
        rwa [div_mul_cancel₀ _ hsqrt_m_pos.ne'] at h2
      have hhi : ‖Matrix.toEuclideanLin G u‖ ≤ (1 + δ) * Real.sqrt m := by
        have h1 : ‖Matrix.toEuclideanLin G u‖ / Real.sqrt m ≤ 1 + δ := by linarith [habs.2]
        have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_m_pos.le
        rwa [div_mul_cancel₀ _ hsqrt_m_pos.ne'] at h2
      constructor <;> linarith
    refine ⟨?_, singVal_antitone G (Nat.zero_le _), ?_⟩
    · obtain ⟨W, hWrank, hWle⟩ := exists_submodule_forall_unit_norm_apply_le_singVal G
        ⟨n - 1, by omega⟩
      have hWpos : 0 < Module.finrank ℝ W := by rw [hWrank]; omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
      obtain ⟨⟨v, hvW⟩, hv0⟩ := exists_ne (0 : W)
      have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv0 (Subtype.ext h)
      let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have huW : u ∈ W := W.smul_mem _ hvW
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_norm]
      exact (hunit u hu1).1.trans (hWle u huW hu1)
    · rw [← spectralOpNorm_eq_singVal_zero G (by omega), spectralOpNorm_eq_opNorm_toEuclideanLin]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
        have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
        have hlin : ‖Matrix.toEuclideanLin G u‖ = ‖v‖⁻¹ * ‖Matrix.toEuclideanLin G v‖ := by
          simp [u, map_smul, norm_smul]
        have hle := (hunit u hu1).2
        rw [hlin, inv_mul_le_iff₀ hvn] at hle
        exact hle.trans_eq (mul_comm _ _)
  -- Bound `μ.real E_bad` via union bound over `x ∈ N`.
  have hbad_meas : MeasurableSet E_bad := by
    refine Finset.measurableSet_biUnion N fun x _ ↦ ?_
    have hcont : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦
        |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| := by
      have hlin : Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦ Matrix.toEuclideanLin G x := by
        have hco : ∀ i : Fin m, Continuous fun G : Matrix (Fin m) (Fin n) ℝ ↦
            Matrix.toEuclideanLin G x i := by
          intro i
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          fun_prop
        exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi hco)
      fun_prop
    exact isOpen_lt continuous_const hcont |>.measurableSet
  have hE_good_ge : 1 - μ.real E_bad ≤ μ.real E_good := by
    have h1 : 1 - μ.real E_bad = μ.real E_badᶜ := by
      rw [probReal_compl_eq_one_sub hbad_meas]
    rw [h1]
    exact measureReal_mono hcompl_sub
  have hbad_le : μ.real E_bad ≤ Real.exp (-(1 / 12800 : ℝ) * t ^ 2) := by
    have hunion : μ.real E_bad ≤
        ∑ x ∈ N, μ.real { G | max η (η ^ 2) <
          |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| } := by
      rw [Measure.real]
      calc (μ E_bad).toReal
          ≤ (∑ x ∈ N, μ { G | max η (η ^ 2) <
              |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| }).toReal := by
            exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
              (measure_biUnion_finset_le _ _)
        _ = ∑ x ∈ N, μ.real { G | max η (η ^ 2) <
              |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| } := by
            rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
            rfl
    have hsum_le : ∑ x ∈ N, μ.real { G | max η (η ^ 2) <
        |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| } ≤
        (N.card : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2)) := by
      calc ∑ x ∈ N, μ.real { G | max η (η ^ 2) <
              |(m : ℝ)⁻¹ * ‖Matrix.toEuclideanLin G x‖ ^ 2 - 1| }
          ≤ ∑ _x ∈ N, (2 * Real.exp (-(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2)) :=
            Finset.sum_le_sum fun x hx ↦
              gaussian_fixed_vec_tail hm x (mem_sphere_zero_iff_norm.mp (hNsub hx)) hη
        _ = (N.card : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2)) := by
            simp
    have hexp_split : -(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2 ≤
        -(3.125 : ℝ) * (n : ℝ) - (1 / 12800 : ℝ) * t ^ 2 := by
      have hm_sq : (m : ℝ) * η ^ 2 = (200 * Real.sqrt n + t) ^ 2 / 4 := by
        dsimp [η, δ]
        rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        field_simp
        ring
      have hmul_assoc : -(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2 =
          -(1 / 3200 : ℝ) * ((m : ℝ) * η ^ 2) := by ring
      rw [hmul_assoc, hm_sq]
      have hsq : (200 * Real.sqrt n + t) ^ 2 ≥ 40000 * (n : ℝ) + t ^ 2 := by
        have hn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hcross : 0 ≤ 400 * Real.sqrt n * t := by positivity
        nlinarith
      linarith
    have hlog18 : (2 : ℝ) * (9 : ℝ) ^ n * Real.exp (-(3.125 : ℝ) * (n : ℝ)) ≤ 1 := by
      have h2le : (2 : ℝ) * (9 : ℝ) ^ n ≤ (18 : ℝ) ^ n := by
        have h18 : (18 : ℝ) ^ n = (2 : ℝ) ^ n * (9 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        rw [h18]
        have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
        gcongr
      have hexp3 : (18 : ℝ) ≤ Real.exp 3.125 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (3.125 : ℝ)) (by norm_num) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        linarith
      calc (2 : ℝ) * (9 : ℝ) ^ n * Real.exp (-(3.125 : ℝ) * (n : ℝ))
          ≤ (18 : ℝ) ^ n * Real.exp (-(3.125 : ℝ) * (n : ℝ)) := by gcongr
        _ ≤ (Real.exp 3.125) ^ n * Real.exp (-(3.125 : ℝ) * (n : ℝ)) := by gcongr
        _ = Real.exp ((3.125 : ℝ) * (n : ℝ)) * Real.exp (-(3.125 : ℝ) * (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ = 1 := by rw [← Real.exp_add]; simp
    calc μ.real E_bad
        ≤ (N.card : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) * (m : ℝ) * η ^ 2)) :=
          hunion.trans hsum_le
      _ ≤ (9 : ℝ) ^ n * (2 * Real.exp (-(3.125 : ℝ) * (n : ℝ) - (1 / 12800 : ℝ) * t ^ 2)) := by
          gcongr
      _ = ((2 : ℝ) * (9 : ℝ) ^ n * Real.exp (-(3.125 : ℝ) * (n : ℝ))) *
            Real.exp (-(1 / 12800 : ℝ) * t ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ 1 * Real.exp (-(1 / 12800 : ℝ) * t ^ 2) := by gcongr
      _ = Real.exp (-(1 / 12800 : ℝ) * t ^ 2) := one_mul _
  linarith

end Papers.arxiv_2408_08494
