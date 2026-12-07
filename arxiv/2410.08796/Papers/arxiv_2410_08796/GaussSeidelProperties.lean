module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Mohamed Adil, Jon Cockayne,
   "Calibrated Computation-Aware Gaussian Processes", arXiv:2410.08796 (v2),
   https://arxiv.org/abs/2410.08796v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2410_08796.CalibrationTransfer
public import Papers.arxiv_2410_08796.ProbabilisticStationary

import PaperLib.Statistics.GaussianProcess.SquaredExponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Probabilistic Gauss–Seidel Rank/Nullspace Properties, CAGP-GS Algorithm, and Joint Witness

This module formalizes the Gramian nullspace equivalence, range and rank structure, repaired
rank/nullspace characterization, and GP-Gramian counterexamples for probabilistic forward
Gauss–Seidel covariances `G⁻¹ - gsDowndate G m`, together with the iterative `CAGP-GS` downdate
subroutine, its end-to-end strong calibration, and a joint infinite-domain Gaussian process
witness on `Fin 3`, adapted from `arXiv:2410.08796v2` and verified under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2410_08796.ker_inv_sub_gsDowndate_eq`,
  `gaussSeidelMatrix_transpose_mulVec_gsLower_last`,
  `span_gsLower_last_le_ker_inv_sub_gsDowndate`: Gramian nullspace identity
  `ker(G⁻¹ - D_m) = ker((M ^ m)ᵀ)` and unconditional inclusion of `span(Lᵀ e_d)` for all SPD `G`
  and `m ≥ 1`.
* `Papers.arxiv_2410_08796.range_gaussSeidelMatrix_transpose_eq`,
  `range_transpose_gsStrictUpper_eq_iff`, `rank_transpose_gsStrictUpper_of_superdiag_nonzero`,
  `prop_gs_properties_one`, `prop_gs_properties`, `prop_gs_properties_of_superdiag_nonzero`:
  repaired rank `d - 1` and 1-dimensional nullspace `span(Lᵀ e_d)` characterization for `m = 1`
  and all `m ≥ 1`.
* `Papers.arxiv_2410_08796.counterexample_prop_gs_properties_m_one`,
  `gsTridiagCounterexample`, `counterexample_prop_gs_properties_m_two`: GP-Gramian SPD
  counterexamples (`G = gramian k X σ` on `𝒟 = ℝ` with `Matrix.IsStrictlyPosDef k`, injective `X`,
  and `0 < σ`) demonstrating sharpness of the superdiagonal/rank condition at `m = 1` and
  top-right coupling `G 0 (Fin.last n) ≠ 0` at `m = 2`.
* `Papers.arxiv_2410_08796.gsDiagSqrt`, `cagpGsZ`, `cagpGsZtilde`, `cagpGsVec`, `cagpPlsGs`,
  `cagpPlsGs_eq`, `cagpAlgorithm_cagpPlsGs_eq`, `isStronglyCalibrated_cagp_gs`: iterative
  `CAGP-GS` factorized downdate algorithm, algebraic equivalence with `(V v_m, V D_m Vᵀ)`, and
  end-to-end strong calibration.
* `Papers.arxiv_2410_08796.exists_cagp_gs_calibrated_fin_three_witness`: joint non-vacuity
  witness on `𝒟 = ℝ`, `ι = Fin 3`, `κ = Fin 2` using `squaredExpKernel 1 1` to simultaneously
  realize `Matrix.IsStrictlyPosDef k`, the GP observation model, positive-definite CAGP
  covariance, strong calibration of `CAGP-GS`, cross-covariance compatibility, and rank-`2`
  Gauss–Seidel error covariance for every `m ≥ 1`.

## Source correspondence
* `main.tex` and `supplement.tex` (`arXiv:2410.08796v2`):
  * `\label{prop:gs_properties}` (`main.tex:393-395`, `supplement.tex:367-389`):
    `ker_inv_sub_gsDowndate_eq`, `span_gsLower_last_le_ker_inv_sub_gsDowndate`,
    `range_gaussSeidelMatrix_transpose_eq`, `range_transpose_gsStrictUpper_eq_iff`,
    `prop_gs_properties_one`, `prop_gs_properties`, `prop_gs_properties_of_superdiag_nonzero`.
  * `\label{alg:downdate_gs}` (`main.tex:400-416`): `gsDiagSqrt`, `cagpGsZ`, `cagpGsZtilde`,
    `cagpGsVec`, `cagpPlsGs`, `cagpGsVec_eq_gsMean`, `cagpGsZ_eq`,
    `cagpGsZtilde_transpose_mul_self`, `cagpPlsGs_eq`, `cagpAlgorithm_cagpPlsGs_eq`,
    `isStronglyCalibrated_cagp_gs`.

## Formalization Notes
* Statement discrepancy on `\label{prop:gs_properties}` (`main.tex:393-395`,
  `supplement.tex:371-388` in `arXiv:2410.08796v2`): while `span(Lᵀ e_d) ≤ ker(G⁻¹ - D_m)` and
  `rank(G⁻¹ - D_m) ≤ d - 1` hold unconditionally for every SPD matrix on `d = n + 1 ≥ 1` points
  and `m ≥ 1` (`span_gsLower_last_le_ker_inv_sub_gsDowndate`), exact equality `rank(G⁻¹ - D_m) =
  d - 1` and `ker(G⁻¹ - D_m) = span(Lᵀ e_d)` require `d ≥ 1`, `(gsStrictUpper G)ᵀ.rank = d - 1`
  (implied by nonvanishing superdiagonal `∀ i : Fin n, G i.castSucc i.succ ≠ 0`) already at
  `m = 1`, and top-right coupling `G 0 (Fin.last n) ≠ 0` for `m ≥ 2` so that the first coordinate
  of `Lᵀ e_d` is nonzero (`supplement.tex:384`). Both failure modes occur for genuine GP Gramians
  `G = gramian k X σ` of strictly positive-definite kernels `k` on distinct training sites in `ℝ`
  with `0 < σ` (`counterexample_prop_gs_properties_m_one` and
  `counterexample_prop_gs_properties_m_two`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2410_08796

/-! ### 1. Gramian Kernel Equivalence and Universal Nullspace Inclusion -/

section GramianKernelAndInclusion

private lemma rank_eq_finrank_range_toLin' {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : A.rank = Module.finrank ℝ (LinearMap.range A.toLin') := by
  rw [Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun ℝ α) (Pi.basisFun ℝ β),
    Matrix.toLin_eq_toLin']
private lemma transpose_inv_mul_transpose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : IsUnit L) : L⁻¹ᵀ * Lᵀ = 1 ∧ Lᵀ * L⁻¹ᵀ = 1 := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  exact ⟨by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hdet, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hdet, Matrix.transpose_one]⟩

/-- **Gramian nullspace equivalence**: for positive-definite `G` and any iteration count `m : ℕ`,
the nullspace of `G⁻¹ - gsDowndate G m` coincides with `ker((G.gaussSeidelMatrix ^ m)ᵀ)`. -/
theorem ker_inv_sub_gsDowndate_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ) :
    LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' =
      LinearMap.ker ((G.gaussSeidelMatrix ^ m)ᵀ).toLin' := by
  ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply,
    ← psimCov_gaussSeidel_eq hG m, psimCov_def]
  set M : Matrix ι ι ℝ := G.gaussSeidelMatrix ^ m
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  set w : ι → ℝ := Mᵀ *ᵥ v
  have hquad : w ⬝ᵥ (G⁻¹ *ᵥ w) = 0 := by
    have h0 : v ⬝ᵥ ((M * G⁻¹ * Mᵀ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at h0; exact h0
  by_contra hw
  have hpos : 0 < w ⬝ᵥ (G⁻¹ *ᵥ w) := by
    simpa only [star_trivial] using hG.inv.dotProduct_mulVec_pos hw
  linarith

/-- The last standard basis vector lies in the kernel of `(gsStrictUpper G)ᵀ`. -/
theorem gsStrictUpper_transpose_mulVec_last {n : ℕ}
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (gsStrictUpper G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ) = 0 := by
  ext i; simp [gsStrictUpper_apply, not_lt_of_ge (Fin.le_last i)]
/-- For positive-definite `G`, `(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) 1` lies in
`ker((G.gaussSeidelMatrix)ᵀ)`. -/
theorem gaussSeidelMatrix_transpose_mulVec_gsLower_last {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef) :
    (G.gaussSeidelMatrix)ᵀ *ᵥ ((gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
  obtain ⟨hLinvL, -⟩ := transpose_inv_mul_transpose_of_isUnit (isUnit_gsLower_of_posDef hG)
  rw [gaussSeidelMatrix_eq_neg_inv_mul G, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (gsStrictUpper G)ᵀ (gsLower G)⁻¹ᵀ (gsLower G)ᵀ, hLinvL, Matrix.mul_one,
    gsStrictUpper_transpose_mulVec_last, neg_zero]
/-- For positive-definite `G` and `m ≥ 1`, `(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) 1` lies in
`ker((G.gaussSeidelMatrix ^ m)ᵀ)`. -/
theorem gaussSeidelMatrix_pow_transpose_mulVec_gsLower_last {n m : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef) (hm : 1 ≤ m) :
    ((G.gaussSeidelMatrix ^ m)ᵀ) *ᵥ ((gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ' G.gaussSeidelMatrix k, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    gaussSeidelMatrix_transpose_mulVec_gsLower_last hG, Matrix.mulVec_zero]
/-- Nonvanishing of `(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) 1` for positive-definite `G`. -/
theorem gsLower_transpose_mulVec_last_ne_zero {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef) :
    (gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ) ≠ 0 := by
  obtain ⟨hLinvL, -⟩ := transpose_inv_mul_transpose_of_isUnit (isUnit_gsLower_of_posDef hG)
  intro h0
  have he : (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) = 0 := by
    rw [← Matrix.one_mulVec (Pi.single (Fin.last n) (1 : ℝ)), ← hLinvL,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  exact one_ne_zero
    (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun he (Fin.last n))

/-- **Universal nullspace inclusion and rank bound**: for every positive-definite
`(n + 1) × (n + 1)` matrix `G` and every `m ≥ 1`, `span ℝ {(gsLower G)ᵀ *ᵥ e_{last}}` is a
nonzero subspace of `ker(G⁻¹ - gsDowndate G m)`, so `(G⁻¹ - gsDowndate G m).rank ≤ n` and
`G⁻¹ - gsDowndate G m` is not positive definite. -/
theorem span_gsLower_last_le_ker_inv_sub_gsDowndate {n m : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef) (hm : 1 ≤ m) :
    Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ≤
        LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' ∧
      (gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ) ≠ 0 ∧
      (G⁻¹ - gsDowndate G m).rank ≤ n ∧ ¬ (G⁻¹ - gsDowndate G m).PosDef := by
  set w₀ : Fin (n + 1) → ℝ := (gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)
  have hw₀_ne : w₀ ≠ 0 := gsLower_transpose_mulVec_last_ne_zero hG
  have hw₀_ker : w₀ ∈ LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' := by
    rw [ker_inv_sub_gsDowndate_eq hG m, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact gaussSeidelMatrix_pow_transpose_mulVec_gsLower_last hG hm
  have hspan_le : Submodule.span ℝ {w₀} ≤ LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_ker)
  have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker (G⁻¹ - gsDowndate G m).toLin') :=
    calc 1 = Module.finrank ℝ (Submodule.span ℝ {w₀}) := (finrank_span_singleton hw₀_ne).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker (G⁻¹ - gsDowndate G m).toLin') :=
        Submodule.finrank_mono hspan_le
  have hrn := LinearMap.finrank_range_add_finrank_ker (G⁻¹ - gsDowndate G m).toLin'
  rw [Module.finrank_fin_fun, ← rank_eq_finrank_range_toLin'] at hrn
  refine ⟨hspan_le, hw₀_ne, by omega, fun hpd ↦ ?_⟩
  have hpos : 0 < w₀ ⬝ᵥ ((G⁻¹ - gsDowndate G m) *ᵥ w₀) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hw₀_ne
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw₀_ker
  rw [hw₀_ker, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

end GramianKernelAndInclusion

/-! ### 2. Repaired Rank and Nullspace Characterization for Forward Gauss–Seidel -/

section GsRankAndNullspace

/-- For positive-definite `G`, right-multiplying by `-(gsLower G)⁻¹ᵀ` preserves range and rank:
`range(Mᵀ) = range(Uᵀ)` and `rank(Mᵀ) = rank(Uᵀ)`. -/
theorem range_gaussSeidelMatrix_transpose_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' = LinearMap.range (gsStrictUpper G)ᵀ.toLin' ∧
      (G.gaussSeidelMatrix)ᵀ.rank = (gsStrictUpper G)ᵀ.rank := by
  obtain ⟨hLinvL, -⟩ := transpose_inv_mul_transpose_of_isUnit (isUnit_gsLower_of_posDef hG)
  have hfac : (G.gaussSeidelMatrix)ᵀ = (gsStrictUpper G)ᵀ * (-(gsLower G)⁻¹ᵀ) := by
    rw [gaussSeidelMatrix_eq_neg_inv_mul G, Matrix.transpose_mul, Matrix.transpose_neg]
  have hsurj : Function.Surjective (-(gsLower G)⁻¹ᵀ).toLin' := fun u ↦
    ⟨-((gsLower G)ᵀ *ᵥ u), by
      rw [Matrix.toLin'_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg,
        Matrix.mulVec_mulVec, hLinvL, Matrix.one_mulVec]⟩
  have hrange : LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' =
      LinearMap.range (gsStrictUpper G)ᵀ.toLin' := by
    rw [hfac, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]
  exact ⟨hrange, by rw [rank_eq_finrank_range_toLin', rank_eq_finrank_range_toLin', hrange]⟩
@[simp] theorem gsStrictUpper_transpose_mulVec_zero {n : ℕ}
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (w : Fin (n + 1) → ℝ) :
    ((gsStrictUpper G)ᵀ *ᵥ w) 0 = 0 := by simp [Matrix.mulVec, dotProduct, gsStrictUpper_apply]
/-- The hyperplane `{u : Fin (n + 1) → ℝ | u 0 = 0}` coincides with the span of `e_1, …, e_n`. -/
theorem ker_proj_zero_eq_span_succ (n : ℕ) :
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) =
      Submodule.span ℝ
        (Set.range fun i : Fin n ↦ (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ)) := by
  apply le_antisymm
  · intro u hu; rw [LinearMap.mem_ker, LinearMap.proj_apply] at hu
    have hexp : u = ∑ i : Fin n, u i.succ • (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ) := by
      ext j; refine Fin.cases (by simp [hu]) (fun i ↦ ?_) j
      simp [Finset.sum_apply, Pi.single_apply, Fin.succ_inj]
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (u i.succ) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp [LinearMap.mem_ker]
private lemma finrank_ker_proj_zero (n : ℕ) :
    Module.finrank ℝ
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)) = n := by
  have hsurj : Function.Surjective
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) := fun c ↦
    ⟨Pi.single 0 c, by simp⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrn; omega

/-- Range inclusion `range((gsStrictUpper G)ᵀ) ≤ ker(proj 0)` and rank bound
`(gsStrictUpper G)ᵀ.rank ≤ n` on `Fin (n + 1)`. -/
theorem range_transpose_gsStrictUpper_le {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    LinearMap.range (gsStrictUpper G)ᵀ.toLin' ≤
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) ∧
      (gsStrictUpper G)ᵀ.rank ≤ n := by
  have hle : LinearMap.range (gsStrictUpper G)ᵀ.toLin' ≤
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) := by
    rintro _ ⟨w, rfl⟩; simp [LinearMap.mem_ker, Matrix.toLin'_apply]
  refine ⟨hle, calc (gsStrictUpper G)ᵀ.rank
      = Module.finrank ℝ (LinearMap.range (gsStrictUpper G)ᵀ.toLin') :=
        rank_eq_finrank_range_toLin' _
    _ ≤ Module.finrank ℝ
          (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)) :=
        Submodule.finrank_mono hle
    _ = n := finrank_ker_proj_zero n⟩
/-- Sharp characterization: `(gsStrictUpper G)ᵀ.rank = n` iff `range((gsStrictUpper G)ᵀ) =
ker(proj 0)`. -/
theorem range_transpose_gsStrictUpper_eq_iff {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (gsStrictUpper G)ᵀ.rank = n ↔
      LinearMap.range (gsStrictUpper G)ᵀ.toLin' =
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) := by
  refine ⟨fun hrank ↦ Submodule.eq_of_le_of_finrank_eq (range_transpose_gsStrictUpper_le G).1 ?_,
    fun hrange ↦ by rw [rank_eq_finrank_range_toLin', hrange, finrank_ker_proj_zero]⟩
  rw [← rank_eq_finrank_range_toLin', hrank, finrank_ker_proj_zero]
/-- Nonvanishing superdiagonal `∀ i : Fin n, G i.castSucc i.succ ≠ 0` implies
`(gsStrictUpper G)ᵀ.rank = n` and `range((gsStrictUpper G)ᵀ) = ker(proj 0)`. -/
theorem rank_transpose_gsStrictUpper_of_superdiag_nonzero {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hsuper : ∀ i : Fin n, G i.castSucc i.succ ≠ 0) :
    (gsStrictUpper G)ᵀ.rank = n ∧
      LinearMap.range (gsStrictUpper G)ᵀ.toLin' =
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) := by
  let B : Matrix (Fin n) (Fin n) ℝ := (gsStrictUpper G)ᵀ.submatrix Fin.succ Fin.castSucc
  have hB_low : B.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    simp [B, gsStrictUpper_apply, not_lt_of_ge (Fin.succ_le_castSucc_iff.mpr hij)]
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular B hB_low]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      simpa [B, gsStrictUpper_apply, Fin.castSucc_lt_succ] using hsuper i
  have hB_rank : B.rank = n := by simpa using Matrix.rank_of_det_ne_zero hB_det
  have hrank : (gsStrictUpper G)ᵀ.rank = n := le_antisymm (range_transpose_gsStrictUpper_le G).2
    (calc n = B.rank := hB_rank.symm
      _ ≤ (gsStrictUpper G)ᵀ.rank :=
        Matrix.rank_submatrix_le (gsStrictUpper G)ᵀ Fin.succ Fin.castSucc)
  exact ⟨hrank, (range_transpose_gsStrictUpper_eq_iff G).mp hrank⟩
/-- First coordinate of `(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) 1` equals `G 0 (Fin.last n)` for
symmetric `G`. -/
theorem gsLower_transpose_mulVec_last_zero {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.IsSymm) :
    ((gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)) 0 = G 0 (Fin.last n) := by
  simp [gsLower_apply, hG.apply (Fin.last n) 0]

/-- **Single-step Gauss–Seidel rank and nullspace theorem (`m = 1`)**: for positive-definite
`G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with `(gsStrictUpper G)ᵀ.rank = n`, the range of `Mᵀ`
is `{u | u 0 = 0}`, the nullspace of both `Mᵀ` and `G⁻¹ - gsDowndate G 1` equals
`span ℝ {(gsLower G)ᵀ *ᵥ e_{last}}`, and `(G⁻¹ - gsDowndate G 1).rank = n`. -/
theorem prop_gs_properties_one {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) (hrank : (gsStrictUpper G)ᵀ.rank = n) :
    LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' =
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) ∧
      LinearMap.ker (G.gaussSeidelMatrix)ᵀ.toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      LinearMap.ker (G⁻¹ - gsDowndate G 1).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      (G⁻¹ - gsDowndate G 1).rank = n := by
  obtain ⟨hrange_M, hrank_M⟩ := range_gaussSeidelMatrix_transpose_eq hG
  have hrange_U := (range_transpose_gsStrictUpper_eq_iff G).mp hrank
  obtain ⟨hspan_le, hw₀_ne, -, -⟩ := span_gsLower_last_le_ker_inv_sub_gsDowndate hG (le_refl 1)
  have hker1 := ker_inv_sub_gsDowndate_eq hG 1; rw [pow_one] at hker1
  have hrn_M := LinearMap.finrank_range_add_finrank_ker (G.gaussSeidelMatrix)ᵀ.toLin'
  rw [← rank_eq_finrank_range_toLin', hrank_M, hrank, Module.finrank_fin_fun] at hrn_M
  have hker_M_dim : Module.finrank ℝ (LinearMap.ker (G.gaussSeidelMatrix)ᵀ.toLin') = 1 := by omega
  have hker_M : LinearMap.ker (G.gaussSeidelMatrix)ᵀ.toLin' =
      Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} :=
    (Submodule.eq_of_le_of_finrank_eq (hker1 ▸ hspan_le)
      ((finrank_span_singleton hw₀_ne).trans hker_M_dim.symm)).symm
  have hrn_C1 := LinearMap.finrank_range_add_finrank_ker (G⁻¹ - gsDowndate G 1).toLin'
  rw [← rank_eq_finrank_range_toLin', hker1, hker_M_dim, Module.finrank_fin_fun] at hrn_C1
  exact ⟨hrange_M.trans hrange_U, hker_M, hker1.trans hker_M, by omega⟩
/-- Entrywise superdiagonal specialization of `prop_gs_properties_one`. -/
theorem prop_gs_properties_one_of_superdiag_nonzero {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (hsuper : ∀ i : Fin n, G i.castSucc i.succ ≠ 0) :
    LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' =
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) ∧
      LinearMap.ker (G.gaussSeidelMatrix)ᵀ.toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      LinearMap.ker (G⁻¹ - gsDowndate G 1).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      (G⁻¹ - gsDowndate G 1).rank = n :=
  prop_gs_properties_one hG (rank_transpose_gsStrictUpper_of_superdiag_nonzero hsuper).1

/-- **Multi-step Gauss–Seidel rank and nullspace theorem (`m ≥ 1`)**: for positive-definite
`G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` with `(gsStrictUpper G)ᵀ.rank = n` and top-right
coupling `G 0 (Fin.last n) ≠ 0`, for every `m ≥ 1` the nullspace of both
`(G.gaussSeidelMatrix ^ m)ᵀ` and `G⁻¹ - gsDowndate G m` equals
`span ℝ {(gsLower G)ᵀ *ᵥ e_{last}}`, and `(G⁻¹ - gsDowndate G m).rank = n`. -/
theorem prop_gs_properties {n m : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (hrank : (gsStrictUpper G)ᵀ.rank = n) (hcorner : G 0 (Fin.last n) ≠ 0) (hm : 1 ≤ m) :
    LinearMap.ker ((G.gaussSeidelMatrix ^ m)ᵀ).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      (G⁻¹ - gsDowndate G m).rank = n := by
  obtain ⟨hrange_M, hker_M, -, -⟩ := prop_gs_properties_one hG hrank
  set w₀ : Fin (n + 1) → ℝ := (gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)
  have hw₀_zero : w₀ 0 = G 0 (Fin.last n) :=
    gsLower_transpose_mulVec_last_zero hG.isHermitian.isSymm
  have hw₀_ne : w₀ ≠ 0 := gsLower_transpose_mulVec_last_ne_zero hG
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  have hker_pow : LinearMap.ker ((G.gaussSeidelMatrix ^ (k + 1))ᵀ).toLin' =
      Submodule.span ℝ {w₀} := by
    induction k with
    | zero => simpa using hker_M
    | succ k ih =>
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, pow_succ' G.gaussSeidelMatrix (k + 1),
          Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hv
        have hMv_mem : (G.gaussSeidelMatrix)ᵀ *ᵥ v ∈ Submodule.span ℝ {w₀} := by
          rw [← ih, LinearMap.mem_ker, Matrix.toLin'_apply]; exact hv
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hMv_mem
        have hMv_zero : ((G.gaussSeidelMatrix)ᵀ *ᵥ v) 0 = 0 := by
          have hmem_range : (G.gaussSeidelMatrix)ᵀ *ᵥ v ∈
              LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' := ⟨v, rfl⟩
          rw [hrange_M, LinearMap.mem_ker, LinearMap.proj_apply] at hmem_range; exact hmem_range
        have hα0 : α = 0 := by
          have hc0 := congrFun hα 0
          rw [Pi.smul_apply, smul_eq_mul, hw₀_zero, hMv_zero] at hc0
          exact (mul_eq_zero.mp hc0).resolve_right hcorner
        rw [← hker_M, LinearMap.mem_ker, Matrix.toLin'_apply, ← hα, hα0, zero_smul]
      · rw [← ker_inv_sub_gsDowndate_eq hG (k + 2)]
        exact (span_gsLower_last_le_ker_inv_sub_gsDowndate hG (by omega : 1 ≤ k + 2)).1
  have hker_C : LinearMap.ker (G⁻¹ - gsDowndate G (k + 1)).toLin' = Submodule.span ℝ {w₀} :=
    (ker_inv_sub_gsDowndate_eq hG (k + 1)).trans hker_pow
  have hrn := LinearMap.finrank_range_add_finrank_ker (G⁻¹ - gsDowndate G (k + 1)).toLin'
  rw [← rank_eq_finrank_range_toLin', hker_C, finrank_span_singleton hw₀_ne,
    Module.finrank_fin_fun] at hrn
  exact ⟨hker_pow, hker_C, by omega⟩
/-- Concrete entrywise corollary: when `G` is positive definite with nonvanishing superdiagonal
`∀ i : Fin n, G i.castSucc i.succ ≠ 0` and top-right coupling `G 0 (Fin.last n) ≠ 0`, the rank of
`G⁻¹ - gsDowndate G m` is `n` and its nullspace is `span ℝ {(gsLower G)ᵀ *ᵥ e_{last}}` for all
`m ≥ 1`. -/
theorem prop_gs_properties_of_superdiag_nonzero {n m : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (hsuper : ∀ i : Fin n, G i.castSucc i.succ ≠ 0) (hcorner : G 0 (Fin.last n) ≠ 0)
    (hm : 1 ≤ m) :
    LinearMap.ker ((G.gaussSeidelMatrix ^ m)ᵀ).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' =
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last n) (1 : ℝ)} ∧
      (G⁻¹ - gsDowndate G m).rank = n :=
  prop_gs_properties hG (rank_transpose_gsStrictUpper_of_superdiag_nonzero hsuper).1 hcorner hm

end GsRankAndNullspace

/-! ### 3. GP-Gramian Counterexamples Demonstrating Hypothesis Sharpness -/

section GsCounterexamples

/-- **GP-Gramian counterexample at `m = 1` without superdiagonal coupling**: there exist a
strictly positive-definite covariance kernel `k : ℝ → ℝ → ℝ`, distinct training sites
`X : Fin 2 → ℝ`, and `0 < σ` such that `G = gramian k X σ` is positive definite, yet
`gsDowndate G 1 = G⁻¹`, `G⁻¹ - gsDowndate G 1 = 0`, `(G⁻¹ - gsDowndate G 1).rank = 0 ≠ 1`, and
`ker(G⁻¹ - gsDowndate G 1)` is strictly larger than
`span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 1) 1}`. -/
theorem counterexample_prop_gs_properties_m_one :
    ∃ (k : ℝ → ℝ → ℝ) (X : Fin 2 → ℝ) (σ : ℝ),
      Matrix.IsStrictlyPosDef k ∧ IsCovarianceKernel k ∧ Function.Injective X ∧ 0 < σ ∧
      let G : Matrix (Fin 2) (Fin 2) ℝ := gramian k X σ
      G.PosDef ∧ gsDowndate G 1 = G⁻¹ ∧ G⁻¹ - gsDowndate G 1 = 0 ∧
        (G⁻¹ - gsDowndate G 1).rank = 0 ∧ (G⁻¹ - gsDowndate G 1).rank ≠ 1 ∧
        LinearMap.ker (G⁻¹ - gsDowndate G 1).toLin' ≠
          Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 1) (1 : ℝ)} := by
  classical
  let k : ℝ → ℝ → ℝ := (1 : Matrix ℝ ℝ ℝ)
  let X : Fin 2 → ℝ := ![0, 1]
  let σ : ℝ := 1
  have hk_strict : Matrix.IsStrictlyPosDef k := Matrix.isStrictlyPosDef_one
  have hk : IsCovarianceKernel k :=
    fun I ↦ (hk_strict.posDef_submatrix Subtype.val_injective).posSemidef
  have hX : Function.Injective X := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [X] at hij
  set G : Matrix (Fin 2) (Fin 2) ℝ := gramian k X σ
  have hG : G.PosDef := posDef_gramian hk X one_ne_zero
  have hG_eq : G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    dsimp only [G]
    rw [gramian_apply, gramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [k, X, σ] <;> norm_num
  have hGinv : G⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hG_eq]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hL : gsLower G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG_eq, gsLower_apply]
  have hdiag : G.diagPart = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG_eq]
  have hLinv : (gsLower G)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hL, ← hG_eq, hGinv]
  have hD1 : gsDowndate G 1 = G⁻¹ := by
    rw [gsDowndate_one hG, hLinv, hdiag, hGinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hsub : G⁻¹ - gsDowndate G 1 = 0 := by rw [hD1, sub_self]
  have hker_ne : LinearMap.ker (G⁻¹ - gsDowndate G 1).toLin' ≠
      Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 1) (1 : ℝ)} := fun heq ↦ by
    have hmem : Pi.single (0 : Fin 2) (1 : ℝ) ∈
        Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 1) (1 : ℝ)} := by
      rw [← heq, hsub, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.zero_mulVec]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 := congrFun hc 0
    rw [hL] at hc0
    simp [Fin.last] at hc0
  exact ⟨k, X, σ, hk_strict, hk, hX, zero_lt_one, hG, hD1, hsub,
    by rw [hsub, Matrix.rank_zero], by rw [hsub, Matrix.rank_zero]; omega, hker_ne⟩

/-- Tridiagonal `3 × 3` symmetric positive-definite matrix with entries `2` on the diagonal, `1`
on the first sub- and super-diagonals, and `0` in the `(0, 2)` and `(2, 0)` corners. -/
@[expose] def gsTridiagCounterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
private lemma posDef_gsTridiagCounterexample : gsTridiagCounterexample.PosDef := by
  have hherm : gsTridiagCounterexample.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gsTridiagCounterexample]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hquad : x ⬝ᵥ (gsTridiagCounterexample *ᵥ x) =
      x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, gsTridiagCounterexample,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [star_trivial, hquad]; by_contra hle; push Not at hle
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)])
  have h01 : x 0 + x 1 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)])
  have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)])
  have h1 : x 1 = 0 := by linarith
  apply hx; ext i; fin_cases i <;> assumption

private def tridiagEmbed (x : ℝ) : Option (Fin 3) := by
  classical
  exact if x = 0 then some 0 else if x = 1 then some 1 else if x = 2 then some 2 else none

private def tridiagBaseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![7 / 4, 1, 0], ![1, 7 / 4, 1], ![0, 1, 7 / 4]]

private def tridiagBaseKernel (x y : ℝ) : ℝ := by
  classical
  exact match tridiagEmbed x, tridiagEmbed y with
  | some a, some b => tridiagBaseMatrix a b
  | none, none => if x = y then 1 else 0
  | _, _ => 0

private lemma tridiagEmbed_grid (i : Fin 3) : tridiagEmbed (![0, 1, 2] i) = some i := by
  fin_cases i <;> norm_num [tridiagEmbed]

private lemma tridiagEmbed_eq_some_inj {x y : ℝ} {a : Fin 3}
    (hx : tridiagEmbed x = some a) (hy : tridiagEmbed y = some a) : x = y := by
  fin_cases a <;> dsimp [tridiagEmbed] at hx hy <;>
    split_ifs at hx <;> split_ifs at hy <;> simp_all

private lemma tridiagBaseMatrix_quad_eq (d : Fin 3 → ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, d a * tridiagBaseMatrix a b * d b =
      (1 / 4) * d 0 ^ 2 + (3 / 2) * (d 0 + (2 / 3) * d 1) ^ 2 + (5 / 12) * d 1 ^ 2 +
        (3 / 2) * (d 2 + (2 / 3) * d 1) ^ 2 + (1 / 4) * d 2 ^ 2 := by
  simp only [Fin.sum_univ_three, tridiagBaseMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma isStrictlyPosDef_tridiagBaseKernel : Matrix.IsStrictlyPosDef tridiagBaseKernel := by
  classical
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · rw [RCLike.conj_to_real]
    dsimp [tridiagBaseKernel]
    cases tridiagEmbed x with
    | none =>
      cases tridiagEmbed y with
      | none => simp [eq_comm]
      | some b => rfl
    | some a =>
      cases tridiagEmbed y with
      | none => rfl
      | some b => fin_cases a <;> fin_cases b <;> norm_num [tridiagBaseMatrix]
  · let d : Fin 3 → ℝ := fun a ↦ ∑ i : Fin n, if tridiagEmbed (x i) = some a then c i else 0
    have hpt : ∀ i j : Fin n,
        c i * tridiagBaseKernel (x i) (x j) * c j =
          (∑ a : Fin 3, ∑ b : Fin 3,
            (if tridiagEmbed (x i) = some a then c i else 0) * tridiagBaseMatrix a b *
              (if tridiagEmbed (x j) = some b then c j else 0)) +
            (if tridiagEmbed (x i) = none ∧ i = j then c i ^ 2 else 0) := by
      intro i j
      dsimp [tridiagBaseKernel]
      cases hxi : tridiagEmbed (x i) with
      | none =>
        cases hxj : tridiagEmbed (x j) with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
            true_and, hx.eq_iff]
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        | some b =>
          have hij : i ≠ j := fun h ↦ by subst h; rw [hxi] at hxj; cases hxj
          simp [reduceCtorEq, hij]
      | some a =>
        cases hxj : tridiagEmbed (x j) with
        | none =>
          simp [reduceCtorEq]
        | some b =>
          rw [Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'.symm]),
            Fintype.sum_eq_single b (fun b' hb' ↦ by simp [hb'.symm])]
          simp
    have hsum_eq :
        ∑ i : Fin n, ∑ j : Fin n,
            (starRingEnd ℝ) (c i) * tridiagBaseKernel (x i) (x j) * c j =
          (∑ a : Fin 3, ∑ b : Fin 3, d a * tridiagBaseMatrix a b * d b) +
            ∑ i : Fin n, if tridiagEmbed (x i) = none then c i ^ 2 else 0 := by
      simp_rw [RCLike.conj_to_real, hpt, Finset.sum_add_distrib]
      congr 1
      · trans ∑ i : Fin n, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin n,
            (if tridiagEmbed (x i) = some a then c i else 0) * tridiagBaseMatrix a b *
              (if tridiagEmbed (x j) = some b then c j else 0)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [d]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
        simp
    rw [hsum_eq, tridiagBaseMatrix_quad_eq]
    have hrest_nn : 0 ≤ ∑ i : Fin n, if tridiagEmbed (x i) = none then c i ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    cases hxi₀ : tridiagEmbed (x i₀) with
    | none =>
      have hpos_i₀ : 0 < ∑ i : Fin n, if tridiagEmbed (x i) = none then c i ^ 2 else 0 := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin n ↦ if tridiagEmbed (x i) = none then c i ^ 2 else 0)
          (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
        simp only [hxi₀, ↓reduceIte] at hle
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle
      linarith [sq_nonneg (d 0), sq_nonneg (d 0 + (2 / 3) * d 1), sq_nonneg (d 1),
        sq_nonneg (d 2 + (2 / 3) * d 1), sq_nonneg (d 2)]
    | some a =>
      have hda : d a = c i₀ := by
        dsimp only [d]
        rw [Fintype.sum_eq_single i₀]
        · simp [hxi₀]
        · intro i hi
          have hne : tridiagEmbed (x i) ≠ some a := fun heq ↦
            hi (hx (tridiagEmbed_eq_some_inj heq hxi₀))
          simp [hne]
      have hda_pos : 0 < d a ^ 2 := by rw [hda]; exact sq_pos_of_ne_zero hi₀
      fin_cases a <;>
        (dsimp at hda_pos;
          linarith [hda_pos, hrest_nn, sq_nonneg (d 0), sq_nonneg (d 0 + (2 / 3) * d 1),
            sq_nonneg (d 1), sq_nonneg (d 2 + (2 / 3) * d 1), sq_nonneg (d 2)])

/-- **GP-Gramian counterexample at `m = 2` without top-right coupling**: there exist a strictly
positive-definite covariance kernel `k : ℝ → ℝ → ℝ`, distinct training sites `X : Fin 3 → ℝ`, and
`0 < σ` whose GP Gramian `G = gramian k X σ = gsTridiagCounterexample` is positive definite with
nonvanishing superdiagonal, so at `m = 1` its Gauss–Seidel error covariance `G⁻¹ - gsDowndate G 1`
has rank `2` and nullspace `span ℝ {(gsLower G)ᵀ *ᵥ e_2}`, yet `G 0 2 = 0` causes
`(G⁻¹ - gsDowndate G 2).rank = 1 ≠ 2` and strictly enlarges `ker(G⁻¹ - gsDowndate G 2)`. -/
theorem counterexample_prop_gs_properties_m_two :
    ∃ (k : ℝ → ℝ → ℝ) (X : Fin 3 → ℝ) (σ : ℝ),
      Matrix.IsStrictlyPosDef k ∧ IsCovarianceKernel k ∧ Function.Injective X ∧ 0 < σ ∧
      gramian k X σ = gsTridiagCounterexample ∧
      let G := gramian k X σ
      G.PosDef ∧ (∀ i : Fin 2, G i.castSucc i.succ ≠ 0) ∧ G 0 (Fin.last 2) = 0 ∧
        (G⁻¹ - gsDowndate G 1).rank = 2 ∧
        LinearMap.ker (G⁻¹ - gsDowndate G 1).toLin' =
          Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 2) (1 : ℝ)} ∧
        (G⁻¹ - gsDowndate G 2).rank = 1 ∧ (G⁻¹ - gsDowndate G 2).rank ≠ 2 ∧
        LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' ≠
          Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 2) (1 : ℝ)} := by
  let k : ℝ → ℝ → ℝ := tridiagBaseKernel
  let X : Fin 3 → ℝ := ![0, 1, 2]
  let σ : ℝ := 1 / 2
  have hk_strict : Matrix.IsStrictlyPosDef k := isStrictlyPosDef_tridiagBaseKernel
  have hk : IsCovarianceKernel k :=
    fun I ↦ (hk_strict.posDef_submatrix Subtype.val_injective).posSemidef
  have hX : Function.Injective X := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [X] at hij
  have hgram : gramian k X σ = gsTridiagCounterexample := by
    ext i j
    have hi : tridiagEmbed (X i) = some i := tridiagEmbed_grid i
    have hj : tridiagEmbed (X j) = some j := tridiagEmbed_grid j
    rw [gramian_apply, gramMatrix_apply]
    dsimp only [k, tridiagBaseKernel]
    rw [hi, hj]
    fin_cases i <;> fin_cases j <;>
      norm_num [tridiagBaseMatrix, gsTridiagCounterexample, σ]
  let G := gsTridiagCounterexample
  have hG : G.PosDef := posDef_gsTridiagCounterexample
  have hsuper : ∀ i : Fin 2, G i.castSucc i.succ ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [G, gsTridiagCounterexample]
  have hcorner : G 0 (Fin.last 2) = 0 := rfl
  obtain ⟨hrange_M, hker_M, hker_1, hrank_1⟩ :=
    prop_gs_properties_one_of_superdiag_nonzero hG hsuper
  set w₀ : Fin 3 → ℝ := (gsLower G)ᵀ *ᵥ Pi.single (Fin.last 2) (1 : ℝ)
  have hw₀_ne : w₀ ≠ 0 := gsLower_transpose_mulVec_last_ne_zero hG
  have hw₀_in_range : w₀ ∈ LinearMap.range (G.gaussSeidelMatrix)ᵀ.toLin' := by
    rw [hrange_M, LinearMap.mem_ker, LinearMap.proj_apply]
    exact (gsLower_transpose_mulVec_last_zero hG.isHermitian.isSymm).trans hcorner
  obtain ⟨w₁, hw₁⟩ := hw₀_in_range; rw [Matrix.toLin'_apply] at hw₁
  have hw₁_ker2 : w₁ ∈ LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' := by
    rw [ker_inv_sub_gsDowndate_eq hG 2, LinearMap.mem_ker, Matrix.toLin'_apply, sq,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hw₁]
    exact gaussSeidelMatrix_transpose_mulVec_gsLower_last hG
  have hw₁_not_span : w₁ ∉ Submodule.span ℝ {w₀} := fun hmem ↦
    hw₀_ne (by rw [← hker_M, LinearMap.mem_ker, Matrix.toLin'_apply, hw₁] at hmem; exact hmem)
  have hker2_ne : LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' ≠ Submodule.span ℝ {w₀} :=
    fun heq ↦ hw₁_not_span (heq ▸ hw₁_ker2)
  have hspan_lt : Submodule.span ℝ {w₀} < LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' :=
    lt_of_le_of_ne (span_gsLower_last_le_ker_inv_sub_gsDowndate hG (by omega : 1 ≤ 2)).1
      hker2_ne.symm
  have hker2_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin') := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hspan_lt
    rw [finrank_span_singleton hw₀_ne] at hlt; omega
  obtain ⟨hLinvL, -⟩ := transpose_inv_mul_transpose_of_isUnit (isUnit_gsLower_of_posDef hG)
  let v : Fin 3 → ℝ := (gsLower G)ᵀ *ᵥ Pi.single (0 : Fin 3) (1 : ℝ)
  have hMv :
      (G.gaussSeidelMatrix)ᵀ *ᵥ v = -(gsStrictUpper G)ᵀ *ᵥ Pi.single (0 : Fin 3) (1 : ℝ) := by
    dsimp only [v]
    rw [gaussSeidelMatrix_eq_neg_inv_mul G, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (gsStrictUpper G)ᵀ (gsLower G)⁻¹ᵀ (gsLower G)ᵀ, hLinvL, Matrix.mul_one,
      ← Matrix.neg_mulVec]
  have hv_not_ker2 : v ∉ LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' := fun hv_mem ↦ by
    rw [ker_inv_sub_gsDowndate_eq hG 2, LinearMap.mem_ker, Matrix.toLin'_apply, sq,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hv_mem
    have hMv_span : (G.gaussSeidelMatrix)ᵀ *ᵥ v ∈ Submodule.span ℝ {w₀} := by
      rw [← hker_M, LinearMap.mem_ker, Matrix.toLin'_apply]; exact hv_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMv_span; rw [hMv] at hc
    have hc1 := congrFun hc 1; have hc2 := congrFun hc 2
    simp only [w₀, G, gsTridiagCounterexample, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, gsLower_apply,
      Fin.last] at hc1 hc2
    norm_num [Matrix.of_apply, gsStrictUpper_apply] at hc1 hc2; linarith
  have hker2_ne_top : LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin' ≠ ⊤ :=
    fun htop ↦ hv_not_ker2 (htop ▸ Submodule.mem_top)
  have hker2_lt_three : Module.finrank ℝ (LinearMap.ker (G⁻¹ - gsDowndate G 2).toLin') < 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hker2_ne_top
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (G⁻¹ - gsDowndate G 2).toLin'
  rw [← rank_eq_finrank_range_toLin', Module.finrank_fin_fun] at hrn2
  have hrank_2 : (G⁻¹ - gsDowndate G 2).rank = 1 := by omega
  have hrank_2_ne : (G⁻¹ - gsDowndate G 2).rank ≠ 2 := by omega
  refine ⟨k, X, σ, hk_strict, hk, hX, by norm_num [σ], hgram, ?_⟩
  dsimp only
  rw [hgram]
  exact ⟨hG, hsuper, hcorner, hrank_1, hker_1, hrank_2, hrank_2_ne, hker2_ne⟩

end GsCounterexamples

/-! ### 4. Iterative `CAGP-GS` Downdate Algorithm and End-to-End Strong Calibration -/

section CagpGsAlgorithm

/-- Diagonal square-root matrix `D_G^{1/2} = diag(√(G i i))` of a square matrix `G`. -/
@[expose] def gsDiagSqrt {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ √(G i i)
/-- Unfolding equation for `gsDiagSqrt`. -/
theorem gsDiagSqrt_def {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) :
    gsDiagSqrt G = Matrix.diagonal fun i ↦ √(G i i) := rfl
@[simp] theorem gsDiagSqrt_apply {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) (i j : ι) :
    gsDiagSqrt G i j = if i = j then √(G i i) else 0 :=
  Matrix.diagonal_apply (fun k ↦ √(G k k)) i j
@[simp] theorem gsDiagSqrt_transpose {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) :
    (gsDiagSqrt G)ᵀ = gsDiagSqrt G := Matrix.diagonal_transpose fun i ↦ √(G i i)
/-- Squaring `gsDiagSqrt G` recovers `G.diagPart` when `G` has nonnegative diagonal entries. -/
theorem gsDiagSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ G i i) : gsDiagSqrt G * gsDiagSqrt G = G.diagPart := by
  rw [gsDiagSqrt_def, Matrix.diagonal_mul_diagonal, Matrix.diagPart_def]
  congr 1; ext i; exact Real.mul_self_sqrt (hdiag i)

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [LinearOrder ι]

/-- Auxiliary matrix sequence `Z_i` (`0`-indexed for `1`-indexed `i = 1, …, m`) in `CAGP-GS`:
`Z_0 = L⁻¹ᵀ Vᵀ` and `Z_{i+1} = L⁻¹ᵀ Uᵀ Z_i`. -/
@[expose] def cagpGsZ (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) : ℕ → Matrix ι κ ℝ
  | 0 => (gsLower G)⁻¹ᵀ * Vᵀ
  | i + 1 => (gsLower G)⁻¹ᵀ * (gsStrictUpper G)ᵀ * cagpGsZ G V i
@[simp] theorem cagpGsZ_zero (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) :
    cagpGsZ G V 0 = (gsLower G)⁻¹ᵀ * Vᵀ := rfl
/-- One-step recurrence for `cagpGsZ`. -/
theorem cagpGsZ_succ (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) (i : ℕ) :
    cagpGsZ G V (i + 1) = (gsLower G)⁻¹ᵀ * (gsStrictUpper G)ᵀ * cagpGsZ G V i := rfl
/-- Scaled downdate factor `Z̃_i = D_G^{1/2} Z_i` in `CAGP-GS`. -/
@[expose] def cagpGsZtilde (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) (i : ℕ) : Matrix ι κ ℝ :=
  gsDiagSqrt G * cagpGsZ G V i
/-- Unfolding equation for `cagpGsZtilde`. -/
theorem cagpGsZtilde_def (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) (i : ℕ) :
    cagpGsZtilde G V i = gsDiagSqrt G * cagpGsZ G V i := rfl
/-- Iterative mean-vector sequence `v_i` (`0`-indexed for `1`-indexed `i = 1, …, m`) in `CAGP-GS`:
`v_0 = L⁻¹ b` and `v_{i+1} = L⁻¹ b - (L⁻¹ U) v_i`. -/
@[expose] def cagpGsVec (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => (gsLower G)⁻¹.toEuclideanLin b
  | i + 1 => (gsLower G)⁻¹.toEuclideanLin b -
      ((gsLower G)⁻¹ * gsStrictUpper G).toEuclideanLin (cagpGsVec G b i)
@[simp] theorem cagpGsVec_zero (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    cagpGsVec G b 0 = (gsLower G)⁻¹.toEuclideanLin b := rfl
/-- One-step recurrence for `cagpGsVec`. -/
theorem cagpGsVec_succ (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (i : ℕ) :
    cagpGsVec G b (i + 1) = (gsLower G)⁻¹.toEuclideanLin b -
      ((gsLower G)⁻¹ * gsStrictUpper G).toEuclideanLin (cagpGsVec G b i) := rfl
/-- Iterative `CAGP-GS` PLS subroutine `(G, b, V) ↦ (V v_m, ∑_{i=0}^{m-1} Z̃_iᵀ Z̃_i)`, returning
`(0, 0)` at `m = 0`. -/
@[expose] def cagpPlsGs :
    ℕ → Matrix ι ι ℝ → EuclideanSpace ℝ ι → Matrix κ ι ℝ →
      EuclideanSpace ℝ κ × Matrix κ κ ℝ
  | 0, _, _, _ => (0, 0)
  | k + 1, G, b, V => (V.toEuclideanLin (cagpGsVec G b k),
      ∑ i ∈ Finset.range (k + 1), (cagpGsZtilde G V i)ᵀ * cagpGsZtilde G V i)
@[simp] theorem cagpPlsGs_zero (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (V : Matrix κ ι ℝ) :
    cagpPlsGs 0 G b V = (0, 0) := rfl
/-- Positive-step evaluation of `cagpPlsGs`. -/
theorem cagpPlsGs_succ (k : ℕ) (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (V : Matrix κ ι ℝ) :
    cagpPlsGs (k + 1) G b V = (V.toEuclideanLin (cagpGsVec G b k),
      ∑ i ∈ Finset.range (k + 1), (cagpGsZtilde G V i)ᵀ * cagpGsZtilde G V i) := rfl

/-- The `0`-indexed `cagpGsVec G b k` iterate agrees with `gsMean G b (k + 1)` for all `k : ℕ`. -/
theorem cagpGsVec_eq_gsMean (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (k : ℕ) :
    cagpGsVec G b k = gsMean G b (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_rhs =>
      rw [gsMean_succ, psimStep_apply, gaussSeidelMatrix_eq_neg_inv_mul G, Matrix.neg_mul]
    rw [cagpGsVec_succ, ih]; ext j; simp [Matrix.toLpLin_apply, sub_eq_add_neg, add_comm]
/-- Closed-form matrix power formulas for `cagpGsZ G V i`. -/
theorem cagpGsZ_eq (G : Matrix ι ι ℝ) (V : Matrix κ ι ℝ) (i : ℕ) :
    cagpGsZ G V i = ((gsLower G)⁻¹ᵀ * (gsStrictUpper G)ᵀ) ^ i * ((gsLower G)⁻¹ᵀ * Vᵀ) ∧
      cagpGsZ G V i = (gsLower G)⁻¹ᵀ * ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i * Vᵀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine ⟨?_, ?_⟩
    · rw [cagpGsZ_succ, ih.1, pow_succ' ((gsLower G)⁻¹ᵀ * (gsStrictUpper G)ᵀ) i]
      simp only [Matrix.mul_assoc]
    · rw [cagpGsZ_succ, ih.2]
      calc (gsLower G)⁻¹ᵀ * (gsStrictUpper G)ᵀ *
              ((gsLower G)⁻¹ᵀ * ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i * Vᵀ)
          = (gsLower G)⁻¹ᵀ * (((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) *
              ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = (gsLower G)⁻¹ᵀ * ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ (i + 1) * Vᵀ := by
              rw [← pow_succ']
/-- Gramian factor identity `(Z̃_i)ᵀ * Z̃_i = V * ((L⁻¹ U)^i (L⁻¹ D_G L⁻¹ᵀ) (Uᵀ L⁻¹ᵀ)^i) * Vᵀ` for
positive-definite `G`. -/
theorem cagpGsZtilde_transpose_mul_self {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (V : Matrix κ ι ℝ) (i : ℕ) :
    (cagpGsZtilde G V i)ᵀ * cagpGsZtilde G V i =
      V * (((gsLower G)⁻¹ * gsStrictUpper G) ^ i *
        ((gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ) *
        ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i) * Vᵀ := by
  have hpow_tr : (((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i)ᵀ =
      ((gsLower G)⁻¹ * gsStrictUpper G) ^ i := by
    rw [Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [cagpGsZtilde_def, Matrix.transpose_mul, gsDiagSqrt_transpose,
    Matrix.mul_assoc (cagpGsZ G V i)ᵀ, ← Matrix.mul_assoc (gsDiagSqrt G),
    gsDiagSqrt_mul_self fun j ↦ (hG.diag_pos (i := j)).le, (cagpGsZ_eq G V i).2,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hpow_tr]; simp only [Matrix.mul_assoc]
/-- **Algebraic correctness of `cagpPlsGs`**: for positive-definite `G` and every `m : ℕ`,
`cagpPlsGs m G b V = (V v_m, V * gsDowndate G m * Vᵀ)`. -/
theorem cagpPlsGs_eq {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ)
    (b : EuclideanSpace ℝ ι) (V : Matrix κ ι ℝ) :
    cagpPlsGs m G b V = (V.toEuclideanLin (gsMean G b m), V * gsDowndate G m * Vᵀ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [cagpPlsGs_succ, cagpGsVec_eq_gsMean, gsDowndate_eq_sum hG (k + 1), Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ cagpGsZtilde_transpose_mul_self hG V i
/-- **Correctness of `cagpAlgorithm` with `cagpPlsGs`**: for any covariance kernel `k` and nonzero
noise `σ ≠ 0`, `cagpAlgorithm k m₀ X X' σ y (cagpPlsGs m)` computes `(cagpMean, cagpCov)`. -/
theorem cagpAlgorithm_cagpPlsGs_eq {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) {σ : ℝ} (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ ι) (m : ℕ) :
    cagpAlgorithm k m₀ X X' σ y (cagpPlsGs m) =
      (cagpMean k m₀ X' X (gsMean (gramian k X σ) (y - vecOn m₀ X) m),
        cagpCov k X' X (gsDowndate (gramian k X σ) m)) :=
  cagpAlgorithm_eq k m₀ X X' σ y (cagpPlsGs m)
    (gsMean (gramian k X σ) (y - vecOn m₀ X) m) (gsDowndate (gramian k X σ) m)
    (cagpPlsGs_eq (posDef_gramian hk X hσ) m (y - vecOn m₀ X) (gramMatrix k X' X))

/-- **End-to-end strong calibration of `CAGP-GS`**: under `f ~ GP(m₀, k)` and independent
observation noise `ζ ~ N(0, σ² I)` (`σ ≠ 0`), for every `m : ℕ` the Gauss–Seidel iterate satisfies
`SatisfiesCrossCovCond`, and the output of `cagpAlgorithm` with `cagpPlsGs m` has
positive-semidefinite covariance and is strongly calibrated for `f(X')`. -/
theorem isStronglyCalibrated_cagp_gs [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) (m : ℕ) :
    let y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    let G : Matrix ι ι ℝ := gramian k X σ
    SatisfiesCrossCovCond P f k X' X σ y (fun ω ↦ gsMean G (y ω - vecOn m₀ X) m) ∧
      (cagpAlgorithm k m₀ X X' σ 0 (cagpPlsGs m)).2.PosSemidef ∧
      IsStronglyCalibrated P fX'
        (fun ω ↦ (cagpAlgorithm k m₀ X X' σ (y ω) (cagpPlsGs m)).1)
        (cagpAlgorithm k m₀ X X' σ 0 (cagpPlsGs m)).2 := by
  intro y fX' G
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hG : G.PosDef := posDef_gramian hk X hσ
  have hCm : (G⁻¹ - gsDowndate G m).PosSemidef := posSemidef_inv_sub_gsDowndate hG m
  have hind_fX : IndepFun (fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω) ζ P :=
    hindep.comp
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (κ ⊕ ι) ↦ WithLp.toLp 2 fun i ↦ z (.inr i))
      measurable_id
  have hv :
      HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (y ω - vecOn m₀ X)) (multivariateGaussian 0 G⁻¹) P := by
    simpa only [vStar_def, G] using corr_cagp_req_prior hGP hζ hind_fX hσ
  have hPLS : IsStronglyCalibrated P (fun ω ↦ vStar k X m₀ σ (y ω))
      (fun ω ↦ gsMean G (y ω - vecOn m₀ X) m) (G⁻¹ - gsDowndate G m) := by
    have hcal := isStronglyCalibrated_psim_of_rhs hG (gsLower G)⁻¹ m hv
    rw [psimCov_eq_inv_sub_psimDowndate hG.isUnit hG.isHermitian.isSymm (gsLower G)⁻¹ m,
      ← gsDowndate_def, ← gaussSeidelMatrix_eq_one_sub hG] at hcal; exact hcal
  have hvHat_meas : Measurable (fun b : EuclideanSpace ℝ ι ↦ gsMean G b m) := by
    rw [show (fun b : EuclideanSpace ℝ ι ↦ gsMean G b m) =
        fun b ↦ ∑ i ∈ Finset.range m,
          (G.gaussSeidelMatrix ^ i).toEuclideanLin ((gsLower G)⁻¹.toEuclideanLin b) from
      funext fun b ↦ psimMean_eq_sum _ _ m]; fun_prop
  obtain ⟨hCross, hCal⟩ := thm_itergp_calib hGP hζ hindep hσ hvHat_meas hCm hPLS
  have halg_0 := cagpAlgorithm_cagpPlsGs_eq hk m₀ X X' hσ 0 m
  have halg_y : ∀ ω, (cagpAlgorithm k m₀ X X' σ (y ω) (cagpPlsGs m)).1 =
      cagpMean k m₀ X' X (gsMean G (y ω - vecOn m₀ X) m) :=
    fun ω ↦ congrArg Prod.fst (cagpAlgorithm_cagpPlsGs_eq hk m₀ X X' hσ (y ω) m)
  rw [show (cagpAlgorithm k m₀ X X' σ 0 (cagpPlsGs m)).2 = cagpCov k X' X (gsDowndate G m) from
    congrArg Prod.snd halg_0]
  simp_rw [halg_y]; exact ⟨hCross, posSemidef_cagpCov hk X X' hσ hCm, hCal⟩

end CagpGsAlgorithm

/-! ### 5. Joint Infinite-Domain `Fin 3` Gaussian Process Witness -/

section JointFinThreeWitness

open PaperLib.ProbabilityTheory

/-- **Joint `Fin 3` witness for `CAGP-GS` strong calibration and Gauss–Seidel rank `d - 1`**:
there exist an infinite domain (`ℝ`), a strictly positive-definite covariance kernel `k` on `ℝ`,
distinct training points `X : Fin 3 → ℝ` and test points `X' : Fin 2 → ℝ`, a probability space
`(Ω, P)`, a Gaussian process `f ~ GP(0, k)` on `ℝ`, and independent Gaussian observation noise
`ζ ~ N(0, I)` such that for every `m ≥ 1`, `CAGP-GS` has strictly positive-definite predictive
covariance, satisfies `SatisfiesCrossCovCond`, is strongly calibrated for `f(X')`, and has
Gauss–Seidel error covariance `G⁻¹ - gsDowndate G m` of exact rank `2` with nullspace
`span ℝ {(gsLower G)ᵀ *ᵥ e_2}`. -/
theorem exists_cagp_gs_calibrated_fin_three_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (f : ℝ → Ω → ℝ) (k : ℝ → ℝ → ℝ) (X : Fin 3 → ℝ) (X' : Fin 2 → ℝ)
      (ζ : Ω → EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure P ∧ Matrix.IsStrictlyPosDef k ∧ IsMeanCovGaussianProcess f 0 k P ∧
      Function.Injective X ∧ Function.Injective X' ∧
      HasLaw ζ (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P ∧
      IndepFun (fun ω ↦ WithLp.toLp 2 fun s : Fin 2 ⊕ Fin 3 ↦ f (Sum.elim X' X s) ω) ζ P ∧
      ∀ m : ℕ, 1 ≤ m →
        let y : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
        let fX' : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
        let G : Matrix (Fin 3) (Fin 3) ℝ := gramian k X 1
        (cagpAlgorithm k 0 X X' 1 0 (cagpPlsGs m)).2.PosDef ∧
          SatisfiesCrossCovCond P f k X' X 1 y (fun ω ↦ gsMean G (y ω - vecOn 0 X) m) ∧
          IsStronglyCalibrated P fX'
            (fun ω ↦ (cagpAlgorithm k 0 X X' 1 (y ω) (cagpPlsGs m)).1)
            (cagpAlgorithm k 0 X X' 1 0 (cagpPlsGs m)).2 ∧
          (G⁻¹ - gsDowndate G m).rank = 2 ∧
          LinearMap.ker (G⁻¹ - gsDowndate G m).toLin' =
            Submodule.span ℝ {(gsLower G)ᵀ *ᵥ Pi.single (Fin.last 2) (1 : ℝ)} := by
  let k : ℝ → ℝ → ℝ := squaredExpKernel 1 1
  have hk_strict : Matrix.IsStrictlyPosDef k :=
    isStrictlyPosDef_squaredExpKernel zero_lt_one one_ne_zero
  have hk : IsCovarianceKernel k :=
    isCovarianceKernel_squaredExpKernel zero_le_one one_ne_zero
  let X : Fin 3 → ℝ := ![0, 1, 2]; let X' : Fin 2 → ℝ := ![-1, 3]
  have hX_inj : Function.Injective X := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [X] at hij
  have hX'_inj : Function.Injective X' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [X'] at hij
  let μ_f : Measure (ℝ → ℝ) := gaussianProcessLaw 0 k hk
  let μ_ζ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Ω : Type := (ℝ → ℝ) × EuclideanSpace ℝ (Fin 3); let P : Measure Ω := μ_f.prod μ_ζ
  let f : ℝ → Ω → ℝ := fun t ω ↦ ω.1 t; let ζ : Ω → EuclideanSpace ℝ (Fin 3) := Prod.snd
  have hf_proj : HasLaw (Prod.fst : Ω → (ℝ → ℝ)) μ_f P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hζ_law1 : HasLaw ζ μ_ζ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hGP : IsMeanCovGaussianProcess f 0 k P :=
    ⟨⟨fun I ↦ ((hasLaw_restrict_gaussianProcessLaw 0 k hk I).fun_comp hf_proj).hasGaussianLaw⟩,
      fun t ↦ (hf_proj.integral_comp (f := fun g : ℝ → ℝ ↦ g t)
        (measurable_pi_apply t).aestronglyMeasurable).trans
        (integral_eval_gaussianProcessLaw 0 k hk t),
      fun s t ↦ (hf_proj.covariance_fun_comp
        (f := fun g : ℝ → ℝ ↦ g s) (g := fun g : ℝ → ℝ ↦ g t)
        (measurable_pi_apply s).aemeasurable (measurable_pi_apply t).aemeasurable).trans
        (covariance_eval_gaussianProcessLaw 0 k hk s t)⟩
  have hζ :
      HasLaw ζ (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) P := by
    simpa [μ_ζ] using hζ_law1
  have hmeas_eval : Measurable (fun g : ℝ → ℝ ↦
      WithLp.toLp 2 fun s : Fin 2 ⊕ Fin 3 ↦ g (Sum.elim X' X s)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 3 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (Sum.elim X' X s))
  have hindep :
      IndepFun (fun ω ↦ WithLp.toLp 2 fun s : Fin 2 ⊕ Fin 3 ↦ f (Sum.elim X' X s) ω) ζ P :=
    ((indepFun_iff_hasLaw_prodMk_prod hf_proj hζ_law1).mpr HasLaw.id).comp
      hmeas_eval measurable_id
  have hG_pd : (gramian k X 1).PosDef := posDef_gramian hk X one_ne_zero
  have hsuper : ∀ i : Fin 2, gramian k X 1 i.castSucc i.succ ≠ 0 := fun i ↦ by
    have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    rw [gramian_apply, gramMatrix_apply, Matrix.one_apply_ne hne, mul_zero, add_zero]
    exact (squaredExpKernel_pos zero_lt_one 1 (X i.castSucc) (X i.succ)).ne'
  have hcorner : gramian k X 1 0 (Fin.last 2) ≠ 0 := by
    have hne : (0 : Fin 3) ≠ Fin.last 2 := by decide
    rw [gramian_apply, gramMatrix_apply, Matrix.one_apply_ne hne, mul_zero, add_zero]
    exact (squaredExpKernel_pos zero_lt_one 1 (X 0) (X (Fin.last 2))).ne'
  refine ⟨Ω, inferInstance, P, f, k, X, X', ζ, inferInstance, hk_strict, hGP, hX_inj, hX'_inj, hζ,
    hindep, fun m hm ↦ ?_⟩
  have halg_0 := cagpAlgorithm_cagpPlsGs_eq hk 0 X X' one_ne_zero 0 m
  have hcagp_pd : (cagpAlgorithm k 0 X X' 1 0 (cagpPlsGs m)).2.PosDef := by
    rw [congrArg Prod.snd halg_0]
    exact posDef_cagpCov (posDef_gpPostCov_of_isStrictlyPosDef hk_strict X hX'_inj one_ne_zero)
      (posSemidef_inv_sub_gsDowndate hG_pd m)
  obtain ⟨hCross, -, hCal⟩ := isStronglyCalibrated_cagp_gs hGP hζ hindep one_ne_zero m
  obtain ⟨-, hker, hrank⟩ := prop_gs_properties_of_superdiag_nonzero hG_pd hsuper hcorner hm
  exact ⟨hcagp_pd, hCross, hCal, hrank, hker⟩

end JointFinThreeWitness

end Papers.arxiv_2410_08796
