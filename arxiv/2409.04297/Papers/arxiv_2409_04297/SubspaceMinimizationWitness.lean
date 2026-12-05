module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v2, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import Papers.arxiv_2409_04297.SubspaceFramework
public import Papers.arxiv_2409_04297.SingularValueAnalyticity
public import Papers.arxiv_2409_04297.VariationalAbscissa
public import Papers.arxiv_2409_04297.AbscissaDerivative
public import Papers.arxiv_2409_04297.AbscissaDerivativeRemarks
public import Papers.arxiv_2409_04297.SubspaceMinimization
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Joint Non-Vacuity Witness for Large-Scale Subspace Minimization

Constructs a concrete `Fin 2` parameter-dependent quadratic matrix polynomial
$P(\lambda; \nu) = \mathrm{diag}(\lambda^2 - \nu_0, \lambda^2 + 1)$ over
$\underline{\Omega} = [1, 2]$ with `w = (0, 0, 1)`, `ε = 2`, and `η = 1`, and proves that
the entire Section 4 theorem package holds jointly on a single execution trace
`SubspaceMinimizeTrace P Ωbar w ε η` (`exists_subspaceMin_joint_witness`):
- strict subspace lower semicontinuity
  (`lowerSemicontinuousOn_subspacePseudospectralAbscissaEReal_of_strict`) and trace existence
  (`exists_subspaceMinimizeTrace`)
- reduced derivative theorems (`poly_red_psa_der`, `poly_red_psa_der_of_bdd_full`, and
  `poly_red_psa_der_of_wm_lt_minSingularValue`)
- Hermite interpolation (`hermite_interpolate_abscissa`, `hermite_interpolate_rightmost`,
  `psaMultiplier_restrictMatrix_eq`, `hermite_interpolate_grad`)
- finite-dimensional subspace stagnation at `k = 1`, iterate repetition at `1 < 2`, and
  global optimality (`global_min_of_repeat`, `global_min_of_subspace_stagnation`,
  `exists_global_minimizer_iter`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2409_04297.exists_subspaceMin_joint_witness`

## Source correspondence

- `MehM24_SISC_rev2-arXiv.tex`, Section 4.
-/

public section

noncomputable section

open Complex Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

section SubspaceMinimizationWitness

private def smwQMP : ParamQuadraticMatrixPoly 2 1 1 0 2 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  MMat := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  CMat := fun i ↦ Fin.elim0 i
  KMat := ![Matrix.diagonal ![-1, 0], Matrix.diagonal ![0, 1]]
  psi := fun _ _ ↦ 1
  zeta := fun i ↦ Fin.elim0 i
  kappa := ![fun ν ↦ ν 0, fun _ ↦ 1]
  analyticOnNhd_psi := fun _ ↦ analyticOnNhd_const
  analyticOnNhd_zeta := fun i ↦ Fin.elim0 i
  analyticOnNhd_kappa := fun l ↦ by
    fin_cases l
    · intro ν _; exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).analyticAt ν
    · exact analyticOnNhd_const

private def smwWeights : PerturbWeights where
  wm := 0
  wc := 0
  wk := 1
  wm_nonneg := le_rfl
  wc_nonneg := le_rfl
  wk_nonneg := zero_le_one

private def smwOmegaBar : Set (Fin 1 → ℝ) := { ν : Fin 1 → ℝ | ν 0 ∈ Set.Icc 1 2 }

private def smwVmat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]

@[simp] private theorem smwWeights_scalingFun (r : ℝ) : smwWeights.scalingFun r = 1 := by
  simp [PerturbWeights.scalingFun_def, PerturbWeights.scalingSq_def, smwWeights]

private theorem smwQMP_M (ν : Fin 1 → ℝ) : smwQMP.M ν = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParamQuadraticMatrixPoly.M_def, smwQMP]

private theorem smwQMP_eval (ν : Fin 1 → ℝ) (z : ℂ) :
    (smwQMP.atParam ν).eval z = Matrix.diagonal ![z ^ 2 - (ν 0 : ℂ), z ^ 2 + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParamQuadraticMatrixPoly.eval_atParam, ParamQuadraticMatrixPoly.M_def,
      ParamQuadraticMatrixPoly.C_def, ParamQuadraticMatrixPoly.K_def, smwQMP,
      Fin.sum_univ_two]
  ring

private theorem smwQMP_derivEval (ν : Fin 1 → ℝ) (z : ℂ) :
    (smwQMP.atParam ν).derivEval z = Matrix.diagonal ![2 * z, 2 * z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RectQuadraticMatrixPoly.derivEval_def, ParamQuadraticMatrixPoly.M_def,
      ParamQuadraticMatrixPoly.C_def, smwQMP]

private theorem smwVmat_isUnitaryCols : smwVmat.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [smwVmat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem smwVmat_range :
    LinearMap.range smwVmat.toEuclideanLin =
      (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have heq : smwVmat.toEuclideanLin a =
        a.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;>
        simp [smwVmat, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℂ), ?_⟩
    ext i; fin_cases i <;>
      simp [smwVmat, Matrix.mulVec, dotProduct]

private theorem minSingularValue_diag2 (a b : ℂ) :
    (Matrix.diagonal ![a, b]).minSingularValue = min ‖a‖ ‖b‖ := by
  let D := Matrix.diagonal ![a, b]
  refine le_antisymm (le_min ?_ ?_) ?_
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hDe₀ : D.toEuclideanLin e₀ = a • e₀ := by
      ext i; fin_cases i <;> simp [D, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h := D.minSingularValue_mul_norm_le e₀
    rwa [he₀, mul_one, hDe₀, norm_smul, he₀, mul_one] at h
  · let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hDe₁ : D.toEuclideanLin e₁ = b • e₁ := by
      ext i; fin_cases i <;> simp [D, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h := D.minSingularValue_mul_norm_le e₁
    rwa [he₁, mul_one, hDe₁, norm_smul, he₁, mul_one] at h
  · obtain ⟨u, v, hu, hv, hDv, _⟩ :=
      exists_unit_singularVectors_minSingularValue (by omega : 0 < 2) le_rfl D
    have hnorm_Dv : ‖D.toEuclideanLin v‖ = D.minSingularValue := by
      rw [hDv, norm_smul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg D.minSingularValue_nonneg]
    have hv_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow, Fin.sum_univ_two] at this
      exact this.symm
    have hDv_sq : ‖D.toEuclideanLin v‖ ^ 2 =
        ‖a‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 + ‖b‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (D.toEuclideanLin v).ofLp 0 = a * v.ofLp 0 := by
        change (D *ᵥ v.ofLp) 0 = _; simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (D.toEuclideanLin v).ofLp 1 = b * v.ofLp 1 := by
        change (D *ᵥ v.ofLp) 1 = _; simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow]
    have hm_nn : 0 ≤ min ‖a‖ ‖b‖ := le_min (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (min ‖a‖ ‖b‖) ^ 2 ≤ D.minSingularValue ^ 2 := by
      rw [← hnorm_Dv, hDv_sq]
      have ha : (min ‖a‖ ‖b‖) ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hm_nn (min_le_left _ _) 2
      have hb : (min ‖a‖ ‖b‖) ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hm_nn (min_le_right _ _) 2
      calc (min ‖a‖ ‖b‖) ^ 2
          = (min ‖a‖ ‖b‖) ^ 2 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) := by rw [hv_sq, mul_one]
        _ = (min ‖a‖ ‖b‖) ^ 2 * ‖v.ofLp 0‖ ^ 2 + (min ‖a‖ ‖b‖) ^ 2 * ‖v.ofLp 1‖ ^ 2 := by ring
        _ ≤ ‖a‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 + ‖b‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by gcongr
    exact (sq_le_sq₀ hm_nn D.minSingularValue_nonneg).mp hsq_le

private theorem minSingularValue_col2 (a : ℂ) :
    (Matrix.of ![![a], ![0]]).minSingularValue = ‖a‖ := by
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![a], ![0]]
  refine le_antisymm ?_ ?_
  · let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hBe₀ : B.toEuclideanLin e₀ = a • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp [B, e₀, Matrix.mulVec, dotProduct]
    have h := B.minSingularValue_mul_norm_le e₀
    simpa [he₀, hBe₀, norm_smul] using h
  · obtain ⟨v, hv_norm, hv_min⟩ :=
      exists_unit_isMinRightSingularVector (by omega : 0 < 1) B
    obtain ⟨_, hnorm⟩ := (isMinRightSingularVector_iff_norm_apply_eq (by omega) B v).mp hv_min
    have hv0 : ‖v.ofLp 0‖ = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fintype.sum_unique] at hsq
      have h1 : ‖v.ofLp 0‖ ^ 2 = 1 ^ 2 := by simpa using hsq.symm
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1
    have hBv : ‖B.toEuclideanLin v‖ = ‖a‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (B.toEuclideanLin v).ofLp 0 = a * v.ofLp 0 := by
        change (B *ᵥ v.ofLp) 0 = _; simp [B, Matrix.mulVec, dotProduct]
      have h1 : (B.toEuclideanLin v).ofLp 1 = 0 := by
        change (B *ᵥ v.ofLp) 1 = _; simp [B, Matrix.mulVec, dotProduct]
      rw [h0, h1, norm_mul, hv0, mul_one, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, hv_norm, mul_one] at hBv
    exact hBv.symm.le

private theorem smwQMP_bdd_and_rightmost {ν : Fin 1 → ℝ} (hν : ν ∈ smwOmegaBar) :
    (∀ z ∈ (smwQMP.atParam ν).svPseudospectrum smwWeights 2,
      ‖z‖ ≤ 2 ∧ z.re ≤ Real.sqrt (ν 0 + 2) ∧
        (z.re = Real.sqrt (ν 0 + 2) → z = (Real.sqrt (ν 0 + 2) : ℂ))) ∧
    (Real.sqrt (ν 0 + 2) : ℂ) ∈ (smwQMP.atParam ν).svPseudospectrum smwWeights 2 ∧
    (smwQMP.atParam ν).pseudospectralAbscissa smwWeights 2 = Real.sqrt (ν 0 + 2) ∧
    (∀ v : EuclideanSpace ℂ (Fin 2),
      IsMinRightSingularVector ((smwQMP.atParam ν).eval (Real.sqrt (ν 0 + 2) : ℂ)) v →
        v.ofLp 1 = 0 ∧ v.ofLp 0 ≠ 0 ∧
          (ℂ ∙ v) = ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  rcases hν with ⟨hν_lo, hν_hi⟩
  have hν_nonneg : 0 ≤ ν 0 := by linarith
  have h3_le : 3 ≤ ν 0 + 2 := by linarith
  have h_le4 : ν 0 + 2 ≤ 4 := by linarith
  set r₀ := Real.sqrt (ν 0 + 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sq : r₀ ^ 2 = ν 0 + 2 := Real.sq_sqrt (by linarith)
  have hmain : ∀ z ∈ (smwQMP.atParam ν).svPseudospectrum smwWeights 2,
      ‖z‖ ≤ 2 ∧ z.re ≤ r₀ ∧ (z.re = r₀ → z = (r₀ : ℂ)) := by
    intro z hz
    rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff, smwQMP_eval, minSingularValue_diag2,
      smwWeights_scalingFun, mul_one] at hz
    rcases min_le_iff.mp hz with h1 | h2
    · have hzn2 : ‖z‖ ^ 2 ≤ r₀ ^ 2 := by
        rw [hr₀_sq, ← norm_pow]
        calc ‖z ^ 2‖ = ‖(z ^ 2 - (ν 0 : ℂ)) + (ν 0 : ℂ)‖ := by ring_nf
          _ ≤ ‖z ^ 2 - (ν 0 : ℂ)‖ + ‖(ν 0 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 + ν 0 := by
              rw [Complex.norm_real, Real.norm_of_nonneg hν_nonneg]; linarith
          _ = ν 0 + 2 := by ring
      have hzn : ‖z‖ ≤ r₀ := (sq_le_sq₀ (norm_nonneg _) hr₀_pos.le).mp hzn2
      have hz2 : ‖z‖ ≤ 2 := hzn.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
      have hzre : z.re ≤ r₀ := (Complex.re_le_norm z).trans hzn
      refine ⟨hz2, hzre, fun heq ↦ ?_⟩
      have hre_norm : z.re = ‖z‖ := le_antisymm (Complex.re_le_norm z) (heq ▸ hzn)
      have him0 : z.im = 0 := by
        have hnsq := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, ← hre_norm] at hnsq
        nlinarith
      rw [← Complex.re_add_im z, heq, him0, Complex.ofReal_zero, zero_mul, add_zero]
    · have hzn2 : ‖z‖ ^ 2 ≤ 3 := by
        rw [← norm_pow]
        calc ‖z ^ 2‖ = ‖(z ^ 2 + 1) - 1‖ := by ring_nf
          _ ≤ ‖z ^ 2 + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by linarith [norm_one (α := ℂ)]
          _ = 3 := by norm_num
      have hre_sub_im : z.re ^ 2 - z.im ^ 2 ≤ 1 := by
        have hre : (z ^ 2 + 1).re ≤ 2 := (Complex.re_le_norm _).trans h2
        have hexp : (z ^ 2 + 1).re = z.re ^ 2 - z.im ^ 2 + 1 := by
          simp [sq, Complex.mul_re]
        linarith
      have hre_add_im : z.re ^ 2 + z.im ^ 2 ≤ 3 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hzn2
        nlinarith
      have hre2 : z.re ^ 2 ≤ 2 := by linarith
      have hlt : z.re < r₀ := by
        by_contra hge; push Not at hge
        have : r₀ ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ hr₀_pos.le hge 2
        linarith
      exact ⟨(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith), hlt.le,
        fun heq ↦ absurd heq hlt.ne⟩
  have hev_r₀ : (smwQMP.atParam ν).eval (r₀ : ℂ) =
      Matrix.diagonal ![(2 : ℂ), ((ν 0 + 3 : ℝ) : ℂ)] := by
    rw [smwQMP_eval]
    have h1 : (r₀ : ℂ) ^ 2 - (ν 0 : ℂ) = 2 := by
      rw [← Complex.ofReal_pow, hr₀_sq]; push_cast; ring
    have h2 : (r₀ : ℂ) ^ 2 + 1 = ((ν 0 + 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hr₀_sq]; push_cast; ring
    rw [h1, h2]
  have hr₀_mem : (r₀ : ℂ) ∈ (smwQMP.atParam ν).svPseudospectrum smwWeights 2 := by
    rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff, hev_r₀, minSingularValue_diag2,
      smwWeights_scalingFun, mul_one]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2]; exact min_le_left _ _
  have habs : (smwQMP.atParam ν).pseudospectralAbscissa smwWeights 2 = r₀ := by
    rw [RectQuadraticMatrixPoly.pseudospectralAbscissa_def]
    exact le_antisymm
      (csSup_le ⟨r₀, ⟨(r₀ : ℂ), hr₀_mem, rfl⟩⟩ fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ (hmain z hz).2.1)
      (le_csSup ⟨r₀, fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ (hmain z hz).2.1⟩ ⟨(r₀ : ℂ), hr₀_mem, rfl⟩)
  refine ⟨hmain, hr₀_mem, habs, fun v hv ↦ ?_⟩
  obtain ⟨hv_ne, hv_eig⟩ := (isMinRightSingularVector_iff _ _).mp hv
  rw [hev_r₀, minSingularValue_diag2] at hv_eig
  have hmin2 : min ‖(2 : ℂ)‖ ‖((ν 0 + 3 : ℝ) : ℂ)‖ = 2 := by
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), min_eq_left (by linarith)]
  rw [hmin2] at hv_eig
  have hv1_eq := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) hv_eig
  change (((Matrix.diagonal ![(2 : ℂ), ((ν 0 + 3 : ℝ) : ℂ)])ᴴ *
      Matrix.diagonal ![(2 : ℂ), ((ν 0 + 3 : ℝ) : ℂ)]) *ᵥ v.ofLp) 1 =
    (((2 ^ 2 : ℝ) : ℂ) • v).ofLp 1 at hv1_eq
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply] at hv1_eq
  have hv1 : v.ofLp 1 = 0 := hv1_eq.resolve_left fun h ↦ by
    have hc : (((ν 0 + 3 : ℝ) ^ 2 : ℝ) : ℂ) = ((2 ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination h
    have hre := Complex.ofReal_injective hc
    nlinarith
  have hv0 : v.ofLp 0 ≠ 0 := by
    intro h0; apply hv_ne; ext i; fin_cases i <;> simp [h0, hv1]
  refine ⟨hv1, hv0, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have heq : v = v.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp [hv1]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = (v.ofLp 0)⁻¹ • v := by
      ext i; fin_cases i <;> simp [hv0, hv1]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private theorem smwQMP_normSq_eval (ν : Fin 1 → ℝ) (w : ℂ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    ‖((smwQMP.atParam ν).eval w).toEuclideanLin v‖ ^ 2 =
      ‖w ^ 2 - (((‖v.ofLp 0‖ ^ 2 * ν 0 - ‖v.ofLp 1‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 +
        ‖v.ofLp 0‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 * (ν 0 + 1) ^ 2 := by
  set α := ‖v.ofLp 0‖ ^ 2
  set β := ‖v.ofLp 1‖ ^ 2
  have hαβ : α + β = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_two] at hsq
    exact hsq.symm
  have hLHS : ‖((smwQMP.atParam ν).eval w).toEuclideanLin v‖ ^ 2 =
      α * ‖w ^ 2 - (ν 0 : ℂ)‖ ^ 2 + β * ‖w ^ 2 + 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (((smwQMP.atParam ν).eval w).toEuclideanLin v).ofLp 0 =
        (w ^ 2 - (ν 0 : ℂ)) * v.ofLp 0 := by
      change (((smwQMP.atParam ν).eval w) *ᵥ v.ofLp) 0 = _
      simp [smwQMP_eval, Matrix.mulVec_diagonal]
    have h1 : (((smwQMP.atParam ν).eval w).toEuclideanLin v).ofLp 1 =
        (w ^ 2 + 1) * v.ofLp 1 := by
      change (((smwQMP.atParam ν).eval w) *ᵥ v.ofLp) 1 = _
      simp [smwQMP_eval, Matrix.mulVec_diagonal]
    rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow]
    ring
  rw [hLHS, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    sub_zero, add_zero]
  set X := (w ^ 2).re
  set Y := (w ^ 2).im
  have hpol : α * ((X - ν 0) * (X - ν 0) + Y * Y) + β * ((X + 1) * (X + 1) + Y * Y) -
      ((X - (α * ν 0 - β)) * (X - (α * ν 0 - β)) + Y * Y + α * β * (ν 0 + 1) ^ 2) =
      (α + β - 1) * (X ^ 2 + Y ^ 2 - α * (ν 0) ^ 2 - β) := by ring
  rw [hαβ, sub_self, zero_mul] at hpol
  linarith

private theorem smwQMP_hstrict (Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
    {ν : Fin 1 → ℝ} (hν : ν ∈ smwOmegaBar) :
    (smwQMP.atParam ν).subspacePseudospectralAbscissaEReal Vsub smwWeights 2 =
      ⨆ (z : ℂ) (_ : ∃ v ∈ Vsub, ‖v‖ = 1 ∧
        ‖((smwQMP.atParam ν).eval z).toEuclideanLin v‖ < 2 * smwWeights.scalingFun ‖z‖),
        (z.re : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def]
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨v, hv_mem, hv_norm, hv_le⟩ :=
      ((smwQMP.atParam ν).mem_subspacePseudospectrum_iff _ _ _ _).mp hz
    set α := ‖v.ofLp 0‖ ^ 2
    set β := ‖v.ofLp 1‖ ^ 2
    have hα : 0 ≤ α := sq_nonneg _
    have hβ : 0 ≤ β := sq_nonneg _
    have hαβ : α + β = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fin.sum_univ_two] at hsq
      exact hsq.symm
    have h4αβ : 4 * α * β ≤ 1 := by
      have : 0 ≤ (α - β) ^ 2 := sq_nonneg _
      nlinarith
    rcases hν with ⟨hν_lo, hν_hi⟩
    set c : ℝ := α * ν 0 - β
    set d : ℝ := α * β * (ν 0 + 1) ^ 2
    have hd_lt : d < 4 := by
      have hν1 : (ν 0 + 1) ^ 2 ≤ 9 := by nlinarith
      have hd1 : d ≤ (1 / 4) * 9 := by nlinarith
      linarith
    have hw₀ : ∃ w₀ : ℂ, 0 ≤ w₀.re ∧
        ‖((smwQMP.atParam ν).eval w₀).toEuclideanLin v‖ < 2 := by
      by_cases hc : 0 ≤ c
      · refine ⟨(Real.sqrt c : ℂ), by simp [Real.sqrt_nonneg], ?_⟩
        have hsq : ‖((smwQMP.atParam ν).eval (Real.sqrt c : ℂ)).toEuclideanLin v‖ ^ 2 <
            2 ^ 2 := by
          rw [smwQMP_normSq_eval ν _ hv_norm]
          have h0 : ((Real.sqrt c : ℂ) ^ 2 - (c : ℂ)) = 0 := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt hc, sub_self]
          rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
          linarith
        exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      · have hcn : 0 ≤ -c := by linarith
        refine ⟨(Real.sqrt (-c) : ℂ) * Complex.I, by simp, ?_⟩
        have hsq : ‖((smwQMP.atParam ν).eval ((Real.sqrt (-c) : ℂ) * Complex.I)).toEuclideanLin
            v‖ ^ 2 < 2 ^ 2 := by
          rw [smwQMP_normSq_eval ν _ hv_norm]
          have h0 : (((Real.sqrt (-c) : ℂ) * Complex.I) ^ 2 - (c : ℂ)) = 0 := by
            calc ((Real.sqrt (-c) : ℂ) * Complex.I) ^ 2 - (c : ℂ)
                = ((Real.sqrt (-c) ^ 2 : ℝ) : ℂ) * (Complex.I ^ 2) - (c : ℂ) := by
                  push_cast; ring
              _ = ((-c : ℝ) : ℂ) * (-1) - (c : ℂ) := by
                  rw [Real.sq_sqrt hcn, Complex.I_sq]
              _ = 0 := by push_cast; ring
          rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
          linarith
        exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    obtain ⟨w₀, hw₀_re, hw₀_lt⟩ := hw₀
    by_cases hzre : z.re ≤ 0
    · exact le_trans (EReal.coe_le_coe_iff.mpr (hzre.trans hw₀_re))
        (le_iSup₂_of_le w₀ ⟨v, hv_mem, hv_norm, by simpa using hw₀_lt⟩ le_rfl)
    · have hz_pos : 0 < z.re := lt_of_not_ge hzre
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos
      rw [smwWeights_scalingFun, mul_one] at hv_le
      rcases lt_or_eq_of_le hv_le with hlt | heq
      · exact le_iSup₂_of_le z ⟨v, hv_mem, hv_norm, by simpa using hlt⟩ le_rfl
      · set u : ℂ := z ^ 2 - (c : ℂ)
        have hu_sq : ‖u‖ ^ 2 = 4 - d := by
          have h4 := smwQMP_normSq_eval ν z hv_norm
          rw [heq] at h4
          linarith
        have hu_pos : 0 < ‖u‖ := by
          have hpos2 : 0 < ‖u‖ ^ 2 := by linarith
          exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos2
        have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
        set r : ℂ := u / (2 * z)
        have hstep : ∀ y : ℝ, y < z.re →
            ∃ t : ℝ, 0 < t ∧ t < 1 ∧ y < (z - (t : ℂ) * r).re ∧
              ‖((smwQMP.atParam ν).eval (z - (t : ℂ) * r)).toEuclideanLin v‖ < 2 := by
          intro y hy
          let M := ‖r‖ ^ 2 + |r.re| + 1
          have hM : 0 < M := by positivity
          let t := min (1 / 2) (min (‖u‖ / (2 * M)) ((z.re - y) / (2 * M)))
          have ht_pos : 0 < t :=
            lt_min (by norm_num) (lt_min (div_pos hu_pos (by positivity))
              (div_pos (sub_pos.mpr hy) (by positivity)))
          have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
          have ht_u : t * M ≤ ‖u‖ / 2 :=
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
              hM.le).trans_eq (by field_simp [hM.ne'])
          have ht_y : t * M ≤ (z.re - y) / 2 :=
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
              hM.le).trans_eq (by field_simp [hM.ne'])
          have hdiff : (z - (t : ℂ) * r) ^ 2 - (c : ℂ) =
              ((1 - t : ℝ) : ℂ) * u + ((t ^ 2 : ℝ) : ℂ) * r ^ 2 := by
            dsimp [u, r]
            field_simp [hz_ne]
            push_cast
            ring
          have hnorm_lt : ‖(z - (t : ℂ) * r) ^ 2 - (c : ℂ)‖ < ‖u‖ := by
            rw [hdiff]
            have htri := norm_add_le (((1 - t : ℝ) : ℂ) * u) (((t ^ 2 : ℝ) : ℂ) * r ^ 2)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t), norm_pow] at htri
            have htr : t ^ 2 * ‖r‖ ^ 2 < t * ‖u‖ := by
              have hrM : ‖r‖ ^ 2 ≤ M := by dsimp [M]; linarith [abs_nonneg r.re]
              have h1 : t * ‖r‖ ^ 2 ≤ t * M := mul_le_mul_of_nonneg_left hrM ht_pos.le
              have h2 : t * ‖r‖ ^ 2 ≤ ‖u‖ / 2 := h1.trans ht_u
              calc t ^ 2 * ‖r‖ ^ 2 = t * (t * ‖r‖ ^ 2) := by ring
                _ ≤ t * (‖u‖ / 2) := mul_le_mul_of_nonneg_left h2 ht_pos.le
                _ < t * ‖u‖ := mul_lt_mul_of_pos_left (half_lt_self hu_pos) ht_pos
            linarith
          have hsq_lt : ‖((smwQMP.atParam ν).eval (z - (t : ℂ) * r)).toEuclideanLin v‖ ^ 2 <
              2 ^ 2 := by
            rw [smwQMP_normSq_eval ν _ hv_norm]
            have hpow : ‖(z - (t : ℂ) * r) ^ 2 - (c : ℂ)‖ ^ 2 < ‖u‖ ^ 2 :=
              pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by decide)
            linarith
          have hy_lt : y < (z - (t : ℂ) * r).re := by
            simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            have hle1 : t * r.re ≤ t * |r.re| :=
              mul_le_mul_of_nonneg_left (le_abs_self r.re) ht_pos.le
            have hle2 : t * |r.re| ≤ t * M :=
              mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [sq_nonneg ‖r‖]) ht_pos.le
            linarith
          exact ⟨t, ht_pos, ht_lt1, hy_lt, (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq_lt⟩
        by_contra hnot
        push Not at hnot
        rcases EReal.lt_iff_exists_real_btwn.mp hnot with ⟨y, hy1, hy2⟩
        obtain ⟨t, _, _, hy_lt, hnorm_lt⟩ := hstep y (EReal.coe_lt_coe_iff.mp hy2)
        have hex : ∃ v' ∈ Vsub, ‖v'‖ = 1 ∧
            ‖((smwQMP.atParam ν).eval (z - (t : ℂ) * r)).toEuclideanLin v'‖ <
              2 * smwWeights.scalingFun ‖z - (t : ℂ) * r‖ :=
          ⟨v, hv_mem, hv_norm, by simpa using hnorm_lt⟩
        have hle_sup : ((z - (t : ℂ) * r).re : EReal) ≤
            ⨆ (w : ℂ) (_ : ∃ v' ∈ Vsub, ‖v'‖ = 1 ∧
              ‖((smwQMP.atParam ν).eval w).toEuclideanLin v'‖ <
                2 * smwWeights.scalingFun ‖w‖), (w.re : EReal) :=
          le_iSup₂_of_le (z - (t : ℂ) * r) hex le_rfl
        have hy_gt : (y : EReal) < ((z - (t : ℂ) * r).re : EReal) :=
          EReal.coe_lt_coe_iff.mpr hy_lt
        exact lt_irrefl _ (hy1.trans (hy_gt.trans_le hle_sup))
  · refine iSup₂_le fun z ⟨v, hv_mem, hv_norm, hv_lt⟩ ↦ ?_
    have hz_mem : z ∈ (smwQMP.atParam ν).subspacePseudospectrum Vsub smwWeights 2 :=
      ((smwQMP.atParam ν).mem_subspacePseudospectrum_iff _ _ _ _).mpr
        ⟨v, hv_mem, hv_norm, hv_lt.le⟩
    rw [QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def]
    exact le_iSup₂_of_le z hz_mem le_rfl

private theorem smwQMP_trace_properties
    (tr : SubspaceMinimizeTrace smwQMP smwOmegaBar smwWeights 2 1) :
    tr.V 0 = (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∧
      ∀ k : ℕ, 1 ≤ k →
        tr.nu k = ![1] ∧ tr.z k = (Real.sqrt 3 : ℂ) ∧ tr.V k = tr.V 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hz0_eq : tr.z0 0 = (Real.sqrt (tr.nu0 0 0 + 2) : ℂ) := by
    have hprop := smwQMP_bdd_and_rightmost (tr.nu0_mem 0)
    have hre : (tr.z0 0).re = Real.sqrt (tr.nu0 0 0 + 2) :=
      (tr.z0_re 0).trans hprop.2.2.1
    exact (hprop.1 (tr.z0 0) (tr.z0_mem 0)).2.2 hre
  have hv0_span : (ℂ ∙ tr.v0 0) = (ℂ ∙ e₀) := by
    have hprop := smwQMP_bdd_and_rightmost (tr.nu0_mem 0)
    have hv0_spec := tr.v0_spec 0
    rw [hz0_eq] at hv0_spec
    exact (hprop.2.2.2 (tr.v0 0) hv0_spec).2.2
  have hV0' : tr.V 0 = (ℂ ∙ e₀) := by
    have hrange : Set.range tr.v0 = {tr.v0 0} := by
      ext x; simp [Fin.exists_fin_one, eq_comm]
    rw [tr.V_zero_eq, hrange]; exact hv0_span
  have hsub_abs : ∀ ν : Fin 1 → ℝ, ν ∈ smwOmegaBar →
      (smwQMP.atParam ν).subspacePseudospectralAbscissaEReal (ℂ ∙ e₀) smwWeights 2 =
        (Real.sqrt (ν 0 + 2) : EReal) := by
    intro ν hν
    have heq_sub : (smwQMP.atParam ν).subspacePseudospectrum (ℂ ∙ e₀) smwWeights 2 =
        { z : ℂ | ‖z ^ 2 - (ν 0 : ℂ)‖ ≤ 2 } := by
      ext z
      rw [(smwQMP.atParam ν).mem_subspacePseudospectrum_iff, smwWeights_scalingFun, mul_one,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv_mem, hv_norm, hv_le⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
        have hc_norm : ‖c‖ = 1 := by
          simpa [he₀_norm, norm_smul] using hv_norm
        have hPv : ((smwQMP.atParam ν).eval z).toEuclideanLin (c • e₀) =
            (c * (z ^ 2 - (ν 0 : ℂ))) • e₀ := by
          ext i; fin_cases i <;>
            simp [e₀, smwQMP_eval, Matrix.mulVec_diagonal, mul_comm]
        rw [hPv, norm_smul, norm_mul, hc_norm, one_mul, he₀_norm, mul_one] at hv_le
        exact hv_le
      · intro hz
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
        refine ⟨e₀, Submodule.mem_span_singleton_self e₀, he₀_norm, ?_⟩
        have hPe₀ : ((smwQMP.atParam ν).eval z).toEuclideanLin e₀ =
            (z ^ 2 - (ν 0 : ℂ)) • e₀ := by
          ext i; fin_cases i <;> simp [e₀, smwQMP_eval, Matrix.mulVec_diagonal]
        rwa [hPe₀, norm_smul, he₀_norm, mul_one]
    have hre_le : ∀ z, ‖z ^ 2 - (ν 0 : ℂ)‖ ≤ 2 → z.re ≤ Real.sqrt (ν 0 + 2) := by
      intro z hz
      have hν_nn : 0 ≤ ν 0 := by linarith [hν.1]
      have hsq : ‖z‖ ^ 2 ≤ Real.sqrt (ν 0 + 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), ← norm_pow]
        calc ‖z ^ 2‖ = ‖(z ^ 2 - (ν 0 : ℂ)) + (ν 0 : ℂ)‖ := by ring_nf
          _ ≤ ‖z ^ 2 - (ν 0 : ℂ)‖ + ‖(ν 0 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 + ν 0 := by
              rw [Complex.norm_real, Real.norm_of_nonneg hν_nn]; linarith
          _ = ν 0 + 2 := by ring
      exact (Complex.re_le_norm z).trans
        ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq)
    have hr₀_in : ‖(Real.sqrt (ν 0 + 2) : ℂ) ^ 2 - (ν 0 : ℂ)‖ ≤ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [hν.1])]
      norm_num
    rw [QuadraticMatrixPoly.subspacePseudospectralAbscissaEReal_def, heq_sub]
    exact le_antisymm
      (iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr (hre_le z hz))
      (le_iSup₂_of_le (Real.sqrt (ν 0 + 2) : ℂ) hr₀_in le_rfl)
  have h1_mem : (![1] : Fin 1 → ℝ) ∈ smwOmegaBar := by
    simp [smwOmegaBar]
  have hind : ∀ k : ℕ, tr.V k = (ℂ ∙ e₀) ∧
      (1 ≤ k → tr.nu k = ![1] ∧ tr.z k = (Real.sqrt 3 : ℂ)) := by
    intro k
    induction k with
    | zero => exact ⟨hV0', fun h ↦ by omega⟩
    | succ m ih =>
      have hVm : tr.V m = (ℂ ∙ e₀) := ih.1
      have hmin := tr.nu_succ_min (m + 1) (Nat.succ_pos m) ![1] h1_mem
      rw [show (m + 1 - 1) = m from rfl, hVm,
        hsub_abs (tr.nu (m + 1)) (tr.nu_succ_mem (m + 1) (Nat.succ_pos m)),
        hsub_abs ![1] h1_mem, EReal.coe_le_coe_iff] at hmin
      have hnu_lo : 1 ≤ tr.nu (m + 1) 0 := (tr.nu_succ_mem (m + 1) (Nat.succ_pos m)).1
      have hsq_le : Real.sqrt (tr.nu (m + 1) 0 + 2) ^ 2 ≤ Real.sqrt ((1 : ℝ) + 2) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hmin 2
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)] at hsq_le
      have hnu0_eq : tr.nu (m + 1) 0 = 1 := by linarith
      have hnu_eq : tr.nu (m + 1) = ![1] := by
        ext i; fin_cases i; exact hnu0_eq
      have hprop := smwQMP_bdd_and_rightmost (tr.nu_succ_mem (m + 1) (Nat.succ_pos m))
      have hz_eq : tr.z (m + 1) = (Real.sqrt 3 : ℂ) := by
        have hre : (tr.z (m + 1)).re = Real.sqrt (tr.nu (m + 1) 0 + 2) := by
          rw [tr.z_succ_re (m + 1) (Nat.succ_pos m), hprop.2.2.1]
        have hz' := (hprop.1 (tr.z (m + 1)) (tr.z_succ_mem (m + 1) (Nat.succ_pos m))).2.2 hre
        simpa [hnu0_eq, show (1 : ℝ) + 2 = 3 by norm_num] using hz'
      have hv_span : (ℂ ∙ tr.v (m + 1)) = (ℂ ∙ e₀) := by
        have hv_spec := tr.v_succ_spec (m + 1) (Nat.succ_pos m)
        rw [hz_eq, show (3 : ℝ) = tr.nu (m + 1) 0 + 2 by linarith] at hv_spec
        exact (hprop.2.2.2 (tr.v (m + 1)) hv_spec).2.2
      have hV_succ : tr.V (m + 1) = (ℂ ∙ e₀) := by
        rw [tr.V_succ_eq (m + 1) (Nat.succ_pos m), show m + 1 - 1 = m from rfl, hVm, hv_span,
          sup_idem]
      exact ⟨hV_succ, fun _ ↦ ⟨hnu_eq, hz_eq⟩⟩
  exact ⟨hV0', fun k hk ↦ ⟨(hind k).2 hk |>.1, (hind k).2 hk |>.2, (hind k).1.trans hV0'.symm⟩⟩

private theorem smwQMP_isNonDegenerate :
    smwQMP.toRect.IsNonDegeneratePSAPoint smwWeights 2 ![1] ![Real.sqrt 3, 0]
      (1 / (2 * Real.sqrt 3)) ∧
    (smwQMP.restrictMatrix smwVmat).IsNonDegeneratePSAPoint smwWeights 2 ![1]
      ![Real.sqrt 3, 0] (1 / (2 * Real.sqrt 3)) ∧
    smwWeights.scalingFun ‖(Real.sqrt 3 : ℂ)‖ ≠ 0 ∧
    fderiv ℝ (fun s ↦ smwQMP.paramGap smwWeights 2 ![1] s) ![Real.sqrt 3, 0] ≠ 0 ∧
    fderiv ℝ (fun s ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s)
      ![Real.sqrt 3, 0] ≠ 0 := by
  let s₀ : Fin 2 → ℝ := ![Real.sqrt 3, 0]
  let μ₀ : ℝ := 1 / (2 * Real.sqrt 3)
  let q : (Fin 2 → ℝ) → ℝ := fun s ↦ (s 0 ^ 2 + s 1 ^ 2) ^ 2 - 2 * s 0 ^ 2 + 2 * s 1 ^ 2 + 1
  have hq_eq : ∀ s : Fin 2 → ℝ,
      ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 - 1‖ = Real.sqrt (q s) := fun s ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sq]
    have hre : (((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) * ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) -
        1).re = s 0 ^ 2 - s 1 ^ 2 - 1 := by
      simp [sq, Complex.mul_re]
    have him : (((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) * ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) -
        1).im = 2 * s 0 * s 1 := by
      simp [Complex.mul_im]; ring
    rw [hre, him]
    congr 1; dsimp [q]; ring
  have hgap_Vk : ∀ s : Fin 2 → ℝ,
      (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s = Real.sqrt (q s) - 2 := by
    intro s
    rw [RectParamQuadraticMatrixPoly.paramGap_def,
      ParamQuadraticMatrixPoly.restrictMatrix_evalReal_atParam,
      RectQuadraticMatrixPoly.evalReal_def, smwQMP_eval]
    have hmul : Matrix.diagonal ![((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 - 1,
        ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1] * smwVmat =
        Matrix.of ![![((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 - 1], ![0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [smwVmat, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Complex.ofReal_one] at hmul ⊢
    rw [hmul, minSingularValue_col2, hq_eq s, smwWeights_scalingFun, mul_one]
  have hgap_full_eq : ∀ s : Fin 2 → ℝ,
      smwQMP.toRect.paramGap smwWeights 2 ![1] s =
        min (Real.sqrt (q s)) ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ - 2 := by
    intro s
    rw [ParamQuadraticMatrixPoly.toRect_paramGap, smwQMP.paramGap_def,
      RectQuadraticMatrixPoly.evalReal_def, smwQMP_eval, minSingularValue_diag2,
      smwWeights_scalingFun, mul_one]
    simp only [Matrix.cons_val_zero, Complex.ofReal_one]
    rw [hq_eq s]
  have h1_mem : (![1] : Fin 1 → ℝ) ∈ smwOmegaBar := by simp [smwOmegaBar]
  have hprop1 := smwQMP_bdd_and_rightmost h1_mem
  have hs₀_c : (s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I = (Real.sqrt 3 : ℂ) := by
    simp [s₀]
  have hq_s₀ : q s₀ = 4 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    change (Real.sqrt 3 ^ 2 + 0 ^ 2) ^ 2 - 2 * Real.sqrt 3 ^ 2 + 2 * 0 ^ 2 + 1 = 4
    rw [h3]; norm_num
  have hrt_s₀ : Real.sqrt (q s₀) = 2 := by
    rw [hq_s₀, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgap_s₀_Vk : (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s₀ = 0 := by
    rw [hgap_Vk, hrt_s₀, sub_self]
  have hgap_s₀_full : smwQMP.toRect.paramGap smwWeights 2 ![1] s₀ = 0 := by
    rw [hgap_full_eq, hrt_s₀, hs₀_c]
    have h4 : ‖(Real.sqrt 3 : ℂ) ^ 2 + 1‖ = 4 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h4]; norm_num
  have hopt_full : smwQMP.toRect.IsUniquePSAOptimizer smwWeights 2 ![1] s₀ := by
    rw [RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff]
    refine ⟨hgap_s₀_full.le, fun s hs ↦ ?_⟩
    have hz_mem : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ∈
        (smwQMP.atParam ![1]).svPseudospectrum smwWeights 2 := by
      rwa [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff_gap_nonpos,
        ← ParamQuadraticMatrixPoly.toRect_atParam,
        ← smwQMP.toRect.paramGap_eq_pseudospectrumGap smwWeights 2 ![1] s]
    have hz_bd := hprop1.1 _ hz_mem
    have hre : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I).re = s 0 := by simp
    have him : ((s 0 : ℂ) + (s 1 : ℂ) * Complex.I).im = s 1 := by simp
    simp only [Matrix.cons_val_zero] at hz_bd
    rw [show (1 + 2 : ℝ) = 3 by norm_num] at hz_bd
    refine ⟨by simpa [s₀, hre] using hz_bd.2.1, fun heq ↦ ?_⟩
    have hzc := hz_bd.2.2 (by simpa [s₀, hre] using heq)
    ext i; fin_cases i
    · exact heq
    · have him0 := congrArg Complex.im hzc
      simpa [s₀, him] using him0
  have hopt_Vk : (smwQMP.restrictMatrix smwVmat).IsUniquePSAOptimizer smwWeights 2 ![1] s₀ := by
    rw [RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff]
    refine ⟨hgap_s₀_Vk.le, fun s hs ↦ ?_⟩
    have hs_full : smwQMP.toRect.paramGap smwWeights 2 ![1] s ≤ 0 := by
      rw [hgap_full_eq]
      rw [hgap_Vk] at hs
      exact (sub_le_sub_right (min_le_left _ _) 2).trans hs
    exact (RectParamQuadraticMatrixPoly.isUniquePSAOptimizer_iff _ _ _ _ _).mp
      hopt_full |>.2 s hs_full
  have heval_full : (smwQMP.toRect.atParam ![1]).evalReal s₀ =
      Matrix.diagonal ![(2 : ℂ), (4 : ℂ)] := by
    rw [ParamQuadraticMatrixPoly.toRect_atParam, RectQuadraticMatrixPoly.evalReal_def, hs₀_c,
      smwQMP_eval]
    have h1 : (Real.sqrt 3 : ℂ) ^ 2 - ((![1] : Fin 1 → ℝ) 0 : ℂ) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : (Real.sqrt 3 : ℂ) ^ 2 + 1 = 4 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, h2]
  have hsimp_full : IsSimpleSingularValue ((smwQMP.toRect.atParam ![1]).evalReal s₀) (2 - 1) := by
    rw [heval_full, isSimpleSingularValue_sub_one_iff (by omega), minSingularValue_diag2]
    have hm : min ‖(2 : ℂ)‖ ‖(4 : ℂ)‖ = 2 := by norm_num
    refine ⟨by norm_num [hm], fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hm, ← Matrix.l2_opNorm_eq_singularValues_zero]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hnorm4 : ‖(Matrix.diagonal ![(2 : ℂ), 4]).toEuclideanLin e₁‖ = 4 := by
      have hvec : (Matrix.diagonal ![(2 : ℂ), 4]).toEuclideanLin e₁ = (4 : ℂ) • e₁ := by
        ext k; fin_cases k <;> simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hvec, norm_smul, he₁]; norm_num
    have hle := (Matrix.diagonal ![(2 : ℂ), 4]).l2_opNorm_mulVec e₁
    change ‖(Matrix.diagonal ![(2 : ℂ), 4]).toEuclideanLin e₁‖ ≤ _ at hle
    rw [he₁, mul_one, hnorm4] at hle
    linarith
  have heval_Vk : ((smwQMP.restrictMatrix smwVmat).atParam ![1]).evalReal s₀ =
      Matrix.of ![![(2 : ℂ)], ![0]] := by
    rw [ParamQuadraticMatrixPoly.restrictMatrix_evalReal_atParam,
      ← ParamQuadraticMatrixPoly.toRect_atParam, heval_full]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [smwVmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hsimp_Vk :
      IsSimpleSingularValue (((smwQMP.restrictMatrix smwVmat).atParam ![1]).evalReal s₀)
        (1 - 1) := by
    rw [heval_Vk, isSimpleSingularValue_sub_one_iff (by omega), minSingularValue_col2]
    exact ⟨by norm_num, fun i hi ↦ by omega⟩
  have hpw_ne : smwWeights.scalingFun ‖(Real.sqrt 3 : ℂ)‖ ≠ 0 := by simp
  have hpw_rt : smwWeights.scalingFun (Real.sqrt (s₀ 0 ^ 2 + s₀ 1 ^ 2)) ≠ 0 := by simp
  have hg_an_full : AnalyticAt ℝ (fun s ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s) s₀ := by
    have hσ0 : 0 < ((smwQMP.toRect.atParam ![1]).evalReal s₀).minSingularValue := by
      rw [minSingularValue_eq_singularValues]; exact hsimp_full.pos
    exact (analyticAt_paramGap_rect smwQMP.toRect smwWeights 2 (by simp [smwQMP]) s₀ hσ0
      hsimp_full hpw_rt).fun_comp (analyticAt_const.prod analyticAt_id)
  have hg_an_Vk :
      AnalyticAt ℝ (fun s ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s) s₀ := by
    have hσ0 :
        0 < (((smwQMP.restrictMatrix smwVmat).atParam ![1]).evalReal s₀).minSingularValue := by
      rw [minSingularValue_eq_singularValues]; exact hsimp_Vk.pos
    exact (analyticAt_paramGap_rect (smwQMP.restrictMatrix smwVmat) smwWeights 2
      (by simp [smwQMP]) s₀ hσ0 hsimp_Vk hpw_rt).fun_comp (analyticAt_const.prod analyticAt_id)
  let c₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let c₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hf₀_fd : ∀ s : Fin 2 → ℝ,
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2)
        ((2 * s 0) • c₀ + (2 * s 1) • c₁) s := by
    intro s
    refine ((c₀.hasFDerivAt.pow 2).add (c₁.hasFDerivAt.pow 2)).congr_fderiv ?_
    ext v; simp [c₀, c₁]
  have hq_fd : ∀ s : Fin 2 → ℝ,
      HasFDerivAt q
        ((4 * s 0 * (s 0 ^ 2 + s 1 ^ 2 - 1)) • c₀ +
          (4 * s 1 * (s 0 ^ 2 + s 1 ^ 2 + 1)) • c₁) s := by
    intro s
    refine (((((hf₀_fd s).pow 2).sub ((c₀.hasFDerivAt.pow 2).const_mul 2)).add
      ((c₁.hasFDerivAt.pow 2).const_mul 2)).add_const 1).congr_fderiv ?_
    ext v; simp [c₀, c₁]; ring
  have hball_q : ∀ s ∈ Metric.ball s₀ (1 / 4 : ℝ),
      0 < q s ∧
      Real.sqrt (q s) < ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ := by
    intro s hs
    have hs0_dist : dist (s 0) (s₀ 0) < 1 / 4 :=
      (dist_le_pi_dist s s₀ 0).trans_lt (Metric.mem_ball.mp hs)
    have hs1_dist : dist (s 1) (s₀ 1) < 1 / 4 :=
      (dist_le_pi_dist s s₀ 1).trans_lt (Metric.mem_ball.mp hs)
    rw [Real.dist_eq] at hs0_dist hs1_dist
    simp only [s₀, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hs0_dist hs1_dist
    have h32 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs0_lo : (5 / 4 : ℝ) < s 0 := by linarith [abs_lt.mp hs0_dist]
    have hs1_bd : |s 1| < 1 / 4 := hs1_dist
    have hs1_sq : s 1 ^ 2 < 1 / 16 := by nlinarith [abs_lt.mp hs1_bd]
    have hs0_sq : (25 / 16 : ℝ) < s 0 ^ 2 := by nlinarith
    have hq_alt : q s = (s 0 ^ 2 - s 1 ^ 2 - 1) ^ 2 + (2 * s 0 * s 1) ^ 2 := by
      dsimp [q]; ring
    have hq_pos : 0 < q s := by
      rw [hq_alt]
      have hpos : (1 / 2 : ℝ) < s 0 ^ 2 - s 1 ^ 2 - 1 := by linarith
      nlinarith [sq_nonneg (2 * s 0 * s 1)]
    have hnorm_sq :
        ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ ^ 2 =
          q s + 4 * (s 0 ^ 2 - s 1 ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1).re =
          s 0 ^ 2 - s 1 ^ 2 + 1 := by simp [sq, Complex.mul_re]
      have him : (((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1).im = 2 * s 0 * s 1 := by
        simp [sq, Complex.mul_im]; ring
      rw [hre, him]; dsimp [q]; ring
    have hsq_lt : q s < ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ ^ 2 := by linarith
    have hnorm_pos : 0 < ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖((s 0 : ℂ) + (s 1 : ℂ) * Complex.I) ^ 2 + 1‖ = 0 :=
        le_antisymm hle (norm_nonneg _)
      rw [h0, zero_pow two_ne_zero] at hsq_lt
      linarith
    exact ⟨hq_pos, (Real.sqrt_lt' hnorm_pos).mpr hsq_lt⟩
  have hev_full_eq :
      (fun s ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s) =ᶠ[𝓝 s₀]
        fun s ↦ Real.sqrt (q s) - 2 := by
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [hgap_full_eq, min_eq_left (hball_q s hs).2.le]
  let A : (Fin 2 → ℝ) → ℝ := fun s ↦ 2 * s 0 * (s 0 ^ 2 + s 1 ^ 2 - 1)
  let B : (Fin 2 → ℝ) → ℝ := fun s ↦ 2 * s 1 * (s 0 ^ 2 + s 1 ^ 2 + 1)
  have hfd_Vk_ball : ∀ s ∈ Metric.ball s₀ (1 / 4 : ℝ),
      fderiv ℝ (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') s =
        (Real.sqrt (q s))⁻¹ • (A s • c₀ + B s • c₁) := by
    intro s hs
    have hq_pos := (hball_q s hs).1
    have hfd : HasFDerivAt (fun x ↦ Real.sqrt (q x) - 2)
        ((Real.sqrt (q s))⁻¹ • (A s • c₀ + B s • c₁)) s := by
      refine (((Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt s (hq_fd s)).sub_const
        2).congr_fderiv ?_
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul, c₀, c₁, ContinuousLinearMap.proj_apply,
        A, B, one_div]
      ring
    rw [show (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') =
      fun x ↦ Real.sqrt (q x) - 2 from funext hgap_Vk, hfd.fderiv]
  have hfd_full_eq_Vk :
      fderiv ℝ (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') =ᶠ[𝓝 s₀]
        fderiv ℝ (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') := by
    have heq_nhds : (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') =ᶠ[𝓝 s₀]
        fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s' :=
      hev_full_eq.mono fun s hs ↦ hs.trans (hgap_Vk s).symm
    filter_upwards [heq_nhds.eventuallyEq_nhds] with s hs
    exact hs.fderiv_eq
  have hfd0_Vk :
      fderiv ℝ (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') s₀ =
        (2 * Real.sqrt 3) • c₀ := by
    rw [hfd_Vk_ball s₀ (Metric.mem_ball_self (by norm_num))]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext v
    simp only [A, B, s₀, hrt_s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, h3, mul_zero,
      smul_apply, add_apply, smul_eq_mul, c₀, c₁, ContinuousLinearMap.proj_apply]
    ring
  have hfd0_full :
      fderiv ℝ (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') s₀ =
        (2 * Real.sqrt 3) • c₀ :=
    (hfd_full_eq_Vk.self_of_nhds).trans hfd0_Vk
  have hgs_Vk_ne :
      fderiv ℝ (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') s₀ ≠ 0 := by
    rw [hfd0_Vk]; intro h
    have h0 := DFunLike.congr_fun h (Pi.single (0 : Fin 2) (1 : ℝ))
    simp only [smul_apply, c₀, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, zero_apply] at h0
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hgs_full_ne :
      fderiv ℝ (fun s' ↦ smwQMP.paramGap smwWeights 2 ![1] s') s₀ ≠ 0 := by
    intro h0; apply hgs_Vk_ne
    have heq : fderiv ℝ (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') s₀ = 0 := by
      simpa only [ParamQuadraticMatrixPoly.toRect_paramGap] using h0
    rwa [hfd0_full, ← hfd0_Vk] at heq
  have hkkt_Vk :
      fderiv ℝ ((smwQMP.restrictMatrix smwVmat).psaLagrangian smwWeights 2 ![1]) (s₀, μ₀) = 0 := by
    rw [fderiv_psaLagrangian_eq_zero_iff _ _ _ _ _ hg_an_Vk.differentiableAt]
    have h0 : partialDeriv 0
        (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') s₀ =
        2 * Real.sqrt 3 := by
      simp [partialDeriv_def, hfd0_Vk, c₀]
    have h1 : partialDeriv 1
        (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s') s₀ = 0 := by
      simp [partialDeriv_def, hfd0_Vk, c₀]
    have hne : 2 * Real.sqrt 3 ≠ 0 := by positivity
    refine ⟨hgap_s₀_Vk, ?_, ?_⟩
    · rw [h0]; dsimp [μ₀]; field_simp [hne]; norm_num
    · rw [h1, mul_zero]
  have hkkt_full :
      fderiv ℝ (smwQMP.toRect.psaLagrangian smwWeights 2 ![1]) (s₀, μ₀) = 0 := by
    rw [fderiv_psaLagrangian_eq_zero_iff _ _ _ _ _ hg_an_full.differentiableAt]
    have h0 : partialDeriv 0 (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') s₀ =
        2 * Real.sqrt 3 := by
      rw [partialDeriv_def, hfd0_full]; simp [c₀]
    have h1 : partialDeriv 1 (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') s₀ = 0 := by
      rw [partialDeriv_def, hfd0_full]; simp [c₀]
    have hne : 2 * Real.sqrt 3 ≠ 0 := by positivity
    refine ⟨hgap_s₀_full, ?_, ?_⟩
    · rw [h0]; dsimp [μ₀]; field_simp [hne]; norm_num
    · rw [h1, mul_zero]
  have hp0_Vk :
      partialDeriv 0 (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s')
        =ᶠ[𝓝 s₀] fun s ↦ A s * (Real.sqrt (q s))⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [partialDeriv_def, hfd_Vk_ball s hs]
    simp only [smul_apply, add_apply, c₀, c₁, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    ring
  have hp1_Vk :
      partialDeriv 1 (fun s' ↦ (smwQMP.restrictMatrix smwVmat).paramGap smwWeights 2 ![1] s')
        =ᶠ[𝓝 s₀] fun s ↦ B s * (Real.sqrt (q s))⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [partialDeriv_def, hfd_Vk_ball s hs]
    simp only [smul_apply, add_apply, c₀, c₁, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
    ring
  have hp0_full :
      partialDeriv 0 (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') =ᶠ[𝓝 s₀]
        fun s ↦ A s * (Real.sqrt (q s))⁻¹ := by
    filter_upwards [hfd_full_eq_Vk, hp0_Vk] with s hs h0
    rw [partialDeriv_def, hs, ← partialDeriv_def]
    exact h0
  have hp1_full :
      partialDeriv 1 (fun s' ↦ smwQMP.toRect.paramGap smwWeights 2 ![1] s') =ᶠ[𝓝 s₀]
        fun s ↦ B s * (Real.sqrt (q s))⁻¹ := by
    filter_upwards [hfd_full_eq_Vk, hp1_Vk] with s hs h1
    rw [partialDeriv_def, hs, ← partialDeriv_def]
    exact h1
  have hrt_fd0 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ Real.sqrt (q s)) ((2 * Real.sqrt 3) • c₀) s₀ := by
    have hq_pos0 : q s₀ ≠ 0 := by rw [hq_s₀]; norm_num
    refine ((Real.hasDerivAt_sqrt hq_pos0).comp_hasFDerivAt s₀ (hq_fd s₀)).congr_fderiv ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext v
    simp only [s₀, hrt_s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, h3, mul_zero, smul_apply, add_apply,
      smul_eq_mul, c₀, c₁, ContinuousLinearMap.proj_apply]
    ring
  have hinv_rt0 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ (Real.sqrt (q s))⁻¹)
      ((-(Real.sqrt 3 / 2)) • c₀) s₀ := by
    have hrt_ne0 : Real.sqrt (q s₀) ≠ 0 := by rw [hrt_s₀]; norm_num
    refine ((hasDerivAt_inv hrt_ne0).comp_hasFDerivAt s₀ hrt_fd0).congr_fderiv ?_
    ext v
    simp only [hrt_s₀, smul_apply, smul_eq_mul, c₀, ContinuousLinearMap.proj_apply]
    ring
  have hA_fd0 : HasFDerivAt A ((16 : ℝ) • c₀) s₀ := by
    have h1 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ 2 * s 0) ((2 : ℝ) • c₀) s₀ :=
      c₀.hasFDerivAt.const_mul 2
    have h2 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ s 0 ^ 2 + s 1 ^ 2 - 1)
        ((2 * Real.sqrt 3) • c₀) s₀ := by
      refine ((hf₀_fd s₀).sub_const 1).congr_fderiv ?_
      ext v; simp [s₀, c₀, c₁]
    rw [show A = fun s ↦ (2 * s 0) * (s 0 ^ 2 + s 1 ^ 2 - 1) from rfl]
    refine (h1.fun_mul h2).congr_fderiv ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext v
    simp only [s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, smul_apply, add_apply, smul_eq_mul, c₀,
      ContinuousLinearMap.proj_apply]
    ring_nf; rw [h3]; ring
  have hB_fd0 : HasFDerivAt B ((8 : ℝ) • c₁) s₀ := by
    have h1 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ 2 * s 1) ((2 : ℝ) • c₁) s₀ :=
      c₁.hasFDerivAt.const_mul 2
    have h2 : HasFDerivAt (fun s : Fin 2 → ℝ ↦ s 0 ^ 2 + s 1 ^ 2 + 1)
        ((2 * Real.sqrt 3) • c₀) s₀ := by
      refine ((hf₀_fd s₀).add_const 1).congr_fderiv ?_
      ext v; simp [s₀, c₀, c₁]
    rw [show B = fun s ↦ (2 * s 1) * (s 0 ^ 2 + s 1 ^ 2 + 1) from rfl]
    refine (h1.fun_mul h2).congr_fderiv ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext v
    simp only [s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero, smul_apply, add_apply,
      smul_eq_mul, c₁, ContinuousLinearMap.proj_apply]
    ring_nf; rw [h3]; ring
  have hAR_fd0 : HasFDerivAt (fun s ↦ A s * (Real.sqrt (q s))⁻¹) ((2 : ℝ) • c₀) s₀ := by
    refine (hA_fd0.fun_mul hinv_rt0).congr_fderiv ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h34 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h3]; norm_num
    ext v
    simp only [A, s₀, hrt_s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, smul_apply, add_apply, smul_eq_mul, c₀,
      ContinuousLinearMap.proj_apply]
    ring_nf; rw [h3, h34]; ring
  have hBR_fd0 : HasFDerivAt (fun s ↦ B s * (Real.sqrt (q s))⁻¹) ((4 : ℝ) • c₁) s₀ := by
    refine (hB_fd0.fun_mul hinv_rt0).congr_fderiv ?_
    ext v
    simp only [B, s₀, hrt_s₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero, smul_apply, add_apply,
      smul_eq_mul, c₁, ContinuousLinearMap.proj_apply]
    ring
  let Gss : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  have hGss_posDef : Gss.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Gss]
    · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Gss, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hnn : 0 ≤ 2 * x 0 ^ 2 + 4 * x 1 ^ 2 := by positivity
      by_contra hle; push Not at hle
      have h0 : 2 * x 0 ^ 2 + 4 * x 1 ^ 2 = 0 := by linarith
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hμ₀_ne : μ₀ ≠ 0 := by dsimp [μ₀]; positivity
  have hGss_hess :
      ∀ (g : (Fin 2 → ℝ) → ℝ),
        (partialDeriv 0 g =ᶠ[𝓝 s₀] fun s ↦ A s * (Real.sqrt (q s))⁻¹) →
        (partialDeriv 1 g =ᶠ[𝓝 s₀] fun s ↦ B s * (Real.sqrt (q s))⁻¹) →
        fderiv ℝ g s₀ = (2 * Real.sqrt 3) • c₀ →
        IsUnit (psaBlockHessian μ₀
          (Matrix.of fun i j : Fin 2 ↦ partialDeriv i (fun s ↦ partialDeriv j g s) s₀)
          (fun i : Fin 2 ↦ partialDeriv i g s₀)) := by
    intro g hg0 hg1 hg_fd
    have hGss_eq : (Matrix.of fun i j : Fin 2 ↦ partialDeriv i (fun s ↦ partialDeriv j g s) s₀) =
        Gss := by
      ext i j
      rw [Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> dsimp
      · rw [partialDeriv_def, hg0.fderiv_eq, hAR_fd0.fderiv]; simp [Gss, c₀]
      · rw [partialDeriv_def, hg1.fderiv_eq, hBR_fd0.fderiv]; simp [Gss, c₁]
      · rw [partialDeriv_def, hg0.fderiv_eq, hAR_fd0.fderiv]; simp [Gss, c₀]
      · rw [partialDeriv_def, hg1.fderiv_eq, hBR_fd0.fderiv]; simp [Gss, c₁]
    have hgs_ne : (fun i : Fin 2 ↦ partialDeriv i g s₀) ≠ 0 := by
      intro h0
      have hi0 := congrFun h0 0
      simp [partialDeriv_def, hg_fd, c₀] at hi0
    rw [hGss_eq]
    exact isUnit_psaBlockHessian_of_posDef hμ₀_ne hGss_posDef hgs_ne
  have hhess_full :
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (smwQMP.toRect.psaLagrangian smwWeights 2
        ![1]) y) (s₀, μ₀)).IsInvertible := by
    rw [isInvertible_fderiv_psaLagrangian_iff_isUnit_psaBlockHessian _ _ _ _ _ hg_an_full]
    exact hGss_hess _ hp0_full hp1_full hfd0_full
  have hhess_Vk :
      (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦
        fderiv ℝ ((smwQMP.restrictMatrix smwVmat).psaLagrangian smwWeights 2 ![1]) y)
        (s₀, μ₀)).IsInvertible := by
    rw [isInvertible_fderiv_psaLagrangian_iff_isUnit_psaBlockHessian _ _ _ _ _ hg_an_Vk]
    exact hGss_hess _ hp0_Vk hp1_Vk hfd0_Vk
  exact ⟨(RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mpr
      ⟨hopt_full, hsimp_full, hkkt_full, hhess_full⟩,
    (RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mpr
      ⟨hopt_Vk, hsimp_Vk, hkkt_Vk, hhess_Vk⟩,
    hpw_ne, hgs_full_ne, hgs_Vk_ne⟩

/-- Joint non-vacuity witness for Section 4: instantiates
`lowerSemicontinuousOn_subspacePseudospectralAbscissaEReal_of_strict`,
`exists_subspaceMinimizeTrace`, `poly_red_psa_der`, `poly_red_psa_der_of_bdd_full`,
`poly_red_psa_der_of_wm_lt_minSingularValue`, `hermite_interpolate_abscissa`,
`hermite_interpolate_rightmost`, `psaMultiplier_restrictMatrix_eq`, `hermite_interpolate_grad`,
`global_min_of_repeat`, `global_min_of_subspace_stagnation`, and
`exists_global_minimizer_iter` jointly on a single concrete `Fin 2` polynomial, compact box,
and execution trace. -/
theorem exists_subspaceMin_joint_witness :
    ∃ (P : ParamQuadraticMatrixPoly 2 1 1 0 2) (Ωbar : Set (Fin 1 → ℝ))
      (w : PerturbWeights) (ε : ℝ) (η : ℕ),
      0 < ε ∧ 0 < η ∧ Ωbar.Nonempty ∧ IsCompact Ωbar ∧ Ωbar ⊆ P.domain ∧
      (∀ ν ∈ Ωbar, ((P.atParam ν).svPseudospectrum w ε).Nonempty ∧
        Bornology.IsBounded ((P.atParam ν).svPseudospectrum w ε)) ∧
      (∀ Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin 2)), Vsub ≠ ⊥ →
        LowerSemicontinuousOn
          (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissaEReal Vsub w ε) Ωbar) ∧
      ∃ (tr : SubspaceMinimizeTrace P Ωbar w ε η) (Vk : Matrix (Fin 2) (Fin 1) ℂ)
        (u₀ : EuclideanSpace ℂ (Fin 2)) (a₀ : EuclideanSpace ℂ (Fin 1)) (μ₀ : ℝ),
        let s₀ : Fin 2 → ℝ := ![(tr.z 1).re, (tr.z 1).im]
        Vk.IsUnitaryCols ∧
        LinearMap.range Vk.toEuclideanLin = tr.V 1 ∧
        tr.V 1 = tr.V 0 ∧
        tr.nu 1 = tr.nu 2 ∧
        tr.nu 1 ∈ P.domain ∧
        ε * w.wm < (P.M (tr.nu 1)).minSingularValue ∧
        (∃ U ∈ 𝓝 (tr.nu 1), ∃ R : ℝ,
          ∀ ν ∈ U, ∀ z ∈ (P.atParam ν).svPseudospectrum w ε, ‖z‖ ≤ R) ∧
        P.toRect.IsNonDegeneratePSAPoint w ε (tr.nu 1) s₀ μ₀ ∧
        (P.restrictMatrix Vk).IsNonDegeneratePSAPoint w ε (tr.nu 1) s₀ μ₀ ∧
        w.scalingFun ‖tr.z 1‖ ≠ 0 ∧
        (P.restrictMatrix Vk).psaMultiplier w ε (tr.nu 1) s₀ = μ₀ ∧
        μ₀ = 1 / (Complex.re ⟪u₀, (((P.atParam (tr.nu 1)).derivEval
            ((s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I)) * Vk).toEuclideanLin a₀⟫_ℂ -
          ε * ((2 * w.wm ^ 2 * (s₀ 0 ^ 2 + s₀ 1 ^ 2) + w.wc ^ 2) * s₀ 0 /
            w.scalingFun ‖(s₀ 0 : ℂ) + (s₀ 1 : ℂ) * Complex.I‖)) ∧
        (P.atParam (tr.nu 1)).subspacePseudospectralAbscissa (tr.V 1) w ε =
          (P.atParam (tr.nu 1)).pseudospectralAbscissa w ε ∧
        tr.z 1 ∈ (P.atParam (tr.nu 1)).subspacePseudospectrum (tr.V 1) w ε ∧
        (tr.z 1).re = (P.atParam (tr.nu 1)).subspacePseudospectralAbscissa (tr.V 1) w ε ∧
        AnalyticAt ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu 1) ∧
        AnalyticAt ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V 1) w ε)
          (tr.nu 1) ∧
        fderiv ℝ (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V 1) w ε) (tr.nu 1) =
          fderiv ℝ (fun ν ↦ (P.atParam ν).pseudospectralAbscissa w ε) (tr.nu 1) ∧
        (∀ j : Fin 1,
          partialDeriv j (fun ν ↦ (P.atParam ν).subspacePseudospectralAbscissa (tr.V 1) w ε)
            (tr.nu 1) =
            -μ₀ * Complex.re ⟪u₀,
              (partialDeriv j (fun ν ↦ (P.atParam ν).evalReal s₀) (tr.nu 1) *
                Vk).toEuclideanLin a₀⟫_ℂ) ∧
        (∀ ν ∈ Ωbar,
          (P.atParam (tr.nu 1)).pseudospectralAbscissa w ε ≤
            (P.atParam ν).pseudospectralAbscissa w ε) ∧
        (∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 + 1 ∧ tr.V k = tr.V (k - 1) ∧
          ∀ ν ∈ Ωbar,
            (P.atParam (tr.nu k)).pseudospectralAbscissa w ε ≤
              (P.atParam ν).pseudospectralAbscissa w ε) ∧
        (∃ ν' ∈ Ωbar,
          (P.atParam (tr.nu 1)).pseudospectralAbscissa w ε <
            (P.atParam ν').pseudospectralAbscissa w ε) := by
  have hΩ_ne : smwOmegaBar.Nonempty := ⟨![1], by simp [smwOmegaBar]⟩
  have hΩ_comp : IsCompact smwOmegaBar := by
    let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
    have himg : smwOmegaBar = e ⁻¹' Set.Icc 1 2 := by ext ν; rfl
    rw [himg]
    exact e.isCompact_preimage.mpr isCompact_Icc
  have hΩ_sub : smwOmegaBar ⊆ smwQMP.domain := by simp [smwQMP]
  have hfull_ne_bdd : ∀ ν ∈ smwOmegaBar,
      ((smwQMP.atParam ν).svPseudospectrum smwWeights 2).Nonempty ∧
      Bornology.IsBounded ((smwQMP.atParam ν).svPseudospectrum smwWeights 2) := fun ν hν ↦ by
    have hprop := smwQMP_bdd_and_rightmost hν
    exact ⟨⟨(Real.sqrt (ν 0 + 2) : ℂ), hprop.2.1⟩,
      Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
        ⟨2, fun z hz ↦ mem_closedBall_zero_iff.mpr (hprop.1 z hz).1⟩⟩
  have hlsc : ∀ Vsub : Submodule ℂ (EuclideanSpace ℂ (Fin 2)), Vsub ≠ ⊥ →
      LowerSemicontinuousOn
        (fun ν ↦ (smwQMP.atParam ν).subspacePseudospectralAbscissaEReal Vsub smwWeights 2)
        smwOmegaBar := fun Vsub _ ↦
    lowerSemicontinuousOn_subspacePseudospectralAbscissaEReal_of_strict smwQMP smwOmegaBar hΩ_sub
      Vsub smwWeights 2 fun ν hν ↦ smwQMP_hstrict Vsub hν
  obtain ⟨tr⟩ := exists_subspaceMinimizeTrace (by omega : 0 < 2) (by omega : 0 < 1) smwQMP
    smwWeights 2 hΩ_ne hΩ_comp (fun ν hν ↦ (hfull_ne_bdd ν hν).1)
    (fun ν hν ↦ (hfull_ne_bdd ν hν).2) hlsc
  have htr_prop := smwQMP_trace_properties tr
  have hnu1 : tr.nu 1 = ![1] := (htr_prop.2 1 le_rfl).1
  have hnu2 : tr.nu 2 = ![1] := (htr_prop.2 2 (by omega)).1
  have hz1 : tr.z 1 = (Real.sqrt 3 : ℂ) := (htr_prop.2 1 le_rfl).2.1
  have hV1_eq_V0 : tr.V 1 = tr.V 0 := (htr_prop.2 1 le_rfl).2.2
  have hVk_range : LinearMap.range smwVmat.toEuclideanLin = tr.V 1 := by
    rw [smwVmat_range, hV1_eq_V0, htr_prop.1]
  have hs0_eq : ![(tr.z 1).re, (tr.z 1).im] = ![Real.sqrt 3, 0] := by
    rw [hz1]; ext i; fin_cases i <;> simp
  have hM_lt : (2 : ℝ) * smwWeights.wm < (smwQMP.M (tr.nu 1)).minSingularValue := by
    have hdiag1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hM1 : (smwQMP.M (tr.nu 1)).minSingularValue = 1 := by
      rw [smwQMP_M, hdiag1, minSingularValue_diag2]; norm_num
    simp [smwWeights, hM1]
  have hbdd1 : ∃ U ∈ 𝓝 (tr.nu 1), ∃ R : ℝ,
      ∀ ν ∈ U, ∀ z ∈ (smwQMP.atParam ν).svPseudospectrum smwWeights 2, ‖z‖ ≤ R := by
    refine ⟨Metric.ball (tr.nu 1) (1 / 2), Metric.ball_mem_nhds _ (by norm_num), 2,
      fun ν hν z hz ↦ ?_⟩
    have hν_dist : dist (ν 0) (tr.nu 1 0) < 1 / 2 :=
      (dist_le_pi_dist ν (tr.nu 1) 0).trans_lt (Metric.mem_ball.mp hν)
    rw [hnu1, Real.dist_eq] at hν_dist
    simp only [Matrix.cons_val_zero] at hν_dist
    have hν_hi : |ν 0| < 3 / 2 := by
      have hb := abs_lt.mp hν_dist
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [RectQuadraticMatrixPoly.mem_svPseudospectrum_iff, smwQMP_eval, minSingularValue_diag2,
      smwWeights_scalingFun, mul_one] at hz
    have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
      rcases min_le_iff.mp hz with h1 | h2
      · rw [← norm_pow]
        calc ‖z ^ 2‖ = ‖(z ^ 2 - (ν 0 : ℂ)) + (ν 0 : ℂ)‖ := by ring_nf
          _ ≤ ‖z ^ 2 - (ν 0 : ℂ)‖ + ‖(ν 0 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 + |ν 0| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ 2 ^ 2 := by linarith
      · rw [← norm_pow]
        calc ‖z ^ 2‖ = ‖(z ^ 2 + 1) - 1‖ := by ring_nf
          _ ≤ ‖z ^ 2 + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by linarith [norm_one (α := ℂ)]
          _ ≤ 2 ^ 2 := by norm_num
    exact (sq_le_sq₀ (norm_nonneg z) (by norm_num)).mp hsq
  obtain ⟨hnd_full, hnd_Vk, hpw_ne, hgs_full, hgs_Vk⟩ := smwQMP_isNonDegenerate
  rw [← hnu1, ← hs0_eq] at hnd_full hnd_Vk hgs_full hgs_Vk
  rw [← hz1] at hpw_ne
  let u₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let a₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℂ)
  let μ₀ : ℝ := 1 / (2 * Real.sqrt 3)
  have ha₀ : ‖a₀‖ = 1 := by simp [a₀]
  have hev_eq :
      ((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal ![(tr.z 1).re, (tr.z 1).im] =
        Matrix.of ![![(2 : ℂ)], ![0]] := by
    rw [ParamQuadraticMatrixPoly.restrictMatrix_evalReal_atParam,
      RectQuadraticMatrixPoly.evalReal_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_add_im, hnu1, hz1,
      smwQMP_eval]
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only
    · simp only [smwVmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_one]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · simp [smwVmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ_eq :
      (((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
        ![(tr.z 1).re, (tr.z 1).im]).minSingularValue = 2 := by
    rw [hev_eq, minSingularValue_col2]; norm_num
  have hAv :
      (((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
        ![(tr.z 1).re, (tr.z 1).im]).toEuclideanLin a₀ =
        ((((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
          ![(tr.z 1).re, (tr.z 1).im]).minSingularValue : ℂ) • u₀ := by
    rw [hσ_eq, hev_eq]
    ext i; fin_cases i <;>
      simp [a₀, u₀, Matrix.mulVec, dotProduct]
  have hAadju :
      (((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
        ![(tr.z 1).re, (tr.z 1).im]).toEuclideanLin.adjoint u₀ =
        ((((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
          ![(tr.z 1).re, (tr.z 1).im]).minSingularValue : ℂ) • a₀ := by
    rw [hσ_eq, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hev_eq]
    ext i; fin_cases i
    simp [a₀, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
  have hhess_Vk : (fderiv ℝ (fun y : (Fin 2 → ℝ) × ℝ ↦
      fderiv ℝ ((smwQMP.restrictMatrix smwVmat).psaLagrangian smwWeights 2 (tr.nu 1)) y)
      (![(tr.z 1).re, (tr.z 1).im],
        (smwQMP.restrictMatrix smwVmat).psaMultiplier smwWeights 2 (tr.nu 1)
          ![(tr.z 1).re, (tr.z 1).im])).IsInvertible := by
    have hmul_eq : (smwQMP.restrictMatrix smwVmat).psaMultiplier smwWeights 2 (tr.nu 1)
        ![(tr.z 1).re, (tr.z 1).im] = μ₀ := by
      have hk := (RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mp
        hnd_Vk |>.2.2.1
      have hσ_pos : 0 < (((smwQMP.restrictMatrix smwVmat).atParam (tr.nu 1)).evalReal
          ![(tr.z 1).re, (tr.z 1).im]).minSingularValue := by
        rw [hσ_eq]; norm_num
      have hnd_an := analyticAt_paramGap_rect (smwQMP.restrictMatrix smwVmat) smwWeights 2
        (by simp [smwQMP]) ![(tr.z 1).re, (tr.z 1).im] hσ_pos
        ((RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mp hnd_Vk).2.1
        (by rw [smwWeights_scalingFun]; exact one_ne_zero)
      have hd := (hnd_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      exact (kkt_stationarity_imp_equations _ _ _ _ hd hk).2.2.2.1.symm
    rw [hmul_eq]
    exact ((RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mp
      hnd_Vk).2.2.2
  have hpw_c : smwWeights.scalingFun ‖((![(tr.z 1).re, (tr.z 1).im] : Fin 2 → ℝ) 0 : ℂ) +
      ((![(tr.z 1).re, (tr.z 1).im] : Fin 2 → ℝ) 1 : ℂ) * Complex.I‖ ≠ 0 := by simp
  have hred_wm := poly_red_psa_der_of_wm_lt_minSingularValue (by omega : 0 < 1) smwQMP
    smwVmat_isUnitaryCols hVk_range smwWeights (by norm_num : (0 : ℝ) < 2) (by simp [smwQMP])
    hM_lt hnd_Vk hpw_c hgs_Vk ha₀ hAv hAadju
  have hred_bdd := poly_red_psa_der_of_bdd_full (by omega : 0 < 1) smwQMP smwVmat_isUnitaryCols
    hVk_range smwWeights (by simp [smwQMP]) hbdd1 hnd_Vk hpw_c hgs_Vk ha₀ hAv hAadju
  have hmult_eq := SubspaceMinimizeTrace.psaMultiplier_restrictMatrix_eq smwQMP smwVmat smwWeights 2
    (tr.nu 1) ![(tr.z 1).re, (tr.z 1).im] (by rw [hσ_eq]; norm_num)
    ((RectParamQuadraticMatrixPoly.isNonDegeneratePSAPoint_iff _ _ _ _ _ _).mp hnd_Vk).2.1
    hpw_c ha₀ hAv hAadju
  have hinterp_abs := tr.hermite_interpolate_abscissa (by omega : 0 < 2) le_rfl le_rfl
    (hfull_ne_bdd _ (tr.nu_succ_mem 1 le_rfl)).2
  have hinterp_rm := tr.hermite_interpolate_rightmost (by omega : 0 < 2) le_rfl le_rfl
    (hfull_ne_bdd _ (tr.nu_succ_mem 1 le_rfl)).2
  have hinterp_grad := tr.hermite_interpolate_grad le_rfl le_rfl (by simp [smwQMP]) hbdd1
    smwVmat_isUnitaryCols hVk_range hnd_full hpw_ne hgs_full hhess_Vk
  have hglob : ∀ ν ∈ smwOmegaBar,
      (smwQMP.atParam (tr.nu 1)).pseudospectralAbscissa smwWeights 2 ≤
        (smwQMP.atParam ν).pseudospectralAbscissa smwWeights 2 := fun ν hν ↦
    tr.global_min_of_repeat (by omega : 0 < 2) le_rfl (by omega : 1 < 2)
      (hnu1.trans hnu2.symm) (hfull_ne_bdd _ (tr.nu_succ_mem 1 le_rfl)).2
      hν (hfull_ne_bdd ν hν).1 (hfull_ne_bdd ν hν).2
  have hex_glob := tr.exists_global_minimizer_iter (by omega : 0 < 2)
    (fun ν hν ↦ (hfull_ne_bdd ν hν).1) (fun ν hν ↦ (hfull_ne_bdd ν hν).2)
  have h1_mem : (![1] : Fin 1 → ℝ) ∈ smwOmegaBar := by simp [smwOmegaBar]
  have h2_mem : (![2] : Fin 1 → ℝ) ∈ smwOmegaBar := by simp [smwOmegaBar]
  have hlt_2 :
      (smwQMP.atParam (tr.nu 1)).pseudospectralAbscissa smwWeights 2 <
        (smwQMP.atParam ![2]).pseudospectralAbscissa smwWeights 2 := by
    rw [hnu1, (smwQMP_bdd_and_rightmost h1_mem).2.2.1, (smwQMP_bdd_and_rightmost h2_mem).2.2.1]
    simp only [Matrix.cons_val_zero]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨smwQMP, smwOmegaBar, smwWeights, 2, 1, by norm_num, by omega, hΩ_ne, hΩ_comp,
    hΩ_sub, hfull_ne_bdd, hlsc, tr, smwVmat, u₀, a₀, μ₀,
    smwVmat_isUnitaryCols, hVk_range, hV1_eq_V0, hnu1.trans hnu2.symm, by simp [smwQMP],
    hM_lt, hbdd1, hnd_full, hnd_Vk, hpw_ne, hmult_eq.trans hred_wm.2.1.symm, hred_wm.2.1,
    hinterp_abs, hinterp_rm.1, hinterp_rm.2, hinterp_grad.1, hinterp_grad.2.1,
    hinterp_grad.2.2.2.2.2, hred_bdd.2.2, hglob, hex_glob, ⟨![2], h2_mem, hlt_2⟩⟩

end SubspaceMinimizationWitness

end Papers.arxiv_2409_04297
