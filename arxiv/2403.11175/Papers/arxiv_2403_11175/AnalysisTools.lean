module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_11175.PosteriorVariance

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Analytical Tools for Posterior-Sampling Regret Analysis

This module formalizes the matrix-potential and vector-decoupling inequalities used in the
Bayesian regret analysis of posterior sampling reinforcement learning with linear function
approximation, proved in Lean with standard axioms, and re-exports the conditional matrix
expectation and posterior variance reduction results from
`Papers.arxiv_2403_11175.PosteriorVariance`:

1. **Rank-one covariance updates & matrix potential lemma**: `rankOneUpdate`, `potentialLogDet`,
   PSD/PD preservation, Sherman–Morrison inverse, monotonicity, the elliptical potential step
   inequality (`potential_lemma`), `min_one_le_two_mul_log_one_add`, conditional Jensen inequality
   for `potentialLogDet` (`condExp_potentialLogDet_le`), and `sq_le_of_le_mul_sqrt_add`.
2. **Unconditional & conditional vector decoupling**: spectral decoupling inequalities for i.i.d.
   copies (`linear_decoupling`, `linear_decoupling_trace`, `cor_linear_decoupling_centered`,
   `cor_linear_decoupling_diff`) and their regular-conditional-distribution counterparts given a
   history map (`condExp_linear_decoupling_centered`, `condExp_linear_decoupling_diff`).

## Main declarations

- `rankOneUpdate`, `rankOneUpdate_def`, `potentialLogDet`, `potentialLogDet_def`,
  `rankOneUpdate_posSemidef`, `rankOneUpdate_posDef`, `rankOneUpdate_inv`,
  `potentialLogDet_nonneg`, `potentialLogDet_mono`, `potential_lemma`,
  `min_one_le_two_mul_log_one_add`, `condExp_potentialLogDet_le`, `sq_le_of_le_mul_sqrt_add`.
- `linear_decoupling`, `linear_decoupling_trace`, `cor_linear_decoupling_centered`,
  `cor_linear_decoupling_diff`, `condExp_linear_decoupling_centered`,
  `condExp_linear_decoupling_diff`.

## Source correspondence

- `sections/regret_decompose.tex`:
   (`linear_decoupling`, `linear_decoupling_trace`),
   (`cor_linear_decoupling_centered`,
  `cor_linear_decoupling_diff`, `condExp_linear_decoupling_centered`,
  `condExp_linear_decoupling_diff`).
- `appendix/addtional_prop_proof.tex`:
   (`potential_lemma`), plus scalar inequalities
  `sq_le_of_le_mul_sqrt_add`, `min_one_le_two_mul_log_one_add`, and conditional Jensen step
  `condExp_potentialLogDet_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

private lemma memLp_coord {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ} {μ : Measure[m₀] Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (i : Fin d) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

/-! ### 1. Rank-One Covariance Updates and Matrix Potential Lemma -/

section PotentialLemma

/-- Rank-one covariance update `M - (1 + Vᵀ M V)⁻¹ • (M V Vᵀ M)`. -/
def rankOneUpdate {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (V : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  M - (1 + dotProduct V (M *ᵥ V))⁻¹ • (M * Matrix.vecMulVec V V * M)

theorem rankOneUpdate_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (V : Fin d → ℝ) :
    rankOneUpdate M V = M - (1 + dotProduct V (M *ᵥ V))⁻¹ • (M * Matrix.vecMulVec V V * M) := rfl

/-- Elliptical log-determinant potential `log det (I + x M)`. -/
def potentialLogDet {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) : ℝ :=
  Real.log (1 + x • M).det

theorem potentialLogDet_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    potentialLogDet M x = Real.log (1 + x • M).det := rfl

private lemma sqrt_mul_vecMulVec_mul_sqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (V : Fin d → ℝ) :
    S * Matrix.vecMulVec V V * S = Matrix.vecMulVec (S *ᵥ V) (S *ᵥ V) := by
  have hsym : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hlj : S l j = S j l := congrFun (congrFun hsym j) l
  rw [hlj]; ring

private lemma dotProduct_sqrt_mulVec_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (V : Fin d → ℝ) :
    (CFC.sqrt M *ᵥ V) ⬝ᵥ (CFC.sqrt M *ᵥ V) = V ⬝ᵥ (M *ᵥ V) := by
  let S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_psd.isHermitian.eq]
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  calc (S *ᵥ V) ⬝ᵥ (S *ᵥ V)
      = (Sᵀ *ᵥ V) ⬝ᵥ (S *ᵥ V) := by rw [hS_symm]
    _ = (V ᵥ* S) ⬝ᵥ (S *ᵥ V) := by rw [mulVec_transpose]
    _ = V ⬝ᵥ (S *ᵥ (S *ᵥ V)) := (dotProduct_mulVec V S (S *ᵥ V)).symm
    _ = V ⬝ᵥ ((S * S) *ᵥ V) := by rw [mulVec_mulVec]
    _ = V ⬝ᵥ (M *ᵥ V) := by rw [hS_sq]

/-- The rank-one covariance update `rankOneUpdate M V` preserves positive semidefiniteness for any
positive-semidefinite matrix `M` (including singular `M`). -/
theorem rankOneUpdate_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (V : Fin d → ℝ) :
    (rankOneUpdate M V).PosSemidef := by
  let S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let w : Fin d → ℝ := S *ᵥ V
  have hw_dot : w ⬝ᵥ w = V ⬝ᵥ (M *ᵥ V) := dotProduct_sqrt_mulVec_self hM V
  have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - (1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w
  have hQ_psd : Q.PosSemidef := by
    have hQ_herm : Q.IsHermitian :=
      Matrix.isHermitian_one.sub ((posSemidef_vecMulVec_self_star w).isHermitian.smul
        (IsSelfAdjoint.all _))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ_herm fun u ↦ ?_
    simp only [star_trivial, Q, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hvec_u : u ⬝ᵥ (Matrix.vecMulVec w w *ᵥ u) = (w ⬝ᵥ u) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hvec_u]
    have hcs : (w ⬝ᵥ u) ^ 2 ≤ (w ⬝ᵥ w) * (u ⬝ᵥ u) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hpos : 0 < 1 + w ⬝ᵥ w := by linarith
    rw [sub_nonneg, inv_mul_le_iff₀ hpos]
    nlinarith
  have hfac : rankOneUpdate M V = S * Q * Sᴴ := by
    rw [hS_psd.isHermitian.eq]
    calc rankOneUpdate M V
        = S * S - (1 + w ⬝ᵥ w)⁻¹ • (S * (S * Matrix.vecMulVec V V * S) * S) := by
          simp only [rankOneUpdate, hw_dot, ← hS_sq, Matrix.mul_assoc]
      _ = S * S - (1 + w ⬝ᵥ w)⁻¹ • (S * Matrix.vecMulVec w w * S) := by
          rw [sqrt_mul_vecMulVec_mul_sqrt hS_psd.isHermitian V]
      _ = S * (1 - (1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w) * S := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  rw [hfac]
  exact hQ_psd.mul_mul_conjTranspose_same S

private lemma rankOneUpdate_mul_inv_cand {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (V : Fin d → ℝ) :
    rankOneUpdate M V * (M⁻¹ + Matrix.vecMulVec V V) = 1 := by
  let c : ℝ := 1 + V ⬝ᵥ (M *ᵥ V)
  have hc_pos : 0 < c := by
    have := hM.posSemidef.dotProduct_mulVec_nonneg V
    simp only [star_trivial] at this
    linarith
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMM_inv : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
  have hM_invM : M⁻¹ * M = 1 := nonsing_inv_mul M hM_det
  have hsym_inv : (M⁻¹)ᵀ = M⁻¹ := Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian
  have h1 : M * Matrix.vecMulVec V V = Matrix.vecMulVec (M *ᵥ V) V := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  have h2 : Matrix.vecMulVec (M *ᵥ V) (M *ᵥ V) * M⁻¹ = Matrix.vecMulVec (M *ᵥ V) V := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply]
    have hinner : ∑ k, (M *ᵥ V) k * M⁻¹ k j = V j := by
      have hsym_eq : (fun k ↦ (M *ᵥ V) k * M⁻¹ k j) = fun k ↦ M⁻¹ j k * (M *ᵥ V) k := by
        ext k
        have hjk : M⁻¹ k j = M⁻¹ j k := by
          change (M⁻¹)ᵀ j k = M⁻¹ j k
          rw [hsym_inv]
        rw [hjk, mul_comm]
      rw [hsym_eq]
      change (M⁻¹ *ᵥ (M *ᵥ V)) j = V j
      rw [mulVec_mulVec, hM_invM, one_mulVec]
    calc ∑ k, (M *ᵥ V) i * (M *ᵥ V) k * M⁻¹ k j
        = (M *ᵥ V) i * ∑ k, (M *ᵥ V) k * M⁻¹ k j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (M *ᵥ V) i * V j := by rw [hinner]
  have h3 : Matrix.vecMulVec (M *ᵥ V) (M *ᵥ V) * Matrix.vecMulVec V V =
      (V ⬝ᵥ (M *ᵥ V)) • Matrix.vecMulVec (M *ᵥ V) V := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [rankOneUpdate_def, sqrt_mul_vecMulVec_mul_sqrt hM.isHermitian V]
  change (M - c⁻¹ • Matrix.vecMulVec (M *ᵥ V) (M *ᵥ V)) * (M⁻¹ + Matrix.vecMulVec V V) = 1
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_add, hMM_inv, h1, h2, h3,
    smul_add, smul_smul]
  have hcoeff : (1 : ℝ) - c⁻¹ - c⁻¹ * (V ⬝ᵥ (M *ᵥ V)) = 0 := by
    have : 1 - c⁻¹ - c⁻¹ * (V ⬝ᵥ (M *ᵥ V)) = 1 - c⁻¹ * (1 + V ⬝ᵥ (M *ᵥ V)) := by ring
    rw [this, inv_mul_cancel₀ hc_pos.ne', sub_self]
  have hcomb : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec (M *ᵥ V) V -
      (c⁻¹ • Matrix.vecMulVec (M *ᵥ V) V + (c⁻¹ * (V ⬝ᵥ (M *ᵥ V))) • Matrix.vecMulVec (M *ᵥ V) V) =
      1 + (1 - c⁻¹ - c⁻¹ * (V ⬝ᵥ (M *ᵥ V))) • Matrix.vecMulVec (M *ᵥ V) V := by
    rw [sub_smul, sub_smul, one_smul]; abel
  rw [hcomb, hcoeff, zero_smul, add_zero]

/-- Sherman–Morrison inverse of `rankOneUpdate M V` for positive-definite `M`:
`(rankOneUpdate M V)⁻¹ = M⁻¹ + V Vᵀ`. -/
theorem rankOneUpdate_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (V : Fin d → ℝ) :
    (rankOneUpdate M V)⁻¹ = M⁻¹ + Matrix.vecMulVec V V := by
  have hAB := rankOneUpdate_mul_inv_cand hM V
  have hdet_mul : (rankOneUpdate M V).det * (M⁻¹ + Matrix.vecMulVec V V).det = 1 := by
    rw [← det_mul, hAB, det_one]
  have hA_det : IsUnit (rankOneUpdate M V).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul)
  have hA_inv : (rankOneUpdate M V)⁻¹ * rankOneUpdate M V = 1 := nonsing_inv_mul _ hA_det
  calc (rankOneUpdate M V)⁻¹
      = (rankOneUpdate M V)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (rankOneUpdate M V)⁻¹ * (rankOneUpdate M V * (M⁻¹ + Matrix.vecMulVec V V)) := by rw [hAB]
    _ = ((rankOneUpdate M V)⁻¹ * rankOneUpdate M V) * (M⁻¹ + Matrix.vecMulVec V V) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = M⁻¹ + Matrix.vecMulVec V V := by rw [hA_inv, Matrix.one_mul]

/-- The rank-one covariance update `rankOneUpdate M V` preserves positive definiteness. -/
theorem rankOneUpdate_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (V : Fin d → ℝ) :
    (rankOneUpdate M V).PosDef := by
  have hQ_pd : (M⁻¹ + Matrix.vecMulVec V V).PosDef :=
    hM.inv.add_posSemidef (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star V)
  have hAB := rankOneUpdate_mul_inv_cand hM V
  have hQ_det : IsUnit (M⁻¹ + Matrix.vecMulVec V V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit
  have hQ_inv : (M⁻¹ + Matrix.vecMulVec V V) * (M⁻¹ + Matrix.vecMulVec V V)⁻¹ = 1 :=
    mul_nonsing_inv _ hQ_det
  have heq : rankOneUpdate M V = (M⁻¹ + Matrix.vecMulVec V V)⁻¹ := by
    calc rankOneUpdate M V
        = rankOneUpdate M V * 1 := (Matrix.mul_one _).symm
      _ = rankOneUpdate M V *
            ((M⁻¹ + Matrix.vecMulVec V V) * (M⁻¹ + Matrix.vecMulVec V V)⁻¹) := by rw [hQ_inv]
      _ = (rankOneUpdate M V * (M⁻¹ + Matrix.vecMulVec V V)) *
            (M⁻¹ + Matrix.vecMulVec V V)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (M⁻¹ + Matrix.vecMulVec V V)⁻¹ := by rw [hAB, Matrix.one_mul]
  rw [heq]
  exact hQ_pd.inv

/-- Nonnegativity of `potentialLogDet M x = log det (I + x M)` for `0 ≤ x` and `M.PosSemidef`. -/
theorem potentialLogDet_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hM : M.PosSemidef) :
    0 ≤ potentialLogDet M x := by
  rw [potentialLogDet]
  exact Real.log_nonneg (hM.smul hx).one_le_det_one_add

/-- Loewner monotonicity of `potentialLogDet M x` in `M` for `0 ≤ x`. -/
theorem potentialLogDet_mono {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hM₁ : M₁.PosSemidef) (h₁₂ : M₁ ≤ M₂) :
    potentialLogDet M₁ x ≤ potentialLogDet M₂ x := by
  have h1_pd : (1 + x • M₁).PosDef := Matrix.PosDef.one.add_posSemidef (hM₁.smul hx)
  have hle : 1 + x • M₁ ≤ 1 + x • M₂ := by
    rw [Matrix.le_iff]
    have hdiff : (1 + x • M₂) - (1 + x • M₁) = x • (M₂ - M₁) := by
      rw [add_sub_add_left_eq_sub, smul_sub]
    rw [hdiff]
    exact (Matrix.le_iff.mp h₁₂).smul hx
  rw [potentialLogDet, potentialLogDet]
  exact Real.log_le_log h1_pd.det_pos (h1_pd.posSemidef.det_le_det hle)

/-- **Matrix potential lemma**: for any `M.PosSemidef`, `0 ≤ x`, and `V : Fin d → ℝ`,
`log (1 + Vᵀ M V) + log det (I + x M') ≤ log det (I + (x + Vᵀ V) M)` where
`M' = rankOneUpdate M V`. -/
theorem potential_lemma {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {x : ℝ}
    (hM : M.PosSemidef) (hx : 0 ≤ x) (V : Fin d → ℝ) :
    Real.log (1 + dotProduct V (M *ᵥ V)) + potentialLogDet (rankOneUpdate M V) x ≤
      potentialLogDet M (x + dotProduct V V) := by
  let S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let w : Fin d → ℝ := S *ᵥ V
  have hw_dot : w ⬝ᵥ w = V ⬝ᵥ (M *ᵥ V) := dotProduct_sqrt_mulVec_self hM V
  have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - (1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w
  let U : Matrix (Fin d) (Fin d) ℝ := 1 + Matrix.vecMulVec w w
  have hUQ : U * Q = 1 := by
    have hww : Matrix.vecMulVec w w * Matrix.vecMulVec w w = (w ⬝ᵥ w) • Matrix.vecMulVec w w := by
      ext i j
      simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hpos : 1 + w ⬝ᵥ w ≠ 0 := by linarith
    calc U * Q
        = (1 + Matrix.vecMulVec w w) * 1 -
            (1 + Matrix.vecMulVec w w) * ((1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w) :=
          Matrix.mul_sub _ _ _
      _ = 1 + Matrix.vecMulVec w w -
            ((1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w +
              (1 + w ⬝ᵥ w)⁻¹ • (Matrix.vecMulVec w w * Matrix.vecMulVec w w)) := by
          rw [Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, smul_add]
      _ = 1 + ((1 : ℝ) • Matrix.vecMulVec w w - (1 + w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w -
            ((1 + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w)) • Matrix.vecMulVec w w) := by
          rw [hww, smul_smul, one_smul]; abel
      _ = 1 + (1 - (1 + w ⬝ᵥ w)⁻¹ - (1 + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w)) • Matrix.vecMulVec w w := by
          rw [sub_smul, sub_smul]
      _ = 1 := by
          have : 1 - (1 + w ⬝ᵥ w)⁻¹ - (1 + w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w) =
              1 - (1 + w ⬝ᵥ w)⁻¹ * (1 + w ⬝ᵥ w) := by ring
          rw [this, inv_mul_cancel₀ hpos, sub_self, zero_smul, add_zero]
  have hrank : rankOneUpdate M V = S * Q * S := by
    calc rankOneUpdate M V
        = S * S - (1 + w ⬝ᵥ w)⁻¹ • (S * (S * Matrix.vecMulVec V V * S) * S) := by
          simp only [rankOneUpdate, hw_dot, ← hS_sq, Matrix.mul_assoc]
      _ = S * S - (1 + w ⬝ᵥ w)⁻¹ • (S * Matrix.vecMulVec w w * S) := by
          rw [sqrt_mul_vecMulVec_mul_sqrt hS_psd.isHermitian V]
      _ = S * Q * S := by
          simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.smul_mul]
  have hU_det : U.det = 1 + V ⬝ᵥ (M *ᵥ V) := by
    have hmul_eq : Matrix.vecMulVec w w =
        Matrix.replicateCol Unit w * Matrix.replicateRow Unit w := by
      ext i j; simp [vecMulVec_apply, Matrix.mul_apply]
    have hcomm := Matrix.det_one_add_mul_comm (Matrix.replicateCol Unit w)
      (Matrix.replicateRow Unit w)
    have h1x1 : (1 + Matrix.replicateRow Unit w * Matrix.replicateCol Unit w).det =
        1 + w ⬝ᵥ w := by
      rw [Matrix.det_unique]
      simp [Matrix.mul_apply, dotProduct]
    rw [show U = 1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit w by
      simp only [U, hmul_eq], hcomm, h1x1, hw_dot]
  have hQ_det : (1 + Q * (x • M)).det = (1 + x • rankOneUpdate M V).det := by
    have h1 : 1 + Q * (x • M) = 1 + (Q * S) * (x • S) := by
      rw [← hS_sq, Matrix.mul_smul Q x (S * S), ← Matrix.mul_assoc Q S S,
        ← Matrix.mul_smul (Q * S) x S]
    have h2 : 1 + (x • S) * (Q * S) = 1 + x • rankOneUpdate M V := by
      rw [hrank, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h1, Matrix.det_one_add_mul_comm, h2]
  have hprod_mat : U * (1 + Q * (x • M)) = 1 + x • M + Matrix.vecMulVec w w := by
    calc U * (1 + Q * (x • M))
        = U + (U * Q) * (x • M) := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 + Matrix.vecMulVec w w + x • M := by rw [hUQ, Matrix.one_mul]
      _ = 1 + x • M + Matrix.vecMulVec w w := by abel
  have hdet_eq :
      (1 + V ⬝ᵥ (M *ᵥ V)) * (1 + x • rankOneUpdate M V).det =
        (1 + x • M + Matrix.vecMulVec w w).det := by
    rw [← hU_det, ← hQ_det, ← det_mul, hprod_mat]
  have hle_mat : 1 + x • M + Matrix.vecMulVec w w ≤ 1 + (x + V ⬝ᵥ V) • M := by
    have hV_psd :
        ((V ⬝ᵥ V) • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec V V).PosSemidef := by
      have hherm :
          ((V ⬝ᵥ V) • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec V V).IsHermitian :=
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
          (posSemidef_vecMulVec_self_star V).isHermitian
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u ↦ ?_
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hvec_u : u ⬝ᵥ (Matrix.vecMulVec V V *ᵥ u) = (V ⬝ᵥ u) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvec_u, sub_nonneg]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ V u
    have hconj : S * ((V ⬝ᵥ V) • (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.vecMulVec V V) * Sᴴ =
        (V ⬝ᵥ V) • M - Matrix.vecMulVec w w := by
      rw [hS_psd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hS_sq, sqrt_mul_vecMulVec_mul_sqrt hS_psd.isHermitian V]
    have hdiff_psd : ((V ⬝ᵥ V) • M - Matrix.vecMulVec w w).PosSemidef := by
      rw [← hconj]
      exact hV_psd.mul_mul_conjTranspose_same S
    rw [Matrix.le_iff]
    have hdiff : (1 + (x + V ⬝ᵥ V) • M) - (1 + x • M + Matrix.vecMulVec w w) =
        (V ⬝ᵥ V) • M - Matrix.vecMulVec w w := by
      rw [add_smul, ← add_assoc, add_sub_add_left_eq_sub]
    rw [hdiff]
    exact hdiff_psd
  have hmid_pd : (1 + x • M + Matrix.vecMulVec w w).PosDef :=
    (Matrix.PosDef.one.add_posSemidef (hM.smul hx)).add_posSemidef
      (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star w)
  have hdet_le : (1 + x • M + Matrix.vecMulVec w w).det ≤ (1 + (x + V ⬝ᵥ V) • M).det :=
    hmid_pd.posSemidef.det_le_det hle_mat
  have h1_pos : 0 < 1 + V ⬝ᵥ (M *ᵥ V) := by linarith
  have h2_pos : 0 < (1 + x • rankOneUpdate M V).det :=
    (Matrix.PosDef.one.add_posSemidef ((rankOneUpdate_posSemidef hM V).smul hx)).det_pos
  rw [potentialLogDet, potentialLogDet, ← Real.log_mul h1_pos.ne' h2_pos.ne', hdet_eq]
  exact Real.log_le_log hmid_pd.det_pos hdet_le

/-- Elementary logarithmic bound `min 1 u ≤ 2 * log (1 + u)` for `0 ≤ u`. -/
theorem min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    min 1 u ≤ 2 * Real.log (1 + u) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [min_eq_right hu1]
    have hpos : 0 < 1 + u := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hfrac : u / 2 ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    have h1 : u / (1 + u) ≤ Real.log (1 + u) := by
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      linarith
    linarith
  · rw [min_eq_left hu1.le]
    have hexp : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hlog2 : 1 ≤ 2 * Real.log 2 := by
      rw [h4, Real.log_pow] at hlog4
      simpa using hlog4
    have hmono : Real.log 2 ≤ Real.log (1 + u) := Real.log_le_log (by norm_num) (by linarith)
    linarith

private lemma measurable_matrix_inv {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) := by
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

/-- **Conditional Jensen inequality for `potentialLogDet`**: for `0 ≤ c` and almost-surely
positive-semidefinite, entrywise integrable `A`,
`μ[fun ω ↦ potentialLogDet (A ω) c | m] ≤ᵐ[μ] fun ω ↦ potentialLogDet (condExpMatrix μ m A ω) c`. -/
theorem condExp_potentialLogDet_le {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {d : ℕ} {A : Ω → Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA_psd : ∀ᵐ ω ∂μ, (A ω).PosSemidef)
    (hA_int : ∀ i j, Integrable (fun ω ↦ A ω i j) μ)
    (hpot_int : Integrable (fun ω ↦ potentialLogDet (A ω) c) μ) :
    μ[fun ω ↦ potentialLogDet (A ω) c | m] ≤ᵐ[μ]
      fun ω ↦ potentialLogDet (condExpMatrix μ m A ω) c := by
  let B : Ω → Matrix (Fin d) (Fin d) ℝ := condExpMatrix μ m A
  have hB_psd : ∀ᵐ ω ∂μ, (B ω).PosSemidef := posSemidef_condExpMatrix_ae hA_psd hA_int
  have hB_meas : Measurable[m] B := measurable_condExpMatrix μ m A
  have h1cB : Measurable[m] (fun ω ↦ 1 + c • B ω) :=
    Measurable.of_eval_matrix _ fun i j ↦
      measurable_const.add (((Matrix.measurable_apply (i := i) (j := j)).comp hB_meas).const_smul c)
  let Minv : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (1 + c • B ω)⁻¹
  have hMinv_meas : Measurable[m] Minv := measurable_matrix_inv.comp h1cB
  have hMinv_bdd : ∀ᵐ ω ∂μ, ∀ i j : Fin d, ‖Minv ω i j‖ ≤ 1 := by
    filter_upwards [hB_psd] with ω hBω
    have hge1 : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 + c • B ω := by
      rw [Matrix.le_iff, add_sub_cancel_left]
      exact hBω.smul hc
    have hle1 : Minv ω ≤ 1 := by
      simpa only [Minv, inv_one] using posSemidef_inv_sub_inv_of_posDef Matrix.PosDef.one hge1
    have hMinv_psd : (Minv ω).PosSemidef :=
      (Matrix.PosDef.one.add_posSemidef (hBω.smul hc)).inv.posSemidef
    refine hMinv_psd.norm_le_of_norm_apply_self_le fun i ↦ ?_
    have h0 : 0 ≤ Minv ω i i := by simpa using hMinv_psd.diag_nonneg (i := i)
    have h1 : Minv ω i i ≤ 1 := by
      have := (Matrix.le_iff.mp hle1).diag_nonneg (i := i)
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at this
      linarith
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hB_int (i j : Fin d) : Integrable (fun ω ↦ B ω i j) μ := integrable_condExp
  have hint_prod (i j : Fin d) : Integrable (fun ω ↦ Minv ω i j * A ω j i) μ := by
    refine (hA_int j i).norm.mono' ?_ ?_
    · exact ((Matrix.measurable_apply (i := i) (j := j)).comp
        (hMinv_meas.mono hm le_rfl)).aestronglyMeasurable.mul (hA_int j i).aestronglyMeasurable
    · filter_upwards [hMinv_bdd] with ω hbdd
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hbdd i j)
  have hint_prodB (i j : Fin d) : Integrable (fun ω ↦ Minv ω i j * B ω j i) μ := by
    refine (hB_int j i).norm.mono' ?_ ?_
    · exact ((Matrix.measurable_apply (i := i) (j := j)).comp
        (hMinv_meas.mono hm le_rfl)).aestronglyMeasurable.mul (hB_int j i).aestronglyMeasurable
    · filter_upwards [hMinv_bdd] with ω hbdd
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hbdd i j)
  let tr_fn : Ω → ℝ := fun ω ↦ (Minv ω * (A ω - B ω)).trace
  have htr_expr : tr_fn =
      fun ω ↦ ∑ p : Fin d × Fin d,
        (Minv ω p.1 p.2 * A ω p.2 p.1 - Minv ω p.1 p.2 * B ω p.2 p.1) := by
    ext ω
    simp only [tr_fn, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr_zero : μ[tr_fn | m] =ᵐ[μ] 0 := by
    rw [htr_expr]
    have hsum : (fun ω ↦ ∑ p : Fin d × Fin d,
        (Minv ω p.1 p.2 * A ω p.2 p.1 - Minv ω p.1 p.2 * B ω p.2 p.1)) =
        ∑ p : Fin d × Fin d, fun ω ↦
          Minv ω p.1 p.2 * A ω p.2 p.1 - Minv ω p.1 p.2 * B ω p.2 p.1 := by ext ω; simp
    rw [hsum]
    have hce_sum := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ)
      (f := fun p : Fin d × Fin d ↦ fun ω ↦
        Minv ω p.1 p.2 * A ω p.2 p.1 - Minv ω p.1 p.2 * B ω p.2 p.1)
      fun p _ ↦ (hint_prod p.1 p.2).sub (hint_prodB p.1 p.2)
    have hterm (p : Fin d × Fin d) :
        μ[fun ω ↦ Minv ω p.1 p.2 * A ω p.2 p.1 - Minv ω p.1 p.2 * B ω p.2 p.1 | m] =ᵐ[μ] 0 := by
      let m_ij : Ω → ℝ := fun ω ↦ Minv ω p.1 p.2
      let a_ji : Ω → ℝ := fun ω ↦ A ω p.2 p.1
      let b_ji : Ω → ℝ := fun ω ↦ B ω p.2 p.1
      have hm_entry : StronglyMeasurable[m] m_ij :=
        ((Matrix.measurable_apply (i := p.1) (j := p.2)).comp hMinv_meas).stronglyMeasurable
      have hpull := condExp_mul_of_stronglyMeasurable_left hm_entry
        (hint_prod p.1 p.2) (hA_int p.2 p.1)
      have hB_ce : μ[fun ω ↦ m_ij ω * b_ji ω | m] = fun ω ↦ m_ij ω * b_ji ω :=
        condExp_of_stronglyMeasurable hm
          (hm_entry.mul ((Matrix.measurable_apply (i := p.2) (j := p.1)).comp
            hB_meas).stronglyMeasurable)
          (hint_prodB p.1 p.2)
      filter_upwards [condExp_sub (f := fun ω ↦ m_ij ω * a_ji ω)
        (g := fun ω ↦ m_ij ω * b_ji ω) (hint_prod p.1 p.2) (hint_prodB p.1 p.2) m, hpull] with
        ω h1 h2
      change μ[(fun ω ↦ m_ij ω * a_ji ω) - fun ω ↦ m_ij ω * b_ji ω | m] ω = 0
      rw [h1]
      change μ[m_ij * fun ω ↦ A ω p.2 p.1 | m] ω - μ[fun ω ↦ m_ij ω * b_ji ω | m] ω = 0
      rw [h2, hB_ce]
      simp [b_ji, B]
    filter_upwards [hce_sum, ae_all_iff.mpr hterm] with ω h1 h2
    rw [h1]; simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun p _ ↦ h2 p
  have hpotB_meas : Measurable[m] (fun ω ↦ potentialLogDet (B ω) c) :=
    (Real.measurable_log.comp continuous_id.matrix_det.measurable).comp h1cB
  have hpotB_int : Integrable (fun ω ↦ potentialLogDet (B ω) c) μ := by
    have hub : Integrable (fun ω ↦ c * ∑ i : Fin d, ‖B ω i i‖) μ :=
      (integrable_finsetSum _ fun i _ ↦ (hB_int i i).norm).const_mul c
    refine hub.mono' (hpotB_meas.mono hm le_rfl).aestronglyMeasurable ?_
    filter_upwards [hB_psd] with ω hBω
    have hnn : 0 ≤ potentialLogDet (B ω) c := potentialLogDet_nonneg hc hBω
    have hpd : (1 + c • B ω).PosDef := Matrix.PosDef.one.add_posSemidef (hBω.smul hc)
    have hle := Matrix.log_det_le_trace_sub_card hpd
    have htr : (1 + c • B ω).trace - (Fintype.card (Fin d) : ℝ) = c * ∑ i : Fin d, B ω i i := by
      simp [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Real.norm_of_nonneg hnn]
    calc potentialLogDet (B ω) c
        ≤ c * ∑ i : Fin d, B ω i i := by rw [potentialLogDet_def]; linarith
      _ ≤ c * ∑ i : Fin d, ‖B ω i i‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.le_norm_self _) hc
  have htang : (fun ω ↦ potentialLogDet (A ω) c) ≤ᵐ[μ]
      fun ω ↦ potentialLogDet (B ω) c + c * tr_fn ω := by
    filter_upwards [hA_psd, hB_psd] with ω hAω hBω
    have hApd : (1 + c • A ω).PosDef := Matrix.PosDef.one.add_posSemidef (hAω.smul hc)
    have hBpd : (1 + c • B ω).PosDef := Matrix.PosDef.one.add_posSemidef (hBω.smul hc)
    have hlog := Matrix.log_det_le_add_trace_mul_sub hBpd hApd
    have hsub : (1 + c • A ω) - (1 + c • B ω) = c • (A ω - B ω) := by
      rw [add_sub_add_left_eq_sub, smul_sub]
    dsimp only [tr_fn]
    rw [hsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hlog
    exact hlog
  have htr_int : Integrable tr_fn μ := by
    rw [htr_expr]
    exact integrable_finsetSum _ fun p _ ↦ (hint_prod p.1 p.2).sub (hint_prodB p.1 p.2)
  have hmono := condExp_mono (m := m) hpot_int (hpotB_int.add (htr_int.const_mul c)) htang
  have hce_B : μ[fun ω ↦ potentialLogDet (B ω) c | m] = fun ω ↦ potentialLogDet (B ω) c :=
    condExp_of_stronglyMeasurable hm hpotB_meas.stronglyMeasurable hpotB_int
  have hce_add := condExp_add (m := m) (f := fun ω ↦ potentialLogDet (B ω) c)
    (g := fun ω ↦ c * tr_fn ω) hpotB_int (htr_int.const_mul c)
  have hce_smul : μ[fun ω ↦ c * tr_fn ω | m] =ᵐ[μ] fun ω ↦ c * μ[tr_fn | m] ω :=
    condExp_smul (μ := μ) c tr_fn m
  filter_upwards [hmono, hce_add, hce_smul, htr_zero] with ω h1 h2 h3 h4
  have h1' : μ[fun ω ↦ potentialLogDet (A ω) c | m] ω ≤
      potentialLogDet (B ω) c + c * μ[tr_fn | m] ω := by
    calc μ[fun ω ↦ potentialLogDet (A ω) c | m] ω
        ≤ μ[(fun ω ↦ potentialLogDet (B ω) c) + fun ω ↦ c * tr_fn ω | m] ω := h1
      _ = μ[fun ω ↦ potentialLogDet (B ω) c | m] ω + μ[fun ω ↦ c * tr_fn ω | m] ω := h2
      _ = potentialLogDet (B ω) c + c * μ[tr_fn | m] ω := by
        rw [hce_B]; exact congrArg _ h3
  rw [h4, Pi.zero_apply, mul_zero, add_zero] at h1'
  exact h1'

/-- Quadratic-square-root self-bounding inequality: `x ≤ a √x + b` implies
`x ≤ (3 / 2) (a² + b)`. -/
theorem sq_le_of_le_mul_sqrt_add {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ a * Real.sqrt x + b) :
    x ≤ (3 / 2 : ℝ) * (a ^ 2 + b) := by
  have hdisc : 0 ≤ a ^ 2 + 4 * b := by positivity
  let s : ℝ := Real.sqrt x
  let r : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx
  have hr_sq : r ^ 2 = a ^ 2 + 4 * b := Real.sq_sqrt hdisc
  have hquad : (2 * s - a) ^ 2 ≤ r ^ 2 := by rw [hr_sq]; nlinarith [hs_sq]
  have hlin : 2 * s - a ≤ r := by
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (2 * s - a - r), sq_nonneg (2 * s - a + r)]
  have h2s : 2 * s ≤ a + r := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have h4x : 4 * x ≤ (a + r) ^ 2 := by
    calc 4 * x = (2 * s) ^ 2 := by rw [← hs_sq]; ring
      _ ≤ (a + r) ^ 2 := pow_le_pow_left₀ (by linarith) h2s 2
  have ham : (a + r) ^ 2 ≤ 3 * a ^ 2 + (3 / 2 : ℝ) * r ^ 2 := by
    nlinarith [sq_nonneg (2 * a - r)]
  have h_ha_used : 0 ≤ a + r := add_nonneg ha (Real.sqrt_nonneg _)
  nlinarith [hr_sq, h_ha_used]

end PotentialLemma

/-! ### 2. Unconditional Vector Decoupling -/

section UnconditionalDecoupling

private lemma integral_abs_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, |f ω * g ω| ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hint_fg : Integrable (fun ω ↦ |f ω * g ω|) μ := (hf.integrable_mul hg).abs
  have hint_f2 : Integrable (fun ω ↦ f ω ^ 2) μ := hf.integrable_sq
  have hint_g2 : Integrable (fun ω ↦ g ω ^ 2) μ := hg.integrable_sq
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, f ω ^ 2 ∂μ) - 2 * t * (∫ ω, |f ω * g ω| ∂μ) +
      (∫ ω, g ω ^ 2 ∂μ) := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * |f ω| - |g ω|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * |f ω| - |g ω|) ^ 2) =
        fun ω ↦ (t ^ 2 * f ω ^ 2 - 2 * t * |f ω * g ω|) + g ω ^ 2 := by
      ext ω; rw [sub_sq, mul_pow, sq_abs, sq_abs, abs_mul]; ring
    have h1 := integral_add (f := fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * |f ω * g ω|)
      (g := fun ω ↦ g ω ^ 2) ((hint_f2.const_mul (t ^ 2)).sub (hint_fg.const_mul (2 * t))) hint_g2
    have h2 := integral_sub (f := fun ω ↦ t ^ 2 * f ω ^ 2)
      (g := fun ω ↦ 2 * t * |f ω * g ω|) (hint_f2.const_mul (t ^ 2)) (hint_fg.const_mul (2 * t))
    rw [hexp, h1, h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have ha : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hb0 : ∫ ω, |f ω * g ω| ∂μ = 0 := by
      by_contra hb
      have hpos : 0 < ∫ ω, |f ω * g ω| ∂μ :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) (Ne.symm hb)
      have h1 := hquad (((∫ ω, g ω ^ 2 ∂μ) + 1) / (2 * ∫ ω, |f ω * g ω| ∂μ))
      rw [← ha0, mul_zero, zero_sub] at h1
      have hcancel : 2 * (((∫ ω, g ω ^ 2 ∂μ) + 1) / (2 * ∫ ω, |f ω * g ω| ∂μ)) *
          (∫ ω, |f ω * g ω| ∂μ) = (∫ ω, g ω ^ 2 ∂μ) + 1 := by field_simp [hpos.ne']
      linarith
    rw [hb0, ← ha0]; norm_num
  · have hmin := hquad ((∫ ω, |f ω * g ω| ∂μ) / (∫ ω, f ω ^ 2 ∂μ))
    have halg : ((∫ ω, |f ω * g ω| ∂μ) / (∫ ω, f ω ^ 2 ∂μ)) ^ 2 * (∫ ω, f ω ^ 2 ∂μ) -
        2 * ((∫ ω, |f ω * g ω| ∂μ) / (∫ ω, f ω ^ 2 ∂μ)) * (∫ ω, |f ω * g ω| ∂μ) +
        (∫ ω, g ω ^ 2 ∂μ) =
        (∫ ω, g ω ^ 2 ∂μ) - (∫ ω, |f ω * g ω| ∂μ) ^ 2 / (∫ ω, f ω ^ 2 ∂μ) := by
      field_simp [ha_pos.ne']; ring
    rw [halg, sub_nonneg, div_le_iff₀ ha_pos] at hmin
    linarith

private lemma inner_eq_sum_orthonormalBasis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ n : Fin d, ⟪u, e n⟫_ℝ * ⟪v, e n⟫_ℝ := by
  conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero, e.repr_apply_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n (fun x _ hxn ↦ by simp [hxn])
    (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  simp [mul_comm, real_inner_comm (e n) u, real_inner_comm (e n) v]

/-- **Vector decoupling inequality**: for i.i.d. random variables `X₁, X₂` and square-integrable
measurable maps `f₁, f₂ : α → EuclideanSpace ℝ (Fin d)`,
`E[|⟪f₁(X₁), f₂(X₁)⟫|]² ≤ d * E[⟪f₁(X₁), f₂(X₂)⟫²]`. -/
theorem linear_decoupling {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {d : ℕ}
    {X₁ X₂ : Ω → α} {f₁ f₂ : α → EuclideanSpace ℝ (Fin d)}
    (hX_indep : IndepFun X₁ X₂ μ) (hX_ident : IdentDistrib X₁ X₂ μ μ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hL2₁ : MemLp (f₁ ∘ X₁) 2 μ) (hL2₂ : MemLp (f₂ ∘ X₁) 2 μ) :
    (∫ ω, |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ| ∂μ) ^ 2 ≤
      (d : ℝ) * ∫ ω, ⟪f₁ (X₁ ω), f₂ (X₂ ω)⟫_ℝ ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [PiLp.inner_apply]
  · have hL2₂' : MemLp (f₂ ∘ X₂) 2 μ := (hX_ident.comp hf₂).memLp_iff.mp hL2₂
    let S₁ : Matrix (Fin d) (Fin d) ℝ := secondMomentMatrix μ (f₁ ∘ X₁)
    have hS₁ : S₁.IsHermitian := isHermitian_secondMomentMatrix μ (f₁ ∘ X₁)
    let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := hS₁.eigenvectorBasis
    have hcoord₁ (n : Fin d) : MemLp (fun ω ↦ ⟪f₁ (X₁ ω), e n⟫_ℝ) 2 μ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (e n)).comp_memLp' hL2₁
    have hcoord₂ (n : Fin d) : MemLp (fun ω ↦ ⟪f₂ (X₁ ω), e n⟫_ℝ) 2 μ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (e n)).comp_memLp' hL2₂
    have hcoord₂' (n : Fin d) : MemLp (fun ω ↦ ⟪f₂ (X₂ ω), e n⟫_ℝ) 2 μ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (e n)).comp_memLp' hL2₂'
    have horth (m n : Fin d) (hmn : m ≠ n) :
        ∫ ω, ⟪f₁ (X₁ ω), e m⟫_ℝ * ⟪f₁ (X₁ ω), e n⟫_ℝ ∂μ = 0 := by
      have hdot := dotProduct_crossSecondMomentMatrix_mulVec hL2₁ hL2₁ (e m).ofLp (e n).ofLp
      have heig : S₁ *ᵥ (e n).ofLp = (hS₁.eigenvalues n) • (e n).ofLp :=
        hS₁.mulVec_eigenvectorBasis n
      have hinner_eq : ∀ ω, ((e m).ofLp ⬝ᵥ (f₁ (X₁ ω)).ofLp) *
          ((e n).ofLp ⬝ᵥ (f₁ (X₁ ω)).ofLp) = ⟪f₁ (X₁ ω), e m⟫_ℝ * ⟪f₁ (X₁ ω), e n⟫_ℝ := fun ω ↦ by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have hdot' : ∫ ω, ⟪f₁ (X₁ ω), e m⟫_ℝ * ⟪f₁ (X₁ ω), e n⟫_ℝ ∂μ =
          (e m).ofLp ⬝ᵥ (S₁ *ᵥ (e n).ofLp) := by
        rw [← integral_congr_ae (Eventually.of_forall hinner_eq)]
        exact hdot.symm
      rw [hdot', heig, dotProduct_smul, smul_eq_mul]
      have he0 : (e m).ofLp ⬝ᵥ (e n).ofLp = 0 := by
        simpa [PiLp.inner_apply, dotProduct, mul_comm] using e.orthonormal.2 hmn
      rw [he0, mul_zero]
    have hident_e (n : Fin d) :
        ∫ ω, ⟪f₂ (X₂ ω), e n⟫_ℝ ^ 2 ∂μ = ∫ ω, ⟪f₂ (X₁ ω), e n⟫_ℝ ^ 2 ∂μ := by
      have hm : Measurable (fun y ↦ ⟪f₂ y, e n⟫_ℝ ^ 2) :=
        (continuous_inner.measurable.comp (hf₂.prodMk measurable_const)).pow_const 2
      exact (hX_ident.comp hm).symm.integral_eq
    have hrhs : ∫ ω, ⟪f₁ (X₁ ω), f₂ (X₂ ω)⟫_ℝ ^ 2 ∂μ =
        ∑ n : Fin d, (∫ ω, ⟪f₁ (X₁ ω), e n⟫_ℝ ^ 2 ∂μ) * (∫ ω, ⟪f₂ (X₁ ω), e n⟫_ℝ ^ 2 ∂μ) := by
      have hexp : (fun ω ↦ ⟪f₁ (X₁ ω), f₂ (X₂ ω)⟫_ℝ ^ 2) =
          fun ω ↦ ∑ p : Fin d × Fin d,
            (⟪f₁ (X₁ ω), e p.1⟫_ℝ * ⟪f₁ (X₁ ω), e p.2⟫_ℝ) *
              (⟪f₂ (X₂ ω), e p.1⟫_ℝ * ⟪f₂ (X₂ ω), e p.2⟫_ℝ) := by
        ext ω
        rw [inner_eq_sum_orthonormalBasis e, sq, Finset.sum_mul]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hindep_term (p : Fin d × Fin d) :
          IndepFun (fun ω ↦ ⟪f₁ (X₁ ω), e p.1⟫_ℝ * ⟪f₁ (X₁ ω), e p.2⟫_ℝ)
            (fun ω ↦ ⟪f₂ (X₂ ω), e p.1⟫_ℝ * ⟪f₂ (X₂ ω), e p.2⟫_ℝ) μ :=
        hX_indep.comp
          ((continuous_inner.measurable.comp (hf₁.prodMk measurable_const)).mul
            (continuous_inner.measurable.comp (hf₁.prodMk measurable_const)))
          ((continuous_inner.measurable.comp (hf₂.prodMk measurable_const)).mul
            (continuous_inner.measurable.comp (hf₂.prodMk measurable_const)))
      have hint_term (p : Fin d × Fin d) :
          Integrable (fun ω ↦ (⟪f₁ (X₁ ω), e p.1⟫_ℝ * ⟪f₁ (X₁ ω), e p.2⟫_ℝ) *
            (⟪f₂ (X₂ ω), e p.1⟫_ℝ * ⟪f₂ (X₂ ω), e p.2⟫_ℝ)) μ :=
        (hindep_term p).integrable_mul ((hcoord₁ p.1).integrable_mul (hcoord₁ p.2))
          ((hcoord₂' p.1).integrable_mul (hcoord₂' p.2))
      rw [hexp, integral_finsetSum _ fun p _ ↦ hint_term p]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
      · have hmul := (hindep_term (m, m)).integral_fun_mul_eq_mul_integral
          ((hcoord₁ m).integrable_mul (hcoord₁ m)).aestronglyMeasurable
          ((hcoord₂' m).integrable_mul (hcoord₂' m)).aestronglyMeasurable
        simp only [← sq] at hmul ⊢
        rw [hmul, hident_e m]
      · intro n _ hnm
        have hmul := (hindep_term (m, n)).integral_fun_mul_eq_mul_integral
          ((hcoord₁ m).integrable_mul (hcoord₁ n)).aestronglyMeasurable
          ((hcoord₂' m).integrable_mul (hcoord₂' n)).aestronglyMeasurable
        rw [hmul, horth m n hnm.symm, zero_mul]
    have hlhs : ∫ ω, |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ| ∂μ ≤
        ∑ n : Fin d, ∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ := by
      have hpt : (fun ω ↦ |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ|) ≤
          fun ω ↦ ∑ n : Fin d, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| := fun ω ↦ by
        dsimp only
        rw [inner_eq_sum_orthonormalBasis e]
        exact Finset.abs_sum_le_sum_abs
          (fun n : Fin d ↦ ⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ) Finset.univ
      have hint_l : Integrable (fun ω ↦ |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ|) μ :=
        (hL2₁.norm.integrable_mul hL2₂.norm).mono'
          (continuous_abs.comp_aestronglyMeasurable
            (continuous_inner.comp_aestronglyMeasurable
              (hL2₁.aestronglyMeasurable.prodMk hL2₂.aestronglyMeasurable)))
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            change |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ| ≤ ‖f₁ (X₁ ω)‖ * ‖f₂ (X₁ ω)‖
            exact abs_real_inner_le_norm _ _)
      have hint_r (n : Fin d) : Integrable (fun ω ↦ |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ|) μ :=
        ((hcoord₁ n).integrable_mul (hcoord₂ n)).abs
      exact (integral_mono hint_l (integrable_finsetSum _ fun n _ ↦ hint_r n) hpt).trans_eq
        (integral_finsetSum _ fun n _ ↦ hint_r n)
    have hlhs_nn : 0 ≤ ∫ ω, |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    have hsum_sq : (∑ n : Fin d, ∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ) ^ 2 ≤
        (d : ℝ) * ∑ n : Fin d, (∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ) ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun n : Fin d ↦ ∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ)
    calc (∫ ω, |⟪f₁ (X₁ ω), f₂ (X₁ ω)⟫_ℝ| ∂μ) ^ 2
        ≤ (∑ n : Fin d, ∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ) ^ 2 :=
          pow_le_pow_left₀ hlhs_nn hlhs 2
      _ ≤ (d : ℝ) * ∑ n : Fin d, (∫ ω, |⟪f₁ (X₁ ω), e n⟫_ℝ * ⟪f₂ (X₁ ω), e n⟫_ℝ| ∂μ) ^ 2 :=
          hsum_sq
      _ ≤ (d : ℝ) * ∑ n : Fin d, (∫ ω, ⟪f₁ (X₁ ω), e n⟫_ℝ ^ 2 ∂μ) *
            (∫ ω, ⟪f₂ (X₁ ω), e n⟫_ℝ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ integral_abs_mul_sq_le (hcoord₁ n) (hcoord₂ n))
            (Nat.cast_nonneg d)
      _ = (d : ℝ) * ∫ ω, ⟪f₁ (X₁ ω), f₂ (X₂ ω)⟫_ℝ ^ 2 ∂μ := by rw [hrhs]

/-- **Trace form of vector decoupling**: for square-integrable random vectors `X, Z`,
`E[|⟪X, Z⟫|]² ≤ d * Tr(E[X Xᵀ] E[Z Zᵀ])`. -/
theorem linear_decoupling_trace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    (∫ ω, |⟪X ω, Z ω⟫_ℝ| ∂μ) ^ 2 ≤
      (d : ℝ) * (secondMomentMatrix μ X * secondMomentMatrix μ Z).trace := by
  let X' : Ω → EuclideanSpace ℝ (Fin d) := hX.aestronglyMeasurable.mk X
  let Z' : Ω → EuclideanSpace ℝ (Fin d) := hZ.aestronglyMeasurable.mk Z
  have hX'_meas : Measurable X' := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hZ'_meas : Measurable Z' := hZ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_ae : X =ᵐ[μ] X' := hX.aestronglyMeasurable.ae_eq_mk
  have hZ'_ae : Z =ᵐ[μ] Z' := hZ.aestronglyMeasurable.ae_eq_mk
  have hX'_lp : MemLp X' 2 μ := hX.ae_eq hX'_ae
  have hZ'_lp : MemLp Z' 2 μ := hZ.ae_eq hZ'_ae
  have hindep : IndepFun (Prod.fst : Ω × Ω → Ω) Prod.snd (μ.prod μ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  have hident : IdentDistrib (Prod.fst : Ω × Ω → Ω) Prod.snd (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by simp⟩
  have hfst_map : (μ.prod μ).map (Prod.fst : Ω × Ω → Ω) = μ := by simp
  have hL2₁ : MemLp (X' ∘ (Prod.fst : Ω × Ω → Ω)) 2 (μ.prod μ) := by
    rw [← memLp_map_measure_iff (by rw [hfst_map]; exact hX'_lp.aestronglyMeasurable)
      measurable_fst.aemeasurable, hfst_map]
    exact hX'_lp
  have hL2₂ : MemLp (Z' ∘ (Prod.fst : Ω × Ω → Ω)) 2 (μ.prod μ) := by
    rw [← memLp_map_measure_iff (by rw [hfst_map]; exact hZ'_lp.aestronglyMeasurable)
      measurable_fst.aemeasurable, hfst_map]
    exact hZ'_lp
  have hdec := linear_decoupling hindep hident hX'_meas hZ'_meas hL2₁ hL2₂
  have hlhs : ∫ p : Ω × Ω, |⟪X' p.1, Z' p.1⟫_ℝ| ∂(μ.prod μ) = ∫ ω, |⟪X ω, Z ω⟫_ℝ| ∂μ := by
    have hmeas : Measurable (fun ω ↦ |⟪X' ω, Z' ω⟫_ℝ|) :=
      continuous_abs.measurable.comp (continuous_inner.measurable.comp (hX'_meas.prodMk hZ'_meas))
    have hmap : ∫ p : Ω × Ω, |⟪X' p.1, Z' p.1⟫_ℝ| ∂(μ.prod μ) = ∫ ω, |⟪X' ω, Z' ω⟫_ℝ| ∂μ := by
      have := integral_map measurable_fst.aemeasurable
        hmeas.aestronglyMeasurable (μ := μ.prod μ)
      simpa only [hfst_map, Function.comp_def] using this.symm
    rw [hmap]
    exact integral_congr_ae (by filter_upwards [hX'_ae, hZ'_ae] with ω h1 h2; rw [h1, h2])
  have hrhs : ∫ p : Ω × Ω, ⟪X' p.1, Z' p.2⟫_ℝ ^ 2 ∂(μ.prod μ) =
      (secondMomentMatrix μ X * secondMomentMatrix μ Z).trace := by
    have hexp : (fun p : Ω × Ω ↦ ⟪X' p.1, Z' p.2⟫_ℝ ^ 2) =
        fun p ↦ ∑ q : Fin d × Fin d,
          (X' p.1 q.1 * X' p.1 q.2) * (Z' p.2 q.1 * Z' p.2 q.2) := by
      ext p
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_q (q : Fin d × Fin d) :
        Integrable (fun p : Ω × Ω ↦ (X' p.1 q.1 * X' p.1 q.2) * (Z' p.2 q.1 * Z' p.2 q.2))
          (μ.prod μ) :=
      ((memLp_coord hX'_lp q.1).integrable_mul (memLp_coord hX'_lp q.2)).mul_prod
        ((memLp_coord hZ'_lp q.1).integrable_mul (memLp_coord hZ'_lp q.2))
    have hprod (q : Fin d × Fin d) :
        (∫ p : Ω × Ω, (X' p.1 q.1 * X' p.1 q.2) * (Z' p.2 q.1 * Z' p.2 q.2) ∂(μ.prod μ)) =
          (∫ x : Ω, X' x q.1 * X' x q.2 ∂μ) * (∫ y : Ω, Z' y q.1 * Z' y q.2 ∂μ) :=
      integral_prod_mul (f := fun x ↦ X' x q.1 * X' x q.2) (g := fun y ↦ Z' y q.1 * Z' y q.2)
    rw [hexp, integral_finsetSum _ fun q _ ↦ hint_q q]
    simp_rw [hprod]
    rw [secondMomentMatrix_congr_ae hX'_ae, secondMomentMatrix_congr_ae hZ'_ae]
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      secondMomentMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (Z' ω i) (Z' ω j))]
  rw [hlhs, hrhs] at hdec
  exact hdec

private lemma trace_mul_secondMomentMatrix_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {φ : Ω → EuclideanSpace ℝ (Fin d)} (hφ : MemLp φ 2 μ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (M * secondMomentMatrix μ φ).trace = ∫ ω, (φ ω).ofLp ⬝ᵥ (M *ᵥ (φ ω).ofLp) ∂μ := by
  have hint (p : Fin d × Fin d) : Integrable (fun ω ↦ M p.1 p.2 * (φ ω p.1 * φ ω p.2)) μ :=
    ((memLp_coord hφ p.1).integrable_mul (memLp_coord hφ p.2)).const_mul _
  have hpt (ω : Ω) : (φ ω).ofLp ⬝ᵥ (M *ᵥ (φ ω).ofLp) =
      ∑ p : Fin d × Fin d, M p.1 p.2 * (φ ω p.1 * φ ω p.2) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ ↦ hint p]
  simp_rw [integral_const_mul]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    secondMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)

private lemma secondMomentMatrix_sub_mean_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : MemLp Z 2 μ) :
    secondMomentMatrix μ (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) = TauCeti.covMatrix (μ.map Z) := by
  let m : EuclideanSpace ℝ (Fin d) := ∫ ω', Z ω' ∂μ
  let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Z ω - m
  have hU : MemLp U 2 μ := hZ.sub (memLp_const m)
  have hmean : ∫ ω, U ω ∂μ = 0 := by
    rw [integral_sub (hZ.integrable one_le_two) (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self]
  rw [secondMomentMatrix_eq_covMatrix_add_outer hU, hmean, WithLp.ofLp_zero,
    Matrix.vecMulVec_zero, add_zero,
    ← crossCovMatrix_self_eq_covMatrix_map hU.aestronglyMeasurable.aemeasurable]
  have hshift : crossCovMatrix μ U U = crossCovMatrix μ Z Z := by
    ext i j
    simp only [crossCovMatrix_apply, U, PiLp.sub_apply]
    exact (covariance_sub_const_right ((memLp_coord hZ j).integrable one_le_two) (m j)).trans
      (covariance_sub_const_left ((memLp_coord hZ i).integrable one_le_two) (m i))
  rw [hshift, crossCovMatrix_self_eq_covMatrix_map hZ.aestronglyMeasurable.aemeasurable]

/-- **Centered vector decoupling corollary**: for `θHat` with the same distribution as `θ` and
any `φ ∈ L²`, `E[|⟪θHat - E[θHat], φ⟫|]² ≤ d * E[φᵀ Cov(θ) φ]`. -/
theorem cor_linear_decoupling_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {θ θHat φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθHat : MemLp θHat 2 μ) (hφ : MemLp φ 2 μ)
    (h_ident : IdentDistrib θHat θ μ μ) :
    (∫ ω, |⟪θHat ω - ∫ ω', θHat ω' ∂μ, φ ω⟫_ℝ| ∂μ) ^ 2 ≤
      (d : ℝ) * ∫ ω, (φ ω).ofLp ⬝ᵥ (TauCeti.covMatrix (μ.map θ) *ᵥ (φ ω).ofLp) ∂μ := by
  have hdec := linear_decoupling_trace (hθHat.sub (memLp_const (∫ ω', θHat ω' ∂μ))) hφ
  change (∫ ω, |⟪θHat ω - ∫ ω', θHat ω' ∂μ, φ ω⟫_ℝ| ∂μ) ^ 2 ≤
    (d : ℝ) * (secondMomentMatrix μ (fun ω ↦ θHat ω - ∫ ω', θHat ω' ∂μ) *
      secondMomentMatrix μ φ).trace at hdec
  have hcov : secondMomentMatrix μ (fun ω ↦ θHat ω - ∫ ω', θHat ω' ∂μ) =
      TauCeti.covMatrix (μ.map θ) := by
    rw [secondMomentMatrix_sub_mean_eq_covMatrix hθHat, h_ident.map_eq]
  rw [hcov, trace_mul_secondMomentMatrix_eq_integral hφ (TauCeti.covMatrix (μ.map θ))] at hdec
  exact hdec

/-- **Difference vector decoupling corollary**: for an independent copy `θHat` of `θ` and any
`φ ∈ L²`, `E[|⟪θHat - θ, φ⟫|]² ≤ 2 d * E[φᵀ Cov(θ) φ]`. -/
theorem cor_linear_decoupling_diff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {θ θHat φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hθHat : MemLp θHat 2 μ) (hφ : MemLp φ 2 μ)
    (h_indep : IndepFun θHat θ μ) (h_ident : IdentDistrib θHat θ μ μ) :
    (∫ ω, |⟪θHat ω - θ ω, φ ω⟫_ℝ| ∂μ) ^ 2 ≤
      2 * (d : ℝ) * ∫ ω, (φ ω).ofLp ⬝ᵥ (TauCeti.covMatrix (μ.map θ) *ᵥ (φ ω).ofLp) ∂μ := by
  have hdec := linear_decoupling_trace (hθHat.sub hθ) hφ
  let m : EuclideanSpace ℝ (Fin d) := ∫ ω', θ ω' ∂μ
  have hm_hat : ∫ ω', θHat ω' ∂μ = m := h_ident.integral_eq
  let U : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ θHat ω - m
  let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ θ ω - m
  have hU : MemLp U 2 μ := hθHat.sub (memLp_const m)
  have hV : MemLp V 2 μ := hθ.sub (memLp_const m)
  have hU_mean : ∫ ω, U ω ∂μ = 0 := by
    rw [integral_sub (hθHat.integrable one_le_two) (integrable_const m), hm_hat, integral_const,
      probReal_univ, one_smul, sub_self]
  have hUV_indep : IndepFun U V μ :=
    h_indep.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  have hcross0 : crossSecondMomentMatrix μ U V = 0 := by
    ext i j
    simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply]
    have hij_indep : IndepFun (fun ω ↦ U ω i) (fun ω ↦ V ω j) μ :=
      hUV_indep.comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
    rw [hij_indep.integral_fun_mul_eq_mul_integral
      (memLp_coord hU i).aestronglyMeasurable
      (memLp_coord hV j).aestronglyMeasurable]
    have hUi0 : ∫ ω, U ω i ∂μ = 0 := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hU.integrable one_le_two)
      rw [hU_mean, map_zero] at this
      exact this
    rw [hUi0, zero_mul]
  have hS_U : secondMomentMatrix μ U = TauCeti.covMatrix (μ.map θ) := by
    have hU' : U = fun ω ↦ θHat ω - ∫ ω', θHat ω' ∂μ := by simp [U, hm_hat]
    rw [hU', secondMomentMatrix_sub_mean_eq_covMatrix hθHat, h_ident.map_eq]
  have hS_V : secondMomentMatrix μ V = TauCeti.covMatrix (μ.map θ) :=
    secondMomentMatrix_sub_mean_eq_covMatrix hθ
  have hS_diff : secondMomentMatrix μ (θHat - θ) = (2 : ℝ) • TauCeti.covMatrix (μ.map θ) := by
    let C : Fin d → Fin d → ℝ := TauCeti.covMatrix (μ.map θ)
    ext i j
    change ∫ ω, (θHat ω i - θ ω i) * (θHat ω j - θ ω j) ∂μ = 2 * C i j
    have h1 : Integrable (fun ω ↦ U ω i * U ω j) μ :=
      (memLp_coord hU i).integrable_mul (memLp_coord hU j)
    have h2 : Integrable (fun ω ↦ U ω i * V ω j) μ :=
      (memLp_coord hU i).integrable_mul (memLp_coord hV j)
    have h3 : Integrable (fun ω ↦ V ω i * U ω j) μ :=
      (memLp_coord hV i).integrable_mul (memLp_coord hU j)
    have h4 : Integrable (fun ω ↦ V ω i * V ω j) μ :=
      (memLp_coord hV i).integrable_mul (memLp_coord hV j)
    have hpt : (fun ω ↦ (θHat ω i - θ ω i) * (θHat ω j - θ ω j)) =
        fun ω ↦ (U ω i * U ω j - U ω i * V ω j) - (V ω i * U ω j - V ω i * V ω j) := by
      ext ω; simp only [U, V, PiLp.sub_apply]; ring
    have hisub := integral_sub (f := fun ω ↦ U ω i * U ω j - U ω i * V ω j)
      (g := fun ω ↦ V ω i * U ω j - V ω i * V ω j) (h1.sub h2) (h3.sub h4)
    have hisub1 := integral_sub (f := fun ω ↦ U ω i * U ω j)
      (g := fun ω ↦ U ω i * V ω j) h1 h2
    have hisub2 := integral_sub (f := fun ω ↦ V ω i * U ω j)
      (g := fun ω ↦ V ω i * V ω j) h3 h4
    rw [hpt, hisub, hisub1, hisub2]
    have hc1 : ∫ ω, U ω i * V ω j ∂μ = 0 := congrFun (congrFun hcross0 i) j
    have hc2 : ∫ ω, V ω i * U ω j ∂μ = 0 := by
      have hcomm : (fun ω ↦ V ω i * U ω j) = (fun ω ↦ U ω j * V ω i) :=
        funext fun ω ↦ mul_comm _ _
      rw [hcomm]
      exact congrFun (congrFun hcross0 j) i
    have hu_ij : ∫ ω, U ω i * U ω j ∂μ = C i j := congrFun (congrFun hS_U i) j
    have hv_ij : ∫ ω, V ω i * V ω j ∂μ = C i j := congrFun (congrFun hS_V i) j
    rw [hc1, hc2, hu_ij, hv_ij]; ring
  rw [hS_diff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_secondMomentMatrix_eq_integral hφ (TauCeti.covMatrix (μ.map θ))] at hdec
  rw [mul_left_comm (d : ℝ) 2, ← mul_assoc] at hdec
  simpa only [Pi.sub_apply] using hdec

end UnconditionalDecoupling

/-! ### 3. Conditional Vector Decoupling -/

section ConditionalDecoupling

private lemma condIndepFun_congr_ae {Ω ℋ β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℋ] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {H_map : Ω → ℋ} (hH : Measurable H_map) {f f' : Ω → β} {g g' : Ω → γ}
    (hfg : f ⟂ᵢ[H_map, hH; μ] g) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    f' ⟂ᵢ[H_map, hH; μ] g' := by
  refine Kernel.IndepFun.congr' hfg ?_ ?_
  · refine Measure.ae_ae_of_ae_comp ?_
    rwa [condExpKernel_comp_trim hH.comap_le]
  · refine Measure.ae_ae_of_ae_comp ?_
    rwa [condExpKernel_comp_trim hH.comap_le]

private lemma condDistrib_triple_ae_eq {Ω ℋ β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℋ] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H_map : Ω → ℋ} (hH : Measurable H_map)
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : f ⟂ᵢ[H_map, hH; μ] g) :
    condDistrib (fun ω ↦ (f ω, g ω)) H_map μ =ᵐ[μ.map H_map]
      condDistrib f H_map μ ×ₖ condDistrib g H_map μ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hH.aemeasurable (hf.prodMk hg).aemeasurable ?_
  have h1 := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hf hg hH).mp hfg
  rw [← Measure.compProd_eq_comp_prod] at h1
  exact h1

private lemma condExp_quadForm_condDistrib_ae {Ω ℋ α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_map : Ω → ℋ} (hH : Measurable H_map) {d : ℕ}
    {θ θ' φ φ' : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hθ'_ae : θ =ᵐ[μ] θ') (hφ'_ae : φ =ᵐ[μ] φ')
    {Y : Ω → α} (hY_meas : Measurable Y)
    (π₂ : α → EuclideanSpace ℝ (Fin d)) (hπ₂_meas : Measurable π₂) (hπ₂_eq : ∀ ω, π₂ (Y ω) = θ' ω)
    (π₃ : α → EuclideanSpace ℝ (Fin d)) (hπ₃_meas : Measurable π₃) (hπ₃_eq : ∀ ω, π₃ (Y ω) = φ' ω)
    (hmem_π₂ : ∀ᵐ h ∂μ.map H_map, MemLp π₂ 2 (condDistrib Y H_map μ h))
    (h_quad_int : Integrable (fun ω ↦ (φ ω).ofLp ⬝ᵥ
      (condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω *ᵥ
        (φ ω).ofLp)) μ) :
    μ[fun ω ↦ (φ ω).ofLp ⬝ᵥ
      (condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω *ᵥ (φ ω).ofLp) |
        MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ z, (π₃ z).ofLp ⬝ᵥ
        (TauCeti.covMatrix ((condDistrib Y H_map μ (H_map ω)).map π₂) *ᵥ (π₃ z).ofLp)
        ∂condDistrib Y H_map μ (H_map ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let κ : Kernel ℋ α := condDistrib Y H_map μ
  have hθ'_lp : MemLp θ' 2 μ := hθ.ae_eq hθ'_ae
  let cov₂ : ℋ → Matrix (Fin d) (Fin d) ℝ := fun h ↦ TauCeti.covMatrix ((κ h).map π₂)
  have hcov₂_meas : Measurable cov₂ := by
    refine Measurable.of_eval_matrix cov₂ fun i j ↦ ?_
    let mi : ℋ → ℝ := fun h ↦ ∫ z : α, π₂ z i ∂κ h
    let mj : ℋ → ℝ := fun h ↦ ∫ z : α, π₂ z j ∂κ h
    have hmi_sm : StronglyMeasurable mi :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hπ₂_meas).comp
        measurable_snd).stronglyMeasurable.integral_condDistrib
    have hmj_sm : StronglyMeasurable mj :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hπ₂_meas).comp
        measurable_snd).stronglyMeasurable.integral_condDistrib
    have hentry : (fun h ↦ cov₂ h i j) =
        fun h ↦ ∫ z : α, (π₂ z i - mi h) * (π₂ z j - mj h) ∂κ h := by
      ext h
      simp only [cov₂, TauCeti.covMatrix_apply, covariance]
      have hmi_eq : (∫ x : E, x i ∂(κ h).map π₂) = mi h :=
        integral_map hπ₂_meas.aemeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      have hmj_eq : (∫ x : E, x j ∂(κ h).map π₂) = mj h :=
        integral_map hπ₂_meas.aemeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      rw [hmi_eq, hmj_eq]
      exact integral_map hπ₂_meas.aemeasurable
        (f := fun x : E ↦ (x i - mi h) * (x j - mj h)) (by fun_prop)
    rw [hentry]
    have hg_meas : Measurable (fun p : ℋ × α ↦ (π₂ p.2 i - mi p.1) * (π₂ p.2 j - mj p.1)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hπ₂_meas.comp measurable_snd)).sub
        (hmi_sm.measurable.comp measurable_fst)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp (hπ₂_meas.comp measurable_snd)).sub
          (hmj_sm.measurable.comp measurable_fst))
    exact hg_meas.stronglyMeasurable.integral_condDistrib.measurable
  have hcov₂_ae : (fun ω ↦ cov₂ (H_map ω)) =ᵐ[μ]
      condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ := by
    have hentry (p : Fin d × Fin d) : ∀ᵐ ω ∂μ, cov₂ (H_map ω) p.1 p.2 =
        condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω p.1 p.2 := by
      have h1 := condExp_ae_eq_integral_condDistrib hH hY_meas.aemeasurable
        (f := fun z : α ↦ π₂ z p.1 * π₂ z p.2)
        (((EuclideanSpace.proj (𝕜 := ℝ) p.1).measurable.comp hπ₂_meas).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp hπ₂_meas)).stronglyMeasurable
        (((memLp_coord hθ'_lp p.1).integrable_mul (memLp_coord hθ'_lp p.2)).congr
          (Eventually.of_forall fun ω ↦ by simp [hπ₂_eq]))
      have h2 := condExp_ae_eq_integral_condDistrib hH hY_meas.aemeasurable
        (f := fun z : α ↦ π₂ z p.1)
        ((EuclideanSpace.proj (𝕜 := ℝ) p.1).measurable.comp hπ₂_meas).stronglyMeasurable
        (((memLp_coord hθ'_lp p.1).integrable one_le_two).congr
          (Eventually.of_forall fun ω ↦ by simp [hπ₂_eq]))
      have h3 := condExp_ae_eq_integral_condDistrib hH hY_meas.aemeasurable
        (f := fun z : α ↦ π₂ z p.2)
        ((EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp hπ₂_meas).stronglyMeasurable
        (((memLp_coord hθ'_lp p.2).integrable one_le_two).congr
          (Eventually.of_forall fun ω ↦ by simp [hπ₂_eq]))
      have hcomp := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := μ)
        (m := MeasurableSpace.comap H_map inferInstance) hH.comap_le
        (memLp_coord hθ p.1) (memLp_coord hθ p.2)
      have hc1 : μ[fun ω ↦ π₂ (Y ω) p.1 * π₂ (Y ω) p.2 |
          MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
          μ[fun ω ↦ θ ω p.1 * θ ω p.2 | MeasurableSpace.comap H_map inferInstance] :=
        condExp_congr_ae (by filter_upwards [hθ'_ae] with ω hω; simp [hπ₂_eq, hω])
      have hc2 : μ[fun ω ↦ π₂ (Y ω) p.1 | MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
          μ[fun ω ↦ θ ω p.1 | MeasurableSpace.comap H_map inferInstance] :=
        condExp_congr_ae (by filter_upwards [hθ'_ae] with ω hω; simp [hπ₂_eq, hω])
      have hc3 : μ[fun ω ↦ π₂ (Y ω) p.2 | MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
          μ[fun ω ↦ θ ω p.2 | MeasurableSpace.comap H_map inferInstance] :=
        condExp_congr_ae (by filter_upwards [hθ'_ae] with ω hω; simp [hπ₂_eq, hω])
      filter_upwards [ae_of_ae_map hH.aemeasurable hmem_π₂, h1, h2, h3, hc1, hc2, hc3, hcomp] with
        ω hm2 e1 e2 e3 c1 c2 c3 comp
      have hcov_eq : cov₂ (H_map ω) p.1 p.2 =
          (∫ z, π₂ z p.1 * π₂ z p.2 ∂κ (H_map ω)) -
            (∫ z, π₂ z p.1 ∂κ (H_map ω)) * (∫ z, π₂ z p.2 ∂κ (H_map ω)) := by
        simp only [cov₂, TauCeti.covMatrix_apply]
        have hmap_cov := covariance_map
          (X := fun z : EuclideanSpace ℝ (Fin d) ↦ z p.1)
          (Y := fun z : EuclideanSpace ℝ (Fin d) ↦ z p.2)
          (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.aestronglyMeasurable
          hπ₂_meas.aemeasurable (μ := κ (H_map ω))
        rw [hmap_cov]
        exact covariance_eq_sub (memLp_coord hm2 p.1) (memLp_coord hm2 p.2)
      rw [hcov_eq]
      change (∫ z, π₂ z p.1 * π₂ z p.2 ∂κ (H_map ω)) -
        (∫ z, π₂ z p.1 ∂κ (H_map ω)) * (∫ z, π₂ z p.2 ∂κ (H_map ω)) =
        condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω p.1 p.2
      rw [← e1, ← e2, ← e3, c1, c2, c3]
      have hcov_def_eq : cov[fun ω ↦ (θ ω).ofLp p.1, fun ω ↦ (θ ω).ofLp p.2; μ |
          MeasurableSpace.comap H_map inferInstance] ω =
          condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω p.1 p.2 := by
        rw [condCov_def, condCovMatrix_apply]; rfl
      exact comp.symm.trans hcov_def_eq
    filter_upwards [ae_all_iff.mpr hentry] with ω hω
    ext i j; exact hω (i, j)
  let f_rhs : ℋ × α → ℝ := fun p ↦ (π₃ p.2).ofLp ⬝ᵥ (cov₂ p.1 *ᵥ (π₃ p.2).ofLp)
  have hf_rhs_sm : StronglyMeasurable f_rhs := by
    have hsum : f_rhs = fun p ↦ ∑ i : Fin d, ∑ j : Fin d, π₃ p.2 i * (cov₂ p.1 i j * π₃ p.2 j) := by
      ext p; simp [f_rhs, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hπ₃_meas.comp measurable_snd)).mul
        (((Matrix.measurable_apply (i := i) (j := j)).comp (hcov₂_meas.comp measurable_fst)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp
            (hπ₃_meas.comp measurable_snd)))).stronglyMeasurable
  have hf_rhs_ae : (fun ω ↦ f_rhs (H_map ω, Y ω)) =ᵐ[μ]
      fun ω ↦ (φ ω).ofLp ⬝ᵥ
        (condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω *ᵥ (φ ω).ofLp) := by
    filter_upwards [hcov₂_ae, hφ'_ae] with ω hc hf
    simp only [f_rhs, hπ₃_eq, hc, hf]
  have hprod := condExp_prod_ae_eq_integral_condDistrib hH hY_meas.aemeasurable hf_rhs_sm
    (h_quad_int.congr hf_rhs_ae.symm)
  exact (condExp_congr_ae hf_rhs_ae.symm).trans hprod

/-- **Conditional centered vector decoupling**: given a history map `H_map`, `θHat` with the
same conditional distribution as `θ` given `H_map`, and any `φ ∈ L²`,
`E[|⟪θHat - E[θHat | m], φ⟫| | m]² ≤ d * E[φᵀ Cov(θ | m) φ | m]` almost surely. -/
theorem condExp_linear_decoupling_centered {Ω ℋ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_map : Ω → ℋ} (hH : Measurable H_map) {d : ℕ}
    {θ θHat φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hθHat : MemLp θHat 2 μ) (hφ : MemLp φ 2 μ)
    (h_ident : condDistrib θHat H_map μ =ᵐ[μ.map H_map] condDistrib θ H_map μ)
    (h_quad_int : Integrable (fun ω ↦ (φ ω).ofLp ⬝ᵥ
      (condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω *ᵥ
        (φ ω).ofLp)) μ) :
    let m := MeasurableSpace.comap H_map inferInstance
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ |⟪θHat ω' - μ[θHat | m] ω', φ ω'⟫_ℝ| | m] ω ^ 2 ≤
        (d : ℝ) * μ[fun ω' ↦ (φ ω').ofLp ⬝ᵥ
          (condCovMatrix μ m θ θ ω' *ᵥ (φ ω').ofLp) | m] ω := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let θ' : Ω → E := hθ.aestronglyMeasurable.mk θ
  let θHat' : Ω → E := hθHat.aestronglyMeasurable.mk θHat
  let φ' : Ω → E := hφ.aestronglyMeasurable.mk φ
  have hθ'_meas : Measurable θ' := hθ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθHat'_meas : Measurable θHat' := hθHat.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ'_meas : Measurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθ'_ae : θ =ᵐ[μ] θ' := hθ.aestronglyMeasurable.ae_eq_mk
  have hθHat'_ae : θHat =ᵐ[μ] θHat' := hθHat.aestronglyMeasurable.ae_eq_mk
  have hφ'_ae : φ =ᵐ[μ] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hθ'_lp : MemLp θ' 2 μ := hθ.ae_eq hθ'_ae
  have hθHat'_lp : MemLp θHat' 2 μ := hθHat.ae_eq hθHat'_ae
  have hφ'_lp : MemLp φ' 2 μ := hφ.ae_eq hφ'_ae
  have h_ident' : condDistrib θHat' H_map μ =ᵐ[μ.map H_map] condDistrib θ' H_map μ := by
    rw [condDistrib_congr_left hθHat'_ae.symm, condDistrib_congr_left hθ'_ae.symm]
    exact h_ident
  let Y : Ω → E × E × E := fun ω ↦ (θHat' ω, θ' ω, φ' ω)
  have hY_meas : Measurable Y := hθHat'_meas.prodMk (hθ'_meas.prodMk hφ'_meas)
  let κ : Kernel ℋ (E × E × E) := condDistrib Y H_map μ
  let π₁ : E × E × E → E := fun z ↦ z.1
  let π₂ : E × E × E → E := fun z ↦ z.2.1
  let π₃ : E × E × E → E := fun z ↦ z.2.2
  have hπ₁_meas : Measurable π₁ := measurable_fst
  have hπ₂_meas : Measurable π₂ := measurable_fst.comp measurable_snd
  have hπ₃_meas : Measurable π₃ := measurable_snd.comp measurable_snd
  have hmap_π₁ : ∀ᵐ h ∂μ.map H_map, (κ h).map π₁ = condDistrib θHat' H_map μ h := by
    filter_upwards [(condDistrib_comp hH.aemeasurable hY_meas.aemeasurable hπ₁_meas).symm] with
      h hh
    rwa [Kernel.map_apply _ hπ₁_meas] at hh
  have hmap_π₂ : ∀ᵐ h ∂μ.map H_map, (κ h).map π₂ = condDistrib θ' H_map μ h := by
    filter_upwards [(condDistrib_comp hH.aemeasurable hY_meas.aemeasurable hπ₂_meas).symm] with
      h hh
    rwa [Kernel.map_apply _ hπ₂_meas] at hh
  have hmem_π₁ : ∀ᵐ h ∂μ.map H_map, MemLp π₁ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₁ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hθHat'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₁_meas.aestronglyMeasurable).mpr hh
  have hmem_π₂ : ∀ᵐ h ∂μ.map H_map, MemLp π₂ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₂ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hθ'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₂_meas.aestronglyMeasurable).mpr hh
  have hmem_π₃ : ∀ᵐ h ∂μ.map H_map, MemLp π₃ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₃ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hφ'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₃_meas.aestronglyMeasurable).mpr hh
  have hpt_h : ∀ᵐ h ∂μ.map H_map,
      (∫ z, |⟪π₁ z - ∫ z', π₁ z' ∂κ h, π₃ z⟫_ℝ| ∂κ h) ^ 2 ≤
        (d : ℝ) * ∫ z, (π₃ z).ofLp ⬝ᵥ (TauCeti.covMatrix ((κ h).map π₂) *ᵥ (π₃ z).ofLp) ∂κ h := by
    filter_upwards [hmap_π₁, hmap_π₂, h_ident', hmem_π₁, hmem_π₂, hmem_π₃] with
      h hm1 hm2 hid h1 h2 h3
    exact cor_linear_decoupling_centered h1 h3
      ⟨hπ₁_meas.aemeasurable, hπ₂_meas.aemeasurable, by rw [hm1, hm2, hid]⟩
  let mean₁ : ℋ → E := fun h ↦ ∫ z', π₁ z' ∂κ h
  have hmean₁_sm : StronglyMeasurable mean₁ :=
    (hπ₁_meas.stronglyMeasurable.comp_measurable measurable_snd).integral_condDistrib
  have hmean₁_eq : μ[θHat | MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
      fun ω ↦ mean₁ (H_map ω) :=
    (condExp_congr_ae hθHat'_ae).trans (condExp_ae_eq_integral_condDistrib hH hY_meas.aemeasurable
      hπ₁_meas.stronglyMeasurable (hθHat'_lp.integrable one_le_two))
  let f_lhs : ℋ × (E × E × E) → ℝ := fun p ↦ |⟪π₁ p.2 - mean₁ p.1, π₃ p.2⟫_ℝ|
  have hf_lhs_sm : StronglyMeasurable f_lhs :=
    (continuous_abs.measurable.comp (continuous_inner.measurable.comp
      (((hπ₁_meas.comp measurable_snd).sub (hmean₁_sm.measurable.comp measurable_fst)).prodMk
        (hπ₃_meas.comp measurable_snd)))).stronglyMeasurable
  have hf_lhs_ae : (fun ω ↦ f_lhs (H_map ω, Y ω)) =ᵐ[μ]
      fun ω ↦ |⟪θHat ω - μ[θHat | MeasurableSpace.comap H_map inferInstance] ω, φ ω⟫_ℝ| := by
    filter_upwards [hmean₁_eq, hθHat'_ae, hφ'_ae] with ω hm h1 h2
    simp only [f_lhs, Y, π₁, π₃, hm, h1, h2]
  have hint_lhs : Integrable
      (fun ω ↦ |⟪θHat ω - μ[θHat | MeasurableSpace.comap H_map inferInstance] ω, φ ω⟫_ℝ|) μ := by
    let m := MeasurableSpace.comap H_map inferInstance
    have hsub := hθHat.sub (hθHat.condExp (m := m) one_le_two)
    exact (hsub.norm.integrable_mul hφ.norm).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hsub.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        change |⟪θHat ω - μ[θHat | m] ω, φ ω⟫_ℝ| ≤ ‖θHat ω - μ[θHat | m] ω‖ * ‖φ ω‖
        exact abs_real_inner_le_norm _ _)
  have hlhs_ce :
      μ[fun ω ↦ |⟪θHat ω - μ[θHat | MeasurableSpace.comap H_map inferInstance] ω, φ ω⟫_ℝ| |
        MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, |⟪π₁ z - mean₁ (H_map ω), π₃ z⟫_ℝ| ∂κ (H_map ω) :=
    (condExp_congr_ae hf_lhs_ae.symm).trans
      (condExp_prod_ae_eq_integral_condDistrib hH hY_meas.aemeasurable hf_lhs_sm
        (hint_lhs.congr hf_lhs_ae.symm))
  have hrhs_ce := condExp_quadForm_condDistrib_ae hH hθ hθ'_ae hφ'_ae hY_meas
    π₂ hπ₂_meas (fun _ ↦ rfl) π₃ hπ₃_meas (fun _ ↦ rfl) hmem_π₂ h_quad_int
  filter_upwards [ae_of_ae_map hH.aemeasurable hpt_h, hlhs_ce, hrhs_ce] with ω hω hl hr
  rw [hl, hr]
  exact hω

/-- **Conditional difference vector decoupling**: given a history map `H_map`, conditionally
independent identically distributed `θHat, θ` given `H_map`, and any `φ ∈ L²`,
`E[|⟪θHat - θ, φ⟫| | m]² ≤ 2 d * E[φᵀ Cov(θ | m) φ | m]` almost surely. -/
theorem condExp_linear_decoupling_diff {Ω ℋ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℋ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H_map : Ω → ℋ} (hH : Measurable H_map) {d : ℕ}
    {θ θHat φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 μ) (hθHat : MemLp θHat 2 μ) (hφ : MemLp φ 2 μ)
    (h_indep : θHat ⟂ᵢ[H_map, hH; μ] θ)
    (h_ident : condDistrib θHat H_map μ =ᵐ[μ.map H_map] condDistrib θ H_map μ)
    (h_quad_int : Integrable (fun ω ↦ (φ ω).ofLp ⬝ᵥ
      (condCovMatrix μ (MeasurableSpace.comap H_map inferInstance) θ θ ω *ᵥ
        (φ ω).ofLp)) μ) :
    let m := MeasurableSpace.comap H_map inferInstance
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ |⟪θHat ω' - θ ω', φ ω'⟫_ℝ| | m] ω ^ 2 ≤
        2 * (d : ℝ) * μ[fun ω' ↦ (φ ω').ofLp ⬝ᵥ
          (condCovMatrix μ m θ θ ω' *ᵥ (φ ω').ofLp) | m] ω := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let θ' : Ω → E := hθ.aestronglyMeasurable.mk θ
  let θHat' : Ω → E := hθHat.aestronglyMeasurable.mk θHat
  let φ' : Ω → E := hφ.aestronglyMeasurable.mk φ
  have hθ'_meas : Measurable θ' := hθ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθHat'_meas : Measurable θHat' := hθHat.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ'_meas : Measurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hθ'_ae : θ =ᵐ[μ] θ' := hθ.aestronglyMeasurable.ae_eq_mk
  have hθHat'_ae : θHat =ᵐ[μ] θHat' := hθHat.aestronglyMeasurable.ae_eq_mk
  have hφ'_ae : φ =ᵐ[μ] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hθ'_lp : MemLp θ' 2 μ := hθ.ae_eq hθ'_ae
  have hθHat'_lp : MemLp θHat' 2 μ := hθHat.ae_eq hθHat'_ae
  have hφ'_lp : MemLp φ' 2 μ := hφ.ae_eq hφ'_ae
  have h_indep' : θHat' ⟂ᵢ[H_map, hH; μ] θ' :=
    condIndepFun_congr_ae hH h_indep hθHat'_ae hθ'_ae
  have h_ident' : condDistrib θHat' H_map μ =ᵐ[μ.map H_map] condDistrib θ' H_map μ := by
    rw [condDistrib_congr_left hθHat'_ae.symm, condDistrib_congr_left hθ'_ae.symm]
    exact h_ident
  let Y : Ω → E × E × E := fun ω ↦ (θHat' ω, θ' ω, φ' ω)
  have hY_meas : Measurable Y := hθHat'_meas.prodMk (hθ'_meas.prodMk hφ'_meas)
  let κ : Kernel ℋ (E × E × E) := condDistrib Y H_map μ
  let π₁ : E × E × E → E := fun z ↦ z.1
  let π₂ : E × E × E → E := fun z ↦ z.2.1
  let π₃ : E × E × E → E := fun z ↦ z.2.2
  have hπ₁_meas : Measurable π₁ := measurable_fst
  have hπ₂_meas : Measurable π₂ := measurable_fst.comp measurable_snd
  have hπ₃_meas : Measurable π₃ := measurable_snd.comp measurable_snd
  have hmap_π₁ : ∀ᵐ h ∂μ.map H_map, (κ h).map π₁ = condDistrib θHat' H_map μ h := by
    filter_upwards [(condDistrib_comp hH.aemeasurable hY_meas.aemeasurable hπ₁_meas).symm] with
      h hh
    rwa [Kernel.map_apply _ hπ₁_meas] at hh
  have hmap_π₂ : ∀ᵐ h ∂μ.map H_map, (κ h).map π₂ = condDistrib θ' H_map μ h := by
    filter_upwards [(condDistrib_comp hH.aemeasurable hY_meas.aemeasurable hπ₂_meas).symm] with
      h hh
    rwa [Kernel.map_apply _ hπ₂_meas] at hh
  have hmap_π₁₂ : ∀ᵐ h ∂μ.map H_map,
      (κ h).map (fun z ↦ (π₁ z, π₂ z)) = condDistrib (fun ω ↦ (θHat' ω, θ' ω)) H_map μ h := by
    filter_upwards [(condDistrib_comp hH.aemeasurable hY_meas.aemeasurable
      (hπ₁_meas.prodMk hπ₂_meas)).symm] with h hh
    rwa [Kernel.map_apply _ (hπ₁_meas.prodMk hπ₂_meas)] at hh
  have htriple := condDistrib_triple_ae_eq hH hθHat'_meas hθ'_meas h_indep'
  have hmem_π₁ : ∀ᵐ h ∂μ.map H_map, MemLp π₁ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₁ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hθHat'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₁_meas.aestronglyMeasurable).mpr hh
  have hmem_π₂ : ∀ᵐ h ∂μ.map H_map, MemLp π₂ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₂ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hθ'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₂_meas.aestronglyMeasurable).mpr hh
  have hmem_π₃ : ∀ᵐ h ∂μ.map H_map, MemLp π₃ 2 (κ h) := by
    have hint : Integrable (fun p : ℋ × (E × E × E) ↦ ‖π₃ p.2‖ ^ 2)
        (μ.map fun ω ↦ (H_map ω, Y ω)) := by
      rw [integrable_map_measure (by fun_prop) (hH.prodMk hY_meas).aemeasurable]
      exact hφ'_lp.integrable_norm_pow two_ne_zero
    filter_upwards [hint.condDistrib_ae_map hH.aemeasurable hY_meas.aemeasurable] with h hh
    exact (memLp_two_iff_integrable_sq_norm hπ₃_meas.aestronglyMeasurable).mpr hh
  have hpt_h : ∀ᵐ h ∂μ.map H_map,
      (∫ z, |⟪π₁ z - π₂ z, π₃ z⟫_ℝ| ∂κ h) ^ 2 ≤
        2 * (d : ℝ) * ∫ z,
          (π₃ z).ofLp ⬝ᵥ (TauCeti.covMatrix ((κ h).map π₂) *ᵥ (π₃ z).ofLp) ∂κ h := by
    filter_upwards [hmap_π₁, hmap_π₂, hmap_π₁₂, htriple, h_ident', hmem_π₁, hmem_π₂, hmem_π₃] with
      h hm1 hm2 hm12 htr hid h1 h2 h3
    have hind_π : IndepFun π₁ π₂ (κ h) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hπ₁_meas.aemeasurable hπ₂_meas.aemeasurable,
        hm12, htr, Kernel.prod_apply, hm1, hm2]
    exact cor_linear_decoupling_diff h2 h1 h3 hind_π
      ⟨hπ₁_meas.aemeasurable, hπ₂_meas.aemeasurable, by rw [hm1, hm2, hid]⟩
  have hf_lhs_ae : (fun ω ↦ |⟪π₁ (Y ω) - π₂ (Y ω), π₃ (Y ω)⟫_ℝ|) =ᵐ[μ]
      fun ω ↦ |⟪θHat ω - θ ω, φ ω⟫_ℝ| := by
    filter_upwards [hθHat'_ae, hθ'_ae, hφ'_ae] with ω h1 h2 h3
    simp only [Y, π₁, π₂, π₃, h1, h2, h3]
  have hint_lhs : Integrable (fun ω ↦ |⟪θHat ω - θ ω, φ ω⟫_ℝ|) μ := by
    have hsub := hθHat.sub hθ
    exact (hsub.norm.integrable_mul hφ.norm).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (continuous_inner.comp_aestronglyMeasurable
          (hsub.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable)))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        change |⟪θHat ω - θ ω, φ ω⟫_ℝ| ≤ ‖θHat ω - θ ω‖ * ‖φ ω‖
        exact abs_real_inner_le_norm _ _)
  have hlhs_ce :
      μ[fun ω ↦ |⟪θHat ω - θ ω, φ ω⟫_ℝ| | MeasurableSpace.comap H_map inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ z, |⟪π₁ z - π₂ z, π₃ z⟫_ℝ| ∂κ (H_map ω) := by
    have hcont : Continuous (fun z : E × E × E ↦ |⟪π₁ z - π₂ z, π₃ z⟫_ℝ|) :=
      ((continuous_fst.sub (continuous_fst.comp continuous_snd)).inner
        (continuous_snd.comp continuous_snd)).abs
    exact (condExp_congr_ae hf_lhs_ae.symm).trans
      (condExp_ae_eq_integral_condDistrib hH hY_meas.aemeasurable
        hcont.stronglyMeasurable (hint_lhs.congr hf_lhs_ae.symm))
  have hrhs_ce := condExp_quadForm_condDistrib_ae hH hθ hθ'_ae hφ'_ae hY_meas
    π₂ hπ₂_meas (fun _ ↦ rfl) π₃ hπ₃_meas (fun _ ↦ rfl) hmem_π₂ h_quad_int
  filter_upwards [ae_of_ae_map hH.aemeasurable hpt_h, hlhs_ce, hrhs_ce] with ω hω hl hr
  rw [hl, hr]
  exact hω

end ConditionalDecoupling

end Papers.arxiv_2403_11175
