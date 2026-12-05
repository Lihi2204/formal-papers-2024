module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.LinearAlgebra.TraceNorm.DaySo
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Schatten–von Neumann $p$-Quasinorms, Schur Multipliers, and Triangular Projections

This module formalizes the finite-dimensional Schatten–von Neumann $p$-quasinorm properties
($0 < p < \infty$), Rotfel'd's $p$-triangle inequality ($0 < p \le 1$), Schur–Hadamard
submultiplicativity, Schur multiplier $p$-quasinorms $\|\cdot\|_{\mathfrak{M}_p}$, operator
transformer $p$-quasinorms $\|\cdot\|_{\mathcal{B}(\mathbf{S}_p)}$, and the upper triangular
projection identity $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} = \|\chi_n\|_{\mathfrak{M}_p}
= \|\Delta_n\|_{\mathfrak{M}_p}$ from Section 1 of A. B. Aleksandrov and V. V. Peller
(`arXiv:2402.08045`).

All matrix Schatten $p$-quasinorms reuse `Matrix.schattenNorm` from
`PaperLib.Analysis.Matrix.SchattenNorm` and bridge to `ContinuousLinearMap.schattenQuasiGauge`
from `PaperLib.Analysis.OperatorIdeal.QuasiSchatten`.

## Main declarations

* `Papers.«arxiv-2402.08045».schattenQuasiGauge_toEuclideanLin_eq`:
  Identifies `(Matrix.toEuclideanLin A).toContinuousLinearMap.schattenQuasiGauge p` with
  `ENNReal.ofReal (Matrix.schattenNorm p A)` for all $p > 0$.
* `Papers.«arxiv-2402.08045».schattenNorm_rpow_add_le`:
  Rotfel'd's $p$-triangle inequality $\|A + B\|_{\mathbf{S}_p}^p \le \|A\|_{\mathbf{S}_p}^p +
  \|B\|_{\mathbf{S}_p}^p$ for $0 < p \le 1$.
* `Papers.«arxiv-2402.08045».schattenNorm_rpow_hadamard_le`,
  `Papers.«arxiv-2402.08045».schattenNorm_hadamard_le`:
  Schur–Hadamard submultiplicativity in $\mathbf{S}_p$ for $0 < p \le 1$.
* `Papers.«arxiv-2402.08045».schurMultiplierPNorm`,
  `Papers.«arxiv-2402.08045».transformerPNorm`:
  The Schur multiplier $p$-quasinorm $\|\cdot\|_{\mathfrak{M}_p}$ and operator transformer
  $p$-quasinorm $\|\cdot\|_{\mathcal{B}(\mathbf{S}_p)}$ for $p > 0$, rank-one characterization
  for $0 < p \le 1$, and continuity at $p = 1$.
* `Papers.«arxiv-2402.08045».upperTriangularMask`, `Papers.«arxiv-2402.08045».upperTriangularProj`,
  `Papers.«arxiv-2402.08045».antiTriangularMask`,
  `Papers.«arxiv-2402.08045».transformerPNorm_upperTriangularProj_eq`:
  The upper triangular mask $\chi_n$, triangular projection $\mathcal{P}_n$, anti-triangular mask
  $\Delta_n$, and the identity $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} =
  \|\chi_n\|_{\mathfrak{M}_p} = \|\Delta_n\|_{\mathfrak{M}_p}$.

## Source correspondence

Corresponds to `treugol_proektor_p-1.tex`, Section 1 (`\label{In}`),
and the $p \to 1^-$ transition in Section 7 (`\label{Osnova}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section
noncomputable section

open Filter Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal InnerProductSpace

section SchattenBridgeAndBasic
/-! ### Bridge to `ContinuousLinearMap.schattenQuasiGauge`, Continuity, and Basic Identities -/

/-- The $p$-th power of `Matrix.schattenNorm p A` equals $\sum_i \sigma_i(A)^p$ for $p > 0$. -/
theorem schattenNorm_rpow_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    Matrix.schattenNorm p A ^ p =
      ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p := by
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
  rw [Matrix.schattenNorm_def, ← Real.rpow_mul hnn (1 / p) p, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Comparison `‖A‖_p^p ≤ ‖B‖_p^p ↔ ‖A‖_p ≤ ‖B‖_p` for $p > 0$. -/
theorem schattenNorm_rpow_le_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (A B : Matrix m n 𝕜) :
    Matrix.schattenNorm p A ^ p ≤ Matrix.schattenNorm p B ^ p ↔
      Matrix.schattenNorm p A ≤ Matrix.schattenNorm p B :=
  ⟨fun h ↦ (Real.rpow_le_rpow_iff (Matrix.schattenNorm_nonneg p A)
      (Matrix.schattenNorm_nonneg p B) hp).mp h,
   fun h ↦ Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p A) h hp.le⟩

/-- Trace-power formula `‖A‖_p^p = re Tr(|A|^p)` for square matrices and $p > 0$. -/
theorem schattenNorm_rpow_eq_re_trace_rpow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    Matrix.schattenNorm p A ^ p = RCLike.re (((CFC.abs A) ^ p).trace) := by
  have htr : 0 ≤ RCLike.re (((CFC.abs A) ^ p).trace) :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_rpow (CFC.abs A) p).trace_nonneg).1
  rw [Matrix.schattenNorm_eq_re_trace_rpow, ← Real.rpow_mul htr, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Bridge between `ContinuousLinearMap.schattenQuasiGauge` and `Matrix.schattenNorm` for $p > 0$.
-/
theorem schattenQuasiGauge_toEuclideanLin_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.schattenQuasiGauge p =
      ENNReal.ofReal (Matrix.schattenNorm p A) := by
  let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
  rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp]
  have hzero : ∀ k ∉ Finset.range (Fintype.card n), (T.singularValue k : ℝ≥0∞) ^ p = 0 := by
    intro k hk
    have hge : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ k := by
      rw [finrank_euclideanSpace]; exact not_lt.mp (Finset.mem_range.not.mp hk)
    have hsv : (T.singularValue k : ℝ) = 0 := by
      rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
      exact A.toEuclideanLin.singularValues_of_finrank_le hge
    simp [NNReal.coe_eq_zero.mp hsv, ENNReal.zero_rpow_of_pos hp]
  have hfin : (∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p) =
      ∑ i : Fin (Fintype.card n), ENNReal.ofReal (A.toEuclideanLin.singularValues i ^ p) := by
    rw [tsum_eq_sum hzero, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsv : (T.singularValue (i : ℕ) : ℝ) = A.toEuclideanLin.singularValues i := by
      simpa [T] using T.singularValue_eq_linearMap_singularValues i
    rw [← ENNReal.ofReal_coe_nnreal, hsv,
      ← ENNReal.ofReal_rpow_of_nonneg (A.toEuclideanLin.singularValues_nonneg i) hp.le]
  have hsum_eq : (∑ i : Fin (Fintype.card n),
      ENNReal.ofReal (A.toEuclideanLin.singularValues i ^ p)) =
      ENNReal.ofReal (∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p) :=
    (ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset (Fin (Fintype.card n))))
      fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p).symm
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
  rw [hfin, hsum_eq, Matrix.schattenNorm_def,
    ENNReal.ofReal_rpow_of_nonneg hnn (one_div_pos.mpr hp).le]

/-- Bridge between `ContinuousLinearMap.schattenQuasiGauge` on `Matrix.toEuclideanCLM A` and
`Matrix.schattenNorm p A` for $p > 0$. -/
theorem schattenQuasiGauge_toEuclideanCLM_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A).schattenQuasiGauge p =
      ENNReal.ofReal (Matrix.schattenNorm p A) := by
  have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) A =
      (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext1 x; exact congrArg (fun f ↦ f x) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
  rw [heq]; exact schattenQuasiGauge_toEuclideanLin_eq hp A

/-- Continuity of `p ↦ Matrix.schattenNorm p A` on $(0, \infty)$. -/
theorem continuousOn_schattenNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    ContinuousOn (fun p : ℝ ↦ Matrix.schattenNorm p A) (Set.Ioi 0) := by
  have hsum : ContinuousOn (fun p : ℝ ↦
      ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p) (Set.Ioi 0) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.rpow continuousOn_id fun _ hp ↦ Or.inr hp
  have hinv : ContinuousOn (fun p : ℝ ↦ (1 : ℝ) / p) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hp ↦ ne_of_gt hp
  exact (hsum.rpow hinv fun _ hp ↦ Or.inr (one_div_pos.mpr hp)).congr fun p _ ↦
    Matrix.schattenNorm_def p A

/-- Convergence of `Matrix.schattenNorm p A` as $p \to 1$. -/
theorem tendsto_schattenNorm_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    Tendsto (fun p : ℝ ↦ Matrix.schattenNorm p A) (𝓝 1) (𝓝 (Matrix.schattenNorm 1 A)) :=
  (continuousOn_schattenNorm A).continuousAt (Ioi_mem_nhds one_pos)

/-- Hölder exponent comparison: `‖A‖_p ≤ (card n)^(1/p - 1/q) * ‖A‖_q` for `0 < p ≤ q`. -/
theorem schattenNorm_le_card_rpow_sub_mul_schattenNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (A : Matrix m n 𝕜) :
    Matrix.schattenNorm p A ≤ (Fintype.card n : ℝ) ^ (1 / p - 1 / q) * Matrix.schattenNorm q A := by
  have hq : 0 < q := hp.trans_le hpq
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0]; simp [hp, hq]
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let σ : Fin (Fintype.card n) → ℝ := fun i ↦ A.toEuclideanLin.singularValues i
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ A.toEuclideanLin.singularValues_nonneg i
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow
    (Finset.univ : Finset (Fin (Fintype.card n))) (fun _ ↦ N⁻¹) (fun i ↦ σ i ^ p)
    (fun _ _ ↦ inv_nonneg.mpr hN.le) (by simp [N])
    (fun i _ ↦ Real.rpow_nonneg (hσ i) p) ((one_le_div hp).mpr hpq)
  have h1 : (N⁻¹ * Matrix.schattenNorm p A ^ p) ^ (q / p) ≤ N⁻¹ * Matrix.schattenNorm q A ^ q := by
    have hL : (∑ i : Fin (Fintype.card n), N⁻¹ * σ i ^ p) = N⁻¹ * Matrix.schattenNorm p A ^ p := by
      rw [← Finset.mul_sum, schattenNorm_rpow_eq_sum hp]
    have hR : (∑ i : Fin (Fintype.card n), N⁻¹ * (σ i ^ p) ^ (q / p)) =
        N⁻¹ * Matrix.schattenNorm q A ^ q := by
      rw [← Finset.mul_sum, schattenNorm_rpow_eq_sum hq]
      exact congrArg (N⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_mul (hσ i), mul_div_cancel₀ _ hp.ne'])
    rwa [hL, hR] at hmean
  have hnn : 0 ≤ N⁻¹ * Matrix.schattenNorm p A ^ p :=
    mul_nonneg (inv_nonneg.mpr hN.le) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p A) p)
  have h2 : (N⁻¹ * Matrix.schattenNorm p A ^ p) ^ (1 / p) ≤
      (N⁻¹ * Matrix.schattenNorm q A ^ q) ^ (1 / q) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (q / p)) h1 (one_div_pos.mpr hq).le
    have hexp : (q / p) * (1 / q) = 1 / p := by field_simp
    rwa [← Real.rpow_mul hnn, hexp] at hpow
  rw [Real.mul_rpow (inv_nonneg.mpr hN.le) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p A) p),
    Real.mul_rpow (inv_nonneg.mpr hN.le) (Real.rpow_nonneg (Matrix.schattenNorm_nonneg q A) q),
    ← Real.rpow_mul (Matrix.schattenNorm_nonneg p A), mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul (Matrix.schattenNorm_nonneg q A), mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, Real.inv_rpow hN.le, ← Real.rpow_neg hN.le] at h2
  have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hN (1 / p)).le
  calc Matrix.schattenNorm p A
      = N ^ (1 / p) * (N ^ (-(1 / p)) * Matrix.schattenNorm p A) := by
        rw [← mul_assoc, ← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ N ^ (1 / p) * (N ^ (-(1 / q)) * Matrix.schattenNorm q A) := hmul
    _ = N ^ (1 / p - 1 / q) * Matrix.schattenNorm q A := by
        rw [← mul_assoc, ← Real.rpow_add hN, ← sub_eq_add_neg]

/-- Schatten $p$-power of a diagonal matrix on `Fin n` for $p > 0$. -/
theorem schattenNorm_rpow_diagonal {n : ℕ} {p : ℝ} (hp : 0 < p) (d : Fin n → ℂ) :
    Matrix.schattenNorm p (Matrix.diagonal d) ^ p = ∑ i : Fin n, ‖d i‖ ^ p := by
  classical
  rw [schattenNorm_rpow_eq_sum hp]
  let σ := Tuple.sort (OrderDual.toDual ∘ fun i ↦ ‖d i‖)
  have hanti : Antitone (fun i ↦ ‖d (σ i)‖) := fun _ _ hij ↦
    OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ fun i ↦ ‖d i‖) hij)
  have hsv : ∀ i : Fin n, (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues i =
      ‖d (σ i)‖ := fun i ↦ by
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ) d σ hanti i
  calc ∑ i : Fin (Fintype.card (Fin n)),
        (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues i ^ p
      = ∑ i : Fin n, (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues i ^ p :=
        Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun _ ↦ rfl
    _ = ∑ i : Fin n, ‖d (σ i)‖ ^ p := Finset.sum_congr rfl fun i _ ↦ by rw [hsv i]
    _ = ∑ i : Fin n, ‖d i‖ ^ p := Equiv.sum_comp σ (fun i ↦ ‖d i‖ ^ p)

/-- Schatten $p$-quasinorm of a diagonal matrix on `Fin n` for $p > 0$. -/
theorem schattenNorm_diagonal {n : ℕ} {p : ℝ} (hp : 0 < p) (d : Fin n → ℂ) :
    Matrix.schattenNorm p (Matrix.diagonal d) = (∑ i : Fin n, ‖d i‖ ^ p) ^ (1 / p) := by
  calc Matrix.schattenNorm p (Matrix.diagonal d)
      = (Matrix.schattenNorm p (Matrix.diagonal d) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (Matrix.schattenNorm_nonneg p _), mul_one_div_cancel hp.ne',
          Real.rpow_one]
    _ = (∑ i : Fin n, ‖d i‖ ^ p) ^ (1 / p) := by rw [schattenNorm_rpow_diagonal hp d]

private lemma toEuclideanLin_vecMulVec_apply {n : ℕ} (u v : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u v) x =
      (∑ j : Fin n, v j * x.ofLp j) • WithLp.toLp 2 u := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, mul_comm]

private lemma norm_toEuclideanLin_vecMulVec {n : ℕ} (u v : Fin n → ℂ) :
    ‖(Matrix.toEuclideanLin (Matrix.vecMulVec u v)).toContinuousLinearMap‖ =
      (∑ i : Fin n, ‖u i‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin n, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let L := (Matrix.toEuclideanLin (Matrix.vecMulVec u v)).toContinuousLinearMap
  have hnorm_u : ‖WithLp.toLp 2 u‖ = (∑ i : Fin n, ‖u i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  have hnorm_v : ‖WithLp.toLp 2 v‖ = (∑ i : Fin n, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  rw [← hnorm_u, ← hnorm_v]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun x ↦ ?_
    change ‖Matrix.toEuclideanLin (Matrix.vecMulVec u v) x‖ ≤ _
    rw [toEuclideanLin_vecMulVec_apply, norm_smul]
    have hcs : ‖∑ j : Fin n, v j * x.ofLp j‖ ≤ ‖WithLp.toLp 2 v‖ * ‖x‖ := by
      have hinner : ⟪WithLp.toLp 2 (star v), x⟫_ℂ = ∑ j : Fin n, v j * x.ofLp j := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hstar_norm : ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
        simp [EuclideanSpace.norm_eq]
      rw [← hinner, ← hstar_norm]; exact norm_inner_le_norm _ _
    calc ‖∑ j : Fin n, v j * x.ofLp j‖ * ‖WithLp.toLp 2 u‖
        ≤ (‖WithLp.toLp 2 v‖ * ‖x‖) * ‖WithLp.toLp 2 u‖ :=
          mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ * ‖x‖ := by ring
  · by_cases hv : WithLp.toLp 2 v = 0
    · simp [hv]
    · let x₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (star v)
      have hx₀_norm : ‖x₀‖ = ‖WithLp.toLp 2 v‖ := by simp [x₀, EuclideanSpace.norm_eq]
      have hval : ∑ j : Fin n, v j * x₀.ofLp j = (‖WithLp.toLp 2 v‖ ^ 2 : ℝ) := by
        have h1 : ∀ j : Fin n, v j * star (v j) = (‖v j‖ ^ 2 : ℝ) := fun j ↦ by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [x₀, Pi.star_apply, h1]
        norm_cast; rw [EuclideanSpace.norm_sq_eq]
      have hLx₀ : ‖L x₀‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
        change ‖Matrix.toEuclideanLin (Matrix.vecMulVec u v) x₀‖ = _
        rw [toEuclideanLin_vecMulVec_apply, hval, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      have hle := L.le_opNorm x₀
      rw [hLx₀, hx₀_norm] at hle
      nlinarith [norm_nonneg (WithLp.toLp 2 v), norm_pos_iff.mpr hv]

/-- The Schatten $p$-quasinorm of a rank-one outer product `Matrix.vecMulVec u v` equals
`‖u‖₂ * ‖v‖₂` for every $p > 0$. -/
theorem schattenNorm_vecMulVec {n : ℕ} {p : ℝ} (hp : 0 < p) (u v : Fin n → ℂ) :
    Matrix.schattenNorm p (Matrix.vecMulVec u v) =
      (∑ i : Fin n, ‖u i‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin n, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let L := Matrix.toEuclideanLin (Matrix.vecMulVec u v)
  have hL_range : LinearMap.range L ≤ Submodule.span ℂ {WithLp.toLp 2 u} := by
    rintro _ ⟨x, rfl⟩
    change Matrix.toEuclideanLin (Matrix.vecMulVec u v) x ∈ _
    rw [toEuclideanLin_vecMulVec_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrank : Module.finrank ℂ (LinearMap.range L) ≤ 1 :=
    (Submodule.finrank_mono hL_range).trans ((finrank_span_le_card _).trans (by simp))
  have hzero : ∀ i : Fin n, (1 : ℕ) ≤ i → L.singularValues i = 0 := fun i hi ↦
    L.singularValues_eq_zero_iff_le_finrank_range.mpr (hrank.trans (by exact_mod_cast hi))
  cases n with
  | zero => simp [Matrix.schattenNorm_def, Real.zero_rpow (inv_pos.mpr hp).ne']
  | succ m =>
    have hpow : Matrix.schattenNorm p (Matrix.vecMulVec u v) ^ p = L.singularValues 0 ^ p := by
      rw [schattenNorm_rpow_eq_sum hp]
      have hsum := Fintype.sum_equiv (finCongr (Fintype.card_fin (m + 1)))
        (fun i : Fin (Fintype.card (Fin (m + 1))) ↦ L.singularValues i ^ p)
        (fun i : Fin (m + 1) ↦ L.singularValues i ^ p) (fun _ ↦ rfl)
      change (∑ i : Fin (Fintype.card (Fin (m + 1))), L.singularValues i ^ p) = _
      rw [hsum, Fin.sum_univ_succ, Fin.val_zero]
      have htail : ∑ i : Fin m, L.singularValues i.succ ^ p = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [hzero i.succ (Nat.succ_le_succ (Nat.zero_le _)), Real.zero_rpow hp.ne']
      rw [htail, add_zero]
    have hnorm : Matrix.schattenNorm p (Matrix.vecMulVec u v) = L.singularValues 0 := by
      have := congrArg (· ^ (1 / p)) hpow
      rwa [← Real.rpow_mul (Matrix.schattenNorm_nonneg p _),
        ← Real.rpow_mul (L.singularValues_nonneg 0), mul_one_div_cancel hp.ne',
        Real.rpow_one, Real.rpow_one] at this
    rw [hnorm, ← L.norm_toContinuousLinearMap_eq_singularValues_zero,
      norm_toEuclideanLin_vecMulVec]

/-- The $p$-th power of the Schatten $p$-quasinorm of `Matrix.vecMulVec u v` equals
`(‖u‖₂ * ‖v‖₂)^p` for $p > 0$. -/
theorem schattenNorm_rpow_vecMulVec {n : ℕ} {p : ℝ} (hp : 0 < p) (u v : Fin n → ℂ) :
    Matrix.schattenNorm p (Matrix.vecMulVec u v) ^ p =
      ((∑ i : Fin n, ‖u i‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i : Fin n, ‖v i‖ ^ 2) ^ (1 / 2 : ℝ)) ^ p := by
  rw [schattenNorm_vecMulVec hp]

/-- Left ideal bound for rectangular matrices: `‖A * B‖_p ≤ ‖A‖ * ‖B‖_p` for $p > 0$. -/
theorem schattenNorm_mul_le_l2_opNorm_mul {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜)
    (B : Matrix n k 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ ‖A‖ * Matrix.schattenNorm p B := by
  have hpow : Matrix.schattenNorm p (A * B) ^ p ≤ (‖A‖ * Matrix.schattenNorm p B) ^ p := by
    rw [Real.mul_rpow (norm_nonneg A) (Matrix.schattenNorm_nonneg p B),
      schattenNorm_rpow_eq_sum hp, schattenNorm_rpow_eq_sum hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcomp : (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
      Matrix.toLpLin_mul_same (p := 2) A B
    have hA : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := fun y ↦ by
      rw [Matrix.l2_opNorm_def]; exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm y
    have hsv := LinearMap.singularValues_comp_le A.toEuclideanLin B.toEuclideanLin hA i
    rw [← hcomp] at hsv
    rw [← Real.mul_rpow (norm_nonneg A) (B.toEuclideanLin.singularValues_nonneg i)]
    exact Real.rpow_le_rpow ((A * B).toEuclideanLin.singularValues_nonneg i) hsv hp.le
  exact (Real.rpow_le_rpow_iff (Matrix.schattenNorm_nonneg p (A * B))
    (mul_nonneg (norm_nonneg A) (Matrix.schattenNorm_nonneg p B)) hp).mp hpow

/-- Right ideal bound for rectangular matrices: `‖A * B‖_p ≤ ‖A‖_p * ‖B‖` for $p > 0$. -/
theorem schattenNorm_mul_l2_opNorm_le {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] {p : ℝ} (hp : 0 < p)
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ Matrix.schattenNorm p A * ‖B‖ := by
  classical
  rw [← Matrix.schattenNorm_conjTranspose hp (A * B), Matrix.conjTranspose_mul,
    ← Matrix.schattenNorm_conjTranspose hp A, ← Matrix.l2_opNorm_conjTranspose B, mul_comm]
  exact schattenNorm_mul_le_l2_opNorm_mul hp Bᴴ Aᴴ

/-- Submultiplicativity of `Matrix.schattenNorm` under matrix multiplication for $p > 0$. -/
theorem schattenNorm_mul_le {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] [DecidableEq k] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜)
    (B : Matrix n k 𝕜) :
    Matrix.schattenNorm p (A * B) ≤ Matrix.schattenNorm p A * Matrix.schattenNorm p B :=
  (schattenNorm_mul_le_l2_opNorm_mul hp A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_schattenNorm hp A)
      (Matrix.schattenNorm_nonneg p B))

end SchattenBridgeAndBasic

/-! ### Rotfel'd's $p$-Triangle Inequality ($0 < p \le 1$) -/

section RotfeldTriangleInequality

private lemma abs_unitary_mul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι 𝕜) (A : Matrix ι ι 𝕜) :
    CFC.abs ((U : Matrix ι ι 𝕜) * A) = CFC.abs A := by
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : ((U : Matrix ι ι 𝕜) * A)ᴴ * ((U : Matrix ι ι 𝕜) * A) = CFC.abs A * CFC.abs A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix ι ι 𝕜)ᴴ,
      hU, Matrix.one_mul, Matrix.abs_mul_self]
  calc CFC.abs ((U : Matrix ι ι 𝕜) * A)
      = CFC.sqrt (CFC.abs ((U : Matrix ι ι 𝕜) * A) * CFC.abs ((U : Matrix ι ι 𝕜) * A)) :=
        (CFC.sqrt_mul_self _ (Matrix.posSemidef_abs _).nonneg).symm
    _ = CFC.sqrt (((U : Matrix ι ι 𝕜) * A)ᴴ * ((U : Matrix ι ι 𝕜) * A)) := by
        rw [Matrix.abs_mul_self]
    _ = CFC.sqrt (CFC.abs A * CFC.abs A) := by rw [hsq]
    _ = CFC.abs A := CFC.sqrt_mul_self _ (Matrix.posSemidef_abs A).nonneg

private lemma isHermitian_realPart_mat {𝕜 ι : Type*} [RCLike 𝕜] (M : Matrix ι ι 𝕜) :
    ((1 / 2 : 𝕜) • (M + Mᴴ)).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_add, add_comm]

private lemma re_inner_realPart_mat {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪((1 / 2 : 𝕜) • (M + Mᴴ)).toEuclideanLin x, x⟫_𝕜 =
      RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 := by
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_add_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, ← inner_conj_symm x (M.toEuclideanLin x)]
  have hhalf : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
  rw [hhalf, RCLike.conj_ofReal, RCLike.re_ofReal_mul, map_add, RCLike.conj_re]; ring

private lemma hermitianPart_le_unitary_conj_abs {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι 𝕜) :
    ∃ U : Matrix.unitaryGroup ι 𝕜,
      (1 / 2 : 𝕜) • (M + Mᴴ) ≤
        (U : Matrix ι ι 𝕜) * CFC.abs M * (U : Matrix ι ι 𝕜)ᴴ := by
  let H : Matrix ι ι 𝕜 := (1 / 2 : 𝕜) • (M + Mᴴ)
  have hH : H.IsHermitian := isHermitian_realPart_mat M
  have heig₀ : ∀ k : Fin (Fintype.card ι),
      hH.eigenvalues₀ k ≤ (Matrix.isHermitian_abs M).eigenvalues₀ k := by
    intro k
    rw [← Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs M k]
    let T := M.toEuclideanLin
    let hHs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    let hGs := T.isSymmetric_adjoint_comp_self
    obtain ⟨V, hV, hVlow⟩ :=
      hHs.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
    obtain ⟨x, hxV, hx1, hxup⟩ :=
      hGs.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k V hV
    have hnorm_sq : RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫_𝕜 = ‖T x‖ ^ 2 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    have hT_le : ‖T x‖ ≤ T.singularValues k := by
      have hsq : ‖T x‖ ^ 2 ≤ T.singularValues k ^ 2 := by
        rw [← hnorm_sq, T.sq_singularValues_fin finrank_euclideanSpace k]; exact hxup
      exact (sq_le_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp hsq
    have hre_le : RCLike.re ⟪H.toEuclideanLin x, x⟫_𝕜 ≤ ‖T x‖ := by
      rw [re_inner_realPart_mat M x]
      calc RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖T x‖ := by rw [hx1, mul_one]
    exact (hVlow x hxV hx1).trans (hre_le.trans hT_le)
  have heig : ∀ i : ι, hH.eigenvalues i ≤ (Matrix.isHermitian_abs M).eigenvalues i := fun i ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    rw [← e.apply_symm_apply i, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (Matrix.isHermitian_abs M)]
    exact heig₀ (e.symm i)
  let U_H : Matrix ι ι 𝕜 := hH.eigenvectorUnitary
  let U_M : Matrix ι ι 𝕜 := (Matrix.isHermitian_abs M).eigenvectorUnitary
  refine ⟨hH.eigenvectorUnitary * star (Matrix.isHermitian_abs M).eigenvectorUnitary, ?_⟩
  have hspecH : H = U_H * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U_Hᴴ := by
    have h0 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h0; exact h0
  have hspecM : CFC.abs M =
      U_M * Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) * U_Mᴴ := by
    have h0 := (Matrix.isHermitian_abs M).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h0; exact h0
  have hU_mul : ((hH.eigenvectorUnitary * star (Matrix.isHermitian_abs M).eigenvectorUnitary :
      Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) * CFC.abs M *
      ((hH.eigenvectorUnitary * star (Matrix.isHermitian_abs M).eigenvectorUnitary :
      Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)ᴴ =
      U_H * Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) * U_Hᴴ := by
    have hU_coe : ((hH.eigenvectorUnitary * star (Matrix.isHermitian_abs M).eigenvectorUnitary :
        Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) = U_H * U_Mᴴ := by
      simp [U_H, U_M, Matrix.star_eq_conjTranspose]
    have hUM1 : U_Mᴴ * U_M = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_star_mul_self (Matrix.isHermitian_abs M).eigenvectorUnitary
    rw [hU_coe, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U_H * U_Mᴴ * CFC.abs M * (U_M * U_Hᴴ)
        = U_H * U_Mᴴ *
            (U_M * Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) *
              U_Mᴴ) * (U_M * U_Hᴴ) := by nth_rw 1 [hspecM]
      _ = U_H * (U_Mᴴ * U_M) *
            Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) *
            (U_Mᴴ * U_M) * U_Hᴴ := by simp only [Matrix.mul_assoc]
      _ = U_H * Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) *
            U_Hᴴ := by rw [hUM1, Matrix.mul_one, Matrix.mul_one]
  change H ≤ _
  rw [Matrix.le_iff, hU_mul, hspecH, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdiag :
      Matrix.diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_abs M).eigenvalues) -
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      Matrix.diagonal (fun i ↦
        (((Matrix.isHermitian_abs M).eigenvalues i - hH.eigenvalues i : ℝ) : 𝕜)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
  rw [hdiag]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i ↦ ?_) U_H
  exact RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr (heig i), by simp⟩

private lemma re_trace_mul_le_of_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {C A B : Matrix ι ι 𝕜} (hC : C.PosSemidef) (hab : A ≤ B) :
    RCLike.re (C * A).trace ≤ RCLike.re (C * B).trace := by
  classical
  have hD := Matrix.le_iff.mp hab
  have htr := hC.isHermitian.re_trace_cfc_mul_cfc hD.isHermitian id id
  change RCLike.re (cfc (fun x ↦ x) C * cfc (fun x ↦ x) (B - A)).trace = _ at htr
  rw [cfc_id' ℝ C hC.isHermitian.isSelfAdjoint,
    cfc_id' ℝ (B - A) hD.isHermitian.isSelfAdjoint] at htr
  have hnonneg : 0 ≤ RCLike.re (C * (B - A)).trace := by
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hC.eigenvalues_nonneg i) (hD.eigenvalues_nonneg j)) (sq_nonneg _)
  rw [Matrix.mul_sub, Matrix.trace_sub, map_sub] at hnonneg
  linarith

private lemma re_trace_le_of_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {A B : Matrix ι ι 𝕜} (hab : A ≤ B) : RCLike.re A.trace ≤ RCLike.re B.trace := by
  classical
  simpa using re_trace_mul_le_of_le (Matrix.PosSemidef.one (R := 𝕜)) hab

private lemma re_trace_add_rpow_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {X Y : Matrix ι ι 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    RCLike.re (((X + Y) ^ p).trace) ≤ RCLike.re ((X ^ p).trace) + RCLike.re ((Y ^ p).trace) := by
  have hshift : ∀ {M : Matrix ι ι 𝕜}, M.PosSemidef → ∀ {ε : ℝ}, 0 < ε →
      (M + ε • (1 : Matrix ι ι 𝕜)).PosDef := fun {_} hM {_} hε ↦
    Matrix.PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := ι) (R := 𝕜)).smul hε)
  have hbound : ∀ {ε : ℝ}, 0 < ε →
      RCLike.re (((X + Y) ^ p).trace) ≤
        RCLike.re (((X + ε • (1 : Matrix ι ι 𝕜)) ^ p).trace) +
          RCLike.re (((Y + ε • (1 : Matrix ι ι 𝕜)) ^ p).trace) := by
    intro ε hε
    let Xε := X + ε • (1 : Matrix ι ι 𝕜)
    let Yε := Y + ε • (1 : Matrix ι ι 𝕜)
    have hXε : Xε.PosDef := hshift hX hε
    have hYε : Yε.PosDef := hshift hY hε
    have hXYε : (Xε + Yε).PosDef := Matrix.PosDef.posSemidef_add hXε.posSemidef hYε
    have hXY_le : X + Y ≤ Xε + Yε := by
      rw [Matrix.le_iff]
      have hsub : Xε + Yε - (X + Y) = ε • (1 : Matrix ι ι 𝕜) + ε • (1 : Matrix ι ι 𝕜) := by
        simp [Xε, Yε]; abel
      rw [hsub]
      exact ((Matrix.PosDef.one (n := ι) (R := 𝕜)).smul hε).posSemidef.add
        ((Matrix.PosDef.one (n := ι) (R := 𝕜)).smul hε).posSemidef
    have hmono := re_trace_le_of_le
      ((hX.add hY).rpow_le_rpow_of_mem_Icc_zero_one ⟨hp0.le, hp1⟩ hXY_le)
    have hq : p - 1 ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hX_le : Xε ≤ Xε + Yε :=
      Matrix.le_iff.mpr (by simpa [add_sub_cancel_left] using hYε.posSemidef)
    have hY_le : Yε ≤ Xε + Yε :=
      Matrix.le_iff.mpr (by simpa [add_sub_cancel_right] using hXε.posSemidef)
    have htrX := re_trace_mul_le_of_le hXε.posSemidef
      (hXε.rpow_le_rpow_of_mem_Icc_neg_one_zero hq hX_le)
    have htrY := re_trace_mul_le_of_le hYε.posSemidef
      (hYε.rpow_le_rpow_of_mem_Icc_neg_one_zero hq hY_le)
    have hrpow_self : ∀ {Z : Matrix ι ι 𝕜}, Z.PosDef → Z * Z ^ (p - 1) = Z ^ p := by
      intro Z hZ
      calc Z * Z ^ (p - 1) = Z ^ (1 : ℝ) * Z ^ (p - 1) := by
            rw [CFC.rpow_one Z hZ.posSemidef.nonneg]
        _ = Z ^ (1 + (p - 1)) := (CFC.rpow_add hZ.isUnit).symm
        _ = Z ^ p := by congr 1; ring
    have hsum_tr : RCLike.re (((Xε + Yε) ^ p).trace) =
        RCLike.re ((Xε * (Xε + Yε) ^ (p - 1)).trace) +
          RCLike.re ((Yε * (Xε + Yε) ^ (p - 1)).trace) := by
      rw [← hrpow_self hXYε, Matrix.add_mul, Matrix.trace_add, map_add]
    rw [hrpow_self hXε] at htrX; rw [hrpow_self hYε] at htrY
    linarith
  have htend : ∀ {M : Matrix ι ι 𝕜}, M.PosSemidef →
      Tendsto (fun ε : ℝ ↦ RCLike.re (((M + ε • (1 : Matrix ι ι 𝕜)) ^ p).trace))
        (𝓝[>] 0) (𝓝 (RCLike.re ((M ^ p).trace))) := by
    intro M hM
    have hpath : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix ι ι 𝕜)) (𝓝[>] 0) (𝓝 M) := by
      have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix ι ι 𝕜)) := by fun_prop
      simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hrpow : Tendsto (fun ε : ℝ ↦ (M + ε • (1 : Matrix ι ι 𝕜)) ^ p) (𝓝[>] 0)
        (𝓝 (M ^ p)) := by
      rw [CFC.rpow_eq_cfc_real hM.nonneg]
      refine (((TauCeti.continuousOn_matrix_cfc (n := ι) (𝕜 := 𝕜)
        (Real.continuous_rpow_const hp0.le)) M hM.isHermitian).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpath
          (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
            (hshift hM hε).isHermitian))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (CFC.rpow_eq_cfc_real (hshift hM hε).posSemidef.nonneg).symm
    have hcont : Continuous (fun Z : Matrix ι ι 𝕜 ↦ RCLike.re Z.trace) := by fun_prop
    exact (hcont.tendsto (M ^ p)).comp hrpow
  refine ge_of_tendsto ((htend hX).add (htend hY)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hbound hε

/-- **Rotfel'd's $p$-triangle inequality for Schatten–von Neumann classes ($0 < p \le 1$).**
For $0 < p \le 1$ and $A, B \in M_n(\mathbb{C})$,
$\|A + B\|_{\mathbf{S}_p}^p \le \|A\|_{\mathbf{S}_p}^p + \|B\|_{\mathbf{S}_p}^p$. -/
theorem schattenNorm_rpow_add_le {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (A B : Matrix ι ι 𝕜) :
    Matrix.schattenNorm p (A + B) ^ p ≤
      Matrix.schattenNorm p A ^ p + Matrix.schattenNorm p B ^ p := by
  obtain ⟨P, hP_mem, hP_psd⟩ := Matrix.exists_unitary_mul_posSemidef (A + B)
  let P' : Matrix.unitaryGroup ι 𝕜 := ⟨P, hP_mem⟩
  have hPabs : P * (A + B) = CFC.abs (A + B) :=
    (Matrix.abs_of_posSemidef hP_psd).symm.trans (abs_unitary_mul P' (A + B))
  have hsplit : CFC.abs (A + B) =
      (1 / 2 : 𝕜) • (P * A + (P * A)ᴴ) + (1 / 2 : 𝕜) • (P * B + (P * B)ᴴ) := by
    have hhalf : CFC.abs (A + B) = (1 / 2 : 𝕜) • (P * (A + B) + (P * (A + B))ᴴ) := by
      rw [hPabs, (Matrix.isHermitian_abs (A + B)).eq, ← two_smul 𝕜 (CFC.abs (A + B)), smul_smul]
      norm_num
    rw [hhalf, Matrix.mul_add, Matrix.conjTranspose_add, add_add_add_comm, smul_add]
  obtain ⟨U₁, hU₁⟩ := hermitianPart_le_unitary_conj_abs (P * A)
  obtain ⟨U₂, hU₂⟩ := hermitianPart_le_unitary_conj_abs (P * B)
  rw [abs_unitary_mul P' A] at hU₁; rw [abs_unitary_mul P' B] at hU₂
  let X : Matrix ι ι 𝕜 := (U₁ : Matrix ι ι 𝕜) * CFC.abs A * (U₁ : Matrix ι ι 𝕜)ᴴ
  let Y : Matrix ι ι 𝕜 := (U₂ : Matrix ι ι 𝕜) * CFC.abs B * (U₂ : Matrix ι ι 𝕜)ᴴ
  have hrpow_le : CFC.abs (A + B) ^ p ≤ (X + Y) ^ p :=
    (Matrix.posSemidef_abs (A + B)).rpow_le_rpow_of_mem_Icc_zero_one ⟨hp0.le, hp1⟩
      (hsplit ▸ add_le_add hU₁ hU₂)
  have htr_conj : ∀ (U : Matrix.unitaryGroup ι 𝕜) (C : Matrix ι ι 𝕜),
      (((U : Matrix ι ι 𝕜) * CFC.abs C * (U : Matrix ι ι 𝕜)ᴴ) ^ p).trace =
        ((CFC.abs C) ^ p).trace := fun U C ↦ by
    rw [(Matrix.posSemidef_abs C).rpow_unitary_conj U.2 p, Matrix.trace_mul_cycle]
    have hUU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hUU, Matrix.one_mul]
  calc Matrix.schattenNorm p (A + B) ^ p
      = RCLike.re (((CFC.abs (A + B)) ^ p).trace) :=
        schattenNorm_rpow_eq_re_trace_rpow hp0 (A + B)
    _ ≤ RCLike.re (((X + Y) ^ p).trace) := re_trace_le_of_le hrpow_le
    _ ≤ RCLike.re ((X ^ p).trace) + RCLike.re ((Y ^ p).trace) :=
        re_trace_add_rpow_le hp0 hp1
          ((Matrix.posSemidef_abs A).mul_mul_conjTranspose_same _)
          ((Matrix.posSemidef_abs B).mul_mul_conjTranspose_same _)
    _ = RCLike.re (((CFC.abs A) ^ p).trace) + RCLike.re (((CFC.abs B) ^ p).trace) := by
        rw [htr_conj U₁ A, htr_conj U₂ B]
    _ = Matrix.schattenNorm p A ^ p + Matrix.schattenNorm p B ^ p := by
        rw [schattenNorm_rpow_eq_re_trace_rpow hp0 A, schattenNorm_rpow_eq_re_trace_rpow hp0 B]

/-- Finite-sum $p$-triangle inequality for $0 < p \le 1$. -/
theorem schattenNorm_rpow_sum_le {ι 𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : Finset ι) (f : ι → Matrix κ κ 𝕜) :
    Matrix.schattenNorm p (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, Matrix.schattenNorm p (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.schattenNorm_zero hp0, Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_rpow_add_le hp0 hp1 (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

end RotfeldTriangleInequality

/-! ### Schur–Hadamard Submultiplicativity ($0 < p \le 1$) -/

section HadamardSubmultiplicativity

private lemma unitary_mul_diagonal_mul_unitary_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (u v : Fin n → Fin n → ℂ),
      (∀ k : Fin n, ∑ i : Fin n, ‖u k i‖ ^ 2 = 1) ∧
      (∀ k : Fin n, ∑ j : Fin n, ‖v k j‖ ^ 2 = 1) ∧
      A = ∑ k : Fin n, (((Matrix.toEuclideanLin A).singularValues k : ℂ)) •
        Matrix.vecMulVec (u k) (v k) := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  refine ⟨fun k i ↦ (U : Matrix (Fin n) (Fin n) ℂ) i k,
    fun k j ↦ (V : Matrix (Fin n) (Fin n) ℂ) k j, ?_, ?_, ?_⟩
  · intro k
    have hkk := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) k) k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hkk
    have hre := congrArg Complex.re hkk
    have h1 : ∀ i : Fin n, (star ((U : Matrix (Fin n) (Fin n) ℂ) i k) *
        (U : Matrix (Fin n) (Fin n) ℂ) i k).re =
        ‖(U : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 := fun i ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum] at hre
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i] at hre; exact hre
  · intro k
    have hkk := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) k) k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hkk
    have hre := congrArg Complex.re hkk
    have h1 : ∀ j : Fin n, ((V : Matrix (Fin n) (Fin n) ℂ) k j *
        star ((V : Matrix (Fin n) (Fin n) ℂ) k j)).re =
        ‖(V : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2 := fun j ↦ by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.re_sum] at hre
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j] at hre; exact hre
  · ext i j
    have hAij := congrFun (congrFun hA i) j
    rw [Matrix.mul_apply] at hAij
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul] at hAij ⊢
    rw [hAij]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

private lemma entrywise_mul_l2_rpow_half_le_one {n : ℕ} {a b : Fin n → ℂ}
    (ha : ∑ i : Fin n, ‖a i‖ ^ 2 = 1) (hb : ∑ i : Fin n, ‖b i‖ ^ 2 = 1) :
    (∑ i : Fin n, ‖(a * b) i‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 := by
  refine Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ (by norm_num)
  calc ∑ i : Fin n, ‖a i * b i‖ ^ 2
      = ∑ i : Fin n, ‖a i‖ ^ 2 * ‖b i‖ ^ 2 := by simp [mul_pow]
    _ ≤ ∑ i : Fin n, 1 * ‖b i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (ha ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖a j‖)) (Finset.mem_univ i))
          (sq_nonneg _)
    _ = 1 := by simp [hb]

/-- **Schur–Hadamard submultiplicativity in $\mathbf{S}_p$ ($0 < p \le 1$), $p$-power form.** -/
theorem schattenNorm_rpow_hadamard_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm p (A ⊙ B) ^ p ≤
      Matrix.schattenNorm p A ^ p * Matrix.schattenNorm p B ^ p := by
  obtain ⟨uA, vA, huA, hvA, hA⟩ := unitary_mul_diagonal_mul_unitary_eq_sum A
  obtain ⟨uB, vB, huB, hvB, hB⟩ := unitary_mul_diagonal_mul_unitary_eq_sum B
  have hexp : A ⊙ B = ∑ kl : Fin n × Fin n,
      (((Matrix.toEuclideanLin A).singularValues kl.1 : ℂ) *
        ((Matrix.toEuclideanLin B).singularValues kl.2 : ℂ)) •
        Matrix.vecMulVec (uA kl.1 * uB kl.2) (vA kl.1 * vB kl.2) := by
    ext i j; conv_lhs => rw [hA, hB]
    simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.mul_apply, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp]
  calc Matrix.schattenNorm p (∑ kl : Fin n × Fin n,
          (((Matrix.toEuclideanLin A).singularValues kl.1 : ℂ) *
            ((Matrix.toEuclideanLin B).singularValues kl.2 : ℂ)) •
            Matrix.vecMulVec (uA kl.1 * uB kl.2) (vA kl.1 * vB kl.2)) ^ p
      ≤ ∑ kl : Fin n × Fin n, Matrix.schattenNorm p
          ((((Matrix.toEuclideanLin A).singularValues kl.1 : ℂ) *
            ((Matrix.toEuclideanLin B).singularValues kl.2 : ℂ)) •
            Matrix.vecMulVec (uA kl.1 * uB kl.2) (vA kl.1 * vB kl.2)) ^ p :=
        schattenNorm_rpow_sum_le hp0 hp1 Finset.univ _
    _ ≤ ∑ kl : Fin n × Fin n,
          (Matrix.toEuclideanLin A).singularValues kl.1 ^ p *
          (Matrix.toEuclideanLin B).singularValues kl.2 ^ p := by
        refine Finset.sum_le_sum fun kl _ ↦ ?_
        rw [Matrix.schattenNorm_smul hp0, Real.mul_rpow (norm_nonneg _)
            (Matrix.schattenNorm_nonneg p _),
          schattenNorm_rpow_vecMulVec hp0, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ((Matrix.toEuclideanLin A).singularValues_nonneg _),
          Real.norm_of_nonneg ((Matrix.toEuclideanLin B).singularValues_nonneg _),
          Real.mul_rpow ((Matrix.toEuclideanLin A).singularValues_nonneg _)
            ((Matrix.toEuclideanLin B).singularValues_nonneg _)]
        have hu_le := entrywise_mul_l2_rpow_half_le_one (huA kl.1) (huB kl.2)
        have hv_le := entrywise_mul_l2_rpow_half_le_one (hvA kl.1) (hvB kl.2)
        have hnn_u := Real.rpow_nonneg
          (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖(uA kl.1 * uB kl.2) i‖)
          (1 / 2 : ℝ)
        have hnn_v := Real.rpow_nonneg
          (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖(vA kl.1 * vB kl.2) j‖)
          (1 / 2 : ℝ)
        have hprod1 : ((∑ i : Fin n, ‖(uA kl.1 * uB kl.2) i‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∑ j : Fin n, ‖(vA kl.1 * vB kl.2) j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ p ≤ 1 :=
          Real.rpow_le_one (mul_nonneg hnn_u hnn_v)
            ((mul_le_mul hu_le hv_le hnn_v zero_le_one).trans_eq (one_mul 1)) hp0.le
        exact mul_le_of_le_one_right (mul_nonneg
          (Real.rpow_nonneg ((Matrix.toEuclideanLin A).singularValues_nonneg _) _)
          (Real.rpow_nonneg ((Matrix.toEuclideanLin B).singularValues_nonneg _) _)) hprod1
    _ = Matrix.schattenNorm p A ^ p * Matrix.schattenNorm p B ^ p := by
        simp only [Fintype.sum_prod_type, schattenNorm_rpow_eq_sum hp0, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun x ↦
          Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun i ↦ rfl

/-- **Schur–Hadamard submultiplicativity in $\mathbf{S}_p$ ($0 < p \le 1$).** -/
theorem schattenNorm_hadamard_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm p (A ⊙ B) ≤ Matrix.schattenNorm p A * Matrix.schattenNorm p B := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)
    (schattenNorm_rpow_hadamard_le hp0 hp1 A B) (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (Matrix.schattenNorm_nonneg p (A ⊙ B)),
    Real.mul_rpow (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p A) p)
      (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p B) p),
    ← Real.rpow_mul (Matrix.schattenNorm_nonneg p A),
    ← Real.rpow_mul (Matrix.schattenNorm_nonneg p B),
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at h

end HadamardSubmultiplicativity

/-! ### Schur Multiplier and Transformer $p$-Quasinorms -/

section SchurMultiplierAndTransformer

variable {n : ℕ}

/-- The Schur multiplier $p$-quasinorm $\|M\|_{\mathfrak{M}_p} =
\sup \{ \|M \star B\|_{\mathbf{S}_p} : B \in M_n(\mathbb{C}), \|B\|_{\mathbf{S}_p} \le 1 \}$. -/
def schurMultiplierPNorm (p : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
    Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (M ⊙ B) }

theorem schurMultiplierPNorm_def (p : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p M = sSup { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (M ⊙ B) } := by
  rw [schurMultiplierPNorm]

/-- The transformer $p$-quasinorm $\|\mathcal{T}\|_{\mathcal{B}(\mathbf{S}_p)} =
\sup \{ \|\mathcal{T} B\|_{\mathbf{S}_p} : B \in M_n(\mathbb{C}), \|B\|_{\mathbf{S}_p} \le 1 \}$.
-/
def transformerPNorm (p : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
    Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (T B) }

theorem transformerPNorm_def (p : ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    transformerPNorm p T = sSup { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (T B) } := by
  rw [transformerPNorm]
private def schurMulLM (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun B := M ⊙ B
  map_add' A B := by ext i j; simp [Matrix.hadamard_apply, mul_add]
  map_smul' c A := by ext i j; simp [Matrix.hadamard_apply, mul_left_comm]
private lemma schurMultiplierPNorm_eq_transformerPNorm (p : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p M = transformerPNorm p (schurMulLM M) := by
  rw [schurMultiplierPNorm_def, transformerPNorm_def]; rfl
private lemma eq_sum_smul_single {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hjb; exact mul_eq_zero_of_right _ (Matrix.single_apply_of_col_ne a a hjb (1 : ℂ))
  · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    exact Finset.sum_eq_zero fun j _ ↦
      mul_eq_zero_of_right _ (Matrix.single_apply_of_row_ne hia j b (1 : ℂ))
  · intro ha; exact (ha (Finset.mem_univ a)).elim

theorem bddAbove_transformer_set {p : ℝ} (hp0 : 0 < p)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (T B) } := by
  refine ⟨(n : ℝ) ^ (1 / p) * ∑ i : Fin n, ∑ j : Fin n, ‖T (Matrix.single i j 1)‖, ?_⟩
  rintro r ⟨B, hB, rfl⟩
  have hBij : ∀ i j : Fin n, ‖B i j‖ ≤ 1 := fun i j ↦
    (Matrix.norm_apply_le_l2_opNorm B i j).trans ((Matrix.l2_opNorm_le_schattenNorm hp0 B).trans hB)
  have hTB : T B = ∑ i : Fin n, ∑ j : Fin n, B i j • T (Matrix.single i j 1) := by
    conv_lhs => rw [eq_sum_smul_single B]; simp only [map_sum, map_smul]
  have hop : ‖T B‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖T (Matrix.single i j 1)‖ := by
    rw [hTB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hBij i j)
  refine (Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp0 (T B)).trans ?_
  simpa [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left hop (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem bddAbove_schurMultiplier_set {p : ℝ} (hp0 : 0 < p) (M : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p B ≤ 1 ∧ r = Matrix.schattenNorm p (M ⊙ B) } :=
  bddAbove_transformer_set hp0 (schurMulLM M)
theorem transformerPNorm_nonneg {p : ℝ} (hp0 : 0 < p)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ transformerPNorm p T :=
  le_csSup_of_le (bddAbove_transformer_set hp0 T) ⟨0, by simp [hp0], by simp [hp0]⟩ le_rfl
theorem schurMultiplierPNorm_nonneg {p : ℝ} (hp0 : 0 < p) (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ schurMultiplierPNorm p M := by
  rw [schurMultiplierPNorm_eq_transformerPNorm]; exact transformerPNorm_nonneg hp0 _
@[simp]
theorem transformerPNorm_zero {p : ℝ} (hp0 : 0 < p) :
    transformerPNorm p (0 : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = 0 := by
  refine le_antisymm (csSup_le ⟨0, 0, by simp [hp0], by simp [hp0]⟩ ?_)
    (transformerPNorm_nonneg hp0 0)
  rintro _ ⟨B, _, rfl⟩; simp [hp0]
@[simp]
theorem schurMultiplierPNorm_zero {p : ℝ} (hp0 : 0 < p) :
    schurMultiplierPNorm p (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  have h0 : schurMulLM (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by ext B i j; simp [schurMulLM]
  rw [schurMultiplierPNorm_eq_transformerPNorm, h0, transformerPNorm_zero hp0]
theorem transformerPNorm_le_iff {p : ℝ} (hp0 : 0 < p)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) {r : ℝ} :
    transformerPNorm p T ≤ r ↔
      ∀ B : Matrix (Fin n) (Fin n) ℂ,
        Matrix.schattenNorm p B ≤ 1 → Matrix.schattenNorm p (T B) ≤ r := by
  refine ⟨fun h B hB ↦ (le_csSup (bddAbove_transformer_set hp0 T) ⟨B, hB, rfl⟩).trans h,
    fun h ↦ csSup_le ⟨0, 0, by simp [hp0], by simp [hp0]⟩ ?_⟩
  rintro _ ⟨B, hB, rfl⟩; exact h B hB
theorem schurMultiplierPNorm_le_iff {p : ℝ} (hp0 : 0 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) {r : ℝ} :
    schurMultiplierPNorm p M ≤ r ↔
      ∀ B : Matrix (Fin n) (Fin n) ℂ,
        Matrix.schattenNorm p B ≤ 1 → Matrix.schattenNorm p (M ⊙ B) ≤ r := by
  rw [schurMultiplierPNorm_eq_transformerPNorm]; exact transformerPNorm_le_iff hp0 (schurMulLM M)
theorem schattenNorm_apply_le_transformerPNorm_mul {p : ℝ} (hp0 : 0 < p)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm p (T B) ≤ transformerPNorm p T * Matrix.schattenNorm p B := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp [hp0]
  set s := Matrix.schattenNorm p B
  have hs_pos : 0 < s := lt_of_le_of_ne (Matrix.schattenNorm_nonneg p B)
    (Ne.symm ((Matrix.schattenNorm_eq_zero_iff hp0).not.mpr hB))
  let B' : Matrix (Fin n) (Fin n) ℂ := ((s⁻¹ : ℝ) : ℂ) • B
  have hB' : Matrix.schattenNorm p B' ≤ 1 := by
    rw [Matrix.schattenNorm_smul hp0, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have hle : Matrix.schattenNorm p (T B') ≤ transformerPNorm p T :=
    le_csSup (bddAbove_transformer_set hp0 T) ⟨B', hB', rfl⟩
  have hTB : T B = (s : ℂ) • T B' := by
    rw [← map_smul]; congr 1; simp [B', smul_smul, mul_inv_cancel₀ hs_pos.ne']
  rw [hTB, Matrix.schattenNorm_smul hp0, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hle hs_pos.le
theorem schattenNorm_hadamard_le_schurMultiplierPNorm_mul {p : ℝ} (hp0 : 0 < p)
    (M B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm p (M ⊙ B) ≤ schurMultiplierPNorm p M * Matrix.schattenNorm p B := by
  rw [schurMultiplierPNorm_eq_transformerPNorm]
  exact schattenNorm_apply_le_transformerPNorm_mul hp0 (schurMulLM M) B
theorem transformerPNorm_smul {p : ℝ} (hp0 : 0 < p) (c : ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    transformerPNorm p (c • T) = ‖c‖ * transformerPNorm p T := by
  refine le_antisymm ?_ ?_
  · refine (transformerPNorm_le_iff hp0 (c • T)).mpr fun B hB ↦ ?_
    rw [LinearMap.smul_apply, Matrix.schattenNorm_smul hp0]
    exact mul_le_mul_of_nonneg_left ((schattenNorm_apply_le_transformerPNorm_mul hp0 T B).trans
      (mul_le_of_le_one_right (transformerPNorm_nonneg hp0 T) hB)) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, hp0]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [mul_comm, ← le_div_iff₀ hcpos, div_eq_inv_mul]
      refine (transformerPNorm_le_iff hp0 T).mpr fun B hB ↦ ?_
      have hTB : T B = c⁻¹ • (c • T) B := by
        rw [LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hTB, Matrix.schattenNorm_smul hp0, norm_inv]
      exact mul_le_mul_of_nonneg_left
        ((schattenNorm_apply_le_transformerPNorm_mul hp0 (c • T) B).trans
          (mul_le_of_le_one_right (transformerPNorm_nonneg hp0 (c • T)) hB))
        (inv_nonneg.mpr hcpos.le)
theorem schurMultiplierPNorm_smul {p : ℝ} (hp0 : 0 < p) (c : ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (c • M) = ‖c‖ * schurMultiplierPNorm p M := by
  have hsmul : schurMulLM (c • M) = c • schurMulLM M := by
    ext B i j; simp [schurMulLM, Matrix.hadamard_apply]
  rw [schurMultiplierPNorm_eq_transformerPNorm, schurMultiplierPNorm_eq_transformerPNorm, hsmul,
    transformerPNorm_smul hp0]

theorem transformerPNorm_comp_le {p : ℝ} (hp0 : 0 < p)
    (S T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    transformerPNorm p (S ∘ₗ T) ≤ transformerPNorm p S * transformerPNorm p T := by
  refine (transformerPNorm_le_iff hp0 (S ∘ₗ T)).mpr fun B hB ↦ ?_
  have h1 := (schattenNorm_apply_le_transformerPNorm_mul hp0 S (T B)).trans
    (mul_le_mul_of_nonneg_left (schattenNorm_apply_le_transformerPNorm_mul hp0 T B)
      (transformerPNorm_nonneg hp0 S))
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB (transformerPNorm_nonneg hp0 T))
    (transformerPNorm_nonneg hp0 S)).trans_eq (by ring))

theorem schurMultiplierPNorm_hadamard_le {p : ℝ} (hp0 : 0 < p)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (M₁ ⊙ M₂) ≤ schurMultiplierPNorm p M₁ * schurMultiplierPNorm p M₂ := by
  have hcomp : schurMulLM (M₁ ⊙ M₂) = schurMulLM M₁ ∘ₗ schurMulLM M₂ := by
    ext B i j; simp [schurMulLM, Matrix.hadamard_apply, mul_assoc]
  rw [schurMultiplierPNorm_eq_transformerPNorm, schurMultiplierPNorm_eq_transformerPNorm,
    schurMultiplierPNorm_eq_transformerPNorm, hcomp]
  exact transformerPNorm_comp_le hp0 _ _

theorem schurMultiplierPNorm_rpow_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (M₁ + M₂) ^ p ≤
      schurMultiplierPNorm p M₁ ^ p + schurMultiplierPNorm p M₂ ^ p := by
  have hsum_nn : 0 ≤ schurMultiplierPNorm p M₁ ^ p + schurMultiplierPNorm p M₂ ^ p :=
    add_nonneg (Real.rpow_nonneg (schurMultiplierPNorm_nonneg hp0 M₁) p)
      (Real.rpow_nonneg (schurMultiplierPNorm_nonneg hp0 M₂) p)
  have h1 : schurMultiplierPNorm p (M₁ + M₂) ≤
      (schurMultiplierPNorm p M₁ ^ p + schurMultiplierPNorm p M₂ ^ p) ^ (1 / p) := by
    refine (schurMultiplierPNorm_le_iff hp0 (M₁ + M₂)).mpr fun B hB ↦ ?_
    have hadd : (M₁ + M₂) ⊙ B = M₁ ⊙ B + M₂ ⊙ B := by ext i j; simp [add_mul]
    have hpow : Matrix.schattenNorm p ((M₁ + M₂) ⊙ B) ^ p ≤
        schurMultiplierPNorm p M₁ ^ p + schurMultiplierPNorm p M₂ ^ p := by
      rw [hadd]
      refine (schattenNorm_rpow_add_le hp0 hp1 (M₁ ⊙ B) (M₂ ⊙ B)).trans (add_le_add ?_ ?_)
      · exact Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
          ((schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M₁ B).trans
            (mul_le_of_le_one_right (schurMultiplierPNorm_nonneg hp0 M₁) hB)) hp0.le
      · exact Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
          ((schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M₂ B).trans
            (mul_le_of_le_one_right (schurMultiplierPNorm_nonneg hp0 M₂) hB)) hp0.le
    have hback := Real.rpow_le_rpow (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p) hpow
      (one_div_pos.mpr hp0).le
    rwa [← Real.rpow_mul (Matrix.schattenNorm_nonneg p _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hback
  have hpow2 := Real.rpow_le_rpow (schurMultiplierPNorm_nonneg hp0 _) h1 hp0.le
  rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow2

theorem schurMultiplierPNorm_add_le {p : ℝ} (hp : 1 ≤ p)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (M₁ + M₂) ≤ schurMultiplierPNorm p M₁ + schurMultiplierPNorm p M₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (schurMultiplierPNorm_le_iff hp0 (M₁ + M₂)).mpr fun B hB ↦ ?_
  have hadd : (M₁ + M₂) ⊙ B = M₁ ⊙ B + M₂ ⊙ B := by ext i j; simp [add_mul]
  rw [hadd]
  exact (Matrix.schattenNorm_add_le hp (M₁ ⊙ B) (M₂ ⊙ B)).trans (add_le_add
    ((schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M₁ B).trans
      (mul_le_of_le_one_right (schurMultiplierPNorm_nonneg hp0 M₁) hB))
    ((schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M₂ B).trans
      (mul_le_of_le_one_right (schurMultiplierPNorm_nonneg hp0 M₂) hB)))

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {m n : ℕ}
    {P : Matrix (Fin n) (Fin m) ℂ} (hPP : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m,
              P i k * x.ofLp k * (starRingEnd ℂ (P i j) * starRingEnd ℂ (x.ofLp j))
          = ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin m,
              P i k * x.ofLp k * (starRingEnd ℂ (P i j) * starRingEnd ℂ (x.ofLp j)) :=
            Finset.sum_comm
        _ = ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin n,
              P i k * x.ofLp k * (starRingEnd ℂ (P i j) * starRingEnd ℂ (x.ofLp j)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin m, x.ofLp j * starRingEnd ℂ (x.ofLp j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hinner : ∀ k : Fin m,
                ∑ i : Fin n, P i k * x.ofLp k *
                  (starRingEnd ℂ (P i j) * starRingEnd ℂ (x.ofLp j)) =
                  x.ofLp k * ((∑ i : Fin n, starRingEnd ℂ (P i j) * P i k) *
                    starRingEnd ℂ (x.ofLp j)) := fun k ↦ by
              calc ∑ i : Fin n, P i k * x.ofLp k *
                      (starRingEnd ℂ (P i j) * starRingEnd ℂ (x.ofLp j))
                  = ∑ i : Fin n, x.ofLp k *
                      ((starRingEnd ℂ (P i j) * P i k) * starRingEnd ℂ (x.ofLp j)) :=
                    Finset.sum_congr rfl fun i _ ↦ by ring
                _ = x.ofLp k * ∑ i : Fin n,
                      (starRingEnd ℂ (P i j) * P i k) * starRingEnd ℂ (x.ofLp j) :=
                    (Finset.mul_sum _ _ _).symm
                _ = x.ofLp k * ((∑ i : Fin n, starRingEnd ℂ (P i j) * P i k) *
                      starRingEnd ℂ (x.ofLp j)) := by
                    rw [Finset.sum_mul]
            have hjk : ∀ k : Fin m, ∑ i : Fin n, starRingEnd ℂ (P i j) * P i k =
                if j = k then 1 else 0 := fun k ↦ by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
                congrFun (congrFun hPP j) k
            simp [hinner, hjk]
    simp only [inner_self_eq_norm_sq_to_K] at h1; exact_mod_cast h1
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le

theorem schurMultiplierPNorm_submatrix_le {m n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) {f g : Fin m → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    schurMultiplierPNorm p (M.submatrix f g) ≤ schurMultiplierPNorm p M := by
  classical
  let P : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i a ↦ if i = f a then 1 else 0
  let Q : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun b j ↦ if j = g b then 1 else 0
  have hPP : Pᴴ * P = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ i : Fin n, Pᴴ a i * P i b = if i = f a ∧ a = b then (1 : ℂ) else 0 := fun i ↦ by
      simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply]
      by_cases hia : i = f a <;> by_cases hib : i = f b
      · simp [hia, hf (hia.symm.trans hib)]
      · simp [hia, hf.eq_iff]
      · simp [hia]
      · simp [hia]
    simp_rw [hsum]; by_cases hab : a = b <;> simp [hab]
  have hQQ : (Qᴴ)ᴴ * Qᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ j : Fin n, Q a j * Qᴴ j b = if j = g a ∧ a = b then (1 : ℂ) else 0 := fun j ↦ by
      simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply]
      by_cases hja : j = g a <;> by_cases hjb : j = g b
      · simp [hja, hg (hja.symm.trans hjb)]
      · simp [hja, hg.eq_iff]
      · simp [hja]
      · simp [hja]
    simp_rw [hsum]; by_cases hab : a = b <;> simp [hab]
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hPP
  have hQ'_norm : ‖Qᴴ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hQQ
  have hQ_norm : ‖Q‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hQ'_norm
  have hP'_norm : ‖Pᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hP_norm
  refine (schurMultiplierPNorm_le_iff hp0 (M.submatrix f g)).mpr fun B hB ↦ ?_
  have hid : (M.submatrix f g) ⊙ B = Pᴴ * (M ⊙ (P * B * Q)) * Qᴴ := by
    ext a b
    have hPB : ∀ y : Fin m, (P * B) (f a) y = B a y := fun y ↦ by
      simp [Matrix.mul_apply, P, hf.eq_iff]
    have hPBQ : (P * B * Q) (f a) (g b) = B a b := by
      simp [Matrix.mul_apply, Q, hPB, hg.eq_iff]
    have hP_col : ∀ i : Fin n, Pᴴ a i = if i = f a then 1 else 0 := fun i ↦ by
      simp [Matrix.conjTranspose_apply, P]
    have hQ_row : ∀ j : Fin n, Qᴴ j b = if j = g b then 1 else 0 := fun j ↦ by
      simp [Matrix.conjTranspose_apply, Q]
    simp only [Matrix.mul_apply, hP_col, hQ_row, Matrix.hadamard_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (g b)]
    · rw [Finset.sum_eq_single (f a)]
      · simp only [↓reduceIte, one_mul, mul_one]; exact congrArg (M (f a) (g b) * ·) hPBQ.symm
      · intro i _ hia; simp [hia]
      · intro hfa; exact (hfa (Finset.mem_univ _)).elim
    · intro j _ hjb; simp [hjb]
    · intro hgb; exact (hgb (Finset.mem_univ _)).elim
  have hPBQ : Matrix.schattenNorm p (P * B * Q) ≤ 1 := by
    have h1 := (schattenNorm_mul_l2_opNorm_le hp0 (P * B) Q).trans
      (mul_le_mul_of_nonneg_right (schattenNorm_mul_le_l2_opNorm_mul hp0 P B) (norm_nonneg Q))
    exact h1.trans ((mul_le_mul (mul_le_mul hP_norm hB (Matrix.schattenNorm_nonneg p B) zero_le_one)
      hQ_norm (norm_nonneg Q) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num))
  have hM_PBQ : Matrix.schattenNorm p (M ⊙ (P * B * Q)) ≤ schurMultiplierPNorm p M :=
    le_csSup (bddAbove_schurMultiplier_set hp0 M) ⟨P * B * Q, hPBQ, rfl⟩
  rw [hid]
  have h2 := (schattenNorm_mul_l2_opNorm_le hp0 (Pᴴ * (M ⊙ (P * B * Q))) Qᴴ).trans
    (mul_le_mul_of_nonneg_right
      (schattenNorm_mul_le_l2_opNorm_mul hp0 Pᴴ (M ⊙ (P * B * Q))) (norm_nonneg Qᴴ))
  exact h2.trans ((mul_le_mul
    (mul_le_mul hP'_norm hM_PBQ (Matrix.schattenNorm_nonneg p _) zero_le_one)
    hQ'_norm (norm_nonneg Qᴴ) (mul_nonneg zero_le_one (schurMultiplierPNorm_nonneg hp0 M))).trans_eq
    (by ring))

theorem schurMultiplierPNorm_submatrix_equiv {p : ℝ} (hp0 : 0 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) (σ τ : Equiv.Perm (Fin n)) :
    schurMultiplierPNorm p (M.submatrix σ τ) = schurMultiplierPNorm p M := by
  refine le_antisymm (schurMultiplierPNorm_submatrix_le hp0 M σ.injective τ.injective) ?_
  have hid : M = (M.submatrix σ τ).submatrix σ.symm τ.symm := by ext i j; simp
  conv_lhs => rw [hid]
  exact schurMultiplierPNorm_submatrix_le hp0 (M.submatrix σ τ) σ.symm.injective τ.symm.injective

theorem schurMultiplierPNorm_diagonal_mul_le {p : ℝ} (hp0 : 0 < p) (d : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (Matrix.diagonal d * M) ≤
      ‖Matrix.diagonal d‖ * schurMultiplierPNorm p M := by
  refine (schurMultiplierPNorm_le_iff hp0 _).mpr fun B hB ↦ ?_
  have heq : (Matrix.diagonal d * M) ⊙ B = Matrix.diagonal d * (M ⊙ B) := by
    ext i j; simp [Matrix.diagonal_mul, Matrix.hadamard_apply, mul_assoc]
  rw [heq]
  have h1 := (schattenNorm_mul_le_l2_opNorm_mul hp0 (Matrix.diagonal d) (M ⊙ B)).trans
    (mul_le_mul_of_nonneg_left (schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M B)
      (norm_nonneg _))
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB (schurMultiplierPNorm_nonneg hp0 M)) (norm_nonneg _)).trans_eq
    (by ring))

theorem schurMultiplierPNorm_mul_diagonal_le {p : ℝ} (hp0 : 0 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    schurMultiplierPNorm p (M * Matrix.diagonal d) ≤
      schurMultiplierPNorm p M * ‖Matrix.diagonal d‖ := by
  refine (schurMultiplierPNorm_le_iff hp0 _).mpr fun B hB ↦ ?_
  have heq : (M * Matrix.diagonal d) ⊙ B = (M ⊙ B) * Matrix.diagonal d := by
    ext i j; simp [Matrix.mul_diagonal, Matrix.hadamard_apply]; ring
  rw [heq]
  have h1 := (schattenNorm_mul_l2_opNorm_le hp0 (M ⊙ B) (Matrix.diagonal d)).trans
    (mul_le_mul_of_nonneg_right (schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 M B)
      (norm_nonneg _))
  exact h1.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (schurMultiplierPNorm_nonneg hp0 M)) (norm_nonneg _)).trans_eq
    (by ring))

theorem diagonal_mem_unitaryGroup_iff (d : Fin n → ℂ) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ ∀ i : Fin n, ‖d i‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hprod : Matrix.diagonal d * star (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ ((‖d i‖ ^ 2 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def]
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    · simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, hij]
  rw [hprod]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrFun (congrFun h i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
    have hsq : ‖d i‖ ^ 2 = 1 := by exact_mod_cast hi
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (d i)])
  · ext i j; by_cases hij : i = j
    · subst hij; simp [h]
    · simp [hij]

theorem schurMultiplierPNorm_unitary_diag_mul_left (p : ℝ) (d : Fin n → ℂ)
    (hd : ∀ i : Fin n, ‖d i‖ = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (Matrix.diagonal d * M) = schurMultiplierPNorm p M := by
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal d, (diagonal_mem_unitaryGroup_iff d).mpr hd⟩
  have h1 : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p ((Matrix.diagonal d * M) ⊙ B) =
        Matrix.schattenNorm p (M ⊙ B) := fun B ↦ by
    have heq : (Matrix.diagonal d * M) ⊙ B = (U : Matrix (Fin n) (Fin n) ℂ) * (M ⊙ B) := by
      ext i j; simp [U, Matrix.diagonal_mul, Matrix.hadamard_apply, mul_assoc]
    rw [heq, Matrix.schattenNorm_unitary_mul]
  simp only [schurMultiplierPNorm_def, h1]

theorem schurMultiplierPNorm_unitary_diag_mul_right (p : ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i : Fin n, ‖d i‖ = 1) :
    schurMultiplierPNorm p (M * Matrix.diagonal d) = schurMultiplierPNorm p M := by
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal d, (diagonal_mem_unitaryGroup_iff d).mpr hd⟩
  have h1 : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.schattenNorm p ((M * Matrix.diagonal d) ⊙ B) =
        Matrix.schattenNorm p (M ⊙ B) := fun B ↦ by
    have heq : (M * Matrix.diagonal d) ⊙ B = (M ⊙ B) * (U : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [U, Matrix.mul_diagonal, Matrix.hadamard_apply]; ring
    rw [heq, Matrix.schattenNorm_mul_unitary]
  simp only [schurMultiplierPNorm_def, h1]

theorem schurMultiplierPNorm_le_schattenNorm {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p M ≤ Matrix.schattenNorm p M := by
  refine (schurMultiplierPNorm_le_iff hp0 M).mpr fun B hB ↦ ?_
  exact (schattenNorm_hadamard_le hp0 hp1 M B).trans
    ((mul_le_mul_of_nonneg_left hB (Matrix.schattenNorm_nonneg p M)).trans_eq (mul_one _))

theorem schurMultiplierPNorm_mul_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p (A * B) ≤ Matrix.schattenNorm p A * Matrix.schattenNorm p B :=
  (schurMultiplierPNorm_le_schattenNorm hp0 hp1 (A * B)).trans (schattenNorm_mul_le hp0 A B)

private lemma schattenNorm_vecMulVec_le_one {p : ℝ} (hp0 : 0 < p) {u v : Fin n → ℂ}
    (hu : (∑ i : Fin n, ‖u i‖ ^ 2) ≤ 1) (hv : (∑ j : Fin n, ‖v j‖ ^ 2) ≤ 1) :
    Matrix.schattenNorm p (Matrix.vecMulVec u v) ≤ 1 := by
  have hu_nn : 0 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_nn : 0 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [schattenNorm_vecMulVec hp0]
  exact (mul_le_mul (Real.rpow_le_one hu_nn hu (by norm_num))
    (Real.rpow_le_one hv_nn hv (by norm_num))
    (Real.rpow_nonneg hv_nn _) zero_le_one).trans_eq (one_mul 1)

private lemma bddAbove_schurMultiplier_vecMulVec_set {p : ℝ} (hp0 : 0 < p)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ u v : Fin n → ℂ,
      (∑ i : Fin n, ‖u i‖ ^ 2) ≤ 1 ∧ (∑ j : Fin n, ‖v j‖ ^ 2) ≤ 1 ∧
        r = Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec u v) } := by
  refine ⟨schurMultiplierPNorm p M, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  exact le_csSup (bddAbove_schurMultiplier_set hp0 M)
    ⟨Matrix.vecMulVec u v, schattenNorm_vecMulVec_le_one hp0 hu hv, rfl⟩

/-- Rank-one characterization of `schurMultiplierPNorm` for $0 < p \le 1$. -/
theorem schurMultiplierPNorm_eq_sSup_vecMulVec {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    schurMultiplierPNorm p M = sSup { r : ℝ | ∃ u v : Fin n → ℂ,
      (∑ i : Fin n, ‖u i‖ ^ 2) ≤ 1 ∧ (∑ j : Fin n, ‖v j‖ ^ 2) ≤ 1 ∧
        r = Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec u v) } := by
  let S₁ := { r : ℝ | ∃ u v : Fin n → ℂ,
    (∑ i : Fin n, ‖u i‖ ^ 2) ≤ 1 ∧ (∑ j : Fin n, ‖v j‖ ^ 2) ≤ 1 ∧
      r = Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec u v) }
  have hS₁_ne : S₁.Nonempty := ⟨0, 0, 0, by simp, by simp, by simp [hp0]⟩
  have hS₁_nonneg : 0 ≤ sSup S₁ :=
    Real.sSup_nonneg (by rintro _ ⟨u, v, -, -, rfl⟩; exact Matrix.schattenNorm_nonneg p _)
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierPNorm_le_iff hp0 M).mpr fun B hB ↦ ?_
    obtain ⟨u, v, hu, hv, hB_eq⟩ := unitary_mul_diagonal_mul_unitary_eq_sum B
    have hexp : M ⊙ B = ∑ k : Fin n,
        (((Matrix.toEuclideanLin B).singularValues k : ℂ)) •
          (M ⊙ Matrix.vecMulVec (u k) (v k)) := by
      ext i j; conv_lhs => rw [hB_eq]
      simp only [Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hpow : Matrix.schattenNorm p (M ⊙ B) ^ p ≤ sSup S₁ ^ p := by
      rw [hexp]
      calc Matrix.schattenNorm p (∑ k : Fin n,
              (((Matrix.toEuclideanLin B).singularValues k : ℂ)) •
                (M ⊙ Matrix.vecMulVec (u k) (v k))) ^ p
          ≤ ∑ k : Fin n, Matrix.schattenNorm p
              ((((Matrix.toEuclideanLin B).singularValues k : ℂ)) •
                (M ⊙ Matrix.vecMulVec (u k) (v k))) ^ p :=
            schattenNorm_rpow_sum_le hp0 hp1 Finset.univ _
        _ ≤ ∑ k : Fin n, (Matrix.toEuclideanLin B).singularValues k ^ p * sSup S₁ ^ p := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Matrix.schattenNorm_smul hp0, Real.mul_rpow (norm_nonneg _)
                (Matrix.schattenNorm_nonneg p _), Complex.norm_real,
              Real.norm_of_nonneg ((Matrix.toEuclideanLin B).singularValues_nonneg k)]
            have hk_le : Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec (u k) (v k)) ≤ sSup S₁ :=
              le_csSup (bddAbove_schurMultiplier_vecMulVec_set hp0 M)
                ⟨u k, v k, (hu k).le, (hv k).le, rfl⟩
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _) hk_le hp0.le)
              (Real.rpow_nonneg ((Matrix.toEuclideanLin B).singularValues_nonneg k) p)
        _ = Matrix.schattenNorm p B ^ p * sSup S₁ ^ p := by
            rw [← Finset.sum_mul, schattenNorm_rpow_eq_sum hp0 B]
            exact congrArg (· * sSup S₁ ^ p)
              (Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun _ ↦ rfl).symm
        _ ≤ 1 * sSup S₁ ^ p := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one (Matrix.schattenNorm_nonneg p B) hB hp0.le)
            (Real.rpow_nonneg hS₁_nonneg p)
        _ = sSup S₁ ^ p := one_mul _
    exact (Real.rpow_le_rpow_iff (Matrix.schattenNorm_nonneg p _) hS₁_nonneg hp0).mp hpow
  · refine csSup_le hS₁_ne ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact le_csSup (bddAbove_schurMultiplier_set hp0 M)
      ⟨Matrix.vecMulVec u v, schattenNorm_vecMulVec_le_one hp0 hu hv, rfl⟩

theorem schurMultiplierPNorm_le_iff_vecMulVec {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) {C : ℝ} :
    schurMultiplierPNorm p M ≤ C ↔
      ∀ u v : Fin n → ℂ,
        (∑ i : Fin n, ‖u i‖ ^ 2) ≤ 1 → (∑ j : Fin n, ‖v j‖ ^ 2) ≤ 1 →
          Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec u v) ≤ C := by
  rw [schurMultiplierPNorm_eq_sSup_vecMulVec hp0 hp1]
  refine ⟨fun h u v hu hv ↦
      (le_csSup (bddAbove_schurMultiplier_vecMulVec_set hp0 M) ⟨u, v, hu, hv, rfl⟩).trans h,
    fun h ↦ csSup_le ⟨0, 0, 0, by simp, by simp, by simp [hp0]⟩ ?_⟩
  rintro _ ⟨u, v, hu, hv, rfl⟩; exact h u v hu hv

theorem schurMultiplierPNorm_le_of_vecMulVec_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : Fin n → ℂ,
      Matrix.schattenNorm p (M ⊙ Matrix.vecMulVec u v) ≤
        C * (∑ i : Fin n, ‖u i‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ j : Fin n, ‖v j‖ ^ 2) ^ (1 / 2 : ℝ)) :
    schurMultiplierPNorm p M ≤ C := by
  refine (schurMultiplierPNorm_le_iff_vecMulVec hp0 hp1 M).mpr fun u v hu hv ↦ ?_
  have hu_nn : 0 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_nn : 0 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (h u v).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_one hu_nn hu (by norm_num)) hC)
    (Real.rpow_le_one hv_nn hv (by norm_num))
    (Real.rpow_nonneg hv_nn _) (mul_nonneg hC zero_le_one)).trans_eq (by ring))

/-! ### Triangular Masks and Projections -/

/-- The upper triangular mask $\chi_n$ on $n \times n$ complex matrices. -/
def upperTriangularMask (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0
theorem upperTriangularMask_def (n : ℕ) :
    upperTriangularMask n = Matrix.of fun i j ↦ if i ≤ j then 1 else 0 := by
  rw [upperTriangularMask]
@[simp]
theorem upperTriangularMask_apply (n : ℕ) (i j : Fin n) :
    upperTriangularMask n i j = if i ≤ j then 1 else 0 := by
  rw [upperTriangularMask_def, Matrix.of_apply]

/-- The upper triangular projection $\mathcal{P}_n A = \chi_n \star A$ on $M_n(\mathbb{C})$. -/
def upperTriangularProj (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := upperTriangularMask n ⊙ A
  map_add' A B := by ext i j; simp [Matrix.hadamard_apply, mul_add]
  map_smul' c A := by ext i j; simp [Matrix.hadamard_apply, mul_left_comm]
theorem upperTriangularProj_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    upperTriangularProj n A = upperTriangularMask n ⊙ A := by rw [upperTriangularProj]; rfl
@[simp]
theorem upperTriangularProj_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    upperTriangularProj n A = upperTriangularMask n ⊙ A := upperTriangularProj_def n A

/-- The anti-triangular Hankel mask $\Delta_n$ on $n \times n$ complex matrices. -/
def antiTriangularMask (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + (j : ℕ) < n then 1 else 0
theorem antiTriangularMask_def (n : ℕ) :
    antiTriangularMask n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + (j : ℕ) < n then 1 else 0 := by
  rw [antiTriangularMask]
@[simp]
theorem antiTriangularMask_apply (n : ℕ) (i j : Fin n) :
    antiTriangularMask n i j = if (i : ℕ) + (j : ℕ) < n then 1 else 0 := by
  rw [antiTriangularMask_def, Matrix.of_apply]

theorem antiTriangularMask_eq_submatrix_upperTriangularMask (n : ℕ) :
    antiTriangularMask n = (upperTriangularMask n).submatrix (Equiv.refl (Fin n)) Fin.revPerm := by
  ext i j
  simp only [antiTriangularMask_apply, Matrix.submatrix_apply, Equiv.refl_apply,
    Fin.revPerm_apply, upperTriangularMask_apply, Fin.le_def, Fin.val_rev]
  have hi : (i : ℕ) < n := i.isLt; have hj : (j : ℕ) < n := j.isLt
  by_cases h : (i : ℕ) + (j : ℕ) < n
  · have hle : (i : ℕ) ≤ n - (j + 1) := by omega
    simp [h, hle]
  · have hnot : ¬ ((i : ℕ) ≤ n - (j + 1)) := by omega
    simp [h, hnot]

/-- **Section 1 identity:** $\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} =
\|\chi_n\|_{\mathfrak{M}_p} = \|\Delta_n\|_{\mathfrak{M}_p}$ for all $p > 0$. -/
theorem transformerPNorm_upperTriangularProj_eq {p : ℝ} (hp0 : 0 < p) (n : ℕ) :
    transformerPNorm p (upperTriangularProj n) = schurMultiplierPNorm p (upperTriangularMask n) ∧
      schurMultiplierPNorm p (upperTriangularMask n) =
        schurMultiplierPNorm p (antiTriangularMask n) := by
  refine ⟨?_, ?_⟩
  · simp only [transformerPNorm_def, schurMultiplierPNorm_def, upperTriangularProj_apply]
  · rw [antiTriangularMask_eq_submatrix_upperTriangularMask]
    exact (schurMultiplierPNorm_submatrix_equiv hp0 (upperTriangularMask n)
      (Equiv.refl (Fin n)) Fin.revPerm).symm

/-! ### Exponent Continuity of Transformer and Schur Multiplier $p$-Quasinorms -/

private lemma transformerPNorm_zero_dim {p : ℝ} (hp : 0 < p)
    (T : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] Matrix (Fin 0) (Fin 0) ℂ) :
    transformerPNorm p T = 0 :=
  le_antisymm
    ((transformerPNorm_le_iff hp T).mpr fun B _ ↦ by rw [Subsingleton.elim (T B) 0]; simp [hp])
    (transformerPNorm_nonneg hp T)

theorem transformerPNorm_le_card_rpow_sub_mul_transformerPNorm {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    transformerPNorm p T ≤ (n : ℝ) ^ (1 / p - 1 / q) * transformerPNorm q T := by
  have hq : 0 < q := hp.trans_le hpq
  cases n with
  | zero =>
    rw [transformerPNorm_zero_dim hp T]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (transformerPNorm_nonneg hq T)
  | succ m =>
    refine (transformerPNorm_le_iff hp T).mpr fun B hB ↦ ?_
    have hBq := (Matrix.schattenNorm_anti_left hp hpq B).trans hB
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    have hcard : (Fintype.card (Fin (m + 1)) : ℝ) = N := by simp [N]
    calc Matrix.schattenNorm p (T B)
        ≤ N ^ (1 / p - 1 / q) * Matrix.schattenNorm q (T B) :=
          hcard ▸ schattenNorm_le_card_rpow_sub_mul_schattenNorm hp hpq (T B)
      _ ≤ N ^ (1 / p - 1 / q) * (transformerPNorm q T * 1) :=
          mul_le_mul_of_nonneg_left
            ((schattenNorm_apply_le_transformerPNorm_mul hq T B).trans
              (mul_le_mul_of_nonneg_left hBq (transformerPNorm_nonneg hq T)))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = N ^ (1 / p - 1 / q) * transformerPNorm q T := by ring

theorem card_rpow_sub_mul_transformerPNorm_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (n : ℝ) ^ (1 / q - 1 / p) * transformerPNorm q T ≤ transformerPNorm p T := by
  have hq : 0 < q := hp.trans_le hpq
  cases n with
  | zero => rw [transformerPNorm_zero_dim hq T, mul_zero]; exact transformerPNorm_nonneg hp T
  | succ m =>
    set N : ℝ := ((m + 1 : ℕ) : ℝ); have hN : 0 < N := by positivity
    have hcard : (Fintype.card (Fin (m + 1)) : ℝ) = N := by simp [N]
    rw [show 1 / q - 1 / p = -(1 / p - 1 / q) from by ring, Real.rpow_neg hN.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hN _)]
    refine (transformerPNorm_le_iff hq T).mpr fun B hB ↦ ?_
    have hBp : Matrix.schattenNorm p B ≤ N ^ (1 / p - 1 / q) := by
      have h1 := (schattenNorm_le_card_rpow_sub_mul_schattenNorm hp hpq B).trans
        (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      rwa [hcard, mul_one] at h1
    calc Matrix.schattenNorm q (T B)
        ≤ Matrix.schattenNorm p (T B) := Matrix.schattenNorm_anti_left hp hpq (T B)
      _ ≤ transformerPNorm p T * Matrix.schattenNorm p B :=
          schattenNorm_apply_le_transformerPNorm_mul hp T B
      _ ≤ transformerPNorm p T * N ^ (1 / p - 1 / q) :=
          mul_le_mul_of_nonneg_left hBp (transformerPNorm_nonneg hp T)
      _ = N ^ (1 / p - 1 / q) * transformerPNorm p T := mul_comm _ _

private lemma transformerPNorm_le_rpow_abs_sub_mul {m : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ →ₗ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    transformerPNorm p T ≤
      (((m + 1 : ℕ) : ℝ)) ^ |1 / p - 1 / q| * transformerPNorm q T := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ); have hN : 0 < N := by positivity
  rcases le_or_gt p q with hpq | hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq))]
    exact transformerPNorm_le_card_rpow_sub_mul_transformerPNorm hp hpq T
  · rw [← abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq hqp.le))]
    have hle := card_rpow_sub_mul_transformerPNorm_le hq hqp.le T
    have h1 := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hN (1 / q - 1 / p)).le
    have hcancel : N ^ (1 / q - 1 / p) * N ^ (1 / p - 1 / q) = 1 := by
      rw [← Real.rpow_add hN, show (1 / q - 1 / p) + (1 / p - 1 / q) = 0 from by ring,
        Real.rpow_zero]
    rwa [← mul_assoc, hcancel, one_mul] at h1

theorem continuousOn_transformerPNorm
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn (fun p : ℝ ↦ transformerPNorm p T) (Set.Ioi 0) := by
  intro q hq; rw [Metric.continuousWithinAt_iff]; intro ε hε
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun p hp _ ↦ ?_⟩
    simpa [transformerPNorm_zero_dim hp T, transformerPNorm_zero_dim hq T] using hε
  | succ m =>
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    have hN : 0 < N := by positivity
    set M := transformerPNorm q T
    have hcont_exp : ContinuousAt (fun p : ℝ ↦ N ^ |1 / p - 1 / q|) q :=
      (Real.continuousAt_const_rpow hN.ne').comp (continuous_abs.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hq.ne').sub continuousAt_const))
    have hcont_sub : ContinuousAt (fun p : ℝ ↦ N ^ (-|1 / p - 1 / q|)) q :=
      (Real.continuousAt_const_rpow hN.ne').comp ((continuous_abs.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hq.ne').sub continuousAt_const))).neg
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhds_nhds.mp
      (by simpa using hcont_exp.tendsto.mul (tendsto_const_nhds (x := M)) :
        Tendsto (fun p : ℝ ↦ N ^ |1 / p - 1 / q| * M) (𝓝 q) (𝓝 M)) ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhds_nhds.mp
      (by simpa using hcont_sub.tendsto.mul (tendsto_const_nhds (x := M)) :
        Tendsto (fun p : ℝ ↦ N ^ (-|1 / p - 1 / q|) * M) (𝓝 q) (𝓝 M)) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
    have hb1 := Real.dist_eq _ _ ▸ h1 (hdist.trans_le (min_le_left _ _))
    have hb2 := Real.dist_eq _ _ ▸ h2 (hdist.trans_le (min_le_right _ _))
    have hup_q : transformerPNorm p T ≤ N ^ |1 / p - 1 / q| * M :=
      transformerPNorm_le_rpow_abs_sub_mul hp hq T
    have hlo_q : N ^ (-|1 / p - 1 / q|) * M ≤ transformerPNorm p T := by
      have hqp := transformerPNorm_le_rpow_abs_sub_mul hq hp T
      rw [abs_sub_comm] at hqp
      have hmul := mul_le_mul_of_nonneg_left hqp (Real.rpow_pos_of_pos hN (-|1 / p - 1 / q|)).le
      have hcancel : N ^ (-|1 / p - 1 / q|) * N ^ |1 / p - 1 / q| = 1 := by
        rw [← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero]
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    rw [Real.dist_eq, abs_sub_lt_iff]; rw [abs_lt] at hb1 hb2; constructor <;> linarith

theorem tendsto_transformerPNorm_one
    (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun p : ℝ ↦ transformerPNorm p T) (𝓝 1) (𝓝 (transformerPNorm 1 T)) :=
  (continuousOn_transformerPNorm T).continuousAt (Ioi_mem_nhds one_pos)
theorem continuousOn_schurMultiplierPNorm (M : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn (fun p : ℝ ↦ schurMultiplierPNorm p M) (Set.Ioi 0) := by
  simpa only [schurMultiplierPNorm_eq_transformerPNorm] using
    continuousOn_transformerPNorm (schurMulLM M)
theorem tendsto_schurMultiplierPNorm_one (M : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun p : ℝ ↦ schurMultiplierPNorm p M) (𝓝 1) (𝓝 (schurMultiplierPNorm 1 M)) :=
  (continuousOn_schurMultiplierPNorm M).continuousAt (Ioi_mem_nhds one_pos)
end SchurMultiplierAndTransformer
end
end
end Papers.arxiv_2402_08045
