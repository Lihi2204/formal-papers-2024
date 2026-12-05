/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OperatorInterpolation
import PaperLib.Probability.Martingale.Concentration
import PaperLib.Statistics.Sequential.EllipticalPotential
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Trace-Determinant, Multi-Stage Elliptical Potentials, and Freedman Inequalities

Matrix trace-determinant, AM-GM log-determinant, multi-stage elliptical potential, and Freedman
concentration bounds from Appendix E of `arXiv:2402.10810v1`:

1. **Matrix trace-determinant, AM-GM log-determinant, and multi-stage elliptical potential bounds**
   (`lem:matrix-sum` repaired for `1 ≤ lam0`, `lem:log-sum` repaired without LHS factor `2`, and
   `lem:potential-ellip` for both `(Λ_t)⁻¹` and `(Λ_{t+1})⁻¹`, `main.tex:1779-1835`).
2. **Freedman's one-sided and two-sided inequalities** (`lem:bernstein`, `main.tex:1838-1850`) for
   adapted sequences taking values in `[0, 1]`.

## Main declarations

* `Papers.arxiv_2402_10810.matrixSeq`, `Papers.arxiv_2402_10810.sum_trace_mul_matrixSeq_inv_le`,
  `Papers.arxiv_2402_10810.log_det_matrixSeq_sub_le`,
  `Papers.arxiv_2402_10810.sum_trace_mul_matrixSeq_inv_le_log`: repaired `lem:matrix-sum` and
  `lem:log-sum`.
* `Papers.arxiv_2402_10810.ellipCov`, `Papers.arxiv_2402_10810.sum_ellipPotential_le_log_det`,
  `Papers.arxiv_2402_10810.sum_ellipPotential_succ_le_log_det`,
  `Papers.arxiv_2402_10810.sum_ellipPotential_le_log`: multi-stage elliptical potential bounds
  (`lem:potential-ellip`).
* `Papers.arxiv_2402_10810.measureReal_freedman_oneSided_le`,
  `Papers.arxiv_2402_10810.measureReal_freedman_twoSided_le`: Freedman concentration bounds for
  `[0, 1]`-valued processes (`lem:bernstein`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Appendix E):
* `lem:matrix-sum` (`main.tex:1779-1784`), `lem:log-sum` (`main.tex:1786-1798`), and
  `lem:potential-ellip` (`main.tex:1800-1835`):
  `sum_trace_mul_matrixSeq_inv_le`, `log_det_matrixSeq_sub_le`,
  `sum_ellipPotential_le_log_det`, `sum_ellipPotential_succ_le_log_det`,
  `sum_ellipPotential_le_log`.
* `lem:bernstein` (`main.tex:1838-1850`):
  `measureReal_freedman_oneSided_le`, `measureReal_freedman_twoSided_le`.

## Formalization Notes

* `lem:matrix-sum` (`main.tex:1780-1783`): omitted `1 ≤ lam0` (fails for `0 < lam0 < 1`); repaired
  with `1 ≤ lam0`.
* `lem:log-sum` (`main.tex:1789`): printed an extraneous factor `2` on the LHS while proving the
  exact unscaled log-determinant bound (`1795`); `log_det_matrixSeq_sub_le` states the exact
  unscaled inequality.
* `lem:potential-ellip` (`main.tex:1803`, `1807`): omitted `1 ≤ lam0` and `‖ϕ‖₂ ≤ 1` from the lemma
  header (used explicitly in its proof at `1807`); included explicitly here.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real BigOperators
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2402_10810

section EllipticalPotential

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma posSemidef_sum_vecMulVec {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, Matrix.vecMulVec (f i).ofLp (f i).ofLp).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun i _ ↦ by simpa using Matrix.posSemidef_vecMulVec_self_star (f i).ofLp

private lemma inv_sqrt_props {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ ∧
      (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ ∧
      (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 ∧
      CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
  have hsp : IsStrictlyPositive M := hM.isStrictlyPositive
  have hunit : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hsp.isUnit_cfcSqrt M)
  have hsym : ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg M).star_eq]
  have hsq : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
    rw [hM.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]
  exact ⟨hsym, hsq, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit⟩

private lemma det_one_add_inv_sqrt_sandwich {d : ℕ} {M G : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    (1 + (CFC.sqrt M)⁻¹ * G * (CFC.sqrt M)⁻¹).det = (M + G).det / M.det := by
  obtain ⟨_, _, hl, hr⟩ := inv_sqrt_props hM
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hfac : M + G = CFC.sqrt M * (1 + (CFC.sqrt M)⁻¹ * G * (CFC.sqrt M)⁻¹) * CFC.sqrt M := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hsq]
    congr 1
    calc G = (CFC.sqrt M * (CFC.sqrt M)⁻¹) * G * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) := by
          rw [hr, hl, Matrix.one_mul, Matrix.mul_one]
      _ = CFC.sqrt M * ((CFC.sqrt M)⁻¹ * G * (CFC.sqrt M)⁻¹) * CFC.sqrt M := by
          simp [Matrix.mul_assoc]
  have hdetM : (CFC.sqrt M).det * (CFC.sqrt M).det = M.det := by rw [← Matrix.det_mul, hsq]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetM,
    mul_div_cancel_left₀ _ hM.det_pos.ne']

private lemma trace_inv_sqrt_sandwich {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    ((CFC.sqrt M)⁻¹ * G * (CFC.sqrt M)⁻¹).trace = (G * M⁻¹).trace := by
  obtain ⟨_, hsq, _, _⟩ := inv_sqrt_props hM
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hsq]

/-- Cumulative matrix sequence `M_t = lam0 • 1 + ∑ k ∈ Finset.range t, G k`. -/
def matrixSeq {d : ℕ} (lam0 : ℝ) (G : ℕ → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ k ∈ Finset.range t, G k

theorem matrixSeq_def {d : ℕ} (lam0 : ℝ) (G : ℕ → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    matrixSeq lam0 G t = lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ k ∈ Finset.range t, G k := by
  unfold matrixSeq; rfl

@[simp] theorem matrixSeq_zero {d : ℕ} (lam0 : ℝ) (G : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    matrixSeq lam0 G 0 = lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [matrixSeq_def]

theorem matrixSeq_succ {d : ℕ} (lam0 : ℝ) (G : ℕ → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    matrixSeq lam0 G (t + 1) = matrixSeq lam0 G t + G t := by
  simp [matrixSeq_def, Finset.sum_range_succ, add_assoc]

theorem posDef_matrixSeq {d : ℕ} {lam0 : ℝ} (hlam : 0 < lam0)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ k, (G k).PosSemidef) (t : ℕ) :
    (matrixSeq lam0 G t).PosDef := by
  rw [matrixSeq_def]
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef
    (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
      fun k _ ↦ hG k)

private lemma one_le_matrixSeq {d : ℕ} {lam0 : ℝ} (hlam : 1 ≤ lam0)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ k, (G k).PosSemidef) (t : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ) ≤ matrixSeq lam0 G t := by
  rw [Matrix.le_iff, matrixSeq_def]
  have heq : lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ k ∈ Finset.range t, G k - 1 =
      (lam0 - 1) • 1 + ∑ k ∈ Finset.range t, G k := by rw [sub_smul, one_smul]; abel
  rw [heq]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.2 hlam)).add
    (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
      fun k _ ↦ hG k)

private lemma trace_mul_inv_le_two_log_det_div {d : ℕ} {M G : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (hM1 : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M)
    (hG : G.PosSemidef) (hG1 : G ≤ 1) :
    (G * M⁻¹).trace ≤ 2 * (Real.log (M + G).det - Real.log M.det) := by
  obtain ⟨hR_sym, _, hl, hr⟩ := inv_sqrt_props hM
  let R := (CFC.sqrt M)⁻¹
  let H := R * G * R
  have hH_psd : H.PosSemidef := by
    have h := hG.conjTranspose_mul_mul_same R
    change (Rᴴ * G * R).PosSemidef at h
    rwa [hR_sym] at h
  have hH_le_one : H ≤ 1 := by
    have hRMR : R * M * R = 1 := by
      have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
      calc R * M * R = R * (CFC.sqrt M * CFC.sqrt M) * R := by rw [hsq]
        _ = (R * CFC.sqrt M) * (CFC.sqrt M * R) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hl, hr, Matrix.one_mul]
    rw [Matrix.le_iff]
    have hsub : 1 - H = Rᴴ * (M - G) * R := by
      rw [hR_sym, Matrix.mul_sub, Matrix.sub_mul, hRMR]
    rw [hsub]
    exact (Matrix.le_iff.1 (hG1.trans hM1)).conjTranspose_mul_mul_same R
  have hHeig_le : ∀ i, hH_psd.isHermitian.eigenvalues i ≤ 1 := fun i ↦ by
    have hq := (Matrix.le_iff.1 hH_le_one).re_dotProduct_nonneg
      (hH_psd.isHermitian.eigenvectorBasis i).ofLp
    have hnorm : ‖hH_psd.isHermitian.eigenvectorBasis i‖ = 1 :=
      hH_psd.isHermitian.eigenvectorBasis.orthonormal.1 i
    have h1 : (hH_psd.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (hH_psd.isHermitian.eigenvectorBasis i).ofLp) = 1 := by
      rw [← inner_toEuclideanLin_eq_dot, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
        hnorm, one_pow]
    have h2 : (hH_psd.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        (H *ᵥ (hH_psd.isHermitian.eigenvectorBasis i).ofLp) =
        hH_psd.isHermitian.eigenvalues i := by
      simpa [star_trivial] using (hH_psd.isHermitian.eigenvalues_eq i).symm
    simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub, h1, h2] at hq
    linarith
  have hdet_prod : (1 + H).det = ∏ i : Fin d, (1 + hH_psd.isHermitian.eigenvalues i) := by
    simpa [sub_neg_eq_add] using hH_psd.isHermitian.det_one_sub_smul (-1 : ℝ)
  have hlog_det : Real.log (M + G).det - Real.log M.det =
      ∑ i : Fin d, Real.log (1 + hH_psd.isHermitian.eigenvalues i) := by
    rw [← Real.log_div (hM.add_posSemidef hG).det_pos.ne' hM.det_pos.ne',
      ← det_one_add_inv_sqrt_sandwich hM, hdet_prod,
      Real.log_prod fun i _ ↦ (by linarith [hH_psd.eigenvalues_nonneg i])]
  rw [← trace_inv_sqrt_sandwich hM G, hH_psd.isHermitian.trace_eq_sum_eigenvalues, hlog_det,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmin := ProbabilityTheory.min_one_le_two_mul_log_one_add (hH_psd.eigenvalues_nonneg i)
  rwa [min_eq_right (hHeig_le i)] at hmin

/-- **Repaired `lem:matrix-sum` (`main.tex:1779-1784`)**: for `1 ≤ lam0`, `M_0 = lam0 I`,
`M_{t+1} = M_t + G_t` with `0 ≤ G_t ≤ I`,
`∑ t ∈ Finset.range T, (G t * (matrixSeq lam0 G t)⁻¹).trace ≤ 2 * (log det M_T - log det M_0)`. -/
theorem sum_trace_mul_matrixSeq_inv_le {d : ℕ} {lam0 : ℝ} (hlam : 1 ≤ lam0)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ t, (G t).PosSemidef)
    (hG1 : ∀ t, G t ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, (G t * (matrixSeq lam0 G t)⁻¹).trace ≤
      2 * (Real.log (matrixSeq lam0 G T).det - Real.log (matrixSeq lam0 G 0).det) := by
  have hlam0 : 0 < lam0 := lt_of_lt_of_le zero_lt_one hlam
  calc ∑ t ∈ Finset.range T, (G t * (matrixSeq lam0 G t)⁻¹).trace
      ≤ ∑ t ∈ Finset.range T,
          (2 * Real.log (matrixSeq lam0 G (t + 1)).det - 2 * Real.log (matrixSeq lam0 G t).det) :=
        Finset.sum_le_sum fun t _ ↦ by
          have h := trace_mul_inv_le_two_log_det_div (posDef_matrixSeq hlam0 hG t)
            (one_le_matrixSeq hlam hG t) (hG t) (hG1 t)
          rw [← matrixSeq_succ] at h; linarith
    _ = 2 * Real.log (matrixSeq lam0 G T).det - 2 * Real.log (matrixSeq lam0 G 0).det :=
        Finset.sum_range_sub (fun t ↦ 2 * Real.log (matrixSeq lam0 G t).det) T
    _ = 2 * (Real.log (matrixSeq lam0 G T).det - Real.log (matrixSeq lam0 G 0).det) := by ring

/-- **Repaired `lem:log-sum` (`main.tex:1786-1798`)**: without the extraneous factor `2` printed on
the LHS of `main.tex:1789`, for `0 < lam0` and PSD `G_t` with `(G_t).trace ≤ B²`,
`log det M_N - log det (lam0 I) ≤ d * log (1 + N * B² / (d * lam0))`. -/
theorem log_det_matrixSeq_sub_le {d : ℕ} {lam0 B : ℝ} (hlam : 0 < lam0)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ t, (G t).PosSemidef)
    {N : ℕ} (htr : ∀ t < N, (G t).trace ≤ B ^ 2) :
    Real.log (matrixSeq lam0 G N).det - Real.log (matrixSeq lam0 G 0).det ≤
      (d : ℝ) * Real.log (1 + (N : ℝ) * B ^ 2 / ((d : ℝ) * lam0)) := by
  by_cases hd : d = 0
  · subst hd; simp [matrixSeq_def]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    have hMN := posDef_matrixSeq hlam hG N
    have hM0 := posDef_matrixSeq hlam hG 0
    have htrMN : (matrixSeq lam0 G N).trace ≤ (d : ℝ) * lam0 + (N : ℝ) * B ^ 2 := by
      rw [matrixSeq_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin, Matrix.trace_sum]
      have hsum : ∑ k ∈ Finset.range N, (G k).trace ≤ (N : ℝ) * B ^ 2 :=
        (Finset.sum_le_sum fun k hk ↦ htr k (Finset.mem_range.1 hk)).trans_eq (by simp)
      linarith
    have hdiv : (matrixSeq lam0 G N).trace / (d : ℝ) ≤
        lam0 * (1 + (N : ℝ) * B ^ 2 / ((d : ℝ) * lam0)) := by
      rw [div_le_iff₀ hd_pos]
      have heq : lam0 * (1 + (N : ℝ) * B ^ 2 / ((d : ℝ) * lam0)) * (d : ℝ) =
          (d : ℝ) * lam0 + (N : ℝ) * B ^ 2 := by field_simp [hd_pos.ne', hlam.ne']
      linarith
    have hdet_amgm : (matrixSeq lam0 G N).det ≤ ((matrixSeq lam0 G N).trace / (d : ℝ)) ^ d := by
      simpa [Fintype.card_fin] using hMN.posSemidef.det_le_trace_div_card_pow
    have hdet0 : (matrixSeq lam0 G 0).det = lam0 ^ d := by
      simp [matrixSeq_zero, Fintype.card_fin]
    have hratio : (matrixSeq lam0 G N).det / (matrixSeq lam0 G 0).det ≤
        (1 + (N : ℝ) * B ^ 2 / ((d : ℝ) * lam0)) ^ d := by
      refine (div_le_iff₀ hM0.det_pos).2 ?_
      rw [hdet0, mul_comm, ← mul_pow]
      exact hdet_amgm.trans (pow_le_pow_left₀ (div_nonneg hMN.posSemidef.trace_nonneg hd_pos.le)
        hdiv d)
    rw [← Real.log_div hMN.det_pos.ne' hM0.det_pos.ne']
    exact (Real.log_le_log (div_pos hMN.det_pos hM0.det_pos) hratio).trans_eq (Real.log_pow _ d)

/-- Combined bound from repaired `lem:matrix-sum` and repaired `lem:log-sum`:
`∑ t < T, tr(G_t M_t⁻¹) ≤ 2 d log(1 + T B² / (d lam0))`. -/
theorem sum_trace_mul_matrixSeq_inv_le_log {d : ℕ} {lam0 B : ℝ} (hlam : 1 ≤ lam0)
    {G : ℕ → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ t, (G t).PosSemidef) (hG1 : ∀ t, G t ≤ 1)
    {T : ℕ} (htr : ∀ t < T, (G t).trace ≤ B ^ 2) :
    ∑ t ∈ Finset.range T, (G t * (matrixSeq lam0 G t)⁻¹).trace ≤
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) * B ^ 2 / ((d : ℝ) * lam0)) := by
  have h1 := sum_trace_mul_matrixSeq_inv_le hlam hG hG1 T
  have h2 := log_det_matrixSeq_sub_le (lt_of_lt_of_le zero_lt_one hlam) hG htr
  linarith

/-- Episodic multi-stage covariance matrix
`Λ_t = lam0 I + ∑ τ ∈ Finset.range t, ∑ h : Fin H, vecMulVec (ϕ τ h).ofLp (ϕ τ h).ofLp`. -/
def ellipCov {d H : ℕ} (lam0 : ℝ) (ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  matrixSeq lam0 (fun τ ↦ ∑ h : Fin H, Matrix.vecMulVec (ϕ τ h).ofLp (ϕ τ h).ofLp) t

theorem ellipCov_def {d H : ℕ} (lam0 : ℝ) (ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ellipCov lam0 ϕ t =
      lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ τ ∈ Finset.range t, ∑ h : Fin H, Matrix.vecMulVec (ϕ τ h).ofLp (ϕ τ h).ofLp := by
  unfold ellipCov matrixSeq; rfl

@[simp] theorem ellipCov_zero {d H : ℕ} (lam0 : ℝ) (ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)) :
    ellipCov lam0 ϕ 0 = lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [ellipCov_def]

theorem ellipCov_succ {d H : ℕ} (lam0 : ℝ) (ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ellipCov lam0 ϕ (t + 1) =
      ellipCov lam0 ϕ t + ∑ h : Fin H, Matrix.vecMulVec (ϕ t h).ofLp (ϕ t h).ofLp := by
  simp [ellipCov_def, Finset.sum_range_succ, add_assoc]

theorem posDef_ellipCov {d H : ℕ} {lam0 : ℝ} (hlam : 0 < lam0)
    (ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (ellipCov lam0 ϕ t).PosDef :=
  posDef_matrixSeq hlam (fun τ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ τ h) t

private lemma real_le_two_mul_H_log_one_add {H : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ (H : ℝ)) :
    x ≤ 2 * (H : ℝ) * Real.log (1 + x) := by
  by_cases hH : H = 0
  · subst hH; have hx : x = 0 := le_antisymm (by simpa using hxH) hx0; simp [hx]
  · have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hH)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hH)
    have hmin := ProbabilityTheory.min_one_le_two_mul_log_one_add (div_nonneg hx0 hHp.le)
    rw [min_eq_right ((div_le_one hHp).2 hxH)] at hmin
    have hlog : Real.log (1 + x / (H : ℝ)) ≤ Real.log (1 + x) :=
      Real.log_le_log (by positivity) (by linarith [div_le_self hx0 hH1])
    have hmul := mul_le_mul_of_nonneg_left
      (hmin.trans (mul_le_mul_of_nonneg_left hlog zero_le_two)) hHp.le
    rw [mul_div_cancel₀ x hHp.ne'] at hmul
    linarith

/-- **Repaired `lem:potential-ellip` (`main.tex:1800-1835`)**: for `1 ≤ lam0` and unit-ball features
`‖ϕ t h‖ ≤ 1`,
`∑ t < T, ∑ h : Fin H, ⟪ϕ t h, (ellipCov lam0 ϕ t)⁻¹ (ϕ t h)⟫ ≤ 2 H (log det Λ_T - log det Λ_0)`. -/
theorem sum_ellipPotential_le_log_det {d H : ℕ} {lam0 : ℝ} (hlam : 1 ≤ lam0)
    {ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)} (hϕ : ∀ t h, ‖ϕ t h‖ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ h : Fin H,
        ⟪ϕ t h, ((ellipCov lam0 ϕ t)⁻¹).toEuclideanLin (ϕ t h)⟫ ≤
      2 * (H : ℝ) * (Real.log (ellipCov lam0 ϕ T).det - Real.log (ellipCov lam0 ϕ 0).det) := by
  have hlam0 : 0 < lam0 := lt_of_lt_of_le zero_lt_one hlam
  have hstep : ∀ t : ℕ, ∑ h : Fin H, ⟪ϕ t h, ((ellipCov lam0 ϕ t)⁻¹).toEuclideanLin (ϕ t h)⟫ ≤
      2 * (H : ℝ) *
        (Real.log (ellipCov lam0 ϕ (t + 1)).det - Real.log (ellipCov lam0 ϕ t).det) := by
    intro t
    let M := ellipCov lam0 ϕ t
    let G := ∑ h : Fin H, Matrix.vecMulVec (ϕ t h).ofLp (ϕ t h).ofLp
    have hM : M.PosDef := posDef_ellipCov hlam0 ϕ t
    have hG : G.PosSemidef := posSemidef_sum_vecMulVec _ fun h ↦ ϕ t h
    have hMinv_le : M⁻¹ ≤ 1 := by
      have h1M : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M :=
        one_le_matrixSeq hlam (fun τ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ τ h) t
      simpa using Matrix.PosDef.inv_le_inv Matrix.PosDef.one h1M
    have hsum_nn : 0 ≤ ∑ h : Fin H, ⟪ϕ t h, (M⁻¹).toEuclideanLin (ϕ t h)⟫ :=
      Finset.sum_nonneg fun h _ ↦ by
        rw [inner_toEuclideanLin_eq_dot]
        exact hM.inv.posSemidef.dotProduct_mulVec_nonneg (ϕ t h).ofLp
    have hsum_leH : ∑ h : Fin H, ⟪ϕ t h, (M⁻¹).toEuclideanLin (ϕ t h)⟫ ≤ (H : ℝ) := by
      calc ∑ h : Fin H, ⟪ϕ t h, (M⁻¹).toEuclideanLin (ϕ t h)⟫
          ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ by
            have hq := (Matrix.le_iff.1 hMinv_le).re_dotProduct_nonneg (ϕ t h).ofLp
            have h1 : (ϕ t h).ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (ϕ t h).ofLp =
                ‖ϕ t h‖ ^ 2 := by
              rw [← inner_toEuclideanLin_eq_dot, toEuclideanLin_one_apply,
                real_inner_self_eq_norm_sq]
            simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub, h1,
              ← inner_toEuclideanLin_eq_dot] at hq
            have hn : ‖ϕ t h‖ ^ 2 ≤ 1 := by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (hϕ t h) 2
            linarith
        _ = (H : ℝ) := by simp
    obtain ⟨hR_sym, _, _, _⟩ := inv_sqrt_props hM
    let Q := (CFC.sqrt M)⁻¹ * G * (CFC.sqrt M)⁻¹
    have hQ_psd : Q.PosSemidef := by
      have h := hG.conjTranspose_mul_mul_same (CFC.sqrt M)⁻¹
      change (((CFC.sqrt M)⁻¹)ᴴ * G * (CFC.sqrt M)⁻¹).PosSemidef at h
      rwa [hR_sym] at h
    have hQ_tr : Q.trace = ∑ h : Fin H, ⟪ϕ t h, (M⁻¹).toEuclideanLin (ϕ t h)⟫ := by
      rw [trace_inv_sqrt_sandwich hM G]
      simp only [G, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.trace_vecMulVec_mul, ← inner_toEuclideanLin_eq_dot]
    have hweier : 1 + Q.trace ≤ (1 + Q).det := by
      have hdet_prod : (1 + Q).det = ∏ i : Fin d, (1 + hQ_psd.isHermitian.eigenvalues i) := by
        simpa [sub_neg_eq_add] using hQ_psd.isHermitian.det_one_sub_smul (-1 : ℝ)
      rw [hQ_psd.isHermitian.trace_eq_sum_eigenvalues, hdet_prod]
      exact Finset.one_add_sum_le_prod_one_add (s := Finset.univ) fun i _ ↦
        hQ_psd.eigenvalues_nonneg i
    have hlog_le : Real.log (1 + ∑ h : Fin H, ⟪ϕ t h, (M⁻¹).toEuclideanLin (ϕ t h)⟫) ≤
        Real.log (ellipCov lam0 ϕ (t + 1)).det - Real.log M.det := by
      rw [← hQ_tr, ← Real.log_div (posDef_ellipCov hlam0 ϕ (t + 1)).det_pos.ne' hM.det_pos.ne',
        ellipCov_succ, ← det_one_add_inv_sqrt_sandwich hM]
      exact Real.log_le_log (by linarith [hQ_psd.trace_nonneg]) hweier
    exact (real_le_two_mul_H_log_one_add hsum_nn hsum_leH).trans
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  calc ∑ t ∈ Finset.range T, ∑ h : Fin H,
        ⟪ϕ t h, ((ellipCov lam0 ϕ t)⁻¹).toEuclideanLin (ϕ t h)⟫
      ≤ ∑ t ∈ Finset.range T, (2 * (H : ℝ) * Real.log (ellipCov lam0 ϕ (t + 1)).det -
          2 * (H : ℝ) * Real.log (ellipCov lam0 ϕ t).det) :=
        Finset.sum_le_sum fun t _ ↦ by linarith [hstep t]
    _ = 2 * (H : ℝ) * Real.log (ellipCov lam0 ϕ T).det -
          2 * (H : ℝ) * Real.log (ellipCov lam0 ϕ 0).det :=
        Finset.sum_range_sub (fun t ↦ 2 * (H : ℝ) * Real.log (ellipCov lam0 ϕ t).det) T
    _ = 2 * (H : ℝ) * (Real.log (ellipCov lam0 ϕ T).det - Real.log (ellipCov lam0 ϕ 0).det) := by
        ring

/-- Shifted `(Λ_{t+1})⁻¹` variant of `lem:potential-ellip` via `(Λ_{t+1})⁻¹ ≤ (Λ_t)⁻¹`. -/
theorem sum_ellipPotential_succ_le_log_det {d H : ℕ} {lam0 : ℝ} (hlam : 1 ≤ lam0)
    {ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)} (hϕ : ∀ t h, ‖ϕ t h‖ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ h : Fin H,
        ⟪ϕ t h, ((ellipCov lam0 ϕ (t + 1))⁻¹).toEuclideanLin (ϕ t h)⟫ ≤
      2 * (H : ℝ) * (Real.log (ellipCov lam0 ϕ T).det - Real.log (ellipCov lam0 ϕ 0).det) := by
  have hlam0 : 0 < lam0 := lt_of_lt_of_le zero_lt_one hlam
  refine (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun h _ ↦ ?_).trans
    (sum_ellipPotential_le_log_det hlam hϕ T)
  have hle : ellipCov lam0 ϕ t ≤ ellipCov lam0 ϕ (t + 1) := by
    rw [Matrix.le_iff, ellipCov_succ, add_sub_cancel_left]
    exact posSemidef_sum_vecMulVec _ fun h' ↦ ϕ t h'
  have hinv := Matrix.PosDef.inv_le_inv (posDef_ellipCov hlam0 ϕ t) hle
  have hdiff := (Matrix.le_iff.1 hinv).re_dotProduct_nonneg (ϕ t h).ofLp
  simp only [star_trivial, RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub,
    ← inner_toEuclideanLin_eq_dot] at hdiff
  linarith

/-- Combined multi-stage elliptical potential bound
`∑ t < T, ∑ h : Fin H, ‖ϕ t h‖²_{(Λ_t)⁻¹} ≤ 2 H d log (1 + T H / (d lam0))`. -/
theorem sum_ellipPotential_le_log {d H : ℕ} {lam0 : ℝ} (hlam : 1 ≤ lam0)
    {ϕ : ℕ → Fin H → EuclideanSpace ℝ (Fin d)} (hϕ : ∀ t h, ‖ϕ t h‖ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ h : Fin H,
        ⟪ϕ t h, ((ellipCov lam0 ϕ t)⁻¹).toEuclideanLin (ϕ t h)⟫ ≤
      2 * (H : ℝ) * (d : ℝ) * Real.log (1 + (T : ℝ) * (H : ℝ) / ((d : ℝ) * lam0)) := by
  have h1 := sum_ellipPotential_le_log_det hlam hϕ T
  have htr : ∀ t < T, (∑ h : Fin H, Matrix.vecMulVec (ϕ t h).ofLp (ϕ t h).ofLp).trace ≤
      (Real.sqrt (H : ℝ)) ^ 2 := fun t _ ↦ by
    rw [Real.sq_sqrt (Nat.cast_nonneg H), Matrix.trace_sum]
    calc ∑ h : Fin H, (Matrix.vecMulVec (ϕ t h).ofLp (ϕ t h).ofLp).trace
        = ∑ h : Fin H, ‖ϕ t h‖ ^ 2 := Finset.sum_congr rfl fun h _ ↦ by
          rw [Matrix.trace_vecMulVec, PiLp.norm_sq_eq_of_L2]
          simp [dotProduct, Real.norm_eq_abs, sq]
      _ ≤ ∑ _h : Fin H, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hϕ t h) 2
      _ = (H : ℝ) := by simp
  have h2 := log_det_matrixSeq_sub_le (B := Real.sqrt (H : ℝ)) (lt_of_lt_of_le zero_lt_one hlam)
    (fun τ ↦ posSemidef_sum_vecMulVec _ fun h ↦ ϕ τ h) htr
  rw [Real.sq_sqrt (Nat.cast_nonneg H)] at h2
  change Real.log (ellipCov lam0 ϕ T).det - Real.log (ellipCov lam0 ϕ 0).det ≤ _ at h2
  nlinarith [Nat.cast_nonneg (α := ℝ) H]

end EllipticalPotential

section Freedman

private def freedmanMart {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (min m n), (μ[X i | ℱ i] ω - X i ω)

private lemma freedman_unit_integrable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i ω, 0 ≤ X i ω) (hX_1 : ∀ i ω, X i ω ≤ 1) (i : ℕ) :
    Integrable (X i) μ ∧ Integrable (fun ω ↦ X i ω ^ 2) μ ∧
      (∀ᵐ ω ∂μ, 0 ≤ μ[X i | ℱ i] ω ∧ μ[X i | ℱ i] ω ≤ 1) := by
  have hintX : Integrable (X i) μ :=
    Integrable.of_bound ((hX_meas i).mono (ℱ.le (i + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hX_0 i ω)]; exact hX_1 i ω)
  have hintX2 : Integrable (fun ω ↦ X i ω ^ 2) μ :=
    Integrable.of_bound (((hX_meas i).mono (ℱ.le (i + 1))).pow 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa using pow_le_pow_left₀ (hX_0 i ω) (hX_1 i ω) 2)
  have hce0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[X i | ℱ i] := condExp_nonneg (ae_of_all _ (hX_0 i))
  have hce1 : μ[X i | ℱ i] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hle := condExp_mono (m := ℱ i) hintX (integrable_const (1 : ℝ)) (ae_of_all _ (hX_1 i))
    rwa [condExp_const (ℱ.le i) (1 : ℝ)] at hle
  exact ⟨hintX, hintX2, by filter_upwards [hce0, hce1] with ω h0 h1 using ⟨h0, h1⟩⟩

private lemma freedmanMart_inc {Ω : Type*} {m0 : MeasurableSpace Ω} (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    freedmanMart ℱ μ X n (k + 1) ω - freedmanMart ℱ μ X n k ω =
      if k < n then μ[X k | ℱ k] ω - X k ω else 0 := by
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, freedmanMart, freedmanMart, min_eq_left (Nat.succ_le_of_lt hkn),
      min_eq_left hkn.le, Finset.sum_range_succ, add_sub_cancel_left]
  · rw [ite_eq_right hkn, freedmanMart, freedmanMart, min_eq_right (show n ≤ k + 1 by omega),
      min_eq_right (show n ≤ k by omega), sub_self]

private lemma freedmanMart_props {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i ω, 0 ≤ X i ω) (hX_1 : ∀ i ω, X i ω ≤ 1) (n : ℕ) :
    Martingale (freedmanMart ℱ μ X n) ℱ μ ∧
      (∀ k, ∀ᵐ ω ∂μ, |freedmanMart ℱ μ X n (k + 1) ω - freedmanMart ℱ μ X n k ω| ≤ 1) ∧
      (∀ᵐ ω ∂μ, predictableQuadVariation (freedmanMart ℱ μ X n) ℱ μ n ω ≤
        ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω) := by
  have hadp : StronglyAdapted ℱ (freedmanMart ℱ μ X n) := fun m ↦ by
    have hfn : freedmanMart ℱ μ X n m =
        ∑ i ∈ Finset.range (min m n), fun ω ↦ μ[X i | ℱ i] ω - X i ω := by
      ext ω; simp [freedmanMart]
    rw [hfn]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    have him : i < m := lt_of_lt_of_le (Finset.mem_range.1 hi) (min_le_left m n)
    exact (stronglyMeasurable_condExp.mono (ℱ.mono him.le)).sub
      ((hX_meas i).mono (ℱ.mono (Nat.succ_le_of_lt him)))
  have hintM : ∀ m, Integrable (freedmanMart ℱ μ X n m) μ := fun m ↦ by
    have hfn : freedmanMart ℱ μ X n m =
        ∑ i ∈ Finset.range (min m n), fun ω ↦ μ[X i | ℱ i] ω - X i ω := by
      ext ω; simp [freedmanMart]
    rw [hfn]
    exact integrable_finsetSum' _ fun i _ ↦
      integrable_condExp.sub (freedman_unit_integrable hX_meas hX_0 hX_1 i).1
  have hmart : Martingale (freedmanMart ℱ μ X n) ℱ μ := by
    have hstep : ∀ k, μ[freedmanMart ℱ μ X n (k + 1) - freedmanMart ℱ μ X n k | ℱ k] =ᵐ[μ] 0 := by
      intro k
      by_cases hkn : k < n
      · have hinc : freedmanMart ℱ μ X n (k + 1) - freedmanMart ℱ μ X n k =
            fun ω ↦ μ[X k | ℱ k] ω - X k ω :=
          funext fun ω ↦ by simpa [hkn] using freedmanMart_inc ℱ μ X n k ω
        rw [hinc]
        have hsub := condExp_sub (integrable_condExp (m := ℱ k) (μ := μ) (f := X k))
          (freedman_unit_integrable hX_meas hX_0 hX_1 k).1 (ℱ k)
        have hid := condExp_of_stronglyMeasurable (ℱ.le k)
          (stronglyMeasurable_condExp (m := ℱ k) (μ := μ) (f := X k)) integrable_condExp
        filter_upwards [hsub] with ω hω
        change μ[μ[X k | ℱ k] - X k | ℱ k] ω = 0
        rw [hω, Pi.sub_apply, hid, sub_self]
      · have h0 : freedmanMart ℱ μ X n (k + 1) - freedmanMart ℱ μ X n k = 0 :=
          funext fun ω ↦ by simpa [hkn] using freedmanMart_inc ℱ μ X n k ω
        rw [h0, condExp_zero]
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    induction t, hst using Nat.le_induction with
    | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hintM s)).eventuallyEq
    | succ k hsk ih =>
      have hsplit : freedmanMart ℱ μ X n (k + 1) =
          freedmanMart ℱ μ X n k + (freedmanMart ℱ μ X n (k + 1) - freedmanMart ℱ μ X n k) := by
        ext ω; simp
      rw [hsplit]
      have htower : μ[freedmanMart ℱ μ X n (k + 1) - freedmanMart ℱ μ X n k | ℱ s] =ᵐ[μ] 0 :=
        (ℱ.condExp_condExp _ hsk).symm.trans
          ((condExp_congr_ae (hstep k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hintM k) ((hintM (k + 1)).sub (hintM k)) (ℱ s), ih, htower]
        with ω ha h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢
      rw [ha, h1, h2, add_zero]
  have habs : ∀ k, ∀ᵐ ω ∂μ,
      |freedmanMart ℱ μ X n (k + 1) ω - freedmanMart ℱ μ X n k ω| ≤ 1 := fun k ↦ by
    filter_upwards [(freedman_unit_integrable hX_meas hX_0 hX_1 k).2.2] with ω ⟨h0, h1⟩
    rw [freedmanMart_inc]
    split_ifs
    · rw [abs_le]; constructor <;> linarith [hX_0 k ω, hX_1 k ω]
    · norm_num
  have hpqv : ∀ᵐ ω ∂μ, predictableQuadVariation (freedmanMart ℱ μ X n) ℱ μ n ω ≤
      ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω := by
    have hterm : ∀ i ∈ Finset.range n, ∀ᵐ ω ∂μ,
        μ[fun ω' ↦ ‖freedmanMart ℱ μ X n (i + 1) ω' - freedmanMart ℱ μ X n i ω'‖ ^ 2 | ℱ i] ω ≤
          μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω := fun i hi ↦ by
      have hin : i < n := Finset.mem_range.1 hi
      obtain ⟨hintX, hintX2, hce⟩ := freedman_unit_integrable (μ := μ) hX_meas hX_0 hX_1 i
      let c : Ω → ℝ := μ[X i | ℱ i]
      have hc_sm : StronglyMeasurable[ℱ i] c := stronglyMeasurable_condExp
      have hint_cX : Integrable (fun ω ↦ c ω * X i ω) μ :=
        hintX.bdd_mul (hc_sm.mono (ℱ.le i)).aestronglyMeasurable
          (by filter_upwards [hce] with ω ⟨h0, h1⟩; rw [Real.norm_of_nonneg h0]; exact h1)
      have hint_c2 : Integrable (fun ω ↦ c ω ^ 2) μ :=
        Integrable.of_bound ((hc_sm.mono (ℱ.le i)).pow 2).aestronglyMeasurable 1
          (by
            filter_upwards [hce] with ω ⟨h0, h1⟩
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            simpa using pow_le_pow_left₀ h0 h1 2)
      have hinc_sq : (fun ω' ↦ ‖freedmanMart ℱ μ X n (i + 1) ω' - freedmanMart ℱ μ X n i ω'‖ ^ 2) =
          fun ω' ↦ X i ω' ^ 2 + (c ω' ^ 2 - 2 * (c ω' * X i ω')) := funext fun ω' ↦ by
        rw [freedmanMart_inc, ite_eq_left hin, Real.norm_eq_abs, sq_abs]; ring
      rw [hinc_sq]
      have hc2_eq : μ[fun ω' ↦ c ω' ^ 2 | ℱ i] = fun ω' ↦ c ω' ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le i) (hc_sm.pow 2) hint_c2
      filter_upwards [condExp_add hintX2 (hint_c2.sub (hint_cX.const_mul 2)) (ℱ i),
        condExp_sub hint_c2 (hint_cX.const_mul 2) (ℱ i),
        condExp_smul (2 : ℝ) (fun ω' ↦ c ω' * X i ω') (ℱ i),
        condExp_mul_of_stronglyMeasurable_left hc_sm hint_cX hintX] with ω ha hs hsm hp
      simp only [Pi.add_apply, Pi.sub_apply] at ha hs
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hsm hp
      have ha' : μ[fun ω' ↦ X i ω' ^ 2 + (c ω' ^ 2 - 2 * (c ω' * X i ω')) | ℱ i] ω =
          μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω + μ[fun ω' ↦ c ω' ^ 2 - 2 * (c ω' * X i ω') | ℱ i] ω := ha
      have hs' : μ[fun ω' ↦ c ω' ^ 2 - 2 * (c ω' * X i ω') | ℱ i] ω =
          c ω ^ 2 - μ[fun ω' ↦ 2 * (c ω' * X i ω') | ℱ i] ω := by
        rw [hc2_eq] at hs; exact hs
      have hsm' : μ[fun ω' ↦ 2 * (c ω' * X i ω') | ℱ i] ω =
          2 * μ[fun ω' ↦ c ω' * X i ω' | ℱ i] ω := hsm
      have hp' : μ[fun ω' ↦ c ω' * X i ω' | ℱ i] ω = c ω * c ω := hp
      rw [ha', hs', hsm', hp']; nlinarith [sq_nonneg (c ω)]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).2 hterm] with ω hω
    rw [predictableQuadVariation_def]
    exact Finset.sum_le_sum hω
  exact ⟨hmart, habs, hpqv⟩

private lemma freedman_of_limit {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {E : Set Ω} {ε k C : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k)
    (hbound : ∀ v : ℝ, 0 < v → k ≤ v →
      μ.real E ≤ C * Real.exp (-ε ^ 2 / (2 * v + 2 * ε / 3))) :
    μ.real E ≤ C * Real.exp (-ε ^ 2 / (2 * k + 2 * ε / 3)) := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simpa using hbound 1 zero_lt_one zero_le_one
    · have htend : Filter.Tendsto
          (fun j : ℕ ↦ C * Real.exp (-ε ^ 2 / (2 * ((j : ℝ) + 1)⁻¹ + 2 * ε / 3)))
          Filter.atTop (nhds (C * Real.exp (-ε ^ 2 / (2 * (0 : ℝ) + 2 * ε / 3)))) := by
        have hinv : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
        have hfrac : Filter.Tendsto
            (fun j : ℕ ↦ -ε ^ 2 / (2 * ((j : ℝ) + 1)⁻¹ + 2 * ε / 3))
            Filter.atTop (nhds (-ε ^ 2 / (2 * (0 : ℝ) + 2 * ε / 3))) :=
          tendsto_const_nhds.div ((hinv.const_mul 2).add tendsto_const_nhds) (by linarith)
        exact ((Real.continuous_exp.tendsto _).comp hfrac).const_mul C
      exact ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨0, fun j _ ↦
        hbound ((j : ℝ) + 1)⁻¹ (by positivity) (by positivity)⟩)
  · exact hbound k hk_pos le_rfl

/-- **Freedman's one-sided inequality (`lem:bernstein`, `main.tex:1838-1850`)**: for an adapted
sequence `X` with `X i` `(ℱ (i + 1))`-measurable and `0 ≤ X i ω ≤ 1`, and for all `0 ≤ ε`, `0 ≤ k`,
`μ.real {ω | ε ≤ ∑ i < n, (μ[X i | ℱ i] ω - X i ω) ∧ ∑ i < n, μ[X i ^ 2 | ℱ i] ω ≤ k} ≤
  exp (-ε² / (2 k + 2 ε / 3))`. -/
theorem measureReal_freedman_oneSided_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i ω, 0 ≤ X i ω) (hX_1 : ∀ i ω, X i ω ≤ 1)
    (n : ℕ) {ε k : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, (μ[X i | ℱ i] ω - X i ω) ∧
        ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω ≤ k} ≤
      Real.exp (-ε ^ 2 / (2 * k + 2 * ε / 3)) := by
  obtain ⟨hM, hb, hpqv⟩ := freedmanMart_props (μ := μ) hX_meas hX_0 hX_1 n
  have hM0 : freedmanMart ℱ μ X n 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [freedmanMart]
  have hL2 : ∀ m, MemLp (freedmanMart ℱ μ X n m) 2 μ := fun m ↦ by
    refine MemLp.of_bound ((hM.stronglyMeasurable m).mono (ℱ.le m)).aestronglyMeasurable (m : ℝ) ?_
    induction m with
    | zero => exact ae_of_all _ fun ω ↦ by simp [freedmanMart]
    | succ j ih =>
      filter_upwards [ih, hb j] with ω h1 h2
      have htri := abs_add_le (freedmanMart ℱ μ X n j ω)
        (freedmanMart ℱ μ X n (j + 1) ω - freedmanMart ℱ μ X n j ω)
      rw [add_sub_cancel] at htri
      rw [Real.norm_eq_abs] at h1 ⊢; push_cast; linarith
  have h1 := freedman_of_limit (μ := μ) (C := 1) hε hk fun v hv hkv ↦ by
    have hsub : {ω | ε ≤ ∑ i ∈ Finset.range n, (μ[X i | ℱ i] ω - X i ω) ∧
          ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω ≤ k} ≤ᵐ[μ]
        {ω | ∃ m : ℕ, ε ≤ freedmanMart ℱ μ X n m ω ∧
          predictableQuadVariation (freedmanMart ℱ μ X n) ℱ μ m ω ≤ v} := by
      filter_upwards [hpqv] with ω hω ⟨hsum, hK⟩
      exact ⟨n, by simpa [freedmanMart] using hsum, hω.trans (hK.trans hkv)⟩
    have hstep : ∀ j, ∀ᵐ ω ∂μ,
        freedmanMart ℱ μ X n (j + 1) ω - freedmanMart ℱ μ X n j ω ≤ 1 := fun j ↦ by
      filter_upwards [hb j] with ω hω using (le_abs_self _).trans hω
    have hfr := hM.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
      hM0 hL2 zero_le_one hstep hε hv
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
      (hfr.trans_eq (by rw [one_mul]; ring_nf))
  simpa using h1

/-- **Freedman's two-sided inequality (`lem:bernstein`, `main.tex:1838-1850`)**: for an adapted
sequence `X` with `X i` `(ℱ (i + 1))`-measurable and `0 ≤ X i ω ≤ 1`, and for all `0 ≤ ε`, `0 ≤ k`,
`μ.real {ω | ε ≤ |∑ i < n, (X i ω - μ[X i | ℱ i] ω)| ∧ ∑ i < n, μ[X i ^ 2 | ℱ i] ω ≤ k} ≤
  2 * exp (-ε² / (2 k + 2 ε / 3))`. -/
theorem measureReal_freedman_twoSided_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hX_0 : ∀ i ω, 0 ≤ X i ω) (hX_1 : ∀ i ω, X i ω ≤ 1)
    (n : ℕ) {ε k : ℝ} (hε : 0 ≤ ε) (hk : 0 ≤ k) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i | ℱ i] ω)| ∧
        ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω ≤ k} ≤
      2 * Real.exp (-ε ^ 2 / (2 * k + 2 * ε / 3)) := by
  obtain ⟨hM, hb, hpqv⟩ := freedmanMart_props (μ := μ) hX_meas hX_0 hX_1 n
  have hM0 : freedmanMart ℱ μ X n 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [freedmanMart]
  exact freedman_of_limit (μ := μ) (C := 2) hε hk fun v hv hkv ↦ by
    have hsub : {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i | ℱ i] ω)| ∧
          ∑ i ∈ Finset.range n, μ[fun ω' ↦ X i ω' ^ 2 | ℱ i] ω ≤ k} ≤ᵐ[μ]
        {ω | ∃ m : ℕ, ε ≤ |freedmanMart ℱ μ X n m ω| ∧
          predictableQuadVariation (freedmanMart ℱ μ X n) ℱ μ m ω ≤ v} := by
      filter_upwards [hpqv] with ω hω ⟨hsum, hK⟩
      refine ⟨n, ?_, hω.trans (hK.trans hkv)⟩
      have hneg : ∑ i ∈ Finset.range n, (X i ω - μ[X i | ℱ i] ω) = -(freedmanMart ℱ μ X n n ω) := by
        simp only [freedmanMart, min_self, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rwa [hneg, abs_neg] at hsum
    have hfr := hM.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      hM0 zero_le_one hb hε hv
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
      (hfr.trans_eq (by congr 2; ring))

end Freedman

end Papers.arxiv_2402_10810
