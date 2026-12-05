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

public import Papers.arxiv_2402_10810.MartingaleConcentration
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OperatorInterpolation
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Matrix Self-Normalized Martingale Concentration

Matrix self-normalized martingale concentration inequality (`lem:self-normalized`,
`main.tex:1736-1766`), proved for general rectangular `(m d : ℕ)` matrices via a `(1/2)`-covering
net on the unit sphere (`TauCeti.exists_finset_isCover_sphere`) and union bound over the vector
self-normalized martingale bound in `MartingaleConcentration.lean`.

## Main declarations

* `Papers.arxiv_2402_10810.selfNormMatSum`: rectangular `m × d` matrix noise-feature sum.
* `Papers.arxiv_2402_10810.measureReal_exists_selfNormMat_gt_le`,
  `Papers.arxiv_2402_10810.one_sub_le_measureReal_forall_selfNormMat_le`: rectangular `m × d`
  matrix self-normalized martingale concentration (`lem:self-normalized`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Appendix E):
* `lem:self-normalized` (`main.tex:1736-1766`):
  `measureReal_exists_selfNormMat_gt_le`, `one_sub_le_measureReal_forall_selfNormMat_le`.

## Formalization Notes

* `lem:self-normalized` (`main.tex:1737`): printed `σ ∈ ℝ^d` instead of scalar `0 < σ` and `m = d`;
  `measureReal_exists_selfNormMat_gt_le` states scalar `0 < σ` and rectangular `(m d : ℕ)`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real BigOperators
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10810

section MatrixSelfNormalized

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]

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

/-- Rectangular `m × d` matrix noise-feature sum
`∑ i ∈ Finset.range t, vecMulVec (ε i ω).ofLp (X i ω).ofLp`. -/
def selfNormMatSum {Ω : Type*} {m d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℕ) (ω : Ω) : Matrix (Fin m) (Fin d) ℝ :=
  ∑ i ∈ Finset.range t, Matrix.vecMulVec (ε i ω).ofLp (X i ω).ofLp

theorem selfNormMatSum_def {Ω : Type*} {m d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℕ) (ω : Ω) :
    selfNormMatSum X ε t ω =
      ∑ i ∈ Finset.range t, Matrix.vecMulVec (ε i ω).ofLp (X i ω).ofLp := by
  unfold selfNormMatSum; rfl

@[simp] theorem selfNormMatSum_zero {Ω : Type*} {m d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    selfNormMatSum X ε 0 ω = 0 := by
  simp [selfNormMatSum_def]

theorem selfNormMatSum_succ {Ω : Type*} {m d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (ω : Ω) :
    selfNormMatSum X ε (t + 1) ω =
      selfNormMatSum X ε t ω + Matrix.vecMulVec (ε t ω).ofLp (X t ω).ofLp := by
  simp [selfNormMatSum_def, Finset.sum_range_succ]

private lemma transpose_selfNormMatSum_toEuclideanLin {Ω : Type*} {m d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (ω : Ω) (w : EuclideanSpace ℝ (Fin m)) :
    (selfNormMatSum X ε t ω)ᵀ.toEuclideanLin w =
      selfNormVecSum X (fun i ω' ↦ ⟪w, ε i ω'⟫) t ω := by
  ext j
  simp only [selfNormMatSum_def, selfNormVecSum_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma norm_sq_inv_sqrt_toEuclideanLin {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (s : EuclideanSpace ℝ (Fin d)) :
    ‖((CFC.sqrt V)⁻¹).toEuclideanLin s‖ ^ 2 = ⟪s, (V⁻¹).toEuclideanLin s⟫ := by
  obtain ⟨hsym, hsq, _, _⟩ := inv_sqrt_props hV
  rw [← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (CFC.sqrt V)⁻¹ 1 s
  simpa only [Matrix.mul_one, hsym, hsq, toEuclideanLin_one_apply] using hquad

private lemma l2_opNorm_le_two_mul_of_cover {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {N : Finset (EuclideanSpace ℝ (Fin m))}
    (hcov : Metric.IsCover (1 / 2 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) N)
    {B : ℝ} (hB : 0 ≤ B) (hnet : ∀ w ∈ N, ‖Mᵀ.toEuclideanLin w‖ ≤ B) :
    ‖M‖ ≤ 2 * B := by
  have htr : ‖M‖ = ‖Mᵀ‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]
  have hle : ‖Mᵀ‖ ≤ B + (1 / 2 : ℝ) * ‖Mᵀ‖ := by
    rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro x
    by_cases hx : ‖x‖ = 0
    · simp [norm_eq_zero.1 hx]
    · have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      let u : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hxp.ne']
      obtain ⟨w, hwN, hdist⟩ := hcov hu
      have hsub : ‖u - w‖ ≤ (1 / 2 : ℝ) := by
        have hed : edist u w ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hdist
        rw [edist_dist, dist_eq_norm] at hed
        exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 hed |>.trans_eq (by norm_num)
      have htri : ‖Mᵀ.toEuclideanLin u‖ ≤ B + (1 / 2 : ℝ) * ‖Mᵀ‖ := by
        have hsp : Mᵀ.toEuclideanLin u = Mᵀ.toEuclideanLin w + Mᵀ.toEuclideanLin (u - w) := by
          rw [← map_add, add_sub_cancel]
        calc ‖Mᵀ.toEuclideanLin u‖
            ≤ ‖Mᵀ.toEuclideanLin w‖ + ‖Mᵀ.toEuclideanLin (u - w)‖ := by
              rw [hsp]; exact norm_add_le _ _
          _ ≤ B + ‖Mᵀ‖ * ‖u - w‖ := add_le_add (hnet w hwN) (by
              rw [Matrix.l2_opNorm_def]
              exact ContinuousLinearMap.le_opNorm
                (LinearMap.toContinuousLinearMap Mᵀ.toEuclideanLin) _)
          _ ≤ B + (1 / 2 : ℝ) * ‖Mᵀ‖ := by
              nlinarith [norm_nonneg Mᵀ, hsub]
      have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hxp.ne']
      calc ‖(LinearMap.toContinuousLinearMap Mᵀ.toEuclideanLin) x‖
          = ‖x‖ * ‖Mᵀ.toEuclideanLin u‖ := by
            conv_lhs => rw [hxu]
            change ‖Mᵀ.toEuclideanLin (‖x‖ • u)‖ = _
            rw [map_smul, norm_smul, Real.norm_of_nonneg hxp.le]
        _ ≤ (B + (1 / 2 : ℝ) * ‖Mᵀ‖) * ‖x‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right htri hxp.le
  linarith

/-- **Matrix Self-Normalized Martingale Bound (`lem:self-normalized`, `main.tex:1736-1766`)**:
for rectangular `(m d : ℕ)`, adapted features `X : ℕ → Ω → ℝ^d`, `(ℱ (i+1))`-measurable noise
`ε : ℕ → Ω → ℝ^m` whose unit projections `⟪w, ε i⟫` are conditionally `σ`-sub-Gaussian (`0 < σ`),
`V.PosDef`, and `0 < δ`, the event that any `t : ℕ` violates the spectral-norm bound
`‖(∑_{i < t} ε_i X_iᵀ) * (CFC.sqrt V_t)⁻¹‖² ≤ 8 σ² (m log 5 + log (√(det V_t)/√(det V) / δ))`
has probability at most `δ`. -/
theorem measureReal_exists_selfNormMat_gt_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {m d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i))
    {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ ⟪w, ε i ω⟫) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ t : ℕ,
      8 * σ ^ 2 * ((m : ℝ) * Real.log 5 +
          Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) <
        ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2} ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    by_cases hδ1 : δ ≤ 1
    · have hempty : {ω | ∃ t : ℕ,
          8 * σ ^ 2 * (((0 : ℕ) : ℝ) * Real.log 5 +
              Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) <
            ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2} = ∅ := by
        ext ω
        have hM0 : ∀ t, selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹ = 0 :=
          fun t ↦ by ext i; exact Fin.elim0 i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt,
          hM0, norm_zero, sq, mul_zero, Nat.cast_zero, zero_mul, zero_add]
        intro t
        have hV_le : V.det ≤ (selfNormCov V X t ω).det := by
          rw [selfNormCov_def]
          exact hV.posSemidef.det_le_det_add (posSemidef_sum_vecMulVec _ fun i ↦ X i ω)
        have h1 : 1 ≤ (selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 hV.det_pos)]
          exact Real.sqrt_le_sqrt hV_le
        exact mul_nonneg (by positivity)
          (Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith)))
      rw [hempty, measureReal_empty]; exact hδ.le
    · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; linarith)
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hη : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin m)) hη
    have h5 : (N.card : ℝ) ≤ (5 : ℝ) ^ m := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
      rw [hfin] at hN_card
      exact hN_card.trans_eq (by norm_num)
    have hN_ne : (N : Set (EuclideanSpace ℝ (Fin m))).Nonempty :=
      hN_cov.nonempty ⟨EuclideanSpace.single ⟨0, hm_pos⟩ 1, by simp⟩
    have hN_pos : (0 : ℝ) < (N.card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 (Finset.coe_nonempty.1 hN_ne))
    let δ' : ℝ := δ / (N.card : ℝ)
    have hδ' : 0 < δ' := div_pos hδ hN_pos
    let Bad : EuclideanSpace ℝ (Fin m) → Set Ω := fun w ↦
      {ω | ∃ t : ℕ,
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ') <
          ⟪selfNormVecSum X (fun i ω' ↦ ⟪w, ε i ω'⟫) t ω,
            ((selfNormCov V X t ω)⁻¹).toEuclideanLin
              (selfNormVecSum X (fun i ω' ↦ ⟪w, ε i ω'⟫) t ω)⟫}
    have hsub : {ω | ∃ t : ℕ,
        8 * σ ^ 2 * ((m : ℝ) * Real.log 5 +
            Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) <
          ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2} ⊆
        ⋃ w ∈ N, Bad w := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
      rcases hω with ⟨t, ht⟩
      let Vt := selfNormCov V X t ω
      have hVt : Vt.PosDef := posDef_selfNormCov hV X t ω
      let M := selfNormMatSum X ε t ω * (CFC.sqrt Vt)⁻¹
      obtain ⟨hsym_inv_sqrt, _, _, _⟩ := inv_sqrt_props hVt
      let R : ℝ := Real.log ((Vt.det.sqrt * V.det.sqrt⁻¹) / δ')
      have hR_nn : 0 ≤ R := by
        obtain ⟨w₀, hw₀⟩ := Finset.coe_nonempty.1 hN_ne
        have hbad0 := hnot w₀ hw₀
        simp only [Bad, Set.mem_ofPred_eq, not_exists, not_lt] at hbad0
        have hq : 0 ≤ ⟪selfNormVecSum X (fun i ω' ↦ ⟪w₀, ε i ω'⟫) t ω,
            (Vt⁻¹).toEuclideanLin (selfNormVecSum X (fun i ω' ↦ ⟪w₀, ε i ω'⟫) t ω)⟫ := by
          rw [← norm_sq_inv_sqrt_toEuclideanLin hVt]; exact sq_nonneg _
        nlinarith [hbad0 t, hq, mul_pos (zero_lt_two (α := ℝ)) (sq_pos_of_pos hσ)]
      have hnet : ∀ w ∈ N, ‖Mᵀ.toEuclideanLin w‖ ≤ Real.sqrt (2 * σ ^ 2 * R) := fun w hw ↦ by
        have hbad := hnot w hw
        simp only [Bad, Set.mem_ofPred_eq, not_exists, not_lt] at hbad
        have hMtw : Mᵀ.toEuclideanLin w =
            ((CFC.sqrt Vt)⁻¹).toEuclideanLin (selfNormVecSum X (fun i ω' ↦ ⟪w, ε i ω'⟫) t ω) := by
          rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial, hsym_inv_sqrt,
            toEuclideanLin_mul_apply, transpose_selfNormMatSum_toEuclideanLin]
        rw [hMtw]
        refine Real.le_sqrt_of_sq_le ?_
        rw [norm_sq_inv_sqrt_toEuclideanLin hVt]
        exact hbad t
      have hsq : ‖M‖ ^ 2 ≤ 8 * σ ^ 2 * R := by
        have hop := l2_opNorm_le_two_mul_of_cover M hN_cov (Real.sqrt_nonneg _) hnet
        calc ‖M‖ ^ 2 ≤ (2 * Real.sqrt (2 * σ ^ 2 * R)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = 4 * (Real.sqrt (2 * σ ^ 2 * R)) ^ 2 := by ring
          _ = 8 * σ ^ 2 * R := by rw [Real.sq_sqrt (by positivity)]; ring
      have hR_le : R ≤ (m : ℝ) * Real.log 5 + Real.log ((Vt.det.sqrt * V.det.sqrt⁻¹) / δ) := by
        have hdp : 0 < Vt.det.sqrt * V.det.sqrt⁻¹ :=
          mul_pos (Real.sqrt_pos.2 hVt.det_pos) (inv_pos.2 (Real.sqrt_pos.2 hV.det_pos))
        have hdiv : (Vt.det.sqrt * V.det.sqrt⁻¹) / δ' =
            ((Vt.det.sqrt * V.det.sqrt⁻¹) / δ) * (N.card : ℝ) := by
          dsimp only [δ']; field_simp [hδ.ne', hN_pos.ne']
        have hlogc : Real.log (N.card : ℝ) ≤ (m : ℝ) * Real.log 5 :=
          (Real.log_le_log hN_pos h5).trans_eq (Real.log_pow 5 m)
        dsimp only [R]
        rw [hdiv, Real.log_mul (div_pos hdp hδ).ne' hN_pos.ne']
        linarith
      exact not_lt_of_ge (hsq.trans (mul_le_mul_of_nonneg_left hR_le (by positivity))) ht
    calc μ.real {ω | ∃ t : ℕ,
          8 * σ ^ 2 * ((m : ℝ) * Real.log 5 +
              Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) <
            ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2}
        ≤ μ.real (⋃ w ∈ N, Bad w) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ w ∈ N, μ.real (Bad w) := measureReal_biUnion_finset_le N Bad
      _ ≤ ∑ _w ∈ N, δ' := Finset.sum_le_sum fun w hw ↦
          measureReal_exists_selfNormVec_gt_le hV hX
            (fun i ↦ (innerSL ℝ w).measurable.comp (hε_meas i)) hσ
            (fun i ↦ hsubG i w (hN_sub hw)) hδ'
      _ = δ := by simp [δ', mul_div_cancel₀ _ hN_pos.ne']

/-- High-probability (`≥ 1 - δ`) form of `measureReal_exists_selfNormMat_gt_le` returning a
measurable event `E` with `1 - δ ≤ μ.real E` on which the operator-norm bound holds for all `t`. -/
theorem one_sub_le_measureReal_forall_selfNormMat_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {m d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i))
    {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ ⟪w, ε i ω⟫) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      E ⊆ {ω | ∀ t : ℕ,
        ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2 ≤
          8 * σ ^ 2 * ((m : ℝ) * Real.log 5 +
            Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ))} := by
  let S : Set Ω := {ω | ∃ t : ℕ,
    8 * σ ^ 2 * ((m : ℝ) * Real.log 5 +
        Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) <
      ‖selfNormMatSum X ε t ω * (CFC.sqrt (selfNormCov V X t ω))⁻¹‖ ^ 2}
  have hS_le : μ.real (toMeasurable μ S) ≤ δ := by
    rw [measureReal_def, measure_toMeasurable S, ← measureReal_def]
    exact measureReal_exists_selfNormMat_gt_le hV hX hε_meas hσ hsubG hδ
  refine ⟨(toMeasurable μ S)ᶜ, (measurableSet_toMeasurable μ S).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable μ S)]; linarith
  · intro ω hω
    have hnot : ω ∉ S := fun h ↦ hω (subset_toMeasurable μ S h)
    simpa only [S, Set.mem_ofPred_eq, not_exists, not_lt] using hnot

end MatrixSelfNormalized

end Papers.arxiv_2402_10810
