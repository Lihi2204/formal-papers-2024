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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Martingale.Concentration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Vector Self-Normalized Martingale Concentration

Vector self-normalized martingale concentration inequality (`lem:self-normal-vector`,
`main.tex:1726-1731`, Abbasi-Yadkori et al. 2011 Theorem 1), proved from first principles via
Gaussian Laplace-method mixing over `multivariateGaussian 0 V⁻¹`, conditional sub-Gaussian
disintegration (`compProd_trim_condExpKernel`), and Ville's maximal supermartingale inequality.

## Main declarations

* `Papers.arxiv_2402_10810.selfNormCov`, `Papers.arxiv_2402_10810.selfNormVecSum`,
  `Papers.arxiv_2402_10810.selfNormMix`: self-normalized covariance, vector martingale sum, and
  Laplace-mixed supermartingale.
* `Papers.arxiv_2402_10810.supermartingale_selfNormMix`: supermartingale property of the
  Laplace-mixed self-normalized process.
* `Papers.arxiv_2402_10810.measureReal_exists_selfNormVec_gt_le`,
  `Papers.arxiv_2402_10810.one_sub_le_measureReal_forall_selfNormVec_le`: vector self-normalized
  martingale concentration (`lem:self-normal-vector`).

## Source correspondence

Read against `main.tex` (`arXiv:2402.10810v1`, Appendix E):
* `lem:self-normal-vector` (`main.tex:1726-1731`):
  `measureReal_exists_selfNormVec_gt_le`, `one_sub_le_measureReal_forall_selfNormVec_le`.

## Formalization Notes

None for the declarations in this file (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real BigOperators TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2402_10810

section VectorSelfNormalized

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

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

private lemma measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] (fun ω ↦ (M ω).det) := by
  have heq : (fun ω ↦ (M ω).det) =
      fun ω ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M ω (σ i) i :=
    funext fun ω ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hM (σ i) i)

/-- Cumulative regularized feature Gram matrix
`V_t(ω) = V + ∑ i ∈ Finset.range t, vecMulVec (X i ω).ofLp (X i ω).ofLp`. -/
def selfNormCov {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  V + ∑ i ∈ Finset.range t, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp

theorem selfNormCov_def {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    selfNormCov V X t ω =
      V + ∑ i ∈ Finset.range t, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp := by
  unfold selfNormCov; rfl

@[simp] theorem selfNormCov_zero {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    selfNormCov V X 0 ω = V := by
  simp [selfNormCov_def]

theorem selfNormCov_succ {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    selfNormCov V X (t + 1) ω =
      selfNormCov V X t ω + Matrix.vecMulVec (X t ω).ofLp (X t ω).ofLp := by
  simp [selfNormCov_def, Finset.sum_range_succ, add_assoc]

theorem posDef_selfNormCov {Ω : Type*} {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    (selfNormCov V X t ω).PosDef := by
  rw [selfNormCov_def]
  exact hV.add_posSemidef (posSemidef_sum_vecMulVec _ fun i ↦ X i ω)

/-- Vector noise-feature martingale sum `S_t(ω) = ∑ i ∈ Finset.range t, ε_i(ω) • X_i(ω)`. -/
def selfNormVecSum {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.range t, ε i ω • X i ω

theorem selfNormVecSum_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormVecSum X ε t ω = ∑ i ∈ Finset.range t, ε i ω • X i ω := by
  unfold selfNormVecSum; rfl

@[simp] theorem selfNormVecSum_zero {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormVecSum X ε 0 ω = 0 := by
  simp [selfNormVecSum_def]

theorem selfNormVecSum_succ {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormVecSum X ε (t + 1) ω = selfNormVecSum X ε t ω + ε t ω • X t ω := by
  simp [selfNormVecSum_def, Finset.sum_range_succ]

/-- Closed-form Laplace-mixed self-normalized supermartingale
`M̄_t(ω) = √(det V / det V_t(ω)) * exp((2σ²)⁻¹ ⟪S_t(ω), V_t(ω)⁻¹ S_t(ω)⟫)`. -/
def selfNormMix {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → ℝ) (σ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (V.det / (selfNormCov V X t ω).det).sqrt *
    Real.exp ((2 * σ ^ 2)⁻¹ *
      ⟪selfNormVecSum X ε t ω, ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫)

theorem selfNormMix_def {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → ℝ) (σ : ℝ) (t : ℕ) (ω : Ω) :
    selfNormMix V X ε σ t ω =
      (V.det / (selfNormCov V X t ω).det).sqrt *
        Real.exp ((2 * σ ^ 2)⁻¹ *
          ⟪selfNormVecSum X ε t ω,
            ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫) := by
  unfold selfNormMix; rfl

theorem selfNormMix_zero {Ω : Type*} {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) :
    selfNormMix V X ε σ 0 ω = 1 := by
  simp [selfNormMix_def, div_self hV.det_pos.ne']

theorem selfNormMix_nonneg {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → ℝ) (σ : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ selfNormMix V X ε σ t ω :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

private def tiltExp {Ω : Type*} {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → Ω → ℝ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (⟪u, selfNormVecSum X ε t ω⟫ / σ - 2⁻¹ * ∑ i ∈ Finset.range t, ⟪u, X i ω⟫ ^ 2)

private lemma measurable_selfNorm_data {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : StronglyAdapted ℱ X) {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i))
    (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ (selfNormCov V X t ω).det) ∧
      Measurable[ℱ t] (selfNormVecSum X ε t) ∧
      Measurable[ℱ t] (fun ω ↦
        ⟪selfNormVecSum X ε t ω,
          ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫) := by
  have hm_cov : ∀ i j, Measurable[ℱ t] (fun ω ↦ selfNormCov V X t ω i j) := fun i j ↦ by
    simp only [selfNormCov_def, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine measurable_const.add (Finset.measurable_sum _ fun k hk ↦ ?_)
    have hXk : Measurable[ℱ t] (X k) :=
      (hX k).measurable.mono (ℱ.mono (Finset.mem_range.1 hk).le) le_rfl
    exact ((EuclideanSpace.proj i).measurable.comp hXk).mul
      ((EuclideanSpace.proj j).measurable.comp hXk)
  have hm_det : Measurable[ℱ t] (fun ω ↦ (selfNormCov V X t ω).det) :=
    measurable_det_of_entries hm_cov
  have hm_S : Measurable[ℱ t] (selfNormVecSum X ε t) := by
    unfold selfNormVecSum
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hkt := Finset.mem_range.1 hk
    exact ((hε_meas k).mono (ℱ.mono (Nat.succ_le_of_lt hkt)) le_rfl).smul
      ((hX k).measurable.mono (ℱ.mono hkt.le) le_rfl)
  have hm_quad : Measurable[ℱ t] (fun ω ↦
      ⟪selfNormVecSum X ε t ω,
        ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫) := by
    have hq : (fun ω ↦ ⟪selfNormVecSum X ε t ω,
        ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, selfNormVecSum X ε t ω i *
          (((selfNormCov V X t ω).det)⁻¹ * (selfNormCov V X t ω).adjugate i j) *
            selfNormVecSum X ε t ω j := funext fun ω ↦ by
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv',
        Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [hq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hm_adj : Measurable[ℱ t] (fun ω ↦ (selfNormCov V X t ω).adjugate i j) := by
      have hadj : (fun ω ↦ (selfNormCov V X t ω).adjugate i j) =
          fun ω ↦ ((selfNormCov V X t ω).updateRow j (Pi.single i 1)).det := funext fun ω ↦ by
        rw [Matrix.adjugate_apply]
      rw [hadj]
      refine measurable_det_of_entries fun r c ↦ ?_
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]
      · simpa [Matrix.updateRow_ne hr] using hm_cov r c
    exact (((EuclideanSpace.proj i).measurable.comp hm_S).mul (hm_det.inv.mul hm_adj)).mul
      ((EuclideanSpace.proj j).measurable.comp hm_S)
  exact ⟨hm_det, hm_S, hm_quad⟩

private lemma inner_sum_vecMulVec {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (V + ∑ i ∈ Finset.range t, Matrix.vecMulVec (X i).ofLp (X i).ofLp).toEuclideanLin u⟫ =
      ⟪u, V.toEuclideanLin u⟫ + ∑ i ∈ Finset.range t, ⟪u, X i⟫ ^ 2 := by
  rw [map_add, LinearMap.add_apply, inner_add_right]
  congr 1
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, LinearMap.add_apply,
      inner_add_right, ih]
    congr 1
    rw [inner_toEuclideanLin_eq_dot]
    have hmul : (Matrix.vecMulVec (X k).ofLp (X k).ofLp) *ᵥ u.ofLp =
        ((X k).ofLp ⬝ᵥ u.ofLp) • (X k).ofLp := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdot : (X k).ofLp ⬝ᵥ u.ofLp = ⟪u, X k⟫ := by simp [dotProduct, PiLp.inner_apply]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm u.ofLp, hdot, sq]

private lemma lintegral_tiltExp_eq_selfNormMix {Ω : Type*} {d : ℕ}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (t : ℕ) (ω : Ω) :
    ∫⁻ u, ENNReal.ofReal (tiltExp X ε σ u t ω) ∂multivariateGaussian 0 V⁻¹ =
      ENNReal.ofReal (selfNormMix V X ε σ t ω) := by
  let Vt := selfNormCov V X t ω
  have hVt : Vt.PosDef := posDef_selfNormCov hV X t ω
  let S := selfNormVecSum X ε t ω
  let m : EuclideanSpace ℝ (Fin d) := (Vt⁻¹).toEuclideanLin (σ⁻¹ • S)
  have hVii : (V⁻¹)⁻¹ = V := Matrix.nonsing_inv_nonsing_inv V (isUnit_iff_ne_zero.2 hV.det_pos.ne')
  have hVtii : (Vt⁻¹)⁻¹ = Vt :=
    Matrix.nonsing_inv_nonsing_inv Vt (isUnit_iff_ne_zero.2 hVt.det_pos.ne')
  have hVtm : Vt.toEuclideanLin m = σ⁻¹ • S := by
    have hmul := Matrix.mul_nonsing_inv Vt (isUnit_iff_ne_zero.2 hVt.det_pos.ne')
    rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
  have hdet_rpow : ∀ {A : Matrix (Fin d) (Fin d) ℝ}, A.PosDef →
      (A⁻¹).det ^ (-(1 : ℝ) / 2) = A.det.sqrt := fun {A} hA ↦ by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hA.det_pos.le,
      ← Real.rpow_neg hA.det_pos.le, show -(-(1 : ℝ) / 2) = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hpt : ∀ u, multivariateGaussianPDFReal 0 V⁻¹ u * tiltExp X ε σ u t ω =
      selfNormMix V X ε σ t ω * multivariateGaussianPDFReal m Vt⁻¹ u := fun u ↦ by
    have hsum : ∑ i ∈ Finset.range t, ⟪u, X i ω⟫ ^ 2 =
        ⟪u, Vt.toEuclideanLin u⟫ - ⟪u, V.toEuclideanLin u⟫ := by
      have h := inner_sum_vecMulVec V (fun i ↦ X i ω) t u
      change ⟪u, Vt.toEuclideanLin u⟫ = _ at h; linarith
    have hexpand : ⟪u - m, Vt.toEuclideanLin (u - m)⟫ =
        ⟪u, Vt.toEuclideanLin u⟫ - 2 * (⟪u, S⟫ / σ) + σ⁻¹ ^ 2 * ⟪S, (Vt⁻¹).toEuclideanLin S⟫ := by
      have hsymVt : Vt.toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.2 hVt.isHermitian
      have hcross : ⟪m, Vt.toEuclideanLin u⟫ = ⟪u, Vt.toEuclideanLin m⟫ :=
        (real_inner_comm _ _).trans (hsymVt u m)
      have hmS : ⟪m, σ⁻¹ • S⟫ = σ⁻¹ ^ 2 * ⟪S, (Vt⁻¹).toEuclideanLin S⟫ := by
        dsimp only [m]
        rw [real_inner_smul_right, map_smul, real_inner_smul_left,
          real_inner_comm ((Vt⁻¹).toEuclideanLin S) S]; ring
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross, hVtm, hmS,
        real_inner_smul_right, div_eq_inv_mul]; ring
    have hsqrt_div : (V.det / Vt.det).sqrt * Vt.det.sqrt = V.det.sqrt := by
      rw [Real.sqrt_div hV.det_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hVt.det_pos).ne']
    simp only [multivariateGaussianPDFReal_def, tiltExp, selfNormMix_def, sub_zero, hVii, hVtii]
    change (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (V⁻¹).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪u, V.toEuclideanLin u⟫ / 2) *
        Real.exp (⟪u, S⟫ / σ - 2⁻¹ * ∑ i ∈ Finset.range t, ⟪u, X i ω⟫ ^ 2) =
      (V.det / Vt.det).sqrt * Real.exp ((2 * σ ^ 2)⁻¹ * ⟪S, (Vt⁻¹).toEuclideanLin S⟫) *
        ((2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * (Vt⁻¹).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪u - m, Vt.toEuclideanLin (u - m)⟫ / 2))
    rw [hdet_rpow hV, hdet_rpow hVt, mul_assoc ((2 * π) ^ _ * V.det.sqrt), ← Real.exp_add]
    have hexp_eq : -⟪u, V.toEuclideanLin u⟫ / 2 +
        (⟪u, S⟫ / σ - 2⁻¹ * ∑ i ∈ Finset.range t, ⟪u, X i ω⟫ ^ 2) =
        (2 * σ ^ 2)⁻¹ * ⟪S, (Vt⁻¹).toEuclideanLin S⟫ +
          (-⟪u - m, Vt.toEuclideanLin (u - m)⟫ / 2) := by
      rw [hsum, hexpand]; field_simp [hσ.ne']; ring
    rw [hexp_eq, Real.exp_add, ← hsqrt_div]; ring
  have hm_tilt : Measurable (fun u ↦ ENNReal.ofReal (tiltExp X ε σ u t ω)) := by
    have h1 : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, S⟫ / σ) :=
      (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)).div_const σ
    have h2 : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        2⁻¹ * ∑ i ∈ Finset.range t, ⟪u, X i ω⟫ ^ 2) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)).pow_const 2)
    exact ((h1.sub h2).exp).ennreal_ofReal
  rw [multivariateGaussian_eq_withDensity hV.inv 0,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_multivariateGaussianPDF 0 V⁻¹)
      hm_tilt]
  have hcongr : (fun u ↦ (multivariateGaussianPDF 0 V⁻¹ *
      fun u ↦ ENNReal.ofReal (tiltExp X ε σ u t ω)) u) =
      fun u ↦ ENNReal.ofReal (selfNormMix V X ε σ t ω) * multivariateGaussianPDF m Vt⁻¹ u :=
    funext fun u ↦ by
      rw [Pi.mul_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 V⁻¹ u), hpt u,
        ENNReal.ofReal_mul (selfNormMix_nonneg V X ε σ t ω)]
  have huniv : ∫⁻ u, multivariateGaussianPDF m Vt⁻¹ u ∂volume = 1 := by
    have h1 : (volume.withDensity (multivariateGaussianPDF m Vt⁻¹)) Set.univ = 1 := by
      rw [← multivariateGaussian_eq_withDensity hVt.inv m, measure_univ]
    simpa [withDensity_apply _ MeasurableSet.univ] using h1
  rw [hcongr, lintegral_const_mul _ (measurable_multivariateGaussianPDF m Vt⁻¹), huniv, mul_one]

private lemma setLIntegral_tiltExp_succ_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i)) {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ t] s) :
    ∫⁻ ω in s, ENNReal.ofReal (tiltExp X ε σ u (t + 1) ω) ∂μ ≤
      ∫⁻ ω in s, ENNReal.ofReal (tiltExp X ε σ u t ω) ∂μ := by
  have hm_inner : ∀ {f : Ω → EuclideanSpace ℝ (Fin d)}, Measurable[ℱ t] f →
      Measurable[ℱ t] (fun ω ↦ ⟪u, f ω⟫) := fun hf ↦
    (innerSL ℝ u).measurable.comp hf
  have h_adp_S : Measurable[ℱ t] (selfNormVecSum X ε t) := by
    unfold selfNormVecSum
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    have hit := Finset.mem_range.1 hi
    exact ((hε_meas i).mono (ℱ.mono (Nat.succ_le_of_lt hit)) le_rfl).smul
      ((hX i).measurable.mono (ℱ.mono hit.le) le_rfl)
  have h_adp_tilt : Measurable[ℱ t] (fun ω ↦ tiltExp X ε σ u t ω) := by
    refine (((hm_inner h_adp_S).div_const σ).sub ?_).exp
    refine measurable_const.mul (Finset.measurable_sum _ fun i hi ↦ ?_)
    have hXi : Measurable[ℱ t] (X i) :=
      (hX i).measurable.mono (ℱ.mono (Finset.mem_range.1 hi).le) le_rfl
    exact (hm_inner hXi).pow_const 2
  let A : Ω → ℝ≥0∞ := s.indicator (fun ω ↦
    ENNReal.ofReal (tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2)))
  have hA_meas : Measurable[ℱ t] A := by
    have hmul : Measurable[ℱ t] (fun ω ↦
        tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2)) :=
      h_adp_tilt.mul (measurable_const.mul ((hm_inner (hX t).measurable).pow_const 2)).exp
    exact hmul.ennreal_ofReal.indicator hs
  let F : Ω × Ω → ℝ≥0∞ := fun p ↦
    A p.1 * ENNReal.ofReal (Real.exp ((⟪u, X t p.1⟫ / σ) * ε t p.2))
  have hF_meas : @Measurable (Ω × Ω) ℝ≥0∞ ((ℱ t).prod m0) _ F := by
    have hfst : Measurable[(ℱ t).prod m0, ℱ t] Prod.fst := measurable_fst
    have hsnd : Measurable[(ℱ t).prod m0, m0] Prod.snd := measurable_snd
    exact (hA_meas.comp hfst).mul
      ((((((hm_inner (hX t).measurable).div_const σ).comp hfst).mul
        (((hε_meas t).mono (ℱ.le (t + 1)) le_rfl).comp hsnd)).exp).ennreal_ofReal)
  have hdiag : Measurable[m0, (ℱ t).prod m0] (Function.diag : Ω → Ω × Ω) :=
    (measurable_id'' (ℱ.le t)).prodMk measurable_id
  have h_eq : ∫⁻ ω in s, ENNReal.ofReal (tiltExp X ε σ u (t + 1) ω) ∂μ =
      ∫⁻ p, F p ∂((μ.trim (ℱ.le t)) ⊗ₘ condExpKernel μ (ℱ t)) := by
    rw [compProd_trim_condExpKernel (ℱ.le t),
      @lintegral_map Ω (Ω × Ω) m0 ((ℱ t).prod m0) μ F Function.diag hF_meas hdiag,
      ← lintegral_indicator (ℱ.le t s hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · simp only [F, A, Function.diag, Set.indicator_of_mem hω]
      have hnn : 0 ≤ tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      simp only [tiltExp, selfNormVecSum_succ, inner_add_right, real_inner_smul_right,
        Finset.sum_range_succ]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [hσ.ne']; ring
    · simp [F, A, Function.diag, Set.indicator_of_notMem hω]
  rw [h_eq, Measure.lintegral_compProd hF_meas]
  have hbound : ∀ᵐ ω ∂μ.trim (ℱ.le t),
      ∫⁻ y, F (ω, y) ∂condExpKernel μ (ℱ t) ω ≤
        s.indicator (fun ω' ↦ ENNReal.ofReal (tiltExp X ε σ u t ω')) ω := by
    filter_upwards [Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul (hsubG t),
      (hsubG t).mgf_le] with ω hint hmgf
    by_cases hω : ω ∈ s
    · simp only [F, A, Set.indicator_of_mem hω]
      have hm_y : Measurable (fun y ↦ ENNReal.ofReal (Real.exp ((⟪u, X t ω⟫ / σ) * ε t y))) :=
        ((measurable_const.mul ((hε_meas t).mono (ℱ.le (t + 1)) le_rfl)).exp).ennreal_ofReal
      rw [lintegral_const_mul _ hm_y, ← ofReal_integral_eq_lintegral_ofReal (hint _)
        (ae_of_all _ fun y ↦ (Real.exp_pos _).le)]
      have hle_mgf : mgf (ε t) (condExpKernel μ (ℱ t) ω) (⟪u, X t ω⟫ / σ) ≤
          Real.exp (2⁻¹ * ⟪u, X t ω⟫ ^ 2) :=
        (hmgf (⟪u, X t ω⟫ / σ)).trans_eq (congrArg Real.exp (by
          change σ ^ 2 * (⟪u, X t ω⟫ / σ) ^ 2 / 2 = _; field_simp [hσ.ne']))
      change ENNReal.ofReal _ * ENNReal.ofReal (mgf (ε t) (condExpKernel μ (ℱ t) ω) _) ≤ _
      have hnn : 0 ≤ tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2) :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc ENNReal.ofReal (tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2)) *
            ENNReal.ofReal (mgf (ε t) (condExpKernel μ (ℱ t) ω) (⟪u, X t ω⟫ / σ))
          ≤ ENNReal.ofReal (tiltExp X ε σ u t ω * Real.exp (-2⁻¹ * ⟪u, X t ω⟫ ^ 2)) *
              ENNReal.ofReal (Real.exp (2⁻¹ * ⟪u, X t ω⟫ ^ 2)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hle_mgf) _
        _ = ENNReal.ofReal (tiltExp X ε σ u t ω) := by
            rw [← ENNReal.ofReal_mul hnn, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
              Real.exp_zero, mul_one]
    · simp [F, A, Set.indicator_of_notMem hω]
  calc ∫⁻ ω, ∫⁻ y, F (ω, y) ∂condExpKernel μ (ℱ t) ω ∂μ.trim (ℱ.le t)
      ≤ ∫⁻ ω, s.indicator (fun ω' ↦ ENNReal.ofReal (tiltExp X ε σ u t ω')) ω ∂μ.trim (ℱ.le t) :=
        lintegral_mono_ae hbound
    _ = ∫⁻ ω, s.indicator (fun ω' ↦ ENNReal.ofReal (tiltExp X ε σ u t ω')) ω ∂μ :=
        lintegral_trim (ℱ.le t) (h_adp_tilt.ennreal_ofReal.indicator hs)
    _ = ∫⁻ ω in s, ENNReal.ofReal (tiltExp X ε σ u t ω) ∂μ :=
        lintegral_indicator (ℱ.le t s hs) _

/-- The Laplace-mixed self-normalized process `selfNormMix V X ε σ` is a nonnegative
supermartingale with unit initial expectation. -/
theorem supermartingale_selfNormMix {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {d : ℕ}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i)) {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ μ) :
    Supermartingale (selfNormMix V X ε σ) ℱ μ := by
  have hadp : StronglyAdapted ℱ (selfNormMix V X ε σ) := fun t ↦ by
    obtain ⟨hm_det, _, hm_quad⟩ := measurable_selfNorm_data V hX hε_meas t
    exact (((measurable_const.div hm_det).sqrt).mul
      ((measurable_const.mul hm_quad).exp)).stronglyMeasurable
  have hset_le : ∀ t : ℕ, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      ∫⁻ ω in s, ENNReal.ofReal (selfNormMix V X ε σ (t + 1) ω) ∂μ ≤
        ∫⁻ ω in s, ENNReal.ofReal (selfNormMix V X ε σ t ω) ∂μ := fun t s hs ↦ by
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) V⁻¹
    have hswap : ∀ k : ℕ,
        ∫⁻ ω in s, ENNReal.ofReal (selfNormMix V X ε σ k ω) ∂μ =
          ∫⁻ u, ∫⁻ ω in s, ENNReal.ofReal (tiltExp X ε σ u k ω) ∂μ ∂P := fun k ↦ by
      obtain ⟨_, hm_S, _⟩ := measurable_selfNorm_data V hX hε_meas k
      have hm_joint : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (tiltExp X ε σ p.2 k p.1)) := by
        have h1 : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
            ⟪p.2, selfNormVecSum X ε k p.1⟫ / σ) :=
          (continuous_inner.measurable.comp
            (measurable_snd.prodMk ((hm_S.mono (ℱ.le k) le_rfl).comp measurable_fst))).div_const σ
        have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
            2⁻¹ * ∑ i ∈ Finset.range k, ⟪p.2, X i p.1⟫ ^ 2) :=
          measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (continuous_inner.measurable.comp (measurable_snd.prodMk
              (((hX i).measurable.mono (ℱ.le i) le_rfl).comp measurable_fst))).pow_const 2)
        exact ((h1.sub h2).exp).ennreal_ofReal
      rw [lintegral_congr fun ω ↦ (lintegral_tiltExp_eq_selfNormMix hV X ε hσ k ω).symm,
        lintegral_lintegral_swap hm_joint.aemeasurable]
    rw [hswap (t + 1), hswap t]
    exact lintegral_mono fun u ↦ setLIntegral_tiltExp_succ_le hX hε_meas hσ hsubG u t hs
  have hint : ∀ t : ℕ, Integrable (selfNormMix V X ε σ t) μ := fun t ↦ by
    have hfin : ∫⁻ ω, ENNReal.ofReal (selfNormMix V X ε σ t ω) ∂μ < ⊤ := by
      induction t with
      | zero => simp [selfNormMix_zero hV]
      | succ k ih =>
        have hle := hset_le k Set.univ MeasurableSet.univ
        simp only [Measure.restrict_univ] at hle
        exact lt_of_le_of_lt hle ih
    refine ⟨((hadp t).mono (ℱ.le t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa [Real.eNorm_eq_ofReal (selfNormMix_nonneg V X ε σ t _)] using hfin
  refine supermartingale_of_setIntegral_succ_le hadp hint fun t s hs ↦ ?_
  have hle := hset_le t s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hint (t + 1)).integrableOn
      (ae_of_all _ (selfNormMix_nonneg V X ε σ (t + 1))),
    ← ofReal_integral_eq_lintegral_ofReal (hint t).integrableOn
      (ae_of_all _ (selfNormMix_nonneg V X ε σ t))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg (ℱ.le t s hs) fun ω _ ↦ selfNormMix_nonneg V X ε σ t ω)).1 hle

/-- **Vector Self-Normalized Martingale Bound (`lem:self-normal-vector`, `main.tex:1726-1731`)**:
for an adapted feature sequence `X`, `(ℱ (i+1))`-measurable conditionally `σ`-sub-Gaussian noise `ε`
(`0 < σ`), `V.PosDef`, and `0 < δ`, the probability that any `t : ℕ` violates
`⟪S_t, V_t⁻¹ S_t⟫ ≤ 2 σ² log (√(det V_t) (√(det V))⁻¹ / δ)` is at most `δ`. -/
theorem measureReal_exists_selfNormVec_gt_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i)) {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ t : ℕ,
      2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ) <
        ⟪selfNormVecSum X ε t ω,
          ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫} ≤ δ := by
  have hM := supermartingale_selfNormMix hV hX hε_meas hσ hsubG
  have hinit : ∫ ω, selfNormMix V X ε σ 0 ω ∂μ ≤ 1 := by simp [selfNormMix_zero hV, probReal_univ]
  have hsub : {ω | ∃ t : ℕ,
      2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ) <
        ⟪selfNormVecSum X ε t ω,
          ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫} ⊆
      {ω | ∃ t : ℕ, δ⁻¹ ≤ selfNormMix V X ε σ t ω} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hVp : 0 < V.det.sqrt := Real.sqrt_pos.2 hV.det_pos
    have hVtp : 0 < (selfNormCov V X t ω).det.sqrt :=
      Real.sqrt_pos.2 (posDef_selfNormCov hV X t ω).det_pos
    have hexp : ((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ ≤
        Real.exp ((2 * σ ^ 2)⁻¹ *
          ⟪selfNormVecSum X ε t ω,
            ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫) := by
      have hpos : 0 < ((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ := by positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (((lt_div_iff₀' (by positivity : 0 < 2 * σ ^ 2)).2 ht).le.trans_eq
        (div_eq_inv_mul _ _))
    rw [selfNormMix_def, Real.sqrt_div hV.det_pos.le]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hexp (div_nonneg hVp.le hVtp.le))
    field_simp [hVp.ne', hVtp.ne', hδ.ne']
  calc μ.real {ω | ∃ t : ℕ,
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ) <
          ⟪selfNormVecSum X ε t ω,
            ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫}
      ≤ μ.real {ω | ∃ t : ℕ, δ⁻¹ ≤ selfNormMix V X ε σ t ω} := measureReal_mono hsub
    _ ≤ 1 / δ⁻¹ := hM.measureReal_exists_ge_le_inv
        (fun t ↦ ae_of_all _ (selfNormMix_nonneg V X ε σ t)) hinit (inv_pos.2 hδ)
    _ = δ := by rw [one_div, inv_inv]

/-- High-probability (`≥ 1 - δ`) form of `measureReal_exists_selfNormVec_gt_le`. -/
theorem one_sub_le_measureReal_forall_selfNormVec_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted ℱ X)
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable[ℱ (i + 1)] (ε i)) {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ,
      ⟪selfNormVecSum X ε t ω,
        ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫ ≤
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)} := by
  let Bad : Set Ω := {ω | ∃ t : ℕ,
    2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ) <
      ⟪selfNormVecSum X ε t ω,
        ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫}
  have hBad_meas : MeasurableSet Bad := by
    have h_eq : Bad = ⋃ t : ℕ, {ω |
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ) <
          ⟪selfNormVecSum X ε t ω,
            ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫} := by
      ext ω; simp [Bad]
    rw [h_eq]
    refine MeasurableSet.iUnion fun t ↦ ?_
    obtain ⟨hm_det, _, hm_quad⟩ := measurable_selfNorm_data V hX hε_meas t
    have hm_lhs : Measurable (fun ω ↦
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)) :=
      measurable_const.mul
        ((((hm_det.mono (ℱ.le t) le_rfl).sqrt.mul measurable_const).div_const δ).log)
    exact measurableSet_lt hm_lhs (hm_quad.mono (ℱ.le t) le_rfl)
  have hcompl : Badᶜ = {ω | ∀ t : ℕ,
      ⟪selfNormVecSum X ε t ω,
        ((selfNormCov V X t ω)⁻¹).toEuclideanLin (selfNormVecSum X ε t ω)⟫ ≤
        2 * σ ^ 2 * Real.log (((selfNormCov V X t ω).det.sqrt * V.det.sqrt⁻¹) / δ)} := by
    ext ω; simp [Bad]
  rw [← hcompl, probReal_compl_eq_one_sub hBad_meas]
  linarith [measureReal_exists_selfNormVec_gt_le hV hX hε_meas hσ hsubG hδ]

end VectorSelfNormalized

end Papers.arxiv_2402_10810
