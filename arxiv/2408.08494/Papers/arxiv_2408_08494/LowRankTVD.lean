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

public import Papers.arxiv_2408_08494.GaussianMixtureTVD

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Lemma 3.2 (`lem:lb_tvd`): Total Variation Bound for Spiked Gaussian Sketches (`arXiv:2408.08494`)

This module proves Lemma 3.2 (`lem:lb_tvd`, repaired with independent `v ~ Unif(S^{k-1})`) of
Li–Lin–Woodruff (`arXiv:2408.08494`): any deterministic linear sketch of dimension
`s ≤ c₁ k^2 / ε^2` cannot distinguish `G + 10 √ε · H (I_k - v vᵀ)` from `G + 10 √ε · H` with
total variation distance greater than `1 / 8`.

## Main results

* `Papers.arxiv_2408_08494.lem_lb_tvd_explicit`: explicit-constant form (`c₁ = 1 / 450000000`).
* `Papers.arxiv_2408_08494.lem_lb_tvd`: Lemma 3.2 (`lem:lb_tvd`).
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder

private theorem lintegral_finset_sum_tvd {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_add_left (hf i (Finset.mem_cons_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

private theorem measurable_matEntry_tvd {N k : ℕ} (i : Fin N) (j : Fin k) :
    Measurable fun M : Matrix (Fin N) (Fin k) ℝ ↦ M i j := by
  have heq : (fun M : Matrix (Fin N) (Fin k) ℝ ↦ M i j) =
      (fun v : EuclideanSpace ℝ (Fin k × Fin N) ↦ v (j, i)) ∘
        (TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2) := by
    ext M; simp [TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ : Fin k × Fin N ↦ ℝ) (j, i)).measurable.comp
    (TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2).measurable

private theorem measurable_toLp_vec {N k : ℕ} :
    Measurable fun M : Matrix (Fin N) (Fin k) ℝ ↦ WithLp.toLp 2 M.vec := by
  have heq : (fun M : Matrix (Fin N) (Fin k) ℝ ↦ WithLp.toLp 2 M.vec) =
      ⇑(TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2) := by
    ext M p; simp [TauCeti.matrixVecMeasurableEquiv_apply]
  rw [heq]
  exact (TauCeti.matrixVecMeasurableEquiv (m := Fin N) (n := Fin k) (α := ℝ) 2).measurable

/-- Inner sphere-integral bound for the χ² computation in Lemma 3.2: for any fixed unit vector `v'`
with `tr(S_mat v') ≤ r / ((1/50) * k)`, integrating `(det(1 - θ^2 S_mat v S_mat v'))^{-1/2}` over
`v ~ Unif(S^{k-1})` is at most `50 / 49`. -/
private theorem lem_lb_tvd_chi_inner_bound {N k r : ℕ} (hk : 2 ≤ k) {ε θ : ℝ}
    (hε0 : 0 < ε) (hθ0 : 0 ≤ θ) (_hθ_lt : θ < 1) (hθ_le_100 : θ ≤ 100 * ε)
    (h1mθ2 : 1 / 18 ≤ 1 - θ ^ 2)
    (L : Matrix (Fin r) (Fin k × Fin N) ℝ) (hL : L * Lᵀ = 1)
    (hr : (450000000 : ℝ) * ε ^ 2 * (r : ℝ) ≤ (k : ℝ) ^ 2)
    (v' : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hv' : (L * (outerProd v'.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).trace ≤
      (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ))) :
    let S_mat : EuclideanSpace ℝ (Fin k) → Matrix (Fin r) (Fin r) ℝ :=
      fun v ↦ L * (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))
    ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ENNReal.ofReal ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ ≤
      ENNReal.ofReal (50 / 49 : ℝ) := by
  intro S_mat σ
  have : NeZero k := ⟨by omega⟩
  have hS_psd : ∀ v : EuclideanSpace ℝ (Fin k), (S_mat v).PosSemidef := fun v ↦ by
    simpa [S_mat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((outerProd_posSemidef v).kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same L
  have hS_le1 : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → (1 - S_mat v).PosSemidef := by
    intro v hv
    have heq : 1 - S_mat v = L * ((1 - outerProd v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ := by
      have hk1 : (1 - outerProd v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) =
          1 - (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
        ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
        by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
          simp [Matrix.kroneckerMap_apply, hj, hi]
      rw [hk1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL]
    rw [heq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((one_sub_outerProd_posSemidef hv).kronecker
        Matrix.PosSemidef.one).mul_mul_conjTranspose_same L
  have hv'1 : ‖v'.1‖ = 1 := mem_sphere_zero_iff_norm.mp v'.2
  let M_row : Fin r → Matrix (Fin N) (Fin k) ℝ := fun a ↦ Matrix.of fun i j ↦ L a (j, i)
  let Q_v' : Matrix (Fin k) (Fin k) ℝ :=
    ∑ a : Fin r, ∑ b : Fin r, (S_mat v'.1 a b) • ((M_row a)ᵀ * M_row b)
  have hQv'_quad : ∀ x : Fin k → ℝ,
      x ⬝ᵥ Q_v' *ᵥ x =
        ∑ i : Fin N, (fun a : Fin r ↦ (M_row a *ᵥ x) i) ⬝ᵥ
          S_mat v'.1 *ᵥ (fun a : Fin r ↦ (M_row a *ᵥ x) i) := by
    intro x
    have hMab : ∀ a b : Fin r,
        x ⬝ᵥ ((M_row a)ᵀ * M_row b) *ᵥ x = ∑ i : Fin N, (M_row a *ᵥ x) i * (M_row b *ᵥ x) i := by
      intro a b
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rfl
    calc x ⬝ᵥ Q_v' *ᵥ x
        = ∑ a : Fin r, ∑ b : Fin r, S_mat v'.1 a b * (x ⬝ᵥ ((M_row a)ᵀ * M_row b) *ᵥ x) := by
          simp only [Q_v', Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
            smul_eq_mul]
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin N,
            S_mat v'.1 a b * ((M_row a *ᵥ x) i * (M_row b *ᵥ x) i) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hMab a b, Finset.mul_sum]
      _ = ∑ i : Fin N, ∑ a : Fin r, ∑ b : Fin r,
            (M_row a *ᵥ x) i * (S_mat v'.1 a b * (M_row b *ᵥ x) i) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ i : Fin N, (fun a : Fin r ↦ (M_row a *ᵥ x) i) ⬝ᵥ
            S_mat v'.1 *ᵥ (fun a : Fin r ↦ (M_row a *ᵥ x) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hQv'_sym : Q_v'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j₁ j₂
    simp only [Q_v', Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsymS : S_mat v'.1 b a = S_mat v'.1 a b := by
      have h := (hS_psd v'.1).isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h a) b
    rw [hsymS]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hQv'_psd : Q_v'.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQv'_sym, fun x ↦ ?_⟩
    simp only [star_trivial, hQv'_quad x]
    exact Finset.sum_nonneg fun i _ ↦
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hS_psd v'.1)).2 _
  have hQv'_tr : Q_v'.trace = (S_mat v'.1).trace := by
    simp only [Q_v', Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have htr_ab : ∀ a b : Fin r, ((M_row a)ᵀ * M_row b).trace = if a = b then 1 else 0 := by
      intro a b
      have hLab := congrFun (congrFun hL a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hLab
      calc ((M_row a)ᵀ * M_row b).trace
          = ∑ j : Fin k, ∑ i : Fin N, L a (j, i) * L b (j, i) := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M_row]
        _ = ∑ x : Fin k × Fin N, L a x * L b x :=
            (Fintype.sum_prod_type (fun x : Fin k × Fin N ↦ L a x * L b x)).symm
        _ = if a = b then 1 else 0 := hLab
    simp_rw [htr_ab]
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ by simp
  have htr_prod : ∀ v : EuclideanSpace ℝ (Fin k),
      (S_mat v * S_mat v'.1).trace = v.ofLp ⬝ᵥ Q_v' *ᵥ v.ofLp := by
    intro v
    have hS_entry : ∀ a b : Fin r,
        S_mat v a b = ∑ i : Fin N, (M_row a *ᵥ v.ofLp) i * (M_row b *ᵥ v.ofLp) i := by
      intro a b
      simp only [S_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
        outerProd_apply, Matrix.one_apply, M_row, Matrix.mulVec, dotProduct]
      calc ∑ x : Fin k × Fin N,
            (∑ y : Fin k × Fin N,
              L a y * (v y.1 * v x.1 * if y.2 = x.2 then 1 else 0)) * L b x
          = ∑ j₂ : Fin k, ∑ i₂ : Fin N, ∑ j₁ : Fin k, ∑ i₁ : Fin N,
              L a (j₁, i₁) * (v j₁ * v j₂ * if i₁ = i₂ then 1 else 0) * L b (j₂, i₂) := by
            simp_rw [Finset.sum_mul]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
              Fintype.sum_prod_type _
        _ = ∑ i₂ : Fin N, (∑ j₁ : Fin k, L a (j₁, i₂) * v j₁) *
              (∑ j₂ : Fin k, L b (j₂, i₂) * v j₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [Finset.sum_eq_single i₂]
            · simp; ring
            · intro i₁ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQv'_quad v.ofLp]
    have hsymS : ∀ a b : Fin r, S_mat v'.1 b a = S_mat v'.1 a b := fun a b ↦ by
      have h := (hS_psd v'.1).isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h a) b
    calc (S_mat v * S_mat v'.1).trace
        = ∑ a : Fin r, ∑ b : Fin r,
            (∑ i : Fin N, (M_row a *ᵥ v.ofLp) i * (M_row b *ᵥ v.ofLp) i) * S_mat v'.1 a b := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hS_entry]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hsymS a b]
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin N,
            (M_row a *ᵥ v.ofLp) i * (S_mat v'.1 a b * (M_row b *ᵥ v.ofLp) i) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin N, ∑ a : Fin r, ∑ b : Fin r,
            (M_row a *ᵥ v.ofLp) i * (S_mat v'.1 a b * (M_row b *ᵥ v.ofLp) i) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, (fun a : Fin r ↦ (M_row a *ᵥ v.ofLp) i) ⬝ᵥ
            S_mat v'.1 *ᵥ (fun a : Fin r ↦ (M_row a *ᵥ v.ofLp) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hdet_pt : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2) ≤
        Real.exp (9 * θ ^ 2 * (v.1.ofLp ⬝ᵥ Q_v' *ᵥ v.1.ofLp)) := by
    intro v
    let R := CFC.sqrt (S_mat v'.1)
    have hR : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
    have hRR : R * R = S_mat v'.1 := CFC.sqrt_mul_sqrt_self _ (hS_psd v'.1).nonneg
    let M := R * S_mat v.1 * R
    have hM_psd : M.PosSemidef := by
      have : M = Rᴴ * S_mat v.1 * R := by rw [hR.isHermitian.eq]
      rw [this]; exact (hS_psd v.1).conjTranspose_mul_mul_same R
    have hM_le1 : (1 - M).PosSemidef := by
      have h1 : (S_mat v'.1 - M).PosSemidef := by
        have : S_mat v'.1 - M = Rᴴ * (1 - S_mat v.1) * R := by
          rw [hR.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRR]
        rw [this]
        exact (hS_le1 v.1 (mem_sphere_zero_iff_norm.mp v.2)).conjTranspose_mul_mul_same R
      have h2 : 1 - M = (1 - S_mat v'.1) + (S_mat v'.1 - M) := by abel
      rw [h2]
      exact (hS_le1 v'.1 hv'1).add h1
    have hdet_eq : (1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det =
        (1 - (θ ^ 2) • M).det := by
      have h1 : (θ ^ 2) • (S_mat v.1 * S_mat v'.1) = ((θ ^ 2) • (S_mat v.1 * R)) * R := by
        calc (θ ^ 2) • (S_mat v.1 * S_mat v'.1)
            = (θ ^ 2) • (S_mat v.1 * (R * R)) := by rw [hRR]
          _ = (θ ^ 2) • ((S_mat v.1 * R) * R) := by rw [← Matrix.mul_assoc (S_mat v.1) R R]
          _ = ((θ ^ 2) • (S_mat v.1 * R)) * R := by rw [Matrix.smul_mul]
      have h2 : R * ((θ ^ 2) • (S_mat v.1 * R)) = (θ ^ 2) • M := by
        calc R * ((θ ^ 2) • (S_mat v.1 * R))
            = (θ ^ 2) • (R * (S_mat v.1 * R)) := Matrix.mul_smul _ _ _
          _ = (θ ^ 2) • (R * S_mat v.1 * R) := by rw [← Matrix.mul_assoc R (S_mat v.1) R]
      rw [h1, det_one_sub_mul_comm, h2]
    have htr_M : M.trace = v.1.ofLp ⬝ᵥ Q_v' *ᵥ v.1.ofLp := by
      rw [← htr_prod v.1]
      calc (R * S_mat v.1 * R).trace
          = (R * (R * S_mat v.1)).trace := Matrix.trace_mul_comm (R * S_mat v.1) R
        _ = ((R * R) * S_mat v.1).trace := by rw [← Matrix.mul_assoc R R (S_mat v.1)]
        _ = (S_mat v'.1 * S_mat v.1).trace := by rw [hRR]
        _ = (S_mat v.1 * S_mat v'.1).trace := Matrix.trace_mul_comm _ _
    have hbound := (det_one_sub_smul_rpow_le_exp hM_psd hM_le1 (sq_nonneg θ)
      (by nlinarith : θ ^ 2 < 1)).2
    rw [hdet_eq]
    rw [htr_M] at hbound
    refine hbound.trans (Real.exp_le_exp.mpr ?_)
    have hcoeff : 1 / (2 * (1 - θ ^ 2)) ≤ 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hq_nn : 0 ≤ v.1.ofLp ⬝ᵥ Q_v' *ᵥ v.1.ofLp := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQv'_psd).2 v.1.ofLp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg θ)) hq_nn
  have htr_nn : 0 ≤ (S_mat v'.1).trace := (hS_psd v'.1).trace_nonneg
  have hsmall_Q : 2 * (9 * θ ^ 2) * Q_v'.trace ≤ (1 / 50 : ℝ) * (k : ℝ) := by
    rw [hQv'_tr]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hθsq : θ ^ 2 ≤ 10000 * ε ^ 2 := by nlinarith
    calc 2 * (9 * θ ^ 2) * (S_mat v'.1).trace
        ≤ 18 * (10000 * ε ^ 2) * ((r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ))) := by
          have h1 : 2 * (9 * θ ^ 2) ≤ 18 * (10000 * ε ^ 2) := by linarith
          exact mul_le_mul h1 hv' htr_nn (by positivity)
      _ = 9000000 * ε ^ 2 * (r : ℝ) / (k : ℝ) := by field_simp; ring
      _ ≤ (1 / 50 : ℝ) * (k : ℝ) := by rw [div_le_iff₀ hk_pos]; linarith
  have hsmall_lt : 2 * (9 * θ ^ 2) * Q_v'.trace < (k : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by positivity
    linarith
  calc ∫⁻ v,
          ENNReal.ofReal ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ
      ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (9 * θ ^ 2 * (v.1.ofLp ⬝ᵥ Q_v' *ᵥ v.1.ofLp))) ∂σ :=
        lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal (hdet_pt v)
    _ ≤ ENNReal.ofReal ((1 - 2 * (9 * θ ^ 2) * Q_v'.trace / (k : ℝ))⁻¹) :=
        lintegral_exp_quad_sphere_le hk hQv'_psd (by positivity) hsmall_lt
    _ ≤ ENNReal.ofReal (50 / 49 : ℝ) := by
        apply ENNReal.ofReal_le_ofReal
        have hdiv : 2 * (9 * θ ^ 2) * Q_v'.trace / (k : ℝ) ≤ 1 / 50 :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr hsmall_Q
        have hden : 49 / 50 ≤ 1 - 2 * (9 * θ ^ 2) * Q_v'.trace / (k : ℝ) := by linarith
        rw [show (50 / 49 : ℝ) = (49 / 50 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hden

/-- Conditional Gaussian law of the rescaled orthonormal sketch `g(G + 10 √ε H (I - v vᵀ))` given
a fixed unit vector `v ∈ S^{k-1}`: its distribution is `N(0, I_r - θ S_mat v)`. -/
private theorem lem_lb_tvd_cond_law {N k r : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (L : Matrix (Fin r) (Fin k × Fin N) ℝ) (hL : L * Lᵀ = 1)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    let α : ℝ := (Real.sqrt (1 + (10 : ℝ) ^ 2 * ε))⁻¹
    let θ : ℝ := 100 * ε / (1 + 100 * ε)
    let g : Matrix (Fin N) (Fin k) ℝ → EuclideanSpace ℝ (Fin r) :=
      fun M ↦ α • L.toEuclideanLin (WithLp.toLp 2 M.vec)
    let S_mat : EuclideanSpace ℝ (Fin k) → Matrix (Fin r) (Fin r) ℝ :=
      fun u ↦ L * (outerProd u ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1)).map
      (fun p ↦ g (p.1 + (10 * Real.sqrt ε) • (p.2 * (1 - outerProd v.1)))) =
      multivariateGaussian 0 (1 - θ • S_mat v.1) := by
  intro α θ g S_mat
  have h1c : 0 < 1 + (10 : ℝ) ^ 2 * ε := by positivity
  have hα_sq : α ^ 2 = (1 + 100 * ε)⁻¹ := by
    dsimp [α]; rw [inv_pow, Real.sq_sqrt h1c.le]; ring
  have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  let P_v : Matrix (Fin k) (Fin k) ℝ := 1 - outerProd v.1
  have hPv_psd : P_v.PosSemidef := one_sub_outerProd_posSemidef hv1
  have hPv_sq : P_vᵀ * (1 : Matrix (Fin k) (Fin k) ℝ) * P_v = P_v := by
    simp only [Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one, outerProd_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, outerProd_mul_self hv1, P_v]
    abel
  have hH_law : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
      (fun H ↦ (10 * Real.sqrt ε) • (H * P_v)) =
      TauCeti.Probability.matrixNormalMeasure 0 1 ((100 * ε) • P_v) := by
    have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
      (M := (0 : Matrix (Fin N) (Fin k) ℝ)) Matrix.PosSemidef.one Matrix.PosSemidef.one
      ((10 * Real.sqrt ε) • (1 : Matrix (Fin N) (Fin N) ℝ)) P_v 0
    have hfun : (fun X : Matrix (Fin N) (Fin k) ℝ ↦
        ((10 * Real.sqrt ε) • (1 : Matrix (Fin N) (Fin N) ℝ)) * X * P_v + 0) =
        fun H ↦ (10 * Real.sqrt ε) • (H * P_v) := by
      ext X i j; simp [Matrix.smul_mul, Matrix.one_mul]
    rw [hfun] at hmap
    rw [hmap]
    have hU : ((10 * Real.sqrt ε) • (1 : Matrix (Fin N) (Fin N) ℝ)) * 1 *
        ((10 * Real.sqrt ε) • (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ =
        (100 * ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      simp only [Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
        Algebra.mul_smul_comm, smul_smul]
      have : (10 * Real.sqrt ε) * (10 * Real.sqrt ε) = 100 * ε := by
        nlinarith [Real.mul_self_sqrt hε0.le]
      rw [this]
    rw [hU, hPv_sq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef _
        (Matrix.PosSemidef.one.smul (by positivity)) hPv_psd,
      TauCeti.Probability.matrixNormalMeasure_of_posSemidef _
        Matrix.PosSemidef.one (hPv_psd.smul (by positivity))]
    congr 2
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [Matrix.kroneckerMap_apply]; ring
  have hsum_vec :
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1)).map
      (fun p ↦ WithLp.toLp 2 (p.1 + (10 * Real.sqrt ε) • (p.2 * P_v)).vec) =
      multivariateGaussian 0 ((1 + (100 * ε) • P_v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    have hcomp : (fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
          WithLp.toLp 2 (p.1 + (10 * Real.sqrt ε) • (p.2 * P_v)).vec) =
        (fun q : EuclideanSpace ℝ (Fin k × Fin N) × EuclideanSpace ℝ (Fin k × Fin N) ↦
          q.1 + q.2) ∘
        (Prod.map (fun G : Matrix (Fin N) (Fin k) ℝ ↦ WithLp.toLp 2 G.vec)
          (fun H : Matrix (Fin N) (Fin k) ℝ ↦
            WithLp.toLp 2 ((10 * Real.sqrt ε) • (H * P_v)).vec)) := by
      ext p ⟨j, i⟩; simp [Matrix.vec]
    have hH_meas : Measurable (fun H : Matrix (Fin N) (Fin k) ℝ ↦
        (10 * Real.sqrt ε) • (H * P_v)) := by
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        (measurable_matEntry_tvd i l).mul measurable_const)
    have hH_vec_meas : Measurable (fun H : Matrix (Fin N) (Fin k) ℝ ↦
        WithLp.toLp 2 ((10 * Real.sqrt ε) • (H * P_v)).vec) :=
      measurable_toLp_vec.comp hH_meas
    rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_toLp_vec.prodMap hH_vec_meas),
      ← Measure.map_prod_map _ _ measurable_toLp_vec hH_vec_meas]
    have h1 : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        (fun G ↦ WithLp.toLp 2 G.vec) =
        multivariateGaussian 0 ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ
          (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      simpa using TauCeti.Probability.map_vec_matrixNormalMeasure
        (0 : Matrix (Fin N) (Fin k) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
    have h2 : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).map
        (fun H ↦ WithLp.toLp 2 ((10 * Real.sqrt ε) • (H * P_v)).vec) =
        multivariateGaussian 0 (((100 * ε) • P_v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      have hcomp2 : (fun H : Matrix (Fin N) (Fin k) ℝ ↦
            WithLp.toLp 2 ((10 * Real.sqrt ε) • (H * P_v)).vec) =
          (fun M : Matrix (Fin N) (Fin k) ℝ ↦ WithLp.toLp 2 M.vec) ∘
          (fun H ↦ (10 * Real.sqrt ε) • (H * P_v)) := rfl
      rw [hcomp2, ← Measure.map_map measurable_toLp_vec hH_meas, hH_law]
      simpa using TauCeti.Probability.map_vec_matrixNormalMeasure
        (0 : Matrix (Fin N) (Fin k) ℝ) Matrix.PosSemidef.one (hPv_psd.smul (by positivity))
    rw [h1, h2, map_add_prod_multivariateGaussian
      (Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one)
      ((hPv_psd.smul (by positivity)).kronecker Matrix.PosSemidef.one)]
    congr 1
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [Matrix.kroneckerMap_apply, hj, hi]
  have hcomp_g : (fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
        g (p.1 + (10 * Real.sqrt ε) • (p.2 * P_v))) =
      (fun x : EuclideanSpace ℝ (Fin k × Fin N) ↦ (α • L).toEuclideanLin x + 0) ∘
      (fun p ↦ WithLp.toLp 2 (p.1 + (10 * Real.sqrt ε) • (p.2 * P_v)).vec) := by
    ext p a
    simp [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vec_add, Matrix.vec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  have hsum_meas : Measurable (fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
      WithLp.toLp 2 (p.1 + (10 * Real.sqrt ε) • (p.2 * P_v)).vec) := by
    refine measurable_toLp_vec.comp ?_
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact ((measurable_matEntry_tvd i j).comp measurable_fst).add
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_matEntry_tvd i l).comp measurable_snd).mul measurable_const))
  have haff_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k × Fin N) ↦
      (α • L).toEuclideanLin x + 0) := by
    have hm := (α • L).toEuclideanLin.continuous_of_finiteDimensional.measurable
    convert hm using 1
    ext x
    simp
  rw [hcomp_g, ← Measure.map_map haff_meas hsum_meas, hsum_vec,
    TauCeti.Probability.map_affine_multivariateGaussian _
      ((Matrix.PosSemidef.one.add (hPv_psd.smul (by positivity))).kronecker Matrix.PosSemidef.one)
      (α • L) 0]
  simp only [map_zero, add_zero]
  congr 1
  have h1P : 1 + (100 * ε) • P_v = (1 + 100 * ε) • 1 - (100 * ε) • outerProd v.1 := by
    ext i j; by_cases hij : i = j <;> simp [P_v, hij]; ring
  have hk_split : (1 + (100 * ε) • P_v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) =
      (1 + 100 * ε) • (1 : Matrix (Fin k × Fin N) (Fin k × Fin N) ℝ) -
      (100 * ε) • (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    rw [h1P]
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [Matrix.kroneckerMap_apply, hj, hi]
  rw [hk_split, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← sq, hα_sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL, smul_sub, smul_smul, smul_smul]
  have h1ne : 1 + 100 * ε ≠ 0 := by linarith
  rw [inv_mul_cancel₀ h1ne, one_smul]
  congr 2
  dsimp [θ]; ring

/-- χ²-divergence bound for the restricted Gaussian mixture density `f_E` in Lemma 3.2. -/
private theorem lem_lb_tvd_chi_bound {N k r : ℕ} (hk : 2 ≤ k) {ε θ : ℝ}
    (hε0 : 0 < ε) (hθ0 : 0 ≤ θ) (hθ_lt : θ < 1) (hθ_le_100 : θ ≤ 100 * ε)
    (h1mθ2 : 1 / 18 ≤ 1 - θ ^ 2)
    (L : Matrix (Fin r) (Fin k × Fin N) ℝ) (hL : L * Lᵀ = 1)
    (hr : (450000000 : ℝ) * ε ^ 2 * (r : ℝ) ≤ (k : ℝ) ^ 2)
    (hS_psd : ∀ v : EuclideanSpace ℝ (Fin k),
      (L * (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).PosSemidef)
    (hS_le1 : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 →
      (1 - L * (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).PosSemidef)
    (hpdf_cont : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        EuclideanSpace ℝ (Fin r) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (1 - θ • (L * (outerProd p.1.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ)) p.2)
    (hE_meas : MeasurableSet
      { v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        (L * (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).trace ≤
          (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ)) })
    (hE_ge : (49 / 50 : ℝ) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).real
        { v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
          (L * (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).trace ≤
            (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ)) })
    (f_E : EuclideanSpace ℝ (Fin r) → ℝ) (hf_E_nn : ∀ x, 0 ≤ f_E x)
    (hf_E_eq_lintegral : ∀ x : EuclideanSpace ℝ (Fin r),
      ENNReal.ofReal (f_E x) =
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))
          { v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
            (L * (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).trace ≤
              (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ)) })⁻¹ *
        ∫⁻ v in { v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
            (L * (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ).trace ≤
              (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ)) },
          TauCeti.Probability.multivariateGaussianPDF 0
            (1 - θ • (L * (outerProd v.1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ)) x
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)))) :
    ∫⁻ x : EuclideanSpace ℝ (Fin r),
      ENNReal.ofReal (f_E x ^ 2 / TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) ∂volume ≤
      ENNReal.ofReal ((50 / 49 : ℝ) ^ 2) := by
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, by omega⟩) h; simp at this
  let S_mat : EuclideanSpace ℝ (Fin k) → Matrix (Fin r) (Fin r) ℝ :=
    fun v ↦ L * (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    { v | (S_mat v.1).trace ≤ (r : ℝ) / ((1 / 50 : ℝ) * (k : ℝ)) }
  have hp_pos : 0 < σ.real E := by linarith
  have hσE_ne0 : σ E ≠ 0 := by intro h0; simp [Measure.real, h0] at hp_pos
  have hσE_top : σ E ≠ ⊤ := measure_ne_top σ E
  have hsq_eq : ∀ x : EuclideanSpace ℝ (Fin r),
      ENNReal.ofReal (f_E x ^ 2 / TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) =
        (σ E)⁻¹ * (σ E)⁻¹ * ∫⁻ v in E, ∫⁻ v' in E,
          ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v.1) x *
             TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v'.1) x /
             TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) ∂σ ∂σ := by
    intro x
    have hpdf_v_meas : Measurable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 - θ • S_mat v.1) x)) :=
      (hpdf_cont.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
    rw [sq, div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (hf_E_nn x) (hf_E_nn x)),
      ENNReal.ofReal_mul (hf_E_nn x), hf_E_eq_lintegral x]
    simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
    calc ((σ E)⁻¹ * ∫⁻ v in E,
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
              (1 - θ • S_mat v.1) x) ∂σ) *
          ((σ E)⁻¹ * ∫⁻ v' in E,
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
              (1 - θ • S_mat v'.1) x) ∂σ) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)⁻¹
        = (σ E)⁻¹ * (σ E)⁻¹ *
            ((∫⁻ v in E,
              ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
                (1 - θ • S_mat v.1) x) ∂σ) *
            (∫⁻ v' in E,
              ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
                (1 - θ • S_mat v'.1) x) ∂σ) *
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)⁻¹) := by ring
      _ = (σ E)⁻¹ * (σ E)⁻¹ * ∫⁻ v in E, ∫⁻ v' in E,
            ENNReal.ofReal
              (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v.1) x *
               TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v'.1) x /
               TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) ∂σ ∂σ := by
          congr 1
          rw [mul_assoc, ← lintegral_mul_const _ hpdf_v_meas]
          refine setLIntegral_congr_fun hE_meas fun v _ ↦ ?_
          rw [mul_comm _
              (ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)⁻¹),
            ← mul_assoc, ← lintegral_const_mul _ hpdf_v_meas]
          refine setLIntegral_congr_fun hE_meas fun v' _ ↦ ?_
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)),
            ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
          ring
  simp_rw [hsq_eq]
  let Φ_chi : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → EuclideanSpace ℝ (Fin r) → ℝ≥0∞ :=
    fun v v' x ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v.1) x *
       TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v'.1) x /
       TauCeti.Probability.multivariateGaussianPDFReal 0 1 x)
  have hmeas_all : Measurable fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) × EuclideanSpace ℝ (Fin r) ↦
      Φ_chi p.1.1 p.1.2 p.2 := by
    have hpdf_meas : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        EuclideanSpace ℝ (Fin r) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat p.1.1) p.2 :=
      hpdf_cont.measurable
    have hp1 : Measurable fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) × EuclideanSpace ℝ (Fin r) ↦
        (p.1.1, p.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hp2 : Measurable fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) × EuclideanSpace ℝ (Fin r) ↦
        (p.1.2, p.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have h0 : Measurable fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) × EuclideanSpace ℝ (Fin r) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 p.2 :=
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1).comp measurable_snd
    exact (((hpdf_meas.comp hp1).mul (hpdf_meas.comp hp2)).div h0).ennreal_ofReal
  have hmeas_inner : Measurable fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      EuclideanSpace ℝ (Fin r) ↦ ∫⁻ v' in E, Φ_chi q.1 v' q.2 ∂σ :=
    Measurable.lintegral_prod_left'
      (hmeas_all.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  have hmeas_outer : Measurable fun x : EuclideanSpace ℝ (Fin r) ↦
      ∫⁻ v in E, ∫⁻ v' in E, Φ_chi v v' x ∂σ ∂σ :=
    Measurable.lintegral_prod_left' hmeas_inner
  change ∫⁻ x : EuclideanSpace ℝ (Fin r),
      (σ E)⁻¹ * (σ E)⁻¹ * ∫⁻ v in E, ∫⁻ v' in E, Φ_chi v v' x ∂σ ∂σ ∂volume ≤ _
  rw [lintegral_const_mul _ hmeas_outer]
  have hswap : ∫⁻ x : EuclideanSpace ℝ (Fin r),
      (∫⁻ v in E, ∫⁻ v' in E, Φ_chi v v' x ∂σ ∂σ) ∂volume =
      ∫⁻ v' in E, ∫⁻ v in E,
        ENNReal.ofReal
          ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ ∂σ := by
    have hswap_meas : AEMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin r))
          (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) ↦
          ∫⁻ v' in E, Φ_chi v v' x ∂σ)
        (volume.prod (σ.restrict E)) :=
      (hmeas_inner.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hswap_meas]
    have hinner : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ∫⁻ x : EuclideanSpace ℝ (Fin r), (∫⁻ v' in E, Φ_chi v v' x ∂σ) ∂volume =
        ∫⁻ v' in E,
          ENNReal.ofReal
            ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ := by
      intro v
      have hmeas_v : AEMeasurable
          (Function.uncurry fun (x : EuclideanSpace ℝ (Fin r))
            (v' : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) ↦ Φ_chi v v' x)
          (volume.prod (σ.restrict E)) :=
        (hmeas_all.comp
          (((measurable_const (a := v)).prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
      rw [lintegral_lintegral_swap hmeas_v]
      refine setLIntegral_congr_fun hE_meas fun v' _ ↦ ?_
      exact lintegral_gaussian_overlap (hS_psd v.1)
        (hS_le1 v.1 (mem_sphere_zero_iff_norm.mp v.2))
        (hS_psd v'.1) (hS_le1 v'.1 (mem_sphere_zero_iff_norm.mp v'.2)) hθ0 hθ_lt
    simp_rw [hinner]
    rw [lintegral_lintegral_swap]
    have hdet_meas : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ENNReal.ofReal ((1 - (θ ^ 2) • (S_mat p.1.1 * S_mat p.2.1)).det ^ (-(1 : ℝ) / 2)) := by
      have hM : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          1 - (θ ^ 2) • (S_mat p.1.1 * S_mat p.2.1) := by
        refine continuous_matrix fun a b ↦ ?_
        simp only [S_mat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.kroneckerMap_apply, outerProd_apply, smul_eq_mul]
        fun_prop
      exact (hM.matrix_det.measurable.pow_const (-(1 : ℝ) / 2)).ennreal_ofReal
    exact hdet_meas.aemeasurable
  rw [hswap]
  have hinner_bound : ∀ v' ∈ E,
      ∫⁻ v in E,
        ENNReal.ofReal ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ ≤
      ENNReal.ofReal (50 / 49 : ℝ) := fun v' hv' ↦
    (setLIntegral_le_lintegral E _).trans
      (lem_lb_tvd_chi_inner_bound hk hε0 hθ0 hθ_lt hθ_le_100 h1mθ2 L hL hr v' hv')
  calc (σ E)⁻¹ * (σ E)⁻¹ *
        ∫⁻ v' in E, ∫⁻ v in E,
          ENNReal.ofReal ((1 - (θ ^ 2) • (S_mat v.1 * S_mat v'.1)).det ^ (-(1 : ℝ) / 2)) ∂σ ∂σ
      ≤ (σ E)⁻¹ * (σ E)⁻¹ * ∫⁻ _v' in E, ENNReal.ofReal (50 / 49 : ℝ) ∂σ :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' hE_meas hinner_bound) zero_le
    _ = (σ E)⁻¹ * (σ E)⁻¹ * (ENNReal.ofReal (50 / 49 : ℝ) * σ E) := by rw [setLIntegral_const]
    _ = (σ E)⁻¹ * ENNReal.ofReal (50 / 49 : ℝ) := by
        rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, mul_assoc (σ E)⁻¹,
          ENNReal.inv_mul_cancel hσE_ne0 hσE_top, mul_one]
    _ ≤ ENNReal.ofReal (50 / 49 : ℝ) * ENNReal.ofReal (50 / 49 : ℝ) := by
        have hinv_le : (σ E)⁻¹ ≤ ENNReal.ofReal (50 / 49 : ℝ) := by
          have hσE_ge : ENNReal.ofReal (49 / 50 : ℝ) ≤ σ E := by
            rw [← ENNReal.ofReal_toReal hσE_top]
            exact ENNReal.ofReal_le_ofReal (by rw [← Measure.real]; exact hE_ge)
          rw [show (50 / 49 : ℝ) = (49 / 50 : ℝ)⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          exact ENNReal.inv_le_inv.mpr hσE_ge
        exact mul_le_mul_of_nonneg_right hinv_le zero_le
    _ = ENNReal.ofReal ((50 / 49 : ℝ) ^ 2) := by rw [sq, ← ENNReal.ofReal_mul (by norm_num)]

/-- Orthonormal-row core of Lemma 3.2: for any orthonormal-row linear sketch
`L : Matrix (Fin r) (Fin k × Fin N) ℝ` (`L * Lᵀ = 1`), if `k ≥ 2`, `0 < ε ≤ 1/3`, `c = 10`, and
`450000000 * ε^2 * r ≤ k^2`, then `tvDistance ≤ 1/8` between the sketched laws of
`distRankDeficient N k 10 ε` and `distFull N k 10 ε`. -/
private theorem lem_lb_tvd_orthonormal {N k r : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (L : Matrix (Fin r) (Fin k × Fin N) ℝ) (hL : L * Lᵀ = 1)
    (hr : (450000000 : ℝ) * ε ^ 2 * (r : ℝ) ≤ (k : ℝ) ^ 2) :
    let f : Matrix (Fin N) (Fin k) ℝ → EuclideanSpace ℝ (Fin r) :=
      fun M ↦ L.toEuclideanLin (WithLp.toLp 2 M.vec)
    tvDistance ((distRankDeficient N k 10 ε).map f) ((distFull N k 10 ε).map f) ≤ 1 / 8 := by
  intro f
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, by omega⟩) h; simp at this
  have h1c : 0 < 1 + (10 : ℝ) ^ 2 * ε := by positivity
  let α : ℝ := (Real.sqrt (1 + (10 : ℝ) ^ 2 * ε))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr h1c)
  have hα_sq : α ^ 2 = (1 + 100 * ε)⁻¹ := by
    dsimp [α]; rw [inv_pow, Real.sq_sqrt h1c.le]; ring
  let θ : ℝ := 100 * ε / (1 + 100 * ε)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ_lt : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  have hθ_le : θ ≤ 100 / 103 := by
    dsimp [θ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hθ_le_100 : θ ≤ 100 * ε := by
    dsimp [θ]; exact div_le_self (by positivity) (by linarith)
  have h1mθ2 : 1 / 18 ≤ 1 - θ ^ 2 := by
    have : θ ^ 2 ≤ (100 / 103 : ℝ) ^ 2 := by nlinarith
    linarith [show (100 / 103 : ℝ) ^ 2 ≤ 17 / 18 by norm_num]
  let g : Matrix (Fin N) (Fin k) ℝ → EuclideanSpace ℝ (Fin r) := fun M ↦ α • f M
  have hL_cont : Continuous (fun x : EuclideanSpace ℝ (Fin k × Fin N) ↦ L.toEuclideanLin x) :=
    L.toEuclideanLin.continuous_of_finiteDimensional
  have hf_meas : Measurable f := hL_cont.measurable.comp measurable_toLp_vec
  have hg_meas : Measurable g := hf_meas.const_smul α
  have htv_eq : tvDistance ((distRankDeficient N k 10 ε).map f) ((distFull N k 10 ε).map f) ≤
      tvDistance ((distRankDeficient N k 10 ε).map g) ((distFull N k 10 ε).map g) := by
    have hf_comp : f = (fun y : EuclideanSpace ℝ (Fin r) ↦ α⁻¹ • y) ∘ g := by
      ext M i; simp [g, smul_smul, inv_mul_cancel₀ hα_pos.ne']
    rw [hf_comp, ← Measure.map_map (by fun_prop) hg_meas,
      ← Measure.map_map (by fun_prop) hg_meas]
    exact tvDistance_map_le (by fun_prop)
  refine htv_eq.trans ?_
  have hfull_law : (distFull N k 10 ε).map g = multivariateGaussian 0 1 := by
    have hsmul_meas : Measurable (fun Z : Matrix (Fin N) (Fin k) ℝ ↦
        Real.sqrt (1 + 10 ^ 2 * ε) • Z) := by
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul (measurable_matEntry_tvd i j)
    rw [distFull_eq_smul_matrixNormal hε0.le, Measure.map_map hg_meas hsmul_meas]
    have hcomp : (g ∘ fun Z : Matrix (Fin N) (Fin k) ℝ ↦ Real.sqrt (1 + 10 ^ 2 * ε) • Z) =
        (fun x : EuclideanSpace ℝ (Fin k × Fin N) ↦ L.toEuclideanLin x + 0) ∘
        (fun Z : Matrix (Fin N) (Fin k) ℝ ↦ WithLp.toLp 2 Z.vec) := by
      ext Z a
      simp only [Function.comp_apply, g, f, add_zero, Matrix.vec_smul]
      have hvec : WithLp.toLp 2 (Real.sqrt (1 + 10 ^ 2 * ε) • Z.vec) =
          Real.sqrt (1 + 10 ^ 2 * ε) • WithLp.toLp 2 Z.vec := rfl
      rw [hvec, map_smul, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h1c).ne', one_smul]
    have hL0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin k × Fin N) ↦
        L.toEuclideanLin x + 0) := by
      simpa using hL_cont.measurable
    rw [hcomp, ← Measure.map_map hL0_meas measurable_toLp_vec,
      TauCeti.Probability.map_vec_matrixNormalMeasure _ Matrix.PosSemidef.one Matrix.PosSemidef.one,
      Matrix.one_kronecker_one, TauCeti.Probability.map_affine_multivariateGaussian _
        Matrix.PosSemidef.one L 0]
    simp [Matrix.mul_one, hL]
  let S_mat : EuclideanSpace ℝ (Fin k) → Matrix (Fin r) (Fin r) ℝ :=
    fun v ↦ L * (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ
  have hS_psd : ∀ v : EuclideanSpace ℝ (Fin k), (S_mat v).PosSemidef := fun v ↦ by
    simpa [S_mat, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((outerProd_posSemidef v).kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same L
  have hS_le1 : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 → (1 - S_mat v).PosSemidef := by
    intro v hv
    have heq : 1 - S_mat v = L * ((1 - outerProd v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * Lᵀ := by
      have hk1 : (1 - outerProd v) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) =
          1 - (outerProd v ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
        ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
        by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
          simp [Matrix.kroneckerMap_apply, hj, hi]
      rw [hk1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL]
    rw [heq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((one_sub_outerProd_posSemidef hv).kronecker
        Matrix.PosSemidef.one).mul_mul_conjTranspose_same L
  let μ_v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 →
      Measure (EuclideanSpace ℝ (Fin r)) :=
    fun v ↦ multivariateGaussian 0 (1 - θ • S_mat v.1)
  have hcond_law : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin N) (Fin k) ℝ) 1 1)).map
        (fun p ↦ g (p.1 + (10 * Real.sqrt ε) • (p.2 * (1 - outerProd v.1)))) = μ_v v :=
    fun v ↦ lem_lb_tvd_cond_law hε0 L hL v
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))
  have hmix_apply : ∀ (A : Set (EuclideanSpace ℝ (Fin r))), MeasurableSet A →
      ((distRankDeficient N k 10 ε).map g) A = ∫⁻ v, μ_v v A ∂σ := by
    intro A hA
    rw [distRankDeficient_eq_map]
    let Φ_q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ → Matrix (Fin N) (Fin k) ℝ :=
      fun q ↦ q.2.1 + (10 * Real.sqrt ε) • (q.2.2 * (1 - outerProd q.1.1))
    have hq_meas : Measurable Φ_q := by
      have hv : ∀ a : Fin k, Measurable
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
            Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦ q.1.1 a) := fun a ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) a).comp
          continuous_subtype_val).measurable.comp measurable_fst
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      simp only [Φ_q, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.one_apply, outerProd_apply, smul_eq_mul]
      refine ((measurable_matEntry_tvd i j).comp
        (measurable_fst.comp measurable_snd)).add (measurable_const.mul ?_)
      refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
      exact ((measurable_matEntry_tvd i l).comp
        (measurable_snd.comp measurable_snd)).mul (measurable_const.sub ((hv l).mul (hv j)))
    change (((σ.prod ((TauCeti.Probability.matrixNormalMeasure 0 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure 0 1 1))).map Φ_q).map g) A = _
    rw [Measure.map_map hg_meas hq_meas,
      Measure.map_apply (hg_meas.comp hq_meas) hA,
      Measure.prod_apply ((hg_meas.comp hq_meas) hA)]
    refine lintegral_congr fun v ↦ ?_
    have hv_meas : Measurable (fun p : Matrix (Fin N) (Fin k) ℝ × Matrix (Fin N) (Fin k) ℝ ↦
        g (Φ_q (v, p))) :=
      hg_meas.comp (hq_meas.comp (measurable_const.prodMk measurable_id))
    rw [← hcond_law v, Measure.map_apply hv_meas hA]
    rfl
  let η : ℝ := 1 / 50
  have hη_pos : 0 < η := by norm_num
  have htr_S_eq : ∀ v : EuclideanSpace ℝ (Fin k),
      (S_mat v).trace = ∑ a : Fin r, ∑ i : Fin N,
        ⟪WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i)), v⟫ ^ 2 := by
    intro v
    simp only [S_mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, outerProd_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hinner : ∀ i : Fin N,
        ⟪WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i)), v⟫ ^ 2 =
          ∑ j₁ : Fin k, ∑ j₂ : Fin k, L a (j₁, i) * v j₁ * (L a (j₂, i) * v j₂) := by
      intro i
      rw [PiLp.inner_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      simp [mul_comm, mul_left_comm, mul_assoc]
    simp_rw [hinner]
    calc ∑ x : Fin k × Fin N,
            (∑ y : Fin k × Fin N,
              L a y * (v y.1 * v x.1 * if y.2 = x.2 then 1 else 0)) * L a x
        = ∑ x : Fin k × Fin N, ∑ y : Fin k × Fin N,
            L a y * (v y.1 * v x.1 * if y.2 = x.2 then 1 else 0) * L a x := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul _ _ _
      _ = ∑ j₂ : Fin k, ∑ i₂ : Fin N, ∑ j₁ : Fin k, ∑ i₁ : Fin N,
            L a (j₁, i₁) * (v j₁ * v j₂ * if i₁ = i₂ then 1 else 0) * L a (j₂, i₂) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
            Fintype.sum_prod_type _
      _ = ∑ i₂ : Fin N, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
            L a (j₁, i₂) * v j₁ * (L a (j₂, i₂) * v j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_eq_single i₂]
          · simp; ring
          · intro i₁ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  have htr_S_nn : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ (S_mat v).trace := fun v ↦ by
    rw [htr_S_eq v]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr_S_lintegral : ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ENNReal.ofReal (S_mat v.1).trace ∂σ = ENNReal.ofReal ((r : ℝ) / (k : ℝ)) := by
    have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by simpa using hk
    have hbeta_mean : ∫⁻ x : ℝ, ENNReal.ofReal x
        ∂(betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)) =
        ENNReal.ofReal ((k : ℝ)⁻¹) := by
      have hb_pos : 0 < ((k : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hnn : 0 ≤ᵐ[betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)]
          fun x : ℝ ↦ x := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2)
          (((k : ℝ) - 1) / 2)] with x hx
        exact hx.1
      rw [← ofReal_integral_eq_lintegral_ofReal
        (by simpa using TauCeti.Probability.integrable_pow_betaMeasure (by norm_num) hb_pos 1) hnn,
        TauCeti.Probability.integral_id_betaMeasure (by norm_num) hb_pos]
      congr 1
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp; rw [add_sub_cancel, div_self hk_ne]
    have hsingle : ∀ w : EuclideanSpace ℝ (Fin k),
        ∫⁻ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          ENNReal.ofReal (⟪w, v.1⟫ ^ 2) ∂σ = ENNReal.ofReal (‖w‖ ^ 2 / (k : ℝ)) := by
      intro w
      have hlaw := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hfin w
      simp only [finrank_euclideanSpace_fin] at hlaw
      calc ∫⁻ v, ENNReal.ofReal (⟪w, v.1⟫ ^ 2) ∂σ
          = ∫⁻ y : ℝ, ENNReal.ofReal y ∂(σ.map fun v ↦ ⟪w, v.1⟫ ^ 2) :=
            (lintegral_map (by fun_prop) (by fun_prop)).symm
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (‖w‖ ^ 2 * x)
              ∂(betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)) := by
            rw [hlaw, lintegral_map (by fun_prop) (by fun_prop)]
        _ = ENNReal.ofReal (‖w‖ ^ 2) *
              ∫⁻ x : ℝ, ENNReal.ofReal x
                ∂(betaMeasure (1 / 2) (((k : ℝ) - 1) / 2)) := by
            simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖w‖)]
            exact lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (‖w‖ ^ 2 / (k : ℝ)) := by
            rw [hbeta_mean, ← ENNReal.ofReal_mul (sq_nonneg ‖w‖), div_eq_mul_inv]
    simp_rw [htr_S_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    rw [lintegral_finset_sum_tvd _ fun _ _ ↦ by fun_prop]
    have hrow_sum : ∀ a : Fin r,
        ∫⁻ v, (∑ i : Fin N, ENNReal.ofReal
            (⟪WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i)), v.1⟫ ^ 2)) ∂σ =
          ENNReal.ofReal ((k : ℝ)⁻¹) := by
      intro a
      rw [lintegral_finset_sum_tvd _ fun _ _ ↦ by fun_prop]
      simp_rw [hsingle]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1
      have hnorm_sum : ∑ i : Fin N, ‖WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i))‖ ^ 2 = 1 := by
        have hdiag := congrFun (congrFun hL a) a
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
        calc ∑ i : Fin N, ‖WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i))‖ ^ 2
            = ∑ i : Fin N, ∑ j : Fin k, L a (j, i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
          _ = ∑ j : Fin k, ∑ i : Fin N, L a (j, i) * L a (j, i) := by
              rw [Finset.sum_comm]; simp_rw [sq]
          _ = ∑ x : Fin k × Fin N, L a x * L a x :=
              (Fintype.sum_prod_type (fun x : Fin k × Fin N ↦ L a x * L a x)).symm
          _ = 1 := hdiag
      rw [← Finset.sum_div, hnorm_sum, one_div]
    simp_rw [hrow_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r), div_eq_mul_inv]
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    { v | (S_mat v.1).trace ≤ (r : ℝ) / (η * (k : ℝ)) }
  have htr_cont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      (S_mat v.1).trace := by
    have hfun : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦ (S_mat v.1).trace) =
        fun v ↦ ∑ a : Fin r, ∑ i : Fin N,
          ⟪WithLp.toLp 2 (fun j : Fin k ↦ L a (j, i)), v.1⟫ ^ 2 :=
      funext fun v ↦ htr_S_eq v.1
    rw [hfun]; fun_prop
  have hE_meas : MeasurableSet E := isClosed_le htr_cont continuous_const |>.measurableSet
  have hEc_le : σ Eᶜ ≤ ENNReal.ofReal η := by
    by_cases hr0 : r = 0
    · subst hr0
      have hEc_empty : Eᶜ = ∅ := by
        ext v
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not, E, Nat.cast_zero, zero_div]
        rw [htr_S_eq v.1]; simp
      rw [hEc_empty, measure_empty]; exact zero_le
    · have hT_pos : 0 < (r : ℝ) / (η * (k : ℝ)) := by
        have : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        positivity
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := σ)
        htr_cont.measurable.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))))
      have hsub : Eᶜ ⊆ { v | ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) ≤
          ENNReal.ofReal (S_mat v.1).trace } := by
        intro v hv
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hv
        exact ENNReal.ofReal_le_ofReal hv.le
      have h1 : ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) * σ Eᶜ ≤
          ENNReal.ofReal ((r : ℝ) / (k : ℝ)) := by
        calc ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) * σ Eᶜ
            ≤ ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) *
                σ { v | ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) ≤
                  ENNReal.ofReal (S_mat v.1).trace } :=
              mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
          _ ≤ ∫⁻ v, ENNReal.ofReal (S_mat v.1).trace ∂σ := hmarkov
          _ = ENNReal.ofReal ((r : ℝ) / (k : ℝ)) := htr_S_lintegral
      have hT_ne0 : ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hT_pos).ne'
      have hT_top : ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
      have heq : ENNReal.ofReal ((r : ℝ) / (k : ℝ)) =
          ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))) * ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul hT_pos.le]
        congr 1; field_simp
      rw [heq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (zero_le : 0 ≤ (ENNReal.ofReal ((r : ℝ) / (η * (k : ℝ))))⁻¹)
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hT_ne0 hT_top, one_mul, one_mul] at h2
  have hE_ge : 1 - η ≤ σ.real E := by
    have h1 : σ.real Eᶜ ≤ η := by
      rw [Measure.real]
      calc (σ Eᶜ).toReal ≤ (ENNReal.ofReal η).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le
        _ = η := ENNReal.toReal_ofReal hη_pos.le
    have h2 : σ.real Eᶜ = 1 - σ.real E := probReal_compl_eq_one_sub hE_meas
    linarith
  have hp_pos : 0 < σ.real E := by dsimp [η] at hE_ge; linarith
  have hσE_ne0 : σ E ≠ 0 := by
    intro h0; simp [Measure.real, h0] at hp_pos
  have hσE_top : σ E ≠ ⊤ := measure_ne_top σ E
  let f_E : EuclideanSpace ℝ (Fin r) → ℝ := fun x ↦
    (σ.real E)⁻¹ * ∫ v in E,
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v.1) x ∂σ
  have hA_pd : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (1 - θ • S_mat v.1).PosDef := by
    intro v
    have hdecomp : 1 - θ • S_mat v.1 =
        (1 - θ) • (1 : Matrix (Fin r) (Fin r) ℝ) + θ • (1 - S_mat v.1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hdecomp]
    exact (Matrix.PosDef.one.smul (sub_pos.mpr hθ_lt)).add_posSemidef
      ((hS_le1 v.1 (mem_sphere_zero_iff_norm.mp v.2)).smul hθ0)
  have hpdf_cont : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      EuclideanSpace ℝ (Fin r) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat p.1.1) p.2 := by
    simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hM_cont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (1 - θ • S_mat v.1) := by
      refine continuous_matrix fun a b ↦ ?_
      simp only [S_mat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.kroneckerMap_apply, outerProd_apply, smul_eq_mul]
      fun_prop
    have hdet_cont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (1 - θ • S_mat v.1).det := hM_cont.matrix_det
    have hdet_ne : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (1 - θ • S_mat v.1).det ≠ 0 := fun v ↦ (hA_pd v).det_pos.ne'
    have hinv_cont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (1 - θ • S_mat v.1)⁻¹ := by
      refine continuous_matrix fun a b ↦ ?_
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      have hadj : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          (1 - θ • S_mat v.1).adjugate a b := by
        simp_rw [Matrix.adjugate_apply]
        have hupd : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
            (1 - θ • S_mat v.1).updateRow b (Pi.single a 1) := by
          refine continuous_matrix fun i j ↦ ?_
          simp only [Matrix.updateRow_apply]
          split_ifs
          · exact continuous_const
          · exact (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
        exact hupd.matrix_det
      exact (hdet_cont.inv₀ hdet_ne).mul hadj
    have hquad_cont : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        EuclideanSpace ℝ (Fin r) ↦
        ⟪p.2 - 0, (1 - θ • S_mat p.1.1)⁻¹.toEuclideanLin (p.2 - 0)⟫ := by
      have hco : ∀ a : Fin r, Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
          EuclideanSpace ℝ (Fin r) ↦
          ((1 - θ • S_mat q.1.1)⁻¹.toEuclideanLin (q.2 - 0)) a := by
        intro a
        simp only [sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hterm : ∀ b : Fin r,
            Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
              EuclideanSpace ℝ (Fin r) ↦ (1 - θ • S_mat q.1.1)⁻¹ a b * q.2 b := fun b ↦
          ((continuous_apply b).comp
            ((continuous_apply a).comp (hinv_cont.comp continuous_fst))).mul
            ((EuclideanSpace.proj b).continuous.comp continuous_snd)
        fun_prop
      have hlin : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
          EuclideanSpace ℝ (Fin r) ↦
          (1 - θ • S_mat q.1.1)⁻¹.toEuclideanLin (q.2 - 0) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp (continuous_pi hco)
      exact (continuous_snd.sub continuous_const).inner hlin
    have hdet_rpow : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        EuclideanSpace ℝ (Fin r) ↦
        (1 - θ • S_mat p.1.1).det ^ (-(1 : ℝ) / 2) :=
      Continuous.rpow (hdet_cont.comp continuous_fst) continuous_const
        fun p ↦ Or.inl (hdet_ne p.1)
    exact (continuous_const.mul hdet_rpow).mul
      (Real.continuous_exp.comp (hquad_cont.neg.div_const 2))
  have hf_E_nn : ∀ x, 0 ≤ f_E x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hp_pos.le)
      (integral_nonneg fun v ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  have hf_E_eq_lintegral : ∀ x,
      ENNReal.ofReal (f_E x) =
        (σ E)⁻¹ * ∫⁻ v in E,
          TauCeti.Probability.multivariateGaussianPDF 0 (1 - θ • S_mat v.1) x ∂σ := by
    intro x
    have hbdd_v : IntegrableOn
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          TauCeti.Probability.multivariateGaussianPDFReal 0 (1 - θ • S_mat v.1) x) E σ := by
      have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (hpdf_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn
    have hint := ofReal_integral_eq_lintegral_ofReal hbdd_v
      (Filter.Eventually.of_forall fun v ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    dsimp [f_E]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), hint, ENNReal.ofReal_inv_of_pos hp_pos,
      Measure.real, ENNReal.ofReal_toReal hσE_top]
    simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  have hf_E_meas : Measurable f_E := by
    have hmeas_enn : Measurable fun x : EuclideanSpace ℝ (Fin r) ↦ ENNReal.ofReal (f_E x) := by
      simp_rw [hf_E_eq_lintegral, TauCeti.Probability.multivariateGaussianPDF_def]
      exact Measurable.const_mul
        (Measurable.lintegral_prod_left' (hpdf_cont.measurable.ennreal_ofReal)) _
    have heq : f_E = fun x ↦ (ENNReal.ofReal (f_E x)).toReal :=
      funext fun x ↦ (ENNReal.toReal_ofReal (hf_E_nn x)).symm
    rw [heq]
    exact hmeas_enn.ennreal_toReal
  let μ_E : Measure (EuclideanSpace ℝ (Fin r)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (f_E x)
  have hμE_apply : ∀ (A : Set (EuclideanSpace ℝ (Fin r))), MeasurableSet A →
      μ_E A = (σ E)⁻¹ * ∫⁻ v in E, μ_v v A ∂σ := by
    intro A hA
    rw [withDensity_apply _ hA]
    simp_rw [hf_E_eq_lintegral, TauCeti.Probability.multivariateGaussianPDF_def]
    rw [lintegral_const_mul _
      (Measurable.lintegral_prod_left' (hpdf_cont.measurable.ennreal_ofReal))]
    congr 1
    rw [lintegral_lintegral_swap
      ((hpdf_cont.comp continuous_swap).measurable.ennreal_ofReal.aemeasurable)]
    refine setLIntegral_congr_fun hE_meas fun v _ ↦ ?_
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity (hA_pd v)
      (0 : EuclideanSpace ℝ (Fin r))
    rw [show μ_v v A = (volume.withDensity
      (TauCeti.Probability.multivariateGaussianPDF 0 (1 - θ • S_mat v.1))) A by
      rw [← hwd]]
    rw [withDensity_apply _ hA]
    simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  have : IsProbabilityMeasure μ_E := by
    constructor
    rw [hμE_apply Set.univ MeasurableSet.univ]
    have h1 : ∀ v, μ_v v Set.univ = 1 := fun v ↦ measure_univ
    simp_rw [h1, setLIntegral_one, ENNReal.inv_mul_cancel hσE_ne0 hσE_top]
  have htv1 : tvDistance ((distRankDeficient N k 10 ε).map g) μ_E ≤ η := by
    refine tvDistance_le_of_forall hη_pos.le fun A hA ↦ ?_
    have hfullA : ((distRankDeficient N k 10 ε).map g) A =
        (∫⁻ v in E, μ_v v A ∂σ) + (∫⁻ v in Eᶜ, μ_v v A ∂σ) := by
      rw [hmix_apply A hA, ← lintegral_add_compl _ hE_meas]
    have hμEA : μ_E A = (σ E)⁻¹ * ∫⁻ v in E, μ_v v A ∂σ := hμE_apply A hA
    have hE_int_le : ∫⁻ v in E, μ_v v A ∂σ ≤ σ E := by
      calc ∫⁻ v in E, μ_v v A ∂σ ≤ ∫⁻ _v in E, 1 ∂σ :=
            setLIntegral_mono' hE_meas fun v _ ↦ prob_le_one
        _ = σ E := setLIntegral_one E
    have hEc_int_le : ∫⁻ v in Eᶜ, μ_v v A ∂σ ≤ σ Eᶜ := by
      calc ∫⁻ v in Eᶜ, μ_v v A ∂σ ≤ ∫⁻ _v in Eᶜ, 1 ∂σ :=
            setLIntegral_mono' hE_meas.compl fun v _ ↦ prob_le_one
        _ = σ Eᶜ := setLIntegral_one Eᶜ
    have hintE_ne : (∫⁻ v in E, μ_v v A ∂σ) ≠ ⊤ :=
      ne_top_of_le_ne_top hσE_top hE_int_le
    have hintEc_ne : (∫⁻ v in Eᶜ, μ_v v A ∂σ) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top σ _) hEc_int_le
    have hreal_full : ((distRankDeficient N k 10 ε).map g).real A =
        (∫⁻ v in E, μ_v v A ∂σ).toReal + (∫⁻ v in Eᶜ, μ_v v A ∂σ).toReal := by
      rw [Measure.real, hfullA, ENNReal.toReal_add hintE_ne hintEc_ne]
    have hreal_E : μ_E.real A = (σ.real E)⁻¹ * (∫⁻ v in E, μ_v v A ∂σ).toReal := by
      rw [Measure.real, hμEA, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hIc_le : (∫⁻ v in Eᶜ, μ_v v A ∂σ).toReal ≤ η := by
      calc (∫⁻ v in Eᶜ, μ_v v A ∂σ).toReal
          ≤ (σ Eᶜ).toReal := ENNReal.toReal_mono (measure_ne_top σ _) hEc_int_le
        _ ≤ (ENNReal.ofReal η).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le
        _ = η := ENNReal.toReal_ofReal hη_pos.le
    have hdiff : ((distRankDeficient N k 10 ε).map g).real A - μ_E.real A =
        (∫⁻ v in Eᶜ, μ_v v A ∂σ).toReal - (1 - σ.real E) * μ_E.real A := by
      rw [hreal_full, hreal_E]
      have : σ.real E * ((σ.real E)⁻¹ * (∫⁻ v in E, μ_v v A ∂σ).toReal) =
          (∫⁻ v in E, μ_v v A ∂σ).toReal := by
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      linarith
    rw [hdiff, abs_le]
    have hμE_nn : 0 ≤ μ_E.real A := measureReal_nonneg
    have hμE_le1 : μ_E.real A ≤ 1 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have hσE_le1 : σ.real E ≤ 1 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have h1m_nn : 0 ≤ 1 - σ.real E := by linarith
    have h1m_le : 1 - σ.real E ≤ η := by linarith
    constructor
    · nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ v in Eᶜ, μ_v v A ∂σ)]
    · nlinarith
  have hchi : ∫⁻ x : EuclideanSpace ℝ (Fin r),
      ENNReal.ofReal (f_E x ^ 2 / TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) ∂volume ≤
      ENNReal.ofReal ((50 / 49 : ℝ) ^ 2) :=
    lem_lb_tvd_chi_bound hk hε0 hθ0 hθ_lt hθ_le_100 h1mθ2 L hL hr hS_psd hS_le1 hpdf_cont hE_meas
      (by dsimp only [η] at hE_ge; linarith) f_E hf_E_nn hf_E_eq_lintegral
  have htv2 : tvDistance μ_E ((distFull N k 10 ε).map g) ≤
      (1 / 2 : ℝ) * Real.sqrt ((50 / 49 : ℝ) ^ 2 - 1) := by
    rw [hfull_law]
    have hgauss_wd : multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1 =
        volume.withDensity fun x ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal 0 1 x) := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
      congr 1; ext x; exact congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 1) x
    exact tvDistance_withDensity_le_half_sqrt hf_E_meas
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1)
      hf_E_nn (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 x)
      rfl hgauss_wd (by norm_num) hchi
  have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt ((50 / 49 : ℝ) ^ 2 - 1) ≤ 103 / 1000 := by
    have hsq : (50 / 49 : ℝ) ^ 2 - 1 ≤ (206 / 1000 : ℝ) ^ 2 := by norm_num
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num)] at h1
    linarith
  have htri := tvDistance_triangle ((distRankDeficient N k 10 ε).map g) μ_E
    ((distFull N k 10 ε).map g)
  have hnum : η + (103 / 1000 : ℝ) ≤ 1 / 8 := by dsimp [η]; norm_num
  calc tvDistance ((distRankDeficient N k 10 ε).map g) ((distFull N k 10 ε).map g)
      ≤ tvDistance ((distRankDeficient N k 10 ε).map g) μ_E +
          tvDistance μ_E ((distFull N k 10 ε).map g) := htri
    _ ≤ η + (103 / 1000 : ℝ) := add_le_add htv1 (htv2.trans hsqrt_le)
    _ ≤ 1 / 8 := hnum

/-- Explicit-constant form of Lemma 3.2 (`c₁ = 1 / 450000000`). -/
theorem lem_lb_tvd_explicit {N k s : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (S : Matrix (Fin s) (Fin N × Fin k) ℝ)
    (hs : (s : ℝ) ≤ (450000000 : ℝ)⁻¹ * (k : ℝ) ^ 2 / ε ^ 2) :
    tvDistance ((distRankDeficient N k 10 ε).map (sketchApply S))
      ((distFull N k 10 ε).map (sketchApply S)) ≤ 1 / 8 := by
  have : NeZero k := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, by omega⟩) h; simp at this
  let T : EuclideanSpace ℝ (Fin k × Fin N) →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun x a ↦ ∑ p : Fin k × Fin N, S a (p.2, p.1) * x p
      map_add' := fun x y ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext a
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring }
  have hT_eq : ∀ M : Matrix (Fin N) (Fin k) ℝ,
      sketchApply S M = T (WithLp.toLp 2 M.vec) := by
    intro M; ext a
    simp only [sketchApply_apply, T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vec]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k × Fin N)) := (LinearMap.ker T)ᗮ
  let r : ℕ := Module.finrank ℝ V
  have hr_le : r ≤ s := by
    have h1 : Module.finrank ℝ (LinearMap.ker T) + r =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin k × Fin N)) :=
      Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have h3 : Module.finrank ℝ (LinearMap.range T) ≤ s := by
      calc Module.finrank ℝ (LinearMap.range T)
          ≤ Module.finrank ℝ (Fin s → ℝ) := Submodule.finrank_le _
        _ = s := by simp
    omega
  let b : OrthonormalBasis (Fin r) ℝ V := stdOrthonormalBasis ℝ V
  let L : Matrix (Fin r) (Fin k × Fin N) ℝ :=
    Matrix.of fun a p ↦ (b a : EuclideanSpace ℝ (Fin k × Fin N)) p
  have hL : L * Lᵀ = 1 := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, L, Matrix.of_apply]
    have hinner : ∑ p : Fin k × Fin N,
        (b a : EuclideanSpace ℝ (Fin k × Fin N)) p * (b c : EuclideanSpace ℝ (Fin k × Fin N)) p =
        ⟪b a, b c⟫ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal a c]
  let Φ : EuclideanSpace ℝ (Fin r) → (Fin s → ℝ) :=
    fun y ↦ T (∑ a : Fin r, y a • (b a : EuclideanSpace ℝ (Fin k × Fin N)))
  have hΦ_meas : Measurable Φ := by
    have hcont : Continuous Φ := by
      rw [continuous_pi_iff]; intro i
      simp only [Φ, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact hcont.measurable
  have hfactor : ∀ M : Matrix (Fin N) (Fin k) ℝ,
      sketchApply S M = Φ (L.toEuclideanLin (WithLp.toLp 2 M.vec)) := by
    intro M
    rw [hT_eq M]
    let x : EuclideanSpace ℝ (Fin k × Fin N) := WithLp.toLp 2 M.vec
    let projV : EuclideanSpace ℝ (Fin k × Fin N) :=
      ∑ a : Fin r, (L.toEuclideanLin x a) • (b a : EuclideanSpace ℝ (Fin k × Fin N))
    have hcoord : ∀ a : Fin r,
        L.toEuclideanLin x a = ⟪(b a : EuclideanSpace ℝ (Fin k × Fin N)), x⟫ := by
      intro a
      rw [PiLp.inner_apply]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, L,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hmem_orth : x - projV ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_rep : w =
          ∑ a : Fin r, ⟪b a, (⟨w, hw⟩ : V)⟫ • (b a : EuclideanSpace ℝ (Fin k × Fin N)) := by
        have h := congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)
        simpa using h.symm
      rw [hw_rep, sum_inner]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [real_inner_smul_left]
      have hba : ⟪(b a : EuclideanSpace ℝ (Fin k × Fin N)), x - projV⟫ = 0 := by
        rw [inner_sub_right, inner_sum]
        have hsum_proj : ∑ c : Fin r, ⟪(b a : EuclideanSpace ℝ (Fin k × Fin N)),
            (L.toEuclideanLin x c) • (b c : EuclideanSpace ℝ (Fin k × Fin N))⟫ =
            L.toEuclideanLin x a := by
          simp_rw [real_inner_smul_right]
          have horth : ∀ c : Fin r, ⟪(b a : EuclideanSpace ℝ (Fin k × Fin N)),
              (b c : EuclideanSpace ℝ (Fin k × Fin N))⟫ = if a = c then 1 else 0 := fun c ↦ by
            have := orthonormal_iff_ite.mp b.orthonormal a c
            simpa [Submodule.coe_inner] using this
          simp [horth]
        rw [hsum_proj, hcoord a, sub_self]
      rw [hba, mul_zero]
    have hker : x - projV ∈ LinearMap.ker T := by
      simpa [V, Submodule.orthogonal_orthogonal] using hmem_orth
    have hsub0 : T x - T projV = 0 := by rw [← map_sub]; exact LinearMap.mem_ker.mp hker
    exact sub_eq_zero.mp hsub0
  have hcomp : sketchApply S = Φ ∘ (fun M : Matrix (Fin N) (Fin k) ℝ ↦
      L.toEuclideanLin (WithLp.toLp 2 M.vec)) := funext hfactor
  have hf_meas : Measurable (fun M : Matrix (Fin N) (Fin k) ℝ ↦
      L.toEuclideanLin (WithLp.toLp 2 M.vec)) :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp measurable_toLp_vec
  rw [hcomp, ← Measure.map_map hΦ_meas hf_meas, ← Measure.map_map hΦ_meas hf_meas]
  refine (tvDistance_map_le hΦ_meas).trans ?_
  have hr_bound : (450000000 : ℝ) * ε ^ 2 * (r : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hr_real : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hr_le
    have hs' : (450000000 : ℝ) * ε ^ 2 * (s : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 450000000 * ε ^ 2)
      have h2 : 450000000 * ε ^ 2 * ((450000000 : ℝ)⁻¹ * (k : ℝ) ^ 2 / ε ^ 2) = (k : ℝ) ^ 2 := by
        field_simp [hε0.ne']
      linarith
    nlinarith
  exact lem_lb_tvd_orthonormal hk hε0 hε1 L hL hr_bound

/-- **Lemma 3.2** (`lem:lb_tvd`, repaired with independent `v ~ Unif(S^{k-1})`):
There exists an absolute constant `c₁ > 0` such that for all `N : ℕ`, `k ≥ 2`, `0 < ε ≤ 1/3`,
and any deterministic linear sketch `S : Matrix (Fin s) (Fin N × Fin k) ℝ` with
`s ≤ c₁ * k^2 / ε^2`,
  the total variation distance between `S(D̃₁)` and `S(D₂)` is at most `1 / 8`. -/
theorem lem_lb_tvd :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {N k s : ℕ}, 2 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
        ∀ (S : Matrix (Fin s) (Fin N × Fin k) ℝ),
          (s : ℝ) ≤ c₁ * (k : ℝ) ^ 2 / ε ^ 2 →
          tvDistance ((distRankDeficient N k 10 ε).map (sketchApply S))
            ((distFull N k 10 ε).map (sketchApply S)) ≤ 1 / 8 :=
  ⟨(450000000 : ℝ)⁻¹, by positivity,
    fun {_ _ _} hk {_} hε0 hε1 S hs ↦ lem_lb_tvd_explicit hk hε0 hε1 S hs⟩

end Papers.arxiv_2408_08494
