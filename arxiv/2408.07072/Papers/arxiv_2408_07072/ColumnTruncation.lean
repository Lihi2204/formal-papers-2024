module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import Papers.arxiv_2408_07072.Defs
public import Papers.arxiv_2408_07072.MatrixExpIdentities

import PaperLib.Geometry.Riemannian.StiefelGeodesic
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2408_07072.Equivalence
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Column-Truncation Monotonicity and Odd-$p$ Upper Bound on $m_\beta$

Formalizes Section 5.2 of `Bounds on the geodesic distances on the Stiefel manifold for a family of
Riemannian metrics` (`arXiv:2408.07072v3`), including:

* **Column truncation (`truncCols`, `toMatrix_truncCols`, `contMDiff_truncCols`)**: projection
  $\mathrm{St}(n, p + 1) \to \mathrm{St}(n, p)$ dropping the final orthonormal column via right
  multiplication by $I_{(p+1) \times p}$.
* **Theorem 5.7 (`thm_increasingdist_edist`, `thm_increasingdist_of_joined`,
  `thm_increasingdist`, `erratum_thm_increasingdist_beta_lt_half`)**: non-expansion of
  $d_\beta$ under column truncation for $\beta \ge 1/2$, and sharpness of $\beta = 1/2$ on
  $\mathrm{St}(3, 2)$.
* **Theorem 5.8 (`thm_upperboundonthelowerbound`)**: analytic upper bound
  $m_\beta(\delta) \le w_\beta(\delta)$ for odd $p < n$, $\beta \in [1/2, 1]$, and
  $\delta \in [0, 2\sqrt{p}]$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 5.2 (`\label{thm:increasingdist}`, `\label{thm:upperboundonthelowerbound}`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Manifold Topology

noncomputable section

/-! ### 1. Column truncation $\mathrm{St}(n, p + 1) \to \mathrm{St}(n, p)$ -/

/-- Truncate the final column of a Stiefel frame $U \in \mathrm{St}(n, p + 1)$ to obtain
$U_{1:p} = U I_{(p+1) \times p} \in \mathrm{St}(n, p)$. -/
def truncCols {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  Stiefel.ofMatrix (Stiefel.toMatrix U * rectId (p + 1) p) <| by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, Stiefel.transpose_toMatrix_mul_self U,
      Matrix.one_mul, transpose_rectId_mul_self (Nat.le_succ p)]

theorem truncCols_def {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)) :
    truncCols U = Stiefel.ofMatrix (Stiefel.toMatrix U * rectId (p + 1) p)
      (by
        rw [Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, Stiefel.transpose_toMatrix_mul_self U,
          Matrix.one_mul, transpose_rectId_mul_self (Nat.le_succ p)]) := by
  rfl

@[simp]
theorem toMatrix_truncCols {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)) :
    Stiefel.toMatrix (truncCols U) = Stiefel.toMatrix U * rectId (p + 1) p :=
  Stiefel.toMatrix_ofMatrix _ _

section
open scoped Stiefel

private def mulRectIdCLM (n p : ℕ) :
    Matrix (Fin n) (Fin (p + 1)) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M * rectId (p + 1) p
      map_add' := fun X Y ↦ Matrix.add_mul X Y (rectId (p + 1) p)
      map_smul' := fun c X ↦ Matrix.smul_mul c X (rectId (p + 1) p) }
    ‖rectId (p + 1) p‖ fun M ↦ by
      simpa [mul_comm] using Matrix.frobenius_norm_mul M (rectId (p + 1) p)

/-- Smoothness of column truncation $\mathrm{St}(n, p + 1) \to \mathrm{St}(n, p)$. -/
theorem contMDiff_truncCols {n p : ℕ} {r : ℕ∞ω} :
    ContMDiff (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) (p + 1))
      (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) r
      (truncCols (n := n) (p := p)) :=
  Stiefel.codRestrict_stiefel_of_matrix
    ((mulRectIdCLM n p).contDiff.contMDiff.comp
      (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p + 1) (r := r)))
    fun U ↦ by
      dsimp [mulRectIdCLM]
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Stiefel.toMatrix U)ᵀ, Stiefel.transpose_toMatrix_mul_self U,
        Matrix.one_mul, transpose_rectId_mul_self (Nat.le_succ p)]

end

/-! ### 2. Non-expansion of $d_\beta$ under column truncation (Theorem 5.7) -/

private lemma frobenius_norm_sq_eq_trace {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_eq_sum_sq {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

private lemma frobenius_norm_sq_mul_left_of_stiefel {m k l : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    {W : Matrix m k ℝ} (hW : Wᵀ * W = 1) (X : Matrix k l ℝ) : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, hW, Matrix.mul_one]

private lemma norm_sq_transpose_mul_le_of_stiefel {n p k : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (X : Matrix (Fin n) (Fin k) ℝ) :
    ‖Uᵀ * X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖(1 - U * Uᵀ) * X‖ ^ 2 := sq_nonneg _
  have h1 : ‖(1 - U * Uᵀ) * X‖ ^ 2 = (((1 - U * Uᵀ) * X)ᵀ * ((1 - U * Uᵀ) * X)).trace :=
    frobenius_norm_sq_eq_trace _
  have h2 : ‖Uᵀ * X‖ ^ 2 = ((Uᵀ * X)ᵀ * (Uᵀ * X)).trace := frobenius_norm_sq_eq_trace _
  have h3 : ‖X‖ ^ 2 = (Xᵀ * X).trace := frobenius_norm_sq_eq_trace _
  have hmat : ((1 - U * Uᵀ) * X)ᵀ * ((1 - U * Uᵀ) * X) + (Uᵀ * X)ᵀ * (Uᵀ * X) = Xᵀ * X := by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hP' : Xᵀ * (U * (Uᵀ * (U * (Uᵀ * X)))) = Xᵀ * (U * (Uᵀ * X)) := by
      calc Xᵀ * (U * (Uᵀ * (U * (Uᵀ * X))))
          = Xᵀ * (U * (Uᵀ * U) * (Uᵀ * X)) := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * (U * (Uᵀ * X)) := by rw [hU, Matrix.mul_one]
    rw [hP']
    abel
  have htr := congrArg Matrix.trace hmat
  rw [Matrix.trace_add, ← h1, ← h2, ← h3] at htr
  linarith

private lemma mul_rectId_succ_apply {ι : Type*} {p : ℕ} (M : Matrix ι (Fin (p + 1)) ℝ)
    (i : ι) (j : Fin p) : (M * rectId (p + 1) p) i j = M i j.castSucc := by
  rw [mul_rectId_apply, dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt j.is_lt))]
  rfl

private lemma transpose_rectId_mul_succ_apply {ι : Type*} {p : ℕ}
    (M : Matrix (Fin (p + 1)) ι ℝ) (i : Fin p) (j : ι) :
    ((rectId (p + 1) p)ᵀ * M) i j = M i.castSucc j := by
  rw [transpose_rectId, rectId_mul_apply,
    dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt i.is_lt))]
  rfl

private lemma betaAmbientBilin_trunc_le {n p : ℕ} {β : ℝ} (hβ : 1 / 2 ≤ β)
    {U V : Matrix (Fin n) (Fin (p + 1)) ℝ} (hU : Uᵀ * U = 1) (hUV : Uᵀ * V + Vᵀ * U = 0) :
    Stiefel.betaAmbientBilin (Fin n) p β (U * rectId (p + 1) p) (V * rectId (p + 1) p)
        (V * rectId (p + 1) p) ≤
      Stiefel.betaAmbientBilin (Fin n) (p + 1) β U V V := by
  let J := rectId (p + 1) p
  let U₁ := U * J
  let V₁ := V * J
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    dsimp only [U₁, J]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
      transpose_rectId_mul_self (Nat.le_succ p)]
  rw [Stiefel.betaAmbientBilin_self_eq β hU₁, Stiefel.betaAmbientBilin_self_eq β hU]
  have hsplit₁ := Stiefel.norm_sq_eq_vertical_add_horizontal hU₁ V₁
  change ‖U₁ᵀ * V₁‖ ^ 2 + ‖(1 - U₁ * U₁ᵀ) * V₁‖ ^ 2 = ‖V₁‖ ^ 2 at hsplit₁
  have hsplit := Stiefel.norm_sq_eq_vertical_add_horizontal hU V
  change ‖Uᵀ * V‖ ^ 2 + ‖(1 - U * Uᵀ) * V‖ ^ 2 = ‖V‖ ^ 2 at hsplit
  let v : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ V i (Fin.last p)
  have hV_norm : ‖V‖ ^ 2 = ‖V₁‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp [V₁, J, v, mul_rectId_succ_apply]
  let A := Uᵀ * V
  have hA_skew : Aᵀ = -A := by
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hUV
  have hA_last_diag : A (Fin.last p) (Fin.last p) = 0 := by
    have h := congr_fun (congr_fun hA_skew (Fin.last p)) (Fin.last p)
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hA_last_row (j : Fin p) :
      A (Fin.last p) j.castSucc = -A j.castSucc (Fin.last p) := by
    have h := congr_fun (congr_fun hA_skew j.castSucc) (Fin.last p)
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact h
  have hU₁V₁ : U₁ᵀ * V₁ = Jᵀ * A * J := by
    dsimp only [U₁, V₁, A]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hA_col_last (a : Fin p) :
      A a.castSucc (Fin.last p) = (U₁ᵀ * v) a 0 := by
    dsimp only [A, U₁, J, v]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, mul_rectId_succ_apply]
    rfl
  have hA_norm : ‖A‖ ^ 2 = ‖U₁ᵀ * V₁‖ ^ 2 + 2 * ‖U₁ᵀ * v‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, hU₁V₁, frobenius_norm_sq_eq_sum_sq,
      frobenius_norm_sq_eq_sum_sq]
    simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    have hdiag : ∀ a b : Fin p, (Jᵀ * A * J) a b = A a.castSucc b.castSucc := fun a b ↦ by
      dsimp only [J]
      rw [mul_rectId_succ_apply, transpose_rectId_mul_succ_apply]
    have hsum1 : (∑ i : Fin p, ∑ j : Fin p, (Jᵀ * A * J) i j ^ 2) =
        ∑ i : Fin p, ∑ j : Fin p, A i.castSucc j.castSucc ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdiag i j]
    have hsum2 : (∑ i : Fin p, A (Fin.last p) i.castSucc ^ 2) =
        ∑ i : Fin p, (U₁ᵀ * v) i 0 ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hA_last_row i, neg_sq, hA_col_last i]
    have hsum3 : (∑ i : Fin p, A i.castSucc (Fin.last p) ^ 2) =
        ∑ i : Fin p, (U₁ᵀ * v) i 0 ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hA_col_last i]
    rw [hsum1, hsum2, hsum3, hA_last_diag]
    have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
    simp only [Fin.sum_univ_zero, hlast0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [Finset.sum_const, smul_zero]
    ring
  have hv_proj : ‖U₁ᵀ * v‖ ^ 2 ≤ ‖v‖ ^ 2 := norm_sq_transpose_mul_le_of_stiefel hU₁ v
  have hv_nonneg : 0 ≤ ‖U₁ᵀ * v‖ ^ 2 := sq_nonneg _
  change β * ‖U₁ᵀ * V₁‖ ^ 2 + ‖(1 - U₁ * U₁ᵀ) * V₁‖ ^ 2 ≤
    β * ‖A‖ ^ 2 + ‖(1 - U * Uᵀ) * V‖ ^ 2
  nlinarith

private lemma betaPathELength_truncCols_le {n p : ℕ} {β : ℝ} (hβ : 1 / 2 ≤ β)
    {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) (p + 1)) 1
      γ (Icc 0 1)) :
    have hβ0 : 0 < β := by linarith
    Stiefel.betaPathELength (Fin n) p β hβ0 (truncCols ∘ γ) 0 1 ≤
      Stiefel.betaPathELength (Fin n) (p + 1) β hβ0 γ 0 1 := by
  intro hβ0
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin (p + 1)) ℝ
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  let I₁ := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p
  let I₂ := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) (p + 1)
  let γ₁ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := truncCols ∘ γ
  have hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I₁ 1 γ₁ (Icc 0 1) :=
    contMDiff_truncCols.comp_contMDiffOn hγ
  let γW : ℝ → Stiefel.WithBetaMetric (Fin n) (p + 1) β hβ0 :=
    fun t ↦ Stiefel.toWithBeta hβ0 (γ t)
  let γ₁W : ℝ → Stiefel.WithBetaMetric (Fin n) p β hβ0 :=
    fun t ↦ Stiefel.toWithBeta hβ0 (γ₁ t)
  have hγW : ContMDiffOn 𝓘(ℝ, ℝ) I₂ 1 γW (Icc 0 1) := by
    simp_rw [γW, Stiefel.toWithBeta_def]
    exact (TauCeti.WithMetric.contMDiff_toWithMetric
      (g := Stiefel.betaMetric (Fin n) (p + 1) β hβ0)).comp_contMDiffOn hγ
  have hγ₁W : ContMDiffOn 𝓘(ℝ, ℝ) I₁ 1 γ₁W (Icc 0 1) := by
    simp_rw [γ₁W, Stiefel.toWithBeta_def]
    exact (TauCeti.WithMetric.contMDiff_toWithMetric
      (g := Stiefel.betaMetric (Fin n) p β hβ0)).comp_contMDiffOn hγ₁
  rw [Stiefel.betaPathELength_def, Stiefel.betaPathELength_def,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall ?_)
  intro t ht
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hγWAt : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γW t :=
    (hγW.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hγ₁WAt : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁W t :=
    (hγ₁W.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
  have hd : deriv (Stiefel.toMatrix ∘ γ) t =
      Stiefel.withBetaTangentToMatrix (γW t) (mfderiv 𝓘(ℝ, ℝ) I₂ γW t 1) := by
    have hc := TauCeti.Manifold.hasDerivAt_comp_curve
      (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p + 1) (r := 1)).comp
        TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγWAt)
    rw [TauCeti.Manifold.curveVelocity_apply] at hc
    have hcomp_eq : (Stiefel.toMatrix ∘ TauCeti.WithMetric.ofWithMetric) ∘ γW =
        Stiefel.toMatrix ∘ γ := funext fun s ↦ by
      simp [γW, Stiefel.ofWithMetric_toWithBeta]
    rw [hcomp_eq] at hc
    rw [Stiefel.withBetaTangentToMatrix_eq_mvfderiv]
    exact hc.deriv
  have hd₁ : deriv (Stiefel.toMatrix ∘ γ₁) t =
      Stiefel.withBetaTangentToMatrix (γ₁W t) (mfderiv 𝓘(ℝ, ℝ) I₁ γ₁W t 1) := by
    have hc := TauCeti.Manifold.hasDerivAt_comp_curve
      (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).comp
        TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ₁WAt)
    rw [TauCeti.Manifold.curveVelocity_apply] at hc
    have hcomp_eq : (Stiefel.toMatrix ∘ TauCeti.WithMetric.ofWithMetric) ∘ γ₁W =
        Stiefel.toMatrix ∘ γ₁ := funext fun s ↦ by
      simp [γ₁W, Stiefel.ofWithMetric_toWithBeta]
    rw [hcomp_eq] at hc
    rw [Stiefel.withBetaTangentToMatrix_eq_mvfderiv]
    exact hc.deriv
  have hd_rel : deriv (Stiefel.toMatrix ∘ γ₁) t =
      deriv (Stiefel.toMatrix ∘ γ) t * rectId (p + 1) p := by
    have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin (p + 1)) ℝ) 1
        (Stiefel.toMatrix ∘ γ) t :=
      (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p + 1) (r := 1)).contMDiffAt.comp t
        (hγ.contMDiffAt hnhds)
    have hdiff : DifferentiableAt ℝ (Stiefel.toMatrix ∘ γ) t :=
      (hm.mdifferentiableAt one_ne_zero).differentiableAt
    have hcomp :=
      ((mulRectIdCLM n p).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ toMatrix_truncCols (γ s))
    exact hcomp.deriv
  have hUV : (Stiefel.toMatrix (γ t))ᵀ * deriv (Stiefel.toMatrix ∘ γ) t +
      (deriv (Stiefel.toMatrix ∘ γ) t)ᵀ * Stiefel.toMatrix (γ t) = 0 := by
    have hex : ∃ v, Stiefel.withBetaTangentToMatrix (γW t) v = deriv (Stiefel.toMatrix ∘ γ) t :=
      ⟨mfderiv 𝓘(ℝ, ℝ) I₂ γW t 1, hd.symm⟩
    have hmem := (Stiefel.mem_range_withBetaTangentToMatrix_iff (x := γW t)).mp hex
    simpa only [γW, Stiefel.ofWithMetric_toWithBeta] using hmem
  have hn₂ : ‖mfderiv 𝓘(ℝ, ℝ) I₂ γW t 1‖ =
      Real.sqrt (Stiefel.betaAmbientBilin (Fin n) (p + 1) β
        (Stiefel.toMatrix (γ t)) (deriv (Stiefel.toMatrix ∘ γ) t)
        (deriv (Stiefel.toMatrix ∘ γ) t)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      Stiefel.inner_withBetaMetric, ← hd]
    simp only [γW, Stiefel.ofWithMetric_toWithBeta]
  have hn₁ : ‖mfderiv 𝓘(ℝ, ℝ) I₁ γ₁W t 1‖ =
      Real.sqrt (Stiefel.betaAmbientBilin (Fin n) p β
        (Stiefel.toMatrix (γ t) * rectId (p + 1) p)
        (deriv (Stiefel.toMatrix ∘ γ) t * rectId (p + 1) p)
        (deriv (Stiefel.toMatrix ∘ γ) t * rectId (p + 1) p)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      Stiefel.inner_withBetaMetric, ← hd₁, hd_rel]
    simp only [γ₁W, γ₁, Function.comp_apply, Stiefel.ofWithMetric_toWithBeta, toMatrix_truncCols]
  rw [← ofReal_norm, ← ofReal_norm, hn₁, hn₂]
  exact ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_sqrt
      (betaAmbientBilin_trunc_le hβ (Stiefel.transpose_toMatrix_mul_self (γ t)) hUV))

/-- **Theorem 5.7 (`\label{thm:increasingdist}`), extended distance.**
For $\beta \ge 1/2$, $p \ge 1$, and all $U, \tilde{U} \in \mathrm{St}(n, p + 1)$, truncating the
final column does not increase the extended $\beta$-geodesic distance:
$d_\beta^{\mathrm{ext}}(U_{1:p}, \tilde{U}_{1:p}) \le d_\beta^{\mathrm{ext}}(U, \tilde{U})$. -/
theorem thm_increasingdist_edist {n p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 1 / 2 ≤ β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)) :
    Stiefel.betaEDist (Fin n) p β (by linarith) (truncCols U) (truncCols Ũ) ≤
      Stiefel.betaEDist (Fin n) (p + 1) β (by linarith) U Ũ := by
  have _ := hp
  have hβ0 : 0 < β := by linarith
  by_cases hfin : Stiefel.betaEDist (Fin n) (p + 1) β hβ0 U Ũ < ⊤
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : Stiefel.betaEDist (Fin n) (p + 1) β hβ0 U Ũ <
        Stiefel.betaEDist (Fin n) (p + 1) β hβ0 U Ũ + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
    rw [Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def] at hlt
    obtain ⟨γW, h0W, h1W, hγW, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
    let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1) :=
      fun t ↦ (γW t).ofWithMetric
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) (p + 1)) 1
        γ (Icc 0 1) :=
      TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγW
    have h0 : γ 0 = U := by
      simpa [γ, Stiefel.toWithBeta_def] using congrArg TauCeti.WithMetric.ofWithMetric h0W
    have h1 : γ 1 = Ũ := by
      simpa [γ, Stiefel.toWithBeta_def] using congrArg TauCeti.WithMetric.ofWithMetric h1W
    have hlen' : Stiefel.betaPathELength (Fin n) (p + 1) β hβ0 γ 0 1 <
        Stiefel.betaEDist (Fin n) (p + 1) β hβ0 U Ũ + (ε : ℝ≥0∞) := by
      rw [Stiefel.betaPathELength_def]
      have heq : (fun t ↦ Stiefel.toWithBeta hβ0 (γ t)) = γW := funext fun t ↦ by
        dsimp [γ]
        rw [← Stiefel.ofWithBeta_def, Stiefel.toWithBeta_ofWithBeta]
      rw [heq, Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def]
      exact hlen
    exact (Stiefel.betaEDist_le_betaPathELength hβ0
      (contMDiff_truncCols.comp_contMDiffOn hγ) (congrArg truncCols h0)
        (congrArg truncCols h1)).trans
      ((betaPathELength_truncCols_le hβ hγ).trans hlen'.le)
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top

/-- **Theorem 5.7 (`\label{thm:increasingdist}`), joined pairs.**
For $\beta \ge 1/2$, $p \ge 1$, and any joined pair $U, \tilde{U} \in \mathrm{St}(n, p + 1)$,
$d_\beta(U_{1:p}, \tilde{U}_{1:p}) \le d_\beta(U, \tilde{U})$. -/
theorem thm_increasingdist_of_joined {n p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 1 / 2 ≤ β)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)} (hJ : Joined U Ũ) :
    Stiefel.betaDist (Fin n) p β (by linarith) (truncCols U) (truncCols Ũ) ≤
      Stiefel.betaDist (Fin n) (p + 1) β (by linarith) U Ũ := by
  have hβ0 : 0 < β := by linarith
  have hfin : Stiefel.betaEDist (Fin n) (p + 1) β hβ0 U Ũ ≠ ⊤ :=
    (Stiefel.betaEDist_lt_top_of_joined hβ0 hJ).ne
  rw [Stiefel.betaDist_def, Stiefel.betaDist_def]
  exact ENNReal.toReal_mono hfin (thm_increasingdist_edist hp hβ U Ũ)

/-- **Theorem 5.7 (`\label{thm:increasingdist}`).**
For $\beta \ge 1/2$, $1 \le p$, and $p + 1 < n$, truncating the final column does not increase
the $\beta$-geodesic distance: $d_\beta(U_{1:p}, \tilde{U}_{1:p}) \le d_\beta(U, \tilde{U})$ for
all $U, \tilde{U} \in \mathrm{St}(n, p + 1)$. -/
theorem thm_increasingdist {n p : ℕ} (hp : 1 ≤ p) (hpn : p + 1 < n) {β : ℝ} (hβ : 1 / 2 ≤ β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1)) :
    Stiefel.betaDist (Fin n) p β (by linarith) (truncCols U) (truncCols Ũ) ≤
      Stiefel.betaDist (Fin n) (p + 1) β (by linarith) U Ũ := by
  let _ := Stiefel.pathConnectedSpace_stiefel_euclidean hpn
  exact thm_increasingdist_of_joined hp hβ (PathConnectedSpace.joined U Ũ)

/-! ### 3. Sharpness of $\beta \ge 1/2$ in Theorem 5.7 -/

private lemma betaAmbientBilin_fin_one_eq_one {n : ℕ} (β : ℝ)
    {U V : Matrix (Fin n) (Fin 1) ℝ} (hU : Uᵀ * U = 1) (hUV : Uᵀ * V + Vᵀ * U = 0) :
    Stiefel.betaAmbientBilin (Fin n) 1 β U V V =
      Stiefel.betaAmbientBilin (Fin n) 1 1 U V V := by
  have h0 : Uᵀ * V = 0 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    have h := congr_fun (congr_fun hUV 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.zero_apply, mul_comm] at h ⊢
    linarith
  rw [Stiefel.betaAmbientBilin_self_eq β hU, Stiefel.betaAmbientBilin_self_eq 1 hU, h0]
  simp

private lemma euclideanDist_fin_one_le_betaDist {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (u ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1) :
    euclideanDist n 1 u ũ ≤ Stiefel.betaDist (Fin n) 1 β hβ u ũ := by
  by_cases hfin : Stiefel.betaEDist (Fin n) 1 β hβ u ũ < ⊤
  · have hed : euclideanEDist n 1 u ũ ≤ Stiefel.betaEDist (Fin n) 1 β hβ u ũ := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt : Stiefel.betaEDist (Fin n) 1 β hβ u ũ <
          Stiefel.betaEDist (Fin n) 1 β hβ u ũ + (ε : ℝ≥0∞) :=
        ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hε).ne'
      rw [Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def] at hlt
      obtain ⟨γW, h0W, h1W, hγW, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
      let I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) 1
      let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) 1 := fun t ↦ (γW t).ofWithMetric
      have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
        TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγW
      let γ₁ : ℝ → Stiefel.WithBetaMetric (Fin n) 1 1 zero_lt_one :=
        fun t ↦ Stiefel.toWithBeta zero_lt_one (γ t)
      have hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ₁ (Icc 0 1) := by
        simp_rw [γ₁, Stiefel.toWithBeta_def]
        exact (TauCeti.WithMetric.contMDiff_toWithMetric
          (g := Stiefel.betaMetric (Fin n) 1 1 zero_lt_one)).comp_contMDiffOn hγ
      rw [euclideanEDist_def, Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def]
      refine (Manifold.riemannianEDist_le_pathELength hγ₁
        (by simpa [γ₁, γ,
          Stiefel.toWithBeta_def] using congrArg TauCeti.WithMetric.ofWithMetric h0W)
        (by simpa [γ₁, γ,
          Stiefel.toWithBeta_def] using congrArg TauCeti.WithMetric.ofWithMetric h1W)
        zero_le_one).trans ?_
      have hpath : Manifold.pathELength I γ₁ 0 1 ≤ Manifold.pathELength I γW 0 1 := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo
          (Filter.Eventually.of_forall ?_)
        intro t ht
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
          Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
        have hm₁ := (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := 1) (r := 1)).comp
          (TauCeti.WithMetric.contMDiff_ofWithMetric
            (g := Stiefel.betaMetric (Fin n) 1 1 zero_lt_one))).mdifferentiableAt one_ne_zero
            (x := γ₁ t))
        have hm₂ := (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := 1) (r := 1)).comp
          (TauCeti.WithMetric.contMDiff_ofWithMetric
            (g := Stiefel.betaMetric (Fin n) 1 β hβ))).mdifferentiableAt one_ne_zero
            (x := γW t))
        have hd₁ := TauCeti.Manifold.hasDerivAt_comp_curve hm₁
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity
            ((hγ₁.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
        have hd₂ := TauCeti.Manifold.hasDerivAt_comp_curve hm₂
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity
            ((hγW.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
        have hcomp_eq : (Stiefel.toMatrix ∘ TauCeti.WithMetric.ofWithMetric) ∘ γ₁ =
            Stiefel.toMatrix ∘ γ := funext fun s ↦ by
          simp [γ₁, γ, Stiefel.ofWithMetric_toWithBeta]
        have hcomp_eq₂ : (Stiefel.toMatrix ∘ TauCeti.WithMetric.ofWithMetric) ∘ γW =
            Stiefel.toMatrix ∘ γ := rfl
        have hderiv_eq : deriv (Stiefel.toMatrix ∘ γ) t =
            Stiefel.withBetaTangentToMatrix (γW t) (mfderiv 𝓘(ℝ, ℝ) I γW t 1) := by
          rw [TauCeti.Manifold.curveVelocity_apply, hcomp_eq₂] at hd₂
          rw [Stiefel.withBetaTangentToMatrix_eq_mvfderiv]
          exact hd₂.deriv
        have hderiv₁_eq : deriv (Stiefel.toMatrix ∘ γ) t =
            Stiefel.withBetaTangentToMatrix (γ₁ t) (mfderiv 𝓘(ℝ, ℝ) I γ₁ t 1) := by
          rw [TauCeti.Manifold.curveVelocity_apply, hcomp_eq] at hd₁
          rw [Stiefel.withBetaTangentToMatrix_eq_mvfderiv]
          exact hd₁.deriv
        have hUV : (Stiefel.toMatrix (γ t))ᵀ * deriv (Stiefel.toMatrix ∘ γ) t +
            (deriv (Stiefel.toMatrix ∘ γ) t)ᵀ * Stiefel.toMatrix (γ t) = 0 := by
          have hmem := (Stiefel.mem_range_withBetaTangentToMatrix_iff (x := γW t)).mp
            ⟨mfderiv 𝓘(ℝ, ℝ) I γW t 1, hderiv_eq.symm⟩
          simpa only [γ, Stiefel.ofWithMetric_toWithBeta] using hmem
        rw [← ofReal_norm, ← ofReal_norm, ← Real.sqrt_sq (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, Stiefel.inner_withBetaMetric, ← hderiv₁_eq,
          ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          Stiefel.inner_withBetaMetric, ← hderiv_eq]
        simp only [γ₁, γ, Stiefel.ofWithMetric_toWithBeta]
        rw [betaAmbientBilin_fin_one_eq_one β (Stiefel.transpose_toMatrix_mul_self (γ t)) hUV]
      refine hpath.trans ?_
      rw [Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def]
      exact hlen.le
    rw [euclideanDist_def, Stiefel.betaDist_def, Stiefel.betaDist_def, ← euclideanEDist_def]
    exact ENNReal.toReal_mono hfin.ne hed
  · have hnotJ : ¬ Joined u ũ := fun hJ ↦ hfin (Stiefel.betaEDist_lt_top_of_joined hβ hJ)
    have heuc_top : euclideanEDist n 1 u ũ = ⊤ := by
      rw [euclideanEDist_def, ← top_le_iff]
      exact not_lt.mp fun hlt ↦ hnotJ (Stiefel.joined_of_betaEDist_lt_top hlt)
    rw [euclideanDist_def, Stiefel.betaDist_def, ← euclideanEDist_def, heuc_top, ENNReal.toReal_top]
    exact Stiefel.betaDist_nonneg hβ u ũ

private lemma pi_mul_sqrt_le_euclideanDist_negStiefel {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Real.pi * Real.sqrt (p : ℝ) ≤ euclideanDist n p U (negStiefel U) := by
  have hnp : 2 ≤ n * p := by nlinarith
  have hk : 1 ≤ n * p - 1 := by omega
  have hnp_eq : n * p = (n * p - 1) + 1 := by omega
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) =
      (n * p - 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin p) ℝ
  let L : Matrix (Fin n) (Fin p) ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n * p - 1) + 1)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hnp_eq)).toLinearIsometry.comp (vecMatLI n p)
  let r : ℝ := Real.sqrt (p : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hlift_sphere : ∀ W : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      r⁻¹ • L (Stiefel.toMatrix W) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 := fun W ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, norm_toMatrix_eq_sqrt,
      inv_mul_cancel₀ hr.ne']
  let v : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 :=
    fun W ↦ ⟨r⁻¹ • L (Stiefel.toMatrix W), hlift_sphere W⟩
  have hv_cd : ContMDiff (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (𝓡 (n * p - 1)) 1 v :=
    (((r⁻¹ • L.toContinuousLinearMap).contDiff.contMDiff).comp
      (Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1))).codRestrict_sphere
      hlift_sphere
  have hinner : ⟪(v U).1, (v (negStiefel U)).1⟫_ℝ = -1 := by
    have hv_neg : v (negStiefel U) = -v U := Subtype.ext <| by simp [v, L.map_neg, smul_neg]
    have hcoe : ((-v U : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1) :
        EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) = -(v U).1 := rfl
    rw [hv_neg, hcoe, inner_neg_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (v U).2, one_pow]
  have hed_le : ENNReal.ofReal (r * Real.pi) ≤ euclideanEDist n p U (negStiefel U) := by
    rw [ENNReal.ofReal_mul hr.le, ← Real.arccos_neg_one, ← hinner,
      ← TauCeti.Manifold.riemannianEDist_sphere_eq_arccos hk (v U) (v (negStiefel U)),
      euclideanEDist_def, Stiefel.betaEDist_def, Stiefel.toWithBeta_def, Stiefel.toWithBeta_def]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γr h0 h1 hγr ↦ ?_
    let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦ (γr t).ofWithMetric
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
        γ (Icc 0 1) :=
      TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγr
    let σ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 := fun t ↦ v (γ t)
    have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n * p - 1)) 1 σ (Icc 0 1) := hv_cd.comp_contMDiffOn hγ
    have h0' : σ 0 = v U := by simp [σ, γ, h0]
    have h1' : σ 1 = v (negStiefel U) := by simp [σ, γ, h1]
    refine (mul_le_mul_right (Manifold.riemannianEDist_le_pathELength hσ h0' h1' zero_le_one)
      (ENNReal.ofReal r)).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall ?_)
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
    have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin ((n * p - 1) + 1)))
        (n := n * p - 1) (σ t)).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity
        ((hσ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
    have hd : DifferentiableAt ℝ (Stiefel.toMatrix ∘ γ) t :=
      (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).contMDiffAt.comp t
        (hγ.contMDiffAt hnhds)).mdifferentiableAt one_ne_zero).differentiableAt
    have hderiv :
        HasDerivAt (fun s ↦ (σ s : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))))
          (r⁻¹ • L (deriv (Stiefel.toMatrix ∘ γ) t)) t := by
      simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.coe_coe,
        LinearIsometry.coe_toContinuousLinearMap] using
        (r⁻¹ • L.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hvel_norm : ‖mfderiv 𝓘(ℝ, ℝ)
        (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) γr t 1‖ =
        ‖deriv (Stiefel.toMatrix ∘ γ) t‖ := by
      have hc := TauCeti.Manifold.hasDerivAt_comp_curve
        (((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).comp
          TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity
          ((hγr.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
      have hdt : deriv (Stiefel.toMatrix ∘ γ) t =
          Stiefel.withBetaTangentToMatrix (γr t)
            (mfderiv 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) γr t 1) := by
        rw [TauCeti.Manifold.curveVelocity_apply] at hc
        rw [Stiefel.withBetaTangentToMatrix_eq_mvfderiv]
        exact hc.deriv
      rw [Stiefel.norm_withBetaMetric_one (γr t), ← hdt]
    rw [TauCeti.Manifold.curveVelocity_apply] at hcomp
    have hmv :
        mvfderiv (𝓡 (n * p - 1))
            ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n * p - 1) + 1))) 1 →
              EuclideanSpace ℝ (Fin ((n * p - 1) + 1)))
            (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (n * p - 1)) σ t 1) =
          r⁻¹ • L (deriv (Stiefel.toMatrix ∘ γ) t) := by
      convert hcomp.unique hderiv
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hr.le,
      TauCeti.norm_tangentSpace_sphere, hmv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), L.norm_map, hvel_norm, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hfin : euclideanEDist n p U (negStiefel U) ≠ ⊤ := by
    rw [euclideanEDist_def]
    exact (Stiefel.betaEDist_lt_top_of_card_gt (by simpa using hpn) zero_lt_one U _).ne
  have hreal := ENNReal.toReal_mono hfin hed_le
  rw [ENNReal.toReal_ofReal (mul_nonneg hr.le Real.pi_pos.le), euclideanEDist_def,
    ← Stiefel.betaDist_def, ← euclideanDist_def, mul_comm] at hreal
  exact hreal

private lemma hasDerivAt_matrix_of_entries {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t) :
    HasDerivAt F F' t := by
  cases nonempty_fintype m; cases nonempty_fintype n; classical
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))
  have hbasis (M : Matrix m n ℝ) : (∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ)) = M := by
    ext i₀ j₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_boole]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
      (fun habs ↦ (habs (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj])
      (fun habs ↦ (habs (Finset.mem_univ _)).elim)]
    simp
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hbasis (F s)).symm)
    |>.congr_deriv (hbasis F')

private lemma transpose_mul_blockRotG_mul_self {n p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) (θ : ℝ) :
    (Stiefel.toMatrix U * blockRotG p θ)ᵀ * (Stiefel.toMatrix U * blockRotG p θ) = 1 := by
  calc (Stiefel.toMatrix U * blockRotG p θ)ᵀ * (Stiefel.toMatrix U * blockRotG p θ)
      = (blockRotG p θ)ᵀ * ((Stiefel.toMatrix U)ᵀ * Stiefel.toMatrix U) * blockRotG p θ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [Stiefel.transpose_toMatrix_mul_self, Matrix.mul_one, transpose_blockRotG_mul_self]

private lemma euclideanDist_unit_antipodal_fin_three :
    euclideanDist 3 1 (truncCols (rectIdStiefel (by decide : 2 ≤ 3)))
      (truncCols (negStiefel (rectIdStiefel (by decide : 2 ≤ 3)))) = Real.pi := by
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin 3) (Fin 1) ℝ
  let u₁ := truncCols (rectIdStiefel (by decide : 2 ≤ 3))
  let ũ₁ := truncCols (negStiefel (rectIdStiefel (by decide : 2 ≤ 3)))
  have hũ₁ : ũ₁ = negStiefel u₁ := Stiefel.toMatrix_injective <| by
    simp [u₁, ũ₁, Matrix.neg_mul]
  have hge : Real.pi ≤ euclideanDist 3 1 u₁ ũ₁ := by
    rw [hũ₁]
    simpa using pi_mul_sqrt_le_euclideanDist_negStiefel le_rfl (by decide : 1 < 3) u₁
  let γ_mat : ℝ → Matrix (Fin 3) (Fin 1) ℝ :=
    fun t ↦ Matrix.of ![![Real.cos (Real.pi * t)], ![Real.sin (Real.pi * t)], ![0]]
  have hγ_orth : ∀ t, (γ_mat t)ᵀ * γ_mat t = 1 := fun t ↦ by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    have h0 : γ_mat t 0 0 = Real.cos (Real.pi * t) := rfl
    have h1 : γ_mat t 1 0 = Real.sin (Real.pi * t) := rfl
    have h2 : γ_mat t 2 0 = 0 := rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      h0, h1, h2, Matrix.one_apply, ↓reduceIte]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 1 :=
    fun t ↦ Stiefel.ofMatrix (γ_mat t) (hγ_orth t)
  have hγ_cd : ContDiff ℝ 1 γ_mat := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos (Real.pi * t)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sin (Real.pi * t)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have heq : γ_mat = fun t : ℝ ↦
        Real.cos (Real.pi * t) • Matrix.single (0 : Fin 3) (0 : Fin 1) (1 : ℝ) +
          Real.sin (Real.pi * t) • Matrix.single (1 : Fin 3) (0 : Fin 1) (1 : ℝ) := by
      ext t i j
      rw [Fin.eq_zero j]
      fin_cases i <;> simp [γ_mat]
    rw [heq]
    exact (h1.smul contDiff_const).add (h2.smul contDiff_const)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin 3)) 1) 1
      γ (Icc 0 1) :=
    (Stiefel.codRestrict_stiefel_of_matrix hγ_cd.contMDiff hγ_orth).contMDiffOn
  have hγ0 : γ 0 = u₁ := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix]
    simp only [u₁, toMatrix_truncCols, toMatrix_rectIdStiefel]
    ext i j
    rw [Fin.eq_zero j, mul_rectId_succ_apply]
    fin_cases i <;> simp [γ_mat]
  have hγ1 : γ 1 = ũ₁ := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix]
    simp only [hũ₁, toMatrix_negStiefel, u₁, toMatrix_truncCols, toMatrix_rectIdStiefel]
    ext i j
    rw [Fin.eq_zero j, Matrix.neg_apply, mul_rectId_succ_apply]
    fin_cases i <;> simp [γ_mat]
  have hle : euclideanDist 3 1 u₁ ũ₁ ≤ Real.pi := by
    rw [euclideanDist_def]
    refine (Stiefel.betaDist_le_betaCurveLength zero_lt_one hγ_smooth hγ0 hγ1).trans ?_
    rw [Stiefel.betaCurveLength_def]
    have hint : ∀ t : ℝ,
        Real.sqrt (Stiefel.betaAmbientBilin (Fin 3) 1 1 ((Stiefel.toMatrix ∘ γ) t)
          (deriv (Stiefel.toMatrix ∘ γ) t) (deriv (Stiefel.toMatrix ∘ γ) t)) = Real.pi := fun t ↦ by
      let M' : Matrix (Fin 3) (Fin 1) ℝ :=
        Matrix.of ![![-Real.sin (Real.pi * t) * Real.pi],
          ![Real.cos (Real.pi * t) * Real.pi], ![0]]
      have hd : HasDerivAt (Stiefel.toMatrix ∘ γ) M' t := by
        refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
        have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
          simpa using (hasDerivAt_id t).const_mul Real.pi
        fin_cases i <;> fin_cases j
        · simpa [γ, γ_mat, M', Stiefel.toMatrix_ofMatrix] using hlin.cos
        · simpa [γ, γ_mat, M', Stiefel.toMatrix_ofMatrix] using hlin.sin
        · simpa [γ, γ_mat, M', Stiefel.toMatrix_ofMatrix] using hasDerivAt_const t (0 : ℝ)
      rw [Stiefel.betaAmbientBilin_one, hd.deriv, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
      refine (sq_eq_sq₀ (norm_nonneg _) Real.pi_pos.le).mp ?_
      have h0 : M' 0 0 = -Real.sin (Real.pi * t) * Real.pi := rfl
      have h1 : M' 1 0 = Real.cos (Real.pi * t) * Real.pi := rfl
      have h2 : M' 2 0 = 0 := rfl
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_three]
      simp only [Fin.sum_univ_one, h0, h1, h2]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    simp_rw [hint]
    simp
  exact le_antisymm hle hge

private lemma joined_and_betaDist_le_blockRotG {n m : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) m) (θ : ℝ) :
    let hM : (Stiefel.toMatrix U * blockRotG m θ)ᵀ * (Stiefel.toMatrix U * blockRotG m θ) = 1 :=
      transpose_mul_blockRotG_mul_self U θ
    let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * blockRotG m θ) hM
    Joined U Ũ ∧ Stiefel.betaDist (Fin n) m β hβ U Ũ ≤ Real.sqrt β * ‖blockSkewA m θ‖ := by
  intro hM Ũ
  let _ := Stiefel.instMatrixFrobeniusTopologicalSpace (Fin n) (Fin m) ℝ
  let γ_mat : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ Stiefel.toMatrix U * blockRotG m (t * θ)
  have hγ_orth : ∀ t, (γ_mat t)ᵀ * γ_mat t = 1 := fun t ↦
    transpose_mul_blockRotG_mul_self U (t * θ)
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) m :=
    fun t ↦ Stiefel.ofMatrix (γ_mat t) (hγ_orth t)
  let L : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ Stiefel.toMatrix U * X
        map_add' := fun X Y ↦ Matrix.mul_add _ X Y
        map_smul' := fun c X ↦ Matrix.mul_smul (Stiefel.toMatrix U) c X }
      ‖Stiefel.toMatrix U‖ fun X ↦ Matrix.frobenius_norm_mul _ X
  have hL : ∀ X, L X = Stiefel.toMatrix U * X := fun _ ↦ rfl
  have hγ_cd : ContDiff ℝ 1 γ_mat := by
    have hexp_cd : ContDiff ℝ 1 (fun t : ℝ ↦ NormedSpace.exp (t • blockSkewA m θ)) :=
      (TauCeti.contDiff_exp_smul (blockSkewA m θ)).of_le le_top
    rw [show γ_mat = fun t ↦ L (NormedSpace.exp (t • blockSkewA m θ)) from
      funext fun t ↦ by rw [hL, smul_blockSkewA, exp_blockSkewA]]
    exact L.contDiff.comp hexp_cd
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) m) 1
      γ (Icc 0 1) :=
    (Stiefel.codRestrict_stiefel_of_matrix hγ_cd.contMDiff hγ_orth).contMDiffOn
  have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by simp [γ, γ_mat, blockRotG_zero]
  have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by simp [γ, γ_mat, Ũ]
  have hJ : Joined U Ũ :=
    ⟨{ toFun := fun t ↦ γ t.1
       continuous_toFun := hγ_smooth.continuousOn.comp_continuous continuous_subtype_val
         fun t ↦ t.2
       source' := hγ0
       target' := hγ1 }⟩
  refine ⟨hJ, (Stiefel.betaDist_le_betaCurveLength hβ hγ_smooth hγ0 hγ1).trans ?_⟩
  rw [Stiefel.betaCurveLength_def]
  have hderiv : ∀ t : ℝ,
      deriv (Stiefel.toMatrix ∘ γ) t = γ_mat t * blockSkewA m θ := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ Stiefel.toMatrix (γ s))
        (Stiefel.toMatrix U * (NormedSpace.exp (t • blockSkewA m θ) * blockSkewA m θ)) t :=
      ((L.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const (blockSkewA m θ) t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          change Stiefel.toMatrix (γ s) = L (NormedSpace.exp (s • blockSkewA m θ))
          rw [Stiefel.toMatrix_ofMatrix, hL, smul_blockSkewA, exp_blockSkewA])).congr_deriv rfl
    rw [show (Stiefel.toMatrix ∘ γ) = fun s ↦ Stiefel.toMatrix (γ s) from rfl, hd.deriv,
      smul_blockSkewA, exp_blockSkewA, Matrix.mul_assoc]
  have hint : ∀ t : ℝ,
      Real.sqrt (Stiefel.betaAmbientBilin (Fin n) m β ((Stiefel.toMatrix ∘ γ) t)
        (deriv (Stiefel.toMatrix ∘ γ) t) (deriv (Stiefel.toMatrix ∘ γ) t)) =
        Real.sqrt β * ‖blockSkewA m θ‖ := fun t ↦ by
    have hUγ : (γ_mat t)ᵀ * γ_mat t = 1 := hγ_orth t
    have hγt : (Stiefel.toMatrix ∘ γ) t = γ_mat t := Stiefel.toMatrix_ofMatrix _ _
    rw [hγt, hderiv t, Stiefel.betaAmbientBilin_self_eq β hUγ]
    have hv : (γ_mat t)ᵀ * (γ_mat t * blockSkewA m θ) = blockSkewA m θ := by
      rw [← Matrix.mul_assoc, hUγ, Matrix.one_mul]
    have hh : (1 - γ_mat t * (γ_mat t)ᵀ) * (γ_mat t * blockSkewA m θ) = 0 := by
      calc (1 - γ_mat t * (γ_mat t)ᵀ) * (γ_mat t * blockSkewA m θ)
          = γ_mat t * blockSkewA m θ -
              γ_mat t * ((γ_mat t)ᵀ * γ_mat t) * blockSkewA m θ := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hUγ, Matrix.mul_one, sub_self]
    rw [hv, hh, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_mul hβ.le, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hint]
  simp

/-- **Sharpness of $\beta \ge 1/2$ in Theorem 5.7 (`\label{thm:increasingdist}`).**
For every $0 < \beta < 1/2$, on $\mathrm{St}(3, 2)$ with $U = I_{3 \times 2}$ and
$\tilde{U} = -U$, $d_\beta(U, \tilde{U}) = \pi\sqrt{2\beta} < \pi =
d_\beta(U_{1:1}, \tilde{U}_{1:1})$. -/
theorem erratum_thm_increasingdist_beta_lt_half {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 := rectIdStiefel (by decide : 2 ≤ 3)
    let Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 := negStiefel U
    Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ = Real.pi * Real.sqrt (2 * β) ∧
      Stiefel.betaDist (Fin 3) 1 β hβ0 (truncCols U) (truncCols Ũ) = Real.pi ∧
      Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ <
        Stiefel.betaDist (Fin 3) 1 β hβ0 (truncCols U) (truncCols Ũ) := by
  intro U Ũ
  have hŨ_eq :
      Stiefel.ofMatrix (Stiefel.toMatrix U * blockRotG 2 Real.pi)
        (transpose_mul_blockRotG_mul_self U Real.pi) = Ũ :=
    Stiefel.toMatrix_injective <| by simp [Ũ, blockRotG_pi_of_even even_two]
  have hle2 : Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ ≤ Real.pi * Real.sqrt (2 * β) := by
    rw [← hŨ_eq]
    have h1 := (joined_and_betaDist_le_blockRotG hβ0 U Real.pi).2
    have hA : ‖blockSkewA 2 Real.pi‖ = Real.sqrt 2 * Real.pi := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hsq := norm_sq_blockSkewA_of_even even_two Real.pi
      norm_num at hsq
      rw [hsq, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hA, ← mul_assoc, ← Real.sqrt_mul hβ0.le, mul_comm β 2, mul_comm] at h1
    exact h1
  have hge2 : Real.pi * Real.sqrt (2 * β) ≤ Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ := by
    have heq := thm_equivalence_a zero_lt_one hβ0 (by linarith : β ≤ 1) U Ũ
    rw [← euclideanDist_def, one_div] at heq
    have hsph := pi_mul_sqrt_le_euclideanDist_negStiefel (by decide : 1 ≤ 2) (by decide : 2 < 3) U
    norm_num at hsph
    calc Real.pi * Real.sqrt (2 * β)
        = Real.sqrt β * (Real.pi * Real.sqrt 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ Real.sqrt β * (Real.sqrt β⁻¹ * Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ) :=
          mul_le_mul_of_nonneg_left (hsph.trans heq) (Real.sqrt_nonneg β)
      _ = Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ := by
          rw [← mul_assoc, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hβ0).ne', one_mul]
  have hd2 : Stiefel.betaDist (Fin 3) 2 β hβ0 U Ũ = Real.pi * Real.sqrt (2 * β) :=
    le_antisymm hle2 hge2
  have hd1 : Stiefel.betaDist (Fin 3) 1 β hβ0 (truncCols U) (truncCols Ũ) = Real.pi := by
    rw [← euclideanDist_unit_antipodal_fin_three]
    refine le_antisymm ?_ (euclideanDist_fin_one_le_betaDist hβ0 _ _)
    rw [euclideanDist_def]
    exact thm_equivalence_b hβ0 zero_lt_one (by linarith) _ _
  refine ⟨hd2, hd1, ?_⟩
  rw [hd2, hd1]
  have hsq : Real.sqrt (2 * β) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  nlinarith [Real.pi_pos]

/-! ### 4. Upper bound $w_\beta(\delta)$ on $m_\beta(\delta)$ for odd $p$ (Theorem 5.8) -/

private lemma blockRotG_succ_castSucc_of_even {q : ℕ} (hq : Even q) (θ : ℝ) (i j : Fin q) :
    blockRotG (q + 1) θ i.castSucc j.castSucc = blockRotG q θ i j := by
  rcases hq with ⟨m, hm⟩
  subst hm
  have hlt_iff : 2 * ((i : ℕ) / 2) + 1 < m + m + 1 ↔ 2 * ((i : ℕ) / 2) + 1 < m + m := by omega
  simp only [blockRotG_apply, Fin.val_castSucc, Fin.castSucc_inj, hlt_iff]

private lemma blockRotG_succ_last_of_even {q : ℕ} (hq : Even q) (θ : ℝ) (i : Fin (q + 1)) :
    blockRotG (q + 1) θ i (Fin.last q) = (if i = Fin.last q then 1 else 0) ∧
      blockRotG (q + 1) θ (Fin.last q) i = (if Fin.last q = i then 1 else 0) := by
  rcases hq with ⟨m, hm⟩
  subst hm
  by_cases hi : i = Fin.last (m + m)
  · subst hi
    simp [blockRotG_apply, show ¬ (2 * ((m + m) / 2) + 1 < m + m + 1) by omega]
  · have hdiv : (i : ℕ) / 2 ≠ (m + m) / 2 := by
      have hlt : (i : ℕ) < m + m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.is_lt)
        (fun h ↦ hi (Fin.ext h))
      omega
    simp [blockRotG_apply, hi, Ne.symm hi, hdiv, Ne.symm hdiv]

private lemma norm_sq_blockSkewA_succ_of_even {q : ℕ} (hq : Even q) (θ : ℝ) :
    ‖blockSkewA (q + 1) θ‖ ^ 2 = (q : ℝ) * θ ^ 2 := by
  rw [← norm_sq_blockSkewA_of_even hq θ, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  rcases hq with ⟨m, hm⟩
  subst hm
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ a b : Fin (m + m),
      blockSkewA (m + m + 1) θ a.castSucc b.castSucc = blockSkewA (m + m) θ a b := fun a b ↦ by
    have hlt_iff : 2 * ((a : ℕ) / 2) + 1 < m + m + 1 ↔ 2 * ((a : ℕ) / 2) + 1 < m + m := by omega
    simp only [blockSkewA_apply, Fin.val_castSucc, hlt_iff]
  have hlast_row : ∀ b : Fin (m + m + 1),
      blockSkewA (m + m + 1) θ (Fin.last (m + m)) b = 0 := fun b ↦ by
    rw [blockSkewA_apply, ite_eq_right_iff]
    rintro ⟨_, hlt⟩
    simp only [Fin.val_last] at hlt
    omega
  have hlast_col : ∀ a : Fin (m + m),
      blockSkewA (m + m + 1) θ a.castSucc (Fin.last (m + m)) = 0 := fun a ↦ by
    rw [blockSkewA_apply, ite_eq_right_iff]
    rintro ⟨hdiv, hlt⟩
    simp only [Fin.val_castSucc, Fin.val_last] at hdiv hlt
    omega
  simp_rw [Fin.sum_univ_castSucc, hcast, hlast_col, hlast_row]
  simp

private lemma norm_sq_sub_blockRotG_succ_of_even {q : ℕ} (hq : Even q) (θ : ℝ) :
    ‖(1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) - blockRotG (q + 1) θ‖ ^ 2 =
      4 * (q : ℝ) * Real.sin (θ / 2) ^ 2 := by
  rw [← norm_sq_blockRotG_sub_one_of_even hq θ, norm_sub_rev,
    frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_castSucc]
  have hcast : ∀ a b : Fin q,
      (blockRotG (q + 1) θ - 1) a.castSucc b.castSucc = (blockRotG q θ - 1) a b := fun a b ↦ by
    simp only [Matrix.sub_apply, blockRotG_succ_castSucc_of_even hq θ a b,
      Matrix.one_apply, Fin.castSucc_inj]
  have hlast_col : ∀ a : Fin q,
      (blockRotG (q + 1) θ - 1) a.castSucc (Fin.last q) = 0 := fun a ↦ by
    simp only [Matrix.sub_apply, (blockRotG_succ_last_of_even hq θ a.castSucc).1,
      Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte, sub_self]
  have hlast_row : ∀ b : Fin (q + 1),
      (blockRotG (q + 1) θ - 1) (Fin.last q) b = 0 := fun b ↦ by
    simp only [Matrix.sub_apply, (blockRotG_succ_last_of_even hq θ b).2, Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [Fin.sum_univ_castSucc, hcast, hlast_col, hlast_row]
  simp

private lemma mBeta_le_odd_upper_branch {n p : ℕ} (hp : Odd p) (hpn : p < n)
    {β : ℝ} (hβ : β ∈ Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (2 * Real.sqrt (p : ℝ))) :
    have hβ0 : 0 < β := by linarith [hβ.1]
    mBeta n p β hβ0 δ ≤
      2 * Real.sqrt β *
        (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) := by
  intro hβ0
  have hp1 : 1 ≤ p := Odd.pos hp
  have hev : Even (p + 1) := hp.add_odd odd_one
  have hden_pos : 0 < 2 * Real.sqrt (p : ℝ) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp1))
  have harg0 : 0 ≤ δ / (2 * Real.sqrt (p : ℝ)) := div_nonneg hδ.1 hden_pos.le
  have harg1 : δ / (2 * Real.sqrt (p : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr hδ.2
  let θ : ℝ := 2 * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))
  let U_big : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (p + 1) :=
    rectIdStiefel (Nat.succ_le_of_lt hpn)
  let hM : (Stiefel.toMatrix U_big * blockRotG (p + 1) θ)ᵀ *
      (Stiefel.toMatrix U_big * blockRotG (p + 1) θ) = 1 :=
    transpose_mul_blockRotG_mul_self U_big θ
  let Ũ_big := Stiefel.ofMatrix (Stiefel.toMatrix U_big * blockRotG (p + 1) θ) hM
  let U := truncCols U_big
  let Ũ := truncCols Ũ_big
  have hsin : Real.sin (θ / 2) = δ / (2 * Real.sqrt (p : ℝ)) := by
    rw [show θ / 2 = Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))) by dsimp [θ]; ring]
    exact Real.sin_arcsin (by linarith) harg1
  have hnorm_sq : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ^ 2 = δ ^ 2 := by
    rw [norm_sub_rev]
    have hdiff : Stiefel.toMatrix U - Stiefel.toMatrix Ũ =
        rectId n (p + 1) * (rectId (p + 1) p - blockRotG (p + 1) θ * rectId (p + 1) p) := by
      simp [U, Ũ, U_big, Ũ_big, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hdiff,
      frobenius_norm_sq_mul_left_of_stiefel (transpose_rectId_mul_self (Nat.succ_le_of_lt hpn)),
      norm_sq_rectId_sub_blockRotG_mul_rectId_of_odd hp θ, hsin]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hnorm : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ :=
    (sq_eq_sq₀ (norm_nonneg _) hδ.1).mp hnorm_sq
  obtain ⟨hJ_big, hdist_big⟩ := joined_and_betaDist_le_blockRotG hβ0 U_big θ
  have hA_norm : ‖blockSkewA (p + 1) θ‖ = Real.sqrt ((p + 1 : ℕ) : ℝ) * θ := by
    refine (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr harg0)))).mp ?_
    rw [norm_sq_blockSkewA_of_even hev θ, mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
  calc mBeta n p β hβ0 δ
      ≤ Stiefel.betaDist (Fin n) p β hβ0 U Ũ := mBeta_le_of_dist_eq hβ0 hnorm
    _ ≤ Stiefel.betaDist (Fin n) (p + 1) β hβ0 U_big Ũ_big :=
        thm_increasingdist_of_joined hp1 hβ.1 hJ_big
    _ ≤ Real.sqrt β * ‖blockSkewA (p + 1) θ‖ := hdist_big
    _ = 2 * Real.sqrt β *
          (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) := by
        rw [hA_norm]
        dsimp only [θ]
        ring

private lemma mBeta_le_odd_lower_branch {n p : ℕ} (hp : Odd p) (hpn : p < n) (hp3 : 3 ≤ p)
    {β : ℝ} (hβ : β ∈ Icc (1 / 2 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 * Real.sqrt ((p - 1 : ℕ) : ℝ)) :
    have hβ0 : 0 < β := by linarith [hβ.1]
    mBeta n p β hβ0 δ ≤
      2 * Real.sqrt β *
        (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt ((p - 1 : ℕ) : ℝ)))) := by
  intro hβ0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hδ1 ⊢
  have hq : Even q := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hp)
  have hden_pos : 0 < 2 * Real.sqrt (q : ℝ) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have harg0 : 0 ≤ δ / (2 * Real.sqrt (q : ℝ)) := div_nonneg hδ0 hden_pos.le
  have harg1 : δ / (2 * Real.sqrt (q : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr hδ1
  let θ : ℝ := 2 * Real.arcsin (δ / (2 * Real.sqrt (q : ℝ)))
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) (q + 1) :=
    rectIdStiefel hpn.le
  let hM : (Stiefel.toMatrix U * blockRotG (q + 1) θ)ᵀ *
      (Stiefel.toMatrix U * blockRotG (q + 1) θ) = 1 :=
    transpose_mul_blockRotG_mul_self U θ
  let Ũ := Stiefel.ofMatrix (Stiefel.toMatrix U * blockRotG (q + 1) θ) hM
  have hsin : Real.sin (θ / 2) = δ / (2 * Real.sqrt (q : ℝ)) := by
    rw [show θ / 2 = Real.arcsin (δ / (2 * Real.sqrt (q : ℝ))) by dsimp [θ]; ring]
    exact Real.sin_arcsin (by linarith) harg1
  have hnorm_sq : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ^ 2 = δ ^ 2 := by
    rw [norm_sub_rev]
    have hdiff : Stiefel.toMatrix U - Stiefel.toMatrix Ũ =
        rectId n (q + 1) * ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) - blockRotG (q + 1) θ) := by
      simp [U, Ũ, Matrix.mul_sub]
    rw [hdiff, frobenius_norm_sq_mul_left_of_stiefel (transpose_rectId_mul_self hpn.le),
      norm_sq_sub_blockRotG_succ_of_even hq θ, hsin]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hnorm : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ :=
    (sq_eq_sq₀ (norm_nonneg _) hδ0).mp hnorm_sq
  have hA_norm : ‖blockSkewA (q + 1) θ‖ = Real.sqrt (q : ℝ) * θ := by
    refine (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr harg0)))).mp ?_
    rw [norm_sq_blockSkewA_succ_of_even hq θ, mul_pow (Real.sqrt _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  calc mBeta n (q + 1) β hβ0 δ
      ≤ Stiefel.betaDist (Fin n) (q + 1) β hβ0 U Ũ := mBeta_le_of_dist_eq hβ0 hnorm
    _ ≤ Real.sqrt β * ‖blockSkewA (q + 1) θ‖ := (joined_and_betaDist_le_blockRotG hβ0 U θ).2
    _ = 2 * Real.sqrt β *
          (Real.sqrt (q : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (q : ℝ)))) := by
        rw [hA_norm]
        dsimp only [θ]
        ring

/-- **Theorem 5.8 (`\label{thm:upperboundonthelowerbound}`).**
When $p$ is odd, $p < n$, $\beta \in [1/2, 1]$, and $\delta \in [0, 2\sqrt{p}]$, the exact
minimum $\beta$-geodesic distance $m_\beta(\delta)$ at Frobenius distance $\delta$ satisfies
$m_\beta(\delta) \le w_\beta(\delta)$. -/
theorem thm_upperboundonthelowerbound {n p : ℕ} (hp : Odd p) (hpn : p < n)
    {β : ℝ} (hβ : β ∈ Icc (1 / 2 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (2 * Real.sqrt (p : ℝ))) :
    have hβ0 : 0 < β := by linarith [hβ.1]
    mBeta n p β hβ0 δ ≤ wUpperLowerBound p β δ := by
  intro hβ0
  rw [wUpperLowerBound_def]
  split_ifs with hcond
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (mBeta_le_odd_lower_branch hp hpn hcond.1 hβ hδ.1 hcond.2)
      (mBeta_le_odd_upper_branch hp hpn hβ hδ)
  · exact mBeta_le_odd_upper_branch hp hpn hβ hδ

end

end Papers.arxiv_2408_07072
