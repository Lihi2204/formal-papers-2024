module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Philipp, Manuel Schaller, Karl
   Worthmann, Sebastian Peitz, Feliks Nüske, "Invariance of Gaussian RKHSs under Koopman
   operators of stochastic differential equations with constant matrix coefficients",
   arXiv:2405.14429, https://arxiv.org/abs/2405.14429. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14429.PropagatedKoopman

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Koopman Invariance of Gaussian Reproducing Kernel Hilbert Spaces

This module formalizes the Lyapunov matrix-inequality equivalence
$C_t^2 \ge C^2 \iff \frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$, the main Koopman invariance
theorem for Gaussian reproducing kernel Hilbert spaces, its isotropic and dissipative corollaries,
the necessity discussion, and an underactuated two-dimensional joint non-vacuity witness under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_14429.propagatedCov_sq_ge_iff_lyapunov_ineq`: equivalence
  $(\forall t \ge 0,\ C^2 \le C_t^2) \iff \frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$.
* `Papers.arxiv_2405_14429.ouKoopmanRKHSCLM`,
  `Papers.arxiv_2405_14429.koopman_invariance_gaussianRKHS`: invariance of `GaussianRKHS C`
  under the Ornstein–Uhlenbeck Koopman semigroup $(K^t)_{t \ge 0}$ with norm bound
  $\|K^t f\|_C \le e^{t \cdot \mathrm{Tr}(-A) / 2} \|f\|_C$.
* `Papers.arxiv_2405_14429.koopman_invariance_isotropicGaussianRKHS`,
  `Papers.arxiv_2405_14429.koopman_invariance_isotropicGaussianRKHS_of_dissipative`: isotropic
  corollaries for `IsotropicGaussianRKHS σ` under $\frac{1}{2}(A + A^\top) \le \sigma^{-2} B B^\top$
  and for dissipative drift $A + A^\top \le 0$.
* `Papers.arxiv_2405_14429.range_gaussianKerFun_propagatedCov_subset_of_invariant`,
  `Papers.arxiv_2405_14429.lyapunov_ineq_of_forall_propagatedRKHS_contEmbedded`: necessity
  remarks connecting Koopman invariance of $\mathbb{H}_C$ to $\mathbb{H}_{0, C_t} \subset
  \mathbb{H}_C$ and $\mathbb{H}_{C_t} \hookrightarrow \mathbb{H}_C$.
* `Papers.arxiv_2405_14429.underactuatedInvarianceWitness_fin_two`: concrete underactuated
  ($m = 1 < d = 2$) joint non-vacuity witness for the main invariance theorem.

## Source correspondence

* Section 2, Theorem 2.1 (`\label{t:invariance}`, Eq. `\label{e:cond}`, lines 317–326) and
  Section 4 proof (lines 508–532): `propagatedCov_sq_ge_iff_lyapunov_ineq`, `ouKoopmanRKHSCLM`,
  `koopman_invariance_gaussianRKHS`, `norm_ouKoopmanRKHSCLM_apply_le`.
* Section 2, Corollary 2.3 (lines 340–345): `koopman_invariance_isotropicGaussianRKHS`,
  `koopman_invariance_isotropicGaussianRKHS_of_dissipative`.
* Section 4, Remark 4.2 (lines 534–536):
  `range_gaussianKerFun_propagatedCov_subset_of_invariant`,
  `lyapunov_ineq_of_forall_propagatedRKHS_contEmbedded`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Topology
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_14429

/-! ### 1. Lyapunov Matrix Inequality Equivalence and Main Invariance Theorem (Theorem 2.1) -/

section MainInvariance

variable {d m : Type} [Fintype d] [DecidableEq d] [Fintype m]

private lemma posDef_sq_main {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (A ^ 2).PosDef := by
  rw [sq]
  have h1 : (star A * (1 : Matrix n n ℝ) * A).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hA.isUnit).mpr
      (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)
  rw [Matrix.mul_one, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hsym : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rwa [hsym] at h1

private lemma hasDerivAt_exp_neg_smul (A : Matrix d d ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (NormedSpace.exp ((-t) • A) * (-A)) t := by
  have h1 := (hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_neg t)
  refine h1.congr_deriv ?_
  simp

private lemma hasDerivAt_exp_neg_smul' (A : Matrix d d ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      ((-A) * NormedSpace.exp ((-t) • A)) t := by
  have h1 := (hasDerivAt_exp_smul_const' A (-t)).scomp t (hasDerivAt_neg t)
  refine h1.congr_deriv ?_
  simp

private lemma hasDerivAt_propagatedCovSq_raw (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    (C : Matrix d d ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *
        (C ^ 2 + (2 : ℝ) • Matrix.continuousControllabilityGramian A B s) *
        NormedSpace.exp ((-s) • Aᵀ))
      (NormedSpace.exp ((-t) • A) *
        ((2 : ℝ) • (B * Bᵀ) - (A * C ^ 2 + C ^ 2 * Aᵀ)) *
        NormedSpace.exp ((-t) • Aᵀ)) t := by
  let L : ℝ → Matrix d d ℝ := fun s ↦ NormedSpace.exp ((-s) • A)
  let M : ℝ → Matrix d d ℝ := fun s ↦
    C ^ 2 + (2 : ℝ) • Matrix.continuousControllabilityGramian A B s
  let R : ℝ → Matrix d d ℝ := fun s ↦ NormedSpace.exp ((-s) • Aᵀ)
  have hL : HasDerivAt L (L t * (-A)) t := hasDerivAt_exp_neg_smul A t
  have hM : HasDerivAt M
      ((2 : ℝ) • (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))) t := by
    have h1 := ((Matrix.hasDerivAt_continuousControllabilityGramian A B t).const_smul
      (2 : ℝ)).const_add (C ^ 2)
    simpa [M] using h1
  have hR : HasDerivAt R ((-Aᵀ) * R t) t := hasDerivAt_exp_neg_smul' Aᵀ t
  have hLM := hL.mul hM
  have hLMR := hLM.mul hR
  have hexp_inv : L t * NormedSpace.exp (t • A) = 1 := by
    dsimp [L]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp_tr_inv : NormedSpace.exp (t • Aᵀ) * R t = 1 := by
    dsimp [R]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Aᵀ).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hlyap_gram := Matrix.mul_continuousControllabilityGramian_add_mul_transpose A B t
  have hderiv_eq :
      (L t * (-A) * M t + L t * ((2 : ℝ) •
        (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)))) * R t +
        L t * M t * ((-Aᵀ) * R t) =
      L t * ((2 : ℝ) • (B * Bᵀ) - (A * C ^ 2 + C ^ 2 * Aᵀ)) * R t := by
    have hmid_cancel :
        L t * ((2 : ℝ) • (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))) * R t =
          (2 : ℝ) • (B * Bᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc L t * (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) * R t
          = (L t * NormedSpace.exp (t • A)) * (B * Bᵀ) * (NormedSpace.exp (t • Aᵀ) * R t) := by
              simp only [Matrix.mul_assoc]
        _ = B * Bᵀ := by rw [hexp_inv, hexp_tr_inv, Matrix.one_mul, Matrix.mul_one]
    have houter : L t * (-A) * M t * R t + L t * M t * ((-Aᵀ) * R t) =
        L t * (-(A * M t + M t * Aᵀ)) * R t := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    have hAM : A * M t + M t * Aᵀ =
        (A * C ^ 2 + C ^ 2 * Aᵀ) +
          (2 : ℝ) • (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) - B * Bᵀ) := by
      dsimp [M]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hlyap_gram, smul_add]
      abel
    have hsub_term :
        L t * ((2 : ℝ) • (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) - B * Bᵀ)) *
          R t =
          (2 : ℝ) • (B * Bᵀ) - L t * ((2 : ℝ) • (B * Bᵀ)) * R t := by
      rw [smul_sub, Matrix.mul_sub, Matrix.sub_mul, hmid_cancel]
    calc (L t * (-A) * M t + L t * ((2 : ℝ) •
            (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)))) * R t +
            L t * M t * ((-Aᵀ) * R t)
        = (L t * (-A) * M t * R t + L t * M t * ((-Aᵀ) * R t)) +
            L t * ((2 : ℝ) •
              (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))) * R t := by
            rw [Matrix.add_mul]; abel
      _ = L t * (-(A * M t + M t * Aᵀ)) * R t + (2 : ℝ) • (B * Bᵀ) := by
            rw [houter, hmid_cancel]
      _ = L t * ((2 : ℝ) • (B * Bᵀ) - (A * C ^ 2 + C ^ 2 * Aᵀ)) * R t := by
            rw [hAM, neg_add, Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_neg, Matrix.neg_mul]
            rw [hsub_term, sub_eq_add_neg, neg_add, neg_neg, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
            abel
  exact hderiv_eq ▸ hLMR

/-- **Lyapunov matrix inequality equivalence (Section 4, Proof of Theorem 2.1)**:
for symmetric positive-definite $C \in \mathbb{R}^{d \times d}$, we have $C_t^2 \ge C^2$ for all
$t \ge 0$ if and only if $\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$. -/
theorem propagatedCov_sq_ge_iff_lyapunov_ineq (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) :
    (∀ t : ℝ, 0 ≤ t → C ^ 2 ≤ (propagatedCov A B C t) ^ 2) ↔
      (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ := by
  let G : ℝ → Matrix d d ℝ := fun t ↦
    NormedSpace.exp ((-t) • A) *
      (C ^ 2 + (2 : ℝ) • Matrix.continuousControllabilityGramian A B t) *
      NormedSpace.exp ((-t) • Aᵀ)
  let M : Matrix d d ℝ := (2 : ℝ) • (B * Bᵀ) - (A * C ^ 2 + C ^ 2 * Aᵀ)
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hM_her : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp [M]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow, hC_symm, add_comm]
  have hG_eq (t : ℝ) (ht : 0 ≤ t) : (propagatedCov A B C t) ^ 2 = G t := by
    rw [sq_propagatedCov A B hC t, ouFiniteCov_of_nonneg A B ht]
  have hG0 : G 0 = C ^ 2 := by
    simp [G]
  have hf_deriv (v : d → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ star v ⬝ᵥ G s *ᵥ v)
        (star (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v) ⬝ᵥ M *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v)) t := by
    let w : EuclideanSpace ℝ d := WithLp.toLp 2 v
    let hlin : Matrix d d ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun X ↦ star v ⬝ᵥ X *ᵥ v
          map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun r X ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl }
        (‖w‖ ^ 2)
        (fun X ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          have hinner : star v ⬝ᵥ X *ᵥ v = inner ℝ w (Matrix.toEuclideanCLM (𝕜 := ℝ) X w) := by
            rw [Matrix.inner_toEuclideanCLM]; simp [w]
          rw [Real.norm_eq_abs, hinner]
          calc |inner ℝ w (Matrix.toEuclideanCLM (𝕜 := ℝ) X w)|
              ≤ ‖w‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X w‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖ * ‖w‖) :=
                mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm w)
                  (norm_nonneg _)
            _ = ‖w‖ ^ 2 * ‖X‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring)
    have hcomp := hlin.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_propagatedCovSq_raw A B C t)
    refine hcomp.congr_deriv ?_
    change star v ⬝ᵥ
        (NormedSpace.exp ((-t) • A) * M * NormedSpace.exp ((-t) • Aᵀ)) *ᵥ v = _
    simp only [star_trivial]
    have h1 : (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v) ⬝ᵥ (M *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v)) =
        (v ᵥ* (NormedSpace.exp ((-t) • Aᵀ))ᵀ) ⬝ᵥ (M *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v)) := by
      rw [← Matrix.vecMul_transpose]
    have h2 : (v ᵥ* (NormedSpace.exp ((-t) • Aᵀ))ᵀ) ⬝ᵥ (M *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v)) =
        v ⬝ᵥ ((NormedSpace.exp ((-t) • Aᵀ))ᵀ *ᵥ (M *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ v))) :=
      (Matrix.dotProduct_mulVec v _ _).symm
    have h3 : (NormedSpace.exp ((-t) • Aᵀ))ᵀ = NormedSpace.exp ((-t) • A) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]
    rw [h1, h2, h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hM_iff : M.PosSemidef ↔ (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ := by
    rw [Matrix.le_iff]
    have hscale : (2 : ℝ) • (B * Bᵀ - (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ)) = M := by
      dsimp [M]
      rw [smul_sub, smul_smul]
      norm_num
    refine ⟨fun hM ↦ ?_, fun hle ↦ ?_⟩
    · have hhalf := hM.smul (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← hscale, smul_smul] at hhalf
      simpa using hhalf
    · rw [← hscale]
      exact hle.smul (by positivity)
  constructor
  · intro hge
    rw [← hM_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_her, fun v ↦ ?_⟩
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (star v ⬝ᵥ G t *ᵥ v - star v ⬝ᵥ G 0 *ᵥ v))
        (𝓝[>] 0) (𝓝 (star v ⬝ᵥ M *ᵥ v)) := by
      have h0 := (hf_deriv v 0).tendsto_slope_zero_right
      simpa [G] using h0
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpsd : (G t - G 0).PosSemidef := by
      rw [hG0, ← hG_eq t ht.le, ← Matrix.le_iff]
      exact hge t ht.le
    have hquad_nn : 0 ≤ star v ⬝ᵥ G t *ᵥ v - star v ⬝ᵥ G 0 *ᵥ v := by
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      rw [Matrix.sub_mulVec, dotProduct_sub] at hq
      exact hq
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) hquad_nn
  · intro hlyap t ht
    have hM_psd : M.PosSemidef := hM_iff.mpr hlyap
    rw [hG_eq t ht, Matrix.le_iff, ← hG0, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        hG0, Matrix.transpose_pow, hC_symm]
      have hGt_symm : (G t)ᵀ = G t := by
        rw [← hG_eq t ht]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (posDef_sq_main (posDef_propagatedCov A B hC t)).isHermitian.eq
      rw [hGt_symm]
    · have hmono : MonotoneOn (fun s : ℝ ↦ star v ⬝ᵥ G s *ᵥ v) (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun s _ ↦ (hf_deriv v s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hf_deriv v s).hasDerivWithinAt)
          (fun s _ ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 _)
      have hle := hmono Set.self_mem_Ici ht ht
      rw [Matrix.sub_mulVec, dotProduct_sub]
      exact sub_nonneg.mpr hle

/-- **Koopman invariance operator on `GaussianRKHS C` (Theorem 2.1)**: when $(A, B)$ is
controllable, $C \in \mathbb{R}^{d \times d}$ is symmetric positive definite, and
$\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$, the Koopman operator $K^t$ ($t \ge 0$) restricts to
a bounded linear operator `ouKoopmanRKHSCLM : GaussianRKHS C →L[ℝ] GaussianRKHS C`. -/
def ouKoopmanRKHSCLM (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    (hlyap : (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ) {t : ℝ} (ht : 0 ≤ t) :
    GaussianRKHS C →L[ℝ] GaussianRKHS C :=
  (gaussianInclusionCLM (posDef_propagatedCov A B hC t) hC
      ((propagatedCov_sq_ge_iff_lyapunov_ineq A B hC).mpr hlyap t ht)).comp
    (ouKoopmanToPropagatedCLM A hctrl hC ht)

/-- Pointwise evaluation
`(ouKoopmanRKHSCLM A hctrl hC hlyap ht f) x = ouKoopmanFun A B t (⇑f) x`. -/
theorem ouKoopmanRKHSCLM_apply_eq (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    (hlyap : (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) (x : EuclideanSpace ℝ d) :
    ouKoopmanRKHSCLM A hctrl hC hlyap ht f x = ouKoopmanFun A B t (⇑f) x := by
  rw [ouKoopmanRKHSCLM, ContinuousLinearMap.comp_apply, gaussianInclusionCLM_apply,
    ouKoopmanToPropagatedCLM_apply_eq]

private lemma ouKoopmanFun_congr_ae_main {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : EuclideanSpace ℝ d → ℝ}
    (hfg : f =ᵐ[ouStationaryMeasure A B] g) :
    ouKoopmanFun A B t f =ᵐ[ouStationaryMeasure A B] ouKoopmanFun A B t g := by
  have hcomp : f =ᵐ[ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B] g := by
    rwa [ouTransitionKernel_comp_stationary hA B ht]
  filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
  exact integral_congr_ae hx

/-- Intertwining of `ouKoopmanRKHSCLM` with `ouKoopmanCLM` on $L^2(\mu)$:
$\iota_C(K^t_{\mathbb{H}_C} f) = K^t_{L^2(\mu)}(\iota_C f)$. -/
theorem gaussianToL2CLM_ouKoopmanRKHSCLM {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    (hlyap : (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) :
    gaussianToL2CLM A B C (ouKoopmanRKHSCLM A hctrl hC hlyap ht f) =
      ouKoopmanCLM hA B t (gaussianToL2CLM A B C f) := by
  apply Lp.ext
  have hae_k := ouKoopmanFun_congr_ae_main hA B ht (gaussianToL2CLM_coeFn_ae A B C f)
  filter_upwards [gaussianToL2CLM_coeFn_ae A B C (ouKoopmanRKHSCLM A hctrl hC hlyap ht f),
    ouKoopmanCLM_coeFn_ae hA B ht (gaussianToL2CLM A B C f), hae_k] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ouKoopmanRKHSCLM_apply_eq]

/-- **Sharp RKHS norm bound (Theorem 2.1)**:
$\|K^t f\|_C \le e^{t \cdot \mathrm{Tr}(-A) / 2} \cdot \|f\|_C$ for all $f \in \mathbb{H}_C$ and
$t \ge 0$. -/
theorem norm_ouKoopmanRKHSCLM_apply_le (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    (hlyap : (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) :
    ‖ouKoopmanRKHSCLM A hctrl hC hlyap ht f‖ ≤ Real.exp (t * (-A).trace / 2) * ‖f‖ := by
  let C_t := propagatedCov A B C t
  let τ := propagatedNormFactor A B C t
  have hC_t_pd : C_t.PosDef := posDef_propagatedCov A B hC t
  have hsq_le : C ^ 2 ≤ C_t ^ 2 :=
    (propagatedCov_sq_ge_iff_lyapunov_ineq A B hC).mpr hlyap t ht
  have h1 := norm_gaussianInclusionCLM_le hC_t_pd hC hsq_le
    (ouKoopmanToPropagatedCLM A hctrl hC ht f)
  have h2 := norm_ouKoopmanToPropagatedCLM_apply_le A hctrl hC ht f
  have hratio_nn : 0 ≤ C_t.det / C.det := (div_pos hC_t_pd.det_pos hC.det_pos).le
  have hcomb : ‖ouKoopmanRKHSCLM A hctrl hC hlyap ht f‖ ≤
      ((C_t.det / C.det) ^ ((1 : ℝ) / 2) * Real.sqrt τ) * ‖f‖ := by
    calc ‖ouKoopmanRKHSCLM A hctrl hC hlyap ht f‖
        ≤ (C_t.det / C.det) ^ ((1 : ℝ) / 2) *
            ‖ouKoopmanToPropagatedCLM A hctrl hC ht f‖ := h1
      _ ≤ (C_t.det / C.det) ^ ((1 : ℝ) / 2) * (Real.sqrt τ * ‖f‖) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hratio_nn _)
      _ = ((C_t.det / C.det) ^ ((1 : ℝ) / 2) * Real.sqrt τ) * ‖f‖ := by ring
  have hmid_pd : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
    (posDef_sq_main hC).add_posSemidef ((posSemidef_ouFiniteCov A B t).smul (by positivity))
  have hinner_pd : (NormedSpace.exp ((-t) • A) *
      (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ)).PosDef := by
    have hexp_unit : IsUnit (NormedSpace.exp ((-t) • A)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_exp, ← Real.exp_eq_exp_ℝ]
      exact (Real.exp_pos _).ne'.isUnit
    have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff hexp_unit).mpr hmid_pd
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.exp_transpose, Matrix.transpose_smul] using hconj
  have hdet_Ct : C_t.det =
      Real.exp (t * (-A).trace) * Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det := by
    dsimp [C_t]
    rw [propagatedCov_def, hinner_pd.posSemidef.det_sqrt,
      RCLike.sqrt_of_nonneg hinner_pd.det_pos.le]
    simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.det_mul, Matrix.det_exp, ← Real.exp_eq_exp_ℝ,
      Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul, Matrix.trace_neg]
    rw [mul_right_comm, ← Real.exp_add, Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_eq_rpow,
      ← Real.exp_mul]
    congr 1
    ring
  have hfactor : (C_t.det / C.det) ^ ((1 : ℝ) / 2) * Real.sqrt τ =
      Real.exp (t * (-A).trace / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hratio_nn]
    have hprod : (C_t.det / C.det) * τ = Real.exp (t * (-A).trace) := by
      dsimp [τ]
      rw [propagatedNormFactor_def, hdet_Ct]
      have hmid_pos : 0 < Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det :=
        Real.sqrt_pos.mpr hmid_pd.det_pos
      field_simp [hC.det_pos.ne', hmid_pos.ne']
    rw [hprod, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rwa [hfactor] at hcomb

/-- **Main Koopman invariance theorem (Theorem 2.1)**: let $A \in \mathbb{R}^{d \times d}$ be
Hurwitz stable, $(A, B)$ controllable, and $C \in \mathbb{R}^{d \times d}$ symmetric positive
definite with $\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$. Then for every $t \ge 0$, the RKHS
$\mathbb{H}_C$ is invariant under the Koopman operator $K^t$, and every $f \in \mathbb{H}_C$
satisfies $\|K^t f\|_C \le e^{t \cdot \mathrm{Tr}(-A) / 2} \cdot \|f\|_C$. -/
theorem koopman_invariance_gaussianRKHS {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    (hlyap : (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) :
    ∃ g : GaussianRKHS C,
      (∀ x : EuclideanSpace ℝ d, g x = ouKoopmanFun A B t (⇑f) x) ∧
      gaussianToL2CLM A B C g = ouKoopmanCLM hA B t (gaussianToL2CLM A B C f) ∧
      ‖g‖ ≤ Real.exp (t * (-A).trace / 2) * ‖f‖ :=
  ⟨ouKoopmanRKHSCLM A hctrl hC hlyap ht f,
    ouKoopmanRKHSCLM_apply_eq A hctrl hC hlyap ht f,
    gaussianToL2CLM_ouKoopmanRKHSCLM hA hctrl hC hlyap ht f,
    norm_ouKoopmanRKHSCLM_apply_le A hctrl hC hlyap ht f⟩

end MainInvariance

/-! ### 2. Isotropic Corollary 2.3 and Necessity Remarks (Remark 4.2) -/

section IsotropicAndNecessity

variable {d m : Type} [Fintype d] [DecidableEq d] [Fintype m]

/-- **Isotropic Gaussian RKHS invariance (Corollary 2.3)**: let $\sigma > 0$ and assume
$\frac{1}{2}(A + A^\top) \le \frac{1}{\sigma^2} B B^\top$. Then the isotropic RKHS
$\mathbb{H}_\sigma$ is invariant under each Koopman operator $K^t$ ($t \ge 0$), with
$\|K^t f\|_\sigma \le e^{t \cdot \mathrm{Tr}(-A) / 2} \|f\|_\sigma$. -/
theorem koopman_invariance_isotropicGaussianRKHS {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {σ : ℝ} (hσ : 0 < σ)
    (hlyap : (1 / 2 : ℝ) • (A + Aᵀ) ≤ (1 / σ ^ 2) • (B * Bᵀ)) {t : ℝ} (ht : 0 ≤ t)
    (f : IsotropicGaussianRKHS σ) :
    ∃ g : IsotropicGaussianRKHS σ,
      (∀ x : EuclideanSpace ℝ d, g x = ouKoopmanFun A B t (⇑f) x) ∧
      gaussianToL2CLM A B (σ • (1 : Matrix d d ℝ)) g =
        ouKoopmanCLM hA B t (gaussianToL2CLM A B (σ • (1 : Matrix d d ℝ)) f) ∧
      ‖g‖ ≤ Real.exp (t * (-A).trace / 2) * ‖f‖ := by
  have hC : (σ • (1 : Matrix d d ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hlyap_C :
      (1 / 2 : ℝ) • (A * (σ • (1 : Matrix d d ℝ)) ^ 2 + (σ • (1 : Matrix d d ℝ)) ^ 2 * Aᵀ) ≤
        B * Bᵀ := by
    have hsq : (σ • (1 : Matrix d d ℝ)) ^ 2 = (σ ^ 2) • (1 : Matrix d d ℝ) := by
      rw [sq, smul_mul_smul_comm, Matrix.one_mul, sq]
    rw [hsq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, ← smul_add,
      smul_comm, Matrix.le_iff]
    have hscaled := (Matrix.le_iff.mp hlyap).smul (sq_nonneg σ)
    rw [smul_sub, smul_smul] at hscaled
    have hcancel : σ ^ 2 * (1 / σ ^ 2) = 1 := by field_simp [hσ.ne']
    rwa [hcancel, one_smul] at hscaled
  exact koopman_invariance_gaussianRKHS hA hctrl hC hlyap_C ht f

/-- **Dissipative-drift specialization of Corollary 2.3**: when $A$ is dissipative
($A + A^\top \le 0$), the isotropic Gaussian RKHS $\mathbb{H}_\sigma$ is Koopman-invariant for
every $\sigma > 0$. -/
theorem koopman_invariance_isotropicGaussianRKHS_of_dissipative {A : Matrix d d ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix d m ℝ} (hctrl : A.IsControllable B)
    (hdiss : A + Aᵀ ≤ 0) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (f : IsotropicGaussianRKHS σ) :
    ∃ g : IsotropicGaussianRKHS σ,
      (∀ x : EuclideanSpace ℝ d, g x = ouKoopmanFun A B t (⇑f) x) ∧
      gaussianToL2CLM A B (σ • (1 : Matrix d d ℝ)) g =
        ouKoopmanCLM hA B t (gaussianToL2CLM A B (σ • (1 : Matrix d d ℝ)) f) ∧
      ‖g‖ ≤ Real.exp (t * (-A).trace / 2) * ‖f‖ := by
  have hlyap : (1 / 2 : ℝ) • (A + Aᵀ) ≤ (1 / σ ^ 2) • (B * Bᵀ) := by
    have h1 : (1 / 2 : ℝ) • (A + Aᵀ) ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, ← smul_neg]
      have h0 := Matrix.le_iff.mp hdiss
      rw [zero_sub] at h0
      exact h0.smul (by positivity)
    have h2 : (0 : Matrix d d ℝ) ≤ (1 / σ ^ 2) • (B * Bᵀ) := by
      rw [Matrix.le_iff, sub_zero]
      have hBB : (B * Bᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose B
      exact hBB.smul (by positivity)
    exact h1.trans h2
  exact koopman_invariance_isotropicGaussianRKHS hA hctrl hσ hlyap ht f

/-- **Necessity observation (Remark 4.2, part 1)**: if $K^t(\mathbb{H}_C) \subset \mathbb{H}_C$,
then every canonical feature vector $k_z^{C_t}$ (and hence the dense pre-RKHS
$\mathbb{H}_{0, C_t} = \mathrm{span}\{k_z^{C_t}\}$) is contained in $\mathbb{H}_C$. -/
theorem range_gaussianKerFun_propagatedCov_subset_of_invariant (A : Matrix d d ℝ)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    {t : ℝ} (ht : 0 ≤ t)
    (hinv : ∀ f : GaussianRKHS C, ∃ g : GaussianRKHS C,
      ∀ x : EuclideanSpace ℝ d, g x = ouKoopmanFun A B t (⇑f) x)
    (z : EuclideanSpace ℝ d) :
    ∃ g : GaussianRKHS C, ∀ x : EuclideanSpace ℝ d,
      g x = gaussianKerFun (propagatedCov A B C t) z x := by
  let w : EuclideanSpace ℝ d := (NormedSpace.exp (t • A)).toEuclideanLin z
  obtain ⟨g₀, hg₀⟩ := hinv (gaussianKerFun C w)
  let τ := propagatedNormFactor A B C t
  have hτ_pos : 0 < τ := propagatedNormFactor_pos A B hC t
  refine ⟨τ⁻¹ • g₀, fun x ↦ ?_⟩
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hg₀ x,
    ← ouKoopmanToPropagatedCLM_apply_eq A hctrl hC ht (gaussianKerFun C w) x,
    ouKoopmanToPropagatedCLM_gaussianKerFun, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hexp_inv : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hw_back : (NormedSpace.exp ((-t) • A)).toEuclideanLin w = z := by
    dsimp [w]
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hexp_inv, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hw_back]
  change τ⁻¹ * (τ * gaussianKerFun (propagatedCov A B C t) z x) = _
  rw [← mul_assoc, inv_mul_cancel₀ hτ_pos.ne', one_mul]

/-- **Necessity observation (Remark 4.2, part 2)**: if the continuous embedding
$\mathbb{H}_{C_t} \hookrightarrow \mathbb{H}_C$ holds for all $t \ge 0$, then the Lyapunov-like
matrix inequality $\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$ is necessary. -/
theorem lyapunov_ineq_of_forall_propagatedRKHS_contEmbedded (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef)
    (hemb : ∀ t : ℝ, 0 ≤ t →
      rkhsContEmbedded (EuclideanSpace ℝ d)
        (GaussianRKHS (propagatedCov A B C t)) (GaussianRKHS C)) :
    (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ := by
  rw [← propagatedCov_sq_ge_iff_lyapunov_ineq A B hC]
  intro t ht
  exact (gaussianRKHS_contEmbedded_iff (posDef_propagatedCov A B hC t) hC).mp (hemb t ht)

end IsotropicAndNecessity

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness ($d = 2, m = 1$) -/

section NonVacuityWitness

/-- **Concrete underactuated ($m = 1 < d = 2$) joint non-vacuity witness**: for the controllable,
Hurwitz-stable two-dimensional Ornstein–Uhlenbeck system `(Matrix.hurwitzControllableAFinTwo,
Matrix.hurwitzWitnessBFinTwo)` with `C = CFC.sqrt (ouStationaryCov A B)`, all hypotheses of
`koopman_invariance_gaussianRKHS` hold jointly and yield a nontrivial invariant Koopman operator
on `GaussianRKHS C`. -/
theorem underactuatedInvarianceWitness_fin_two :
    let A := Matrix.hurwitzControllableAFinTwo
    let B := Matrix.hurwitzWitnessBFinTwo
    let C := CFC.sqrt (ouStationaryCov A B)
    A.IsHurwitzStable ∧ A.IsControllable B ∧ C.PosDef ∧
      (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ (f : GaussianRKHS C),
        ∃ g : GaussianRKHS C,
          (∀ x : EuclideanSpace ℝ (Fin 2), g x = ouKoopmanFun A B t (⇑f) x) ∧
          ‖g‖ ≤ Real.exp (t * (-A).trace / 2) * ‖f‖ := by
  intro A B C
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_hurwitzControllableAFinTwo
  have hctrl : A.IsControllable B := Matrix.isControllable_hurwitzControllableAFinTwo
  have hC1 := lyapunov_ineq_smul_sqrt_ouStationaryCov hA hctrl one_pos
  have hC_eq : (1 : ℝ) • CFC.sqrt (ouStationaryCov A B) = C := one_smul _ _
  rw [hC_eq] at hC1
  refine ⟨hA, hctrl, hC1.1, hC1.2, fun t ht f ↦ ?_⟩
  obtain ⟨g, hg_pt, _, hg_norm⟩ := koopman_invariance_gaussianRKHS hA hctrl hC1.1 hC1.2 ht f
  exact ⟨g, hg_pt, hg_norm⟩

end NonVacuityWitness

end Papers.arxiv_2405_14429
