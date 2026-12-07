module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs
import Papers.arxiv_2412_11554.PopulationAndUniqueness
import Papers.arxiv_2412_11554.SupportInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Smooth Sign Approximation and Oracle ACCORD Control

This module formalizes the smooth sign approximation used to regularize subdifferential fixed
points, uniqueness of the support-constrained oracle ACCORD estimator under
`κ_{Γ*} d ‖S - Σ*‖_∞ < 1`, and Brouwer fixed-point existence, uniqueness, and entrywise error
control for the oracle ACCORD estimator (Lemma A.8) from arXiv:2412.11554v4, using standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal Matrix Topology

section OracleControlLemmaA8
variable {p : ℕ}

private theorem accordDom_pos' {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p)
    (i : Fin p) : 0 < Ω i i :=
  mem_accordDom_iff.mp hΩ i

private theorem isSymm_of_posDef' {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.isHermitian.eq

private theorem mem_matrixSupport_swap_iff {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.IsSymm)
    (ij : Fin p × Fin p) : ij.swap ∈ matrixSupport Θ ↔ ij ∈ matrixSupport Θ :=
  mem_matrixSupport_swap_iff_of_isSymm hΘ ij

private theorem diag_mem_matrixSupport_of_posDef {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ.PosDef) (i : Fin p) : (i, i) ∈ matrixSupport Θ :=
  mem_matrixSupport_iff.mpr (accordDom_pos' (PosDef.mem_accordDom hΘ) i).ne'

/-- Smooth hyperbolic approximation `u / √(u² + ε²)` to the real sign function. -/
noncomputable def signSmooth (ε u : ℝ) : ℝ := u / Real.sqrt (u ^ 2 + ε ^ 2)

/-- Definitional formula for `signSmooth`. -/
theorem signSmooth_def (ε u : ℝ) : signSmooth ε u = u / Real.sqrt (u ^ 2 + ε ^ 2) := by rfl

/-- Continuity of `signSmooth ε` for strictly positive smoothing parameter `ε > 0`. -/
theorem continuous_signSmooth (ε : ℝ) (hε : 0 < ε) : Continuous (signSmooth ε) :=
  continuous_id.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
    fun _ ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))

/-- Uniform bound `|signSmooth ε u| ≤ 1` for all `ε, u : ℝ`. -/
theorem abs_signSmooth_le_one (ε u : ℝ) : |signSmooth ε u| ≤ 1 := by
  by_cases h : Real.sqrt (u ^ 2 + ε ^ 2) = 0
  · simp [signSmooth, h]
  · have hpos : 0 < Real.sqrt (u ^ 2 + ε ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [signSmooth, abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- A matrix-valued map on `s` is `ContinuousOn` if each coordinate entry is `ContinuousOn`. -/
private theorem continuousOn_matrix_of_entries' {α m n : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → Matrix m n ℝ} (h : ∀ i j, ContinuousOn (fun a ↦ f a i j) s) :
    ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (h i j)

/-- Uniqueness of the oracle ACCORD estimator on `matrixSupport Θ*` whenever `Σ*, Θ*` are
positive definite, `S ≽ 0`, `λ ≥ 0`, and `κ_{Γ*} d ‖S - Σ*‖_∞ < 1`. -/
theorem isOracleAccordEstimator_unique_of_bdd {SigmaStar ΘStar S : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef)
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hκWd_lt : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
      Matrix.entryMaxNorm (S - SigmaStar) < 1)
    {Ω₁ Ω₂ : Matrix (Fin p) (Fin p) ℝ}
    (h1 : IsOracleAccordEstimator S (matrixSupport ΘStar) lam Ω₁)
    (h2 : IsOracleAccordEstimator S (matrixSupport ΘStar) lam Ω₂) :
    Ω₁ = Ω₂ := by
  have hDom := PosDef.mem_accordDom hΘ
  have hSymmS := isSymm_of_posDef' hSigma
  have hSymmΘ := isSymm_of_posDef' hΘ
  let S_supp := matrixSupport ΘStar
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hDom
  have hSupp_swap : ∀ ij : Fin p × Fin p, ij.swap ∈ S_supp ↔ ij ∈ S_supp :=
    mem_matrixSupport_swap_iff hSymmΘ
  let W := S - SigmaStar
  let Γ := accordPopHessian SigmaStar ΩStar
  let A := submatrixSS Γ S_supp
  have hA_unit : IsUnit A := isUnit_submatrixSS_accordPopHessian hSigma hΩDom S_supp
  obtain ⟨hDiag, hMulS, _⟩ := supportConstrainedAccord_solution_invariance hS hlam
    (isOracleAccordEstimator_iff.mp h1) (isOracleAccordEstimator_iff.mp h2)
  let D := Ω₁ - Ω₂
  have hD_supp : ∀ ij, ij ∉ S_supp → D ij.1 ij.2 = 0 := fun ij hij ↦ by
    have h1_zero := (isSupportConstrainedAccordEstimator_iff.mp
      (isOracleAccordEstimator_iff.mp h1)).2.1 ij hij
    have h2_zero := (isSupportConstrainedAccordEstimator_iff.mp
      (isOracleAccordEstimator_iff.mp h2)).2.1 ij hij
    simp [D, h1_zero, h2_zero]
  have hD_diag : D.diagPart = 0 := by
    dsimp only [D]
    rw [diagPart_sub, hDiag, sub_self]
  have hD_Sigma : D * SigmaStar = -D * W := by
    have hmul0 : D * (SigmaStar + W) = 0 := by
      simpa [W, add_sub_cancel] using hMulS
    rw [Matrix.mul_add] at hmul0
    rw [Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_left hmul0
  have hHessD : Γ *ᵥ vecColMajor D = vecColMajor (-D * W) := by
    rw [accordPopHessian_mulVec_vecColMajor hSymmS D, hD_diag, hD_Sigma,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hAD : A *ᵥ vecColMajorS S_supp D = vecColMajorS S_supp (-D * W) := by
    rw [submatrixSS_mulVec_vecColMajorS Γ S_supp hSupp_swap hD_supp, hHessD]
    ext ⟨⟨j, i⟩, h⟩; simp
  have hD_vec : vecColMajorS S_supp D = A⁻¹ *ᵥ vecColMajorS S_supp (-D * W) := by
    have hmulA : A⁻¹ *ᵥ (A *ᵥ vecColMajorS S_supp D) = vecColMajorS S_supp D := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit),
        Matrix.one_mulVec]
    rw [← hmulA, hAD]
  have hD_supp_sub : matrixSupport D ⊆ S_supp := fun ⟨i, j⟩ hij ↦ by
    rw [mem_matrixSupport_iff] at hij
    by_contra hns
    exact hij (hD_supp (i, j) hns)
  have hD_bound : Matrix.entryMaxNorm D ≤
      kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W *
        Matrix.entryMaxNorm D := by
    have hD_norm_eq : Matrix.entryMaxNorm D = ‖vecColMajorS S_supp D‖ := by
      rw [norm_vecColMajorS hSupp_swap]
      congr 1; ext i j; by_cases hij : (i, j) ∈ S_supp
      · simp [hij]
      · simp [hij, hD_supp (i, j) hij]
    have hDW_norm_le : ‖vecColMajorS S_supp (-D * W)‖ ≤
        (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm D * Matrix.entryMaxNorm W := by
      rw [norm_vecColMajorS hSupp_swap]
      calc Matrix.entryMaxNorm (restrictSupport S_supp (-D * W))
          ≤ Matrix.entryMaxNorm (-D * W) := entryMaxNorm_restrictSupport_le S_supp _
        _ = Matrix.entryMaxNorm (D * W) := by rw [Matrix.neg_mul, Matrix.entryMaxNorm_neg]
        _ ≤ Matrix.linftyOpNorm D * Matrix.entryMaxNorm W := entryMaxNorm_mul_le D W
        _ ≤ (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm D * Matrix.entryMaxNorm W :=
            mul_le_mul_of_nonneg_right (linftyOpNorm_le_of_support_subset hD_supp_sub)
              (Matrix.entryMaxNorm_nonneg W)
    calc Matrix.entryMaxNorm D
        = ‖A⁻¹ *ᵥ vecColMajorS S_supp (-D * W)‖ := by rw [hD_norm_eq, hD_vec]
      _ ≤ Matrix.linftyOpNorm A⁻¹ * ‖vecColMajorS S_supp (-D * W)‖ :=
          norm_mulVec_le_linftyOpNorm A⁻¹ _
      _ ≤ kappaGamma SigmaStar ΘStar *
            ((maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm D * Matrix.entryMaxNorm W) := by
          rw [← kappaGamma_def]
          exact mul_le_mul_of_nonneg_left hDW_norm_le (kappaGamma_nonneg SigmaStar ΘStar)
      _ = kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W *
            Matrix.entryMaxNorm D := by ring
  have hD_zero : Matrix.entryMaxNorm D = 0 := by
    by_contra hnz
    have hpos : 0 < Matrix.entryMaxNorm D :=
      lt_of_le_of_ne (Matrix.entryMaxNorm_nonneg D) (Ne.symm hnz)
    have hlt : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W *
        Matrix.entryMaxNorm D < Matrix.entryMaxNorm D := by
      nlinarith [hκWd_lt]
    linarith
  exact sub_eq_zero.mp ((Matrix.entryMaxNorm_eq_zero_iff D).mp hD_zero)

/-- Existence, uniqueness, and entrywise error bound for the oracle ACCORD estimator under
explicit bounds on `r = 3 κ_{Γ*} (κ_{Ω*} ‖S - Σ*‖_∞ + λ)` and `κ_{Γ*} d ‖S - Σ*‖_∞ ≤ 1 / 9`. -/
theorem oracle_accord_error_bound_of_bdd (hp : 1 ≤ p)
    {SigmaStar ΘStar S : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hr_g1 : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      1 / (3 * gammaOne ΘStar))
    (hr_g3 : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))
    (hκWd_le : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
        Matrix.entryMaxNorm (S - SigmaStar) ≤ 1 / 9) :
    (∃! ΩTilde, IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde) ∧
      ∀ ΩTilde, IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde →
        Matrix.entryMaxNorm (ΩTilde - trueAccordParam ΘStar) ≤
          3 * kappaGamma SigmaStar ΘStar *
            (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) := by
  have hDom := PosDef.mem_accordDom hΘ
  have hSymmS := isSymm_of_posDef' hSigma
  have hSymmΘ := isSymm_of_posDef' hΘ
  let S_supp := matrixSupport ΘStar
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hDom
  have hSupp_swap : ∀ ij : Fin p × Fin p, ij.swap ∈ S_supp ↔ ij ∈ S_supp :=
    mem_matrixSupport_swap_iff hSymmΘ
  let W := S - SigmaStar
  let r := 3 * kappaGamma SigmaStar ΘStar * (kappaOmega ΘStar * Matrix.entryMaxNorm W + lam)
  have hr_nn : 0 ≤ r := mul_nonneg (mul_nonneg (by norm_num) (kappaGamma_nonneg SigmaStar ΘStar))
    (add_nonneg (mul_nonneg (kappaOmega_nonneg ΘStar) (Matrix.entryMaxNorm_nonneg W)) hlam)
  have hκΓ_pos : 0 < kappaGamma SigmaStar ΘStar := kappaGamma_pos hp hSigma hΘ
  have hγ_pos : 0 < gammaOne ΘStar := gammaOne_pos_of_posDef hp hΘ
  let Γ := accordPopHessian SigmaStar ΩStar
  let A := submatrixSS Γ S_supp
  have hA_unit : IsUnit A := isUnit_submatrixSS_accordPopHessian hSigma hΩDom S_supp
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
  have heps_lim : Filter.Tendsto eps Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  let Zsmooth : ℝ → (S_supp → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun ε v i j ↦
    signSmooth ε (ΩStar i j + unvecColMajorS S_supp v i j)
  let F : ℝ → (S_supp → ℝ) → (S_supp → ℝ) := fun ε v ↦
    let Δ := unvecColMajorS S_supp v
    let M := -(accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W + lam • Zsmooth ε v)
    A⁻¹ *ᵥ vecColMajorS S_supp M
  have hBall_dom : ∀ v ∈ Metric.closedBall (0 : S_supp → ℝ) r,
      ΩStar + unvecColMajorS S_supp v ∈ accordDom p := fun v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hΔ_norm :
        Matrix.entryMaxNorm (unvecColMajorS S_supp v) ≤ 1 / (3 * gammaOne ΘStar) := by
      simpa [entryMaxNorm_unvecColMajorS] using hv.trans hr_g1
    exact (entryMaxNorm_accordDiagRemainder_le hp hDom hΔ_norm).1
  have hF_ball : ∀ ε (v : S_supp → ℝ), v ∈ Metric.closedBall (0 : S_supp → ℝ) r →
      F ε v ∈ Metric.closedBall (0 : S_supp → ℝ) r := fun ε v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    let Δ := unvecColMajorS S_supp v
    have hΔ_norm : Matrix.entryMaxNorm Δ ≤ r := by
      simpa [Δ, entryMaxNorm_unvecColMajorS] using hv
    have hΔ_g1 : Matrix.entryMaxNorm Δ ≤ 1 / (3 * gammaOne ΘStar) := hΔ_norm.trans hr_g1
    have hRem := (entryMaxNorm_accordDiagRemainder_le hp hDom hΔ_g1).2
    have hRem_κ :
        kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) ≤
          r / 2 := by
      calc kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ)
          ≤ kappaGamma SigmaStar ΘStar *
              ((3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * Matrix.entryMaxNorm Δ ^ 2) :=
            mul_le_mul_of_nonneg_left hRem hκΓ_pos.le
        _ ≤ kappaGamma SigmaStar ΘStar * ((3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * r ^ 2) := by
            gcongr; exact Matrix.entryMaxNorm_nonneg Δ
        _ = ((3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar * r) * r := by ring
        _ ≤ ((3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar *
              (1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))) * r := by
            gcongr
        _ = r / 2 := by
            have hne : gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar ≠ 0 := by positivity
            field_simp [hne]
    have hΔ_supp : matrixSupport Δ ⊆ S_supp := fun ⟨i, j⟩ hij ↦ by
      rw [mem_matrixSupport_iff] at hij
      by_contra hns
      have hns' : (j, i) ∉ S_supp := fun hs ↦ hns ((hSupp_swap (i, j)).mp hs)
      exact hij (by simp [Δ, unvecColMajorS_apply, hns'])
    have hΔW : kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (Δ * W) ≤ r / 9 := by
      have h1 : Matrix.entryMaxNorm (Δ * W) ≤ Matrix.linftyOpNorm Δ * Matrix.entryMaxNorm W :=
        entryMaxNorm_mul_le Δ W
      have h2 : Matrix.linftyOpNorm Δ ≤ (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm Δ :=
        linftyOpNorm_le_of_support_subset hΔ_supp
      calc kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (Δ * W)
          ≤ kappaGamma SigmaStar ΘStar * ((maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm Δ *
              Matrix.entryMaxNorm W) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_right h2 (Matrix.entryMaxNorm_nonneg W)))
              hκΓ_pos.le
        _ = (kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm W) *
              Matrix.entryMaxNorm Δ := by ring
        _ ≤ (1 / 9 : ℝ) * r :=
            mul_le_mul hκWd_le hΔ_norm (Matrix.entryMaxNorm_nonneg Δ) (by norm_num)
        _ = r / 9 := by ring
    have hΩW : Matrix.entryMaxNorm (ΩStar * W) ≤ kappaOmega ΘStar * Matrix.entryMaxNorm W := by
      rw [kappaOmega_def ΘStar]; exact entryMaxNorm_mul_le ΩStar W
    have hlamZ : Matrix.entryMaxNorm (lam • Zsmooth ε v) ≤ lam := by
      rw [Matrix.entryMaxNorm_smul, abs_of_nonneg hlam]
      refine mul_le_of_le_one_right hlam
        ((entryMaxNorm_le_iff_of_nonneg zero_le_one).mpr fun i j ↦ ?_)
      exact abs_signSmooth_le_one ε _
    have hM : Matrix.entryMaxNorm (-(accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W +
          lam • Zsmooth ε v)) ≤
        Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) +
          kappaOmega ΘStar * Matrix.entryMaxNorm W + Matrix.entryMaxNorm (Δ * W) + lam := by
      rw [Matrix.entryMaxNorm_neg]
      calc Matrix.entryMaxNorm
            (accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W + lam • Zsmooth ε v)
          ≤ Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W) +
              Matrix.entryMaxNorm (lam • Zsmooth ε v) := Matrix.entryMaxNorm_add_le _ _
        _ ≤ Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ + ΩStar * W) +
              Matrix.entryMaxNorm (Δ * W) + lam :=
            add_le_add (Matrix.entryMaxNorm_add_le _ _) hlamZ
        _ ≤ Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) +
              Matrix.entryMaxNorm (ΩStar * W) + Matrix.entryMaxNorm (Δ * W) + lam := by
            linarith [Matrix.entryMaxNorm_add_le (accordDiagRemainder ΩStar Δ) (ΩStar * W)]
        _ ≤ _ := by linarith
    have hnormM : ‖vecColMajorS S_supp (-(accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W +
          lam • Zsmooth ε v))‖ ≤
        Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) +
          kappaOmega ΘStar * Matrix.entryMaxNorm W + Matrix.entryMaxNorm (Δ * W) + lam := by
      rw [norm_vecColMajorS hSupp_swap]
      exact (entryMaxNorm_restrictSupport_le S_supp _).trans hM
    calc ‖F ε v‖ ≤ Matrix.linftyOpNorm A⁻¹ * ‖vecColMajorS S_supp
            (-(accordDiagRemainder ΩStar Δ + ΩStar * W + Δ * W + lam • Zsmooth ε v))‖ :=
          norm_mulVec_le_linftyOpNorm A⁻¹ _
      _ ≤ kappaGamma SigmaStar ΘStar *
            (Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) +
              kappaOmega ΘStar * Matrix.entryMaxNorm W + Matrix.entryMaxNorm (Δ * W) + lam) := by
          rw [← kappaGamma_def]
          exact mul_le_mul_of_nonneg_left hnormM hκΓ_pos.le
      _ = kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (accordDiagRemainder ΩStar Δ) +
            kappaGamma SigmaStar ΘStar * Matrix.entryMaxNorm (Δ * W) +
            kappaGamma SigmaStar ΘStar * (kappaOmega ΘStar * Matrix.entryMaxNorm W + lam) := by
          ring
      _ ≤ r / 2 + r / 9 + r / 3 := by
          have h3 : kappaGamma SigmaStar ΘStar *
              (kappaOmega ΘStar * Matrix.entryMaxNorm W + lam) = r / 3 := by dsimp [r]; ring
          linarith
      _ ≤ r := by linarith
  have hF_cont : ∀ ε, 0 < ε → ContinuousOn (F ε) (Metric.closedBall (0 : S_supp → ℝ) r) :=
    fun ε hε ↦ by
      let B : Set (S_supp → ℝ) := Metric.closedBall (0 : S_supp → ℝ) r
      have h_unvec_entry : ∀ i j : Fin p,
          Continuous (fun v : S_supp → ℝ ↦ unvecColMajorS S_supp v i j) := fun i j ↦ by
        by_cases hij : (j, i) ∈ S_supp
        · simp only [unvecColMajorS_apply, hij, ↓reduceDIte]
          exact continuous_apply (⟨(j, i), hij⟩ : S_supp)
        · simp only [unvecColMajorS_apply, hij, ↓reduceDIte]; exact continuous_const
      have h_rem_entry : ∀ i j : Fin p, ContinuousOn
          (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v) i j) B :=
        fun i j ↦ by
          by_cases hij : i = j
          · subst hij
            refine ContinuousOn.congr ?_ (fun v hv ↦
              accordDiagRemainder_apply_diag hΩDom (hBall_dom v hv) i)
            have hnum : ContinuousOn (fun v : S_supp → ℝ ↦ -(unvecColMajorS S_supp v i i) ^ 2) B :=
              ((h_unvec_entry i i).pow 2).neg.continuousOn
            have hden : ContinuousOn (fun v : S_supp → ℝ ↦
                (ΩStar i i) ^ 2 * (ΩStar i i + unvecColMajorS S_supp v i i)) B :=
              (continuous_const.mul (continuous_const.add (h_unvec_entry i i))).continuousOn
            refine hnum.div hden fun v hv ↦ ne_of_gt ?_
            exact mul_pos (sq_pos_of_pos (accordDom_pos' hΩDom i))
              (accordDom_pos' (hBall_dom v hv) i)
          · exact ContinuousOn.congr (f := fun _ ↦ (0 : ℝ)) continuousOn_const fun v _ ↦
              accordDiagRemainder_apply_of_ne ΩStar _ hij
      have h_unvec_mat : Continuous (fun v : S_supp → ℝ ↦ unvecColMajorS S_supp v) :=
        continuous_matrix h_unvec_entry
      have h_dW : Continuous (fun v : S_supp → ℝ ↦ unvecColMajorS S_supp v * W) :=
        h_unvec_mat.mul continuous_const
      have h_Z : Continuous (fun v : S_supp → ℝ ↦ Zsmooth ε v) := continuous_matrix fun i j ↦
        (continuous_signSmooth ε hε).comp (continuous_const.add (h_unvec_entry i j))
      have h_M : ContinuousOn (fun v : S_supp → ℝ ↦
          -(accordDiagRemainder ΩStar (unvecColMajorS S_supp v) + ΩStar * W +
            unvecColMajorS S_supp v * W + lam • Zsmooth ε v)) B := by
        have h1 : ContinuousOn
            (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v)) B :=
          continuousOn_matrix_of_entries' h_rem_entry
        have h2 : ContinuousOn
            (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v) + ΩStar * W)
            B :=
          h1.add continuousOn_const
        have h3 : ContinuousOn
            (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v) + ΩStar * W +
              unvecColMajorS S_supp v * W) B :=
          h2.add h_dW.continuousOn
        have h4 : ContinuousOn
            (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v) + ΩStar * W +
              unvecColMajorS S_supp v * W + lam • Zsmooth ε v) B :=
          h3.add (h_Z.continuousOn.const_smul lam)
        exact h4.neg
      have h_vecM : ContinuousOn (fun v : S_supp → ℝ ↦
          vecColMajorS S_supp (-(accordDiagRemainder ΩStar (unvecColMajorS S_supp v) + ΩStar * W +
            unvecColMajorS S_supp v * W + lam • Zsmooth ε v))) B := by
        rw [continuousOn_pi]; intro ji
        rw [continuousOn_iff_continuous_domRestrict] at h_M ⊢
        have h_entry : Continuous (fun y : B ↦
            (-(accordDiagRemainder ΩStar (unvecColMajorS S_supp y.1) + ΩStar * W +
              unvecColMajorS S_supp y.1 * W + lam • Zsmooth ε y.1)) ji.1.2 ji.1.1) :=
          (continuous_apply ji.1.1).comp ((continuous_apply ji.1.2).comp h_M)
        exact h_entry.congr fun y ↦ by simp [Set.domRestrict_apply, vecColMajorS_apply]
      rw [continuousOn_iff_continuous_domRestrict] at h_vecM ⊢
      exact continuous_const.matrix_mulVec h_vecM
  have hFixed : ∀ k : ℕ, ∃ v ∈ Metric.closedBall (0 : S_supp → ℝ) r, F (eps k) v = v := fun k ↦ by
    let B : Set (S_supp → ℝ) := Metric.closedBall (0 : S_supp → ℝ) r
    have hcont : Continuous (fun y : B ↦ (⟨F (eps k) y.1, hF_ball (eps k) y.1 y.2⟩ : B)) :=
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp (hF_cont (eps k) (heps_pos k))) _
    obtain ⟨⟨v, hv⟩, hfix⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : S_supp → ℝ) hr_nn
      ⟨fun y ↦ ⟨F (eps k) y.1, hF_ball (eps k) y.1 y.2⟩, hcont⟩
    exact ⟨v, hv, congrArg Subtype.val hfix⟩
  choose v_seq hv_ball hv_fix using hFixed
  let Z_seq : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦ Zsmooth (eps k) (v_seq k)
  let Z_box : Set (Fin p → Fin p → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hZ_mem : ∀ k, (fun i j ↦ Z_seq k i j) ∈ Z_box := fun k i _ j _ ↦
    abs_le.mp (abs_signSmooth_le_one (eps k) _)
  have hZ_compact : IsCompact Z_box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨vBar, hvBar_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (isCompact_closedBall (0 : S_supp → ℝ) r).tendsto_subseq hv_ball
  obtain ⟨ZBar_fn, hZBar_mem, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    hZ_compact.tendsto_subseq (fun k ↦ hZ_mem (φ₁ k))
  let ZBar : Matrix (Fin p) (Fin p) ℝ := Matrix.of ZBar_fn
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hv_lim : Filter.Tendsto (fun k ↦ v_seq (φ k)) Filter.atTop (𝓝 vBar) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hZ_lim : Filter.Tendsto (fun k ↦ Z_seq (φ k)) Filter.atTop (𝓝 ZBar) := by
    change Filter.Tendsto (fun k ↦ Matrix.of (fun i j ↦ Z_seq (φ k) i j)) Filter.atTop
      (𝓝 (Matrix.of ZBar_fn))
    exact ((continuous_matrix fun i j ↦
      (continuous_apply j).comp (continuous_apply i)).tendsto ZBar_fn).comp hφ₂_lim
  have heps_sub : Filter.Tendsto (fun k ↦ eps (φ k)) Filter.atTop (𝓝 0) :=
    heps_lim.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop
  let ΔBar : Matrix (Fin p) (Fin p) ℝ := unvecColMajorS S_supp vBar
  let ΩBar : Matrix (Fin p) (Fin p) ℝ := ΩStar + ΔBar
  have hΩBar_dom : ΩBar ∈ accordDom p := hBall_dom vBar hvBar_mem
  have hΔBar_supp : ∀ ij, ij ∉ S_supp → ΔBar ij.1 ij.2 = 0 := fun ⟨i, j⟩ hij ↦ by
    have hns' : (j, i) ∉ S_supp := fun hs ↦ hij ((hSupp_swap (i, j)).mp hs)
    simp [ΔBar, unvecColMajorS_apply, hns']
  have hΩBar_supp : ∀ ij, ij ∉ S_supp → ΩBar ij.1 ij.2 = 0 := fun ⟨i, j⟩ hij ↦ by
    have h1 : ΩStar i j = 0 := by
      by_contra hnz
      have hmem : (i, j) ∈ matrixSupport ΩStar := mem_matrixSupport_iff.mpr hnz
      rw [matrixSupport_trueAccordParam hDom] at hmem
      exact hij hmem
    simp [ΩBar, h1, hΔBar_supp (i, j) hij]
  have hZBar_sub : MemEntryL1Subdiff ΩBar ZBar := by
    rw [memEntryL1Subdiff_iff]; intro i j
    refine ⟨fun hne ↦ ?_, fun _ ↦ hZBar_mem i trivial j trivial⟩
    have h_entry_lim : Filter.Tendsto
        (fun k ↦ ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j)
        Filter.atTop (𝓝 (ΩBar i j)) := by
      by_cases hij : (j, i) ∈ S_supp
      · simp only [unvecColMajorS_apply, hij, ↓reduceDIte]
        have hcomp := (tendsto_pi_nhds.mp hv_lim) ⟨(j, i), hij⟩
        simpa [ΩBar, ΔBar, unvecColMajorS_apply, hij] using tendsto_const_nhds.add hcomp
      · simp [ΩBar, ΔBar, unvecColMajorS_apply, hij]
    have h_sgn : Filter.Tendsto
        (fun k ↦ Z_seq (φ k) i j) Filter.atTop (𝓝 (Real.sign (ΩBar i j))) := by
      have h_half : ∀ᶠ k in Filter.atTop,
          |ΩBar i j| / 2 < |ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j| := by
        have h_abs := h_entry_lim.abs
        have hlt : |ΩBar i j| / 2 < |ΩBar i j| := half_lt_self (abs_pos.mpr hne)
        exact h_abs.eventually (eventually_gt_nhds hlt)
      have h_same_sign : ∀ᶠ k in Filter.atTop,
          Real.sign (ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j) =
            Real.sign (ΩBar i j) := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · filter_upwards [h_entry_lim.eventually (eventually_lt_nhds hneg)] with k hk
          rw [Real.sign_of_neg hk, Real.sign_of_neg hneg]
        · filter_upwards [h_entry_lim.eventually (eventually_gt_nhds hpos)] with k hk
          rw [Real.sign_of_pos hk, Real.sign_of_pos hpos]
      have h_diff_zero : Filter.Tendsto
          (fun k ↦ signSmooth (eps (φ k))
            (ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j) -
              Real.sign (ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j))
          Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        have h_eps_small : ∀ᶠ k in Filter.atTop,
            eps (φ k) ^ 2 / ((|ΩBar i j| / 2) ^ 2) < η := by
          have h_tend : Filter.Tendsto
              (fun k ↦ eps (φ k) ^ 2 / ((|ΩBar i j| / 2) ^ 2)) Filter.atTop (𝓝 0) := by
            simpa using (heps_sub.pow 2).div_const ((|ΩBar i j| / 2) ^ 2)
          exact h_tend.eventually (eventually_lt_nhds hη)
        rw [Filter.eventually_atTop] at h_half h_eps_small
        obtain ⟨N₁, hN₁⟩ := h_half
        obtain ⟨N₂, hN₂⟩ := h_eps_small
        refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
        have hk_abs := hN₁ k ((le_max_left N₁ N₂).trans hk)
        have hk_eps := hN₂ k ((le_max_right N₁ N₂).trans hk)
        let u := ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j
        have hu_pos : 0 < |u| := lt_trans (by positivity) hk_abs
        have hu_ne : u ≠ 0 := abs_pos.mp hu_pos
        have hsqrt_pos : 0 < Real.sqrt (u ^ 2 + eps (φ k) ^ 2) := by positivity
        have hdiff_bound : |signSmooth (eps (φ k)) u - Real.sign u| ≤
            eps (φ k) ^ 2 / u ^ 2 := by
          have hsgn_eq : Real.sign u = u / |u| := by
            rcases lt_or_gt_of_ne hu_ne with hn | hp'
            · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg_self hn.ne]
            · rw [Real.sign_of_pos hp', abs_of_pos hp', div_self hp'.ne']
          rw [signSmooth, hsgn_eq]
          have h1 : u / Real.sqrt (u ^ 2 + eps (φ k) ^ 2) - u / |u| =
              u * (|u| - Real.sqrt (u ^ 2 + eps (φ k) ^ 2)) /
                (Real.sqrt (u ^ 2 + eps (φ k) ^ 2) * |u|) := by
            field_simp [hsqrt_pos.ne', hu_pos.ne']
          rw [h1, abs_div, abs_mul, abs_of_pos (mul_pos hsqrt_pos hu_pos)]
          have hconj : (Real.sqrt (u ^ 2 + eps (φ k) ^ 2) - |u|) *
              (Real.sqrt (u ^ 2 + eps (φ k) ^ 2) + |u|) = eps (φ k) ^ 2 := by
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + eps (φ k) ^ 2), sq_abs u]
          have hgap : |(|u| - Real.sqrt (u ^ 2 + eps (φ k) ^ 2))| ≤
              eps (φ k) ^ 2 / (2 * |u|) := by
            have hge : |u| ≤ Real.sqrt (u ^ 2 + eps (φ k) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
            rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
            have hsum_ge : 2 * |u| ≤ Real.sqrt (u ^ 2 + eps (φ k) ^ 2) + |u| := by linarith
            calc Real.sqrt (u ^ 2 + eps (φ k) ^ 2) - |u|
                = eps (φ k) ^ 2 / (Real.sqrt (u ^ 2 + eps (φ k) ^ 2) + |u|) := by
                  field_simp [(by positivity : Real.sqrt (u ^ 2 + eps (φ k) ^ 2) + |u| ≠ 0)]
                  linarith [hconj]
              _ ≤ eps (φ k) ^ 2 / (2 * |u|) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsum_ge
          calc |u| * |(|u| - Real.sqrt (u ^ 2 + eps (φ k) ^ 2))| /
                  (Real.sqrt (u ^ 2 + eps (φ k) ^ 2) * |u|)
              ≤ |u| * (eps (φ k) ^ 2 / (2 * |u|)) / (|u| * |u|) := by
                gcongr
                rw [← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
            _ ≤ eps (φ k) ^ 2 / u ^ 2 := by
                rw [← sq_abs u]; field_simp [hu_pos.ne']
                linarith [sq_nonneg (eps (φ k))]
        have h_u2 : (|ΩBar i j| / 2) ^ 2 < u ^ 2 := by
          rw [← sq_abs u]
          exact sq_lt_sq' (by linarith [abs_nonneg u, abs_nonneg (ΩBar i j)]) hk_abs
        have h_final : |signSmooth (eps (φ k)) u - Real.sign u| < η :=
          lt_of_le_of_lt (hdiff_bound.trans
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h_u2.le)) hk_eps
        change dist (signSmooth (eps (φ k)) u - Real.sign u) 0 < η
        rwa [Real.dist_eq, sub_zero]
      have h_sgn_ev : Filter.Tendsto
          (fun k ↦ Real.sign (ΩStar i j + unvecColMajorS S_supp (v_seq (φ k)) i j))
          Filter.atTop (𝓝 (Real.sign (ΩBar i j))) :=
        tendsto_const_nhds.congr' (h_same_sign.mono fun k hk ↦ hk.symm)
      simpa [Z_seq, Zsmooth] using h_diff_zero.add h_sgn_ev
    have hZ_entry : Filter.Tendsto (fun k ↦ Z_seq (φ k) i j) Filter.atTop (𝓝 (ZBar i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hZ_lim) i)) j
    exact tendsto_nhds_unique hZ_entry h_sgn
  have hF_lim : Filter.Tendsto (fun k ↦ F (eps (φ k)) (v_seq (φ k))) Filter.atTop
      (𝓝 (A⁻¹ *ᵥ vecColMajorS S_supp (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W +
        ΔBar * W + lam • ZBar)))) := by
    let B : Set (S_supp → ℝ) := Metric.closedBall (0 : S_supp → ℝ) r
    have h_unvec_entry : ∀ i j : Fin p,
        Continuous (fun v : S_supp → ℝ ↦ unvecColMajorS S_supp v i j) := fun i j ↦ by
      by_cases hij : (j, i) ∈ S_supp
      · simp only [unvecColMajorS_apply, hij, ↓reduceDIte]
        exact continuous_apply (⟨(j, i), hij⟩ : S_supp)
      · simp only [unvecColMajorS_apply, hij, ↓reduceDIte]; exact continuous_const
    have h_unvec_tend : Filter.Tendsto (fun k ↦ unvecColMajorS S_supp (v_seq (φ k)))
        Filter.atTop (𝓝 ΔBar) :=
      (continuous_matrix h_unvec_entry).tendsto vBar |>.comp hv_lim
    have h_rem_tend : Filter.Tendsto
        (fun k ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp (v_seq (φ k))))
        Filter.atTop (𝓝 (accordDiagRemainder ΩStar ΔBar)) := by
      have h_rem_cont : ContinuousOn
          (fun v : S_supp → ℝ ↦ accordDiagRemainder ΩStar (unvecColMajorS S_supp v)) B :=
        continuousOn_matrix_of_entries' fun i j ↦ by
          by_cases hij : i = j
          · subst hij
            refine ContinuousOn.congr ?_ (fun v hv ↦
              accordDiagRemainder_apply_diag hΩDom (hBall_dom v hv) i)
            have hnum : ContinuousOn (fun v : S_supp → ℝ ↦ -(unvecColMajorS S_supp v i i) ^ 2) B :=
              ((h_unvec_entry i i).pow 2).neg.continuousOn
            have hden : ContinuousOn (fun v : S_supp → ℝ ↦
                (ΩStar i i) ^ 2 * (ΩStar i i + unvecColMajorS S_supp v i i)) B :=
              (continuous_const.mul (continuous_const.add (h_unvec_entry i i))).continuousOn
            refine hnum.div hden fun v hv ↦ ne_of_gt ?_
            exact mul_pos (sq_pos_of_pos (accordDom_pos' hΩDom i))
              (accordDom_pos' (hBall_dom v hv) i)
          · exact ContinuousOn.congr (f := fun _ ↦ (0 : ℝ)) continuousOn_const fun v _ ↦
              accordDiagRemainder_apply_of_ne ΩStar _ hij
      exact (h_rem_cont.continuousWithinAt hvBar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
          (Filter.Eventually.of_forall fun k ↦ hv_ball (φ k)))
    have h_dW_tend : Filter.Tendsto
        (fun k ↦ unvecColMajorS S_supp (v_seq (φ k)) * W) Filter.atTop (𝓝 (ΔBar * W)) :=
      (continuous_id.mul continuous_const).tendsto ΔBar |>.comp h_unvec_tend
    have h_M_tend : Filter.Tendsto
        (fun k ↦ -(accordDiagRemainder ΩStar (unvecColMajorS S_supp (v_seq (φ k))) +
          ΩStar * W + unvecColMajorS S_supp (v_seq (φ k)) * W + lam • Z_seq (φ k)))
        Filter.atTop
        (𝓝 (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar))) :=
      (((h_rem_tend.add tendsto_const_nhds).add h_dW_tend).add
        (tendsto_const_nhds.smul hZ_lim)).neg
    have h_vec_tend : Filter.Tendsto
        (fun k ↦ vecColMajorS S_supp (-(accordDiagRemainder ΩStar
          (unvecColMajorS S_supp (v_seq (φ k))) + ΩStar * W +
          unvecColMajorS S_supp (v_seq (φ k)) * W + lam • Z_seq (φ k))))
        Filter.atTop
        (𝓝 (vecColMajorS S_supp (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W +
          ΔBar * W + lam • ZBar)))) := by
      rw [tendsto_pi_nhds]; intro ji
      have h_comp := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_M_tend) ji.1.2)) ji.1.1
      simpa [vecColMajorS_apply] using h_comp
    exact (continuous_const.matrix_mulVec continuous_id).tendsto _ |>.comp h_vec_tend
  have hF_fix_lim : vBar = A⁻¹ *ᵥ vecColMajorS S_supp
      (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar)) := by
    have h1 : Filter.Tendsto (fun k ↦ F (eps (φ k)) (v_seq (φ k))) Filter.atTop (𝓝 vBar) :=
      hv_lim.congr fun k ↦ (hv_fix (φ k)).symm
    exact tendsto_nhds_unique h1 hF_lim
  have hA_bar : A *ᵥ vecColMajorS S_supp ΔBar = vecColMajorS S_supp
      (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar)) := by
    have hmul : A *ᵥ (A⁻¹ *ᵥ vecColMajorS S_supp
        (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar))) =
        vecColMajorS S_supp
          (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar)) := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit),
        Matrix.one_mulVec]
    calc A *ᵥ vecColMajorS S_supp ΔBar
        = A *ᵥ vBar := by simp [ΔBar]
      _ = A *ᵥ (A⁻¹ *ᵥ vecColMajorS S_supp
            (-(accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar))) := by
          rw [← hF_fix_lim]
      _ = _ := hmul
  have hGrad_id : -ΩBar.diagPart⁻¹ + ΩBar * S + lam • ZBar =
      (ΔBar * SigmaStar + ΩStar.diagPart⁻¹ * ΔBar.diagPart * ΩStar.diagPart⁻¹) +
        (accordDiagRemainder ΩStar ΔBar + ΩStar * W + ΔBar * W + lam • ZBar) := by
    have hdiag_split : -ΩBar.diagPart⁻¹ =
        ΩStar.diagPart⁻¹ * ΔBar.diagPart * ΩStar.diagPart⁻¹ - ΩStar.diagPart⁻¹ +
          accordDiagRemainder ΩStar ΔBar := by
      rw [accordDiagRemainder_def]; dsimp only [ΩBar]; abel
    have hS_split : S = SigmaStar + W := by simp [W]
    have hΩW_cov : ΩStar * SigmaStar = ΩStar.diagPart⁻¹ := trueAccordParam_mul_cov hDom hInv
    rw [hdiag_split, hS_split, show ΩBar = ΩStar + ΔBar by rfl]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hΩW_cov]
    abel
  have hSS_eq : restrictSupport S_supp (-ΩBar.diagPart⁻¹ + ΩBar * S + lam • ZBar) = 0 := by
    ext i j
    rw [restrictSupport_apply, Matrix.zero_apply]
    by_cases hij : (i, j) ∈ S_supp
    · simp only [hij, ↓reduceIte]
      have hij_swap : (j, i) ∈ S_supp := (hSupp_swap (j, i)).mp (by simpa using hij)
      have hrow := congr_fun hA_bar ⟨(j, i), hij_swap⟩
      have hA_eq : (A *ᵥ vecColMajorS S_supp ΔBar) ⟨(j, i), hij_swap⟩ =
          (ΔBar * SigmaStar + ΩStar.diagPart⁻¹ * ΔBar.diagPart * ΩStar.diagPart⁻¹) i j := by
        rw [submatrixSS_mulVec_vecColMajorS Γ S_supp hSupp_swap hΔBar_supp,
          accordPopHessian_mulVec_vecColMajor hSymmS ΔBar]
        dsimp only
        rw [vecColMajor_apply]
      have hEntry := congr_fun (congr_fun hGrad_id i) j
      simp only [vecColMajorS_apply, Matrix.neg_apply] at hrow
      rw [hA_eq] at hrow
      simp only [Matrix.add_apply] at hEntry hrow ⊢
      linarith
    · simp [hij]
  have hΩBar_est : IsOracleAccordEstimator S S_supp lam ΩBar :=
    isOracleAccordEstimator_iff.mpr <|
      (isSupportConstrainedAccordEstimator_iff_exists_kkt hS hlam
        (diag_mem_matrixSupport_of_posDef hΘ)).mpr
        ⟨ZBar, isSupportConstrainedAccordKKT_iff.mpr
          ⟨hΩBar_dom, hΩBar_supp, hZBar_sub, hSS_eq⟩⟩
  have hΩBar_bound : Matrix.entryMaxNorm (ΩBar - ΩStar) ≤ r := by
    rw [show ΩBar - ΩStar = ΔBar by simp [ΩBar], entryMaxNorm_unvecColMajorS]
    simpa [Metric.mem_closedBall, dist_zero_right] using hvBar_mem
  have hUniq : ∀ ΩTilde, IsOracleAccordEstimator S S_supp lam ΩTilde → ΩTilde = ΩBar :=
    fun ΩTilde hTilde ↦
      isOracleAccordEstimator_unique_of_bdd hSigma hΘ hS hlam
        (lt_of_le_of_lt hκWd_le (by norm_num)) hTilde hΩBar_est
  refine ⟨⟨ΩBar, hΩBar_est, hUniq⟩, fun ΩTilde hTilde ↦ ?_⟩
  rw [hUniq ΩTilde hTilde]
  exact hΩBar_bound

/-- Existence, uniqueness, and entrywise error control for the oracle ACCORD estimator when
`r = 3 κ_{Γ*} (κ_{Ω*} ‖S - Σ*‖_∞ + λ)` is bounded by
`min (1 / (3 γ₁)) (min (1 / (3 γ₁³ κ_{Γ*})) (κ_{Ω*} / (3 d)))`. -/
theorem oracle_accord_error_bound (hp : 1 ≤ p) {SigmaStar ΘStar S : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1)
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (hr : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      min (1 / (3 * gammaOne ΘStar))
        (min (1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar))
          (kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ))))) :
    (∃! ΩTilde, IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde) ∧
      ∀ ΩTilde, IsOracleAccordEstimator S (matrixSupport ΘStar) lam ΩTilde →
        Matrix.entryMaxNorm (ΩTilde - trueAccordParam ΘStar) ≤
          3 * kappaGamma SigmaStar ΘStar *
            (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) := by
  have hr_g1 : 3 * kappaGamma SigmaStar ΘStar *
      (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      1 / (3 * gammaOne ΘStar) :=
    hr.trans (min_le_left _ _)
  have hr_g3 : 3 * kappaGamma SigmaStar ΘStar *
      (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      1 / (3 * gammaOne ΘStar ^ 3 * kappaGamma SigmaStar ΘStar) :=
    hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_d : 3 * kappaGamma SigmaStar ΘStar *
      (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) ≤
      kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)) :=
    hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκΩ_pos : 0 < kappaOmega ΘStar := kappaOmega_pos_of_posDef hp hΘ
  have hd_pos : (0 : ℝ) < (maxRowDegree ΘStar : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (maxRowDegree_pos_of_posDef hp hΘ))
  have hκWd_le : kappaGamma SigmaStar ΘStar * (maxRowDegree ΘStar : ℝ) *
      Matrix.entryMaxNorm (S - SigmaStar) ≤ 1 / 9 := by
    have h1 : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar)) ≤
        3 * kappaGamma SigmaStar ΘStar *
          (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) + lam) := by
      have : 0 ≤ 3 * kappaGamma SigmaStar ΘStar * lam :=
        mul_nonneg (mul_nonneg (by norm_num) (kappaGamma_nonneg SigmaStar ΘStar)) hlam
      linarith
    have h2 : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar)) ≤
        kappaOmega ΘStar / (3 * (maxRowDegree ΘStar : ℝ)) := h1.trans hr_d
    have h3 : 3 * kappaGamma SigmaStar ΘStar *
        (kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar)) *
        (3 * (maxRowDegree ΘStar : ℝ)) ≤ kappaOmega ΘStar :=
      (le_div_iff₀ (by positivity)).mp h2
    have h4 : kappaOmega ΘStar * (9 * kappaGamma SigmaStar ΘStar *
        (maxRowDegree ΘStar : ℝ) * Matrix.entryMaxNorm (S - SigmaStar)) ≤
        kappaOmega ΘStar * 1 := by
      nlinarith
    linarith [le_of_mul_le_mul_left h4 hκΩ_pos]
  exact oracle_accord_error_bound_of_bdd hp hSigma hΘ hInv hS hlam hr_g1 hr_g3 hκWd_le

end OracleControlLemmaA8

end Papers.arxiv_2412_11554
