module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SBAL
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Enhanced Barrier-Smoothing Algorithm Specifications, Invariants, and Metrics

Calculus and local Lipschitz properties of $\theta_{\lambda,\mu}^c$, upper-level residual
$\sigma^\lambda$, box projections, formal specification `IsEBSARun` of Algorithm 4.1, basic
parameter invariants, multiplier boundedness force-to-$K_2$ theorem, and numerical metrics.

## Main declarations

- `Papers.arxiv_2408_09661.hasDerivAt_half_max_zero_sq`, `projLambda`, `projMu`,
  `BilevelProblem.hasGradientAt_upperAugLagrangian`, `hasGradientAt_upperAugLagrangian_x`,
  `hasGradientAt_upperAugLagrangian_y`, `exists_lipschitzOnWith_upperAugLagrangian_closedBall`,
  `exists_lipschitzOnWith_gradient_upperAugLagrangian_closedBall`, `upperResidual`.
- `Papers.arxiv_2408_09661.EBSASettings`, `EBSASequence`, `BilevelProblem.IsEBSARun`,
  `BilevelProblem.IsEBSARun.infinite_inK2_of_infinite_inStationary_of_bdd_multipliers`.
- `Papers.arxiv_2408_09661.BilevelProblem.infeasMeasure`, `relObjGapUpper`, `relObjGapLower`,
  `ebsaResidual`, `ebsaShouldStop`.

## Source correspondence

- `arXiv:2408.09661v2`, Section 4.1 (`\label{algo3-1}`, lines 1927-2164) and
  Section 5 (`Infease`, $R_F$, $R_f$, `Res_k`, lines 3024-3064).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient NNReal

/-! ### Upper-Level Augmented Lagrangian Calculus, Residual, and Box Projections -/
/-- Derivative of the squared positive-part penalty $s \mapsto \frac{1}{2}\max(0, s)^2$. -/
theorem hasDerivAt_half_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * max (0 : ℝ) s ^ 2) (max (0 : ℝ) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left hs.le])).congr_deriv
      (by rw [max_eq_left ht.le])
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.isBigO_of_le' (c := 1) (𝓝 0) fun h ↦ ?_).trans_isLittleO
      (by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).isLittleO)
    have hsq := (pow_le_pow_left₀ (le_max_left 0 h) (max_le (abs_nonneg h) (le_abs_self h))
      2).trans_eq (sq_abs h)
    simp only [zero_add, max_self, smul_zero, sub_zero, Real.norm_eq_abs, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
  · rw [max_eq_right ht.le]
    exact (by convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring :
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right hs.le])

private lemma norm_euclidean_le_of_abs_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i : Fin n, |v i| ≤ M) : ‖v‖ ≤ Real.sqrt n * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simp only [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

/-- Euclidean projection of upper-level inequality multipliers onto $[0, \lambda_{\max}]^p$. -/
noncomputable def projLambda {p : ℕ} (lamMax : ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  BoxProjection.extendedEuclideanBoxProj (fun _ ↦ ((0 : ℝ) : EReal)) (fun _ ↦ (lamMax : EReal)) lam
theorem projLambda_def {p : ℕ} (lamMax : ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    projLambda lamMax lam = BoxProjection.extendedEuclideanBoxProj
      (fun _ ↦ ((0 : ℝ) : EReal)) (fun _ ↦ (lamMax : EReal)) lam := by rfl
@[simp, grind =]
theorem projLambda_apply {p : ℕ} (lamMax : ℝ) (lam : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    projLambda lamMax lam i = max (min (lam i) lamMax) 0 := by
  rw [projLambda, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]
theorem projLambda_mem_Icc {p : ℕ} {lamMax : ℝ} (h : 0 ≤ lamMax) (lam : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : projLambda lamMax lam i ∈ Set.Icc 0 lamMax := by
  rw [projLambda_apply]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) h⟩
theorem norm_projLambda_le {p : ℕ} {lamMax : ℝ} (h : 0 ≤ lamMax)
    (lam : EuclideanSpace ℝ (Fin p)) : ‖projLambda lamMax lam‖ ≤ Real.sqrt p * lamMax :=
  norm_euclidean_le_of_abs_le h fun i ↦ by
    have hi := projLambda_mem_Icc h lam i; rw [abs_of_nonneg hi.1]; exact hi.2

/-- Euclidean projection of upper-level equality multipliers onto $[\mu_{\min}, \mu_{\max}]^q$. -/
noncomputable def projMu {q : ℕ} (muMin muMax : ℝ) (mu : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  BoxProjection.extendedEuclideanBoxProj (fun _ ↦ (muMin : EReal)) (fun _ ↦ (muMax : EReal)) mu
theorem projMu_def {q : ℕ} (muMin muMax : ℝ) (mu : EuclideanSpace ℝ (Fin q)) :
    projMu muMin muMax mu = BoxProjection.extendedEuclideanBoxProj
      (fun _ ↦ (muMin : EReal)) (fun _ ↦ (muMax : EReal)) mu := by rfl
@[simp, grind =]
theorem projMu_apply {q : ℕ} (muMin muMax : ℝ) (mu : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    projMu muMin muMax mu j = max (min (mu j) muMax) muMin := by
  rw [projMu, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]
theorem projMu_mem_Icc {q : ℕ} {muMin muMax : ℝ} (h : muMin ≤ muMax)
    (mu : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    projMu muMin muMax mu j ∈ Set.Icc muMin muMax := by
  rw [projMu_apply]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) h⟩
theorem abs_projMu_le {q : ℕ} {muMin muMax : ℝ} (h : muMin ≤ muMax)
    (mu : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    |projMu muMin muMax mu j| ≤ max |muMin| |muMax| := by
  have hj := projMu_mem_Icc h mu j
  exact abs_le.mpr ⟨by linarith [neg_abs_le muMin, le_max_left |muMin| |muMax|, hj.1],
    by linarith [le_abs_self muMax, le_max_right |muMin| |muMax|, hj.2]⟩
theorem norm_projMu_le {q : ℕ} {muMin muMax : ℝ} (h : muMin ≤ muMax)
    (mu : EuclideanSpace ℝ (Fin q)) :
    ‖projMu muMin muMax mu‖ ≤ Real.sqrt q * max |muMin| |muMax| :=
  norm_euclidean_le_of_abs_le ((abs_nonneg _).trans (le_max_left _ _)) (abs_projMu_le h mu)

private lemma hasGradientAt_augLag_abstract {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p q : ℕ} {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {F₀ : E → ℝ} {G₀ : E → EuclideanSpace ℝ (Fin p)} {H₀ : E → EuclideanSpace ℝ (Fin q)}
    {z : E} (hF : DifferentiableAt ℝ F₀ z) (hG : DifferentiableAt ℝ G₀ z)
    (hH : DifferentiableAt ℝ H₀ z) :
    HasGradientAt (fun z' ↦ F₀ z' + (1 / (2 * c)) *
        ∑ i : Fin p, (max (0 : ℝ) (lam i + c * G₀ z' i) ^ 2 - lam i ^ 2) +
        ∑ j : Fin q, (mu j * H₀ z' j + (c / 2) * H₀ z' j ^ 2))
      (∇ F₀ z +
        (fderiv ℝ G₀ z).adjoint (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * G₀ z i)) +
        (fderiv ℝ H₀ z).adjoint (WithLp.toLp 2 fun j ↦ mu j + c * H₀ z j)) z := by
  let lamT : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * G₀ z i)
  let muT : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun j ↦ mu j + c * H₀ z j
  rw [hasGradientAt_iff_hasFDerivAt]
  have hineq : ∀ i : Fin p,
      HasFDerivAt (fun z' ↦ max (0 : ℝ) (lam i + c * G₀ z' i) ^ 2 - lam i ^ 2) ((2 * c * lamT i) •
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).comp (fderiv ℝ G₀ z))) z :=
    fun i ↦ by
      have hGi :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).hasFDerivAt.comp z hG.hasFDerivAt
      convert (((hasDerivAt_half_max_zero_sq (lam i + c * G₀ z i)).comp_hasFDerivAt z
        ((hGi.const_mul c).const_add (lam i))).const_mul 2).sub_const (lam i ^ 2) using 1
      · ext z'; change max 0 (lam i + c * G₀ z' i) ^ 2 - lam i ^ 2 =
          2 * (1 / 2 * max 0 (lam i + c * G₀ z' i) ^ 2) - lam i ^ 2; ring
      · ext dz; simp only [lamT, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]; ring
  have heq : ∀ j : Fin q, HasFDerivAt (fun z' ↦ mu j * H₀ z' j + (c / 2) * H₀ z' j ^ 2) (muT j •
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).comp (fderiv ℝ H₀ z))) z :=
    fun j ↦ by
      have hHj :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).hasFDerivAt.comp z hH.hasFDerivAt
      convert (hHj.const_mul (mu j)).add (((hasDerivAt_pow 2 (H₀ z j)).const_mul
        (c / 2)).comp_hasFDerivAt z hHj) using 1 <;> [ext dz; ext dz]
      · rfl
      · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, muT,
          Nat.cast_ofNat]; ring
  convert (hF.hasFDerivAt.add ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    hineq i).const_mul (1 / (2 * c)))).add (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ heq j)
    using 1 <;> [ext z'; ext dz]
  · simp [Finset.sum_apply]
  · have hdualF :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ F₀ z)) dz
    simp only [map_add, add_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Finset.mul_sum] at *
    rw [← hdualF]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change fderiv ℝ G₀ z dz i * lamT i = 1 / (2 * c) * (2 * c * lamT i * fderiv ℝ G₀ z dz i)
      field_simp [hc.ne']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change fderiv ℝ H₀ z dz j * muT j = muT j * fderiv ℝ H₀ z dz j; ring

private lemma lipschitzOnWith_clm_apply {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : IsCompact S) {A : E → (F →L[ℝ] G)} {v : E → F} {KA Kv : ℝ≥0}
    (hLA : LipschitzOnWith KA A S) (hLv : LipschitzOnWith Kv v S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun z ↦ A z (v z)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, lipschitzOnWith_empty 0 _⟩
  · obtain ⟨zA, _, hMA⟩ := hS.exists_isMaxOn hne hLA.continuousOn.norm
    obtain ⟨zv, _, hMv⟩ := hS.exists_isMaxOn hne hLv.continuousOn.norm
    refine ⟨KA * ‖v zv‖₊ + ‖A zA‖₊ * Kv, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show A x (v x) - A y (v y) = A x (v x - v y) + (A x - A y) (v y)
      by rw [map_sub, sub_apply]; abel]
    have hdA := by simpa [dist_eq_norm] using hLA.dist_le_mul x hx y hy
    have hdv := by simpa [dist_eq_norm] using hLv.dist_le_mul x hx y hy
    calc ‖A x (v x - v y) + (A x - A y) (v y)‖
        ≤ ‖A x‖ * ‖v x - v y‖ + ‖A x - A y‖ * ‖v y‖ := (norm_add_le _ _).trans
          (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ ‖A zA‖ * (Kv * ‖x - y‖) + (KA * ‖x - y‖) * ‖v zv‖ := by gcongr; exacts [hMA hx, hMv hy]
      _ = ↑(KA * ‖v zv‖₊ + ‖A zA‖₊ * Kv) * ‖x - y‖ := by push_cast; ring

private lemma exists_lipschitzOnWith_of_contDiff_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 1 Φ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K Φ (Metric.closedBall 0 R) := by
  rcases (Metric.closedBall (0 : E) R).eq_empty_or_nonempty with hB | hne
  · exact ⟨0, hB ▸ lipschitzOnWith_empty 0 Φ⟩
  · obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn hne
      (hΦ.continuous_fderiv one_ne_zero).nnNorm.continuousOn
    exact ⟨‖fderiv ℝ Φ z₀‖₊, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hΦ.differentiable one_ne_zero z) (fun z hz ↦ hmax hz) (convex_closedBall 0 R)⟩

namespace BilevelProblem
variable {d l m p q : ℕ}
/-- Joint gradient of $\theta_{\lambda, \mu}^c(x, y)$ with respect to $(x, y)$ for $c > 0$. -/
theorem hasGradientAt_upperAugLagrangian (P : BilevelProblem d l m p q) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))}
    (hF : DifferentiableAt ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin l)) ↦ P.upperObj z.ofLp.1 z.ofLp.2) xy)
    (hG : DifferentiableAt ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin l)) ↦ P.upperIneq z.ofLp.1 z.ofLp.2) xy)
    (hH : DifferentiableAt ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin l)) ↦ P.upperEq z.ofLp.1 z.ofLp.2) xy) :
    HasGradientAt (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2)
      (∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.upperObj z.ofLp.1 z.ofLp.2) xy + (fderiv ℝ (fun z : WithLp 2 (EuclideanSpace ℝ
          (Fin d) × EuclideanSpace ℝ (Fin l)) ↦ P.upperIneq z.ofLp.1 z.ofLp.2) xy).adjoint
          (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * P.upperIneq xy.ofLp.1 xy.ofLp.2 i)) +
        (fderiv ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperEq z.ofLp.1 z.ofLp.2) xy).adjoint
          (WithLp.toLp 2 fun j ↦ mu j + c * P.upperEq xy.ofLp.1 xy.ofLp.2 j)) xy := by
  simp_rw [P.upperAugLagrangian_def]; exact hasGradientAt_augLag_abstract hc lam mu hF hG hH

theorem differentiableAt_upperAugLagrangian (P : BilevelProblem d l m p q)
    (hU : P.HasUpperRegularity) {c : ℝ} (hc : 0 < c) (lam : EuclideanSpace ℝ (Fin p))
    (mu : EuclideanSpace ℝ (Fin q))
    (xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))) :
    DifferentiableAt ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) xy := by
  rw [hasUpperRegularity_def] at hU; rcases hU with ⟨hF2, hG2, hH2, _⟩
  exact (P.hasGradientAt_upperAugLagrangian hc lam mu ((hF2.of_le (by norm_num)).differentiable
    one_ne_zero xy) ((hG2.of_le (by norm_num)).differentiable one_ne_zero xy)
    ((hH2.of_le (by norm_num)).differentiable one_ne_zero xy)).differentiableAt

/-- Partial gradient of $\theta_{\lambda, \mu}^c(\cdot, y)$ with respect to $x$ for $c > 0$. -/
theorem hasGradientAt_upperAugLagrangian_x (P : BilevelProblem d l m p q) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hF : DifferentiableAt ℝ (fun x' ↦ P.upperObj x' y) x)
    (hG : DifferentiableAt ℝ (fun x' ↦ P.upperIneq x' y) x)
    (hH : DifferentiableAt ℝ (fun x' ↦ P.upperEq x' y) x) :
    HasGradientAt (fun x' ↦ P.upperAugLagrangian c lam mu x' y)
      (∇ (fun x' ↦ P.upperObj x' y) x + (fderiv ℝ (fun x' ↦ P.upperIneq x' y) x).adjoint
          (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * P.upperIneq x y i)) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' y) x).adjoint
          (WithLp.toLp 2 fun j ↦ mu j + c * P.upperEq x y j)) x := by
  simp_rw [P.upperAugLagrangian_def]; exact hasGradientAt_augLag_abstract hc lam mu hF hG hH

/-- Partial gradient of $\theta_{\lambda, \mu}^c(x, \cdot)$ with respect to $y$ for $c > 0$. -/
theorem hasGradientAt_upperAugLagrangian_y (P : BilevelProblem d l m p q) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hF : DifferentiableAt ℝ (P.upperObj x) y) (hG : DifferentiableAt ℝ (P.upperIneq x) y)
    (hH : DifferentiableAt ℝ (P.upperEq x) y) :
    HasGradientAt (P.upperAugLagrangian c lam mu x) (∇ (P.upperObj x) y +
        (fderiv ℝ (P.upperIneq x) y).adjoint
          (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * P.upperIneq x y i)) +
        (fderiv ℝ (P.upperEq x) y).adjoint
          (WithLp.toLp 2 fun j ↦ mu j + c * P.upperEq x y j)) y := by
  change HasGradientAt (fun y' ↦ P.upperAugLagrangian c lam mu x y') _ y
  simp_rw [P.upperAugLagrangian_def]; exact hasGradientAt_augLag_abstract hc lam mu hF hG hH

theorem gradient_upperAugLagrangian_x (P : BilevelProblem d l m p q) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hF : DifferentiableAt ℝ (fun x' ↦ P.upperObj x' y) x)
    (hG : DifferentiableAt ℝ (fun x' ↦ P.upperIneq x' y) x)
    (hH : DifferentiableAt ℝ (fun x' ↦ P.upperEq x' y) x) :
    ∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x = ∇ (fun x' ↦ P.upperObj x' y) x +
      (fderiv ℝ (fun x' ↦ P.upperIneq x' y) x).adjoint
        (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * P.upperIneq x y i)) +
      (fderiv ℝ (fun x' ↦ P.upperEq x' y) x).adjoint
        (WithLp.toLp 2 fun j ↦ mu j + c * P.upperEq x y j) :=
  (P.hasGradientAt_upperAugLagrangian_x hc lam mu hF hG hH).gradient

theorem gradient_upperAugLagrangian_y (P : BilevelProblem d l m p q) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    (hF : DifferentiableAt ℝ (P.upperObj x) y) (hG : DifferentiableAt ℝ (P.upperIneq x) y)
    (hH : DifferentiableAt ℝ (P.upperEq x) y) :
    ∇ (P.upperAugLagrangian c lam mu x) y = ∇ (P.upperObj x) y +
      (fderiv ℝ (P.upperIneq x) y).adjoint
        (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam i + c * P.upperIneq x y i)) +
      (fderiv ℝ (P.upperEq x) y).adjoint
        (WithLp.toLp 2 fun j ↦ mu j + c * P.upperEq x y j) :=
  (P.hasGradientAt_upperAugLagrangian_y hc lam mu hF hG hH).gradient

/-- Local Lipschitz continuity of $\nabla \theta_{\lambda, \mu}^c$ on every closed ball. -/
theorem exists_lipschitzOnWith_gradient_upperAugLagrangian_closedBall
    (P : BilevelProblem d l m p q) (hU : P.HasUpperRegularity) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)) (R : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) xy) (Metric.closedBall 0 R) := by
  rw [hasUpperRegularity_def] at hU; rcases hU with ⟨hF2, hG2, hH2, _⟩
  let E := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))
  have hG1 := hG2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hH1 := hH2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨KF, hLF⟩ := exists_lipschitzOnWith_of_contDiff_one (Φ := fun xy : E ↦ ∇ (fun z : E ↦
    P.upperObj z.ofLp.1 z.ofLp.2) xy)
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hF2.fderiv_right (by norm_num))) R
  obtain ⟨_, hLGa⟩ := exists_lipschitzOnWith_of_contDiff_one (Φ := fun xy : E ↦ (fderiv ℝ
    (fun z : E ↦ P.upperIneq z.ofLp.1 z.ofLp.2) xy).adjoint)
    (ContinuousLinearMap.adjoint.contDiff.comp (hG2.fderiv_right (by norm_num))) R
  obtain ⟨_, hLHa⟩ := exists_lipschitzOnWith_of_contDiff_one (Φ := fun xy : E ↦ (fderiv ℝ
    (fun z : E ↦ P.upperEq z.ofLp.1 z.ofLp.2) xy).adjoint)
    (ContinuousLinearMap.adjoint.contDiff.comp (hH2.fderiv_right (by norm_num))) R
  obtain ⟨_, hLGl⟩ := exists_lipschitzOnWith_of_contDiff_one (contDiff_const.add
    (hG1.const_smul c) : ContDiff ℝ 1 fun xy : E ↦ lam + c • P.upperIneq xy.ofLp.1 xy.ofLp.2) R
  obtain ⟨_, hLHm⟩ := exists_lipschitzOnWith_of_contDiff_one (contDiff_const.add
    (hH1.const_smul c) : ContDiff ℝ 1 fun xy : E ↦ mu + c • P.upperEq xy.ofLp.1 xy.ofLp.2) R
  obtain ⟨KG, hLG⟩ := lipschitzOnWith_clm_apply (isCompact_closedBall 0 R) hLGa
    ((BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _).comp_lipschitzOnWith hLGl)
  obtain ⟨KH, hLH⟩ := lipschitzOnWith_clm_apply (isCompact_closedBall 0 R) hLHa hLHm
  refine ⟨KF + KG + KH + 1, by positivity, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have heq : ∀ xy : E, ∇ (fun z : E ↦ P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) xy =
      ∇ (fun z : E ↦ P.upperObj z.ofLp.1 z.ofLp.2) xy + (fderiv ℝ (fun z : E ↦
        P.upperIneq z.ofLp.1 z.ofLp.2) xy).adjoint (BoxProjection.extendedEuclideanBoxProj
          (fun _ ↦ ((0 : ℝ) : EReal)) (fun _ ↦ ⊤) (lam + c • P.upperIneq xy.ofLp.1 xy.ofLp.2)) +
        (fderiv ℝ (fun z : E ↦ P.upperEq z.ofLp.1 z.ofLp.2) xy).adjoint
          (mu + c • P.upperEq xy.ofLp.1 xy.ofLp.2) := fun xy ↦ by
    rw [(P.hasGradientAt_upperAugLagrangian hc lam mu ((hF2.of_le (by norm_num)).differentiable
      one_ne_zero xy) (hG1.differentiable one_ne_zero xy)
      (hH1.differentiable one_ne_zero xy)).gradient]
    congr 2; congr 1; ext i; simp [BoxProjection.extendedEuclideanBoxProj_apply, max_comm]
  rw [heq x, heq y]; exact (((hLF.add hLG).add hLH).dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by norm_cast; exact le_self_add) dist_nonneg)

/-- Local Lipschitz continuity of $\theta_{\lambda, \mu}^c$ on every closed ball. -/
theorem exists_lipschitzOnWith_upperAugLagrangian_closedBall
    (P : BilevelProblem d l m p q) (hU : P.HasUpperRegularity) {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)) (R : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperAugLagrangian c lam mu xy.ofLp.1 xy.ofLp.2) (Metric.closedBall 0 R) := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))
  let θ : E → ℝ := fun z ↦ P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2
  obtain ⟨_, _, hLg⟩ :=
    P.exists_lipschitzOnWith_gradient_upperAugLagrangian_closedBall hU hc lam mu R
  rcases (Metric.closedBall (0 : E) R).eq_empty_or_nonempty with hB | hne
  · exact ⟨1, zero_lt_one, hB ▸ lipschitzOnWith_empty 1 θ⟩
  · obtain ⟨z₀, _, hmax⟩ :=
      (isCompact_closedBall (0 : E) R).exists_isMaxOn hne hLg.continuousOn.nnNorm
    have hLip := Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ P.differentiableAt_upperAugLagrangian hU hc lam mu z)
      (fun z hz ↦ (Subtype.ext (((InnerProductSpace.toDual ℝ E).symm.norm_map
        (fderiv ℝ θ z)).symm) : ‖fderiv ℝ θ z‖₊ = ‖∇ θ z‖₊).le.trans (hmax hz))
      (convex_closedBall 0 R)
    exact ⟨‖∇ θ z₀‖₊ + 1, by positivity, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
      (hLip.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) dist_nonneg)⟩

/-- Upper-level feasibility and complementarity residual $\sigma^\lambda(x, y)$. -/
noncomputable def upperResidual (P : BilevelProblem d l m p q) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : ℝ :=
  max ((Finset.univ : Finset (Fin q)).fold max 0 fun j ↦ |P.upperEq x y j|)
    ((Finset.univ : Finset (Fin p)).fold max 0 fun i ↦ |min (lam i) (-P.upperIneq x y i)|)
theorem upperResidual_def (P : BilevelProblem d l m p q) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : P.upperResidual lam x y =
      max ((Finset.univ : Finset (Fin q)).fold max 0 fun j ↦ |P.upperEq x y j|)
        ((Finset.univ : Finset (Fin p)).fold max 0 fun i ↦
          |min (lam i) (-P.upperIneq x y i)|) := by rfl
theorem upperResidual_le_iff (P : BilevelProblem d l m p q) {lam : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} {ε : ℝ} (hε : 0 ≤ ε) :
    P.upperResidual lam x y ≤ ε ↔ (∀ j : Fin q, |P.upperEq x y j| ≤ ε) ∧
      (∀ i : Fin p, |min (lam i) (-P.upperIneq x y i)| ≤ ε) := by
  simp [upperResidual, max_le_iff, Finset.fold_max_le, hε]
theorem upperResidual_lt_iff (P : BilevelProblem d l m p q) {lam : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} {ε : ℝ} (hε : 0 < ε) :
    P.upperResidual lam x y < ε ↔ (∀ j : Fin q, |P.upperEq x y j| < ε) ∧
      (∀ i : Fin p, |min (lam i) (-P.upperIneq x y i)| < ε) := by
  simp [upperResidual, max_lt_iff, Finset.fold_max_lt, hε]
private lemma finset_fold_max_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by_contra fun h ↦ lt_irrefl 0 ((Finset.fold_max_lt (0 : ℝ)).mp
  (not_le.mp h)).1
theorem upperResidual_nonneg (P : BilevelProblem d l m p q) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    0 ≤ P.upperResidual lam x y := (finset_fold_max_nonneg _ _).trans (le_max_left _ _)
private lemma continuous_finset_fold_max {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ s.fold max (0 : ℝ) fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih => simpa [Finset.fold_insert ha] using
      (hf a (Finset.mem_insert_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
theorem continuous_upperResidual (P : BilevelProblem d l m p q)
    (hG : Continuous (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      P.upperIneq xy.ofLp.1 xy.ofLp.2))
    (hH : Continuous (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
      P.upperEq xy.ofLp.1 xy.ofLp.2)) : Continuous (fun z : EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦ P.upperResidual z.1 z.2.1 z.2.2) := by
  have htoLp : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin l) ↦ (WithLp.toLp 2 z.2 : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin l)))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp continuous_snd
  refine (continuous_finset_fold_max _ _ fun j _ ↦
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).continuous.comp
      (hH.comp htoLp)).abs).max (continuous_finset_fold_max _ _ fun i _ ↦
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).continuous.comp
      continuous_fst).min (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ]
        ℝ).continuous.comp (hG.comp htoLp)).neg)).abs)
theorem upperResidual_eq_zero_iff (P : BilevelProblem d l m p q) {lam : EuclideanSpace ℝ (Fin p)}
    (hlam : ∀ i : Fin p, 0 ≤ lam i) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) : P.upperResidual lam x y = 0 ↔
      P.upperEq x y = 0 ∧ (∀ i : Fin p, P.upperIneq x y i ≤ 0) ∧
        (∀ i : Fin p, lam i * P.upperIneq x y i = 0) := by
  rw [show P.upperResidual lam x y = 0 ↔ P.upperResidual lam x y ≤ 0 from
      ⟨le_of_eq, fun h ↦ le_antisymm h (P.upperResidual_nonneg lam x y)⟩,
    P.upperResidual_le_iff le_rfl]
  refine ⟨fun ⟨hH, hG⟩ ↦ ⟨by ext j; simpa using abs_nonpos_iff.mp (hH j), fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hHz, hGn, hc⟩ ↦ ⟨fun j ↦ by simp [hHz], fun i ↦ ?_⟩⟩
  · linarith [abs_nonpos_iff.mp (hG i) ▸ min_le_right (lam i) (-P.upperIneq x y i)]
  · have hm := abs_nonpos_iff.mp (hG i)
    rcases min_cases (lam i) (-P.upperIneq x y i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      simp [h1] at hm ⊢ <;> simp [hm]
  · rcases mul_eq_zero.mp (hc i) with hi | hi <;> simp [hi, neg_nonneg.mpr (hGn i), hlam i]
end BilevelProblem

/-! ### Formal Specification and Structural Invariants of EBSA -/

/-- Hyperparameter configuration for the Enhanced Barrier-Smoothing Algorithm. -/
structure EBSASettings where
  /-- Threshold $\varepsilon > 0$ triggering the lower-multiplier reset $-r_k / g_i$. -/ ε : ℝ
  /-- Armijo geometric backtracking contraction factor $\beta \in (0, 1)$. -/ β : ℝ
  /-- Armijo sufficient-decrease slope parameter $\delta_0 \in (0, 1)$. -/ δ₀ : ℝ
  /-- Primary tolerance and barrier contraction factor $\delta_1 \in (0, 1)$. -/ δ₁ : ℝ
  /-- Secondary barrier and penalty contraction factor $\delta_2 \in (\delta_1, 1)$. -/ δ₂ : ℝ
  /-- Strictly positive lower bound $\bar{\rho} \in (0, 1)$ on $\rho_k$. -/ ρBar : ℝ
  /-- Box upper bound $\lambda_{\max} > 0$ for projected inequality multipliers. -/ lamMax : ℝ
  /-- Box lower bound $\mu_{\min} < 0$ for projected equality multipliers. -/ muMin : ℝ
  /-- Box upper bound $\mu_{\max} > 0$ for projected equality multipliers. -/ muMax : ℝ

/-- Well-formedness conditions on `EBSASettings`. -/
def EBSASettings.WellFormed (cfg : EBSASettings) : Prop :=
  0 < cfg.ε ∧ 0 < cfg.β ∧ cfg.β < 1 ∧ 0 < cfg.δ₀ ∧ cfg.δ₀ < 1 ∧ 0 < cfg.δ₁ ∧ cfg.δ₁ < cfg.δ₂ ∧
    cfg.δ₂ < 1 ∧ 0 < cfg.ρBar ∧ cfg.ρBar < 1 ∧ 0 < cfg.lamMax ∧ cfg.muMin < 0 ∧ 0 < cfg.muMax
theorem EBSASettings.wellFormed_def (cfg : EBSASettings) : cfg.WellFormed =
    (0 < cfg.ε ∧ 0 < cfg.β ∧ cfg.β < 1 ∧ 0 < cfg.δ₀ ∧ cfg.δ₀ < 1 ∧ 0 < cfg.δ₁ ∧ cfg.δ₁ < cfg.δ₂ ∧
      cfg.δ₂ < 1 ∧ 0 < cfg.ρBar ∧ cfg.ρBar < 1 ∧ 0 < cfg.lamMax ∧ cfg.muMin < 0 ∧
      0 < cfg.muMax) := by rfl
@[simp, grind =]
theorem EBSASettings.wellFormed_iff {cfg : EBSASettings} : cfg.WellFormed ↔
    0 < cfg.ε ∧ 0 < cfg.β ∧ cfg.β < 1 ∧ 0 < cfg.δ₀ ∧ cfg.δ₀ < 1 ∧ 0 < cfg.δ₁ ∧ cfg.δ₁ < cfg.δ₂ ∧
      cfg.δ₂ < 1 ∧ 0 < cfg.ρBar ∧ cfg.ρBar < 1 ∧ 0 < cfg.lamMax ∧ cfg.muMin < 0 ∧
      0 < cfg.muMax := Iff.rfl

/-- Zero-indexed iterate sequences generated by the Enhanced Barrier-Smoothing Algorithm. -/
structure EBSASequence (d l m p q : ℕ) where
  /-- Upper-level primal iterates $x_k$. -/ x : ℕ → EuclideanSpace ℝ (Fin d)
  /-- Lower-level primal iterates $y_k$ (`y (k + 1)` at step `k`). -/
  y : ℕ → EuclideanSpace ℝ (Fin l)
  /-- Linearized trial points $\tilde{y}_{k+1} = y_{k+1} + \alpha_k V_k d_k$. -/
  yTilde : ℕ → EuclideanSpace ℝ (Fin l)
  /-- Lower-level multiplier iterates $s_k$. -/ s : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Candidate dual updates $\tilde{s}_{k+1} = \kappa^k / \rho_k$. -/
  sTilde : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Barrier smoothing parameters $r_k$. -/ r : ℕ → ℝ
  /-- Lower-level augmented Lagrangian parameters $\rho_k$. -/ ρ : ℕ → ℝ
  /-- Upper-level augmented Lagrangian penalty parameters $c_k$. -/ c : ℕ → ℝ
  /-- Inner SBAL stationarity tolerances $\gamma_k$. -/ γ : ℕ → ℝ
  /-- Hypergradient stationarity tolerances $\tau_k$. -/ τ : ℕ → ℝ
  /-- Upper-level residual tolerances $\varepsilon_k$. -/ εSeq : ℕ → ℝ
  /-- Upper-level inequality multipliers $\lambda^k$. -/ lam : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Upper-level equality multipliers $\mu^k$. -/ mu : ℕ → EuclideanSpace ℝ (Fin q)
  /-- Full sensitivity operators $\tilde{V}_k$. -/ Vtilde : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ]
    WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
  /-- Search directions $d_k$. -/ dDir : ℕ → EuclideanSpace ℝ (Fin d)
  /-- Armijo backtracking exponents $l_k$. -/ lStep : ℕ → ℕ
  /-- Accepted step sizes $\alpha_k = \beta^{l_k}$. -/ α : ℕ → ℝ

namespace EBSASequence
variable {d l m p q : ℕ}
/-- Primal sensitivity block $V_k = (I_l, 0) \tilde{V}_k$. -/
noncomputable def V (tr : EBSASequence d l m p q) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp (tr.Vtilde k)
theorem V_def (tr : EBSASequence d l m p q) (k : ℕ) :
    tr.V k = (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp
      (tr.Vtilde k) := by rfl
@[simp, grind =]
theorem V_apply (tr : EBSASequence d l m p q) (k : ℕ) (dx : EuclideanSpace ℝ (Fin d)) :
    tr.V k dx = (tr.Vtilde k dx).ofLp.1 := by simp [V_def]
/-- Projected inequality multiplier $\bar{\lambda}^k = \Pi_{[0, \lambda_{\max}]^p}(\lambda^k)$. -/
noncomputable def lamBar (tr : EBSASequence d l m p q) (cfg : EBSASettings) (k : ℕ) :
    EuclideanSpace ℝ (Fin p) := projLambda cfg.lamMax (tr.lam k)
@[simp, grind =]
theorem lamBar_apply (tr : EBSASequence d l m p q) (cfg : EBSASettings) (k : ℕ) (i : Fin p) :
    tr.lamBar cfg k i = max (min (tr.lam k i) cfg.lamMax) 0 := projLambda_apply _ _ _
/-- Projected equality multiplier $\bar{\mu}^k = \Pi_{[\mu_{\min}, \mu_{\max}]^q}(\mu^k)$. -/
noncomputable def muBar (tr : EBSASequence d l m p q) (cfg : EBSASettings) (k : ℕ) :
    EuclideanSpace ℝ (Fin q) := projMu cfg.muMin cfg.muMax (tr.mu k)
@[simp, grind =]
theorem muBar_apply (tr : EBSASequence d l m p q) (cfg : EBSASettings) (k : ℕ) (j : Fin q) :
    tr.muBar cfg k j = max (min (tr.mu k j) cfg.muMax) cfg.muMin := projMu_apply _ _ _ _
/-- Inner dual-feasibility acceptance regime $k \in K_1$. -/
def inK1 (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) : Prop :=
  ‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤ tr.γ k
theorem inK1_def (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) :
    tr.inK1 P k =
      (‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤ tr.γ k) := by rfl
@[simp, grind =]
theorem inK1_iff {tr : EBSASequence d l m p q} {P : BilevelProblem d l m p q} {k : ℕ} :
    tr.inK1 P k ↔ ‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤ tr.γ k :=
  Iff.rfl
/-- Approximate stationarity acceptance regime: $k \in K_1$ and $\|d_k\| < \tau_k$. -/
def inStationary (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) : Prop :=
  tr.inK1 P k ∧ ‖tr.dDir k‖ < tr.τ k
theorem inStationary_def (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) :
    tr.inStationary P k = (tr.inK1 P k ∧ ‖tr.dDir k‖ < tr.τ k) := by rfl
@[simp, grind =]
theorem inStationary_iff {tr : EBSASequence d l m p q} {P : BilevelProblem d l m p q} {k : ℕ} :
    tr.inStationary P k ↔ tr.inK1 P k ∧ ‖tr.dDir k‖ < tr.τ k := Iff.rfl
/-- Outer augmented-Lagrangian residual acceptance regime $k \in K_2$. -/
def inK2 (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) : Prop :=
  tr.inStationary P k ∧ P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k
theorem inK2_def (tr : EBSASequence d l m p q) (P : BilevelProblem d l m p q) (k : ℕ) :
    tr.inK2 P k = (tr.inStationary P k ∧
      P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k) := by rfl
@[simp, grind =]
theorem inK2_iff {tr : EBSASequence d l m p q} {P : BilevelProblem d l m p q} {k : ℕ} :
    tr.inK2 P k ↔ tr.inStationary P k ∧
      P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k := Iff.rfl
end EBSASequence

namespace BilevelProblem
variable {d l m p q : ℕ}
/-- Complete transition relation characterizing an execution trace `tr` of EBSA on `P`. -/
def IsEBSARun (P : BilevelProblem d l m p q) (cfg : EBSASettings)
    (tr : EBSASequence d l m p q) : Prop :=
  (0 < tr.r 0 ∧ cfg.ρBar < tr.ρ 0 ∧ 0 < tr.c 0 ∧ 0 < tr.γ 0 ∧ 0 < tr.τ 0 ∧ 0 < tr.εSeq 0) ∧
  (∀ k : ℕ, ‖P.sbalPhi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤ tr.γ k) ∧
  (∀ (k : ℕ) (i : Fin m), tr.sTilde (k + 1) i =
    P.sbalKappa (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i / tr.ρ k) ∧
  (∀ k : ℕ, ¬ tr.inK1 P k → (∀ i : Fin m, tr.s (k + 1) i =
    if P.lowerIneq (tr.x k) (tr.y (k + 1)) i < -cfg.ε then
      -tr.r k / P.lowerIneq (tr.x k) (tr.y (k + 1)) i else tr.sTilde (k + 1) i) ∧
    tr.ρ (k + 1) = max cfg.ρBar (cfg.δ₂ * tr.ρ k) ∧ tr.r (k + 1) = cfg.δ₂ * tr.r k ∧
    tr.x (k + 1) = tr.x k ∧ tr.γ (k + 1) = tr.γ k ∧ tr.c (k + 1) = tr.c k ∧
    tr.τ (k + 1) = tr.τ k ∧ tr.εSeq (k + 1) = tr.εSeq k ∧ tr.lam (k + 1) = tr.lam k ∧
    tr.mu (k + 1) = tr.mu k) ∧
  (∀ k : ℕ, tr.inK1 P k → tr.γ (k + 1) = cfg.δ₁ * tr.γ k ∧
    tr.r (k + 1) = cfg.δ₁ * tr.r k ∧ tr.ρ (k + 1) = tr.ρ k ∧ tr.s (k + 1) = tr.sTilde (k + 1) ∧
    P.sbalOperatorRhs (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s (k + 1)) +
      (P.sbalOperatorB (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s (k + 1))).comp
        (tr.Vtilde k) = 0 ∧
    tr.dDir k = -(∇ (fun x' ↦ P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k)
        x' (tr.y (k + 1))) (tr.x k) + (tr.V k).adjoint (∇ (P.upperAugLagrangian (tr.c k)
        (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k)) (tr.y (k + 1)))) ∧
    tr.α k = cfg.β ^ tr.lStep k ∧ tr.x (k + 1) = tr.x k + tr.α k • tr.dDir k ∧
    tr.yTilde (k + 1) = tr.y (k + 1) + tr.α k • tr.V k (tr.dDir k) ∧
    P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k)
        (tr.x (k + 1)) (tr.yTilde (k + 1)) - P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k)
        (tr.muBar cfg k) (tr.x k) (tr.y (k + 1)) ≤ -tr.α k * cfg.δ₀ * ‖tr.dDir k‖ ^ 2 ∧
    (∀ l < tr.lStep k, -cfg.β ^ l * cfg.δ₀ * ‖tr.dDir k‖ ^ 2 < P.upperAugLagrangian (tr.c k)
        (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k + cfg.β ^ l • tr.dDir k)
        (tr.y (k + 1) + cfg.β ^ l • tr.V k (tr.dDir k)) - P.upperAugLagrangian (tr.c k)
        (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k) (tr.y (k + 1))) ∧
    (‖tr.dDir k‖ < tr.τ k → (∀ i : Fin p, tr.lam (k + 1) i = max (0 : ℝ) (tr.lamBar cfg k i +
        tr.c k * P.upperIneq (tr.x k) (tr.y (k + 1)) i)) ∧ (∀ j : Fin q, tr.mu (k + 1) j =
        tr.muBar cfg k j + tr.c k * P.upperEq (tr.x k) (tr.y (k + 1)) j) ∧
      tr.τ (k + 1) = cfg.δ₁ * tr.τ k ∧
      (P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k →
        tr.εSeq (k + 1) = cfg.δ₁ * tr.εSeq k ∧ tr.c (k + 1) = tr.c k) ∧
      (¬ P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k →
        tr.c (k + 1) = tr.c k / cfg.δ₁ ∧ tr.εSeq (k + 1) = tr.εSeq k)) ∧
    (¬ ‖tr.dDir k‖ < tr.τ k → tr.lam (k + 1) = tr.lam k ∧ tr.mu (k + 1) = tr.mu k ∧
      tr.τ (k + 1) = tr.τ k ∧ tr.εSeq (k + 1) = tr.εSeq k ∧ tr.c (k + 1) = tr.c k))
theorem isEBSARun_def (P : BilevelProblem d l m p q) (cfg : EBSASettings)
    (tr : EBSASequence d l m p q) : P.IsEBSARun cfg tr =
      ((0 < tr.r 0 ∧ cfg.ρBar < tr.ρ 0 ∧ 0 < tr.c 0 ∧ 0 < tr.γ 0 ∧ 0 < tr.τ 0 ∧ 0 < tr.εSeq 0) ∧
      (∀ k : ℕ, ‖P.sbalPhi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ ≤ tr.γ k) ∧
      (∀ (k : ℕ) (i : Fin m), tr.sTilde (k + 1) i =
        P.sbalKappa (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) i / tr.ρ k) ∧
      (∀ k : ℕ, ¬ tr.inK1 P k → (∀ i : Fin m, tr.s (k + 1) i =
        if P.lowerIneq (tr.x k) (tr.y (k + 1)) i < -cfg.ε then
          -tr.r k / P.lowerIneq (tr.x k) (tr.y (k + 1)) i else tr.sTilde (k + 1) i) ∧
        tr.ρ (k + 1) = max cfg.ρBar (cfg.δ₂ * tr.ρ k) ∧ tr.r (k + 1) = cfg.δ₂ * tr.r k ∧
        tr.x (k + 1) = tr.x k ∧ tr.γ (k + 1) = tr.γ k ∧ tr.c (k + 1) = tr.c k ∧
        tr.τ (k + 1) = tr.τ k ∧ tr.εSeq (k + 1) = tr.εSeq k ∧ tr.lam (k + 1) = tr.lam k ∧
        tr.mu (k + 1) = tr.mu k) ∧
      (∀ k : ℕ, tr.inK1 P k → tr.γ (k + 1) = cfg.δ₁ * tr.γ k ∧
        tr.r (k + 1) = cfg.δ₁ * tr.r k ∧ tr.ρ (k + 1) = tr.ρ k ∧ tr.s (k + 1) = tr.sTilde (k + 1) ∧
        P.sbalOperatorRhs (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s (k + 1)) +
          (P.sbalOperatorB (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s (k + 1))).comp
            (tr.Vtilde k) = 0 ∧
        tr.dDir k = -(∇ (fun x' ↦ P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k)
            x' (tr.y (k + 1))) (tr.x k) + (tr.V k).adjoint (∇ (P.upperAugLagrangian (tr.c k)
            (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k)) (tr.y (k + 1)))) ∧
        tr.α k = cfg.β ^ tr.lStep k ∧ tr.x (k + 1) = tr.x k + tr.α k • tr.dDir k ∧
        tr.yTilde (k + 1) = tr.y (k + 1) + tr.α k • tr.V k (tr.dDir k) ∧
        P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k) (tr.muBar cfg k)
            (tr.x (k + 1)) (tr.yTilde (k + 1)) - P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k)
            (tr.muBar cfg k) (tr.x k) (tr.y (k + 1)) ≤ -tr.α k * cfg.δ₀ * ‖tr.dDir k‖ ^ 2 ∧
        (∀ l < tr.lStep k, -cfg.β ^ l * cfg.δ₀ * ‖tr.dDir k‖ ^ 2 < P.upperAugLagrangian (tr.c k)
            (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k + cfg.β ^ l • tr.dDir k)
            (tr.y (k + 1) + cfg.β ^ l • tr.V k (tr.dDir k)) - P.upperAugLagrangian (tr.c k)
            (tr.lamBar cfg k) (tr.muBar cfg k) (tr.x k) (tr.y (k + 1))) ∧
        (‖tr.dDir k‖ < tr.τ k → (∀ i : Fin p, tr.lam (k + 1) i = max (0 : ℝ) (tr.lamBar cfg k i +
            tr.c k * P.upperIneq (tr.x k) (tr.y (k + 1)) i)) ∧ (∀ j : Fin q, tr.mu (k + 1) j =
            tr.muBar cfg k j + tr.c k * P.upperEq (tr.x k) (tr.y (k + 1)) j) ∧
          tr.τ (k + 1) = cfg.δ₁ * tr.τ k ∧
          (P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k →
            tr.εSeq (k + 1) = cfg.δ₁ * tr.εSeq k ∧ tr.c (k + 1) = tr.c k) ∧
          (¬ P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < tr.εSeq k →
            tr.c (k + 1) = tr.c k / cfg.δ₁ ∧ tr.εSeq (k + 1) = tr.εSeq k)) ∧
        (¬ ‖tr.dDir k‖ < tr.τ k → tr.lam (k + 1) = tr.lam k ∧ tr.mu (k + 1) = tr.mu k ∧
          tr.τ (k + 1) = tr.τ k ∧ tr.εSeq (k + 1) = tr.εSeq k ∧ tr.c (k + 1) = tr.c k))) := by rfl

theorem IsEBSARun.γ_step {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (k : ℕ) :
    (tr.inK1 P k → tr.γ (k + 1) = cfg.δ₁ * tr.γ k) ∧ (¬ tr.inK1 P k → tr.γ (k + 1) = tr.γ k) :=
  ⟨fun h ↦ (hrun.2.2.2.2 k h).1, fun h ↦ (hrun.2.2.2.1 k h).2.2.2.2.1⟩

theorem IsEBSARun.τ_step {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (k : ℕ) :
    (tr.inStationary P k → tr.τ (k + 1) = cfg.δ₁ * tr.τ k) ∧
      (¬ tr.inStationary P k → tr.τ (k + 1) = tr.τ k) :=
  ⟨fun hS ↦ ((hrun.2.2.2.2 k hS.1).2.2.2.2.2.2.2.2.2.2.2.1 hS.2).2.2.1, fun hS ↦ by
    by_cases hK : tr.inK1 P k
    · exact ((hrun.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.2 fun hd ↦ hS ⟨hK, hd⟩).2.2.1
    · exact (hrun.2.2.2.1 k hK).2.2.2.2.2.2.1⟩

theorem IsEBSARun.εSeq_step {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (k : ℕ) :
    (tr.inK2 P k → tr.εSeq (k + 1) = cfg.δ₁ * tr.εSeq k) ∧
      (¬ tr.inK2 P k → tr.εSeq (k + 1) = tr.εSeq k) :=
  ⟨fun h2 ↦ (((hrun.2.2.2.2 k h2.1.1).2.2.2.2.2.2.2.2.2.2.2.1 h2.1.2).2.2.2.1 h2.2).1, fun h2 ↦ by
    by_cases hK : tr.inK1 P k
    · by_cases hd : ‖tr.dDir k‖ < tr.τ k
      · exact (((hrun.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.1 hd).2.2.2.2 fun hr ↦
          h2 ⟨⟨hK, hd⟩, hr⟩).2
      · exact ((hrun.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.2 hd).2.2.2.1
    · exact (hrun.2.2.2.1 k hK).2.2.2.2.2.2.2.1⟩

theorem IsEBSARun.c_step {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (k : ℕ) :
    ((tr.inStationary P k ∧ ¬ tr.inK2 P k) → tr.c (k + 1) = (1 / cfg.δ₁) * tr.c k) ∧
      (¬ (tr.inStationary P k ∧ ¬ tr.inK2 P k) → tr.c (k + 1) = tr.c k) :=
  ⟨fun hE ↦ by rw [(((hrun.2.2.2.2 k hE.1.1).2.2.2.2.2.2.2.2.2.2.2.1 hE.1.2).2.2.2.2 fun hr ↦
      hE.2 ⟨hE.1, hr⟩).1]; ring, fun hE ↦ by
    by_cases hK : tr.inK1 P k
    · by_cases hd : ‖tr.dDir k‖ < tr.τ k
      · exact (((hrun.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.1 hd).2.2.2.1
          (by by_contra hnr; exact hE ⟨⟨hK, hd⟩, fun h2 ↦ hnr h2.2⟩)).2
      · exact ((hrun.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.2 hd).2.2.2.2
    · exact (hrun.2.2.2.1 k hK).2.2.2.2.2.1⟩

private lemma pos_of_geom_step {u : ℕ → ℝ} {E : ℕ → Prop} {q : ℝ} (hq : 0 < q) (hu0 : 0 < u 0)
    (hstep : ∀ k, (E k → u (k + 1) = q * u k) ∧ (¬ E k → u (k + 1) = u k)) (k : ℕ) : 0 < u k := by
  induction k with | zero => exact hu0 | succ k ih =>
    by_cases hk : E k <;> [rw [(hstep k).1 hk]; rw [(hstep k).2 hk]] <;> positivity

theorem IsEBSARun.r_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.r k := by
  induction k with | zero => exact hrun.1.1 | succ k ih =>
    by_cases hK : tr.inK1 P k
    · rw [(hrun.2.2.2.2 k hK).2.1]; exact mul_pos hcfg.2.2.2.2.2.1 ih
    · rw [(hrun.2.2.2.1 k hK).2.2.1]; exact mul_pos (hcfg.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.1) ih

theorem IsEBSARun.r_le_pow {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    tr.r k ≤ cfg.δ₂ ^ k * tr.r 0 := by
  induction k with | zero => simp | succ k ih =>
    have hδ₂ : 0 ≤ cfg.δ₂ := (hcfg.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.1).le
    have hst : tr.r (k + 1) ≤ cfg.δ₂ * tr.r k := by
      by_cases hK : tr.inK1 P k
      · rw [(hrun.2.2.2.2 k hK).2.1]
        exact mul_le_mul_of_nonneg_right hcfg.2.2.2.2.2.2.1.le (hrun.r_pos hcfg k).le
      · rw [(hrun.2.2.2.1 k hK).2.2.1]
    exact (hst.trans (mul_le_mul_of_nonneg_left ih hδ₂)).trans_eq (by rw [pow_succ']; ring)

theorem IsEBSARun.tendsto_r_zero {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) :
    Tendsto tr.r atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (hcfg.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.1).le hcfg.2.2.2.2.2.2.2.1).mul_const (tr.r 0))
    (fun k ↦ (hrun.r_pos hcfg k).le) (hrun.r_le_pow hcfg)

theorem IsEBSARun.ρ_mem_Icc {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    tr.ρ k ∈ Set.Icc cfg.ρBar (tr.ρ 0) := by
  induction k with | zero => exact ⟨hrun.1.2.1.le, le_rfl⟩ | succ k ih =>
    by_cases hK : tr.inK1 P k
    · rwa [(hrun.2.2.2.2 k hK).2.2.1]
    · rw [(hrun.2.2.2.1 k hK).2.1]; exact ⟨le_max_left _ _, max_le hrun.1.2.1.le
        (by nlinarith [hcfg.2.2.2.2.2.2.2.1, hcfg.2.2.2.2.2.2.2.2.1, ih.1, ih.2])⟩

theorem IsEBSARun.ρ_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.ρ k := lt_of_lt_of_le hcfg.2.2.2.2.2.2.2.2.1 (hrun.ρ_mem_Icc hcfg k).1

theorem IsEBSARun.γ_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.γ k := pos_of_geom_step hcfg.2.2.2.2.2.1 hrun.1.2.2.2.1 hrun.γ_step k

theorem IsEBSARun.τ_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.τ k := pos_of_geom_step hcfg.2.2.2.2.2.1 hrun.1.2.2.2.2.1 hrun.τ_step k

theorem IsEBSARun.εSeq_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.εSeq k := pos_of_geom_step hcfg.2.2.2.2.2.1 hrun.1.2.2.2.2.2 hrun.εSeq_step k

theorem IsEBSARun.c_pos {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (k : ℕ) :
    0 < tr.c k := pos_of_geom_step (one_div_pos.mpr hcfg.2.2.2.2.2.1) hrun.1.2.2.1 hrun.c_step k

theorem IsEBSARun.c_monotone {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) :
    Monotone tr.c := monotone_nat_of_le_succ fun k ↦ by
  by_cases hE : tr.inStationary P k ∧ ¬ tr.inK2 P k
  · rw [(hrun.c_step k).1 hE, one_div_mul_eq_div]
    exact le_div_self (hrun.c_pos hcfg k).le hcfg.2.2.2.2.2.1
      (hcfg.2.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.2.1).le
  · rw [(hrun.c_step k).2 hE]

/-- Strict positivity $s_{k+1, i} > 0$ for all $k$ and $i$, unconditional on $s_0$. -/
theorem IsEBSARun.s_pos_succ {P : BilevelProblem d l m p q} {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed)
    (k : ℕ) (i : Fin m) : 0 < tr.s (k + 1) i := by
  have hsT : 0 < tr.sTilde (k + 1) i := hrun.2.2.1 k i ▸
    div_pos (P.sbalKappa_pos (hrun.r_pos hcfg k) (hrun.ρ_pos hcfg k) _ _ _ i) (hrun.ρ_pos hcfg k)
  by_cases hK : tr.inK1 P k
  · rwa [(hrun.2.2.2.2 k hK).2.2.2.1]
  · rw [(hrun.2.2.2.1 k hK).1 i]; split_ifs
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hrun.r_pos hcfg k)) (by linarith [hcfg.1])
    · exact hsT

private lemma tendsto_count_atTop_of_infinite {E : ℕ → Prop} [DecidablePred E]
    (hInf : Set.Infinite {k | E k}) :
    Tendsto (fun k ↦ ((Finset.range k).filter E).card) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  suffices ∃ K, N ≤ ((Finset.range K).filter E).card from let ⟨K, hK⟩ := this; ⟨K, fun k hk ↦
    hK.trans (Finset.card_le_card (Finset.filter_subset_filter E (Finset.range_mono hk)))⟩
  induction N with | zero => exact ⟨0, Nat.zero_le _⟩ | succ N ih =>
    obtain ⟨K, hK⟩ := ih; obtain ⟨m, hmE, hmgt⟩ := hInf.exists_gt K
    have hcard := Finset.card_le_card (s := insert m ((Finset.range K).filter E))
      (t := (Finset.range (m + 1)).filter E) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hmE⟩
        · rcases Finset.mem_filter.mp hx' with ⟨hr, hEx⟩; exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hEx⟩
    rw [Finset.card_insert_of_notMem fun hm ↦
      lt_irrefl K (hmgt.trans (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))] at hcard
    exact ⟨m + 1, by omega⟩

private lemma geom_step_eq_pow_count {u : ℕ → ℝ} {E : ℕ → Prop} [DecidablePred E] {q : ℝ}
    (hstep : ∀ k, (E k → u (k + 1) = q * u k) ∧ (¬ E k → u (k + 1) = u k)) (k : ℕ) :
    u k = q ^ ((Finset.range k).filter E).card * u 0 := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with hk
    · rw [Finset.card_insert_of_notMem (by simp), (hstep k).1 hk, ih, pow_succ']; ring
    · rw [(hstep k).2 hk, ih]

private lemma tendsto_zero_of_infinite_geom_decay {u : ℕ → ℝ} {E : ℕ → Prop} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hInf : Set.Infinite {k | E k})
    (hstep : ∀ k, (E k → u (k + 1) = δ * u k) ∧ (¬ E k → u (k + 1) = u k)) :
    Tendsto u atTop (𝓝 0) := by
  classical
  rw [funext (geom_step_eq_pow_count hstep)]; simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).comp
      (tendsto_count_atTop_of_infinite hInf)).mul_const (u 0)

theorem IsEBSARun.tendsto_γ_zero_of_infinite_inK1 {P : BilevelProblem d l m p q}
    {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (hInf : Set.Infinite {k | tr.inK1 P k}) :
    Tendsto tr.γ atTop (𝓝 0) := tendsto_zero_of_infinite_geom_decay hcfg.2.2.2.2.2.1
  (hcfg.2.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.2.1) hInf hrun.γ_step

theorem IsEBSARun.tendsto_τ_zero_of_infinite_inStationary {P : BilevelProblem d l m p q}
    {cfg : EBSASettings} {tr : EBSASequence d l m p q} (hrun : P.IsEBSARun cfg tr)
    (hcfg : cfg.WellFormed) (hInf : Set.Infinite {k | tr.inStationary P k}) :
    Tendsto tr.τ atTop (𝓝 0) := tendsto_zero_of_infinite_geom_decay hcfg.2.2.2.2.2.1
  (hcfg.2.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.2.1) hInf hrun.τ_step

theorem IsEBSARun.tendsto_εSeq_zero_of_infinite_inK2 {P : BilevelProblem d l m p q}
    {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (hInf : Set.Infinite {k | tr.inK2 P k}) :
    Tendsto tr.εSeq atTop (𝓝 0) := tendsto_zero_of_infinite_geom_decay hcfg.2.2.2.2.2.1
  (hcfg.2.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.2.1) hInf hrun.εSeq_step

/-- In the stationary regime, `-tr.dDir k` equals the upper-level hypergradient at
`(tr.lam (k + 1), tr.mu (k + 1))`. -/
theorem IsEBSARun.neg_dDir_eq_of_inStationary {P : BilevelProblem d l m p q}
    {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed) (hsmooth : P.HasStandingSmoothness)
    {k : ℕ} (hS : tr.inStationary P k) :
    -tr.dDir k = ∇ (fun x' ↦ P.upperObj x' (tr.y (k + 1))) (tr.x k) +
        (fderiv ℝ (fun x' ↦ P.upperIneq x' (tr.y (k + 1))) (tr.x k)).adjoint (tr.lam (k + 1)) +
        (fderiv ℝ (fun x' ↦ P.upperEq x' (tr.y (k + 1))) (tr.x k)).adjoint (tr.mu (k + 1)) +
        (tr.V k).adjoint (∇ (P.upperObj (tr.x k)) (tr.y (k + 1)) +
          (fderiv ℝ (P.upperIneq (tr.x k)) (tr.y (k + 1))).adjoint (tr.lam (k + 1)) +
          (fderiv ℝ (P.upperEq (tr.x k)) (tr.y (k + 1))).adjoint (tr.mu (k + 1))) := by
  rw [hasStandingSmoothness_def] at hsmooth; rcases hsmooth with ⟨hF1, hG1, hH1, _, _⟩
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin l))).symm
  have hinl : DifferentiableAt ℝ (fun x' ↦ e (x', tr.y (k + 1))) (tr.x k) :=
    e.differentiableAt.comp (tr.x k) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hinr : DifferentiableAt ℝ (fun y' ↦ e (tr.x k, y')) (tr.y (k + 1)) :=
    e.differentiableAt.comp (tr.y (k + 1)) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hst := (hrun.2.2.2.2 k hS.1).2.2.2.2.2.2.2.2.2.2.2.1 hS.2
  rw [(hrun.2.2.2.2 k hS.1).2.2.2.2.2.1, neg_neg, P.gradient_upperAugLagrangian_x
    (hrun.c_pos hcfg k) _ _ ((hF1.differentiable one_ne_zero _).comp _ hinl)
    ((hG1.differentiable one_ne_zero _).comp _ hinl) ((hH1.differentiable one_ne_zero _).comp _
    hinl), P.gradient_upperAugLagrangian_y (hrun.c_pos hcfg k) _ _
    ((hF1.differentiable one_ne_zero _).comp _ hinr) ((hG1.differentiable one_ne_zero _).comp _
    hinr) ((hH1.differentiable one_ne_zero _).comp _ hinr),
    show (WithLp.toLp 2 fun i ↦ max (0 : ℝ) (tr.lamBar cfg k i + tr.c k *
      P.upperIneq (tr.x k) (tr.y (k + 1)) i)) = tr.lam (k + 1) by ext i; exact (hst.1 i).symm,
    show (WithLp.toLp 2 fun j ↦ tr.muBar cfg k j + tr.c k *
      P.upperEq (tr.x k) (tr.y (k + 1)) j) = tr.mu (k + 1) by ext j; exact (hst.2.1 j).symm,
    add_assoc]

/-- Boundedness of `(tr.lam, tr.mu)` forces `inK2` infinitely often whenever `inStationary` holds
infinitely often. -/
theorem IsEBSARun.infinite_inK2_of_infinite_inStationary_of_bdd_multipliers
    {P : BilevelProblem d l m p q} {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hrun : P.IsEBSARun cfg tr) (hcfg : cfg.WellFormed)
    (hStat : Set.Infinite {k | tr.inStationary P k})
    (hBdd : Bornology.IsBounded (Set.range fun k ↦ (tr.lam k, tr.mu k))) :
    Set.Infinite {k | tr.inK2 P k} := by
  classical
  by_contra hFin; have hFinSet : ({k | tr.inK2 P k}).Finite := Set.not_infinite.mp hFin
  obtain ⟨B₀, hB₀⟩ := hFinSet.bddAbove; set k₀ := B₀ + 1
  have hk₀ : ∀ k ≥ k₀, ¬ tr.inK2 P k := fun k hk h2 ↦ not_le_of_gt (Nat.lt_of_succ_le hk) (hB₀ h2)
  have hε_const : ∀ k ≥ k₀, tr.εSeq k = tr.εSeq k₀ := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl | succ k hk ih => exact ((hrun.εSeq_step k).2 (hk₀ k hk)).trans ih
  have hc_top : Tendsto tr.c atTop atTop := by
    rw [funext (geom_step_eq_pow_count hrun.c_step)]
    exact ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hcfg.2.2.2.2.2.1).mpr
      (hcfg.2.2.2.2.2.2.1.trans hcfg.2.2.2.2.2.2.2.1))).comp (tendsto_count_atTop_of_infinite
      fun h ↦ hStat ((h.union hFinSet).subset fun x hx ↦ by
        by_cases hx2 : tr.inK2 P x <;> simp_all))).atTop_mul_const (hrun.c_pos hcfg 0)
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hBdd
  have hnorm_bd : ∀ k, max ‖tr.lam k‖ ‖tr.mu k‖ ≤ max B 0 := fun k ↦ by
    have hdk := (mem_closedBall_zero_iff.mp (hB ⟨k, rfl⟩)).trans (le_max_left B 0)
    exact max_le ((le_max_left _ _).trans hdk) ((le_max_right _ _).trans hdk)
  set ε₀ := tr.εSeq k₀; have hε₀ : 0 < ε₀ := hrun.εSeq_pos hcfg k₀
  set Mbox := max cfg.lamMax (max |cfg.muMin| |cfg.muMax|)
  obtain ⟨K₁, hK₁⟩ := (tendsto_atTop.mp hc_top ((max B 0 + Mbox + 1) / ε₀)).exists_forall_of_atTop
  obtain ⟨k, hkS, hkgt⟩ := hStat.exists_gt (max k₀ K₁)
  have hc_large := (div_le_iff₀ hε₀).mp (hK₁ k ((le_max_right _ _).trans hkgt.le))
  have hk_k₀ : k ≥ k₀ := (le_max_left _ _).trans hkgt.le
  have hnot_lt : ¬ P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)) < ε₀ := fun hr ↦
    hk₀ k hk_k₀ ⟨hkS, by rwa [hε_const k hk_k₀]⟩
  have hst := (hrun.2.2.2.2 k hkS.1).2.2.2.2.2.2.2.2.2.2.2.1 hkS.2; have hck := hrun.c_pos hcfg k
  rw [P.upperResidual_lt_iff hε₀, not_and_or] at hnot_lt
  rcases hnot_lt with hH_fail | hG_fail
  · push Not at hH_fail; rcases hH_fail with ⟨j, hj⟩
    have hmuBar : |tr.muBar cfg k j| ≤ Mbox := (abs_projMu_le (hcfg.2.2.2.2.2.2.2.2.2.2.2.1.trans
      hcfg.2.2.2.2.2.2.2.2.2.2.2.2).le (tr.mu k) j).trans (le_max_right _ _)
    have h1 := abs_sub_abs_le_abs_sub (tr.c k * P.upperEq (tr.x k) (tr.y (k + 1)) j)
      (-tr.muBar cfg k j)
    rw [abs_mul, abs_of_pos hck, abs_neg, sub_neg_eq_add, show tr.c k * P.upperEq (tr.x k)
      (tr.y (k + 1)) j + tr.muBar cfg k j = tr.mu (k + 1) j by rw [hst.2.1 j]; ring] at h1
    have hcoord : |tr.mu (k + 1) j| ≤ ‖tr.mu (k + 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tr.mu (k + 1)) j
    linarith [hnorm_bd (k + 1), le_max_right ‖tr.lam (k + 1)‖ ‖tr.mu (k + 1)‖,
      mul_le_mul_of_nonneg_left hj hck.le]
  · push Not at hG_fail; rcases hG_fail with ⟨i, hi⟩
    have hlami := hst.1 i; have hlam_nn : 0 ≤ tr.lam (k + 1) i := hlami ▸ le_max_left _ _
    have hlamBar : 0 ≤ tr.lamBar cfg k i ∧ tr.lamBar cfg k i ≤ cfg.lamMax :=
      projLambda_mem_Icc hcfg.2.2.2.2.2.2.2.2.2.2.1.le (tr.lam k) i
    have hlamM : tr.lamBar cfg k i ≤ Mbox := hlamBar.2.trans (le_max_left _ _)
    by_cases hGi : 0 < P.upperIneq (tr.x k) (tr.y (k + 1)) i
    · rw [min_eq_right (by linarith), abs_neg, abs_of_pos hGi] at hi
      have hmul := mul_le_mul_of_nonneg_left hi hck.le
      have hge : tr.c k * ε₀ ≤ tr.lam (k + 1) i :=
        hlami ▸ le_trans (by linarith [hlamBar.1, hmul]) (le_max_right (0 : ℝ) _)
      have hcoord : tr.lam (k + 1) i ≤ ‖tr.lam (k + 1)‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hlam_nn] using PiLp.norm_apply_le (tr.lam (k + 1)) i
      linarith [hnorm_bd (k + 1), le_max_left ‖tr.lam (k + 1)‖ ‖tr.mu (k + 1)‖,
        hlamBar.1.trans hlamM]
    · push Not at hGi; rw [abs_of_nonneg (le_min hlam_nn (by linarith))] at hi
      have hneg : tr.lamBar cfg k i + tr.c k * P.upperIneq (tr.x k) (tr.y (k + 1)) i < 0 := by
        nlinarith [hi.trans (min_le_right _ _), norm_nonneg (tr.lam 0), hnorm_bd 0,
          le_max_left ‖tr.lam 0‖ ‖tr.mu 0‖, hlamBar.1]
      rw [hlami, max_eq_left hneg.le] at hi; linarith [hi.trans (min_le_left _ _)]

/-! ### Numerical Infeasibility, Objective Gaps, and Stopping Criteria -/

/-- Numerical bilevel infeasibility metric combining upper/lower violations and $f - V$. -/
noncomputable def infeasMeasure (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) : ℝ :=
  ((Finset.univ : Finset (Fin p)).fold max 0 fun i ↦ max (P.upperIneq xBar yBar i) 0) +
    ((Finset.univ : Finset (Fin q)).fold max 0 fun j ↦ |P.upperEq xBar yBar j|) +
    ((Finset.univ : Finset (Fin m)).fold max 0 fun i ↦ max (P.lowerIneq xBar yBar i) 0) +
    (P.lowerObj xBar yBar - P.lowerValueFn xBar)

theorem infeasMeasure_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) :
    P.infeasMeasure xBar yBar =
      ((Finset.univ : Finset (Fin p)).fold max 0 fun i ↦ max (P.upperIneq xBar yBar i) 0) +
        ((Finset.univ : Finset (Fin q)).fold max 0 fun j ↦ |P.upperEq xBar yBar j|) +
        ((Finset.univ : Finset (Fin m)).fold max 0 fun i ↦ max (P.lowerIneq xBar yBar i) 0) +
        (P.lowerObj xBar yBar - P.lowerValueFn xBar) := by rfl

theorem infeasMeasure_eq_zero_of_mem_bilevelFeasibleSet (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hmem : WithLp.toLp 2 (xBar, yBar) ∈ P.bilevelFeasibleSet) :
    P.infeasMeasure xBar yBar = 0 := by
  rw [mem_bilevelFeasibleSet_iff, mem_lowerSolSet_iff] at hmem
  rcases hmem with ⟨hG, hH, hg, hmin⟩
  have hleast : IsLeast (P.lowerObj xBar '' (P.lowerLevelNLP xBar).feasibleSet)
      (P.lowerObj xBar yBar) := ⟨⟨yBar, P.lowerLevelNLP_isFeasible_iff.mpr hg, rfl⟩,
    by rintro _ ⟨y', hy', rfl⟩; exact hmin y' (P.lowerLevelNLP_isFeasible_iff.mp hy')⟩
  rw [infeasMeasure_def, lowerValueFn_def, hleast.csInf_eq, sub_self,
    le_antisymm ((Finset.fold_max_le 0).mpr ⟨le_rfl, fun i _ ↦ max_le (hG i) le_rfl⟩)
      (finset_fold_max_nonneg _ _), le_antisymm ((Finset.fold_max_le 0).mpr ⟨le_rfl, fun j _ ↦ by
      simp [hH]⟩) (finset_fold_max_nonneg _ _), le_antisymm ((Finset.fold_max_le 0).mpr ⟨le_rfl,
      fun i _ ↦ max_le (hg i) le_rfl⟩) (finset_fold_max_nonneg _ _)]; ring

/-- Zero infeasibility characterizes bilevel feasibility when $f(\bar{x}, \cdot)$ is bounded below
on the lower-level feasible set and $V(\bar{x}) \le f(\bar{x}, \bar{y})$. -/
theorem infeasMeasure_eq_zero_iff (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    (hbdd : BddBelow (P.lowerObj xBar '' (P.lowerLevelNLP xBar).feasibleSet))
    (hge : P.lowerValueFn xBar ≤ P.lowerObj xBar yBar) :
    P.infeasMeasure xBar yBar = 0 ↔ WithLp.toLp 2 (xBar, yBar) ∈ P.bilevelFeasibleSet := by
  refine ⟨fun hz ↦ ?_, P.infeasMeasure_eq_zero_of_mem_bilevelFeasibleSet⟩
  rw [infeasMeasure_def] at hz
  have hn1 := finset_fold_max_nonneg (Finset.univ : Finset (Fin p))
    fun i ↦ max (P.upperIneq xBar yBar i) 0
  have hn2 := finset_fold_max_nonneg (Finset.univ : Finset (Fin q)) fun j ↦ |P.upperEq xBar yBar j|
  have hn3 := finset_fold_max_nonneg (Finset.univ : Finset (Fin m))
    fun i ↦ max (P.lowerIneq xBar yBar i) 0
  have hn4 : 0 ≤ P.lowerObj xBar yBar - P.lowerValueFn xBar := sub_nonneg.mpr hge
  rw [mem_bilevelFeasibleSet_iff, mem_lowerSolSet_iff]
  refine ⟨fun i ↦ (le_max_left _ _).trans (((Finset.fold_max_le (0 : ℝ)).mp (by linarith)).2 i
    (Finset.mem_univ i)), by ext j; exact abs_nonpos_iff.mp (((Finset.fold_max_le (0 : ℝ)).mp
    (by linarith)).2 j (Finset.mem_univ j)), fun i ↦ (le_max_left _ _).trans
    (((Finset.fold_max_le (0 : ℝ)).mp (by linarith)).2 i (Finset.mem_univ i)), fun y' hy' ↦ ?_⟩
  rw [show P.lowerObj xBar yBar = P.lowerValueFn xBar by linarith, lowerValueFn_def]
  exact csInf_le hbdd ⟨y', P.lowerLevelNLP_isFeasible_iff.mpr hy', rfl⟩

/-- Relative upper-level objective gap $R_F = \frac{F(\bar{x}, \bar{y}) - F^*}{1 + |F^*|}$. -/
noncomputable def relObjGapUpper (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) (optF : ℝ) : ℝ :=
  (P.upperObj xBar yBar - optF) / (1 + |optF|)

/-- Relative lower-level objective gap $R_f = \frac{f(\bar{x}, \bar{y}) - f^*}{1 + |f^*|}$. -/
noncomputable def relObjGapLower (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) (optf : ℝ) : ℝ :=
  (P.lowerObj xBar yBar - optf) / (1 + |optf|)

/-- Combined stationarity and feasibility residual $\mathrm{Res}_k$ at zero-indexed step $k$. -/
noncomputable def ebsaResidual (P : BilevelProblem d l m p q)
    (tr : EBSASequence d l m p q) (k : ℕ) : ℝ :=
  max ‖tr.dDir k‖ (P.upperResidual (tr.lam (k + 1)) (tr.x k) (tr.y (k + 1)))

/-- Composite six-clause numerical stopping predicate at zero-indexed step $k$ (iteration $k+1$). -/
def ebsaShouldStop (P : BilevelProblem d l m p q) (tr : EBSASequence d l m p q) (k : ℕ) : Prop :=
  P.ebsaResidual tr k < (1 : ℝ) / 10 ^ 9 ∨ 1000 < k + 1 ∨
    (200 < k + 1 ∧ |P.ebsaResidual tr k - P.ebsaResidual tr (k - 1)| < (1 : ℝ) / 10 ^ 18) ∨
    (300 < k + 1 ∧ (10 : ℝ) ^ 3 < |P.ebsaResidual tr k|) ∨
    (300 < k + 1 ∧ |P.ebsaResidual tr k - P.ebsaResidual tr (k - 1)| < (1 : ℝ) / 10 ^ 9) ∨
    (800 < k + 1 ∧ |P.ebsaResidual tr k| < (1 : ℝ) / 10 ^ 2)

end BilevelProblem

end Papers.arxiv_2408_09661
