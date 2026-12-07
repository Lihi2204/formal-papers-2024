module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11406.ProjectionCounterexamples
import Papers.arxiv_2405_11406.SafetyBarrier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Existence of Safe Exponentially Stable Controllers, Cylinder Relaxation, and Composition

Sharp joint existence theorems for safe and exponentially stable feedback controllers on compact
and unbounded-cylinder zeroing-barrier domains, together with pointwise and compact-domain
guarantees for the composed FESSNC projection operator `fessncController` of `arXiv:2405.11406`
(*"FESSNC: Fast Exponentially Stable and Safe Neural Controller"*), under standard Lean axioms.

## Main declarations
- **Barrier-maximizer joint existence**: `existence_safe_expStable_of_zbf_maximizer`,
  `existence_safe_expStable_of_strengthened_safety`.
- **Coordinate projection, inward-gradient ZBF existence & cylinder relaxation**:
  `coordProj`, `coordProj_def`, `coordProj_apply`, `norm_coordProj_le`, `coordProj_self`,
  `existence_safe_expStable_of_inward_zbf`, `existence_safe_expStable_unbounded_cylinder`.
- **Composed FESSNC operator guarantees & non-vacuity**:
  `fessncController_pointwise_safe_and_stable`, `fessncController_zero_eq_zero`,
  `fessncController_mem_intersection`,
  `fessncController_isSafeControlLaw_of_quadratic_diffusion_bound`,
  `fessncController_isSafeControlLaw_of_tangent_diffusion`,
  `fessncController_safe_and_expStable_of_tangent_diffusion`,
  `fessncController_ball_quadratic_nonvacuous`,
  `itoFessncController_pointwise_safe_and_stable`, `itoFessncController_zero_eq_zero`,
  `itoFessncController_isSafeControlLaw`, `itoFessncController_safe_and_expStable`,
  `itoFessncController_non_tangent_nonvacuous`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2405.11406v1`): Section 4.2
(Theorem 4.4, Remark 4.5), Section 5 (Algorithm 1), and Appendix A.1.6
(Proof of Theorem 4.4).

## Formalization notes
In `arXiv:2405.11406v1`, unconditional joint existence in Theorem 4.4 fails on disconnected
compact safe regions (certified by `counterexample_thm5_disconnected_safeRegion` in
`Papers.arxiv_2405_11406.ProjectionCounterexamples`), and sequential projection composition in
Algorithm 1 fails safety when `⟪∇ h x, ∇ V x⟫ > 0` (certified by
`counterexample_fessncController_unaligned_not_safe`), while preserving the zeroing-barrier
inequality under `⟪∇ h x, ∇ V x⟫ ≤ 0`. Sharp repaired existence theorems on compact and
unbounded-cylinder safe regions and composed-projection guarantees are proved below. Note that
`fessncController` composes `approxExpStableProj` with the unadjusted `approxSafetyProj`, so
trajectory safety (`IsSafeControlLaw`) requires tangent/quadratic diffusion (proved below);
`itoFessncController` composes `approxExpStableProj` with `itoApproxSafetyProj` and proves
both trajectory safety (`IsSafeControlLaw`) and Mao exponential stability for general
non-tangent diffusion directly via `stochastic_zbf_safety_ito_corrected`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter Finset ProbabilityTheory Set TauCeti Topology
open scoped NNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### 1. Barrier-maximizer joint existence construction -/

section MaximizerExistence

/-- **Barrier-maximizer joint existence**: when `0` maximizes a `C²` barrier `h` on `safeRegion h`
with coercive gap `ε * ‖x‖ ^ p ≤ h 0 - h x`, `ODE.IsClassK α`, and Lipschitz `u₀` satisfies
`q * (h 0 - h x) ≤ ℒ_{u₀} h(x)` on `safeRegion h` (`0 < q`), the potential `V(x) := h 0 - h x`
certifies `u₀ ∈ expStableControllers f g V (-q) (safeRegion h) ∩ safeControllerSet`. -/
theorem existence_safe_expStable_of_zbf_maximizer {d r : ℕ}
    {f u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {ε p q : ℝ} {Ku : NNReal}
    (hh : ContDiff ℝ 2 h) (hmax : ∀ x ∈ safeRegion h, h x ≤ h 0)
    (hε : 0 < ε) (hp : 0 < p) (hcoerc : ∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ h 0 - h x)
    (hα : ODE.IsClassK α) (hq : 0 < q) (hu₀ : LipschitzOnWith Ku u₀ (safeRegion h))
    (hmargin : ∀ x ∈ safeRegion h, q * (h 0 - h x) ≤ derivativeOperator f g u₀ h x) :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h 0 - h x
    ContDiff ℝ 2 V ∧ V 0 = 0 ∧ (∀ x ∈ safeRegion h, x ≠ 0 → 0 < V x) ∧
      (∀ x ∈ safeRegion h, ‖x‖ ≤ (V x / ε) ^ (1 / p)) ∧
      u₀ ∈ expStableControllers f g V (-q) (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h) := by
  intro V
  have hV_pos : ∀ x ∈ safeRegion h, x ≠ 0 → 0 < V x := fun x hx hx0 ↦
    (mul_pos hε (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) p)).trans_le (hcoerc x hx)
  have hnorm_bd : ∀ x ∈ safeRegion h, ‖x‖ ≤ (V x / ε) ^ (1 / p) := fun x hx ↦ by
    calc ‖x‖ = (‖x‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (V x / ε) ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) p)
          ((le_div_iff₀' hε).mpr (hcoerc x hx)) (one_div_nonneg.mpr hp.le)
  refine ⟨contDiff_const.sub hh, sub_self (h 0), hV_pos, hnorm_bd, ?_, ?_⟩
  · rw [mem_expStableControllers_iff, isExpStableController_iff]
    refine ⟨⟨Ku, hu₀⟩, fun x hx ↦ ?_⟩
    have hsub : V = (fun _ ↦ h 0) - h := rfl
    rw [hsub, derivativeOperator_sub f g u₀ contDiffAt_const hh.contDiffAt,
      derivativeOperator_const, zero_sub]
    dsimp only [Pi.sub_apply]; linarith [hmargin x hx]
  · rw [mem_safeControllerSet_iff, isSafeController_iff]
    refine ⟨⟨Ku, hu₀⟩, fun x hx ↦ ?_⟩
    have hLh_nn : 0 ≤ derivativeOperator f g u₀ h x :=
      (mul_nonneg hq.le (sub_nonneg.mpr (hmax x hx))).trans (hmargin x hx)
    linarith [hα.nonneg ((mem_safeRegion_iff h x).mp hx)]

/-- Strengthened-safety specialization of `existence_safe_expStable_of_zbf_maximizer` when `α`
admits linear upper slope `α s ≤ q * s` on `[0, h 0]` and `-α(h x) + q * h 0 ≤ ℒ_{u₀} h(x)`. -/
theorem existence_safe_expStable_of_strengthened_safety {d r : ℕ}
    {f u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {ε p q : ℝ} {Ku : NNReal}
    (hh : ContDiff ℝ 2 h) (hmax : ∀ x ∈ safeRegion h, h x ≤ h 0)
    (hε : 0 < ε) (hp : 0 < p) (hcoerc : ∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ h 0 - h x)
    (hα : ODE.IsClassK α) (hq : 0 < q) (hα_ub : ∀ s ∈ Icc 0 (h 0), α s ≤ q * s)
    (hu₀ : LipschitzOnWith Ku u₀ (safeRegion h))
    (hsafe_strong : ∀ x ∈ safeRegion h, -α (h x) + q * h 0 ≤ derivativeOperator f g u₀ h x) :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h 0 - h x
    ContDiff ℝ 2 V ∧ V 0 = 0 ∧ (∀ x ∈ safeRegion h, x ≠ 0 → 0 < V x) ∧
      (∀ x ∈ safeRegion h, ‖x‖ ≤ (V x / ε) ^ (1 / p)) ∧
      u₀ ∈ expStableControllers f g V (-q) (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h) := by
  refine existence_safe_expStable_of_zbf_maximizer hh hmax hε hp hcoerc hα hq hu₀ fun x hx ↦ ?_
  linarith [hα_ub (h x) ⟨(mem_safeRegion_iff h x).mp hx, hmax x hx⟩, hsafe_strong x hx]

end MaximizerExistence

/-! ### 2. Coordinate projection, inward-gradient ZBF existence, and cylinder relaxation -/

section InwardZBFAndCylinder

private lemma norm_single_eq {d : ℕ} (i : Fin d) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin d, ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d)) k‖ ^ 2) =
      a ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Orthogonal coordinate projection from `ℝ^d` onto the first `j` coordinates (`j ≤ d`). -/
def coordProj {j d : ℕ} (hjd : j ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
  ∑ i : Fin j, ContinuousLinearMap.smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hjd i)) (EuclideanSpace.single i (1 : ℝ))

/-- Function-level unfolding equation for `coordProj`. -/
theorem coordProj_def {j d : ℕ} (hjd : j ≤ d) :
    coordProj hjd = ∑ i : Fin j, ContinuousLinearMap.smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hjd i)) (EuclideanSpace.single i (1 : ℝ)) := by
  rw [coordProj]

/-- Coordinatewise evaluation `coordProj hjd x i = x (Fin.castLE hjd i)`. -/
@[simp, grind =] theorem coordProj_apply {j d : ℕ} (hjd : j ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin j) :
    coordProj hjd x i = x (Fin.castLE hjd i) := by
  rw [coordProj_def]; simp [Pi.single_apply]

/-- Non-expansiveness `‖coordProj hjd x‖ ≤ ‖x‖` of the coordinate projection. -/
theorem norm_coordProj_le {j d : ℕ} (hjd : j ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordProj hjd x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq (coordProj hjd x), EuclideanSpace.norm_eq x]
  refine Real.sqrt_le_sqrt ?_
  have hmap : (∑ i : Fin j, ‖coordProj hjd x i‖ ^ 2) =
      ∑ m ∈ Finset.univ.map (Fin.castLEEmb hjd), ‖x m‖ ^ 2 := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hmap]; exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ sq_nonneg ‖x m‖

/-- At full dimension `j = d`, `coordProj (le_refl d)` is the identity map. -/
@[simp] theorem coordProj_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordProj (le_refl d) x = x := by ext i; simp

private lemma hessianMatrix_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = 1 := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hcd : ContDiff ℝ (⊤ : ℕ∞) V := contDiff_const.mul (contDiff_norm_sq ℝ)
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
  have hfd : fderiv ℝ V = L := by
    ext y v
    have hg : HasGradientAt V y y := by
      convert (hcd.differentiable (by norm_num) y).hasGradientAt using 1
      simpa [V] using (TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 y).symm
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg).fderiv]; rfl
  ext i j
  rw [hessianMatrix_apply, hfd, L.fderiv]
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
    (1 : Matrix (Fin d) (Fin d) ℝ) i j
  rw [EuclideanSpace.inner_single_left, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma inner_grad_comp_coordProj {j d : ℕ} (hjd : j ≤ d)
    {h₁ : EuclideanSpace ℝ (Fin j) → ℝ} (hh₁ : ContDiff ℝ 2 h₁)
    (x w : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ (fun y ↦ h₁ (coordProj hjd y)) x, w⟫ =
      ⟪∇ h₁ (coordProj hjd x), coordProj hjd w⟫ := by
  set P := coordProj hjd
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h₁ (P y)
  have hd_h₁ : DifferentiableAt ℝ h₁ (P x) := (hh₁.differentiable (by norm_num)) (P x)
  have hd_h : DifferentiableAt ℝ h x := hd_h₁.comp x P.differentiableAt
  have hchain : fderiv ℝ h x = (fderiv ℝ h₁ (P x)).comp P :=
    (hd_h₁.hasFDerivAt.comp x P.hasFDerivAt).fderiv
  have hlhs : ⟪∇ h x, w⟫ = fderiv ℝ h x w := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hd_h.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply]
  have hrhs : ⟪∇ h₁ (P x), P w⟫ = fderiv ℝ h₁ (P x) (P w) := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp hd_h₁.hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply]
  rw [hlhs, hrhs, hchain, ContinuousLinearMap.comp_apply]

private lemma trace_hessian_comp_coordProj {j d r : ℕ} (hjd : j ≤ d)
    {h₁ : EuclideanSpace ℝ (Fin j) → ℝ} (hh₁ : ContDiff ℝ 2 h₁)
    (A : Matrix (Fin d) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (Aᵀ * hessianMatrix (fun y ↦ h₁ (coordProj hjd y)) x * A) =
      ∑ k : Fin r, ∑ i₁ : Fin j, ∑ i₂ : Fin j,
        A (Fin.castLE hjd i₁) k * hessianMatrix h₁ (coordProj hjd x) i₁ i₂ *
          A (Fin.castLE hjd i₂) k := by
  set P := coordProj hjd
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ h₁ (P y)
  have hfd_eq : ∀ y, fderiv ℝ h y = (fderiv ℝ h₁ (P y)).comp P := fun y ↦
    (((hh₁.differentiable (by norm_num)) (P y)).hasFDerivAt.comp y P.hasFDerivAt).fderiv
  have hd2_h₁ : Differentiable ℝ (fderiv ℝ h₁) :=
    (hh₁.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd2_h : Differentiable ℝ (fderiv ℝ h) :=
    ((hh₁.comp P.contDiff).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hH_bilin : ∀ m n : Fin d, hessianMatrix h x m n =
      fderiv ℝ (fderiv ℝ h₁) (P x) (P (EuclideanSpace.single m 1))
        (P (EuclideanSpace.single n 1)) := by
    intro m n
    set vn := EuclideanSpace.single n (1 : ℝ); set vm := EuclideanSpace.single m (1 : ℝ)
    have ev_h : fderiv ℝ (fun y ↦ fderiv ℝ h y vn) x vm = fderiv ℝ (fderiv ℝ h) x vm vn :=
      congr_fun (congr_arg DFunLike.coe (((ContinuousLinearMap.apply ℝ ℝ vn).hasFDerivAt.comp x
        (hd2_h x).hasFDerivAt).fderiv)) vm
    have ev_h₁ : fderiv ℝ (fun z ↦ fderiv ℝ h₁ z (P vn)) (P x) (P vm) =
        fderiv ℝ (fderiv ℝ h₁) (P x) (P vm) (P vn) :=
      congr_fun (congr_arg DFunLike.coe (((ContinuousLinearMap.apply ℝ ℝ (P vn)).hasFDerivAt.comp
        (P x) (hd2_h₁ (P x)).hasFDerivAt).fderiv)) (P vm)
    have hfun : (fun y ↦ fderiv ℝ h y vn) = (fun z ↦ fderiv ℝ h₁ z (P vn)) ∘ P := by
      ext y; simp [hfd_eq]
    have hd_ev : DifferentiableAt ℝ (fun z ↦ fderiv ℝ h₁ z (P vn)) (P x) :=
      (ContinuousLinearMap.apply ℝ ℝ (P vn)).differentiableAt.comp (P x) (hd2_h₁ (P x))
    have hch : fderiv ℝ (fun y ↦ fderiv ℝ h y vn) x vm =
        fderiv ℝ (fun z ↦ fderiv ℝ h₁ z (P vn)) (P x) (P vm) := by
      rw [hfun]; exact congr_fun (congr_arg DFunLike.coe
        (hd_ev.hasFDerivAt.comp x P.hasFDerivAt).fderiv) vm
    rw [hessianMatrix_apply, ← ev_h, hch, ev_h₁]
  have hP_cast : ∀ i : Fin j, P (EuclideanSpace.single (Fin.castLE hjd i) 1) =
      EuclideanSpace.single i 1 := fun i ↦ by ext k; simp [P, Fin.ext_iff]
  set S : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hjd)
  have hP_out : ∀ m : Fin d, m ∉ S → P (EuclideanSpace.single m 1) = 0 := fun m hm ↦ by
    ext k; rw [coordProj_apply]
    have hne : Fin.castLE hjd k ≠ m :=
      fun heq ↦ hm (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, heq⟩)
    simp [hne]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have houter : ∀ m : Fin d, m ∉ S →
      (∑ n : Fin d, A m k * hessianMatrix h x m n * A n k) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun n _ ↦ by
      rw [hH_bilin m n, hP_out m hm, map_zero, zero_apply, mul_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun m _ hm ↦ houter m hm), Finset.sum_map]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have hinner : ∀ n : Fin d, n ∉ S →
      A (Fin.castLEEmb hjd i₁) k * hessianMatrix h x (Fin.castLEEmb hjd i₁) n * A n k = 0 :=
    fun n hn ↦ by rw [hH_bilin _ n, hP_out n hn, map_zero, mul_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun n _ hn ↦ hinner n hn), Finset.sum_map]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  simp only [Fin.castLEEmb_apply, hH_bilin, hP_cast, hessianMatrix_apply]

private lemma exists_linear_feedback_cylinder {j d r : ℕ} (hjd : j ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h₁ : EuclideanSpace ℝ (Fin j) → ℝ} {α : ℝ → ℝ} {Kf Kg : NNReal} {L : ℝ}
    (hC₁_bdd : Bornology.IsBounded (safeRegion h₁)) (hh₁ : ContDiff ℝ 2 h₁) (hh₁0 : 0 < h₁ 0)
    (hinward : ∀ y ∈ safeRegion h₁, y ≠ 0 → ⟪∇ h₁ y, y⟫ < 0)
    (hα : ODE.IsClassK α) (hEq : IsEquilibrium f g 0)
    (hf : LipschitzOnWith Kf f (safeRegion (fun x ↦ h₁ (coordProj hjd x))))
    (hg : LipschitzOnWith Kg g (safeRegion (fun x ↦ h₁ (coordProj hjd x)))) (hL_nn : 0 ≤ L)
    (hblock : ∀ x ∈ safeRegion (fun z ↦ h₁ (coordProj hjd z)),
      ‖coordProj hjd (f x)‖ ≤ L * ‖coordProj hjd x‖ ∧
        ∀ (i : Fin j) (k : Fin r), |g x (Fin.castLE hjd i) k| ≤ L * ‖coordProj hjd x‖) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h₁ (coordProj hjd x)
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃ K : ℝ, 0 < K ∧
      (fun x ↦ (-K) • x) ∈ expStableControllers f g V (-2) (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h) := by
  intro h V
  set P := coordProj hjd
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ safeRegion h := by
    rw [mem_safeRegion_iff]; dsimp only [h]; rw [map_zero]; exact hh₁0.le
  have hC₁_closed : IsClosed (safeRegion h₁) := isClosed_safeRegion hh₁.continuous
  have hC₁_cpt : IsCompact (safeRegion h₁) :=
    Metric.isCompact_of_isClosed_isBounded hC₁_closed hC₁_bdd
  set Hsum : EuclideanSpace ℝ (Fin j) → ℝ :=
    fun y ↦ ∑ i₁ : Fin j, ∑ i₂ : Fin j, |hessianMatrix h₁ y i₁ i₂|
  set ψ : EuclideanSpace ℝ (Fin j) → ℝ := fun y ↦
    -‖∇ h₁ y‖ * (L * ‖y‖) - (1 / 2 : ℝ) * (r : ℝ) * L ^ 2 * ‖y‖ ^ 2 * Hsum y + α (h₁ y)
  have hgrad_cont : Continuous (∇ h₁) := (hh₁.gradient_right (m := 1) (by norm_num)).continuous
  have hsum_cont : ∀ (I : Finset (Fin j)) (φ : Fin j → EuclideanSpace ℝ (Fin j) → ℝ),
      (∀ i ∈ I, Continuous (φ i)) → Continuous (fun y ↦ ∑ i ∈ I, φ i y) := by
    intro I φ hφ; classical
    induction I using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a I ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hφ a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))
  have hH_cont : Continuous Hsum := by
    refine hsum_cont Finset.univ (fun i₁ y ↦ ∑ i₂ : Fin j, |hessianMatrix h₁ y i₁ i₂|) fun i₁ _ ↦
      hsum_cont Finset.univ (fun i₂ y ↦ |hessianMatrix h₁ y i₁ i₂|) fun i₂ _ ↦ Continuous.abs ?_
    have hf2 : Continuous (fderiv ℝ (fderiv ℝ h₁)) :=
      ((hh₁.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
    simpa [hessianMatrix_apply] using ((hf2.clm_apply continuous_const).clm_apply continuous_const)
  have hα_cont : ContinuousOn (fun y ↦ α (h₁ y)) (safeRegion h₁) :=
    hα.continuousOn.comp hh₁.continuous.continuousOn fun y hy ↦ (mem_safeRegion_iff h₁ y).mp hy
  have hψ_cont : ContinuousOn ψ (safeRegion h₁) :=
    ((((hgrad_cont.norm.neg.mul (continuous_const.mul continuous_norm)).sub
      ((continuous_const.mul (continuous_norm.pow 2)).mul hH_cont)).continuousOn)).add hα_cont
  have hψ_le : ∀ x ∈ safeRegion h, ψ (P x) ≤ derivativeOperator f g 0 h x + α (h x) := by
    intro x hx
    obtain ⟨hbf, hbg⟩ := hblock x hx
    have hdr : -‖∇ h₁ (P x)‖ * (L * ‖P x‖) ≤ ⟪∇ h x, f x⟫ := by
      rw [inner_grad_comp_coordProj hjd hh₁ x (f x)]
      linarith [abs_real_inner_le_norm (∇ h₁ (P x)) (P (f x)), neg_abs_le ⟪∇ h₁ (P x), P (f x)⟫,
        mul_le_mul_of_nonneg_left hbf (norm_nonneg (∇ h₁ (P x)))]
    have htr : -(r : ℝ) * L ^ 2 * ‖P x‖ ^ 2 * Hsum (P x) ≤
        Matrix.trace ((g x)ᵀ * hessianMatrix h x * g x) := by
      rw [trace_hessian_comp_coordProj hjd hh₁ (g x) x]
      have hk_sum : ∀ k : Fin r,
          -(L ^ 2 * ‖P x‖ ^ 2 * Hsum (P x)) ≤ ∑ i₁ : Fin j, ∑ i₂ : Fin j,
            g x (Fin.castLE hjd i₁) k * hessianMatrix h₁ (P x) i₁ i₂ *
              g x (Fin.castLE hjd i₂) k := fun k ↦ by
        have hs : -(L ^ 2 * ‖P x‖ ^ 2 * Hsum (P x)) =
            ∑ i₁ : Fin j, ∑ i₂ : Fin j, -(L ^ 2 * ‖P x‖ ^ 2 * |hessianMatrix h₁ (P x) i₁ i₂|) := by
          dsimp only [Hsum]; simp only [Finset.mul_sum, Finset.sum_neg_distrib]
        rw [hs]
        refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
        set val := g x (Fin.castLE hjd i₁) k * hessianMatrix h₁ (P x) i₁ i₂ *
          g x (Fin.castLE hjd i₂) k
        have h12 : |g x (Fin.castLE hjd i₁) k| * |g x (Fin.castLE hjd i₂) k| ≤
            (L * ‖P x‖) * (L * ‖P x‖) :=
          mul_le_mul (hbg i₁ k) (hbg i₂ k) (abs_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right h12 (abs_nonneg (hessianMatrix h₁ (P x) i₁ i₂))
        have habs : |val| ≤ L ^ 2 * ‖P x‖ ^ 2 * |hessianMatrix h₁ (P x) i₁ i₂| := by
          dsimp only [val]; rw [abs_mul, abs_mul]
          linarith [show (L * ‖P x‖) * (L * ‖P x‖) * |hessianMatrix h₁ (P x) i₁ i₂| =
            L ^ 2 * ‖P x‖ ^ 2 * |hessianMatrix h₁ (P x) i₁ i₂| by ring]
        linarith [neg_abs_le val]
      have hall := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin r) _ ↦ hk_sum k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
      linarith
    rw [derivativeOperator_apply, controlledDrift_apply, Pi.zero_apply, add_zero]
    dsimp only [ψ, h]; linarith
  set Z₁ : Set (EuclideanSpace ℝ (Fin j)) := safeRegion h₁ ∩ ψ ⁻¹' Iic 0
  have hZ₁_cpt : IsCompact Z₁ := hC₁_cpt.of_isClosed_subset
    (hψ_cont.preimage_isClosed_of_isClosed hC₁_closed isClosed_Iic) inter_subset_left
  have hψ0 : 0 < ψ 0 := by
    dsimp only [ψ]; have hpos := hα.pos hh₁0
    simp only [norm_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]; linarith
  have hrad_nn : ∀ y ∈ safeRegion h₁, 0 ≤ -⟪∇ h₁ y, y⟫ := fun y hy ↦
    if hy0 : y = 0 then by subst hy0; simp else neg_nonneg.mpr (hinward y hy hy0).le
  have hK_sf_ex : ∃ K_sf : ℝ, 0 < K_sf ∧
      ∀ K : ℝ, K_sf ≤ K → ∀ y ∈ safeRegion h₁, 0 ≤ ψ y + K * (-⟪∇ h₁ y, y⟫) := by
    by_cases hZne : Z₁.Nonempty
    · obtain ⟨y₁, hy₁, hmin_rad⟩ := hZ₁_cpt.exists_isMinOn hZne
        (Continuous.inner (𝕜 := ℝ) hgrad_cont continuous_id).neg.continuousOn
      set δ : ℝ := -⟪∇ h₁ y₁, y₁⟫
      have hδ_pos : 0 < δ :=
        neg_pos.mpr (hinward y₁ hy₁.1 fun h0 ↦ not_lt_of_ge (h0 ▸ hy₁.2) hψ0)
      obtain ⟨y₂, _, hmin_ψ⟩ := hZ₁_cpt.exists_isMinOn hZne (hψ_cont.mono inter_subset_left)
      refine ⟨max 1 (max 0 (-ψ y₂) / δ + 1), lt_max_of_lt_left zero_lt_one, fun K hK y hy ↦ ?_⟩
      have hK_pos : 0 < K := (lt_max_of_lt_left zero_lt_one).trans_le hK
      by_cases hyZ : y ∈ Z₁
      · have hψ_lb : ψ y₂ ≤ ψ y := hmin_ψ hyZ
        have hmul : (max 0 (-ψ y₂) / δ + 1) * δ ≤ K * (-⟪∇ h₁ y, y⟫) :=
          mul_le_mul ((le_max_right _ _).trans hK) (hmin_rad hyZ) hδ_pos.le hK_pos.le
        have hsimp : (max 0 (-ψ y₂) / δ + 1) * δ = max 0 (-ψ y₂) + δ := by field_simp [hδ_pos.ne']
        linarith [le_max_right 0 (-ψ y₂)]
      · linarith [lt_of_not_ge fun hle ↦ hyZ ⟨hy, hle⟩, mul_nonneg hK_pos.le (hrad_nn y hy)]
    · refine ⟨1, zero_lt_one, fun K hK y hy ↦ ?_⟩
      linarith [lt_of_not_ge fun hle ↦ hZne ⟨y, hy, hle⟩,
        mul_nonneg (zero_lt_one.trans_le hK).le (hrad_nn y hy)]
  obtain ⟨K_sf, hK_sf_pos, hK_sf⟩ := hK_sf_ex
  set K_es : ℝ := (Kf : ℝ) + (1 / 2 : ℝ) * (d : ℝ) * (r : ℝ) * (Kg : ℝ) ^ 2 + 1
  set K : ℝ := max K_sf K_es
  have hK_pos : 0 < K := hK_sf_pos.trans_le (le_max_left _ _)
  set u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (-K) • x
  have hu_lip : LipschitzOnWith (Real.toNNReal K) u (safeRegion h) :=
    LipschitzOnWith.of_dist_le' (K := K) fun x _ y _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos hK_pos]
  refine ⟨K, hK_pos, ?_, ?_⟩
  · rw [mem_expStableControllers_iff, isExpStableController_iff]
    refine ⟨⟨Real.toNNReal K, hu_lip⟩, fun x hx ↦ ?_⟩
    have hgradV : ∇ V x = x := by simpa [V] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
    have hf_norm : ‖f x‖ ≤ (Kf : ℝ) * ‖x‖ := by
      simpa [hEq.drift_eq_zero] using (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx 0 h0_mem
    have hg_entry : ∀ (m : Fin d) (k : Fin r), (g x m k) ^ 2 ≤ (Kg : ℝ) ^ 2 * ‖x‖ ^ 2 := by
      intro m k
      have hd := (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx 0 h0_mem
      rw [hEq.diff_eq_zero, dist_zero_right, dist_zero_right] at hd
      have hmk : ‖g x m k‖ ≤ ‖g x‖ := (norm_le_pi_norm (g x m) k).trans (norm_le_pi_norm (g x) m)
      have habs : |g x m k| ≤ (Kg : ℝ) * ‖x‖ := by simpa [Real.norm_eq_abs] using hmk.trans hd
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have htr_le : Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) ≤
        (d : ℝ) * (r : ℝ) * (Kg : ℝ) ^ 2 * ‖x‖ ^ 2 := by
      rw [hessianMatrix_half_norm_sq x, Matrix.mul_one, show Matrix.trace ((g x)ᵀ * g x) =
        ∑ k : Fin r, ∑ m : Fin d, (g x m k) ^ 2 by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]]
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin r) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (m : Fin d) _ ↦ hg_entry m k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith [show (r : ℝ) * ((d : ℝ) * ((Kg : ℝ) ^ 2 * ‖x‖ ^ 2)) =
        (d : ℝ) * (r : ℝ) * (Kg : ℝ) ^ 2 * ‖x‖ ^ 2 by ring]
    have hdr_le : ⟪x, f x + (-K) • x⟫ ≤ ((Kf : ℝ) - K) * ‖x‖ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [(real_inner_le_norm x (f x)).trans
        (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg x)),
        show ‖x‖ * ((Kf : ℝ) * ‖x‖) = (Kf : ℝ) * ‖x‖ ^ 2 by ring]
    have hK_ge : K_es ≤ K := le_max_right _ _
    rw [derivativeOperator_apply, hgradV, controlledDrift_apply]; dsimp only [u, V]
    linarith [mul_le_mul_of_nonneg_right (by dsimp only [K_es] at hK_ge; linarith :
      (Kf : ℝ) + (1 / 2 : ℝ) * (d : ℝ) * (r : ℝ) * (Kg : ℝ) ^ 2 - K ≤ -1) (sq_nonneg ‖x‖)]
  · rw [mem_safeControllerSet_iff, isSafeController_iff]
    refine ⟨⟨Real.toNNReal K, hu_lip⟩, fun x hx ↦ ?_⟩
    have hu_decomp : u = fun z ↦ (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z +
        (-K) • z := by ext z i; simp [u]
    have hLu : derivativeOperator f g u h x =
        derivativeOperator f g 0 h x + K * (-⟪∇ h₁ (P x), P x⟫) := by
      rw [hu_decomp, derivativeOperator_add_right, inner_grad_comp_coordProj hjd hh₁ x ((-K) • x),
        map_smul, real_inner_smul_right]; ring
    linarith [hK_sf K (le_max_left _ _) (P x) ((mem_safeRegion_iff h₁ (P x)).mpr
      ((mem_safeRegion_iff h x).mp hx)), hψ_le x hx]

/-- **Compact inward-gradient ZBF existence**: for any bounded `safeRegion h` with `C²` barrier
`h`, `0 < h 0`, strict inward radial gradient `x ≠ 0 → ⟪∇ h x, x⟫ < 0` on `safeRegion h`,
`IsEquilibrium f g 0`, Lipschitz `f, g` on `safeRegion h`, and `ODE.IsClassK α`, the quadratic
potential `V(x) = (1/2) ‖x‖²` and linear feedback `u(x) = (-K) • x` belong to
`expStableControllers ∩ safeControllerSet`. -/
theorem existence_safe_expStable_of_inward_zbf {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {Kf Kg : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hh : ContDiff ℝ 2 h) (hh0 : 0 < h 0)
    (hEq : IsEquilibrium f g 0) (hf : LipschitzOnWith Kf f (safeRegion h))
    (hg : LipschitzOnWith Kg g (safeRegion h)) (hα : ODE.IsClassK α)
    (hinward : ∀ x ∈ safeRegion h, x ≠ 0 → ⟪∇ h x, x⟫ < 0) :
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ContDiff ℝ 2 V ∧ V 0 = 0 ∧ (∀ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ V x) ∧
      ∃ c : ℝ, c < 0 ∧ ∃ K : ℝ, 0 < K ∧ (fun x : EuclideanSpace ℝ (Fin d) ↦ (-K) • x) 0 = 0 ∧
        (fun x ↦ (-K) • x) ∈ expStableControllers f g V c (safeRegion h) ∩
          safeControllerSet f g h α (safeRegion h) := by
  intro V
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ safeRegion h :=
    (mem_safeRegion_iff h 0).mpr hh0.le
  have hh_id : (fun x ↦ h (coordProj (le_refl d) x)) = h := by ext x; simp
  set L : ℝ := max (Kf : ℝ) (Kg : ℝ)
  have hblock : ∀ x ∈ safeRegion (fun z ↦ h (coordProj (le_refl d) z)),
      ‖coordProj (le_refl d) (f x)‖ ≤ L * ‖coordProj (le_refl d) x‖ ∧
        ∀ (i : Fin d) (k : Fin r),
          |g x (Fin.castLE (le_refl d) i) k| ≤ L * ‖coordProj (le_refl d) x‖ := by
    intro x hx; rw [hh_id] at hx; simp only [coordProj_self, Fin.castLE_refl]
    refine ⟨?_, fun i k ↦ ?_⟩
    · have h1 : ‖f x‖ ≤ (Kf : ℝ) * ‖x‖ := by
        simpa [hEq.drift_eq_zero] using (lipschitzOnWith_iff_dist_le_mul.mp hf) x hx 0 h0_mem
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
    · have hd := (lipschitzOnWith_iff_dist_le_mul.mp hg) x hx 0 h0_mem
      rw [hEq.diff_eq_zero, dist_zero_right, dist_zero_right] at hd
      have hmk : ‖g x i k‖ ≤ ‖g x‖ := (norm_le_pi_norm (g x i) k).trans (norm_le_pi_norm (g x) i)
      have h1 : |g x i k| ≤ (Kg : ℝ) * ‖x‖ := by simpa [Real.norm_eq_abs] using hmk.trans hd
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  obtain ⟨K, hK_pos, hmem⟩ := exists_linear_feedback_cylinder (le_refl d) hC_bdd hh hh0 hinward
    hα hEq (hh_id.symm ▸ hf) (hh_id.symm ▸ hg) (le_max_of_le_left Kf.coe_nonneg) hblock
  rw [hh_id] at hmem
  exact ⟨(contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top, by simp [V], fun _ ↦ le_rfl,
    -2, by norm_num, K, hK_pos, smul_zero _, hmem⟩

/-- **Unbounded-cylinder relaxation**: when `j < d` and `h(x) := h₁(coordProj hjd.le x)` depends
only on the first `j` coordinates with bounded `safeRegion h₁` in `ℝ^j`, `safeRegion h` is
unbounded in `ℝ^d` yet admits linear feedback `x ↦ (-K) • x` in
`expStableControllers ∩ safeControllerSet` under `j`-block linear growth in `‖coordProj x‖`. -/
theorem existence_safe_expStable_unbounded_cylinder {j d r : ℕ} (hjd : j < d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {h₁ : EuclideanSpace ℝ (Fin j) → ℝ} {α : ℝ → ℝ} {Kf Kg : NNReal} {L : ℝ}
    (hC₁_bdd : Bornology.IsBounded (safeRegion h₁)) (hh₁ : ContDiff ℝ 2 h₁) (hh₁0 : 0 < h₁ 0)
    (hinward : ∀ y ∈ safeRegion h₁, y ≠ 0 → ⟪∇ h₁ y, y⟫ < 0)
    (hα : ODE.IsClassK α) (hEq : IsEquilibrium f g 0)
    (hf : LipschitzOnWith Kf f (safeRegion (fun x ↦ h₁ (coordProj hjd.le x))))
    (hg : LipschitzOnWith Kg g (safeRegion (fun x ↦ h₁ (coordProj hjd.le x)))) (hL_nn : 0 ≤ L)
    (hblock : ∀ x ∈ safeRegion (fun z ↦ h₁ (coordProj hjd.le z)),
      ‖coordProj hjd.le (f x)‖ ≤ L * ‖coordProj hjd.le x‖ ∧
        ∀ (i : Fin j) (k : Fin r), |g x (Fin.castLE hjd.le i) k| ≤ L * ‖coordProj hjd.le x‖) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h₁ (coordProj hjd.le x)
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ¬ Bornology.IsBounded (safeRegion h) ∧
      ∃ c : ℝ, c < 0 ∧ ∃ K : ℝ, 0 < K ∧
        (fun x ↦ (-K) • x) ∈ expStableControllers f g V c (safeRegion h) ∩
          safeControllerSet f g h α (safeRegion h) := by
  intro h V
  have hunbdd : ¬ Bornology.IsBounded (safeRegion h) := by
    intro hbd; obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set xR : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨j, hjd⟩ (max 0 R + 1)
    have hP0 : coordProj hjd.le xR = 0 := by
      ext i; rw [coordProj_apply]
      have hne : Fin.castLE hjd.le i ≠ ⟨j, hjd⟩ := fun heq ↦ by
        have hv := congr_arg Fin.val heq; simp at hv; omega
      simp [xR, hne]
    have hball := Metric.mem_closedBall.mp
      (hR ((mem_safeRegion_iff h xR).mpr (by dsimp only [h]; rw [hP0]; exact hh₁0.le)))
    rw [dist_zero_right, norm_single_eq, abs_of_nonneg (by positivity)] at hball
    linarith [le_max_right 0 R]
  obtain ⟨K, hK_pos, hmem⟩ :=
    exists_linear_feedback_cylinder hjd.le hC₁_bdd hh₁ hh₁0 hinward hα hEq hf hg hL_nn hblock
  exact ⟨hunbdd, -2, by norm_num, K, hK_pos, hmem⟩

end InwardZBFAndCylinder

/-! ### 3. Composed FESSNC projection operator guarantees and non-vacuity -/

section ComposedFESSNC

/-- **Pointwise simultaneous stability and safety of `fessncController`**: under gradient
anti-alignment `⟪∇ h x, ∇ V x⟫ ≤ 0`, `fessncController = π̂_es ∘ π̂_sf` satisfies BOTH
`ℒ V(x) ≤ c V(x)` and `-ℒ h(x) - α(h(x)) ≤ 0` at `x` without degrading the safety margin. -/
theorem fessncController_pointwise_safe_and_stable {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hsf : ∇ h x ≠ 0 ∨ -derivativeOperator f g u h x - α (h x) ≤ 0)
    (hes : ∇ V x ≠ 0 ∨ derivativeOperator f g (approxSafetyProj f g h α u) V x ≤ c * V x)
    (halign : ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    derivativeOperator f g (fessncController f g V c h α u) V x ≤ c * V x ∧
      -derivativeOperator f g (fessncController f g V c h α u) h x - α (h x) ≤ 0 := by
  set usf := approxSafetyProj f g h α u
  have hstab : derivativeOperator f g (fessncController f g V c h α u) V x ≤ c * V x := by
    rw [fessncController_def]; exact derivativeOperator_approxExpStableProj_le f g hes
  have hsafe_usf : -derivativeOperator f g usf h x - α (h x) ≤ 0 :=
    derivativeOperator_approxSafetyProj_ge f g hsf
  have hfess_eq : fessncController f g V c h α u = fun y ↦ usf y -
      (max 0 (derivativeOperator f g usf V y - c * V y) / ‖∇ V y‖ ^ 2) • ∇ V y := by
    ext y i; rw [fessncController_apply, approxExpStableProj_apply]
  have hLh_eq : derivativeOperator f g (fessncController f g V c h α u) h x =
      derivativeOperator f g usf h x -
        (max 0 (derivativeOperator f g usf V x - c * V x) / ‖∇ V x‖ ^ 2) * ⟪∇ h x, ∇ V x⟫ := by
    rw [hfess_eq, derivativeOperator_sub_right, real_inner_smul_right]
  have hprod_np :
      (max 0 (derivativeOperator f g usf V x - c * V x) / ‖∇ V x‖ ^ 2) * ⟪∇ h x, ∇ V x⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_max_left 0 _) (sq_nonneg _)) halign
  exact ⟨hstab, by linarith⟩

/-- Equilibrium preservation `fessncController f g V c h α u 0 = 0` at `0`. -/
theorem fessncController_zero_eq_zero {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0) :
    fessncController f g V c h α u 0 = 0 := by
  rw [fessncController_apply]
  exact approxExpStableProj_zero_eq_zero f g hEq (approxSafetyProj_zero_eq_zero f g hEq hu0 hh0)
    hV0

/-- **Compact-domain intersection membership of `fessncController`**: on bounded `safeRegion h`
with `C³` potential `V` and barrier `h`, Lipschitz `f, g, u, α`, active-locus nonvanishing `∇ h`,
local-stability-or-nonvanishing `∇ V` for `approxSafetyProj`, and gradient anti-alignment
`⟪∇ h x, ∇ V x⟫ ≤ 0`, `fessncController` belongs to `expStableControllers ∩ safeControllerSet` and
preserves equilibrium `0`. -/
theorem fessncController_mem_intersection {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ} {Kf Kg Ku Kα : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hV : ContDiff ℝ 3 V) (hh : ContDiff ℝ 3 h)
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0)
    (hf : LipschitzOnWith Kf f (safeRegion h)) (hg : LipschitzOnWith Kg g (safeRegion h))
    (hu : LipschitzOnWith Ku u (safeRegion h)) (hα : LipschitzOnWith Kα α (h '' safeRegion h))
    (hgrad_h : ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0)
    (hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ c * V y) ∨ ∇ V x ≠ 0)
    (halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    fessncController f g V c h α u ∈ expStableControllers f g V c (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h) ∧
      fessncController f g V c h α u 0 = 0 := by
  have hC_cpt : IsCompact (safeRegion h) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_safeRegion hh.continuous) hC_bdd
  have husf_mem : approxSafetyProj f g h α u ∈ safeControllerSet f g h α (safeRegion h) :=
    approxSafetyProj_mem_safeControllerSet hC_cpt hh hf hg hu hα hgrad_h
  obtain ⟨⟨Kusf, hKusf⟩, _⟩ := (isSafeController_iff f g h α (safeRegion h) _).mp
    ((mem_safeControllerSet_iff f g h α (safeRegion h) _).mp husf_mem)
  have hfess_es : fessncController f g V c h α u ∈ expStableControllers f g V c (safeRegion h) := by
    rw [fessncController_def]
    exact approxExpStableProj_mem_expStableControllers hC_cpt hV hf hg hKusf hreg_V
  obtain ⟨⟨Kfess, hKfess⟩, _⟩ := (isExpStableController_iff f g V c (safeRegion h) _).mp
    ((mem_expStableControllers_iff f g V c (safeRegion h) _).mp hfess_es)
  have hfess_sf : fessncController f g V c h α u ∈ safeControllerSet f g h α (safeRegion h) := by
    rw [mem_safeControllerSet_iff, isSafeController_iff]
    refine ⟨⟨Kfess, hKfess⟩, fun x hx ↦ ?_⟩
    have hsf_x : ∇ h x ≠ 0 ∨ -derivativeOperator f g u h x - α (h x) ≤ 0 :=
      if h0 : 0 ≤ -derivativeOperator f g u h x - α (h x) then Or.inl (hgrad_h x hx h0)
      else Or.inr (le_of_not_ge h0)
    have hes_x : ∇ V x ≠ 0 ∨
        derivativeOperator f g (approxSafetyProj f g h α u) V x ≤ c * V x :=
      (hreg_V x hx).elim (fun hle ↦ Or.inr (hle.self_of_nhdsWithin hx)) Or.inl
    exact (fessncController_pointwise_safe_and_stable f g hsf_x hes_x (halign x hx)).2
  exact ⟨⟨hfess_es, hfess_sf⟩, fessncController_zero_eq_zero f g hEq hu0 hV0 hh0⟩

/-- **Trajectory safety of `fessncController` under quadratic-decay diffusion**: under the
hypotheses of `fessncController_mem_intersection` together with `interior (safeRegion h) ⊆
safeStrictRegion h`, local linear growth of `α`, and quadratic diffusion decay
`∑_k (∑_i ∂_i h(x) g_{ik}(x))² ≤ 2 γ h(x)²` on `safeStrictRegion h`, `fessncController` is an
almost-sure safe control law (`IsSafeControlLaw`). -/
theorem fessncController_isSafeControlLaw_of_quadratic_diffusion_bound {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c γ : ℝ} {α : ℝ → ℝ} {Kf Kg Ku Kα : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hV : ContDiff ℝ 3 V) (hh : ContDiff ℝ 3 h)
    (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0)
    (hf : LipschitzOnWith Kf f (safeRegion h)) (hg : LipschitzOnWith Kg g (safeRegion h))
    (hu : LipschitzOnWith Ku u (safeRegion h)) (hα : LipschitzOnWith Kα α (h '' safeRegion h))
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hγ : 0 ≤ γ)
    (hdiff : ∀ x ∈ safeStrictRegion h,
      ∑ k : Fin r, (∑ i : Fin d, ∇ h x i * g x i k) ^ 2 ≤ 2 * γ * h x ^ 2)
    (hgrad_h : ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0)
    (hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ c * V y) ∨ ∇ V x ≠ 0)
    (halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    IsSafeControlLaw f g h (fessncController f g V c h α u) := by
  have hmem := fessncController_mem_intersection hC_bdd hV hh hEq hu0 hV0 hh0 hf hg hu hα
    hgrad_h hreg_V halign
  have hsf := (isSafeController_iff f g h α (safeRegion h) _).mp
    ((mem_safeControllerSet_iff f g h α (safeRegion h) _).mp hmem.1.2)
  refine stochastic_zbf_safety_of_quadratic_diffusion_bound (hh.of_le (by norm_num)) hreg hγ
    hα_lin hdiff fun x hx ↦ ?_
  linarith [hsf.2 x (safeStrictRegion_subset_safeRegion h hx)]

/-- **Trajectory safety of `fessncController` under tangent diffusion**: when diffusion columns are
orthogonal to `∇ h(x)` on `safeStrictRegion h`, `fessncController` is an almost-sure safe control
law (`IsSafeControlLaw`). -/
theorem fessncController_isSafeControlLaw_of_tangent_diffusion {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ} {Kf Kg Ku Kα : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hV : ContDiff ℝ 3 V) (hh : ContDiff ℝ 3 h)
    (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0)
    (hf : LipschitzOnWith Kf f (safeRegion h)) (hg : LipschitzOnWith Kg g (safeRegion h))
    (hu : LipschitzOnWith Ku u (safeRegion h)) (hα : LipschitzOnWith Kα α (h '' safeRegion h))
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (htan : ∀ x ∈ safeStrictRegion h, ∀ k : Fin r, ∑ i : Fin d, ∇ h x i * g x i k = 0)
    (hgrad_h : ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0)
    (hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ c * V y) ∨ ∇ V x ≠ 0)
    (halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    IsSafeControlLaw f g h (fessncController f g V c h α u) :=
  fessncController_isSafeControlLaw_of_quadratic_diffusion_bound hC_bdd hV hh hreg hEq hu0 hV0 hh0
    hf hg hu hα hα_lin le_rfl
    (fun x hx ↦ by simp [htan x hx]) hgrad_h hreg_V halign

/-- **End-to-end safety and exponential stability of `fessncController` under tangent diffusion**:
every controlled SDE trajectory under `fessncController` started in `interior (safeRegion h)` stays
in `safeRegion h` almost surely and enjoys the Mao exponential stability envelope
`‖X_t‖ ≤ M e^{(c/p)t}` and `erealLog` Lyapunov exponent bound `≤ c / p` (plus `X_t → 0` a.s. when
`c < 0`). -/
theorem fessncController_safe_and_expStable_of_tangent_diffusion {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {p ε c : ℝ} {Kf Kg Ku Kα : NNReal}
    (hC_bdd : Bornology.IsBounded (safeRegion h)) (hV : ContDiff ℝ 3 V) (hp : 0 < p) (hε : 0 < ε)
    (hV_lower : ∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ V x)
    (hh : ContDiff ℝ 3 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0)
    (hf : LipschitzOnWith Kf f (safeRegion h)) (hg : LipschitzOnWith Kg g (safeRegion h))
    (hu : LipschitzOnWith Ku u (safeRegion h)) (hα : LipschitzOnWith Kα α (h '' safeRegion h))
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (htan : ∀ x ∈ safeStrictRegion h, ∀ k : Fin r, ∑ i : Fin d, ∇ h x i * g x i k = 0)
    (hgrad_h : ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) → ∇ h x ≠ 0)
    (hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ c * V y) ∨ ∇ V x ≠ 0)
    (halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior (safeRegion h))
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f (fessncController f g V c h α u) g (fun _ ↦ x₀) X) :
    IsSafeTrajectory h X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
        ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
        (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
        ((c / p : ℝ) : EReal)) ∧
      (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
        Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  have hmem := fessncController_mem_intersection hC_bdd hV hh hEq hu0 hV0 hh0 hf hg hu hα
    hgrad_h hreg_V halign
  have hlaw : IsSafeControlLaw f g h (fessncController f g V c h α u) :=
    fessncController_isSafeControlLaw_of_tangent_diffusion hC_bdd hV hh hreg hEq hu0 hV0 hh0
      hf hg hu hα hα_lin htan hgrad_h hreg_V halign
  have hsafe : IsSafeTrajectory h X := (isSafeControlLaw_iff _ _ _ _).mp hlaw x₀ hx₀ X hX
  have hes := (isExpStableController_iff f g V c (safeRegion h) _).mp
    ((mem_expStableControllers_iff f g V c (safeRegion h) _).mp hmem.1.1)
  have hstab := mao_stochastic_lyapunov_stability hX (hV.of_le (by norm_num)) hp hε hV_lower
    hes.2 ((isSafeTrajectory_iff h X).mp hsafe)
  exact ⟨hsafe, hstab.1, hstab.2.1, hstab.2.2⟩

/-- **Concrete non-vacuity certification for `fessncController_mem_intersection`**: on the unit
closed ball `safeRegion (1 - ‖x‖²) ⊆ ℝ^d` (`0 < d`) with nonlinear boundary-unstable drift
`f(x) = (2 ‖x‖² - 1) • x`, `g = 0`, `V(x) = (1/2) ‖x‖²`, `c = -1`, and `α = id`, the nominal
controller `u = 0` fails BOTH exponential stability and safety, yet `fessncController` belongs to
`expStableControllers ∩ safeControllerSet` and vanishes at `0`. -/
theorem fessncController_ball_quadratic_nonvacuous {d r : ℕ} (hd : 0 < d) :
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (2 * ‖x‖ ^ 2 - 1) • x
    let g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ := 0
    let u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := 0
    let α : ℝ → ℝ := fun s ↦ s
    safeRegion h = Metric.closedBall 0 1 ∧
      u ∉ expStableControllers f g V (-1) (safeRegion h) ∧
      u ∉ safeControllerSet f g h α (safeRegion h) ∧
      fessncController f g V (-1) h α u ∈ expStableControllers f g V (-1) (safeRegion h) ∩
        safeControllerSet f g h α (safeRegion h) ∧
      fessncController f g V (-1) h α u 0 = 0 := by
  intro h V f g u α
  have hgradV : ∀ x, ∇ V x = x := fun x ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hgradh : ∀ x, ∇ h x = (-2 : ℝ) • x := fun x ↦ by
    rw [show h = fun y : EuclideanSpace ℝ (Fin d) ↦ (-2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 by
      ext y; dsimp only [h]; ring]
    exact TauCeti.gradient_mul_norm_sq_add (-2 : ℝ) 1 x
  have hball : safeRegion h = Metric.closedBall 0 1 := by
    ext x; rw [mem_safeRegion_iff, Metric.mem_closedBall, dist_zero_right]; dsimp only [h]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [norm_single_eq]; norm_num
  have he0_mem : e0 ∈ safeRegion h := by
    rw [hball, Metric.mem_closedBall, dist_zero_right, he0_norm]
  have hu_not_es : u ∉ expStableControllers f g V (-1) (safeRegion h) := by
    rw [mem_expStableControllers_iff, isExpStableController_iff]; rintro ⟨_, hineq⟩
    have hb := hineq e0 he0_mem
    rw [derivativeOperator_apply, hgradV, controlledDrift_apply] at hb
    dsimp only [f, g, u, V] at hb; rw [he0_norm] at hb
    simp only [one_pow, mul_one, Pi.zero_apply, add_zero, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero] at hb
    norm_num [real_inner_self_eq_norm_sq, he0_norm] at hb
  have hu_not_sf : u ∉ safeControllerSet f g h α (safeRegion h) := by
    rw [mem_safeControllerSet_iff, isSafeController_iff]; rintro ⟨_, hineq⟩
    have hb := hineq e0 he0_mem
    rw [derivativeOperator_apply, hgradh, controlledDrift_apply] at hb
    dsimp only [f, g, u, h, α] at hb; rw [he0_norm] at hb
    simp only [one_pow, mul_one, Pi.zero_apply, add_zero, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, sub_self] at hb
    norm_num [real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm] at hb
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).smul contDiff_id
  obtain ⟨Kf, hKf⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hball ▸ isCompact_closedBall 0 1)
    (hf_cd.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn
  have hEq : IsEquilibrium f g 0 := (isEquilibrium_iff f g 0).mpr ⟨by simp [f], rfl⟩
  have hgrad_h_act : ∀ x ∈ safeRegion h, 0 ≤ -derivativeOperator f g u h x - α (h x) →
      ∇ h x ≠ 0 := fun x _ hact ↦ by
    by_cases hx0 : x = 0
    · subst hx0
      linarith [safetyResidual_neg_at_equilibrium f g (h := h) (α := α) (u := u) hEq rfl
        (by simp [h]) ODE.isClassK_id]
    · rw [hgradh]; exact smul_ne_zero (by norm_num) hx0
  have hreg_V : ∀ x ∈ safeRegion h,
      (∀ᶠ y in 𝓝[safeRegion h] x,
        derivativeOperator f g (approxSafetyProj f g h α u) V y ≤ (-1) * V y) ∨ ∇ V x ≠ 0 := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; left
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
        with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy2 : ‖y‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg y]
      have hy4 : ‖y‖ ^ 4 ≤ 1 / 16 := by
        calc ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
          _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hy2 2
          _ = 1 / 16 := by norm_num
      have hres_np : -derivativeOperator f g u h y - α (h y) ≤ 0 := by
        rw [derivativeOperator_apply, hgradh, controlledDrift_apply]; dsimp only [f, g, u, h, α]
        simp only [Pi.zero_apply, add_zero, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero,
          mul_zero]
        nlinarith [sq_nonneg ‖y‖]
      have husf_zero : approxSafetyProj f g h α u y = 0 := by
        rw [approxSafetyProj_apply, max_eq_left hres_np, zero_div, zero_smul, add_zero]; rfl
      rw [derivativeOperator_apply, hgradV, controlledDrift_apply, husf_zero, add_zero]
      dsimp only [f, g, V]
      simp only [Pi.zero_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero]
      nlinarith [sq_nonneg ‖y‖]
    · right; rw [hgradV]; exact hx0
  have halign : ∀ x ∈ safeRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0 := fun x _ ↦ by
    rw [hgradh, hgradV, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  have hV3 : ContDiff ℝ 3 V :=
    (contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))).of_le le_top
  have hh3 : ContDiff ℝ 3 h :=
    (contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))).of_le le_top
  have hmain := fessncController_mem_intersection (Kg := 0) (Ku := 0)
    (hball ▸ Metric.isBounded_closedBall) hV3 hh3 hEq rfl (by simp [V]) (Or.inl (by simp [h]))
    hKf (by simp [g]) (by simp [u]) (LipschitzWith.id.lipschitzOnWith) hgrad_h_act hreg_V halign
  exact ⟨hball, hu_not_es, hu_not_sf, hmain.1, hmain.2⟩

/-- **Pointwise simultaneous stability and Itô-corrected safety of `itoFessncController`**: under
gradient anti-alignment `⟪∇ h x, ∇ V x⟫ ≤ 0`, `itoFessncController = π̂_es ∘ π̂_sf^Itô` satisfies
BOTH `ℒ V(x) ≤ c V(x)` and `itoSafetyResidual f g h α ... x ≤ 0` at `x`. -/
theorem itoFessncController_pointwise_safe_and_stable {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hsf : ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0)
    (hes : ∇ V x ≠ 0 ∨ derivativeOperator f g (itoApproxSafetyProj f g h α u) V x ≤ c * V x)
    (halign : ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    derivativeOperator f g (itoFessncController f g V c h α u) V x ≤ c * V x ∧
      itoSafetyResidual f g h α (itoFessncController f g V c h α u) x ≤ 0 := by
  set usf := itoApproxSafetyProj f g h α u
  have hstab : derivativeOperator f g (itoFessncController f g V c h α u) V x ≤ c * V x := by
    rw [itoFessncController_def]; exact derivativeOperator_approxExpStableProj_le f g hes
  have hsafe_usf : itoSafetyResidual f g h α usf x ≤ 0 :=
    itoSafetyResidual_itoApproxSafetyProj_le f g hsf
  have hfess_eq : itoFessncController f g V c h α u = fun y ↦ usf y -
      (max 0 (derivativeOperator f g usf V y - c * V y) / ‖∇ V y‖ ^ 2) • ∇ V y := by
    ext y i; rw [itoFessncController_apply, approxExpStableProj_apply]
  have hLh_eq : derivativeOperator f g (itoFessncController f g V c h α u) h x =
      derivativeOperator f g usf h x -
        (max 0 (derivativeOperator f g usf V x - c * V x) / ‖∇ V x‖ ^ 2) * ⟪∇ h x, ∇ V x⟫ := by
    rw [hfess_eq, derivativeOperator_sub_right, real_inner_smul_right]
  have hprod_np :
      (max 0 (derivativeOperator f g usf V x - c * V x) / ‖∇ V x‖ ^ 2) * ⟪∇ h x, ∇ V x⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_max_left 0 _) (sq_nonneg _)) halign
  rw [itoSafetyResidual_apply] at hsafe_usf ⊢
  exact ⟨hstab, by linarith⟩

/-- Equilibrium preservation `itoFessncController f g V c h α u 0 = 0` at `0`. -/
theorem itoFessncController_zero_eq_zero {d r : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hEq : IsEquilibrium f g 0) (hu0 : u 0 = 0) (hV0 : V 0 = 0)
    (hh0 : 0 ≤ α (h 0) ∨ ∇ h 0 = 0) :
    itoFessncController f g V c h α u 0 = 0 := by
  rw [itoFessncController_apply]
  exact approxExpStableProj_zero_eq_zero f g hEq (itoApproxSafetyProj_zero_eq_zero f g hEq hu0 hh0)
    hV0

/-- **Trajectory safety of `itoFessncController` for general (non-tangent) diffusion**: when
`h ∈ C²` has `interior (safeRegion h) ⊆ safeStrictRegion h`, `α` has local linear growth near `0`,
and on `safeStrictRegion h` the active-locus and gradient anti-alignment conditions hold,
`itoFessncController` is an almost-sure safe control law (`IsSafeControlLaw f g h`). -/
theorem itoFessncController_isSafeControlLaw {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {α : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hsf : ∀ x ∈ safeStrictRegion h, ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0)
    (hes : ∀ x ∈ safeStrictRegion h,
      ∇ V x ≠ 0 ∨ derivativeOperator f g (itoApproxSafetyProj f g h α u) V x ≤ c * V x)
    (halign : ∀ x ∈ safeStrictRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0) :
    IsSafeControlLaw f g h (itoFessncController f g V c h α u) := by
  refine stochastic_zbf_safety_ito_corrected hh hreg hα_lin fun x hx ↦ ?_
  have hres := (itoFessncController_pointwise_safe_and_stable f g (hsf x hx) (hes x hx)
    (halign x hx)).2
  rw [itoSafetyResidual_apply] at hres
  linarith

/-- **End-to-end safety and exponential stability of `itoFessncController` for general
(non-tangent) diffusion**: every controlled SDE trajectory under `itoFessncController` started in
`interior (safeRegion h)` stays in `safeRegion h` almost surely and enjoys the Mao exponential
stability envelope `‖X_t‖ ≤ M e^{(c/p)t}` and `erealLog` Lyapunov exponent bound `≤ c / p`
(plus `X_t → 0` a.s. when `c < 0`). -/
theorem itoFessncController_safe_and_expStable {d r : ℕ}
    {f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {V h : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ → ℝ} {p ε c : ℝ}
    (hV : ContDiff ℝ 2 V) (hp : 0 < p) (hε : 0 < ε)
    (hV_lower : ∀ x ∈ safeRegion h, ε * ‖x‖ ^ p ≤ V x)
    (hh : ContDiff ℝ 2 h) (hreg : interior (safeRegion h) ⊆ safeStrictRegion h)
    (hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s)
    (hsf : ∀ x ∈ safeStrictRegion h, ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0)
    (hes : ∀ x ∈ safeRegion h,
      ∇ V x ≠ 0 ∨ derivativeOperator f g (itoApproxSafetyProj f g h α u) V x ≤ c * V x)
    (halign : ∀ x ∈ safeStrictRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ interior (safeRegion h))
    {X : ℝ≥0 → MultiWienerSpace (Fin r) → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledSDESolution f (itoFessncController f g V c h α u) g (fun _ ↦ x₀) X) :
    IsSafeTrajectory h X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), ∃ M > (0 : ℝ),
        ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((c / p) * (t : ℝ))) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin r)), Filter.limsup
        (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
        ((c / p : ℝ) : EReal)) ∧
      (c < 0 → ∀ᵐ ω ∂(multiWienerMeasure (Fin r)),
        Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  have hlaw : IsSafeControlLaw f g h (itoFessncController f g V c h α u) :=
    itoFessncController_isSafeControlLaw hh hreg hα_lin hsf
      (fun x hx ↦ hes x (safeStrictRegion_subset_safeRegion h hx)) halign
  have hsafe : IsSafeTrajectory h X := (isSafeControlLaw_iff _ _ _ _).mp hlaw x₀ hx₀ X hX
  have hLV : ∀ x ∈ safeRegion h,
      derivativeOperator f g (itoFessncController f g V c h α u) V x ≤ c * V x := fun x hx ↦ by
    rw [itoFessncController_def]
    exact derivativeOperator_approxExpStableProj_le f g (hes x hx)
  have hstab := mao_stochastic_lyapunov_stability hX hV hp hε hV_lower hLV
    ((isSafeTrajectory_iff h X).mp hsafe)
  exact ⟨hsafe, hstab.1, hstab.2.1, hstab.2.2⟩

/-- **Non-tangent diffusion contrast and non-vacuity witness for `itoApproxSafetyProj` and
`itoFessncController`**: on the 1D system of `counterexample_thm3_unadjusted_zbf` (`f(x) = (5/2)x`,
non-tangent diffusion `g(x) = [x]`, `h(x) = 1 - ‖x‖²`, `α = id`, `u(x) = -3x`), the unadjusted
`approxSafetyProj` equals `u` everywhere on `safeRegion h` (which fails `IsSafeControlLaw`) and
violates the Itô-corrected barrier inequality at `x = (3/4) e₀ ∈ safeStrictRegion h`, whereas
`itoApproxSafetyProj` and `itoFessncController` (with `V(x) = (1/2)‖x‖²`, `c = -1`) preserve `0`,
satisfy `IsSafeControlLaw`, and confer end-to-end joint safety and exponential stability. -/
theorem itoFessncController_non_tangent_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (5 / 2 : ℝ) • x
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ x 0
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let α : ℝ → ℝ := id
    let u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (-3 : ℝ) • x
    (∀ x ∈ safeRegion h, approxSafetyProj f g h α u x = u x) ∧
      ¬ IsSafeControlLaw f g h u ∧
      (∃ x ∈ safeStrictRegion h,
        derivativeOperator f g (approxSafetyProj f g h α u) h x -
          (1 / (2 * h x)) * ∑ k : Fin 1, (∑ i : Fin 1, ∇ h x i * g x i k) ^ 2 < -α (h x)) ∧
      IsSafeControlLaw f g h (itoApproxSafetyProj f g h α u) ∧
      itoFessncController f g V (-1) h α u 0 = 0 ∧
      IsSafeControlLaw f g h (itoFessncController f g V (-1) h α u) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (X : ℝ≥0 → MultiWienerSpace (Fin 1) → _),
        x₀ ∈ interior (safeRegion h) →
        IsControlledSDESolution f (itoFessncController f g V (-1) h α u) g (fun _ ↦ x₀) X →
        IsSafeTrajectory h X ∧
          (∀ᵐ ω ∂(multiWienerMeasure (Fin 1)), ∃ M > (0 : ℝ),
            ∀ t : ℝ≥0, ‖X t ω‖ ≤ M * Real.exp ((-1 / 2 : ℝ) * (t : ℝ))) ∧
          (∀ᵐ ω ∂(multiWienerMeasure (Fin 1)), Filter.limsup
            (fun t : ℝ≥0 ↦ (((t : ℝ)⁻¹ : ℝ) : EReal) * erealLog ‖X t ω‖) atTop ≤
            ((-1 / 2 : ℝ) : EReal)) ∧
          (∀ᵐ ω ∂(multiWienerMeasure (Fin 1)), Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  intro f g h V α u
  have hce := counterexample_thm3_unadjusted_zbf
  rcases hce with ⟨hEq, hsafe_eq, _, hh_cd, _, _, hctrl, _, _, _, hnot_law⟩
  have hgradh : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ h x = (-2 : ℝ) • x := fun x ↦ by
    rw [show h = fun y : EuclideanSpace ℝ (Fin 1) ↦ (-2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 by
      ext y; dsimp only [h]; ring]
    exact TauCeti.gradient_mul_norm_sq_add (-2 : ℝ) 1 x
  have hgradV : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ V x = x := fun x ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have happrox_eq : ∀ x ∈ safeRegion h, approxSafetyProj f g h α u x = u x := fun x hx ↦ by
    have hsf := ((isSafeController_iff f g h α (safeRegion h) u).mp hctrl).2 x hx
    rw [approxSafetyProj_apply, max_eq_left hsf, zero_div, zero_smul, add_zero]
  have hreg : interior (safeRegion h) ⊆ safeStrictRegion h := by
    intro x hx
    rw [hsafe_eq, interior_closedBall (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero,
      Metric.mem_ball, dist_zero_right] at hx
    rw [mem_safeStrictRegion_iff]
    dsimp only [h]
    nlinarith [norm_nonneg x]
  have hα_lin : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) R, α s ≤ K * s :=
    fun _ _ ↦ ⟨1, one_pos, fun s _ ↦ by simp [α]⟩
  have hsf_act : ∀ x ∈ safeStrictRegion h, ∇ h x ≠ 0 ∨ itoSafetyResidual f g h α u x ≤ 0 := by
    intro x _
    by_cases hx0 : x = 0
    · right
      subst hx0
      rw [itoSafetyResidual_apply, derivativeOperator_zero_at_equilibrium h hEq (by simp [u])]
      simp [g, h, α]
    · left; rw [hgradh]; exact smul_ne_zero (by norm_num) hx0
  have hes_act : ∀ x ∈ safeRegion h,
      ∇ V x ≠ 0 ∨ derivativeOperator f g (itoApproxSafetyProj f g h α u) V x ≤ (-1) * V x := by
    intro x _
    by_cases hx0 : x = 0
    · right
      subst hx0
      have h0 : itoApproxSafetyProj f g h α u 0 = 0 :=
        itoApproxSafetyProj_zero_eq_zero f g hEq (by simp [u]) (Or.inl (by simp [h, α]))
      rw [derivativeOperator_zero_at_equilibrium V hEq h0]
      simp [V]
    · left; rw [hgradV]; exact hx0
  have halign : ∀ x ∈ safeStrictRegion h, ⟪∇ h x, ∇ V x⟫ ≤ 0 := fun x _ ↦ by
    rw [hgradh, hgradV, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  have hV_cd : ContDiff ℝ 2 V := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hviol : ∃ x ∈ safeStrictRegion h,
      derivativeOperator f g (approxSafetyProj f g h α u) h x -
        (1 / (2 * h x)) * ∑ k : Fin 1, (∑ i : Fin 1, ∇ h x i * g x i k) ^ 2 < -α (h x) := by
    let x₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (3 / 4 : ℝ)
    have hx₁_norm : ‖x₁‖ ^ 2 = (9 / 16 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₁]; norm_num
    have hx₁_mem : x₁ ∈ safeStrictRegion h := by
      rw [mem_safeStrictRegion_iff]; dsimp only [h]; linarith
    have hx₁_safe : x₁ ∈ safeRegion h := safeStrictRegion_subset_safeRegion h hx₁_mem
    have hL_x₁ : derivativeOperator f g (approxSafetyProj f g h α u) h x₁ = 0 := by
      have hsf := ((isSafeController_iff f g h α (safeRegion h) u).mp hctrl).2 x₁ hx₁_safe
      have happ_x₁ : approxSafetyProj f g h α u x₁ = u x₁ := happrox_eq x₁ hx₁_safe
      have hheq : derivativeOperator f g (approxSafetyProj f g h α u) h x₁ =
          derivativeOperator f g u h x₁ := by
        rw [derivativeOperator_apply, controlledDrift_apply, happ_x₁,
          derivativeOperator_apply, controlledDrift_apply]
      rw [hheq]
      have hu_ge : -α (h x₁) ≤ derivativeOperator f g u h x₁ := by linarith
      have hhess : hessianMatrix h x₁ = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        have hfn : fderiv ℝ h = ⇑((-2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 1))) := by
          ext y z
          have hdiff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) y :=
            (contDiff_norm_sq ℝ (n := (2 : ℕ)) (E := EuclideanSpace ℝ (Fin 1))).differentiable
              (by norm_num) y
          have hdf := (hasFDerivAt_const (1 : ℝ) y).sub hdiff.hasFDerivAt
          change HasFDerivAt h (0 - fderiv ℝ (fun w ↦ ‖w‖ ^ 2) y) y at hdf
          rw [hdf.fderiv, fderiv_norm_sq_apply, zero_sub, neg_apply, smul_apply,
            innerSL_apply_apply, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
        ext i j; fin_cases i; fin_cases j
        rw [hessianMatrix_apply, hfn, ContinuousLinearMap.fderiv, smul_apply, smul_apply,
          innerSL_apply_apply, real_inner_self_eq_norm_sq, PiLp.norm_single]; simp
      rw [derivativeOperator_apply, controlledDrift_apply, hgradh, hhess]
      simp only [f, u, g, PiLp.inner_apply, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add,
        WithLp.ofLp_smul, smul_eq_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace,
        Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      have hx₁_sq : x₁ 0 * x₁ 0 = 9 / 16 := by simp [x₁]; norm_num
      linarith [hx₁_sq]
    refine ⟨x₁, hx₁_mem, ?_⟩
    rw [hL_x₁, hgradh]
    have hx₁_0 : x₁ 0 = 3 / 4 := by simp [x₁]
    have hh_x₁ : h x₁ = 7 / 16 := by dsimp only [h]; linarith
    simp only [g, h, α, id_eq, Fin.sum_univ_one, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
      Matrix.of_apply]
    rw [hx₁_norm, hx₁_0]
    norm_num
  have hh_cd' : ContDiff ℝ 2 h := hh_cd
  refine ⟨happrox_eq, hnot_law, hviol,
    itoApproxSafetyProj_isSafeControlLaw hh_cd' hreg hα_lin hsf_act,
    itoFessncController_zero_eq_zero f g hEq (by simp [u]) (by simp [V])
      (Or.inl (by simp [h, α])),
    itoFessncController_isSafeControlLaw hh_cd' hreg hα_lin hsf_act
      (fun x hx ↦ hes_act x (safeStrictRegion_subset_safeRegion h hx)) halign,
    fun x₀ X hx₀ hX ↦ ?_⟩
  have hmain := itoFessncController_safe_and_expStable hV_cd (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun x _ ↦ by dsimp only [V]; rw [Real.rpow_two]) hh_cd' hreg
    hα_lin hsf_act hes_act halign hx₀ hX
  have hc_neg : (-1 : ℝ) < 0 := by norm_num
  have hnorm : (-1 : ℝ) / (2 : ℝ) = -1 / 2 := by norm_num
  rw [hnorm] at hmain
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2 hc_neg⟩

end ComposedFESSNC

end
end Papers.arxiv_2405_11406
end
