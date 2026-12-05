module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.WeightedEllipticL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^2_0(\mu)$ Variance Duality and Smooth Weighted Korn Inequality

$L^2_0(\mu)$ variance duality from drift-Laplacian density, the pointwise Korn second-derivative
identity, and the smooth weighted Korn inequality on $C_c^\infty(\mathbb{R}^n, \mathbb{R}^n)$,
supporting Proposition 1 Part B of Thomas A. Courtade and Max Fathi, *Stability of the
Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.variance_le_of_forall_integral_mul_weightedEllipticOp_le`:
  $L^2_0(\mu)$ variance duality bound via smooth drift-Laplacian test functions.
- `Papers.arxiv_2405_01441.fderiv_coord_jacobian_eq_symGrad_korn`: pointwise Korn algebraic
  identity expressing second partial derivatives of $w$ via first partial derivatives of
  $\nabla_s w$.
- `Papers.arxiv_2405_01441.exists_weightedKornInequality_witness`,
  `Papers.arxiv_2405_01441.exists_weightedKornInequality`: weighted Korn inequality on smooth
  compactly supported vector fields (`main.tex` lines 98--100).

## Source correspondence

- Section 1 (`main.tex` lines 98--100): weighted Korn inequality.
- Section 1 (`main.tex` lines 109--113, Proposition 1): weighted Korn step toward
  $C_P(\mu) < \infty \Rightarrow C_{PK}(\mu) < \infty$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes` for the
minus-sign typo in `main.tex` line 83.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

local notation "Euc" n:max => EuclideanSpace ℝ (Fin n)

private lemma hasCompactSupport_of_zero_off'' {α β : Type*} [TopologicalSpace α] [T2Space α]
    [Zero β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
    by_contra fun hxK ↦ hx (hf x hxK)

private lemma laplacian_eq_trace_fderiv_gradient'' {n : ℕ}
    (u : Euc n → ℝ) (x : Euc n) :
    Δ u x = LinearMap.trace ℝ (Euc n)
      ((fderiv ℝ (gradient u) x : Euc n →L[ℝ] Euc n).toLinearMap) := by
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma tsupport_gradient_subset'' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) : tsupport (gradient u) ⊆ tsupport u :=
  closure_minimal (fun x hx ↦ tsupport_fderiv_subset ℝ
    (subset_tsupport (fderiv ℝ u) fun h0 ↦ hx (ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, h0, zero_apply, inner_zero_left])))
    (isClosed_tsupport u)

private lemma tsupport_laplacian_subset'' {n : ℕ} (u : Euc n → ℝ) :
    tsupport (fun x ↦ Δ u x) ⊆ tsupport u :=
  (closure_minimal (s := Function.support (fun x ↦ Δ u x)) (t := tsupport (gradient u))
    (fun x hx ↦ tsupport_fderiv_subset ℝ
      (subset_tsupport (fderiv ℝ (gradient u)) fun h0 ↦ hx (by
        dsimp only; rw [laplacian_eq_trace_fderiv_gradient'', h0]; simp)))
    (isClosed_tsupport (gradient u))).trans (tsupport_gradient_subset'' u)

private lemma contDiff_gradient_of_succ'' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) :
    ContDiff ℝ k (gradient u) :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hu.fderiv_right (m := k) (by norm_cast))

private lemma contDiff_laplacian_of_add_two'' {n : ℕ} {k : ℕ}
    {u : Euc n → ℝ} (hu : ContDiff ℝ (k + 2) u) :
    ContDiff ℝ k (fun x ↦ Δ u x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgu : ContDiff ℝ (k + 1) (gradient u) := contDiff_gradient_of_succ'' hu
  have hfgu : ContDiff ℝ k (fderiv ℝ (gradient u)) :=
    hgu.fderiv_right (m := k) (by norm_cast)
  have heq : (fun x : Euc n ↦ Δ u x) =
      fun x ↦ ∑ i : Fin n, ⟪b i, fderiv ℝ (gradient u) x (b i)⟫_ℝ := by
    funext x
    rw [laplacian_eq_trace_fderiv_gradient'',
      LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient u) x).toLinearMap b]
    rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.inner ℝ (hfgu.clm_apply contDiff_const)

private lemma inner_fderiv_gradient_comm'' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (gradient u) x w⟫_ℝ := by
  let toDualInv := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgu : DifferentiableAt ℝ (gradient u) x :=
    (toDualInv.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by decide))).differentiableAt one_ne_zero
  have hfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hlhs : ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
    have h1 : HasFDerivAt (fun y ↦ ⟪w, gradient u y⟫_ℝ)
        ((innerSL ℝ w).comp (fderiv ℝ (gradient u) x)) x :=
      (innerSL ℝ w).hasFDerivAt.comp x hgu.hasFDerivAt
    have h1' : HasFDerivAt (fun y ↦ fderiv ℝ u y w)
        ((innerSL ℝ w).comp (fderiv ℝ (gradient u) x)) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [real_inner_comm, inner_gradient_left])
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfu.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using
      congrArg (fun L ↦ L v) (h1'.unique h2)
  have hrhs : ⟪v, fderiv ℝ (gradient u) x w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x w v := by
    have h1 : HasFDerivAt (fun y ↦ ⟪v, gradient u y⟫_ℝ)
        ((innerSL ℝ v).comp (fderiv ℝ (gradient u) x)) x :=
      (innerSL ℝ v).hasFDerivAt.comp x hgu.hasFDerivAt
    have h1' : HasFDerivAt (fun y ↦ fderiv ℝ u y v)
        ((innerSL ℝ v).comp (fderiv ℝ (gradient u) x)) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [real_inner_comm, inner_gradient_left])
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ u y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfu.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      congrArg (fun L ↦ L w) (h1'.unique h2)
  rw [hlhs, hrhs]
  exact (hu.isSymmSndFDerivAt (by simp)).eq v w

private lemma continuous_weightedEllipticOp {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (η : 𝓓((⊤ : Opens (Euc n)), ℝ)) :
    Continuous (weightedEllipticOp φ (η : Euc n → ℝ)) := by
  change Continuous (fun x ↦ weightedEllipticOp φ (η : Euc n → ℝ) x)
  simp_rw [weightedEllipticOp_apply]
  exact ((contDiff_laplacian_of_add_two'' (k := 0) (η.contDiff.of_le (by simp))).neg.add
    ((contDiff_gradient_of_succ'' (k := 0) (hφ.of_le one_le_two)).inner ℝ
      (contDiff_gradient_of_succ'' (k := 0) (η.contDiff.of_le (by simp))))).continuous

private lemma hasCompactSupport_weightedEllipticOp {n : ℕ}
    (φ : Euc n → ℝ)
    (η : 𝓓((⊤ : Opens (Euc n)), ℝ)) :
    HasCompactSupport (weightedEllipticOp φ (η : Euc n → ℝ)) :=
  hasCompactSupport_of_zero_off'' η.hasCompactSupport.isCompact fun x hx ↦ by
    have h1 : Δ (η : Euc n → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset'' _ h)
    have h2 : gradient (η : Euc n → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_gradient_subset'' _ h)
    rw [weightedEllipticOp_apply, h1, h2, inner_zero_right]
    ring

/-! ### 1. $L^2_0(\mu)$ Variance Duality via Smooth Drift-Laplacians -/

/-- **$L^2_0(\mu)$ variance duality principle**: if $f \in L^2(\mu)$ satisfies
$\int f \cdot L\eta\,d\mu \le M \|L\eta\|_{L^2(\mu)}$ for every smooth compactly supported test
function $\eta \in \mathcal{D}(\top, \mathbb{R})$ with $M \ge 0$, then
$\int (f - \int f\,d\mu)^2\,d\mu \le M^2$. -/
theorem variance_le_of_forall_integral_mul_weightedEllipticOp_le {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    {f : Euc n → ℝ} (hf : MemLp f 2 μ)
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ η : 𝓓((⊤ : Opens (Euc n)), ℝ),
      ∫ x, f x * weightedEllipticOp φ (η : Euc n → ℝ) x ∂μ ≤
        M * Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ)) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ M ^ 2 := by
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
  let m : ℝ := ∫ y, f y ∂μ
  let g : Euc n → ℝ := fun x ↦ f x - m
  have hg_lp : MemLp g 2 μ := hf.sub (memLp_const m)
  let f₀ : Lp ℝ 2 μ := hg_lp.toLp g
  have hf₀_mean : ∫ x, f₀ x ∂μ = 0 := by
    rw [integral_congr_ae hg_lp.coeFn_toLp]
    dsimp [g, m]
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  have hf₀_sq : ‖f₀‖ ^ 2 = ∫ x, (f x - m) ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (hg_lp.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [f₀, g]
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hnorm_le : ‖f₀‖ ^ 2 ≤ M * ‖f₀‖ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let K : ℝ := M + ‖f₀‖ + 1
    have hK_pos : 0 < K := by positivity
    let r : ℝ := δ / K
    have hr_pos : 0 < r := div_pos hδ hK_pos
    obtain ⟨η, hη_lt⟩ := exists_testFunction_weightedEllipticOp_approx_L2 hφ hφ_hess hμ hP f₀
      hf₀_mean (sq_pos_of_pos hr_pos)
    let Lη : Euc n → ℝ := weightedEllipticOp φ (η : Euc n → ℝ)
    have hL_lp : MemLp Lη 2 μ :=
      (continuous_weightedEllipticOp hφ η).memLp_of_hasCompactSupport
        (hasCompactSupport_weightedEllipticOp φ η)
    let L₀ : Lp ℝ 2 μ := hL_lp.toLp Lη
    have hdiff_sq : ‖L₀ - f₀‖ ^ 2 = ∫ x, (Lη x - f₀ x) ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub L₀ f₀, hL_lp.coeFn_toLp] with x hsub hxL
      dsimp only [L₀] at hsub ⊢
      rw [hsub, Pi.sub_apply, hxL, Real.norm_eq_abs, sq_abs]
    have hdiff_le : ‖L₀ - f₀‖ ≤ r := by
      have hsq : ‖L₀ - f₀‖ ^ 2 ≤ r ^ 2 := (hdiff_sq ▸ hη_lt).le
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_pos.le] at hrt
    have hL_norm_eq : Real.sqrt (∫ x, (Lη x) ^ 2 ∂μ) = ‖L₀‖ := by
      have hsq : ∫ x, (Lη x) ^ 2 ∂μ = ‖L₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (hL_lp.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [L₀]
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hL_norm_le : ‖L₀‖ ≤ ‖f₀‖ + r := by
      calc ‖L₀‖ = ‖f₀ + (L₀ - f₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f₀‖ + ‖L₀ - f₀‖ := norm_add_le _ _
        _ ≤ ‖f₀‖ + r := add_le_add le_rfl hdiff_le
    have hL_mean0 : ∫ x, Lη x ∂μ = 0 :=
      integral_weightedEllipticOp_eq_zero (hφ.of_le one_le_two) hμ
        (η.contDiff.of_le (by simp)) η.hasCompactSupport
    have hinner_L : ⟪f₀, L₀⟫_ℝ ≤ M * ‖L₀‖ := by
      rw [L2.inner_def]
      have hcongr : ∫ x, ⟪f₀ x, L₀ x⟫_ℝ ∂μ = ∫ x, (f x - m) * Lη x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_lp.coeFn_toLp, hL_lp.coeFn_toLp] with x hxg hxL
        dsimp only [f₀, L₀]
        rw [hxg, hxL]
        simp only [g, RCLike.inner_apply, RCLike.conj_to_real]
        ring
      have hfL_int : Integrable (fun x ↦ f x * Lη x) μ := by
        have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) L₀
        refine h.congr ?_
        filter_upwards [hf.coeFn_toLp, hL_lp.coeFn_toLp] with x h1 h2
        dsimp only [L₀]
        rw [h1, h2]
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        ring
      have hL_int : Integrable Lη μ := hL_lp.integrable one_le_two
      have hsub_int : ∫ x, (f x - m) * Lη x ∂μ = ∫ x, f x * Lη x ∂μ := by
        have hpt : (fun x ↦ (f x - m) * Lη x) = fun x ↦ f x * Lη x - m * Lη x :=
          funext fun x ↦ by ring
        rw [hpt, integral_sub hfL_int (hL_int.const_mul m), integral_const_mul, hL_mean0,
          mul_zero, sub_zero]
      rw [hcongr, hsub_int, ← hL_norm_eq]
      exact hpair η
    have hinner_err : ⟪f₀, f₀ - L₀⟫_ℝ ≤ ‖f₀‖ * r := by
      calc ⟪f₀, f₀ - L₀⟫_ℝ ≤ |⟪f₀, f₀ - L₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖f₀‖ * ‖f₀ - L₀‖ := abs_real_inner_le_norm _ _
        _ = ‖f₀‖ * ‖L₀ - f₀‖ := by rw [norm_sub_rev]
        _ ≤ ‖f₀‖ * r := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
    have hdecomp : ‖f₀‖ ^ 2 = ⟪f₀, L₀⟫_ℝ + ⟪f₀, f₀ - L₀⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel, real_inner_self_eq_norm_sq]
    have hrK : (M + ‖f₀‖) * r ≤ δ := by
      dsimp only [r]
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      have hMK : M + ‖f₀‖ ≤ K := by
        dsimp only [K]
        exact le_add_of_nonneg_right zero_le_one
      exact (mul_le_mul_of_nonneg_right hMK hδ.le).trans_eq (mul_comm K δ)
    calc ‖f₀‖ ^ 2 = ⟪f₀, L₀⟫_ℝ + ⟪f₀, f₀ - L₀⟫_ℝ := hdecomp
      _ ≤ M * ‖L₀‖ + ‖f₀‖ * r := add_le_add hinner_L hinner_err
      _ ≤ M * (‖f₀‖ + r) + ‖f₀‖ * r :=
          add_le_add (mul_le_mul_of_nonneg_left hL_norm_le hM) le_rfl
      _ = M * ‖f₀‖ + (M + ‖f₀‖) * r := by ring
      _ ≤ M * ‖f₀‖ + δ := add_le_add le_rfl hrK
  rw [← hf₀_sq]
  by_cases h0 : ‖f₀‖ = 0
  · rw [h0, zero_pow two_ne_zero]; exact sq_nonneg M
  · have hpos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg f₀) (Ne.symm h0)
    have hleM : ‖f₀‖ ≤ M :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_comm M] using hnorm_le) hpos
    exact pow_le_pow_left₀ (norm_nonneg f₀) hleM 2

/-! ### 2. Smooth Korn Algebraic Identity and Weighted Korn Inequality -/

/-- **Pointwise Korn second-derivative algebraic identity**: for any $C^2$ vector field
$w \colon \mathbb{R}^n \to \mathbb{R}^n$ and standard basis vectors $e_i, e_j, e_k$,
$$\partial_i (\partial_j w_k)(x) =
  \partial_i ([\nabla_s w]_{jk})(x) + \partial_j ([\nabla_s w]_{ik})(x)
  - \partial_k ([\nabla_s w]_{ij})(x).$$ -/
theorem fderiv_coord_jacobian_eq_symGrad_korn {n : ℕ}
    {w : Euc n → Euc n} (hw : ContDiff ℝ 2 w)
    (i j k : Fin n) (x : Euc n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    fderiv ℝ (fun y ↦ ⟪fderiv ℝ w y (b j), b k⟫_ℝ) x (b i) =
      fderiv ℝ (fun y ↦ ⟪symGrad w y (b j), b k⟫_ℝ) x (b i) +
        fderiv ℝ (fun y ↦ ⟪symGrad w y (b i), b k⟫_ℝ) x (b j) -
        fderiv ℝ (fun y ↦ ⟪symGrad w y (b i), b j⟫_ℝ) x (b k) := by
  intro b
  have hdw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by decide)
  have hdw_diff : DifferentiableAt ℝ (fderiv ℝ w) x :=
    hdw1.differentiable one_ne_zero x
  have hd_entry (p q m : Fin n) :
      fderiv ℝ (fun y : Euc n ↦ ⟪fderiv ℝ w y (b p), b q⟫_ℝ) x (b m) =
        ⟪fderiv ℝ (fderiv ℝ w) x (b m) (b p), b q⟫_ℝ := by
    let L : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ :=
      (innerSL ℝ (b q)).comp (ContinuousLinearMap.apply ℝ (Euc n) (b p))
    have heq : (fun y : Euc n ↦ ⟪fderiv ℝ w y (b p), b q⟫_ℝ) = L ∘ fderiv ℝ w := by
      funext y
      simp [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [heq, (L.hasFDerivAt.comp x hdw_diff.hasFDerivAt).fderiv]
    simp [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hsym_entry (p q : Fin n) :
      (fun y : Euc n ↦ ⟪symGrad w y (b p), b q⟫_ℝ) =
        fun y ↦ (1 / 2 : ℝ) * (⟪fderiv ℝ w y (b p), b q⟫_ℝ + ⟪fderiv ℝ w y (b q), b p⟫_ℝ) := by
    funext y
    rw [symGrad_def, TauCeti.PDE.symPartL_inner, real_inner_comm (b p) (fderiv ℝ w y (b q))]
  have hsym_fd (p q m : Fin n) :
      fderiv ℝ (fun y : Euc n ↦ ⟪symGrad w y (b p), b q⟫_ℝ) x (b m) =
        (1 / 2 : ℝ) * (⟪fderiv ℝ (fderiv ℝ w) x (b m) (b p), b q⟫_ℝ +
          ⟪fderiv ℝ (fderiv ℝ w) x (b m) (b q), b p⟫_ℝ) := by
    rw [hsym_entry p q]
    have hd1 : DifferentiableAt ℝ (fun y : Euc n ↦ ⟪fderiv ℝ w y (b p), b q⟫_ℝ) x :=
      (hdw_diff.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
    have hd2 : DifferentiableAt ℝ (fun y : Euc n ↦ ⟪fderiv ℝ w y (b q), b p⟫_ℝ) x :=
      (hdw_diff.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
    have hd : HasFDerivAt (fun y : Euc n ↦ (1 / 2 : ℝ) *
        (⟪fderiv ℝ w y (b p), b q⟫_ℝ + ⟪fderiv ℝ w y (b q), b p⟫_ℝ))
        ((1 / 2 : ℝ) • (fderiv ℝ (fun y : Euc n ↦ ⟪fderiv ℝ w y (b p), b q⟫_ℝ) x +
          fderiv ℝ (fun y : Euc n ↦ ⟪fderiv ℝ w y (b q), b p⟫_ℝ) x)) x :=
      (hd1.hasFDerivAt.add hd2.hasFDerivAt).const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, hd_entry]
  have hsym2 : IsSymmSndFDerivAt ℝ w x :=
    hw.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hd_entry j k i, hsym_fd j k i, hsym_fd i k j, hsym_fd i j k,
    hsym2.eq (b j) (b i), hsym2.eq (b k) (b i), hsym2.eq (b k) (b j)]
  ring

/-- Coordinate expansion of `TauCeti.PDE.eucHsSq` on `EuclideanSpace ℝ (Fin n)`. -/
theorem eucHsSq_euclideanSpace_eq_sum {n : ℕ}
    (T : Euc n →L[ℝ] Euc n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    TauCeti.PDE.eucHsSq T = ∑ j : Fin n, ∑ k : Fin n, ⟪T (b j), b k⟫_ℝ ^ 2 := by
  intro b
  rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b T]
  exact Finset.sum_congr rfl fun j _ ↦ (b.sum_sq_inner_left (T (b j))).symm

private lemma abs_integral_fderiv_mul_grad_coord_le {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    {C_A : ℝ} (hCA_pos : 0 < C_A)
    (hAg : ∀ {μ : Measure (Euc n)},
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) →
      ∀ {ψ : Euc n → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, ψ x ^ 2 ∂μ)
    {μ : Measure (Euc n)}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hboch : ∀ η : 𝓓((⊤ : Opens (Euc n)), ℝ),
      ∫ x, ‖gradient (η : Euc n → ℝ) x‖ ^ 2 ∂μ +
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (η : Euc n → ℝ)) x) ∂μ ≤
        C₂ * ∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ)
    {S : Euc n → ℝ} (hS_cd : ContDiff ℝ 1 S) (hS_supp : HasCompactSupport S)
    (η : 𝓓((⊤ : Opens (Euc n)), ℝ)) (i m : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    |∫ x, fderiv ℝ S x (b m) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ ∂μ| ≤
      Real.sqrt ((18 + 8 * C_A) * C₂) * Real.sqrt (∫ x, S x ^ 2 ∂μ) *
        Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) := by
  intro b
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
  let ηf : Euc n → ℝ := η
  have hgradη_cd : ContDiff ℝ ∞ (gradient ηf) :=
    ((InnerProductSpace.toDual ℝ (Euc n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (η.contDiff.fderiv_right (m := ∞) (by simp))
  let gi : Euc n → ℝ := fun x ↦ ⟪gradient ηf x, b i⟫_ℝ
  have hgi_cd : ContDiff ℝ ∞ gi := hgradη_cd.inner ℝ contDiff_const
  have hgi_supp : HasCompactSupport gi :=
    hasCompactSupport_of_zero_off'' η.hasCompactSupport.isCompact fun x hx ↦ by
      have h0 : gradient ηf x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_gradient_subset'' _ h)
      dsimp only [gi]; rw [h0, inner_zero_left]
  -- Integration by parts on `S * gi` in direction `b m`.
  have hibp_prod := integral_fderiv_apply_mul_exp_neg_eq (hφ.of_le one_le_two) hμ
    (hS_cd.mul (hgi_cd.of_le (by simp))) (hS_supp.mul_right) (b m)
  have hprod_fd (x : Euc n) : fderiv ℝ (fun y ↦ S y * gi y) x (b m) =
      fderiv ℝ S x (b m) * gi x + S x * fderiv ℝ gi x (b m) := by
    have h1 := (hS_cd.differentiable one_ne_zero x).hasFDerivAt
    have h2 := ((hgi_cd.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (S * gi) x (b m) = _
    rw [(h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let Q : Euc n → ℝ := fun x ↦ gi x * fderiv ℝ φ x (b m) - fderiv ℝ gi x (b m)
  have hgradφ_cd : ContDiff ℝ 1 (gradient φ) := contDiff_gradient_of_succ'' hφ
  have hQ_cont : Continuous Q :=
    (hgi_cd.continuous.mul (((hφ.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).sub ((hgi_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hQ_supp : HasCompactSupport Q :=
    hasCompactSupport_of_zero_off'' hgi_supp.isCompact fun x hx ↦ by
      have h1 : gi x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h2 : fderiv ℝ gi x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
      dsimp only [Q]; rw [h2, h1, zero_apply, zero_mul, sub_zero]
  have hi_t1 : Integrable (fun x ↦ fderiv ℝ S x (b m) * gi x) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((hS_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hgi_cd.continuous)
      (hasCompactSupport_of_zero_off'' hgi_supp.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hi_t2 : Integrable (fun x ↦ S x * fderiv ℝ gi x (b m)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (hS_cd.continuous.mul ((hgi_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
      (hasCompactSupport_of_zero_off'' hS_supp.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hi_rhs : Integrable (fun x ↦ (S x * gi x) * fderiv ℝ φ x (b m)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hS_cd.continuous.mul hgi_cd.continuous).mul
        (((hφ.of_le one_le_two).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (hasCompactSupport_of_zero_off'' hS_supp.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hibp_eq : ∫ x, fderiv ℝ S x (b m) * gi x ∂μ = ∫ x, S x * Q x ∂μ := by
    simp_rw [hprod_fd] at hibp_prod
    rw [integral_add hi_t1 hi_t2] at hibp_prod
    have hsub : ∫ x, S x * Q x ∂μ =
        (∫ x, (S x * gi x) * fderiv ℝ φ x (b m) ∂μ) - ∫ x, S x * fderiv ℝ gi x (b m) ∂μ := by
      rw [← integral_sub hi_rhs hi_t2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [Q]; ring)
    linarith
  -- Cauchy--Schwarz in `Lp ℝ 2 μ` on `S` and `Q`.
  have hS_lp : MemLp S 2 μ := hS_cd.continuous.memLp_of_hasCompactSupport hS_supp
  have hQ_lp : MemLp Q 2 μ := hQ_cont.memLp_of_hasCompactSupport hQ_supp
  have hcs : |∫ x, S x * Q x ∂μ| ≤
      Real.sqrt (∫ x, S x ^ 2 ∂μ) * Real.sqrt (∫ x, Q x ^ 2 ∂μ) := by
    let S₀ : Lp ℝ 2 μ := hS_lp.toLp S
    let Q₀ : Lp ℝ 2 μ := hQ_lp.toLp Q
    have hinner : ∫ x, S x * Q x ∂μ = ⟪S₀, Q₀⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hS_lp.coeFn_toLp, hQ_lp.coeFn_toLp] with x hxS hxQ
      dsimp only [S₀, Q₀]
      rw [hxS, hxQ]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      ring
    have hS_n : ‖S₀‖ = Real.sqrt (∫ x, S x ^ 2 ∂μ) := by
      have hsq : ∫ x, S x ^ 2 ∂μ = ‖S₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (hS_lp.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [S₀]
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hQ_n : ‖Q₀‖ = Real.sqrt (∫ x, Q x ^ 2 ∂μ) := by
      have hsq : ∫ x, Q x ^ 2 ∂μ = ‖Q₀‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (hQ_lp.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [Q₀]
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hinner, ← hS_n, ← hQ_n]
    exact abs_real_inner_le_norm S₀ Q₀
  -- Bound `∫ Q^2 dμ` via Agmon + Bochner `H²(μ)` coercivity.
  have hgrad_gi (x : Euc n) : gradient gi x = fderiv ℝ (gradient ηf) x (b i) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hd' : HasFDerivAt (fun y ↦ ⟪b i, gradient ηf y⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hgradη_cd.differentiable (by simp) x).hasFDerivAt)
    have hd : HasFDerivAt gi
        ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient ηf) x)) x := by
      simpa only [gi, real_inner_comm (b i)] using hd'
    rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm (fderiv ℝ (gradient ηf) x v) (b i),
      inner_fderiv_gradient_comm'' ((η.contDiff.of_le (m := 2) (by simp)).contDiffAt) v (b i),
      real_inner_comm (fderiv ℝ (gradient ηf) x (b i)) v]
  have hQ_pt (x : Euc n) :
      Q x ^ 2 ≤ 2 * (gi x ^ 2 * ‖gradient φ x‖ ^ 2) +
        2 * TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) := by
    let a := gi x * fderiv ℝ φ x (b m)
    let c := fderiv ℝ gi x (b m)
    have htri : (a - c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (a + c)]
    have ha_le : a ^ 2 ≤ gi x ^ 2 * ‖gradient φ x‖ ^ 2 := by
      dsimp [a]
      rw [← inner_gradient_left, mul_pow]
      have h1 : |⟪gradient φ x, b m⟫_ℝ| ≤ ‖gradient φ x‖ := by
        simpa [b.orthonormal.1 m] using abs_real_inner_le_norm (gradient φ x) (b m)
      have h2 : ⟪gradient φ x, b m⟫_ℝ ^ 2 ≤ ‖gradient φ x‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hc_le : c ^ 2 ≤ TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) := by
      dsimp [c]
      rw [← inner_gradient_left, hgrad_gi x]
      have h1 : |⟪fderiv ℝ (gradient ηf) x (b i), b m⟫_ℝ| ≤ ‖fderiv ℝ (gradient ηf) x (b i)‖ := by
        simpa [b.orthonormal.1 m] using
          abs_real_inner_le_norm (fderiv ℝ (gradient ηf) x (b i)) (b m)
      have h2 : ⟪fderiv ℝ (gradient ηf) x (b i), b m⟫_ℝ ^ 2 ≤
          ‖fderiv ℝ (gradient ηf) x (b i)‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b]
      exact h2.trans (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖fderiv ℝ (gradient ηf) x (b r)‖)
        (Finset.mem_univ i))
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left ha_le zero_le_two)
      (mul_le_mul_of_nonneg_left hc_le zero_le_two))
  have hi_Q2 : Integrable (fun x ↦ Q x ^ 2) μ := by simpa using hQ_lp.integrable_sq
  have hi_gφ : Integrable (fun x ↦ gi x ^ 2 * ‖gradient φ x‖ ^ 2) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      ((hgi_cd.continuous.pow 2).mul (hgradφ_cd.continuous.norm.pow 2))
      (hasCompactSupport_of_zero_off'' hgi_supp.isCompact fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hi_hs : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x)) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (TauCeti.PDE.continuous_eucHsSq.comp (hgradη_cd.continuous_fderiv (by simp)))
      (hasCompactSupport_of_zero_off'' η.hasCompactSupport.isCompact fun x hx ↦ by
        have h0 : fderiv ℝ (gradient ηf) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hx (tsupport_gradient_subset'' _ (tsupport_fderiv_subset ℝ h))
        rw [h0]; simp)
  have hQ_int_le : ∫ x, Q x ^ 2 ∂μ ≤
      (18 + 8 * C_A) * C₂ * ∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ := by
    have hi1 : Integrable (fun x ↦ 2 * (gi x ^ 2 * ‖gradient φ x‖ ^ 2)) μ := hi_gφ.const_mul 2
    have hi2 : Integrable (fun x ↦ 2 * TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x)) μ :=
      hi_hs.const_mul 2
    have h1 : ∫ x, Q x ^ 2 ∂μ ≤ ∫ x, (2 * (gi x ^ 2 * ‖gradient φ x‖ ^ 2) +
        2 * TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x)) ∂μ :=
      integral_mono hi_Q2 (hi1.add hi2) hQ_pt
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at h1
    have hag := hAg hμ (hgi_cd.of_le (by simp)) hgi_supp
    have hi_ggi : Integrable (fun x ↦ ‖gradient gi x‖ ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        ((contDiff_gradient_of_succ'' (k := 0) (hgi_cd.of_le (by simp))).continuous.norm.pow 2)
        (hasCompactSupport_of_zero_off'' hgi_supp.isCompact fun x hx ↦ by
          have h0 : gradient gi x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_gradient_subset'' _ h)
          rw [h0, norm_zero, zero_pow two_ne_zero])
    have hi_gi2 : Integrable (fun x ↦ gi x ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (hgi_cd.continuous.pow 2)
        (hasCompactSupport_of_zero_off'' hgi_supp.isCompact fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero])
    have hi_gη2 : Integrable (fun x ↦ ‖gradient ηf x‖ ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (hgradη_cd.continuous.norm.pow 2)
        (hasCompactSupport_of_zero_off'' η.hasCompactSupport.isCompact fun x hx ↦ by
          have h0 : gradient ηf x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_gradient_subset'' _ h)
          rw [h0, norm_zero, zero_pow two_ne_zero])
    have hggi_le : ∫ x, ‖gradient gi x‖ ^ 2 ∂μ ≤
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) ∂μ :=
      integral_mono hi_ggi hi_hs fun x ↦ by
        dsimp only; rw [hgrad_gi x, TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖fderiv ℝ (gradient ηf) x (b r)‖)
          (Finset.mem_univ i)
    have hgi2_le : ∫ x, gi x ^ 2 ∂μ ≤ ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ :=
      integral_mono hi_gi2 hi_gη2 fun x ↦ by
        dsimp only [gi]
        rw [← b.sum_sq_inner_left (gradient ηf x)]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ⟪gradient ηf x, b r⟫_ℝ)
          (Finset.mem_univ i)
    have hb := hboch η
    have hgη_nn : 0 ≤ ∫ x, ‖gradient ηf x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hhs_nn : 0 ≤ ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient ηf) x) ∂μ :=
      integral_nonneg fun _ ↦ TauCeti.PDE.eucHsSq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 18 + 8 * C_A)]
  have hQ_sqrt : Real.sqrt (∫ x, Q x ^ 2 ∂μ) ≤
      Real.sqrt ((18 + 8 * C_A) * C₂) *
        Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) := by
    calc Real.sqrt (∫ x, Q x ^ 2 ∂μ)
        ≤ Real.sqrt (((18 + 8 * C_A) * C₂) *
            ∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) :=
          Real.sqrt_le_sqrt hQ_int_le
      _ = Real.sqrt ((18 + 8 * C_A) * C₂) *
            Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) :=
          Real.sqrt_mul (by positivity) _
  rw [hibp_eq]
  calc |∫ x, S x * Q x ∂μ|
      ≤ Real.sqrt (∫ x, S x ^ 2 ∂μ) * Real.sqrt (∫ x, Q x ^ 2 ∂μ) := hcs
    _ ≤ Real.sqrt (∫ x, S x ^ 2 ∂μ) * (Real.sqrt ((18 + 8 * C_A) * C₂) *
          Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hQ_sqrt (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma variance_coord_jacobian_le {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {C_A : ℝ} (hCA_pos : 0 < C_A)
    (hAg : ∀ {μ : Measure (Euc n)},
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) →
      ∀ {ψ : Euc n → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x, ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ ≤
        8 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂μ + 4 * C_A * ∫ x, ψ x ^ 2 ∂μ)
    {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hboch : ∀ η : 𝓓((⊤ : Opens (Euc n)), ℝ),
      ∫ x, ‖gradient (η : Euc n → ℝ) x‖ ^ 2 ∂μ +
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (η : Euc n → ℝ)) x) ∂μ ≤
        C₂ * ∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ)
    {w : Euc n → Euc n}
    (hw_cd : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) (j k : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let K₀ := Real.sqrt ((18 + 8 * C_A) * C₂)
    ∫ x, (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ∫ y, ⟪fderiv ℝ w y (b j), b k⟫_ℝ ∂μ) ^ 2 ∂μ ≤
      (3 * (n : ℝ) * K₀) ^ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
  intro b K₀
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
  have hdw_cd : ContDiff ℝ ∞ (fderiv ℝ w) := hw_cd.fderiv_right (m := ∞) (by simp)
  let djk : Euc n → ℝ := fun x ↦ ⟪fderiv ℝ w x (b j), b k⟫_ℝ
  have hdjk_cd : ContDiff ℝ ∞ djk :=
    (hdw_cd.clm_apply contDiff_const).inner ℝ contDiff_const
  have hdjk_supp : HasCompactSupport djk :=
    hasCompactSupport_of_zero_off'' hw_supp.isCompact fun x hx ↦ by
      have h0 : fderiv ℝ w x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
      dsimp only [djk]; rw [h0, zero_apply, inner_zero_left]
  have hdjk_lp : MemLp djk 2 μ := hdjk_cd.continuous.memLp_of_hasCompactSupport hdjk_supp
  let Spq : Fin n → Fin n → Euc n → ℝ := fun p q x ↦ ⟪symGrad w x (b p), b q⟫_ℝ
  have hSpq_cd (p q : Fin n) : ContDiff ℝ ∞ (Spq p q) := by
    have heq : Spq p q = fun x ↦ (1 / 2 : ℝ) *
        (⟪fderiv ℝ w x (b p), b q⟫_ℝ + ⟪fderiv ℝ w x (b q), b p⟫_ℝ) := by
      funext x
      dsimp only [Spq]
      rw [symGrad_def, TauCeti.PDE.symPartL_inner, real_inner_comm (b p) (fderiv ℝ w x (b q))]
    rw [heq]
    exact contDiff_const.mul (((hdw_cd.clm_apply contDiff_const).inner ℝ contDiff_const).add
      ((hdw_cd.clm_apply contDiff_const).inner ℝ contDiff_const))
  have hSpq_supp (p q : Fin n) : HasCompactSupport (Spq p q) :=
    hasCompactSupport_of_zero_off'' hw_supp.isCompact fun x hx ↦ by
      have h0 : fderiv ℝ w x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
      dsimp only [Spq]; rw [symGrad_def, h0, map_zero, zero_apply, inner_zero_left]
  have hsym_hs_int : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad w x)) μ := by
    have heq : (fun x ↦ TauCeti.PDE.eucHsSq (symGrad w x)) =
        fun x ↦ ∑ p : Fin n, ∑ q : Fin n, Spq p q x ^ 2 :=
      funext fun x ↦ eucHsSq_euclideanSpace_eq_sum (symGrad w x)
    rw [heq]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (((hSpq_cd p q).continuous).pow 2)
        (hasCompactSupport_of_zero_off'' (hSpq_supp p q).isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
  have hSpq_le_hs (p q : Fin n) :
      Real.sqrt (∫ x, Spq p q x ^ 2 ∂μ) ≤
        Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ) := by
    refine Real.sqrt_le_sqrt ?_
    have hi : Integrable (fun x ↦ Spq p q x ^ 2) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        (((hSpq_cd p q).continuous).pow 2)
        (hasCompactSupport_of_zero_off'' (hSpq_supp p q).isCompact fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    refine integral_mono hi hsym_hs_int fun x ↦ ?_
    dsimp only
    rw [eucHsSq_euclideanSpace_eq_sum (symGrad w x)]
    exact (Finset.single_le_sum (fun q' _ ↦ sq_nonneg (Spq p q' x)) (Finset.mem_univ q)).trans
      (Finset.single_le_sum
        (fun p' _ ↦ Finset.sum_nonneg fun q' _ ↦ sq_nonneg (Spq p' q' x))
        (Finset.mem_univ p))
  let M : ℝ := (3 * (n : ℝ) * K₀) * Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ)
  have hM_nn : 0 ≤ M := by dsimp [M, K₀]; positivity
  have hM_sq : M ^ 2 = (3 * (n : ℝ) * K₀) ^ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
    dsimp [M]
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ TauCeti.PDE.eucHsSq_nonneg _)]
  rw [← hM_sq]
  refine variance_le_of_forall_integral_mul_weightedEllipticOp_le hφ hφ_hess hμ hP hdjk_lp hM_nn
    fun η ↦ ?_
  have hibp := integral_mul_weightedEllipticOp (hφ.of_le one_le_two) hμ
    (hdjk_cd.of_le (by simp)) (η.contDiff.of_le (by decide)) (Or.inl hdjk_supp)
  have hgradη_cd : ContDiff ℝ ∞ (gradient (η : Euc n → ℝ)) :=
    ((InnerProductSpace.toDual ℝ (Euc n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      (η.contDiff.fderiv_right (m := ∞) (by simp))
  have hexp_inner (x : Euc n) :
      ⟪gradient djk x, gradient (η : Euc n → ℝ) x⟫_ℝ =
        ∑ i : Fin n, fderiv ℝ djk x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ := by
    rw [← b.sum_inner_mul_inner (gradient djk x) (gradient (η : Euc n → ℝ) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm (b i)]
  have hi_sum (i : Fin n) :
      Integrable (fun x ↦ fderiv ℝ djk x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
      (((hdjk_cd.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (hgradη_cd.continuous.inner continuous_const))
      (hasCompactSupport_of_zero_off'' hdjk_supp.isCompact fun x hx ↦ by
        have h0 : fderiv ℝ djk x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
        simp [h0])
  rw [hibp, integral_congr_ae (ae_of_all _ hexp_inner),
    integral_finsetSum _ fun i _ ↦ hi_sum i]
  have hterm_le (i : Fin n) :
      ∫ x, fderiv ℝ djk x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ ∂μ ≤
        (3 * K₀) * Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ) *
          Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) := by
    have hkorn_pt (x : Euc n) :
        fderiv ℝ djk x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ =
          (fderiv ℝ (Spq j k) x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ +
            fderiv ℝ (Spq i k) x (b j) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ) -
            fderiv ℝ (Spq i j) x (b k) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ := by
      have hk := fderiv_coord_jacobian_eq_symGrad_korn (hw_cd.of_le (by simp)) i j k x
      dsimp only [djk, Spq]
      rw [hk]; ring
    have hi_term (p q m : Fin n) :
        Integrable (fun x ↦ fderiv ℝ (Spq p q) x (b m) *
          ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ) μ :=
      integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ
        ((((hSpq_cd p q).continuous_fderiv (by simp)).clm_apply continuous_const).mul
          (hgradη_cd.continuous.inner continuous_const))
        (hasCompactSupport_of_zero_off'' (hSpq_supp p q).isCompact fun x hx ↦ by
          have h0 : fderiv ℝ (Spq p q) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
          simp [h0])
    have hi12 : Integrable (fun x ↦
        fderiv ℝ (Spq j k) x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ +
          fderiv ℝ (Spq i k) x (b j) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ) μ :=
      (hi_term j k i).add (hi_term i k j)
    rw [integral_congr_ae (ae_of_all _ hkorn_pt),
      integral_sub hi12 (hi_term i j k),
      integral_add (hi_term j k i) (hi_term i k j)]
    have hb1 := (le_abs_self _).trans <|
      (abs_integral_fderiv_mul_grad_coord_le hφ hCA_pos hAg hμ hC₂_pos hboch
        ((hSpq_cd j k).of_le (by simp)) (hSpq_supp j k) η i i).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSpq_le_hs j k) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hb2 := (le_abs_self _).trans <|
      (abs_integral_fderiv_mul_grad_coord_le hφ hCA_pos hAg hμ hC₂_pos hboch
        ((hSpq_cd i k).of_le (by simp)) (hSpq_supp i k) η i j).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSpq_le_hs i k) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hb3 := (neg_le_abs _).trans <|
      (abs_integral_fderiv_mul_grad_coord_le hφ hCA_pos hAg hμ hC₂_pos hboch
        ((hSpq_cd i j).of_le (by simp)) (hSpq_supp i j) η i k).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSpq_le_hs i j) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    dsimp only [K₀] at hb1 hb2 hb3 ⊢
    linarith
  calc ∑ i : Fin n, ∫ x, fderiv ℝ djk x (b i) * ⟪gradient (η : Euc n → ℝ) x, b i⟫_ℝ ∂μ
      ≤ ∑ _i : Fin n, ((3 * K₀) * Real.sqrt (∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ) *
          Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ)) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = M * Real.sqrt (∫ x, (weightedEllipticOp φ (η : Euc n → ℝ) x) ^ 2 ∂μ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
        ring

/-- Explicit skew-symmetric witness form of the **weighted Korn inequality** on smooth compactly
supported vector fields: under $d\mu = e^{-\phi}\,dx$ ($C^2$ with `hφ_hess`) and
`Measure.PoincareInequality μ C_P`, there exists $C_K > 0$ such that for every smooth compactly
supported $w \colon \mathbb{R}^n \to \mathbb{R}^n$, there exists $A_w \in \mathcal{A}$ with
$\int \|Dw(x) - A_w\|_{\mathrm{HS}}^2\,d\mu \le
C_K \int \|\nabla_s w(x)\|_{\mathrm{HS}}^2\,d\mu$. -/
theorem exists_weightedKornInequality_witness {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {w : Euc n → Euc n},
      ContDiff ℝ ∞ w → HasCompactSupport w →
      ∃ A : antisymCLMSubmodule (Euc n),
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ ≤
          C_K * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨C_A, hCA_pos, hAg⟩ := agmon_ineq_of_hasCompactSupport hφ hφ_hess
  obtain ⟨C₂, hC₂_pos, hboch⟩ := exists_bochner_h2_coercivity hφ hφ_hess hμ hP
  let K₀ : ℝ := Real.sqrt ((18 + 8 * C_A) * C₂)
  let C_K : ℝ := 2 * (n : ℝ) ^ 2 * (3 * (n : ℝ) * K₀) ^ 2 + 2
  refine ⟨C_K, by dsimp [C_K]; positivity, fun {w} hw_cd hw_supp ↦ ?_⟩
  have hdw_cd : ContDiff ℝ ∞ (fderiv ℝ w) := hw_cd.fderiv_right (m := ∞) (by simp)
  have hdw_int : Integrable (fderiv ℝ w) μ :=
    integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ hdw_cd.continuous
      (hw_supp.fderiv ℝ)
  let M_w : Euc n →L[ℝ] Euc n := ∫ y, fderiv ℝ w y ∂μ
  let symM : Euc n →L[ℝ] Euc n := TauCeti.PDE.symPartL M_w
  let skewM : Euc n →L[ℝ] Euc n := M_w - symM
  have hskew_mem : skewM ∈ antisymCLMSubmodule (Euc n) := by
    rw [mem_antisymCLMSubmodule_iff_inner]
    intro x y
    dsimp [skewM, symM]
    rw [sub_apply, inner_sub_left, sub_apply, inner_sub_right,
      real_inner_comm (TauCeti.PDE.symPartL M_w y) x,
      TauCeti.PDE.symPartL_inner, TauCeti.PDE.symPartL_inner,
      real_inner_comm (M_w y) x, real_inner_comm (M_w x) y]
    ring
  refine ⟨⟨skewM, hskew_mem⟩, ?_⟩
  -- Entrywise evaluation of `M_w` and `symM`.
  have hMw_entry (j k : Fin n) : ⟪M_w (b j), b k⟫_ℝ = ∫ y, ⟪fderiv ℝ w y (b j), b k⟫_ℝ ∂μ := by
    let ev : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ :=
      (innerSL ℝ (b k)).comp (ContinuousLinearMap.apply ℝ (Euc n) (b j))
    have hev (T : Euc n →L[ℝ] Euc n) : ev T = ⟪T (b j), b k⟫_ℝ := by
      simp [ev, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [← hev M_w]
    simpa only [M_w, hev] using (ev.integral_comp_comm hdw_int).symm
  have hsym_int : Integrable (symGrad w) μ := by
    have heq : symGrad w = TauCeti.PDE.symPartL ∘ fderiv ℝ w := funext fun x ↦ symGrad_def w x
    rw [heq]
    exact TauCeti.PDE.symPartL.integrable_comp hdw_int
  have hsymM_eq : symM = ∫ y, symGrad w y ∂μ := by
    dsimp [symM, M_w]
    have h := TauCeti.PDE.symPartL.integral_comp_comm hdw_int
    simpa only [Function.comp_def, ← symGrad_def] using h.symm
  have hsymM_entry (j k : Fin n) :
      ⟪symM (b j), b k⟫_ℝ = ∫ y, ⟪symGrad w y (b j), b k⟫_ℝ ∂μ := by
    let ev : (Euc n →L[ℝ] Euc n) →L[ℝ] ℝ :=
      (innerSL ℝ (b k)).comp (ContinuousLinearMap.apply ℝ (Euc n) (b j))
    have hev (T : Euc n →L[ℝ] Euc n) : ev T = ⟪T (b j), b k⟫_ℝ := by
      simp [ev, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    rw [hsymM_eq, ← hev]
    simpa only [hev] using (ev.integral_comp_comm hsym_int).symm
  -- Step 1: Bound `∫ eucHsSq (fderiv ℝ w x - M_w) dμ`.
  have hi_var (j k : Fin n) :
      Integrable (fun x ↦ (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) ^ 2) μ := by
    have : IsFiniteMeasureOnCompacts μ :=
      isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
    have hlp : MemLp (fun x ↦ ⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) 2 μ :=
      ((((hdw_cd.clm_apply contDiff_const).inner ℝ contDiff_const).continuous
        ).memLp_of_hasCompactSupport
        (hasCompactSupport_of_zero_off'' hw_supp.isCompact fun x hx ↦ by
          have h0 : fderiv ℝ w x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
          rw [h0, zero_apply, inner_zero_left])).sub (memLp_const _)
    simpa using hlp.integrable_sq
  have hMw_bound :
      ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w) ∂μ ≤
        (n : ℝ) ^ 2 * (3 * (n : ℝ) * K₀) ^ 2 *
          ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
    have hpt (x : Euc n) : TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w) =
        ∑ j : Fin n, ∑ k : Fin n, (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) ^ 2 := by
      rw [eucHsSq_euclideanSpace_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_apply, inner_sub_left]
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi_var j k]
    calc ∑ j : Fin n, ∫ x, ∑ k : Fin n,
            (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) ^ 2 ∂μ
        = ∑ j : Fin n, ∑ k : Fin n,
            ∫ x, (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) ^ 2 ∂μ :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hi_var j k
      _ ≤ ∑ _j : Fin n, ∑ _k : Fin n,
            ((3 * (n : ℝ) * K₀) ^ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [hMw_entry j k]
          exact variance_coord_jacobian_le hφ hφ_hess hCA_pos hAg hμ hP hC₂_pos hboch
            hw_cd hw_supp j k
      _ = (n : ℝ) ^ 2 * (3 * (n : ℝ) * K₀) ^ 2 *
            ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Step 2: Bound `eucHsSq symM ≤ ∫ eucHsSq (symGrad w x) dμ` by Jensen on `μ`.
  have hsym_cont : Continuous (symGrad w) := by
    rw [show symGrad w = TauCeti.PDE.symPartL ∘ fderiv ℝ w from funext fun x ↦ symGrad_def w x]
    exact TauCeti.PDE.symPartL.continuous.comp hdw_cd.continuous
  have hi_sym_sq (j k : Fin n) : Integrable (fun x ↦ ⟪symGrad w x (b j), b k⟫_ℝ ^ 2) μ := by
    have hcont : Continuous (fun x ↦ ⟪symGrad w x (b j), b k⟫_ℝ) :=
      (hsym_cont.clm_apply continuous_const).inner continuous_const
    exact integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ (hcont.pow 2)
      (hasCompactSupport_of_zero_off'' hw_supp.isCompact fun x hx ↦ by
        have h0 : fderiv ℝ w x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
        simp [symGrad_def, h0])
  have hsymM_bound :
      TauCeti.PDE.eucHsSq symM ≤ ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
    rw [eucHsSq_euclideanSpace_eq_sum symM]
    have hentry_le (j k : Fin n) :
        ⟪symM (b j), b k⟫_ℝ ^ 2 ≤ ∫ x, ⟪symGrad w x (b j), b k⟫_ℝ ^ 2 ∂μ := by
      rw [hsymM_entry j k]
      let g : Euc n → ℝ := fun x ↦ ⟪symGrad w x (b j), b k⟫_ℝ
      let m : ℝ := ∫ y, g y ∂μ
      have hg_int : Integrable g μ := by
        have hcont : Continuous g :=
          (hsym_cont.clm_apply continuous_const).inner continuous_const
        exact integrable_of_continuous_hasCompactSupport_exp_neg hφ.continuous hμ hcont
          (hasCompactSupport_of_zero_off'' hw_supp.isCompact fun x hx ↦ by
            have h0 : fderiv ℝ w x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
            simp [g, symGrad_def, h0])
      have hvar_nn : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hpt : (fun x ↦ (g x - m) ^ 2) = fun x ↦ (g x ^ 2 - (2 * m) * g x) + m ^ 2 :=
        funext fun _ ↦ by ring
      have hi1 : Integrable (fun x ↦ g x ^ 2 - (2 * m) * g x) μ :=
        (hi_sym_sq j k).sub (hg_int.const_mul (2 * m))
      rw [hpt, integral_add hi1 (integrable_const _),
        integral_sub (hi_sym_sq j k) (hg_int.const_mul (2 * m)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
      dsimp [g, m] at hvar_nn ⊢
      nlinarith
    calc ∑ j : Fin n, ∑ k : Fin n, ⟪symM (b j), b k⟫_ℝ ^ 2
        ≤ ∑ j : Fin n, ∑ k : Fin n, ∫ x, ⟪symGrad w x (b j), b k⟫_ℝ ^ 2 ∂μ :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hentry_le j k
      _ = ∑ j : Fin n, ∫ x, ∑ k : Fin n, ⟪symGrad w x (b j), b k⟫_ℝ ^ 2 ∂μ :=
          Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hi_sym_sq j k).symm
      _ = ∫ x, ∑ j : Fin n, ∑ k : Fin n, ⟪symGrad w x (b j), b k⟫_ℝ ^ 2 ∂μ :=
          (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi_sym_sq j k).symm
      _ = ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ (eucHsSq_euclideanSpace_eq_sum (symGrad w x)).symm)
  -- Step 3: Combine `fderiv ℝ w x - skewM = (fderiv ℝ w x - M_w) + symM`.
  have htri_pt (x : Euc n) :
      TauCeti.PDE.eucHsSq (fderiv ℝ w x - skewM) ≤
        2 * TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w) + 2 * TauCeti.PDE.eucHsSq symM := by
    rw [eucHsSq_euclideanSpace_eq_sum, eucHsSq_euclideanSpace_eq_sum,
      eucHsSq_euclideanSpace_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have heq : ⟪(fderiv ℝ w x - skewM) (b j), b k⟫_ℝ =
        ⟪(fderiv ℝ w x - M_w) (b j), b k⟫_ℝ + ⟪symM (b j), b k⟫_ℝ := by
      dsimp [skewM]
      simp only [sub_apply, inner_sub_left]
      ring
    rw [heq]
    nlinarith [sq_nonneg (⟪(fderiv ℝ w x - M_w) (b j), b k⟫_ℝ - ⟪symM (b j), b k⟫_ℝ)]
  have hi_Mw : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w)) μ := by
    have hpt (x : Euc n) : TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w) =
        ∑ j : Fin n, ∑ k : Fin n, (⟪fderiv ℝ w x (b j), b k⟫_ℝ - ⟪M_w (b j), b k⟫_ℝ) ^ 2 := by
      rw [eucHsSq_euclideanSpace_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [sub_apply, inner_sub_left]
    rw [funext hpt]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi_var j k
  have hi_skew : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (fderiv ℝ w x - skewM)) μ :=
    ((hi_Mw.const_mul 2).add (integrable_const (2 * TauCeti.PDE.eucHsSq symM))).mono'
      (TauCeti.PDE.continuous_eucHsSq.comp
        (hdw_cd.continuous.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _)]; exact htri_pt x)
  have hi_Mw2 : Integrable (fun x ↦ 2 * TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w)) μ :=
    hi_Mw.const_mul 2
  have h1 : ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - skewM) ∂μ ≤
      ∫ x, (2 * TauCeti.PDE.eucHsSq (fderiv ℝ w x - M_w) + 2 * TauCeti.PDE.eucHsSq symM) ∂μ :=
    integral_mono hi_skew (hi_Mw2.add (integrable_const _)) htri_pt
  rw [integral_add hi_Mw2 (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h1
  dsimp only [C_K]
  linarith

/-- **Weighted Korn inequality on smooth compactly supported vector fields** (`main.tex`
lines 98--100): under $d\mu = e^{-\phi}\,dx$ ($C^2$ with `hφ_hess`) and
`Measure.PoincareInequality μ C_P`, there exists $C_K > 0$ such that
$$\inf_{A \in \mathcal{A}} \int \|Dw(x) - A\|_{\mathrm{HS}}^2\,d\mu \le
  C_K \int \|\nabla_s w(x)\|_{\mathrm{HS}}^2\,d\mu$$
for every smooth compactly supported $w \colon \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem exists_weightedKornInequality {n : ℕ}
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {w : Euc n → Euc n},
      ContDiff ℝ ∞ w → HasCompactSupport w →
      (⨅ A : antisymCLMSubmodule (Euc n),
        ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - A.1) ∂μ) ≤
        C_K * ∫ x, TauCeti.PDE.eucHsSq (symGrad w x) ∂μ := by
  obtain ⟨C_K, hCK_pos, hwit⟩ := exists_weightedKornInequality_witness hφ hφ_hess hμ hP
  refine ⟨C_K, hCK_pos, fun {w} hw_cd hw_supp ↦ ?_⟩
  obtain ⟨A, hA⟩ := hwit hw_cd hw_supp
  have hbdd : BddBelow (Set.range fun B : antisymCLMSubmodule (Euc n) ↦
      ∫ x, TauCeti.PDE.eucHsSq (fderiv ℝ w x - B.1) ∂μ) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ TauCeti.PDE.eucHsSq_nonneg _⟩
  exact (ciInf_le hbdd A).trans hA

end Papers.arxiv_2405_01441
