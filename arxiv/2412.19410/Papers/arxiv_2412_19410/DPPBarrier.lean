module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.BaseExpansions
public import «Papers».arxiv_2412_19410.DPP
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
/-! # Radial `p`-Laplacian Barriers, Uniform Bounds, and Boundary Estimates (`arXiv:2412.19410v1`)
Section 4.2 (`lem:unifBarr+boundaryesti`, `main.tex` L1451–1526) of del Teso and Rossi: smooth
radial barriers $W(x) = \|x\|^{-\alpha_W}$, uniform-in-$\varepsilon$ $L^\infty$ bounds on bounded
open domains, boundary `limsup`/`liminf` convergence under the uniform exterior ball condition
`(A_Ω)`, and counterexamples for missing `(A_Ω)` (punctured ball) and `ε > 1` empty truncation
intervals. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
/-! ### Section 1: Radial Barrier $W(x) = \|x\|^{-\alpha_W}$ (`main.tex` L1468) -/
/-- Radial barrier exponent $\alpha_W = \frac{p + d - 2}{p - 1}$ (`main.tex` L1468). -/
def barrierExp (d : ℕ) (p : ℝ) : ℝ := (p + (d : ℝ) - 2) / (p - 1)
/-- Smooth radial barrier $W(x) = \|x\|^{-\alpha_W}$ (`main.tex` L1468). -/
def radialBarrier (d : ℕ) (p : ℝ) (x : Euc d) : ℝ := ‖x‖ ^ (-barrierExp d p)
section RadialBarrierAPI
variable {d : ℕ} {p : ℝ}
theorem barrierExp_def (d : ℕ) (p : ℝ) : barrierExp d p = (p + (d : ℝ) - 2) / (p - 1) := by rfl
theorem radialBarrier_def (d : ℕ) (p : ℝ) (x : Euc d) :
    radialBarrier d p x = ‖x‖ ^ (-barrierExp d p) := by rfl
theorem barrierExp_pos (hd : 0 < d) (hp : 2 < p) : 0 < barrierExp d p := by
  rw [barrierExp_def, add_sub_right_comm]
  exact div_pos (add_pos (sub_pos.mpr hp) (Nat.cast_pos.mpr hd)) (by linarith)
theorem radialBarrier_pos {x : Euc d} (hx : x ≠ 0) : 0 < radialBarrier d p x :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
theorem radialBarrier_antitone_norm (hd : 0 < d) (hp : 2 < p) {x y : Euc d} (hx : x ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖) : radialBarrier d p y ≤ radialBarrier d p x := by
  rw [radialBarrier_def, radialBarrier_def]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) hxy
    (neg_nonpos.mpr (barrierExp_pos hd hp).le)
private lemma contDiffAt_norm_rpow_ne (q : ℝ) {x : Euc d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Euc d ↦ ‖y‖ ^ q) x := by
  have hsq : ContDiffAt ℝ ∞ (fun y : Euc d ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ (q / 2)) (‖x‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne (pow_pos (norm_pos_iff.mpr hx) 2).ne'
  refine (hpow.comp x hsq).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
  congr 1; push_cast; ring
theorem contDiffAt_radialBarrier {x : Euc d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (radialBarrier d p) x := contDiffAt_norm_rpow_ne (-barrierExp d p) hx
theorem contDiffOn_radialBarrier : ContDiffOn ℝ ∞ (radialBarrier d p) {(0 : Euc d)}ᶜ :=
  fun _ hx ↦ (contDiffAt_radialBarrier hx).contDiffWithinAt
theorem gradient_radialBarrier {x : Euc d} (hx : x ≠ 0) :
    ∇ (radialBarrier d p) x = (-barrierExp d p * ‖x‖ ^ (-barrierExp d p - 2)) • x := by
  apply (InnerProductSpace.toDual ℝ (Euc d)).injective
  rw [toDual_gradient, map_smul]
  have hf := TauCeti.fderiv_norm_rpow_of_ne (-barrierExp d p) hx
  have hfn : radialBarrier d p = fun y ↦ ‖y‖ ^ (-barrierExp d p) :=
    funext (radialBarrier_def d p)
  rw [hfn]
  exact ContinuousLinearMap.ext fun v ↦ by
    have h1 := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L v) hf
    simpa [toDual_apply_apply] using h1
theorem norm_gradient_radialBarrier (hd : 0 < d) (hp : 2 < p) {x : Euc d} (hx : x ≠ 0) :
    ‖∇ (radialBarrier d p) x‖ = barrierExp d p * ‖x‖ ^ (-barrierExp d p - 1) := by
  have ha := barrierExp_pos hd hp; have hnx := norm_pos_iff.mpr hx
  rw [gradient_radialBarrier hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos ha, abs_of_pos (Real.rpow_pos_of_pos hnx _), mul_assoc,
    ← Real.rpow_add_one hnx.ne']; congr 2; ring
theorem gradient_radialBarrier_ne_zero (hd : 0 < d) (hp : 2 < p) {x : Euc d} (hx : x ≠ 0) :
    ∇ (radialBarrier d p) x ≠ 0 := by
  rw [← norm_pos_iff, norm_gradient_radialBarrier hd hp hx]
  exact mul_pos (barrierExp_pos hd hp) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
theorem hessianOperator_radialBarrier {x : Euc d} (hx : x ≠ 0) :
    hessianOperator (radialBarrier d p) x =
      (barrierExp d p * (barrierExp d p + 2) * ‖x‖ ^ (-barrierExp d p - 4)) •
        (innerSL ℝ x).smulRight x +
      (-barrierExp d p * ‖x‖ ^ (-barrierExp d p - 2)) • ContinuousLinearMap.id ℝ (Euc d) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_hessianOperator_left]
  have h2 := TauCeti.iteratedFDeriv_two_norm_rpow_apply (-barrierExp d p) hx v w
  have heq : fderiv ℝ (fderiv ℝ (radialBarrier d p)) x v w =
      iteratedFDeriv ℝ 2 (radialBarrier d p) x ![v, w] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [heq]; change iteratedFDeriv ℝ 2 (fun y : Euc d ↦ ‖y‖ ^ (-barrierExp d p)) x ![v, w] = _
  rw [h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left, real_inner_comm w x,
    real_inner_comm w v]
  ring
theorem normalizedPLaplacian_radialBarrier (hd : 0 < d) (hp : 2 < p) {x : Euc d} (hx : x ≠ 0) :
    normalizedPLaplacian p (radialBarrier d p) x =
      2 * (p - 1) * barrierExp d p * ‖x‖ ^ (-barrierExp d p - 2) := by
  set a := barrierExp d p; have ha := barrierExp_pos hd hp; have hnx := norm_pos_iff.mpr hx
  have hpow : ‖x‖ ^ (-a - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (-a - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hnx]; congr 1; push_cast; ring
  have htr : LinearMap.trace ℝ (Euc d)
      (hessianOperator (radialBarrier d p) x : Euc d →ₗ[ℝ] Euc d) =
      a * (a + 2 - (d : ℝ)) * ‖x‖ ^ (-a - 2) := by
    set b := EuclideanSpace.basisFun (Fin d) ℝ
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hsum : ∀ i : Fin d, ⟪b i, (hessianOperator (radialBarrier d p) x : Euc d →ₗ[ℝ] Euc d)
        (b i)⟫_ℝ = a * (a + 2) * ‖x‖ ^ (-a - 4) * ⟪b i, x⟫_ℝ ^ 2 +
        (-a * ‖x‖ ^ (-a - 2)) := fun i ↦ by
      rw [ContinuousLinearMap.coe_coe, hessianOperator_radialBarrier hx]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, real_inner_comm x (b i)]
      ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination (a * (a + 2)) * hpow
  have he : ‖∇ (radialBarrier d p) x‖⁻¹ • ∇ (radialBarrier d p) x = -(‖x‖⁻¹ • x) := by
    rw [norm_gradient_radialBarrier hd hp hx, gradient_radialBarrier hx, smul_smul, ← neg_smul]
    congr 1
    have hpow1 : ‖x‖ ^ (-a - 2) = ‖x‖ ^ (-a - 1) * ‖x‖⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hnx]; congr 1; ring
    rw [hpow1]; field_simp [ha.ne', (Real.rpow_pos_of_pos hnx _).ne', hnx.ne']; ring
  have hH_dir : ⟪hessianOperator (radialBarrier d p) x (-(‖x‖⁻¹ • x)), -(‖x‖⁻¹ • x)⟫_ℝ =
      a * (a + 1) * ‖x‖ ^ (-a - 2) := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, map_smul, real_inner_smul_left,
      real_inner_smul_right, hessianOperator_radialBarrier hx]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, inner_add_left,
      real_inner_smul_left]
    have hsq : ‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖ ^ 2) = 1 := by field_simp [hnx.ne']
    calc ‖x‖⁻¹ * (‖x‖⁻¹ * (a * (a + 2) * ‖x‖ ^ (-a - 4) * (‖x‖ ^ 2 * ‖x‖ ^ 2) +
            -a * ‖x‖ ^ (-a - 2) * ‖x‖ ^ 2))
        = (a * (a + 2) * (‖x‖ ^ (-a - 4) * ‖x‖ ^ 2) + -a * ‖x‖ ^ (-a - 2)) *
            (‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖ ^ 2)) := by ring
      _ = a * (a + 1) * ‖x‖ ^ (-a - 2) := by rw [hpow, hsq]; ring
  rw [normalizedPLaplacian_def, htr, he, hH_dir]
  have ha_eq : (p - 1) * a = p + (d : ℝ) - 2 := by
    dsimp [a]; rw [barrierExp_def]; field_simp [show p - 1 ≠ 0 by linarith]
  linear_combination (a * ‖x‖ ^ (-a - 2)) * ha_eq
theorem normalizedPLaplacian_radialBarrier_pos (hd : 0 < d) (hp : 2 < p) {x : Euc d}
    (hx : x ≠ 0) : 0 < normalizedPLaplacian p (radialBarrier d p) x := by
  rw [normalizedPLaplacian_radialBarrier hd hp hx]
  exact mul_pos (mul_pos (mul_pos two_pos (by linarith)) (barrierExp_pos hd hp))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
theorem classicalPLaplacian_radialBarrier (hd : 0 < d) (hp : 2 < p) {x : Euc d} (hx : x ≠ 0) :
    classicalPLaplacian p (radialBarrier d p) x =
      2 * (p - 1) * barrierExp d p ^ (p - 1) * ‖x‖ ^ (-(barrierExp d p + 1) * (p - 1) - 1) := by
  set a := barrierExp d p; have ha := barrierExp_pos hd hp; have hnx := norm_pos_iff.mpr hx
  rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p _
      (gradient_radialBarrier_ne_zero hd hp hx),
    norm_gradient_radialBarrier hd hp hx, normalizedPLaplacian_radialBarrier hd hp hx,
    Real.mul_rpow ha.le (Real.rpow_nonneg hnx.le _), ← Real.rpow_mul hnx.le]
  have ha_p : a ^ (p - 2) * a = a ^ (p - 1) := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have hnx_p : ‖x‖ ^ ((-a - 1) * (p - 2)) * ‖x‖ ^ (-a - 2) = ‖x‖ ^ (-(a + 1) * (p - 1) - 1) := by
    rw [← Real.rpow_add hnx]; congr 1; ring
  calc a ^ (p - 2) * ‖x‖ ^ ((-a - 1) * (p - 2)) * (2 * (p - 1) * a * ‖x‖ ^ (-a - 2))
      = 2 * (p - 1) * (a ^ (p - 2) * a) * (‖x‖ ^ ((-a - 1) * (p - 2)) * ‖x‖ ^ (-a - 2)) := by ring
    _ = 2 * (p - 1) * a ^ (p - 1) * ‖x‖ ^ (-(a + 1) * (p - 1) - 1) := by rw [ha_p, hnx_p]
theorem classicalPLaplacian_radialBarrier_pos (hd : 0 < d) (hp : 2 < p) {x : Euc d} (hx : x ≠ 0) :
    0 < classicalPLaplacian p (radialBarrier d p) x := by
  rw [classicalPLaplacian_radialBarrier hd hp hx]
  exact mul_pos (mul_pos (mul_pos two_pos (by linarith))
    (Real.rpow_pos_of_pos (barrierExp_pos hd hp) _))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
end RadialBarrierAPI
/-! ### Section 2: Shifted Radial Barrier and Uniform DPP Subsolution (`main.tex` L1469–1512) -/
section SubsolutionEngine
private def shiftedBarrier (d : ℕ) (p : ℝ) (z₀ : Euc d) (R K c₀ : ℝ) (y : Euc d) : ℝ :=
  K * (radialBarrier d p (y - z₀) - R ^ (-barrierExp d p)) + c₀
private lemma contDiffAt_shiftedBarrier {d : ℕ} {p : ℝ} {z₀ : Euc d} {R K c₀ : ℝ} {y : Euc d}
    (hy : y ≠ z₀) : ContDiffAt ℝ ∞ (shiftedBarrier d p z₀ R K c₀) y :=
  (contDiffAt_const.mul (((contDiffAt_radialBarrier (sub_ne_zero.mpr hy)).comp y
    (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_const)).add contDiffAt_const
private lemma fderiv_shiftedBarrier {d : ℕ} {p : ℝ} {z₀ : Euc d} {R K c₀ : ℝ} {x : Euc d}
    (hx : x ≠ z₀) :
    fderiv ℝ (shiftedBarrier d p z₀ R K c₀) x = K • fderiv ℝ (radialBarrier d p) (x - z₀) := by
  have h1 : HasFDerivAt (fun y : Euc d ↦ radialBarrier d p (y - z₀))
      (fderiv ℝ (radialBarrier d p) (x - z₀)) x := by
    have hf := ((contDiffAt_radialBarrier (p := p) (sub_ne_zero.mpr hx)).differentiableAt
      (by simp)).hasFDerivAt
    have hc := hf.comp x ((hasFDerivAt_id x).sub_const z₀)
    simpa [Function.comp_def] using hc
  exact (((h1.sub_const _).const_mul K).add_const c₀).fderiv
private lemma gradient_shiftedBarrier {d : ℕ} {p : ℝ} {z₀ : Euc d} {R K c₀ : ℝ} {x : Euc d}
    (hx : x ≠ z₀) :
    ∇ (shiftedBarrier d p z₀ R K c₀) x = K • ∇ (radialBarrier d p) (x - z₀) := by
  apply (InnerProductSpace.toDual ℝ (Euc d)).injective
  rw [toDual_gradient, fderiv_shiftedBarrier hx, map_smul, toDual_gradient]
private lemma hessianOperator_shiftedBarrier {d : ℕ} {p : ℝ} {z₀ : Euc d} {R K c₀ : ℝ} {x : Euc d}
    (hx : x ≠ z₀) :
    hessianOperator (shiftedBarrier d p z₀ R K c₀) x =
      K • hessianOperator (radialBarrier d p) (x - z₀) := by
  have hev : fderiv ℝ (shiftedBarrier d p z₀ R K c₀) =ᶠ[𝓝 x]
      fun y ↦ K • fderiv ℝ (radialBarrier d p) (y - z₀) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using fderiv_shiftedBarrier hy
  have hd_f : HasFDerivAt (fun y : Euc d ↦ fderiv ℝ (radialBarrier d p) (y - z₀))
      (fderiv ℝ (fderiv ℝ (radialBarrier d p)) (x - z₀)) x := by
    have hcd : ContDiffAt ℝ 1 (fderiv ℝ (radialBarrier d p)) (x - z₀) :=
      ((contDiffAt_radialBarrier (p := p) (sub_ne_zero.mpr hx)).of_le
        (by decide : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (m := 1) (by decide)
    have hc := (hcd.differentiableAt (by decide)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z₀)
    simpa [Function.comp_def] using hc
  have hfd2 : fderiv ℝ (fderiv ℝ (shiftedBarrier d p z₀ R K c₀)) x =
      K • fderiv ℝ (fderiv ℝ (radialBarrier d p)) (x - z₀) := by
    rw [hev.fderiv_eq]; exact (hd_f.const_smul K).fderiv
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_hessianOperator_left, hfd2, smul_apply, smul_apply, smul_apply, real_inner_smul_left,
    inner_hessianOperator_left, smul_eq_mul]
private lemma normalizedPLaplacian_shiftedBarrier {d : ℕ} (_hd : 0 < d) {p : ℝ} (_hp : 2 < p)
    {z₀ : Euc d} {R K c₀ : ℝ} (hK : 0 < K) {x : Euc d} (hx : x ≠ z₀) :
    normalizedPLaplacian p (shiftedBarrier d p z₀ R K c₀) x =
      K * normalizedPLaplacian p (radialBarrier d p) (x - z₀) := by
  rw [normalizedPLaplacian_def, normalizedPLaplacian_def, hessianOperator_shiftedBarrier hx,
    gradient_shiftedBarrier hx, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hK.le, mul_inv, smul_smul,
    show K⁻¹ * ‖∇ (radialBarrier d p) (x - z₀)‖⁻¹ * K = ‖∇ (radialBarrier d p) (x - z₀)‖⁻¹ by
      field_simp [hK.ne'], smul_apply, real_inner_smul_left]; ring
private lemma classicalPLaplacian_shiftedBarrier {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {z₀ : Euc d} {R K c₀ : ℝ} (hK : 0 < K) {x : Euc d} (hx : x ≠ z₀) :
    classicalPLaplacian p (shiftedBarrier d p z₀ R K c₀) x =
      K ^ (p - 1) * classicalPLaplacian p (radialBarrier d p) (x - z₀) := by
  have hg := gradient_radialBarrier_ne_zero (p := p) hd hp (sub_ne_zero.mpr hx)
  have hg' : ∇ (shiftedBarrier d p z₀ R K c₀) x ≠ 0 := by
    rw [gradient_shiftedBarrier hx]; exact smul_ne_zero hK.ne' hg
  rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p _ hg',
    classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p _ hg,
    gradient_shiftedBarrier hx, norm_smul, Real.norm_of_nonneg hK.le,
    Real.mul_rpow hK.le (norm_nonneg _), normalizedPLaplacian_shiftedBarrier hd hp hK hx]
  have hKp : K ^ (p - 2) * K = K ^ (p - 1) := by
    rw [← Real.rpow_add_one hK.ne']; congr 1; ring
  calc K ^ (p - 2) * ‖∇ (radialBarrier d p) (x - z₀)‖ ^ (p - 2) *
        (K * normalizedPLaplacian p (radialBarrier d p) (x - z₀))
      = (K ^ (p - 2) * K) * (‖∇ (radialBarrier d p) (x - z₀)‖ ^ (p - 2) *
          normalizedPLaplacian p (radialBarrier d p) (x - z₀)) := by ring
    _ = K ^ (p - 1) * _ := by rw [hKp]
private lemma geom_mean_le_arith {a b α c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hc : 0 < c) :
    a ^ α * b ^ (1 - α) ≤ α * c ^ (1 - α) * a + (1 - α) * c ^ (-α) * b := by
  have h := geom_mean_le_csInf_Icc ha hb hα₀ hα₁ hc le_rfl
  simpa [Icc_self] using h
private lemma negCand_le_of_bdd {d : ℕ} {p ε R c B : ℝ} (hp : 2 < p) (hε : 0 < ε) (hc : 0 < c)
    (hR₁ : rPos(p, ε, c) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, c) ≤ R) {φ : Euc d → ℝ}
    {x : Euc d} (hmeas : AEStronglyMeasurable φ (volume.restrict (ball x R)))
    (hB : ∀ y ∈ ball x R, |φ y| ≤ B) : negCand(d, p, ε, φ, x, c) ≤ B := by
  have hr1 : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc _)
  have hr2 : 0 < rTow(p, ε, c) := mul_pos hε (Real.rpow_pos_of_pos hc _)
  have hs1 := ball_subset_ball (x := x) hR₁; have hs2 := ball_subset_ball (x := x) hR₂
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (hs1 (mem_ball_self hr1)))
  have hbb : BddBelow (φ '' ball x rPos(p, ε, c)) :=
    ⟨-B, fun _ ⟨y, hy, h⟩ ↦ h ▸ (abs_le.mp (hB y (hs1 hy))).1⟩
  have hinf : sInf (φ '' ball x rPos(p, ε, c)) ≤ B :=
    (csInf_le hbb (mem_image_of_mem φ (mem_ball_self hr1))).trans
      ((le_abs_self _).trans (hB x (hs1 (mem_ball_self hr1))))
  have hne2 := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp.le) hr2)
  have htow : tugOfWarMean d p rTow(p, ε, c) φ x ≤ B := by
    refine (tugOfWarMean_mono hp.le hr2 (hmeas.mono_set hs2) aestronglyMeasurable_const
      ⟨B, fun y hy ↦ hB y (hs2 hy)⟩ ⟨B, fun _ _ ↦ by rw [abs_of_nonneg hB0]⟩
      fun y hy ↦ (le_abs_self _).trans (hB y (hs2 hy))).trans_eq ?_
    rw [tugOfWarMean_def, hne2.image_const B, csSup_singleton, csInf_singleton,
      setAverage_const (volume_ball_ne_zero x (mul_pos (gammaParam_pos d hp.le) hr2))
        measure_ball_lt_top.ne B]; ring
  nlinarith [alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
private lemma posCand_ge_of_taylor_bounds {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ}
    (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {W₀ f : Euc d → ℝ} {x : Euc d} {Bf g_min L_min C_grad C_tow θ : ℝ}
    (hg_min : 0 < g_min) (hL_min : 0 < L_min) (hC_grad : 0 ≤ C_grad) (hC_tow : 0 ≤ C_tow)
    (hBf0 : 0 ≤ Bf) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hθ_J : signedPower p Bf ≤ θ * signedPower p (Bf + 1))
    (hg_lo : g_min ≤ ‖∇ W₀ x‖) (hLx_lo : L_min ≤ normalizedPLaplacian p W₀ x)
    (hΔ : Bf + 1 ≤ classicalPLaplacian p W₀ x) (hf_le : f x ≤ Bf)
    (hC_grad_le : C_grad * rPos(p, ε, M ε) ≤ (1 - θ) * g_min)
    (hC_tow_le : C_tow * rTow(p, ε, m ε) ≤ (1 - θ) * L_min)
    (hgrad : ∀ c ∈ Icc (m ε) (M ε), -(C_grad * rPos(p, ε, c) ^ 2) ≤
      sSup (W₀ '' ball x rPos(p, ε, c)) - W₀ x - rPos(p, ε, c) * ‖∇ W₀ x‖)
    (htow : ∀ c ∈ Icc (m ε) (M ε), -(C_tow * rTow(p, ε, c) ^ 3) ≤
      tugOfWarMean d p rTow(p, ε, c) W₀ x - W₀ x -
        rTow(p, ε, c) ^ 2 * normalizedPLaplacian p W₀ x) :
    W₀ x + ε ^ 2 * signedPower p (f x) ≤ avgOpPos d p m M ε W₀ x := by
  have hp1 : 1 < p := by linarith only [hp]
  have hα0 := alphaParam_pos hp
  have hα1 := one_sub_alphaParam_pos hp1
  have hgx_ne : ∇ W₀ x ≠ 0 := by rw [← norm_pos_iff]; linarith only [hg_min, hg_lo]
  have hJ_W₀ : signedPower p (Bf + 1) ≤
      ‖∇ W₀ x‖ ^ alphaParam p * normalizedPLaplacian p W₀ x ^ (1 - alphaParam p) := by
    rw [← mul_rpow_one_div_sub_one_eq hp (norm_pos_iff.mpr hgx_ne) (hL_min.le.trans hLx_lo),
      ← classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p W₀ hgx_ne,
      ← signedPower_of_nonneg p (by linarith only [hBf0, hΔ])]
    exact (strictMono_signedPower hp1).monotone hΔ
  have hJ_f : signedPower p (f x) ≤ signedPower p Bf :=
    (strictMono_signedPower hp1).monotone hf_le
  rw [avgOpPos_def]
  refine le_csInf ((nonempty_Icc.mpr hmM).image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc_pos := hm.trans_le hc.1
  set r₁ := rPos(p, ε, c); set r₂ := rTow(p, ε, c)
  have hr₁_pos : 0 < r₁ := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc_pos _)
  have hr₁_le : r₁ ≤ rPos(p, ε, M ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le hc.2 hα1.le) (sq_nonneg ε)
  have hr₂_le : r₂ ≤ rTow(p, ε, m ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hc.1 (by linarith only [hα0])) hε.le
  have he1 := hgrad c hc
  have he2 := htow c hc
  have hr₂_sq : r₂ ^ 2 = ε ^ 2 * c ^ (-alphaParam p) := by
    dsimp [r₂]; rw [mul_pow, ← Real.rpow_natCast (c ^ _) 2, ← Real.rpow_mul hc_pos.le]
    push_cast; ring_nf
  have h1 : θ * ‖∇ W₀ x‖ ≤ ‖∇ W₀ x‖ - C_grad * r₁ := by
    have h1a := (mul_le_mul_of_nonneg_left hr₁_le hC_grad).trans hC_grad_le
    have h1b := mul_le_mul_of_nonneg_left hg_lo (sub_nonneg.mpr hθ_lt.le)
    linarith only [h1a, h1b]
  have h2 : θ * normalizedPLaplacian p W₀ x ≤ normalizedPLaplacian p W₀ x - C_tow * r₂ := by
    have h2a := (mul_le_mul_of_nonneg_left hr₂_le hC_tow).trans hC_tow_le
    have h2b := mul_le_mul_of_nonneg_left hLx_lo (sub_nonneg.mpr hθ_lt.le)
    linarith only [h2a, h2b]
  have hterm1 : r₁ * (θ * ‖∇ W₀ x‖) ≤ sSup (W₀ '' ball x r₁) - W₀ x := by
    have h1' : r₁ * (θ * ‖∇ W₀ x‖) ≤ r₁ * ‖∇ W₀ x‖ - C_grad * r₁ ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hr₁_pos.le).trans_eq (by ring)
    linarith only [he1, h1']
  have hterm2 : r₂ ^ 2 * (θ * normalizedPLaplacian p W₀ x) ≤
      tugOfWarMean d p r₂ W₀ x - W₀ x := by
    have h2' : r₂ ^ 2 * (θ * normalizedPLaplacian p W₀ x) ≤
        r₂ ^ 2 * normalizedPLaplacian p W₀ x - C_tow * r₂ ^ 3 :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg r₂)).trans_eq (by ring)
    linarith only [he2, h2']
  have hgm := geom_mean_le_arith (norm_nonneg (∇ W₀ x)) (hL_min.le.trans hLx_lo) hα0
    (alphaParam_lt_one hp1) hc_pos
  have hcomb : ε ^ 2 * (θ * (alphaParam p * c ^ (1 - alphaParam p) * ‖∇ W₀ x‖ +
      (1 - alphaParam p) * c ^ (-alphaParam p) * normalizedPLaplacian p W₀ x)) ≤
      posCand(d, p, ε, W₀, x, c) - W₀ x := by
    have hsplit : posCand(d, p, ε, W₀, x, c) - W₀ x =
        alphaParam p * (sSup (W₀ '' ball x r₁) - W₀ x) +
          (1 - alphaParam p) * (tugOfWarMean d p r₂ W₀ x - W₀ x) := by ring
    have ha1 := mul_le_mul_of_nonneg_left hterm1 hα0.le
    have ha2 := mul_le_mul_of_nonneg_left hterm2 hα1.le
    rw [hr₂_sq] at ha2; dsimp only [r₁] at ha1
    have h_alg : ε ^ 2 * (θ * (alphaParam p * c ^ (1 - alphaParam p) * ‖∇ W₀ x‖ +
          (1 - alphaParam p) * c ^ (-alphaParam p) * normalizedPLaplacian p W₀ x)) =
        alphaParam p * (ε ^ 2 * c ^ (1 - alphaParam p) * (θ * ‖∇ W₀ x‖)) +
          (1 - alphaParam p) *
            (ε ^ 2 * c ^ (-alphaParam p) * (θ * normalizedPLaplacian p W₀ x)) := by ring
    linarith only [hsplit, ha1, ha2, h_alg]
  have hstep1 := mul_le_mul_of_nonneg_left (hJ_W₀.trans hgm) hθ_pos.le
  have hstep2 := mul_le_mul_of_nonneg_left ((hJ_f.trans hθ_J).trans hstep1) (sq_nonneg ε)
  linarith only [hstep2, hcomb]
private lemma negCand_ge_of_taylor_bounds {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ}
    (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {W₀ : Euc d → ℝ} {x : Euc d} {g_max L_min C_grad C_tow : ℝ}
    (hC_grad : 0 ≤ C_grad) (hg_hi : ‖∇ W₀ x‖ ≤ g_max)
    (hLx_lo : L_min ≤ normalizedPLaplacian p W₀ x)
    (hC_grad_le : C_grad * rPos(p, ε, M ε) ≤ g_max)
    (hC_tow_le : C_tow * rTow(p, ε, m ε) ≤ L_min / 2)
    (hm_dom : alphaParam p * (2 * g_max) * m ε ≤ (1 - alphaParam p) * (L_min / 2))
    (hbdd : BddAbove ((fun c ↦ negCand(d, p, ε, W₀, x, c)) '' Icc (m ε) (M ε)))
    (hgrad : -(C_grad * rPos(p, ε, m ε) ^ 2) ≤
      sInf (W₀ '' ball x rPos(p, ε, m ε)) - W₀ x + rPos(p, ε, m ε) * ‖∇ W₀ x‖)
    (htow : -(C_tow * rTow(p, ε, m ε) ^ 3) ≤
      tugOfWarMean d p rTow(p, ε, m ε) W₀ x - W₀ x -
        rTow(p, ε, m ε) ^ 2 * normalizedPLaplacian p W₀ x) :
    W₀ x ≤ avgOpNeg d p m M ε W₀ x := by
  have hp1 : 1 < p := by linarith only [hp]
  have hα0 := alphaParam_pos hp
  have hα1 := one_sub_alphaParam_pos hp1
  rw [avgOpNeg_def]
  refine le_trans ?_ (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.mpr hmM)))
  set r₁ := rPos(p, ε, m ε); set r₂ := rTow(p, ε, m ε)
  have hr₁_pos : 0 < r₁ := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hm _)
  have hr₁_le : r₁ ≤ rPos(p, ε, M ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hmM hα1.le) (sq_nonneg ε)
  have hr₂_sq : r₂ ^ 2 = ε ^ 2 * (m ε) ^ (-alphaParam p) := by
    dsimp [r₂]; rw [mul_pow, ← Real.rpow_natCast ((m ε) ^ _) 2, ← Real.rpow_mul hm.le]
    push_cast; ring_nf
  have hg_bd : ‖∇ W₀ x‖ + C_grad * r₁ ≤ 2 * g_max := by
    have := (mul_le_mul_of_nonneg_left hr₁_le hC_grad).trans hC_grad_le
    linarith only [hg_hi, this]
  have hL_bd : L_min / 2 ≤ normalizedPLaplacian p W₀ x - C_tow * r₂ := by
    linarith only [hLx_lo, hC_tow_le]
  have hm_pow : (m ε) ^ (1 - alphaParam p) = (m ε) ^ (-alphaParam p) * m ε := by
    rw [← Real.rpow_add_one hm.ne']; congr 1; ring
  have hterm1 : -(r₁ * (2 * g_max)) ≤ sInf (W₀ '' ball x r₁) - W₀ x := by
    have h1' : -(r₁ * (2 * g_max)) ≤ -(r₁ * ‖∇ W₀ x‖) - C_grad * r₁ ^ 2 :=
      (neg_le_neg (mul_le_mul_of_nonneg_left hg_bd hr₁_pos.le)).trans_eq (by ring)
    linarith only [hgrad, h1']
  have hterm2 : r₂ ^ 2 * (L_min / 2) ≤ tugOfWarMean d p r₂ W₀ x - W₀ x := by
    have h2' : r₂ ^ 2 * (L_min / 2) ≤ r₂ ^ 2 * normalizedPLaplacian p W₀ x - C_tow * r₂ ^ 3 :=
      (mul_le_mul_of_nonneg_left hL_bd (sq_nonneg r₂)).trans_eq (by ring)
    linarith only [htow, h2']
  have hsplit : negCand(d, p, ε, W₀, x, m ε) - W₀ x =
      alphaParam p * (sInf (W₀ '' ball x r₁) - W₀ x) +
        (1 - alphaParam p) * (tugOfWarMean d p r₂ W₀ x - W₀ x) := by ring
  have ha1 := mul_le_mul_of_nonneg_left hterm1 hα0.le
  have ha2 := mul_le_mul_of_nonneg_left hterm2 hα1.le
  rw [hr₂_sq] at ha2
  have hnn : 0 ≤ ε ^ 2 * (m ε) ^ (-alphaParam p) *
      ((1 - alphaParam p) * (L_min / 2) - alphaParam p * (2 * g_max) * m ε) :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg hm.le _)) (sub_nonneg.mpr hm_dom)
  have h_alg : alphaParam p * -(r₁ * (2 * g_max)) +
        (1 - alphaParam p) * (ε ^ 2 * m ε ^ (-alphaParam p) * (L_min / 2)) =
      ε ^ 2 * m ε ^ (-alphaParam p) *
        ((1 - alphaParam p) * (L_min / 2) - alphaParam p * (2 * g_max) * m ε) := by
    dsimp only [r₁]; rw [hm_pow]; ring
  dsimp only [r₁, r₂] at hsplit ha1 ha2 h_alg
  linarith only [hsplit, ha1, ha2, hnn, h_alg]
/-- Core uniform radial-barrier subsolution lemma (`main.tex` L1473–1512): if `W_under` is bounded
Borel, `W_under ≤ g` on `Ωᶜ`, and `W_under` coincides with the shifted radial barrier `W₀` on
`ball x ρ_eq` for all `x ∈ Ω` with `Δ_p W₀ ≥ Bf + 1` on `Ω`, then for all sufficiently small `ε`
(under general `(H_T)`), `W_under` is a DPP subsolution for both `avgOpUpper` and `avgOpLower`. -/
private lemma exists_eps_radial_dppSubsol {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    {z₀ : Euc d} {R R_tilde K c₀ Bf ρ_eq : ℝ} (hR : 0 < R) (hRRt : R ≤ R_tilde) (hK : 0 < K)
    (hBf0 : 0 ≤ Bf) (hρ_eq : 0 < ρ_eq)
    (hΩ_ann : ∀ x ∈ Ω, R ≤ dist x z₀ ∧ dist x z₀ ≤ R_tilde)
    {f g W_under : Euc d → ℝ} (hf_bdd : ∀ x ∈ Ω, |f x| ≤ Bf)
    (hΔ : ∀ x ∈ Ω, Bf + 1 ≤ classicalPLaplacian p (shiftedBarrier d p z₀ R K c₀) x)
    (hW_bdry : ∀ x ∈ Ωᶜ, W_under x ≤ g x)
    (hW_eq : ∀ x ∈ Ω, EqOn W_under (shiftedBarrier d p z₀ R K c₀) (ball x ρ_eq)) :
    ∃ ε_bar > 0, ∀ ε ∈ Ioo 0 ε_bar, m ε ≤ M ε ∧
      IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f g W_under ∧
      IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f g W_under := by
  set W₀ := shiftedBarrier d p z₀ R K c₀
  set a := barrierExp d p; have ha := barrierExp_pos hd hp
  have hp1 : 1 < p := by linarith
  have hRt : 0 < R_tilde := hR.trans_le hRRt
  set Kann : Set (Euc d) := {y | (3 / 4 : ℝ) * R ≤ dist y z₀ ∧ dist y z₀ ≤ R_tilde + R / 4}
  have hKann_cpt : IsCompact Kann := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    (isBounded_closedBall.subset fun y hy ↦ mem_closedBall.mpr hy.2)
  have hKann_ne : ∀ y ∈ Kann, y ≠ z₀ := fun y hy h ↦ by
    dsimp [Kann] at hy; rw [h, dist_self] at hy; linarith [hy.1]
  have hball_sub : ∀ x ∈ Ω, ball x (R / 4) ⊆ Kann := fun x hx y hy ↦ by
    obtain ⟨hlo, hhi⟩ := hΩ_ann x hx
    exact ⟨by linarith [dist_triangle x y z₀, dist_comm y x, mem_ball.mp hy],
      by linarith [dist_triangle y x z₀, mem_ball.mp hy]⟩
  have hW₀_cd : ContDiffOn ℝ ∞ W₀ {z₀}ᶜ :=
    fun _ hy ↦ (contDiffAt_shiftedBarrier hy).contDiffWithinAt
  have hKann_sub : Kann ⊆ {z₀}ᶜ := hKann_ne
  obtain ⟨M₂, hM₂⟩ := hKann_cpt.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (hW₀_cd.of_le (by decide : (2 : ℕ∞ω) ≤ ∞))
      isOpen_ne le_rfl).mono hKann_sub)
  obtain ⟨M₃, hM₃⟩ := hKann_cpt.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (hW₀_cd.of_le (by decide : (3 : ℕ∞ω) ≤ ∞))
      isOpen_ne le_rfl).mono hKann_sub)
  obtain ⟨M_H, hM_H⟩ := hKann_cpt.exists_bound_of_continuousOn (f := hessianOperator W₀)
    (fun y hy ↦ ((contDiffAt_shiftedBarrier (hKann_ne y hy)).contDiffAt_hessianOperator
      (m := 0) (by decide)).continuousAt.continuousWithinAt)
  obtain ⟨B_W, hB_W⟩ := hKann_cpt.exists_bound_of_continuousOn
    (hW₀_cd.continuousOn.mono hKann_sub)
  set M₂' := max M₂ 0; set M₃' := max M₃ 0; set M_H' := max M_H 0
  set g_min : ℝ := K * a * R_tilde ^ (-a - 1)
  set g_max : ℝ := K * a * R ^ (-a - 1)
  set L_min : ℝ := K * (2 * (p - 1) * a * R_tilde ^ (-a - 2))
  have hg_min : 0 < g_min := mul_pos (mul_pos hK ha) (Real.rpow_pos_of_pos hRt _)
  have hg_max : 0 < g_max := mul_pos (mul_pos hK ha) (Real.rpow_pos_of_pos hR _)
  have hL_min : 0 < L_min := mul_pos hK (mul_pos (mul_pos (mul_pos two_pos (by linarith)) ha)
    (Real.rpow_pos_of_pos hRt _))
  have hgrad_bd (x : Euc d) (hx : x ∈ Ω) : g_min ≤ ‖∇ W₀ x‖ ∧ ‖∇ W₀ x‖ ≤ g_max := by
    obtain ⟨hlo, hhi⟩ := hΩ_ann x hx
    have hxz : x ≠ z₀ := fun h ↦ by rw [h, dist_self] at hlo; linarith
    have hnorm : ‖∇ W₀ x‖ = K * a * ‖x - z₀‖ ^ (-a - 1) := by
      rw [gradient_shiftedBarrier hxz, norm_smul, Real.norm_of_nonneg hK.le,
        norm_gradient_radialBarrier hd hp (sub_ne_zero.mpr hxz)]; ring
    rw [hnorm]; rw [dist_eq_norm] at hlo hhi
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hR.trans_le hlo) hhi
        (by linarith)) (mul_pos hK ha).le,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR hlo (by linarith))
        (mul_pos hK ha).le⟩
  have hlap_lo (x : Euc d) (hx : x ∈ Ω) : L_min ≤ normalizedPLaplacian p W₀ x := by
    obtain ⟨hlo, hhi⟩ := hΩ_ann x hx
    have hxz : x ≠ z₀ := fun h ↦ by rw [h, dist_self] at hlo; linarith
    rw [normalizedPLaplacian_shiftedBarrier hd hp hK hxz,
      normalizedPLaplacian_radialBarrier hd hp (sub_ne_zero.mpr hxz)]
    rw [dist_eq_norm] at hlo hhi
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hR.trans_le hlo) hhi (by linarith))
      (mul_pos (mul_pos two_pos (by linarith)) ha).le) hK.le
  set γ := gammaParam d p; have hγ : 0 < γ := gammaParam_pos d hp.le
  set r_unif : ℝ := min ((R / 4) / (2 * γ)) (g_min / (2 * γ * (M_H' + 1)))
  have hr_unif : 0 < r_unif := lt_min (by positivity) (by positivity)
  set C_grad : ℝ := (1 / 2 : ℝ) * M₂'
  set C_tow : ℝ := tugOfWarErrorConst d p * (M₃' + M_H' ^ 2 / g_min)
  have hC_grad : 0 ≤ C_grad := by positivity
  have hC_tow : 0 ≤ C_tow := mul_nonneg (tugOfWarErrorConst_pos d hp.le).le (by positivity)
  have hJ_lt : signedPower p Bf < signedPower p (Bf + 1) :=
    strictMono_signedPower hp1 (by linarith)
  have hJ_pos : 0 < signedPower p (Bf + 1) := by
    rw [← signedPower_zero hp1]; exact strictMono_signedPower hp1 (by linarith)
  set θ : ℝ := (1 + signedPower p Bf / signedPower p (Bf + 1)) / 2
  have hθ_lt : θ < 1 := by
    have : signedPower p Bf / signedPower p (Bf + 1) < 1 := (div_lt_one hJ_pos).mpr hJ_lt
    dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by
    have : 0 ≤ signedPower p Bf := by
      rw [← signedPower_zero hp1]; exact (strictMono_signedPower hp1).monotone hBf0
    have : 0 ≤ signedPower p Bf / signedPower p (Bf + 1) := div_nonneg this hJ_pos.le
    dsimp [θ]; linarith
  have hθ_J : signedPower p Bf ≤ θ * signedPower p (Bf + 1) := by
    have : signedPower p Bf / signedPower p (Bf + 1) ≤ θ := by
      have : signedPower p Bf / signedPower p (Bf + 1) < 1 := (div_lt_one hJ_pos).mpr hJ_lt
      dsimp [θ]; linarith
    exact (div_le_iff₀ hJ_pos).mp this
  set R_use : ℝ := min ρ_eq (R / 8)
  have hR_use : 0 < R_use := lt_min hρ_eq (by positivity)
  set δ_grad : ℝ := min R_use (min ((1 - θ) * g_min) g_max / (C_grad + 1))
  set δ_tow : ℝ := min (min r_unif (R_use / γ)) (min ((1 - θ) * L_min) (L_min / 2) / (C_tow + 1))
  set δ_m : ℝ := ((1 - alphaParam p) * (L_min / 2)) / (alphaParam p * (2 * g_max) + 1)
  have hδ_grad : 0 < δ_grad :=
    lt_min hR_use (div_pos (lt_min (mul_pos (by linarith) hg_min) hg_max) (by linarith))
  have hδ_tow : 0 < δ_tow := lt_min (lt_min hr_unif (div_pos hR_use hγ))
    (div_pos (lt_min (mul_pos (by linarith) hL_min) (half_pos hL_min)) (by linarith))
  have hδ_m : 0 < δ_m := div_pos (mul_pos (one_sub_alphaParam_pos hp1) (half_pos hL_min))
    (by nlinarith [alphaParam_pos hp, hg_max])
  have hev := hT.eventually_le.and ((hT.tendsto_step_M.eventually (Iio_mem_nhds hδ_grad)).and
    ((hT.tendsto_step_m.eventually (Iio_mem_nhds hδ_tow)).and
      (hT.tendsto_m.eventually (Iio_mem_nhds hδ_m))))
  obtain ⟨ε_bar, hε_bar, hε_prop⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨ε_bar, hε_bar, fun ε hε ↦ ?_⟩
  have hεδ : dist ε 0 < ε_bar := by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
  obtain ⟨hmM, hstepM, hstepm, hm_lt⟩ := hε_prop hεδ hε.1
  have hm := hT.m_pos hε.1
  have hR₁_use : rPos(p, ε, M ε) ≤ R_use := hstepM.le.trans (min_le_left _ _)
  have hR₂_use : γ * rTow(p, ε, m ε) ≤ R_use := by
    have := mul_le_mul_of_nonneg_left
      (hstepm.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hγ.le
    rwa [mul_div_cancel₀ _ hγ.ne'] at this
  have hR₁_eq : rPos(p, ε, M ε) ≤ ρ_eq := hR₁_use.trans (min_le_left _ _)
  have hR₂_eq : γ * rTow(p, ε, m ε) ≤ ρ_eq := hR₂_use.trans (min_le_left _ _)
  have hR₁_R8 : rPos(p, ε, M ε) < R / 8 :=
    hstepM.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hR₂_unif : rTow(p, ε, m ε) < r_unif :=
    hstepm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hC_grad_le : C_grad * rPos(p, ε, M ε) ≤ min ((1 - θ) * g_min) g_max := by
    have hr_pos : 0 < rPos(p, ε, M ε) :=
      mul_pos (sq_pos_of_pos hε.1) (Real.rpow_pos_of_pos (hm.trans_le hmM) _)
    have h1 := (le_div_iff₀ (show 0 < C_grad + 1 by linarith only [hC_grad])).mp
      (hstepM.le.trans (min_le_right _ _))
    linarith only [h1, hr_pos]
  have hC_tow_le : C_tow * rTow(p, ε, m ε) ≤ min ((1 - θ) * L_min) (L_min / 2) := by
    have hr_pos : 0 < rTow(p, ε, m ε) := mul_pos hε.1 (Real.rpow_pos_of_pos hm _)
    have h1 := (le_div_iff₀ (show 0 < C_tow + 1 by linarith only [hC_tow])).mp
      (hstepm.le.trans (min_le_right _ _))
    linarith only [h1, hr_pos]
  have hm_dom : alphaParam p * (2 * g_max) * m ε ≤ (1 - alphaParam p) * (L_min / 2) := by
    have hden : 0 < alphaParam p * (2 * g_max) + 1 :=
      add_pos (mul_pos (alphaParam_pos hp) (mul_pos two_pos hg_max)) one_pos
    have h1 := (lt_div_iff₀ hden).mp hm_lt
    nlinarith only [h1, hm]
  have hstep (x : Euc d) (hx : x ∈ Ω) :
      W_under x + ε ^ 2 * signedPower p (f x) ≤ avgOpPos d p m M ε W_under x ∧
      W_under x ≤ avgOpNeg d p m M ε W_under x := by
    have hball_R4 : ball x (R / 4) ⊆ Kann := hball_sub x hx
    have hW₀_c3 : ContDiffOn ℝ 3 W₀ (ball x (R / 4)) :=
      (hW₀_cd.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).mono (hball_R4.trans hKann_sub)
    have hW₀_c2 : ContDiffOn ℝ 2 W₀ (ball x (R / 4)) := hW₀_c3.of_le (by norm_num)
    obtain ⟨hg_lo, hg_hi⟩ := hgrad_bd x hx
    have hgx_ne : ∇ W₀ x ≠ 0 := by rw [← norm_pos_iff]; linarith only [hg_min, hg_lo]
    have hLx_lo : L_min ≤ normalizedPLaplacian p W₀ x := hlap_lo x hx
    have hHx_le : ‖hessianOperator W₀ x‖ ≤ M_H' :=
      (hM_H x (hball_R4 (mem_ball_self (by positivity)))).trans (le_max_left _ _)
    have hsup2 : supNormFDeriv 2 W₀ x ((R / 4) / 2) ≤ M₂' := by
      rw [supNormFDeriv_def]
      exact csSup_le ((nonempty_ball.mpr (by positivity)).image _) fun _ ⟨y, hy, h⟩ ↦ h ▸
        (hM₂ y (hball_R4 (ball_subset_ball (by linarith only [hR]) hy))).trans (le_max_left _ _)
    have hRb_ge : r_unif ≤ tugOfWarRadius d p (R / 4) W₀ x := by
      rw [tugOfWarRadius_def]; refine le_min (min_le_left _ _) ?_
      refine (min_le_right _ _).trans ?_
      exact div_le_div₀ (hg_min.le.trans hg_lo) hg_lo (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith only [hHx_le]) (by positivity))
    have hsup3 : supNormFDeriv 3 W₀ x (γ * tugOfWarRadius d p (R / 4) W₀ x) ≤ M₃' := by
      have hRb_pos : 0 < tugOfWarRadius d p (R / 4) W₀ x := hr_unif.trans_le hRb_ge
      have hγRb : γ * tugOfWarRadius d p (R / 4) W₀ x ≤ R / 8 := by
        have hle : tugOfWarRadius d p (R / 4) W₀ x ≤ (R / 4) / (2 * γ) := by
          rw [tugOfWarRadius_def]; exact min_le_left _ _
        have := mul_le_mul_of_nonneg_left hle hγ.le
        rwa [show γ * ((R / 4) / (2 * γ)) = R / 8 by field_simp [hγ.ne']; ring] at this
      rw [supNormFDeriv_def]
      exact csSup_le ((nonempty_ball.mpr (mul_pos hγ hRb_pos)).image _) fun _ ⟨y, hy, h⟩ ↦ h ▸
        (hM₃ y (hball_R4 (ball_subset_ball (by linarith only [hγRb, hR]) hy))).trans
          (le_max_left _ _)
    have hgrad_err {r : ℝ} (hr : r ∈ Ioo 0 (R / 8)) :
        |sSup (W₀ '' ball x r) - W₀ x - r * ‖∇ W₀ x‖| ≤ C_grad * r ^ 2 ∧
        |sInf (W₀ '' ball x r) - W₀ x + r * ‖∇ W₀ x‖| ≤ C_grad * r ^ 2 := by
      have hr' : r ∈ Ioo 0 ((R / 4) / 2) := ⟨hr.1, by linarith only [hr.2]⟩
      have h1 :=
        abs_sup_ball_sub_grad_le_of_contDiffOn_two (by positivity : 0 < R / 4) x hW₀_c2 hr'
      have h2 :=
        abs_inf_ball_sub_grad_le_of_contDiffOn_two (by positivity : 0 < R / 4) x hW₀_c2 hr'
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsup2 (by norm_num)) (sq_nonneg r)),
        h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsup2 (by norm_num)) (sq_nonneg r))⟩
    have htow_err {r : ℝ} (hr : r ∈ Ioo 0 r_unif) :
        |tugOfWarMean d p r W₀ x - W₀ x - r ^ 2 * normalizedPLaplacian p W₀ x| ≤
          C_tow * r ^ 3 := by
      have h1 := abs_tugOfWarMean_sub_le_of_le hd hp.le (by positivity : 0 < R / 4) x hW₀_c3
        hgx_ne ⟨hr.1, hr.2.trans_le hRb_ge⟩
      have hH_div : ‖hessianOperator W₀ x‖ ^ 2 / ‖∇ W₀ x‖ ≤ M_H' ^ 2 / g_min :=
        div_le_div₀ (sq_nonneg M_H') (pow_le_pow_left₀ (norm_nonneg _) hHx_le 2) hg_min hg_lo
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hsup3 hH_div) (tugOfWarErrorConst_pos d hp.le).le) (pow_nonneg hr.1.le 3))
    have hcongr_pos := avgOpPos_congr_ball (d := d) (m := m) (M := M) (x := x) hp hε.1 hm
      hR₁_eq hR₂_eq (hW_eq x hx)
    have hcongr_neg := avgOpNeg_congr_ball (d := d) (m := m) (M := M) (x := x) hp hε.1 hm
      hR₁_eq hR₂_eq (hW_eq x hx)
    have hWx : W_under x = W₀ x := hW_eq x hx (mem_ball_self hρ_eq)
    rw [hWx, hcongr_pos, hcongr_neg]
    have hα1 := one_sub_alphaParam_pos hp1
    constructor
    · refine posCand_ge_of_taylor_bounds hp hε.1 hm hmM hg_min hL_min hC_grad hC_tow hBf0
        hθ_pos hθ_lt hθ_J hg_lo hLx_lo (hΔ x hx) ((le_abs_self _).trans (hf_bdd x hx))
        (hC_grad_le.trans (min_le_left _ _)) (hC_tow_le.trans (min_le_left _ _))
        (fun c hc ↦ ?_) (fun c hc ↦ ?_)
      · have hc_pos := hm.trans_le hc.1
        have hr₁_pos : 0 < rPos(p, ε, c) :=
          mul_pos (sq_pos_of_pos hε.1) (Real.rpow_pos_of_pos hc_pos _)
        have hr₁_le : rPos(p, ε, c) ≤ rPos(p, ε, M ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le hc.2 hα1.le) (sq_nonneg ε)
        exact (abs_le.mp (hgrad_err ⟨hr₁_pos, hr₁_le.trans_lt hR₁_R8⟩).1).1
      · have hc_pos := hm.trans_le hc.1
        have hr₂_pos : 0 < rTow(p, ε, c) := mul_pos hε.1 (Real.rpow_pos_of_pos hc_pos _)
        have hr₂_le : rTow(p, ε, c) ≤ rTow(p, ε, m ε) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hm hc.1 (by linarith [alphaParam_pos hp])) hε.1.le
        exact (abs_le.mp (htow_err ⟨hr₂_pos, hr₂_le.trans_lt hR₂_unif⟩)).1
    · have hbdd_neg : BddAbove ((fun c ↦ negCand(d, p, ε, W₀, x, c)) '' Icc (m ε) (M ε)) := by
        refine ⟨B_W, ?_⟩; rintro _ ⟨c, hc, rfl⟩
        have hc_pos := hm.trans_le hc.1
        have hr1_R4 : rPos(p, ε, c) ≤ R / 4 := (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hc_pos.le hc.2 hα1.le) (sq_nonneg ε)).trans
          (by linarith only [hR₁_R8, hR])
        have hr2_R4 : γ * rTow(p, ε, c) ≤ R / 4 := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hc.1
            (by linarith [alphaParam_pos hp])) hε.1.le) hγ.le).trans
          (hR₂_use.trans ((min_le_right _ _).trans (by linarith only [hR])))
        exact negCand_le_of_bdd hp hε.1 hc_pos hr1_R4 hr2_R4
          (hW₀_c2.continuousOn.aestronglyMeasurable measurableSet_ball)
          fun y hy ↦ by simpa [Real.norm_eq_abs] using hB_W y (hball_R4 hy)
      have hr₁_pos : 0 < rPos(p, ε, m ε) :=
        mul_pos (sq_pos_of_pos hε.1) (Real.rpow_pos_of_pos hm _)
      have hr₂_pos : 0 < rTow(p, ε, m ε) := mul_pos hε.1 (Real.rpow_pos_of_pos hm _)
      have hr₁_le : rPos(p, ε, m ε) ≤ rPos(p, ε, M ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hmM hα1.le) (sq_nonneg ε)
      exact negCand_ge_of_taylor_bounds hp hε.1 hm hmM hC_grad hg_hi hLx_lo
        (hC_grad_le.trans (min_le_right _ _)) (hC_tow_le.trans (min_le_right _ _))
        hm_dom hbdd_neg
        (abs_le.mp (hgrad_err ⟨hr₁_pos, hr₁_le.trans_lt hR₁_R8⟩).2).1
        (abs_le.mp (htow_err ⟨hr₂_pos, hR₂_unif⟩)).1
  rw [isDPPSubsol_def, isDPPSubsol_def]
  refine ⟨hmM, ⟨fun x hx ↦ ?_, hW_bdry⟩, ⟨fun x hx ↦ ?_, hW_bdry⟩⟩
  · rw [avgOpUpper_def]; split_ifs with hfx
    · linarith only [(hstep x hx).1]
    · have hJ0 : signedPower p (f x) ≤ 0 := by
        rw [← signedPower_zero hp1]
        exact (strictMono_signedPower hp1).monotone (le_of_not_ge hfx)
      have hεJ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hJ0
      linarith only [(hstep x hx).2, hεJ]
  · rw [avgOpLower_def]; split_ifs with hfx
    · linarith only [(hstep x hx).1]
    · have hJ0 : signedPower p (f x) ≤ 0 := by
        rw [← signedPower_zero hp1]
        exact (strictMono_signedPower hp1).monotone (not_lt.mp hfx)
      have hεJ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hJ0
      linarith only [(hstep x hx).2, hεJ]
private lemma exists_K_for_pLaplacian {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {R_tilde Bf : ℝ} (hRt : 0 < R_tilde) (hBf0 : 0 ≤ Bf) :
    ∃ K₀ > 0, ∀ K ≥ K₀, ∀ x z₀ : Euc d, x ≠ z₀ → dist x z₀ ≤ R_tilde →
      ∀ R c₀ : ℝ, Bf + 1 ≤ classicalPLaplacian p (shiftedBarrier d p z₀ R K c₀) x := by
  set a := barrierExp d p; have ha := barrierExp_pos hd hp
  set C₀ : ℝ := 2 * (p - 1) * a ^ (p - 1) * R_tilde ^ (-(a + 1) * (p - 1) - 1)
  have hC₀ : 0 < C₀ := mul_pos (mul_pos (mul_pos two_pos (by linarith))
    (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos hRt _)
  set K₀ : ℝ := max 1 (((Bf + 1) / C₀) ^ (1 / (p - 1)))
  refine ⟨K₀, one_pos.trans_le (le_max_left _ _), fun K hK x z₀ hxz hle R c₀ ↦ ?_⟩
  have hK_pos : 0 < K := (one_pos.trans_le (le_max_left _ _)).trans_le hK
  rw [classicalPLaplacian_shiftedBarrier hd hp hK_pos hxz,
    classicalPLaplacian_radialBarrier hd hp (sub_ne_zero.mpr hxz)]
  have hexp : -(a + 1) * (p - 1) - 1 ≤ 0 := by nlinarith
  have hrad : C₀ ≤ 2 * (p - 1) * a ^ (p - 1) * ‖x - z₀‖ ^ (-(a + 1) * (p - 1) - 1) := by
    rw [dist_eq_norm] at hle
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)) hle hexp)
      (mul_pos (mul_pos two_pos (by linarith)) (Real.rpow_pos_of_pos ha _)).le
  have hKp : (Bf + 1) / C₀ ≤ K ^ (p - 1) := by
    have h1 := (le_max_right 1 _).trans hK
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (by linarith) hC₀.le) _) h1
      (by linarith : 0 ≤ p - 1)
    rwa [← Real.rpow_mul (div_nonneg (by linarith) hC₀.le),
      one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one] at h2
  have hmul := mul_le_mul hKp hrad hC₀.le (Real.rpow_nonneg hK_pos.le _)
  rwa [div_mul_cancel₀ _ hC₀.ne'] at hmul
private lemma isBoundedBorel_shiftedBarrier_trunc {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {z₀ : Euc d} {R K c₀ ρ_cut v₀ : ℝ} (hρ : 0 < ρ_cut) :
    IsBoundedBorel (fun y : Euc d ↦
      if ρ_cut < dist y z₀ then shiftedBarrier d p z₀ R K c₀ y else v₀) := by
  set S : Set (Euc d) := {y | ρ_cut < dist y z₀}
  have hS_open : IsOpen S := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hW_cont : ContinuousOn (shiftedBarrier d p z₀ R K c₀) S := fun y hy ↦
    (contDiffAt_shiftedBarrier (fun h ↦ by
      dsimp [S] at hy; rw [h, dist_self] at hy; linarith)).continuousAt.continuousWithinAt
  have hmeas : Measurable (fun y : Euc d ↦
      if ρ_cut < dist y z₀ then shiftedBarrier d p z₀ R K c₀ y else v₀) := by
    have heq :
        (fun y : Euc d ↦ if ρ_cut < dist y z₀ then shiftedBarrier d p z₀ R K c₀ y else v₀) =
        fun y ↦ S.indicator (shiftedBarrier d p z₀ R K c₀) y + Sᶜ.indicator (fun _ ↦ v₀) y := by
      ext y; by_cases hy : ρ_cut < dist y z₀
      · have hyS : y ∈ S := hy; simp [hy, hyS]
      · have hyS : y ∉ S := hy; simp [hy, hyS]
    rw [heq]
    exact (measurable_indicator_of_continuousOn hS_open.measurableSet hW_cont).add
      (measurable_const.indicator hS_open.measurableSet.compl)
  rw [isBoundedBorel_def]
  refine ⟨hmeas, max (|K| * (ρ_cut ^ (-barrierExp d p) + |R ^ (-barrierExp d p)|) + |c₀|) |v₀|,
    fun y ↦ ?_⟩
  split_ifs with hy
  · refine le_trans ?_ (le_max_left _ _)
    dsimp [shiftedBarrier, radialBarrier]
    have hnn : 0 ≤ ‖y - z₀‖ ^ (-barrierExp d p) := Real.rpow_nonneg (norm_nonneg _) _
    have hle : ‖y - z₀‖ ^ (-barrierExp d p) ≤ ρ_cut ^ (-barrierExp d p) :=
      Real.rpow_le_rpow_of_nonpos hρ (by simpa [dist_eq_norm] using hy.le)
        (neg_nonpos.mpr (barrierExp_pos hd hp).le)
    calc |K * (‖y - z₀‖ ^ (-barrierExp d p) - R ^ (-barrierExp d p)) + c₀|
        ≤ |K * (‖y - z₀‖ ^ (-barrierExp d p) - R ^ (-barrierExp d p))| + |c₀| := abs_add_le _ _
      _ = |K| * |‖y - z₀‖ ^ (-barrierExp d p) - R ^ (-barrierExp d p)| + |c₀| := by rw [abs_mul]
      _ ≤ |K| * (|‖y - z₀‖ ^ (-barrierExp d p)| + |R ^ (-barrierExp d p)|) + |c₀| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg K)) le_rfl
      _ ≤ |K| * (ρ_cut ^ (-barrierExp d p) + |R ^ (-barrierExp d p)|) + |c₀| := by
          rw [abs_of_nonneg hnn]
          exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl)
            (abs_nonneg K)) le_rfl
  · exact le_max_right _ _
private lemma isBoundedBorel_min {d : ℕ} {u v : Euc d → ℝ} (hu : IsBoundedBorel u)
    (hv : IsBoundedBorel v) : IsBoundedBorel (fun y ↦ min (u y) (v y)) := by
  rw [isBoundedBorel_def]
  refine ⟨hu.measurable.min hv.measurable, max hu.bdd.choose hv.bdd.choose, fun y ↦ ?_⟩
  rcases le_total (u y) (v y) with h | h
  · rw [min_eq_left h]; exact (hu.bdd.choose_spec y).trans (le_max_left _ _)
  · rw [min_eq_right h]; exact (hv.bdd.choose_spec y).trans (le_max_right _ _)
end SubsolutionEngine
/-! ### Section 3: Lemma 4.5 — Uniform $L^\infty$ Bound and Boundary Estimates
(`main.tex` L1451–1526) -/
section Lemma4_5
/-- **Lemma 4.5 (Uniform $L^\infty$ bound, upper operator)** (`\label{lem:unifBarr+boundaryesti}`,
`main.tex` L1451–1456): holds on any bounded set $\Omega$ without `(A_Ω)`. -/
theorem dpp_uniform_bound_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hbddΩ : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ ε₀ > 0, ∃ T : ℝ, 0 < T ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : Euc d → ℝ, IsBoundedBorel u →
      IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u → ∀ x : Euc d, |u x| ≤ T := by
  obtain ⟨R₀, hR₀⟩ := hbddΩ.subset_ball 0
  set R₁ : ℝ := max R₀ 1; have hR₁ : 1 ≤ R₁ := le_max_right _ _
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  set z₀ : Euc d := (R₁ + 2) • e₀
  have hz₀_norm : ‖z₀‖ = R₁ + 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one]
  set R_tilde : ℝ := 2 * R₁ + 2
  have hΩ_ann : ∀ x ∈ Ω, (2 : ℝ) ≤ dist x z₀ ∧ dist x z₀ ≤ R_tilde := fun x hx ↦ by
    have hx_lt : ‖x‖ < R₁ := (mem_ball_zero_iff.mp (hR₀ hx)).trans_le (le_max_left _ _)
    rw [dist_eq_norm]
    exact ⟨by linarith [norm_sub_norm_le z₀ x, norm_sub_rev z₀ x, hz₀_norm],
      by linarith [norm_sub_le x z₀, hz₀_norm]⟩
  obtain ⟨Bf, hBf⟩ := hf_bdd; obtain ⟨Bg, hBg⟩ := hg_bdd
  set Bf' := max Bf 0; set Bg' := max Bg 0
  obtain ⟨K, hK, hK_Δ⟩ := exists_K_for_pLaplacian hd hp (show 0 < R_tilde by linarith)
    (le_max_right Bf 0)
  set W₀ := shiftedBarrier d p z₀ 1 K (-Bg')
  set W_under : Euc d → ℝ := fun y ↦ if (3 / 2 : ℝ) < dist y z₀ then W₀ y else -Bg'
  have hW_bb : IsBoundedBorel W_under :=
    isBoundedBorel_shiftedBarrier_trunc hd hp (by norm_num : (0 : ℝ) < 3 / 2)
  have hW_le : ∀ y : Euc d, W_under y ≤ -Bg' := fun y ↦ by
    dsimp [W_under]; split_ifs with hy
    · dsimp [W₀, shiftedBarrier, radialBarrier]
      have hle : ‖y - z₀‖ ^ (-barrierExp d p) ≤ (1 : ℝ) ^ (-barrierExp d p) :=
        Real.rpow_le_rpow_of_nonpos one_pos (by rw [← dist_eq_norm]; linarith)
          (neg_nonpos.mpr (barrierExp_pos hd hp).le)
      nlinarith
    · exact le_rfl
  have hW_eq : ∀ x ∈ Ω, EqOn W_under W₀ (ball x (1 / 2)) := fun x hx y hy ↦ by
    have hdy : (3 / 2 : ℝ) < dist y z₀ := by
      linarith [(hΩ_ann x hx).1, dist_triangle x y z₀, dist_comm y x, mem_ball.mp hy]
    dsimp [W_under]; rw [ite_eq_left hdy]
  have hΔ : ∀ x ∈ Ω, Bf' + 1 ≤ classicalPLaplacian p W₀ x := fun x hx ↦
    hK_Δ K le_rfl x z₀ (fun h ↦ by have := (hΩ_ann x hx).1; rw [h, dist_self] at this; linarith)
      (hΩ_ann x hx).2 1 (-Bg')
  have hΩ_ann1 : ∀ x ∈ Ω, (1 : ℝ) ≤ dist x z₀ ∧ dist x z₀ ≤ R_tilde := fun x hx ↦
    ⟨by linarith [(hΩ_ann x hx).1], (hΩ_ann x hx).2⟩
  obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_eps_radial_dppSubsol hd hp hT one_pos
    (by linarith : 1 ≤ R_tilde) hK (le_max_right Bf 0) (by norm_num : (0 : ℝ) < 1 / 2) hΩ_ann1
    (f := f) (g := g) (fun x hx ↦ (hBf x hx).trans (le_max_left _ _)) hΔ
    (fun x hx ↦ (hW_le x).trans (by linarith [(abs_le.mp (hBg x hx)).1, le_max_left Bg 0]))
    hW_eq
  obtain ⟨ε₂, hε₂, hsub₂⟩ := exists_eps_radial_dppSubsol hd hp hT one_pos
    (by linarith : 1 ≤ R_tilde) hK (le_max_right Bf 0) (by norm_num : (0 : ℝ) < 1 / 2) hΩ_ann1
    (f := -f) (g := -g)
    (fun x hx ↦ by rw [Pi.neg_apply, abs_neg]; exact (hBf x hx).trans (le_max_left _ _)) hΔ
    (fun x hx ↦ (hW_le x).trans (by
      simp only [Pi.neg_apply]; linarith [(abs_le.mp (hBg x hx)).2, le_max_left Bg 0])) hW_eq
  obtain ⟨BW, hBW⟩ := hW_bb.bdd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max BW 1, one_pos.trans_le (le_max_right _ _),
    fun ε hε u hu hsol x ↦ ?_⟩
  have hε1 : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε2 : ε ∈ Ioo 0 ε₂ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hmM, hsu1, _⟩ := hsub₁ ε hε1
  obtain ⟨_, _, hsl2⟩ := hsub₂ ε hε2
  have hlo : W_under x ≤ u x := dpp_comparison_upper hd hp hbddΩ hε.1 (hT.m_pos hε.1) hmM
    hu hW_bb (isDPPSol_iff.mp hsol).2 hsu1 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x
  have hhi : W_under x ≤ -u x := dpp_comparison_lower hd hp hbddΩ hε.1 (hT.m_pos hε.1) hmM
    hu.neg hW_bb (isDPPSol_iff.mp ((isDPPSol_avgOpLower_neg_iff (by linarith)).mpr hsol)).2 hsl2
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x
  have hW_bd := abs_le.mp ((hBW x).trans (le_max_left BW 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- **Lemma 4.5 (Uniform $L^\infty$ bound, lower operator)** (`\label{lem:unifBarr+boundaryesti}`,
`main.tex` L1451–1456): holds on any bounded set $\Omega$ without `(A_Ω)`. -/
theorem dpp_uniform_bound_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hbddΩ : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ ε₀ > 0, ∃ T : ℝ, 0 < T ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : Euc d → ℝ, IsBoundedBorel u →
      IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u → ∀ x : Euc d, |u x| ≤ T := by
  obtain ⟨ε₀, hε₀, T, hTpos, hbd⟩ := dpp_uniform_bound_upper hd hp hT hbddΩ (f := -f) (g := -g)
    (hf_bdd.imp fun _ h x hx ↦ by simpa using h x hx)
    (hg_bdd.imp fun _ h x hx ↦ by simpa using h x hx)
  refine ⟨ε₀, hε₀, T, hTpos, fun ε hε u hu hsol x ↦ ?_⟩
  simpa using hbd ε hε (-u) hu.neg ((isDPPSol_avgOpUpper_neg_iff (by linarith)).mpr hsol) x
/-- One-sided lower boundary `ε`-`δ` estimate under `(A_Ω)` (`main.tex` L1469–1520). -/
private lemma dpp_boundary_lower_eps_delta {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε_bar > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 ε_bar, ∀ u : Euc d → ℝ, IsBoundedBorel u →
      (IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u ∨
        IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u) →
      ∀ y ∈ ball x₀ δ, g x₀ - η ≤ u y := by
  classical
  obtain ⟨hΩ_open, hbddΩ, R, hR, hext⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  obtain ⟨z₀, _, hz₀⟩ := hext x₀ hx₀
  have hx₀_notΩ : x₀ ∉ Ω := by
    have := hx₀.2; rwa [hΩ_open.interior_eq] at this
  have hx₀_c : x₀ ∈ Ωᶜ := hx₀_notΩ
  have hx₀_mem : x₀ ∈ closedBall z₀ R ∩ closure Ω := by rw [hz₀]; exact mem_singleton x₀
  have hx₀_dist : dist x₀ z₀ = R := by
    refine le_antisymm (mem_closedBall.mp hx₀_mem.1) ?_
    by_contra! hlt
    obtain ⟨x, hxb, hxΩ⟩ := mem_closure_iff.mp hx₀.1 (ball z₀ R) isOpen_ball hlt
    have hx_eq : x = x₀ := by
      have : x ∈ closedBall z₀ R ∩ closure Ω := ⟨ball_subset_closedBall hxb, subset_closure hxΩ⟩
      rwa [hz₀, mem_singleton_iff] at this
    exact hx₀_notΩ (hx_eq ▸ hxΩ)
  have hΩ_gt : ∀ x ∈ Ω, R < dist x z₀ := fun x hx ↦ by
    by_contra! hle
    have : x ∈ closedBall z₀ R ∩ closure Ω := ⟨mem_closedBall.mpr hle, subset_closure hx⟩
    rw [hz₀, mem_singleton_iff] at this
    exact hx₀_notΩ (this ▸ hx)
  obtain ⟨Bf, hBf⟩ := hbddΩ.isCompact_closure.exists_bound_of_continuousOn hf_cont
  obtain ⟨Bg, hBg⟩ := hg_bdd
  set Bf' := max Bf 0; set Bg' := max Bg 0
  obtain ⟨R_t0, hR_t0⟩ := hbddΩ.subset_ball z₀
  set R_tilde : ℝ := max R_t0 (R + 1)
  have hΩ_ann : ∀ x ∈ Ω, R ≤ dist x z₀ ∧ dist x z₀ ≤ R_tilde := fun x hx ↦
    ⟨(hΩ_gt x hx).le, (mem_ball.mp (hR_t0 hx)).le.trans (le_max_left _ _)⟩
  obtain ⟨r₀, hr₀, hr₀_g⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀_c) (η / 4) (by positivity)
  -- Compact gap on `S = closure Ω \ ball x₀ (r₀ / 2)`
  set S : Set (Euc d) := closure Ω \ ball x₀ (r₀ / 2)
  have hS_gt : ∀ x ∈ S, R < dist x z₀ := fun x hx ↦ by
    by_contra! hle
    have : x ∈ closedBall z₀ R ∩ closure Ω := ⟨mem_closedBall.mpr hle, hx.1⟩
    rw [hz₀, mem_singleton_iff] at this
    exact hx.2 (this ▸ mem_ball_self (half_pos hr₀))
  have hgap : ∃ δ_gap > 0, ∀ x ∈ S, R + δ_gap ≤ dist x z₀ := by
    by_cases hSne : S.Nonempty
    · have hS_cpt : IsCompact S := hbddΩ.isCompact_closure.diff isOpen_ball
      obtain ⟨xm, hxm, hmin⟩ := hS_cpt.exists_isMinOn (f := fun x : Euc d ↦ dist x z₀) hSne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist xm z₀ - R, sub_pos.mpr (hS_gt xm hxm), fun x hx ↦ by
        have hle : dist xm z₀ ≤ dist x z₀ := hmin hx; linarith⟩
    · exact ⟨1, one_pos, fun x hx ↦ (hSne ⟨x, hx⟩).elim⟩
  obtain ⟨δ_gap, hδ_gap, hS_gap⟩ := hgap
  -- Choose `K` large enough for `Δ_p W₀ ≥ Bf' + 1` and exterior clamping
  set a := barrierExp d p; have ha := barrierExp_pos hd hp
  have hR_tilde : 0 < R_tilde := by linarith [le_max_right R_t0 (R + 1)]
  obtain ⟨K₀, hK₀, hK₀_Δ⟩ := exists_K_for_pLaplacian hd hp hR_tilde (le_max_right Bf 0)
  set gap_diff : ℝ := R ^ (-a) - (R + δ_gap / 2) ^ (-a)
  have hgap_diff : 0 < gap_diff := sub_pos.mpr <|
    Real.rpow_lt_rpow_of_neg hR (by linarith) (neg_lt_zero.mpr ha)
  set K : ℝ := max K₀ ((|g x₀| + η / 2 + Bg' + 1) / gap_diff)
  have hK_pos : 0 < K := hK₀.trans_le (le_max_left _ _)
  set W₀ := shiftedBarrier d p z₀ R K (g x₀ - η / 2)
  have hW₀_far : ∀ y : Euc d, R + δ_gap / 2 ≤ dist y z₀ → W₀ y ≤ -Bg' := fun y hy ↦ by
    dsimp [W₀, shiftedBarrier, radialBarrier]
    have hpow : ‖y - z₀‖ ^ (-a) ≤ (R + δ_gap / 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by simpa [dist_eq_norm] using hy)
        (neg_nonpos.mpr ha.le)
    have hK_ge : |g x₀| + η / 2 + Bg' + 1 ≤ K * gap_diff :=
      (div_le_iff₀ hgap_diff).mp (le_max_right _ _)
    have hgx_le : g x₀ ≤ |g x₀| := le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left (show ‖y - z₀‖ ^ (-a) - R ^ (-a) ≤ -gap_diff by
      dsimp [gap_diff]; linarith) hK_pos.le]
  -- Continuity of `t ↦ K * (t ^ (-a) - R ^ (-a))` at `R` for near-boundary exterior points
  have hcont_rad : ContinuousAt (fun t : ℝ ↦ K * (t ^ (-a) - R ^ (-a))) R :=
    continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inl hR.ne')).sub continuousAt_const)
  obtain ⟨ρ₁', hρ₁', hρ₁'_lt⟩ := Metric.continuousAt_iff.mp hcont_rad (η / 4) (by positivity)
  set ρ₁ : ℝ := min (min (ρ₁' / 2) (R / 2)) (r₀ / 2)
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min (half_pos hρ₁') (half_pos hR)) (half_pos hr₀)
  have hW₀_near : ∀ y : Euc d, R - ρ₁ ≤ dist y z₀ → W₀ y ≤ g x₀ - η / 4 := fun y hy ↦ by
    dsimp [W₀, shiftedBarrier, radialBarrier]
    rcases le_or_gt R (dist y z₀) with hge | hlt
    · have hpow : ‖y - z₀‖ ^ (-a) ≤ R ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hR (by simpa [dist_eq_norm] using hge) (neg_nonpos.mpr ha.le)
      nlinarith
    · have hdist : dist (dist y z₀) R < ρ₁' := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
        have : ρ₁ ≤ ρ₁' / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hval := hρ₁'_lt hdist
      simp only [sub_self, mul_zero, Real.dist_eq, sub_zero] at hval
      rw [← dist_eq_norm]; linarith [(abs_lt.mp hval).2]
  -- Define clamped bounded Borel subsolution `W_under`
  set W_trunc : Euc d → ℝ := fun y ↦ if R / 2 < dist y z₀ then W₀ y else -Bg' - 1
  set W_under : Euc d → ℝ :=
    fun y ↦ if y ∈ Ω then W_trunc y else min (W_trunc y) (Ωᶜ.indicator g y)
  have hW_trunc_bb : IsBoundedBorel W_trunc :=
    isBoundedBorel_shiftedBarrier_trunc hd hp (half_pos hR)
  have hW_under_bb : IsBoundedBorel W_under := hW_trunc_bb.ite hΩ_open.measurableSet
    (isBoundedBorel_min hW_trunc_bb
      (isBoundedBorel_indicator_of_continuousOn hΩ_open.measurableSet.compl hg_cont ⟨Bg, hBg⟩))
  have hW_bdry : ∀ y ∈ Ωᶜ, W_under y ≤ g y := fun y hy ↦ by
    dsimp [W_under]; rw [ite_eq_right hy, indicator_of_mem hy]; exact min_le_right _ _
  set ρ_eq : ℝ := min (min (ρ₁ / 2) (r₀ / 2)) (min (δ_gap / 2) (R / 4))
  have hρ_eq : 0 < ρ_eq :=
    lt_min (lt_min (half_pos hρ₁) (half_pos hr₀)) (lt_min (half_pos hδ_gap) (by positivity))
  have hW_eq : ∀ x ∈ Ω, EqOn W_under W₀ (ball x ρ_eq) := fun x hx y hy ↦ by
    have hdy_lo : R - ρ₁ ≤ dist y z₀ := by
      have : ρ_eq ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hΩ_gt x hx, dist_triangle x y z₀, dist_comm y x, mem_ball.mp hy]
    have hdy_R2 : R / 2 < dist y z₀ := by
      have : ρ₁ ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have : ρ_eq ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hΩ_gt x hx, dist_triangle x y z₀, dist_comm y x, mem_ball.mp hy]
    have hWt_eq : W_trunc y = W₀ y := by dsimp [W_trunc]; rw [ite_eq_left hdy_R2]
    dsimp [W_under]; split_ifs with hyΩ
    · exact hWt_eq
    · rw [hWt_eq, indicator_of_mem hyΩ, min_eq_left_iff]
      by_cases hyb : dist y x₀ < r₀
      · have hg_near := hr₀_g hyΩ hyb
        rw [Real.dist_eq] at hg_near
        linarith [hW₀_near y hdy_lo, (abs_lt.mp hg_near).1]
      · have hxS : x ∈ S := by
          refine ⟨subset_closure hx, fun hxb ↦ hyb ?_⟩
          have : ρ_eq ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith [dist_triangle y x x₀, mem_ball.mp hy, mem_ball.mp hxb]
        have hdy_far : R + δ_gap / 2 ≤ dist y z₀ := by
          have : ρ_eq ≤ δ_gap / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hS_gap x hxS, dist_triangle x y z₀, dist_comm y x, mem_ball.mp hy]
        exact (hW₀_far y hdy_far).trans
          (by linarith [(abs_le.mp (hBg y hyΩ)).1, le_max_left Bg 0])
  have hΔ : ∀ x ∈ Ω, Bf' + 1 ≤ classicalPLaplacian p W₀ x := fun x hx ↦
    hK₀_Δ K (le_max_left _ _) x z₀
      (fun h ↦ by have := hΩ_gt x hx; rw [h, dist_self] at this; linarith)
      (hΩ_ann x hx).2 R (g x₀ - η / 2)
  obtain ⟨ε_bar, hε_bar, hsub⟩ := exists_eps_radial_dppSubsol hd hp hT hR
    (by linarith [le_max_right R_t0 (R + 1)] : R ≤ R_tilde) hK_pos (le_max_right Bf 0) hρ_eq
    hΩ_ann (f := f) (g := g)
    (fun x hx ↦ by
      rw [← Real.norm_eq_abs]
      exact (hBf x (subset_closure hx)).trans (le_max_left Bf 0))
    hΔ hW_bdry hW_eq
  -- Continuity of `W₀` at `x₀`
  have hx₀_ne : x₀ ≠ z₀ := fun h ↦ by rw [h, dist_self] at hx₀_dist; linarith
  have hW₀_x₀ : W₀ x₀ = g x₀ - η / 2 := by
    dsimp [W₀, shiftedBarrier, radialBarrier]; rw [← dist_eq_norm, hx₀_dist]; ring
  obtain ⟨δ₁, hδ₁, hδ₁_W⟩ := Metric.continuousAt_iff.mp
    (contDiffAt_shiftedBarrier (p := p) (R := R) (K := K)
      (c₀ := g x₀ - η / 2) hx₀_ne).continuousAt
    (η / 2) (half_pos hη)
  refine ⟨ε_bar, hε_bar, min δ₁ r₀, lt_min hδ₁ hr₀, fun ε hε u hu hsol y hy ↦ ?_⟩
  obtain ⟨hmM, hsu, hsl⟩ := hsub ε hε
  by_cases hyΩ : y ∈ Ω
  · have hW_le_u : W_under y ≤ u y := hsol.elim
      (fun h ↦ dpp_comparison_upper hd hp hbddΩ hε.1 (hT.m_pos hε.1) hmM hu hW_under_bb
        (isDPPSol_iff.mp h).2 hsu (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) y)
      (fun h ↦ dpp_comparison_lower hd hp hbddΩ hε.1 (hT.m_pos hε.1) hmM hu hW_under_bb
        (isDPPSol_iff.mp h).2 hsl (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) y)
    have hWy_eq : W_under y = W₀ y := by
      dsimp [W_under, W_trunc]; rw [ite_eq_left hyΩ, ite_eq_left (by linarith [hΩ_gt y hyΩ])]
    have hW_gt : dist (W₀ y) (W₀ x₀) < η / 2 :=
      hδ₁_W ((mem_ball.mp hy).trans_le (min_le_left _ _))
    rw [Real.dist_eq, hW₀_x₀] at hW_gt
    linarith [(abs_lt.mp hW_gt).1]
  · have huy : u y = g y := hsol.elim
      (fun h ↦ by rw [isDPPSol_def] at h; exact h.2 y hyΩ)
      (fun h ↦ by rw [isDPPSol_def] at h; exact h.2 y hyΩ)
    have hg_near := hr₀_g hyΩ ((mem_ball.mp hy).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hg_near
    linarith [(abs_lt.mp hg_near).1]
/-- **Lemma 4.5 (Explicit `ε`-`δ` boundary estimate, upper operator)**
(`\label{lem:unifBarr+boundaryesti}`, `main.tex` L1458–1526). -/
theorem dpp_boundary_eps_delta_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε_bar > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 ε_bar, ∀ u : Euc d → ℝ, IsBoundedBorel u →
      IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u →
      ∀ y ∈ ball x₀ δ, g x₀ - η ≤ u y ∧ u y ≤ g x₀ + η := by
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, hlo⟩ :=
    dpp_boundary_lower_eps_delta hd hp hT hΩ hf_cont hg_cont hg_bdd hx₀ hη
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, hhi⟩ := dpp_boundary_lower_eps_delta hd hp hT hΩ hf_cont.neg
    hg_cont.neg (hg_bdd.imp fun _ h x hx ↦ by simpa using h x hx) hx₀ hη
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε u hu hsol y hy ↦ ?_⟩
  have h1 := hlo ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ u hu (Or.inl hsol) y
    (ball_subset_ball (min_le_left _ _) hy)
  have h2 := hhi ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (-u) hu.neg
    (Or.inr ((isDPPSol_avgOpLower_neg_iff (by linarith)).mpr hsol)) y
    (ball_subset_ball (min_le_right _ _) hy)
  simp only [Pi.neg_apply] at h2
  exact ⟨h1, by linarith⟩
/-- **Lemma 4.5 (Explicit `ε`-`δ` boundary estimate, lower operator)**
(`\label{lem:unifBarr+boundaryesti}`, `main.tex` L1458–1526). -/
theorem dpp_boundary_eps_delta_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε_bar > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 ε_bar, ∀ u : Euc d → ℝ, IsBoundedBorel u →
      IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u →
      ∀ y ∈ ball x₀ δ, g x₀ - η ≤ u y ∧ u y ≤ g x₀ + η := by
  obtain ⟨ε_bar, hε_bar, δ, hδ, hbd⟩ := dpp_boundary_eps_delta_upper hd hp hT hΩ hf_cont.neg
    hg_cont.neg (hg_bdd.imp fun _ h x hx ↦ by simpa using h x hx) hx₀ hη
  refine ⟨ε_bar, hε_bar, δ, hδ, fun ε hε u hu hsol y hy ↦ ?_⟩
  have h := hbd ε hε (-u) hu.neg ((isDPPSol_avgOpUpper_neg_iff (by linarith)).mpr hsol) y hy
  simp only [Pi.neg_apply] at h
  exact ⟨by linarith, by linarith⟩
private lemma tendsto_of_eps_delta {d : ℕ} {u : ℝ → Euc d → ℝ} {x₀ : Euc d} {L : ℝ}
    (h : ∀ η > 0, ∃ ε_bar > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 ε_bar, ∀ y ∈ ball x₀ δ,
      L - η ≤ u ε y ∧ u ε y ≤ L + η) :
    Tendsto (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε_bar, hε_bar, δ, hδ, hbd⟩ := h (η / 2) (half_pos hη)
  rw [Filter.eventually_prod_iff]
  refine ⟨fun ε ↦ ε ∈ Ioo 0 ε_bar, Ioo_mem_nhdsGT hε_bar, fun y ↦ y ∈ ball x₀ δ,
    ball_mem_nhds x₀ hδ, @fun ε hε y hy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd ε hε y hy
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
/-- **Lemma 4.5 (Joint boundary convergence, upper operator)**
(`\label{lem:unifBarr+boundaryesti}`). -/
theorem dpp_boundary_tendsto_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    Tendsto (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (g x₀)) := by
  obtain ⟨ε₀, hε₀, hu₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu)
  refine tendsto_of_eps_delta fun η hη ↦ ?_
  obtain ⟨ε_bar, hε_bar, δ, hδ, hbd⟩ :=
    dpp_boundary_eps_delta_upper hd hp hT hΩ hf_cont hg_cont hg_bdd hx₀ hη
  refine ⟨min ε₀ ε_bar, lt_min hε₀ hε_bar, δ, hδ, fun ε hε y hy ↦ ?_⟩
  have hε0 : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _)
  obtain ⟨hbb, hsol⟩ := hu₀ hε0 hε.1
  exact hbd ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (u ε) hbb hsol y hy
/-- **Lemma 4.5 (Joint boundary convergence, lower operator)**
(`\label{lem:unifBarr+boundaryesti}`). -/
theorem dpp_boundary_tendsto_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    Tendsto (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) (𝓝 (g x₀)) := by
  obtain ⟨ε₀, hε₀, hu₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu)
  refine tendsto_of_eps_delta fun η hη ↦ ?_
  obtain ⟨ε_bar, hε_bar, δ, hδ, hbd⟩ :=
    dpp_boundary_eps_delta_lower hd hp hT hΩ hf_cont hg_cont hg_bdd hx₀ hη
  refine ⟨min ε₀ ε_bar, lt_min hε₀ hε_bar, δ, hδ, fun ε hε y hy ↦ ?_⟩
  have hε0 : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _)
  obtain ⟨hbb, hsol⟩ := hu₀ hε0 hε.1
  exact hbd ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (u ε) hbb hsol y hy
/-- **Lemma 4.5 (`limsup` boundary estimate, upper operator)** (`main.tex` L1460). -/
theorem dpp_boundary_limsup_le_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.limsup (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) ≤ g x₀ :=
  (dpp_boundary_tendsto_upper hd hp hT hΩ hf_cont hg_cont hg_bdd hu hx₀).limsup_eq.le
/-- **Lemma 4.5 (`liminf` boundary estimate, upper operator)** (`main.tex` L1460). -/
theorem dpp_boundary_le_liminf_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    g x₀ ≤ Filter.liminf (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) :=
  (dpp_boundary_tendsto_upper hd hp hT hΩ hf_cont hg_cont hg_bdd hu hx₀).liminf_eq.ge
/-- **Lemma 4.5 (`limsup` boundary estimate, lower operator)** (`main.tex` L1460). -/
theorem dpp_boundary_limsup_le_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    Filter.limsup (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) ≤ g x₀ :=
  (dpp_boundary_tendsto_lower hd hp hT hΩ hf_cont hg_cont hg_bdd hu hx₀).limsup_eq.le
/-- **Lemma 4.5 (`liminf` boundary estimate, lower operator)** (`main.tex` L1460). -/
theorem dpp_boundary_le_liminf_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ frontier Ω) :
    g x₀ ≤ Filter.liminf (fun q : ℝ × Euc d ↦ u q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀) :=
  (dpp_boundary_tendsto_lower hd hp hT hΩ hf_cont hg_cont hg_bdd hu hx₀).liminf_eq.ge
end Lemma4_5
/-! ### Section 4: Counterexamples for Missing Hypotheses -/
section Counterexamples
/-- **Punctured ball violates `(A_Ω)`**: for every dimension $d \ge 1$, the punctured unit ball
$B_1(0) \setminus \{0\}$ fails the uniform exterior ball condition `HasUniformExteriorBall`. -/
theorem not_hasUniformExteriorBall_punctured_ball {d : ℕ} (hd : 0 < d) :
    ¬ HasUniformExteriorBall (ball (0 : Euc d) 1 \ {0}) := by
  set Ω : Set (Euc d) := ball (0 : Euc d) 1 \ {0}
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have h0_cl : (0 : Euc d) ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro r hr
    set t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
    refine ⟨t • e₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact (min_le_right _ _).trans_lt (by norm_num)
    · intro h0; have := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one, norm_zero] at this
      linarith
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hΩ_open : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have h0_fr : (0 : Euc d) ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]; exact ⟨h0_cl, fun h ↦ h.2 rfl⟩
  intro hA
  obtain ⟨_, _, R, hR, hext⟩ := (hasUniformExteriorBall_def Ω).mp hA
  obtain ⟨z₀, _, hz₀⟩ := hext 0 h0_fr
  have h0_mem : (0 : Euc d) ∈ closedBall z₀ R := by
    have : (0 : Euc d) ∈ closedBall z₀ R ∩ closure Ω := by rw [hz₀]; exact mem_singleton 0
    exact this.1
  rcases eq_or_ne z₀ 0 with rfl | hz_ne
  · set t : ℝ := min (R / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hR) (by norm_num)
    have hy_Ω : t • e₀ ∈ Ω := ⟨by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact (min_le_right _ _).trans_lt (by norm_num), fun h0 ↦ by
      have := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one, norm_zero] at this; linarith⟩
    have hy_cb : t • e₀ ∈ closedBall (0 : Euc d) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact (min_le_left _ _).trans (by linarith)
    have hy0 : t • e₀ = 0 := by
      have : t • e₀ ∈ closedBall (0 : Euc d) R ∩ closure Ω := ⟨hy_cb, subset_closure hy_Ω⟩
      rwa [hz₀, mem_singleton_iff] at this
    exact hy_Ω.2 hy0
  · have hnz : 0 < ‖z₀‖ := norm_pos_iff.mpr hz_ne
    have hnz_le : ‖z₀‖ ≤ R := by simpa [mem_closedBall, dist_zero_left] using h0_mem
    set t : ℝ := min (1 / 2) (1 / (2 * ‖z₀‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set y : Euc d := t • z₀
    have hy_ne : y ≠ 0 := smul_ne_zero ht_pos.ne' hz_ne
    have hy_Ω : y ∈ Ω := ⟨by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖z₀‖ ≤ (1 / (2 * ‖z₀‖)) * ‖z₀‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnz.le
        _ = 1 / 2 := by field_simp [hnz.ne']
        _ < 1 := by norm_num, hy_ne⟩
    have hy_cb : y ∈ closedBall z₀ R := by
      rw [mem_closedBall, dist_eq_norm,
        show y - z₀ = (t - 1) • z₀ by dsimp [y]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
      nlinarith
    have hy0 : y = 0 := by
      have : y ∈ closedBall z₀ R ∩ closure Ω := ⟨hy_cb, subset_closure hy_Ω⟩
      rwa [hz₀, mem_singleton_iff] at this
    exact hy_ne hy0
/-- **Empty truncation interval pathology for `ε > 1` (`main.tex` `(M-m)`)**: when
$1 < \varepsilon$, the truncation interval $[m(\varepsilon), M(\varepsilon)]$ is empty, so in
$\mathbb{R}$ both `avgOpPos` and `avgOpNeg` collapse to $0$ even on the constant function
$\varphi \equiv 1$, while in `EReal` the infimum is $\top$ and the supremum is $\bot$. -/
theorem empty_truncation_interval_pathology {d : ℕ} {p ε : ℝ} (hp : 2 < p) (hε : 1 < ε)
    (φ : Euc d → ℝ) (x : Euc d) :
    Icc (truncLower p ε) (truncUpper p ε) = ∅ ∧
    avgOpPos d p (truncLower p) (truncUpper p) ε φ x = 0 ∧
    avgOpNeg d p (truncLower p) (truncUpper p) ε φ x = 0 ∧
    sInf ((fun c ↦ (posCand(d, p, ε, φ, x, c) : EReal)) ''
      Icc (truncLower p ε) (truncUpper p ε)) = ⊤ ∧
    sSup ((fun c ↦ (negCand(d, p, ε, φ, x, c) : EReal)) ''
      Icc (truncLower p ε) (truncUpper p ε)) = ⊥ := by
  have hempty : Icc (truncLower p ε) (truncUpper p ε) = ∅ :=
    Icc_eq_empty_of_lt (truncUpper_lt_truncLower_of_one_lt hp hε)
  refine ⟨hempty, ?_, ?_, ?_, ?_⟩
  · rw [avgOpPos_def, hempty, image_empty, Real.sInf_empty]
  · rw [avgOpNeg_def, hempty, image_empty, Real.sSup_empty]
  · rw [hempty, image_empty, sInf_empty]
  · rw [hempty, image_empty, sSup_empty]
/-- Explicit constant-function corollary: for $1 < \varepsilon$,
$\mathcal{A}_\varepsilon^+[1](x) = 0 \ne 1$. -/
theorem avgOpPos_const_one_eq_zero_of_one_lt {d : ℕ} {p ε : ℝ} (hp : 2 < p) (hε : 1 < ε)
    (x : Euc d) : avgOpPos d p (truncLower p) (truncUpper p) ε (fun _ ↦ 1) x = 0 :=
  (empty_truncation_interval_pathology hp hε (fun _ ↦ 1) x).2.1
end Counterexamples
end Papers.arxiv_2412_19410
