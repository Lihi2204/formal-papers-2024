module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudoParabolic.EnergyIdentities1D
public import Papers.arxiv_2412_03091.Potential

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import PaperLib.Analysis.PseudoParabolic.Resolvent1D
import PaperLib.Analysis.Sobolev.RealLineH2
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial Potential Multiplication Operators and Weighted `L²` Initial Data

Bounded linear multiplication operators `V · -` on `L²(ℝ)` and `W^{k,2}(ℝ)` (`k = 0, 1, 2`)
together with lower-order compatibility, and the weighted `L²` initial-data condition
`(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)` for `arXiv:2412.03091`.

## Main declarations

* `mulLp0L`, `mulWkp0L`, `mulWkp1L`, `mulWkp2L`, and lower-order compatibility
  `wkpLowerOrder1D_mulWkp1L`, `wkpLowerOrder1D_mulWkp2L`.
* `WeightedL2Condition`, `weightedL2NormSq`, `weightedL2Condition_of_contDiff_hasCompactSupport`,
  `weightedL2Condition_polyDecay_gaussian`.

## Source correspondence

* Appendix (`main.tex:783–797`): boundedness of multiplication by `V` on `H^k(ℝ)` for `k = 0, 1, 2`.
* Section 1 & Section 2 (`main.tex:158, 165–166, 188`): weighted `L²` condition
  `(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)` and automatic satisfaction for `C_0^∞` initial data.

## Formalization Notes

* None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Spatial Multiplication Continuous Linear Maps -/

/-- Pointwise multiplication by `V ∈ BC(ℝ)` on `L²(ℝ) →L[ℝ] L²(ℝ)`. -/
def mulLp0L (V : ℝ → ℝ) (hV : IsBC V) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := lpInftyMulL2 hV.toLpTop

/-- Almost-everywhere evaluation of `mulLp0L V hV u` equals `V x * u x`. -/
theorem mulLp0L_ae (V : ℝ → ℝ) (hV : IsBC V) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulLp0L V hV u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ V x * u x := by
  filter_upwards [lpInftyMulL2_ae hV.toLpTop u, hV.coeFn_toLpTop_ae] with x h1 h2
  change lpInftyMulL2 hV.toLpTop u x = _; rw [h1, h2]

/-- Operator-norm bound `‖mulLp0L V hV‖ ≤ ‖V‖_∞`. -/
theorem opNorm_mulLp0L_le (V : ℝ → ℝ) (hV : IsBC V) : ‖mulLp0L V hV‖ ≤ realSupNorm V := by
  refine (lpInftyMulL2.le_opNorm hV.toLpTop).trans ?_
  rw [hV.norm_toLpTop]; exact mul_le_of_le_one_left (realSupNorm_nonneg V) opNorm_lpInftyMulL2_le

/-- Norm bound `‖mulLp0L V hV u‖ ≤ ‖V‖_∞ * ‖u‖`. -/
theorem norm_mulLp0L_le (V : ℝ → ℝ) (hV : IsBC V) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖mulLp0L V hV u‖ ≤ realSupNorm V * ‖u‖ := ((mulLp0L V hV).le_opNorm u).trans
  (mul_le_mul_of_nonneg_right (opNorm_mulLp0L_le V hV) (norm_nonneg u))

/-- Pointwise multiplication by `V ∈ BC(ℝ)` on `W^{0,2}(ℝ) →L[ℝ] W^{0,2}(ℝ)`. -/
def mulWkp0L (V : ℝ → ℝ) (hV : IsBC V) :
    Wkp (volume : Measure ℝ) ⊤ 2 0 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 0 :=
  wkpZeroEquivLp1D.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mulLp0L V hV).comp wkpZeroEquivLp1D.toLinearIsometry.toContinuousLinearMap)

/-- Identification of `wkpValue1D 0 (mulWkp0L V hV u)` with `mulLp0L V hV (wkpValue1D 0 u)`. -/
theorem wkpValue1D_mulWkp0L (V : ℝ → ℝ) (hV : IsBC V) (u : Wkp (volume : Measure ℝ) ⊤ 2 0) :
    wkpValue1D 0 (mulWkp0L V hV u) = mulLp0L V hV (wkpValue1D 0 u) := by
  change wkpValue1D 0 (wkpZeroEquivLp1D.symm (mulLp0L V hV (wkpZeroEquivLp1D u))) = _
  rw [← wkpZeroEquivLp1D_apply, wkpZeroEquivLp1D.apply_symm_apply, wkpZeroEquivLp1D_apply]

/-- Almost-everywhere evaluation of `mulWkp0L V hV u`. -/
theorem wkpValue1D_mulWkp0L_ae (V : ℝ → ℝ) (hV : IsBC V) (u : Wkp (volume : Measure ℝ) ⊤ 2 0) :
    (wkpValue1D 0 (mulWkp0L V hV u) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ V x * wkpValue1D 0 u x := by
  rw [wkpValue1D_mulWkp0L]; exact mulLp0L_ae V hV (wkpValue1D 0 u)

/-- Operator-norm bound `‖mulWkp0L V hV‖ ≤ ‖V‖_∞`. -/
theorem opNorm_mulWkp0L_le (V : ℝ → ℝ) (hV : IsBC V) : ‖mulWkp0L V hV‖ ≤ realSupNorm V := by
  refine ContinuousLinearMap.opNorm_le_bound _ (realSupNorm_nonneg V) fun u ↦ ?_
  rw [← Wkp.value_zero (mulWkp0L V hV u), ← norm_wkpValue1D, wkpValue1D_mulWkp0L]
  exact (norm_mulLp0L_le V hV (wkpValue1D 0 u)).trans (by rw [norm_wkpValue1D, Wkp.value_zero])

/-- Norm bound `‖mulWkp0L V hV u‖ ≤ ‖V‖_∞ * ‖u‖`. -/
theorem norm_mulWkp0L_le (V : ℝ → ℝ) (hV : IsBC V) (u : Wkp (volume : Measure ℝ) ⊤ 2 0) :
    ‖mulWkp0L V hV u‖ ≤ realSupNorm V * ‖u‖ := ((mulWkp0L V hV).le_opNorm u).trans
  (mul_le_mul_of_nonneg_right (opNorm_mulWkp0L_le V hV) (norm_nonneg u))

private lemma restrict_top_vol_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def castVolToTop : Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ]
    Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  (castLpₗᵢ (𝕜 := ℝ) restrict_top_vol_eq).symm

private lemma coeFn_castVolToTop (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    castVolToTop f x = f x := by
  rw [castVolToTop, castLpₗᵢ_symm]; exact coeFn_castLpₗᵢ restrict_top_vol_eq.symm f x

private def mulWkp1Fun (V : ℝ → ℝ) (hV : IsBC1 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    Wkp (volume : Measure ℝ) ⊤ 2 1 :=
  let g0Lp := mulLp0L V hV.isBC (wkpValue1D 1 u)
  let g1Lp := mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 1 u) +
    mulLp0L V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u)
  let G : ℝ → ℝ := fun x ↦ V x * wkpEval1D 1 le_rfl u x
  let G' : ℝ → ℝ := fun x ↦ deriv V x * wkpEval1D 1 le_rfl u x +
    V x * wkpIterDeriv1D 1 1 le_rfl u x
  have hg0 : (g0Lp : ℝ → ℝ) =ᵐ[volume] G := by
    filter_upwards [mulLp0L_ae V hV.isBC (wkpValue1D 1 u),
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u] with x h1 h2; rw [h1, h2]
  have hg1 : (g1Lp : ℝ → ℝ) =ᵐ[volume] G' := by
    filter_upwards [Lp.coeFn_add (mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 1 u))
        (mulLp0L V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u)),
      mulLp0L_ae (deriv V) hV.deriv_isBC (wkpValue1D 1 u),
      mulLp0L_ae V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u),
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u] with x ha h1 h2 h3; rw [ha, Pi.add_apply, h1, h2, h3]
  have hlineG : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ G G' 1 := by
    refine hasWeakLineDerivOn_of_ac_ae_deriv ((Lp.memLp g0Lp).ae_eq hg0)
      ((Lp.memLp g1Lp).ae_eq hg1) fun T hT ↦ ?_
    have hu_ac := wkpEval1D_ac_and_ae_deriv u (by linarith : -T ≤ T)
    have hV_ac := absolutelyContinuousOnInterval_of_contDiff_one hV.contDiff (-T) T
    have hmul_ac : AbsolutelyContinuousOnInterval G (-T) T := by
      have hfm := AbsolutelyContinuousOnInterval.fun_mul hV_ac hu_ac.1
      rw [absolutelyContinuousOnInterval_iff] at hfm ⊢
      simpa only [Real.norm_eq_abs, dist_eq_norm, Real.dist_eq] using hfm
    refine ⟨hmul_ac, ?_⟩
    filter_upwards [hu_ac.2] with x hx hm; exact (hV.differentiable x).hasDerivAt.mul (hx hm)
  W1p.mk (castVolToTop g0Lp) (castVolToTop g1Lp) (hasWeakFDerivOn_iff.mpr fun t ↦ by
    have ht := by simpa only [smul_eq_mul, mul_one] using hlineG.smul_direction t
    refine (ht.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hg0.filter_mono (ae_mono restrict_top_vol_eq.le)] with x hx
      rw [coeFn_castVolToTop, hx]
    · filter_upwards [hg1.filter_mono (ae_mono restrict_top_vol_eq.le)] with x hx
      rw [coeFn_castVolToTop, innerSL_apply_apply, RCLike.inner_apply, conj_trivial, hx]
      simp [smul_eq_mul])

private lemma wkpValue1D_mulWkp1Fun (V : ℝ → ℝ) (hV : IsBC1 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    wkpValue1D 1 (mulWkp1Fun V hV u) = mulLp0L V hV.isBC (wkpValue1D 1 u) := by
  apply Lp.ext; filter_upwards with x
  rw [coeFn_wkpValue1D, Wkp.value_one, mulWkp1Fun, W1p.value_mk, coeFn_castVolToTop]

private lemma wkpIterDeriv1D_mulWkp1Fun (V : ℝ → ℝ) (hV : IsBC1 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) : wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV u) =
      mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 1 u) +
        mulLp0L V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u) := by
  apply Lp.ext; filter_upwards with x
  rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, coeFn_wkpValue1D, value_wkpDeriv1D,
    Wkp.firstOrder_zero, mulWkp1Fun, W1p.gradient_mk, coeFn_castVolToTop]

private lemma norm_mulLp0L_iterDeriv_le {W : ℝ → ℝ} (hW : IsBC W) {j k : ℕ} (hjk : j ≤ k)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    ‖mulLp0L W hW (wkpIterDeriv1D j k hjk u)‖ ≤ realSupNorm W * ‖u‖ :=
  (norm_mulLp0L_le W hW _).trans
    (mul_le_mul_of_nonneg_left (norm_wkpIterDeriv1D_le j k hjk u) (realSupNorm_nonneg W))

private lemma norm_mulWkp1Fun_le (V : ℝ → ℝ) (hV : IsBC1 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖mulWkp1Fun V hV u‖ ≤ (2 * realSupNorm V + realSupNorm (deriv V)) * ‖u‖ := by
  let M0 := realSupNorm V; let M1 := realSupNorm (deriv V)
  have hM0 := realSupNorm_nonneg V; have hM1 := realSupNorm_nonneg (deriv V)
  have h0 : ‖wkpValue1D 1 (mulWkp1Fun V hV u)‖ ≤ M0 * ‖wkpValue1D 1 u‖ := by
    rw [wkpValue1D_mulWkp1Fun]; exact norm_mulLp0L_le V hV.isBC _
  have h1 : ‖wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV u)‖ ≤
      M1 * ‖wkpValue1D 1 u‖ + M0 * ‖wkpIterDeriv1D 1 1 le_rfl u‖ := by
    rw [wkpIterDeriv1D_mulWkp1Fun]; exact (norm_add_le _ _).trans
      (add_le_add (norm_mulLp0L_le (deriv V) hV.deriv_isBC _) (norm_mulLp0L_le V hV.isBC _))
  have hsq : ‖mulWkp1Fun V hV u‖ ^ 2 ≤ ((2 * M0 + M1) * ‖u‖) ^ 2 := by
    rw [norm_sq_wkp1_eq, mul_pow, norm_sq_wkp1_eq u]
    have h0sq := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (M1 * ‖wkpIterDeriv1D 1 1 le_rfl u‖ - M0 * ‖wkpValue1D 1 u‖),
      show 2 * M0 ^ 2 + M1 ^ 2 ≤ (2 * M0 + M1) ^ 2 by nlinarith,
      sq_nonneg ‖wkpValue1D 1 u‖, sq_nonneg ‖wkpIterDeriv1D 1 1 le_rfl u‖]
  nlinarith [norm_nonneg (mulWkp1Fun V hV u), mul_nonneg (by positivity : 0 ≤ 2 * M0 + M1)
    (norm_nonneg u)]

/-- Pointwise multiplication by `V ∈ BC¹(ℝ)` on `W^{1,2}(ℝ) →L[ℝ] W^{1,2}(ℝ)`. -/
def mulWkp1L (V : ℝ → ℝ) (hV : IsBC1 V) :
    Wkp (volume : Measure ℝ) ⊤ 2 1 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 1 :=
  LinearMap.mkContinuous
    { toFun := mulWkp1Fun V hV
      map_add' := fun u v ↦ wkpValue1D_injective 1 (by
        rw [wkpValue1D_mulWkp1Fun, map_add, map_add, map_add,
          wkpValue1D_mulWkp1Fun, wkpValue1D_mulWkp1Fun])
      map_smul' := fun c u ↦ wkpValue1D_injective 1 (by
        rw [RingHom.id_apply, wkpValue1D_mulWkp1Fun, map_smul, map_smul, map_smul,
          wkpValue1D_mulWkp1Fun]) }
    (2 * realSupNorm V + realSupNorm (deriv V)) (norm_mulWkp1Fun_le V hV)

/-- Value identity `wkpValue1D 1 (mulWkp1L V hV u) = mulLp0L V hV.isBC (wkpValue1D 1 u)`. -/
theorem wkpValue1D_mulWkp1L (V : ℝ → ℝ) (hV : IsBC1 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    wkpValue1D 1 (mulWkp1L V hV u) = mulLp0L V hV.isBC (wkpValue1D 1 u) :=
  wkpValue1D_mulWkp1Fun V hV u

/-- Almost-everywhere evaluation of `mulWkp1L V hV u`. -/
theorem wkpValue1D_mulWkp1L_ae (V : ℝ → ℝ) (hV : IsBC1 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpValue1D 1 (mulWkp1L V hV u) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ V x * wkpValue1D 1 u x := by
  rw [wkpValue1D_mulWkp1L]; exact mulLp0L_ae V hV.isBC (wkpValue1D 1 u)

/-- Almost-everywhere evaluation of the first derivative of `mulWkp1L V hV u`. -/
theorem wkpIterDeriv1D_mulWkp1L_ae (V : ℝ → ℝ) (hV : IsBC1 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpIterDeriv1D 1 1 le_rfl (mulWkp1L V hV u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ deriv V x * wkpValue1D 1 u x + V x * wkpIterDeriv1D 1 1 le_rfl u x := by
  change (wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV u) : ℝ → ℝ) =ᵐ[volume] _
  rw [wkpIterDeriv1D_mulWkp1Fun]
  filter_upwards [Lp.coeFn_add (mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 1 u))
      (mulLp0L V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u)),
    mulLp0L_ae (deriv V) hV.deriv_isBC (wkpValue1D 1 u),
    mulLp0L_ae V hV.isBC (wkpIterDeriv1D 1 1 le_rfl u)] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]

/-- Operator-norm bound for `mulWkp1L V hV`. -/
theorem opNorm_mulWkp1L_le (V : ℝ → ℝ) (hV : IsBC1 V) :
    ‖mulWkp1L V hV‖ ≤ 2 * realSupNorm V + realSupNorm (deriv V) :=
  LinearMap.mkContinuous_norm_le _
    (add_nonneg (mul_nonneg two_pos.le (realSupNorm_nonneg V)) (realSupNorm_nonneg (deriv V))) _

/-- Norm bound `‖mulWkp1L V hV u‖ ≤ (2 ‖V‖_∞ + ‖V'‖_∞) ‖u‖`. -/
theorem norm_mulWkp1L_le (V : ℝ → ℝ) (hV : IsBC1 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ‖mulWkp1L V hV u‖ ≤ (2 * realSupNorm V + realSupNorm (deriv V)) * ‖u‖ :=
  norm_mulWkp1Fun_le V hV u

private def w1pToWkp1 (u : W1p (volume : Measure ℝ) ⊤ 2) : Wkp (volume : Measure ℝ) ⊤ 2 1 := u
private def wkp1ToW1p (u : Wkp (volume : Measure ℝ) ⊤ 2 1) : W1p (volume : Measure ℝ) ⊤ 2 := u

private lemma h1ValueL_eq_wkpValue1D (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ValueL u = wkpValue1D 1 (w1pToWkp1 u) := by
  apply Lp.ext; filter_upwards with x
  have h1 : W1p.value u = Wkp.value 1 (w1pToWkp1 u) := (Wkp.value_one (w1pToWkp1 u)).symm
  rw [coeFn_h1ValueL, coeFn_wkpValue1D, h1]

private lemma h1DerivL_eq_wkpIterDeriv1D (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1DerivL u = wkpIterDeriv1D 1 1 le_rfl (w1pToWkp1 u) := by
  apply Lp.ext; filter_upwards with x
  have h2 : wkpIterDeriv1D 1 1 le_rfl (w1pToWkp1 u) x = W1p.gradient (w1pToWkp1 u) x := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, coeFn_wkpValue1D, value_wkpDeriv1D,
      Wkp.firstOrder_zero]
  rw [coeFn_h1DerivL, h2]; rfl

private lemma h2ValueL_eq_wkpValue1D (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2ValueL u = wkpValue1D 2 u := by
  apply Lp.ext; filter_upwards with x; rw [coeFn_h2ValueL, coeFn_wkpValue1D]

private lemma h2DerivL_eq_wkpIterDeriv1D (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2DerivL u = wkpIterDeriv1D 1 2 (by omega) u := by
  rw [h2DerivL_apply, h2ToH1L_eq_lowerOrder]
  exact (h1DerivL_eq_wkpIterDeriv1D (Wkp.lowerOrder 1 u)).trans
    (wkpIterDeriv1D_lowerOrder 1 1 le_rfl u)

private lemma h2SecondDerivL_eq_wkpIterDeriv1D (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    h2SecondDerivL u = wkpIterDeriv1D 2 2 le_rfl u := by
  apply Lp.ext
  have hw1 := ((Wkp.hasWeakLineDerivOn_gradient_lowerOrder u).congr_ae (.of_forall fun x ↦ by
    have hg := coeFn_h1DerivL (Wkp.lowerOrder 1 u) x
    change W1p.gradient (Wkp.lowerOrder 1 u) x = h2DerivL u x
    rw [← hg, h2DerivL_apply, h2ToH1L_eq_lowerOrder])).congr_ae_deriv
      ((h2SecondDerivL_ae u).filter_mono (ae_mono restrict_top_vol_eq.le)).symm
  have hw2 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (h2DerivL u)
      (wkpIterDeriv1D 2 2 le_rfl u) 1 := by
    have hline := hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 0 (wkpDeriv1D 1 u)
    rwa [show wkpValue1D 1 (wkpDeriv1D 1 u) = h2DerivL u by
        rw [h2DerivL_eq_wkpIterDeriv1D, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero],
      show wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 u)) = wkpIterDeriv1D 2 2 le_rfl u by
        rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]] at hline
  exact (hw1.ae_eq hw2).filter_mono (ae_mono restrict_top_vol_eq.ge)

private def mulWkp2Fun (V : ℝ → ℝ) (hV : IsBC2 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  let u1w := w1pToWkp1 (h2ToH1L u); let u'w := w1pToWkp1 (h2DerivToH1L u)
  let w0 := wkp1ToW1p (mulWkp1Fun V hV.isBC1 u1w)
  let w1a := wkp1ToW1p (mulWkp1Fun (deriv V) hV.deriv_isBC1 u1w)
  let w1b := wkp1ToW1p (mulWkp1Fun V hV.isBC1 u'w)
  h2MkOfH1Deriv w0 (w1a + w1b) (by
    rw [map_add, h1ValueL_eq_wkpValue1D, h1ValueL_eq_wkpValue1D, h1DerivL_eq_wkpIterDeriv1D]
    change wkpValue1D 1 (mulWkp1Fun (deriv V) hV.deriv_isBC1 u1w) +
        wkpValue1D 1 (mulWkp1Fun V hV.isBC1 u'w) =
      wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV.isBC1 u1w)
    rw [wkpValue1D_mulWkp1Fun, wkpValue1D_mulWkp1Fun, wkpIterDeriv1D_mulWkp1Fun]
    have hu' : wkpValue1D 1 u'w = wkpIterDeriv1D 1 1 le_rfl u1w := by
      change wkpValue1D 1 (w1pToWkp1 (h2DerivToH1L u)) =
        wkpIterDeriv1D 1 1 le_rfl (w1pToWkp1 (h2ToH1L u))
      rw [← h1ValueL_eq_wkpValue1D, ← h1DerivL_eq_wkpIterDeriv1D, h1ValueL_h2DerivToH1L,
        h2DerivL_apply]
    rw [hu'])

private lemma wkpValue1D_mulWkp2Fun (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpValue1D 2 (mulWkp2Fun V hV u) = mulLp0L V hV.isBC (wkpValue1D 2 u) := by
  rw [← h2ValueL_eq_wkpValue1D, mulWkp2Fun, h2ValueL_h2MkOfH1Deriv, h1ValueL_eq_wkpValue1D]
  change wkpValue1D 1 (mulWkp1Fun V hV.isBC1 (w1pToWkp1 (h2ToH1L u))) = _
  rw [wkpValue1D_mulWkp1Fun, ← h1ValueL_eq_wkpValue1D, ← h2ValueL_apply, h2ValueL_eq_wkpValue1D]

private lemma wkpIterDeriv1D_one_mulWkp2Fun (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : wkpIterDeriv1D 1 2 (by omega) (mulWkp2Fun V hV u) =
      mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 2 u) +
        mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) u) := by
  rw [← h2DerivL_eq_wkpIterDeriv1D, mulWkp2Fun, h2DerivL_h2MkOfH1Deriv,
    h1DerivL_eq_wkpIterDeriv1D]
  change wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV.isBC1 (w1pToWkp1 (h2ToH1L u))) = _
  rw [wkpIterDeriv1D_mulWkp1Fun, ← h1ValueL_eq_wkpValue1D, ← h1DerivL_eq_wkpIterDeriv1D,
    ← h2ValueL_apply, ← h2DerivL_apply, h2ValueL_eq_wkpValue1D, h2DerivL_eq_wkpIterDeriv1D]

private lemma wkpIterDeriv1D_two_mulWkp2Fun (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : wkpIterDeriv1D 2 2 le_rfl (mulWkp2Fun V hV u) =
      mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u) +
        (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u) +
        mulLp0L V hV.isBC (wkpIterDeriv1D 2 2 le_rfl u) := by
  rw [← h2SecondDerivL_eq_wkpIterDeriv1D, mulWkp2Fun, h2SecondDerivL_h2MkOfH1Deriv, map_add,
    h1DerivL_eq_wkpIterDeriv1D, h1DerivL_eq_wkpIterDeriv1D]
  change wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun (deriv V) hV.deriv_isBC1 (w1pToWkp1 (h2ToH1L u))) +
      wkpIterDeriv1D 1 1 le_rfl (mulWkp1Fun V hV.isBC1 (w1pToWkp1 (h2DerivToH1L u))) = _
  rw [wkpIterDeriv1D_mulWkp1Fun, wkpIterDeriv1D_mulWkp1Fun, ← h1ValueL_eq_wkpValue1D,
    ← h1DerivL_eq_wkpIterDeriv1D, ← h1ValueL_eq_wkpValue1D, ← h1DerivL_eq_wkpIterDeriv1D,
    h1ValueL_h2DerivToH1L, h1DerivL_h2DerivToH1L, ← h2ValueL_apply, ← h2DerivL_apply,
    h2ValueL_eq_wkpValue1D, h2DerivL_eq_wkpIterDeriv1D, h2SecondDerivL_eq_wkpIterDeriv1D]
  have hmul : mulLp0L (deriv (deriv V)) hV.deriv_isBC1.deriv_isBC (wkpValue1D 2 u) =
      mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u) := by
    apply Lp.ext; filter_upwards [mulLp0L_ae (deriv (deriv V)) hV.deriv_isBC1.deriv_isBC _,
      mulLp0L_ae (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC _] with x h1 h2
    rw [h1, h2, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hmul, two_smul]; abel

private lemma norm_mulWkp2Fun_le (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) : ‖mulWkp2Fun V hV u‖ ≤
      (3 * realSupNorm V + 3 * realSupNorm (deriv V) + realSupNorm (iteratedDeriv 2 V)) * ‖u‖ := by
  let M0 := realSupNorm V; let M1 := realSupNorm (deriv V)
  let M2 := realSupNorm (iteratedDeriv 2 V)
  have hM0 := realSupNorm_nonneg V; have hM1 := realSupNorm_nonneg (deriv V)
  have hM2 := realSupNorm_nonneg (iteratedDeriv 2 V)
  have n0 : ‖wkpValue1D 2 (mulWkp2Fun V hV u)‖ ≤ M0 * ‖u‖ := by
    rw [wkpValue1D_mulWkp2Fun, ← wkpIterDeriv1D_zero 2 (Nat.zero_le 2)]
    exact norm_mulLp0L_iterDeriv_le hV.isBC (Nat.zero_le 2) u
  have n1 : ‖wkpIterDeriv1D 1 2 (by omega) (mulWkp2Fun V hV u)‖ ≤ (M1 + M0) * ‖u‖ := by
    rw [wkpIterDeriv1D_one_mulWkp2Fun]
    have ha := by simpa [wkpIterDeriv1D_zero] using
      norm_mulLp0L_iterDeriv_le hV.deriv_isBC (Nat.zero_le 2) u
    exact (norm_add_le _ _).trans
      (by linarith [norm_mulLp0L_iterDeriv_le hV.isBC (by omega : 1 ≤ 2) u])
  have n2 : ‖wkpIterDeriv1D 2 2 le_rfl (mulWkp2Fun V hV u)‖ ≤ (M2 + 2 * M1 + M0) * ‖u‖ := by
    rw [wkpIterDeriv1D_two_mulWkp2Fun]
    have ha := by simpa [wkpIterDeriv1D_zero] using
      norm_mulLp0L_iterDeriv_le hV.iteratedDeriv_two_isBC (Nat.zero_le 2) u
    have hb : ‖(2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u)‖ ≤
        2 * M1 * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]
      nlinarith [norm_mulLp0L_iterDeriv_le hV.deriv_isBC (by omega : 1 ≤ 2) u]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [norm_mulLp0L_iterDeriv_le hV.isBC (le_refl 2) u])
  have hsq : ‖mulWkp2Fun V hV u‖ ^ 2 ≤ ((3 * M0 + 3 * M1 + M2) * ‖u‖) ^ 2 := by
    rw [norm_sq_wkp2_eq, mul_pow]
    have p0 := pow_le_pow_left₀ (norm_nonneg _) n0 2
    have p1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    have p2 := pow_le_pow_left₀ (norm_nonneg _) n2 2
    have hc : M0 ^ 2 + (M1 + M0) ^ 2 + (M2 + 2 * M1 + M0) ^ 2 ≤ (3 * M0 + 3 * M1 + M2) ^ 2 := by
      nlinarith
    calc _ ≤ (M0 ^ 2 + (M1 + M0) ^ 2 + (M2 + 2 * M1 + M0) ^ 2) * ‖u‖ ^ 2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  nlinarith [norm_nonneg (mulWkp2Fun V hV u), mul_nonneg (by positivity : 0 ≤ 3 * M0 + 3 * M1 + M2)
    (norm_nonneg u)]

/-- Pointwise multiplication by `V ∈ BC²(ℝ)` on `W^{2,2}(ℝ) →L[ℝ] W^{2,2}(ℝ)`. -/
def mulWkp2L (V : ℝ → ℝ) (hV : IsBC2 V) :
    Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  LinearMap.mkContinuous
    { toFun := mulWkp2Fun V hV
      map_add' := fun u v ↦ wkpValue1D_injective 2 (by
        rw [wkpValue1D_mulWkp2Fun, map_add, map_add, map_add,
          wkpValue1D_mulWkp2Fun, wkpValue1D_mulWkp2Fun])
      map_smul' := fun c u ↦ wkpValue1D_injective 2 (by
        rw [RingHom.id_apply, wkpValue1D_mulWkp2Fun, map_smul, map_smul, map_smul,
          wkpValue1D_mulWkp2Fun]) }
    (3 * realSupNorm V + 3 * realSupNorm (deriv V) + realSupNorm (iteratedDeriv 2 V))
    (norm_mulWkp2Fun_le V hV)

/-- Value identity `wkpValue1D 2 (mulWkp2L V hV u) = mulLp0L V hV.isBC (wkpValue1D 2 u)`. -/
theorem wkpValue1D_mulWkp2L (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpValue1D 2 (mulWkp2L V hV u) = mulLp0L V hV.isBC (wkpValue1D 2 u) :=
  wkpValue1D_mulWkp2Fun V hV u

/-- Almost-everywhere evaluation of `mulWkp2L V hV u`. -/
theorem wkpValue1D_mulWkp2L_ae (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpValue1D 2 (mulWkp2L V hV u) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ V x * wkpValue1D 2 u x := by
  rw [wkpValue1D_mulWkp2L]; exact mulLp0L_ae V hV.isBC (wkpValue1D 2 u)

/-- Almost-everywhere evaluation of the first derivative of `mulWkp2L V hV u`. -/
theorem wkpIterDeriv1D_one_mulWkp2L_ae (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpIterDeriv1D 1 2 (by omega) (mulWkp2L V hV u) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ deriv V x * wkpValue1D 2 u x + V x * wkpIterDeriv1D 1 2 (by omega) u x := by
  change (wkpIterDeriv1D 1 2 (by omega) (mulWkp2Fun V hV u) : ℝ → ℝ) =ᵐ[volume] _
  rw [wkpIterDeriv1D_one_mulWkp2Fun]
  filter_upwards [Lp.coeFn_add (mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 2 u))
      (mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) u)),
    mulLp0L_ae (deriv V) hV.deriv_isBC (wkpValue1D 2 u),
    mulLp0L_ae V hV.isBC (wkpIterDeriv1D 1 2 (by omega) u)] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]

/-- Exact `L²` Leibniz identity for the second derivative of `mulWkp2L V hV u`. -/
theorem wkpIterDeriv1D_two_mulWkp2L (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpIterDeriv1D 2 2 le_rfl (mulWkp2L V hV u) =
      mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u) +
        (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u) +
        mulLp0L V hV.isBC (wkpIterDeriv1D 2 2 le_rfl u) :=
  wkpIterDeriv1D_two_mulWkp2Fun V hV u

/-- Almost-everywhere evaluation of the second derivative of `mulWkp2L V hV u`. -/
theorem wkpIterDeriv1D_two_mulWkp2L_ae (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpIterDeriv1D 2 2 le_rfl (mulWkp2L V hV u) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      iteratedDeriv 2 V x * wkpValue1D 2 u x + 2 * deriv V x * wkpIterDeriv1D 1 2 (by omega) u x +
        V x * wkpIterDeriv1D 2 2 le_rfl u x := by
  rw [wkpIterDeriv1D_two_mulWkp2L]
  filter_upwards [Lp.coeFn_add
      (mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u) +
        (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u))
      (mulLp0L V hV.isBC (wkpIterDeriv1D 2 2 le_rfl u)),
    Lp.coeFn_add (mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u))
      ((2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u)),
    Lp.coeFn_smul (2 : ℝ) (mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u)),
    mulLp0L_ae (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 2 u),
    mulLp0L_ae (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 2 (by omega) u),
    mulLp0L_ae V hV.isBC (wkpIterDeriv1D 2 2 le_rfl u)] with x ha1 ha2 hs h0 h1 h2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h0, h1, h2]; ring

/-- Operator-norm bound for `mulWkp2L V hV`. -/
theorem opNorm_mulWkp2L_le (V : ℝ → ℝ) (hV : IsBC2 V) : ‖mulWkp2L V hV‖ ≤
    3 * realSupNorm V + 3 * realSupNorm (deriv V) + realSupNorm (iteratedDeriv 2 V) :=
  LinearMap.mkContinuous_norm_le _ (by
    have h0 := realSupNorm_nonneg V; have h1 := realSupNorm_nonneg (deriv V)
    have h2 := realSupNorm_nonneg (iteratedDeriv 2 V); positivity) _

/-- Norm bound for `mulWkp2L V hV u`. -/
theorem norm_mulWkp2L_le (V : ℝ → ℝ) (hV : IsBC2 V) (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖mulWkp2L V hV u‖ ≤ (3 * realSupNorm V + 3 * realSupNorm (deriv V) +
      realSupNorm (iteratedDeriv 2 V)) * ‖u‖ := norm_mulWkp2Fun_le V hV u

/-- Lower-order compatibility between `mulWkp1L` and `mulWkp0L`. -/
theorem wkpLowerOrder1D_mulWkp1L (V : ℝ → ℝ) (hV : IsBC1 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    wkpLowerOrder1D 0 1 (by omega) (mulWkp1L V hV u) =
      mulWkp0L V hV.isBC (wkpLowerOrder1D 0 1 (by omega) u) := by
  apply wkpValue1D_injective 0
  rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_mulWkp1L, wkpValue1D_mulWkp0L,
    wkpValue1D_wkpLowerOrder1D]

/-- Lower-order compatibility between `mulWkp2L` and `mulWkp1L`. -/
theorem wkpLowerOrder1D_mulWkp2L (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpLowerOrder1D 1 2 (by omega) (mulWkp2L V hV u) =
      mulWkp1L V hV.isBC1 (wkpLowerOrder1D 1 2 (by omega) u) := by
  apply wkpValue1D_injective 1
  rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_mulWkp2L, wkpValue1D_mulWkp1L,
    wkpValue1D_wkpLowerOrder1D]

/-- Lower-order compatibility between `mulWkp2L` and `mulWkp0L`. -/
theorem wkpLowerOrder1D_zero_mulWkp2L (V : ℝ → ℝ) (hV : IsBC2 V)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    wkpLowerOrder1D 0 2 (by omega) (mulWkp2L V hV u) =
      mulWkp0L V hV.isBC (wkpLowerOrder1D 0 2 (by omega) u) := by
  apply wkpValue1D_injective 0
  rw [wkpValue1D_wkpLowerOrder1D, wkpValue1D_mulWkp2L, wkpValue1D_mulWkp0L,
    wkpValue1D_wkpLowerOrder1D]

/-! ### 2. Weighted `L²` Initial-Data Condition and Examples -/

section WeightedL2
variable (V : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k)

private def weightedInitFun (x : ℝ) : ℝ :=
  (wkpValue1D k u₀ x + wkpValue1D k u₁ x - wkpIterDeriv1D 2 k hk u₁ x) / Real.sqrt (V x)

/-- Weighted `L²` initial-data condition `(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)` with `V > 0`. -/
def WeightedL2Condition : Prop :=
  (∀ x : ℝ, 0 < V x) ∧ MemLp (weightedInitFun V hk u₀ u₁) 2 (volume : Measure ℝ)

theorem weightedL2Condition_def : WeightedL2Condition V hk u₀ u₁ ↔ (∀ x : ℝ, 0 < V x) ∧
    MemLp (fun x : ℝ ↦ (wkpValue1D k u₀ x + wkpValue1D k u₁ x - wkpIterDeriv1D 2 k hk u₁ x) /
      Real.sqrt (V x)) 2 (volume : Measure ℝ) := Iff.rfl

/-- Squared `L²(ℝ)` norm `‖(u₀ + u₁ - Δu₁) / √V‖²`. -/
def weightedL2NormSq : ℝ :=
  ∫ x : ℝ, ((wkpValue1D k u₀ x + wkpValue1D k u₁ x - wkpIterDeriv1D 2 k hk u₁ x) /
    Real.sqrt (V x)) ^ 2

theorem weightedL2NormSq_def : weightedL2NormSq V hk u₀ u₁ = ∫ x : ℝ,
    ((wkpValue1D k u₀ x + wkpValue1D k u₁ x - wkpIterDeriv1D 2 k hk u₁ x) /
      Real.sqrt (V x)) ^ 2 := by unfold weightedL2NormSq; rfl

/-- Nonnegativity of `weightedL2NormSq V hk u₀ u₁`. -/
theorem weightedL2NormSq_nonneg : 0 ≤ weightedL2NormSq V hk u₀ u₁ := by
  rw [weightedL2NormSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

end WeightedL2

@[simp, grind =] theorem weightedL2Condition_iff {V : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k} : WeightedL2Condition V hk u₀ u₁ ↔
    (∀ x : ℝ, 0 < V x) ∧ MemLp (fun x : ℝ ↦ (wkpValue1D k u₀ x + wkpValue1D k u₁ x -
      wkpIterDeriv1D 2 k hk u₁ x) / Real.sqrt (V x)) 2 (volume : Measure ℝ) :=
  weightedL2Condition_def V hk u₀ u₁

/-- Strict positivity of `V` extracted from `WeightedL2Condition`. -/
theorem WeightedL2Condition.pos {V : ℝ → ℝ} {k : ℕ} {hk : 2 ≤ k}
    {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k} (h : WeightedL2Condition V hk u₀ u₁) (x : ℝ) :
    0 < V x := h.1 x

/-- `L²(ℝ)` membership of `(u₀ + u₁ - Δu₁) / √V` extracted from `WeightedL2Condition`. -/
theorem WeightedL2Condition.memLp {V : ℝ → ℝ} {k : ℕ} {hk : 2 ≤ k}
    {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k} (h : WeightedL2Condition V hk u₀ u₁) :
    MemLp (fun x : ℝ ↦ (wkpValue1D k u₀ x + wkpValue1D k u₁ x - wkpIterDeriv1D 2 k hk u₁ x) /
      Real.sqrt (V x)) 2 (volume : Measure ℝ) := h.2

/-- Express `weightedL2NormSq` via `eLpNorm` under `WeightedL2Condition`. -/
theorem weightedL2NormSq_eq_sq_toReal_eLpNorm {V : ℝ → ℝ} {k : ℕ} {hk : 2 ≤ k}
    {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k} (h : WeightedL2Condition V hk u₀ u₁) :
    weightedL2NormSq V hk u₀ u₁ = (eLpNorm (fun x : ℝ ↦ (wkpValue1D k u₀ x + wkpValue1D k u₁ x -
      wkpIterDeriv1D 2 k hk u₁ x) / Real.sqrt (V x)) 2 volume).toReal ^ 2 := by
  rw [weightedL2NormSq_def]; exact MeasureTheory.integral_sq_eq_sq_toReal_eLpNorm h.memLp

/-- Invariance of `weightedL2NormSq` under `Wkp.lowerOrder`. -/
theorem weightedL2NormSq_lowerOrder (V : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)) :
    weightedL2NormSq V hk (Wkp.lowerOrder k u₀) (Wkp.lowerOrder k u₁) =
      weightedL2NormSq V (by omega) u₀ u₁ := by
  simp only [weightedL2NormSq_def, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder]

/-- Invariance of `WeightedL2Condition` under `Wkp.lowerOrder`. -/
theorem weightedL2Condition_lowerOrder {V : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    {u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (k + 1)} :
    WeightedL2Condition V hk (Wkp.lowerOrder k u₀) (Wkp.lowerOrder k u₁) ↔
      WeightedL2Condition V (by omega) u₀ u₁ := by
  simp only [weightedL2Condition_iff, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder]

private lemma hasCompactSupport_iteratedDeriv1D {f : ℝ → ℝ} (hcs : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  change HasCompactSupport ((fun a ↦ a fun _ ↦ (1 : ℝ)) ∘ iteratedFDeriv ℝ n f)
  exact (hcs.iteratedFDeriv (𝕜 := ℝ) n).comp_left rfl

/-- Compactly supported `C^k(ℝ)` functions have all derivatives through order `k` in `L²(ℝ)`. -/
theorem memLp_iteratedDeriv_of_contDiff_hasCompactSupport {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hcs : HasCompactSupport f) :
    ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 (volume : Measure ℝ) := fun j hj ↦
  (hf.continuous_iteratedDeriv j (by exact_mod_cast hj)).memLp_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv1D hcs j)

/-- For positive continuous `V` and compactly supported `C^k` data `(f₀, f₁)` (`k ≥ 2`), the
weighted condition `(u₀ + u₁ - Δu₁) / √V ∈ L²(ℝ)` holds automatically. -/
theorem weightedL2Condition_of_contDiff_hasCompactSupport {V : ℝ → ℝ} (hVc : Continuous V)
    (hVpos : ∀ x : ℝ, 0 < V x) {k : ℕ} (hk : 2 ≤ k) {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ k f₀) (hs₀ : HasCompactSupport f₀)
    (hf₁ : ContDiff ℝ k f₁) (hs₁ : HasCompactSupport f₁) :
    WeightedL2Condition V hk
      (wkpOfContDiff1D k hf₀ (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₀ hs₀))
      (wkpOfContDiff1D k hf₁ (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₁ hs₁)) := by
  refine ⟨hVpos, ?_⟩
  let g : ℝ → ℝ := fun x ↦ (f₀ x + f₁ x - iteratedDeriv 2 f₁ x) / Real.sqrt (V x)
  have hg_cont : Continuous g := (((hf₀.continuous.add hf₁.continuous).sub
    (hf₁.continuous_iteratedDeriv 2 (by exact_mod_cast hk))).div
    hVc.sqrt fun x ↦ (Real.sqrt_pos.mpr (hVpos x)).ne')
  have hg_cs : HasCompactSupport g := by
    have hnum : HasCompactSupport (fun x ↦ f₀ x + f₁ x - iteratedDeriv 2 f₁ x) :=
      (hs₀.add hs₁).sub (hasCompactSupport_iteratedDeriv1D hs₁ 2)
    have hmul : HasCompactSupport (fun x ↦
        (f₀ x + f₁ x - iteratedDeriv 2 f₁ x) * (Real.sqrt (V x))⁻¹) := hnum.mul_right
    simpa only [g, div_eq_mul_inv] using hmul
  refine (hg_cont.memLp_of_hasCompactSupport hg_cs).ae_eq ?_
  filter_upwards [wkpValue1D_wkpOfContDiff1D_ae k hf₀
      (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₀ hs₀),
    wkpValue1D_wkpOfContDiff1D_ae k hf₁
      (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₁ hs₁),
    wkpIterDeriv1D_wkpOfContDiff1D_ae 2 k hk hf₁
      (memLp_iteratedDeriv_of_contDiff_hasCompactSupport hf₁ hs₁)] with x h0 h1 h2
  simp only [weightedInitFun, g, h0, h1, h2]

/-- Intended-domain witness for `WeightedL2Condition`: `polyDecayPotential V₀ α` (`V₀ > 0`,
`α > 0`) paired with Gaussian initial data `gaussianWkp 3`. -/
theorem weightedL2Condition_polyDecay_gaussian {V₀ α : ℝ} (hV₀ : 0 < V₀) (hα : 0 < α) :
    WeightedL2Condition (polyDecayPotential V₀ α) (by omega : 2 ≤ 3)
      (gaussianWkp 3) (gaussianWkp 3) := by
  refine ⟨polyDecayPotential_pos hV₀, ?_⟩
  let N : ℕ := Nat.ceil (α / 4)
  let P : Polynomial ℝ := (4 - 4 * Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2) ^ N
  have hP_mem : MemLp (fun x : ℝ ↦ (Real.sqrt V₀)⁻¹ * (P.eval x * Real.exp (-x ^ 2))) 2 volume := by
    simpa using (memLp_poly_mul_exp_neg_mul one_pos P).const_mul (Real.sqrt V₀)⁻¹
  have h2gauss : iteratedDeriv 2 (fun x : ℝ ↦ Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
    have hd1 : deriv (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2) := by
      ext x; simpa using (hasDerivAt_gaussian 1 x).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext x
    have hmul : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-t ^ 2))
        ((4 * x ^ 2 - 2) * Real.exp (-x ^ 2)) x := by
      convert (by simpa using (hasDerivAt_id x).const_mul (-2 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x).mul
        (by simpa using hasDerivAt_gaussian 1 x) using 1; ring
    exact hmul.deriv
  have hmeas : AEStronglyMeasurable (weightedInitFun (polyDecayPotential V₀ α) (by omega)
      (gaussianWkp 3) (gaussianWkp 3)) volume := by
    have hnum := ((Lp.memLp (wkpValue1D 3 (gaussianWkp 3))).add
      (Lp.memLp (wkpValue1D 3 (gaussianWkp 3)))).sub
      (Lp.memLp (wkpIterDeriv1D 2 3 (by omega) (gaussianWkp 3)))
    have hinv : Continuous fun x : ℝ ↦ (Real.sqrt (polyDecayPotential V₀ α x))⁻¹ :=
      (satisfiesV1_polyDecayPotential hV₀ hα).isBC.continuous.sqrt.inv₀ fun x ↦
        (Real.sqrt_pos.mpr (polyDecayPotential_pos hV₀ x)).ne'
    convert hnum.aestronglyMeasurable.mul hinv.aestronglyMeasurable using 1
    ext x; simp [weightedInitFun, div_eq_mul_inv]
  refine hP_mem.mono hmeas ?_
  filter_upwards [wkpValue1D_gaussianWkp_ae 3,
    wkpIterDeriv1D_gaussianWkp_ae 2 3 (by omega)] with x hx0 hx2
  have hV_sqrt :
      Real.sqrt (polyDecayPotential V₀ α x) = Real.sqrt V₀ * (1 + x ^ 2) ^ (-(α / 4)) := by
    rw [polyDecayPotential_def, Real.sqrt_mul hV₀.le]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hnum_eq : wkpValue1D 3 (gaussianWkp 3) x + wkpValue1D 3 (gaussianWkp 3) x -
      wkpIterDeriv1D 2 3 (by omega) (gaussianWkp 3) x = (4 - 4 * x ^ 2) * Real.exp (-x ^ 2) := by
    rw [hx0, hx2, h2gauss]; ring
  have hsqrt_pos : 0 < Real.sqrt V₀ := Real.sqrt_pos.mpr hV₀
  have hrpow_inv : ((1 + x ^ 2) ^ (-(α / 4)))⁻¹ = (1 + x ^ 2) ^ (α / 4) := by
    rw [Real.rpow_neg (by positivity), inv_inv]
  have hrpow_le : (1 + x ^ 2) ^ (α / 4) ≤ (1 + x ^ 2) ^ N := by
    rw [← Real.rpow_natCast (1 + x ^ 2) N]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (Nat.le_ceil _)
  rw [weightedInitFun, hnum_eq, hV_sqrt, div_eq_mul_inv, mul_inv, hrpow_inv, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    show P.eval x = (4 - 4 * x ^ 2) * (1 + x ^ 2) ^ N by simp [P], abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
    abs_of_pos (pow_pos (by positivity : 0 < 1 + x ^ 2) N), abs_of_pos (Real.exp_pos _)]
  calc |4 - 4 * x ^ 2| * Real.exp (-x ^ 2) * ((Real.sqrt V₀)⁻¹ * (1 + x ^ 2) ^ (α / 4))
      = (Real.sqrt V₀)⁻¹ * (|4 - 4 * x ^ 2| * (1 + x ^ 2) ^ (α / 4) * Real.exp (-x ^ 2)) := by ring
    _ ≤ (Real.sqrt V₀)⁻¹ * (|4 - 4 * x ^ 2| * (1 + x ^ 2) ^ N * Real.exp (-x ^ 2)) := by gcongr

end Papers.arxiv_2412_03091
