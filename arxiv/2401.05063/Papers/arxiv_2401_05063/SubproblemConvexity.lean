module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05063.ModelSubproblem
public import TauCeti.Analysis.Convex.Hessian

import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Convexity of Regularized Taylor Surrogates and Cubic Newton Subproblem Reformulation

Formalization of the subproblem implementability results in Section 3 of Ion Necoara,
*"Higher-order tensor methods for minimizing difference of convex functions"*
(`arXiv:2401.05063v1`):

1. **Nesterov Convexity of Regularized Taylor Models** (Section 3, lines 275–279):
   `convexOn_regularizedTaylorPoly_of_ge_mul` showing that
   `y ↦ T_p^f(y; x) + (M_p / (p + 1)!) * ‖y - x‖ ^ (p + 1)` is convex on `Set.univ` whenever
   `M_p ≥ p * L_p^f` (`p ≥ 1`), and `convex_epigraph_hoDcModel_of_one` showing convexity of the
   full surrogate `m_p^1(·; x)` when `q = 1`.
2. **Cubic Regularized Newton 1D Convex Reformulation** (Eq. (14), lines 280–292):
   `cubicSubproblem`, `cubicDualDomain`, `cubicShiftOp`, `cubicShiftEquiv`, `cubicDualObj`,
   convexity of `cubicDualDomain` and `cubicDualObj` (`convex_cubicDualDomain`,
   `convexOn_cubicDualObj`), weak duality (`neg_cubicDualObj_le_cubicSubproblem`), global
   optimality via the secular equation (`isMinOn_cubicSubproblem_of_secular`), and existence of
   secular roots in positive-definite and nondegenerate spectral regimes
   (`exists_secular_root_of_posDef`, `exists_secular_root_of_nondegenerate`).

## Main declarations

- `convexOn_regularizedTaylorPoly_of_ge_mul`, `convex_epigraph_hoDcModel_of_one`.
- `cubicSubproblem`, `cubicSubproblem_def`, `cubicShiftOp`, `cubicShiftOp_def`,
  `cubicShiftOp_apply`, `cubicDualDomain`, `cubicDualDomain_def`, `mem_cubicDualDomain_iff`,
  `cubicShiftEquiv`, `cubicShiftEquiv_apply`, `cubicShiftEquiv_symm_apply`, `cubicDualObj`,
  `cubicDualObj_def`, `cubicDualObj_eq_of_mem`, `convex_cubicDualDomain`,
  `neg_cubicDualObj_le_cubicSubproblem`, `convexOn_cubicDualObj`,
  `isMinOn_cubicSubproblem_of_secular`, `mem_cubicDualDomain_iff_eigenvalues`,
  `norm_sq_cubicShiftEquiv_symm_eq_sum`, `exists_secular_root_of_posDef`,
  `exists_secular_root_of_nondegenerate`.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`, Section 3):
- Lines 275–279: `convexOn_regularizedTaylorPoly_of_ge_mul`, `convex_epigraph_hoDcModel_of_one`.
- Eq. (14) (lines 280–292): `cubicSubproblem`, `cubicDualDomain`,
  `cubicDualObj`, `convex_cubicDualDomain`, `convexOn_cubicDualObj`,
  `isMinOn_cubicSubproblem_of_secular`, `exists_secular_root_of_posDef`,
  `exists_secular_root_of_nondegenerate`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

namespace Papers.arxiv_2401_05063

private lemma contDiff_highOrderTaylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (p : ℕ) (x : E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y ↦ Optimization.highOrderTaylorPoly φ p x y) := by
  simp_rw [Optimization.highOrderTaylorPoly_def, Optimization.iteratedDirectionalDeriv_def]
  refine contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact (ContinuousMultilinearMap.contDiff (iteratedFDeriv ℝ i φ x)).comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_regPow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (hp : 1 ≤ p) (M : ℝ) (x y : E) :
    HasFDerivAt (fun z : E ↦ (M / ((p + 1).factorial : ℝ)) * ‖z - x‖ ^ (p + 1))
      ((M / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)) y := by
  have hp1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hpow : HasFDerivAt (fun z : E ↦ ‖z - x‖ ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * ‖y - x‖ ^ (p - 1)) • innerSL ℝ (y - x)) y := by
    convert (hasFDerivAt_norm_rpow (y - x) hp1).comp y ((hasFDerivAt_id y).sub_const x) using 1
    · ext z
      exact (Real.rpow_natCast ‖z - x‖ (p + 1)).symm
    · rw [ContinuousLinearMap.comp_id]
      congr 2
      have hcast : ((p - 1 : ℕ) : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p - 1 + 2 = p + 1)
      rw [show (((p + 1 : ℕ) : ℝ) - 2) = ((p - 1 : ℕ) : ℝ) by linarith, Real.rpow_natCast]
  convert hpow.const_mul (M / ((p + 1).factorial : ℝ)) using 1
  rw [smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  have hp0 : (p.factorial : ℝ) ≠ 0 := by positivity
  have hp1' : ((p : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hp0, hp1']

/-! ### Nesterov's Convexity of Regularized Taylor Approximation -/

section NesterovConvexity

private noncomputable def regPowerHessian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℕ) (w : E) : E →L[ℝ] E := by
  classical
  exact if w = 0 then 0 else
    ‖w‖ ^ (p - 1) • ContinuousLinearMap.id ℝ E +
      (((p : ℝ) - 1) * ‖w‖ ^ ((p : ℝ) - 3)) • (innerSL ℝ w).smulRight w

private lemma regPowerHessian_inner_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ} (hp : 2 ≤ p) (w u : E) :
    ‖w‖ ^ (p - 1) * ‖u‖ ^ 2 ≤ ⟪regPowerHessian p w u, u⟫ := by
  classical
  rw [regPowerHessian]
  by_cases hw : w = 0
  · simp [hw, zero_pow (by omega : p - 1 ≠ 0)]
  · simp only [hw, ↓reduceIte, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hnonneg : 0 ≤ ((p : ℝ) - 1) * ‖w‖ ^ ((p : ℝ) - 3) * ⟪w, u⟫ * ⟪w, u⟫ := by
      have hr : 0 ≤ ‖w‖ ^ ((p : ℝ) - 3) := Real.rpow_nonneg (norm_nonneg w) _
      simpa [mul_assoc] using mul_nonneg (mul_nonneg hp1 hr) (mul_self_nonneg ⟪w, u⟫)
    linarith

private lemma hasFDerivAt_norm_pow_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ} (hp : 2 ≤ p) (w : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ (p - 1) • z) (regPowerHessian p w) w := by
  classical
  rw [regPowerHessian]
  by_cases hw : w = 0
  · subst hw
    simp only [↓reduceIte]
    refine HasFDerivAt.of_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have htend : Tendsto (fun z : E ↦ ‖z‖ ^ (p - 1)) (𝓝 (0 : E)) (𝓝 0) := by
      have hc0 : Continuous (fun z : E ↦ ‖z‖ ^ (p - 1)) := continuous_norm.pow (p - 1)
      simpa [zero_pow (by omega : p - 1 ≠ 0)] using hc0.tendsto (0 : E)
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc)] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] at hz
    simp only [norm_zero, zero_pow (by omega : p - 1 ≠ 0), zero_smul,
      zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg z) _)]
    exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)
  · simp only [hw, ↓reduceIte]
    have hfun : (fun z : E ↦ ‖z‖ ^ (p - 1)) = fun z : E ↦ (‖z‖ ^ 2) ^ (((p : ℝ) - 1) / 2) := by
      ext z
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
        show ((2 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) = ((p - 1 : ℕ) : ℝ) by
          have : 1 ≤ p := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
          ring,
        Real.rpow_natCast]
    have hsq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hnorm_fd : HasFDerivAt (fun z : E ↦ ‖z‖ ^ (p - 1))
        ((((p : ℝ) - 1) * ‖w‖ ^ ((p : ℝ) - 3)) • innerSL ℝ w) w := by
      rw [hfun]
      have hraw := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).rpow_const (p := ((p : ℝ) - 1) / 2)
        (Or.inl hsq_ne)
      convert hraw using 1
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
      congr 1
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
      norm_num
      ring_nf
    convert hnorm_fd.fun_smul (hasFDerivAt_id w) using 2
    · rfl
    · exact ContinuousLinearMap.ext fun (v : E) ↦ by simp [id_eq, smul_smul]

private lemma inner_fderiv_gradient_eq_fderiv_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} {y : E} (hφ : ContDiffAt ℝ 2 φ y) (u : E) :
    ⟪fderiv ℝ (∇ φ) y u, u⟫ = fderiv ℝ (fderiv ℝ φ) y u u := by
  let L := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hfd_eq : fderiv ℝ φ = L ∘ ∇ φ := by
    ext z v
    simp [L, toDual_gradient]
  have hg1 : HasFDerivAt (∇ φ) (fderiv ℝ (∇ φ) y) y :=
    ((hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (fderiv ℝ φ) (L.comp (fderiv ℝ (∇ φ) y)) y := by
    rw [hfd_eq]
    exact L.hasFDerivAt.comp y hg1
  have heq := hL.unique (hφ.hasFDerivAt_fderiv le_rfl)
  simpa [L, InnerProductSpace.toDual_apply_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun heq u) u

private lemma hessian_taylorPoly_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ}
    (hf_cd : ContDiff ℝ p f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p) (x y u : E) :
    -(L_p / ((p - 1).factorial : ℝ)) * ‖y - x‖ ^ (p - 1) * ‖u‖ ^ 2 ≤
      ⟪fderiv ℝ (∇ (fun z ↦ Optimization.highOrderTaylorPoly f p x z)) y u, u⟫ := by
  let Φ₁ : E → ℝ := fun z ↦ Optimization.highOrderTaylorPoly f p x z
  have hΦ₁_cd : ContDiff ℝ 2 Φ₁ := contDiff_highOrderTaylorPoly f p x 2
  have hΦ₁_hes : ⟪fderiv ℝ (∇ Φ₁) y u, u⟫ = fderiv ℝ (fderiv ℝ Φ₁) y u u :=
    inner_fderiv_gradient_eq_fderiv_fderiv hΦ₁_cd.contDiffAt u
  let q : ℕ := p - 1
  have hq : 1 ≤ q := by omega
  let φ_u : E → ℝ := fun w ↦ fderiv ℝ f w u
  have hcd_u : ContDiff ℝ q φ_u :=
    (hf_cd.fderiv_right (by exact_mod_cast (by omega : q + 1 ≤ p))).clm_apply contDiff_const
  have hlip_u : Optimization.HasLipschitzIteratedFDeriv φ_u q (L_p * ‖u‖) :=
    ((hf_lip.hasLipschitzIteratedFDeriv hf_cd).hasLipschitzIteratedDeriv_fderiv
      (by omega : 1 ≤ p) hf_cd u).hasLipschitzIteratedFDeriv hcd_u
  have hrem := hlip_u.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hq hcd_u x y
  have hpoly_u : (fun z ↦ Optimization.highOrderTaylorPoly φ_u q x z) =
      fun z ↦ fderiv ℝ Φ₁ z u :=
    funext fun z ↦ (Optimization.fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv
      (by omega : 1 ≤ p) hf_cd z u).symm
  have hrem_u :
      |fderiv ℝ (fderiv ℝ f) y u u - fderiv ℝ (fderiv ℝ Φ₁) y u u| ≤
        (L_p / (q.factorial : ℝ)) * ‖y - x‖ ^ q * ‖u‖ ^ 2 := by
    have hop := ContinuousLinearMap.le_opNorm
      (fderiv ℝ φ_u y - fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ_u q x z) y) u
    have hfd_f : fderiv ℝ φ_u y u = fderiv ℝ (fderiv ℝ f) y u u :=
      DFunLike.congr_fun
        (hf_cd.contDiffAt.hasFDerivAt_fderiv_apply (by exact_mod_cast hp) u).fderiv u
    have hfd_Φ : fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ_u q x z) y u =
        fderiv ℝ (fderiv ℝ Φ₁) y u u := by
      rw [hpoly_u]
      exact DFunLike.congr_fun (hΦ₁_cd.contDiffAt.hasFDerivAt_fderiv_apply le_rfl u).fderiv u
    rw [sub_apply, hfd_f, hfd_Φ, Real.norm_eq_abs] at hop
    calc |fderiv ℝ (fderiv ℝ f) y u u - fderiv ℝ (fderiv ℝ Φ₁) y u u|
        ≤ ‖fderiv ℝ φ_u y - fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly φ_u q x z) y‖ *
          ‖u‖ := hop
      _ ≤ (L_p * ‖u‖ / (q.factorial : ℝ) * ‖y - x‖ ^ q) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hrem (norm_nonneg u)
      _ = (L_p / (q.factorial : ℝ)) * ‖y - x‖ ^ q * ‖u‖ ^ 2 := by ring
  have hf_cd2 : ContDiff ℝ 2 f := hf_cd.of_le (by exact_mod_cast hp)
  have hgrad_fd : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) y) y :=
    ((hf_cd2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
  have hf_pos_grad : 0 ≤ ⟪fderiv ℝ (∇ f) y u, u⟫ :=
    (hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
      (Filter.Eventually.of_forall fun z ↦ (hf_cd2.differentiable (by norm_num) z)) hgrad_fd).2 u
  have hf_pos : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
    rwa [← inner_fderiv_gradient_eq_fderiv_fderiv hf_cd2.contDiffAt u]
  rw [hΦ₁_hes]
  linarith [(abs_le.mp hrem_u).2]

private lemma convexOn_const_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ConvexOn ℝ Set.univ (fun y : E ↦ c * ‖y - x‖ ^ 2) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  change c * ‖a • y₁ + b • y₂ - x‖ ^ 2 ≤ a * (c * ‖y₁ - x‖ ^ 2) + b * (c * ‖y₂ - x‖ ^ 2)
  have hsub : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
    conv_lhs => rw [show x = a • x + b • x from by rw [← add_smul, hab, one_smul]]
    rw [smul_sub, smul_sub]
    abel
  have htri : ‖a • (y₁ - x) + b • (y₂ - x)‖ ≤ a * ‖y₁ - x‖ + b * ‖y₂ - x‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : a * ‖y₁ - x‖ ^ 2 + b * ‖y₂ - x‖ ^ 2 =
      (a + b) * (a * ‖y₁ - x‖ ^ 2 + b * ‖y₂ - x‖ ^ 2) := by rw [hab, one_mul]
  have hnorm : ‖a • y₁ + b • y₂ - x‖ ^ 2 ≤ a * ‖y₁ - x‖ ^ 2 + b * ‖y₂ - x‖ ^ 2 := by
    rw [hsub]
    nlinarith [norm_nonneg (a • (y₁ - x) + b • (y₂ - x)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y₁ - x‖ - ‖y₂ - x‖))]
  nlinarith

private lemma convexOn_taylorPoly_one_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : E ↦ c * Optimization.highOrderTaylorPoly φ 1 x y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [Optimization.highOrderTaylorPoly_def, Finset.Icc_self, Finset.sum_singleton,
    Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    Optimization.iteratedDirectionalDeriv_one, smul_eq_mul]
  have hlin : fderiv ℝ φ x (a • y₁ + b • y₂ - x) =
      a * fderiv ℝ φ x (y₁ - x) + b * fderiv ℝ φ x (y₂ - x) := by
    rw [show a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) from by
      conv_lhs => rw [show x = a • x + b • x from by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]
      abel, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have heq : c * (φ x + fderiv ℝ φ x (a • y₁ + b • y₂ - x)) =
      a * (c * (φ x + fderiv ℝ φ x (y₁ - x))) +
        b * (c * (φ x + fderiv ℝ φ x (y₂ - x))) := by
    calc c * (φ x + fderiv ℝ φ x (a • y₁ + b • y₂ - x))
        = c * ((a + b) * φ x + (a * fderiv ℝ φ x (y₁ - x) + b * fderiv ℝ φ x (y₂ - x))) := by
            rw [hab, one_mul, hlin]
      _ = a * (c * (φ x + fderiv ℝ φ x (y₁ - x))) +
            b * (c * (φ x + fderiv ℝ φ x (y₂ - x))) := by ring
  exact heq.le

/-- Nesterov's convexity theorem for regularized Taylor approximations: if `1 ≤ p`, `f` is `C^p`,
convex, and has `L_p`-Lipschitz `p`-th directional derivative, then
`y ↦ T_p^f(y; x) + (M_p / (p + 1)!) * ‖y - x‖ ^ (p + 1)` is convex whenever `p * L_p ≤ M_p`. -/
theorem convexOn_regularizedTaylorPoly_of_ge_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p M_p : ℝ}
    (hf_cd : ContDiff ℝ p f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (hMp : (p : ℝ) * L_p ≤ M_p) (x : E) :
    ConvexOn ℝ Set.univ (fun y : E ↦
      Optimization.highOrderTaylorPoly f p x y +
        (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1)) := by
  have hMp_nonneg : 0 ≤ M_p := (mul_nonneg (Nat.cast_nonneg p) hf_lip.nonneg).trans hMp
  rcases eq_or_lt_of_le hp with rfl | hgt
  · have hT1 : ConvexOn ℝ Set.univ (fun y : E ↦ Optimization.highOrderTaylorPoly f 1 x y) := by
      simpa only [one_mul] using convexOn_taylorPoly_one_mul f x 1
    exact hT1.add (convexOn_const_mul_norm_sub_sq (div_nonneg hMp_nonneg (Nat.cast_nonneg _)) x)
  · have hp2 : 2 ≤ p := hgt
    let Φ₁ : E → ℝ := fun y ↦ Optimization.highOrderTaylorPoly f p x y
    let Φ₂ : E → ℝ := fun y ↦ (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1)
    let Φ : E → ℝ := fun y ↦ Φ₁ y + Φ₂ y
    have hΦ₁_cd : ContDiff ℝ 2 Φ₁ := contDiff_highOrderTaylorPoly f p x 2
    have hΦ₁_diff : ∀ y : E, DifferentiableAt ℝ Φ₁ y := fun y ↦
      hΦ₁_cd.differentiable (by norm_num) y
    have hΦ₂_grad : ∀ y : E,
        HasGradientAt Φ₂ ((M_p / (p.factorial : ℝ) * ‖y - x‖ ^ (p - 1)) • (y - x)) y := fun y ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hasFDerivAt_regPow hp M_p x y using 1
      ext u
      simp [InnerProductSpace.toDual_apply_apply]
    have hΦ_diff : ∀ y ∈ (Set.univ : Set E), DifferentiableAt ℝ Φ y := fun y _ ↦
      (hΦ₁_diff y).add (hΦ₂_grad y).differentiableAt
    have hgrad_eq : ∇ Φ = fun y ↦ ∇ Φ₁ y +
        (M_p / (p.factorial : ℝ)) • (‖y - x‖ ^ (p - 1) • (y - x)) := by
      ext y
      rw [show Φ = Φ₁ + Φ₂ from rfl,
        TauCeti.gradient_add (hΦ₁_diff y) (hΦ₂_grad y).differentiableAt,
        (hΦ₂_grad y).gradient, smul_smul]
    let H : E → E →L[ℝ] E := fun y ↦
      fderiv ℝ (∇ Φ₁) y + (M_p / (p.factorial : ℝ)) • regPowerHessian p (y - x)
    have hH_fd : ∀ y ∈ (Set.univ : Set E), HasFDerivAt (∇ Φ) (H y) y := fun y _ ↦ by
      rw [hgrad_eq]
      have h1 : HasFDerivAt (∇ Φ₁) (fderiv ℝ (∇ Φ₁) y) y :=
        ((hΦ₁_cd.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
      have h2 : HasFDerivAt (fun z : E ↦
          (M_p / (p.factorial : ℝ)) • (‖z - x‖ ^ (p - 1) • (z - x)))
          ((M_p / (p.factorial : ℝ)) • regPowerHessian p (y - x)) y := by
        have hsub := ((hasFDerivAt_norm_pow_smul hp2 (y - x)).comp y
          ((hasFDerivAt_id y).sub_const x)).const_smul (M_p / (p.factorial : ℝ))
        rw [ContinuousLinearMap.comp_id] at hsub
        exact hsub
      exact h1.add h2
    have hpos : ∀ y ∈ (Set.univ : Set E), ∀ u : E, 0 ≤ ⟪H y u, u⟫ := fun y _ u ↦ by
      simp only [H, add_apply, smul_apply, inner_add_left, real_inner_smul_left]
      have h1 := hessian_taylorPoly_lower_bound hp2 hf_cd hf_conv hf_lip x y u
      have h2 := regPowerHessian_inner_ge hp2 (y - x) u
      have hcoeff_le : L_p / ((p - 1).factorial : ℝ) ≤ M_p / (p.factorial : ℝ) := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
        rw [Nat.succ_sub_one, Nat.factorial_succ]
        push_cast
        have hq0 : (0 : ℝ) < (q.factorial : ℝ) := by positivity
        have hq1 : (0 : ℝ) < ((q : ℝ) + 1) := by positivity
        rw [div_le_div_iff₀ hq0 (mul_pos hq1 hq0)]
        push_cast at hMp
        nlinarith [hq0]
      have h3 : (L_p / ((p - 1).factorial : ℝ)) * (‖y - x‖ ^ (p - 1) * ‖u‖ ^ 2) ≤
          (M_p / (p.factorial : ℝ)) * ⟪regPowerHessian p (y - x) u, u⟫ :=
        calc (L_p / ((p - 1).factorial : ℝ)) * (‖y - x‖ ^ (p - 1) * ‖u‖ ^ 2)
            ≤ (M_p / (p.factorial : ℝ)) * (‖y - x‖ ^ (p - 1) * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
          _ ≤ (M_p / (p.factorial : ℝ)) * ⟪regPowerHessian p (y - x) u, u⟫ :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hMp_nonneg (Nat.cast_nonneg _))
      linarith
    exact TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ hΦ_diff hH_fd hpos

/-- Convexity of the real epigraph of `y ↦ hoDcModel f ψ g p 1 M_p M_q x y` when `q = 1`,
`p * L_p ≤ M_p`, `0 ≤ M_q`, and `ψ` has convex epigraph. -/
theorem convex_epigraph_hoDcModel_of_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p : ℕ} {L_p M_p M_q : ℝ}
    (hp : 1 ≤ p) (hf_cd : ContDiff ℝ p f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : Optimization.HasLipschitzIteratedDeriv f p L_p)
    (hMp : (p : ℝ) * L_p ≤ M_p) (hMq : 0 ≤ M_q)
    (hψ : Convex ℝ {z : E × ℝ | ψ z.1 ≤ (z.2 : EReal)}) (x : E) :
    Convex ℝ {z : E × ℝ | hoDcModel f ψ g p 1 M_p M_q x z.1 ≤ (z.2 : EReal)} := by
  have hS1 := convexOn_regularizedTaylorPoly_of_ge_mul hp hf_cd hf_conv hf_lip hMp x
  have hTg1 : ConvexOn ℝ Set.univ (fun y : E ↦ -Optimization.highOrderTaylorPoly g 1 x y) := by
    simpa only [neg_one_mul] using convexOn_taylorPoly_one_mul g x (-1)
  have hReg2 : ConvexOn ℝ Set.univ
      (fun y : E ↦ (M_q / ((1 + 1).factorial : ℝ)) * ‖y - x‖ ^ (1 + 1)) :=
    convexOn_const_mul_norm_sub_sq (div_nonneg hMq (Nat.cast_nonneg _)) x
  have hSm : ConvexOn ℝ Set.univ (hoDcSmoothModel f g p 1 M_p M_q x) := by
    have heq : hoDcSmoothModel f g p 1 M_p M_q x =
        fun y ↦ (Optimization.highOrderTaylorPoly f p x y +
          (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1)) +
          (-Optimization.highOrderTaylorPoly g 1 x y +
            (M_q / ((1 + 1).factorial : ℝ)) * ‖y - x‖ ^ (1 + 1)) :=
      funext fun y ↦ by rw [hoDcSmoothModel_def]; ring
    rw [heq]
    exact hS1.add (hTg1.add hReg2)
  have hepi : ∀ (y : E) (r : ℝ),
      hoDcModel f ψ g p 1 M_p M_q x y ≤ (r : EReal) ↔
        ψ y ≤ ((r - hoDcSmoothModel f g p 1 M_p M_q x y : ℝ) : EReal) := fun y r ↦ by
    rw [hoDcModel_def]
    induction ψ y with
    | bot => simp
    | top =>
      rw [EReal.coe_add_top]
      simp only [top_le_iff, EReal.coe_ne_top]
    | coe u =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  intro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hy₁ hy₂ ⊢
  have hy₁' : (y₁, r₁ - hoDcSmoothModel f g p 1 M_p M_q x y₁) ∈
      {z : E × ℝ | ψ z.1 ≤ (z.2 : EReal)} := (hepi y₁ r₁).mp hy₁
  have hy₂' : (y₂, r₂ - hoDcSmoothModel f g p 1 M_p M_q x y₂) ∈
      {z : E × ℝ | ψ z.1 ≤ (z.2 : EReal)} := (hepi y₂ r₂).mp hy₂
  have hψ_combo := hψ hy₁' hy₂' ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hψ_combo
  have hSm_combo := hSm.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  simp only [smul_eq_mul] at hSm_combo
  refine (hepi _ _).mpr (hψ_combo.trans (EReal.coe_le_coe_iff.mpr ?_))
  linarith

end NesterovConvexity

/-! ### Cubic Regularized Newton 1D Convex Reformulation -/

section CubicSubproblem

variable {n : ℕ}

/-- Cubic regularized Newton subproblem objective (Eq. (14)):
`⟪v, h⟫ + (1 / 2) * ⟪H h, h⟫ + (M / 6) * ‖h‖ ^ 3`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cubicSubproblem (v : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, h⟫ + (1 / 2 : ℝ) * ⟪H h, h⟫ + (M / 6 : ℝ) * ‖h‖ ^ 3

/-- Definitional unfolding of `cubicSubproblem`. -/
theorem cubicSubproblem_def (v : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ)
    (h : EuclideanSpace ℝ (Fin n)) :
    cubicSubproblem v H M h =
      ⟪v, h⟫ + (1 / 2 : ℝ) * ⟪H h, h⟫ + (M / 6 : ℝ) * ‖h‖ ^ 3 := rfl

/-- Shifted linear operator `H + (M * r / 2) • I_n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def cubicShiftOp
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  H + (M * r / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `cubicShiftOp`. -/
theorem cubicShiftOp_def
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ) :
    cubicShiftOp H M r =
      H + (M * r / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := rfl

/-- Application formula for `cubicShiftOp`. -/
@[simp, grind =]
theorem cubicShiftOp_apply
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    cubicShiftOp H M r u = H u + (M * r / 2) • u := rfl

/-- Convex dual domain `𝒟 = {r : ℝ | 0 ≤ r ∧ ∀ u ≠ 0, 0 < ⟪(H + (M * r / 2) I_n) u, u⟫}`. -/
@[expose, nolint defsWithUnderscore] def cubicDualDomain
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪cubicShiftOp H M r u, u⟫}

/-- Definitional unfolding of `cubicDualDomain`. -/
theorem cubicDualDomain_def
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    cubicDualDomain H M =
      {r : ℝ | 0 ≤ r ∧ ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪cubicShiftOp H M r u, u⟫} :=
  rfl

/-- Membership characterization for `cubicDualDomain`. -/
@[simp, grind =]
theorem mem_cubicDualDomain_iff
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ) :
    r ∈ cubicDualDomain H M ↔
      0 ≤ r ∧ ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪cubicShiftOp H M r u, u⟫ :=
  Iff.rfl

/-- For `r ∈ cubicDualDomain H M`, `cubicShiftOp H M r` is invertible as a `ContinuousLinearEquiv`.
-/
@[expose, nolint defsWithUnderscore] noncomputable def cubicShiftEquiv
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : ℝ) {r : ℝ} (hr : r ∈ cubicDualDomain H M) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofInjectiveEndo (cubicShiftOp H M r : _ →ₗ[ℝ] _)
    ((injective_iff_map_eq_zero _).mpr fun u hu ↦ by
      by_contra hne
      have hpos := hr.2 u hne
      change 0 < ⟪(cubicShiftOp H M r : _ →ₗ[ℝ] _) u, u⟫ at hpos
      rw [hu, inner_zero_left] at hpos
      exact lt_irrefl 0 hpos)).toContinuousLinearEquiv

/-- Application of `cubicShiftEquiv` agrees with `cubicShiftOp`. -/
@[simp, grind =]
theorem cubicShiftEquiv_apply
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : ℝ) {r : ℝ} (hr : r ∈ cubicDualDomain H M) (u : EuclideanSpace ℝ (Fin n)) :
    cubicShiftEquiv H M hr u = cubicShiftOp H M r u := rfl

/-- Inverse identity for `cubicShiftEquiv`. -/
theorem cubicShiftEquiv_symm_apply
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : ℝ) {r : ℝ} (hr : r ∈ cubicDualDomain H M) (v : EuclideanSpace ℝ (Fin n)) :
    cubicShiftOp H M r ((cubicShiftEquiv H M hr).symm v) = v := by
  rw [← cubicShiftEquiv_apply H M hr]
  exact (cubicShiftEquiv H M hr).apply_symm_apply v

/-- One-dimensional dual objective `(1 / 2) * ⟪(H + (M * r / 2) I_n)⁻¹ v, v⟫ + (M / 12) * r ^ 3`
for `r ∈ cubicDualDomain H M` (and `0` outside). -/
@[expose, nolint defsWithUnderscore]
noncomputable def cubicDualObj (v : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ) : ℝ := by
  classical
  exact if hr : r ∈ cubicDualDomain H M then
    (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫ + (M / 12 : ℝ) * r ^ 3
  else 0

/-- Definitional unfolding of `cubicDualObj`. -/
theorem cubicDualObj_def (v : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M r : ℝ) :
    cubicDualObj v H M r = by
      classical
      exact if hr : r ∈ cubicDualDomain H M then
        (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫ + (M / 12 : ℝ) * r ^ 3
      else 0 := rfl

/-- Evaluation of `cubicDualObj` on `r ∈ cubicDualDomain H M`. -/
theorem cubicDualObj_eq_of_mem (v : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ) {r : ℝ}
    (hr : r ∈ cubicDualDomain H M) :
    cubicDualObj v H M r =
      (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫ + (M / 12 : ℝ) * r ^ 3 := by
  classical
  rw [cubicDualObj_def]
  simp only [hr, ↓reduceDIte]

/-- The dual domain `cubicDualDomain H M` is convex. -/
theorem convex_cubicDualDomain
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    Convex ℝ (cubicDualDomain H M) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  simp only [smul_eq_mul, mem_cubicDualDomain_iff] at hr₁ hr₂ ⊢
  refine ⟨by nlinarith [hr₁.1, hr₂.1], fun u hu ↦ ?_⟩
  have hlin : ⟪cubicShiftOp H M (a * r₁ + b * r₂) u, u⟫ =
      a * ⟪cubicShiftOp H M r₁ u, u⟫ + b * ⟪cubicShiftOp H M r₂ u, u⟫ := by
    simp only [cubicShiftOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hsum : a * ⟪H u, u⟫ + b * ⟪H u, u⟫ = ⟪H u, u⟫ := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hr₂.2 u hu
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hr₁.2 u hu)) (mul_nonneg hb (hr₂.2 u hu).le)

private lemma cubicShiftOp_isSymmetric
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric) (M r : ℝ) :
    (cubicShiftOp H M r : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  fun x y ↦ by
    have hxy : ⟪H x, y⟫ = ⟪x, H y⟫ := hH x y
    simp only [ContinuousLinearMap.coe_coe, cubicShiftOp_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hxy]

private lemma cubicShift_complete_square
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    (M : ℝ) {r : ℝ} (hr : r ∈ cubicDualDomain H M) (v h : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ⟪cubicShiftOp H M r (h + (cubicShiftEquiv H M hr).symm v),
        h + (cubicShiftEquiv H M hr).symm v⟫ =
      ⟪v, h⟫ + (1 / 2 : ℝ) * ⟪H h, h⟫ + (M * r / 4 : ℝ) * ‖h‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫ ∧
      0 ≤ ⟪cubicShiftOp H M r (h + (cubicShiftEquiv H M hr).symm v),
        h + (cubicShiftEquiv H M hr).symm v⟫ := by
  let A := cubicShiftEquiv H M hr
  let u := h + A.symm v
  have hsym := cubicShiftOp_isSymmetric hH M r
  have hAu : cubicShiftOp H M r u = cubicShiftOp H M r h + v := by
    change cubicShiftOp H M r (h + A.symm v) = _
    rw [map_add, cubicShiftEquiv_symm_apply]
  have hcross : ⟪cubicShiftOp H M r h, A.symm v⟫ = ⟪v, h⟫ := by
    calc ⟪cubicShiftOp H M r h, A.symm v⟫
        = ⟪h, cubicShiftOp H M r (A.symm v)⟫ := hsym h (A.symm v)
      _ = ⟪h, v⟫ := by rw [cubicShiftEquiv_symm_apply]
      _ = ⟪v, h⟫ := real_inner_comm v h
  have hquad : ⟪cubicShiftOp H M r h, h⟫ = ⟪H h, h⟫ + (M * r / 2) * ‖h‖ ^ 2 := by
    simp [cubicShiftOp_apply, inner_add_left, inner_smul_left]
  have heq : ⟪cubicShiftOp H M r u, u⟫ =
      2 * (⟪v, h⟫ + (1 / 2 : ℝ) * ⟪H h, h⟫ + (M * r / 4 : ℝ) * ‖h‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪A.symm v, v⟫) := by
    rw [hAu]
    change ⟪cubicShiftOp H M r h + v, h + A.symm v⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right, hcross, hquad,
      real_inner_comm v (A.symm v)]
    ring
  have hnonneg : 0 ≤ ⟪cubicShiftOp H M r u, u⟫ := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hr.2 u hu).le
  exact ⟨by linarith, hnonneg⟩

/-- Weak duality between the cubic regularized Newton subproblem and its 1D dual:
`- cubicDualObj v H M r ≤ cubicSubproblem v H M h` for all `h` and `r ∈ cubicDualDomain H M`. -/
theorem neg_cubicDualObj_le_cubicSubproblem (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : r ∈ cubicDualDomain H M) (h : EuclideanSpace ℝ (Fin n)) :
    -cubicDualObj v H M r ≤ cubicSubproblem v H M h := by
  obtain ⟨hsq, hpos⟩ := cubicShift_complete_square hH M hr v h
  have hpoly : 0 ≤ (M / 12 : ℝ) * (‖h‖ - r) ^ 2 * (2 * ‖h‖ + r) := by
    have h2 : 0 ≤ 2 * ‖h‖ + r := by linarith [norm_nonneg h, hr.1]
    positivity
  have hid : cubicSubproblem v H M h + cubicDualObj v H M r =
      (1 / 2 : ℝ) * ⟪cubicShiftOp H M r (h + (cubicShiftEquiv H M hr).symm v),
          h + (cubicShiftEquiv H M hr).symm v⟫ +
        (M / 12 : ℝ) * (‖h‖ - r) ^ 2 * (2 * ‖h‖ + r) := by
    rw [cubicSubproblem_def, cubicDualObj_eq_of_mem v H M hr, hsq]
    ring
  linarith

/-- Convexity of the 1D dual objective `cubicDualObj v H M` on `cubicDualDomain H M`. -/
theorem convexOn_cubicDualObj (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) :
    ConvexOn ℝ (cubicDualDomain H M) (cubicDualObj v H M) := by
  classical
  have hQ_conv : ConvexOn ℝ (cubicDualDomain H M) (fun r ↦
      if hr : r ∈ cubicDualDomain H M then
        (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫
      else 0) := by
    refine ⟨convex_cubicDualDomain H M, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
    have hr := convex_cubicDualDomain H M hr₁ hr₂ ha hb hab
    let h_opt := -((cubicShiftEquiv H M hr).symm v)
    let Q : ℝ → ℝ := fun r ↦ -⟪v, h_opt⟫ - (1 / 2 : ℝ) * ⟪H h_opt, h_opt⟫ -
      (M / 4 : ℝ) * r * ‖h_opt‖ ^ 2
    have h_eq : (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr).symm v, v⟫ = Q (a • r₁ + b • r₂) := by
      obtain ⟨hsq, _⟩ := cubicShift_complete_square hH M hr v h_opt
      have hzero : h_opt + (cubicShiftEquiv H M hr).symm v = 0 := by simp [h_opt]
      rw [hzero, map_zero, inner_zero_left, mul_zero] at hsq
      simp only [smul_eq_mul] at hsq
      simp only [Q, smul_eq_mul]
      linarith
    have h_le : ∀ r' (hr' : r' ∈ cubicDualDomain H M),
        Q r' ≤ (1 / 2 : ℝ) * ⟪(cubicShiftEquiv H M hr').symm v, v⟫ := fun r' hr' ↦ by
      obtain ⟨hsq, hpos⟩ := cubicShift_complete_square hH M hr' v h_opt
      dsimp [Q]
      linarith
    have hQ_aff : Q (a • r₁ + b • r₂) = a * Q r₁ + b * Q r₂ := by
      simp only [Q, smul_eq_mul]
      have h1 : a * (-⟪v, h_opt⟫ - (1 / 2 : ℝ) * ⟪H h_opt, h_opt⟫) +
          b * (-⟪v, h_opt⟫ - (1 / 2 : ℝ) * ⟪H h_opt, h_opt⟫) =
          -⟪v, h_opt⟫ - (1 / 2 : ℝ) * ⟪H h_opt, h_opt⟫ := by rw [← add_mul, hab, one_mul]
      linarith
    simp only [hr, hr₁, hr₂, ↓reduceDIte]
    simp only [smul_eq_mul]
    rw [h_eq, hQ_aff]
    exact add_le_add (mul_le_mul_of_nonneg_left (h_le r₁ hr₁) ha)
      (mul_le_mul_of_nonneg_left (h_le r₂ hr₂) hb)
  have hpow : ConvexOn ℝ (cubicDualDomain H M) (fun r : ℝ ↦ (M / 12 : ℝ) * r ^ 3) := by
    refine ⟨convex_cubicDualDomain H M, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
    have h3 := (convexOn_pow 3).2 (Set.mem_Ici.mpr hr₁.1) (Set.mem_Ici.mpr hr₂.1) ha hb hab
    simp only [smul_eq_mul] at h3 ⊢
    nlinarith [div_nonneg hM (by norm_num : (0 : ℝ) ≤ 12)]
  refine (hQ_conv.add hpow).congr fun r hr ↦ ?_
  dsimp only [Pi.add_apply]
  rw [cubicDualObj_eq_of_mem v H M hr]
  simp only [hr, ↓reduceDIte]

/-- Secular optimality: if `r ∈ cubicDualDomain H M` satisfies
`‖(cubicShiftEquiv H M hr).symm v‖ = r`, then `h* = -(cubicShiftEquiv H M hr).symm v` minimizes
`cubicSubproblem v H M` globally on `Set.univ`, and `r` minimizes `cubicDualObj v H M` on
`cubicDualDomain H M`. -/
theorem isMinOn_cubicSubproblem_of_secular (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : r ∈ cubicDualDomain H M)
    (hsec : ‖(cubicShiftEquiv H M hr).symm v‖ = r) :
    IsMinOn (cubicSubproblem v H M) Set.univ (-((cubicShiftEquiv H M hr).symm v)) ∧
      IsMinOn (cubicDualObj v H M) (cubicDualDomain H M) r := by
  let h_opt := -((cubicShiftEquiv H M hr).symm v)
  obtain ⟨hsq, _⟩ := cubicShift_complete_square hH M hr v h_opt
  have hzero : h_opt + (cubicShiftEquiv H M hr).symm v = 0 := by simp [h_opt]
  rw [hzero, map_zero, inner_zero_left, mul_zero] at hsq
  have hnorm : ‖h_opt‖ = r := by simpa [h_opt] using hsec
  have hstrong : cubicSubproblem v H M h_opt = -cubicDualObj v H M r := by
    rw [cubicSubproblem_def, cubicDualObj_eq_of_mem v H M hr, hnorm]
    rw [hnorm] at hsq
    have hpoly : (M / 6 : ℝ) * r ^ 3 - (M * r / 4 : ℝ) * r ^ 2 + (M / 12 : ℝ) * r ^ 3 = 0 := by
      ring
    linarith
  refine ⟨fun h _ ↦ ?_, fun r' hr' ↦ ?_⟩
  · rw [hstrong]
    exact neg_cubicDualObj_le_cubicSubproblem v hH hM hr h
  · have hweak := neg_cubicDualObj_le_cubicSubproblem v hH hM hr' h_opt
    rw [hstrong] at hweak
    exact neg_le_neg_iff.mp hweak

private lemma eigen_repr_apply
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hH.eigenvectorBasis finrank_euclideanSpace_fin).repr (H u) i =
      hH.eigenvalues finrank_euclideanSpace_fin i *
        (hH.eigenvectorBasis finrank_euclideanSpace_fin).repr u i :=
  hH.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin u i

private lemma inner_eigen_eq
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪H u, u⟫ = ∑ i : Fin n, hH.eigenvalues finrank_euclideanSpace_fin i *
      ((hH.eigenvectorBasis finrank_euclideanSpace_fin).repr u i) ^ 2 := by
  let b := hH.eigenvectorBasis finrank_euclideanSpace_fin
  rw [← b.repr.inner_map_map (H u) u, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, eigen_repr_apply hH u i]
  ring

private lemma norm_sq_eigen_eq (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
  rw [← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Eigenvalue characterization of `cubicDualDomain H M` for symmetric `H`. -/
theorem mem_cubicDualDomain_iff_eigenvalues
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    (M r : ℝ) :
    r ∈ cubicDualDomain H M ↔
      0 ≤ r ∧ ∀ i : Fin n, 0 < hH.eigenvalues finrank_euclideanSpace_fin i + M * r / 2 := by
  let b := hH.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hH.eigenvalues finrank_euclideanSpace_fin
  rw [mem_cubicDualDomain_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpos i ↦ ?_, fun hlam u hu ↦ ?_⟩
  · have hbi := hpos (b i) (b.orthonormal.ne_zero i)
    have hHbi : H (b i) = lam i • b i := hH.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    simpa [cubicShiftOp_apply, inner_add_left, inner_smul_left, hHbi, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] using hbi
  · have hquad : ⟪cubicShiftOp H M r u, u⟫ =
        ∑ i : Fin n, (lam i + M * r / 2) * (b.repr u i) ^ 2 := by
      have hu_inner : ⟪u, u⟫ = ∑ i : Fin n, (b.repr u i) ^ 2 :=
        (real_inner_self_eq_norm_sq u).symm ▸ norm_sq_eigen_eq b u
      simp only [cubicShiftOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_eigen_eq hH u, hu_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    have hne_repr : b.repr u ≠ 0 := fun h0 ↦ hu (b.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i : Fin n, b.repr u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne_repr (by ext i; exact h i)
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hlam i) (sq_pos_iff.mpr hi)⟩

/-- Spectral sum-of-squares formula for `‖(cubicShiftEquiv H M hr).symm v‖ ^ 2`. -/
theorem norm_sq_cubicShiftEquiv_symm_eq_sum (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M r : ℝ} (hr : r ∈ cubicDualDomain H M) :
    ‖(cubicShiftEquiv H M hr).symm v‖ ^ 2 =
      ∑ i : Fin n, ((hH.eigenvectorBasis finrank_euclideanSpace_fin).repr v i /
        (hH.eigenvalues finrank_euclideanSpace_fin i + M * r / 2)) ^ 2 := by
  let b := hH.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hH.eigenvalues finrank_euclideanSpace_fin
  let u := (cubicShiftEquiv H M hr).symm v
  have hlam : ∀ i : Fin n, 0 < lam i + M * r / 2 :=
    ((mem_cubicDualDomain_iff_eigenvalues hH M r).mp hr).2
  have hrepr : ∀ i : Fin n, b.repr u i = b.repr v i / (lam i + M * r / 2) := fun i ↦ by
    have heq := congrArg (fun w ↦ b.repr w i) (cubicShiftEquiv_symm_apply H M hr v)
    rw [cubicShiftOp_apply, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      eigen_repr_apply hH u i] at heq
    exact eq_div_of_mul_eq (hlam i).ne' (by linarith)
  rw [norm_sq_eigen_eq b u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i]

private lemma exists_secular_root_on_Icc (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M a R : ℝ} (hM : 0 < M) (haR : a ≤ R) (ha : a ∈ cubicDualDomain H M)
    (hlow : ∀ (ha' : a ∈ cubicDualDomain H M), a ≤ ‖(cubicShiftEquiv H M ha').symm v‖)
    (hhigh : ∀ (hR' : R ∈ cubicDualDomain H M), ‖(cubicShiftEquiv H M hR').symm v‖ ≤ R) :
    ∃ r ∈ Set.Icc a R,
      ∃ hr : r ∈ cubicDualDomain H M, ‖(cubicShiftEquiv H M hr).symm v‖ = r := by
  let b := hH.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hH.eigenvalues finrank_euclideanSpace_fin
  have hIcc : ∀ r ∈ Set.Icc a R, r ∈ cubicDualDomain H M := fun r hr ↦ by
    rw [mem_cubicDualDomain_iff_eigenvalues hH]
    refine ⟨ha.1.trans hr.1, fun i ↦ ?_⟩
    have hi := ((mem_cubicDualDomain_iff_eigenvalues hH M a).mp ha).2 i
    nlinarith [hr.1]
  let φ : ℝ → ℝ := fun r ↦ √(∑ i : Fin n, (b.repr v i / (lam i + M * r / 2)) ^ 2) - r
  have hφ_cont : ContinuousOn φ (Set.Icc a R) := by
    have hsum : ContinuousOn
        (fun r ↦ ∑ i : Fin n, (b.repr v i / (lam i + M * r / 2)) ^ 2) (Set.Icc a R) := by
      refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.pow ?_ 2
      refine continuousOn_const.div (continuousOn_const.add
        ((continuousOn_const.mul continuousOn_id).div_const 2)) fun r hr ↦ ?_
      exact (((mem_cubicDualDomain_iff_eigenvalues hH M r).mp (hIcc r hr)).2 i).ne'
    exact hsum.sqrt.sub continuousOn_id
  have hφ_eq : ∀ r (hr : r ∈ cubicDualDomain H M),
      φ r = ‖(cubicShiftEquiv H M hr).symm v‖ - r := fun r hr ↦ by
    simp only [φ]
    rw [← norm_sq_cubicShiftEquiv_symm_eq_sum v hH hr, Real.sqrt_sq (norm_nonneg _)]
  have hR_mem : R ∈ cubicDualDomain H M := hIcc R ⟨haR, le_rfl⟩
  have hφ_a : 0 ≤ φ a := by rw [hφ_eq a ha]; linarith [hlow ha]
  have hφ_R : φ R ≤ 0 := by rw [hφ_eq R hR_mem]; linarith [hhigh hR_mem]
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' haR hφ_cont ⟨hφ_R, hφ_a⟩
  have hr : r ∈ cubicDualDomain H M := hIcc r hrIcc
  rw [hφ_eq r hr, sub_eq_zero] at hr0
  exact ⟨r, hrIcc, hr, hr0⟩

private lemma norm_cubicShiftEquiv_symm_le_of_coercive (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {M r Δ : ℝ} (hM : 0 < M) (hΔ : 1 ≤ Δ) (hΔ_v : 2 * ‖v‖ / M ≤ Δ)
    (hcoer : ∀ u : EuclideanSpace ℝ (Fin n), (M * Δ / 2) * ‖u‖ ^ 2 ≤ ⟪cubicShiftOp H M r u, u⟫)
    (hr : r ∈ cubicDualDomain H M) :
    ‖(cubicShiftEquiv H M hr).symm v‖ ≤ Δ := by
  let u := (cubicShiftEquiv H M hr).symm v
  have hinner : (M * Δ / 2) * ‖u‖ ^ 2 ≤ ‖v‖ * ‖u‖ :=
    (hcoer u).trans ((by rw [cubicShiftEquiv_symm_apply] :
      ⟪cubicShiftOp H M r u, u⟫ = ⟪v, u⟫) ▸ real_inner_le_norm v u)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hMΔ : 0 < M * Δ := mul_pos hM hΔ_pos
  have hu_le : ‖u‖ ≤ 2 * ‖v‖ / (M * Δ) := by
    rw [le_div_iff₀ hMΔ]
    by_cases hu : u = 0
    · simp [hu, norm_nonneg v]
    · nlinarith [norm_pos_iff.mpr hu]
  have hdiv1 : 2 * ‖v‖ / (M * Δ) ≤ 1 := by
    rw [div_le_one hMΔ]
    have h1 : 2 * ‖v‖ ≤ M * Δ := (div_le_iff₀ hM).mp hΔ_v |>.trans (by linarith)
    nlinarith [hΔ]
  exact hu_le.trans (hdiv1.trans hΔ)

/-- Existence of a secular root `r ∈ cubicDualDomain H M` with
`‖(cubicShiftEquiv H M hr).symm v‖ = r` when `H` is symmetric positive definite and `0 < M`. -/
theorem exists_secular_root_of_posDef (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M : ℝ} (hM : 0 < M) (hpos : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪H u, u⟫) :
    ∃ r : ℝ, ∃ hr : r ∈ cubicDualDomain H M, ‖(cubicShiftEquiv H M hr).symm v‖ = r := by
  have h0 : (0 : ℝ) ∈ cubicDualDomain H M := by
    rw [mem_cubicDualDomain_iff]
    refine ⟨le_rfl, fun u hu ↦ ?_⟩
    simpa [cubicShiftOp_apply] using hpos u hu
  let R : ℝ := max 1 (2 * ‖v‖ / M)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hcoer : ∀ u : EuclideanSpace ℝ (Fin n),
      (M * R / 2) * ‖u‖ ^ 2 ≤ ⟪cubicShiftOp H M R u, u⟫ := fun u ↦ by
    have hu : 0 ≤ ⟪H u, u⟫ := by
      by_cases huz : u = 0
      · simp [huz]
      · exact (hpos u huz).le
    simp only [cubicShiftOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨r, _, hr, hsec⟩ := exists_secular_root_on_Icc v hH hM (zero_le_one.trans hR1) h0
    (fun _ ↦ norm_nonneg _)
    (fun hR ↦ norm_cubicShiftEquiv_symm_le_of_coercive v hM hR1 (le_max_right 1 _) hcoer hR)
  exact ⟨r, hr, hsec⟩

/-- Existence of a secular root in the nondegenerate case for `0 < n`: either `H` is positive
definite or `v` has nonzero projection onto the `λ_min(H)` eigenspace, yielding a root
`r ∈ cubicDualDomain H M` with `r ≥ (2 / M) * max 0 (-λ_min(H))`. -/
theorem exists_secular_root_of_nondegenerate (hn_pos : 0 < n) (v : EuclideanSpace ℝ (Fin n))
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hH : (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {M : ℝ} (hM : 0 < M)
    (hnd : 0 < hH.eigenvalues finrank_euclideanSpace_fin ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ ∨
      ∃ i : Fin n, hH.eigenvalues finrank_euclideanSpace_fin i =
          hH.eigenvalues finrank_euclideanSpace_fin ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ ∧
        (hH.eigenvectorBasis finrank_euclideanSpace_fin).repr v i ≠ 0) :
    ∃ r : ℝ, ∃ hr : r ∈ cubicDualDomain H M,
      (2 / M) * max 0
          (-hH.eigenvalues finrank_euclideanSpace_fin ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) ≤ r ∧
        ‖(cubicShiftEquiv H M hr).symm v‖ = r := by
  let b := hH.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hH.eigenvalues finrank_euclideanSpace_fin
  let lmin : ℝ := lam ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
  have hlmin_le : ∀ i : Fin n, lmin ≤ lam i := fun i ↦
    hH.eigenvalues_antitone finrank_euclideanSpace_fin (Nat.le_sub_one_of_lt i.isLt)
  have hpos_branch : 0 < lmin →
      ∃ r : ℝ, ∃ hr : r ∈ cubicDualDomain H M,
        (2 / M) * max 0 (-lmin) ≤ r ∧ ‖(cubicShiftEquiv H M hr).symm v‖ = r := fun hpos_lmin ↦ by
    have hpos : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪H u, u⟫ := fun u hu ↦ by
      have h0 := ((mem_cubicDualDomain_iff_eigenvalues hH M 0).mpr
        ⟨le_rfl, fun i ↦ by simpa using hpos_lmin.trans_le (hlmin_le i)⟩).2 u hu
      simpa [cubicShiftOp_apply] using h0
    obtain ⟨r, hr, hsec⟩ := exists_secular_root_of_posDef v hH hM hpos
    exact ⟨r, hr, by rw [max_eq_left (by linarith), mul_zero]; exact hr.1, hsec⟩
  rcases hnd with hpos_lmin | ⟨i₀, hi₀_eq, hi₀_ne⟩
  · exact hpos_branch hpos_lmin
  · by_cases hpos_lmin : 0 < lmin
    · exact hpos_branch hpos_lmin
    · push Not at hpos_lmin
      let r₀ : ℝ := (2 / M) * (-lmin)
      have hr₀_nonneg : 0 ≤ r₀ := mul_nonneg (by positivity) (neg_nonneg.mpr hpos_lmin)
      have hr₀_max : (2 / M) * max 0 (-lmin) = r₀ :=
        by rw [max_eq_right (neg_nonneg.mpr hpos_lmin)]
      let c₀ : ℝ := b.repr v i₀
      let δ : ℝ := min 1 (|c₀| / (M * (r₀ + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hi₀_ne) (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_le_c : δ ≤ |c₀| / (M * (r₀ + 1)) := min_le_right _ _
      let a : ℝ := r₀ + δ
      let Δ : ℝ := max 1 (2 * ‖v‖ / M)
      let R : ℝ := r₀ + Δ
      have hΔ1 : 1 ≤ Δ := le_max_left 1 _
      have haR : a ≤ R := by linarith
      have ha_mem : a ∈ cubicDualDomain H M := by
        rw [mem_cubicDualDomain_iff_eigenvalues hH]
        refine ⟨by linarith, fun i ↦ ?_⟩
        have hM_eq : lmin + M * a / 2 = M * δ / 2 := by
          dsimp [a, r₀]; field_simp [hM.ne']; ring
        have h1 : 0 < M * δ / 2 := by positivity
        linarith [hlmin_le i, hM_eq]
      have hlow : ∀ (ha' : a ∈ cubicDualDomain H M),
          a ≤ ‖(cubicShiftEquiv H M ha').symm v‖ := fun ha' ↦ by
        have hterm : (c₀ / (lam i₀ + M * a / 2)) ^ 2 ≤
            ‖(cubicShiftEquiv H M ha').symm v‖ ^ 2 := by
          rw [norm_sq_cubicShiftEquiv_symm_eq_sum v hH ha']
          exact Finset.single_le_sum
            (f := fun i : Fin n ↦ (b.repr v i / (lam i + M * a / 2)) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        have hden_eq : lam i₀ + M * a / 2 = M * δ / 2 := by
          rw [show lam i₀ = lmin from hi₀_eq]
          dsimp [a, r₀]; field_simp [hM.ne']; ring
        have hratio : r₀ + 1 ≤ |c₀| / (M * δ / 2) := by
          have h1 : δ * (M * (r₀ + 1)) ≤ |c₀| :=
            (le_div_iff₀ (by positivity : 0 < M * (r₀ + 1))).mp hδ_le_c
          rw [le_div_iff₀ (by positivity : 0 < M * δ / 2)]
          nlinarith
        have hratio_sq : a ^ 2 ≤ (c₀ / (lam i₀ + M * a / 2)) ^ 2 := by
          rw [hden_eq, div_pow]
          have ha_nonneg : 0 ≤ a := by linarith
          have ha_le : a ≤ |c₀| / (M * δ / 2) := (by linarith : a ≤ r₀ + 1).trans hratio
          have hsq : a ^ 2 ≤ (|c₀| / (M * δ / 2)) ^ 2 := by nlinarith
          rwa [div_pow, sq_abs] at hsq
        nlinarith [norm_nonneg ((cubicShiftEquiv H M ha').symm v), hratio_sq.trans hterm,
          (by linarith : 0 ≤ a)]
      have hcoer : ∀ u : EuclideanSpace ℝ (Fin n),
          (M * Δ / 2) * ‖u‖ ^ 2 ≤ ⟪cubicShiftOp H M R u, u⟫ := fun u ↦ by
        have hlow_sum : lmin * ‖u‖ ^ 2 ≤ ⟪H u, u⟫ := by
          rw [inner_eigen_eq hH u, norm_sq_eigen_eq b u, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlmin_le i) (sq_nonneg _)
        have hMR_eq : lmin + M * R / 2 = M * Δ / 2 := by
          dsimp [R, r₀]; field_simp [hM.ne']; ring
        simp only [cubicShiftOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq]
        nlinarith [hlow_sum, hMR_eq]
      have hhigh : ∀ (hR' : R ∈ cubicDualDomain H M),
          ‖(cubicShiftEquiv H M hR').symm v‖ ≤ R := fun hR' ↦
        (norm_cubicShiftEquiv_symm_le_of_coercive v hM hΔ1 (le_max_right 1 _) hcoer hR').trans
          (by linarith)
      obtain ⟨r, hrIcc, hr, hsec⟩ := exists_secular_root_on_Icc v hH hM haR ha_mem hlow hhigh
      exact ⟨r, hr, by rw [hr₀_max]; exact le_trans (by linarith) hrIcc.1, hsec⟩

end CubicSubproblem

end Papers.arxiv_2401_05063
