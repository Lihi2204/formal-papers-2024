module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.DiscretizedRiemann

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preconditioned Jump Residuals and Midpoint Cubic Small-Substep Bounds

Unconditioned and preconditioned Dirac-sum weak* jump residuals, two-sided invertible
preconditioner total-variation equivalence, midpoint Taylor cubic jump-residual bounds along a
simple wave curve, and global $O(\sum_{k, i} |\zeta_k^{(i)}|^3) / O(\eta^2 \sum_k |\zeta_k|)$
small-substep residual bounds for the discretized generalized Riemann solution from Section 3.2
and Section 4.2 of Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front
tracking scheme* (`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin N)` under standard
Lean axioms.

## Main declarations

* `jumpResidualVec`, `jumpResidualVec_eq_zero_of_hasRankineHugoniot`,
  `simpleWave_midpoint_jumpResidual_bound`.
* `rayJumpResidual`, `preconditionedJumpResidual`, `weakStarResidual_dgRSApprox`,
  `dgRSPreconditionedResidual_eq_double_sum`.
* `preconditionedJumpResidual_variation_bounds`, `dgRSPreconditionedResidual_variation_le_cubic`.

## Source correspondence

* Single-wave midpoint Taylor cubic jump-residual and speed expansion (`\eqref{fexp}`,
  `\eqref{smRes}`, `\eqref{Res*s}`): `jumpResidualVec`,
  `jumpResidualVec_eq_zero_of_hasRankineHugoniot`, `simpleWave_midpoint_jumpResidual_bound`.
* Preconditioned Dirac-sum jump residual, total-variation equivalence, and dgRS cubic small-substep
  estimate (`\eqref{pRes}`, `\eqref{dgRSres}`): `rayJumpResidual`,
  `preconditionedJumpResidual`, `weakStarResidual_dgRSApprox`,
  `dgRSPreconditionedResidual_eq_double_sum`, `preconditionedJumpResidual_variation_bounds`,
  `dgRSPreconditionedResidual_variation_le_cubic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped ENNReal NNReal

/-! ### Preconditioned Jump Residuals and Midpoint Cubic Small-Substep Bounds -/

section PreconditionedJumpResiduals

variable {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)

/-- Single-jump Rankine–Hugoniot defect vector $[f] - s [q]$. -/
@[expose] def jumpResidualVec (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uL uR : EuclideanSpace ℝ (Fin N)) (s : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (f uR - f uL) - s • (q uR - q uL)

/-- Definitional formula for `jumpResidualVec`. -/
theorem jumpResidualVec_def (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uL uR : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    jumpResidualVec q f uL uR s = (f uR - f uL) - s • (q uR - q uL) := by
  rfl

/-- Zero defect of a zero-amplitude jump `[u] = 0`. -/
@[simp] theorem jumpResidualVec_self (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) (s : ℝ) : jumpResidualVec q f u u s = 0 := by
  rw [jumpResidualVec_def, sub_self, sub_self, smul_zero, sub_zero]

/-- Exact Rankine–Hugoniot jumps (shocks and contacts) have zero `jumpResidualVec`. -/
theorem jumpResidualVec_eq_zero_of_hasRankineHugoniot {uL uR : EuclideanSpace ℝ (Fin N)} {s : ℝ}
    (hrh : L.HasRankineHugoniot uL uR s) : jumpResidualVec L.conserved L.flux uL uR s = 0 :=
  sub_eq_zero.mpr hrh.2.2

private lemma norm_sub_le_of_hasDerivAt_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b C : ℝ} (hd : ∀ τ ∈ uIcc a b, HasDerivAt g (g' τ) τ)
    (hc : ContinuousOn g' (uIcc a b)) (hb : ∀ τ ∈ uIcc a b, ‖g' τ‖ ≤ C) :
    ‖g b - g a‖ ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hb τ (uIoc_subset_uIcc hτ)

/-- **Midpoint Taylor cubic jump-residual bound along a simple wave curve**: for
$u_+ = W_k(u_-, \zeta)$ and midpoint $\bar{u} = W_k(u_-, \zeta / 2)$, under boundedness and
Lipschitz continuity of $r_k$, $Dq \cdot r_k$, and $r_k \cdot \nabla \lambda_k$ on $S$, the
midpoint Rankine–Hugoniot defect $[f] - \lambda_k(\bar{u})[q]$ is $O(|\zeta|^3)$, the endpoint
average speed is $\lambda_k(\bar{u}) + O(\zeta^2)$, and $|s - \lambda_k(\bar{u})| \le C_s \zeta^2$
yields $\lVert [f] - s [q] \rVert \le C |\zeta|^3$. -/
theorem simpleWave_midpoint_jumpResidual_bound {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k uL)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2), W.simpleCurve k uL (ζ / 2 + τ) ∈ S)
    {Mr Mq Mnl Lnl Lq : ℝ} (hMr0 : 0 ≤ Mr) (_hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖) :
    let uBar := W.simpleCurve k uL (ζ / 2)
    let uR := W.simpleCurve k uL ζ
    ‖jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar)‖ ≤
      (Mr * (Lnl * Mq + Mnl * Lq) / 4) * |ζ| ^ 3 ∧
    |(L.eigenval k uL + L.eigenval k uR) / 2 - L.eigenval k uBar| ≤ (Lnl * Mr / 4) * ζ ^ 2 ∧
    ∀ {s Cs : ℝ}, |s - L.eigenval k uBar| ≤ Cs * ζ ^ 2 →
      ‖jumpResidualVec L.conserved L.flux uL uR s‖ ≤
        (Mr * (Lnl * Mq + Mnl * Lq) / 4 + Cs * Mq) * |ζ| ^ 3 := by
  intro uBar uR
  let I := uIcc (-ζ / 2) (ζ / 2)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ W.simpleCurve k uL (ζ / 2 + τ)
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ fderiv ℝ L.conserved u (L.eigenvec k u)
  have hsub0 : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
  have h0_mem : (0 : ℝ) ∈ I := by
    rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)]; constructor <;> linarith
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)]; constructor <;> linarith
  have hτ_abs : ∀ τ ∈ I, |τ| ≤ |ζ| / 2 := fun τ hτ ↦ by
    rw [abs_le]; rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)] at hτ
      exact ⟨by linarith [abs_of_nonneg h0, hτ.1], by linarith [abs_of_nonneg h0, hτ.2]⟩
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)] at hτ
      exact ⟨by linarith [abs_of_nonpos h0, hτ.1], by linarith [abs_of_nonpos h0, hτ.2]⟩
  have hτ_shift : ∀ τ ∈ I, ζ / 2 + τ ∈ W.simpleDomain k uL := fun τ hτ ↦ hsub0 <| by
    rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)] at hτ
      rw [uIcc_of_le h0]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)] at hτ
      rw [uIcc_of_ge h0]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hγ_dom : ∀ τ ∈ I, γ τ ∈ L.domain :=
    fun τ hτ ↦ W.simpleCurve_mem_domain k uL huL _ (hτ_shift τ hτ)
  have hd_γ : ∀ τ ∈ I, HasDerivAt γ (L.eigenvec k (γ τ)) τ := fun τ hτ ↦ by
    have h := (W.hasDerivAt_simpleCurve k uL huL (ζ / 2 + τ) (hτ_shift τ hτ)).scomp τ
      ((hasDerivAt_id τ).const_add (ζ / 2))
    rw [one_smul] at h; exact h
  have hc_γ : ContinuousOn γ I := fun τ hτ ↦ (hd_γ τ hτ).continuousAt.continuousWithinAt
  have hc_r : ContinuousOn (fun τ ↦ L.eigenvec k (γ τ)) I :=
    (L.contDiffOn_eigenvec k).continuousOn.comp hc_γ hγ_dom
  have hc_V : ContinuousOn (fun τ ↦ V (γ τ)) I :=
    ((L.contDiffOn_conserved.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)).comp
      hc_γ hγ_dom).clm_apply hc_r
  have hc_nl : ContinuousOn (fun τ ↦ L.charNonlinearity k (γ τ)) I :=
    (((L.contDiffOn_eigenval k).continuousOn_fderiv_of_isOpen L.isOpen_domain le_rfl).comp
      hc_γ hγ_dom).clm_apply hc_r
  have hc_eig : ContinuousOn (fun τ ↦ L.eigenval k (γ τ)) I :=
    (L.contDiffOn_eigenval k).continuousOn.comp hc_γ hγ_dom
  have hγ0 : γ 0 = uBar := by simp [γ, uBar]
  have hγL : γ (-ζ / 2) = uL := by
    dsimp [γ]; rw [show ζ / 2 + -ζ / 2 = 0 by ring, W.simpleCurve_zero k uL huL]
  have hγR : γ (ζ / 2) = uR := by dsimp [γ, uR]; rw [show ζ / 2 + ζ / 2 = ζ by ring]
  have hsub_I : ∀ {τ : ℝ}, τ ∈ I → uIcc 0 τ ⊆ I :=
    fun hτ ↦ ordConnected_uIcc.uIcc_subset h0_mem hτ
  have hdist_γ : ∀ τ ∈ I, ‖γ τ - uBar‖ ≤ Mr * |τ| := fun τ hτ ↦ by
    rw [← hγ0]
    simpa only [sub_zero] using norm_sub_le_of_hasDerivAt_uIcc
      (fun σ hσ ↦ hd_γ σ (hsub_I hτ hσ)) (hc_r.mono (hsub_I hτ))
      (fun σ hσ ↦ hMr _ (hS σ (hsub_I hτ hσ)))
  have heig_quad : ∀ τ ∈ I,
      |L.eigenval k (γ τ) - τ * L.charNonlinearity k uBar - L.eigenval k uBar| ≤
        Lnl * Mr * τ ^ 2 := fun τ hτ ↦ by
    let φ : ℝ → ℝ := fun σ ↦ L.eigenval k (γ σ) - σ * L.charNonlinearity k uBar
    let φ' : ℝ → ℝ := fun σ ↦ L.charNonlinearity k (γ σ) - L.charNonlinearity k uBar
    have hd_φ : ∀ σ ∈ uIcc 0 τ, HasDerivAt φ (φ' σ) σ := fun σ hσ ↦ by
      have hd1 : HasDerivAt (fun s ↦ L.eigenval k (γ s)) (L.charNonlinearity k (γ σ)) σ :=
        (L.differentiableAt_eigenval k (hγ_dom σ (hsub_I hτ hσ))).hasFDerivAt.comp_hasDerivAt
          σ (hd_γ σ (hsub_I hτ hσ))
      have hd2 := (hasDerivAt_id σ).mul_const (L.charNonlinearity k uBar)
      rw [one_mul] at hd2; exact hd1.sub hd2
    have hbd_φ : ∀ σ ∈ uIcc 0 τ, ‖φ' σ‖ ≤ Lnl * Mr * |τ| := fun σ hσ ↦ by
      have hσI : σ ∈ I := hsub_I hτ hσ
      have hσ_le : |σ| ≤ |τ| := by
        rcases le_total 0 τ with h0 | h0
        · rw [uIcc_of_le h0] at hσ; rw [abs_of_nonneg hσ.1, abs_of_nonneg h0]; exact hσ.2
        · rw [uIcc_of_ge h0] at hσ; rw [abs_of_nonpos hσ.2, abs_of_nonpos h0]; linarith [hσ.1]
      rw [Real.norm_eq_abs]
      calc |L.charNonlinearity k (γ σ) - L.charNonlinearity k uBar|
          ≤ Lnl * ‖γ σ - uBar‖ := hLnl _ (hS σ hσI) _ (hγ0 ▸ hS 0 h0_mem)
        _ ≤ Lnl * (Mr * |σ|) := mul_le_mul_of_nonneg_left (hdist_γ σ hσI) hLnl0
        _ ≤ Lnl * Mr * |τ| := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hσ_le (mul_nonneg hLnl0 hMr0)
    have hmvt := norm_sub_le_of_hasDerivAt_uIcc hd_φ
      ((hc_nl.sub continuousOn_const).mono (hsub_I hτ)) hbd_φ
    have hφ0 : φ 0 = L.eigenval k uBar := by simp [φ, hγ0]
    have hsq_eq : Lnl * Mr * |τ| * |τ| = Lnl * Mr * τ ^ 2 := by
      calc Lnl * Mr * |τ| * |τ| = Lnl * Mr * |τ| ^ 2 := by ring
        _ = Lnl * Mr * τ ^ 2 := by rw [sq_abs]
    rwa [hφ0, Real.norm_eq_abs, sub_zero, hsq_eq] at hmvt
  have havg_speed : |(L.eigenval k uL + L.eigenval k uR) / 2 - L.eigenval k uBar| ≤
      (Lnl * Mr / 4) * ζ ^ 2 := by
    have h1 := heig_quad (-ζ / 2) left_mem_uIcc; rw [hγL] at h1
    have h2 := heig_quad (ζ / 2) right_mem_uIcc; rw [hγR] at h2
    have hsplit_avg : (L.eigenval k uL + L.eigenval k uR) / 2 - L.eigenval k uBar =
        ((L.eigenval k uL - (-ζ / 2) * L.charNonlinearity k uBar - L.eigenval k uBar) +
         (L.eigenval k uR - (ζ / 2) * L.charNonlinearity k uBar - L.eigenval k uBar)) / 2 := by
      ring
    rw [hsplit_avg, abs_div, Nat.abs_ofNat]
    linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
  let w₀ : EuclideanSpace ℝ (Fin N) := L.charNonlinearity k uBar • V uBar
  let H : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦
    L.flux (γ τ) - L.eigenval k uBar • L.conserved (γ τ) - ((2⁻¹ : ℝ) * τ ^ 2) • w₀
  let H' : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦
    (L.eigenval k (γ τ) - L.eigenval k uBar) • V (γ τ) - τ • w₀
  have hd_q : ∀ τ ∈ I, HasDerivAt (fun s ↦ L.conserved (γ s)) (V (γ τ)) τ := fun τ hτ ↦
    (L.differentiableAt_conserved (hγ_dom τ hτ)).hasFDerivAt.comp_hasDerivAt τ (hd_γ τ hτ)
  have hd_H : ∀ τ ∈ I, HasDerivAt H (H' τ) τ := fun τ hτ ↦ by
    have hdf : HasDerivAt (fun s ↦ L.flux (γ s)) (L.eigenval k (γ τ) • V (γ τ)) τ := by
      have h := (L.differentiableAt_flux (hγ_dom τ hτ)).hasFDerivAt.comp_hasDerivAt τ (hd_γ τ hτ)
      rwa [L.generalized_eigenvalue k _ (hγ_dom τ hτ)] at h
    have hd_quad : HasDerivAt (fun s : ℝ ↦ ((2⁻¹ : ℝ) * s ^ 2) • w₀) (τ • w₀) τ := by
      have h := ((hasDerivAt_pow 2 τ).const_mul (2⁻¹ : ℝ)).smul_const w₀
      rwa [show (2⁻¹ : ℝ) * ((2 : ℕ) * τ ^ (2 - 1)) = τ by norm_num; ring] at h
    have htot := (hdf.sub ((hd_q τ hτ).const_smul (L.eigenval k uBar))).sub hd_quad
    rwa [← sub_smul] at htot
  have hc_H' : ContinuousOn H' I :=
    ((hc_eig.sub continuousOn_const).smul hc_V).sub (continuousOn_id.smul continuousOn_const)
  have hbd_H' : ∀ τ ∈ I, ‖H' τ‖ ≤ (Mr * (Lnl * Mq + Mnl * Lq) / 4) * ζ ^ 2 := fun τ hτ ↦ by
    have hdecomp : H' τ =
        (L.eigenval k (γ τ) - τ * L.charNonlinearity k uBar - L.eigenval k uBar) • V (γ τ) +
        (τ * L.charNonlinearity k uBar) • (V (γ τ) - V uBar) := by dsimp only [H', w₀]; module
    have hτ2 : τ ^ 2 ≤ ζ ^ 2 / 4 := by
      have hsq : |τ| ^ 2 ≤ (|ζ| / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hτ_abs τ hτ) 2
      rwa [sq_abs, div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have ht1 : ‖(L.eigenval k (γ τ) - τ * L.charNonlinearity k uBar - L.eigenval k uBar) •
        V (γ τ)‖ ≤ Lnl * Mr * Mq * τ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (heig_quad τ hτ) (hMq _ (hS τ hτ)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht2 : ‖(τ * L.charNonlinearity k uBar) • (V (γ τ) - V uBar)‖ ≤
        Mnl * Lq * Mr * τ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hV_diff : ‖V (γ τ) - V uBar‖ ≤ Lq * (Mr * |τ|) :=
        (hLq _ (hS τ hτ) _ (hγ0 ▸ hS 0 h0_mem)).trans
          (mul_le_mul_of_nonneg_left (hdist_γ τ hτ) hLq0)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hMnl _ (hγ0 ▸ hS 0 h0_mem)) (abs_nonneg _))
        hV_diff (norm_nonneg _) (mul_nonneg (abs_nonneg _) hMnl0)).trans_eq
        (by calc |τ| * Mnl * (Lq * (Mr * |τ|)) = Mnl * Lq * Mr * |τ| ^ 2 := by ring
          _ = Mnl * Lq * Mr * τ ^ 2 := by rw [sq_abs])
    rw [hdecomp]
    calc ‖(L.eigenval k (γ τ) - τ * L.charNonlinearity k uBar - L.eigenval k uBar) • V (γ τ) +
          (τ * L.charNonlinearity k uBar) • (V (γ τ) - V uBar)‖
        ≤ Lnl * Mr * Mq * τ ^ 2 + Mnl * Lq * Mr * τ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ = Mr * (Lnl * Mq + Mnl * Lq) * τ ^ 2 := by ring
      _ ≤ Mr * (Lnl * Mq + Mnl * Lq) * (ζ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hτ2 (by positivity)
      _ = (Mr * (Lnl * Mq + Mnl * Lq) / 4) * ζ ^ 2 := by ring
  have hH_sub : H (ζ / 2) - H (-ζ / 2) =
      jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar) := by
    dsimp only [H, jumpResidualVec]
    rw [hγR, hγL, show (-ζ / 2) ^ 2 = (ζ / 2) ^ 2 by ring]; module
  have hlen : |ζ / 2 - -ζ / 2| = |ζ| := by rw [show ζ / 2 - -ζ / 2 = ζ by ring]
  have hmid_res : ‖jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar)‖ ≤
      (Mr * (Lnl * Mq + Mnl * Lq) / 4) * |ζ| ^ 3 := by
    rw [← hH_sub]
    exact (norm_sub_le_of_hasDerivAt_uIcc hd_H hc_H' hbd_H').trans_eq
      (by rw [hlen, ← sq_abs]; ring)
  have hq_sub : ‖L.conserved uR - L.conserved uL‖ ≤ Mq * |ζ| := by
    have h := norm_sub_le_of_hasDerivAt_uIcc hd_q hc_V fun τ hτ ↦ hMq _ (hS τ hτ)
    rwa [hγR, hγL, hlen] at h
  refine ⟨hmid_res, havg_speed, fun {s Cs} hs ↦ ?_⟩
  have hs' : |L.eigenval k uBar - s| ≤ Cs * |ζ| ^ 2 := by rwa [abs_sub_comm, sq_abs]
  have hCs_abs : |L.eigenval k uBar - s| * ‖L.conserved uR - L.conserved uL‖ ≤
      Cs * Mq * |ζ| ^ 3 :=
    (mul_le_mul hs' hq_sub (norm_nonneg _) ((abs_nonneg _).trans hs')).trans_eq (by ring)
  have hsplit_s : jumpResidualVec L.conserved L.flux uL uR s =
      jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar) +
      (L.eigenval k uBar - s) • (L.conserved uR - L.conserved uL) := by
    dsimp only [jumpResidualVec]; module
  have h2 : ‖(L.eigenval k uBar - s) • (L.conserved uR - L.conserved uL)‖ ≤
      Cs * Mq * |ζ| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]; exact hCs_abs
  rw [hsplit_s]
  exact ((norm_add_le _ _).trans (add_le_add hmid_res h2)).trans_eq (by ring)

/-- Unconditioned Dirac-sum residual measure $\sum_j ([f]_j - s_j [q]_j) \delta_{s_j t}$. -/
noncomputable def rayJumpResidual {m : ℕ}
    (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uLevel : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (s : Fin m → ℝ) (t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ j : Fin m, VectorMeasure.dirac (s j * t)
    (jumpResidualVec q f (uLevel j.castSucc) (uLevel j.succ) (s j))

/-- Preconditioned Dirac-sum residual measure $\sum_j A_j ([f]_j - s_j [q]_j) \delta_{s_j t}$. -/
noncomputable def preconditionedJumpResidual {m : ℕ}
    (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uLevel : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) (s : Fin m → ℝ)
    (A : Fin m → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
  ∑ j : Fin m, VectorMeasure.dirac (s j * t)
    (A j (jumpResidualVec q f (uLevel j.castSucc) (uLevel j.succ) (s j)))

/-- Exact weak* residual of `dgRSApprox` at $t > 0$ via `weakStarResidual_piecewiseFromLevels`. -/
theorem weakStarResidual_dgRSApprox (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N))
    (ζ : Fin N → ℝ) (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ)
    {s : ∀ k : Fin N, Fin (M k) → ℝ} (hs : StrictMono (dgRSFlatSpeed M s))
    {t : ℝ} (ht : 0 < t) :
    let uFlat := dgRSFlatLevel W w uL ζ M subStrength
    let sFlat := dgRSFlatSpeed M s
    have hξ : StrictMono (fun j ↦ sFlat j * t) := fun _ _ hab ↦
      mul_lt_mul_of_pos_right (hs hab) ht
    weakStarResidual (boundedVariationOn_comp_piecewiseFromLevels L.flux uFlat hξ)
      (∑ j : Fin (∑ k : Fin N, M k), VectorMeasure.dirac (sFlat j * t)
        (-deriv (fun τ ↦ sFlat j * τ) t • (L.conserved (uFlat j.succ) -
          L.conserved (uFlat j.castSucc)))) =
      rayJumpResidual L.conserved L.flux uFlat sFlat t := by
  intro uFlat sFlat hξ
  rw [weakStarResidual_piecewiseFromLevels L.conserved L.flux uFlat (fun j τ ↦ sFlat j * τ) hξ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : deriv (fun τ ↦ sFlat j * τ) t = sFlat j :=
    ((hasDerivAt_id t).const_mul (sFlat j)).deriv.trans (mul_one _)
  rw [hd]; rfl

/-- Double-sum formula for the preconditioned residual of `dgRSApprox` across families $k$ and
sub-waves $i$. -/
theorem dgRSPreconditionedResidual_eq_double_sum (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N))
    (ζ : Fin N → ℝ) {M : Fin N → ℕ} (hM : ∀ k, 0 < M k)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (A : ∀ k : Fin N, Fin (M k) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (t : ℝ) :
    preconditionedJumpResidual L.conserved L.flux (dgRSFlatLevel W w uL ζ M subStrength)
      (dgRSFlatSpeed M s)
      (fun j ↦ A (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2) t =
    ∑ k : Fin N, ∑ i : Fin (M k),
      VectorMeasure.dirac (s k i * t)
        (A k i (jumpResidualVec L.conserved L.flux
          (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
          (dgRSSubLevel W w uL ζ M subStrength k i.succ) (s k i))) := by
  rw [preconditionedJumpResidual]
  simp_rw [dgRSFlatSpeed_apply, dgRSFlatLevel_castSucc, dgRSFlatLevel_succ W w uL ζ hM]
  let eqv : Fin (∑ k : Fin N, M k) ≃ Σ k : Fin N, Fin (M k) :=
    (dgRSIndexOrderIso M).toEquiv.trans ofLex
  exact (Fintype.sum_equiv eqv _ (fun p : Σ k : Fin N, Fin (M k) ↦
    VectorMeasure.dirac (s p.1 p.2 * t)
      (A p.1 p.2 (jumpResidualVec L.conserved L.flux
        (dgRSSubLevel W w uL ζ M subStrength p.1 p.2.castSucc)
        (dgRSSubLevel W w uL ζ M subStrength p.1 p.2.succ) (s p.1 p.2))))
    fun _ ↦ rfl).trans (Fintype.sum_sigma _)

/-- Two-sided total-variation equivalence $\frac{1}{K} \lVert \mathcal{R} \rVert_M \le
\lVert \mathcal{R}^P \rVert_M \le K \lVert \mathcal{R} \rVert_M$ for uniformly bounded invertible
preconditioners at distinct jump speeds ($t \ne 0$). -/
theorem preconditionedJumpResidual_variation_bounds {m : ℕ}
    (q f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uLevel : Fin (m + 1) → EuclideanSpace ℝ (Fin N)) {s : Fin m → ℝ} (hs : Function.Injective s)
    (A : Fin m → EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {K : ℝ} (hK : 0 < K)
    (hA : ∀ j : Fin m, ‖(A j : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ K)
    (hAinv : ∀ j : Fin m,
      ‖((A j).symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ K)
    {t : ℝ} (ht : t ≠ 0) :
    K⁻¹ * (rayJumpResidual q f uLevel s t).variation.real Set.univ ≤
      (preconditionedJumpResidual q f uLevel s
        (fun j ↦ (A j : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
        t).variation.real Set.univ ∧
    (preconditionedJumpResidual q f uLevel s
        (fun j ↦ (A j : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
        t).variation.real Set.univ ≤
      K * (rayJumpResidual q f uLevel s t).variation.real Set.univ := by
  have hinj : Function.Injective (fun j : Fin m ↦ s j * t) :=
    fun i j h ↦ hs (mul_right_cancel₀ ht h)
  have hreal : ∀ mass : Fin m → EuclideanSpace ℝ (Fin N),
      (∑ j : Fin m, VectorMeasure.dirac (s j * t) (mass j)).variation.real Set.univ =
        ∑ j : Fin m, ‖mass j‖ := fun mass ↦ by
    rw [Measure.real_def, variation_sum_dirac_of_injective hinj mass,
      ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
    exact Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _
  rw [rayJumpResidual, preconditionedJumpResidual, hreal, hreal, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · let r := jumpResidualVec q f (uLevel j.castSucc) (uLevel j.succ) (s j)
    let Aj : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := A j
    let Aj_inv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := (A j).symm
    have hle : ‖r‖ ≤ K * ‖Aj r‖ := calc
      ‖r‖ = ‖Aj_inv (Aj r)‖ := by dsimp [Aj, Aj_inv]; rw [(A j).symm_apply_apply]
      _ ≤ ‖Aj_inv‖ * ‖Aj r‖ := Aj_inv.le_opNorm _
      _ ≤ K * ‖Aj r‖ := mul_le_mul_of_nonneg_right (hAinv j) (norm_nonneg _)
    exact (inv_mul_le_iff₀ hK).mpr hle
  · let Aj : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := A j
    exact (Aj.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _))

/-- **Global dgRS preconditioned residual $O(\sum_{k, i} |\zeta_k^{(i)}|^3)$ and
$O(\eta^2 \sum_k |\zeta_k|)$ small-substep bounds**: when every family is either an exact
Rankine–Hugoniot jump or a sub-split rarefaction / weak wave ($|\zeta_k| \le \eta$) satisfying
$\lVert [f]_k^{(i)} - s_k^{(i)} [q]_k^{(i)} \rVert \le C |\zeta_k^{(i)}|^3$, the total variation of
`preconditionedJumpResidual` is bounded by $K C \sum_{k, i} |\zeta_k^{(i)}|^3$ and
$K C \eta^2 \sum_k |\zeta_k|$. -/
theorem dgRSPreconditionedResidual_variation_le_cubic (w : Fin N → ℝ)
    (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ) {η : ℝ} (hη : 0 < η)
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ}
    (hsplit : IsRarefactionSubSplit L ζ η M subStrength)
    (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (A : ∀ k : Fin N, Fin (M k) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hA : ∀ k i, ‖A k i‖ ≤ K)
    (hcubic : ∀ k : Fin N,
      (∀ i : Fin (M k), jumpResidualVec L.conserved L.flux
        (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
        (dgRSSubLevel W w uL ζ M subStrength k i.succ) (s k i) = 0) ∨
      (((L.IsGenuinelyNonlinear k ∧ 0 ≤ ζ k) ∨ |ζ k| ≤ η) ∧
        ∀ i : Fin (M k), ‖jumpResidualVec L.conserved L.flux
          (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
          (dgRSSubLevel W w uL ζ M subStrength k i.succ) (s k i)‖ ≤ C * |subStrength k i| ^ 3))
    (t : ℝ) :
    (preconditionedJumpResidual L.conserved L.flux (dgRSFlatLevel W w uL ζ M subStrength)
        (dgRSFlatSpeed M s)
        (fun j ↦ A (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2)
        t).variation.real Set.univ ≤
      K * C * ∑ k : Fin N, ∑ i : Fin (M k), |subStrength k i| ^ 3 ∧
    (preconditionedJumpResidual L.conserved L.flux (dgRSFlatLevel W w uL ζ M subStrength)
        (dgRSFlatSpeed M s)
        (fun j ↦ A (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2)
        t).variation.real Set.univ ≤
      K * C * η ^ 2 * ∑ k : Fin N, |ζ k| := by
  let r (k : Fin N) (i : Fin (M k)) := jumpResidualVec L.conserved L.flux
    (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
    (dgRSSubLevel W w uL ζ M subStrength k i.succ) (s k i)
  let uFlat := dgRSFlatLevel W w uL ζ M subStrength
  let sFlat := dgRSFlatSpeed M s
  let AFlat := fun j : Fin (∑ k : Fin N, M k) ↦
    A (ofLex (dgRSIndexOrderIso M j)).1 (ofLex (dgRSIndexOrderIso M j)).2
  have hvar_flat : (preconditionedJumpResidual L.conserved L.flux uFlat sFlat AFlat
      t).variation.real Set.univ ≤ ∑ k : Fin N, ∑ i : Fin (M k), ‖A k i (r k i)‖ := by
    have hle_enn := variation_sum_dirac_le (fun j ↦ sFlat j * t) fun j ↦
      AFlat j (jumpResidualVec L.conserved L.flux (uFlat j.castSucc) (uFlat j.succ) (sFlat j))
    have hfin := (ENNReal.sum_lt_top.mpr fun j (_ : j ∈ Finset.univ) ↦
      eNorm_lt_top (x := AFlat j (jumpResidualVec L.conserved L.flux (uFlat j.castSucc)
        (uFlat j.succ) (sFlat j)))).ne
    have hle_real : (preconditionedJumpResidual L.conserved L.flux uFlat sFlat AFlat
        t).variation.real Set.univ ≤ ∑ j : Fin (∑ k : Fin N, M k),
          ‖AFlat j (jumpResidualVec L.conserved L.flux (uFlat j.castSucc) (uFlat j.succ)
            (sFlat j))‖ := by
      rw [Measure.real_def, preconditionedJumpResidual]
      exact (ENNReal.toReal_mono hfin hle_enn).trans_eq
        ((ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top).trans
          (Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _))
    refine hle_real.trans_eq ?_
    dsimp only [AFlat, uFlat, sFlat]
    simp_rw [dgRSFlatSpeed_apply, dgRSFlatLevel_castSucc, dgRSFlatLevel_succ W w uL ζ hsplit.1]
    let eqv : Fin (∑ k : Fin N, M k) ≃ Σ k : Fin N, Fin (M k) :=
      (dgRSIndexOrderIso M).toEquiv.trans ofLex
    exact (Fintype.sum_equiv eqv _ (fun p : Σ k : Fin N, Fin (M k) ↦ ‖A p.1 p.2 (r p.1 p.2)‖)
      fun p ↦ rfl).trans (Fintype.sum_sigma _)
  have hterm_le : ∀ k : Fin N,
      (∑ i : Fin (M k), ‖A k i (r k i)‖) ≤ K * C * ∑ i : Fin (M k), |subStrength k i| ^ 3 ∧
      (∑ i : Fin (M k), ‖A k i (r k i)‖) ≤ K * C * (η ^ 2 * |ζ k|) := fun k ↦ by
    rcases hcubic k with hzero | ⟨hadm, hbd⟩
    · have h0 : (∑ i : Fin (M k), ‖A k i (r k i)‖) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by dsimp [r]; rw [hzero i, map_zero, norm_zero]
      rw [h0]
      exact ⟨mul_nonneg (mul_nonneg hK hC) (Finset.sum_nonneg fun _ _ ↦ by positivity),
        by positivity⟩
    · have h1 : (∑ i : Fin (M k), ‖A k i (r k i)‖) ≤
          K * C * ∑ i : Fin (M k), |subStrength k i| ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖A k i (r k i)‖
            ≤ ‖A k i‖ * ‖r k i‖ := (A k i).le_opNorm _
          _ ≤ K * (C * |subStrength k i| ^ 3) := mul_le_mul (hA k i) (hbd i) (norm_nonneg _) hK
          _ = K * C * |subStrength k i| ^ 3 := (mul_assoc K C _).symm
      exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
        (rarefactionSubSplit_sum_abs_cube_le hη hsplit hadm) (mul_nonneg hK hC))⟩
  refine ⟨hvar_flat.trans ?_, hvar_flat.trans ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (hterm_le k).1
  · refine (Finset.sum_le_sum fun k _ ↦ (hterm_le k).2).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PreconditionedJumpResiduals

end Papers.arxiv_2411_09086
