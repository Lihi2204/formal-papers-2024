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

public import Papers.arxiv_2411_09086.EulerLagrangian

import all Papers.arxiv_2411_09086.EulerLagrangian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Preconditioning and Cubic Simple-Wave Residual Bounds for Gas Dynamics

Pressure-segment integral averages, unconditioned and preconditioned Lagrangian jump residuals,
optimal preconditioned least-squares wave speed, and uniform $O(|[p]|^2)$ / $O(|[p]|^3)$ Taylor
bounds on compact positive-pressure subsets from Subsection 8.3 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

* `pressureAvg`, `pressureAvg_pos`, `pressureAvg_mul_sub_eq_integral`,
  `enthalpy_sub_eq_pressureAvg`, `specificVolume_sub_eq_pressureAvg`.
* `eulerUnconditionedResidual_eq`, `eulerBeta`, `eulerPreconditioner`,
  `eulerPreconditionedResidual`, `eulerPreconditionedResidual_simpleWave_eq`.
* `eulerLeastSquaresSpeed`, `eulerLeastSquaresResidual`, `eulerLeastSquaresSpeed_isMin`,
  `eulerSimpleWave_leastSquares_bounds`.

## Source correspondence

* Unconditioned Lagrangian jump-residual factorization (`\eqref{ucR}`):
  `eulerUnconditionedResidual_eq`.
* Pressure-segment integral averages and isentropic jump identities (`\eqref{hvj}`,
  `\eqref{gbrak}`): `pressureAvg`, `pressureAvg_pos`, `pressureAvg_mul_sub_eq_integral`,
  `enthalpy_sub_eq_pressureAvg`, `specificVolume_sub_eq_pressureAvg`.
* Simple-wave preconditioner, impedance ratio $\beta$, and preconditioned residual (`\eqref{AR}`):
  `eulerBeta`, `eulerPreconditioner`, `eulerPreconditionedResidual`,
  `eulerPreconditionedResidual_simpleWave_eq`.
* Preconditioned least-squares wavespeed and cubic residual bounds:
  `eulerLeastSquaresSpeed`, `eulerLeastSquaresResidual`, `eulerLeastSquaresSpeed_isMin`,
  `eulerSimpleWave_leastSquares_bounds`.

## Formalization Notes

* In equation `\eqref{AR}` (`scheme-1.6.tex` L8698–8715) and the subsequent expansion of $R_*$
  (L8749), the third component of the preconditioned simple-wave residual is written with a minus
  sign (`-a \langle \bar v - v \rangle`), whereas multiplying out `\eqref{ucR}` yields
  `+a (\bar v [p] - [h]) = +a \langle \bar v - v \rangle [p]`; the least-squares objective and
  optimal speed $a_*$ are unaffected because the squared norm depends only on `(a \langle \bar v - v
  \rangle)^2`.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology MeasureTheory intervalIntegral

private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 :=
  fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma hasDerivAt_fst_comp {g : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p s : ℝ}
    (hd : HasFDerivAt (Function.uncurry g) L (p, s)) :
    HasDerivAt (fun q ↦ g q s) (L (1, 0)) p := by
  change HasDerivAt (Function.uncurry g ∘ fun q ↦ (q, s)) (L (1, 0)) p
  exact hd.comp_hasDerivAt p ((hasDerivAt_id' p).prodMk (hasDerivAt_const p s))

private lemma lsq_quad_diff {β ε a a₀ ic dv : ℝ} (hε2 : ε ^ 2 = 1) (hic : ic ≠ 0)
    (ha₀ : (a₀ * ic) * (2 + (dv / ic) ^ 2) = ε * (β + 1)) :
    ((ε * β - a * ic) ^ 2 + (1 - ε * a * ic) ^ 2 + (a * dv) ^ 2) -
      ((ε * β - a₀ * ic) ^ 2 + (1 - ε * a₀ * ic) ^ 2 + (a₀ * dv) ^ 2) =
    (2 + (dv / ic) ^ 2) * (a * ic - a₀ * ic) ^ 2 := by
  have hdv : a * dv = (a * ic) * (dv / ic) := by field_simp [hic]
  have hdv₀ : a₀ * dv = (a₀ * ic) * (dv / ic) := by field_simp [hic]
  rw [hdv, hdv₀, mul_assoc ε a ic, mul_assoc ε a₀ ic]
  linear_combination 2 * (a * ic - a₀ * ic) * ha₀ + ((a * ic) ^ 2 - (a₀ * ic) ^ 2) * hε2

private lemma beta_sub_one_bound {ic ic2 c0 cMin M1 M2 dp D : ℝ}
    (hc0_pos : 0 < c0) (hc0_inv : c0⁻¹ ≤ cMin⁻¹) (hcMin_pos : 0 < cMin) (hM1_0 : 0 ≤ M1)
    (he1 : |ic - c0⁻¹| ≤ M1 * dp ^ 2 / 8) (he2 : |ic2 - (c0 ^ 2)⁻¹| ≤ M2 * dp ^ 2 / 8)
    (hdp2_le : dp ^ 2 ≤ D ^ 2) :
    |ic ^ 2 - ic2| ≤ (cMin⁻¹ * M1 / 4 + (M1 * D ^ 2 / 8) * (M1 / 8) + M2 / 8) * dp ^ 2 := by
  have hc0_ne : c0 ≠ 0 := ne_of_gt hc0_pos
  have hid : ic ^ 2 - ic2 = 2 * c0⁻¹ * (ic - c0⁻¹) + (ic - c0⁻¹) ^ 2 - (ic2 - (c0 ^ 2)⁻¹) := by
    field_simp [hc0_ne]; ring
  have h1 : |2 * c0⁻¹ * (ic - c0⁻¹)| ≤ cMin⁻¹ * M1 / 4 * dp ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (inv_pos.mpr hc0_pos)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc0_inv zero_le_two) he1 (abs_nonneg _)
      (mul_nonneg zero_le_two (inv_nonneg.mpr hcMin_pos.le))).trans_eq (by ring)
  have h2 : |(ic - c0⁻¹) ^ 2| ≤ (M1 * D ^ 2 / 8) * (M1 / 8) * dp ^ 2 := by
    rw [abs_pow]
    calc |ic - c0⁻¹| ^ 2 ≤ (M1 * dp ^ 2 / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he1 2
      _ = (M1 * dp ^ 2 / 8) * (M1 / 8) * dp ^ 2 := by ring
      _ ≤ (M1 * D ^ 2 / 8) * (M1 / 8) * dp ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdp2_le hM1_0)
              (by norm_num)) (div_nonneg hM1_0 (by norm_num))) (sq_nonneg _)
  rw [hid]
  have htri : |2 * c0⁻¹ * (ic - c0⁻¹) + (ic - c0⁻¹) ^ 2 - (ic2 - (c0 ^ 2)⁻¹)| ≤
      |2 * c0⁻¹ * (ic - c0⁻¹)| + |(ic - c0⁻¹) ^ 2| + |ic2 - (c0 ^ 2)⁻¹| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri, h1, h2, he2]

/-! ### Pressure-Segment Averages and Unconditioned Residual -/

/-- Pressure-segment integral average
$\langle g \rangle := \int_{-1/2}^{1/2} g(\bar{p} + \eta(p_r - p_l), s)\,d\eta$. -/
noncomputable def pressureAvg (g : ℝ → ℝ → ℝ) (pL pR s : ℝ) : ℝ :=
  ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), g ((pL + pR) / 2 + η * (pR - pL)) s

/-- Positivity of `pressureAvg g pL pR s` for continuous positive integrands on $(0, \infty)$. -/
theorem pressureAvg_pos {g : ℝ → ℝ → ℝ} {pL pR s : ℝ} (hpL : 0 < pL) (hpR : 0 < pR)
    (hcont : ContinuousOn (fun p ↦ g p s) (Ioi 0)) (hpos : ∀ p, 0 < p → 0 < g p s) :
    0 < pressureAvg g pL pR s := by
  have hseg : ∀ η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), 0 < (pL + pR) / 2 + η * (pR - pL) := fun η hη ↦ by
    have h1 : -2⁻¹ ≤ η ∧ η ≤ 2⁻¹ := by simpa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] using hη
    have ha : 0 ≤ 2⁻¹ - η := sub_nonneg.mpr h1.2
    have hb : 0 ≤ 2⁻¹ + η := by linarith [h1.1]
    have hab : (2⁻¹ - η) + (2⁻¹ + η) = 1 := by ring_nf
    have heq : (pL + pR) / 2 + η * (pR - pL) = (2⁻¹ - η) * pL + (2⁻¹ + η) * pR := by ring
    rw [heq]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hbpos : 0 < 2⁻¹ + η := by linarith
      nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hpL) (mul_nonneg hb hpR.le)
  have hc : ContinuousOn (fun η ↦ g ((pL + pR) / 2 + η * (pR - pL)) s) (uIcc (-2⁻¹) 2⁻¹) :=
    hcont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun η hη ↦ hseg η hη
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hc.intervalIntegrable
    (fun η hη ↦ hpos _ (hseg η (Ioo_subset_Icc_self hη |> fun h ↦ by
      rwa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)]))) (by norm_num)

/-- Change-of-variables identity $\langle g \rangle (p_r - p_l) = \int_{p_l}^{p_r} g(p, s)\,dp$. -/
theorem pressureAvg_mul_sub_eq_integral (g : ℝ → ℝ → ℝ) (pL pR s : ℝ) :
    pressureAvg g pL pR s * (pR - pL) = ∫ p in pL..pR, g p s := by
  by_cases h : pR - pL = 0
  · rw [sub_eq_zero.mp h]; simp
  · dsimp [pressureAvg]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (-2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (f := fun p ↦ g p s) (pR - pL) ((pL + pR) / 2)
    have hl : (pL + pR) / 2 + (pR - pL) * (-2⁻¹) = pL := by ring
    have hr : (pL + pR) / 2 + (pR - pL) * 2⁻¹ = pR := by ring
    rw [hl, hr, smul_eq_mul, mul_comm] at hcomp
    calc (∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), g ((pL + pR) / 2 + η * (pR - pL)) s) * (pR - pL)
        = (∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), g ((pL + pR) / 2 + (pR - pL) * η) s) * (pR - pL) := by
            congr 1; exact intervalIntegral.integral_congr fun η _ ↦ by ring_nf
      _ = _ := hcomp

/-- Isentropic enthalpy jump identity $[h] = \langle v \rangle [p]$. -/
theorem enthalpy_sub_eq_pressureAvg (H : ThermodynamicEnthalpy) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (s : ℝ) :
    H.enthalpy pR s - H.enthalpy pL s = pressureAvg H.specificVolume pL pR s * (pR - pL) := by
  have hsub := uIcc_subset_Ioi_of_pos hpL hpR
  rw [pressureAvg_mul_sub_eq_integral]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p hp ↦ H.hasDerivAt_enthalpy_fst (hsub hp) s)
    ((H.contDiffOn_specificVolume.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun p hp ↦ hsub hp).intervalIntegrable)).symm

/-- Isentropic specific-volume jump identity $[-v] = \langle 1 / c^2 \rangle [p]$. -/
theorem specificVolume_sub_eq_pressureAvg (H : ThermodynamicEnthalpy) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (s : ℝ) :
    H.specificVolume pL s - H.specificVolume pR s =
      pressureAvg (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹) pL pR s * (pR - pL) := by
  have hsub := uIcc_subset_Ioi_of_pos hpL hpR
  have hcont : ContinuousOn (fun p ↦ -((H.acousticImpedance p s) ^ 2)⁻¹) (uIcc pL pR) :=
    (((H.continuousOn_inv_acousticImpedance s).mono hsub).pow 2 |>.congr
      fun _ _ ↦ by simp [inv_pow]).neg
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p hp ↦ H.hasDerivAt_specificVolume_fst (hsub hp) s) hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg,
    ← pressureAvg_mul_sub_eq_integral (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹)] at h1
  linarith

/-- Lower-triangular factorization of the unconditioned jump residual $[f^L] - a [q^L]$. -/
theorem eulerUnconditionedResidual_eq (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    ((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
      a • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL) =
    (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0],
      ![(wL 0 + wR 0) / 2, (wL 1 + wR 1) / 2, 1]]).toEuclideanLin
      (vec3 ((wR 1 - wL 1) - a * (H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wR 2)))
        ((wR 0 - wL 0) - a * (wR 1 - wL 1))
        (a * ((H.specificVolume (wL 0) (wL 2) + H.specificVolume (wR 0) (wR 2)) / 2 *
          (wR 0 - wL 0) - (H.enthalpy (wR 0) (wR 2) - H.enthalpy (wL 0) (wL 2))))) := by
  refine ext_fin3 ?_ ?_ ?_ <;> (
    simp only [eulerLagrangianLaw_flux, eulerLagrangianLaw_conserved, eulerFluxL_zero,
      eulerFluxL_one, eulerFluxL_two, eulerConservedL_zero, eulerConservedL_one,
      eulerConservedL_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, vec3_zero, vec3_one, vec3_two]; ring)

/-! ### Simple-Wave Preconditioner and Least-Squares Residual -/

/-- Impedance average ratio $\beta := \langle 1/c \rangle^2 / \langle 1/c^2 \rangle$. -/
noncomputable def eulerBeta (H : ThermodynamicEnthalpy) (pL pR s : ℝ) : ℝ :=
  (pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s) ^ 2 /
    pressureAvg (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹) pL pR s

/-- Simple-wave preconditioner matrix $A$. -/
noncomputable def eulerPreconditioner (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := pressureAvg (fun p s ↦ (H.acousticImpedance p s)⁻¹) (wL 0) (wR 0) (wL 2) /
    pressureAvg (fun p s ↦ ((H.acousticImpedance p s) ^ 2)⁻¹) (wL 0) (wR 0) (wL 2)
  Matrix.of ![![r, 0, 0], ![0, 1, 0], ![-(wL 0 + wR 0) / 2, -(wL 1 + wR 1) / 2, 1]]

/-- Preconditioned Lagrangian jump residual $R = A([f^L] - a[q^L])$. -/
noncomputable def eulerPreconditionedResidual (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (eulerPreconditioner H wL wR).toEuclideanLin
    (((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
      a • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL))

/-- Preconditioned least-squares speed $a_*$ for a simple wave with sign $\varepsilon = \pm 1$. -/
noncomputable def eulerLeastSquaresSpeed (H : ThermodynamicEnthalpy) (ε : ℝ)
    (pL pR s : ℝ) : ℝ :=
  let ic := pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s
  let β := eulerBeta H pL pR s
  let dv := (H.specificVolume pL s + H.specificVolume pR s) / 2 -
    pressureAvg H.specificVolume pL pR s
  ε * (β + 1) / (ic * (2 + (dv / ic) ^ 2))

/-- Preconditioned least-squares residual $R_*$ at $a = a_*$. -/
noncomputable def eulerLeastSquaresResidual (H : ThermodynamicEnthalpy) (ε : ℝ)
    (wL wR : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  eulerPreconditionedResidual H wL wR (eulerLeastSquaresSpeed H ε (wL 0) (wR 0) (wL 2))

/-- Exact preconditioned simple-wave residual formula
$R = [p] (\varepsilon \beta - a \langle 1/c \rangle, 1 - \varepsilon a \langle 1/c \rangle,
a \langle \bar{v} - v \rangle)^\top$. -/
theorem eulerPreconditionedResidual_simpleWave_eq (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hs : wR 2 = wL 2) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hu : wR 1 - wL 1 = ε * ∫ p in (wL 0)..(wR 0), (H.acousticImpedance p (wL 2))⁻¹) (a : ℝ) :
    let dp := wR 0 - wL 0
    let ic := pressureAvg (fun p s ↦ (H.acousticImpedance p s)⁻¹) (wL 0) (wR 0) (wL 2)
    let β := eulerBeta H (wL 0) (wR 0) (wL 2)
    let dv := (H.specificVolume (wL 0) (wL 2) + H.specificVolume (wR 0) (wR 2)) / 2 -
      pressureAvg H.specificVolume (wL 0) (wR 0) (wL 2)
    eulerPreconditionedResidual H wL wR a =
      dp • vec3 (ε * β - a * ic) (1 - ε * a * ic) (a * dv) := by
  let pL : ℝ := wL 0; let pR : ℝ := wR 0; let s : ℝ := wL 2; let dp : ℝ := pR - pL
  let ic : ℝ := pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s
  let ic2 : ℝ := pressureAvg (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹) pL pR s
  have hpL0 : 0 < pL := (mem_eulerDomain_iff _).1 hwL
  have hpR0 : 0 < pR := (mem_eulerDomain_iff _).1 hwR
  have hic2_pos : 0 < ic2 := pressureAvg_pos hpL0 hpR0
    (((H.continuousOn_inv_acousticImpedance s).pow 2).congr fun _ _ ↦ by simp [inv_pow])
    (fun p hp ↦ inv_pos.mpr (sq_pos_of_pos (H.acousticImpedance_pos hp s)))
  have hftc_h := enthalpy_sub_eq_pressureAvg H hpL0 hpR0 s
  have hftc_v := specificVolume_sub_eq_pressureAvg H hpL0 hpR0 s
  have hu' : wR 1 - wL 1 = ε * (ic * dp) := by
    dsimp [ic, dp, pL, pR, s]
    rw [hu, ← pressureAvg_mul_sub_eq_integral (fun p η ↦ (H.acousticImpedance p η)⁻¹)]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have huc : wR 1 * pR - wL 1 * pL - a * (2⁻¹ * (wR 1) ^ 2 + H.enthalpy pR s -
        pR * H.specificVolume pR s - (2⁻¹ * (wL 1) ^ 2 + H.enthalpy pL s -
        pL * H.specificVolume pL s)) +
      (-(pL + pR) / 2) * (wR 1 - wL 1 - a * (H.specificVolume pL s - H.specificVolume pR s)) +
      (-(wL 1 + wR 1) / 2) * (pR - pL - a * (wR 1 - wL 1)) =
      a * ((H.specificVolume pL s + H.specificVolume pR s) / 2 * dp -
        (H.enthalpy pR s - H.enthalpy pL s)) := by dsimp [dp]; ring
  refine ext_fin3 ?_ ?_ ?_
  · simp only [eulerPreconditionedResidual, eulerPreconditioner, eulerLagrangianLaw_flux,
      eulerLagrangianLaw_conserved, eulerFluxL_zero, eulerConservedL_zero, eulerBeta,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_zero, hs]
    dsimp only [pL, pR, s, dp, ic, ic2] at *
    rw [show -H.specificVolume (wR 0) (wL 2) - -H.specificVolume (wL 0) (wL 2) =
      H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wL 2) by ring, hftc_v, hu']
    field_simp [ne_of_gt hic2_pos]; ring
  · simp only [eulerPreconditionedResidual, eulerPreconditioner, eulerLagrangianLaw_flux,
      eulerLagrangianLaw_conserved, eulerFluxL_one, eulerConservedL_one, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_one, hu']
    dsimp only [pL, pR, s, dp, ic, ic2]; ring
  · simp only [eulerPreconditionedResidual, eulerPreconditioner, eulerLagrangianLaw_flux,
      eulerLagrangianLaw_conserved, eulerFluxL_zero, eulerFluxL_one, eulerFluxL_two,
      eulerConservedL_zero, eulerConservedL_one, eulerConservedL_two, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_two, hs]
    dsimp only [pL, pR, s, dp, ic, ic2] at huc hftc_h hftc_v ⊢
    rw [hftc_h] at huc
    linear_combination huc

/-- Optimality of `eulerLeastSquaresSpeed` minimizing `‖eulerPreconditionedResidual H wL wR a‖`
over all wave speeds $a \in \mathbb{R}$. -/
theorem eulerLeastSquaresSpeed_isMin (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (hs : wR 2 = wL 2) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hu : wR 1 - wL 1 = ε * ∫ p in (wL 0)..(wR 0), (H.acousticImpedance p (wL 2))⁻¹) (a : ℝ) :
    ‖eulerLeastSquaresResidual H ε wL wR‖ ≤ ‖eulerPreconditionedResidual H wL wR a‖ := by
  have hpL0 : 0 < wL 0 := (mem_eulerDomain_iff _).1 hwL
  have hpR0 : 0 < wR 0 := (mem_eulerDomain_iff _).1 hwR
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  let pL : ℝ := wL 0; let pR : ℝ := wR 0; let s : ℝ := wL 2; let dp : ℝ := pR - pL
  let ic : ℝ := pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s
  let β : ℝ := eulerBeta H pL pR s
  let dv : ℝ := (H.specificVolume pL s + H.specificVolume pR s) / 2 -
    pressureAvg H.specificVolume pL pR s
  have hic_pos : 0 < ic := pressureAvg_pos hpL0 hpR0 (H.continuousOn_inv_acousticImpedance s)
    (fun p hp ↦ inv_pos.mpr (H.acousticImpedance_pos hp s))
  have hden_pos : 0 < 2 + (dv / ic) ^ 2 := by positivity
  have hnorm_sq (x : ℝ) : ‖eulerPreconditionedResidual H wL wR x‖ ^ 2 =
      dp ^ 2 * ((ε * β - x * ic) ^ 2 + (1 - ε * x * ic) ^ 2 + (x * dv) ^ 2) := by
    rw [eulerPreconditionedResidual_simpleWave_eq H hwL hwR hs hε hu x,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    dsimp only [dp, ic, β, dv, pL, pR, s]
    rw [hs]; ring
  have haStar_ic : eulerLeastSquaresSpeed H ε pL pR s * ic =
      ε * (β + 1) / (2 + (dv / ic) ^ 2) := by
    dsimp only [eulerLeastSquaresSpeed]
    change (ε * (β + 1) / (ic * (2 + (dv / ic) ^ 2))) * ic = ε * (β + 1) / (2 + (dv / ic) ^ 2)
    field_simp [ne_of_gt hic_pos, ne_of_gt hden_pos]
  have hdiff : ((ε * β - a * ic) ^ 2 + (1 - ε * a * ic) ^ 2 + (a * dv) ^ 2) -
      ((ε * β - eulerLeastSquaresSpeed H ε pL pR s * ic) ^ 2 +
        (1 - ε * eulerLeastSquaresSpeed H ε pL pR s * ic) ^ 2 +
        (eulerLeastSquaresSpeed H ε pL pR s * dv) ^ 2) =
      (2 + (dv / ic) ^ 2) * (a * ic - eulerLeastSquaresSpeed H ε pL pR s * ic) ^ 2 :=
    lsq_quad_diff hε2 (ne_of_gt hic_pos) ((eq_div_iff (ne_of_gt hden_pos)).mp haStar_ic)
  have hsq : ‖eulerLeastSquaresResidual H ε wL wR‖ ^ 2 ≤
      ‖eulerPreconditionedResidual H wL wR a‖ ^ 2 := by
    dsimp [eulerLeastSquaresResidual]; rw [hnorm_sq, hnorm_sq]
    have h0 : 0 ≤ (2 + (dv / ic) ^ 2) * (a * ic - eulerLeastSquaresSpeed H ε pL pR s * ic) ^ 2 :=
      mul_nonneg (le_of_lt hden_pos) (sq_nonneg _)
    nlinarith [sq_nonneg dp]
  nlinarith [norm_nonneg (eulerLeastSquaresResidual H ε wL wR),
    norm_nonneg (eulerPreconditionedResidual H wL wR a)]

/-! ### Taylor Midpoint Quadrature and Uniform Cubic Residual Bounds -/

private lemma midpoint_taylor_err {f : ℝ → ℝ} {pL pR M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpL : 0 < pL) (hpR : 0 < pR)
    (hM : ∀ p ∈ uIcc pL pR, |deriv (deriv f) p| ≤ M)
    {η : ℝ} (hη : η ∈ Icc (-2⁻¹ : ℝ) (2⁻¹ : ℝ)) :
    let pbar := (pL + pR) / 2
    |f (pbar + η * (pR - pL)) - f pbar - η * (pR - pL) * deriv f pbar| ≤
      M * (pR - pL) ^ 2 / 8 := by
  intro pbar; set h := η * (pR - pL)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, pbar + t * h ∈ uIcc pL pR := fun t ht ↦ by
    have h1 : -2⁻¹ ≤ t * η ∧ t * η ≤ 2⁻¹ :=
      ⟨by nlinarith [hη.1, ht.1, ht.2], by nlinarith [hη.2, ht.1, ht.2]⟩
    have heq : pbar + t * h = (2⁻¹ - t * η) * pL + (2⁻¹ + t * η) * pR := by dsimp [pbar, h]; ring
    rw [heq]; rcases le_total pL pR with hle | hle
    · rw [uIcc_of_le hle]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge hle]; exact ⟨by nlinarith, by nlinarith⟩
  have hsubIoi : uIcc pL pR ⊆ Ioi 0 := uIcc_subset_Ioi_of_pos hpL hpR
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf2c : ContinuousOn (deriv (deriv f)) (Ioi 0) :=
    hf1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hdiff : ∀ p ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f p) p := fun p hp ↦
    ((hf p hp).contDiffAt (isOpen_Ioi.mem_nhds hp)).differentiableAt (by norm_num) |>.hasDerivAt
  have hdiff1 : ∀ p ∈ Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) p) p := fun p hp ↦
    ((hf1 p hp).contDiffAt (isOpen_Ioi.mem_nhds hp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _)
    (hM pbar (by simpa using hmem 0 ⟨le_rfl, zero_le_one⟩))
  have hftc1 : f (pbar + h) - f pbar - h * deriv f pbar =
      ∫ t in (0 : ℝ)..1, h * (deriv f (pbar + t * h) - deriv f pbar) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ f (pbar + τ * h) - f pbar - τ * h * deriv f pbar)
          (h * (deriv f (pbar + t * h) - deriv f pbar)) t := fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun τ ↦ pbar + τ * h) h t :=
        ((hasDerivAt_const t pbar).add ((hasDerivAt_id t).mul_const h)).congr_deriv (by ring)
      exact (((hdiff _ (hsubIoi (hmem t ht'))).comp t hlin).sub
        (hasDerivAt_const t (f pbar)) |>.sub
        (((hasDerivAt_id t).mul_const h).mul_const (deriv f pbar))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t ↦ h * (deriv f (pbar + t * h) - deriv f pbar))
        volume 0 1 :=
      (continuousOn_const.mul ((hf1.continuousOn.comp
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ hsubIoi (hmem t (by rwa [uIcc_of_le zero_le_one] at ht))).sub
        continuousOn_const)).intervalIntegrable
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      |h * (deriv f (pbar + t * h) - deriv f pbar)| ≤ M * |h| ^ 2 * t := fun t ht ↦ by
    have hftc2 : deriv f (pbar + t * h) - deriv f pbar =
        ∫ s in (0 : ℝ)..t, h * deriv (deriv f) (pbar + s * h) := by
      have hder : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ deriv f (pbar + τ * h)) (h * deriv (deriv f) (pbar + s * h)) s :=
        fun s hs ↦ by
          have hs' : s ∈ Icc (0 : ℝ) 1 := by
            rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩
          have hlin : HasDerivAt (fun τ ↦ pbar + τ * h) h s :=
            ((hasDerivAt_const s pbar).add ((hasDerivAt_id s).mul_const h)).congr_deriv (by ring)
          change HasDerivAt (deriv f ∘ fun τ ↦ pbar + τ * h) (h * deriv (deriv f) (pbar + s * h)) s
          exact ((hdiff1 _ (hsubIoi (hmem s hs'))).comp s hlin).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s ↦ h * deriv (deriv f) (pbar + s * h)) volume 0 t :=
        (continuousOn_const.mul (hf2c.comp
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun s hs ↦ hsubIoi (hmem s (by
            rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩)))).intervalIntegrable
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := |h| * M) (f := fun s ↦ h * deriv (deriv f) (pbar + s * h)) fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le ht.1] at hs; exact ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hM _ (hmem s hs')) (abs_nonneg h)
    rw [abs_mul, hftc2]
    have hnorm' : |∫ s in (0 : ℝ)..t, h * deriv (deriv f) (pbar + s * h)| ≤ |h| * M * t := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using hnorm
    calc |h| * |∫ s in (0 : ℝ)..t, h * deriv (deriv f) (pbar + s * h)|
        ≤ |h| * (|h| * M * t) := mul_le_mul_of_nonneg_left hnorm' (abs_nonneg h)
      _ = M * |h| ^ 2 * t := by ring
  have hint_norm : |∫ t in (0 : ℝ)..1, h * (deriv f (pbar + t * h) - deriv f pbar)| ≤
      ∫ t in (0 : ℝ)..1, M * |h| ^ 2 * t := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun t ↦ h * (deriv f (pbar + t * h) - deriv f pbar))
    have hc1 : ContinuousOn (fun t ↦ |h * (deriv f (pbar + t * h) - deriv f pbar)|) (uIcc 0 1) :=
      (continuousOn_const.mul ((hf1.continuousOn.comp
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ hsubIoi (hmem t (by rwa [uIcc_of_le zero_le_one] at ht))).sub
        continuousOn_const)).abs
    have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hc1.intervalIntegrable
      ((continuousOn_const.mul continuousOn_id).intervalIntegrable) hbound
    simpa [Real.norm_eq_abs] using h1.trans h2
  have ht_int : ∫ t in (0 : ℝ)..1, M * |h| ^ 2 * t = M * |h| ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, _root_.integral_id]; ring
  have h2_le : |h| ^ 2 ≤ (pR - pL) ^ 2 / 4 := by
    calc |h| ^ 2 = |η| ^ 2 * (pR - pL) ^ 2 := by rw [abs_mul, mul_pow, sq_abs (pR - pL)]
      _ ≤ (2⁻¹) ^ 2 * (pR - pL) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hη) 2)
            (sq_nonneg _)
      _ = (pR - pL) ^ 2 / 4 := by ring
  rw [hftc1]
  calc |∫ t in (0 : ℝ)..1, h * (deriv f (pbar + t * h) - deriv f pbar)|
      ≤ M * |h| ^ 2 / 2 := ht_int ▸ hint_norm
    _ ≤ M * ((pR - pL) ^ 2 / 4) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le hM0) (by norm_num)
    _ = M * (pR - pL) ^ 2 / 8 := by ring

private lemma pressureAvg_sub_midpoint_le {g : ℝ → ℝ → ℝ} {pL pR s M : ℝ}
    (hg : ContDiffOn ℝ 2 (fun p ↦ g p s) (Ioi 0)) (hpL : 0 < pL) (hpR : 0 < pR)
    (hM : ∀ p ∈ uIcc pL pR, |deriv (deriv (fun q ↦ g q s)) p| ≤ M) :
    |pressureAvg g pL pR s - g ((pL + pR) / 2) s| ≤ M * (pR - pL) ^ 2 / 8 := by
  set pbar := (pL + pR) / 2
  have hseg : ∀ η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), 0 < pbar + η * (pR - pL) := fun η hη ↦ by
    have h1 : -2⁻¹ ≤ η ∧ η ≤ 2⁻¹ := by simpa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] using hη
    have ha : 0 ≤ 2⁻¹ - η := sub_nonneg.mpr h1.2
    have hb : 0 ≤ 2⁻¹ + η := by linarith [h1.1]
    have hab : (2⁻¹ - η) + (2⁻¹ + η) = 1 := by ring_nf
    have heq : pbar + η * (pR - pL) = (2⁻¹ - η) * pL + (2⁻¹ + η) * pR := by dsimp [pbar]; ring
    rw [heq]
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hbpos : 0 < 2⁻¹ + η := by linarith
      nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos hpL) (mul_nonneg hb hpR.le)
  have hc : ContinuousOn (fun η ↦ g (pbar + η * (pR - pL)) s) (uIcc (-2⁻¹) 2⁻¹) :=
    hg.continuousOn.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun η hη ↦ hseg η hη
  have hlin0 : ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), η * (pR - pL) * deriv (fun q ↦ g q s) pbar = 0 := by
    rw [show (fun η : ℝ ↦ η * (pR - pL) * deriv (fun q ↦ g q s) pbar) =
      fun η ↦ ((pR - pL) * deriv (fun q ↦ g q s) pbar) * η by funext η; ring,
      intervalIntegral.integral_const_mul, _root_.integral_id]; ring
  have hrew : pressureAvg g pL pR s - g pbar s =
      ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
        (g (pbar + η * (pR - pL)) s - g pbar s - η * (pR - pL) * deriv (fun q ↦ g q s) pbar) := by
    have hc1 : IntervalIntegrable (fun η ↦ g (pbar + η * (pR - pL)) s - g pbar s)
        volume (-2⁻¹) 2⁻¹ := (hc.sub continuousOn_const).intervalIntegrable
    have hc2 : IntervalIntegrable (fun η ↦ η * (pR - pL) * deriv (fun q ↦ g q s) pbar)
        volume (-2⁻¹) 2⁻¹ :=
      ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).intervalIntegrable
    rw [intervalIntegral.integral_sub hc1 hc2, hlin0, sub_zero,
      intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp [pressureAvg, pbar]; ring
  rw [hrew]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
    (C := M * (pR - pL) ^ 2 / 8)
    (f := fun η ↦ g (pbar + η * (pR - pL)) s - g pbar s -
      η * (pR - pL) * deriv (fun q ↦ g q s) pbar)
    fun η hη ↦ by
      rw [uIoc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] at hη
      rw [Real.norm_eq_abs]
      exact midpoint_taylor_err hg hpL hpR hM ⟨le_of_lt hη.1, hη.2⟩
  have hlen : |(2⁻¹ : ℝ) - (-2⁻¹ : ℝ)| = 1 := by norm_num
  rw [Real.norm_eq_abs, hlen, mul_one] at hbd
  exact hbd

private lemma midpoint_avg_sub_le {g : ℝ → ℝ → ℝ} {pL pR s M : ℝ}
    (hg : ContDiffOn ℝ 2 (fun p ↦ g p s) (Ioi 0)) (hpL : 0 < pL) (hpR : 0 < pR)
    (hM : ∀ p ∈ uIcc pL pR, |deriv (deriv (fun q ↦ g q s)) p| ≤ M) :
    |(g pL s + g pR s) / 2 - g ((pL + pR) / 2) s| ≤ M * (pR - pL) ^ 2 / 8 := by
  have h1 := midpoint_taylor_err hg hpL hpR hM (η := -2⁻¹) ⟨le_rfl, by norm_num⟩
  have h2 := midpoint_taylor_err hg hpL hpR hM (η := 2⁻¹) ⟨by norm_num, le_rfl⟩
  dsimp only at h1 h2
  rw [show (pL + pR) / 2 + (-2⁻¹) * (pR - pL) = pL by ring] at h1
  rw [show (pL + pR) / 2 + 2⁻¹ * (pR - pL) = pR by ring] at h2
  have hsum : (g pL s + g pR s) / 2 - g ((pL + pR) / 2) s =
      ((g pL s - g ((pL + pR) / 2) s -
          (-2⁻¹) * (pR - pL) * deriv (fun q ↦ g q s) ((pL + pR) / 2)) +
        (g pR s - g ((pL + pR) / 2) s -
          2⁻¹ * (pR - pL) * deriv (fun q ↦ g q s) ((pL + pR) / 2))) / 2 := by ring
  rw [hsum, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (g pL s - g ((pL + pR) / 2) s -
    (-2⁻¹) * (pR - pL) * deriv (fun q ↦ g q s) ((pL + pR) / 2))
    (g pR s - g ((pL + pR) / 2) s - 2⁻¹ * (pR - pL) * deriv (fun q ↦ g q s) ((pL + pR) / 2))]

private lemma contDiffOn_d2p_bound {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) {ps : ℝ × ℝ | 0 < ps.1})
    {pMin pMax sMin sMax : ℝ} (hpMin : 0 < pMin) (hpLe : pMin ≤ pMax) (hsLe : sMin ≤ sMax) :
    ∃ M ≥ 0, ∀ p ∈ Icc pMin pMax, ∀ s ∈ Icc sMin sMax,
      |deriv (deriv (fun q ↦ g q s)) p| ≤ M := by
  let S : Set (ℝ × ℝ) := Icc pMin pMax ×ˢ Icc sMin sMax
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(pMin, sMin), ⟨le_rfl, hpLe⟩, ⟨le_rfl, hsLe⟩⟩
  have hS_sub : S ⊆ {ps : ℝ × ℝ | 0 < ps.1} := fun _ h ↦ lt_of_lt_of_le hpMin h.1.1
  have hopen : IsOpen {ps : ℝ × ℝ | 0 < ps.1} := isOpen_lt continuous_const continuous_fst
  have hd1 : ContDiffOn ℝ 1 (fun ps : ℝ × ℝ ↦ deriv (fun q ↦ g q ps.2) ps.1)
      {ps : ℝ × ℝ | 0 < ps.1} :=
    ((hg.fderiv_of_isOpen hopen (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun ⟨p, s⟩ hp ↦ by
        have hfd := ((hg (p, s) hp).contDiffAt (hopen.mem_nhds hp)).differentiableAt
          (by norm_num) |>.hasFDerivAt
        exact (hasDerivAt_fst_comp hfd).deriv
  have hd2 : ContinuousOn (fun ps : ℝ × ℝ ↦ deriv (deriv (fun q ↦ g q ps.2)) ps.1) S := by
    have hd2' : ContinuousOn (fun ps : ℝ × ℝ ↦
        fderiv ℝ (fun xy : ℝ × ℝ ↦ deriv (fun q ↦ g q xy.2) xy.1) ps (1, 0))
        {ps : ℝ × ℝ | 0 < ps.1} :=
      ((hd1.fderiv_of_isOpen hopen (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn
    refine (hd2'.mono hS_sub).congr fun ⟨p, s⟩ hps ↦ ?_
    have hfd := ((hd1 (p, s) (hS_sub hps)).contDiffAt
      (hopen.mem_nhds (hS_sub hps))).differentiableAt one_ne_zero |>.hasFDerivAt
    exact (hasDerivAt_fst_comp (g := fun p s ↦ deriv (fun q ↦ g q s) p) hfd).deriv
  obtain ⟨psMax, _, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hd2.abs
  exact ⟨|deriv (deriv (fun q ↦ g q psMax.2)) psMax.1|, abs_nonneg _,
    fun p hp s hs ↦ isMaxOn_iff.mp hmax (p, s) ⟨hp, hs⟩⟩

private lemma pressureAvg_ge_const {g : ℝ → ℝ → ℝ} {pL pR s C : ℝ}
    (hc : ContinuousOn (fun η ↦ g ((pL + pR) / 2 + η * (pR - pL)) s) (uIcc (-2⁻¹) 2⁻¹))
    (hle : ∀ η ∈ Icc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), C ≤ g ((pL + pR) / 2 + η * (pR - pL)) s) :
    C ≤ pressureAvg g pL pR s := by
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)
    intervalIntegrable_const hc.intervalIntegrable hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  dsimp [pressureAvg]; linarith

private lemma eulerSimpleWave_beta_core {c0 dp β ic ic2 cMin cMax M1 M2 D Kβ : ℝ}
    (hβ_def : β = ic ^ 2 / ic2) (hcMin_pos : 0 < cMin) (hcMax_pos : 0 < cMax)
    (hM1_0 : 0 ≤ M1)
    (hKβ_def : Kβ = cMax ^ 2 * (cMin⁻¹ * M1 / 4 + (M1 * D ^ 2 / 8) * (M1 / 8) + M2 / 8))
    (hdp_le : |dp| ≤ D) (hc0_ge : cMin ≤ c0) (hic2_ge : (cMax ^ 2)⁻¹ ≤ ic2)
    (he1 : |ic - c0⁻¹| ≤ M1 * dp ^ 2 / 8) (he2 : |ic2 - (c0 ^ 2)⁻¹| ≤ M2 * dp ^ 2 / 8) :
    |β - 1| ≤ Kβ * |dp| ^ 2 := by
  have hc0_pos : 0 < c0 := lt_of_lt_of_le hcMin_pos hc0_ge
  have hc0_inv : c0⁻¹ ≤ cMin⁻¹ := inv_anti₀ hcMin_pos hc0_ge
  have hic2_pos : 0 < ic2 := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hcMax_pos)) hic2_ge
  have hdp2_le : dp ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs dp]; exact pow_le_pow_left₀ (abs_nonneg _) hdp_le 2
  have hnum := beta_sub_one_bound hc0_pos hc0_inv hcMin_pos hM1_0 he1 he2 hdp2_le
  have hic2_inv : ic2⁻¹ ≤ cMax ^ 2 := by
    simpa using inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hcMax_pos)) hic2_ge
  have hβ_sub : β - 1 = (ic ^ 2 - ic2) * ic2⁻¹ := by
    rw [hβ_def, div_eq_mul_inv, sub_mul, mul_inv_cancel₀ (ne_of_gt hic2_pos)]
  rw [hβ_sub, abs_mul, abs_of_pos (inv_pos.mpr hic2_pos), sq_abs]
  calc |ic ^ 2 - ic2| * ic2⁻¹
      ≤ ((cMin⁻¹ * M1 / 4 + (M1 * D ^ 2 / 8) * (M1 / 8) + M2 / 8) * dp ^ 2) * cMax ^ 2 :=
          mul_le_mul hnum hic2_inv (inv_pos.mpr hic2_pos).le (le_trans (abs_nonneg _) hnum)
    _ = Kβ * dp ^ 2 := by rw [hKβ_def]; ring

private lemma eulerSimpleWave_beta_half_add_le {dp β Kβ D : ℝ}
    (hKβ0 : 0 ≤ Kβ) (hdp_le : |dp| ≤ D) (hβ_bd : |β - 1| ≤ Kβ * |dp| ^ 2) :
    |(β + 1) / 2| ≤ 1 + Kβ * D ^ 2 := by
  have hdp2_le : |dp| ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdp_le 2
  have h1 : (β + 1) / 2 = 1 + (β - 1) / 2 := by ring
  have h2 : |1 + (β - 1) / 2| ≤ 1 + |β - 1| / 2 := by
    calc |1 + (β - 1) / 2| ≤ |(1 : ℝ)| + |(β - 1) / 2| := abs_add_le _ _
      _ = 1 + |β - 1| / 2 := by norm_num [abs_div]
  have h3 : |β - 1| / 2 ≤ Kβ * D ^ 2 := by
    have h3a : |β - 1| ≤ Kβ * D ^ 2 := hβ_bd.trans (mul_le_mul_of_nonneg_left hdp2_le hKβ0)
    linarith [mul_nonneg hKβ0 (sq_nonneg D)]
  exact h1 ▸ h2.trans (add_le_add_right h3 1)

private lemma eulerSimpleWave_speed_core {dp β ic dv aStar ε cMax Kv Kβ Ka D : ℝ}
    (ha_def : aStar = ε * (β + 1) / (ic * (2 + (dv / ic) ^ 2)))
    (hε : ε = 1 ∨ ε = -1) (hcMax_pos : 0 < cMax) (hKv0 : 0 ≤ Kv) (hKβ0 : 0 ≤ Kβ)
    (hKa_def : Ka = cMax * (1 + Kβ * D ^ 2) * (cMax * Kv) ^ 2 * D ^ 2)
    (hdp_le : |dp| ≤ D) (hic_ge : cMax⁻¹ ≤ ic) (hdv_le : |dv| ≤ Kv * dp ^ 2)
    (hβ_bd : |β - 1| ≤ Kβ * |dp| ^ 2) :
    |aStar - ε * (β + 1) / (2 * ic)| ≤ Ka * |dp| ^ 2 := by
  have hic_pos : 0 < ic := lt_of_lt_of_le (inv_pos.mpr hcMax_pos) hic_ge
  have hic_inv : ic⁻¹ ≤ cMax := by simpa using inv_anti₀ (inv_pos.mpr hcMax_pos) hic_ge
  have hden_pos : 0 < 2 + (dv / ic) ^ 2 := by positivity
  have hden_inv : (2 + (dv / ic) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg (dv / ic)])
  have hdp2_le : dp ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs dp]; exact pow_le_pow_left₀ (abs_nonneg _) hdp_le 2
  have habs_ε : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hid : aStar - ε * (β + 1) / (2 * ic) =
      -ε * ((β + 1) / 2) * ((dv / ic) ^ 2 * (2 + (dv / ic) ^ 2)⁻¹ * ic⁻¹) := by
    rw [ha_def]; field_simp [ne_of_gt hic_pos, ne_of_gt hden_pos]; ring
  have hβ1 := eulerSimpleWave_beta_half_add_le hKβ0 hdp_le hβ_bd
  have hdvic : |dv / ic| ≤ cMax * Kv * dp ^ 2 := by
    rw [abs_div, abs_of_pos hic_pos, div_eq_mul_inv]
    exact (mul_le_mul hdv_le hic_inv (inv_pos.mpr hic_pos).le
      (mul_nonneg hKv0 (sq_nonneg dp))).trans_eq (by ring)
  have hdvic2 : (dv / ic) ^ 2 ≤ (cMax * Kv) ^ 2 * D ^ 2 * dp ^ 2 := by
    rw [← sq_abs (dv / ic)]
    calc |dv / ic| ^ 2 ≤ (cMax * Kv * dp ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdvic 2
      _ = (cMax * Kv) ^ 2 * dp ^ 2 * dp ^ 2 := by ring
      _ ≤ (cMax * Kv) ^ 2 * D ^ 2 * dp ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp2_le (sq_nonneg _)) (sq_nonneg _)
  rw [hid, abs_mul, abs_mul, abs_neg, habs_ε, one_mul, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg (dv / ic)), abs_of_pos (inv_pos.mpr hden_pos),
    abs_of_pos (inv_pos.mpr hic_pos)]
  calc |(β + 1) / 2| * ((dv / ic) ^ 2 * (2 + (dv / ic) ^ 2)⁻¹ * ic⁻¹)
      ≤ (1 + Kβ * D ^ 2) * (((cMax * Kv) ^ 2 * D ^ 2 * dp ^ 2) * 1 * cMax) := by
          refine mul_le_mul hβ1 (mul_le_mul (mul_le_mul hdvic2 hden_inv
            (inv_pos.mpr hden_pos).le (by positivity)) hic_inv (inv_pos.mpr hic_pos).le
            (by positivity)) (by positivity) (by positivity)
    _ = Ka * |dp| ^ 2 := by rw [hKa_def, sq_abs]; ring

private lemma eulerSimpleWave_residual_core {dp β ic dv aStar ε cMax Kv Kβ Kr1 D : ℝ}
    {rStar : EuclideanSpace ℝ (Fin 3)}
    (ha_def : aStar = ε * (β + 1) / (ic * (2 + (dv / ic) ^ 2)))
    (hrStar_eq : rStar = dp • vec3 (ε * β - aStar * ic) (1 - ε * aStar * ic) (aStar * dv))
    (hε : ε = 1 ∨ ε = -1) (hcMax_pos : 0 < cMax) (hKv0 : 0 ≤ Kv) (hKβ0 : 0 ≤ Kβ)
    (hKr1_0 : 0 ≤ Kr1)
    (hKr1_def : Kr1 = (1 + Kβ * D ^ 2) * (cMax * Kv) * (1 + cMax * Kv * D ^ 2) +
      (Kβ * D ^ 2 / 2) * (cMax * Kv) ^ 2 * D ^ 2)
    (hdp_le : |dp| ≤ D) (hic_ge : cMax⁻¹ ≤ ic) (hdv_le : |dv| ≤ Kv * dp ^ 2)
    (hβ_bd : |β - 1| ≤ Kβ * |dp| ^ 2) :
    ‖rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0‖ ≤ (2 * Kr1) * |dp| ^ 3 := by
  have hic_pos : 0 < ic := lt_of_lt_of_le (inv_pos.mpr hcMax_pos) hic_ge
  have hic_inv : ic⁻¹ ≤ cMax := by simpa using inv_anti₀ (inv_pos.mpr hcMax_pos) hic_ge
  have hden_pos : 0 < 2 + (dv / ic) ^ 2 := by positivity
  have hden_inv1 : (2 + (dv / ic) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg (dv / ic)])
  have hden_inv2 : (2 + (dv / ic) ^ 2)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ zero_lt_two (by linarith [sq_nonneg (dv / ic)])
  have hdp2_le : dp ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs dp]; exact pow_le_pow_left₀ (abs_nonneg _) hdp_le 2
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs_ε : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let c0' : ℝ := (ε * β - aStar * ic) - ε * (β - 1) / 2
  let c1' : ℝ := (1 - ε * aStar * ic) + (β - 1) / 2
  let c2' : ℝ := aStar * dv
  have hdiff : rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0 = dp • vec3 c0' c1' c2' := by
    rw [hrStar_eq]
    refine ext_fin3 ?_ ?_ ?_ <;> (
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
        c0', c1', c2']; ring)
  have hβ1 := eulerSimpleWave_beta_half_add_le hKβ0 hdp_le hβ_bd
  have hdvic : |dv / ic| ≤ cMax * Kv * dp ^ 2 := by
    rw [abs_div, abs_of_pos hic_pos, div_eq_mul_inv]
    exact (mul_le_mul hdv_le hic_inv (inv_pos.mpr hic_pos).le
      (mul_nonneg hKv0 (sq_nonneg dp))).trans_eq (by ring)
  have hdvic2 : (dv / ic) ^ 2 ≤ (cMax * Kv) ^ 2 * D ^ 2 * dp ^ 2 := by
    rw [← sq_abs (dv / ic)]
    calc |dv / ic| ^ 2 ≤ (cMax * Kv * dp ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdvic 2
      _ = (cMax * Kv) ^ 2 * dp ^ 2 * dp ^ 2 := by ring
      _ ≤ (cMax * Kv) ^ 2 * D ^ 2 * dp ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp2_le (sq_nonneg _)) (sq_nonneg _)
  have hc0_eq : c0' = ε * ((β + 1) / 2) * ((dv / ic) ^ 2 * (2 + (dv / ic) ^ 2)⁻¹) := by
    dsimp [c0']; rw [ha_def]; field_simp [ne_of_gt hic_pos, ne_of_gt hden_pos]; ring
  have hc1_eq : c1' = ((β + 1) / 2) * ((dv / ic) ^ 2 * (2 + (dv / ic) ^ 2)⁻¹) := by
    dsimp [c1']; rw [ha_def]; field_simp [ne_of_gt hic_pos, ne_of_gt hden_pos]
    rw [hε2]; ring
  have hc2_eq : c2' = ε * ((β + 1) * (2 + (dv / ic) ^ 2)⁻¹) * (dv / ic) := by
    dsimp [c2']; rw [ha_def]; field_simp [ne_of_gt hic_pos, ne_of_gt hden_pos]
  have hc01_part : |(β + 1) / 2 * ((dv / ic) ^ 2 * (2 + (dv / ic) ^ 2)⁻¹)| ≤
      (1 + Kβ * D ^ 2) * ((cMax * Kv) ^ 2 * D ^ 2) * dp ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (dv / ic)), abs_of_pos (inv_pos.mpr hden_pos)]
    exact (mul_le_mul hβ1 (mul_le_mul hdvic2 hden_inv1 (inv_pos.mpr hden_pos).le (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hpartA_le : (1 + Kβ * D ^ 2) * ((cMax * Kv) ^ 2 * D ^ 2) ≤ Kr1 := by
    have h1 : 0 ≤ (1 + Kβ * D ^ 2) * (cMax * Kv) := by positivity
    have h2 : 0 ≤ (Kβ * D ^ 2 / 2) * (cMax * Kv) ^ 2 * D ^ 2 := by positivity
    rw [hKr1_def]; linarith
  have hpartB_le : (1 + Kβ * D ^ 2) * (cMax * Kv) ≤ Kr1 := by
    have h1 : 0 ≤ (1 + Kβ * D ^ 2) * (cMax * Kv) ^ 2 * D ^ 2 := by positivity
    have h2 : 0 ≤ (Kβ * D ^ 2 / 2) * (cMax * Kv) ^ 2 * D ^ 2 := by positivity
    rw [hKr1_def]; linarith
  have hc0_bd : |c0'| ≤ Kr1 * dp ^ 2 := by
    rw [hc0_eq, mul_assoc, abs_mul, habs_ε, one_mul]
    exact hc01_part.trans (mul_le_mul_of_nonneg_right hpartA_le (sq_nonneg _))
  have hc1_bd : |c1'| ≤ Kr1 * dp ^ 2 := by
    rw [hc1_eq]
    exact hc01_part.trans (mul_le_mul_of_nonneg_right hpartA_le (sq_nonneg _))
  have hc2_bd : |c2'| ≤ Kr1 * dp ^ 2 := by
    have hβ2 : |β + 1| ≤ 2 * (1 + Kβ * D ^ 2) := by
      have h1 : |β + 1| = 2 * |(β + 1) / 2| := by
        rw [abs_div (β + 1) 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hβ1 zero_le_two
    have hc2_a : |c2'| ≤ (1 + Kβ * D ^ 2) * (cMax * Kv) * dp ^ 2 := by
      rw [hc2_eq, abs_mul, abs_mul, habs_ε, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
      calc |β + 1| * (2 + (dv / ic) ^ 2)⁻¹ * |dv / ic|
          ≤ (2 * (1 + Kβ * D ^ 2) * 2⁻¹) * (cMax * Kv * dp ^ 2) :=
              mul_le_mul (mul_le_mul hβ2 hden_inv2 (inv_pos.mpr hden_pos).le (by positivity))
                hdvic (abs_nonneg _) (by positivity)
        _ = (1 + Kβ * D ^ 2) * (cMax * Kv) * dp ^ 2 := by ring
    exact hc2_a.trans (mul_le_mul_of_nonneg_right hpartB_le (sq_nonneg _))
  have hvec_sq : ‖vec3 c0' c1' c2'‖ ^ 2 ≤ (2 * Kr1 * dp ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [vec3_zero, vec3_one, vec3_two]
    have hq0 : c0' ^ 2 ≤ (Kr1 * dp ^ 2) ^ 2 := by
      rw [← sq_abs c0']; exact pow_le_pow_left₀ (abs_nonneg _) hc0_bd 2
    have hq1 : c1' ^ 2 ≤ (Kr1 * dp ^ 2) ^ 2 := by
      rw [← sq_abs c1']; exact pow_le_pow_left₀ (abs_nonneg _) hc1_bd 2
    have hq2 : c2' ^ 2 ≤ (Kr1 * dp ^ 2) ^ 2 := by
      rw [← sq_abs c2']; exact pow_le_pow_left₀ (abs_nonneg _) hc2_bd 2
    have h34 : 3 * (Kr1 * dp ^ 2) ^ 2 ≤ 4 * (Kr1 * dp ^ 2) ^ 2 := by
      linarith [sq_nonneg (Kr1 * dp ^ 2)]
    linarith
  have hvec : ‖vec3 c0' c1' c2'‖ ≤ 2 * Kr1 * dp ^ 2 := by
    nlinarith [norm_nonneg (vec3 c0' c1' c2'),
      mul_nonneg (mul_nonneg zero_le_two hKr1_0) (sq_nonneg dp)]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc |dp| * ‖vec3 c0' c1' c2'‖
      ≤ |dp| * (2 * Kr1 * dp ^ 2) := mul_le_mul_of_nonneg_left hvec (abs_nonneg _)
    _ = (2 * Kr1) * |dp| ^ 3 := by rw [← sq_abs dp]; ring

private lemma eulerSimpleWave_bounds_core
    {D c0 dp β ic ic2 dv aStar ε cMin cMax M1 M2 Kv Kβ Ka Kr1 : ℝ}
    {rStar : EuclideanSpace ℝ (Fin 3)}
    (hβ_def : β = ic ^ 2 / ic2)
    (ha_def : aStar = ε * (β + 1) / (ic * (2 + (dv / ic) ^ 2)))
    (hrStar_eq : rStar = dp • vec3 (ε * β - aStar * ic) (1 - ε * aStar * ic) (aStar * dv))
    (hε : ε = 1 ∨ ε = -1) (hcMin_pos : 0 < cMin) (hcMax_pos : 0 < cMax)
    (hM1_0 : 0 ≤ M1) (hKv0 : 0 ≤ Kv) (hKβ0 : 0 ≤ Kβ) (hKr1_0 : 0 ≤ Kr1)
    (hKβ_def : Kβ = cMax ^ 2 * (cMin⁻¹ * M1 / 4 + (M1 * D ^ 2 / 8) * (M1 / 8) + M2 / 8))
    (hKa_def : Ka = cMax * (1 + Kβ * D ^ 2) * (cMax * Kv) ^ 2 * D ^ 2)
    (hKr1_def : Kr1 = (1 + Kβ * D ^ 2) * (cMax * Kv) * (1 + cMax * Kv * D ^ 2) +
      (Kβ * D ^ 2 / 2) * (cMax * Kv) ^ 2 * D ^ 2)
    (hdp_le : |dp| ≤ D) (hc0_ge : cMin ≤ c0) (hic_ge : cMax⁻¹ ≤ ic) (hic2_ge : (cMax ^ 2)⁻¹ ≤ ic2)
    (he1 : |ic - c0⁻¹| ≤ M1 * dp ^ 2 / 8) (he2 : |ic2 - (c0 ^ 2)⁻¹| ≤ M2 * dp ^ 2 / 8)
    (hdv_le : |dv| ≤ Kv * dp ^ 2) :
    |β - 1| ≤ Kβ * |dp| ^ 2 ∧
    |aStar - ε * (β + 1) / (2 * ic)| ≤ Ka * |dp| ^ 2 ∧
    ‖rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0‖ ≤ (2 * Kr1) * |dp| ^ 3 ∧
    ‖rStar‖ ≤ (2 * Kr1 + Kβ) * |dp| ^ 3 := by
  have hβ := eulerSimpleWave_beta_core hβ_def hcMin_pos hcMax_pos hM1_0 hKβ_def
    hdp_le hc0_ge hic2_ge he1 he2
  have ha := eulerSimpleWave_speed_core ha_def hε hcMax_pos hKv0 hKβ0 hKa_def
    hdp_le hic_ge hdv_le hβ
  have hr1 := eulerSimpleWave_residual_core ha_def hrStar_eq hε hcMax_pos hKv0 hKβ0 hKr1_0
    hKr1_def hdp_le hic_ge hdv_le hβ
  have hv_norm : ‖vec3 ε (-1) 0‖ ≤ 2 := by
    have hsq : ‖vec3 ε (-1) 0‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [vec3_zero, vec3_one, vec3_two]
      have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      linarith
    nlinarith [norm_nonneg (vec3 ε (-1) 0)]
  have hv_bd : ‖(dp * (β - 1) / 2) • vec3 ε (-1) 0‖ ≤ Kβ * |dp| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div (dp * (β - 1)) 2,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    calc |dp| * |β - 1| / 2 * ‖vec3 ε (-1) 0‖
        ≤ |dp| * (Kβ * |dp| ^ 2) / 2 * 2 :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
              zero_le_two) hv_norm (norm_nonneg _) (by positivity)
      _ = Kβ * |dp| ^ 3 := by ring
  have hr2 : ‖rStar‖ ≤ ‖rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0‖ +
      ‖(dp * (β - 1) / 2) • vec3 ε (-1) 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0) ((dp * (β - 1) / 2) • vec3 ε (-1) 0)
  refine ⟨hβ, ha, hr1, hr2.trans ((add_le_add hr1 hv_bd).trans_eq (by ring))⟩

/-- On any compact convex pressure-entropy box inside $p > 0$, the preconditioned simple-wave ratio
$\beta$, least-squares speed $a_*$, and residual $R_*$ satisfy uniform $O(|[p]|^2)$ and
$O(|[p]|^3)$ bounds. -/
theorem eulerSimpleWave_leastSquares_bounds (H : ThermodynamicEnthalpy)
    {pMin pMax sMin sMax : ℝ} (hpMin : 0 < pMin) (hpLe : pMin ≤ pMax) (hsLe : sMin ≤ sMax) :
    ∃ C > 0, ∀ {wL wR : EuclideanSpace ℝ (Fin 3)} {ε : ℝ},
      wL 0 ∈ Icc pMin pMax → wR 0 ∈ Icc pMin pMax → wL 2 ∈ Icc sMin sMax → wR 2 = wL 2 →
      (ε = 1 ∨ ε = -1) →
      wR 1 - wL 1 = ε * ∫ p in (wL 0)..(wR 0), (H.acousticImpedance p (wL 2))⁻¹ →
      let dp := wR 0 - wL 0
      let β := eulerBeta H (wL 0) (wR 0) (wL 2)
      let ic := pressureAvg (fun p s ↦ (H.acousticImpedance p s)⁻¹) (wL 0) (wR 0) (wL 2)
      let aStar := eulerLeastSquaresSpeed H ε (wL 0) (wR 0) (wL 2)
      let rStar := eulerLeastSquaresResidual H ε wL wR
      |β - 1| ≤ C * |dp| ^ 2 ∧
      |aStar - ε * (β + 1) / (2 * ic)| ≤ C * |dp| ^ 2 ∧
      ‖rStar - (dp * (β - 1) / 2) • vec3 ε (-1) 0‖ ≤ C * |dp| ^ 3 ∧
      ‖rStar‖ ≤ C * |dp| ^ 3 := by
  have hC2_imp := H.contDiffOn_acousticImpedance
  set S : Set (ℝ × ℝ) := Icc pMin pMax ×ˢ Icc sMin sMax
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(pMin, sMin), ⟨le_rfl, hpLe⟩, ⟨le_rfl, hsLe⟩⟩
  have hS_sub : S ⊆ {ps : ℝ × ℝ | 0 < ps.1} := fun _ h ↦ lt_of_lt_of_le hpMin h.1.1
  have hC2_ic : ContDiffOn ℝ 2 (Function.uncurry (fun p s ↦ (H.acousticImpedance p s)⁻¹))
      {ps : ℝ × ℝ | 0 < ps.1} :=
    fun ps hps ↦ (hC2_imp ps hps).inv (ne_of_gt (H.acousticImpedance_pos hps ps.2))
  have hC2_ic2 : ContDiffOn ℝ 2 (Function.uncurry (fun p s ↦ ((H.acousticImpedance p s) ^ 2)⁻¹))
      {ps : ℝ × ℝ | 0 < ps.1} :=
    (hC2_ic.pow 2).congr fun ⟨p, s⟩ _ ↦ by dsimp; rw [inv_pow]
  obtain ⟨M1, hM1_0, hM1⟩ := contDiffOn_d2p_bound hC2_ic hpMin hpLe hsLe
  obtain ⟨M2, _, hM2⟩ := contDiffOn_d2p_bound hC2_ic2 hpMin hpLe hsLe
  obtain ⟨Mv, _, hMv⟩ := contDiffOn_d2p_bound (H.contDiffOn_specificVolume.of_le (by norm_num))
    hpMin hpLe hsLe
  obtain ⟨psCmin, hpsCminS, hcMin⟩ := hS_comp.exists_isMinOn hS_ne
    (hC2_imp.continuousOn.mono hS_sub)
  obtain ⟨psCmax, hpsCmaxS, hcMax⟩ := hS_comp.exists_isMaxOn hS_ne
    (hC2_imp.continuousOn.mono hS_sub)
  set cMin := H.acousticImpedance psCmin.1 psCmin.2
  set cMax := H.acousticImpedance psCmax.1 psCmax.2
  have hcMin_pos : 0 < cMin := H.acousticImpedance_pos (hS_sub hpsCminS) psCmin.2
  have hcMax_pos : 0 < cMax := H.acousticImpedance_pos (hS_sub hpsCmaxS) psCmax.2
  set D := pMax - pMin
  set Kβ := cMax ^ 2 * (cMin⁻¹ * M1 / 4 + (M1 * D ^ 2 / 8) * (M1 / 8) + M2 / 8)
  set Kv := Mv / 4
  set Ka := cMax * (1 + Kβ * D ^ 2) * (cMax * Kv) ^ 2 * D ^ 2
  set Kr1 := (1 + Kβ * D ^ 2) * (cMax * Kv) * (1 + cMax * Kv * D ^ 2) +
    (Kβ * D ^ 2 / 2) * (cMax * Kv) ^ 2 * D ^ 2
  have hKβ0 : 0 ≤ Kβ := by dsimp [Kβ]; positivity
  have hKv0_base : 0 ≤ Kv := by dsimp [Kv]; positivity
  have hKr1_0 : 0 ≤ Kr1 := by dsimp [Kr1]; positivity
  set C := max 1 (max Kβ (max Ka (max (2 * Kr1) (2 * Kr1 + Kβ))))
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun {wL wR ε} hpL hpR hsL hsEq hε hu ↦ ?_⟩
  have hwL : wL ∈ eulerDomain := (mem_eulerDomain_iff _).2 (lt_of_lt_of_le hpMin hpL.1)
  have hwR : wR ∈ eulerDomain := (mem_eulerDomain_iff _).2 (lt_of_lt_of_le hpMin hpR.1)
  have hpL0 : 0 < wL 0 := lt_of_lt_of_le hpMin hpL.1
  have hpR0 : 0 < wR 0 := lt_of_lt_of_le hpMin hpR.1
  set pL : ℝ := wL 0; set pR : ℝ := wR 0; set s : ℝ := wL 2; set dp : ℝ := pR - pL
  set pbar : ℝ := (pL + pR) / 2
  have hpbar : pbar ∈ Icc pMin pMax :=
    ⟨by dsimp [pbar, pL, pR]; linarith [hpL.1, hpR.1],
     by dsimp [pbar, pL, pR]; linarith [hpL.2, hpR.2]⟩
  have hdp_le : |dp| ≤ D := abs_le.mpr
    ⟨by dsimp [D, dp, pL, pR]; linarith [hpL.2, hpR.1],
     by dsimp [D, dp, pL, pR]; linarith [hpL.1, hpR.2]⟩
  have hsubIcc : uIcc pL pR ⊆ Icc pMin pMax := uIcc_subset_Icc hpL hpR
  have hc_bd : ∀ p ∈ Icc pMin pMax,
      cMin ≤ H.acousticImpedance p s ∧ H.acousticImpedance p s ≤ cMax :=
    fun p hp ↦ ⟨isMinOn_iff.mp hcMin (p, s) ⟨hp, hsL⟩, isMaxOn_iff.mp hcMax (p, s) ⟨hp, hsL⟩⟩
  have hseg : ∀ η ∈ Icc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), pbar + η * dp ∈ Icc pMin pMax := fun η hη ↦ by
    have heq : pbar + η * dp = (2⁻¹ - η) * pL + (2⁻¹ + η) * pR := by dsimp [pbar, dp]; ring
    rw [heq]; exact ⟨by nlinarith [hη.1, hη.2, hpL.1, hpR.1],
      by nlinarith [hη.1, hη.2, hpL.2, hpR.2]⟩
  have hic_cont : ContinuousOn (fun η ↦ (H.acousticImpedance (pbar + η * dp) s)⁻¹)
      (uIcc (-2⁻¹) 2⁻¹) :=
    (H.continuousOn_inv_acousticImpedance s).comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun η hη ↦ lt_of_lt_of_le hpMin (hseg η (by
        rwa [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] at hη)).1
  have hic_ge : cMax⁻¹ ≤ pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s :=
    pressureAvg_ge_const hic_cont fun η hη ↦
      inv_anti₀ (H.acousticImpedance_pos (lt_of_lt_of_le hpMin (hseg η hη).1) s)
        (hc_bd _ (hseg η hη)).2
  have hic2_cont : ContinuousOn (fun η ↦ ((H.acousticImpedance (pbar + η * dp) s) ^ 2)⁻¹)
      (uIcc (-2⁻¹) 2⁻¹) :=
    (hic_cont.pow 2).congr fun _ _ ↦ by dsimp; rw [inv_pow]
  have hic2_ge : (cMax ^ 2)⁻¹ ≤
      pressureAvg (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹) pL pR s :=
    pressureAvg_ge_const hic2_cont fun η hη ↦
      inv_anti₀ (sq_pos_of_pos (H.acousticImpedance_pos (lt_of_lt_of_le hpMin (hseg η hη).1) s))
        (pow_le_pow_left₀
          (le_of_lt (H.acousticImpedance_pos (lt_of_lt_of_le hpMin (hseg η hη).1) s))
          (hc_bd _ (hseg η hη)).2 2)
  have h1D (g : ℝ → ℝ → ℝ) (hg : ContDiffOn ℝ 2 (Function.uncurry g) {ps : ℝ × ℝ | 0 < ps.1}) :
      ContDiffOn ℝ 2 (fun p ↦ g p s) (Ioi 0) :=
    hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ hp
  have he1 := pressureAvg_sub_midpoint_le (h1D _ hC2_ic) hpL0 hpR0
    fun p hp ↦ hM1 p (hsubIcc hp) s hsL
  have he2 := pressureAvg_sub_midpoint_le (h1D _ hC2_ic2) hpL0 hpR0
    fun p hp ↦ hM2 p (hsubIcc hp) s hsL
  have hC2_v := H.contDiffOn_specificVolume.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hdv_le : |(H.specificVolume pL s + H.specificVolume pR s) / 2 -
      pressureAvg H.specificVolume pL pR s| ≤ Kv * dp ^ 2 := by
    have h1 := midpoint_avg_sub_le (h1D _ hC2_v) hpL0 hpR0 fun p hp ↦ hMv p (hsubIcc hp) s hsL
    have h2 := pressureAvg_sub_midpoint_le (h1D _ hC2_v) hpL0 hpR0
      fun p hp ↦ hMv p (hsubIcc hp) s hsL
    have hrew : (H.specificVolume pL s + H.specificVolume pR s) / 2 -
        pressureAvg H.specificVolume pL pR s =
        ((H.specificVolume pL s + H.specificVolume pR s) / 2 - H.specificVolume pbar s) -
        (pressureAvg H.specificVolume pL pR s - H.specificVolume pbar s) := by ring
    rw [hrew]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [Kv]; ring))
  have hrStar_eq := eulerPreconditionedResidual_simpleWave_eq H hwL hwR hsEq hε hu
    (eulerLeastSquaresSpeed H ε pL pR s)
  dsimp only at hrStar_eq; rw [hsEq] at hrStar_eq
  obtain ⟨hβ, ha, hr1, hr2⟩ := eulerSimpleWave_bounds_core (D := D)
    (c0 := H.acousticImpedance pbar s) (dp := dp)
    (β := eulerBeta H pL pR s)
    (ic := pressureAvg (fun p η ↦ (H.acousticImpedance p η)⁻¹) pL pR s)
    (ic2 := pressureAvg (fun p η ↦ ((H.acousticImpedance p η) ^ 2)⁻¹) pL pR s)
    (dv := (H.specificVolume pL s + H.specificVolume pR s) / 2 -
      pressureAvg H.specificVolume pL pR s)
    (aStar := eulerLeastSquaresSpeed H ε pL pR s)
    (rStar := eulerLeastSquaresResidual H ε wL wR)
    rfl rfl hrStar_eq hε hcMin_pos hcMax_pos hM1_0 hKv0_base hKβ0 hKr1_0 rfl rfl rfl
    hdp_le (hc_bd pbar hpbar).1 hic_ge hic2_ge he1 he2 hdv_le
  have hKβ_le : Kβ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKa_le : Ka ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKr1_le : 2 * Kr1 ≤ C := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hKr2_le : 2 * Kr1 + Kβ ≤ C := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨hβ.trans (mul_le_mul_of_nonneg_right hKβ_le (sq_nonneg _)),
    ha.trans (mul_le_mul_of_nonneg_right hKa_le (sq_nonneg _)),
    hr1.trans (mul_le_mul_of_nonneg_right hKr1_le (pow_nonneg (abs_nonneg _) 3)),
    hr2.trans (mul_le_mul_of_nonneg_right hKr2_le (pow_nonneg (abs_nonneg _) 3))⟩

end Papers.arxiv_2411_09086
