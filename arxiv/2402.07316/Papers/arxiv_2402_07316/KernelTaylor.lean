module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.Defs
public import PaperLib.Analysis.ODE.CompactExit

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Biot–Savart Kernel Derivatives, Taylor Remainder Bounds, and ODE Breakdown

Explicit higher Fréchet derivatives and Taylor bounds `\eqref{Taylorbounds}` for the planar
point-vortex Biot–Savart kernel `vortexKernel`, exact algebraic difference and cluster Taylor
remainder estimates, local Lipschitz regularity of `vortexVelocity` on the collision-free
configuration space `vortexConfigSpace`, ODE uniqueness on arbitrary intervals, and maximal
forward existence with collision-breakdown characterization.

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 1.1, `\eqref{Taylorbounds}` (L205–213): `hasFDerivAt_vortexKernel`,
  `fderiv_vortexKernel_apply`, `iteratedFDeriv_vortexKernel`,
  `norm_iteratedFDeriv_vortexKernel_le`, `norm_fderiv_vortexKernel_le`,
  `norm_iteratedFDeriv_two_vortexKernel_le`, `norm_iteratedFDeriv_three_vortexKernel_le`.
* Section 5, Lemma 9 (`\label{lem:Ederiv}`, L416–439): `vortexKernel_sub_eq`,
  `norm_vortexKernel_sub`, `vortexKernel_taylor_sub_eq`, `norm_vortexKernel_taylor_sub`,
  `vortexKernel_taylor_sub_sub_eq`, `norm_vortexKernel_taylor_sub_sub_le`.
* Section 1 (L159–162) & Section 3 (L278–281): `vortexConfigSpace`, `isOpen_vortexConfigSpace`,
  `locallyLipschitzOn_vortexVelocity`, ODE bridges `isPointVortexSolOn_Icc_iff_ode`,
  `isPointVortexSolOn_Ico_iff_ode`, `isPointVortexSolOn_Ici_iff_ode`, interval uniqueness
  (`IsPointVortexSolOn.eqOn_Icc`, `.eqOn_Ico`, `.eqOn_Ici`, `.eqOn_of_ordConnected`),
  maximal dichotomy `exists_global_or_maximal_collision`, and collision-breakdown criteria
  `exists_collision_of_not_extendable` and `exists_collision_of_forwardExistenceSet_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped ContDiff Topology

/-! ### Explicit Fréchet Derivatives and Kernel Bounds -/

section KernelDerivatives

private lemma hasFDerivAt_inv_pow_conj {k : ℕ} {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ c / (star y) ^ (k + 1))
      (((-((k + 1 : ℕ) : ℂ) * c / (star z) ^ (k + 2)) •
        (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z := by
  have hst : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hpow : HasDerivAt (fun u : ℂ ↦ u ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (star z) ^ k) (star z) :=
    hasDerivAt_pow (k + 1) (star z)
  have hinv : HasDerivAt (fun u : ℂ ↦ c * (u ^ (k + 1))⁻¹)
      (c * (-(((k + 1 : ℕ) : ℂ) * (star z) ^ k) / ((star z) ^ (k + 1)) ^ 2)) (star z) :=
    (hpow.inv (pow_ne_zero (k + 1) hst)).const_mul c
  refine (hinv.comp_hasFDerivAt z Complex.conjCLE.hasFDerivAt).congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul]
  congr 1
  field_simp
  ring

/-- Explicit real Fréchet derivative of `vortexKernel` at any nonzero `z : ℂ`:
$D K(z)(w) = -i \overline{w} / \overline{z}^2$. -/
theorem hasFDerivAt_vortexKernel {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt vortexKernel
      ((-Complex.I / (star z) ^ 2) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
  have h := hasFDerivAt_inv_pow_conj (k := 0) hz Complex.I
  rw [funext vortexKernel_eq_I_div_conj]
  simpa using h

/-- Away from `0`, `vortexKernel` is Fréchet differentiable over `ℝ`. -/
theorem differentiableAt_vortexKernel {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ vortexKernel z :=
  (hasFDerivAt_vortexKernel hz).differentiableAt

/-- Directional formula $D K(z)(w) = -i \overline{w} / \overline{z}^2$ for `z ≠ 0`. -/
theorem fderiv_vortexKernel_apply {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    fderiv ℝ vortexKernel z w = -Complex.I * star w / (star z) ^ 2 := by
  rw [(hasFDerivAt_vortexKernel hz).fderiv]
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply,
    smul_eq_mul]
  ring

/-- Norm formula $\|D K(z)(w)\| = \|w\| / \|z\|^2$ for `z ≠ 0`. -/
theorem norm_fderiv_vortexKernel_apply {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖fderiv ℝ vortexKernel z w‖ = ‖w‖ / ‖z‖ ^ 2 := by
  rw [fderiv_vortexKernel_apply hz w, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    norm_star, norm_pow, norm_star]

/-- Operator-norm bound $\|D K(z)(w)\| \le \|w\| / \|z\|^2$ for `z ≠ 0`. -/
theorem norm_fderiv_vortexKernel_apply_le {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖fderiv ℝ vortexKernel z w‖ ≤ ‖w‖ / ‖z‖ ^ 2 :=
  (norm_fderiv_vortexKernel_apply hz w).le

/-- Exact formula for all iterated real Fréchet derivatives of `vortexKernel` away from `0`:
$D^k K(z)(v_1, \dots, v_k) = \frac{(-1)^k k! \, i}{\overline{z}^{k+1}}
\prod_{j} \overline{v_j}$. -/
theorem iteratedFDeriv_vortexKernel :
    ∀ (k : ℕ) {z : ℂ} (_hz : z ≠ 0) (v : Fin k → ℂ),
      iteratedFDeriv ℝ k vortexKernel z v =
        ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * Complex.I / (star z) ^ (k + 1)) *
          ∏ i : Fin k, star (v i)
  | 0, z, hz, v => by
    rw [iteratedFDeriv_zero_apply, vortexKernel_eq_I_div_conj]
    simp
  | k + 1, z, hz, v => by
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k vortexKernel) z :=
      (contDiffAt_vortexKernel (k := (⊤ : WithTop ℕ∞)) hz).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_top (k : ℕ∞))
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    let P : ℂ := ∏ i : Fin k, star (Fin.tail v i)
    let c : ℂ := (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * Complex.I
    have hev : (fun y ↦ iteratedFDeriv ℝ k vortexKernel y (Fin.tail v)) =ᶠ[𝓝 z]
        fun y ↦ (c / (star y) ^ (k + 1)) * P := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
      exact iteratedFDeriv_vortexKernel k hy (Fin.tail v)
    rw [hev.fderiv_eq]
    have hderiv := (hasFDerivAt_inv_pow_conj (k := k) hz c).mul_const P
    rw [hderiv.fderiv]
    simp only [smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      starRingEnd_apply, smul_eq_mul]
    rw [Fin.prod_univ_succ]
    dsimp only [P, Fin.tail]
    simp only [c, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hst : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
    field_simp

/-- Norm evaluation $\|D^k K(z)(v)\| = \frac{k!}{\|z\|^{k+1}} \prod_j \|v_j\|$ for `z ≠ 0`. -/
theorem norm_iteratedFDeriv_vortexKernel_apply {k : ℕ} {z : ℂ} (hz : z ≠ 0) (v : Fin k → ℂ) :
    ‖iteratedFDeriv ℝ k vortexKernel z v‖ =
      ((Nat.factorial k : ℝ) / ‖z‖ ^ (k + 1)) * ∏ i : Fin k, ‖v i‖ := by
  rw [iteratedFDeriv_vortexKernel k hz v, norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
    norm_pow, norm_star, norm_prod]
  simp only [norm_star]

/-- Operator-norm bound $\|D^k K(z)\| \le k! / \|z\|^{k+1}$ for all `k : ℕ` and `z ≠ 0`. -/
theorem norm_iteratedFDeriv_vortexKernel_le {k : ℕ} {z : ℂ} (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ k vortexKernel z‖ ≤ (Nat.factorial k : ℝ) / ‖z‖ ^ (k + 1) :=
  ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦
    (norm_iteratedFDeriv_vortexKernel_apply hz v).le

/-- First-derivative bound $\|D K(z)\| \le 1 / \|z\|^2$ from `\eqref{Taylorbounds}`. -/
theorem norm_fderiv_vortexKernel_le {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ vortexKernel z‖ ≤ 1 / ‖z‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
    rw [one_div_mul_eq_div]
    exact norm_fderiv_vortexKernel_apply_le hz w

/-- Second-derivative bound $\|D^2 K(z)\| \le 2 / \|z\|^3$ from `\eqref{Taylorbounds}`. -/
theorem norm_iteratedFDeriv_two_vortexKernel_le {z : ℂ} (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ 2 vortexKernel z‖ ≤ 2 / ‖z‖ ^ 3 := by
  simpa using norm_iteratedFDeriv_vortexKernel_le (k := 2) hz

/-- Third-derivative bound $\|D^3 K(z)\| \le 6 / \|z\|^4$ from `\eqref{Taylorbounds}`. -/
theorem norm_iteratedFDeriv_three_vortexKernel_le {z : ℂ} (hz : z ≠ 0) :
    ‖iteratedFDeriv ℝ 3 vortexKernel z‖ ≤ 6 / ‖z‖ ^ 4 := by
  simpa [Nat.factorial] using norm_iteratedFDeriv_vortexKernel_le (k := 3) hz

end KernelDerivatives

/-! ### Algebraic Kernel Differences and Cluster Taylor Remainder Bounds -/

section KernelTaylorBounds

/-- Exact difference identity $K(z) - K(w) = i \overline{w - z} / (\overline{z} \overline{w})$. -/
theorem vortexKernel_sub_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    vortexKernel z - vortexKernel w = Complex.I * star (w - z) / (star z * star w) := by
  rw [vortexKernel_eq_I_div_conj, vortexKernel_eq_I_div_conj, star_sub]
  have hsz : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hsw : (star w : ℂ) ≠ 0 := star_ne_zero.mpr hw
  field_simp

/-- Exact norm of a kernel difference $\|K(z) - K(w)\| = \|z - w\| / (\|z\| \|w\|)$. -/
theorem norm_vortexKernel_sub {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖vortexKernel z - vortexKernel w‖ = ‖z - w‖ / (‖z‖ * ‖w‖) := by
  rw [vortexKernel_sub_eq hz hw, norm_div, norm_mul, Complex.norm_I, one_mul, norm_star,
    norm_mul, norm_star, norm_star, norm_sub_rev]

/-- Exact first-order Taylor remainder identity
$K(z + h) - K(z) - D K(z)(h) = \frac{i \overline{h}^2}{\overline{z}^2 \overline{z + h}}$. -/
theorem vortexKernel_taylor_sub_eq {z h : ℂ} (hz : z ≠ 0) (hzh : z + h ≠ 0) :
    vortexKernel (z + h) - vortexKernel z - fderiv ℝ vortexKernel z h =
      Complex.I * (star h) ^ 2 / ((star z) ^ 2 * star (z + h)) := by
  rw [vortexKernel_eq_I_div_conj, vortexKernel_eq_I_div_conj, fderiv_vortexKernel_apply hz,
    star_add]
  have hsz : (star z : ℂ) ≠ 0 := star_ne_zero.mpr hz
  have hszh : (star z + star h : ℂ) ≠ 0 := by simpa [star_add] using star_ne_zero.mpr hzh
  field_simp
  ring

/-- Exact norm of the first-order Taylor remainder:
$\|K(z + h) - K(z) - D K(z)(h)\| = \|h\|^2 / (\|z\|^2 \|z + h\|)$. -/
theorem norm_vortexKernel_taylor_sub {z h : ℂ} (hz : z ≠ 0) (hzh : z + h ≠ 0) :
    ‖vortexKernel (z + h) - vortexKernel z - fderiv ℝ vortexKernel z h‖ =
      ‖h‖ ^ 2 / (‖z‖ ^ 2 * ‖z + h‖) := by
  rw [vortexKernel_taylor_sub_eq hz hzh, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow,
    norm_star, norm_mul, norm_pow, norm_star, norm_star]

/-- Exact rational identity for the difference of two first-order Taylor remainders at `z₁` and
`z₂` with increment `h`. -/
theorem vortexKernel_taylor_sub_sub_eq {z₁ z₂ h : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₁h : z₁ + h ≠ 0) (hz₂ : z₂ ≠ 0) (hz₂h : z₂ + h ≠ 0) :
    (vortexKernel (z₁ + h) - vortexKernel z₁ - fderiv ℝ vortexKernel z₁ h) -
      (vortexKernel (z₂ + h) - vortexKernel z₂ - fderiv ℝ vortexKernel z₂ h) =
      Complex.I * (star h) ^ 2 * star (z₂ - z₁) *
        ((star z₂) ^ 2 + star z₂ * star z₁ + (star z₁) ^ 2 +
          star h * (star z₂ + star z₁)) /
        ((star z₁) ^ 2 * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h)) := by
  rw [vortexKernel_taylor_sub_eq hz₁ hz₁h, vortexKernel_taylor_sub_eq hz₂ hz₂h,
    star_add, star_add, star_sub]
  have hs₁ : (star z₁ : ℂ) ≠ 0 := star_ne_zero.mpr hz₁
  have hs₂ : (star z₂ : ℂ) ≠ 0 := star_ne_zero.mpr hz₂
  have hs₁h : (star z₁ + star h : ℂ) ≠ 0 := by simpa [star_add] using star_ne_zero.mpr hz₁h
  have hs₂h : (star z₂ + star h : ℂ) ≠ 0 := by simpa [star_add] using star_ne_zero.mpr hz₂h
  field_simp
  ring

/-- Five-term balanced denominator splitting of the Taylor remainder difference, where every term
scales homogeneously as $R^{-4}$ without upper bounds on $\|z_1\|, \|z_2\|$. -/
theorem vortexKernel_taylor_sub_sub_split_eq {z₁ z₂ h : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₁h : z₁ + h ≠ 0) (hz₂ : z₂ ≠ 0) (hz₂h : z₂ + h ≠ 0) :
    (vortexKernel (z₁ + h) - vortexKernel z₁ - fderiv ℝ vortexKernel z₁ h) -
      (vortexKernel (z₂ + h) - vortexKernel z₂ - fderiv ℝ vortexKernel z₂ h) =
      Complex.I * (star h) ^ 2 * star (z₂ - z₁) *
        (1 / ((star z₁) ^ 2 * star (z₁ + h) * star (z₂ + h)) +
          1 / (star z₁ * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          1 / (star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h)) +
          star h / ((star z₁) ^ 2 * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          star h / (star z₁ * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))) := by
  rw [vortexKernel_taylor_sub_sub_eq hz₁ hz₁h hz₂ hz₂h]
  have hs₁ : (star z₁ : ℂ) ≠ 0 := star_ne_zero.mpr hz₁
  have hs₂ : (star z₂ : ℂ) ≠ 0 := star_ne_zero.mpr hz₂
  have hs₁h : (star (z₁ + h) : ℂ) ≠ 0 := star_ne_zero.mpr hz₁h
  have hs₂h : (star (z₂ + h) : ℂ) ≠ 0 := star_ne_zero.mpr hz₂h
  field_simp
  ring

/-- Uniform $5 \|h\|^2 \|z_1 - z_2\| / R^4$ bound on the difference of two first-order Taylor
remainders whenever `z₁`, `z₂`, `z₁ + h`, and `z₂ + h` all have norm at least `R > 0` and
`‖h‖ ≤ R`. -/
theorem norm_vortexKernel_taylor_sub_sub_le {z₁ z₂ h : ℂ} {R : ℝ} (hR : 0 < R)
    (hz₁ : R ≤ ‖z₁‖) (hz₂ : R ≤ ‖z₂‖) (hz₁h : R ≤ ‖z₁ + h‖) (hz₂h : R ≤ ‖z₂ + h‖)
    (hh : ‖h‖ ≤ R) :
    ‖(vortexKernel (z₁ + h) - vortexKernel z₁ - fderiv ℝ vortexKernel z₁ h) -
      (vortexKernel (z₂ + h) - vortexKernel z₂ - fderiv ℝ vortexKernel z₂ h)‖ ≤
      5 * ‖h‖ ^ 2 * ‖z₁ - z₂‖ / R ^ 4 := by
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (hR.trans_le hz₁)
  have hz₂_ne : z₂ ≠ 0 := norm_pos_iff.mp (hR.trans_le hz₂)
  have hz₁h_ne : z₁ + h ≠ 0 := norm_pos_iff.mp (hR.trans_le hz₁h)
  have hz₂h_ne : z₂ + h ≠ 0 := norm_pos_iff.mp (hR.trans_le hz₂h)
  rw [vortexKernel_taylor_sub_sub_split_eq hz₁_ne hz₁h_ne hz₂_ne hz₂h_ne, norm_mul, norm_mul,
    norm_mul, Complex.norm_I, one_mul, norm_pow, norm_star, norm_star, norm_sub_rev]
  have ht1 : ‖(1 : ℂ) / ((star z₁) ^ 2 * star (z₁ + h) * star (z₂ + h))‖ ≤ 1 / R ^ 4 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_pow, norm_star, norm_star, norm_star]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc R ^ 4 = R ^ 2 * R * R := by ring
      _ ≤ ‖z₁‖ ^ 2 * ‖z₁ + h‖ * ‖z₂ + h‖ := by gcongr
  have ht2 : ‖(1 : ℂ) / (star z₁ * star (z₁ + h) * star z₂ * star (z₂ + h))‖ ≤ 1 / R ^ 4 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_star,
      norm_star]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc R ^ 4 = R * R * R * R := by ring
      _ ≤ ‖z₁‖ * ‖z₁ + h‖ * ‖z₂‖ * ‖z₂ + h‖ := by gcongr
  have ht3 : ‖(1 : ℂ) / (star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))‖ ≤ 1 / R ^ 4 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_pow, norm_star, norm_star, norm_star]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc R ^ 4 = R * R ^ 2 * R := by ring
      _ ≤ ‖z₁ + h‖ * ‖z₂‖ ^ 2 * ‖z₂ + h‖ := by gcongr
  have ht4 : ‖star h / ((star z₁) ^ 2 * star (z₁ + h) * star z₂ * star (z₂ + h))‖ ≤
      1 / R ^ 4 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_star, norm_star, norm_star,
      norm_star, norm_star]
    calc ‖h‖ / (‖z₁‖ ^ 2 * ‖z₁ + h‖ * ‖z₂‖ * ‖z₂ + h‖)
        ≤ R / (R ^ 2 * R * R * R) := by
          refine div_le_div₀ (by positivity) hh (by positivity) ?_
          gcongr
      _ = 1 / R ^ 4 := by field_simp
  have ht5 : ‖star h / (star z₁ * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))‖ ≤
      1 / R ^ 4 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_star, norm_star, norm_star,
      norm_star, norm_star]
    calc ‖h‖ / (‖z₁‖ * ‖z₁ + h‖ * ‖z₂‖ ^ 2 * ‖z₂ + h‖)
        ≤ R / (R * R * R ^ 2 * R) := by
          refine div_le_div₀ (by positivity) hh (by positivity) ?_
          gcongr
      _ = 1 / R ^ 4 := by field_simp
  have hsum : ‖1 / ((star z₁) ^ 2 * star (z₁ + h) * star (z₂ + h)) +
      1 / (star z₁ * star (z₁ + h) * star z₂ * star (z₂ + h)) +
      1 / (star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h)) +
      star h / ((star z₁) ^ 2 * star (z₁ + h) * star z₂ * star (z₂ + h)) +
      star h / (star z₁ * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))‖ ≤ 5 / R ^ 4 := by
    have htri : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
      fun a b c d e ↦ by
        linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
          norm_add_le (a + b) c, norm_add_le a b]
    calc ‖1 / ((star z₁) ^ 2 * star (z₁ + h) * star (z₂ + h)) +
          1 / (star z₁ * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          1 / (star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h)) +
          star h / ((star z₁) ^ 2 * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          star h / (star z₁ * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))‖
        ≤ _ := htri _ _ _ _ _
      _ ≤ 1 / R ^ 4 + 1 / R ^ 4 + 1 / R ^ 4 + 1 / R ^ 4 + 1 / R ^ 4 := by gcongr
      _ = 5 / R ^ 4 := by ring
  calc ‖h‖ ^ 2 * ‖z₁ - z₂‖ *
        ‖1 / ((star z₁) ^ 2 * star (z₁ + h) * star (z₂ + h)) +
          1 / (star z₁ * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          1 / (star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h)) +
          star h / ((star z₁) ^ 2 * star (z₁ + h) * star z₂ * star (z₂ + h)) +
          star h / (star z₁ * star (z₁ + h) * (star z₂) ^ 2 * star (z₂ + h))‖
      ≤ (‖h‖ ^ 2 * ‖z₁ - z₂‖) * (5 / R ^ 4) := by gcongr
    _ = 5 * ‖h‖ ^ 2 * ‖z₁ - z₂‖ / R ^ 4 := by ring

end KernelTaylorBounds

/-! ### Collision-Free Domain, Local Lipschitz, Uniqueness, and Breakdown -/

section ODETheory

/-- Open collision-free configuration space of pairwise distinct point vortices in `ℂ`. -/
def vortexConfigSpace (ι : Type*) : Set (ι → ℂ) :=
  {x | Pairwise fun j k ↦ x j ≠ x k}

/-- Definitional equality for `vortexConfigSpace`. -/
theorem vortexConfigSpace_def (ι : Type*) :
    vortexConfigSpace ι = {x : ι → ℂ | Pairwise fun j k ↦ x j ≠ x k} := by rfl

/-- Membership characterization for `vortexConfigSpace`. -/
@[simp, grind =]
theorem mem_vortexConfigSpace_iff {ι : Type*} {x : ι → ℂ} :
    x ∈ vortexConfigSpace ι ↔ Pairwise fun j k ↦ x j ≠ x k := by rfl

/-- For finite vortex index sets, the collision-free configuration space is open. -/
theorem isOpen_vortexConfigSpace {ι : Type*} [Finite ι] :
    IsOpen (vortexConfigSpace ι) := by
  have heq : vortexConfigSpace ι =
      ⋂ j : ι, ⋂ k : ι, ⋂ (_ : j ≠ k), {x : ι → ℂ | x j - x k ≠ 0} := by
    ext x
    simp only [mem_vortexConfigSpace_iff, mem_iInter, mem_ofPred_eq, sub_ne_zero]
    rfl
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_compl_singleton.preimage ((continuous_apply j).sub (continuous_apply k))

/-- Away from collisions, `vortexVelocity m` is $C^k$ smooth over `ℝ` for every order `k`. -/
theorem contDiffAt_vortexVelocity {ι : Type*} [Fintype ι] {k : WithTop ℕ∞} (m : ι → ℝ)
    {x : ι → ℂ} (hx : x ∈ vortexConfigSpace ι) :
    ContDiffAt ℝ k (vortexVelocity m) x := by
  classical
  have hvel : vortexVelocity m =
      fun y j ↦ ∑ p ∈ Finset.univ.erase j, m p • vortexKernel (y j - y p) := by
    ext y j
    exact vortexVelocity_eq_sum_erase m y j
  rw [hvel]
  refine contDiffAt_pi.mpr fun j ↦ ContDiffAt.sum fun p hp ↦ ?_
  have hne : x j - x p ≠ 0 := sub_ne_zero.mpr (hx (Finset.ne_of_mem_erase hp).symm)
  exact ((contDiffAt_vortexKernel hne).comp x
    ((contDiffAt_apply ℝ _ j x).sub (contDiffAt_apply ℝ _ p x))).const_smul (m p)

/-- On the collision-free domain, `vortexVelocity m` is locally Lipschitz. -/
theorem locallyLipschitzOn_vortexVelocity {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    LocallyLipschitzOn (vortexConfigSpace ι) (vortexVelocity m) := by
  intro x hx
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    (contDiffAt_vortexVelocity (k := (1 : WithTop ℕ∞)) m hx).contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hlip : LocallyLipschitzOn (ball x r) (vortexVelocity m) :=
    (hu_cd.mono hr_sub).locallyLipschitzOn (convex_ball x r)
  obtain ⟨K, t, ht_nhds, ht_lip⟩ := hlip (mem_ball_self hr)
  rw [(isOpen_ball.nhdsWithin_eq (mem_ball_self hr))] at ht_nhds
  exact ⟨K, t, nhdsWithin_le_nhds ht_nhds, ht_lip⟩

/-- Equivalence between `IsPointVortexSolOn m (Icc 0 T) x` and `ODE.IsLocalForwardODESol`. -/
theorem isPointVortexSolOn_Icc_iff_ode {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → ι → ℂ} :
    IsPointVortexSolOn m (Icc 0 T) x ↔
      ODE.IsLocalForwardODESol (vortexVelocity m) (vortexConfigSpace ι) (x 0) T x := by
  simp only [isPointVortexSolOn_iff, ODE.isLocalForwardODESol_iff, mem_vortexConfigSpace_iff,
    hasDerivWithinAt_pi, hT, true_and]

/-- Exact equivalence between `IsPointVortexSolOn m (Ico 0 T) x` and `ODE.IsForwardODESolIco`. -/
theorem isPointVortexSolOn_Ico_iff_ode {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ} (hT : 0 < T)
    {x : ℝ → ι → ℂ} :
    IsPointVortexSolOn m (Ico 0 T) x ↔
      ODE.IsForwardODESolIco (vortexVelocity m) (vortexConfigSpace ι) (x 0) T x := by
  simp only [isPointVortexSolOn_iff, ODE.isForwardODESolIco_iff, mem_vortexConfigSpace_iff,
    hasDerivWithinAt_pi, hT, true_and]

/-- Exact equivalence between `IsPointVortexSolOn m (Ici 0) x` and `ODE.IsGlobalForwardODESol`. -/
theorem isPointVortexSolOn_Ici_iff_ode {ι : Type*} [Fintype ι] {m : ι → ℝ} {x : ℝ → ι → ℂ} :
    IsPointVortexSolOn m (Ici 0) x ↔
      ODE.IsGlobalForwardODESol (vortexVelocity m) (vortexConfigSpace ι) (x 0) x := by
  simp only [isPointVortexSolOn_iff, ODE.isGlobalForwardODESol_iff, mem_vortexConfigSpace_iff,
    hasDerivWithinAt_pi, true_and]

namespace IsPointVortexSolOn

variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- Uniqueness of point-vortex solutions on `[0, T]`. -/
theorem eqOn_Icc {T : ℝ} {x y : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Icc 0 T) x) (hy : IsPointVortexSolOn m (Icc 0 T) y)
    (h0 : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have hx' := (isPointVortexSolOn_Icc_iff_ode hT).mp hx
    have hy' := (isPointVortexSolOn_Icc_iff_ode hT).mp hy
    rw [← h0] at hy'
    exact ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_vortexVelocity m) hx' hy'
  · intro t ht
    exfalso
    exact hT (ht.1.trans ht.2)

/-- Uniqueness of point-vortex solutions on `[0, T)`. -/
theorem eqOn_Ico {T : ℝ} {x y : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x) (hy : IsPointVortexSolOn m (Ico 0 T) y)
    (h0 : x 0 = y 0) :
    EqOn x y (Ico 0 T) := by
  by_cases hT : 0 < T
  · have hx' := (isPointVortexSolOn_Ico_iff_ode hT).mp hx
    have hy' := (isPointVortexSolOn_Ico_iff_ode hT).mp hy
    rw [← h0] at hy'
    exact ODE.eqOn_Ico_of_locallyLipschitzOn (locallyLipschitzOn_vortexVelocity m) hx' hy'
  · intro t ht
    exfalso
    exact hT (ht.1.trans_lt ht.2)

/-- Uniqueness of global forward point-vortex solutions on `[0, ∞)`. -/
theorem eqOn_Ici {x y : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ici 0) x) (hy : IsPointVortexSolOn m (Ici 0) y)
    (h0 : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  have hx' := isPointVortexSolOn_Ici_iff_ode.mp hx
  have hy' := isPointVortexSolOn_Ici_iff_ode.mp hy
  rw [← h0] at hy'
  exact ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_vortexVelocity m) hx' hy'

/-- Forward-and-backward uniqueness of point-vortex solutions on any order-connected time set `J`
given agreement at a single base time `t₀ ∈ J`. -/
theorem eqOn_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) {x y : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hy : IsPointVortexSolOn m J y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h0 : x t₀ = y t₀) :
    EqOn x y J := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc 0 (t - t₀) ⊆ (fun s ↦ s + t₀) ⁻¹' J := fun s hs ↦
      hJ.out ht₀ ht ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx' := (hx.shift t₀).mono hsub
    have hy' := (hy.shift t₀).mono hsub
    have heq := hx'.eqOn_Icc hy' (by simpa using h0) ⟨sub_nonneg.mpr hle, le_rfl⟩
    simpa using heq
  · have hsub : Icc 0 (t₀ - t) ⊆ (fun s ↦ t₀ - s) ⁻¹' J := fun s hs ↦
      hJ.out ht ht₀ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hx' := (hx.reverse t₀).mono hsub
    have hy' := (hy.reverse t₀).mono hsub
    have heq := hx'.eqOn_Icc hy' (by simpa using h0) ⟨sub_nonneg.mpr hle, le_rfl⟩
    simpa using heq

/-- Uniqueness of point-vortex solutions on any convex set `J` given agreement at `t₀ ∈ J`. -/
theorem eqOn_of_convex {J : Set ℝ} (hJ : Convex ℝ J) {x y : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m J x) (hy : IsPointVortexSolOn m J y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h0 : x t₀ = y t₀) :
    EqOn x y J :=
  hx.eqOn_of_ordConnected hJ.ordConnected hy ht₀ h0

end IsPointVortexSolOn

private lemma exists_collision_of_compact_exit {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ}
    {x : ℝ → ι → ℂ} (hT : 0 < T) (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hexit : ∀ K : Set (ι → ℂ), IsCompact K → K ⊆ vortexConfigSpace ι →
      ∃ t₁ ∈ Ico 0 T, ∀ t ∈ Ico t₁ T, x t ∉ K) :
    ∀ δ > (0 : ℝ), ∀ t₀ < T, ∃ t ∈ Ico t₀ T, ∃ j k : ι, j ≠ k ∧ ‖x t j - x t k‖ < δ := by
  intro δ hδ t₀ ht₀
  by_contra hno
  push Not at hno
  let s₀ : ℝ := max t₀ 0
  have hs₀_mem : s₀ ∈ Ico 0 T := ⟨le_max_right _ _, max_lt ht₀ hT⟩
  have hsep : ∀ t ∈ Ico s₀ T, ∀ j k : ι, j ≠ k → δ ≤ ‖x t j - x t k‖ := fun t ht j k hjk ↦
    hno t ⟨(le_max_left t₀ 0).trans ht.1, ht.2⟩ j k hjk
  let C : ℝ := (∑ k : ι, |m k|) * δ⁻¹
  have hC : 0 ≤ C := by positivity
  have hvel_bound : ∀ t ∈ Ico s₀ T, ∀ j : ι, ‖vortexVelocity m (x t) j‖ ≤ C := fun t ht j ↦ by
    rw [vortexVelocity_apply]
    calc ‖∑ k : ι, m k • vortexKernel (x t j - x t k)‖
        ≤ ∑ k : ι, ‖m k • vortexKernel (x t j - x t k)‖ := norm_sum_le _ _
      _ = ∑ k : ι, |m k| * ‖x t j - x t k‖⁻¹ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel]
      _ ≤ ∑ k : ι, |m k| * δ⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rcases eq_or_ne j k with rfl | hjk
          · simp [hδ.le]
          · exact inv_anti₀ hδ (hsep t ht j k hjk)
      _ = C := by rw [← Finset.sum_mul]
  let M : ℝ := C * (T - s₀)
  have hM : 0 ≤ M := mul_nonneg hC (sub_nonneg.mpr hs₀_mem.2.le)
  have hpos_bound : ∀ t ∈ Ico s₀ T, ‖x t - x s₀‖ ≤ M := fun t ht ↦ by
    rw [pi_norm_le_iff_of_nonneg hM]
    intro j
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ico s₀ T)
      (fun u hu ↦ (hx.hasDerivWithinAt ⟨(le_max_right t₀ 0).trans hu.1, hu.2⟩ j).mono
        (Ico_subset_Ico_left (le_max_right t₀ 0)))
      (fun u hu ↦ hvel_bound u hu j)
      (convex_Ico s₀ T) ⟨le_rfl, hs₀_mem.2⟩ ht
    calc ‖x t j - x s₀ j‖ ≤ C * ‖t - s₀‖ := hmvt
      _ = C * (t - s₀) := by rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
      _ ≤ C * (T - s₀) := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le s₀) hC
  let K : Set (ι → ℂ) :=
    closedBall (x s₀) M ∩ ⋂ j : ι, ⋂ k : ι, ⋂ (_ : j ≠ k), {y : ι → ℂ | δ ≤ ‖y j - y k‖}
  have hK_closed : IsClosed K := by
    refine isClosed_closedBall.inter (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ ?_)
    exact isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply k)).norm
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed
    (Metric.isBounded_closedBall.subset inter_subset_left)
  have hK_sub : K ⊆ vortexConfigSpace ι := fun y hy j k hjk ↦ by
    have hmem := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hy.2 j) k) hjk
    exact sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le hmem))
  obtain ⟨t₁, ht₁, hout⟩ := hexit K hK_compact hK_sub
  let t : ℝ := max s₀ t₁
  have ht_s₀ : t ∈ Ico s₀ T := ⟨le_max_left _ _, max_lt hs₀_mem.2 ht₁.2⟩
  have ht_t₁ : t ∈ Ico t₁ T := ⟨le_max_right _ _, max_lt hs₀_mem.2 ht₁.2⟩
  refine hout t ht_t₁ ⟨mem_closedBall_iff_norm.mpr (hpos_bound t ht_s₀), ?_⟩
  exact mem_iInter.mpr fun j ↦ mem_iInter.mpr fun k ↦ mem_iInter.mpr fun hjk ↦
    hsep t ht_s₀ j k hjk

/-- **Maximal forward existence and collision-or-global dichotomy**: for any finite vortex system
starting at `x₀ ∈ vortexConfigSpace ι`, either there exists a unique global forward solution on
`[0, ∞)`, or there exist a finite maximal time `T_max > 0` and a unique maximal solution on
`[0, T_max)` that exits every compact subset of `vortexConfigSpace ι` and exhibits arbitrarily
close vortex pairs as `t → T_max⁻`. -/
theorem exists_global_or_maximal_collision {ι : Type*} [Fintype ι] (m : ι → ℝ) {x₀ : ι → ℂ}
    (hx₀ : x₀ ∈ vortexConfigSpace ι) :
    (∃ x : ℝ → ι → ℂ, x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
      ∀ y : ℝ → ι → ℂ, y 0 = x₀ → IsPointVortexSolOn m (Ici 0) y → EqOn y x (Ici 0)) ∨
    (∃ T_max > (0 : ℝ), ∃ x : ℝ → ι → ℂ,
      ODE.forwardExistenceSet (vortexVelocity m) (vortexConfigSpace ι) x₀ = Ico 0 T_max ∧
      x 0 = x₀ ∧ IsPointVortexSolOn m (Ico 0 T_max) x ∧
      (∀ y : ℝ → ι → ℂ, y 0 = x₀ → IsPointVortexSolOn m (Ico 0 T_max) y →
        EqOn y x (Ico 0 T_max)) ∧
      (∀ K : Set (ι → ℂ), IsCompact K → K ⊆ vortexConfigSpace ι →
        ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, x t ∉ K) ∧
      ∀ δ > (0 : ℝ), ∀ t₀ < T_max,
        ∃ t ∈ Ico t₀ T_max, ∃ j k : ι, j ≠ k ∧ ‖x t j - x t k‖ < δ) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_vortexConfigSpace
      (locallyLipschitzOn_vortexVelocity m) hx₀ with
    ⟨x, hx, huniq⟩ | ⟨T_max, hT, x, hset, hx, huniq, hexit⟩
  · left
    have h0 : x 0 = x₀ := hx.apply_zero
    have hx' : IsPointVortexSolOn m (Ici 0) x := by
      rw [isPointVortexSolOn_Ici_iff_ode, h0]
      exact hx
    refine ⟨x, h0, hx', fun y hy0 hy ↦ ?_⟩
    rw [isPointVortexSolOn_Ici_iff_ode, hy0] at hy
    exact huniq y hy
  · right
    have h0 : x 0 = x₀ := hx.apply_zero
    have hx' : IsPointVortexSolOn m (Ico 0 T_max) x := by
      rw [isPointVortexSolOn_Ico_iff_ode hT, h0]
      exact hx
    refine ⟨T_max, hT, x, hset, h0, hx', fun y hy0 hy ↦ ?_, hexit,
      exists_collision_of_compact_exit hT hx' hexit⟩
    rw [isPointVortexSolOn_Ico_iff_ode hT, hy0] at hy
    exact huniq y hy

/-- **Collision breakdown criterion** (Section 1 & Section 3): if a point-vortex solution on
`[0, T)` (`0 < T`) cannot be extended to `[0, T')` for any `T' > T`, then
$\liminf_{t \to T^-} \min_{j \neq k} \|x_j(t) - x_k(t)\| = 0$, i.e. arbitrarily close vortex pairs
occur near `T`. -/
theorem exists_collision_of_not_extendable {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ}
    {x : ℝ → ι → ℂ} (hT : 0 < T) (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hmax : ∀ T' > T, ¬ ∃ y : ℝ → ι → ℂ, IsPointVortexSolOn m (Ico 0 T') y ∧ EqOn x y (Ico 0 T)) :
    ∀ δ > (0 : ℝ), ∀ t₀ < T, ∃ t ∈ Ico t₀ T, ∃ j k : ι, j ≠ k ∧ ‖x t j - x t k‖ < δ := by
  have hx₀ : x 0 ∈ vortexConfigSpace ι := hx.pairwise_ne ⟨le_rfl, hT⟩
  rcases exists_global_or_maximal_collision m hx₀ with
    ⟨y, hy0, hy, _⟩ | ⟨T_max, hT_max, y, hset, hy0, hy, _, hexit, hcoll⟩
  · exfalso
    refine hmax (T + 1) (lt_add_one T) ⟨y, hy.mono Ico_subset_Ici_self, ?_⟩
    exact hx.eqOn_Ico (hy.mono Ico_subset_Ici_self) hy0.symm
  · have hle : T ≤ T_max := by
      by_contra hlt
      have hT_max_lt : T_max < T := lt_of_not_ge hlt
      have hmem : T_max ∈ ODE.forwardExistenceSet (vortexVelocity m) (vortexConfigSpace ι)
          (x 0) := by
        refine ⟨x, ?_⟩
        exact ((isPointVortexSolOn_Ico_iff_ode hT).mp hx).restrict_Icc hT_max.le hT_max_lt
      rw [hset] at hmem
      exact lt_irrefl T_max hmem.2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have heq : EqOn x y (Ico 0 T) := hx.eqOn_Ico hy hy0.symm
      intro δ hδ t₀ ht₀
      obtain ⟨t, ht, j, k, hjk, hdist⟩ := hcoll δ hδ (max t₀ 0) (max_lt ht₀ hT)
      have ht_ico : t ∈ Ico 0 T := ⟨(le_max_right t₀ 0).trans ht.1, ht.2⟩
      refine ⟨t, ⟨(le_max_left t₀ 0).trans ht.1, ht.2⟩, j, k, hjk, ?_⟩
      simpa only [heq ht_ico] using hdist
    · exfalso
      refine hmax T_max hlt ⟨y, hy, ?_⟩
      exact hx.eqOn_Ico (hy.mono (Ico_subset_Ico_right hlt.le)) hy0.symm

/-- **Collision breakdown criterion** in terms of `ODE.forwardExistenceSet`: if `x` solves the
point-vortex ODE on `[0, T)` (`0 < T`) and `ODE.forwardExistenceSet ... (x 0) = Ico 0 T`, then
arbitrarily close vortex pairs occur near `T`. -/
theorem exists_collision_of_forwardExistenceSet_eq {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ}
    {x : ℝ → ι → ℂ} (hT : 0 < T) (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hset : ODE.forwardExistenceSet (vortexVelocity m) (vortexConfigSpace ι) (x 0) = Ico 0 T) :
    ∀ δ > (0 : ℝ), ∀ t₀ < T, ∃ t ∈ Ico t₀ T, ∃ j k : ι, j ≠ k ∧ ‖x t j - x t k‖ < δ := by
  refine exists_collision_of_not_extendable hT hx fun T' hT' ⟨y, hy, heq⟩ ↦ ?_
  have h0 : y 0 = x 0 := (heq ⟨le_rfl, hT⟩).symm
  have hmem : T ∈ ODE.forwardExistenceSet (vortexVelocity m) (vortexConfigSpace ι) (x 0) := by
    refine ⟨y, ?_⟩
    rw [← h0]
    exact ((isPointVortexSolOn_Ico_iff_ode (hT.trans hT')).mp hy).restrict_Icc hT.le hT'
  rw [hset] at hmem
  exact lt_irrefl T hmem.2

end ODETheory

end Papers.arxiv_2402_07316

end
