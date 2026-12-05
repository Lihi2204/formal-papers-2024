module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Stevenson, "Periodic Gravity-Capillary
   Roll Wave Solutions to the Inclined Viscous Shallow Water Equations in Two Dimensions",
   arXiv:2407.03478, https://arxiv.org/abs/2407.03478, DOI: https://doi.org/10.1137/24m1674406.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03478.Parameters
public import Papers.arxiv_2407_03478.Spaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gravity-Capillary Stress Tensor, Shallow-Water Nonlinearity, and Reflection Symmetry

This module formalizes the gravity-capillary stress tensor and its divergence identity, the
direct traveling-wave formulation of the inclined viscous shallow-water PDE system, the
nonlinear operator $N(\gamma, \kappa, u, \eta)$ together with its smoothness, parity
preservation, vanishing Fréchet derivative at the trivial equilibrium, and equivalence with
$(P + N)(\gamma, \kappa, u, \eta) = 0$, as well as the first-coordinate reflection isometries
intertwining positive and negative wave-speed/tilt parameters for `arXiv:2407.03478`, verified
under standard Lean axioms.

## Main declarations

- **Gravity-capillary stress tensor**: `gravityCapillaryStressTensor`,
  `gravityCapillaryStressTensor_symm`, `divMatrix_gravityCapillaryStressTensor_eq`.
- **Direct traveling shallow-water PDE**: `SolvesTravelingShallowWater`,
  `SolvesTravelingShallowWater_def`, `solvesTravelingShallowWater_zero`.
- **Nonlinear operator and parity retraction**: `nonlinN`, `retractY`, `nonlinNParity`,
  `nonlinNParityEucl`, `contDiff_nonlinN`, `nonlinN_mem_YSpace`, `toYBar_nonlinNParity`,
  `contDiff_nonlinNParity`, `contDiff_nonlinNParityEucl`.
- **Vanishing linearization at the origin and operator-PDE equivalence**:
  `nonlinN_zero`, `nonlinNParity_zero`, `hasFDerivAt_nonlinN_zero`, `fderiv_nonlinN_zero`,
  `fderiv_nonlinNParity_zero`, `fderiv_nonlinNParityEucl_zero`,
  `solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero`,
  `solvesTravelingShallowWater_toXBar_iff`.
- **First-coordinate reflection symmetries**: `reflectXBar`, `reflectX`, `reflectYBar`,
  `reflectY`, `linP_reflectXBar`, `nonlinN_reflectXBar`, `linPParity_reflectX`,
  `nonlinNParity_reflectX`, `linPParity_add_nonlinNParity_reflect_eq_zero_iff`,
  `solvesTravelingShallowWater_reflect_iff`.

## Source correspondence

Corresponds to `2_draft.tex` (`arXiv:2407.03478`):
- `\eqref{the gravity capilary stress tensor}`: `gravityCapillaryStressTensor`,
  `divMatrix_gravityCapillaryStressTensor_eq`.
- `\eqref{traveling form of the equations}`: `SolvesTravelingShallowWater`.
- `\eqref{definition of the nonlinearity}`,
  `\label{proposition on analysis of the nonlinearity}`:
  `nonlinN`, `nonlinNParity`, `nonlinNParityEucl`, `contDiff_nonlinN`, `nonlinN_mem_YSpace`,
  `fderiv_nonlinN_zero`, `solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero`.
- `\eqref{reflection equation 1}`, `\eqref{reflection equation 2}`:
  `reflectXBar`, `reflectX`, `reflectYBar`, `reflectY`, `linP_reflectXBar`,
  `nonlinN_reflectXBar`, `linPParity_reflectX`, `nonlinNParity_reflectX`,
  `linPParity_add_nonlinNParity_reflect_eq_zero_iff`, `solvesTravelingShallowWater_reflect_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03478

noncomputable section

open PeriodicBox

/-! ### 1. Gravity-Capillary Stress Tensor Identity -/

/-- The gravity-capillary stress tensor
$\mathbb{G}_{g, \sigma}(\bar{\eta}) = \frac{g}{2}\bar{\eta}^2 I_{2 \times 2}
- \frac{\sigma}{2}(\Delta(\bar{\eta}^2) - |\nabla \bar{\eta}|^2) I_{2 \times 2}
+ \sigma \nabla \bar{\eta} \otimes \nabla \bar{\eta}$
for a periodic free-surface profile $\bar{\eta} \in H^3(\mathbb{T}^2_L)$. -/
def gravityCapillaryStressTensor (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) : Fin 2 → Fin 2 → RealPeriodicBoxSobolev L 1 :=
  let ηSq := realMul (by norm_num : (2 : ℝ) / 2 < 3) η η
  let dη (j : Fin 2) := realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) j η
  let gradSq := realInclusion (by norm_num : (1 : ℝ) ≤ 2)
    (realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη 0) (dη 0) +
      realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη 1) (dη 1))
  let diagTerm := (g / 2) • realInclusion (by norm_num : (1 : ℝ) ≤ 3) ηSq -
    (σ / 2) • (realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) ηSq - gradSq)
  fun i j ↦ (if i = j then diagTerm else 0) +
    σ • realInclusion (by norm_num : (1 : ℝ) ≤ 2)
      (realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη i) (dη j))

/-- Definitional expansion of `gravityCapillaryStressTensor`. -/
theorem gravityCapillaryStressTensor_def (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) :
    gravityCapillaryStressTensor g σ L η =
      let ηSq := realMul (by norm_num : (2 : ℝ) / 2 < 3) η η
      let dη (j : Fin 2) := realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) j η
      let gradSq := realInclusion (by norm_num : (1 : ℝ) ≤ 2)
        (realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη 0) (dη 0) +
          realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη 1) (dη 1))
      let diagTerm := (g / 2) • realInclusion (by norm_num : (1 : ℝ) ≤ 3) ηSq -
        (σ / 2) • (realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) ηSq - gradSq)
      fun i j ↦ (if i = j then diagTerm else 0) +
        σ • realInclusion (by norm_num : (1 : ℝ) ≤ 2)
          (realMul (by norm_num : (2 : ℝ) / 2 < 2) (dη i) (dη j)) := by rfl

/-- Entrywise formula for `gravityCapillaryStressTensor`. -/
@[simp, grind =]
theorem gravityCapillaryStressTensor_apply (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) (i j : Fin 2) :
    gravityCapillaryStressTensor g σ L η i j =
      (if i = j then
        (g / 2) • realInclusion (by norm_num : (1 : ℝ) ≤ 3)
            (realMul (by norm_num : (2 : ℝ) / 2 < 3) η η) -
          (σ / 2) • (realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3)
              (realMul (by norm_num : (2 : ℝ) / 2 < 3) η η) -
            realInclusion (by norm_num : (1 : ℝ) ≤ 2)
              (realMul (by norm_num : (2 : ℝ) / 2 < 2)
                  (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0 η)
                  (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0 η) +
                realMul (by norm_num : (2 : ℝ) / 2 < 2)
                  (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1 η)
                  (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1 η)))
       else 0) +
        σ • realInclusion (by norm_num : (1 : ℝ) ≤ 2)
          (realMul (by norm_num : (2 : ℝ) / 2 < 2)
            (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) i η)
            (realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) j η)) := by rfl

/-- Symmetry of the gravity-capillary stress tensor $\mathbb{G}_{g, \sigma}(\bar{\eta})$. -/
theorem gravityCapillaryStressTensor_symm (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) (i j : Fin 2) :
    gravityCapillaryStressTensor g σ L η i j = gravityCapillaryStressTensor g σ L η j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [gravityCapillaryStressTensor_apply, hij, hji, ↓reduceIte, zero_add]
    rw [realMul_comm (by norm_num : (2 : ℝ) / 2 < 2)]

private lemma summable_coeff_mul_of_gt_one {L : Fin 2 → ℝ} {s r : ℝ}
    (hs : (2 : ℝ) / 2 < s) (hr : 0 ≤ r) (u : RealPeriodicBoxSobolev L s)
    (v : RealPeriodicBoxSobolev L r) (k : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦ u.coeff m * v.coeff (k - m) := by
  let v0 : RealPeriodicBoxSobolev L 0 := realInclusion hr v
  have hbound (m : Fin 2 → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v0‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L)), ← realInclusion_coeff hr v (k - m)]
    have hnc := norm_coeff_le v0.toComplex (k - m)
    rw [normWeight_def, sobolevWeight_zero_left, mul_one, ← RealPeriodicBoxSobolev.coeff_def,
      norm_toComplex] at hnc
    exact hnc
  exact ((summable_norm_coeff hs u.toComplex).mul_right
    ((Real.sqrt (boxVol L))⁻¹ * ‖v0‖)).of_norm_bounded fun m ↦ by
      rw [norm_mul, RealPeriodicBoxSobolev.coeff_def]
      exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

private lemma tsum_eq_half_symm (k : Fin 2 → ℤ) {F : (Fin 2 → ℤ) → ℂ} (hF : Summable F) :
    (∑' m, F m) = (1 / 2 : ℂ) * ∑' m, (F m + F (k - m)) := by
  have hF' : Summable (fun m ↦ F (k - m)) := (Equiv.subLeft k).summable_iff.2 hF
  have heq : (∑' m, F (k - m)) = ∑' m, F m := (Equiv.subLeft k).tsum_eq F
  rw [hF.tsum_add hF', heq]; ring

private lemma div_gravityCapillary_entry_coeff (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) (i : Fin 2) (k : Fin 2 → ℤ) :
    (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0
        (gravityCapillaryStressTensor g σ L η i 0) +
      realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
        (gravityCapillaryStressTensor g σ L η i 1)).coeff k =
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3) η
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) i
          (g • realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
            σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η))).coeff k := by
  have hs3 : (2 : ℝ) / 2 < 3 := by norm_num
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  set d0 := realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 0 η with hd0
  set d1 := realPartialDeriv L (by norm_num : (2 : ℝ) + 1 ≤ 3) 1 η with hd1
  set pot := g • realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
    σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η with hpot
  have hS_η := summable_coeff_mul_of_gt_one hs3 (by norm_num) η η k
  have hS_00 := summable_coeff_mul_of_gt_one hs2 (by norm_num) d0 d0 k
  have hS_11 := summable_coeff_mul_of_gt_one hs2 (by norm_num) d1 d1 k
  have hS_01 := summable_coeff_mul_of_gt_one hs2 (by norm_num) d0 d1 k
  have hS_10 := summable_coeff_mul_of_gt_one hs2 (by norm_num) d1 d0 k
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
  have hk0 (m : Fin 2 → ℤ) : freq L k 0 = freq L m 0 + freq L (k - m) 0 := by
    rw [← freq_add, add_sub_cancel]
  have hk1 (m : Fin 2 → ℤ) : freq L k 1 = freq L m 1 + freq L (k - m) 1 := by
    rw [← freq_add, add_sub_cancel]
  revert i; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · set w0 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 pot with hw0
    have hS_rhs := summable_coeff_mul_of_gt_one hs3 le_rfl η w0 k
    simp only [gravityCapillaryStressTensor_apply, Fin.reduceEq, ↓reduceIte, zero_add, ← hd0, ← hd1]
    simp only [RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, realMul_coeff, realMulHsHt_coeff]
    let s1 := hS_η.mul_left ((g / 2 : ℝ) : ℂ)
    let s2 := ((hS_η.mul_left (-(freqSq L k : ℂ))).sub (hS_00.add hS_11)).mul_left
      ((σ / 2 : ℝ) : ℂ)
    let s3 := ((s1.sub s2).add (hS_00.mul_left (σ : ℂ))).mul_left (Complex.I * (freq L k 0 : ℂ))
    let s4 := (hS_01.mul_left (σ : ℂ)).mul_left (Complex.I * (freq L k 1 : ℂ))
    simp only [← tsum_mul_left]
    rw [← hS_00.tsum_add hS_11, ← (hS_η.mul_left (-(freqSq L k : ℂ))).tsum_sub (hS_00.add hS_11)]
    simp only [← tsum_mul_left]
    rw [← s1.tsum_sub s2, ← (s1.sub s2).tsum_add (hS_00.mul_left (σ : ℂ))]
    simp only [← tsum_mul_left]
    rw [← s3.tsum_add s4, tsum_eq_half_symm k (s3.add s4), tsum_eq_half_symm k hS_rhs]
    congr 1; refine tsum_congr fun m ↦ ?_
    simp only [hd0, hd1, hw0, hpot, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, freqSq_def, Fin.sum_univ_two, hk0 m, hk1 m]
    push_cast; ring_nf; simp only [hI3]; ring
  · set w1 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 pot with hw1
    have hS_rhs := summable_coeff_mul_of_gt_one hs3 le_rfl η w1 k
    simp only [gravityCapillaryStressTensor_apply, Fin.reduceEq, ↓reduceIte, zero_add, ← hd0, ← hd1]
    simp only [RealPeriodicBoxSobolev.add_coeff, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, realMul_coeff, realMulHsHt_coeff]
    let s1 := hS_η.mul_left ((g / 2 : ℝ) : ℂ)
    let s2 := ((hS_η.mul_left (-(freqSq L k : ℂ))).sub (hS_00.add hS_11)).mul_left
      ((σ / 2 : ℝ) : ℂ)
    let s3 := (hS_10.mul_left (σ : ℂ)).mul_left (Complex.I * (freq L k 0 : ℂ))
    let s4 := ((s1.sub s2).add (hS_11.mul_left (σ : ℂ))).mul_left (Complex.I * (freq L k 1 : ℂ))
    simp only [← tsum_mul_left]
    rw [← hS_00.tsum_add hS_11, ← (hS_η.mul_left (-(freqSq L k : ℂ))).tsum_sub (hS_00.add hS_11)]
    simp only [← tsum_mul_left]
    rw [← s1.tsum_sub s2, ← (s1.sub s2).tsum_add (hS_11.mul_left (σ : ℂ))]
    simp only [← tsum_mul_left]
    rw [← s3.tsum_add s4, tsum_eq_half_symm k (s3.add s4), tsum_eq_half_symm k hS_rhs]
    congr 1; refine tsum_congr fun m ↦ ?_
    simp only [hd0, hd1, hw1, hpot, RealPeriodicBoxSobolev.sub_coeff,
      RealPeriodicBoxSobolev.smul_coeff, realPartialDeriv_coeff, realInclusion_coeff,
      realLaplacian_coeff, freqSq_def, Fin.sum_univ_two, hk0 m, hk1 m]
    push_cast; ring_nf; simp only [hI3]; ring

/-- Divergence identity for the gravity-capillary stress tensor:
$\nabla \cdot \mathbb{G}_{g, \sigma}(\bar{\eta}) = \bar{\eta} \nabla(g \bar{\eta}
- \sigma \Delta \bar{\eta})$ in $H^0(\mathbb{T}^2_L; \mathbb{R}^2)$. -/
theorem divMatrix_gravityCapillaryStressTensor_eq (g σ : ℝ) (L : Fin 2 → ℝ)
    (η : RealPeriodicBoxSobolev L 3) :
    divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1) (gravityCapillaryStressTensor g σ L η) =
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3) η
          (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0
            (g • realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
              σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η)),
       realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3) η
          (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
            (g • realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
              σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η))) := by
  rw [divMatrix_apply]
  exact Prod.ext
    (RealPeriodicBoxSobolev.coeff_injective (funext (div_gravityCapillary_entry_coeff g σ L η 0)))
    (RealPeriodicBoxSobolev.coeff_injective (funext (div_gravityCapillary_entry_coeff g σ L η 1)))

/-! ### 2. Direct Traveling Shallow-Water PDE Predicate -/

/-- Direct PDE predicate for traveling-wave solutions $(u, \eta) \in \bar{\mathbf{X}}_L$ of the
non-dimensional inclined viscous shallow-water equations with viscosity $\mu$, inverse Bond
number $\sigma$, relative wave speed $\gamma$, and tilt parameter $\kappa$:
$$(1 + \eta)(u - \gamma e_1) \cdot \nabla u + u - \mu \nabla \cdot ((1 + \eta) \mathbb{S} u)
  + (1 + \eta) \nabla (1 - \sigma \Delta) \eta - \kappa e_1 \eta = 0$$
in $H^0(\mathbb{T}^2_L; \mathbb{R}^2)$ and
$$-\gamma \partial_1 \eta + \nabla \cdot ((1 + \eta) u) = 0$$
in $H^1(\mathbb{T}^2_L)$. -/
def SolvesTravelingShallowWater (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (u : XBarVelo L) (η : XBarSurf L) : Prop :=
  let onePlusη := realConst L 3 1 + η.1; let w : XBarVelo L := (u.1 - realConst L 2 γ, u.2)
  let wGradU : YBarMome L :=
    (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1) +
      realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.2
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.1),
     realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2) +
      realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.2
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.2))
  let advect : YBarMome L :=
    (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη wGradU.1,
     realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη wGradU.2)
  let damp : YBarMome L :=
    (realInclusion (by norm_num : (0 : ℝ) ≤ 2) u.1, realInclusion (by norm_num : (0 : ℝ) ≤ 2) u.2)
  let visc : YBarMome L := μ • divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
    (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) onePlusη (stressTensor L u i j))
  let surfPot := realInclusion (by norm_num : (1 : ℝ) ≤ 3) η.1 -
    σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η.1
  let cap : YBarMome L :=
    (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 surfPot),
     realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 surfPot))
  let tilt : YBarMome L := (κ • realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1, 0)
  let onePlusη2 := realInclusion (by norm_num : (2 : ℝ) ≤ 3) onePlusη
  advect + damp - visc + cap - tilt = 0 ∧
    -γ • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 η.1 +
      (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (realMul (by norm_num : (2 : ℝ) / 2 < 2) onePlusη2 u.1,
         realMul (by norm_num : (2 : ℝ) / 2 < 2) onePlusη2 u.2) :
        RealPeriodicBoxSobolev L 1) = 0

/-- Definitional expansion of `SolvesTravelingShallowWater`. -/
theorem SolvesTravelingShallowWater_def (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ)
    (u : XBarVelo L) (η : XBarSurf L) :
    SolvesTravelingShallowWater μ σ L γ κ u η ↔
      let onePlusη := realConst L 3 1 + η.1; let w : XBarVelo L := (u.1 - realConst L 2 γ, u.2)
      let wGradU : YBarMome L :=
        (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.1
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1) +
          realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.2
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.1),
         realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.1
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2) +
          realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) w.2
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.2))
      let advect : YBarMome L :=
        (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη wGradU.1,
         realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη wGradU.2)
      let damp : YBarMome L :=
        (realInclusion (by norm_num : (0 : ℝ) ≤ 2) u.1,
         realInclusion (by norm_num : (0 : ℝ) ≤ 2) u.2)
      let visc : YBarMome L := μ • divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) onePlusη (stressTensor L u i j))
      let surfPot := realInclusion (by norm_num : (1 : ℝ) ≤ 3) η.1 -
        σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η.1
      let cap : YBarMome L :=
        (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 surfPot),
         realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 surfPot))
      let tilt : YBarMome L := (κ • realInclusion (by norm_num : (0 : ℝ) ≤ 3) η.1, 0)
      let onePlusη2 := realInclusion (by norm_num : (2 : ℝ) ≤ 3) onePlusη
      advect + damp - visc + cap - tilt = 0 ∧
        -γ • realPartialDeriv L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0 η.1 +
          (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (realMul (by norm_num : (2 : ℝ) / 2 < 2) onePlusη2 u.1,
             realMul (by norm_num : (2 : ℝ) / 2 < 2) onePlusη2 u.2) :
            RealPeriodicBoxSobolev L 1) = 0 := by rfl

/-- The trivial equilibrium $(u, \eta) = (0, 0)$ solves the traveling shallow-water equations
for all parameter values. -/
theorem solvesTravelingShallowWater_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    SolvesTravelingShallowWater μ σ L γ κ 0 0 := by
  rw [SolvesTravelingShallowWater_def]
  have hst : (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) (realConst L 3 1 + (0 : XBarSurf L).1)
      (stressTensor L 0 i j)) = 0 := by ext i j; simp
  refine ⟨?_, by simp [divVec_coe]⟩
  rw [hst, map_zero]; simp

/-! ### 3. Nonlinearity Operator `N`, Parity Retraction, and Smoothness / Linearization -/

/-- The shallow-water nonlinearity $N(\gamma, \kappa, u, \eta) : \bar{\mathbf{X}}_L \to
\bar{\mathbf{Y}}_L$ separating all quadratic and cubic terms from the linearization $P$. -/
def nonlinN (μ σ : ℝ) (L : Fin 2 → ℝ) (γ _κ : ℝ) (x : XBarSpace L) : YBarSpace L :=
  let u := x.1; let η := x.2.1; let onePlusη := realConst L 3 1 + η
  let uGradU : YBarMome L :=
    (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1) +
      realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.2
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.1),
     realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2) +
      realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.2
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.2))
  let advect : YBarMome L :=
    (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη uGradU.1,
     realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        onePlusη uGradU.2)
  let waveAdv : YBarMome L :=
    (γ • realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1),
     γ • realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2))
  let visc : YBarMome L :=
    μ • divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) η (stressTensor L u i j))
  let surfPot := realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
    σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η
  let cap : YBarMome L :=
    (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 surfPot),
     realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
        η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 surfPot))
  let η2 := realInclusion (by norm_num : (2 : ℝ) ≤ 3) η
  let cont : YBarCont L := divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2)
    (realMul (by norm_num : (2 : ℝ) / 2 < 2) η2 u.1,
     realMul (by norm_num : (2 : ℝ) / 2 < 2) η2 u.2)
  (advect - waveAdv - visc + cap, cont)

/-- Definitional expansion of `nonlinN`. -/
theorem nonlinN_def (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XBarSpace L) :
    nonlinN μ σ L γ κ x =
      let u := x.1; let η := x.2.1; let onePlusη := realConst L 3 1 + η
      let uGradU : YBarMome L :=
        (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.1
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1) +
          realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.2
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.1),
         realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.1
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2) +
          realMulL2 (by norm_num : (2 : ℝ) / 2 < 2) u.2
            (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.2))
      let advect : YBarMome L :=
        (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη uGradU.1,
         realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            onePlusη uGradU.2)
      let waveAdv : YBarMome L :=
        (γ • realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1),
         γ • realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2))
      let visc : YBarMome L :=
        μ • divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) η (stressTensor L u i j))
      let surfPot := realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
        σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η
      let cap : YBarMome L :=
        (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 surfPot),
         realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
            η (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 surfPot))
      let η2 := realInclusion (by norm_num : (2 : ℝ) ≤ 3) η
      let cont : YBarCont L := divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (realMul (by norm_num : (2 : ℝ) / 2 < 2) η2 u.1,
         realMul (by norm_num : (2 : ℝ) / 2 < 2) η2 u.2)
      (advect - waveAdv - visc + cap, cont) := by rfl

/-- The nonlinearity $N(\gamma, \kappa, u, \eta)$ is independent of the tilt parameter $\kappa$. -/
theorem nonlinN_indep_kappa (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ₁ κ₂ : ℝ) (x : XBarSpace L) :
    nonlinN μ σ L γ κ₁ x = nonlinN μ σ L γ κ₂ x := by rfl

/-- `nonlinN` vanishes at $(u, \eta) = (0, 0)$ for all $(\gamma, \kappa) \in \mathbb{R}^2$. -/
@[simp]
theorem nonlinN_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    nonlinN μ σ L γ κ 0 = 0 := by
  have hst : (fun i j ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) (0 : RealPeriodicBoxSobolev L 3)
      (stressTensor L 0 i j)) = 0 := by ext i j; simp
  simp only [nonlinN_def, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero]
  exact Prod.ext (by rw [hst, map_zero]; simp) (Subtype.ext (by simp [divVec_coe]))

private lemma contDiff_clm1 {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {f : Q → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ A (f q)) := A.contDiff.comp hf

private lemma contDiff_clm2 {Q E F G : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : Q → E} {g : Q → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ B (f q) (g q)) :=
  B.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

private lemma hasFDerivAt_clm1_zero {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {f : Q → E} {q₀ : Q} (hf : HasFDerivAt f (0 : Q →L[ℝ] E) q₀) :
    HasFDerivAt (fun q ↦ A (f q)) (0 : Q →L[ℝ] F) q₀ :=
  (A.hasFDerivAt.comp q₀ hf).congr_fderiv (ContinuousLinearMap.comp_zero _)

private lemma hasFDerivAt_clm2_zero_of_zero {Q E F G : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : Q → E} {g : Q → F} {q₀ : Q} {df : Q →L[ℝ] E} {dg : Q →L[ℝ] F}
    (hf : HasFDerivAt f df q₀) (hg : HasFDerivAt g dg q₀) (hf0 : f q₀ = 0) (hg0 : g q₀ = 0) :
    HasFDerivAt (fun q ↦ B (f q) (g q)) (0 : Q →L[ℝ] G) q₀ := by
  refine ((B.isBoundedBilinearMap.hasFDerivAt (f q₀, g q₀)).comp q₀ (hf.prodMk hg)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun dq ↦ by simp [IsBoundedBilinearMap.deriv, hf0, hg0]

private lemma hasFDerivAt_clm2_zero_right {Q E F G : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : Q → E} {g : Q → F} {q₀ : Q} {df : Q →L[ℝ] E}
    (hf : HasFDerivAt f df q₀) (hg : HasFDerivAt g (0 : Q →L[ℝ] F) q₀) (hg0 : g q₀ = 0) :
    HasFDerivAt (fun q ↦ B (f q) (g q)) (0 : Q →L[ℝ] G) q₀ := by
  refine ((B.isBoundedBilinearMap.hasFDerivAt (f q₀, g q₀)).comp q₀ (hf.prodMk hg)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun dq ↦ by simp [IsBoundedBilinearMap.deriv, hg0]

private lemma hasFDerivAt_prodMk_zero {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Q → E} {g : Q → F} {q₀ : Q}
    (hf : HasFDerivAt f (0 : Q →L[ℝ] E) q₀) (hg : HasFDerivAt g (0 : Q →L[ℝ] F) q₀) :
    HasFDerivAt (fun q ↦ (f q, g q)) (0 : Q →L[ℝ] E × F) q₀ :=
  (hf.prodMk hg).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Joint smoothness ($C^\infty$) of $(\gamma, \kappa, u, \eta) \mapsto N(\gamma, \kappa, u, \eta)$
on $(\mathbb{R} \times \mathbb{R}) \times \bar{\mathbf{X}}_L$. -/
theorem contDiff_nonlinN (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × XBarSpace L ↦ nonlinN μ σ L q.1.1 q.1.2 q.2) := by
  let Q := (ℝ × ℝ) × XBarSpace L
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hu1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.2.1.1) := contDiff_fst.comp hu
  have hu2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ q.2.1.2) := contDiff_snd.comp hu
  have hη : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ (q.2.2 : RealPeriodicBoxSobolev L 3)) :=
    contDiff_clm1 (Submodule.subtypeL (zeroMeanSubmodule L 3)) (contDiff_snd.comp contDiff_snd)
  have honePlusη : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ realConst L 3 1 + q.2.2.1) :=
    contDiff_const.add hη
  have hdu00 := contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0) hu1
  have hdu10 := contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1) hu1
  have hdu01 := contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0) hu2
  have hdu11 := contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1) hu2
  have hug1 := (contDiff_clm2 (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2)) hu1 hdu00).add
    (contDiff_clm2 (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2)) hu2 hdu10)
  have hug2 := (contDiff_clm2 (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2)) hu1 hdu01).add
    (contDiff_clm2 (realMulL2 (by norm_num : (2 : ℝ) / 2 < 2)) hu2 hdu11)
  have hadv :=
    (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3))
      honePlusη hug1).prodMk
    (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3))
      honePlusη hug2)
  have hwave :=
    (hγ.smul (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3))
      hη hdu00)).prodMk
    (hγ.smul (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3))
      hη hdu01))
  have hstEntry (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Q ↦ stressTensor L q.2.1 i j) :=
    contDiff_clm1
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ RealPeriodicBoxSobolev L 1) j).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ Fin 2 → RealPeriodicBoxSobolev L 1) i))
      (contDiff_clm1 (stressTensor L) hu)
  have hmat : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Q ↦ fun i j : Fin 2 ↦ realMulHsHt (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3) q.2.2.1 (stressTensor L q.2.1 i j)) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3))
      hη (hstEntry i j)
  have hvisc := (contDiff_clm1 (divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)) hmat).const_smul μ
  have hpot := (contDiff_clm1 (realInclusion (by norm_num : (1 : ℝ) ≤ 3)) hη).sub
    ((contDiff_clm1 (realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3)) hη).const_smul σ)
  have hcap :=
    (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)) hη
      (contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0) hpot)).prodMk
    (contDiff_clm2
      (realMulHsHt (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)) hη
      (contDiff_clm1 (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1) hpot))
  have hη2 := contDiff_clm1 (realInclusion (by norm_num : (2 : ℝ) ≤ 3)) hη
  have hcont := contDiff_clm1 (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2))
    ((contDiff_clm2 (realMul (by norm_num : (2 : ℝ) / 2 < 2)) hη2 hu1).prodMk
      (contDiff_clm2 (realMul (by norm_num : (2 : ℝ) / 2 < 2)) hη2 hu2))
  have hcomb := (((hadv.sub hwave).sub hvisc).add hcap).prodMk hcont
  exact (fun {f} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (h : f = fun q : Q ↦ nonlinN μ σ L q.1.1 q.1.2 q.2) ↦ h ▸ hf)
    hcomb (funext fun _ ↦ rfl)

/-- Spatial smoothness ($C^\infty$) of $x \mapsto N(\gamma, \kappa, x)$ on $\bar{\mathbf{X}}_L$. -/
theorem contDiff_nonlinN_x (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : XBarSpace L ↦ nonlinN μ σ L γ κ x) := by
  have heq : (fun x : XBarSpace L ↦ nonlinN μ σ L γ κ x) =
      (fun q : (ℝ × ℝ) × XBarSpace L ↦ nonlinN μ σ L q.1.1 q.1.2 q.2) ∘
        (fun x : XBarSpace L ↦ ((γ, κ), x)) := rfl
  rw [heq]; exact (contDiff_nonlinN μ σ L).comp (contDiff_const.prodMk contDiff_id)

/-- Joint Fréchet derivative of $(\gamma, \kappa, u, \eta) \mapsto N(\gamma, \kappa, u, \eta)$
at $((\gamma, \kappa), 0)$ vanishes identically. -/
theorem hasFDerivAt_nonlinN_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    HasFDerivAt (fun q : (ℝ × ℝ) × XBarSpace L ↦ nonlinN μ σ L q.1.1 q.1.2 q.2)
      (0 : ((ℝ × ℝ) × XBarSpace L) →L[ℝ] YBarSpace L) ((γ, κ), 0) := by
  let Q := (ℝ × ℝ) × XBarSpace L
  let q₀ : Q := ((γ, κ), 0)
  let B20 := realMulL2 (L := L) (by norm_num : (2 : ℝ) / 2 < 2)
  let B30 := realMulHsHt (L := L) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) + (2 : ℝ) / 2 < 3)
  let B31 := realMulHsHt (L := L) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) + (2 : ℝ) / 2 < 3)
  let B22 := realMul (L := L) (by norm_num : (2 : ℝ) / 2 < 2)
  let sndX : Q →L[ℝ] XBarSpace L := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XBarSpace L)
  let projU : Q →L[ℝ] XBarVelo L :=
    (ContinuousLinearMap.fst ℝ (XBarVelo L) (XBarSurf L)).comp sndX
  let projU1 : Q →L[ℝ] RealPeriodicBoxSobolev L 2 := (ContinuousLinearMap.fst ℝ _ _).comp projU
  let projU2 : Q →L[ℝ] RealPeriodicBoxSobolev L 2 := (ContinuousLinearMap.snd ℝ _ _).comp projU
  let projη : Q →L[ℝ] RealPeriodicBoxSobolev L 3 :=
    (Submodule.subtypeL (zeroMeanSubmodule L 3)).comp
      ((ContinuousLinearMap.snd ℝ (XBarVelo L) (XBarSurf L)).comp sndX)
  let projγ : Q →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XBarSpace L))
  have hqU : projU q₀ = 0 := rfl
  have hqU1 : projU1 q₀ = 0 := rfl
  have hqU2 : projU2 q₀ = 0 := rfl
  have hqη : projη q₀ = 0 := rfl
  have hu1 := projU1.hasFDerivAt (x := q₀)
  have hu2 := projU2.hasFDerivAt (x := q₀)
  have hη := projη.hasFDerivAt (x := q₀)
  have honePlusη : HasFDerivAt (fun q : Q ↦ realConst L 3 1 + q.2.2.1) projη q₀ :=
    ((hasFDerivAt_const (realConst L 3 1) q₀).add hη).congr_fderiv (zero_add projη)
  have hdu00 := ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0).comp projU1).hasFDerivAt
    (x := q₀)
  have hdu10 := ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1).comp projU1).hasFDerivAt
    (x := q₀)
  have hdu01 := ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0).comp projU2).hasFDerivAt
    (x := q₀)
  have hdu11 := ((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1).comp projU2).hasFDerivAt
    (x := q₀)
  have hug1 := ((hasFDerivAt_clm2_zero_of_zero B20 hu1 hdu00 hqU1
      (by simp [ContinuousLinearMap.comp_apply, hqU1])).add
    (hasFDerivAt_clm2_zero_of_zero B20 hu2 hdu10 hqU2
      (by simp [ContinuousLinearMap.comp_apply, hqU1]))).congr_fderiv (add_zero _)
  have hug2 := ((hasFDerivAt_clm2_zero_of_zero B20 hu1 hdu01 hqU1
      (by simp [ContinuousLinearMap.comp_apply, hqU2])).add
    (hasFDerivAt_clm2_zero_of_zero B20 hu2 hdu11 hqU2
      (by simp [ContinuousLinearMap.comp_apply, hqU2]))).congr_fderiv (add_zero _)
  have hadv := hasFDerivAt_prodMk_zero
    (hasFDerivAt_clm2_zero_right B30 honePlusη hug1 (by simp [B20, hqU1, hqU2]))
    (hasFDerivAt_clm2_zero_right B30 honePlusη hug2 (by simp [B20, hqU1, hqU2]))
  have hw1_inner := hasFDerivAt_clm2_zero_of_zero B30 hη hdu00 hqη
    (by simp [ContinuousLinearMap.comp_apply, hqU1])
  have hw2_inner := hasFDerivAt_clm2_zero_of_zero B30 hη hdu01 hqη
    (by simp [ContinuousLinearMap.comp_apply, hqU2])
  have hw1 : HasFDerivAt
      (fun q : Q ↦ q.1.1 • B30 q.2.2.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 q.2.1.1))
      (0 : Q →L[ℝ] RealPeriodicBoxSobolev L 0) q₀ :=
    ((projγ.hasFDerivAt (x := q₀)).smul hw1_inner).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [hqη])
  have hw2 : HasFDerivAt
      (fun q : Q ↦ q.1.1 • B30 q.2.2.1
        (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 q.2.1.2))
      (0 : Q →L[ℝ] RealPeriodicBoxSobolev L 0) q₀ :=
    ((projγ.hasFDerivAt (x := q₀)).smul hw2_inner).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [hqη])
  have hwave := hasFDerivAt_prodMk_zero hw1 hw2
  have hstEntry (i j : Fin 2) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ RealPeriodicBoxSobolev L 1) j).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ Fin 2 → RealPeriodicBoxSobolev L 1) i)).comp
      ((stressTensor L).comp projU)).hasFDerivAt (x := q₀)
  have hηSt (i j : Fin 2) := hasFDerivAt_clm2_zero_of_zero B31 hη (hstEntry i j) hqη
    (by simp [ContinuousLinearMap.comp_apply, hqU])
  have hdiv1 := ((hasFDerivAt_clm1_zero (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0)
      (hηSt 0 0)).add
    (hasFDerivAt_clm1_zero (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1)
      (hηSt 0 1))).congr_fderiv (add_zero _)
  have hdiv2 := ((hasFDerivAt_clm1_zero (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0)
      (hηSt 1 0)).add
    (hasFDerivAt_clm1_zero (realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1)
      (hηSt 1 1))).congr_fderiv (add_zero _)
  have hvisc : HasFDerivAt
      (fun q : Q ↦ μ • divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (fun i j ↦ B31 q.2.2.1 (stressTensor L q.2.1 i j)))
      (0 : Q →L[ℝ] YBarMome L) q₀ :=
    (((hasFDerivAt_prodMk_zero hdiv1 hdiv2).const_smul μ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp only [Pi.smul_apply, divMatrix_apply]; rfl))
      |>.congr_fderiv (smul_zero μ)
  let potCLM : Q →L[ℝ] RealPeriodicBoxSobolev L 1 :=
    (realInclusion (by norm_num : (1 : ℝ) ≤ 3)).comp projη -
      σ • ((realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3)).comp projη)
  have hpot0 : potCLM q₀ = 0 := by simp [potCLM, hqη]
  have hcap := hasFDerivAt_prodMk_zero
    (hasFDerivAt_clm2_zero_of_zero B30 hη
      (((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0).comp potCLM).hasFDerivAt (x := q₀))
      hqη (by simp [ContinuousLinearMap.comp_apply, hpot0]))
    (hasFDerivAt_clm2_zero_of_zero B30 hη
      (((realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1).comp potCLM).hasFDerivAt (x := q₀))
      hqη (by simp [ContinuousLinearMap.comp_apply, hpot0]))
  have hη2 := ((realInclusion (by norm_num : (2 : ℝ) ≤ 3)).comp projη).hasFDerivAt (x := q₀)
  have hmul1 := hasFDerivAt_clm2_zero_of_zero B22 hη2 hu1
    (by simp [ContinuousLinearMap.comp_apply, hqη]) hqU1
  have hmul2 := hasFDerivAt_clm2_zero_of_zero B22 hη2 hu2
    (by simp [ContinuousLinearMap.comp_apply, hqη]) hqU2
  have hcont := hasFDerivAt_clm1_zero (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2))
    (hasFDerivAt_prodMk_zero hmul1 hmul2)
  have hmome : HasFDerivAt
      (fun q : Q ↦ (nonlinN μ σ L q.1.1 q.1.2 q.2).1)
      (0 : Q →L[ℝ] YBarMome L) q₀ :=
    ((((hadv.sub hwave).sub hvisc).add hcap).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp)
  exact (hasFDerivAt_prodMk_zero hmome hcont).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Spatial Fréchet derivative $D_2 N(\gamma, \kappa, 0, 0) : \bar{\mathbf{X}}_L \toL[\mathbb{R}]
\bar{\mathbf{Y}}_L$ vanishes for all $(\gamma, \kappa) \in \mathbb{R}^2$. -/
theorem hasFDerivAt_nonlinN_x_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    HasFDerivAt (fun x : XBarSpace L ↦ nonlinN μ σ L γ κ x)
      (0 : XBarSpace L →L[ℝ] YBarSpace L) 0 := by
  have h := (hasFDerivAt_nonlinN_zero μ σ L γ κ).comp (0 : XBarSpace L)
    ((hasFDerivAt_const (γ, κ) (0 : XBarSpace L)).prodMk (hasFDerivAt_id (0 : XBarSpace L)))
  exact h.congr_fderiv (ContinuousLinearMap.zero_comp _)

/-- `fderiv` of $x \mapsto N(\gamma, \kappa, x)$ at $x = 0$ equals $0$. -/
@[simp]
theorem fderiv_nonlinN_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun x : XBarSpace L ↦ nonlinN μ σ L γ κ x) 0 = 0 :=
  (hasFDerivAt_nonlinN_x_zero μ σ L γ κ).fderiv

/-- Joint `fderiv` of $(\gamma, \kappa, x) \mapsto N(\gamma, \kappa, x)$ at $((\gamma, \kappa), 0)$
equals $0$. -/
@[simp]
theorem fderiv_nonlinN_joint_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × XBarSpace L ↦ nonlinN μ σ L q.1.1 q.1.2 q.2) ((γ, κ), 0) = 0 :=
  (hasFDerivAt_nonlinN_zero μ σ L γ κ).fderiv

/-- Parity preservation of `nonlinN`: for any $x \in \mathbf{X}_L$, the image
$N(\gamma, \kappa, x)$ belongs to $\mathbf{Y}_L \subset \bar{\mathbf{Y}}_L$. -/
theorem nonlinN_mem_YSpace (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    nonlinN μ σ L γ κ (toXBar L x) ∈ Set.range (toYBar L) := by
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have h30 : (0 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  have h31 : (1 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  have hst := stressTensor_parity L x.1
  have hx1 : (toXBar L x).1 = toXBarVelo L x.1 := by rw [toXBar_apply]
  have hx2 : (toXBar L x).2.1 = x.2.1 := by rw [toXBar_apply, toXBarSurf_apply]
  have hu0e : (toXBar L x).1.1 ∈ evenInCoord L 2 1 := by
    rw [hx1, toXBarVelo_apply]; exact x.1.1.2
  have hu1o : (toXBar L x).1.2 ∈ oddInCoord L 2 1 := by
    rw [hx1, toXBarVelo_apply]; exact x.1.2.2
  have hηe : (toXBar L x).2.1 ∈ evenInCoord L 3 1 := by
    rw [hx2]; exact xSurf_mem_evenInCoord x.2
  have honePlusη : realConst L 3 1 + (toXBar L x).2.1 ∈ evenInCoord L 3 1 :=
    Submodule.add_mem _ (realConst_mem_evenInCoord 1 1) hηe
  have hdu00 : realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 (toXBar L x).1.1 ∈
      evenInCoord L 0 1 :=
    realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) hu0e
  have hdu10 : realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 (toXBar L x).1.1 ∈
      oddInCoord L 0 1 :=
    realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 hu0e
  have hdu01 : realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 (toXBar L x).1.2 ∈
      oddInCoord L 0 1 :=
    realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 2) (by decide) hu1o
  have hdu11 : realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 (toXBar L x).1.2 ∈
      evenInCoord L 0 1 :=
    realPartialDeriv_mem_evenInCoord_of_odd (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 hu1o
  have hug1 := Submodule.add_mem _
    (realMulL2_mem_evenInCoord_of_even_even hs2 hu0e hdu00)
    (realMulL2_mem_evenInCoord_of_odd_odd hs2 hu1o hdu10)
  have hug2 := Submodule.add_mem _
    (realMulL2_mem_oddInCoord_of_even_odd hs2 hu0e hdu01)
    (realMulL2_mem_oddInCoord_of_odd_even hs2 hu1o hdu11)
  have hpot := Submodule.sub_mem _
    ((mem_evenInCoord_realInclusion (by norm_num : (1 : ℝ) ≤ 3) 1).2 hηe)
    (Submodule.smul_mem _ σ (realLaplacian_mem_evenInCoord (by norm_num : (1 : ℝ) + 2 ≤ 3) 1 hηe))
  have hvisc0 : ((divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (fun i j ↦ realMulHsHt zero_le_one h31 (toXBar L x).2.1
        (stressTensor L (toXBar L x).1 i j))).1) ∈ evenInCoord L 0 1 := by
    rw [divMatrix_apply, hx1]
    exact Submodule.add_mem _
      (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (by decide : (1 : Fin 2) ≠ 0)
        (realMulHsHt_mem_evenInCoord_of_even_even zero_le_one h31 hηe hst.1))
      (realPartialDeriv_mem_evenInCoord_of_odd (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
        (realMulHsHt_mem_oddInCoord_of_even_odd zero_le_one h31 hηe hst.2.2.1))
  have hvisc1 : ((divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)
      (fun i j ↦ realMulHsHt zero_le_one h31 (toXBar L x).2.1
        (stressTensor L (toXBar L x).1 i j))).2) ∈ oddInCoord L 0 1 := by
    rw [divMatrix_apply, hx1]
    exact Submodule.add_mem _
      (realPartialDeriv_mem_oddInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (by decide : (1 : Fin 2) ≠ 0)
        (realMulHsHt_mem_oddInCoord_of_even_odd zero_le_one h31 hηe hst.2.2.2))
      (realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (0 : ℝ) + 1 ≤ 1) 1
        (realMulHsHt_mem_evenInCoord_of_even_even zero_le_one h31 hηe hst.2.1))
  have hm0 : (nonlinN μ σ L γ κ (toXBar L x)).1.1 ∈ evenInCoord L 0 1 := by
    rw [nonlinN_def]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (realMulHsHt_mem_evenInCoord_of_even_even le_rfl h30 honePlusη hug1)
      (Submodule.smul_mem _ γ
        (realMulHsHt_mem_evenInCoord_of_even_even le_rfl h30 hηe hdu00)))
      (Submodule.smul_mem _ μ hvisc0))
      (realMulHsHt_mem_evenInCoord_of_even_even le_rfl h30 hηe
        (realPartialDeriv_mem_evenInCoord_of_ne (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (by decide : (1 : Fin 2) ≠ 0) hpot))
  have hm1 : (nonlinN μ σ L γ κ (toXBar L x)).1.2 ∈ oddInCoord L 0 1 := by
    rw [nonlinN_def]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (realMulHsHt_mem_oddInCoord_of_even_odd le_rfl h30 honePlusη hug2)
      (Submodule.smul_mem _ γ
        (realMulHsHt_mem_oddInCoord_of_even_odd le_rfl h30 hηe hdu01)))
      (Submodule.smul_mem _ μ hvisc1))
      (realMulHsHt_mem_oddInCoord_of_even_odd le_rfl h30 hηe
        (realPartialDeriv_mem_oddInCoord_of_even (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 hpot))
  have hη2 : realInclusion (by norm_num : (2 : ℝ) ≤ 3) (toXBar L x).2.1 ∈ evenInCoord L 2 1 :=
    (mem_evenInCoord_realInclusion (by norm_num : (2 : ℝ) ≤ 3) 1).2 hηe
  have hc : ((nonlinN μ σ L γ κ (toXBar L x)).2 : RealPeriodicBoxSobolev L 1) ∈
      yContSubmodule L := by
    rw [mem_yContSubmodule_iff]
    refine ⟨(nonlinN μ σ L γ κ (toXBar L x)).2.2, ?_⟩
    rw [nonlinN_def]
    exact divVec_mem_evenInCoord L (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (realMul_mem_evenInCoord_of_even_even hs2 hη2 hu0e)
      (realMul_mem_oddInCoord_of_even_odd hs2 hη2 hu1o)
  refine ⟨((⟨_, hm0⟩, ⟨_, hm1⟩), ⟨_, hc⟩), ?_⟩
  rw [toYBar_apply, toYBarMome_apply]
  exact Prod.ext (Prod.ext rfl rfl) (Subtype.ext (toYBarCont_apply L _))

private def evenCoordProj (L : Fin 2 → ℝ) (s : ℝ) :
    RealPeriodicBoxSobolev L s →L[ℝ] evenInCoord L s 1 :=
  ContinuousLinearMap.codRestrict
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
      (reflectCoord 1).toLinearIsometry.toContinuousLinearMap))
    (evenInCoord L s 1) fun f ↦ by
      change (1 / 2 : ℝ) • (f + reflectCoord 1 f) ∈ evenInCoord L s 1
      rw [mem_evenInCoord_iff, map_smul, map_add, reflectCoord_reflectCoord, add_comm]

private def oddCoordProj (L : Fin 2 → ℝ) (s : ℝ) :
    RealPeriodicBoxSobolev L s →L[ℝ] oddInCoord L s 1 :=
  ContinuousLinearMap.codRestrict
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ -
      (reflectCoord 1).toLinearIsometry.toContinuousLinearMap))
    (oddInCoord L s 1) fun f ↦ by
      change (1 / 2 : ℝ) • (f - reflectCoord 1 f) ∈ oddInCoord L s 1
      rw [mem_oddInCoord_iff, map_smul, map_sub, reflectCoord_reflectCoord, ← smul_neg, neg_sub]

private def yContProj (L : Fin 2 → ℝ) : YBarCont L →L[ℝ] YCont L :=
  ContinuousLinearMap.codRestrict
    (((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
      (reflectCoord 1).toLinearIsometry.toContinuousLinearMap)).comp
      (Submodule.subtypeL (zeroMeanSubmodule L 1)))
    (yContSubmodule L) fun g ↦ mem_yContSubmodule_iff.2
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ g.2
        ((mem_zeroMeanSubmodule_reflectCoord 1).2 g.2)),
       by
        change (1 / 2 : ℝ) • (g.1 + reflectCoord 1 g.1) ∈ evenInCoord L 1 1
        rw [mem_evenInCoord_iff, map_smul, map_add, reflectCoord_reflectCoord, add_comm]⟩

/-- Continuous linear parity projection $\bar{\mathbf{Y}}_L \toL[\mathbb{R}] \mathbf{Y}_L$
retracting the container codomain onto the second-variable parity-restricted codomain. -/
def retractY (L : Fin 2 → ℝ) : YBarSpace L →L[ℝ] YSpace L :=
  let fstM : YBarSpace L →L[ℝ] YBarMome L := ContinuousLinearMap.fst ℝ (YBarMome L) (YBarCont L)
  let sndC : YBarSpace L →L[ℝ] YBarCont L := ContinuousLinearMap.snd ℝ (YBarMome L) (YBarCont L)
  let m0 : YBarSpace L →L[ℝ] evenInCoord L 0 1 :=
    (evenCoordProj L 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp fstM)
  let m1 : YBarSpace L →L[ℝ] oddInCoord L 0 1 :=
    (oddCoordProj L 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp fstM)
  (m0.prod m1).prod ((yContProj L).comp sndC)

/-- `retractY L` is a left inverse to `toYBar L`. -/
@[simp]
theorem retractY_toYBar (L : Fin 2 → ℝ) (y : YSpace L) :
    retractY L (toYBar L y) = y := by
  have he0 : reflectCoord 1 y.1.1.1 = y.1.1.1 := mem_evenInCoord_iff.1 y.1.1.2
  have ho1 : reflectCoord 1 y.1.2.1 = -y.1.2.1 := mem_oddInCoord_iff.1 y.1.2.2
  have hec : reflectCoord 1 y.2.1 = y.2.1 :=
    mem_evenInCoord_iff.1 (yCont_mem_evenInCoord y.2)
  rw [toYBar_apply, toYBarMome_apply]
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
  · change (1 / 2 : ℝ) • (y.1.1.1 + reflectCoord 1 y.1.1.1) = y.1.1.1
    rw [he0, ← two_smul ℝ y.1.1.1, smul_smul]; norm_num
  · change (1 / 2 : ℝ) • (y.1.2.1 - reflectCoord 1 y.1.2.1) = y.1.2.1
    rw [ho1, sub_neg_eq_add, ← two_smul ℝ y.1.2.1, smul_smul]; norm_num
  · change (1 / 2 : ℝ) • ((toYBarCont L y.2 : RealPeriodicBoxSobolev L 1) +
      reflectCoord 1 (toYBarCont L y.2 : RealPeriodicBoxSobolev L 1)) = y.2.1
    rw [toYBarCont_apply, hec, ← two_smul ℝ y.2.1, smul_smul]; norm_num

/-- `toYBar L (retractY L y) = y` whenever `y` lies in `Set.range (toYBar L)`. -/
theorem toYBar_retractY_of_mem_range (L : Fin 2 → ℝ) {y : YBarSpace L}
    (hy : y ∈ Set.range (toYBar L)) :
    toYBar L (retractY L y) = y := by
  rcases hy with ⟨z, rfl⟩; rw [retractY_toYBar]

/-- Parity-restricted nonlinearity $N(\gamma, \kappa, \cdot) : \mathbf{X}_L \to \mathbf{Y}_L$. -/
def nonlinNParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) : YSpace L :=
  retractY L (nonlinN μ σ L γ κ (toXBar L x))

/-- Definitional expansion of `nonlinNParity`. -/
theorem nonlinNParity_def (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    nonlinNParity μ σ L γ κ x = retractY L (nonlinN μ σ L γ κ (toXBar L x)) := by rfl

/-- Intertwining identity `toYBar ∘ nonlinNParity = nonlinN ∘ toXBar`. -/
@[simp, grind =]
theorem toYBar_nonlinNParity (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    toYBar L (nonlinNParity μ σ L γ κ x) = nonlinN μ σ L γ κ (toXBar L x) :=
  toYBar_retractY_of_mem_range L (nonlinN_mem_YSpace μ σ L γ κ x)

/-- `nonlinNParity` vanishes at $x = 0$ for all $(\gamma, \kappa) \in \mathbb{R}^2$. -/
@[simp]
theorem nonlinNParity_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    nonlinNParity μ σ L γ κ 0 = 0 := by
  rw [nonlinNParity_def, map_zero, nonlinN_zero, map_zero]

/-- Smoothness ($C^\infty$) of $(\gamma, \kappa, x) \mapsto N(\gamma, \kappa, x)$ on
$(\mathbb{R} \times \mathbb{R}) \times \mathbf{X}_L$. -/
theorem contDiff_nonlinNParity (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × XSpace L ↦ nonlinNParity μ σ L q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × XSpace L ↦ nonlinNParity μ σ L q.1.1 q.1.2 q.2) =
      ⇑(retractY L) ∘ (fun p : (ℝ × ℝ) × XBarSpace L ↦ nonlinN μ σ L p.1.1 p.1.2 p.2) ∘
        (fun q : (ℝ × ℝ) × XSpace L ↦ (q.1, inclX L q.2)) :=
    funext fun q ↦ by simp [nonlinNParity_def, inclX_apply]
  rw [heq]
  exact (retractY L).contDiff.comp
    ((contDiff_nonlinN μ σ L).comp (contDiff_fst.prodMk ((inclX L).contDiff.comp contDiff_snd)))

/-- Joint Fréchet derivative of `nonlinNParity` at $((\gamma, \kappa), 0)$ vanishes. -/
theorem hasFDerivAt_nonlinNParity_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    HasFDerivAt (fun q : (ℝ × ℝ) × XSpace L ↦ nonlinNParity μ σ L q.1.1 q.1.2 q.2)
      (0 : ((ℝ × ℝ) × XSpace L) →L[ℝ] YSpace L) ((γ, κ), 0) := by
  let g : (ℝ × ℝ) × XSpace L →L[ℝ] (ℝ × ℝ) × XBarSpace L :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (XSpace L)).prod
      ((inclX L).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (XSpace L)))
  have hg0 : g ((γ, κ), 0) = ((γ, κ), 0) := by simp [g]
  have hg : HasFDerivAt
      (fun q : (ℝ × ℝ) × XSpace L ↦ nonlinN μ σ L q.1.1 q.1.2 (toXBar L q.2))
      (0 : ((ℝ × ℝ) × XSpace L) →L[ℝ] YBarSpace L) ((γ, κ), 0) := by
    have h1 := (hg0 ▸ hasFDerivAt_nonlinN_zero μ σ L γ κ).comp ((γ, κ), (0 : XSpace L))
      g.hasFDerivAt
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [g, inclX_apply]) |>.congr_fderiv
        (ContinuousLinearMap.zero_comp _)
  exact ((retractY L).hasFDerivAt.comp ((γ, κ), (0 : XSpace L)) hg).congr_fderiv
    (ContinuousLinearMap.comp_zero _)

/-- Spatial Fréchet derivative of `nonlinNParity` at $x = 0$ vanishes. -/
theorem hasFDerivAt_nonlinNParity_x_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    HasFDerivAt (fun x : XSpace L ↦ nonlinNParity μ σ L γ κ x)
      (0 : XSpace L →L[ℝ] YSpace L) 0 := by
  have h := (hasFDerivAt_nonlinNParity_zero μ σ L γ κ).comp (0 : XSpace L)
    ((hasFDerivAt_const (γ, κ) (0 : XSpace L)).prodMk (hasFDerivAt_id (0 : XSpace L)))
  exact h.congr_fderiv (ContinuousLinearMap.zero_comp _)

/-- Spatial `fderiv` of `nonlinNParity` at $x = 0$ equals $0$. -/
@[simp]
theorem fderiv_nonlinNParity_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun x : XSpace L ↦ nonlinNParity μ σ L γ κ x) 0 = 0 :=
  (hasFDerivAt_nonlinNParity_x_zero μ σ L γ κ).fderiv

/-- Joint `fderiv` of `nonlinNParity` at $((\gamma, \kappa), 0)$ equals $0$. -/
@[simp]
theorem fderiv_nonlinNParity_joint_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × XSpace L ↦ nonlinNParity μ σ L q.1.1 q.1.2 q.2) ((γ, κ), 0) = 0 :=
  (hasFDerivAt_nonlinNParity_zero μ σ L γ κ).fderiv

/-- Parity-restricted nonlinearity indexed by `lam : EuclideanSpace ℝ (Fin 2)`. -/
def nonlinNParityEucl (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) : YSpace L :=
  nonlinNParity μ σ L (lam 0) (lam 1) x

/-- Definitional expansion of `nonlinNParityEucl`. -/
theorem nonlinNParityEucl_def (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) :
    nonlinNParityEucl μ σ L lam x = nonlinNParity μ σ L (lam 0) (lam 1) x := by rfl

/-- Evaluation formula for `nonlinNParityEucl`. -/
@[simp, grind =]
theorem nonlinNParityEucl_apply (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2))
    (x : XSpace L) :
    nonlinNParityEucl μ σ L lam x = nonlinNParity μ σ L (lam 0) (lam 1) x := by rfl

/-- `nonlinNParityEucl` vanishes at $x = 0$. -/
theorem nonlinNParityEucl_zero (μ σ : ℝ) (L : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    nonlinNParityEucl μ σ L lam 0 = 0 :=
  nonlinNParity_zero μ σ L (lam 0) (lam 1)

/-- Smoothness ($C^\infty$) of `(lam, x) ↦ nonlinNParityEucl μ σ L lam x` on
`EuclideanSpace ℝ (Fin 2) × XSpace L`. -/
theorem contDiff_nonlinNParityEucl (μ σ : ℝ) (L : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ nonlinNParityEucl μ σ L q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ nonlinNParityEucl μ σ L q.1 q.2) =
      (fun p : (ℝ × ℝ) × XSpace L ↦ nonlinNParity μ σ L p.1.1 p.1.2 p.2) ∘
        (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ (paramToPair q.1, q.2)) :=
    funext fun q ↦ by simp [nonlinNParityEucl_apply, paramToPair_apply]
  rw [heq]
  exact (contDiff_nonlinNParity μ σ L).comp
    ((paramToPair.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- Joint Fréchet derivative of `nonlinNParityEucl` at `(lam, 0)` vanishes. -/
theorem hasFDerivAt_nonlinNParityEucl_zero (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ nonlinNParityEucl μ σ L q.1 q.2)
      (0 : (EuclideanSpace ℝ (Fin 2) × XSpace L) →L[ℝ] YSpace L) (lam, 0) := by
  let g : EuclideanSpace ℝ (Fin 2) × XSpace L →L[ℝ] (ℝ × ℝ) × XSpace L :=
    (paramToPair.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L))).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (XSpace L))
  have hg0 : g (lam, 0) = ((lam 0, lam 1), 0) := by simp [g]
  have hg := (hg0 ▸ hasFDerivAt_nonlinNParity_zero μ σ L (lam 0) (lam 1)).comp (lam, 0)
    g.hasFDerivAt
  exact hg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp [g, nonlinNParityEucl_apply]) |>.congr_fderiv
      (ContinuousLinearMap.zero_comp _)

/-- Joint `fderiv` of `nonlinNParityEucl` at `(lam, 0)` equals `0`. -/
theorem fderiv_nonlinNParityEucl_zero (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) × XSpace L ↦ nonlinNParityEucl μ σ L q.1 q.2)
      (lam, 0) = 0 :=
  (hasFDerivAt_nonlinNParityEucl_zero μ σ L lam).fderiv

/-- Spatial `fderiv` of `x ↦ nonlinNParityEucl μ σ L lam x` at `0` equals `0`. -/
theorem fderiv_nonlinNParityEucl_x_zero (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : XSpace L ↦ nonlinNParityEucl μ σ L lam x) 0 = 0 :=
  fderiv_nonlinNParity_zero μ σ L (lam 0) (lam 1)

private lemma realInclusion_realConst (L : Fin 2 → ℝ) {t s : ℝ} (h : t ≤ s) (c : ℝ) :
    realInclusion h (realConst L s c) = realConst L t c := by
  apply RealPeriodicBoxSobolev.coeff_injective; ext k; simp

/-- Equivalence between the direct traveling shallow-water PDE system and the operator equation
$(P + N)(\gamma, \kappa, u, \eta) = 0$ on $\bar{\mathbf{X}}_L$. -/
theorem solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero (μ σ : ℝ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (x : XBarSpace L) :
    SolvesTravelingShallowWater μ σ L γ κ x.1 x.2 ↔
      linP μ σ L γ κ x + nonlinN μ σ L γ κ x = 0 := by
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have h30 : (0 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  have h31 : (1 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  let u := x.1; let η := x.2.1
  let d0u1 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.1
  let d1u1 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.1
  let d0u2 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0 u.2
  let d1u2 := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 2) 1 u.2
  let ug1 := realMulL2 hs2 u.1 d0u1 + realMulL2 hs2 u.2 d1u1
  let ug2 := realMulL2 hs2 u.1 d0u2 + realMulL2 hs2 u.2 d1u2
  let pot := realInclusion (by norm_num : (1 : ℝ) ≤ 3) η -
    σ • realLaplacian L (by norm_num : (1 : ℝ) + 2 ≤ 3) η
  let d0pot := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0 pot
  let d1pot := realPartialDeriv L (by norm_num : (0 : ℝ) + 1 ≤ 1) 1 pot
  have hw1 : realMulL2 hs2 (u.1 - realConst L 2 γ) d0u1 + realMulL2 hs2 u.2 d1u1 =
      ug1 - γ • d0u1 := by
    simp only [ug1, map_sub, sub_apply, realMulL2_realConst_left]; abel
  have hw2 : realMulL2 hs2 (u.1 - realConst L 2 γ) d0u2 + realMulL2 hs2 u.2 d1u2 =
      ug2 - γ • d0u2 := by
    simp only [ug2, map_sub, sub_apply, realMulL2_realConst_left]; abel
  have hadv1 : realMulHsHt le_rfl h30 (realConst L 3 1 + η) (ug1 - γ • d0u1) =
      (-γ) • d0u1 + realMulHsHt le_rfl h30 (realConst L 3 1 + η) ug1 -
        γ • realMulHsHt le_rfl h30 η d0u1 := by
    rw [map_sub, map_smul, map_add (realMulHsHt le_rfl h30) (realConst L 3 1) η,
      add_apply, add_apply, realMulHsHt_realConst_left, realMulHsHt_realConst_left,
      one_smul, one_smul, smul_add, neg_smul]; abel
  have hadv2 : realMulHsHt le_rfl h30 (realConst L 3 1 + η) (ug2 - γ • d0u2) =
      (-γ) • d0u2 + realMulHsHt le_rfl h30 (realConst L 3 1 + η) ug2 -
        γ • realMulHsHt le_rfl h30 η d0u2 := by
    rw [map_sub, map_smul, map_add (realMulHsHt le_rfl h30) (realConst L 3 1) η,
      add_apply, add_apply, realMulHsHt_realConst_left, realMulHsHt_realConst_left,
      one_smul, one_smul, smul_add, neg_smul]; abel
  have hstMat : (fun i j ↦ realMulHsHt zero_le_one h31 (realConst L 3 1 + η)
        (stressTensor L u i j)) =
      stressTensor L u + fun i j ↦ realMulHsHt zero_le_one h31 η (stressTensor L u i j) := by
    ext i j; simp [realMulHsHt_realConst_left]
  have hcap1 : realMulHsHt le_rfl h30 (realConst L 3 1 + η) d0pot =
      d0pot + realMulHsHt le_rfl h30 η d0pot := by
    rw [map_add, add_apply, realMulHsHt_realConst_left, one_smul]
  have hcap2 : realMulHsHt le_rfl h30 (realConst L 3 1 + η) d1pot =
      d1pot + realMulHsHt le_rfl h30 η d1pot := by
    rw [map_add, add_apply, realMulHsHt_realConst_left, one_smul]
  have hcontPair :
      (realMul hs2 (realInclusion (by norm_num : (2 : ℝ) ≤ 3) (realConst L 3 1 + η)) u.1,
       realMul hs2 (realInclusion (by norm_num : (2 : ℝ) ≤ 3) (realConst L 3 1 + η)) u.2) =
      u + (realMul hs2 (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η) u.1,
           realMul hs2 (realInclusion (by norm_num : (2 : ℝ) ≤ 3) η) u.2) := by
    rw [map_add, realInclusion_realConst]; apply Prod.ext <;> simp [realMul_realConst_left]
  rw [SolvesTravelingShallowWater_def]; dsimp only
  rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, sub_zero, AddMemClass.coe_add, SetLike.val_smul,
    ZeroMemClass.coe_zero, linP_apply, nonlinN_def]
  rw [hw1, hw2, hadv1, hadv2, hstMat, map_add (divMatrix L (by norm_num : (0 : ℝ) + 1 ≤ 1)),
    hcap1, hcap2, hcontPair, map_add (divVec L (by norm_num : (1 : ℝ) + 1 ≤ 2))]
  simp only [Prod.fst_add, Prod.snd_add, smul_add, AddMemClass.coe_add, neg_smul]
  refine and_congr (and_congr ?_ ?_) ?_
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [← h]; rw [← h]] <;> abel
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [← h]; rw [← h]] <;> abel
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> [rw [← h]; rw [← h]] <;> abel

/-- Parity-restricted equivalence between the direct traveling shallow-water PDE system and
$(P + N)(\gamma, \kappa, x) = 0$ on $\mathbf{X}_L$. -/
theorem solvesTravelingShallowWater_toXBar_iff (μ σ : ℝ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (x : XSpace L) :
    SolvesTravelingShallowWater μ σ L γ κ (toXBarVelo L x.1) (toXBarSurf L x.2) ↔
      linPParity μ σ L γ κ x + nonlinNParity μ σ L γ κ x = 0 := by
  have hx1 : toXBarVelo L x.1 = (toXBar L x).1 := by rw [toXBar_apply]
  have hx2 : toXBarSurf L x.2 = (toXBar L x).2 := by rw [toXBar_apply]
  rw [hx1, hx2, solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero]
  exact ⟨fun h ↦ toYBar_injective L <| by
      rw [map_add, toYBar_linPParity, toYBar_nonlinNParity, map_zero]; exact h,
    fun h ↦ by rw [← toYBar_linPParity, ← toYBar_nonlinNParity, ← map_add, h, map_zero]⟩

/-- Euclidean-parameter form of the parity-restricted PDE-operator equivalence. -/
theorem solvesTravelingShallowWater_toXBar_eucl_iff (μ σ : ℝ) (L : Fin 2 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) (x : XSpace L) :
    SolvesTravelingShallowWater μ σ L (lam 0) (lam 1) (toXBarVelo L x.1) (toXBarSurf L x.2) ↔
      linPParityEucl μ σ L lam x + nonlinNParityEucl μ σ L lam x = 0 := by
  rw [linPParityEucl_apply, nonlinNParityEucl_apply]
  exact solvesTravelingShallowWater_toXBar_iff μ σ L (lam 0) (lam 1) x

/-! ### 4. First-Coordinate Reflection Symmetries -/

private lemma reflectCoord_comm {L : Fin 2 → ℝ} {s : ℝ} (i j : Fin 2)
    (u : RealPeriodicBoxSobolev L s) :
    reflectCoord i (reflectCoord j u) = reflectCoord j (reflectCoord i u) := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply RealPeriodicBoxSobolev.coeff_injective
    ext k; simp only [reflectCoord_coeff]
    have h1 : Function.update k j (-k j) i = k i := by simp [hij]
    have h2 : Function.update k i (-k i) j = k j := by simp [Ne.symm hij]
    rw [h1, h2, Function.update_comm hij]

private lemma reflectCoord_zero_mem_evenInCoord_one {L : Fin 2 → ℝ} {s : ℝ}
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ evenInCoord L s 1) :
    reflectCoord 0 u ∈ evenInCoord L s 1 := by
  rw [mem_evenInCoord_iff, reflectCoord_comm 1 0, mem_evenInCoord_iff.1 hu]

private lemma reflectCoord_zero_mem_oddInCoord_one {L : Fin 2 → ℝ} {s : ℝ}
    {u : RealPeriodicBoxSobolev L s} (hu : u ∈ oddInCoord L s 1) :
    reflectCoord 0 u ∈ oddInCoord L s 1 := by
  rw [mem_oddInCoord_iff, reflectCoord_comm 1 0, mem_oddInCoord_iff.1 hu, map_neg]

private lemma reflectCoord_realConst {L : Fin 2 → ℝ} {s : ℝ} (j : Fin 2) (c : ℝ) :
    reflectCoord j (realConst L s c) = realConst L s c := by
  apply RealPeriodicBoxSobolev.coeff_injective
  ext k; simp only [reflectCoord_coeff, realConst_coeff]
  by_cases hk : k = 0
  · subst hk; simp
  · have hup : Function.update k j (-k j) ≠ 0 := fun h ↦ hk <| by
      ext i; have hi := congrFun h i
      by_cases hij : i = j
      · subst hij; simpa using hi
      · simpa [hij] using hi
    simp [hk, hup]

/-- Isometric first-coordinate reflection on $\bar{\mathbf{X}}_L$:
$(u_1, u_2, \eta) \mapsto (-u_1 \circ R, u_2 \circ R, \eta \circ R)$ where
$R(x_1, x_2) = (-x_1, x_2)$. -/
def reflectXBar (L : Fin 2 → ℝ) : XBarSpace L ≃ₗᵢ[ℝ] XBarSpace L where
  toFun x := ((-reflectCoord 0 x.1.1, reflectCoord 0 x.1.2),
    ⟨reflectCoord 0 x.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 x.2.2⟩)
  invFun x := ((-reflectCoord 0 x.1.1, reflectCoord 0 x.1.2),
    ⟨reflectCoord 0 x.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 x.2.2⟩)
  map_add' _ _ := Prod.ext
    (Prod.ext (by simp only [Prod.fst_add, map_add, neg_add_rev]; abel) (by simp))
    (Subtype.ext (by simp))
  map_smul' _ _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  left_inv _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  right_inv _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  norm_map' x := by
    change max (max ‖-reflectCoord 0 x.1.1‖ ‖reflectCoord 0 x.1.2‖) ‖reflectCoord 0 x.2.1‖ =
      max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2.1‖
    simp [(reflectCoord 0).norm_map]

/-- Evaluation formula for `reflectXBar`. -/
@[simp, grind =]
theorem reflectXBar_apply (L : Fin 2 → ℝ) (x : XBarSpace L) :
    reflectXBar L x = ((-reflectCoord 0 x.1.1, reflectCoord 0 x.1.2),
      ⟨reflectCoord 0 x.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 x.2.2⟩) := by rfl

/-- `reflectXBar L` is an involution. -/
theorem reflectXBar_reflectXBar (L : Fin 2 → ℝ) (x : XBarSpace L) :
    reflectXBar L (reflectXBar L x) = x := (reflectXBar L).left_inv x

/-- `(reflectXBar L).symm = reflectXBar L`. -/
@[simp]
theorem reflectXBar_symm (L : Fin 2 → ℝ) : (reflectXBar L).symm = reflectXBar L := by rfl

/-- `reflectXBar L` preserves vanishing of the free-surface component. -/
theorem reflectXBar_snd_eq_zero_iff (L : Fin 2 → ℝ) (x : XBarSpace L) :
    (reflectXBar L x).2 = 0 ↔ x.2 = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, reflectXBar_apply]
  exact (reflectCoord (L := L) (s := 3) 0).map_eq_zero_iff

private def reflectXFun (L : Fin 2 → ℝ) (x : XSpace L) : XSpace L :=
  ((⟨-reflectCoord 0 x.1.1.1,
      Submodule.neg_mem _ (reflectCoord_zero_mem_evenInCoord_one x.1.1.2)⟩,
    ⟨reflectCoord 0 x.1.2.1, reflectCoord_zero_mem_oddInCoord_one x.1.2.2⟩),
   ⟨reflectCoord 0 x.2.1, mem_xSurfSubmodule_iff.2
    ⟨(mem_zeroMeanSubmodule_reflectCoord 0).2 (xSurf_mem_zeroMeanSubmodule x.2),
     reflectCoord_zero_mem_evenInCoord_one (xSurf_mem_evenInCoord x.2)⟩⟩)

private lemma toXBar_reflectXFun (L : Fin 2 → ℝ) (x : XSpace L) :
    toXBar L (reflectXFun L x) = reflectXBar L (toXBar L x) := by
  rw [toXBar_apply, toXBar_apply, reflectXBar_apply, toXBarVelo_apply, toXBarVelo_apply]
  exact Prod.ext (Prod.ext rfl rfl) (Subtype.ext (by simp [toXBarSurf_apply, reflectXFun]))

/-- Isometric first-coordinate reflection on the parity-restricted domain $\mathbf{X}_L$. -/
def reflectX (L : Fin 2 → ℝ) : XSpace L ≃ₗᵢ[ℝ] XSpace L where
  toFun := reflectXFun L
  invFun := reflectXFun L
  map_add' x y := toXBar_injective L <| by
    rw [map_add, toXBar_reflectXFun, toXBar_reflectXFun, toXBar_reflectXFun, map_add, map_add]
  map_smul' r x := toXBar_injective L <| by
    rw [RingHom.id_apply, map_smul, toXBar_reflectXFun, toXBar_reflectXFun, map_smul, map_smul]
  left_inv x := toXBar_injective L <| by
    rw [toXBar_reflectXFun, toXBar_reflectXFun, reflectXBar_reflectXBar]
  right_inv x := toXBar_injective L <| by
    rw [toXBar_reflectXFun, toXBar_reflectXFun, reflectXBar_reflectXBar]
  norm_map' x := by
    change ‖reflectXFun L x‖ = ‖x‖
    rw [← norm_toXBar L, toXBar_reflectXFun, (reflectXBar L).norm_map, norm_toXBar]

/-- Intertwining identity `toXBar ∘ reflectX = reflectXBar ∘ toXBar`. -/
@[simp, grind =]
theorem toXBar_reflectX (L : Fin 2 → ℝ) (x : XSpace L) :
    toXBar L (reflectX L x) = reflectXBar L (toXBar L x) := toXBar_reflectXFun L x

/-- `reflectX L` is an involution. -/
@[simp]
theorem reflectX_reflectX (L : Fin 2 → ℝ) (x : XSpace L) :
    reflectX L (reflectX L x) = x := (reflectX L).left_inv x

/-- `(reflectX L).symm = reflectX L`. -/
@[simp]
theorem reflectX_symm (L : Fin 2 → ℝ) : (reflectX L).symm = reflectX L := by rfl

/-- `reflectX L` preserves vanishing of the free-surface component. -/
@[simp]
theorem reflectX_snd_eq_zero_iff (L : Fin 2 → ℝ) (x : XSpace L) :
    (reflectX L x).2 = 0 ↔ x.2 = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff]; exact (reflectCoord (L := L) (s := 3) 0).map_eq_zero_iff

/-- Isometric first-coordinate reflection on $\bar{\mathbf{Y}}_L$:
$(f_1, f_2, g) \mapsto (-f_1 \circ R, f_2 \circ R, g \circ R)$. -/
def reflectYBar (L : Fin 2 → ℝ) : YBarSpace L ≃ₗᵢ[ℝ] YBarSpace L where
  toFun y := ((-reflectCoord 0 y.1.1, reflectCoord 0 y.1.2),
    ⟨reflectCoord 0 y.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 y.2.2⟩)
  invFun y := ((-reflectCoord 0 y.1.1, reflectCoord 0 y.1.2),
    ⟨reflectCoord 0 y.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 y.2.2⟩)
  map_add' _ _ := Prod.ext
    (Prod.ext (by simp only [Prod.fst_add, map_add, neg_add_rev]; abel) (by simp))
    (Subtype.ext (by simp))
  map_smul' _ _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  left_inv _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  right_inv _ := Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp))
  norm_map' y := by
    change max (max ‖-reflectCoord 0 y.1.1‖ ‖reflectCoord 0 y.1.2‖) ‖reflectCoord 0 y.2.1‖ =
      max (max ‖y.1.1‖ ‖y.1.2‖) ‖y.2.1‖
    simp [(reflectCoord 0).norm_map]

/-- Evaluation formula for `reflectYBar`. -/
@[simp, grind =]
theorem reflectYBar_apply (L : Fin 2 → ℝ) (y : YBarSpace L) :
    reflectYBar L y = ((-reflectCoord 0 y.1.1, reflectCoord 0 y.1.2),
      ⟨reflectCoord 0 y.2.1, (mem_zeroMeanSubmodule_reflectCoord 0).2 y.2.2⟩) := by rfl

/-- `reflectYBar L` is an involution. -/
theorem reflectYBar_reflectYBar (L : Fin 2 → ℝ) (y : YBarSpace L) :
    reflectYBar L (reflectYBar L y) = y := (reflectYBar L).left_inv y

/-- `(reflectYBar L).symm = reflectYBar L`. -/
@[simp]
theorem reflectYBar_symm (L : Fin 2 → ℝ) : (reflectYBar L).symm = reflectYBar L := by rfl

private def reflectYFun (L : Fin 2 → ℝ) (y : YSpace L) : YSpace L :=
  ((⟨-reflectCoord 0 y.1.1.1,
      Submodule.neg_mem _ (reflectCoord_zero_mem_evenInCoord_one y.1.1.2)⟩,
    ⟨reflectCoord 0 y.1.2.1, reflectCoord_zero_mem_oddInCoord_one y.1.2.2⟩),
   ⟨reflectCoord 0 y.2.1, mem_yContSubmodule_iff.2
    ⟨(mem_zeroMeanSubmodule_reflectCoord 0).2 (yCont_mem_zeroMeanSubmodule y.2),
     reflectCoord_zero_mem_evenInCoord_one (yCont_mem_evenInCoord y.2)⟩⟩)

private lemma toYBar_reflectYFun (L : Fin 2 → ℝ) (y : YSpace L) :
    toYBar L (reflectYFun L y) = reflectYBar L (toYBar L y) := by
  rw [toYBar_apply, toYBar_apply, reflectYBar_apply, toYBarMome_apply, toYBarMome_apply]
  exact Prod.ext (Prod.ext rfl rfl) (Subtype.ext (by simp [toYBarCont_apply, reflectYFun]))

/-- Isometric first-coordinate reflection on the parity-restricted codomain $\mathbf{Y}_L$. -/
def reflectY (L : Fin 2 → ℝ) : YSpace L ≃ₗᵢ[ℝ] YSpace L where
  toFun := reflectYFun L
  invFun := reflectYFun L
  map_add' x y := toYBar_injective L <| by
    rw [map_add, toYBar_reflectYFun, toYBar_reflectYFun, toYBar_reflectYFun, map_add, map_add]
  map_smul' r y := toYBar_injective L <| by
    rw [RingHom.id_apply, map_smul, toYBar_reflectYFun, toYBar_reflectYFun, map_smul, map_smul]
  left_inv y := toYBar_injective L <| by
    rw [toYBar_reflectYFun, toYBar_reflectYFun, reflectYBar_reflectYBar]
  right_inv y := toYBar_injective L <| by
    rw [toYBar_reflectYFun, toYBar_reflectYFun, reflectYBar_reflectYBar]
  norm_map' y := by
    change ‖reflectYFun L y‖ = ‖y‖
    rw [← norm_toYBar L, toYBar_reflectYFun, (reflectYBar L).norm_map, norm_toYBar]

/-- Intertwining identity `toYBar ∘ reflectY = reflectYBar ∘ toYBar`. -/
@[simp, grind =]
theorem toYBar_reflectY (L : Fin 2 → ℝ) (y : YSpace L) :
    toYBar L (reflectY L y) = reflectYBar L (toYBar L y) :=
  toYBar_reflectYFun L y

/-- `reflectY L` is an involution. -/
@[simp]
theorem reflectY_reflectY (L : Fin 2 → ℝ) (y : YSpace L) :
    reflectY L (reflectY L y) = y := (reflectY L).left_inv y

/-- `(reflectY L).symm = reflectY L`. -/
@[simp]
theorem reflectY_symm (L : Fin 2 → ℝ) : (reflectY L).symm = reflectY L := by rfl

private lemma partialDeriv0_reflectCoord0 {L : Fin 2 → ℝ} {s t : ℝ} (h : t + 1 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realPartialDeriv L h 0 (reflectCoord 0 u) = -reflectCoord 0 (realPartialDeriv L h 0 u) := by
  rw [← neg_neg (realPartialDeriv L h 0 (reflectCoord 0 u)),
    ← reflectCoord_realPartialDeriv_self L h 0 u]

private lemma partialDeriv1_reflectCoord0 {L : Fin 2 → ℝ} {s t : ℝ} (h : t + 1 ≤ s)
    (u : RealPeriodicBoxSobolev L s) :
    realPartialDeriv L h 1 (reflectCoord 0 u) = reflectCoord 0 (realPartialDeriv L h 1 u) :=
  (reflectCoord_realPartialDeriv_ne L h (by decide : (0 : Fin 2) ≠ 1) u).symm

private lemma stressTensor_reflectXBar (L : Fin 2 → ℝ) (u : XBarVelo L) :
    stressTensor L (-reflectCoord 0 u.1, reflectCoord 0 u.2) 0 0 =
      reflectCoord 0 (stressTensor L u 0 0) ∧
    stressTensor L (-reflectCoord 0 u.1, reflectCoord 0 u.2) 0 1 =
      -reflectCoord 0 (stressTensor L u 0 1) ∧
    stressTensor L (-reflectCoord 0 u.1, reflectCoord 0 u.2) 1 0 =
      -reflectCoord 0 (stressTensor L u 1 0) ∧
    stressTensor L (-reflectCoord 0 u.1, reflectCoord 0 u.2) 1 1 =
      reflectCoord 0 (stressTensor L u 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [stressTensor_zero_zero, map_neg, partialDeriv0_reflectCoord0,
      partialDeriv1_reflectCoord0, neg_neg, map_add, map_smul]
  · simp only [stressTensor_zero_one, map_neg, partialDeriv0_reflectCoord0,
      partialDeriv1_reflectCoord0, map_add]; abel
  · simp only [stressTensor_one_zero, map_neg, partialDeriv0_reflectCoord0,
      partialDeriv1_reflectCoord0, map_add]; abel
  · simp only [stressTensor_one_one, map_neg, partialDeriv0_reflectCoord0,
      partialDeriv1_reflectCoord0, neg_neg, map_add, map_smul]

/-- Equivariance of the linearized operator `linP` under first-coordinate reflection and
sign reversal of $(\gamma, \kappa)$. -/
theorem linP_reflectXBar (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XBarSpace L) :
    linP μ σ L (-γ) (-κ) (reflectXBar L x) = reflectYBar L (linP μ σ L γ κ x) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hst00, hst01, hst10, hst11⟩ := stressTensor_reflectXBar L x.1
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
  · simp only [linP_apply, reflectXBar_apply, reflectYBar_apply, divMatrix_apply, hst00, hst01,
      (reflectCoord 0).map_add, (reflectCoord 0).map_sub, (reflectCoord 0).map_smul,
      reflectCoord_realInclusion, reflectCoord_realLaplacian,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 1) h01]
    simp only [ContinuousLinearMap.map_neg, smul_add, smul_neg, neg_smul, neg_neg]
    abel
  · simp only [linP_apply, reflectXBar_apply, reflectYBar_apply, divMatrix_apply, hst10, hst11,
      (reflectCoord 0).map_add, (reflectCoord 0).map_sub, (reflectCoord 0).map_smul,
      reflectCoord_realInclusion, reflectCoord_realLaplacian,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 1) h01]
    simp only [ContinuousLinearMap.map_neg, smul_neg, neg_smul, neg_neg]
  · simp only [linP_apply, reflectXBar_apply, reflectYBar_apply, divVec_coe,
      AddMemClass.coe_add, SetLike.val_smul, (reflectCoord 0).map_add, (reflectCoord 0).map_smul,
      reflectCoord_realPartialDeriv_self L (by norm_num : (1 : ℝ) + 1 ≤ 3) 0,
      reflectCoord_realPartialDeriv_self L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (1 : ℝ) + 1 ≤ 2) h01]
    simp only [ContinuousLinearMap.map_neg, smul_neg, neg_smul, neg_neg]

/-- Equivariance of the nonlinearity `nonlinN` under first-coordinate reflection and sign
reversal of $(\gamma, \kappa)$. -/
theorem nonlinN_reflectXBar (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XBarSpace L) :
    nonlinN μ σ L (-γ) (-κ) (reflectXBar L x) = reflectYBar L (nonlinN μ σ L γ κ x) := by
  have hs2 : (2 : ℝ) / 2 < 2 := by norm_num
  have h30 : (0 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  have h31 : (1 : ℝ) + (2 : ℝ) / 2 < 3 := by norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hst00, hst01, hst10, hst11⟩ := stressTensor_reflectXBar L x.1
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
  · simp only [nonlinN_def, reflectXBar_apply, reflectYBar_apply, divMatrix_apply,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst, hst00, hst01,
      (reflectCoord 0).map_add, (reflectCoord 0).map_sub, (reflectCoord 0).map_smul,
      reflectCoord_realConst, reflectCoord_realInclusion, reflectCoord_realLaplacian,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 2) h01,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 1) h01,
      reflectCoord_realMulL2 hs2, reflectCoord_realMulHsHt le_rfl h30,
      reflectCoord_realMulHsHt zero_le_one h31]
    simp only [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      neg_apply, add_apply, smul_add, smul_neg, neg_smul, neg_neg]
    abel
  · simp only [nonlinN_def, reflectXBar_apply, reflectYBar_apply, divMatrix_apply,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd, hst10, hst11,
      (reflectCoord 0).map_add, (reflectCoord 0).map_sub, (reflectCoord 0).map_smul,
      reflectCoord_realConst, reflectCoord_realInclusion, reflectCoord_realLaplacian,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_self L (by norm_num : (0 : ℝ) + 1 ≤ 1) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 2) h01,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (0 : ℝ) + 1 ≤ 1) h01,
      reflectCoord_realMulL2 hs2, reflectCoord_realMulHsHt le_rfl h30,
      reflectCoord_realMulHsHt zero_le_one h31]
    simp only [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
      neg_apply, add_apply, smul_neg, neg_smul]
  · simp only [nonlinN_def, reflectXBar_apply, reflectYBar_apply, divVec_coe,
      (reflectCoord 0).map_add, reflectCoord_realInclusion,
      reflectCoord_realPartialDeriv_self L (by norm_num : (1 : ℝ) + 1 ≤ 2) 0,
      reflectCoord_realPartialDeriv_ne L (by norm_num : (1 : ℝ) + 1 ≤ 2) h01,
      reflectCoord_realMul hs2]
    simp only [ContinuousLinearMap.map_neg]

/-- Equivariance of `linPParity` under `reflectX` and sign reversal of $(\gamma, \kappa)$. -/
theorem linPParity_reflectX (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    linPParity μ σ L (-γ) (-κ) (reflectX L x) = reflectY L (linPParity μ σ L γ κ x) := by
  apply toYBar_injective L
  rw [toYBar_linPParity, toXBar_reflectX, linP_reflectXBar, toYBar_reflectY, toYBar_linPParity]

/-- Equivariance of `nonlinNParity` under `reflectX` and sign reversal of $(\gamma, \kappa)$. -/
theorem nonlinNParity_reflectX (μ σ : ℝ) (L : Fin 2 → ℝ) (γ κ : ℝ) (x : XSpace L) :
    nonlinNParity μ σ L (-γ) (-κ) (reflectX L x) = reflectY L (nonlinNParity μ σ L γ κ x) := by
  apply toYBar_injective L
  rw [toYBar_nonlinNParity, toXBar_reflectX, nonlinN_reflectXBar, toYBar_reflectY,
    toYBar_nonlinNParity]

/-- Container-space reflection equivalence for $(P + N)(\gamma, \kappa, x) = 0$. -/
theorem linP_add_nonlinN_reflectXBar_eq_zero_iff (μ σ : ℝ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (x : XBarSpace L) :
    linP μ σ L γ κ x + nonlinN μ σ L γ κ x = 0 ↔
      linP μ σ L (-γ) (-κ) (reflectXBar L x) + nonlinN μ σ L (-γ) (-κ) (reflectXBar L x) = 0 := by
  rw [linP_reflectXBar, nonlinN_reflectXBar, ← (reflectYBar L).map_add,
    (reflectYBar L).map_eq_zero_iff]

/-- Parity-restricted reflection equivalence:
$(P + N)(\gamma, \kappa, u, \eta) = 0$ if and only if
$(P + N)(-\gamma, -\kappa, R u \circ R, \eta \circ R) = 0$ on $\mathbf{X}_L$. -/
theorem linPParity_add_nonlinNParity_reflect_eq_zero_iff (μ σ : ℝ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (x : XSpace L) :
    linPParity μ σ L γ κ x + nonlinNParity μ σ L γ κ x = 0 ↔
      linPParity μ σ L (-γ) (-κ) (reflectX L x) +
        nonlinNParity μ σ L (-γ) (-κ) (reflectX L x) = 0 := by
  rw [linPParity_reflectX, nonlinNParity_reflectX, ← (reflectY L).map_add,
    (reflectY L).map_eq_zero_iff]

/-- Direct PDE reflection symmetry: $(u, \eta)$ solves the traveling shallow-water equations
with parameters $(\gamma, \kappa)$ if and only if $(R u \circ R, \eta \circ R)$ solves them
with parameters $(-\gamma, -\kappa)$. -/
theorem solvesTravelingShallowWater_reflect_iff (μ σ : ℝ) (L : Fin 2 → ℝ)
    (γ κ : ℝ) (x : XBarSpace L) :
    SolvesTravelingShallowWater μ σ L γ κ x.1 x.2 ↔
      SolvesTravelingShallowWater μ σ L (-γ) (-κ) (reflectXBar L x).1 (reflectXBar L x).2 := by
  rw [solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero,
    solvesTravelingShallowWater_iff_linP_add_nonlinN_eq_zero,
    linP_add_nonlinN_reflectXBar_eq_zero_iff]

/-- Invariance of the canonical period vector $\mathfrak{l}(|\gamma_\star|, |\kappa_\star|)$ under
negating $(\gamma_\star, \kappa_\star)$. -/
theorem periodVec_abs_neg (μ σ γStar κStar : ℝ) :
    periodVec μ σ |-γStar| |-κStar| = periodVec μ σ |γStar| |κStar| := by
  rw [abs_neg, abs_neg]

end

end Papers.arxiv_2407_03478

end
