module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_01424.Structure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Mass Formulas, Tridiagonal Jacobian, Potential Structure, and Regularity Sharpness

Explicit cubic antiderivative formulas and `(4 / 3) C_j^{3/2}` upper bounds for the bubble mass
components `F_j(C)`, full Fréchet differentiability and `C^1` regularity of `F` on `𝔾` with
tridiagonal Jacobian entries, Jacobian symmetry, global convex potential construction `Φ` with
`∇Φ(C) = F(C)` on `ℝ^n` and `C^2` regularity on `𝔾`, and explicit counterexamples establishing
the negative sign of off-diagonal partial derivatives and the failure of `C^3` (hence `C^∞`)
regularity on `𝔾` for the static first-order mean field game of P. Jameson Graber and Brady
Zimmerman (*A Model Problem for First Order Mean Field Games with Discrete Initial Data*,
`arXiv:2405.01424v2`, Involve 19 (2026), 121–143), proved under standard Lean axioms.

1. **Cubic mass formula and `(4 / 3) C_j^{3/2}` upper bound**:
   `bubbleMass_eq_cubic_of_nonempty`, `bubbleMass_eq_cubic`,
   `bubbleMass_le_four_thirds_sqrt_cubed`, and `bubbleMass_bounds_rpow`.
2. **Tridiagonal Jacobian entries, Fréchet derivative, partial derivatives, and `C^1`
   regularity**:
   `bubbleMassPartial`, `bubbleMassFDeriv`, `hasFDerivAt_bubbleMass`,
   `hasFDerivAt_bubbleMassMap`, `hasPartialDeriv_bubbleMass_self`,
   `hasPartialDeriv_bubbleMass_pred`, `hasPartialDeriv_bubbleMass_succ`,
   `hasPartialDeriv_bubbleMass_of_nonadj`, and `contDiffOn_one_bubbleMassMap`, together with the
   off-diagonal sign counterexample `exists_mem_bubbleDomain_offDiag_partialDeriv_neg`.
3. **Jacobian symmetry, global convex potential, and `C^2` vs `C^3` regularity sharpness**:
   `bubbleMassPartial_symm`, `inner_bubbleMassFDeriv_eq`, `bubblePotential`,
   `subgradient_bubblePotential`, `convexOn_univ_bubblePotential`,
   `hasGradientAt_bubblePotential_of_injective`, `hasGradientAt_bubblePotential`,
   `contDiffOn_two_bubblePotential`, `exists_contDiffOn_two_potential`,
   `not_exists_contDiffOn_three_potential`, and `not_exists_contDiffOn_infty_potential`.

## Main declarations

- `Papers.«arxiv-2405.01424».bubbleMass_eq_cubic_of_nonempty`,
  `Papers.«arxiv-2405.01424».bubbleMass_eq_cubic`,
  `Papers.«arxiv-2405.01424».bubbleMass_le_four_thirds_sqrt_cubed`,
  `Papers.«arxiv-2405.01424».bubbleMass_bounds_rpow`.
- `Papers.«arxiv-2405.01424».bubbleMassPartial`,
  `Papers.«arxiv-2405.01424».bubbleMassFDeriv`,
  `Papers.«arxiv-2405.01424».hasFDerivAt_bubbleMass`,
  `Papers.«arxiv-2405.01424».hasFDerivAt_bubbleMassMap`,
  `Papers.«arxiv-2405.01424».hasPartialDeriv_bubbleMass_self`,
  `Papers.«arxiv-2405.01424».hasPartialDeriv_bubbleMass_pred`,
  `Papers.«arxiv-2405.01424».hasPartialDeriv_bubbleMass_succ`,
  `Papers.«arxiv-2405.01424».hasPartialDeriv_bubbleMass_of_nonadj`,
  `Papers.«arxiv-2405.01424».contDiffOn_one_bubbleMassMap`,
  `Papers.«arxiv-2405.01424».exists_mem_bubbleDomain_offDiag_partialDeriv_neg`.
- `Papers.«arxiv-2405.01424».bubbleMassPartial_symm`,
  `Papers.«arxiv-2405.01424».inner_bubbleMassFDeriv_eq`,
  `Papers.«arxiv-2405.01424».bubblePotential`,
  `Papers.«arxiv-2405.01424».subgradient_bubblePotential`,
  `Papers.«arxiv-2405.01424».convexOn_univ_bubblePotential`,
  `Papers.«arxiv-2405.01424».hasGradientAt_bubblePotential_of_injective`,
  `Papers.«arxiv-2405.01424».hasGradientAt_bubblePotential`,
  `Papers.«arxiv-2405.01424».contDiffOn_two_bubblePotential`,
  `Papers.«arxiv-2405.01424».exists_contDiffOn_two_potential`,
  `Papers.«arxiv-2405.01424».not_exists_contDiffOn_three_potential`,
  `Papers.«arxiv-2405.01424».not_exists_contDiffOn_infty_potential`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`),
  Section 3.2 (lines 457–550):
  - Proposition 3.8 (`\label{pr:Fj}`): `bubbleMass_eq_cubic_of_nonempty`, `bubbleMass_eq_cubic`.
  - Remark 3.9 (`\label{rem:max Fj}`): `bubbleMass_le_four_thirds_sqrt_cubed`,
    `bubbleMass_bounds_rpow`.
  - Proposition 3.10 (diagonal partial derivative): `hasPartialDeriv_bubbleMass_self`.
  - Theorem 3.11 (`\label{thm:derivatives}`, off-diagonal partial derivatives, corrected sign):
    `hasPartialDeriv_bubbleMass_pred`, `hasPartialDeriv_bubbleMass_succ`,
    `hasPartialDeriv_bubbleMass_of_nonadj`, `hasFDerivAt_bubbleMassMap`,
    `contDiffOn_one_bubbleMassMap`.
  - Remark 3.12 (`\label{rem:potential}`, Jacobian symmetry and potential representation):
    `bubbleMassPartial_symm`, `inner_bubbleMassFDeriv_eq`, `bubblePotential`,
    `hasGradientAt_bubblePotential`, `contDiffOn_two_bubblePotential`,
    `exists_contDiffOn_two_potential`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2405_01424

variable {n : ℕ}

/-! ### 1. Cubic antiderivative formula and upper bound for bubble masses -/

private theorem integral_Icc_bubbleParabola (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Set.Icc a b, bubbleParabola x C j y =
      C j * (b - a) - (b - x j) ^ 3 / 3 + (a - x j) ^ 3 / 3 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let P : ℝ → ℝ := fun y ↦ C j * y - (y - x j) ^ 3 / 3
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt P (bubbleParabola x C j y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ C j * z) (C j * 1) y := (hasDerivAt_id y).const_mul (C j)
    have h2 : HasDerivAt (fun z : ℝ ↦ (z - x j) ^ 3 / 3) (3 * (y - x j) ^ 2 * 1 / 3) y :=
      (((hasDerivAt_id y).sub_const (x j)).pow 3).div_const 3
    convert h1.sub h2 using 1
    rw [bubbleParabola_apply]; ring
  have hint : IntervalIntegrable (bubbleParabola x C j) volume a b :=
    (continuous_bubbleParabola x C j).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [P]
  ring

/-- Whenever `bubbleSet x C j` is nonempty, `bubbleMass x C j` is given by the cubic endpoint
formula `C_j (β_j - α_j) - (β_j - x_j)^3 / 3 + (α_j - x_j)^3 / 3`. -/
theorem bubbleMass_eq_cubic_of_nonempty {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (hne : (bubbleSet x C j).Nonempty) :
    bubbleMass x C j =
      C j * (bubbleRight x C j - bubbleLeft x C j) -
        (bubbleRight x C j - x j) ^ 3 / 3 + (bubbleLeft x C j - x j) ^ 3 / 3 := by
  rw [bubbleMass_eq_integral_parabola, bubbleSet_eq_Icc hne,
    integral_Icc_bubbleParabola x C j (bubbleLeft_le_bubbleRight hne)]

/-- On `bubbleDomain x`, `bubbleMass x C j` equals
`C_j (β_j - α_j) - (β_j - x_j)^3 / 3 + (α_j - x_j)^3 / 3`. -/
theorem bubbleMass_eq_cubic {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleMass x C j =
      C j * (bubbleRight x C j - bubbleLeft x C j) -
        (bubbleRight x C j - x j) ^ 3 / 3 + (bubbleLeft x C j - x j) ^ 3 / 3 :=
  bubbleMass_eq_cubic_of_nonempty
    (nonempty_bubbleSet_of_bubbleMass_pos (mem_bubbleDomain_iff.mp hC j))

/-- Whenever `0 ≤ C j`, `bubbleMass x C j ≤ (4 / 3) * √(C j) ^ 3`. -/
theorem bubbleMass_le_four_thirds_sqrt_cubed (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (hC : 0 ≤ C j) : bubbleMass x C j ≤ (4 / 3 : ℝ) * √(C j) ^ 3 := by
  let I : Set ℝ := Set.Icc (x j - √(C j)) (x j + √(C j))
  have hsub : bubbleSet x C j ⊆ I := bubbleSet_subset_Icc x C j
  have hint_I : IntegrableOn (bubbleParabola x C j) I volume :=
    (continuous_bubbleParabola x C j).continuousOn.integrableOn_compact isCompact_Icc
  have hnonneg_I : ∀ᵐ y ∂volume.restrict I, 0 ≤ bubbleParabola x C j y := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun y ⟨hyL, hyR⟩ ↦ ?_
    have habs : |y - x j| ≤ √(C j) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (y - x j) ^ 2 ≤ C j := by
      have h1 : |y - x j| ^ 2 ≤ √(C j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hC] at h1
    rw [bubbleParabola_apply]; linarith
  have hle : ∫ y in bubbleSet x C j, bubbleParabola x C j y ≤
      ∫ y in I, bubbleParabola x C j y :=
    setIntegral_mono_set hint_I hnonneg_I hsub.eventuallySubset
  have hI_val : ∫ y in I, bubbleParabola x C j y = (4 / 3 : ℝ) * √(C j) ^ 3 := by
    have hab : x j - √(C j) ≤ x j + √(C j) := by linarith [Real.sqrt_nonneg (C j)]
    rw [integral_Icc_bubbleParabola x C j hab]
    have hsq : C j = √(C j) ^ 2 := (Real.sq_sqrt hC).symm
    calc
      C j * (x j + √(C j) - (x j - √(C j))) -
          (x j + √(C j) - x j) ^ 3 / 3 + (x j - √(C j) - x j) ^ 3 / 3
        = √(C j) ^ 2 * (2 * √(C j)) - √(C j) ^ 3 / 3 + (-√(C j)) ^ 3 / 3 := by
          rw [← hsq]; ring
      _ = (4 / 3 : ℝ) * √(C j) ^ 3 := by ring
  rw [bubbleMass_eq_integral_parabola]
  exact hle.trans_eq hI_val

private theorem sqrt_pow_three_eq_rpow_three_halves {u : ℝ} (hu : 0 ≤ u) :
    √u ^ 3 = u ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hu]
  norm_num

/-- Nonnegativity and `(4 / 3) C_j^{3/2}` upper bound for `bubbleMass x C j` whenever `0 ≤ C j`. -/
theorem bubbleMass_bounds_rpow (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hC : 0 ≤ C j) :
    0 ≤ bubbleMass x C j ∧ bubbleMass x C j ≤ (4 / 3 : ℝ) * (C j) ^ ((3 : ℝ) / 2) := by
  rw [← sqrt_pow_three_eq_rpow_three_halves hC]
  exact ⟨bubbleMass_nonneg x C j, bubbleMass_le_four_thirds_sqrt_cubed x hC⟩

/-! ### 2. Tridiagonal Jacobian entries, Fréchet differentiability, and partial derivatives -/

/-- Explicit `(j, i)`-th Jacobian entry `∂F_j / ∂C_i(C)` on `bubbleDomain x`: positive diagonal
entry `‖E_j‖ + f_j(β_j) / (2(x_{j+1} - x_j)) + f_j(α_j) / (2(x_j - x_{j-1}))`, nonpositive
nearest-neighbor entries `-f_j(α_j) / (2(x_j - x_{j-1}))` and `-f_j(β_j) / (2(x_{j+1} - x_j))`,
and `0` for `|i - j| ≥ 2`. -/
def bubbleMassPartial (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j i : Fin n) : ℝ :=
  if i = j then
    bubbleLength x C j +
      (if hR : j.1 + 1 < n then
        bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))
      else 0) +
      (if hL : 0 < j.1 then
        bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x ⟨j.1 - 1, by omega⟩))
      else 0)
  else if i.1 + 1 = j.1 then
    -(bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x i)))
  else if j.1 + 1 = i.1 then
    -(bubbleParabola x C j (bubbleRight x C j) / (2 * (x i - x j)))
  else 0

theorem bubbleMassPartial_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j i : Fin n) :
    bubbleMassPartial x C j i =
      if i = j then
        bubbleLength x C j +
          (if hR : j.1 + 1 < n then
            bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))
          else 0) +
          (if hL : 0 < j.1 then
            bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x ⟨j.1 - 1, by omega⟩))
          else 0)
      else if i.1 + 1 = j.1 then
        -(bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x i)))
      else if j.1 + 1 = i.1 then
        -(bubbleParabola x C j (bubbleRight x C j) / (2 * (x i - x j)))
      else 0 := by rfl

/-- Diagonal Jacobian entry `∂F_j / ∂C_j(C)`. -/
@[simp]
theorem bubbleMassPartial_self (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleMassPartial x C j j =
      bubbleLength x C j +
        (if hR : j.1 + 1 < n then
          bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))
        else 0) +
        (if hL : 0 < j.1 then
          bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x ⟨j.1 - 1, by omega⟩))
        else 0) := by
  simp [bubbleMassPartial_def]

/-- Left-neighbor Jacobian entry `∂F_j / ∂C_{j-1}(C)` for `0 < j.1`. -/
@[simp]
theorem bubbleMassPartial_pred (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj : 0 < j.1) :
    bubbleMassPartial x C j ⟨j.1 - 1, by omega⟩ =
      -(bubbleParabola x C j (bubbleLeft x C j) /
        (2 * (x j - x ⟨j.1 - 1, by omega⟩))) := by
  have hne : (⟨j.1 - 1, by omega⟩ : Fin n) ≠ j := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have heq : (⟨j.1 - 1, by omega⟩ : Fin n).1 + 1 = j.1 := by dsimp; omega
  rw [bubbleMassPartial_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd heq h]

/-- Right-neighbor Jacobian entry `∂F_j / ∂C_{j+1}(C)` for `j.1 + 1 < n`. -/
@[simp]
theorem bubbleMassPartial_succ (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (hj : j.1 + 1 < n) :
    bubbleMassPartial x C j ⟨j.1 + 1, hj⟩ =
      -(bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hj⟩ - x j))) := by
  have hne : (⟨j.1 + 1, hj⟩ : Fin n) ≠ j := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hneL : (⟨j.1 + 1, hj⟩ : Fin n).1 + 1 ≠ j.1 := by dsimp; omega
  rw [bubbleMassPartial_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hneL, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Vanishing of non-adjacent Jacobian entries `∂F_j / ∂C_i(C) = 0` when `|i - j| ≥ 2`. -/
theorem bubbleMassPartial_of_nonadj (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j i : Fin n}
    (hij : i ≠ j) (hL : i.1 + 1 ≠ j.1) (hR : j.1 + 1 ≠ i.1) :
    bubbleMassPartial x C j i = 0 := by
  rw [bubbleMassPartial_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
    ite_eq_right_iff.mpr fun h ↦ absurd h hL, ite_eq_right_iff.mpr fun h ↦ absurd h hR]

/-- Continuous linear Fréchet derivative operator `DF(C)` of `bubbleMassMap x` on
`bubbleDomain x`. -/
def bubbleMassFDeriv (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      ∑ i : Fin n, bubbleMassPartial x C j i • EuclideanSpace.proj (𝕜 := ℝ) i)

theorem bubbleMassFDeriv_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    bubbleMassFDeriv x C =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          ∑ i : Fin n, bubbleMassPartial x C j i • EuclideanSpace.proj (𝕜 := ℝ) i) := by rfl

@[simp, grind =]
theorem bubbleMassFDeriv_apply (x : Fin n → ℝ) (C v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleMassFDeriv x C v j = ∑ i : Fin n, bubbleMassPartial x C j i * v i := by
  simp [bubbleMassFDeriv_def, smul_eq_mul]

private theorem hasFDerivAt_cubicTerm (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)} (j : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' C) :
    HasFDerivAt (fun C' ↦ C' j * g C' - (g C' - x j) ^ 3 / 3)
      (g C • EuclideanSpace.proj (𝕜 := ℝ) j + bubbleParabola x C j (g C) • g') C := by
  have hproj : HasFDerivAt (fun C' : EuclideanSpace ℝ (Fin n) ↦ C' j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) C :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hmul : HasFDerivAt (fun C' ↦ C' j * g C')
      (C j • g' + g C • EuclideanSpace.proj (𝕜 := ℝ) j) C :=
    hproj.mul hg
  have hcube_1d : HasDerivAt (fun u : ℝ ↦ (u - x j) ^ 3 / 3) ((g C - x j) ^ 2) (g C) := by
    have hpow := ((hasDerivAt_id' (g C)).sub_const (x j)).pow 3
    have hdiv := hpow.div_const 3
    exact hdiv.congr_deriv (by ring)
  have hcube : HasFDerivAt (fun C' ↦ (g C' - x j) ^ 3 / 3) ((g C - x j) ^ 2 • g') C :=
    hcube_1d.comp_hasFDerivAt C hg
  refine (hmul.sub hcube).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    bubbleParabola_apply]
  ring

private theorem hasFDerivAt_of_quad_diff_bound {C : EuclideanSpace ℝ (Fin n)}
    {Φ ψ h B : EuclideanSpace ℝ (Fin n) → ℝ} {ψ' h' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hψ : HasFDerivAt ψ ψ' C) (hh : HasFDerivAt h h' C) (hh0 : h C = 0)
    (hB : ContinuousAt B C) (hΦC : Φ C = ψ C)
    (hbound : ∀ᶠ C' in nhds C, |Φ C' - ψ C'| ≤ (h C') ^ 2 * |B C'|) :
    HasFDerivAt Φ ψ' C := by
  rw [hasFDerivAt_iff_isLittleO] at hψ ⊢
  have hrem_o : (fun C' ↦ Φ C' - ψ C') =o[nhds C] (fun C' ↦ C' - C) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hh_o : (fun C' ↦ h C' - h C - h' (C' - C)) =o[nhds C] (fun C' ↦ C' - C) :=
      hasFDerivAt_iff_isLittleO.mp hh
    have hh_le : ∀ᶠ C' in nhds C, |h C'| ≤ (‖h'‖ + 1) * ‖C' - C‖ := by
      filter_upwards [hh_o.bound zero_lt_one] with C' hC'
      rw [hh0, sub_zero, Real.norm_eq_abs, one_mul] at hC'
      have h1 : |h C'| - |h' (C' - C)| ≤ |h C' - h' (C' - C)| := abs_sub_abs_le_abs_sub _ _
      have h2 : |h' (C' - C)| ≤ ‖h'‖ * ‖C' - C‖ := by
        simpa [Real.norm_eq_abs] using h'.le_opNorm (C' - C)
      linarith
    have hB_le : ∀ᶠ C' in nhds C, |B C'| ≤ |B C| + 1 := by
      have hmem : Metric.ball (B C) 1 ∈ nhds (B C) := Metric.ball_mem_nhds (B C) zero_lt_one
      filter_upwards [hB hmem] with C' hC'
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hC'
      have h1 : |B C'| - |B C| ≤ |B C' - B C| := abs_sub_abs_le_abs_sub _ _
      linarith
    let K : ℝ := (‖h'‖ + 1) ^ 2 * (|B C| + 1) + 1
    have hK_pos : 0 < K := by positivity
    have hball : Metric.ball C (ε / K) ∈ nhds C := Metric.ball_mem_nhds C (div_pos hε hK_pos)
    filter_upwards [hbound, hh_le, hB_le, hball] with C' hb hhl hBl hC'
    rw [Metric.mem_ball, dist_eq_norm] at hC'
    rw [Real.norm_eq_abs]
    have hsq : (h C') ^ 2 ≤ (‖h'‖ + 1) ^ 2 * ‖C' - C‖ ^ 2 := by
      have h1 : |h C'| ^ 2 ≤ ((‖h'‖ + 1) * ‖C' - C‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hhl 2
      rw [sq_abs] at h1
      linarith [show ((‖h'‖ + 1) * ‖C' - C‖) ^ 2 = (‖h'‖ + 1) ^ 2 * ‖C' - C‖ ^ 2 by ring]
    have hmul1 : (h C') ^ 2 * |B C'| ≤ ((‖h'‖ + 1) ^ 2 * (|B C| + 1)) * ‖C' - C‖ ^ 2 := by
      calc
        (h C') ^ 2 * |B C'| ≤ ((‖h'‖ + 1) ^ 2 * ‖C' - C‖ ^ 2) * (|B C| + 1) :=
          mul_le_mul hsq hBl (abs_nonneg _) (by positivity)
        _ = ((‖h'‖ + 1) ^ 2 * (|B C| + 1)) * ‖C' - C‖ ^ 2 := by ring
    have hK_norm : K * ‖C' - C‖ ≤ ε := by linarith [(lt_div_iff₀ hK_pos).mp hC']
    have hstep : ((‖h'‖ + 1) ^ 2 * (|B C| + 1)) * ‖C' - C‖ ^ 2 ≤ K * ‖C' - C‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg _)
    have hstep2 : K * ‖C' - C‖ ^ 2 ≤ ε * ‖C' - C‖ := by
      rw [show K * ‖C' - C‖ ^ 2 = (K * ‖C' - C‖) * ‖C' - C‖ by ring]
      exact mul_le_mul_of_nonneg_right hK_norm (norm_nonneg _)
    exact hb.trans (hmul1.trans (hstep.trans hstep2))
  have heq : (fun C' ↦ Φ C' - Φ C - ψ' (C' - C)) =
      fun C' ↦ (Φ C' - ψ C') + (ψ C' - ψ C - ψ' (C' - C)) := by
    ext C'; rw [hΦC]; ring
  rw [heq]
  exact hrem_o.add hψ

private def rightCubic (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  C j * bubbleRightFormula x C j - (bubbleRightFormula x C j - x j) ^ 3 / 3

private def leftCubic (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  C j * bubbleLeftFormula x C j - (bubbleLeftFormula x C j - x j) ^ 3 / 3

private theorem hasFDerivAt_parabolaIntersection (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    HasFDerivAt (fun C' ↦ parabolaIntersection x C' i j)
      ((1 / (2 * (x j - x i))) •
        (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j)) C := by
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt (x := C)
  have hj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt (x := C)
  have heq : (fun C' : EuclideanSpace ℝ (Fin n) ↦ parabolaIntersection x C' i j) =
      fun C' ↦ (1 / (2 * (x j - x i))) * (C' i - C' j) + (x j + x i) / 2 := by
    ext C'; rw [parabolaIntersection_def]; ring
  rw [heq]
  exact ((hi.sub hj).const_mul (1 / (2 * (x j - x i)))).add_const _

private theorem hasFDerivAt_rightCubic {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    HasFDerivAt (fun C' ↦ rightCubic x C' j)
      (bubbleRight x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
        if hR : j.1 + 1 < n then
          (bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))) •
            (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) ⟨j.1 + 1, hR⟩)
        else 0) C := by
  have hCj_pos : 0 < C j := pos_of_mem_bubbleDomain hC j
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ x j + √(C' j)
  let g₂' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (1 / (2 * √(C j))) • EuclideanSpace.proj (𝕜 := ℝ) j
  have hg₂ : HasFDerivAt g₂ g₂' C :=
    ((Real.hasDerivAt_sqrt hCj_pos.ne').comp_hasFDerivAt C
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_add (x j)
  let ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ C' j * g₂ C' - (g₂ C' - x j) ^ 3 / 3
  have hpar_g₂ : bubbleParabola x C j (g₂ C) = 0 := by
    dsimp [g₂]
    rw [bubbleParabola_apply, add_sub_cancel_left, Real.sq_sqrt hCj_pos.le, sub_self]
  have hψ₂ : HasFDerivAt ψ₂ (g₂ C • EuclideanSpace.proj (𝕜 := ℝ) j) C := by
    have h := hasFDerivAt_cubicTerm x j hg₂
    rwa [hpar_g₂, zero_smul, add_zero] at h
  by_cases hR : j.1 + 1 < n
  · rw [dite_eq_left_of_eq_true (eq_true hR)]
    let j' : Fin n := ⟨j.1 + 1, hR⟩
    let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ parabolaIntersection x C' j j'
    let g₁' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (1 / (2 * (x j' - x j))) •
        (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) j')
    have hg₁ : HasFDerivAt g₁ g₁' C := hasFDerivAt_parabolaIntersection x C j j'
    let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ C' j * g₁ C' - (g₁ C' - x j) ^ 3 / 3
    have hψ₁ := hasFDerivAt_cubicTerm x j hg₁
    have hβ_eq : bubbleRight x C j = min (g₁ C) (g₂ C) :=
      (bubbleRight_eq_bubbleRightFormula hx hC j).trans (bubbleRightFormula_of_lt x C hR)
    rcases lt_trichotomy (g₁ C) (g₂ C) with hlt | heq_g | hgt
    · have hβ_g₁ : bubbleRight x C j = g₁ C := hβ_eq.trans (min_eq_left hlt.le)
      have hev : (fun C' ↦ rightCubic x C' j) =ᶠ[nhds C] ψ₁ := by
        have hopen : IsOpen {C' | g₁ C' < g₂ C'} :=
          isOpen_lt (continuous_parabolaIntersection x j j')
            (continuous_const.add (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))
        filter_upwards [hopen.mem_nhds hlt] with C' hC'_lt
        change C' j * bubbleRightFormula x C' j - (bubbleRightFormula x C' j - x j) ^ 3 / 3 = _
        rw [bubbleRightFormula_of_lt x C' hR, min_eq_left hC'_lt.le]
      have htarget : g₁ C • EuclideanSpace.proj (𝕜 := ℝ) j +
          bubbleParabola x C j (g₁ C) • g₁' =
          bubbleRight x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleRight x C j) / (2 * (x j' - x j))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) j') := by
        rw [hβ_g₁, smul_smul, mul_one_div]
      rw [← htarget]
      exact hψ₁.congr_of_eventuallyEq hev
    · have hβ_g₂ : bubbleRight x C j = g₂ C := hβ_eq.trans (min_eq_right heq_g.ge)
      have htarget :
          bubbleRight x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleRight x C j) / (2 * (x j' - x j))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) j') =
          g₂ C • EuclideanSpace.proj (𝕜 := ℝ) j := by
        rw [hβ_g₂, hpar_g₂, zero_div, zero_smul, add_zero]
      rw [htarget]
      let B : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun C' ↦ -((1 / 3 : ℝ) * ((g₁ C' - x j) + 2 * √(C' j)))
      have hB_cont : Continuous B :=
        (((continuous_parabolaIntersection x j j').sub continuous_const).add
          (continuous_const.mul
            (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))).const_mul (1 / 3) |>.neg
      have hΦC : rightCubic x C j = ψ₂ C := by
        dsimp [rightCubic, ψ₂]
        exact congrArg (fun u ↦ C j * u - (u - x j) ^ 3 / 3)
          ((bubbleRightFormula_of_lt x C hR).trans (min_eq_right heq_g.ge))
      have hpos_nhds : {C' : EuclideanSpace ℝ (Fin n) | 0 < C' j} ∈ nhds C :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).mem_nhds hCj_pos
      have hbound : ∀ᶠ C' in nhds C,
          |rightCubic x C' j - ψ₂ C'| ≤ (g₁ C' - g₂ C') ^ 2 * |B C'| := by
        filter_upwards [hpos_nhds] with C' hC'j
        dsimp [rightCubic]
        rw [bubbleRightFormula_of_lt x C' hR]
        rcases min_choice (g₁ C') (g₂ C') with hmin | hmin
        · rw [hmin]
          have hfac : ψ₁ C' - ψ₂ C' = (g₁ C' - g₂ C') ^ 2 * B C' := by
            dsimp [ψ₁, ψ₂, g₂, B]
            have hsq : C' j = √(C' j) ^ 2 := (Real.sq_sqrt (le_of_lt hC'j)).symm
            calc
              C' j * g₁ C' - (g₁ C' - x j) ^ 3 / 3 -
                  (C' j * (x j + √(C' j)) - (x j + √(C' j) - x j) ^ 3 / 3)
                = √(C' j) ^ 2 * g₁ C' - (g₁ C' - x j) ^ 3 / 3 -
                    (√(C' j) ^ 2 * (x j + √(C' j)) - (x j + √(C' j) - x j) ^ 3 / 3) := by
                  rw [← hsq]
              _ = (g₁ C' - (x j + √(C' j))) ^ 2 *
                    (-((1 / 3 : ℝ) * (g₁ C' - x j + 2 * √(C' j)))) := by ring
          change |ψ₁ C' - ψ₂ C'| ≤ _
          rw [hfac, abs_mul, abs_sq]
        · rw [hmin]
          change |ψ₂ C' - ψ₂ C'| ≤ _
          rw [sub_self, abs_zero]; positivity
      exact hasFDerivAt_of_quad_diff_bound hψ₂ (hg₁.sub hg₂) (sub_eq_zero.mpr heq_g)
        hB_cont.continuousAt hΦC hbound
    · have hβ_g₂ : bubbleRight x C j = g₂ C := hβ_eq.trans (min_eq_right hgt.le)
      have hev : (fun C' ↦ rightCubic x C' j) =ᶠ[nhds C] ψ₂ := by
        have hopen : IsOpen {C' | g₂ C' < g₁ C'} :=
          isOpen_lt
            (continuous_const.add (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))
            (continuous_parabolaIntersection x j j')
        filter_upwards [hopen.mem_nhds hgt] with C' hC'_gt
        change C' j * bubbleRightFormula x C' j - (bubbleRightFormula x C' j - x j) ^ 3 / 3 = _
        rw [bubbleRightFormula_of_lt x C' hR, min_eq_right hC'_gt.le]
      have htarget :
          bubbleRight x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleRight x C j) / (2 * (x j' - x j))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) j') =
          g₂ C • EuclideanSpace.proj (𝕜 := ℝ) j := by
        rw [hβ_g₂, hpar_g₂, zero_div, zero_smul, add_zero]
      rw [htarget]
      exact hψ₂.congr_of_eventuallyEq hev
  · rw [dite_eq_right_of_eq_false (eq_false hR), add_zero]
    have hβ_g₂ : bubbleRight x C j = g₂ C :=
      (bubbleRight_eq_bubbleRightFormula hx hC j).trans (bubbleRightFormula_of_not_lt x C hR)
    have heq_fn : (fun C' ↦ rightCubic x C' j) = ψ₂ := by
      ext C'; dsimp [rightCubic, ψ₂]; rw [bubbleRightFormula_of_not_lt x C' hR]
    rw [hβ_g₂, heq_fn]
    exact hψ₂

private theorem hasFDerivAt_leftCubic {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    HasFDerivAt (fun C' ↦ leftCubic x C' j)
      (bubbleLeft x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
        if hL : 0 < j.1 then
          (bubbleParabola x C j (bubbleLeft x C j) /
            (2 * (x j - x ⟨j.1 - 1, by omega⟩))) •
            (EuclideanSpace.proj (𝕜 := ℝ) ⟨j.1 - 1, by omega⟩ -
              EuclideanSpace.proj (𝕜 := ℝ) j)
        else 0) C := by
  have hCj_pos : 0 < C j := pos_of_mem_bubbleDomain hC j
  let g₄ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ x j - √(C' j)
  let g₄' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    -((1 / (2 * √(C j))) • EuclideanSpace.proj (𝕜 := ℝ) j)
  have hg₄ : HasFDerivAt g₄ g₄' C :=
    ((Real.hasDerivAt_sqrt hCj_pos.ne').comp_hasFDerivAt C
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_sub (x j)
  let ϕ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ C' j * g₄ C' - (g₄ C' - x j) ^ 3 / 3
  have hpar_g₄ : bubbleParabola x C j (g₄ C) = 0 := by
    dsimp [g₄]
    rw [bubbleParabola_apply, show x j - √(C j) - x j = -√(C j) by ring, neg_sq,
      Real.sq_sqrt hCj_pos.le, sub_self]
  have hϕ₂ : HasFDerivAt ϕ₂ (g₄ C • EuclideanSpace.proj (𝕜 := ℝ) j) C := by
    have h := hasFDerivAt_cubicTerm x j hg₄
    rwa [hpar_g₄, zero_smul, add_zero] at h
  by_cases hL : 0 < j.1
  · rw [dite_eq_left_of_eq_true (eq_true hL)]
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    let g₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ parabolaIntersection x C' j' j
    let g₃' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (1 / (2 * (x j - x j'))) •
        (EuclideanSpace.proj (𝕜 := ℝ) j' - EuclideanSpace.proj (𝕜 := ℝ) j)
    have hg₃ : HasFDerivAt g₃ g₃' C := hasFDerivAt_parabolaIntersection x C j' j
    let ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun C' ↦ C' j * g₃ C' - (g₃ C' - x j) ^ 3 / 3
    have hϕ₁ := hasFDerivAt_cubicTerm x j hg₃
    have hα_eq : bubbleLeft x C j = max (g₃ C) (g₄ C) :=
      (bubbleLeft_eq_bubbleLeftFormula hx hC j).trans (bubbleLeftFormula_of_pos x C hL)
    rcases lt_trichotomy (g₄ C) (g₃ C) with hlt | heq_g | hgt
    · have hα_g₃ : bubbleLeft x C j = g₃ C := hα_eq.trans (max_eq_left hlt.le)
      have hev : (fun C' ↦ leftCubic x C' j) =ᶠ[nhds C] ϕ₁ := by
        have hopen : IsOpen {C' | g₄ C' < g₃ C'} :=
          isOpen_lt
            (continuous_const.sub (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))
            (continuous_parabolaIntersection x j' j)
        filter_upwards [hopen.mem_nhds hlt] with C' hC'_lt
        change C' j * bubbleLeftFormula x C' j - (bubbleLeftFormula x C' j - x j) ^ 3 / 3 = _
        rw [bubbleLeftFormula_of_pos x C' hL, max_eq_left hC'_lt.le]
      have htarget : g₃ C • EuclideanSpace.proj (𝕜 := ℝ) j +
          bubbleParabola x C j (g₃ C) • g₃' =
          bubbleLeft x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x j'))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j' - EuclideanSpace.proj (𝕜 := ℝ) j) := by
        rw [hα_g₃, smul_smul, mul_one_div]
      rw [← htarget]
      exact hϕ₁.congr_of_eventuallyEq hev
    · have hα_g₄ : bubbleLeft x C j = g₄ C := hα_eq.trans (max_eq_right heq_g.symm.le)
      have htarget :
          bubbleLeft x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x j'))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j' - EuclideanSpace.proj (𝕜 := ℝ) j) =
          g₄ C • EuclideanSpace.proj (𝕜 := ℝ) j := by
        rw [hα_g₄, hpar_g₄, zero_div, zero_smul, add_zero]
      rw [htarget]
      let B : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun C' ↦ -((1 / 3 : ℝ) * ((g₃ C' - x j) - 2 * √(C' j)))
      have hB_cont : Continuous B :=
        (((continuous_parabolaIntersection x j' j).sub continuous_const).sub
          (continuous_const.mul
            (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))).const_mul (1 / 3) |>.neg
      have hΦC : leftCubic x C j = ϕ₂ C := by
        dsimp [leftCubic, ϕ₂]
        exact congrArg (fun u ↦ C j * u - (u - x j) ^ 3 / 3)
          ((bubbleLeftFormula_of_pos x C hL).trans (max_eq_right heq_g.symm.le))
      have hpos_nhds : {C' : EuclideanSpace ℝ (Fin n) | 0 < C' j} ∈ nhds C :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).mem_nhds hCj_pos
      have hbound : ∀ᶠ C' in nhds C,
          |leftCubic x C' j - ϕ₂ C'| ≤ (g₃ C' - g₄ C') ^ 2 * |B C'| := by
        filter_upwards [hpos_nhds] with C' hC'j
        dsimp [leftCubic]
        rw [bubbleLeftFormula_of_pos x C' hL]
        rcases max_choice (g₃ C') (g₄ C') with hmax | hmax
        · rw [hmax]
          have hfac : ϕ₁ C' - ϕ₂ C' = (g₃ C' - g₄ C') ^ 2 * B C' := by
            dsimp [ϕ₁, ϕ₂, g₄, B]
            have hsq : C' j = √(C' j) ^ 2 := (Real.sq_sqrt (le_of_lt hC'j)).symm
            calc
              C' j * g₃ C' - (g₃ C' - x j) ^ 3 / 3 -
                  (C' j * (x j - √(C' j)) - (x j - √(C' j) - x j) ^ 3 / 3)
                = √(C' j) ^ 2 * g₃ C' - (g₃ C' - x j) ^ 3 / 3 -
                    (√(C' j) ^ 2 * (x j - √(C' j)) - (x j - √(C' j) - x j) ^ 3 / 3) := by
                  rw [← hsq]
              _ = (g₃ C' - (x j - √(C' j))) ^ 2 *
                    (-((1 / 3 : ℝ) * (g₃ C' - x j - 2 * √(C' j)))) := by ring
          change |ϕ₁ C' - ϕ₂ C'| ≤ _
          rw [hfac, abs_mul, abs_sq]
        · rw [hmax]
          change |ϕ₂ C' - ϕ₂ C'| ≤ _
          rw [sub_self, abs_zero]; positivity
      exact hasFDerivAt_of_quad_diff_bound hϕ₂ (hg₃.sub hg₄) (sub_eq_zero.mpr heq_g.symm)
        hB_cont.continuousAt hΦC hbound
    · have hα_g₄ : bubbleLeft x C j = g₄ C := hα_eq.trans (max_eq_right hgt.le)
      have hev : (fun C' ↦ leftCubic x C' j) =ᶠ[nhds C] ϕ₂ := by
        have hopen : IsOpen {C' | g₃ C' < g₄ C'} :=
          isOpen_lt (continuous_parabolaIntersection x j' j)
            (continuous_const.sub (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ j)))
        filter_upwards [hopen.mem_nhds hgt] with C' hC'_gt
        change C' j * bubbleLeftFormula x C' j - (bubbleLeftFormula x C' j - x j) ^ 3 / 3 = _
        rw [bubbleLeftFormula_of_pos x C' hL, max_eq_right hC'_gt.le]
      have htarget :
          bubbleLeft x C j • EuclideanSpace.proj (𝕜 := ℝ) j +
            (bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x j'))) •
              (EuclideanSpace.proj (𝕜 := ℝ) j' - EuclideanSpace.proj (𝕜 := ℝ) j) =
          g₄ C • EuclideanSpace.proj (𝕜 := ℝ) j := by
        rw [hα_g₄, hpar_g₄, zero_div, zero_smul, add_zero]
      rw [htarget]
      exact hϕ₂.congr_of_eventuallyEq hev
  · have hj0 : j.1 = 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hL), add_zero]
    have hα_g₄ : bubbleLeft x C j = g₄ C :=
      (bubbleLeft_eq_bubbleLeftFormula hx hC j).trans (bubbleLeftFormula_of_eq_zero x C hj0)
    have heq_fn : (fun C' ↦ leftCubic x C' j) = ϕ₂ := by
      ext C'; dsimp [leftCubic, ϕ₂]; rw [bubbleLeftFormula_of_eq_zero x C' hj0]
    rw [hα_g₄, heq_fn]
    exact hϕ₂

/-- On `bubbleDomain x`, each component `bubbleMass x · j` has Fréchet derivative
`∑ i, bubbleMassPartial x C j i • EuclideanSpace.proj i` at `C`. -/
theorem hasFDerivAt_bubbleMass {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    HasFDerivAt (fun C' ↦ bubbleMass x C' j)
      (∑ i : Fin n, bubbleMassPartial x C j i • EuclideanSpace.proj (𝕜 := ℝ) i) C := by
  have hev : (fun C' ↦ bubbleMass x C' j) =ᶠ[nhds C]
      fun C' ↦ rightCubic x C' j - leftCubic x C' j := by
    filter_upwards [(isOpen_bubbleDomain hx).mem_nhds hC] with C' hC'
    rw [bubbleMass_eq_cubic hC' j, bubbleRight_eq_bubbleRightFormula hx hC' j,
      bubbleLeft_eq_bubbleLeftFormula hx hC' j]
    dsimp [rightCubic, leftCubic]; ring
  refine ((hasFDerivAt_rightCubic hx hC j).sub (hasFDerivAt_leftCubic hx hC j)
    |>.congr_fderiv ?_).congr_of_eventuallyEq hev
  ext v
  have hlen : bubbleRight x C j - bubbleLeft x C j = bubbleLength x C j :=
    (bubbleLength_eq_sub (nonempty_bubbleSet_of_bubbleMass_pos
      (mem_bubbleDomain_iff.mp hC j))).symm
  have hsum :
      (∑ i : Fin n, bubbleMassPartial x C j i • EuclideanSpace.proj (𝕜 := ℝ) i) v =
        bubbleMassPartial x C j j * v j +
          ((if hR : j.1 + 1 < n then
            bubbleMassPartial x C j ⟨j.1 + 1, hR⟩ * v ⟨j.1 + 1, hR⟩ else 0) +
          (if hL : 0 < j.1 then
            bubbleMassPartial x C j ⟨j.1 - 1, by omega⟩ * v ⟨j.1 - 1, by omega⟩ else 0)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    by_cases hR : j.1 + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hR)]
      let jR : Fin n := ⟨j.1 + 1, hR⟩
      have hjR_mem : jR ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [jR] at this; omega,
          Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hjR_mem]
      congr 1
      by_cases hL : 0 < j.1
      · rw [dite_eq_left_of_eq_true (eq_true hL)]
        let jL : Fin n := ⟨j.1 - 1, by omega⟩
        have hjL_mem : jL ∈ (Finset.univ.erase j).erase jR :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [jL, jR] at this; omega,
              Finset.mem_erase.mpr
                ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [jL] at this; omega,
                  Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hjL_mem]
        suffices ∑ i ∈ ((Finset.univ.erase j).erase jR).erase jL,
            bubbleMassPartial x C j i * v i = 0 by rw [this, add_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiL : i ≠ jL := (Finset.mem_erase.mp hi).1
        have hiR : i ≠ jR := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hij : i ≠ j :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        rw [bubbleMassPartial_of_nonadj x C hij
          (fun h ↦ hiL (Fin.ext (by dsimp [jL]; omega)))
          (fun h ↦ hiR (Fin.ext (by dsimp [jR]; omega))), zero_mul]
      · rw [dite_eq_right_of_eq_false (eq_false hL)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiR : i ≠ jR := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [bubbleMassPartial_of_nonadj x C hij (by omega)
          (fun h ↦ hiR (Fin.ext (by dsimp [jR]; omega))), zero_mul]
    · rw [dite_eq_right_of_eq_false (eq_false hR), zero_add]
      by_cases hL : 0 < j.1
      · rw [dite_eq_left_of_eq_true (eq_true hL)]
        let jL : Fin n := ⟨j.1 - 1, by omega⟩
        have hjL_mem : jL ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [jL] at this; omega,
            Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hjL_mem]
        suffices ∑ i ∈ (Finset.univ.erase j).erase jL, bubbleMassPartial x C j i * v i = 0 by
          rw [this, add_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiL : i ≠ jL := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [bubbleMassPartial_of_nonadj x C hij
          (fun h ↦ hiL (Fin.ext (by dsimp [jL]; omega)))
          (fun h ↦ hR (h ▸ i.2)), zero_mul]
      · rw [dite_eq_right_of_eq_false (eq_false hL)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        rw [bubbleMassPartial_of_nonadj x C hij (by omega) (fun h ↦ hR (h ▸ i.2)), zero_mul]
  rw [hsum, bubbleMassPartial_self]
  have hR_val :
      (if hR : j.1 + 1 < n then
          (bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))) •
            (EuclideanSpace.proj (𝕜 := ℝ) j - EuclideanSpace.proj (𝕜 := ℝ) ⟨j.1 + 1, hR⟩)
        else (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) v =
      (if hR : j.1 + 1 < n then
          bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))
        else 0) * v j +
      (if hR : j.1 + 1 < n then
          bubbleMassPartial x C j ⟨j.1 + 1, hR⟩ * v ⟨j.1 + 1, hR⟩
        else 0) := by
    by_cases hR : j.1 + 1 < n
    · simp only [dite_eq_left_of_eq_true (eq_true hR), bubbleMassPartial_succ x C hR,
        FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    · simp [dite_eq_right_of_eq_false (eq_false hR)]
  have hL_val :
      (if hL : 0 < j.1 then
          (bubbleParabola x C j (bubbleLeft x C j) /
            (2 * (x j - x ⟨j.1 - 1, by omega⟩))) •
            (EuclideanSpace.proj (𝕜 := ℝ) ⟨j.1 - 1, by omega⟩ -
              EuclideanSpace.proj (𝕜 := ℝ) j)
        else (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) v =
      -(if hL : 0 < j.1 then
          bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x ⟨j.1 - 1, by omega⟩))
        else 0) * v j -
      (if hL : 0 < j.1 then
          bubbleMassPartial x C j ⟨j.1 - 1, by omega⟩ * v ⟨j.1 - 1, by omega⟩
        else 0) := by
    by_cases hL : 0 < j.1
    · simp only [dite_eq_left_of_eq_true (eq_true hL), bubbleMassPartial_pred x C hL,
        FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    · simp [dite_eq_right_of_eq_false (eq_false hL)]
  simp only [FunLike.coe_sub, FunLike.coe_add,
    FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  rw [hR_val, hL_val, ← hlen]
  ring

/-- On `bubbleDomain x`, `bubbleMassMap x` is Fréchet differentiable with derivative
`bubbleMassFDeriv x C`. -/
theorem hasFDerivAt_bubbleMassMap {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) :
    HasFDerivAt (bubbleMassMap x) (bubbleMassFDeriv x C) C := by
  have hpi : HasFDerivAt (fun C' j ↦ bubbleMass x C' j)
      (ContinuousLinearMap.pi fun j ↦
        ∑ i : Fin n, bubbleMassPartial x C j i • EuclideanSpace.proj (𝕜 := ℝ) i) C :=
    hasFDerivAt_pi.mpr fun j ↦ hasFDerivAt_bubbleMass hx hC j
  have heq : bubbleMassMap x =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm ∘
        fun C' j ↦ bubbleMass x C' j := by
    ext C' j; simp [bubbleMassMap_apply]
  rw [heq, bubbleMassFDeriv_def]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp C hpi

/-- Coordinate partial derivative of `bubbleMass x · j` with respect to `C i` on `bubbleDomain x`.
-/
theorem hasPartialDeriv_bubbleMass {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j i : Fin n) :
    HasDerivAt (fun t ↦ bubbleMass x (C + (t - C i) • EuclideanSpace.single i (1 : ℝ)) j)
      (bubbleMassPartial x C j i) (C i) := by
  have hγ : HasDerivAt
      (fun t : ℝ ↦ C + (t - C i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (C i) := by
    have h1 := ((hasDerivAt_id' (C i)).sub_const (C i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at h1
    exact h1.const_add C
  have hbase : C + (C i - C i) • EuclideanSpace.single i (1 : ℝ) = C := by simp
  have hf : HasFDerivAt (fun C' ↦ bubbleMass x C' j)
      (∑ k : Fin n, bubbleMassPartial x C j k • EuclideanSpace.proj (𝕜 := ℝ) k)
      (C + (C i - C i) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [hbase]; exact hasFDerivAt_bubbleMass hx hC j
  have hcomp := hf.comp_hasDerivAt (C i) hγ
  refine hcomp.congr_deriv ?_
  simp [PiLp.single_apply]

/-- Diagonal coordinate partial derivative `∂F_j / ∂C_j` on `bubbleDomain x`. -/
theorem hasPartialDeriv_bubbleMass_self {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    HasDerivAt (fun t ↦ bubbleMass x (C + (t - C j) • EuclideanSpace.single j (1 : ℝ)) j)
      (bubbleLength x C j +
        (if hR : j.1 + 1 < n then
          bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hR⟩ - x j))
        else 0) +
        (if hL : 0 < j.1 then
          bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x ⟨j.1 - 1, by omega⟩))
        else 0)) (C j) := by
  rw [← bubbleMassPartial_self x C j]
  exact hasPartialDeriv_bubbleMass hx hC j j

/-- Left-neighbor coordinate partial derivative `∂F_j / ∂C_{j-1}` on `bubbleDomain x`
(`0 < j.1`). -/
theorem hasPartialDeriv_bubbleMass_pred {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : 0 < j.1) :
    HasDerivAt
      (fun t ↦ bubbleMass x
        (C + (t - C ⟨j.1 - 1, by omega⟩) •
          EuclideanSpace.single (⟨j.1 - 1, by omega⟩ : Fin n) (1 : ℝ)) j)
      (-(bubbleParabola x C j (bubbleLeft x C j) /
        (2 * (x j - x ⟨j.1 - 1, by omega⟩))))
      (C ⟨j.1 - 1, by omega⟩) := by
  rw [← bubbleMassPartial_pred x C hj]
  exact hasPartialDeriv_bubbleMass hx hC j ⟨j.1 - 1, by omega⟩

/-- Right-neighbor coordinate partial derivative `∂F_j / ∂C_{j+1}` on `bubbleDomain x`
(`j.1 + 1 < n`). -/
theorem hasPartialDeriv_bubbleMass_succ {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j : Fin n} (hj : j.1 + 1 < n) :
    HasDerivAt
      (fun t ↦ bubbleMass x
        (C + (t - C ⟨j.1 + 1, hj⟩) • EuclideanSpace.single (⟨j.1 + 1, hj⟩ : Fin n) (1 : ℝ)) j)
      (-(bubbleParabola x C j (bubbleRight x C j) / (2 * (x ⟨j.1 + 1, hj⟩ - x j))))
      (C ⟨j.1 + 1, hj⟩) := by
  rw [← bubbleMassPartial_succ x C hj]
  exact hasPartialDeriv_bubbleMass hx hC j ⟨j.1 + 1, hj⟩

/-- Non-adjacent coordinate partial derivatives `∂F_j / ∂C_i = 0` on `bubbleDomain x` when
`|i - j| ≥ 2`. -/
theorem hasPartialDeriv_bubbleMass_of_nonadj {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) {j i : Fin n}
    (hij : i ≠ j) (hL : i.1 + 1 ≠ j.1) (hR : j.1 + 1 ≠ i.1) :
    HasDerivAt (fun t ↦ bubbleMass x (C + (t - C i) • EuclideanSpace.single i (1 : ℝ)) j)
      0 (C i) := by
  rw [← bubbleMassPartial_of_nonadj x C hij hL hR]
  exact hasPartialDeriv_bubbleMass hx hC j i

/-- Each Jacobian entry `C ↦ bubbleMassPartial x C j i` is continuous on `bubbleDomain x`. -/
theorem continuousOn_bubbleMassPartial {x : Fin n → ℝ} (hx : StrictMono x) (j i : Fin n) :
    ContinuousOn (fun C ↦ bubbleMassPartial x C j i) (bubbleDomain x) := by
  have hCj : ContinuousOn (fun C : EuclideanSpace ℝ (Fin n) ↦ C j) (bubbleDomain x) :=
    (PiLp.continuous_apply 2 _ j).continuousOn
  have hparR : ContinuousOn
      (fun C ↦ bubbleParabola x C j (bubbleRight x C j)) (bubbleDomain x) := by
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleParabola x C j (bubbleRight x C j)) =
        fun C ↦ C j - (bubbleRight x C j - x j) ^ 2 := by
      ext C; exact bubbleParabola_apply x C j _
    rw [heq]
    exact hCj.sub (((continuousOn_bubbleRight hx j).sub continuousOn_const).pow 2)
  have hparL : ContinuousOn
      (fun C ↦ bubbleParabola x C j (bubbleLeft x C j)) (bubbleDomain x) := by
    have heq : (fun C : EuclideanSpace ℝ (Fin n) ↦ bubbleParabola x C j (bubbleLeft x C j)) =
        fun C ↦ C j - (bubbleLeft x C j - x j) ^ 2 := by
      ext C; exact bubbleParabola_apply x C j _
    rw [heq]
    exact hCj.sub (((continuousOn_bubbleLeft hx j).sub continuousOn_const).pow 2)
  by_cases hij : i = j
  · subst hij
    have heq : (fun C ↦ bubbleMassPartial x C i i) =
        fun C ↦ bubbleLength x C i +
          (if hR : i.1 + 1 < n then
            bubbleParabola x C i (bubbleRight x C i) / (2 * (x ⟨i.1 + 1, hR⟩ - x i))
          else 0) +
          (if hL : 0 < i.1 then
            bubbleParabola x C i (bubbleLeft x C i) / (2 * (x i - x ⟨i.1 - 1, by omega⟩))
          else 0) := by
      ext C; exact bubbleMassPartial_self x C i
    rw [heq]
    refine ((continuousOn_bubbleLength hx i).add ?_).add ?_
    · by_cases hR : i.1 + 1 < n
      · simp only [dite_eq_left_of_eq_true (eq_true hR)]; exact hparR.div_const _
      · simp only [dite_eq_right_of_eq_false (eq_false hR)]; exact continuousOn_const
    · by_cases hL : 0 < i.1
      · simp only [dite_eq_left_of_eq_true (eq_true hL)]; exact hparL.div_const _
      · simp only [dite_eq_right_of_eq_false (eq_false hL)]; exact continuousOn_const
  · by_cases hL : i.1 + 1 = j.1
    · have heq : (fun C ↦ bubbleMassPartial x C j i) =
          fun C ↦ -(bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x i))) := by
        ext C
        rw [bubbleMassPartial_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_left_iff.mpr fun h ↦ absurd hL h]
      rw [heq]; exact (hparL.div_const _).neg
    · by_cases hR : j.1 + 1 = i.1
      · have heq : (fun C ↦ bubbleMassPartial x C j i) =
            fun C ↦ -(bubbleParabola x C j (bubbleRight x C j) / (2 * (x i - x j))) := by
          ext C
          rw [bubbleMassPartial_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            ite_eq_right_iff.mpr fun h ↦ absurd h hL,
            ite_eq_left_iff.mpr fun h ↦ absurd hR h]
        rw [heq]; exact (hparR.div_const _).neg
      · have heq : (fun C ↦ bubbleMassPartial x C j i) = fun _ ↦ 0 := by
          ext C; exact bubbleMassPartial_of_nonadj x C hij hL hR
        rw [heq]; exact continuousOn_const

private theorem continuousOn_finset_sum_clm {α E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] (s : Finset α)
    {f : α → E → F} {t : Set E} (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The Jacobian map `C ↦ bubbleMassFDeriv x C` is continuous on `bubbleDomain x`. -/
theorem continuousOn_bubbleMassFDeriv {x : Fin n → ℝ} (hx : StrictMono x) :
    ContinuousOn (bubbleMassFDeriv x) (bubbleDomain x) := by
  have heq : bubbleMassFDeriv x =
      fun C ↦ ∑ j : Fin n, ∑ i : Fin n,
        bubbleMassPartial x C j i •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single j (1 : ℝ))) := by
    ext C v k
    simp only [bubbleMassFDeriv_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [heq]
  exact continuousOn_finset_sum_clm Finset.univ fun j _ ↦
    continuousOn_finset_sum_clm Finset.univ fun i _ ↦
      (continuousOn_bubbleMassPartial hx j i).smul continuousOn_const

/-- On `bubbleDomain x`, `bubbleMassMap x` is `C^1` (`ContDiffOn ℝ 1`). -/
theorem contDiffOn_one_bubbleMassMap {x : Fin n → ℝ} (hx : StrictMono x) :
    ContDiffOn ℝ 1 (bubbleMassMap x) (bubbleDomain x) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_bubbleDomain hx)]
  refine ⟨fun C hC ↦ (hasFDerivAt_bubbleMassMap hx hC).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  exact (continuousOn_bubbleMassFDeriv hx).congr fun C hC ↦
    (hasFDerivAt_bubbleMassMap hx hC).fderiv

/-! ### 3. Compiling counterexample to the unsigned off-diagonal derivative formula -/

/-- Explicit `n = 2` witness (`x = ![0, 1]`, `C = (1, 1) ∈ 𝔾`) showing that both adjacent
off-diagonal partial derivatives `∂F_0 / ∂C_1` and `∂F_1 / ∂C_0` are strictly negative (`-3 / 8`),
refuting the unsigned expressions `+f_0(β_0) / (2(x_1 - x_0))` and
`+f_1(α_1) / (2(x_1 - x_0))`. -/
theorem exists_mem_bubbleDomain_offDiag_partialDeriv_neg :
    ∃ (x : Fin 2 → ℝ) (C : EuclideanSpace ℝ (Fin 2)),
      StrictMono x ∧ C ∈ bubbleDomain x ∧
        0 < bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0)) ∧
        0 < bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0)) ∧
        HasDerivAt (fun t ↦ bubbleMass x (C + (t - C 1) • EuclideanSpace.single 1 (1 : ℝ)) 0)
          (-(bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0)))) (C 1) ∧
        ¬ HasDerivAt (fun t ↦ bubbleMass x (C + (t - C 1) • EuclideanSpace.single 1 (1 : ℝ)) 0)
          (bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0))) (C 1) ∧
        HasDerivAt (fun t ↦ bubbleMass x (C + (t - C 0) • EuclideanSpace.single 0 (1 : ℝ)) 1)
          (-(bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0)))) (C 0) ∧
        ¬ HasDerivAt (fun t ↦ bubbleMass x (C + (t - C 0) • EuclideanSpace.single 0 (1 : ℝ)) 1)
          (bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0))) (C 0) := by
  let x : Fin 2 → ℝ := ![0, 1]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx : StrictMono x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hγ01 : parabolaIntersection x C 0 1 = 1 / 2 := by
    rw [parabolaIntersection_def]
    change (1 - 1) / (2 * (1 - 0)) + (1 + 0) / 2 = 1 / 2; norm_num
  have hL0 : bubbleLeftFormula x C 0 = -1 := by
    rw [bubbleLeftFormula_of_eq_zero x C rfl]
    change (0 : ℝ) - √1 = -1; rw [Real.sqrt_one]; norm_num
  have hR0 : bubbleRightFormula x C 0 = 1 / 2 := by
    rw [bubbleRightFormula_of_lt x C (by decide : (0 : Fin 2).1 + 1 < 2)]
    change min (parabolaIntersection x C 0 1) ((0 : ℝ) + √1) = 1 / 2
    rw [hγ01, Real.sqrt_one]; norm_num
  have hL1 : bubbleLeftFormula x C 1 = 1 / 2 := by
    rw [bubbleLeftFormula_of_pos x C (by decide : 0 < (1 : Fin 2).1)]
    change max (parabolaIntersection x C 0 1) ((1 : ℝ) - √1) = 1 / 2
    rw [hγ01, Real.sqrt_one]; norm_num
  have hR1 : bubbleRightFormula x C 1 = 2 := by
    rw [bubbleRightFormula_of_not_lt x C (by decide : ¬ (1 : Fin 2).1 + 1 < 2)]
    change (1 : ℝ) + √1 = 2; rw [Real.sqrt_one]; norm_num
  have hC : C ∈ bubbleDomain x := by
    rw [mem_bubbleDomain_iff_bubbleLengthFormula_pos hx]
    intro j; fin_cases j
    · change 0 < bubbleLengthFormula x C 0
      rw [bubbleLengthFormula_def, hR0, hL0]; norm_num
    · change 0 < bubbleLengthFormula x C 1
      rw [bubbleLengthFormula_def, hR1, hL1]; norm_num
  have hβ0 : bubbleRight x C 0 = 1 / 2 :=
    (bubbleRight_eq_bubbleRightFormula hx hC 0).trans hR0
  have hα1 : bubbleLeft x C 1 = 1 / 2 :=
    (bubbleLeft_eq_bubbleLeftFormula hx hC 1).trans hL1
  have hq0 : bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0)) = 3 / 8 := by
    rw [hβ0, bubbleParabola_apply]
    change (1 - (1 / 2 - 0) ^ 2) / (2 * (1 - 0)) = 3 / 8; norm_num
  have hq1 : bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0)) = 3 / 8 := by
    rw [hα1, bubbleParabola_apply]
    change (1 - (1 / 2 - 1) ^ 2) / (2 * (1 - 0)) = 3 / 8; norm_num
  have hd0 := hasPartialDeriv_bubbleMass_succ hx hC (by decide : (0 : Fin 2).1 + 1 < 2)
  have hd1 := hasPartialDeriv_bubbleMass_pred hx hC (by decide : 0 < (1 : Fin 2).1)
  refine ⟨x, C, hx, hC, by linarith, by linarith, hd0, fun hbad0 ↦ ?_, hd1, fun hbad1 ↦ ?_⟩
  · have heq := hd0.unique hbad0
    change -(bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0))) =
      bubbleParabola x C 0 (bubbleRight x C 0) / (2 * (x 1 - x 0)) at heq
    linarith
  · have heq := hd1.unique hbad1
    change -(bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0))) =
      bubbleParabola x C 1 (bubbleLeft x C 1) / (2 * (x 1 - x 0)) at heq
    linarith

/-! ### 4. Jacobian symmetry, global convex potential, and `C^2` vs `C^3` sharpness -/

/-- Symmetry of the Jacobian matrix `∂F_i / ∂C_j = ∂F_j / ∂C_i` on `bubbleDomain x`. -/
theorem bubbleMassPartial_symm {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (i j : Fin n) :
    bubbleMassPartial x C i j = bubbleMassPartial x C j i := by
  by_cases hij : i = j
  · rw [hij]
  · by_cases hji_succ : j.1 + 1 = i.1
    · have hj_lt : j.1 + 1 < n := hji_succ ▸ i.2
      have hi_pos : 0 < i.1 := by omega
      have hi_eq : i = ⟨j.1 + 1, hj_lt⟩ := Fin.ext hji_succ.symm
      have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hmatch := bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight hx hC hj_lt
      rw [← hi_eq] at hmatch
      have h1 : bubbleMassPartial x C i j =
          -(bubbleParabola x C i (bubbleLeft x C i) / (2 * (x i - x j))) := by
        conv_lhs => rw [hj_eq]
        rw [bubbleMassPartial_pred x C hi_pos, ← hj_eq]
      have h2 : bubbleMassPartial x C j i =
          -(bubbleParabola x C j (bubbleRight x C j) / (2 * (x i - x j))) := by
        conv_lhs => rw [hi_eq]
        rw [bubbleMassPartial_succ x C hj_lt, ← hi_eq]
      rw [h1, h2, hmatch]
    · by_cases hij_succ : i.1 + 1 = j.1
      · have hi_lt : i.1 + 1 < n := hij_succ ▸ j.2
        have hj_pos : 0 < j.1 := by omega
        have hj_eq : j = ⟨i.1 + 1, hi_lt⟩ := Fin.ext hij_succ.symm
        have hi_eq : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hmatch := bubbleParabola_succ_bubbleLeft_eq_bubbleParabola_bubbleRight hx hC hi_lt
        rw [← hj_eq] at hmatch
        have h1 : bubbleMassPartial x C i j =
            -(bubbleParabola x C i (bubbleRight x C i) / (2 * (x j - x i))) := by
          conv_lhs => rw [hj_eq]
          rw [bubbleMassPartial_succ x C hi_lt, ← hj_eq]
        have h2 : bubbleMassPartial x C j i =
            -(bubbleParabola x C j (bubbleLeft x C j) / (2 * (x j - x i))) := by
          conv_lhs => rw [hi_eq]
          rw [bubbleMassPartial_pred x C hj_pos, ← hi_eq]
        rw [h1, h2, hmatch]
      · rw [bubbleMassPartial_of_nonadj x C (Ne.symm hij) hji_succ hij_succ,
          bubbleMassPartial_of_nonadj x C hij hij_succ hji_succ]

/-- Self-adjointness of `bubbleMassFDeriv x C` on `EuclideanSpace ℝ (Fin n)` for
`C ∈ bubbleDomain x`. -/
theorem inner_bubbleMassFDeriv_eq {x : Fin n → ℝ} (hx : StrictMono x)
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (bubbleMassFDeriv x C u) v = inner ℝ u (bubbleMassFDeriv x C v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, bubbleMassFDeriv_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [bubbleMassPartial_symm hx hC l k]
  ring

/-- Squared-`L^2` envelope potential `Φ(C) = (1 / 2) ∫ (f^{(C)}(y))^2 dy` on `ℝ^n`. -/
def bubblePotential (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∫ y, (bubbleDensity x C y) ^ 2

theorem bubblePotential_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    bubblePotential x C = (1 / 2 : ℝ) * ∫ y, (bubbleDensity x C y) ^ 2 := by rfl

/-- The squared envelope density `y ↦ (bubbleDensity x C y) ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ (bubbleDensity x C y) ^ 2) volume := by
  have hcs : HasCompactSupport (fun y ↦ (bubbleDensity x C y) ^ 2) :=
    (hasCompactSupport_bubbleDensity x C).comp_left (zero_pow two_ne_zero)
  exact ((continuous_bubbleDensity x C).pow 2).integrable_of_hasCompactSupport hcs

/-- Global subgradient inequality `⟪F(C), C' - C⟫ ≤ Φ(C') - Φ(C)` on `ℝ^n` for injective `x`. -/
theorem subgradient_bubblePotential {x : Fin n → ℝ} (hx : Function.Injective x)
    (C C' : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (bubbleMassMap x C) (C' - C) ≤ bubblePotential x C' - bubblePotential x C := by
  let g : ℝ → ℝ := fun y ↦ ((bubbleDensity x C' y) ^ 2 - (bubbleDensity x C y) ^ 2) / 2
  have hg_int : Integrable g volume :=
    ((integrable_sq_bubbleDensity x C').sub (integrable_sq_bubbleDensity x C)).div_const 2
  have hpot_diff : bubblePotential x C' - bubblePotential x C = ∫ y, g y := by
    rw [bubblePotential_def, bubblePotential_def, ← mul_sub,
      ← integral_sub (integrable_sq_bubbleDensity x C') (integrable_sq_bubbleDensity x C),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [g]; ring)
  let S : Set ℝ := ⋃ j : Fin n, bubbleSet x C j
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun j ↦ measurableSet_bubbleSet x C j
  have hcompl_nonneg : 0 ≤ ∫ y in Sᶜ, g y := by
    refine setIntegral_nonneg hS_meas.compl fun y hy ↦ ?_
    have h0 : bubbleDensity x C y = 0 := bubbleDensity_eq_zero_of_notMem_iUnion_bubbleSet hy
    dsimp [g]; rw [h0, zero_pow two_ne_zero, sub_zero]; positivity
  have hS_le_all : ∫ y in S, g y ≤ ∫ y, g y := by
    have hsplit := integral_add_compl hS_meas hg_int
    linarith
  have hS_sum : ∫ y in S, g y = ∑ j : Fin n, ∫ y in bubbleSet x C j, g y := by
    rw [integral_iUnion_ae (fun j ↦ (measurableSet_bubbleSet x C j).nullMeasurableSet)
      (fun i j hij ↦ volume_bubbleSet_inter_eq_zero C (hx.ne hij)) hg_int.integrableOn,
      tsum_fintype]
  have hterm : ∀ j : Fin n,
      (C' j - C j) * bubbleMass x C j ≤ ∫ y in bubbleSet x C j, g y := fun j ↦ by
    rw [bubbleMass_def, ← integral_const_mul]
    refine setIntegral_mono_on
      ((integrableOn_bubbleDensity_bubbleSet x C j).const_mul _)
      hg_int.integrableOn (measurableSet_bubbleSet x C j) fun y hy ↦ ?_
    have hu_eq : bubbleDensity x C y = bubbleParabola x C j y := (mem_bubbleSet_iff.mp hy).symm
    have hu_nn : 0 ≤ bubbleDensity x C y := zero_le_bubbleDensity x C y
    have hv_ge : bubbleDensity x C y + (C' j - C j) ≤ bubbleDensity x C' y := by
      have h1 := bubbleParabola_le_bubbleDensity x C' j y
      rw [hu_eq]
      rw [bubbleParabola_apply] at h1 ⊢
      linarith
    dsimp [g]
    have hmul : (C' j - C j) * bubbleDensity x C y ≤
        bubbleDensity x C y * (bubbleDensity x C' y - bubbleDensity x C y) := by
      nlinarith
    have hsq : 0 ≤ (bubbleDensity x C' y - bubbleDensity x C y) ^ 2 := sq_nonneg _
    nlinarith
  have hinner : inner ℝ (bubbleMassMap x C) (C' - C) =
      ∑ j : Fin n, (C' j - C j) * bubbleMass x C j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, bubbleMassMap_apply]
  rw [hinner, hpot_diff]
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (hS_sum.symm.trans_le hS_le_all)

/-- When `x` is injective, `bubblePotential x` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_univ_bubblePotential {x : Fin n → ℝ} (hx : Function.Injective x) :
    ConvexOn ℝ Set.univ (bubblePotential x) := by
  refine ⟨convex_univ, fun C₁ _ C₂ _ a b ha hb hab ↦ ?_⟩
  let C : EuclideanSpace ℝ (Fin n) := a • C₁ + b • C₂
  have h1 := subgradient_bubblePotential hx C C₁
  have h2 := subgradient_bubblePotential hx C C₂
  have hlin : a * inner ℝ (bubbleMassMap x C) (C₁ - C) +
      b * inner ℝ (bubbleMassMap x C) (C₂ - C) = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (C₁ - C) + b • (C₂ - C) = 0 := by
      dsimp [C]
      calc
        a • (C₁ - (a • C₁ + b • C₂)) + b • (C₂ - (a • C₁ + b • C₂))
          = (1 - (a + b)) • (a • C₁ + b • C₂) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    rw [hzero, inner_zero_right]
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  simp only [smul_eq_mul]
  have hab_pot : (a + b) * bubblePotential x C = bubblePotential x C := by rw [hab, one_mul]
  change bubblePotential x C ≤ a * bubblePotential x C₁ + b * bubblePotential x C₂
  linarith

/-- For injective `x`, `bubblePotential x` is everywhere differentiable on `ℝ^n` with gradient
`∇Φ(C) = bubbleMassMap x C`. -/
theorem hasGradientAt_bubblePotential_of_injective {x : Fin n → ℝ} (hx : Function.Injective x)
    (C : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (bubblePotential x) (bubbleMassMap x C) C := by
  rw [hasGradientAt_iff_tendsto]
  have hupper : Filter.Tendsto (fun C' ↦ ‖bubbleMassMap x C' - bubbleMassMap x C‖)
      (nhds C) (nhds 0) := by
    have hcont : ContinuousAt (fun C' ↦ ‖bubbleMassMap x C' - bubbleMassMap x C‖) C :=
      ((continuous_bubbleMassMap_of_injective hx).continuousAt.sub continuousAt_const).norm
    simpa [sub_self, norm_zero] using hcont.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun C' ↦ by positivity) (fun C' ↦ ?_)
  set D := bubblePotential x C' - bubblePotential x C - inner ℝ (bubbleMassMap x C) (C' - C)
  have hD_nonneg : 0 ≤ D := sub_nonneg.mpr (subgradient_bubblePotential hx C C')
  have hD_le : D ≤ ‖bubbleMassMap x C' - bubbleMassMap x C‖ * ‖C' - C‖ := by
    have hrev := subgradient_bubblePotential hx C' C
    have hneg : inner ℝ (bubbleMassMap x C') (C - C') =
        -inner ℝ (bubbleMassMap x C') (C' - C) := by
      rw [show C - C' = -(C' - C) by abel, inner_neg_right]
    have hdiff_le : D ≤ inner ℝ (bubbleMassMap x C' - bubbleMassMap x C) (C' - C) := by
      rw [inner_sub_left]
      dsimp [D]
      linarith
    exact hdiff_le.trans (real_inner_le_norm _ _)
  rw [Real.norm_of_nonneg hD_nonneg]
  by_cases hC' : C' = C
  · subst hC'
    simp
  · have hnorm_pos : 0 < ‖C' - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hC')
    calc
      ‖C' - C‖⁻¹ * D ≤ ‖C' - C‖⁻¹ * (‖bubbleMassMap x C' - bubbleMassMap x C‖ * ‖C' - C‖) :=
        mul_le_mul_of_nonneg_left hD_le (inv_nonneg.mpr hnorm_pos.le)
      _ = ‖bubbleMassMap x C' - bubbleMassMap x C‖ := by field_simp [hnorm_pos.ne']

/-- Under `StrictMono x`, `bubblePotential x` has gradient `bubbleMassMap x C` at every `C`. -/
theorem hasGradientAt_bubblePotential {x : Fin n → ℝ} (hx : StrictMono x)
    (C : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (bubblePotential x) (bubbleMassMap x C) C :=
  hasGradientAt_bubblePotential_of_injective hx.injective C

/-- On `bubbleDomain x`, `bubblePotential x` is `C^2` (`ContDiffOn ℝ 2`). -/
theorem contDiffOn_two_bubblePotential {x : Fin n → ℝ} (hx : StrictMono x) :
    ContDiffOn ℝ 2 (bubblePotential x) (bubbleDomain x) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_bubbleDomain hx)]
  have hfderiv_eq : fderiv ℝ (bubblePotential x) =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap ∘
        bubbleMassMap x) := by
    ext C v
    have hf : HasFDerivAt (bubblePotential x)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (bubbleMassMap x C)) C :=
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_bubblePotential hx C)
    rw [hf.fderiv]
    rfl
  refine ⟨fun C _ ↦
      (hasGradientAt_bubblePotential hx C).hasFDerivAt.differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [hfderiv_eq]
  exact (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_one_bubbleMassMap hx)

/-- Existence of a `C^2` potential `Φ` on `bubbleDomain x` satisfying `∇Φ(C) = F(C)` for all
`C ∈ bubbleDomain x`. -/
theorem exists_contDiffOn_two_potential {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 Φ (bubbleDomain x) ∧
        ∀ C ∈ bubbleDomain x, HasGradientAt Φ (bubbleMassMap x C) C :=
  ⟨bubblePotential x, contDiffOn_two_bubblePotential hx,
    fun C _ ↦ hasGradientAt_bubblePotential hx C⟩

/-- Sharpness of `C^2` potential regularity on `𝔾`: for `x = ![0, 2]`, no function
`Φ : EuclideanSpace ℝ (Fin 2) → ℝ` with `∇Φ = F` on `bubbleDomain x` is `ContDiffOn ℝ 3` on
`bubbleDomain x`. -/
theorem not_exists_contDiffOn_three_potential :
    ∃ x : Fin 2 → ℝ, StrictMono x ∧
      ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ 3 Φ (bubbleDomain x) ∧
            ∀ C ∈ bubbleDomain x, HasGradientAt Φ (bubbleMassMap x C) C := by
  let x : Fin 2 → ℝ := ![0, 2]
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  refine ⟨x, hx, ?_⟩
  rintro ⟨Φ, hΦ3, hgrad⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) := bubbleDomain x
  have hU_open : IsOpen U := isOpen_bubbleDomain hx
  have hfderiv_Φ : ContDiffOn ℝ 2 (fderiv ℝ Φ) U :=
    hΦ3.fderiv_of_isOpen hU_open (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hF_eq : ∀ C ∈ U, bubbleMassMap x C =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ Φ C) := by
    intro C hC
    have hf : HasFDerivAt Φ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (bubbleMassMap x C)) C :=
      hasGradientAt_iff_hasFDerivAt.mp (hgrad C hC)
    rw [hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hF2 : ContDiffOn ℝ 2 (bubbleMassMap x) U :=
    ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      hfderiv_Φ).congr hF_eq
  let C₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hC₀ : C₀ ∈ U := by
    rw [mem_bubbleDomain_iff_bubbleLengthFormula_pos hx]
    have hγ01 : parabolaIntersection x C₀ 0 1 = 1 := by
      rw [parabolaIntersection_def]
      change (1 - 1) / (2 * (2 - 0)) + (2 + 0) / 2 = 1
      norm_num
    intro j
    fin_cases j
    · change 0 < bubbleLengthFormula x C₀ 0
      rw [bubbleLengthFormula_def,
        bubbleRightFormula_of_lt x C₀ (by decide : (0 : Fin 2).1 + 1 < 2),
        bubbleLeftFormula_of_eq_zero x C₀ rfl]
      change 0 < min (parabolaIntersection x C₀ 0 1) ((0 : ℝ) + √1) - ((0 : ℝ) - √1)
      rw [hγ01, Real.sqrt_one]; norm_num
    · change 0 < bubbleLengthFormula x C₀ 1
      rw [bubbleLengthFormula_def,
        bubbleRightFormula_of_not_lt x C₀ (by decide : ¬ (1 : Fin 2).1 + 1 < 2),
        bubbleLeftFormula_of_pos x C₀ (by decide : 0 < (1 : Fin 2).1)]
      change 0 < ((2 : ℝ) + √1) - max (parabolaIntersection x C₀ 0 1) ((2 : ℝ) - √1)
      rw [hγ01, Real.sqrt_one]; norm_num
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ C₀ + (t - 1) • EuclideanSpace.single 0 (1 : ℝ)
  have hγ_smooth : ContDiff ℝ 2 γ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hγ1 : γ 1 = C₀ := by simp [γ]
  have hγ_apply0 : ∀ t, γ t 0 = t := fun t ↦ by
    simp [γ, C₀]
  have hγ_apply1 : ∀ t, γ t 1 = 1 := fun t ↦ by
    simp [γ, C₀]
  let U' : Set ℝ := γ ⁻¹' U
  have hU'_open : IsOpen U' := hU_open.preimage hγ_smooth.continuous
  have h1U' : (1 : ℝ) ∈ U' := by change γ 1 ∈ U; rw [hγ1]; exact hC₀
  let m : ℝ → ℝ := fun t ↦ bubbleMass x (γ t) 0
  have hm2 : ContDiffOn ℝ 2 m U' := by
    have hcomp : ContDiffOn ℝ 2
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ (bubbleMassMap x ∘ γ)) U' :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn
        (hF2.comp hγ_smooth.contDiffOn (fun _ ht ↦ ht))
    exact hcomp.congr fun t _ ↦ by simp [m, bubbleMassMap_apply]
  have hdm1 : ContDiffOn ℝ 1 (deriv m) U' := by
    have hfm : ContDiffOn ℝ 1 (fderiv ℝ m) U' :=
      hm2.fderiv_of_isOpen hU'_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h_eq : ∀ t, deriv m t = ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ m t) :=
      fun _ ↦ rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfm).congr
      fun t _ ↦ h_eq t
  have hd_diff : DifferentiableAt ℝ (deriv m) 1 :=
    (hdm1.differentiableOn one_ne_zero).differentiableAt (hU'_open.mem_nhds h1U')
  have hdm_val : ∀ t ∈ U', deriv m t = bubbleMassPartial x (γ t) 0 0 := fun t ht ↦ by
    have hline : m = fun s ↦
        bubbleMass x (γ t + (s - t) • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      ext s
      dsimp only [m, γ]
      rw [add_assoc, ← add_smul]
      congr 3; ring
    have hd := hasPartialDeriv_bubbleMass hx ht 0 0
    rw [hγ_apply0 t, ← hline] at hd
    exact hd.deriv
  have hpar_γ : ∀ t, parabolaIntersection x (γ t) 0 1 = (t + 3) / 4 := fun t ↦ by
    rw [parabolaIntersection_def, hγ_apply0 t, hγ_apply1 t]
    change (t - 1) / (2 * (2 - 0)) + (2 + 0) / 2 = (t + 3) / 4
    ring
  have hdm_formula : ∀ t ∈ U', deriv m t =
      min ((t + 3) / 4) √t + √t + (t - min ((t + 3) / 4) √t ^ 2) / 4 := fun t htU ↦ by
    rw [hdm_val t htU, bubbleMassPartial_self,
      dite_eq_left_of_eq_true (eq_true (by decide : (0 : Fin 2).1 + 1 < 2)),
      dite_eq_right_of_eq_false (eq_false (by decide : ¬ 0 < (0 : Fin 2).1)), add_zero]
    have hβ : bubbleRight x (γ t) 0 = min ((t + 3) / 4) √t := by
      rw [bubbleRight_eq_bubbleRightFormula hx htU 0,
        bubbleRightFormula_of_lt x (γ t) (by decide : (0 : Fin 2).1 + 1 < 2)]
      change min (parabolaIntersection x (γ t) 0 1) (0 + √(γ t 0)) = min ((t + 3) / 4) √t
      rw [hpar_γ t, hγ_apply0 t, zero_add]
    have hlen : bubbleLength x (γ t) 0 = min ((t + 3) / 4) √t + √t := by
      rw [bubbleLength_eq_bubbleLengthFormula hx htU 0, bubbleLengthFormula_def,
        ← bubbleRight_eq_bubbleRightFormula hx htU 0, hβ,
        bubbleLeftFormula_of_eq_zero x (γ t) rfl, hγ_apply0 t]
      change min ((t + 3) / 4) √t - (0 - √t) = min ((t + 3) / 4) √t + √t
      ring
    rw [hlen, hβ, bubbleParabola_apply, hγ_apply0 t]
    change min ((t + 3) / 4) √t + √t + (t - (min ((t + 3) / 4) √t - 0) ^ 2) / (2 * (2 - 0)) =
      min ((t + 3) / 4) √t + √t + (t - min ((t + 3) / 4) √t ^ 2) / 4
    ring
  have hdm_at_1 : deriv m 1 = 2 := by
    rw [hdm_formula 1 h1U', Real.sqrt_one]
    have hmin : min (((1 : ℝ) + 3) / 4) 1 = 1 := by norm_num
    rw [hmin]; norm_num
  let gL : ℝ → ℝ := fun t ↦ 2 * √t
  have hgL1 : gL 1 = 2 := by dsimp [gL]; rw [Real.sqrt_one]; norm_num
  have hgL_deriv : HasDerivAt gL 1 1 := by
    convert (Real.hasDerivAt_sqrt (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul 2 using 1
    rw [Real.sqrt_one]; norm_num
  have hdm_eq_gL : ∀ t ∈ U' ∩ Set.Ioo (0 : ℝ) 1, deriv m t = gL t := by
    rintro t ⟨htU, ht0, ht1⟩
    rw [hdm_formula t htU]
    have hsqrt_lt_1 : √t < 1 := (Real.sqrt_lt_sqrt ht0.le ht1).trans_eq Real.sqrt_one
    have hcmp : √t ≤ (t + 3) / 4 := by
      have hsq : t = √t ^ 2 := (Real.sq_sqrt ht0.le).symm
      nlinarith
    rw [min_eq_right hcmp, Real.sq_sqrt ht0.le]
    dsimp [gL]; ring
  let gR : ℝ → ℝ := fun t ↦ (t + 3) / 4 + √t + (t - ((t + 3) / 4) ^ 2) / 4
  have hgR1 : gR 1 = 2 := by dsimp [gR]; rw [Real.sqrt_one]; norm_num
  have hgR_deriv : HasDerivAt gR (7 / 8) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 3) / 4) (1 / 4) 1 := by
      convert ((hasDerivAt_id (1 : ℝ)).add_const 3).div_const 4 using 1; norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ √t) (1 / (2 * √1)) 1 :=
      Real.hasDerivAt_sqrt one_ne_zero
    have h3 : HasDerivAt (fun t : ℝ ↦ (t - ((t + 3) / 4) ^ 2) / 4)
        ((1 - 2 * ((1 + 3 : ℝ) / 4) * (1 / 4)) / 4) 1 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ ((t + 3) / 4) ^ 2)
          (2 * ((1 + 3 : ℝ) / 4) ^ (2 - 1) * (1 / 4)) 1 := h1.pow 2
      simp only [Nat.reduceSub, pow_one] at hsq
      exact ((hasDerivAt_id (1 : ℝ)).sub hsq).div_const 4
    convert (h1.add h2).add h3 using 1
    rw [Real.sqrt_one]; norm_num
  have hdm_eq_gR : ∀ t ∈ U' ∩ Set.Ioo (1 : ℝ) 9, deriv m t = gR t := by
    rintro t ⟨htU, ht1, ht9⟩
    rw [hdm_formula t htU]
    have ht0 : 0 ≤ t := by linarith
    have h1_lt_sqrt : 1 < √t := Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one ht1)
    have hsqrt_lt_3 : √t < 3 := by
      have h9 : √(9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_lt_sqrt ht0 ht9).trans_eq h9
    have hcmp : (t + 3) / 4 ≤ √t := by
      have hsq : t = √t ^ 2 := (Real.sq_sqrt ht0).symm
      nlinarith
    rw [min_eq_left hcmp]
  set L := deriv (deriv m) 1
  obtain ⟨hslope_mL, hslope_mR⟩ :=
    hasDerivAt_iff_tendsto_slope_left_right.mp hd_diff.hasDerivAt
  have hslope_gL := (hasDerivAt_iff_tendsto_slope_left_right.mp hgL_deriv).1
  have hslope_gR := (hasDerivAt_iff_tendsto_slope_left_right.mp hgR_deriv).2
  have hmem_L : U' ∩ Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (hU'_open.mem_nhds h1U'))
      (Ioo_mem_nhdsLT zero_lt_one)
  have hev_L : slope (deriv m) 1 =ᶠ[𝓝[<] 1] slope gL 1 := by
    filter_upwards [hmem_L] with t ht
    simp only [slope_def_field, hdm_eq_gL t ht, hdm_at_1, hgL1]
  have hL_eq_1 : L = 1 :=
    tendsto_nhds_unique hslope_mL (hslope_gL.congr' hev_L.symm)
  have hmem_R : U' ∩ Set.Ioo (1 : ℝ) 9 ∈ 𝓝[>] (1 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (hU'_open.mem_nhds h1U'))
      (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 9))
  have hev_R : slope (deriv m) 1 =ᶠ[𝓝[>] 1] slope gR 1 := by
    filter_upwards [hmem_R] with t ht
    simp only [slope_def_field, hdm_eq_gR t ht, hdm_at_1, hgR1]
  have hL_eq_78 : L = 7 / 8 :=
    tendsto_nhds_unique hslope_mR (hslope_gR.congr' hev_R.symm)
  linarith

/-- Corollary of `not_exists_contDiffOn_three_potential`: no `C^∞` potential `Φ` on
`bubbleDomain x` can satisfy `∇Φ = F` on `bubbleDomain x` in general. -/
theorem not_exists_contDiffOn_infty_potential :
    ∃ x : Fin 2 → ℝ, StrictMono x ∧
      ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ ∞ Φ (bubbleDomain x) ∧
            ∀ C ∈ bubbleDomain x, HasGradientAt Φ (bubbleMassMap x C) C := by
  obtain ⟨x, hx, hno3⟩ := not_exists_contDiffOn_three_potential
  refine ⟨x, hx, ?_⟩
  rintro ⟨Φ, hΦ_inf, hgrad⟩
  exact hno3 ⟨Φ, hΦ_inf.of_le (by simp), hgrad⟩

end Papers.arxiv_2405_01424
