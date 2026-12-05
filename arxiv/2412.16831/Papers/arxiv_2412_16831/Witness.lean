module

public import Papers.arxiv_2412_16831.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Density

/-!
# Concrete Non-Vacuity Witness for Reaction-Diffusion Pulse Persistence

This module constructs an explicit, concrete intended-domain witness in dimensions `d = 2` and
`d = 3` demonstrating that Assumptions 1.1, 1.2, and 1.3 from Vitali Vougalter, *Persistence of
pulses for certain reaction-diffusion equations in dimensions two and three* (`arXiv:2412.16831`)
are jointly consistent and non-vacuous.

Specifically, taking `a = 1`, `δ = 1`, `C = 10000`, `α = 1`, we set:
- `witnessW0 d x := 10000 * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))`,
- `witnessSigma0 d x := Δ (witnessW0 d) x / witnessW0 d x + witnessW0 d x * (1 - witnessW0 d x)`,
- `witnessSigma1 d x := Real.exp (-‖x‖ ^ 2)`.

We compute `Δ (witnessW0 d) x / witnessW0 d x` explicitly, verify `IsBackgroundPotential 1` for
`witnessSigma0 d`, `IsUnperturbedPulse 1` for `witnessW0 d`, and `IsPerturbationPotential` for
`witnessSigma1 d`. For Assumption 1.3 (`ker L₀ = {0}`), we prove the general `H²` Dirichlet energy
nonnegativity inequality `0 ≤ -⟪laplacianCLM u, toL2CLM u⟫_ℝ` by extending integration by parts
from test functions using `TauCeti.Wkp.denseRange_ofTestFunctionₗ_top`, combine it with the
uniform pointwise lower bound `1 / 5 ≤ 1 * (3 * w₀(x)² - 2 * w₀(x)) + σ₀(x)` in dimensions
`d = 2, 3`, and conclude `LinearMap.ker (linearizedOp hd ...).toLinearMap = ⊥`.

## Main declarations

- **Witness functions**: `witnessW0`, `witnessSigma0`,
  `Papers.arxiv_2412_16831.witnessSigma1`.
- **Smoothness and Laplacian formula**: `Papers.arxiv_2412_16831.witnessW0_pos`,
  `Papers.arxiv_2412_16831.contDiff_witnessW0`, `Papers.arxiv_2412_16831.laplacian_witnessW0_div`.
- **Assumptions 1.1 and 1.2**: `Papers.arxiv_2412_16831.isBackgroundPotential_witnessSigma0`,
  `Papers.arxiv_2412_16831.isUnperturbedPulse_witnessW0`,
  `Papers.arxiv_2412_16831.isPerturbationPotential_witnessSigma1`.
- **Dirichlet energy nonnegativity and Assumption 1.3**:
  `Papers.arxiv_2412_16831.neg_inner_laplacianCLM_toL2CLM_nonneg`,
  `Papers.arxiv_2412_16831.witness_linearizedCoeff_ge`,
  `Papers.arxiv_2412_16831.inner_linearizedOp_witness_ge`,
  `Papers.arxiv_2412_16831.ker_linearizedOp_witness_eq_bot`,
  `Papers.arxiv_2412_16831.ker_linearizedOp_witness_d2`,
  `Papers.arxiv_2412_16831.ker_linearizedOp_witness_d3`,
  `Papers.arxiv_2412_16831.exists_assumptions_witness`.

## Source correspondence

Witnesses joint consistency of Assumptions 1.1 (`\label{w0}`), 1.2 (`\label{ass2}`), and 1.3
(`ker L₀ = {0}`, `\label{l0}`) in Section 1 of `main.tex`
(`arXiv:2412.16831`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16831

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Module TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology ZeroAtInfty

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Explicit Witness Definitions and Basic Identities -/

section WitnessDefs

/-- Concrete strictly positive, smooth, exponentially decaying unperturbed pulse witness
`w₀(x) = 10000 * exp (-√(1 + ‖x‖²))` on `ℝᵈ`. -/
def witnessW0 (d : ℕ) (x : ℝ^[d]) : ℝ :=
  10000 * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2))

/-- Defining formula for `Papers.arxiv_2412_16831.witnessW0`. -/
theorem witnessW0_def (d : ℕ) :
    witnessW0 d = fun x : ℝ^[d] ↦ 10000 * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) := by rfl

/-- Evaluating `Papers.arxiv_2412_16831.witnessW0` at `x`. -/
theorem witnessW0_apply (d : ℕ) (x : ℝ^[d]) :
    witnessW0 d x = 10000 * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) := by rfl

/-- Concrete background potential `σ₀(x) = Δ w₀(x) / w₀(x) + w₀(x)(1 - w₀(x))` induced by
`witnessW0 d` for `a = 1`, `δ = 1`. -/
def witnessSigma0 (d : ℕ) (x : ℝ^[d]) : ℝ :=
  Δ (witnessW0 d) x / witnessW0 d x + witnessW0 d x * (1 - witnessW0 d x)

/-- Defining formula for `Papers.arxiv_2412_16831.witnessSigma0`. -/
theorem witnessSigma0_def (d : ℕ) :
    witnessSigma0 d =
      fun x : ℝ^[d] ↦ Δ (witnessW0 d) x / witnessW0 d x + witnessW0 d x * (1 - witnessW0 d x) := by
  rfl

/-- Evaluating `Papers.arxiv_2412_16831.witnessSigma0` at `x`. -/
theorem witnessSigma0_apply (d : ℕ) (x : ℝ^[d]) :
    witnessSigma0 d x =
      Δ (witnessW0 d) x / witnessW0 d x + witnessW0 d x * (1 - witnessW0 d x) := by rfl

/-- Concrete nontrivial smooth decaying perturbation potential `σ₁(x) = exp (-‖x‖²)` on `ℝᵈ`. -/
def witnessSigma1 (d : ℕ) (x : ℝ^[d]) : ℝ :=
  Real.exp (-‖x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2412_16831.witnessSigma1`. -/
theorem witnessSigma1_def (d : ℕ) :
    witnessSigma1 d = fun x : ℝ^[d] ↦ Real.exp (-‖x‖ ^ 2) := by rfl

/-- Evaluating `Papers.arxiv_2412_16831.witnessSigma1` at `x`. -/
theorem witnessSigma1_apply (d : ℕ) (x : ℝ^[d]) :
    witnessSigma1 d x = Real.exp (-‖x‖ ^ 2) := by rfl

end WitnessDefs

/-! ### Smoothness and Explicit Laplacian of `witnessW0` -/

section SmoothnessAndLaplacian

private lemma one_add_norm_sq_ge_one {d : ℕ} (x : ℝ^[d]) : 1 ≤ 1 + ‖x‖ ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

private lemma one_add_norm_sq_pos {d : ℕ} (x : ℝ^[d]) : 0 < 1 + ‖x‖ ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_add_norm_sq_ge_one x)

private lemma one_le_sqrt_one_add_norm_sq {d : ℕ} (x : ℝ^[d]) :
    1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (one_add_norm_sq_ge_one x)

private lemma norm_le_sqrt_one_add_norm_sq {d : ℕ} (x : ℝ^[d]) :
    ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The pulse witness `witnessW0 d` is strictly positive everywhere on `ℝᵈ`. -/
theorem witnessW0_pos (d : ℕ) (x : ℝ^[d]) : 0 < witnessW0 d x := by
  rw [witnessW0_apply]
  positivity

/-- The pulse witness `witnessW0 d` is smooth (`C^∞`) on `ℝᵈ`. -/
theorem contDiff_witnessW0 (d : ℕ) : ContDiff ℝ ∞ (witnessW0 d) := by
  rw [witnessW0_def]
  have hsqrt : ContDiff ℝ ∞ (fun x : ℝ^[d] ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ (one_add_norm_sq_pos x).ne'
  exact contDiff_const.mul hsqrt.neg.exp

private noncomputable def radialW0 (t : ℝ) : ℝ :=
  10000 * Real.exp (-Real.sqrt t)

private lemma radialW0_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 radialW0 t := by
  unfold radialW0
  exact contDiffAt_const.mul (contDiffAt_id.sqrt ht.ne').neg.exp

private lemma hasDerivAt_radialW0 {t : ℝ} (ht : 0 < t) :
    HasDerivAt radialW0 (-5000 * Real.exp (-Real.sqrt t) / Real.sqrt t) t := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.sqrt s))
      (Real.exp (-Real.sqrt t) * -(1 / (2 * Real.sqrt t))) t :=
    hsqrt.neg.exp
  have hmul : HasDerivAt (fun s : ℝ ↦ 10000 * Real.exp (-Real.sqrt s))
      (10000 * (Real.exp (-Real.sqrt t) * -(1 / (2 * Real.sqrt t)))) t :=
    hexp.const_mul (10000 : ℝ)
  refine hmul.congr_deriv ?_
  have hr_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp
  ring

private lemma hasDerivAt_deriv_radialW0 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv radialW0)
      (10000 * Real.exp (-Real.sqrt t) * (Real.sqrt t + 1) / (4 * t * Real.sqrt t)) t := by
  let g : ℝ → ℝ := fun s ↦ -5000 * Real.exp (-Real.sqrt s) / Real.sqrt s
  have hcongr : deriv radialW0 =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_radialW0 hs).deriv
  have hr_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hr_ne : Real.sqrt t ≠ 0 := hr_pos.ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ -5000 * Real.exp (-Real.sqrt s))
      (-5000 * (Real.exp (-Real.sqrt t) * -(1 / (2 * Real.sqrt t)))) t :=
    (hsqrt.neg.exp).const_mul (-5000 : ℝ)
  have hg : HasDerivAt g
      (((-5000 * (Real.exp (-Real.sqrt t) * -(1 / (2 * Real.sqrt t)))) * Real.sqrt t -
        (-5000 * Real.exp (-Real.sqrt t)) * (1 / (2 * Real.sqrt t))) / Real.sqrt t ^ 2) t :=
    hnum.div hsqrt hr_ne
  refine (hg.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [Real.sq_sqrt ht.le]
  field_simp
  ring

/-- Explicit ratio formula for the Laplacian of `witnessW0 d`:
`Δ w₀(x) / w₀(x) = ‖x‖² / (1 + ‖x‖²) - (d + (d - 1) ‖x‖²) / ((1 + ‖x‖²) √(1 + ‖x‖²))`. -/
theorem laplacian_witnessW0_div (d : ℕ) (x : ℝ^[d]) :
    Δ (witnessW0 d) x / witnessW0 d x =
      ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) -
        ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)) := by
  let q : ℝ^[d] → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
  have hcomp : witnessW0 d = radialW0 ∘ q := by
    ext y
    rfl
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_norm_sq ℝ)
  have ht : 0 < q x := one_add_norm_sq_pos x
  have hr_pos : 0 < Real.sqrt (q x) := Real.sqrt_pos.mpr ht
  have hr_ne : Real.sqrt (q x) ≠ 0 := hr_pos.ne'
  have hlap_comp : Δ (radialW0 ∘ q) x =
      deriv (deriv radialW0) (q x) * ‖∇ q x‖ ^ 2 + deriv radialW0 (q x) * Δ q x :=
    (radialW0_contDiffAt ht).laplacian_comp (hq_cd.of_le (by simp)).contDiffAt
  have hd1 : deriv radialW0 (q x) = -5000 * Real.exp (-Real.sqrt (q x)) / Real.sqrt (q x) :=
    (hasDerivAt_radialW0 ht).deriv
  have hd2 : deriv (deriv radialW0) (q x) =
      10000 * Real.exp (-Real.sqrt (q x)) * (Real.sqrt (q x) + 1) /
        (4 * q x * Real.sqrt (q x)) :=
    (hasDerivAt_deriv_radialW0 ht).deriv
  have hgrad_q : ∇ q x = (2 : ℝ) • x := by
    apply (InnerProductSpace.toDual ℝ (ℝ^[d])).injective
    rw [toDual_gradient]
    have hconst : HasFDerivAt (fun _ : ℝ^[d] ↦ (1 : ℝ)) (0 : ℝ^[d] →L[ℝ] ℝ) x :=
      hasFDerivAt_const (1 : ℝ) x
    have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [show q = (fun _ : ℝ^[d] ↦ (1 : ℝ)) + (fun y : ℝ^[d] ↦ ‖y‖ ^ 2) from rfl,
      (hconst.add hsq).fderiv, zero_add]
    ext y
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hnorm_grad_sq : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [hgrad_q, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
    norm_num
  have hlap_q : Δ q x = 2 * (d : ℝ) := by
    have hq_eq : q = (fun _ : ℝ^[d] ↦ (1 : ℝ)) + (fun y : ℝ^[d] ↦ ‖y‖ ^ 2) := rfl
    have h1_cd : ContDiffAt ℝ 2 (fun _ : ℝ^[d] ↦ (1 : ℝ)) x := contDiffAt_const
    have h2_cd : ContDiffAt ℝ 2 (fun y : ℝ^[d] ↦ ‖y‖ ^ 2) x :=
      (contDiff_norm_sq (n := 2) ℝ).contDiffAt
    rw [hq_eq, h1_cd.laplacian_add h2_cd, laplacian_const, Pi.zero_apply, zero_add,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hw0_eq : witnessW0 d x = 10000 * Real.exp (-Real.sqrt (q x)) := rfl
  have hw0_ne : witnessW0 d x ≠ 0 := (witnessW0_pos d x).ne'
  rw [hcomp, hlap_comp, hd1, hd2, hnorm_grad_sq, hlap_q, ← hcomp, hw0_eq]
  have hsqrt_sq : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt ht.le
  have hq_ne : q x ≠ 0 := ht.ne'
  have hexp_ne : Real.exp (-Real.sqrt (q x)) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [q] at hsqrt_sq hq_ne hr_ne ⊢
  field_simp
  nlinarith [hsqrt_sq]

end SmoothnessAndLaplacian

/-! ### Verification of Assumptions 1.1 and 1.2 -/

section Assumptions11And12

private lemma tendsto_witnessW0_cocompact (d : ℕ) :
    Tendsto (witnessW0 d) (cocompact (ℝ^[d])) (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ^[d] ↦ -(1 : ℝ) * ‖x‖) (cocompact (ℝ^[d])) atBot := by
    simpa only [neg_mul] using
      tendsto_neg_atBot_iff.mpr (tendsto_norm_cocompact_atTop.const_mul_atTop zero_lt_one)
  have hexp : Tendsto (fun x : ℝ^[d] ↦ (10000 : ℝ) * Real.exp (-(1 : ℝ) * ‖x‖))
      (cocompact (ℝ^[d])) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul (10000 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun x ↦ (witnessW0_pos d x).le) (fun x ↦ ?_)
  rw [witnessW0_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith [norm_le_sqrt_one_add_norm_sq x]

/-- The witness background potential `witnessSigma0 d` satisfies Assumption 1.1 with `δ = 1`
in every dimension `d`. -/
theorem isBackgroundPotential_witnessSigma0 (d : ℕ) :
    IsBackgroundPotential 1 (witnessSigma0 d) := by
  rw [isBackgroundPotential_def]
  refine ⟨one_pos, ?_, ?_⟩
  · rw [witnessSigma0_def]
    have hw_cd : ContDiff ℝ ∞ (witnessW0 d) := contDiff_witnessW0 d
    have hΔ_cd : ContDiff ℝ ∞ (Δ (witnessW0 d)) := hw_cd.laplacian (by simp)
    exact (hΔ_cd.div hw_cd fun x ↦ (witnessW0_pos d x).ne').add
      (hw_cd.mul (contDiff_const.sub hw_cd))
  · have hσ_eq : witnessSigma0 d = fun x : ℝ^[d] ↦
        (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) -
          ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2))) +
          witnessW0 d x * (1 - witnessW0 d x) := by
      ext x
      rw [witnessSigma0_apply, laplacian_witnessW0_div]
    rw [hσ_eq]
    have h_one_add : Tendsto (fun x : ℝ^[d] ↦ 1 + ‖x‖ ^ 2) (cocompact (ℝ^[d])) atTop := by
      have hsq : Tendsto (fun x : ℝ^[d] ↦ ‖x‖ ^ 2) (cocompact (ℝ^[d])) atTop := by
        simpa only [sq] using tendsto_norm_cocompact_atTop.atTop_mul_atTop₀
          tendsto_norm_cocompact_atTop
      exact tendsto_const_nhds.add_atTop hsq
    have h_inv : Tendsto (fun x : ℝ^[d] ↦ (1 + ‖x‖ ^ 2)⁻¹) (cocompact (ℝ^[d])) (𝓝 0) :=
      h_one_add.inv_tendsto_atTop
    have h_main : Tendsto (fun x : ℝ^[d] ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))
        (cocompact (ℝ^[d])) (𝓝 1) := by
      have heq : (fun x : ℝ^[d] ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) =
          fun x ↦ 1 - (1 + ‖x‖ ^ 2)⁻¹ := by
        ext x
        have hpos := (one_add_norm_sq_pos x).ne'
        field_simp
        ring
      rw [heq]
      simpa only [sub_zero] using tendsto_const_nhds.sub h_inv
    have h_sqrt : Tendsto (fun x : ℝ^[d] ↦ Real.sqrt (1 + ‖x‖ ^ 2))
        (cocompact (ℝ^[d])) atTop := by
      have hsqrt_le : ∀ x : ℝ^[d], ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
        norm_le_sqrt_one_add_norm_sq
      exact tendsto_atTop_mono hsqrt_le tendsto_norm_cocompact_atTop
    have h_tail : Tendsto (fun x : ℝ^[d] ↦
        ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)))
        (cocompact (ℝ^[d])) (𝓝 0) := by
      have hbound : Tendsto (fun x : ℝ^[d] ↦ ((d : ℝ) + 1) / Real.sqrt (1 + ‖x‖ ^ 2))
          (cocompact (ℝ^[d])) (𝓝 0) :=
        tendsto_const_nhds.div_atTop h_sqrt
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hbound
      have hs_pos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
      have hr_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hs_pos
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd1 : |(d : ℝ) - 1| ≤ (d : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hnum : |(d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2| ≤ ((d : ℝ) + 1) * (1 + ‖x‖ ^ 2) := by
        calc |(d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2|
            ≤ |(d : ℝ)| + |((d : ℝ) - 1) * ‖x‖ ^ 2| := abs_add_le _ _
          _ = (d : ℝ) + |(d : ℝ) - 1| * ‖x‖ ^ 2 := by
              rw [abs_of_nonneg hd0, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
          _ ≤ ((d : ℝ) + 1) * 1 + ((d : ℝ) + 1) * ‖x‖ ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right hd1 (sq_nonneg ‖x‖)
              linarith
          _ = ((d : ℝ) + 1) * (1 + ‖x‖ ^ 2) := by ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hs_pos hr_pos), div_le_div_iff₀
        (mul_pos hs_pos hr_pos) hr_pos]
      calc |(d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2| * Real.sqrt (1 + ‖x‖ ^ 2)
          ≤ ((d : ℝ) + 1) * (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hnum hr_pos.le
        _ = ((d : ℝ) + 1) * ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)) := by ring
    have hw_lim : Tendsto (fun x : ℝ^[d] ↦ witnessW0 d x * (1 - witnessW0 d x))
        (cocompact (ℝ^[d])) (𝓝 0) := by
      simpa only [sub_zero, mul_one, zero_mul] using
        (tendsto_witnessW0_cocompact d).mul (tendsto_const_nhds.sub (tendsto_witnessW0_cocompact d))
    simpa only [sub_zero, add_zero] using (h_main.sub h_tail).add hw_lim

/-- The witness pulse `witnessW0 d` satisfies Assumption 1.1 (`IsUnperturbedPulse`) with `a = 1`
and background potential `witnessSigma0 d` in every dimension `d`. -/
theorem isUnperturbedPulse_witnessW0 (d : ℕ) :
    IsUnperturbedPulse 1 (witnessSigma0 d) (witnessW0 d) := by
  rw [isUnperturbedPulse_def]
  refine ⟨one_pos, contDiff_witnessW0 d, witnessW0_pos d, ?_, ?_⟩
  · refine ⟨10000, by norm_num, 1, one_pos, fun x ↦ ?_⟩
    rw [witnessW0_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith [norm_le_sqrt_one_add_norm_sq x]
  · intro x
    have hw_ne : witnessW0 d x ≠ 0 := (witnessW0_pos d x).ne'
    rw [witnessSigma0_apply]
    field_simp
    ring

/-- The witness perturbation potential `witnessSigma1 d` satisfies Assumption 1.2 in every
dimension `d`. -/
theorem isPerturbationPotential_witnessSigma1 (d : ℕ) :
    IsPerturbationPotential (witnessSigma1 d) := by
  rw [isPerturbationPotential_def]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [witnessSigma1_apply, norm_zero, sq, mul_zero, neg_zero, Real.exp_zero, Pi.zero_apply] at h0
    norm_num at h0
  · rw [witnessSigma1_def]
    exact (contDiff_norm_sq ℝ).neg.exp
  · rw [witnessSigma1_def]
    have hsq : Tendsto (fun x : ℝ^[d] ↦ -‖x‖ ^ 2) (cocompact (ℝ^[d])) atBot := by
      have hpos : Tendsto (fun x : ℝ^[d] ↦ ‖x‖ ^ 2) (cocompact (ℝ^[d])) atTop := by
        simpa only [sq] using tendsto_norm_cocompact_atTop.atTop_mul_atTop₀
          tendsto_norm_cocompact_atTop
      exact tendsto_neg_atBot_iff.mpr hpos
    exact Real.tendsto_exp_atBot.comp hsq

end Assumptions11And12

/-! ### Dirichlet Energy Nonnegativity and Verification of Assumption 1.3 -/

section Assumption13

private lemma aeEq_of_aeEq_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → ℝ}
    (h : f =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem neg_inner_laplacianL2_valueL_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : TauCeti.Wkp (volume : Measure E) ⊤ 2 2) :
    0 ≤ -⟪TauCeti.Wkp.laplacianL2 v, TauCeti.Wkp.valueL 2 v⟫_ℝ := by
  let F : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 → ℝ :=
    fun w ↦ -⟪TauCeti.Wkp.laplacianL2 w, TauCeti.Wkp.valueL 2 w⟫_ℝ
  have hF_cont : Continuous F :=
    continuous_neg.comp
      (continuous_inner.comp ((TauCeti.Wkp.laplacianL2 (E := E)).continuous.prodMk
        (TauCeti.Wkp.valueL (E := E) (mu := volume) (Omega := ⊤) (p := 2) 2).continuous))
  have hclosed : IsClosed {w | 0 ≤ F w} := isClosed_le continuous_const hF_cont
  refine (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
    ENNReal.ofNat_ne_top 2).induction ?_ hclosed v
  rintro _ ⟨φ, rfl⟩
  let w : TauCeti.Wkp (volume : Measure E) ⊤ 2 2 := TauCeti.Wkp.ofTestFunctionₗ 2 φ
  have hw_lap : (TauCeti.Wkp.laplacianL2 w : E → ℝ) =ᵐ[volume] Δ (φ : E → ℝ) :=
    (TauCeti.Wkp.laplacianL2_ae w).trans
      (aeEq_of_aeEq_top (TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq
        (mu := volume) (p := 2) φ))
  have hw_val : (TauCeti.Wkp.valueL 2 w : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := by
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_ofTestFunctionₗ]
    exact aeEq_of_aeEq_top (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ)
  have hint : ⟪TauCeti.Wkp.laplacianL2 w, TauCeti.Wkp.valueL 2 w⟫_ℝ =
      ∫ x, Δ (φ : E → ℝ) x • (φ : E → ℝ) x ∂volume := by
    have hae : (fun x ↦ ⟪TauCeti.Wkp.laplacianL2 w x, TauCeti.Wkp.valueL 2 w x⟫_ℝ) =ᵐ[volume]
        fun x ↦ Δ (φ : E → ℝ) x • (φ : E → ℝ) x := by
      filter_upwards [hw_lap, hw_val] with x hxl hxv
      rw [hxl, hxv, RCLike.inner_apply, conj_trivial, mul_comm, smul_eq_mul]
    rw [MeasureTheory.L2.inner_def, integral_congr_ae (ae_restrict_of_ae hae),
      Opens.coe_top, Measure.restrict_univ]
  have hibp :=
    (TauCeti.hasWeakFDerivOn_testFunction (μ := volume)
      φ).integral_laplacian_smul_eq_neg_integral_inner φ
  change 0 ≤ -⟪TauCeti.Wkp.laplacianL2 w, TauCeti.Wkp.valueL 2 w⟫_ℝ
  rw [hint, hibp, neg_neg]
  exact integral_nonneg fun x ↦ real_inner_self_nonneg

/-- **Dirichlet energy nonnegativity on `H²(E)`**: for every `u ∈ TauCeti.LaplacianH2Space E`,
`0 ≤ -⟪Δu, u⟫_{L²}`. -/
theorem neg_inner_laplacianCLM_toL2CLM_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : TauCeti.LaplacianH2Space E) :
    0 ≤ -⟪TauCeti.LaplacianH2Space.laplacianCLM u,
      TauCeti.LaplacianH2Space.toL2CLM u⟫_ℝ := by
  rw [TauCeti.LaplacianH2Space.laplacianCLM_apply, TauCeti.LaplacianH2Space.toL2CLM_apply,
    ← TauCeti.Wkp.valueL_apply]
  exact neg_inner_laplacianL2_valueL_nonneg u.toWkp

/-- Uniform pointwise lower bound on the linearized potential `3 w₀² - 2 w₀ + σ₀` of the witness
in dimensions `d = 2` and `d = 3`. -/
theorem witness_linearizedCoeff_ge {d : ℕ} (hd : d = 2 ∨ d = 3) (x : ℝ^[d]) :
    (1 / 5 : ℝ) ≤ 1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x := by
  have hd_le : (d : ℝ) ≤ 3 := by rcases hd with rfl | rfl <;> norm_num
  have hd_ge : (2 : ℝ) ≤ d := by rcases hd with rfl | rfl <;> norm_num
  have hs_pos : 0 < 1 + ‖x‖ ^ 2 := one_add_norm_sq_pos x
  have hr_ge1 : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := one_le_sqrt_one_add_norm_sq x
  have hr_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := lt_of_lt_of_le zero_lt_one hr_ge1
  have hsplit : 1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x =
      (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) -
        ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2))) +
        (2 * witnessW0 d x ^ 2 - witnessW0 d x) := by
    rw [witnessSigma0_apply, laplacian_witnessW0_div]
    ring
  have htail_le :
      ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) / ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)) ≤
        3 / Real.sqrt (1 + ‖x‖ ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hs_pos hr_pos) hr_pos]
    have hnum : (d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2 ≤ 3 * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x‖]
    calc ((d : ℝ) + ((d : ℝ) - 1) * ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)
        ≤ 3 * (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hnum hr_pos.le
      _ = 3 * ((1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖x‖ ^ 2)) := by ring
  rw [hsplit]
  by_cases hx : 5 ≤ ‖x‖
  · have hmain : (25 / 26 : ℝ) ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
      rw [le_div_iff₀ hs_pos]
      nlinarith
    have hr5 : (5 : ℝ) ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have h3r : 3 / Real.sqrt (1 + ‖x‖ ^ 2) ≤ (3 / 5 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr5
    have hquad : (-1 / 8 : ℝ) ≤ 2 * witnessW0 d x ^ 2 - witnessW0 d x := by
      nlinarith [sq_nonneg (witnessW0 d x - 1 / 4)]
    linarith
  · push Not at hx
    have hr6 : Real.sqrt (1 + ‖x‖ ^ 2) < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [norm_nonneg x]
    have hexp6 : Real.exp (6 : ℝ) < 729 := by
      have h6 : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 6
      have hpow : Real.exp 1 ^ 6 < (3 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
      calc Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := h6
        _ < (3 : ℝ) ^ 6 := hpow
        _ = 729 := by norm_num
    have hw_ge : (10 : ℝ) ≤ witnessW0 d x := by
      rw [witnessW0_apply]
      have hexp_ge : (1 / 729 : ℝ) ≤ Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) := by
        have h1 : Real.exp (-6 : ℝ) ≤ Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (1 / 729 : ℝ) < Real.exp (-6 : ℝ) := by
          rw [Real.exp_neg, one_div]
          exact inv_strictAnti₀ (Real.exp_pos 6) hexp6
        exact h2.le.trans h1
      linarith
    have hquad : (190 : ℝ) ≤ 2 * witnessW0 d x ^ 2 - witnessW0 d x := by
      nlinarith [sq_nonneg (witnessW0 d x - 10)]
    have hmain : 0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := div_nonneg (sq_nonneg _) hs_pos.le
    have h3r : 3 / Real.sqrt (1 + ‖x‖ ^ 2) ≤ 3 := by
      rw [div_le_iff₀ hr_pos]
      linarith
    linarith

/-- Coercivity lower bound for the witness linearized operator:
`(1 / 5) * ‖toL2CLM u‖² ≤ ⟪L₀ u, u⟫_{L²}` for all `u ∈ H²(ℝᵈ)` (`d = 2, 3`). -/
theorem inner_linearizedOp_witness_ge {d : ℕ} (hd : d = 2 ∨ d = 3)
    (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    (1 / 5 : ℝ) * ‖TauCeti.LaplacianH2Space.toL2CLM u‖ ^ 2 ≤
      ⟪linearizedOp hd (isBackgroundPotential_witnessSigma0 d)
          (isUnperturbedPulse_witnessW0 d) u,
        TauCeti.LaplacianH2Space.toL2CLM u⟫_ℝ := by
  let hbg := isBackgroundPotential_witnessSigma0 d
  let hw0 := isUnperturbedPulse_witnessW0 d
  let L0u := linearizedOp hd hbg hw0 u
  let lapU := TauCeti.LaplacianH2Space.laplacianCLM u
  let valU := TauCeti.LaplacianH2Space.toL2CLM u
  let rem := L0u + lapU - (1 / 5 : ℝ) • valU
  have hrem_ae : (rem : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ (1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x - 1 / 5) *
        valU x := by
    have h1 := aeEq_of_aeEq_top (Lp.coeFn_sub (L0u + lapU) ((1 / 5 : ℝ) • valU))
    have h2 := aeEq_of_aeEq_top (Lp.coeFn_add L0u lapU)
    have h3 := aeEq_of_aeEq_top (Lp.coeFn_smul (1 / 5 : ℝ) valU)
    filter_upwards [h1, h2, h3, linearizedOp_ae hd hbg hw0 u] with x hx1 hx2 hx3 hL0
    rw [hx1, Pi.sub_apply, hx2, Pi.add_apply, hx3, Pi.smul_apply, smul_eq_mul, hL0]
    ring
  have hrem_nonneg : 0 ≤ ⟪rem, valU⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hrem_ae] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    have hcoeff : 0 ≤ 1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x - 1 / 5 :=
      sub_nonneg.mpr (witness_linearizedCoeff_ge hd x)
    have hmul : valU x *
        ((1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x - 1 / 5) *
          valU x) =
        (1 * (3 * witnessW0 d x ^ 2 - 2 * witnessW0 d x) + witnessSigma0 d x - 1 / 5) *
          valU x ^ 2 := by ring
    rw [hmul]
    exact mul_nonneg hcoeff (sq_nonneg _)
  have hid : ⟪L0u, valU⟫_ℝ =
      ⟪rem, valU⟫_ℝ + (-⟪lapU, valU⟫_ℝ) + (1 / 5 : ℝ) * ‖valU‖ ^ 2 := by
    have hrem_eq : ⟪rem, valU⟫_ℝ =
        ⟪L0u, valU⟫_ℝ + ⟪lapU, valU⟫_ℝ - (1 / 5 : ℝ) * ⟪valU, valU⟫_ℝ := by
      dsimp only [rem]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [hrem_eq, real_inner_self_eq_norm_sq]
    ring
  have hdir : 0 ≤ -⟪lapU, valU⟫_ℝ := neg_inner_laplacianCLM_toL2CLM_nonneg u
  linarith

/-- **Assumption 1.3 holds for the explicit witness**: for `d = 2` or `d = 3`, the linearized
operator `L₀` associated to `(witnessSigma0 d, witnessW0 d)` has trivial kernel. -/
theorem ker_linearizedOp_witness_eq_bot {d : ℕ} (hd : d = 2 ∨ d = 3) :
    LinearMap.ker (linearizedOp hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d)).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro u v huv
  change linearizedOp hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d) u =
    linearizedOp hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d) v at huv
  have hzero : linearizedOp hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hcoerc := inner_linearizedOp_witness_ge hd (u - v)
  rw [hzero, inner_zero_left] at hcoerc
  have hnorm_sq_nonneg : 0 ≤ ‖TauCeti.LaplacianH2Space.toL2CLM (u - v)‖ ^ 2 := sq_nonneg _
  have hnorm_sq_zero : ‖TauCeti.LaplacianH2Space.toL2CLM (u - v)‖ ^ 2 = 0 := by linarith
  have hval_zero : TauCeti.LaplacianH2Space.toL2CLM (u - v) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq_zero)
  exact sub_eq_zero.mp (TauCeti.LaplacianH2Space.toL2CLM_injective
    (hval_zero.trans (map_zero _).symm))

/-- Specialization of `ker_linearizedOp_witness_eq_bot` to dimension `d = 2`. -/
theorem ker_linearizedOp_witness_d2 :
    LinearMap.ker (linearizedOp (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
      (isBackgroundPotential_witnessSigma0 2)
      (isUnperturbedPulse_witnessW0 2)).toLinearMap = ⊥ :=
  ker_linearizedOp_witness_eq_bot (Or.inl rfl)

/-- Specialization of `ker_linearizedOp_witness_eq_bot` to dimension `d = 3`. -/
theorem ker_linearizedOp_witness_d3 :
    LinearMap.ker (linearizedOp (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
      (isBackgroundPotential_witnessSigma0 3)
      (isUnperturbedPulse_witnessW0 3)).toLinearMap = ⊥ :=
  ker_linearizedOp_witness_eq_bot (Or.inr rfl)

/-- **Joint consistency of Assumptions 1.1, 1.2, and 1.3** in dimensions `d = 2, 3`: there
exist parameters `δ, a > 0`, potentials `σ₀, σ₁ : ℝᵈ → ℝ`, and an unperturbed pulse `w₀`
satisfying all standing assumptions of Section 1 simultaneously. -/
theorem exists_assumptions_witness {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∃ (δ a : ℝ) (σ₀ w₀ σ₁ : ℝ^[d] → ℝ)
      (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀),
      IsPerturbationPotential σ₁ ∧
        LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥ :=
  ⟨1, 1, witnessSigma0 d, witnessW0 d, witnessSigma1 d,
    isBackgroundPotential_witnessSigma0 d, isUnperturbedPulse_witnessW0 d,
    isPerturbationPotential_witnessSigma1 d, ker_linearizedOp_witness_eq_bot hd⟩

end Assumption13

end Papers.arxiv_2412_16831

end
