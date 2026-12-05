module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Michael Herty, Alexander
   Kurganov, "Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
   Schemes", arXiv:2405.01929, https://arxiv.org/abs/2405.01929. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.TimeIntegration.CarryoverStrang
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Local Characteristic Decomposition Central-Upwind Schemes and Continuous Flux Globalization

Under standard Lean axioms, this module formalizes the continuous nonconservative balance-law
and flux-globalization foundations (Section 1), the one-dimensional second-order local
characteristic decomposition central-upwind (LCD-CU) numerical scheme (Section 2), and the
scalar-speed path-conservative central-upwind (PCCU) baseline reduction together with 3-stage
SSP-RK3 semi-discrete conservation (Section 5) from Chu, Herty, and Kurganov,
*Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind Schemes*
(`arXiv:2405.01929`).

## Main declarations

- **Section 1 — Nonconservative balance laws, equilibrium variables, and flux globalization**:
  `nonconsMatrix`, `hasDerivAt_comp_eq_jacobianMatrix_mulVec`,
  `deriv_comp_sub_mulVec_eq_nonconsMatrix_mulVec`, `IsNonconsBalanceSolution1D`,
  `IsConservationSolution1D`, `isNonconsBalanceSolution1D_zero_iff`,
  `exists_nonconsBalanceSolution1D_nonlinear_witness`,
  `steadyState_balance_iff_deriv_equilibrium_eq_zero`,
  `equilibrium_const_of_steadyState_balance`, `equilibrium_const_of_steadyState_balance_on`,
  `steadyState_balance_iff_equilibrium_const_of_isOpen`, `globalSource1D`, `globalFlux1D`,
  `globalFlux1D_shift`, `deriv_globalFlux1D_shift_eq`,
  `isNonconsBalanceSolution1D_iff_globalFlux1D`.
- **Section 2 — Arbitrary-arity `minmodList` and MUSCL reconstructions**:
  `minmodList`, `minmodList_pair`, `minmodList_triple`, `minmodList_map_neg`,
  `minmodList_map_mul_of_nonneg`, `abs_minmodList_le_of_mem`, `reconMinus`, `reconPlus`,
  `reconMinus_eq_genMinmodInterp_cellRightEdge`, `reconPlus_eq_genMinmodInterp_cellLeftEdge`,
  `reconPlus_add_reconMinus_half`, `reconMinus_affine`, `reconPlus_affine`,
  `reconMinus_apply_mem_Icc`, `reconPlus_apply_mem_Icc`.
- **Sections 2 & 5 — Desingularized LCD weights, LCD-CU flux, PCCU reduction, and SSP-RK3**:
  `charSpeedPlus`, `charSpeedMinus`, `lcdWeightP`, `lcdWeightM`, `lcdWeightQ`, `lcdDiagP`,
  `lcdDiagM`, `lcdDiagQ`, `lcdDiagP_add_lcdDiagM`,
  `lcdWeightQ_eq_zero_of_lamMinus_eq_zero_or_lamPlus_eq_zero`,
  `lcdWeightP_add_lcdWeightM_zero_of_neg`, `lcdCuFlux`, `lcdCuFlux_eq_upwind_diff`,
  `lcdCuFlux_eq_symm_cu`, `lcdCuFlux_self`, `lcdCuFlux_lcdDiag_scale`, `pccuWeightP`,
  `pccuWeightM`, `pccuWeightQ`, `pccuDiagP`, `pccuDiagM`, `pccuDiagQ`, `pccuFlux`,
  `lcdCuFlux_pccuDiag_eq_pccuFlux`, `pccuFlux_eq_hllStarFlux`, `lcdCuSemiDiscrete1D`,
  `shuOsherRK3_lcdCuSemiDiscrete1D_sum_eq`.

## Source correspondence

- `CHK.tex`, Section 1: Eq. `\label{1.1}`
  (`IsNonconsBalanceSolution1D`, `nonconsMatrix`), unnumbered steady-state equilibrium identity
  line 228 (`steadyState_balance_iff_deriv_equilibrium_eq_zero`,
  `equilibrium_const_of_steadyState_balance`), Eqs. `\label{1.4}`–`\label{1.5}` (`globalSource1D`,
  `globalFlux1D`, `globalFlux1D_shift`, `deriv_globalFlux1D_shift_eq`,
  `isNonconsBalanceSolution1D_iff_globalFlux1D`).
- `CHK.tex`, Section 2: Eq. `\label{2.1}`
  (`IsConservationSolution1D`), line 294 & Eq. `\label{2.3}` (`lcdCuSemiDiscrete1D`, `lcdCuFlux`),
  Eqs. `\label{2.3a}`–`\label{2.7b}` (`minmodList`, `reconMinus`, `reconPlus`),
  Eqs. `\label{2.7a}`–`\label{2.7}` and lines 352–366 (`charSpeedPlus`, `charSpeedMinus`,
  `lcdWeightP`, `lcdWeightM`, `lcdWeightQ`, `lcdDiagP`, `lcdDiagM`, `lcdDiagQ`),
  Remark `\label{rmk2.1}` & Eq. `\label{2.9}` (`lcdDiagP_add_lcdDiagM`, `lcdCuFlux_eq_upwind_diff`,
  `lcdCuFlux_eq_symm_cu`).
- `CHK.tex`, Section 5 (`\label{sec5}`, lines 521–532):
  `pccuWeightP`, `pccuWeightM`, `pccuWeightQ`, `pccuDiagP`, `pccuDiagM`, `pccuDiagQ`, `pccuFlux`,
  `lcdCuFlux_pccuDiag_eq_pccuFlux`, `pccuFlux_eq_hllStarFlux`,
  `shuOsherRK3_lcdCuSemiDiscrete1D_sum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. Nonconservative Balance Laws, Equilibrium Variables & Flux Globalization -/

section NonconservativeFoundations

/-- Nonconservative system matrix $\mathcal{A}(\bm{u}) = J_{\bm{F}}(\bm{u}) - B(\bm{u})$ combining
the coordinate Jacobian of the flux $\bm{F}$ and the nonconservative product matrix $B$. -/
noncomputable def nonconsMatrix {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  NumericalAnalysis.jacobianMatrix F u - B u

theorem nonconsMatrix_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    nonconsMatrix F B u = NumericalAnalysis.jacobianMatrix F u - B u := rfl

@[simp, grind =] theorem nonconsMatrix_apply {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i k : Fin d) :
    nonconsMatrix F B u i k = NumericalAnalysis.jacobianMatrix F u i k - B u i k := rfl

/-- When $B = 0$, `nonconsMatrix` reduces to `NumericalAnalysis.jacobianMatrix F u`. -/
@[simp, grind =] theorem nonconsMatrix_zero_right {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ) :
    nonconsMatrix F 0 u = NumericalAnalysis.jacobianMatrix F u := by simp [nonconsMatrix_def]

/-- Chain rule expressing the spatial derivative of a composite flux
$\xi \mapsto \bm{F}(\bm{u}(\xi))$ as matrix-vector multiplication by
`NumericalAnalysis.jacobianMatrix`. -/
theorem hasDerivAt_comp_eq_jacobianMatrix_mulVec {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {u : ℝ → (Fin d → ℝ)} {u' : Fin d → ℝ} {x : ℝ}
    (hF : HasFDerivAt F (fderiv ℝ F (u x)) (u x)) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun ξ ↦ F (u ξ)) (NumericalAnalysis.jacobianMatrix F (u x) *ᵥ u') x := by
  rw [NumericalAnalysis.jacobianMatrix_mulVec]; exact hF.comp_hasDerivAt x hu

/-- Quasilinear chain-rule identity rewriting $\bm{F}(\bm{u})_x - B(\bm{u})\,\bm{u}_x$ as
$\mathcal{A}(\bm{u})\,\bm{u}_x$ at any point of differentiability. -/
theorem deriv_comp_sub_mulVec_eq_nonconsMatrix_mulVec {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {u : ℝ → (Fin d → ℝ)} {x : ℝ}
    (hF : DifferentiableAt ℝ F (u x)) (hu : DifferentiableAt ℝ u x) :
    deriv (fun ξ ↦ F (u ξ)) x - B (u x) *ᵥ deriv u x =
      nonconsMatrix F B (u x) *ᵥ deriv u x := by
  rw [(hasDerivAt_comp_eq_jacobianMatrix_mulVec hF.hasFDerivAt hu.hasDerivAt).deriv,
    nonconsMatrix_def, Matrix.sub_mulVec]

/-- Classical PDE solution predicate on $\mathbb{R} \times \mathbb{R}$ for the 1-D nonconservative
hyperbolic system of balance laws
$\bm{U}_t + \bm{F}(\bm{U})_x = B(\bm{U})\,\bm{U}_x + \bm{S}(\bm{U})$. -/
def IsNonconsBalanceSolution1D {d : ℕ} (F S : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (U : ℝ → ℝ → (Fin d → ℝ)) : Prop :=
  ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
    deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x =
      B (U x t) *ᵥ deriv (fun ξ ↦ U ξ t) x + S (U x t)

theorem isNonconsBalanceSolution1D_def {d : ℕ} (F S : (Fin d → ℝ) → (Fin d → ℝ))
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (U : ℝ → ℝ → (Fin d → ℝ)) :
    IsNonconsBalanceSolution1D F S B U = ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x =
        B (U x t) *ᵥ deriv (fun ξ ↦ U ξ t) x + S (U x t) := rfl

@[simp, grind =] theorem isNonconsBalanceSolution1D_iff {d : ℕ} {F S : (Fin d → ℝ) → (Fin d → ℝ)}
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → ℝ → (Fin d → ℝ)} :
    IsNonconsBalanceSolution1D F S B U ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x =
        B (U x t) *ᵥ deriv (fun ξ ↦ U ξ t) x + S (U x t) := Iff.rfl

/-- Classical PDE solution predicate on $\mathbb{R} \times \mathbb{R}$ for the 1-D system of
conservation laws $\bm{U}_t + \bm{F}(\bm{U})_x = \bm{0}$. -/
def IsConservationSolution1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) : Prop :=
  ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
    DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
    deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = 0

theorem isConservationSolution1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) :
    IsConservationSolution1D F U = ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = 0 := rfl

@[simp, grind =] theorem isConservationSolution1D_iff {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} :
    IsConservationSolution1D F U ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ F (U ξ t)) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = 0 := Iff.rfl

/-- When $B = 0$ and $\bm{S} = 0$, `IsNonconsBalanceSolution1D` reduces to
`IsConservationSolution1D`. -/
theorem isNonconsBalanceSolution1D_zero_iff {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {U : ℝ → ℝ → (Fin d → ℝ)} :
    IsNonconsBalanceSolution1D F 0 0 U ↔ IsConservationSolution1D F U := by simp

private lemma mulVec_eq_zero_iff_of_isUnit_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) {v : Fin d → ℝ} : M *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ Matrix.mulVec_zero M⟩
  have hinv := congrArg (M⁻¹ *ᵥ ·) hv
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv

/-- When the steady-state residual factors as
$\bm{F}(\bm{U})_x - B(\bm{U})\,\bm{U}_x - \bm{S}(\bm{U}) = M(\bm{U})\,(\bm{E} \circ \bm{U})_x$
with invertible $M(\bm{U}(x))$ on $I$, the steady-state balance law holds on $I$ if and only if
the equilibrium variables $\bm{E} \circ \bm{U}$ have vanishing derivative on $I$. -/
theorem steadyState_balance_iff_deriv_equilibrium_eq_zero {d : ℕ} {I : Set ℝ}
    {F S E : (Fin d → ℝ) → (Fin d → ℝ)}
    {B M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → (Fin d → ℝ)}
    (hFactor : ∀ x ∈ I,
      deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = M (U x) *ᵥ deriv (E ∘ U) x)
    (hM : ∀ x ∈ I, IsUnit (M (U x)).det) :
    (∀ x ∈ I, deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = 0) ↔
      (∀ x ∈ I, deriv (E ∘ U) x = 0) :=
  ⟨fun hS x hx ↦ (mulVec_eq_zero_iff_of_isUnit_det (hM x hx)).mp (by rw [← hFactor x hx, hS x hx]),
    fun hZ x hx ↦ by rw [hFactor x hx, hZ x hx, Matrix.mulVec_zero]⟩

/-- On any convex set $I \subseteq \mathbb{R}$, if $\bm{E} \circ \bm{U}$ is differentiable at each
point of $I$ and the steady-state residual factors through an invertible matrix $M(\bm{U}(x))$,
then every steady-state solution has spatially constant equilibrium variables on $I$. -/
theorem equilibrium_const_of_steadyState_balance {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {F S E : (Fin d → ℝ) → (Fin d → ℝ)}
    {B M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → (Fin d → ℝ)}
    (hEU : ∀ x ∈ I, DifferentiableAt ℝ (E ∘ U) x)
    (hFactor : ∀ x ∈ I,
      deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = M (U x) *ᵥ deriv (E ∘ U) x)
    (hM : ∀ x ∈ I, IsUnit (M (U x)).det)
    (hSteady : ∀ x ∈ I, deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = 0) :
    ∀ x ∈ I, ∀ y ∈ I, E (U x) = E (U y) := by
  have hZero := (steadyState_balance_iff_deriv_equilibrium_eq_zero hFactor hM).mp hSteady
  intro x hx y hy
  have hbound : ‖(E ∘ U) y - (E ∘ U) x‖ ≤ 0 * ‖y - x‖ :=
    hI.norm_image_sub_le_of_norm_deriv_le hEU (fun z hz ↦ by rw [hZero z hz, norm_zero]) hx hy
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, eq_comm] at hbound

/-- `DifferentiableOn` / `derivWithin` formulation of steady-state equilibrium constancy on an
arbitrary convex set $I \subseteq \mathbb{R}$ (including closed intervals $[a, b]$). -/
theorem equilibrium_const_of_steadyState_balance_on {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {F S E : (Fin d → ℝ) → (Fin d → ℝ)}
    {B M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → (Fin d → ℝ)}
    (hEU : DifferentiableOn ℝ (E ∘ U) I)
    (hFactor : ∀ x ∈ I,
      derivWithin (F ∘ U) I x - B (U x) *ᵥ derivWithin U I x - S (U x) =
        M (U x) *ᵥ derivWithin (E ∘ U) I x)
    (hM : ∀ x ∈ I, IsUnit (M (U x)).det)
    (hSteady : ∀ x ∈ I, derivWithin (F ∘ U) I x - B (U x) *ᵥ derivWithin U I x - S (U x) = 0) :
    ∀ x ∈ I, ∀ y ∈ I, E (U x) = E (U y) := by
  refine fun x hx y hy ↦ hI.is_const_of_fderivWithin_eq_zero hEU (fun z hz ↦ ?_) hx hy
  have hEz : derivWithin (E ∘ U) I z = 0 :=
    (mulVec_eq_zero_iff_of_isUnit_det (hM z hz)).mp (by rw [← hFactor z hz, hSteady z hz])
  rw [← toSpanSingleton_derivWithin, hEz, ContinuousLinearMap.toSpanSingleton_zero]

/-- Full equivalence on any open convex spatial domain $I \subseteq \mathbb{R}$: the steady-state
balance law holds on $I$ if and only if the equilibrium variables $\bm{E}(\bm{U}(x))$ are
spatially constant across $I$. -/
theorem steadyState_balance_iff_equilibrium_const_of_isOpen {d : ℕ} {I : Set ℝ}
    (hI : Convex ℝ I) (hOpen : IsOpen I)
    {F S E : (Fin d → ℝ) → (Fin d → ℝ)}
    {B M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : ℝ → (Fin d → ℝ)}
    (hEU : DifferentiableOn ℝ (E ∘ U) I)
    (hFactor : ∀ x ∈ I,
      deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = M (U x) *ᵥ deriv (E ∘ U) x)
    (hM : ∀ x ∈ I, IsUnit (M (U x)).det) :
    (∀ x ∈ I, deriv (F ∘ U) x - B (U x) *ᵥ deriv U x - S (U x) = 0) ↔
      (∀ x ∈ I, ∀ y ∈ I, E (U x) = E (U y)) := by
  rw [steadyState_balance_iff_deriv_equilibrium_eq_zero hFactor hM]
  refine ⟨fun hZ x hx y hy ↦ hOpen.is_const_of_deriv_eq_zero hI.isPreconnected hEU hZ hx hy,
    fun hConst x hx ↦ ?_⟩
  have hev : (E ∘ U) =ᶠ[nhds x] fun _ ↦ E (U x) :=
    Filter.eventually_of_mem (hOpen.mem_nhds hx) fun y hy ↦ hConst y hy x hx
  rw [hev.deriv_eq, deriv_const]

/-- Continuous global source-plus-nonconservative integral
$\bm{W}(\bm{U})(x, t) = \int_{\widehat{x}}^x \bigl[B(\bm{U}(\xi, t))\,\bm{U}_\xi(\xi, t) +
\bm{S}(\bm{U}(\xi, t))\bigr]\,d\xi$ anchored at reference point `xHat`. -/
noncomputable def globalSource1D {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (S : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) : Fin d → ℝ :=
  ∫ ξ in xHat..x, (B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))

theorem globalSource1D_def {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (S : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) :
    globalSource1D xHat B S U x t =
      ∫ ξ in xHat..x, (B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t)) := rfl

@[simp] theorem globalSource1D_self {d : ℕ} (xHat : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (S : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) (t : ℝ) : globalSource1D xHat B S U xHat t = 0 := by
  simp [globalSource1D_def]

@[simp] theorem globalSource1D_zero {d : ℕ} (xHat : ℝ) (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) :
    globalSource1D xHat 0 0 U x t = 0 := by simp [globalSource1D_def]

/-- Continuous global flux $\bm{K}(\bm{U})(x, t) = \bm{F}(\bm{U}(x, t)) - \bm{W}(\bm{U})(x, t)$
incorporating both nonconservative products and source terms. -/
noncomputable def globalFlux1D {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (S : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) : Fin d → ℝ :=
  F (U x t) - globalSource1D xHat B S U x t

theorem globalFlux1D_def {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (S : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) :
    globalFlux1D xHat F B S U x t = F (U x t) - globalSource1D xHat B S U x t := rfl

@[simp, grind =] theorem globalFlux1D_apply {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (S : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) (i : Fin d) :
    globalFlux1D xHat F B S U x t i = F (U x t) i - globalSource1D xHat B S U x t i := rfl

@[simp] theorem globalFlux1D_self {d : ℕ} (xHat : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (S : (Fin d → ℝ) → (Fin d → ℝ)) (U : ℝ → ℝ → (Fin d → ℝ)) (t : ℝ) :
    globalFlux1D xHat F B S U xHat t = F (U xHat t) := by simp [globalFlux1D_def]

@[simp] theorem globalFlux1D_zero_source {d : ℕ} (xHat : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) (x t : ℝ) :
    globalFlux1D xHat F 0 0 U x t = F (U x t) := by simp [globalFlux1D_def]

/-- Fundamental theorem of calculus for `globalSource1D`: when the source-plus-nonconservative
integrand is continuous in space at time `t`, the spatial derivative of `globalSource1D` at `x`
recovers $B(\bm{U}(x, t))\,\bm{U}_x(x, t) + \bm{S}(\bm{U}(x, t))$. -/
theorem hasDerivAt_globalSource1D {d : ℕ} (xHat : ℝ)
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} {t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) (x : ℝ) :
    HasDerivAt (fun ξ ↦ globalSource1D xHat B S U ξ t)
      (B (U x t) *ᵥ deriv (fun s ↦ U s t) x + S (U x t)) x :=
  intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable xHat x)
    (hCont.stronglyMeasurableAtFilter _ _) hCont.continuousAt

/-- Changing the reference point from `xHat₁` to `xHat₂` shifts `globalSource1D` by the spatially
constant vector `globalSource1D xHat₂ B S U xHat₁ t`. -/
theorem globalSource1D_shift {d : ℕ} (xHat₁ xHat₂ : ℝ)
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} {t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) (x : ℝ) :
    globalSource1D xHat₂ B S U x t =
      globalSource1D xHat₂ B S U xHat₁ t + globalSource1D xHat₁ B S U x t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable xHat₂ xHat₁) (hCont.intervalIntegrable xHat₁ x)).symm

/-- Changing the reference point from `xHat₁` to `xHat₂` shifts `globalFlux1D` by the spatially
constant vector `globalSource1D xHat₁ B S U xHat₂ t` independent of `x`. -/
theorem globalFlux1D_shift {d : ℕ} (xHat₁ xHat₂ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} {t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) (x : ℝ) :
    globalFlux1D xHat₂ F B S U x t =
      globalFlux1D xHat₁ F B S U x t + globalSource1D xHat₁ B S U xHat₂ t := by
  have hsymm : globalSource1D xHat₂ B S U xHat₁ t = -globalSource1D xHat₁ B S U xHat₂ t :=
    intervalIntegral.integral_symm xHat₁ xHat₂
  rw [globalFlux1D_def, globalSource1D_shift xHat₁ xHat₂ hCont x, hsymm, globalFlux1D_def]; abel

/-- Reference-point shift invariance of spatial differentiability for `globalFlux1D`. -/
theorem differentiableAt_globalFlux1D_shift_iff {d : ℕ} (xHat₁ xHat₂ : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} {t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) (x : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ globalFlux1D xHat₂ F B S U ξ t) x ↔
      DifferentiableAt ℝ (fun ξ ↦ globalFlux1D xHat₁ F B S U ξ t) x := by
  simp_rw [globalFlux1D_shift xHat₁ xHat₂ F hCont]
  exact differentiableAt_add_const_iff (globalSource1D xHat₁ B S U xHat₂ t)

/-- Reference-point shift invariance of the spatial derivative of `globalFlux1D`: the choice of
reference point `xHat` does not affect $\bm{K}(\bm{U})_x$. -/
theorem deriv_globalFlux1D_shift_eq {d : ℕ} (xHat₁ xHat₂ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : ℝ → ℝ → (Fin d → ℝ)} {t : ℝ}
    (hCont : Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) (x : ℝ) :
    deriv (fun ξ ↦ globalFlux1D xHat₂ F B S U ξ t) x =
      deriv (fun ξ ↦ globalFlux1D xHat₁ F B S U ξ t) x := by
  simp_rw [globalFlux1D_shift xHat₁ xHat₂ F hCont]
  exact deriv_add_const (globalSource1D xHat₁ B S U xHat₂ t)

/-- Exact continuous equivalence between the nonconservative balance law
$\bm{U}_t + \bm{F}(\bm{U})_x = B(\bm{U})\,\bm{U}_x + \bm{S}(\bm{U})$ and the quasi-conservative
global-flux system $\bm{U}_t + \bm{K}(\bm{U})_x = \bm{0}$ whenever the source-plus-nonconservative
integrand is spatially continuous at each time `t`. -/
theorem isNonconsBalanceSolution1D_iff_globalFlux1D {d : ℕ} (xHat : ℝ)
    {F S : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {U : ℝ → ℝ → (Fin d → ℝ)}
    (hCont : ∀ t : ℝ,
      Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) :
    IsNonconsBalanceSolution1D F S B U ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧ DifferentiableAt ℝ (fun ξ ↦ U ξ t) x ∧
      DifferentiableAt ℝ (fun ξ ↦ globalFlux1D xHat F B S U ξ t) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ globalFlux1D xHat F B S U ξ t) x = 0 := by
  rw [isNonconsBalanceSolution1D_iff]
  refine ⟨fun hSol x t ↦ ?_, fun hGlobal x t ↦ ?_⟩
  · obtain ⟨hUt, hUx, hFUx, hEq⟩ := hSol x t
    have hK : HasDerivAt (fun ξ ↦ globalFlux1D xHat F B S U ξ t)
        (deriv (fun ξ ↦ F (U ξ t)) x -
          (B (U x t) *ᵥ deriv (fun s ↦ U s t) x + S (U x t))) x :=
      hFUx.hasDerivAt.sub (hasDerivAt_globalSource1D xHat (hCont t) x)
    refine ⟨hUt, hUx, hK.differentiableAt, ?_⟩
    rw [hK.deriv, ← add_sub_assoc, hEq, sub_self]
  · obtain ⟨hUt, hUx, hKx, hEq⟩ := hGlobal x t
    have hFU_eq : (fun ξ ↦ F (U ξ t)) =
        fun ξ ↦ globalFlux1D xHat F B S U ξ t + globalSource1D xHat B S U ξ t := by
      ext ξ i; simp [globalFlux1D_def]
    have hFU : HasDerivAt (fun ξ ↦ F (U ξ t))
        (deriv (fun ξ ↦ globalFlux1D xHat F B S U ξ t) x +
          (B (U x t) *ᵥ deriv (fun s ↦ U s t) x + S (U x t))) x := by
      rw [hFU_eq]
      exact hKx.hasDerivAt.add (hasDerivAt_globalSource1D xHat (hCont t) x)
    refine ⟨hUt, hUx, hFU.differentiableAt, ?_⟩
    rw [hFU.deriv, ← add_assoc, hEq, zero_add]

/-- Specialization of `isNonconsBalanceSolution1D_iff_globalFlux1D` when spatial differentiability
of `U` is given globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem isNonconsBalanceSolution1D_iff_globalFlux1D_of_differentiableAt {d : ℕ} (xHat : ℝ)
    {F S : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {U : ℝ → ℝ → (Fin d → ℝ)} (hUx : ∀ x t : ℝ, DifferentiableAt ℝ (fun ξ ↦ U ξ t) x)
    (hCont : ∀ t : ℝ,
      Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) :
    IsNonconsBalanceSolution1D F S B U ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ U x τ) t ∧
      DifferentiableAt ℝ (fun ξ ↦ globalFlux1D xHat F B S U ξ t) x ∧
      deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ globalFlux1D xHat F B S U ξ t) x = 0 := by
  rw [isNonconsBalanceSolution1D_iff_globalFlux1D xHat hCont]
  exact ⟨fun h x t ↦ ⟨(h x t).1, (h x t).2.2.1, (h x t).2.2.2⟩,
    fun h x t ↦ ⟨(h x t).1, hUx x t, (h x t).2.1, (h x t).2.2⟩⟩

/-- Non-vacuity witness on `Fin 2 → ℝ`: a genuinely nonlinear flux $F(u) = (u_0^2/2, u_1^2/2)$,
state-dependent nonconservative matrix $B(u) = \mathrm{diag}(u_0, u_1) \ne 0$, nonzero source
$S(u) = (1, -1)$, and non-constant profile $U(x, t) = (x + t, x - t)$ jointly satisfying
`IsNonconsBalanceSolution1D` and the continuous global-flux hypotheses. -/
theorem exists_nonconsBalanceSolution1D_nonlinear_witness :
    ∃ (F S : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (U : ℝ → ℝ → (Fin 2 → ℝ)),
      B ≠ 0 ∧ S ≠ 0 ∧ (∀ t : ℝ, U 0 t ≠ U 1 t) ∧
      (∀ t : ℝ, Continuous (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t))) ∧
      IsNonconsBalanceSolution1D F S B U := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i ↦ u i ^ 2 / 2
  let S : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ i ↦ if i = 0 then 1 else -1
  let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Matrix.diagonal u
  let U : ℝ → ℝ → (Fin 2 → ℝ) := fun x t i ↦ if i = 0 then x + t else x - t
  have hUx : ∀ ξ t : ℝ, HasDerivAt (fun s ↦ U s t) (fun _ ↦ 1) ξ := fun ξ t ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [U] using (hasDerivAt_id ξ).add_const t
      · simpa [U] using (hasDerivAt_id ξ).sub_const t
  have hFUx : ∀ x t : ℝ, HasDerivAt (fun ξ ↦ F (U ξ t)) (U x t) x := fun x t ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [F, U] using
          ((((hasDerivAt_id x).add_const t).pow 2).div_const 2).congr_deriv (by dsimp; ring)
      · simpa [F, U] using
          ((((hasDerivAt_id x).sub_const t).pow 2).div_const 2).congr_deriv (by dsimp; ring)
  have hUt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ U x τ) (S 0) t := fun x t ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa [U, S] using (hasDerivAt_id t).const_add x
      · have hsub : HasDerivAt (fun τ : ℝ ↦ x - τ) (0 - 1) t :=
          (hasDerivAt_const t x).sub (hasDerivAt_id t)
        simpa [U, S] using hsub
  refine ⟨F, S, B, U,
    fun h ↦ by have h1 := congrFun (congrFun (congrFun h (fun _ ↦ 1)) 0) 0; simp [B] at h1,
    fun h ↦ by have h1 := congrFun (congrFun h 0) 0; simp [S] at h1,
    fun t h ↦ by have h1 := congrFun h 0; simp [U] at h1, fun t ↦ ?_, ?_⟩
  · have hsimp : (fun ξ ↦ B (U ξ t) *ᵥ deriv (fun s ↦ U s t) ξ + S (U ξ t)) =
        fun ξ i ↦ U ξ t i + S 0 i := by
      ext ξ i; rw [(hUx ξ t).deriv]; simp [B, S, Matrix.mulVec_diagonal]
    rw [hsimp]; refine continuous_pi fun i ↦ ?_; fin_cases i <;> dsimp [U, S] <;> fun_prop
  · rw [isNonconsBalanceSolution1D_iff]; intro x t
    refine ⟨(hUt x t).differentiableAt, (hUx x t).differentiableAt,
      (hFUx x t).differentiableAt, ?_⟩
    rw [(hUt x t).deriv, (hFUx x t).deriv, (hUx x t).deriv]
    ext i; fin_cases i <;> simp [B, U, S, Matrix.mulVec_diagonal] <;> ring

end NonconservativeFoundations

/-! ### 2. Arbitrary-Arity Minmod & Interface MUSCL Reconstructions -/

section MinmodAndMusclReconstruction

private lemma foldl_min_mem (z : ℝ) (zs : List ℝ) : zs.foldl min z ∈ z :: zs := by
  induction zs generalizing z with
  | nil => simp
  | cons w ws ih =>
    dsimp only [List.foldl_cons]
    rcases min_choice z w with h | h <;> rw [h]
    · rcases List.mem_cons.mp (ih z) with h0 | hmem
      · rw [h0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (List.mem_cons_of_mem w hmem)
    · exact List.mem_cons_of_mem z (ih w)

private lemma foldl_min_le_of_mem (z : ℝ) (zs : List ℝ) {y : ℝ} (hy : y ∈ z :: zs) :
    zs.foldl min z ≤ y := by
  induction zs generalizing z y with
  | nil => rcases List.mem_singleton.mp hy with rfl; exact le_rfl
  | cons w ws ih =>
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with hyz | hmem
    · rw [hyz]; exact (ih (min z w) List.mem_cons_self).trans (min_le_left z w)
    · rcases List.mem_cons.mp hmem with hyw | hmem'
      · rw [hyw]; exact (ih (min z w) List.mem_cons_self).trans (min_le_right z w)
      · exact ih (min z w) (List.mem_cons_of_mem _ hmem')

private lemma foldl_max_mem (z : ℝ) (zs : List ℝ) : zs.foldl max z ∈ z :: zs := by
  induction zs generalizing z with
  | nil => simp
  | cons w ws ih =>
    dsimp only [List.foldl_cons]
    rcases max_choice z w with h | h <;> rw [h]
    · rcases List.mem_cons.mp (ih z) with h0 | hmem
      · rw [h0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (List.mem_cons_of_mem w hmem)
    · exact List.mem_cons_of_mem z (ih w)

private lemma le_foldl_max_of_mem (z : ℝ) (zs : List ℝ) {y : ℝ} (hy : y ∈ z :: zs) :
    y ≤ zs.foldl max z := by
  induction zs generalizing z y with
  | nil => rcases List.mem_singleton.mp hy with rfl; exact le_rfl
  | cons w ws ih =>
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with hyz | hmem
    · rw [hyz]; exact (le_max_left z w).trans (ih (max z w) List.mem_cons_self)
    · rcases List.mem_cons.mp hmem with hyw | hmem'
      · rw [hyw]; exact (le_max_right z w).trans (ih (max z w) List.mem_cons_self)
      · exact ih (max z w) (List.mem_cons_of_mem _ hmem')

private lemma foldl_min_map_neg (z : ℝ) (zs : List ℝ) :
    (zs.map (- ·)).foldl min (-z) = -(zs.foldl max z) := by
  induction zs generalizing z with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.foldl_cons, min_neg_neg, ih (max z w)]

private lemma foldl_max_map_neg (z : ℝ) (zs : List ℝ) :
    (zs.map (- ·)).foldl max (-z) = -(zs.foldl min z) := by
  induction zs generalizing z with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.foldl_cons, max_neg_neg, ih (min z w)]

private lemma foldl_min_map_mul {c : ℝ} (hc : 0 ≤ c) (z : ℝ) (zs : List ℝ) :
    (zs.map (c * ·)).foldl min (c * z) = c * zs.foldl min z := by
  induction zs generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons, ← mul_min_of_nonneg _ _ hc, ih (min z w)]

private lemma foldl_max_map_mul {c : ℝ} (hc : 0 ≤ c) (z : ℝ) (zs : List ℝ) :
    (zs.map (c * ·)).foldl max (c * z) = c * zs.foldl max z := by
  induction zs generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons, ← mul_max_of_nonneg _ _ hc, ih (max z w)]

/-- Arbitrary-arity `minmod` limiter on a list of real arguments: returns $\min_{z \in l} z$ when
$l$ is nonempty and every entry is strictly positive, $\max_{z \in l} z$ when $l$ is nonempty and
every entry is strictly negative, and $0$ otherwise. -/
noncomputable def minmodList (l : List ℝ) : ℝ :=
  if l ≠ [] ∧ ∀ z ∈ l, 0 < z then match l with | [] => 0 | z :: zs => zs.foldl min z
  else if l ≠ [] ∧ ∀ z ∈ l, z < 0 then match l with | [] => 0 | z :: zs => zs.foldl max z
  else 0

theorem minmodList_def (l : List ℝ) :
    minmodList l =
      if l ≠ [] ∧ ∀ z ∈ l, 0 < z then match l with | [] => 0 | z :: zs => zs.foldl min z
      else if l ≠ [] ∧ ∀ z ∈ l, z < 0 then match l with | [] => 0 | z :: zs => zs.foldl max z
      else 0 := rfl

@[simp, grind =] theorem minmodList_nil : minmodList [] = 0 := by simp [minmodList_def]

@[simp, grind =] theorem minmodList_singleton (a : ℝ) : minmodList [a] = a := by
  rw [minmodList_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, not_lt.mpr ha.le]
  · simp
  · simp [ha]

/-- On two arguments, `minmodList [a, b]` coincides with `NumericalAnalysis.FiniteVolume.minmod`. -/
@[simp, grind =] theorem minmodList_pair (a b : ℝ) :
    minmodList [a, b] = NumericalAnalysis.FiniteVolume.minmod a b := by
  rw [minmodList_def, NumericalAnalysis.FiniteVolume.minmod_def]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and, List.foldl_cons, List.foldl_nil]

/-- On three arguments, `minmodList [a, b, c]` coincides with
`NumericalAnalysis.FiniteVolume.minmod3`. -/
@[simp, grind =] theorem minmodList_triple (a b c : ℝ) :
    minmodList [a, b, c] = NumericalAnalysis.FiniteVolume.minmod3 a b c := by
  rw [minmodList_def, NumericalAnalysis.FiniteVolume.minmod3_eq_ite]
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and, List.foldl_cons, List.foldl_nil, min_assoc, max_assoc]

/-- Any list containing `0` is mapped to `0` by `minmodList`. -/
theorem minmodList_eq_zero_of_zero_mem {l : List ℝ} (h0 : (0 : ℝ) ∈ l) : minmodList l = 0 := by
  rw [minmodList_def]
  have hp : ¬ (l ≠ [] ∧ ∀ z ∈ l, 0 < z) := fun h ↦ (lt_irrefl 0) (h.2 0 h0)
  have hn : ¬ (l ≠ [] ∧ ∀ z ∈ l, z < 0) := fun h ↦ (lt_irrefl 0) (h.2 0 h0)
  simp [hp, hn]

/-- Oddness of `minmodList` under elementwise negation. -/
theorem minmodList_map_neg (l : List ℝ) : minmodList (l.map (- ·)) = -minmodList l := by
  cases l with
  | nil => simp
  | cons z zs =>
    have hpos : ((-z :: zs.map (- ·)) ≠ [] ∧ ∀ y ∈ -z :: zs.map (- ·), 0 < y) ↔
        (z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, x < 0) := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      change (∀ y ∈ (z :: zs).map (- ·), 0 < y) ↔ _; simp only [List.mem_map]
      exact ⟨fun h x hx ↦ neg_pos.mp (h (-x) ⟨x, hx, rfl⟩),
        fun h y ⟨x, hx, hy⟩ ↦ hy ▸ neg_pos.mpr (h x hx)⟩
    have hneg : ((-z :: zs.map (- ·)) ≠ [] ∧ ∀ y ∈ -z :: zs.map (- ·), y < 0) ↔
        (z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, 0 < x) := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      change (∀ y ∈ (z :: zs).map (- ·), y < 0) ↔ _; simp only [List.mem_map]
      exact ⟨fun h x hx ↦ neg_lt_zero.mp (h (-x) ⟨x, hx, rfl⟩),
        fun h y ⟨x, hx, hy⟩ ↦ hy ▸ neg_lt_zero.mpr (h x hx)⟩
    rw [List.map_cons, minmodList_def, minmodList_def]
    split_ifs <;> first
      | exact foldl_min_map_neg z zs
      | exact foldl_max_map_neg z zs
      | exact neg_zero.symm
      | (exfalso
         have hcontra : ∀ (hp : z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, 0 < x)
             (hn : z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, x < 0), False := fun hp hn ↦
           not_lt.mpr (hp.2 z List.mem_cons_self).le (hn.2 z List.mem_cons_self)
         tauto)

/-- Positive homogeneity of `minmodList`: scaling every list entry by $c \ge 0$ scales the result
by $c$. -/
theorem minmodList_map_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (l : List ℝ) :
    minmodList (l.map (c * ·)) = c * minmodList l := by
  cases l with
  | nil => simp
  | cons z zs =>
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_mul]; exact minmodList_eq_zero_of_zero_mem (by simp)
    · have hpos : ((c * z :: zs.map (c * ·)) ≠ [] ∧ ∀ y ∈ c * z :: zs.map (c * ·), 0 < y) ↔
          (z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, 0 < x) := by
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        change (∀ y ∈ (z :: zs).map (c * ·), 0 < y) ↔ _; simp only [List.mem_map]
        exact ⟨fun h x hx ↦ (mul_pos_iff_of_pos_left hcpos).mp (h (c * x) ⟨x, hx, rfl⟩),
          fun h y ⟨x, hx, hy⟩ ↦ hy ▸ mul_pos hcpos (h x hx)⟩
      have hneg : ((c * z :: zs.map (c * ·)) ≠ [] ∧ ∀ y ∈ c * z :: zs.map (c * ·), y < 0) ↔
          (z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, x < 0) := by
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        change (∀ y ∈ (z :: zs).map (c * ·), y < 0) ↔ _; simp only [List.mem_map]
        exact ⟨fun h x hx ↦ neg_of_mul_neg_right (h (c * x) ⟨x, hx, rfl⟩) hc,
          fun h y ⟨x, hx, hy⟩ ↦ hy ▸ mul_neg_of_pos_of_neg hcpos (h x hx)⟩
      rw [List.map_cons, minmodList_def, minmodList_def]
      split_ifs <;> first
        | exact foldl_min_map_mul hc z zs
        | exact foldl_max_map_mul hc z zs
        | exact (mul_zero c).symm
        | tauto

/-- Strict positivity of `minmodList` on nonempty strictly positive lists. -/
theorem minmodList_pos_of_forall_pos {l : List ℝ} (hne : l ≠ []) (hpos : ∀ z ∈ l, 0 < z) :
    0 < minmodList l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons z zs =>
    rw [minmodList_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hpos⟩ h]
    exact hpos _ (foldl_min_mem z zs)

/-- Strict negativity of `minmodList` on nonempty strictly negative lists. -/
theorem minmodList_neg_of_forall_neg {l : List ℝ} (hne : l ≠ []) (hneg : ∀ z ∈ l, z < 0) :
    minmodList l < 0 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons z zs =>
    have hnp : ¬ (z :: zs ≠ [] ∧ ∀ x ∈ z :: zs, 0 < x) := fun h ↦
      not_lt.mpr (h.2 z List.mem_cons_self).le (hneg z List.mem_cons_self)
    rw [minmodList_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnp,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne, hneg⟩ h]
    exact hneg _ (foldl_max_mem z zs)

/-- Nonnegativity preservation of `minmodList` when all entries are nonnegative. -/
theorem minmodList_nonneg_of_forall_nonneg {l : List ℝ} (h : ∀ z ∈ l, 0 ≤ z) :
    0 ≤ minmodList l := by
  cases l with
  | nil => simp
  | cons z zs =>
    rw [minmodList_def]; split_ifs with hp hn
    · exact (hp.2 _ (foldl_min_mem z zs)).le
    · exact absurd (hn.2 z List.mem_cons_self) (not_lt.mpr (h z List.mem_cons_self))
    · exact le_rfl

/-- Nonpositivity preservation of `minmodList` when all entries are nonpositive. -/
theorem minmodList_nonpos_of_forall_nonpos {l : List ℝ} (h : ∀ z ∈ l, z ≤ 0) :
    minmodList l ≤ 0 := by
  cases l with
  | nil => simp
  | cons z zs =>
    rw [minmodList_def]; split_ifs with hp hn
    · exact absurd (hp.2 z List.mem_cons_self) (not_lt.mpr (h z List.mem_cons_self))
    · exact (hn.2 _ (foldl_max_mem z zs)).le
    · exact le_rfl

/-- Contraction bound for `minmodList`: its magnitude never exceeds $|z|$ for any $z \in l$. -/
theorem abs_minmodList_le_of_mem {l : List ℝ} {z : ℝ} (hz : z ∈ l) : |minmodList l| ≤ |z| := by
  cases l with
  | nil => cases hz
  | cons w ws =>
    rw [minmodList_def]; split_ifs with hp hn
    · rw [abs_of_pos (hp.2 _ (foldl_min_mem w ws)), abs_of_pos (hp.2 z hz)]
      exact foldl_min_le_of_mem w ws hz
    · rw [abs_of_neg (hn.2 _ (foldl_max_mem w ws)), abs_of_neg (hn.2 z hz), neg_le_neg_iff]
      exact le_foldl_max_of_mem w ws hz
    · rw [abs_zero]; exact abs_nonneg z

/-- Left-sided MUSCL interface reconstruction $\bm{U}^-_{j+1/2}$ from cell $C_j$ using the
componentwise generalized $\theta$-minmod limiter on $(\overline{\bm{U}}_{j-1}, \overline{\bm{U}}_j,
\overline{\bm{U}}_{j+1})$. -/
noncomputable def reconMinus {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  NumericalAnalysis.FiniteVolume.piGenMusclRightMinus θ (Ubar (j - 1)) (Ubar j) (Ubar (j + 1))

/-- Right-sided MUSCL interface reconstruction $\bm{U}^+_{j+1/2}$ from cell $C_{j+1}$ using the
componentwise generalized $\theta$-minmod limiter on $(\overline{\bm{U}}_j, \overline{\bm{U}}_{j+1},
\overline{\bm{U}}_{j+2})$. -/
noncomputable def reconPlus {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  NumericalAnalysis.FiniteVolume.piGenMusclLeftPlus θ (Ubar j) (Ubar (j + 1)) (Ubar (j + 2))

theorem reconMinus_def {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    reconMinus θ Ubar j = NumericalAnalysis.FiniteVolume.piGenMusclRightMinus θ
      (Ubar (j - 1)) (Ubar j) (Ubar (j + 1)) := rfl

theorem reconPlus_def {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    reconPlus θ Ubar j = NumericalAnalysis.FiniteVolume.piGenMusclLeftPlus θ
      (Ubar j) (Ubar (j + 1)) (Ubar (j + 2)) := rfl

@[simp, grind =] theorem reconMinus_apply {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ)
    (i : Fin d) : reconMinus θ Ubar j i = NumericalAnalysis.FiniteVolume.genMusclRightMinus θ
      (Ubar (j - 1) i) (Ubar j i) (Ubar (j + 1) i) := rfl

@[simp, grind =] theorem reconPlus_apply {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ)
    (i : Fin d) : reconPlus θ Ubar j i = NumericalAnalysis.FiniteVolume.genMusclLeftPlus θ
      (Ubar j i) (Ubar (j + 1) i) (Ubar (j + 2) i) := rfl

/-- Evaluating the piecewise-linear cell-$j$ interpolant `genMinmodInterp` at the right cell
interface `cellRightEdge dx j` ($x_{j+1/2}$) recovers `reconMinus` for $\Delta x > 0$. -/
theorem reconMinus_eq_genMinmodInterp_cellRightEdge {d : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconMinus θ Ubar j i = NumericalAnalysis.FiniteVolume.genMinmodInterp θ dx
      (Ubar (j - 1) i) (Ubar j i) (Ubar (j + 1) i)
      (NumericalAnalysis.FiniteVolume.cellCenter dx j)
      (NumericalAnalysis.FiniteVolume.cellRightEdge dx j) :=
  (NumericalAnalysis.FiniteVolume.genMinmodInterp_cellRightEdge hdx θ
    (Ubar (j - 1) i) (Ubar j i) (Ubar (j + 1) i) j).symm

/-- Evaluating the piecewise-linear cell-$(j+1)$ interpolant `genMinmodInterp` at the left cell
interface `cellLeftEdge dx (j + 1)` ($x_{j+1/2}$) recovers `reconPlus` for $\Delta x > 0$. -/
theorem reconPlus_eq_genMinmodInterp_cellLeftEdge {d : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconPlus θ Ubar j i = NumericalAnalysis.FiniteVolume.genMinmodInterp θ dx
      (Ubar j i) (Ubar (j + 1) i) (Ubar (j + 2) i)
      (NumericalAnalysis.FiniteVolume.cellCenter dx (j + 1))
      (NumericalAnalysis.FiniteVolume.cellLeftEdge dx (j + 1)) :=
  (NumericalAnalysis.FiniteVolume.genMinmodInterp_cellLeftEdge hdx θ
    (Ubar j i) (Ubar (j + 1) i) (Ubar (j + 2) i) (j + 1)).symm

/-- Cell-average conservation for interface MUSCL point values across cell $C_j$: the average of
$\bm{U}^+_{j-1/2}$ (`reconPlus θ Ubar (j - 1)`) and $\bm{U}^-_{j+1/2}$ (`reconMinus θ Ubar j`)
equals $\overline{\bm{U}}_j$. -/
theorem reconPlus_add_reconMinus_half {d : ℕ} (θ : ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    (1 / 2 : ℝ) • (reconPlus θ Ubar (j - 1) + reconMinus θ Ubar j) = Ubar j := by
  ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, reconPlus_apply, reconMinus_apply]
  have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
  have hj2 : j - 1 + 2 = j + 1 := by omega
  rw [hj1, hj2]
  linarith [NumericalAnalysis.FiniteVolume.genMusclLeftPlus_add_genMusclRightMinus_div_two θ
    (Ubar (j - 1) i) (Ubar j i) (Ubar (j + 1) i)]

@[simp] theorem reconMinus_const {d : ℕ} (θ : ℝ) (u : Fin d → ℝ) (j : ℤ) :
    reconMinus θ (fun _ ↦ u) j = u := by ext i; simp

@[simp] theorem reconPlus_const {d : ℕ} (θ : ℝ) (u : Fin d → ℝ) (j : ℤ) :
    reconPlus θ (fun _ ↦ u) j = u := by ext i; simp

/-- Second-order exactness of `reconMinus` on affine grid profiles $k \mapsto \bm{a} + k\,\bm{s}$
whenever $1 \le \theta$. -/
theorem reconMinus_affine {d : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (a s : Fin d → ℝ) (j : ℤ) :
    reconMinus θ (fun k : ℤ ↦ a + (k : ℝ) • s) j = a + ((j : ℝ) + 1 / 2) • s := by
  ext i
  simp only [reconMinus_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_add, Int.cast_one]
  rw [show a i + ((j : ℝ) - 1) * s i = (a i + (j : ℝ) * s i) - s i by ring,
    show a i + ((j : ℝ) + 1) * s i = (a i + (j : ℝ) * s i) + s i by ring,
    NumericalAnalysis.FiniteVolume.genMusclRightMinus_affine hθ]; ring

/-- Second-order exactness of `reconPlus` on affine grid profiles $k \mapsto \bm{a} + k\,\bm{s}$
whenever $1 \le \theta$. -/
theorem reconPlus_affine {d : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (a s : Fin d → ℝ) (j : ℤ) :
    reconPlus θ (fun k : ℤ ↦ a + (k : ℝ) • s) j = a + ((j : ℝ) + 1 / 2) • s := by
  ext i
  simp only [reconPlus_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_one, Int.cast_ofNat]
  rw [show a i + (j : ℝ) * s i = (a i + ((j : ℝ) + 1) * s i) - s i by ring,
    show a i + ((j : ℝ) + 2) * s i = (a i + ((j : ℝ) + 1) * s i) + s i by ring,
    NumericalAnalysis.FiniteVolume.genMusclLeftPlus_affine hθ]; ring

/-- Componentwise invariant-interval bound for `reconMinus`: when $0 \le \theta \le 2$, each
component of $\bm{U}^-_{j+1/2}$ lies between $\overline{U}_{j,i}$ and $\overline{U}_{j+1,i}$. -/
theorem reconMinus_apply_mem_Icc {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconMinus θ Ubar j i ∈ Set.Icc (min (Ubar j i) (Ubar (j + 1) i))
      (max (Ubar j i) (Ubar (j + 1) i)) :=
  NumericalAnalysis.FiniteVolume.genMusclRightMinus_mem_Icc hθ0 hθ2
    (Ubar (j - 1) i) (Ubar j i) (Ubar (j + 1) i)

/-- Componentwise invariant-interval bound for `reconPlus`: when $0 \le \theta \le 2$, each
component of $\bm{U}^+_{j+1/2}$ lies between $\overline{U}_{j,i}$ and $\overline{U}_{j+1,i}$. -/
theorem reconPlus_apply_mem_Icc {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconPlus θ Ubar j i ∈ Set.Icc (min (Ubar j i) (Ubar (j + 1) i))
      (max (Ubar j i) (Ubar (j + 1) i)) :=
  NumericalAnalysis.FiniteVolume.genMusclLeftPlus_mem_Icc hθ0 hθ2
    (Ubar j i) (Ubar (j + 1) i) (Ubar (j + 2) i)

/-- Specialization of `reconMinus_apply_mem_Icc` and `reconPlus_apply_mem_Icc` to
$\theta \in [1, 2]$. -/
theorem recon_apply_mem_Icc_of_mem_Icc {d : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc 1 2)
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) (i : Fin d) :
    reconMinus θ Ubar j i ∈ Set.Icc (min (Ubar j i) (Ubar (j + 1) i))
        (max (Ubar j i) (Ubar (j + 1) i)) ∧
      reconPlus θ Ubar j i ∈ Set.Icc (min (Ubar j i) (Ubar (j + 1) i))
        (max (Ubar j i) (Ubar (j + 1) i)) :=
  ⟨reconMinus_apply_mem_Icc (zero_le_one.trans hθ.1) hθ.2 Ubar j i,
    reconPlus_apply_mem_Icc (zero_le_one.trans hθ.1) hθ.2 Ubar j i⟩

end MinmodAndMusclReconstruction

/-! ### 3. Characteristic Speeds, Desingularized LCD Weights, LCD-CU Flux & PCCU Reduction -/

section CharacteristicWeightsAndFlux

/-- Nonnegative right-going one-sided characteristic speed
$\lambda^+ = \max(\max(\lambda^-, \lambda^+), 0)$. -/
def charSpeedPlus (lamMinus lamPlus : ℝ) : ℝ := max (max lamMinus lamPlus) 0

/-- Nonpositive left-going one-sided characteristic speed
$\lambda^- = \min(\min(\lambda^-, \lambda^+), 0)$. -/
def charSpeedMinus (lamMinus lamPlus : ℝ) : ℝ := min (min lamMinus lamPlus) 0

theorem charSpeedPlus_def (lamMinus lamPlus : ℝ) :
    charSpeedPlus lamMinus lamPlus = max (max lamMinus lamPlus) 0 := rfl

theorem charSpeedMinus_def (lamMinus lamPlus : ℝ) :
    charSpeedMinus lamMinus lamPlus = min (min lamMinus lamPlus) 0 := rfl

/-- `charSpeedPlus` is always nonnegative. -/
theorem charSpeedPlus_nonneg (lamMinus lamPlus : ℝ) : 0 ≤ charSpeedPlus lamMinus lamPlus :=
  le_max_right _ _

/-- `charSpeedMinus` is always nonpositive. -/
theorem charSpeedMinus_nonpos (lamMinus lamPlus : ℝ) : charSpeedMinus lamMinus lamPlus ≤ 0 :=
  min_le_right _ _

/-- `charSpeedMinus` never exceeds `charSpeedPlus`. -/
theorem charSpeedMinus_le_charSpeedPlus (lamMinus lamPlus : ℝ) :
    charSpeedMinus lamMinus lamPlus ≤ charSpeedPlus lamMinus lamPlus :=
  (charSpeedMinus_nonpos lamMinus lamPlus).trans (charSpeedPlus_nonneg lamMinus lamPlus)

/-- The characteristic wave-speed spread `charSpeedPlus - charSpeedMinus` is always nonnegative. -/
theorem charSpeedPlus_sub_charSpeedMinus_nonneg (lamMinus lamPlus : ℝ) :
    0 ≤ charSpeedPlus lamMinus lamPlus - charSpeedMinus lamMinus lamPlus :=
  sub_nonneg.mpr (charSpeedMinus_le_charSpeedPlus lamMinus lamPlus)

/-- Both one-sided characteristic speeds vanish simultaneously if and only if both input
eigenvalues vanish. -/
theorem charSpeedPlus_eq_zero_and_charSpeedMinus_eq_zero_iff (lamMinus lamPlus : ℝ) :
    charSpeedPlus lamMinus lamPlus = 0 ∧ charSpeedMinus lamMinus lamPlus = 0 ↔
      lamMinus = 0 ∧ lamPlus = 0 := by
  rw [charSpeedPlus_def, charSpeedMinus_def]; refine ⟨?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rintro ⟨hp, hm⟩
  have hle : max lamMinus lamPlus ≤ 0 := by rw [← hp]; exact le_max_left _ _
  have hge : 0 ≤ min lamMinus lamPlus := by rw [← hm]; exact min_le_left _ _
  exact ⟨le_antisymm ((le_max_left _ _).trans hle) (hge.trans (min_le_left _ _)),
    le_antisymm ((le_max_right _ _).trans hle) (hge.trans (min_le_right _ _))⟩

/-- Three-branch desingularized right-going LCD weight $P^{\mathrm{LCD}}_i$. -/
noncomputable def lcdWeightP (eps0 aMinus aPlus lamMinus lamPlus : ℝ) : ℝ :=
  if lamPlus - lamMinus > eps0 then lamPlus / (lamPlus - lamMinus)
  else if aPlus - aMinus > eps0 then aPlus / (aPlus - aMinus) else 1 / 2

/-- Three-branch desingularized left-going LCD weight $M^{\mathrm{LCD}}_i$. -/
noncomputable def lcdWeightM (eps0 aMinus aPlus lamMinus lamPlus : ℝ) : ℝ :=
  if lamPlus - lamMinus > eps0 then -lamMinus / (lamPlus - lamMinus)
  else if aPlus - aMinus > eps0 then -aMinus / (aPlus - aMinus) else 1 / 2

/-- Three-branch desingularized LCD numerical dissipation weight $Q^{\mathrm{LCD}}_i$. -/
noncomputable def lcdWeightQ (eps0 aMinus aPlus lamMinus lamPlus : ℝ) : ℝ :=
  if lamPlus - lamMinus > eps0 then (lamPlus * lamMinus) / (lamPlus - lamMinus)
  else if aPlus - aMinus > eps0 then (aPlus * aMinus) / (aPlus - aMinus) else 0

theorem lcdWeightP_def (eps0 aMinus aPlus lamMinus lamPlus : ℝ) :
    lcdWeightP eps0 aMinus aPlus lamMinus lamPlus =
      if lamPlus - lamMinus > eps0 then lamPlus / (lamPlus - lamMinus)
      else if aPlus - aMinus > eps0 then aPlus / (aPlus - aMinus) else 1 / 2 := rfl

theorem lcdWeightM_def (eps0 aMinus aPlus lamMinus lamPlus : ℝ) :
    lcdWeightM eps0 aMinus aPlus lamMinus lamPlus =
      if lamPlus - lamMinus > eps0 then -lamMinus / (lamPlus - lamMinus)
      else if aPlus - aMinus > eps0 then -aMinus / (aPlus - aMinus) else 1 / 2 := rfl

theorem lcdWeightQ_def (eps0 aMinus aPlus lamMinus lamPlus : ℝ) :
    lcdWeightQ eps0 aMinus aPlus lamMinus lamPlus =
      if lamPlus - lamMinus > eps0 then (lamPlus * lamMinus) / (lamPlus - lamMinus)
      else if aPlus - aMinus > eps0 then (aPlus * aMinus) / (aPlus - aMinus) else 0 := rfl

/-- Diagonal matrix
$P^{\mathrm{LCD}} = \mathrm{diag}(P^{\mathrm{LCD}}_1, \dots, P^{\mathrm{LCD}}_d)$. -/
noncomputable def lcdDiagP {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ lcdWeightP eps0 aMinus aPlus (lamMinus i) (lamPlus i)

/-- Diagonal matrix
$M^{\mathrm{LCD}} = \mathrm{diag}(M^{\mathrm{LCD}}_1, \dots, M^{\mathrm{LCD}}_d)$. -/
noncomputable def lcdDiagM {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ lcdWeightM eps0 aMinus aPlus (lamMinus i) (lamPlus i)

/-- Diagonal matrix
$Q^{\mathrm{LCD}} = \mathrm{diag}(Q^{\mathrm{LCD}}_1, \dots, Q^{\mathrm{LCD}}_d)$. -/
noncomputable def lcdDiagQ {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ lcdWeightQ eps0 aMinus aPlus (lamMinus i) (lamPlus i)

theorem lcdDiagP_def {d : ℕ} (eps0 aMinus aPlus : ℝ) (lamMinus lamPlus : Fin d → ℝ) :
    lcdDiagP eps0 aMinus aPlus lamMinus lamPlus =
      Matrix.diagonal fun i ↦ lcdWeightP eps0 aMinus aPlus (lamMinus i) (lamPlus i) := rfl

theorem lcdDiagM_def {d : ℕ} (eps0 aMinus aPlus : ℝ) (lamMinus lamPlus : Fin d → ℝ) :
    lcdDiagM eps0 aMinus aPlus lamMinus lamPlus =
      Matrix.diagonal fun i ↦ lcdWeightM eps0 aMinus aPlus (lamMinus i) (lamPlus i) := rfl

theorem lcdDiagQ_def {d : ℕ} (eps0 aMinus aPlus : ℝ) (lamMinus lamPlus : Fin d → ℝ) :
    lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus =
      Matrix.diagonal fun i ↦ lcdWeightQ eps0 aMinus aPlus (lamMinus i) (lamPlus i) := rfl

@[simp, grind =] theorem lcdDiagP_apply {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) (i k : Fin d) :
    lcdDiagP eps0 aMinus aPlus lamMinus lamPlus i k =
      if i = k then lcdWeightP eps0 aMinus aPlus (lamMinus i) (lamPlus i) else 0 := by
  simp [lcdDiagP_def, Matrix.diagonal_apply]

@[simp, grind =] theorem lcdDiagM_apply {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) (i k : Fin d) :
    lcdDiagM eps0 aMinus aPlus lamMinus lamPlus i k =
      if i = k then lcdWeightM eps0 aMinus aPlus (lamMinus i) (lamPlus i) else 0 := by
  simp [lcdDiagM_def, Matrix.diagonal_apply]

@[simp, grind =] theorem lcdDiagQ_apply {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus : Fin d → ℝ) (i k : Fin d) :
    lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus i k =
      if i = k then lcdWeightQ eps0 aMinus aPlus (lamMinus i) (lamPlus i) else 0 := by
  simp [lcdDiagQ_def, Matrix.diagonal_apply]

/-- Nonzero-denominator safety in every active division branch whenever $\varepsilon_0 \ge 0$:
any spread exceeding $\varepsilon_0$ is strictly positive and hence nonzero. -/
theorem spread_pos_and_ne_zero_of_gt_eps0 {eps0 sMinus sPlus : ℝ}
    (heps : 0 ≤ eps0) (hgt : sPlus - sMinus > eps0) :
    0 < sPlus - sMinus ∧ sPlus - sMinus ≠ 0 :=
  ⟨lt_of_le_of_lt heps hgt, (lt_of_le_of_lt heps hgt).ne'⟩

/-- Partition of unity $P^{\mathrm{LCD}}_i + M^{\mathrm{LCD}}_i = 1$ in all three desingularization
branches whenever $\varepsilon_0 \ge 0$. -/
theorem lcdWeightP_add_lcdWeightM {eps0 : ℝ} (heps : 0 ≤ eps0)
    (aMinus aPlus lamMinus lamPlus : ℝ) :
    lcdWeightP eps0 aMinus aPlus lamMinus lamPlus +
      lcdWeightM eps0 aMinus aPlus lamMinus lamPlus = 1 := by
  rw [lcdWeightP_def, lcdWeightM_def]; split_ifs with h1 h2
  · rw [← add_div, ← sub_eq_add_neg, div_self (spread_pos_and_ne_zero_of_gt_eps0 heps h1).2]
  · rw [← add_div, ← sub_eq_add_neg, div_self (spread_pos_and_ne_zero_of_gt_eps0 heps h2).2]
  · norm_num

/-- Matrix partition of unity $P^{\mathrm{LCD}} + M^{\mathrm{LCD}} = I$ when $\varepsilon_0 \ge 0$.
-/
@[simp] theorem lcdDiagP_add_lcdDiagM {d : ℕ} {eps0 : ℝ} (heps : 0 ≤ eps0)
    (aMinus aPlus : ℝ) (lamMinus lamPlus : Fin d → ℝ) :
    lcdDiagP eps0 aMinus aPlus lamMinus lamPlus +
      lcdDiagM eps0 aMinus aPlus lamMinus lamPlus = 1 := by
  ext i k; by_cases hik : i = k <;> simp [hik, Matrix.one_apply, lcdWeightP_add_lcdWeightM heps]

/-- Convexity bounds $0 \le P^{\mathrm{LCD}}_i \le 1$ when $\varepsilon_0 \ge 0$,
$\lambda^- \le 0 \le \lambda^+$, and $a^- \le 0 \le a^+$. -/
theorem lcdWeightP_mem_Icc {eps0 aMinus aPlus lamMinus lamPlus : ℝ}
    (heps : 0 ≤ eps0) (hlm : lamMinus ≤ 0) (hlp : 0 ≤ lamPlus)
    (ham : aMinus ≤ 0) (hap : 0 ≤ aPlus) :
    lcdWeightP eps0 aMinus aPlus lamMinus lamPlus ∈ Set.Icc 0 1 := by
  rw [lcdWeightP_def, Set.mem_Icc]; split_ifs with h1 h2
  · have hpos := (spread_pos_and_ne_zero_of_gt_eps0 heps h1).1
    exact ⟨div_nonneg hlp hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · have hpos := (spread_pos_and_ne_zero_of_gt_eps0 heps h2).1
    exact ⟨div_nonneg hap hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · constructor <;> norm_num

/-- Convexity bounds $0 \le M^{\mathrm{LCD}}_i \le 1$ when $\varepsilon_0 \ge 0$,
$\lambda^- \le 0 \le \lambda^+$, and $a^- \le 0 \le a^+$. -/
theorem lcdWeightM_mem_Icc {eps0 aMinus aPlus lamMinus lamPlus : ℝ}
    (heps : 0 ≤ eps0) (hlm : lamMinus ≤ 0) (hlp : 0 ≤ lamPlus)
    (ham : aMinus ≤ 0) (hap : 0 ≤ aPlus) :
    lcdWeightM eps0 aMinus aPlus lamMinus lamPlus ∈ Set.Icc 0 1 := by
  have hP := lcdWeightP_mem_Icc heps hlm hlp ham hap
  have hsum := lcdWeightP_add_lcdWeightM heps aMinus aPlus lamMinus lamPlus
  exact ⟨by linarith [hP.2], by linarith [hP.1]⟩

/-- Nonpositive dissipation sign $Q^{\mathrm{LCD}}_i \le 0$ whenever $\varepsilon_0 \ge 0$,
$\lambda^- \le 0 \le \lambda^+$, and $a^- \le 0 \le a^+$. -/
theorem lcdWeightQ_nonpos {eps0 aMinus aPlus lamMinus lamPlus : ℝ}
    (heps : 0 ≤ eps0) (hlm : lamMinus ≤ 0) (hlp : 0 ≤ lamPlus)
    (ham : aMinus ≤ 0) (hap : 0 ≤ aPlus) :
    lcdWeightQ eps0 aMinus aPlus lamMinus lamPlus ≤ 0 := by
  rw [lcdWeightQ_def]; split_ifs with h1 h2
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlp hlm)
      (spread_pos_and_ne_zero_of_gt_eps0 heps h1).1.le
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hap ham)
      (spread_pos_and_ne_zero_of_gt_eps0 heps h2).1.le
  · exact le_rfl

/-- Vanishing characteristic dissipation in an active characteristic field when one of the
one-sided characteristic speeds vanishes ($\lambda^- = 0$ or $\lambda^+ = 0$). -/
theorem lcdWeightQ_eq_zero_of_lamMinus_eq_zero_or_lamPlus_eq_zero
    {eps0 aMinus aPlus lamMinus lamPlus : ℝ}
    (hgt : lamPlus - lamMinus > eps0) (hzero : lamMinus = 0 ∨ lamPlus = 0) :
    lcdWeightQ eps0 aMinus aPlus lamMinus lamPlus = 0 := by
  rw [lcdWeightQ_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
  rcases hzero with rfl | rfl <;> simp

/-- Pure upwind weights $(P^{\mathrm{LCD}}_i, M^{\mathrm{LCD}}_i, Q^{\mathrm{LCD}}_i) = (1, 0, 0)$
when $\varepsilon_0 \ge 0$, $\lambda^+ - \lambda^- > \varepsilon_0$, and $\lambda^- = 0$. -/
theorem lcdWeights_of_lamMinus_eq_zero {eps0 aMinus aPlus lamPlus : ℝ}
    (heps : 0 ≤ eps0) (hgt : lamPlus - 0 > eps0) :
    lcdWeightP eps0 aMinus aPlus 0 lamPlus = 1 ∧
      lcdWeightM eps0 aMinus aPlus 0 lamPlus = 0 ∧
      lcdWeightQ eps0 aMinus aPlus 0 lamPlus = 0 := by
  have hne := (spread_pos_and_ne_zero_of_gt_eps0 heps hgt).2; rw [sub_zero] at hne
  refine ⟨?_, ?_, lcdWeightQ_eq_zero_of_lamMinus_eq_zero_or_lamPlus_eq_zero hgt (Or.inl rfl)⟩
  · rw [lcdWeightP_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, sub_zero, div_self hne]
  · rw [lcdWeightM_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, neg_zero, zero_div]

/-- Pure upwind weights $(P^{\mathrm{LCD}}_i, M^{\mathrm{LCD}}_i, Q^{\mathrm{LCD}}_i) = (0, 1, 0)$
when $\varepsilon_0 \ge 0$, $\lambda^+ - \lambda^- > \varepsilon_0$, and $\lambda^+ = 0$. -/
theorem lcdWeights_of_lamPlus_eq_zero {eps0 aMinus aPlus lamMinus : ℝ}
    (heps : 0 ≤ eps0) (hgt : 0 - lamMinus > eps0) :
    lcdWeightP eps0 aMinus aPlus lamMinus 0 = 0 ∧
      lcdWeightM eps0 aMinus aPlus lamMinus 0 = 1 ∧
      lcdWeightQ eps0 aMinus aPlus lamMinus 0 = 0 := by
  have hne := (spread_pos_and_ne_zero_of_gt_eps0 heps hgt).2; rw [zero_sub] at hne
  refine ⟨?_, ?_, lcdWeightQ_eq_zero_of_lamMinus_eq_zero_or_lamPlus_eq_zero hgt (Or.inr rfl)⟩
  · rw [lcdWeightP_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zero_div]
  · rw [lcdWeightM_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, zero_sub, div_self hne]

/-- Sharpness of $\varepsilon_0 \ge 0$: for any $\varepsilon_0 < 0$, evaluating the LCD weights at
zero wave speeds hits $0 / 0 = 0$ in the first branch, breaking the partition of unity. -/
theorem lcdWeightP_add_lcdWeightM_zero_of_neg {eps0 : ℝ} (heps : eps0 < 0) :
    lcdWeightP eps0 0 0 0 0 + lcdWeightM eps0 0 0 0 0 = 0 ∧
      lcdWeightP eps0 0 0 0 0 + lcdWeightM eps0 0 0 0 0 ≠ 1 := by
  have hgt : (0 : ℝ) - 0 > eps0 := by linarith
  have hsum : lcdWeightP eps0 0 0 0 0 + lcdWeightM eps0 0 0 0 0 = 0 := by
    rw [lcdWeightP_def, lcdWeightM_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; norm_num
  exact ⟨hsum, by rw [hsum]; exact zero_ne_one⟩

/-- Local characteristic decomposition central-upwind (LCD-CU) numerical flux:
$R P R^{-1} \bm{F}^- + R M R^{-1} \bm{F}^+ + R Q R^{-1}(\bm{U}^+ - \bm{U}^-)$. -/
noncomputable def lcdCuFlux {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) : Fin d → ℝ :=
  (R * P * Rinv) *ᵥ Fminus + (R * M * Rinv) *ᵥ Fplus + (R * Q * Rinv) *ᵥ (Uplus - Uminus)

theorem lcdCuFlux_def {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    lcdCuFlux R Rinv P M Q Fminus Fplus Uminus Uplus =
      (R * P * Rinv) *ᵥ Fminus + (R * M * Rinv) *ᵥ Fplus +
        (R * Q * Rinv) *ᵥ (Uplus - Uminus) := rfl

@[simp, grind =] theorem lcdCuFlux_apply {d : ℕ} (R Rinv P M Q : Matrix (Fin d) (Fin d) ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) (i : Fin d) :
    lcdCuFlux R Rinv P M Q Fminus Fplus Uminus Uplus i =
      ((R * P * Rinv) *ᵥ Fminus) i + ((R * M * Rinv) *ᵥ Fplus) i +
        ((R * Q * Rinv) *ᵥ (Uplus - Uminus)) i := rfl

private lemma conj_add_eq_one {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) : R * P * Rinv + R * M * Rinv = 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, hPM, Matrix.mul_one, hR]

/-- Upwind-difference equivalence of `lcdCuFlux` when $R R^{-1} = I$ and $P + M = I$: `lcdCuFlux`
equals $\bm{F}^- + R M R^{-1}(\bm{F}^+ - \bm{F}^-) + R Q R^{-1}(\bm{U}^+ - \bm{U}^-)$. -/
theorem lcdCuFlux_eq_upwind_diff {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) (Q : Matrix (Fin d) (Fin d) ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    lcdCuFlux R Rinv P M Q Fminus Fplus Uminus Uplus =
      Fminus + (R * M * Rinv) *ᵥ (Fplus - Fminus) + (R * Q * Rinv) *ᵥ (Uplus - Uminus) := by
  have h1 : Fminus = (R * P * Rinv) *ᵥ Fminus + (R * M * Rinv) *ᵥ Fminus := by
    rw [← Matrix.add_mulVec, conj_add_eq_one hR hPM, Matrix.one_mulVec]
  rw [lcdCuFlux_def, Matrix.mulVec_sub (R * M * Rinv)]; nth_rw 2 [h1]; abel

/-- Symmetric central-upwind equivalence of `lcdCuFlux` (Chertock–Chu–Herty–Kurganov–
Lukáčová-Medviďová 2023) when $R R^{-1} = I$ and $P + M = I$:
`lcdCuFlux` equals $\frac{1}{2}(\bm{F}^- + \bm{F}^+) +
\frac{1}{2} R(P - M) R^{-1}(\bm{F}^- - \bm{F}^+) + R Q R^{-1}(\bm{U}^+ - \bm{U}^-)$. -/
theorem lcdCuFlux_eq_symm_cu {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) (Q : Matrix (Fin d) (Fin d) ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    lcdCuFlux R Rinv P M Q Fminus Fplus Uminus Uplus =
      (1 / 2 : ℝ) • (Fminus + Fplus) +
        (1 / 2 : ℝ) • ((R * (P - M) * Rinv) *ᵥ (Fminus - Fplus)) +
        (R * Q * Rinv) *ᵥ (Uplus - Uminus) := by
  have hFm : Fminus = (R * P * Rinv) *ᵥ Fminus + (R * M * Rinv) *ᵥ Fminus := by
    rw [← Matrix.add_mulVec, conj_add_eq_one hR hPM, Matrix.one_mulVec]
  have hFp : Fplus = (R * P * Rinv) *ᵥ Fplus + (R * M * Rinv) *ᵥ Fplus := by
    rw [← Matrix.add_mulVec, conj_add_eq_one hR hPM, Matrix.one_mulVec]
  have hdiff : (R * (P - M) * Rinv) *ᵥ (Fminus - Fplus) =
      (R * P * Rinv) *ᵥ Fminus - (R * P * Rinv) *ᵥ Fplus -
        ((R * M * Rinv) *ᵥ Fminus - (R * M * Rinv) *ᵥ Fplus) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
  have hhalf : (1 / 2 : ℝ) • (Fminus + Fplus) =
      (1 / 2 : ℝ) • (((R * P * Rinv) *ᵥ Fminus + (R * M * Rinv) *ᵥ Fminus) +
        ((R * P * Rinv) *ᵥ Fplus + (R * M * Rinv) *ᵥ Fplus)) :=
    congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) hFm hFp)
  rw [lcdCuFlux_def, hhalf, hdiff]; module

/-- Consistency of `lcdCuFlux`: when $R R^{-1} = I$ and $P + M = I$, identical left and right
states and fluxes yield `lcdCuFlux R Rinv P M Q F F U U = F`. -/
theorem lcdCuFlux_self {d : ℕ} {R Rinv P M : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (hPM : P + M = 1) (Q : Matrix (Fin d) (Fin d) ℝ) (F U : Fin d → ℝ) :
    lcdCuFlux R Rinv P M Q F F U U = F := by
  rw [lcdCuFlux_eq_upwind_diff hR hPM, sub_self, sub_self, Matrix.mulVec_zero,
    Matrix.mulVec_zero, add_zero, add_zero]

/-- Consistency of `lcdCuFlux` with the desingularized LCD matrices whenever $R R^{-1} = I$ and
$\varepsilon_0 \ge 0$. -/
theorem lcdCuFlux_lcdDiag_self {d : ℕ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) {eps0 : ℝ} (heps : 0 ≤ eps0) (aMinus aPlus : ℝ)
    (lamMinus lamPlus F U : Fin d → ℝ) :
    lcdCuFlux R Rinv (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus) F F U U = F :=
  lcdCuFlux_self hR (lcdDiagP_add_lcdDiagM heps aMinus aPlus lamMinus lamPlus) _ F U

/-- Conjugating any diagonal matrix by column-scaled eigenvector matrices
$(R\,\mathrm{diag}(\bm{s}),\, \mathrm{diag}(\bm{s}^{-1})\,R^{-1})$ with nonzero entries $s_i \ne 0$
leaves $R\,\mathrm{diag}(\bm{w})\,R^{-1}$ strictly unchanged. -/
theorem mul_diagonal_conj_eq {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    {s : Fin d → ℝ} (hs : ∀ i, s i ≠ 0) (w : Fin d → ℝ) :
    (R * Matrix.diagonal s) * Matrix.diagonal w * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Rinv) =
      R * Matrix.diagonal w * Rinv := by
  have hdiag : Matrix.diagonal s * Matrix.diagonal w * Matrix.diagonal (fun i ↦ (s i)⁻¹) =
      Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i
    rw [mul_right_comm, mul_inv_cancel₀ (hs i), one_mul]
  calc
    (R * Matrix.diagonal s) * Matrix.diagonal w * (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Rinv)
      = R * (Matrix.diagonal s * Matrix.diagonal w *
          Matrix.diagonal (fun i ↦ (s i)⁻¹)) * Rinv := by simp only [Matrix.mul_assoc]
    _ = R * Matrix.diagonal w * Rinv := by rw [hdiag]

/-- Eigenvector column-scaling invariance of `lcdCuFlux` with the desingularized LCD diagonal
matrices: scaling each column of $R$ by $s_i \ne 0$ and each row of $R^{-1}$ by $s_i^{-1}$ leaves
the numerical flux strictly unchanged. -/
theorem lcdCuFlux_lcdDiag_scale {d : ℕ} (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    {s : Fin d → ℝ} (hs : ∀ i, s i ≠ 0) (eps0 aMinus aPlus : ℝ)
    (lamMinus lamPlus Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    lcdCuFlux (R * Matrix.diagonal s) (Matrix.diagonal (fun i ↦ (s i)⁻¹) * Rinv)
      (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus) (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus) Fminus Fplus Uminus Uplus =
    lcdCuFlux R Rinv (lcdDiagP eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagM eps0 aMinus aPlus lamMinus lamPlus)
      (lcdDiagQ eps0 aMinus aPlus lamMinus lamPlus) Fminus Fplus Uminus Uplus := by
  simp only [lcdCuFlux_def, lcdDiagP_def, lcdDiagM_def, lcdDiagQ_def,
    mul_diagonal_conj_eq R Rinv hs]

/-- Scalar-speed desingularized right-going PCCU weight $P_i$. -/
noncomputable def pccuWeightP (eps0 aMinus aPlus : ℝ) : ℝ :=
  if aPlus - aMinus > eps0 then aPlus / (aPlus - aMinus) else 1 / 2

/-- Scalar-speed desingularized left-going PCCU weight $M_i$. -/
noncomputable def pccuWeightM (eps0 aMinus aPlus : ℝ) : ℝ :=
  if aPlus - aMinus > eps0 then -aMinus / (aPlus - aMinus) else 1 / 2

/-- Scalar-speed desingularized PCCU numerical dissipation weight $Q_i$. -/
noncomputable def pccuWeightQ (eps0 aMinus aPlus : ℝ) : ℝ :=
  if aPlus - aMinus > eps0 then (aPlus * aMinus) / (aPlus - aMinus) else 0

theorem pccuWeightP_def (eps0 aMinus aPlus : ℝ) :
    pccuWeightP eps0 aMinus aPlus =
      if aPlus - aMinus > eps0 then aPlus / (aPlus - aMinus) else 1 / 2 := rfl

theorem pccuWeightM_def (eps0 aMinus aPlus : ℝ) :
    pccuWeightM eps0 aMinus aPlus =
      if aPlus - aMinus > eps0 then -aMinus / (aPlus - aMinus) else 1 / 2 := rfl

theorem pccuWeightQ_def (eps0 aMinus aPlus : ℝ) :
    pccuWeightQ eps0 aMinus aPlus =
      if aPlus - aMinus > eps0 then (aPlus * aMinus) / (aPlus - aMinus) else 0 := rfl

/-- Diagonal scalar-speed matrix $P = P_i I_d$ of the PCCU baseline scheme. -/
noncomputable def pccuDiagP (d : ℕ) (eps0 aMinus aPlus : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun _ ↦ pccuWeightP eps0 aMinus aPlus

/-- Diagonal scalar-speed matrix $M = M_i I_d$ of the PCCU baseline scheme. -/
noncomputable def pccuDiagM (d : ℕ) (eps0 aMinus aPlus : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun _ ↦ pccuWeightM eps0 aMinus aPlus

/-- Diagonal scalar-speed matrix $Q = Q_i I_d$ of the PCCU baseline scheme. -/
noncomputable def pccuDiagQ (d : ℕ) (eps0 aMinus aPlus : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun _ ↦ pccuWeightQ eps0 aMinus aPlus

theorem pccuDiagP_def (d : ℕ) (eps0 aMinus aPlus : ℝ) :
    pccuDiagP d eps0 aMinus aPlus = Matrix.diagonal fun _ ↦ pccuWeightP eps0 aMinus aPlus := rfl

theorem pccuDiagM_def (d : ℕ) (eps0 aMinus aPlus : ℝ) :
    pccuDiagM d eps0 aMinus aPlus = Matrix.diagonal fun _ ↦ pccuWeightM eps0 aMinus aPlus := rfl

theorem pccuDiagQ_def (d : ℕ) (eps0 aMinus aPlus : ℝ) :
    pccuDiagQ d eps0 aMinus aPlus = Matrix.diagonal fun _ ↦ pccuWeightQ eps0 aMinus aPlus := rfl

/-- Riemann-solver-free scalar-speed PCCU numerical flux:
$P \bm{F}^- + M \bm{F}^+ + Q(\bm{U}^+ - \bm{U}^-)$. -/
noncomputable def pccuFlux {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) : Fin d → ℝ :=
  pccuWeightP eps0 aMinus aPlus • Fminus + pccuWeightM eps0 aMinus aPlus • Fplus +
    pccuWeightQ eps0 aMinus aPlus • (Uplus - Uminus)

theorem pccuFlux_def {d : ℕ} (eps0 aMinus aPlus : ℝ) (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    pccuFlux eps0 aMinus aPlus Fminus Fplus Uminus Uplus =
      pccuWeightP eps0 aMinus aPlus • Fminus + pccuWeightM eps0 aMinus aPlus • Fplus +
        pccuWeightQ eps0 aMinus aPlus • (Uplus - Uminus) := rfl

@[simp, grind =] theorem pccuFlux_apply {d : ℕ} (eps0 aMinus aPlus : ℝ)
    (Fminus Fplus Uminus Uplus : Fin d → ℝ) (i : Fin d) :
    pccuFlux eps0 aMinus aPlus Fminus Fplus Uminus Uplus i =
      pccuWeightP eps0 aMinus aPlus * Fminus i + pccuWeightM eps0 aMinus aPlus * Fplus i +
        pccuWeightQ eps0 aMinus aPlus * (Uplus i - Uminus i) := rfl

/-- Partition of unity $P + M = 1$ for scalar PCCU weights whenever $\varepsilon_0 \ge 0$. -/
theorem pccuWeightP_add_pccuWeightM {eps0 : ℝ} (heps : 0 ≤ eps0) (aMinus aPlus : ℝ) :
    pccuWeightP eps0 aMinus aPlus + pccuWeightM eps0 aMinus aPlus = 1 := by
  have hP : pccuWeightP eps0 aMinus aPlus = lcdWeightP eps0 aMinus aPlus aMinus aPlus := by
    rw [pccuWeightP_def, lcdWeightP_def]; split_ifs <;> rfl
  have hM : pccuWeightM eps0 aMinus aPlus = lcdWeightM eps0 aMinus aPlus aMinus aPlus := by
    rw [pccuWeightM_def, lcdWeightM_def]; split_ifs <;> rfl
  rw [hP, hM]; exact lcdWeightP_add_lcdWeightM heps aMinus aPlus aMinus aPlus

/-- Matrix partition of unity $P + M = I_d$ for `pccuDiagP` and `pccuDiagM` whenever
$\varepsilon_0 \ge 0$. -/
@[simp] theorem pccuDiagP_add_pccuDiagM (d : ℕ) {eps0 : ℝ} (heps : 0 ≤ eps0) (aMinus aPlus : ℝ) :
    pccuDiagP d eps0 aMinus aPlus + pccuDiagM d eps0 aMinus aPlus = 1 := by
  ext i k; by_cases hik : i = k <;>
    simp [pccuDiagP_def, pccuDiagM_def, hik, Matrix.one_apply, pccuWeightP_add_pccuWeightM heps]

private lemma conj_diagonal_const_mulVec {d : ℕ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (c : ℝ) (v : Fin d → ℝ) :
    (R * Matrix.diagonal (fun _ ↦ c) * Rinv) *ᵥ v = c • v := by
  have hconst : Matrix.diagonal (fun _ : Fin d ↦ c) = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i k; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hconst, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Replacing the characteristic-wise LCD matrices in `lcdCuFlux` by the scalar-speed matrices
`pccuDiagP`, `pccuDiagM`, `pccuDiagQ` cancels the eigenvector matrices $(R, R^{-1})$ completely
whenever $R R^{-1} = I$, recovering `pccuFlux`. -/
theorem lcdCuFlux_pccuDiag_eq_pccuFlux {d : ℕ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hR : R * Rinv = 1) (eps0 aMinus aPlus : ℝ) (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    lcdCuFlux R Rinv (pccuDiagP d eps0 aMinus aPlus) (pccuDiagM d eps0 aMinus aPlus)
      (pccuDiagQ d eps0 aMinus aPlus) Fminus Fplus Uminus Uplus =
    pccuFlux eps0 aMinus aPlus Fminus Fplus Uminus Uplus := by
  rw [lcdCuFlux_def, pccuDiagP_def, pccuDiagM_def, pccuDiagQ_def, pccuFlux_def,
    conj_diagonal_const_mulVec hR, conj_diagonal_const_mulVec hR, conj_diagonal_const_mulVec hR]

/-- In the active non-degenerate wave-speed regime $a^+ - a^- > \varepsilon_0 \ge 0$, `pccuFlux`
coincides with the Harten–Lax–van Leer star-region flux `hllStarFlux`. -/
theorem pccuFlux_eq_hllStarFlux {d : ℕ} {eps0 aMinus aPlus : ℝ}
    (heps : 0 ≤ eps0) (hgt : aPlus - aMinus > eps0) (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    pccuFlux eps0 aMinus aPlus Fminus Fplus Uminus Uplus =
      NumericalAnalysis.FiniteVolume.hllStarFlux aMinus aPlus Uminus Uplus Fminus Fplus := by
  have hne := (spread_pos_and_ne_zero_of_gt_eps0 heps hgt).2
  have hne' : aMinus ≠ aPlus := fun h ↦ hne (sub_eq_zero.mpr h.symm)
  apply smul_right_injective (Fin d → ℝ) hne; dsimp only
  rw [NumericalAnalysis.FiniteVolume.smul_hllStarFlux hne', pccuFlux_def,
    pccuWeightP_def, pccuWeightM_def, pccuWeightQ_def]
  simp only [gt_iff_lt, hgt, ↓reduceIte, smul_add, smul_smul,
    mul_div_cancel₀ _ hne, mul_comm aPlus aMinus]; module

/-- Decomposition relating the Kurganov–Lin (2007) `cuFlux` to `pccuFlux` minus the built-in
anti-diffusion correction in the active regime $a^+ - a^- > \varepsilon_0 \ge 0$. -/
theorem cuFlux_eq_pccuFlux_sub_antiDiffusion {d : ℕ} {eps0 aMinus aPlus : ℝ}
    (heps : 0 ≤ eps0) (hgt : aPlus - aMinus > eps0) (Fminus Fplus Uminus Uplus : Fin d → ℝ) :
    NumericalAnalysis.FiniteVolume.cuFlux aMinus aPlus Uminus Uplus Fminus Fplus =
      pccuFlux eps0 aMinus aPlus Fminus Fplus Uminus Uplus -
        pccuWeightQ eps0 aMinus aPlus •
          NumericalAnalysis.FiniteVolume.cuAntiDiffusion aMinus aPlus
            Uminus Uplus Fminus Fplus := by
  have hne := (spread_pos_and_ne_zero_of_gt_eps0 heps hgt).2
  have hne' : aMinus ≠ aPlus := fun h ↦ hne (sub_eq_zero.mpr h.symm)
  rw [NumericalAnalysis.FiniteVolume.cuFlux_eq_hllStarFlux_sub hne',
    ← pccuFlux_eq_hllStarFlux heps hgt, pccuWeightQ_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hgt h]

end CharacteristicWeightsAndFlux

/-! ### 4. Semi-Discrete LCD-CU ODE Right-Hand Side & SSP-RK3 Conservation -/

section SemiDiscreteAndSSPRK3

/-- Semi-discrete 1-D finite-volume right-hand side
$-\frac{1}{\Delta x}(\bm{\mathcal{F}}_{j+1/2} - \bm{\mathcal{F}}_{j-1/2})$ evolving cell averages
$\overline{\bm{U}}_j(t)$. -/
noncomputable def lcdCuSemiDiscrete1D {d : ℕ} (dx : ℝ) (flux : ℤ → Fin d → ℝ) (j : ℤ) :
    Fin d → ℝ :=
  NumericalAnalysis.FiniteVolume.cuSemiDiscreteRhs dx flux j

theorem lcdCuSemiDiscrete1D_def {d : ℕ} (dx : ℝ) (flux : ℤ → Fin d → ℝ) (j : ℤ) :
    lcdCuSemiDiscrete1D dx flux j = NumericalAnalysis.FiniteVolume.cuSemiDiscreteRhs dx flux j :=
  rfl

@[simp, grind =] theorem lcdCuSemiDiscrete1D_apply {d : ℕ} (dx : ℝ) (flux : ℤ → Fin d → ℝ)
    (j : ℤ) (i : Fin d) :
    lcdCuSemiDiscrete1D dx flux j i = -(1 / dx) * (flux j i - flux (j - 1) i) := rfl

/-- Full conservative 1-D LCD-CU interface numerical flux operator at interface $x_{j+1/2}$ from
cell averages `Ubar`. -/
noncomputable def lcdCuInterfaceFlux1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (θ eps0 : ℝ) (R Rinv : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (aMinus aPlus : ℤ → ℝ) (lamMinus lamPlus : ℤ → Fin d → ℝ)
    (Ubar : ℤ → Fin d → ℝ) (j : ℤ) : Fin d → ℝ :=
  lcdCuFlux (R j) (Rinv j) (lcdDiagP eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
    (lcdDiagM eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
    (lcdDiagQ eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
    (F (reconMinus θ Ubar j)) (F (reconPlus θ Ubar j)) (reconMinus θ Ubar j) (reconPlus θ Ubar j)

theorem lcdCuInterfaceFlux1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (θ eps0 : ℝ) (R Rinv : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (aMinus aPlus : ℤ → ℝ) (lamMinus lamPlus : ℤ → Fin d → ℝ) (Ubar : ℤ → Fin d → ℝ) (j : ℤ) :
    lcdCuInterfaceFlux1D F θ eps0 R Rinv aMinus aPlus lamMinus lamPlus Ubar j =
      lcdCuFlux (R j) (Rinv j) (lcdDiagP eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
        (lcdDiagM eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
        (lcdDiagQ eps0 (aMinus j) (aPlus j) (lamMinus j) (lamPlus j))
        (F (reconMinus θ Ubar j)) (F (reconPlus θ Ubar j))
        (reconMinus θ Ubar j) (reconPlus θ Ubar j) := rfl

/-- Exact telescoping sum of `lcdCuSemiDiscrete1D` over `Finset.Icc jMin jMax`. -/
theorem sum_Icc_lcdCuSemiDiscrete1D {d : ℕ} (dx : ℝ) (flux : ℤ → Fin d → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, lcdCuSemiDiscrete1D dx flux j =
      -(1 / dx) • (flux jMax - flux (jMin - 1)) :=
  NumericalAnalysis.FiniteVolume.sum_Icc_cuSemiDiscreteRhs dx flux h

/-- Vanishing of the total semi-discrete rate of change over `Finset.Icc jMin jMax` whenever
outgoing and incoming boundary numerical fluxes match. -/
theorem sum_Icc_lcdCuSemiDiscrete1D_eq_zero_of_flux_eq {d : ℕ} (dx : ℝ)
    (flux : ℤ → Fin d → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax) (hflux : flux jMax = flux (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, lcdCuSemiDiscrete1D dx flux j = 0 :=
  NumericalAnalysis.FiniteVolume.sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq dx flux h hflux

/-- Whenever the numerical interface flux is spatially constant (`flux = fun _ ↦ f₀`), the
semi-discrete finite-volume right-hand side vanishes identically in every cell. -/
@[simp] theorem lcdCuSemiDiscrete1D_const_flux {d : ℕ} (dx : ℝ) (f₀ : Fin d → ℝ) (j : ℤ) :
    lcdCuSemiDiscrete1D dx (fun _ ↦ f₀) j = 0 := by ext i; simp

/-- Constant-state preservation for `lcdCuInterfaceFlux1D` and `lcdCuSemiDiscrete1D`: on spatially
constant cell averages `fun _ ↦ u₀`, when $R_j R_j^{-1} = I$ for all $j$ and $\varepsilon_0 \ge 0$,
every interface flux equals $\bm{F}(\bm{u}_0)$ and the semi-discrete right-hand side vanishes. -/
theorem lcdCuSemiDiscrete1D_lcdCuInterfaceFlux1D_const {d : ℕ}
    (dx : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ)) (θ : ℝ) {eps0 : ℝ} (heps : 0 ≤ eps0)
    {R Rinv : ℤ → Matrix (Fin d) (Fin d) ℝ} (hR : ∀ j : ℤ, R j * Rinv j = 1)
    (aMinus aPlus : ℤ → ℝ) (lamMinus lamPlus : ℤ → Fin d → ℝ) (u₀ : Fin d → ℝ) (j : ℤ) :
    lcdCuInterfaceFlux1D F θ eps0 R Rinv aMinus aPlus lamMinus lamPlus (fun _ ↦ u₀) j = F u₀ ∧
      lcdCuSemiDiscrete1D dx
        (lcdCuInterfaceFlux1D F θ eps0 R Rinv aMinus aPlus lamMinus lamPlus (fun _ ↦ u₀)) j =
          0 := by
  have hflux : ∀ k : ℤ,
      lcdCuInterfaceFlux1D F θ eps0 R Rinv aMinus aPlus lamMinus lamPlus (fun _ ↦ u₀) k = F u₀ :=
    fun k ↦ by
      rw [lcdCuInterfaceFlux1D_def, reconMinus_const, reconPlus_const]
      exact lcdCuFlux_lcdDiag_self (hR k) heps (aMinus k) (aPlus k)
        (lamMinus k) (lamPlus k) (F u₀) u₀
  exact ⟨hflux j, by rw [funext hflux, lcdCuSemiDiscrete1D_const_flux]⟩

/-- Exact discrete conservation of the 3-stage, 3rd-order Shu–Osher SSP-RK3 time integrator
applied to `lcdCuSemiDiscrete1D` whenever outgoing and incoming boundary fluxes match at each
Runge–Kutta stage ($k = 0, 1, 2$). -/
theorem shuOsherRK3_lcdCuSemiDiscrete1D_sum_eq {d : ℕ} (dx Δt : ℝ)
    (fluxOp : (ℤ → Fin d → ℝ) → ℤ → Fin d → ℝ) (u₀ : ℤ → Fin d → ℝ)
    {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hflux : ∀ k < 3,
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdCuSemiDiscrete1D dx (fluxOp u)) Δt u₀ k) jMax =
      fluxOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdCuSemiDiscrete1D dx (fluxOp u)) Δt u₀ k) (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdCuSemiDiscrete1D dx (fluxOp u)) Δt u₀ 3 j =
      ∑ j ∈ Finset.Icc jMin jMax, u₀ j :=
  NumericalAnalysis.FiniteVolume.shuOsherRK3_cuSemiDiscrete_sum_eq dx Δt fluxOp u₀ h hflux

/-- Linear-invariant preservation across a full 3-stage SSP-RK3 step of `lcdCuSemiDiscrete1D` for
any linear functional `I` annihilating the semi-discrete finite-volume operator. -/
theorem shuOsherRK3_lcdCuSemiDiscrete1D_preserves_linear {d : ℕ}
    (I : (ℤ → Fin d → ℝ) →ₗ[ℝ] ℝ) (dx Δt : ℝ) (fluxOp : (ℤ → Fin d → ℝ) → ℤ → Fin d → ℝ)
    (hI : ∀ u : ℤ → Fin d → ℝ, I (lcdCuSemiDiscrete1D dx (fluxOp u)) = 0) (u₀ : ℤ → Fin d → ℝ) :
    I (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdCuSemiDiscrete1D dx (fluxOp u)) Δt u₀ 3) = I u₀ :=
  shuOsherRK3_preserves_linear I (fun u ↦ lcdCuSemiDiscrete1D dx (fluxOp u)) hI Δt u₀

end SemiDiscreteAndSSPRK3

end Papers.arxiv_2405_01929
