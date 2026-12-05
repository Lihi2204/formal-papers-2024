module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alcántara-Ávila, Luis Miguel
   García-Raffi, Sergio Hoyas, Martin Oberlack, "Validation of symmetry-induced high moment
   velocity and temperature scaling laws in a turbulent channel flow", arXiv:2401.16047 (v1),
   https://arxiv.org/abs/2401.16047v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16047.Defs
public import Papers.arxiv_2401_16047.MPCDerivation
public import Papers.arxiv_2401_16047.LieSymmetries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# High-Order Moment Scaling Laws, Characteristic ODEs, and Identifiability

Formalization of Section 4 (`thermal_symmetries_review.tex:422-609`) of Alcántara-Ávila,
García-Raffi, Hoyas, and Oberlack (`arXiv:2401.16047v1`): exponent parameterization, the
characteristic ODE induced by the MPC Lie symmetry generator and its closed-form integrations,
the centerline deficit scaling law with Case-1 prefactor sign repair, the relative $L^\infty$ fit
error metric and low-order parameter identifiability, and non-degenerate joint witnesses.

## Formalization Notes

* `\eqref{origin_prefactor}` (`thermal_symmetries_review.tex:443`) writes a strictly positive
  constant $C'_{1_{\{n\}}\Theta_{\{m\}}} = \exp(c'_{nm}[n(a_{Sx}-a_{St}) + m a_\Theta +
  a_{Ss}]) > 0$ in `\eqref{inv_sol}`, making the centerline deficit negative when $H < H_{cl}$
  (`strict_pos_prefactor_deficit_neg`); the sharp repair uses $C = -\exp(c' A)$
  (`deficit_scaling_law_of_signed_prefactor`).
* `thermal_symmetries_review.tex:446` states that for $n = 0, m = 1$ the exponent is
  $\sigma_\Theta$, whereas `\eqref{inv_sol}` and `\eqref{scaling_law}` give
  $\sigma_\Theta + (2\sigma_1 - \sigma_2)$ (`momentExponent_zero_one`), equaling $\sigma_\Theta$
  iff $2\sigma_1 - \sigma_2 = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16047

open EuclideanSpace Filter IncompressibleNavierStokes MeasureTheory Set TauCeti.PDE
open PaperLib.PDE
open scoped Laplacian Topology

/-! ### 1. Exponent parameterization and algebraic identities -/

/-- First velocity scaling exponent $\sigma_1 = 1 - a_{St} / a_{Sx} + a_{Ss} / a_{Sx}$. -/
def sigmaOne (aSx aSt aSs : ℝ) : ℝ := 1 - aSt / aSx + aSs / aSx

/-- Definitional formula for `sigmaOne`. -/
lemma sigmaOne_def : sigmaOne = fun aSx aSt aSs ↦ 1 - aSt / aSx + aSs / aSx := by rfl

/-- Evaluation formula for `sigmaOne`. -/
@[simp, grind =] lemma sigmaOne_apply (aSx aSt aSs : ℝ) :
    sigmaOne aSx aSt aSs = 1 - aSt / aSx + aSs / aSx := by rfl

/-- Second velocity scaling exponent $\sigma_2 = 2(1 - a_{St} / a_{Sx}) + a_{Ss} / a_{Sx}$. -/
def sigmaTwo (aSx aSt aSs : ℝ) : ℝ := 2 * (1 - aSt / aSx) + aSs / aSx

/-- Definitional formula for `sigmaTwo`. -/
lemma sigmaTwo_def : sigmaTwo = fun aSx aSt aSs ↦ 2 * (1 - aSt / aSx) + aSs / aSx := by rfl

/-- Evaluation formula for `sigmaTwo`. -/
@[simp, grind =] lemma sigmaTwo_apply (aSx aSt aSs : ℝ) :
    sigmaTwo aSx aSt aSs = 2 * (1 - aSt / aSx) + aSs / aSx := by rfl

/-- Temperature scaling exponent $\sigma_\Theta = a_\Theta / a_{Sx}$. -/
def sigmaTheta (aSx aTheta : ℝ) : ℝ := aTheta / aSx

/-- Definitional formula for `sigmaTheta`. -/
lemma sigmaTheta_def : sigmaTheta = fun aSx aTheta ↦ aTheta / aSx := by rfl

/-- Evaluation formula for `sigmaTheta`. -/
@[simp, grind =] lemma sigmaTheta_apply (aSx aTheta : ℝ) :
    sigmaTheta aSx aTheta = aTheta / aSx := by rfl

/-- Power-law scaling exponent $n(\sigma_2 - \sigma_1) + m\sigma_\Theta + (2\sigma_1 - \sigma_2)$
for the $(n, m)$-order mixed streamwise velocity–temperature moment. -/
def momentExponent (sigma1 sigma2 sigmaTheta : ℝ) (n m : ℕ) : ℝ :=
  n * (sigma2 - sigma1) + m * sigmaTheta + (2 * sigma1 - sigma2)

/-- Definitional formula for `momentExponent`. -/
lemma momentExponent_def : momentExponent = fun sigma1 sigma2 sigmaTheta : ℝ ↦
    fun n m : ℕ ↦ (n : ℝ) * (sigma2 - sigma1) + m * sigmaTheta + (2 * sigma1 - sigma2) := by rfl

/-- Evaluation formula for `momentExponent`. -/
@[simp, grind =] lemma momentExponent_apply (sigma1 sigma2 sigmaTheta : ℝ) (n m : ℕ) :
    momentExponent sigma1 sigma2 sigmaTheta n m =
      n * (sigma2 - sigma1) + m * sigmaTheta + (2 * sigma1 - sigma2) := by rfl

/-- Difference $\sigma_2 - \sigma_1 = (a_{Sx} - a_{St}) / a_{Sx}$ when $a_{Sx} \ne 0$. -/
theorem sigmaTwo_sub_sigmaOne {aSx : ℝ} (ha : aSx ≠ 0) (aSt aSs : ℝ) :
    sigmaTwo aSx aSt aSs - sigmaOne aSx aSt aSs = (aSx - aSt) / aSx := by
  simp only [sigmaOne_apply, sigmaTwo_apply]; field_simp; ring

/-- Order-independent anomalous intermittency offset $2\sigma_1 - \sigma_2 = a_{Ss} / a_{Sx}$
when $a_{Sx} \ne 0$. -/
theorem two_mul_sigmaOne_sub_sigmaTwo {aSx : ℝ} (ha : aSx ≠ 0) (aSt aSs : ℝ) :
    2 * sigmaOne aSx aSt aSs - sigmaTwo aSx aSt aSs = aSs / aSx := by
  simp only [sigmaOne_apply, sigmaTwo_apply]; field_simp; ring

/-- Group-ratio formula for the $(n, m)$ moment scaling exponent when $a_{Sx} \ne 0$. -/
theorem momentExponent_eq_groupRatio {aSx : ℝ} (ha : aSx ≠ 0) (aSt aTheta aSs : ℝ) (n m : ℕ) :
    momentExponent (sigmaOne aSx aSt aSs) (sigmaTwo aSx aSt aSs) (sigmaTheta aSx aTheta) n m =
      (n * (aSx - aSt) + m * aTheta + aSs) / aSx := by
  rw [momentExponent_apply, sigmaTwo_sub_sigmaOne ha, two_mul_sigmaOne_sub_sigmaTwo ha,
    sigmaTheta_apply]
  field_simp

/-- First-order velocity moment exponent $(n, m) = (1, 0)$ equals $\sigma_1$. -/
theorem momentExponent_one_zero (sigma1 sigma2 sigmaTheta : ℝ) :
    momentExponent sigma1 sigma2 sigmaTheta 1 0 = sigma1 := by simp; ring

/-- Second-order velocity moment exponent $(n, m) = (2, 0)$ equals $\sigma_2$. -/
theorem momentExponent_two_zero (sigma1 sigma2 sigmaTheta : ℝ) :
    momentExponent sigma1 sigma2 sigmaTheta 2 0 = sigma2 := by simp; ring

/-- First-order temperature moment exponent $(n, m) = (0, 1)$ equals
$\sigma_\Theta + (2\sigma_1 - \sigma_2)$. -/
theorem momentExponent_zero_one (sigma1 sigma2 sigmaTheta : ℝ) :
    momentExponent sigma1 sigma2 sigmaTheta 0 1 = sigmaTheta + (2 * sigma1 - sigma2) := by simp

/-- Zeroth-order offset $(n, m) = (0, 0)$ isolates the anomalous term $2\sigma_1 - \sigma_2$. -/
theorem momentExponent_zero_zero (sigma1 sigma2 sigmaTheta : ℝ) :
    momentExponent sigma1 sigma2 sigmaTheta 0 0 = 2 * sigma1 - sigma2 := by simp

/-- The $(0, 1)$ temperature exponent equals $\sigma_\Theta$ iff $2\sigma_1 - \sigma_2 = 0$. -/
theorem momentExponent_zero_one_eq_sigmaTheta_iff (sigma1 sigma2 sigmaTheta : ℝ) :
    momentExponent sigma1 sigma2 sigmaTheta 0 1 = sigmaTheta ↔ 2 * sigma1 - sigma2 = 0 := by
  rw [momentExponent_zero_one]; exact add_eq_left

/-! ### 2. Characteristic ODE, Lie generator link, and closed-form integrations -/

/-- Characteristic invariant-surface ODE
$(a_{Sx} x_2 + a_{x_2}) H'(x_2) = A H(x_2) + a_H$ on `D : Set ℝ`. -/
def SatisfiesCharMomentODE (aSx ax2 A aH : ℝ) (D : Set ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ x2 ∈ D, DifferentiableAt ℝ H x2 ∧ (aSx * x2 + ax2) * deriv H x2 = A * H x2 + aH

/-- Definitional unfolding of `SatisfiesCharMomentODE`. -/
lemma satisfiesCharMomentODE_def : SatisfiesCharMomentODE = fun aSx ax2 A aH D H ↦
    ∀ x2 ∈ D, DifferentiableAt ℝ H x2 ∧ (aSx * x2 + ax2) * deriv H x2 = A * H x2 + aH := by rfl

/-- Characterization of `SatisfiesCharMomentODE`. -/
@[grind =] lemma satisfiesCharMomentODE_iff {aSx ax2 A aH : ℝ} {D : Set ℝ} {H : ℝ → ℝ} :
    SatisfiesCharMomentODE aSx ax2 A aH D H ↔
      ∀ x2 ∈ D, DifferentiableAt ℝ H x2 ∧ (aSx * x2 + ax2) * deriv H x2 = A * H x2 + aH := by
  exact Iff.rfl

/-- Domain monotonicity for `SatisfiesCharMomentODE`. -/
theorem SatisfiesCharMomentODE.mono {aSx ax2 A aH : ℝ} {D₁ D₂ : Set ℝ} {H : ℝ → ℝ}
    (h : SatisfiesCharMomentODE aSx ax2 A aH D₂ H) (hsub : D₁ ⊆ D₂) :
    SatisfiesCharMomentODE aSx ax2 A aH D₁ H := fun x2 hx2 ↦ h x2 (hsub hx2)

/-- Pointwise differentiability from `SatisfiesCharMomentODE`. -/
theorem SatisfiesCharMomentODE.differentiableAt {aSx ax2 A aH : ℝ} {D : Set ℝ} {H : ℝ → ℝ}
    (h : SatisfiesCharMomentODE aSx ax2 A aH D H) {x2 : ℝ} (hx2 : x2 ∈ D) :
    DifferentiableAt ℝ H x2 := (h x2 hx2).1

/-- Pointwise ODE identity from `SatisfiesCharMomentODE`. -/
theorem SatisfiesCharMomentODE.ode_eq {aSx ax2 A aH : ℝ} {D : Set ℝ} {H : ℝ → ℝ}
    (h : SatisfiesCharMomentODE aSx ax2 A aH D H) {x2 : ℝ} (hx2 : x2 ∈ D) :
    (aSx * x2 + ax2) * deriv H x2 = A * H x2 + aH := (h x2 hx2).2

private lemma single0_eq_const_fin1 (x2 : ℝ) :
    WithLp.ofLp (single (0 : Fin 1) x2) = fun _ : Fin 1 ↦ x2 := by
  ext j; fin_cases j; simp

private lemma fderiv_fin1_profile {Ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {x2 : ℝ}
    (hd : DifferentiableAt ℝ (fun r ↦ Ψ (fun _ ↦ r) 0) x2) :
    fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ Ψ (WithLp.ofLp x') 0) (single 0 x2)
      (single 0 1) = deriv (fun r ↦ Ψ (fun _ ↦ r) 0) x2 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := proj (𝕜 := ℝ) (0 : Fin 1)
  have hfun : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ Ψ (WithLp.ofLp x') 0) =
      (fun r ↦ Ψ (fun _ ↦ r) 0) ∘ L := by ext x'; congr 1; ext j; fin_cases j; rfl
  have hd' : HasDerivAt (fun r ↦ Ψ (fun _ ↦ r) 0)
      (deriv (fun r ↦ Ψ (fun _ ↦ r) 0) (L (single 0 x2))) (L (single 0 x2)) := by
    simpa [L] using hd.hasDerivAt
  rw [hfun, (hd'.comp_hasFDerivAt (single 0 x2) L.hasFDerivAt).fderiv]; simp [L]

/-- Equivalence between invariance of a 1D wall-normal moment profile `Ψ` under the reduced
MPC infinitesimal generator and `SatisfiesCharMomentODE`. -/
theorem groupInvariant_iff_satisfiesCharMomentODE (p : MPCGroupParams) (n m : ℕ)
    (i : Fin n → Fin 3) (D : Set ℝ) (Ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hdiff : ∀ x2 ∈ D, DifferentiableAt ℝ (fun r ↦ Ψ (fun _ ↦ r) 0) x2) :
    (∀ x2 ∈ D, ∀ k : Fin 1,
      infinitesimalGen (fun x _ _ ↦ mpcInfinitesimalSpace p (single 1 (x 0)) 1)
        (fun _ y _ ↦ mpcInfinitesimalH p n m i (y 0))
        (fun x' y' ↦ y' k - Ψ (WithLp.ofLp x') k)
        (single 0 x2) (Ψ (WithLp.ofLp (single 0 x2))) = 0) ↔
      SatisfiesCharMomentODE p.aSx (p.ax 1) (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)
        (p.aH n m i) D (fun r ↦ Ψ (fun _ ↦ r) 0) := by
  let ξ : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun x _ _ ↦ mpcInfinitesimalSpace p (single 1 (x 0)) 1
  let η : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun _ y _ ↦ mpcInfinitesimalH p n m i (y 0)
  rw [satisfiesCharMomentODE_iff]
  refine forall₂_congr fun x2 hx2 ↦ ?_
  have hinv := infinitesimalGen_invariantSurface_iff ξ η
    (fun x' ↦ Ψ (WithLp.ofLp x')) (single (0 : Fin 1) x2)
  have hsimp : (∀ k : Fin 1,
      ∑ j : Fin 1, ξ (single 0 x2) (Ψ (WithLp.ofLp (single 0 x2))) j *
        fderiv ℝ (fun x' ↦ Ψ (WithLp.ofLp x') k) (single 0 x2) (single j 1) =
      η (single 0 x2) (Ψ (WithLp.ofLp (single 0 x2))) k) ↔
      (p.aSx * x2 + p.ax 1) * deriv (fun r ↦ Ψ (fun _ ↦ r) 0) x2 =
        (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs) * Ψ (fun _ ↦ x2) 0 + p.aH n m i := by
    rw [Fin.forall_fin_one]
    simp only [Fin.sum_univ_one, Fin.isValue, ξ, η, mpcInfinitesimalSpace_apply,
      mpcInfinitesimalH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ite_true, single0_eq_const_fin1, fderiv_fin1_profile (hdiff x2 hx2)]
  exact hinv.trans (hsimp.trans ⟨fun h ↦ ⟨hdiff x2 hx2, h⟩, fun h ↦ h.2⟩)

/-- A differentiable 1D wall-normal moment profile `Ψ` invariant under the MPC infinitesimal
generator satisfies `SatisfiesCharMomentODE`. -/
theorem groupInvariant_satisfiesCharMomentODE (p : MPCGroupParams) (n m : ℕ)
    (i : Fin n → Fin 3) (D : Set ℝ) (Ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hdiff : ∀ x2 ∈ D, DifferentiableAt ℝ (fun r ↦ Ψ (fun _ ↦ r) 0) x2)
    (hinv : ∀ x2 ∈ D, ∀ k : Fin 1,
      infinitesimalGen (fun x _ _ ↦ mpcInfinitesimalSpace p (single 1 (x 0)) 1)
        (fun _ y _ ↦ mpcInfinitesimalH p n m i (y 0))
        (fun x' y' ↦ y' k - Ψ (WithLp.ofLp x') k)
        (single 0 x2) (Ψ (WithLp.ofLp (single 0 x2))) = 0) :
    SatisfiesCharMomentODE p.aSx (p.ax 1) (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)
      (p.aH n m i) D (fun r ↦ Ψ (fun _ ↦ r) 0) :=
  (groupInvariant_iff_satisfiesCharMomentODE p n m i D Ψ hdiff).mp hinv

/-- A fully developed 3D one-point channel moment `fun x : Vec3 ↦ fun _ ↦ H (x 1)` invariant
under the 3D MPC generator satisfies the 1D characteristic ODE `SatisfiesCharMomentODE`. -/
theorem developedChannel_invariant_satisfiesCharMomentODE (p : MPCGroupParams) (n m : ℕ)
    (i : Fin n → Fin 3) (D : Set ℝ) (H : ℝ → ℝ)
    (hdiff : ∀ x2 ∈ D, DifferentiableAt ℝ H x2)
    (hinv : ∀ x : Vec3, x 1 ∈ D → ∀ k : Fin 1,
      infinitesimalGen (fun y _ ↦ mpcInfinitesimalSpace p y)
        (fun _ y _ ↦ mpcInfinitesimalH p n m i (y 0))
        (fun x' y' ↦ y' k - H (x' 1)) x (fun _ ↦ H (x 1)) = 0) :
    SatisfiesCharMomentODE p.aSx (p.ax 1) (n * (p.aSx - p.aSt) + m * p.aTheta + p.aSs)
      (p.aH n m i) D H := by
  rw [satisfiesCharMomentODE_iff]; intro x2 hx2; refine ⟨hdiff x2 hx2, ?_⟩
  let x₀ : Vec3 := single (1 : Fin 3) x2
  have hx₀ : x₀ 1 = x2 := by simp [x₀]
  have hsurf := (infinitesimalGen_invariantSurface_iff
    (fun y _ ↦ mpcInfinitesimalSpace p y) (fun _ y _ ↦ mpcInfinitesimalH p n m i (y 0))
    (fun x' _ ↦ H (x' 1)) x₀).mp (hinv x₀ (by simpa [hx₀] using hx2)) 0
  let L₁ : Vec3 →L[ℝ] ℝ := proj (𝕜 := ℝ) (1 : Fin 3)
  have hfun : (fun x' : Vec3 ↦ H (x' 1)) = H ∘ L₁ := rfl
  have hd' : HasDerivAt H (deriv H x2) (L₁ x₀) := by
    simpa [L₁, hx₀] using (hdiff x2 hx2).hasDerivAt
  rw [Fin.sum_univ_three, hfun, (hd'.comp_hasFDerivAt x₀ L₁.hasFDerivAt).fderiv] at hsurf
  have hL (j : Fin 3) :
      (deriv H x2 • L₁) (single j (1 : ℝ)) = if j = 1 then deriv H x2 else 0 := by
    simp [L₁, PiLp.single_apply, eq_comm]
  simpa [hL, mpcInfinitesimalSpace_apply, mpcInfinitesimalH_apply, hx₀] using hsurf

private lemma shiftedDomain_eq_Ioi (aSx ax2 : ℝ) :
    {x2 : ℝ | 0 < x2 + ax2 / aSx} = Ioi (-ax2 / aSx) := by
  ext x2; rw [mem_Ioi, neg_div]
  change 0 < x2 + ax2 / aSx ↔ -(ax2 / aSx) < x2; constructor <;> intro h <;> linarith

private lemma shiftedDomain_zero_eq_Ioi (aSx : ℝ) : {x2 : ℝ | 0 < x2 + 0 / aSx} = Ioi 0 := by
  ext x2; simp

private lemma hasDerivAt_add_const_id (x2 c : ℝ) : HasDerivAt (fun y : ℝ ↦ y + c) 1 x2 := by
  simpa using (hasDerivAt_id x2).add_const c

/-- **Power-law integration of the characteristic ODE** (`\eqref{inv_sol}`): when `aSx ≠ 0` and
`A ≠ 0`, `H` solves `SatisfiesCharMomentODE aSx ax2 A aH` on `{x2 | 0 < x2 + ax2 / aSx}` iff
`H x2 = C * (x2 + ax2 / aSx) ^ (A / aSx) - aH / A` for some constant `C : ℝ`. -/
theorem satisfiesCharMomentODE_iff_powerLaw {aSx ax2 A aH : ℝ} (haSx : aSx ≠ 0) (hA : A ≠ 0)
    (H : ℝ → ℝ) :
    SatisfiesCharMomentODE aSx ax2 A aH {x2 | 0 < x2 + ax2 / aSx} H ↔
      ∃ C : ℝ, ∀ x2 ∈ {x2 : ℝ | 0 < x2 + ax2 / aSx},
        H x2 = C * (x2 + ax2 / aSx) ^ (A / aSx) - aH / A := by
  let D : Set ℝ := {x2 : ℝ | 0 < x2 + ax2 / aSx}
  have hD_eq : D = Ioi (-ax2 / aSx) := shiftedDomain_eq_Ioi aSx ax2
  let q : ℝ := A / aSx
  constructor
  · intro hode
    let g : ℝ → ℝ := fun x2 ↦ (H x2 + aH / A) * (x2 + ax2 / aSx) ^ (-q)
    have hderiv_zero : ∀ x2 ∈ D, HasDerivAt g 0 x2 := fun x2 hx2 ↦ by
      have hx2_pos : 0 < x2 + ax2 / aSx := hx2
      have hr := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hx2_pos.ne')).comp x2
        (hasDerivAt_add_const_id x2 (ax2 / aSx))
      refine ((hode.differentiableAt hx2).hasDerivAt.add_const (aH / A) |>.fun_mul
        hr).congr_deriv ?_
      have hrpow : (x2 + ax2 / aSx) ^ (-q) = (x2 + ax2 / aSx) * (x2 + ax2 / aSx) ^ (-q - 1) := by
        calc (x2 + ax2 / aSx) ^ (-q)
            = (x2 + ax2 / aSx) ^ (1 : ℝ) * (x2 + ax2 / aSx) ^ (-q - 1) := by
                rw [← Real.rpow_add hx2_pos]; congr 1; ring
          _ = (x2 + ax2 / aSx) * (x2 + ax2 / aSx) ^ (-q - 1) := by rw [Real.rpow_one]
      have hzero : deriv H x2 * (x2 + ax2 / aSx) - q * (H x2 + aH / A) = 0 :=
        (mul_eq_zero.mp (by dsimp only [q]; field_simp; linear_combination A * hode.ode_eq hx2 :
          aSx * A * _ = 0)).resolve_left (mul_ne_zero haSx hA)
      dsimp only [Function.comp_apply]; rw [hrpow]
      linear_combination (x2 + ax2 / aSx) ^ (-q - 1) * hzero
    obtain ⟨C, hC⟩ := (hD_eq ▸ isOpen_Ioi).exists_is_const_of_deriv_eq_zero
      (hD_eq ▸ isPreconnected_Ioi)
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).differentiableAt.differentiableWithinAt)
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).deriv)
    refine ⟨C, fun x2 hx2 ↦ ?_⟩
    have hx2_pos : 0 < x2 + ax2 / aSx := hx2
    have hinv : (x2 + ax2 / aSx) ^ (-q) * (x2 + ax2 / aSx) ^ q = 1 := by
      rw [← Real.rpow_add hx2_pos, neg_add_cancel, Real.rpow_zero]
    linarith [show H x2 + aH / A = C * (x2 + ax2 / aSx) ^ q by
      rw [← mul_one (H x2 + aH / A), ← hinv, ← mul_assoc,
        show (H x2 + aH / A) * (x2 + ax2 / aSx) ^ (-q) = C from hC x2 hx2]]
  · rintro ⟨C, hC⟩; rw [satisfiesCharMomentODE_iff]; intro x2 hx2
    have hx2_pos : 0 < x2 + ax2 / aSx := hx2
    have hH := ((((Real.hasDerivAt_rpow_const (p := q) (Or.inl hx2_pos.ne')).comp x2
      (hasDerivAt_add_const_id x2 (ax2 / aSx))).const_mul C).sub_const
      (aH / A)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hD_eq ▸ isOpen_Ioi).mem_nhds hx2) hC)
    refine ⟨hH.differentiableAt, ?_⟩
    have hrpow : (x2 + ax2 / aSx) * (x2 + ax2 / aSx) ^ (q - 1) = (x2 + ax2 / aSx) ^ q := by
      calc (x2 + ax2 / aSx) * (x2 + ax2 / aSx) ^ (q - 1)
          = (x2 + ax2 / aSx) ^ (1 : ℝ) * (x2 + ax2 / aSx) ^ (q - 1) := by rw [Real.rpow_one]
        _ = (x2 + ax2 / aSx) ^ q := by rw [← Real.rpow_add hx2_pos]; congr 1; ring
    rw [hH.deriv, hC x2 hx2, show (aSx * x2 + ax2) * (C * (q * (x2 + ax2 / aSx) ^ (q - 1) * 1)) =
      aSx * C * q * ((x2 + ax2 / aSx) * (x2 + ax2 / aSx) ^ (q - 1)) by field_simp, hrpow]
    dsimp only [q]; field_simp; ring

/-- Uniqueness of the integration constant `C` in the power-law solution on any nonempty subset
of `{x2 | 0 < x2 + ax2 / aSx}`. -/
theorem powerLaw_coeff_unique {aSx ax2 q Hcl C₁ C₂ : ℝ} {S : Set ℝ}
    (hS_sub : S ⊆ {x2 : ℝ | 0 < x2 + ax2 / aSx}) (hS_ne : S.Nonempty)
    (h1 : ∀ x2 ∈ S, Hcl + C₁ * (x2 + ax2 / aSx) ^ q = Hcl + C₂ * (x2 + ax2 / aSx) ^ q) :
    C₁ = C₂ := by
  obtain ⟨x0, hx0⟩ := hS_ne
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos (hS_sub hx0) q).ne' (add_left_cancel (h1 x0 hx0))

/-- Moment-exponent form of the characteristic ODE integration (`\eqref{inv_sol}`) via
`momentExponent` of `(sigmaOne, sigmaTwo, sigmaTheta)`. -/
theorem satisfiesCharMomentODE_iff_momentExponent_powerLaw
    {aSx aSt aTheta aSs ax2 aH : ℝ} (n m : ℕ) (haSx : aSx ≠ 0)
    (hA : (n : ℝ) * (aSx - aSt) + m * aTheta + aSs ≠ 0) (H : ℝ → ℝ) :
    let A := (n : ℝ) * (aSx - aSt) + m * aTheta + aSs
    SatisfiesCharMomentODE aSx ax2 A aH {x2 | 0 < x2 + ax2 / aSx} H ↔
      ∃ C : ℝ, ∀ x2 ∈ {x2 : ℝ | 0 < x2 + ax2 / aSx}, H x2 = C * (x2 + ax2 / aSx) ^
        (momentExponent (sigmaOne aSx aSt aSs) (sigmaTwo aSx aSt aSs)
          (sigmaTheta aSx aTheta) n m) - aH / A := by
  dsimp only; rw [momentExponent_eq_groupRatio haSx]
  exact satisfiesCharMomentODE_iff_powerLaw haSx hA H

/-- Centerline limit (`x2 → 0⁺`) of a power-law solution when `ax2 = 0` and `A / aSx > 0`,
recovering `Hcl = -aH / A`. -/
theorem tendsto_powerLaw_at_zero {aSx A aH : ℝ} (haSx : aSx ≠ 0) (hA : A ≠ 0)
    (hq : 0 < A / aSx) {H : ℝ → ℝ} (hode : SatisfiesCharMomentODE aSx 0 A aH (Ioi 0) H) :
    Tendsto H (𝓝[>] 0) (𝓝 (-aH / A)) := by
  obtain ⟨C, hC⟩ := (satisfiesCharMomentODE_iff_powerLaw haSx hA H).mp
    (shiftedDomain_zero_eq_Ioi aSx ▸ hode)
  have htend0 : Tendsto (fun x2 : ℝ ↦ x2 ^ (A / aSx)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (A / aSx) (Or.inr hq.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hq.ne'] at ht
  have htendF : Tendsto (fun x2 : ℝ ↦ C * x2 ^ (A / aSx) - aH / A) (𝓝[>] 0) (𝓝 (-aH / A)) := by
    have h0 := ((tendsto_const_nhds (x := C)).mul htend0).sub (tendsto_const_nhds (x := aH / A))
    rwa [mul_zero, zero_sub, ← neg_div] at h0
  refine htendF.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x2 hx2 ↦ ?_)
  simpa using (hC x2 (by simpa [shiftedDomain_zero_eq_Ioi] using hx2)).symm

private lemma mul_add_ne_zero_of_div_pos {aSx ax2 x2 : ℝ} (haSx : aSx ≠ 0)
    (hx : 0 < x2 + ax2 / aSx) : aSx * x2 + ax2 ≠ 0 := by
  rw [show aSx * x2 + ax2 = aSx * (x2 + ax2 / aSx) by field_simp]
  exact mul_ne_zero haSx hx.ne'

/-- Degenerate `A = 0` logarithmic solution of `SatisfiesCharMomentODE` (`aSx ≠ 0`). -/
theorem satisfiesCharMomentODE_iff_log {aSx ax2 aH : ℝ} (haSx : aSx ≠ 0) (H : ℝ → ℝ) :
    SatisfiesCharMomentODE aSx ax2 0 aH {x2 | 0 < x2 + ax2 / aSx} H ↔
      ∃ C : ℝ, ∀ x2 ∈ {x2 : ℝ | 0 < x2 + ax2 / aSx},
        H x2 = (aH / aSx) * Real.log (x2 + ax2 / aSx) + C := by
  let D : Set ℝ := {x2 : ℝ | 0 < x2 + ax2 / aSx}
  have hD_eq : D = Ioi (-ax2 / aSx) := shiftedDomain_eq_Ioi aSx ax2
  constructor
  · intro hode
    let g : ℝ → ℝ := fun x2 ↦ H x2 - (aH / aSx) * Real.log (x2 + ax2 / aSx)
    have hderiv_zero : ∀ x2 ∈ D, HasDerivAt g 0 x2 := fun x2 hx2 ↦ by
      have hx2_pos : 0 < x2 + ax2 / aSx := hx2
      refine ((hode.differentiableAt hx2).hasDerivAt.fun_sub
        (((Real.hasDerivAt_log hx2_pos.ne').comp x2
          (hasDerivAt_add_const_id x2 (ax2 / aSx))).const_mul (aH / aSx))).congr_deriv ?_
      have hode_x2 := hode.ode_eq hx2; rw [zero_mul, zero_add] at hode_x2
      have hs_ne : x2 + ax2 / aSx ≠ 0 := hx2_pos.ne'
      have hax_ne := mul_add_ne_zero_of_div_pos haSx hx2_pos
      simpa using (mul_eq_zero.mp (by field_simp; linear_combination hode_x2 :
        (aSx * x2 + ax2) * (deriv H x2 - aH / aSx * (x2 + ax2 / aSx)⁻¹) = 0)).resolve_left hax_ne
    obtain ⟨C, hC⟩ := (hD_eq ▸ isOpen_Ioi).exists_is_const_of_deriv_eq_zero
      (hD_eq ▸ isPreconnected_Ioi)
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).differentiableAt.differentiableWithinAt)
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).deriv)
    exact ⟨C, fun x2 hx2 ↦ by have hCx2 : g x2 = C := hC x2 hx2; dsimp only [g] at hCx2; linarith⟩
  · rintro ⟨C, hC⟩; rw [satisfiesCharMomentODE_iff]; intro x2 hx2
    have hx2_pos : 0 < x2 + ax2 / aSx := hx2
    have hH := ((((Real.hasDerivAt_log hx2_pos.ne').comp x2
      (hasDerivAt_add_const_id x2 (ax2 / aSx))).const_mul (aH / aSx)).add_const
      C).congr_of_eventuallyEq (Filter.eventually_of_mem ((hD_eq ▸ isOpen_Ioi).mem_nhds hx2) hC)
    refine ⟨hH.differentiableAt, ?_⟩
    have hs_ne : x2 + ax2 / aSx ≠ 0 := hx2_pos.ne'
    have hax_ne := mul_add_ne_zero_of_div_pos haSx hx2_pos
    rw [hH.deriv, zero_mul, zero_add]; field_simp

/-- Degenerate `aSx = 0, ax2 ≠ 0` exponential solution of `SatisfiesCharMomentODE` (`A ≠ 0`) on
any open preconnected domain `D : Set ℝ`. -/
theorem satisfiesCharMomentODE_iff_exp {ax2 A aH : ℝ} (hax2 : ax2 ≠ 0) (hA : A ≠ 0)
    {D : Set ℝ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (H : ℝ → ℝ) :
    SatisfiesCharMomentODE 0 ax2 A aH D H ↔
      ∃ C : ℝ, ∀ x2 ∈ D, H x2 = C * Real.exp ((A / ax2) * x2) - aH / A := by
  let k : ℝ := A / ax2
  constructor
  · intro hode
    let g : ℝ → ℝ := fun x2 ↦ (H x2 + aH / A) * Real.exp (-(k * x2))
    have hderiv_zero : ∀ x2 ∈ D, HasDerivAt g 0 x2 := fun x2 hx2 ↦ by
      have hk : HasDerivAt (fun y ↦ -(k * y)) (-k) x2 := by
        simpa using ((hasDerivAt_id x2).const_mul k).fun_neg
      refine ((hode.differentiableAt hx2).hasDerivAt.add_const (aH / A) |>.fun_mul
        hk.exp).congr_deriv ?_
      have hode_x2 := hode.ode_eq hx2; rw [zero_mul, zero_add] at hode_x2
      have hz : deriv H x2 - k * (H x2 + aH / A) = 0 :=
        (mul_eq_zero.mp (by dsimp only [k]; field_simp; linear_combination hode_x2 :
          ax2 * _ = 0)).resolve_left hax2
      linear_combination Real.exp (-(k * x2)) * hz
    obtain ⟨C, hC⟩ := hD_open.exists_is_const_of_deriv_eq_zero hD_conn
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).differentiableAt.differentiableWithinAt)
      (fun x2 hx2 ↦ (hderiv_zero x2 hx2).deriv)
    refine ⟨C, fun x2 hx2 ↦ ?_⟩
    have hexp_inv : Real.exp (-(k * x2)) * Real.exp (k * x2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [show H x2 + aH / A = C * Real.exp (k * x2) by
      rw [← mul_one (H x2 + aH / A), ← hexp_inv, ← mul_assoc,
        show (H x2 + aH / A) * Real.exp (-(k * x2)) = C from hC x2 hx2]]
  · rintro ⟨C, hC⟩; rw [satisfiesCharMomentODE_iff]; intro x2 hx2
    have hlin : HasDerivAt (fun y : ℝ ↦ k * y) k x2 := by
      simpa using (hasDerivAt_id x2).const_mul k
    have hH := ((hlin.exp.const_mul C).sub_const (aH / A)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD_open.mem_nhds hx2) hC)
    refine ⟨hH.differentiableAt, ?_⟩
    rw [hH.deriv, hC x2 hx2, zero_mul, zero_add]; dsimp only [k]; field_simp; ring

/-! ### 3. Centerline deficit scaling law, exponential prefactor, and Case-1 sign repair -/

/-- **Case-1 counterexample (`\eqref{origin_prefactor}` sign mismatch)**: taking the positive
constant $C'_{1_{\{n\}}\Theta_{\{m\}}} = \exp(c' A) > 0$ in `\eqref{inv_sol}` makes
$(H_{cl} - H(x_2)) / (u_\tau^n \theta_\tau^m) < 0$ for all $x_2, u_\tau, \theta_\tau > 0$,
contradicting $\alpha' > 0$ in `\eqref{scaling_law}`–`\eqref{prefactor}`. -/
theorem strict_pos_prefactor_deficit_neg {aSx A aH c' uTau thetaTau x2 : ℝ}
    (hx2 : 0 < x2) (hu : 0 < uTau) (hth : 0 < thetaTau) (n m : ℕ) {H : ℝ → ℝ}
    (hC : H x2 = Real.exp (c' * A) * x2 ^ (A / aSx) - aH / A) :
    let Hcl := -aH / A; (Hcl - H x2) / (uTau ^ n * thetaTau ^ m) < 0 := by
  dsimp only
  have hpos := mul_pos (Real.exp_pos (c' * A)) (Real.rpow_pos_of_pos hx2 (A / aSx))
  exact div_neg_of_neg_of_pos (by rw [hC, neg_div]; linarith)
    (mul_pos (pow_pos hu n) (pow_pos hth m))

/-- Contradiction between the literal positive `\eqref{origin_prefactor}` constant and
`\eqref{scaling_law}`–`\eqref{prefactor}` with $\alpha' > 0$. -/
theorem not_deficit_scaling_law_of_pos_origin_prefactor
    {aSx A aH c' h uTau thetaTau alpha' beta' betaTheta' x2 : ℝ}
    (hh : 0 < h) (hx2 : 0 < x2) (hu : 0 < uTau) (hth : 0 < thetaTau) (halpha : 0 < alpha')
    (n m : ℕ) {H : ℝ → ℝ} (hC : H x2 = Real.exp (c' * A) * x2 ^ (A / aSx) - aH / A)
    (E : ℝ) :
    let Hcl := -aH / A
    (Hcl - H x2) / (uTau ^ n * thetaTau ^ m) ≠
      (alpha' * Real.exp (n * beta' + m * betaTheta')) * (x2 / h) ^ E := by
  dsimp only
  exact ne_of_lt ((strict_pos_prefactor_deficit_neg hx2 hu hth n m hC).trans
    (mul_pos (mul_pos halpha (Real.exp_pos _)) (Real.rpow_pos_of_pos (div_pos hx2 hh) E)))

/-- Algebraic derivation of `\eqref{scaling_law}`–`\eqref{prefactor}` from the negative branch
$H(x_2) = -\exp(c' A) x_2^{A / a_{Sx}} + H_{cl}$ with $c'$ independent of $(n, m)$. -/
theorem deficit_scaling_law_of_neg_powerLaw
    {aSx aSt aTheta aSs c' h uTau thetaTau Hcl : ℝ}
    (haSx : aSx ≠ 0) (hh : 0 < h) (hu : 0 < uTau) (hth : 0 < thetaTau) (n m : ℕ) {H : ℝ → ℝ}
    (hC : ∀ x2 > 0, H x2 = -Real.exp (c' * ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) *
      x2 ^ (((n : ℝ) * (aSx - aSt) + m * aTheta + aSs) / aSx) + Hcl) :
    let alpha' := Real.exp ((c' + Real.log h / aSx) * aSs)
    let beta' := (c' + Real.log h / aSx) * (aSx - aSt) - Real.log uTau
    let betaTheta' := (c' + Real.log h / aSx) * aTheta - Real.log thetaTau
    0 < alpha' ∧ ∀ x2 > 0, (Hcl - H x2) / (uTau ^ n * thetaTau ^ m) =
      (alpha' * Real.exp (n * beta' + m * betaTheta')) *
        (x2 / h) ^ (momentExponent (sigmaOne aSx aSt aSs) (sigmaTwo aSx aSt aSs)
          (sigmaTheta aSx aTheta) n m) := by
  dsimp only; refine ⟨Real.exp_pos _, fun x2 hx2 ↦ ?_⟩
  let A : ℝ := (n : ℝ) * (aSx - aSt) + m * aTheta + aSs
  let E : ℝ := A / aSx
  rw [momentExponent_eq_groupRatio haSx aSt aTheta aSs n m, hC x2 hx2]
  have hx2_fac : x2 ^ E = h ^ E * (x2 / h) ^ E := by
    rw [mul_comm (h ^ E), ← Real.mul_rpow (div_pos hx2 hh).le hh.le, div_mul_cancel₀ x2 hh.ne']
  rw [show Hcl - (-Real.exp (c' * A) * x2 ^ E + Hcl) = Real.exp (c' * A) * x2 ^ E by ring,
    hx2_fac, Real.rpow_def_of_pos hh E,
    show uTau ^ n = Real.exp (n * Real.log uTau) by rw [Real.exp_nat_mul, Real.exp_log hu],
    show thetaTau ^ m = Real.exp (m * Real.log thetaTau) by
      rw [Real.exp_nat_mul, Real.exp_log hth],
    ← mul_assoc (Real.exp (c' * A)), ← Real.exp_add, ← Real.exp_add, div_eq_mul_inv,
    mul_right_comm, ← div_eq_mul_inv, ← Real.exp_sub, ← Real.exp_add]
  congr 2; dsimp only [A, E]; field_simp; ring

/-- **Sharp Case-1 repair of `\eqref{origin_prefactor}`–`\eqref{prefactor}`**: starting from
`SatisfiesCharMomentODE` (`ax2 = 0`) and the negative branch $H(1) = -\exp(c' A) - a_H / A$,
the centerline deficit satisfies `\eqref{scaling_law}`–`\eqref{prefactor}` with `alpha' > 0`. -/
theorem deficit_scaling_law_of_signed_prefactor
    {aSx aSt aTheta aSs aH c' h uTau thetaTau : ℝ}
    (haSx : aSx ≠ 0) (hh : 0 < h) (hu : 0 < uTau) (hth : 0 < thetaTau)
    (n m : ℕ) (hA : (n : ℝ) * (aSx - aSt) + m * aTheta + aSs ≠ 0) {H : ℝ → ℝ}
    (hode : SatisfiesCharMomentODE aSx 0 ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs) aH
      (Ioi 0) H)
    (hbranch : H 1 = -Real.exp (c' * ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) -
      aH / ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) :
    let A := (n : ℝ) * (aSx - aSt) + m * aTheta + aSs
    let Hcl := -aH / A
    let alpha' := Real.exp ((c' + Real.log h / aSx) * aSs)
    let beta' := (c' + Real.log h / aSx) * (aSx - aSt) - Real.log uTau
    let betaTheta' := (c' + Real.log h / aSx) * aTheta - Real.log thetaTau
    0 < alpha' ∧ ∀ x2 > 0, (Hcl - H x2) / (uTau ^ n * thetaTau ^ m) =
      (alpha' * Real.exp (n * beta' + m * betaTheta')) *
        (x2 / h) ^ (momentExponent (sigmaOne aSx aSt aSs) (sigmaTwo aSx aSt aSs)
          (sigmaTheta aSx aTheta) n m) := by
  obtain ⟨C, hC⟩ := (satisfiesCharMomentODE_iff_powerLaw haSx hA H).mp
    (shiftedDomain_zero_eq_Ioi aSx ▸ hode)
  have hC_eq : C = -Real.exp (c' * ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) := by
    have heq := hC 1 (by simp); simp only [zero_div, add_zero, Real.one_rpow, mul_one] at heq
    linarith [hbranch]
  have hC_pos : ∀ x2 > 0, H x2 =
      -Real.exp (c' * ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) *
        x2 ^ (((n : ℝ) * (aSx - aSt) + m * aTheta + aSs) / aSx) +
        (-aH / ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)) := fun x2 hx2 ↦ by
    simpa [hC_eq, zero_div, add_zero, sub_eq_add_neg, neg_div] using
      hC x2 (by simpa [shiftedDomain_zero_eq_Ioi] using hx2)
  simpa [neg_div] using deficit_scaling_law_of_neg_powerLaw haSx hh hu hth n m hC_pos

/-- Any solution of `SatisfiesCharMomentODE` (`ax2 = 0`, `aSx ≠ 0`, `A ≠ 0`) with
`H x0 < -aH / A` at some `x0 > 0` admits a unique `c' : ℝ` realizing `C = -Real.exp (c' * A)`. -/
theorem exists_neg_exp_constant_of_lt_centerline {aSx A aH x0 : ℝ}
    (haSx : aSx ≠ 0) (hA : A ≠ 0) (hx0 : 0 < x0) {H : ℝ → ℝ}
    (hode : SatisfiesCharMomentODE aSx 0 A aH (Ioi 0) H) (hlt : H x0 < -aH / A) :
    ∃! c' : ℝ, ∀ x2 > 0, H x2 = -Real.exp (c' * A) * x2 ^ (A / aSx) - aH / A := by
  obtain ⟨C, hC⟩ := (satisfiesCharMomentODE_iff_powerLaw haSx hA H).mp
    (shiftedDomain_zero_eq_Ioi aSx ▸ hode)
  have hCx0 := hC x0 (by simpa [shiftedDomain_zero_eq_Ioi] using hx0)
  simp only [zero_div, add_zero] at hCx0
  have hC_neg : C < 0 := by
    by_contra hle
    have hmul : 0 ≤ C * x0 ^ (A / aSx) :=
      mul_nonneg (not_lt.mp hle) (Real.rpow_pos_of_pos hx0 _).le
    rw [neg_div] at hlt; linarith
  let c' : ℝ := Real.log (-C) / A
  refine ⟨c', fun x2 hx2 ↦ ?_, fun c'' hc'' ↦ ?_⟩
  · have hCx2 := hC x2 (by simpa [shiftedDomain_zero_eq_Ioi] using hx2)
    simp only [zero_div, add_zero] at hCx2
    rw [hCx2, show Real.exp (c' * A) = -C by
      rw [show c' * A = Real.log (-C) by dsimp only [c']; field_simp]
      exact Real.exp_log (neg_pos.mpr hC_neg), neg_neg]
  · have heq0 := hc'' 1 zero_lt_one; have hC1 := hC 1 (by simp)
    simp only [zero_div, add_zero, Real.one_rpow, mul_one] at hC1 heq0
    dsimp only [c']; field_simp; rw [← show Real.exp (c'' * A) = -C by linarith, Real.log_exp]

/-! ### 4. Relative error metric and low-order parameter identifiability -/

/-- Relative $L^\infty$ fitting error
$\sup_{x_2 \in D} |(\mathrm{data}(x_2) - \mathrm{fit}(x_2)) / \mathrm{data}(x_2)|$
(`\eqref{fit}`). -/
def relLInfError (D : Set ℝ) (data fit : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |(data x - fit x) / data x|) '' D)

/-- Definitional formula for `relLInfError`. -/
lemma relLInfError_def : relLInfError =
    fun D data fit ↦ sSup ((fun x ↦ |(data x - fit x) / data x|) '' D) := by rfl

/-- Evaluation formula for `relLInfError`. -/
@[grind =] lemma relLInfError_apply (D : Set ℝ) (data fit : ℝ → ℝ) :
    relLInfError D data fit = sSup ((fun x ↦ |(data x - fit x) / data x|) '' D) := by rfl

/-- Non-negativity of `relLInfError`. -/
theorem relLInfError_nonneg (D : Set ℝ) (data fit : ℝ → ℝ) : 0 ≤ relLInfError D data fit :=
  relLInfError_apply D data fit ▸ Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

/-- Exact fit has zero relative $L^\infty$ error. -/
theorem relLInfError_self (D : Set ℝ) (data : ℝ → ℝ) : relLInfError D data data = 0 := by
  rw [relLInfError_apply]
  by_cases hD : D.Nonempty
  · rw [show (fun x ↦ |(data x - data x) / data x|) '' D = {0} by
      ext y; simp only [sub_self, zero_div, abs_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hD.some, hD.some_mem, hy.symm⟩⟩, csSup_singleton]
  · rw [not_nonempty_iff_eq_empty.mp hD, image_empty, Real.sSup_empty]

/-- Pointwise relative error is bounded by `relLInfError` on bounded sets. -/
theorem abs_relError_le_relLInfError {D : Set ℝ} {data fit : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |(data x - fit x) / data x|) '' D)) {x : ℝ} (hx : x ∈ D) :
    |(data x - fit x) / data x| ≤ relLInfError D data fit :=
  relLInfError_apply D data fit ▸ le_csSup hbdd ⟨x, hx, rfl⟩

/-- Uniform pointwise relative error bound `ε` controls `relLInfError` on nonempty `D`. -/
theorem relLInfError_le_of_forall {D : Set ℝ} (hD : D.Nonempty) {data fit : ℝ → ℝ} {ε : ℝ}
    (hbound : ∀ x ∈ D, |(data x - fit x) / data x| ≤ ε) : relLInfError D data fit ≤ ε :=
  relLInfError_apply D data fit ▸
    csSup_le (hD.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx)

/-- Pointwise absolute error bound recovered from `relLInfError` when `data x ≠ 0`. -/
theorem abs_sub_le_relLInfError_mul {D : Set ℝ} {data fit : ℝ → ℝ}
    (hbdd : BddAbove ((fun x ↦ |(data x - fit x) / data x|) '' D))
    {x : ℝ} (hx : x ∈ D) (hdata : data x ≠ 0) :
    |data x - fit x| ≤ relLInfError D data fit * |data x| :=
  (div_le_iff₀ (abs_pos.mpr hdata)).mp
    (by simpa [abs_div] using abs_relError_le_relLInfError hbdd hx)

/-- **Exponent identifiability from low-order moments**: matching `momentExponent` at
`(1, 0)`, `(2, 0)`, and `(0, 1)` uniquely determines `(sigma1, sigma2, sigmaTheta)` and
`momentExponent` for every `(n, m) : ℕ × ℕ`. -/
theorem momentExponent_determined_by_low_order
    {sigma1 sigma2 sigmaTheta sigma1' sigma2' sigmaTheta' : ℝ}
    (h10 : momentExponent sigma1 sigma2 sigmaTheta 1 0 =
      momentExponent sigma1' sigma2' sigmaTheta' 1 0)
    (h20 : momentExponent sigma1 sigma2 sigmaTheta 2 0 =
      momentExponent sigma1' sigma2' sigmaTheta' 2 0)
    (h01 : momentExponent sigma1 sigma2 sigmaTheta 0 1 =
      momentExponent sigma1' sigma2' sigmaTheta' 0 1) :
    sigma1 = sigma1' ∧ sigma2 = sigma2' ∧ sigmaTheta = sigmaTheta' ∧
      ∀ n m : ℕ, momentExponent sigma1 sigma2 sigmaTheta n m =
        momentExponent sigma1' sigma2' sigmaTheta' n m := by
  rw [momentExponent_one_zero, momentExponent_one_zero] at h10
  rw [momentExponent_two_zero, momentExponent_two_zero] at h20
  rw [momentExponent_zero_one, momentExponent_zero_one] at h01
  have hth : sigmaTheta = sigmaTheta' := by linarith
  exact ⟨h10, h20, hth, fun n m ↦ by simp only [momentExponent_apply, h10, h20, hth]⟩

/-- Existence and uniqueness of scaling exponents `(sigma1, sigma2, sigmaTheta)` matching
prescribed low-order exponents `(e10, e20, e01)` at `(1, 0), (2, 0), (0, 1)`. -/
theorem existsUnique_momentExponent_params_of_low_order (e10 e20 e01 : ℝ) :
    ∃! p : ℝ × ℝ × ℝ, momentExponent p.1 p.2.1 p.2.2 1 0 = e10 ∧
      momentExponent p.1 p.2.1 p.2.2 2 0 = e20 ∧ momentExponent p.1 p.2.1 p.2.2 0 1 = e01 := by
  refine ⟨(e10, e20, e01 - (2 * e10 - e20)), ?_, ?_⟩
  · dsimp only; rw [momentExponent_one_zero, momentExponent_two_zero, momentExponent_zero_one]
    exact ⟨rfl, rfl, by ring⟩
  · rintro ⟨s1, s2, st⟩ ⟨h10, h20, h01⟩
    rw [momentExponent_one_zero] at h10; rw [momentExponent_two_zero] at h20
    rw [momentExponent_zero_one] at h01; ext <;> dsimp only <;> linarith

/-- Exponential prefactor $C'_{nm} = \alpha' \exp(n \beta' + m \beta'_\Theta)$
(`\eqref{prefactor}`). -/
def scalingPrefactor (alpha' beta' betaTheta' : ℝ) (n m : ℕ) : ℝ :=
  alpha' * Real.exp (n * beta' + m * betaTheta')

/-- Definitional formula for `scalingPrefactor`. -/
lemma scalingPrefactor_def : scalingPrefactor =
    fun alpha' beta' betaTheta' : ℝ ↦ fun n m : ℕ ↦
      alpha' * Real.exp (n * beta' + m * betaTheta') := by rfl

/-- Evaluation formula for `scalingPrefactor`. -/
@[simp, grind =] lemma scalingPrefactor_apply (alpha' beta' betaTheta' : ℝ) (n m : ℕ) :
    scalingPrefactor alpha' beta' betaTheta' n m =
      alpha' * Real.exp (n * beta' + m * betaTheta') := by rfl

/-- Prefactor specialization at `(1, 0)`: `C'_{10} = \alpha' \exp(\beta')`. -/
theorem scalingPrefactor_one_zero (alpha' beta' betaTheta' : ℝ) :
    scalingPrefactor alpha' beta' betaTheta' 1 0 = alpha' * Real.exp beta' := by simp

/-- Prefactor specialization at `(2, 0)`: `C'_{20} = \alpha' \exp(2\beta')`. -/
theorem scalingPrefactor_two_zero (alpha' beta' betaTheta' : ℝ) :
    scalingPrefactor alpha' beta' betaTheta' 2 0 = alpha' * Real.exp (2 * beta') := by simp

/-- Prefactor specialization at `(0, 1)`: `C'_{01} = \alpha' \exp(\beta'_\Theta)`. -/
theorem scalingPrefactor_zero_one (alpha' beta' betaTheta' : ℝ) :
    scalingPrefactor alpha' beta' betaTheta' 0 1 = alpha' * Real.exp betaTheta' := by simp

/-- Prefactor specialization at `(0, 2)`: `C'_{02} = \alpha' \exp(2\beta'_\Theta)`. -/
theorem scalingPrefactor_zero_two (alpha' beta' betaTheta' : ℝ) :
    scalingPrefactor alpha' beta' betaTheta' 0 2 = alpha' * Real.exp (2 * betaTheta') := by simp

/-- Prefactor specialization at `(1, 1)`: `C'_{11} = \alpha' \exp(\beta' + \beta'_\Theta)`. -/
theorem scalingPrefactor_one_one (alpha' beta' betaTheta' : ℝ) :
    scalingPrefactor alpha' beta' betaTheta' 1 1 = alpha' * Real.exp (beta' + betaTheta') := by
  simp

/-- Exact consistency identities relating the five order-`≤ 2` prefactors
`(C'_{10}, C'_{20}, C'_{01}, C'_{02}, C'_{11})` used in Section 4.2. -/
theorem prefactor_low_order_consistency (alpha' beta' betaTheta' : ℝ) :
    let C10 := scalingPrefactor alpha' beta' betaTheta' 1 0
    let C20 := scalingPrefactor alpha' beta' betaTheta' 2 0
    let C01 := scalingPrefactor alpha' beta' betaTheta' 0 1
    let C02 := scalingPrefactor alpha' beta' betaTheta' 0 2
    let C11 := scalingPrefactor alpha' beta' betaTheta' 1 1
    C10 * C11 = C20 * C01 ∧ C10 ^ 2 * C02 = C01 ^ 2 * C20 ∧ C20 * C02 = C11 ^ 2 := by
  dsimp only
  simp only [scalingPrefactor_one_zero, scalingPrefactor_two_zero, scalingPrefactor_zero_one,
    scalingPrefactor_zero_two, scalingPrefactor_one_one, two_mul, Real.exp_add]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Prefactor identifiability and order-`≤ 2` consistency**: positive `(C10, C20, C01)`
uniquely determine `(alpha', beta', betaTheta')` with `0 < alpha'`, simultaneously reproducing
`(C02, C11)` under the order-`≤ 2` consistency equations. -/
theorem prefactor_determined_by_low_order {C10 C20 C01 C02 C11 : ℝ}
    (h10 : 0 < C10) (h20 : 0 < C20) (h01 : 0 < C01)
    (hcons1 : C10 * C11 = C20 * C01) (hcons2 : C10 ^ 2 * C02 = C01 ^ 2 * C20) :
    ∃! p : ℝ × ℝ × ℝ, 0 < p.1 ∧ scalingPrefactor p.1 p.2.1 p.2.2 1 0 = C10 ∧
      scalingPrefactor p.1 p.2.1 p.2.2 2 0 = C20 ∧ scalingPrefactor p.1 p.2.1 p.2.2 0 1 = C01 ∧
      scalingPrefactor p.1 p.2.1 p.2.2 0 2 = C02 ∧
      scalingPrefactor p.1 p.2.1 p.2.2 1 1 = C11 := by
  let a0 : ℝ := C10 ^ 2 / C20
  let b0 : ℝ := Real.log (C20 / C10)
  let bt0 : ℝ := Real.log (C01 * C20 / C10 ^ 2)
  have heb : Real.exp b0 = C20 / C10 := Real.exp_log (div_pos h20 h10)
  have hebt : Real.exp bt0 = C01 * C20 / C10 ^ 2 :=
    Real.exp_log (div_pos (mul_pos h01 h20) (pow_pos h10 2))
  refine ⟨(a0, b0, bt0), ⟨div_pos (pow_pos h10 2) h20, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [a0]; rw [scalingPrefactor_one_zero, heb]; field_simp
  · dsimp only [a0]; rw [scalingPrefactor_two_zero, two_mul, Real.exp_add, heb]; field_simp
  · dsimp only [a0]; rw [scalingPrefactor_zero_one, hebt]; field_simp
  · dsimp only [a0]; rw [scalingPrefactor_zero_two, two_mul, Real.exp_add, hebt,
      show C02 = C01 ^ 2 * C20 / C10 ^ 2 by field_simp [h10.ne']; linarith]; field_simp
  · dsimp only [a0]; rw [scalingPrefactor_one_one, Real.exp_add, heb, hebt,
      show C11 = C20 * C01 / C10 by field_simp [h10.ne']; linarith]; field_simp
  · rintro ⟨a, b, bt⟩ ⟨ha_pos, p10, p20, p01, _, _⟩
    dsimp only at ha_pos p10 p20 p01
    rw [scalingPrefactor_one_zero] at p10
    rw [scalingPrefactor_two_zero, two_mul, Real.exp_add] at p20
    rw [scalingPrefactor_zero_one] at p01
    have heb' : Real.exp b = C20 / C10 := by
      field_simp [h10.ne']; linear_combination p20 - Real.exp b * p10
    have ha_eq : a = a0 := by
      dsimp only [a0]; rw [← p20, ← p10]; field_simp [ha_pos.ne', Real.exp_ne_zero b]
    have hebt' : Real.exp bt = C01 * C20 / C10 ^ 2 := by
      rw [← p01, ha_eq]; dsimp only [a0]; field_simp
    exact Prod.ext ha_eq (Prod.ext (by dsimp only [b0]; rw [← heb', Real.log_exp])
      (by dsimp only [bt0]; rw [← hebt', Real.log_exp]))

/-- Two positive-prefactor exponential laws agreeing at `(1, 0), (2, 0), (0, 1)` agree on all
moment orders `(n, m) : ℕ × ℕ`. -/
theorem scalingPrefactor_eq_of_low_order {a₁ b₁ bt₁ a₂ b₂ bt₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h10 : scalingPrefactor a₁ b₁ bt₁ 1 0 = scalingPrefactor a₂ b₂ bt₂ 1 0)
    (h20 : scalingPrefactor a₁ b₁ bt₁ 2 0 = scalingPrefactor a₂ b₂ bt₂ 2 0)
    (h01 : scalingPrefactor a₁ b₁ bt₁ 0 1 = scalingPrefactor a₂ b₂ bt₂ 0 1) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ bt₁ = bt₂ ∧
      ∀ n m : ℕ, scalingPrefactor a₁ b₁ bt₁ n m = scalingPrefactor a₂ b₂ bt₂ n m := by
  let C10 := scalingPrefactor a₁ b₁ bt₁ 1 0
  let C20 := scalingPrefactor a₁ b₁ bt₁ 2 0
  let C01 := scalingPrefactor a₁ b₁ bt₁ 0 1
  have h10_pos : 0 < C10 := mul_pos ha₁ (Real.exp_pos _)
  obtain ⟨hc1, hc2, _⟩ := prefactor_low_order_consistency a₁ b₁ bt₁
  obtain ⟨p, _, hp_uniq⟩ := prefactor_determined_by_low_order
    h10_pos (mul_pos ha₁ (Real.exp_pos _)) (mul_pos ha₁ (Real.exp_pos _)) hc1 hc2
  have hp1 := hp_uniq (a₁, b₁, bt₁) ⟨ha₁, rfl, rfl, rfl, rfl, rfl⟩
  have h02' : scalingPrefactor a₂ b₂ bt₂ 0 2 = scalingPrefactor a₁ b₁ bt₁ 0 2 :=
    mul_left_cancel₀ (pow_pos h10_pos 2).ne' (by
      calc C10 ^ 2 * scalingPrefactor a₂ b₂ bt₂ 0 2
          = scalingPrefactor a₂ b₂ bt₂ 1 0 ^ 2 * scalingPrefactor a₂ b₂ bt₂ 0 2 := by rw [← h10]
        _ = scalingPrefactor a₂ b₂ bt₂ 0 1 ^ 2 * scalingPrefactor a₂ b₂ bt₂ 2 0 :=
            (prefactor_low_order_consistency a₂ b₂ bt₂).2.1
        _ = C01 ^ 2 * C20 := by rw [← h01, ← h20]
        _ = C10 ^ 2 * scalingPrefactor a₁ b₁ bt₁ 0 2 := hc2.symm)
  have h11' : scalingPrefactor a₂ b₂ bt₂ 1 1 = scalingPrefactor a₁ b₁ bt₁ 1 1 :=
    mul_left_cancel₀ h10_pos.ne' (by
      calc C10 * scalingPrefactor a₂ b₂ bt₂ 1 1
          = scalingPrefactor a₂ b₂ bt₂ 1 0 * scalingPrefactor a₂ b₂ bt₂ 1 1 := by rw [← h10]
        _ = scalingPrefactor a₂ b₂ bt₂ 2 0 * scalingPrefactor a₂ b₂ bt₂ 0 1 :=
            (prefactor_low_order_consistency a₂ b₂ bt₂).1
        _ = C20 * C01 := by rw [← h20, ← h01]
        _ = C10 * scalingPrefactor a₁ b₁ bt₁ 1 1 := hc1.symm)
  have heq : (a₁, b₁, bt₁) = (a₂, b₂, bt₂) :=
    hp1.trans (hp_uniq (a₂, b₂, bt₂) ⟨ha₂, h10.symm, h20.symm, h01.symm, h02', h11'⟩).symm
  rcases Prod.ext_iff.mp heq with ⟨ha, hbc⟩; rcases Prod.ext_iff.mp hbc with ⟨hb, hbt⟩
  dsimp only at ha hb hbt; exact ⟨ha, hb, hbt, fun n m ↦ by rw [ha, hb, hbt]⟩

/-! ### 5. Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- **Witness 1 (Turbulent shear MPC ensemble)**: for every `(nu, alpha : ℝ)`, there exists a
uniform 2-state `Bool` ensemble of Couette shear flows (`couetteShearVel3D` with shear rates `1`
and `3`) and linear temperature profiles satisfying `IsClassicalChannelSystem`,
`IsRegularMPCEnsemble`, and `IsMPCSolution`, with nonzero stress and heat flux for `x 0 ≠ 0`. -/
theorem exists_nontrivial_regular_mpc_ensemble (nu alpha : ℝ) :
    ∃ (Ωp : Type) (_ : MeasureSpace Ωp) (μ : Measure Ωp) (_ : IsProbabilityMeasure μ)
      (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ),
      (∀ w, IsClassicalChannelSystem nu alpha univ univ (u w) (p w) (theta w)) ∧
      IsRegularMPCEnsemble μ nu alpha univ univ u p theta ∧
      IsMPCSolution (ensembleMPCHierarchy μ u p theta) nu alpha univ univ ∧
      (∀ (x : Vec3) (t : ℝ), x 0 ≠ 0 →
        twoPointFluctCorr μ u 1 1 x 0 t ≠ 0 ∧ onePointFluctCorr μ u 1 1 x t ≠ 0) ∧
      (∀ (x : Vec3) (t : ℝ), x 0 ≠ 0 →
        ensembleAvg μ (fun w ↦
          fluctuation μ (fun w' ↦ u w' x t 1) w *
          fluctuation μ (fun w' ↦ theta w' x t) w) ≠ 0) := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  let ms : MeasureSpace Bool := ⟨μ⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem]
    norm_num [← two_mul, ENNReal.mul_inv_cancel]⟩
  let c : Bool → ℝ := fun w ↦ if w then 1 else 3
  let u : Bool → Vec3 → ℝ → Vec3 := fun w ↦ couetteShearVel3D (c w)
  let p : Bool → Vec3 → ℝ → ℝ := fun _ _ _ ↦ 0
  let theta : Bool → Vec3 → ℝ → ℝ := fun w x _ ↦ c w * x 0
  have havg_bool : ∀ f : Bool → ℝ, @ensembleAvg Bool ms μ ℝ _ _ f = (f true + f false) / 2 :=
    fun f ↦ by
      have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by norm_num
      rw [ensembleAvg_apply]; dsimp only [μ]
      rw [integral_add_measure (Integrable.of_finite.smul_measure hhalf)
          (Integrable.of_finite.smul_measure hhalf), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]; norm_num [ENNReal.toReal_div]; ring
  have hsys : ∀ w : Bool, IsClassicalChannelSystem nu alpha univ univ (u w) (p w) (theta w) := by
    intro w; rw [isClassicalChannelSystem_univ_iff]
    refine ⟨isClassicalNavierStokes3D_couetteShearVel3D zero_lt_one nu (c w) univ, ?_⟩
    rw [isClassicalThermalEnergyOn_iff]; intro t _
    refine ⟨(contDiff_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn,
      fun x _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
    have hfd : ∀ y : Vec3, fderiv ℝ (fun z : Vec3 ↦ theta w z t) y =
        c w • (proj (𝕜 := ℝ) (0 : Fin 3)) := fun y ↦ by
      simpa using ((proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (c w)).fderiv
    rw [show timeDeriv (theta w) x t = 0 by rw [timeDeriv_apply]; exact deriv_const _ _,
      show (∑ k : Fin 3, u w x t k * coordDeriv (fun y ↦ theta w y t) k x) = 0 by
        rw [Fin.sum_univ_three]; simp [u, coordDeriv_apply, hfd x],
      show Δ (fun y ↦ theta w y t) x = 0 by
        rw [TauCeti.laplacian_eq_traceL, funext hfd, fderiv_fun_const, Pi.zero_apply, map_zero],
      mul_zero, add_zero, sub_zero]
  have hreg : @IsRegularMPCEnsemble Bool ms μ nu alpha univ univ u p theta :=
    @isRegularMPCEnsemble_of_finite Bool ms _ _ μ inferInstance nu alpha univ univ
      isOpen_univ isOpen_univ u p theta hsys
  have hsol : IsMPCSolution (@ensembleMPCHierarchy Bool ms μ u p theta) nu alpha univ univ :=
    ensembleMPCHierarchy_isMPCSolution hreg
  have hfluct_val : ∀ (f : Bool → ℝ) (r : ℝ), f true = r → f false = 3 * r →
      @fluctuation Bool ms μ ℝ _ _ f true = -r ∧
      @fluctuation Bool ms μ ℝ _ _ f false = r := fun f r ht hf ↦ by
    have hm : @ensembleAvg Bool ms μ ℝ _ _ f = 2 * r := by rw [havg_bool, ht, hf]; ring
    exact ⟨by rw [fluctuation_apply, hm, ht]; ring, by rw [fluctuation_apply, hm, hf]; ring⟩
  have hfluct_u (x : Vec3) (t : ℝ) := hfluct_val (fun w ↦ u w x t 1) (x 0)
    (by simp [u, c, couetteShearVel3D_def, shearVel3D_eq_single])
    (by simp [u, c, couetteShearVel3D_def, shearVel3D_eq_single])
  refine ⟨Bool, ms, μ, hprob, u, p, theta, hsys, hreg, hsol, fun x t hx0 ↦ ?_, fun x t hx0 ↦ ?_⟩
  · obtain ⟨hft, hff⟩ := hfluct_u x t
    have htwo : @twoPointFluctCorr Bool ms μ u 1 1 x 0 t = (x 0) ^ 2 := by
      rw [twoPointFluctCorr_apply, add_zero, havg_bool, hft, hff]; ring
    rw [onePointFluctCorr_apply, htwo]; exact ⟨pow_ne_zero 2 hx0, pow_ne_zero 2 hx0⟩
  · obtain ⟨hfut, hfuf⟩ := hfluct_u x t
    obtain ⟨hftt, hftf⟩ := hfluct_val (fun w ↦ theta w x t) (x 0)
      (by simp [theta, c]) (by simp [theta, c])
    rw [show @ensembleAvg Bool ms μ ℝ _ _ (fun w ↦
        @fluctuation Bool ms μ ℝ _ _ (fun w' ↦ u w' x t 1) w *
        @fluctuation Bool ms μ ℝ _ _ (fun w' ↦ theta w' x t) w) = (x 0) ^ 2 by
      rw [havg_bool, hfut, hfuf, hftt, hftf]; ring]
    exact pow_ne_zero 2 hx0

/-- **Witness 2 (Anomalous scaling family across all `(n, m) : ℕ × ℕ`)**: explicit positive
scales `(2, 3, 5)` and group parameters `(aSx, aSt, aTheta, aSs) = (2, 1, 1, 2)` with nonzero
anomalous offset `2 * sigma1 - sigma2 = 1`, realizing `SatisfiesCharMomentODE` and
`\eqref{scaling_law}`–`\eqref{prefactor}` for every `(n, m) : ℕ × ℕ`. -/
theorem exists_nontrivial_anomalous_scaling_family :
    ∃ (aSx aSt aTheta aSs h uTau thetaTau alpha' beta' betaTheta' : ℝ)
      (aH Hcl : ℕ → ℕ → ℝ) (H : ℕ → ℕ → ℝ → ℝ),
      0 < h ∧ 0 < uTau ∧ 0 < thetaTau ∧ 0 < alpha' ∧ aSx ≠ 0 ∧
      2 * sigmaOne aSx aSt aSs - sigmaTwo aSx aSt aSs ≠ 0 ∧
      sigmaTwo aSx aSt aSs - sigmaOne aSx aSt aSs ≠ 0 ∧ sigmaTheta aSx aTheta ≠ 0 ∧
      ∀ n m : ℕ, let A := (n : ℝ) * (aSx - aSt) + m * aTheta + aSs
        A ≠ 0 ∧ Hcl n m = -aH n m / A ∧
        SatisfiesCharMomentODE aSx 0 A (aH n m) (Ioi 0) (H n m) ∧
        Tendsto (H n m) (𝓝[>] 0) (𝓝 (Hcl n m)) ∧
        ∀ x2 > 0, (Hcl n m - H n m x2) / (uTau ^ n * thetaTau ^ m) =
          scalingPrefactor alpha' beta' betaTheta' n m *
            (x2 / h) ^ (momentExponent (sigmaOne aSx aSt aSs) (sigmaTwo aSx aSt aSs)
              (sigmaTheta aSx aTheta) n m) := by
  let aSx : ℝ := 2; let aSt : ℝ := 1; let aTheta : ℝ := 1; let aSs : ℝ := 2
  let h : ℝ := 2; let uTau : ℝ := 3; let thetaTau : ℝ := 5; let c' : ℝ := 1
  let aH : ℕ → ℕ → ℝ := fun n m ↦ -((n : ℝ) + m + 2)
  let Hcl : ℕ → ℕ → ℝ := fun _ _ ↦ 1
  let H : ℕ → ℕ → ℝ → ℝ := fun n m x2 ↦
    -Real.exp (c' * ((n : ℝ) + m + 2)) * x2 ^ (((n : ℝ) + m + 2) / 2) + 1
  refine ⟨aSx, aSt, aTheta, aSs, h, uTau, thetaTau,
    Real.exp ((c' + Real.log h / aSx) * aSs),
    (c' + Real.log h / aSx) * (aSx - aSt) - Real.log uTau,
    (c' + Real.log h / aSx) * aTheta - Real.log thetaTau, aH, Hcl, H, by norm_num, by norm_num,
    by norm_num, Real.exp_pos _, by norm_num, by simp [aSx, aSt, aSs]; norm_num,
    by simp [aSx, aSt, aSs]; norm_num, by simp [aSx, aTheta], fun n m ↦ ?_⟩
  have hA_eq : (n : ℝ) * (aSx - aSt) + m * aTheta + aSs = (n : ℝ) + m + 2 := by
    dsimp only [aSx, aSt, aTheta, aSs]; ring
  have hA_pos : 0 < (n : ℝ) * (aSx - aSt) + m * aTheta + aSs := by rw [hA_eq]; positivity
  have hHcl_eq : Hcl n m = -aH n m / ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs) := by
    rw [hA_eq]; dsimp only [Hcl, aH]; field_simp
  have hode : SatisfiesCharMomentODE aSx 0 ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)
      (aH n m) (Ioi 0) (H n m) := by
    rw [← shiftedDomain_zero_eq_Ioi aSx,
      satisfiesCharMomentODE_iff_powerLaw (by norm_num) hA_pos.ne' (H n m)]
    refine ⟨-Real.exp (c' * ((n : ℝ) * (aSx - aSt) + m * aTheta + aSs)), fun x2 _ ↦ ?_⟩
    rw [hA_eq, show aH n m / ((n : ℝ) + m + 2) = -1 by dsimp only [aH]; field_simp]
    simp only [H, aSx, zero_div, add_zero, sub_neg_eq_add]
  have hlaw := (deficit_scaling_law_of_neg_powerLaw (aSx := aSx) (aSt := aSt) (aTheta := aTheta)
    (aSs := aSs) (c' := c') (h := h) (uTau := uTau) (thetaTau := thetaTau) (Hcl := Hcl n m)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) n m (H := H n m)
    (fun x2 _ ↦ by dsimp only [H, Hcl, aSx]; rw [hA_eq])).2
  exact ⟨hA_pos.ne', hHcl_eq, hode, hHcl_eq ▸ tendsto_powerLaw_at_zero (by norm_num) hA_pos.ne'
    (div_pos hA_pos (by norm_num)) hode,
    fun x2 hx2 ↦ by simpa [scalingPrefactor_apply] using hlaw x2 hx2⟩

end Papers.arxiv_2401_16047

end
