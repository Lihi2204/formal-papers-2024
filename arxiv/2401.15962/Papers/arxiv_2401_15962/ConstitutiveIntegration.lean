module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v1), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15962.CrystalPlasticity
public import Papers.arxiv_2401_15962.DynamicRelaxation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

import all Papers.arxiv_2401_15962.CrystalPlasticity

/-!
# Constitutive Integration for Single-Crystal Aluminum Visco-Plasticity

This module formalizes Section 3 (constitutive integration) of Pedro Areias, Charles dos Santos,
Rui Melicio, and Nuno Silvestre, *An implicit staggered algorithm for CPFEM-based analysis of
aluminum*, `arXiv:2401.15962v1`.

1. **Backward-Euler Flow Law, Potential, and Newton Jacobian**: `trialShearStress`,
   `resolvedShearStress`, `slipIncrement`, `flowLawResidual`, `flowLawJacobian`, and the strictly
   convex potential `flowLawPotential` on `Fin 6 → ℝ` with $m$ slip systems; exact Fréchet
   derivative (`hasFDerivAt_flowLawResidual`), SPD preconditioned tangent $\mathcal{C} J$
   (`posDef_mul_flowLawJacobian`), global nonsingularity (`isUnit_det_flowLawJacobian`),
   variational gradient (`hasFDerivAt_flowLawPotential`), strict monotonicity
   (`flowLawResidual_strictMono`), coercivity (`flowLawPotential_coercive`), and unique global
   root (`existsUnique_flowLawResidual_eq_zero`, `existsUnique_flowLawResidual_eq_zero_aluminum`).
2. **Backward-Euler Hardening & Sherman–Morrison Theory**: `hardeningMatrix`, `hardeningRhs`,
   `hardeningResidual`, and closed-form `hardeningSolution`; equivalence with saturation law
   (`hardeningResidual_eq_zero_iff`), Sherman–Morrison invertibility and uniqueness
   (`hardeningMatrix_shermanMorrison`), $q > 1$ uniform-slip singularity boundary
   (`hardeningMatrix_singularity_of_uniform_slip`, `hardeningMatrix_aluminum_softening_singular`),
   positivity for $q \le 1$ (`hardeningSolution_pos_of_le_one`), and uniform-slip saturation
   (`hardeningSolution_uniform_eq`, `hardeningSolution_uniform_mem_Icc`).
3. **Active-System Linear System & Forward-Euler Hardening**: `forwardEulerHardeningMatrix`,
   `forwardEulerHardening`, active-system equivalence (`activeSystemResidual_eq_zero_iff`), and
   `Real.sign` identities (`div_abs_eq_sign_of_ne_zero`, `forwardEulerHardening_eq_of_sign`).
4. **Coupled Staggered Dynamic Relaxation Bridge**: `flowLawPlasticStrain`, `flowLawSolverMap`
   ($\Gamma(\xi)$), `hardeningSolverMap` ($\Xi(\Delta\gamma, \xi)$), and exact fixed-point
   equivalence (`staggeredResidual_coupledSystem_iff`,
   `staggeredOp_fixedPoint_coupledSystem_aluminum`, `staggeredOp_fixedPoint_aluminum_equilibrium`).

## Main declarations

* `CrystalPlasticity.fccVoigtFlowVector`, `CrystalPlasticity.trialShearStress`,
  `CrystalPlasticity.resolvedShearStress`, `CrystalPlasticity.slipIncrement`,
  `CrystalPlasticity.flowLawResidual`, `CrystalPlasticity.flowLawJacobian`,
  `CrystalPlasticity.flowLawPotential`, `CrystalPlasticity.flowLawPotentialGrad`.
* `CrystalPlasticity.hasFDerivAt_flowLawResidual`,
  `CrystalPlasticity.isSymm_mul_flowLawJacobian`, `CrystalPlasticity.posDef_mul_flowLawJacobian`,
  `CrystalPlasticity.isUnit_det_flowLawJacobian`, `CrystalPlasticity.hasFDerivAt_flowLawPotential`,
  `CrystalPlasticity.flowLawResidual_strictMono`, `CrystalPlasticity.exists_pos_coercive_of_posDef`,
  `CrystalPlasticity.flowLawPotential_coercive`,
  `CrystalPlasticity.existsUnique_flowLawResidual_eq_zero`,
  `CrystalPlasticity.existsUnique_flowLawResidual_eq_zero_aluminum`.
* `CrystalPlasticity.hardeningMatrix`, `CrystalPlasticity.hardeningRhs`,
  `CrystalPlasticity.hardeningResidual`, `CrystalPlasticity.hardeningSolution`,
  `CrystalPlasticity.hardeningResidual_eq_zero_iff`,
  `CrystalPlasticity.hardeningMatrix_shermanMorrison`,
  `CrystalPlasticity.hardeningResidual_eq_zero_iff_eq_hardeningSolution`,
  `CrystalPlasticity.hardeningMatrix_singularity_of_uniform_slip`,
  `CrystalPlasticity.hardeningMatrix_aluminum_softening_singular`,
  `CrystalPlasticity.hardeningSolution_pos_of_le_one`,
  `CrystalPlasticity.hardeningSolution_uniform_eq`,
  `CrystalPlasticity.hardeningSolution_uniform_mem_Icc`,
  `CrystalPlasticity.hardeningSolution_aluminum_uniform_mem_Icc`.
* `CrystalPlasticity.forwardEulerHardeningMatrix`, `CrystalPlasticity.forwardEulerHardening`,
  `CrystalPlasticity.activeSystemResidual_eq_zero_iff`,
  `CrystalPlasticity.activeSystem_linearSystem_eq_zero`,
  `CrystalPlasticity.div_abs_eq_sign_of_ne_zero`,
  `CrystalPlasticity.forwardEulerHardening_eq_of_sign`.
* `CrystalPlasticity.flowLawPlasticStrain`, `CrystalPlasticity.flowLawSolverMap`,
  `CrystalPlasticity.hardeningSolverMap`, `CrystalPlasticity.staggeredResidual_coupledSystem_iff`,
  `CrystalPlasticity.staggeredOp_fixedPoint_coupledSystem_aluminum`,
  `CrystalPlasticity.staggeredOp_fixedPoint_aluminum_equilibrium`.

## Source correspondence

* Eq. (15) (`eq:ep`): `flowLawPlasticStrain_spec`, `flowLawSolverMap_spec`,
  `activeSystemResidual_eq_zero_iff`.
* Eq. (16) (`eq:taua`): `trialShearStress`, `trialShearStress_eq_resolvedShearStress`.
* Eq. (17) (`eq:epdet`) & Eq. (24) (`eq:hard-1-2`): `slipIncrement`, `flowLawResidual`,
  `existsUnique_flowLawResidual_eq_zero`, `existsUnique_flowLawResidual_eq_zero_aluminum`.
* Eq. (18) (`eq:jacob`): `flowLawJacobian`, `hasFDerivAt_flowLawResidual`,
  `isSymm_mul_flowLawJacobian`, `posDef_mul_flowLawJacobian`, `isUnit_det_flowLawJacobian`.
* Eq. (19) (`eq:hard-1`): `hardeningResidual_eq_zero_iff`.
* Eq. (20) (`eq:hard-1-1`) & Eq. (25) (`eq:ea6`): `hardeningMatrix`, `hardeningRhs`,
  `hardeningResidual`, `hardeningSolution`, `hardeningMatrix_shermanMorrison`,
  `hardeningMatrix_singularity_of_uniform_slip`, `hardeningSolution_uniform_eq`.
* Eqs. (21)–(23) (`eq:linearsystem`, `eq:xisp1`, `eq:tab`, `eq:stau`):
  `activeSystem_linearSystem_eq_zero`, `forwardEulerHardeningMatrix`, `forwardEulerHardening`,
  `div_abs_eq_sign_of_ne_zero`, `forwardEulerHardening_eq_of_sign`.
* Section 5 Eq. (34) (`eq:xitil`) & Eqs. (24)–(25): `flowLawSolverMap`, `hardeningSolverMap`,
  `staggeredResidual_coupledSystem_iff`, `staggeredOp_fixedPoint_coupledSystem_aluminum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15962.CrystalPlasticity

open Matrix

/-! ### 1. Backward-Euler Flow Law, Convex Variational Potential, and Newton Jacobian -/

/-- Voigt engineering strain vector $\boldsymbol{M}_\alpha^{\mathrm{voigt}}$ associated with each of
the twelve FCC symmetric Schmid tensors. -/
noncomputable def fccVoigtFlowVector (α : Fin 12) : Fin 6 → ℝ :=
  voigtStrain (fccSymmSchmidTensor α)

theorem fccVoigtFlowVector_def (α : Fin 12) :
    fccVoigtFlowVector α = voigtStrain (fccSymmSchmidTensor α) := by rfl

@[simp, grind =]
theorem fccVoigtFlowVector_apply (α : Fin 12) (i : Fin 6) :
    fccVoigtFlowVector α i = voigtStrain (fccSymmSchmidTensor α) i := by rfl

/-- Trial resolved shear stress
$\tau_\alpha^\star = \boldsymbol{P}_\alpha \cdot (\boldsymbol{\varepsilon} -
\boldsymbol{\varepsilon}_s^p)$ evaluated at the previous-step plastic strain
$\boldsymbol{\varepsilon}_s^p$. -/
def trialShearStress {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (ε εpPrev : Fin 6 → ℝ) (α : Fin m) : ℝ :=
  dotProduct (C.mulVec (M α)) (ε - εpPrev)

theorem trialShearStress_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (ε εpPrev : Fin 6 → ℝ) (α : Fin m) :
    trialShearStress C M ε εpPrev α = dotProduct (C.mulVec (M α)) (ε - εpPrev) := by rfl

/-- Resolved shear stress
$\tau_\alpha = \boldsymbol{P}_\alpha \cdot (\boldsymbol{\varepsilon} -
\boldsymbol{\varepsilon}_{s+1}^p)$ evaluated at a candidate plastic strain
$\boldsymbol{\varepsilon}_{s+1}^p$. -/
def resolvedShearStress {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (ε εp : Fin 6 → ℝ) (α : Fin m) : ℝ :=
  dotProduct (C.mulVec (M α)) (ε - εp)

theorem resolvedShearStress_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (ε εp : Fin 6 → ℝ) (α : Fin m) :
    resolvedShearStress C M ε εp α = dotProduct (C.mulVec (M α)) (ε - εp) := by rfl

/-- The trial shear stress coincides with `resolvedShearStress` evaluated at `εpPrev`. -/
theorem trialShearStress_eq_resolvedShearStress {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (ε εpPrev : Fin 6 → ℝ) (α : Fin m) :
    trialShearStress C M ε εpPrev α = resolvedShearStress C M ε εpPrev α := by rfl

/-- Backward-Euler slip increment
$\Delta\gamma_{s+1}^\alpha = \Delta t\,\dot{\gamma}^\alpha(\tau_\alpha)$ on slip system
$\alpha$. -/
noncomputable def slipIncrement {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εp : Fin 6 → ℝ) (α : Fin m) : ℝ :=
  Δt * viscoPlasticSlipRate (γdot0 α) (ξ α) n (resolvedShearStress C M ε εp α)

theorem slipIncrement_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εp : Fin 6 → ℝ) (α : Fin m) :
    slipIncrement C M γdot0 ξ n Δt ε εp α =
      Δt * viscoPlasticSlipRate (γdot0 α) (ξ α) n (resolvedShearStress C M ε εp α) := by rfl

@[simp, grind =]
theorem slipIncrement_zero_dt {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (ε εp : Fin 6 → ℝ) (α : Fin m) :
    slipIncrement C M γdot0 ξ n 0 ε εp α = 0 := by simp [slipIncrement]

/-- Nonnegative incremental plastic dissipation on each slip system: for $\Delta t \ge 0$ and
$\dot{\gamma}_0^\alpha \ge 0$, $\tau_\alpha \Delta\gamma^\alpha \ge 0$. -/
theorem resolvedShearStress_mul_slipIncrement_nonneg {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ε εp : Fin 6 → ℝ) {α : Fin m} (hγ : 0 ≤ γdot0 α) :
    0 ≤ resolvedShearStress C M ε εp α * slipIncrement C M γdot0 ξ n Δt ε εp α := by
  rw [slipIncrement_def, ← mul_assoc, mul_comm (resolvedShearStress C M ε εp α) Δt, mul_assoc]
  exact mul_nonneg hΔt (mul_viscoPlasticSlipRate_nonneg hγ (ξ α) n _)

/-- Backward-Euler flow-law residual
$\boldsymbol{R}(\boldsymbol{\varepsilon}_p) = \boldsymbol{\varepsilon}_p -
\boldsymbol{\varepsilon}_s^p - \sum_\alpha \Delta\gamma^\alpha(\boldsymbol{\varepsilon}_p)
\boldsymbol{M}_\alpha$. -/
noncomputable def flowLawResidual {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εpPrev εp : Fin 6 → ℝ) : Fin 6 → ℝ :=
  εp - εpPrev - ∑ α, slipIncrement C M γdot0 ξ n Δt ε εp α • M α

theorem flowLawResidual_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εpPrev εp : Fin 6 → ℝ) :
    flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp =
      εp - εpPrev - ∑ α, slipIncrement C M γdot0 ξ n Δt ε εp α • M α := by rfl

/-- Newton tangent Jacobian of the backward-Euler flow-law residual:
$\boldsymbol{J}_{\varepsilon_p} = \boldsymbol{I}_{6 \times 6} + \sum_\alpha \Delta t
\frac{n \dot{\gamma}_0^\alpha}{\xi^\alpha} |\tau_\alpha / \xi^\alpha|^{n-1}
(\boldsymbol{M}_\alpha \otimes \boldsymbol{P}_\alpha)$. -/
noncomputable def flowLawJacobian {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εp : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  1 + ∑ α, (Δt * ((n : ℝ) * γdot0 α / ξ α) *
    |resolvedShearStress C M ε εp α / ξ α| ^ (n - 1)) • Matrix.vecMulVec (M α) (C.mulVec (M α))

theorem flowLawJacobian_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εp : Fin 6 → ℝ) :
    flowLawJacobian C M γdot0 ξ n Δt ε εp =
      1 + ∑ α, (Δt * ((n : ℝ) * γdot0 α / ξ α) *
        |resolvedShearStress C M ε εp α / ξ α| ^ (n - 1)) •
          Matrix.vecMulVec (M α) (C.mulVec (M α)) := by rfl

/-- Convex variational potential
$\Phi(\boldsymbol{\varepsilon}_p) = \tfrac{1}{2}(\boldsymbol{\varepsilon}_p -
\boldsymbol{\varepsilon}_s^p) \cdot \mathcal{C}(\boldsymbol{\varepsilon}_p -
\boldsymbol{\varepsilon}_s^p) + \sum_\alpha \Delta t\,\dot{\gamma}_0^\alpha
\frac{\xi^\alpha}{n + 1} |\tau_\alpha(\boldsymbol{\varepsilon}_p) / \xi^\alpha|^{n + 1}$. -/
noncomputable def flowLawPotential {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev εp : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (εp - εpPrev) (C.mulVec (εp - εpPrev)) +
    ∑ α, Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
      |resolvedShearStress C M ε εp α / ξ α| ^ (n + 1)

theorem flowLawPotential_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εpPrev εp : Fin 6 → ℝ) :
    flowLawPotential C M γdot0 ξ n Δt ε εpPrev εp =
      (1 / 2 : ℝ) * dotProduct (εp - εpPrev) (C.mulVec (εp - εpPrev)) +
        ∑ α, Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
          |resolvedShearStress C M ε εp α / ξ α| ^ (n + 1) := by rfl

/-- Continuous linear gradient functional $\delta \mapsto \delta \cdot (\mathcal{C}\,
\boldsymbol{R}(\boldsymbol{\varepsilon}_p))$ of `flowLawPotential`. -/
noncomputable def flowLawPotentialGrad {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev εp : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ where
  toFun δ := dotProduct δ (C.mulVec (flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp))
  map_add' x y := add_dotProduct x y _
  map_smul' c x := by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]
  cont := by simp only [dotProduct]; fun_prop

theorem flowLawPotentialGrad_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ) (M : Fin m → (Fin 6 → ℝ))
    (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εpPrev εp δ : Fin 6 → ℝ) :
    flowLawPotentialGrad C M γdot0 ξ n Δt ε εpPrev εp δ =
      dotProduct δ (C.mulVec (flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp)) := by rfl

@[simp, grind =]
theorem flowLawPotentialGrad_apply {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev εp δ : Fin 6 → ℝ) :
    flowLawPotentialGrad C M γdot0 ξ n Δt ε εpPrev εp δ =
      dotProduct δ (C.mulVec (flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp)) := by rfl

private noncomputable def dotProductCLM (u : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] ℝ where
  toFun v := dotProduct u v
  map_add' := dotProduct_add u
  map_smul' c v := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]
  cont := by simp only [dotProduct]; fun_prop

private lemma hasFDerivAt_resolvedShearStress {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (ε : Fin 6 → ℝ) (α : Fin m) (εp : Fin 6 → ℝ) :
    HasFDerivAt (fun x ↦ resolvedShearStress C M ε x α)
      (-(dotProductCLM (C.mulVec (M α)))) εp := by
  have hfn : (fun x ↦ resolvedShearStress C M ε x α) =
      fun x ↦ dotProduct (C.mulVec (M α)) ε - dotProduct (C.mulVec (M α)) x := by
    ext x; rw [resolvedShearStress_def, dotProduct_sub]
  rw [hfn]
  have hsub := ((hasFDerivAt_const (dotProduct (C.mulVec (M α)) ε) εp)).sub
    (dotProductCLM (C.mulVec (M α))).hasFDerivAt
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp [dotProductCLM]

/-- **Exact Fréchet derivative of the backward-Euler flow-law residual**: for exponent $n \ge 1$ and
positive critical resolved shear stresses $\xi^\alpha > 0$, `flowLawResidual` is everywhere
Fréchet differentiable with derivative equal to `flowLawJacobian`. -/
theorem hasFDerivAt_flowLawResidual {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hξ : ∀ α, 0 < ξ α) (Δt : ℝ) (ε εpPrev εp : Fin 6 → ℝ) :
    HasFDerivAt (flowLawResidual C M γdot0 ξ n Δt ε εpPrev)
      (Matrix.toLin' (flowLawJacobian C M γdot0 ξ n Δt ε εp)).toContinuousLinearMap εp := by
  have hlin : HasFDerivAt (fun x : Fin 6 → ℝ ↦ x - εpPrev)
      (ContinuousLinearMap.id ℝ (Fin 6 → ℝ)) εp :=
    (hasFDerivAt_id εp).sub_const εpPrev
  have hterm : ∀ α : Fin m, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ slipIncrement C M γdot0 ξ n Δt ε x α • M α)
      ((-(Δt * ((n : ℝ) * γdot0 α / ξ α) *
        |resolvedShearStress C M ε εp α / ξ α| ^ (n - 1))) •
          (dotProductCLM (C.mulVec (M α))).smulRight (M α)) εp := fun α ↦ by
    have hd := (hasDerivAt_viscoPlasticSlipRate (γdot0 α) (hξ α) hn
      (resolvedShearStress C M ε εp α)).hasFDerivAt.comp εp
      (hasFDerivAt_resolvedShearStress C M ε α εp)
    refine ((hd.const_mul Δt).smul_const (M α)).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, neg_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, dotProductCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← smul_assoc]; congr 1; ring
  have hsum : HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ ∑ α : Fin m, slipIncrement C M γdot0 ξ n Δt ε x α • M α)
      (∑ α : Fin m, (-(Δt * ((n : ℝ) * γdot0 α / ξ α) *
        |resolvedShearStress C M ε εp α / ξ α| ^ (n - 1))) •
          (dotProductCLM (C.mulVec (M α))).smulRight (M α)) εp :=
    HasFDerivAt.fun_sum fun α _ ↦ hterm α
  have hfull := hlin.sub hsum
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  ext i
  simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, dotProductCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, flowLawJacobian_def,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.add_apply]
  have hvec : ∀ u v : Fin 6 → ℝ, (Matrix.vecMulVec u v).mulVec δ i = dotProduct v δ * u i := by
    intro u v
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  simp_rw [hvec]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; ring

private lemma mul_vecMulVec (C : Matrix (Fin 6) (Fin 6) ℝ) (u v : Fin 6 → ℝ) :
    C * Matrix.vecMulVec u v = Matrix.vecMulVec (C.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

private lemma vecMulVec_mulVec (u v x : Fin 6 → ℝ) :
    (Matrix.vecMulVec u v).mulVec x = dotProduct v x • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Symmetry of the left-preconditioned Newton tangent matrix $\mathcal{C} J_{\varepsilon_p}$
whenever $\mathcal{C}$ is symmetric. -/
theorem isSymm_mul_flowLawJacobian {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.IsSymm)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ) (ε εp : Fin 6 → ℝ) :
    (C * flowLawJacobian C M γdot0 ξ n Δt ε εp).IsSymm := by
  rw [Matrix.IsSymm, flowLawJacobian_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
    Matrix.transpose_add, hC.eq, Matrix.transpose_sum]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_smul, mul_vecMulVec, Matrix.transpose_smul]
  congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- **Symmetric positive definiteness of $\mathcal{C} J_{\varepsilon_p}$**: whenever
$\mathcal{C}$ is positive definite, $\Delta t \ge 0$, $\dot{\gamma}_0^\alpha \ge 0$, and
$\xi^\alpha > 0$, the matrix $\mathcal{C} J_{\varepsilon_p}$ is positive definite. -/
theorem posDef_mul_flowLawJacobian {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (M : Fin m → (Fin 6 → ℝ)) {γdot0 ξ : Fin m → ℝ} (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε εp : Fin 6 → ℝ) :
    (C * flowLawJacobian C M γdot0 ξ n Δt ε εp).PosDef := by
  have hsymm := isSymm_mul_flowLawJacobian hC.isHermitian M γdot0 ξ n Δt ε εp
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v hv ↦ ?_⟩
  rw [star_trivial, flowLawJacobian_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
    Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
  have hCpos : 0 < dotProduct v (C.mulVec v) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 hv
  have hsumNonneg : 0 ≤ ∑ α, dotProduct v
      ((C * ((Δt * ((n : ℝ) * γdot0 α / ξ α) *
        |resolvedShearStress C M ε εp α / ξ α| ^ (n - 1)) •
          Matrix.vecMulVec (M α) (C.mulVec (M α)))).mulVec v) := by
    refine Finset.sum_nonneg fun α _ ↦ ?_
    rw [Matrix.mul_smul, mul_vecMulVec, Matrix.smul_mulVec, dotProduct_smul, vecMulVec_mulVec,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm v (C.mulVec (M α)), ← sq]
    have hγa := hγ α; have hξa := hξ α
    exact mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- **Global invertibility of the backward-Euler Newton Jacobian**: under $\mathcal{C} \succ 0$,
$\Delta t \ge 0$, $\dot{\gamma}_0^\alpha \ge 0$, and $\xi^\alpha > 0$, $\det J_{\varepsilon_p}$ is
a unit at every iterate $\boldsymbol{\varepsilon}_p$. -/
theorem isUnit_det_flowLawJacobian {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (M : Fin m → (Fin 6 → ℝ)) {γdot0 ξ : Fin m → ℝ} (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε εp : Fin 6 → ℝ) :
    IsUnit (flowLawJacobian C M γdot0 ξ n Δt ε εp).det := by
  have hprod : IsUnit (C * flowLawJacobian C M γdot0 ξ n Δt ε εp).det :=
    isUnit_iff_ne_zero.mpr (posDef_mul_flowLawJacobian hC M hγ hξ n hΔt ε εp).det_pos.ne'
  rw [Matrix.det_mul] at hprod
  exact isUnit_of_mul_isUnit_right hprod

private lemma hasDerivAt_abs_pow_succ_div {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (n + 1) / ((n : ℝ) + 1)) (|x| ^ n * Real.sign x) x := by
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain hx | rfl | hx := lt_trichotomy x 0
  · have h_eq : (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n : ℝ) + 1)) =ᶠ[nhds x]
        (fun t : ℝ ↦ |t| ^ (n + 1) / ((n : ℝ) + 1)) := by
      filter_upwards [gt_mem_nhds hx] with t ht; rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ (n + 1) / ((n : ℝ) + 1))
        (((n + 1 : ℕ) * (-x) ^ n * (-1)) / ((n : ℝ) + 1)) x :=
      (((hasDerivAt_neg x).pow (n + 1)).div_const ((n : ℝ) + 1)).congr_deriv (by simp)
    refine (hd.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
    rw [abs_of_neg hx, Real.sign_of_neg hx, Nat.cast_add, Nat.cast_one]
    field_simp [hn1_ne]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((|0 + t| ^ (n + 1) / ((n : ℝ) + 1)) -
        (|(0 : ℝ)| ^ (n + 1) / ((n : ℝ) + 1)))) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ t⁻¹ * (|t| ^ (n + 1) / ((n : ℝ) + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t _; simp [zero_add, smul_eq_mul]
    refine Filter.Tendsto.congr' hslope.symm ?_
    rw [abs_zero, Real.sign_zero, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖t⁻¹ * (|t| ^ (n + 1) / ((n : ℝ) + 1))‖) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ |t| ^ n / ((n : ℝ) + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : |t| ≠ 0 := abs_ne_zero.mpr ht
      simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_pow, abs_abs]
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), pow_succ']; field_simp [ht']
    refine Filter.Tendsto.congr' hnorm.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ n / ((n : ℝ) + 1)) :=
      (continuous_abs.pow n).div_const _
    have h0 : |(0 : ℝ)| ^ n / ((n : ℝ) + 1) = 0 := by
      rw [abs_zero, zero_pow (by omega : n ≠ 0), zero_div]
    have hten : Filter.Tendsto (fun t : ℝ ↦ |t| ^ n / ((n : ℝ) + 1)) (nhdsWithin 0 {0}ᶜ)
        (nhds (|(0 : ℝ)| ^ n / ((n : ℝ) + 1))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at hten
  · have h_eq : (fun t : ℝ ↦ t ^ (n + 1) / ((n : ℝ) + 1)) =ᶠ[nhds x]
        (fun t : ℝ ↦ |t| ^ (n + 1) / ((n : ℝ) + 1)) := by
      filter_upwards [lt_mem_nhds hx] with t ht; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n : ℝ) + 1))
        (((n + 1 : ℕ) * x ^ n) / ((n : ℝ) + 1)) x :=
      ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv (by simp)
    refine (hd.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
    rw [abs_of_pos hx, Real.sign_of_pos hx, Nat.cast_add, Nat.cast_one]
    field_simp [hn1_ne]

private lemma sign_div_of_pos_const (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Real.sign (t / ξ) = Real.sign t := by
  obtain ht | rfl | ht := lt_trichotomy t 0
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos ht hξ), Real.sign_of_neg ht]
  · simp
  · rw [Real.sign_of_pos (div_pos ht hξ), Real.sign_of_pos ht]

private lemma hasFDerivAt_quadraticForm {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.IsSymm)
    (εpPrev εp : Fin 6 → ℝ) :
    HasFDerivAt (fun x : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * dotProduct (x - εpPrev) (C.mulVec (x - εpPrev)))
      (dotProductCLM (C.mulVec (εp - εpPrev))) εp := by
  have hfn : (fun x : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * dotProduct (x - εpPrev) (C.mulVec (x - εpPrev))) =
      fun x ↦ ∑ i : Fin 6, ∑ j : Fin 6,
        ((1 / 2 : ℝ) * C i j) * ((x i - εpPrev i) * (x j - εpPrev j)) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hfn]
  have hrow : ∀ i : Fin 6, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ ∑ j : Fin 6,
        ((1 / 2 : ℝ) * C i j) * ((x i - εpPrev i) * (x j - εpPrev j)))
      (∑ j : Fin 6, ((1 / 2 : ℝ) * C i j) •
        ((εp i - εpPrev i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j +
         (εp j - εpPrev j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i))
      εp := fun i ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt.sub_const _).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j).hasFDerivAt.sub_const
        _)).const_mul ((1 / 2 : ℝ) * C i j)
  refine (HasFDerivAt.fun_sum fun i _ ↦ hrow i).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotProductCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    dotProduct, Matrix.mulVec, Pi.sub_apply]
  have hswap : ∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp i - εpPrev i) * δ j =
      ∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp j - εpPrev j) * δ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hC.apply i j]
  have hsplit : ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 / 2 : ℝ) * C i j) * ((εp i - εpPrev i) * δ j + (εp j - εpPrev j) * δ i) =
      (1 / 2 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp i - εpPrev i) * δ j) +
      (1 / 2 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp j - εpPrev j) * δ i) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsplit, hswap]
  have hcomb : (1 / 2 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp j - εpPrev j) * δ i) +
      (1 / 2 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp j - εpPrev j) * δ i) =
      ∑ i : Fin 6, ∑ j : Fin 6, C i j * (εp j - εpPrev j) * δ i := by ring
  rw [hcomb]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]

/-- **Variational gradient identity**: for symmetric stiffness $\mathcal{C}$, $n \ge 1$, and
$\xi^\alpha > 0$, the Fréchet derivative of the convex potential `flowLawPotential` at
$\boldsymbol{\varepsilon}_p$ is $\delta \mapsto \delta \cdot (\mathcal{C}\,
\boldsymbol{R}(\boldsymbol{\varepsilon}_p))$. -/
theorem hasFDerivAt_flowLawPotential {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.IsSymm)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) {ξ : Fin m → ℝ} (hξ : ∀ α, 0 < ξ α)
    {n : ℕ} (hn : 1 ≤ n) (Δt : ℝ) (ε εpPrev εp : Fin 6 → ℝ) :
    HasFDerivAt (flowLawPotential C M γdot0 ξ n Δt ε εpPrev)
      (flowLawPotentialGrad C M γdot0 ξ n Δt ε εpPrev εp) εp := by
  have hq := hasFDerivAt_quadraticForm hC εpPrev εp
  have hterm : ∀ α : Fin m, HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
        |resolvedShearStress C M ε x α / ξ α| ^ (n + 1))
      ((-slipIncrement C M γdot0 ξ n Δt ε εp α) • dotProductCLM (C.mulVec (M α))) εp := fun α ↦ by
    have hξα : 0 < ξ α := hξ α
    have hdiv : HasFDerivAt (fun x : Fin 6 → ℝ ↦ resolvedShearStress C M ε x α / ξ α)
        ((ξ α)⁻¹ • (-(dotProductCLM (C.mulVec (M α))))) εp := by
      have hdivfn : (fun x ↦ resolvedShearStress C M ε x α / ξ α) =
          fun x ↦ (ξ α)⁻¹ * resolvedShearStress C M ε x α := by ext x; ring
      rw [hdivfn]; exact (hasFDerivAt_resolvedShearStress C M ε α εp).const_mul (ξ α)⁻¹
    have hcomp := (hasDerivAt_abs_pow_succ_div hn
      (resolvedShearStress C M ε εp α / ξ α)).hasFDerivAt.comp εp hdiv
    have heq : (fun x : Fin 6 → ℝ ↦ Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
        |resolvedShearStress C M ε x α / ξ α| ^ (n + 1)) =
        fun x ↦ (Δt * γdot0 α * ξ α) *
          (|resolvedShearStress C M ε x α / ξ α| ^ (n + 1) / ((n : ℝ) + 1)) := by ext x; ring
    rw [heq]
    refine (hcomp.const_mul (Δt * γdot0 α * ξ α)).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, neg_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, slipIncrement_def,
      viscoPlasticSlipRate_def, sign_div_of_pos_const _ hξα]
    field_simp [hξα.ne']
  have hsum : HasFDerivAt
      (fun x : Fin 6 → ℝ ↦ ∑ α : Fin m, Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
        |resolvedShearStress C M ε x α / ξ α| ^ (n + 1))
      (∑ α : Fin m, (-slipIncrement C M γdot0 ξ n Δt ε εp α) •
        dotProductCLM (C.mulVec (M α))) εp :=
    HasFDerivAt.fun_sum fun α _ ↦ hterm α
  have hfull := hq.add hsum
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, dotProductCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [flowLawPotentialGrad_apply, flowLawResidual_def]
  have h1 : dotProduct (C.mulVec (εp - εpPrev)) δ =
      dotProduct δ (C.mulVec εp) - dotProduct δ (C.mulVec εpPrev) := by
    rw [dotProduct_comm, Matrix.mulVec_sub, dotProduct_sub]
  have h2 : dotProduct δ (C.mulVec (εp - εpPrev -
      ∑ α, slipIncrement C M γdot0 ξ n Δt ε εp α • M α)) =
      (dotProduct δ (C.mulVec εp) - dotProduct δ (C.mulVec εpPrev)) -
        ∑ α, slipIncrement C M γdot0 ξ n Δt ε εp α * dotProduct δ (C.mulVec (M α)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sum, dotProduct_sub, dotProduct_sub,
      dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h3 : ∑ α, -slipIncrement C M γdot0 ξ n Δt ε εp α * dotProduct (C.mulVec (M α)) δ =
      -∑ α, slipIncrement C M γdot0 ξ n Δt ε εp α * dotProduct δ (C.mulVec (M α)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [dotProduct_comm (C.mulVec (M α)) δ]
    ring
  rw [h1, h2, h3]
  ring

private lemma monotone_viscoPlasticSlipRate {γdot0 ξ : ℝ} (hγ : 0 ≤ γdot0) (hξ : 0 < ξ)
    {n : ℕ} (hn : 1 ≤ n) :
    Monotone (viscoPlasticSlipRate γdot0 ξ n) := by
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · intro a b _; simp [viscoPlasticSlipRate_def]
  · exact (strictMono_viscoPlasticSlipRate hγpos hξ hn).monotone

/-- **Strict monotonicity of the backward-Euler flow-law residual**: for $\mathcal{C} \succ 0$,
$\Delta t \ge 0$, $\dot{\gamma}_0^\alpha \ge 0$, $\xi^\alpha > 0$, and $n \ge 1$, distinct plastic
strains satisfy $0 < (\boldsymbol{\varepsilon}_{p,1} - \boldsymbol{\varepsilon}_{p,2}) \cdot
\mathcal{C}(\boldsymbol{R}(\boldsymbol{\varepsilon}_{p,1}) -
\boldsymbol{R}(\boldsymbol{\varepsilon}_{p,2}))$. -/
theorem flowLawResidual_strictMono {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (M : Fin m → (Fin 6 → ℝ)) {γdot0 ξ : Fin m → ℝ} (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) {n : ℕ} (hn : 1 ≤ n) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ε εpPrev : Fin 6 → ℝ) {εp₁ εp₂ : Fin 6 → ℝ} (hne : εp₁ ≠ εp₂) :
    0 < dotProduct (εp₁ - εp₂) (C.mulVec (flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp₁ -
      flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp₂)) := by
  have hdiff : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp₁ -
      flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp₂ =
      (εp₁ - εp₂) - ∑ α, (slipIncrement C M γdot0 ξ n Δt ε εp₁ α -
        slipIncrement C M γdot0 ξ n Δt ε εp₂ α) • M α := by
    ext i
    simp only [flowLawResidual_def, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_smul, Finset.sum_sub_distrib]
    ring
  rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_sum, dotProduct_sub, dotProduct_sum]
  have hCpos : 0 < dotProduct (εp₁ - εp₂) (C.mulVec (εp₁ - εp₂)) := by
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 (sub_ne_zero.mpr hne)
    simpa only [star_trivial] using hp
  have hslipNonneg : ∀ α : Fin m, 0 ≤ -((slipIncrement C M γdot0 ξ n Δt ε εp₁ α -
      slipIncrement C M γdot0 ξ n Δt ε εp₂ α) * dotProduct (εp₁ - εp₂) (C.mulVec (M α))) := by
    intro α
    set τ₁ := resolvedShearStress C M ε εp₁ α
    set τ₂ := resolvedShearStress C M ε εp₂ α
    have hτ : τ₂ - τ₁ = dotProduct (εp₁ - εp₂) (C.mulVec (M α)) := by
      simp only [τ₁, τ₂, resolvedShearStress_def, dotProduct_comm (εp₁ - εp₂) (C.mulVec (M α)),
        ← dotProduct_sub]
      congr 1; abel
    have hmono := monotone_viscoPlasticSlipRate (hγ α) (hξ α) hn
    have hmul_nonneg : 0 ≤ (viscoPlasticSlipRate (γdot0 α) (ξ α) n τ₂ -
        viscoPlasticSlipRate (γdot0 α) (ξ α) n τ₁) * (τ₂ - τ₁) := by
      rcases le_total τ₁ τ₂ with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
    have hrewrite : -((slipIncrement C M γdot0 ξ n Δt ε εp₁ α -
        slipIncrement C M γdot0 ξ n Δt ε εp₂ α) * dotProduct (εp₁ - εp₂) (C.mulVec (M α))) =
        Δt * ((viscoPlasticSlipRate (γdot0 α) (ξ α) n τ₂ -
          viscoPlasticSlipRate (γdot0 α) (ξ α) n τ₁) * (τ₂ - τ₁)) := by
      rw [hτ, slipIncrement_def, slipIncrement_def]; ring
    rw [hrewrite]; exact mul_nonneg hΔt hmul_nonneg
  have hsum : 0 ≤ ∑ α : Fin m, -(dotProduct (εp₁ - εp₂) (C.mulVec
      ((slipIncrement C M γdot0 ξ n Δt ε εp₁ α -
        slipIncrement C M γdot0 ξ n Δt ε εp₂ α) • M α))) := by
    refine Finset.sum_nonneg fun α _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; exact hslipNonneg α
  rw [Finset.sum_neg_distrib] at hsum; linarith

/-- Quadratic coercivity of any positive-definite $6 \times 6$ real matrix: there exists
$c_{\min} > 0$ such that $c_{\min} \|\boldsymbol{x}\|^2 \le
\boldsymbol{x} \cdot \mathcal{C}\boldsymbol{x}$ for all $\boldsymbol{x} \in \mathbb{R}^6$. -/
theorem exists_pos_coercive_of_posDef {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef) :
    ∃ cMin > 0, ∀ x : Fin 6 → ℝ, cMin * ‖x‖ ^ 2 ≤ dotProduct x (C.mulVec x) := by
  let Q : (Fin 6 → ℝ) → ℝ := fun x ↦ dotProduct x (C.mulVec x)
  have hQcont : Continuous Q := by simp only [Q, dotProduct, Matrix.mulVec]; fun_prop
  have hne : (Metric.sphere (0 : Fin 6 → ℝ) 1).Nonempty := by
    refine ⟨Pi.single 0 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single]; norm_num
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : Fin 6 → ℝ) 1).exists_isMinOn hne hQcont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hcpos : 0 < Q u₀ := by
    simpa only [Q, star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 hu₀_ne
  refine ⟨Q u₀, hcpos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [Q]
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Fin 6 → ℝ := (‖x‖⁻¹) • x
    have hu_mem : u ∈ Metric.sphere (0 : Fin 6 → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg x)), inv_mul_cancel₀ hxnorm.ne']
    have hle : Q u₀ ≤ Q u := hu₀_min hu_mem
    have hQu : Q u = (‖x‖⁻¹) ^ 2 * Q x := by
      simp only [Q, u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hQu] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
    have hcancel : (‖x‖⁻¹) ^ 2 * Q x * ‖x‖ ^ 2 = Q x := by field_simp [hxnorm.ne']
    rwa [hcancel] at hmul

/-- **Coercivity of the flow-law variational potential**: for $\mathcal{C} \succ 0$,
$\Delta t \ge 0$, $\dot{\gamma}_0^\alpha \ge 0$, and $\xi^\alpha > 0$, there exists
$c_{\min} > 0$ such that
$\tfrac{1}{2} c_{\min}\|\boldsymbol{\varepsilon}_p - \boldsymbol{\varepsilon}_s^p\|^2 \le
\Phi(\boldsymbol{\varepsilon}_p)$ for all $\boldsymbol{\varepsilon}_p$. -/
theorem flowLawPotential_coercive {m : ℕ} {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (M : Fin m → (Fin 6 → ℝ)) {γdot0 ξ : Fin m → ℝ} (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (n : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε εpPrev : Fin 6 → ℝ) :
    ∃ cMin > 0, ∀ εp : Fin 6 → ℝ,
      (1 / 2 : ℝ) * cMin * ‖εp - εpPrev‖ ^ 2 ≤
        flowLawPotential C M γdot0 ξ n Δt ε εpPrev εp := by
  obtain ⟨cMin, hcpos, hQ⟩ := exists_pos_coercive_of_posDef hC
  refine ⟨cMin, hcpos, fun εp ↦ ?_⟩
  rw [flowLawPotential_def]
  have hsumNonneg : 0 ≤ ∑ α, Δt * γdot0 α * (ξ α / ((n : ℝ) + 1)) *
      |resolvedShearStress C M ε εp α / ξ α| ^ (n + 1) := by
    refine Finset.sum_nonneg fun α _ ↦ ?_
    have hγa := hγ α; have hξa := hξ α; positivity
  have hQle := mul_le_mul_of_nonneg_left (hQ (εp - εpPrev)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- **MAIN THEOREM — Global Existence and Uniqueness of the Backward-Euler Flow-Law Solution**:
whenever the Voigt stiffness $\mathcal{C}$ is positive definite, $\Delta t \ge 0$,
$\dot{\gamma}_0^\alpha \ge 0$, $\xi^\alpha > 0$, and $n \ge 1$, the backward-Euler flow-law
residual `flowLawResidual C M γdot0 ξ n Δt ε εpPrev` has a unique root
$\boldsymbol{\varepsilon}_{s+1}^p \in \mathbb{R}^6$. -/
theorem existsUnique_flowLawResidual_eq_zero {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (hC : C.PosDef) (hΔt : 0 ≤ Δt) (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (hn : 1 ≤ n) :
    ∃! εp : Fin 6 → ℝ, flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0 := by
  have hCsymm : C.IsSymm := hC.isHermitian
  let Φ : (Fin 6 → ℝ) → ℝ := flowLawPotential C M γdot0 ξ n Δt ε εpPrev
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_flowLawPotential hCsymm M γdot0 hξ hn Δt ε εpPrev x).differentiableAt.continuousAt
  obtain ⟨cMin, hcpos, hcoerc⟩ := flowLawPotential_coercive hC M hγ hξ n hΔt ε εpPrev
  let R : ℝ := max 1 ((2 * (Φ εpPrev + 1)) / cMin)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRbound : Φ εpPrev + 1 ≤ (1 / 2 : ℝ) * cMin * R ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ((2 * (Φ εpPrev + 1)) / cMin))
      hcpos.le
    have hc : cMin * ((2 * (Φ εpPrev + 1)) / cMin) = 2 * (Φ εpPrev + 1) := by
      field_simp [hcpos.ne']
    have hlin : Φ εpPrev + 1 ≤ (1 / 2 : ℝ) * cMin * R := by linarith
    have hm2 := mul_le_mul_of_nonneg_left (by nlinarith : R ≤ R ^ 2)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * cMin)
    linarith
  obtain ⟨εpStar, _, hεpStar_min⟩ := (isCompact_closedBall εpPrev R).exists_isMinOn
    ⟨εpPrev, Metric.mem_closedBall_self hRpos.le⟩ hΦcont.continuousOn
  have hglobal : ∀ y : Fin 6 → ℝ, Φ εpStar ≤ Φ y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall εpPrev R
    · exact hεpStar_min hy
    · have hdist : R < ‖y - εpPrev‖ := by
        rw [← dist_eq_norm]; exact lt_of_not_ge fun hle ↦ hy hle
      have hmul : (1 / 2 : ℝ) * cMin * R ^ 2 < (1 / 2 : ℝ) * cMin * ‖y - εpPrev‖ ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
      have h0 : Φ εpStar ≤ Φ εpPrev := hεpStar_min (Metric.mem_closedBall_self hRpos.le)
      linarith [hcoerc y]
  have hlocMin : IsLocalMin Φ εpStar := Filter.Eventually.of_forall hglobal
  have hgradZero : flowLawPotentialGrad C M γdot0 ξ n Δt ε εpPrev εpStar = 0 :=
    hlocMin.hasFDerivAt_eq_zero
      (hasFDerivAt_flowLawPotential hCsymm M γdot0 hξ hn Δt ε εpPrev εpStar)
  let res := flowLawResidual C M γdot0 ξ n Δt ε εpPrev εpStar
  have hdotZero : dotProduct res (C.mulVec res) = 0 := by
    simpa only [flowLawPotentialGrad_apply, zero_apply] using
      congrArg (fun L : (Fin 6 → ℝ) →L[ℝ] ℝ ↦ L res) hgradZero
  have hresZero : res = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 hne
    simp only [star_trivial] at hpos; linarith
  refine ⟨εpStar, hresZero, fun y hy ↦ ?_⟩
  by_contra hne
  have hstrict := flowLawResidual_strictMono hC M hγ hξ hn hΔt ε εpPrev hne
  have hres0 : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εpStar = 0 := hresZero
  rw [hy, hres0, sub_self, Matrix.mulVec_zero, dotProduct_zero] at hstrict
  exact lt_irrefl 0 hstrict

private lemma aluminumGammaDot0_eq : aluminumGammaDot0 = 1 / 1000 := rfl
private lemma aluminumH0_eq : aluminumH0 = 75 * 10 ^ 6 := rfl
private lemma aluminumXi0_eq : aluminumXi0 = 31 * 10 ^ 6 := rfl
private lemma aluminumXiInf_eq : aluminumXiInf = 63 * 10 ^ 6 := rfl
private lemma aluminumXiInfSoft_eq : aluminumXiInfSoft = 7 * 10 ^ 6 := rfl
private lemma aluminumQ_eq : aluminumQ = 14 / 10 := rfl
private lemma aluminumN_eq : aluminumN = 30 := rfl

/-- **Pure FCC Aluminum Flow-Law Well-Posedness**: for pure single-crystal aluminum
(`aluminumElasticityMatrix`, `fccVoigtFlowVector`, `aluminumGammaDot0`, `aluminumXi0`,
`aluminumN = 30`), any nonnegative time step `Δt ≥ 0`, total strain `ε`, and previous plastic
strain `εpPrev` yield a unique backward-Euler plastic strain solution. -/
theorem existsUnique_flowLawResidual_eq_zero_aluminum {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ε εpPrev : Fin 6 → ℝ) :
    ∃! εp : Fin 6 → ℝ, flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) (fun _ ↦ aluminumXi0) aluminumN Δt ε εpPrev εp = 0 := by
  refine existsUnique_flowLawResidual_eq_zero _ _ _ _ _ _ _ _
    aluminumElasticityMatrix_posDef hΔt ?_ ?_ ?_
  · intro _; rw [aluminumGammaDot0_eq]; norm_num
  · intro _; rw [aluminumXi0_eq]; norm_num
  · rw [aluminumN_eq]; norm_num

/-! ### 2. Backward-Euler Hardening Linear System & Sherman–Morrison Theory -/

/-- Backward-Euler hardening system matrix
$A_{\alpha\gamma} = \delta_{\alpha\gamma} +
h_0 h_{\alpha\gamma} |\Delta\gamma^\gamma| / \xi_\infty^\gamma$. -/
noncomputable def hardeningMatrix {m : ℕ} (h0 q : ℝ) (ξInf Δγ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α γ ↦
    (if α = γ then 1 else 0) + h0 * latentHardeningMatrix q m α γ * (|Δγ γ| / ξInf γ)

theorem hardeningMatrix_def {m : ℕ} (h0 q : ℝ) (ξInf Δγ : Fin m → ℝ) :
    hardeningMatrix h0 q ξInf Δγ = Matrix.of fun α γ ↦ (if α = γ then 1 else 0) +
      h0 * latentHardeningMatrix q m α γ * (|Δγ γ| / ξInf γ) := by rfl

@[simp, grind =]
theorem hardeningMatrix_apply {m : ℕ} (h0 q : ℝ) (ξInf Δγ : Fin m → ℝ) (α γ : Fin m) :
    hardeningMatrix h0 q ξInf Δγ α γ = (if α = γ then 1 else 0) +
      h0 * latentHardeningMatrix q m α γ * (|Δγ γ| / ξInf γ) := by rfl

/-- Right-hand side vector of the backward-Euler hardening linear system:
$b_\alpha = \xi_s^\alpha + h_0 \sum_\beta |\Delta\gamma^\beta| h_{\alpha\beta}$. -/
def hardeningRhs {m : ℕ} (h0 q : ℝ) (ξPrev Δγ : Fin m → ℝ) : Fin m → ℝ :=
  fun α ↦ ξPrev α + h0 * ∑ β, |Δγ β| * latentHardeningMatrix q m α β

theorem hardeningRhs_def {m : ℕ} (h0 q : ℝ) (ξPrev Δγ : Fin m → ℝ) :
    hardeningRhs h0 q ξPrev Δγ =
      fun α ↦ ξPrev α + h0 * ∑ β, |Δγ β| * latentHardeningMatrix q m α β := by rfl

@[simp, grind =]
theorem hardeningRhs_apply {m : ℕ} (h0 q : ℝ) (ξPrev Δγ : Fin m → ℝ) (α : Fin m) :
    hardeningRhs h0 q ξPrev Δγ α =
      ξPrev α + h0 * ∑ β, |Δγ β| * latentHardeningMatrix q m α β := by rfl

/-- Residual of the backward-Euler hardening linear system
$\boldsymbol{A}\boldsymbol{\xi}_{s+1} - \boldsymbol{b}$. -/
noncomputable def hardeningResidual {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξNext : Fin m → ℝ) :
    Fin m → ℝ :=
  (hardeningMatrix h0 q ξInf Δγ).mulVec ξNext - hardeningRhs h0 q ξPrev Δγ

theorem hardeningResidual_def {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξNext : Fin m → ℝ) :
    hardeningResidual h0 q ξPrev ξInf Δγ ξNext =
      (hardeningMatrix h0 q ξInf Δγ).mulVec ξNext - hardeningRhs h0 q ξPrev Δγ := by rfl

@[simp, grind =]
theorem hardeningResidual_apply {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξNext : Fin m → ℝ) (α : Fin m) :
    hardeningResidual h0 q ξPrev ξInf Δγ ξNext α =
      (hardeningMatrix h0 q ξInf Δγ).mulVec ξNext α - hardeningRhs h0 q ξPrev Δγ α := by rfl

/-- **Algebraic equivalence of the backward-Euler hardening equations**: the linear matrix residual
`hardeningResidual = 0` holds if and only if every component satisfies the implicit saturation law
$\xi_{s+1}^\alpha = \xi_s^\alpha + h_0 \sum_\beta |\Delta\gamma^\beta|(1 - \xi_{s+1}^\beta /
\xi_\infty^\beta) h_{\alpha\beta}$. -/
theorem hardeningResidual_eq_zero_iff {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξNext : Fin m → ℝ) :
    hardeningResidual h0 q ξPrev ξInf Δγ ξNext = 0 ↔
      ∀ α, ξNext α = ξPrev α +
        h0 * ∑ β, |Δγ β| * (1 - ξNext β / ξInf β) * latentHardeningMatrix q m α β := by
  rw [funext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [Pi.zero_apply, hardeningResidual_apply, sub_eq_zero, hardeningRhs_apply]
  have hmul : (hardeningMatrix h0 q ξInf Δγ).mulVec ξNext α =
      ξNext α + h0 * ∑ β, |Δγ β| * (ξNext β / ξInf β) * latentHardeningMatrix q m α β := by
    simp only [Matrix.mulVec, dotProduct, hardeningMatrix_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  have hsum : ∑ β : Fin m, |Δγ β| * (1 - ξNext β / ξInf β) * latentHardeningMatrix q m α β =
      (∑ β : Fin m, |Δγ β| * latentHardeningMatrix q m α β) -
        ∑ β : Fin m, |Δγ β| * (ξNext β / ξInf β) * latentHardeningMatrix q m α β := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
  rw [hmul, hsum, mul_sub]
  constructor <;> intro h <;> linarith

/-- Explicit Sherman–Morrison closed-form solution vector of the backward-Euler hardening linear
system. -/
noncomputable def hardeningSolution {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ : Fin m → ℝ) : Fin m → ℝ :=
  let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
  let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
  let rhs := hardeningRhs h0 q ξPrev Δγ
  let S := (∑ γ, (d γ / μ γ) * rhs γ) / (1 + q * ∑ γ, d γ / μ γ)
  fun α ↦ (rhs α - q * S) / μ α

theorem hardeningSolution_def {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ : Fin m → ℝ) :
    hardeningSolution h0 q ξPrev ξInf Δγ =
      let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
      let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
      let rhs := hardeningRhs h0 q ξPrev Δγ
      let S := (∑ γ, (d γ / μ γ) * rhs γ) / (1 + q * ∑ γ, d γ / μ γ)
      fun α ↦ (rhs α - q * S) / μ α := by rfl

@[simp, grind =]
theorem hardeningSolution_apply {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ : Fin m → ℝ) (α : Fin m) :
    hardeningSolution h0 q ξPrev ξInf Δγ α =
      let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
      let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
      let rhs := hardeningRhs h0 q ξPrev Δγ
      let S := (∑ γ, (d γ / μ γ) * rhs γ) / (1 + q * ∑ γ, d γ / μ γ)
      (rhs α - q * S) / μ α := by rfl

private lemma hardeningMatrix_mulVec_eq {m : ℕ} (h0 q : ℝ) (ξInf Δγ x : Fin m → ℝ) (α : Fin m) :
    (hardeningMatrix h0 q ξInf Δγ).mulVec x α =
      (1 + (1 - q) * (h0 * |Δγ α| / ξInf α)) * x α +
        q * ∑ γ, (h0 * |Δγ γ| / ξInf γ) * x γ := by
  simp only [Matrix.mulVec, dotProduct, hardeningMatrix_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdecomp : ∀ γ : Fin m,
      h0 * latentHardeningMatrix q m α γ * (|Δγ γ| / ξInf γ) * x γ =
        (if α = γ then (1 - q) * (h0 * |Δγ γ| / ξInf γ) * x γ else 0) +
          q * ((h0 * |Δγ γ| / ξInf γ) * x γ) := fun γ ↦ by
    rw [latentHardeningMatrix_apply]; split_ifs <;> ring
  simp only [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]
  ring

private noncomputable def hardeningMatrixInv {m : ℕ} (h0 q : ℝ) (ξInf Δγ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
  let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
  let denom := 1 + q * ∑ β, d β / μ β
  Matrix.of fun α γ ↦ (if α = γ then 1 / μ α else 0) - q * (d γ / (μ α * μ γ * denom))

private lemma hardeningMatrixInv_mulVec_eq {m : ℕ} (h0 q : ℝ) (ξInf Δγ y : Fin m → ℝ)
    (α : Fin m) :
    (hardeningMatrixInv h0 q ξInf Δγ).mulVec y α =
      let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
      let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
      let S := (∑ γ, (d γ / μ γ) * y γ) / (1 + q * ∑ β, d β / μ β)
      (y α - q * S) / μ α := by
  set d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
  set μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
  set denom := 1 + q * ∑ β, d β / μ β
  change (∑ γ, ((if α = γ then 1 / μ α else 0) - q * (d γ / (μ α * μ γ * denom))) * y γ) =
    (y α - q * ((∑ γ, (d γ / μ γ) * y γ) / denom)) / μ α
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ γ : Fin m, q * (d γ / (μ α * μ γ * denom)) * y γ =
      (q * ((∑ γ, (d γ / μ γ) * y γ) / denom)) / μ α := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hsum]; simp only [div_eq_mul_inv]; ring

private lemma hardeningMatrix_mulVec_shermanMorrison_general {m : ℕ} (h0 q : ℝ)
    (ξInf Δγ y : Fin m → ℝ)
    (hμ : ∀ γ, 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ) ≠ 0)
    (hdenom : 1 + q * ∑ γ, (h0 * |Δγ γ| / ξInf γ) /
      (1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) ≠ 0) :
    (hardeningMatrix h0 q ξInf Δγ).mulVec ((hardeningMatrixInv h0 q ξInf Δγ).mulVec y) = y := by
  ext α
  set d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
  set μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
  set denom := 1 + q * ∑ γ, d γ / μ γ
  set S := (∑ γ, (d γ / μ γ) * y γ) / denom
  rw [hardeningMatrix_mulVec_eq]
  have hvec : ∀ γ, (hardeningMatrixInv h0 q ξInf Δγ).mulVec y γ = (y γ - q * S) / μ γ :=
    fun γ ↦ hardeningMatrixInv_mulVec_eq h0 q ξInf Δγ y γ
  simp_rw [hvec]
  have hsum_eq : ∑ γ, d γ * ((y γ - q * S) / μ γ) =
      (∑ γ, (d γ / μ γ) * y γ) - q * S * (∑ γ, d γ / μ γ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; ring
  have hS : (∑ γ, (d γ / μ γ) * y γ) - q * S * (∑ γ, d γ / μ γ) = S := by
    have hmul : S * denom = ∑ γ, (d γ / μ γ) * y γ := div_mul_cancel₀ _ hdenom
    have hdef : denom = 1 + q * ∑ γ, d γ / μ γ := rfl
    linarith
  change μ α * ((y α - q * S) / μ α) + q * ∑ γ, d γ * ((y γ - q * S) / μ γ) = y α
  rw [hsum_eq, hS, mul_div_cancel₀ _ (hμ α)]
  ring

/-- **Sherman–Morrison Closed-Form Invertibility of the Hardening System**:
letting $d_\gamma = h_0 |\Delta\gamma^\gamma| / \xi_\infty^\gamma$ and
$\mu_\gamma = 1 + (1 - q) d_\gamma$, whenever $q \ge 0$, $d_\gamma \ge 0$, and $\mu_\gamma > 0$
for all $\gamma$, the Sherman–Morrison denominator $1 + q \sum_\gamma d_\gamma / \mu_\gamma$ is
strictly positive, `hardeningSolution` solves the hardening system, `hardeningMatrix` has unit
determinant, and `hardeningResidual = 0` has a unique solution. -/
theorem hardeningMatrix_shermanMorrison {m : ℕ} {h0 q : ℝ} {ξPrev ξInf Δγ : Fin m → ℝ}
    (hq : 0 ≤ q) (hd : ∀ γ, 0 ≤ h0 * |Δγ γ| / ξInf γ)
    (hμ : ∀ γ, 0 < 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) :
    0 < 1 + q * ∑ γ, (h0 * |Δγ γ| / ξInf γ) / (1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) ∧
      (hardeningMatrix h0 q ξInf Δγ).mulVec (hardeningSolution h0 q ξPrev ξInf Δγ) =
        hardeningRhs h0 q ξPrev Δγ ∧
      hardeningResidual h0 q ξPrev ξInf Δγ (hardeningSolution h0 q ξPrev ξInf Δγ) = 0 ∧
      IsUnit (hardeningMatrix h0 q ξInf Δγ).det ∧
      ∃! ξNext : Fin m → ℝ, hardeningResidual h0 q ξPrev ξInf Δγ ξNext = 0 := by
  have hsum_nonneg : 0 ≤ ∑ γ, (h0 * |Δγ γ| / ξInf γ) /
      (1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) :=
    Finset.sum_nonneg fun γ _ ↦ div_nonneg (hd γ) (hμ γ).le
  have hdenom_pos : 0 < 1 + q * ∑ γ, (h0 * |Δγ γ| / ξInf γ) /
      (1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) := by
    have := mul_nonneg hq hsum_nonneg; linarith
  have hμ_ne : ∀ γ, 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ) ≠ 0 := fun γ ↦ (hμ γ).ne'
  have hmulInv : hardeningMatrix h0 q ξInf Δγ * hardeningMatrixInv h0 q ξInf Δγ = 1 := by
    ext α γ
    have hcol := congrFun (hardeningMatrix_mulVec_shermanMorrison_general h0 q ξInf Δγ
      (Pi.single γ 1) hμ_ne hdenom_pos.ne') α
    rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Pi.single_apply] at hcol
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.one_apply,
      eq_comm] using hcol
  have hdet : IsUnit (hardeningMatrix h0 q ξInf Δγ).det := by
    have hd_mul : (hardeningMatrix h0 q ξInf Δγ).det *
        (hardeningMatrixInv h0 q ξInf Δγ).det = 1 := by
      rw [← Matrix.det_mul, hmulInv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hd_mul⟩
  have hsol_eq : hardeningSolution h0 q ξPrev ξInf Δγ =
      (hardeningMatrixInv h0 q ξInf Δγ).mulVec (hardeningRhs h0 q ξPrev Δγ) := by
    ext α; rw [hardeningSolution_apply, hardeningMatrixInv_mulVec_eq]
  have hsolve : (hardeningMatrix h0 q ξInf Δγ).mulVec (hardeningSolution h0 q ξPrev ξInf Δγ) =
      hardeningRhs h0 q ξPrev Δγ := by
    rw [hsol_eq]
    exact hardeningMatrix_mulVec_shermanMorrison_general h0 q ξInf Δγ _ hμ_ne hdenom_pos.ne'
  have hres : hardeningResidual h0 q ξPrev ξInf Δγ (hardeningSolution h0 q ξPrev ξInf Δγ) = 0 := by
    rw [hardeningResidual_def, hsolve, sub_self]
  have hinj : Function.Injective (hardeningMatrix h0 q ξInf Δγ).mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  refine ⟨hdenom_pos, hsolve, hres, hdet, hardeningSolution h0 q ξPrev ξInf Δγ, hres, ?_⟩
  intro y hy; apply hinj; rw [hsolve]; exact sub_eq_zero.mp hy

/-- Uniqueness characterization of `hardeningSolution`: under the Sherman–Morrison invertibility
conditions, `ξNext` solves `hardeningResidual = 0` if and only if it equals `hardeningSolution`. -/
theorem hardeningResidual_eq_zero_iff_eq_hardeningSolution {m : ℕ} {h0 q : ℝ}
    {ξPrev ξInf Δγ ξNext : Fin m → ℝ} (hq : 0 ≤ q) (hd : ∀ γ, 0 ≤ h0 * |Δγ γ| / ξInf γ)
    (hμ : ∀ γ, 0 < 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) :
    hardeningResidual h0 q ξPrev ξInf Δγ ξNext = 0 ↔
      ξNext = hardeningSolution h0 q ξPrev ξInf Δγ := by
  rcases hardeningMatrix_shermanMorrison (ξPrev := ξPrev) hq hd hμ with
    ⟨_, _, hres, _, x0, _, huniq⟩
  have hx0_eq : x0 = hardeningSolution h0 q ξPrev ξInf Δγ := (huniq _ hres).symm
  subst hx0_eq
  exact ⟨fun h ↦ huniq ξNext h, fun h ↦ h ▸ hres⟩

/-- When $q \le 1$ and $d_\gamma \ge 0$, the diagonal shift
$\mu_\gamma = 1 + (1 - q) d_\gamma \ge 1 > 0$ holds unconditionally. -/
theorem hardeningMatrix_mu_pos_of_le_one {q : ℝ} (hq : q ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    0 < 1 + (1 - q) * d := by
  have := mul_nonneg (sub_nonneg.mpr hq) hd; linarith

/-- When $q > 1$ and $0 \le d_\gamma < 1 / (q - 1)$, the diagonal shift
$\mu_\gamma = 1 + (1 - q) d_\gamma$ remains strictly positive. -/
theorem hardeningMatrix_mu_pos_of_gt_one {q : ℝ} (hq : 1 < q) {d : ℝ} (hd : d < 1 / (q - 1)) :
    0 < 1 + (1 - q) * d := by
  have hmul : (q - 1) * d < 1 := (lt_div_iff₀' (sub_pos.mpr hq)).mp hd; linarith

/-- For pure FCC aluminum ($q = 1.4$), the diagonal shift $\mu_\gamma$ is strictly positive
whenever $h_0 |\Delta\gamma^\gamma| / \xi_\infty^\gamma < 5 / 2$. -/
theorem hardeningMatrix_mu_pos_aluminum {d : ℝ} (hd : d < 5 / 2) :
    0 < 1 + (1 - aluminumQ) * d := by
  rw [aluminumQ_eq]
  exact hardeningMatrix_mu_pos_of_gt_one (by norm_num) (by norm_num; exact hd)

/-- **Sharpness / Singularity Boundary for $q > 1$**: when $m \ge 2$, $q > 1$, $h_0 > 0$,
$\xi_\infty^\gamma = \xi_{\infty,0} > 0$ uniformly, and
$|\Delta\gamma^\gamma| = \xi_{\infty,0} / (h_0 (q - 1))$ uniformly, the backward-Euler hardening
matrix has a nonzero zero-sum kernel vector and singular determinant (`det = 0`). -/
theorem hardeningMatrix_singularity_of_uniform_slip {m : ℕ} (hm : 2 ≤ m) {h0 q ξInf0 : ℝ}
    (hh0 : 0 < h0) (hq : 1 < q) (hξInf : 0 < ξInf0) {ξInf Δγ : Fin m → ℝ}
    (hξ_eq : ∀ γ, ξInf γ = ξInf0)
    (hΔγ_eq : ∀ γ, |Δγ γ| = ξInf0 / (h0 * (q - 1))) :
    ∃ v : Fin m → ℝ, v ≠ 0 ∧ (∑ γ, v γ = 0) ∧
      (hardeningMatrix h0 q ξInf Δγ).mulVec v = 0 ∧
      (hardeningMatrix h0 q ξInf Δγ).det = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin m → ℝ := fun γ ↦ if γ = i0 then 1 else if γ = i1 then -1 else 0
  have hv_ne : v ≠ 0 := fun h0v ↦ by have := congrFun h0v i0; simp [v] at this
  have hv_sum : ∑ γ : Fin m, v γ = 0 := by
    have hsplit : ∑ γ : Fin m, (if γ = i0 then (1 : ℝ) else if γ = i1 then -1 else 0) =
        1 + ∑ γ ∈ Finset.univ.erase i0, (if γ = i1 then (-1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_; simp [(Finset.mem_erase.mp hγ).1]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    change (∑ γ : Fin m, (if γ = i0 then (1 : ℝ) else if γ = i1 then -1 else 0)) = 0
    rw [hsplit, Finset.sum_ite_eq']; simp [hi1_mem]
  have hqm1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hd_eq : ∀ γ, h0 * |Δγ γ| / ξInf γ = 1 / (q - 1) := fun γ ↦ by
    rw [hξ_eq γ, hΔγ_eq γ]; field_simp [hh0.ne', hξInf.ne', hqm1]
  have hμ_eq : ∀ γ, 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ) = 0 := fun γ ↦ by
    rw [hd_eq γ]; field_simp [hqm1]; ring
  have hmul : (hardeningMatrix h0 q ξInf Δγ).mulVec v = 0 := by
    funext α
    rw [Pi.zero_apply, hardeningMatrix_mulVec_eq, hμ_eq α, zero_mul, zero_add]
    simp_rw [hd_eq]; rw [← Finset.mul_sum, hv_sum, mul_zero, mul_zero]
  exact ⟨v, hv_ne, hv_sum, hmul, Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩⟩

/-- **Concrete Aluminum Softening Singularity Witness**: for pure softening aluminum
($q = 1.4$, $h_0 = 75 \times 10^6\,\mathrm{Pa}$, $\xi_\infty^\star = 7 \times 10^6\,\mathrm{Pa}$),
uniform slip magnitude $|\Delta\gamma^\gamma| = 7 / 30$ across the 12 FCC slip systems hits the
exact singularity boundary $\det A = 0$. -/
theorem hardeningMatrix_aluminum_softening_singular :
    (hardeningMatrix aluminumH0 aluminumQ (fun _ : Fin 12 ↦ aluminumXiInfSoft)
      (fun _ : Fin 12 ↦ (7 / 30 : ℝ))).det = 0 := by
  obtain ⟨_, _, _, _, hdet⟩ := hardeningMatrix_singularity_of_uniform_slip (m := 12) (by decide)
    (h0 := aluminumH0) (q := aluminumQ) (ξInf0 := aluminumXiInfSoft)
    (ξInf := fun _ ↦ aluminumXiInfSoft) (Δγ := fun _ ↦ (7 / 30 : ℝ))
    (by rw [aluminumH0_eq]; norm_num) (by rw [aluminumQ_eq]; norm_num)
    (by rw [aluminumXiInfSoft_eq]; norm_num) (fun _ ↦ rfl)
    (fun _ ↦ by rw [aluminumXiInfSoft_eq, aluminumH0_eq, aluminumQ_eq]; norm_num)
  exact hdet

/-- **Positivity preservation for $0 \le q \le 1$**: under constant saturation
$\xi_\infty^\alpha = \xi_{\infty,0} > 0$, $h_0 \ge 0$, $0 \le q \le 1$, and
$0 < \xi_s^\alpha \le \xi_{\infty,0}$ for all $\alpha$, `hardeningSolution` remains strictly
positive on every slip system for arbitrary slip increments $\Delta\gamma$. -/
theorem hardeningSolution_pos_of_le_one {m : ℕ} {h0 q ξInf0 : ℝ} (hh0 : 0 ≤ h0) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hξInf : 0 < ξInf0) {ξPrev ξInf Δγ : Fin m → ℝ}
    (hξ_eq : ∀ α, ξInf α = ξInf0) (hprev_pos : ∀ α, 0 < ξPrev α)
    (hprev_le : ∀ α, ξPrev α ≤ ξInf0) :
    ∀ α, 0 < hardeningSolution h0 q ξPrev ξInf Δγ α := by
  intro α
  let d : Fin m → ℝ := fun γ ↦ h0 * |Δγ γ| / ξInf γ
  let μ : Fin m → ℝ := fun γ ↦ 1 + (1 - q) * d γ
  let rhs := hardeningRhs h0 q ξPrev Δγ
  let D : ℝ := ∑ γ, d γ
  have hd_nonneg : ∀ γ, 0 ≤ d γ := fun γ ↦ by dsimp only [d]; rw [hξ_eq γ]; positivity
  have hμ_pos : ∀ γ, 0 < μ γ := fun γ ↦ hardeningMatrix_mu_pos_of_le_one hq1 (hd_nonneg γ)
  have hdenom_pos : 0 < 1 + q * ∑ γ, d γ / μ γ :=
    (hardeningMatrix_shermanMorrison (ξPrev := ξPrev) hq0 hd_nonneg hμ_pos).1
  have hrhs_eq : ∀ γ, rhs γ = ξPrev γ + ξInf0 * ((1 - q) * d γ + q * D) := fun γ ↦ by
    have hterm : ∀ β : Fin m, h0 * (|Δγ β| * latentHardeningMatrix q m γ β) =
        ξInf0 * (if γ = β then (1 - q) * d β else 0) + ξInf0 * (q * d β) := fun β ↦ by
      dsimp only [d]; rw [hξ_eq β, latentHardeningMatrix_apply]
      split_ifs <;> field_simp [hξInf.ne'] <;> ring
    have hsum : h0 * ∑ β : Fin m, |Δγ β| * latentHardeningMatrix q m γ β =
        ξInf0 * ((1 - q) * d γ + q * D) := by
      rw [Finset.mul_sum]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      dsimp only [D]; ring
    dsimp only [rhs]; rw [hardeningRhs_apply, hsum]
  have hrhs_le : ∀ γ, rhs γ ≤ ξInf0 * (μ γ + q * D) := fun γ ↦ by
    rw [hrhs_eq γ]; dsimp only [μ]; nlinarith [hprev_le γ]
  let S : ℝ := (∑ γ, (d γ / μ γ) * rhs γ) / (1 + q * ∑ γ, d γ / μ γ)
  have hS_num_le : ∑ γ, (d γ / μ γ) * rhs γ ≤ (ξInf0 * D) * (1 + q * ∑ γ, d γ / μ γ) := by
    calc
      ∑ γ, (d γ / μ γ) * rhs γ
        ≤ ∑ γ, (d γ / μ γ) * (ξInf0 * (μ γ + q * D)) :=
          Finset.sum_le_sum fun γ _ ↦
            mul_le_mul_of_nonneg_left (hrhs_le γ) (div_nonneg (hd_nonneg γ) (hμ_pos γ).le)
      _ = ∑ γ, (ξInf0 * d γ + ξInf0 * q * D * (d γ / μ γ)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_; field_simp [(hμ_pos γ).ne']
      _ = (ξInf0 * D) * (1 + q * ∑ γ, d γ / μ γ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp only [D]; ring
  have hS_le : S ≤ ξInf0 * D := (div_le_iff₀ hdenom_pos).mpr hS_num_le
  have hnum_pos : 0 < rhs α - q * S := by
    rw [hrhs_eq α]
    have hq_diff : 0 ≤ q * (ξInf0 * D - S) := mul_nonneg hq0 (sub_nonneg.mpr hS_le)
    have h1mq_term : 0 ≤ ξInf0 * ((1 - q) * d α) :=
      mul_nonneg hξInf.le (mul_nonneg (sub_nonneg.mpr hq1) (hd_nonneg α))
    linarith [hprev_pos α]
  have hsol : hardeningSolution h0 q ξPrev ξInf Δγ α = (rhs α - q * S) / μ α := rfl
  rw [hsol]; exact div_pos hnum_pos (hμ_pos α)

/-- **Uniform-slip exact saturation closed form**: for $m \ge 1$ slip systems with uniform
initial CRSS $\xi_s^\alpha = \xi_0$, uniform saturation $\xi_\infty^\alpha = \xi_{\infty,0} > 0$,
and uniform slip magnitude $|\Delta\gamma^\alpha| = \gamma_{\mathrm{abs}}$ under
$\mu_\gamma > 0$, `hardeningSolution` evaluates identically to
$(\xi_0 + \kappa) / (1 + \kappa / \xi_{\infty,0})$ with
$\kappa = h_0 (1 + (m - 1) q) \gamma_{\mathrm{abs}}$. -/
theorem hardeningSolution_uniform_eq {m : ℕ} (hm : 1 ≤ m) {h0 q ξ0 ξInf0 γAbs : ℝ}
    (hh0 : 0 ≤ h0) (hq : 0 ≤ q) (hξInf : 0 < ξInf0) (hγAbs : 0 ≤ γAbs)
    {ξPrev ξInf Δγ : Fin m → ℝ} (hprev_eq : ∀ α, ξPrev α = ξ0)
    (hξ_eq : ∀ α, ξInf α = ξInf0) (hΔγ_eq : ∀ α, |Δγ α| = γAbs)
    (hμ : ∀ γ, 0 < 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) :
    ∀ α, hardeningSolution h0 q ξPrev ξInf Δγ α =
      (ξ0 + h0 * (1 + ((m : ℝ) - 1) * q) * γAbs) /
        (1 + h0 * (1 + ((m : ℝ) - 1) * q) * γAbs / ξInf0) := by
  intro α
  let κ : ℝ := h0 * (1 + ((m : ℝ) - 1) * q) * γAbs
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ_nonneg : 0 ≤ κ := mul_nonneg (mul_nonneg hh0 (by nlinarith)) hγAbs
  have hden_pos : 0 < 1 + κ / ξInf0 := by
    have : 0 ≤ κ / ξInf0 := div_nonneg hκ_nonneg hξInf.le; linarith
  let c : ℝ := (ξ0 + κ) / (1 + κ / ξInf0)
  have hd_nonneg : ∀ γ, 0 ≤ h0 * |Δγ γ| / ξInf γ := fun γ ↦ by rw [hξ_eq γ]; positivity
  have hres_c : hardeningResidual h0 q ξPrev ξInf Δγ (fun _ ↦ c) = 0 := by
    rw [hardeningResidual_eq_zero_iff]
    intro β
    have hsumH : ∑ γ : Fin m, latentHardeningMatrix q m β γ = 1 + ((m : ℝ) - 1) * q := by
      have hdecomp : ∀ γ : Fin m, latentHardeningMatrix q m β γ =
          (if β = γ then (1 - q) else 0) + q := fun γ ↦ by
        rw [latentHardeningMatrix_apply]; split_ifs <;> ring
      simp only [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hrhs_eval : h0 * ∑ γ : Fin m, |Δγ γ| * (1 - c / ξInf γ) * latentHardeningMatrix q m β γ =
        κ * (1 - c / ξInf0) := by
      have hconst : ∀ γ : Fin m, |Δγ γ| * (1 - c / ξInf γ) * latentHardeningMatrix q m β γ =
          (γAbs * (1 - c / ξInf0)) * latentHardeningMatrix q m β γ := fun γ ↦ by
        rw [hΔγ_eq γ, hξ_eq γ]
      simp_rw [hconst, ← Finset.mul_sum, hsumH]; dsimp only [κ]; ring
    change c = ξPrev β + h0 * ∑ γ : Fin m, |Δγ γ| * (1 - c / ξInf γ) * latentHardeningMatrix q m β γ
    rw [hprev_eq β, hrhs_eval]
    have hc_eq : c * (1 + κ / ξInf0) = ξ0 + κ := div_mul_cancel₀ _ hden_pos.ne'
    linarith [show c * (1 + κ / ξInf0) = c + κ * (c / ξInf0) by ring,
      show κ * (1 - c / ξInf0) = κ - κ * (c / ξInf0) by ring]
  have hsol := (hardeningResidual_eq_zero_iff_eq_hardeningSolution hq hd_nonneg hμ).mp hres_c
  exact (congrFun hsol α).symm

/-- **Convex-combination saturation & positivity preservation**: under the uniform-slip hypotheses
of `hardeningSolution_uniform_eq`, the updated critical stress is a strict convex combination
$(1 - \theta)\xi_0 + \theta\xi_{\infty,0}$ with $\theta \in [0, 1)$, preserving positivity and
monotonic bounds between $\xi_0$ and $\xi_{\infty,0}$ for any $q \ge 0$ (including aluminum
$q = 1.4$). -/
theorem hardeningSolution_uniform_mem_Icc {m : ℕ} (hm : 1 ≤ m) {h0 q ξ0 ξInf0 γAbs : ℝ}
    (hh0 : 0 ≤ h0) (hq : 0 ≤ q) (hξInf : 0 < ξInf0) (hγAbs : 0 ≤ γAbs)
    {ξPrev ξInf Δγ : Fin m → ℝ} (hprev_eq : ∀ α, ξPrev α = ξ0)
    (hξ_eq : ∀ α, ξInf α = ξInf0) (hΔγ_eq : ∀ α, |Δγ α| = γAbs)
    (hμ : ∀ γ, 0 < 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ)) :
    let κ := h0 * (1 + ((m : ℝ) - 1) * q) * γAbs
    let θ := (κ / ξInf0) / (1 + κ / ξInf0)
    0 ≤ θ ∧ θ < 1 ∧
      (∀ α, hardeningSolution h0 q ξPrev ξInf Δγ α = (1 - θ) * ξ0 + θ * ξInf0) ∧
      (0 < ξ0 → ∀ α, 0 < hardeningSolution h0 q ξPrev ξInf Δγ α) ∧
      (ξ0 ≤ ξInf0 → ∀ α, ξ0 ≤ hardeningSolution h0 q ξPrev ξInf Δγ α ∧
        hardeningSolution h0 q ξPrev ξInf Δγ α ≤ ξInf0) ∧
      (ξInf0 ≤ ξ0 → ∀ α, ξInf0 ≤ hardeningSolution h0 q ξPrev ξInf Δγ α ∧
        hardeningSolution h0 q ξPrev ξInf Δγ α ≤ ξ0) := by
  intro κ θ
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ_nonneg : 0 ≤ κ := mul_nonneg (mul_nonneg hh0 (by nlinarith)) hγAbs
  have hκξ_nonneg : 0 ≤ κ / ξInf0 := div_nonneg hκ_nonneg hξInf.le
  have hden_pos : 0 < 1 + κ / ξInf0 := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg hκξ_nonneg hden_pos.le
  have hθ1 : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hconv : ∀ α, hardeningSolution h0 q ξPrev ξInf Δγ α = (1 - θ) * ξ0 + θ * ξInf0 := fun α ↦ by
    rw [hardeningSolution_uniform_eq hm hh0 hq hξInf hγAbs hprev_eq hξ_eq hΔγ_eq hμ α]
    simp only [θ, κ]; field_simp [hden_pos.ne', hξInf.ne']; ring
  refine ⟨hθ0, hθ1, hconv, ?_, ?_, ?_⟩
  · intro hξ0 α; rw [hconv α]
    have ht1 : 0 < (1 - θ) * ξ0 := mul_pos (sub_pos.mpr hθ1) hξ0
    have ht2 : 0 ≤ θ * ξInf0 := mul_nonneg hθ0 hξInf.le; linarith
  · intro hle α; rw [hconv α]; constructor <;> nlinarith
  · intro hge α; rw [hconv α]; constructor <;> nlinarith

/-- **Pure FCC Aluminum Hardening Saturation Witness**: for pure hardening aluminum ($h_0 =
75 \times 10^6\,\mathrm{Pa}$, $q = 1.4$, $\xi_0 = 31 \times 10^6\,\mathrm{Pa}$, $\xi_\infty =
63 \times 10^6\,\mathrm{Pa}$) with uniform slip $|\Delta\gamma^\gamma| = 1 / 1000$, the
Sherman–Morrison matrix is invertible, `hardeningSolution` solves `hardeningResidual = 0`, and
every updated CRSS lies in $[\xi_0, \xi_\infty]$. -/
theorem hardeningSolution_aluminum_uniform_mem_Icc :
    let ξPrev : Fin 12 → ℝ := fun _ ↦ aluminumXi0
    let ξInf : Fin 12 → ℝ := fun _ ↦ aluminumXiInf
    let Δγ : Fin 12 → ℝ := fun _ ↦ 1 / 1000
    let ξNext := hardeningSolution aluminumH0 aluminumQ ξPrev ξInf Δγ
    IsUnit (hardeningMatrix aluminumH0 aluminumQ ξInf Δγ).det ∧
      hardeningResidual aluminumH0 aluminumQ ξPrev ξInf Δγ ξNext = 0 ∧
      ∀ α, aluminumXi0 ≤ ξNext α ∧ ξNext α ≤ aluminumXiInf := by
  intro ξPrev ξInf Δγ ξNext
  have hμ : ∀ γ : Fin 12, 0 < 1 + (1 - aluminumQ) * (aluminumH0 * |Δγ γ| / ξInf γ) := fun _ ↦
    hardeningMatrix_mu_pos_aluminum (by
      dsimp only [ξInf, Δγ]; rw [aluminumH0_eq, aluminumXiInf_eq]; norm_num)
  have hsm := hardeningMatrix_shermanMorrison (ξPrev := ξPrev) (by rw [aluminumQ_eq]; norm_num)
    (fun _ ↦ by dsimp only [ξInf, Δγ]; rw [aluminumH0_eq, aluminumXiInf_eq]; norm_num) hμ
  have hmem := hardeningSolution_uniform_mem_Icc (m := 12) (by decide) (h0 := aluminumH0)
    (q := aluminumQ) (ξ0 := aluminumXi0) (ξInf0 := aluminumXiInf) (γAbs := 1 / 1000)
    (by rw [aluminumH0_eq]; norm_num) (by rw [aluminumQ_eq]; norm_num)
    (by rw [aluminumXiInf_eq]; norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ abs_of_pos (by norm_num)) hμ
  exact ⟨hsm.2.2.2.1, hsm.2.2.1,
    hmem.2.2.2.2.1 (by rw [aluminumXi0_eq, aluminumXiInf_eq]; norm_num)⟩

/-! ### 3. Active-System Linear System & Forward-Euler Linearized Hardening -/

/-- Forward-Euler linearized hardening coupling matrix
$T_{\alpha\beta} = h_0 h_{\alpha\beta}(1 - \xi_s^\beta / \xi_\infty^\beta)$. -/
noncomputable def forwardEulerHardeningMatrix {m : ℕ} (h0 q : ℝ) (ξPrev ξInf : Fin m → ℝ)
    (α β : Fin m) : ℝ :=
  h0 * latentHardeningMatrix q m α β * (1 - ξPrev β / ξInf β)

theorem forwardEulerHardeningMatrix_def {m : ℕ} (h0 q : ℝ) (ξPrev ξInf : Fin m → ℝ)
    (α β : Fin m) :
    forwardEulerHardeningMatrix h0 q ξPrev ξInf α β =
      h0 * latentHardeningMatrix q m α β * (1 - ξPrev β / ξInf β) := by rfl

/-- Forward-Euler linearized critical resolved shear stress update
$\xi_{s+1}^{\alpha L} = \xi_s^\alpha + \sum_\beta T_{\alpha\beta} s_\beta
\Delta\gamma_{s+1}^\beta$. -/
noncomputable def forwardEulerHardening {m : ℕ} (h0 q : ℝ) (ξPrev ξInf s Δγ : Fin m → ℝ)
    (α : Fin m) : ℝ :=
  ξPrev α + ∑ β, forwardEulerHardeningMatrix h0 q ξPrev ξInf α β * (s β * Δγ β)

theorem forwardEulerHardening_def {m : ℕ} (h0 q : ℝ) (ξPrev ξInf s Δγ : Fin m → ℝ)
    (α : Fin m) :
    forwardEulerHardening h0 q ξPrev ξInf s Δγ α =
      ξPrev α + ∑ β, forwardEulerHardeningMatrix h0 q ξPrev ξInf α β * (s β * Δγ β) := by rfl

/-- **Active-System Linear System Equivalence**: whenever
$\boldsymbol{\varepsilon}_{s+1}^p = \boldsymbol{\varepsilon}_s^p + \sum_\beta
\Delta\gamma^\beta \boldsymbol{M}_\beta$, the yield-surface condition
$\tau_\alpha = s_\alpha \xi_{s+1}^\alpha$ is equivalent to
$\tau_\alpha^\star - s_\alpha \xi_{s+1}^\alpha - \sum_\beta
(\boldsymbol{P}_\alpha \cdot \boldsymbol{M}_\beta) \Delta\gamma^\beta = 0$. -/
theorem activeSystemResidual_eq_zero_iff {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (ε εpPrev εpNext : Fin 6 → ℝ) (s ξNext Δγ : Fin m → ℝ)
    (hflow : εpNext = εpPrev + ∑ β, Δγ β • M β) (α : Fin m) :
    resolvedShearStress C M ε εpNext α = s α * ξNext α ↔
      trialShearStress C M ε εpPrev α - s α * ξNext α -
        ∑ β, dotProduct (C.mulVec (M α)) (M β) * Δγ β = 0 := by
  have hτ : resolvedShearStress C M ε εpNext α =
      trialShearStress C M ε εpPrev α - ∑ β, dotProduct (C.mulVec (M α)) (M β) * Δγ β := by
    rw [resolvedShearStress_def, trialShearStress_def, hflow]
    have hsplit : ε - (εpPrev + ∑ β, Δγ β • M β) = (ε - εpPrev) - ∑ β, Δγ β • M β := by abel
    rw [hsplit, dotProduct_sub, dotProduct_sum]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hτ]; constructor <;> intro h <;> linarith

/-- Active-system linear system identity: under $\boldsymbol{\varepsilon}_{s+1}^p =
\boldsymbol{\varepsilon}_s^p + \sum_\beta \Delta\gamma^\beta \boldsymbol{M}_\beta$ and
$\tau_\alpha = s_\alpha \xi_{s+1}^\alpha$, the active-system residual vanishes identically. -/
theorem activeSystem_linearSystem_eq_zero {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (ε εpPrev εpNext : Fin 6 → ℝ) (s ξNext Δγ : Fin m → ℝ)
    (hflow : εpNext = εpPrev + ∑ β, Δγ β • M β)
    (hτ : ∀ α, resolvedShearStress C M ε εpNext α = s α * ξNext α) (α : Fin m) :
    trialShearStress C M ε εpPrev α - s α * ξNext α -
      ∑ β, dotProduct (C.mulVec (M α)) (M β) * Δγ β = 0 :=
  (activeSystemResidual_eq_zero_iff C M ε εpPrev εpNext s ξNext Δγ hflow α).mp (hτ α)

/-- Sign ratio identity $s_\beta = \tau_\beta / |\tau_\beta| = \mathrm{sign}(\tau_\beta)$ for
$\tau_\beta \ne 0$. -/
theorem div_abs_eq_sign_of_ne_zero {τ : ℝ} (hτ : τ ≠ 0) : τ / |τ| = Real.sign τ := by
  rcases hτ.lt_or_gt with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; field_simp [hlt.ne]
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; exact div_self hgt.ne'

/-- When $s_\beta = \mathrm{sign}(\Delta\gamma^\beta)$, `forwardEulerHardening` equals the explicit
forward-Euler discretization of the saturation hardening law. -/
theorem forwardEulerHardening_eq_of_sign {m : ℕ} (h0 q : ℝ) (ξPrev ξInf s Δγ : Fin m → ℝ)
    (hs : ∀ β, s β = Real.sign (Δγ β)) (α : Fin m) :
    forwardEulerHardening h0 q ξPrev ξInf s Δγ α =
      ξPrev α + h0 * ∑ β, |Δγ β| * (1 - ξPrev β / ξInf β) * latentHardeningMatrix q m α β := by
  rw [forwardEulerHardening_def, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [forwardEulerHardeningMatrix_def, hs β]
  have hmul : Real.sign (Δγ β) * Δγ β = |Δγ β| := by
    obtain hlt | heq | hgt := lt_trichotomy (Δγ β) 0
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [heq]; simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
  rw [hmul]; ring

/-! ### 4. End-to-End Bridge to Coupled Staggered Dynamic Relaxation -/

/-- Canonical backward-Euler plastic strain solution $\boldsymbol{\varepsilon}_{s+1}^p(\xi)$
defined via `Classical.choose` on `existsUnique_flowLawResidual_eq_zero` when the well-posedness
hypotheses hold (and defaulting to $\boldsymbol{\varepsilon}_s^p$ otherwise). -/
noncomputable def flowLawPlasticStrain {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (ξ : Fin m → ℝ) : Fin 6 → ℝ :=
  @dite (Fin 6 → ℝ) (C.PosDef ∧ 0 ≤ Δt ∧ (∀ α, 0 ≤ γdot0 α) ∧ (∀ α, 0 < ξ α) ∧ 1 ≤ n)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_flowLawResidual_eq_zero C M γdot0 ξ n Δt ε εpPrev
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists)
    (fun _ ↦ εpPrev)

theorem flowLawPlasticStrain_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (ξ : Fin m → ℝ) :
    flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ =
      @dite (Fin 6 → ℝ) (C.PosDef ∧ 0 ≤ Δt ∧ (∀ α, 0 ≤ γdot0 α) ∧ (∀ α, 0 < ξ α) ∧ 1 ≤ n)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_flowLawResidual_eq_zero C M γdot0 ξ n Δt ε εpPrev
          h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists)
        (fun _ ↦ εpPrev) := by rfl

/-- Specification of `flowLawPlasticStrain`: under well-posedness hypotheses,
`flowLawPlasticStrain` is an exact root of `flowLawResidual`. -/
theorem flowLawPlasticStrain_spec {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (hC : C.PosDef) (hΔt : 0 ≤ Δt) (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (hn : 1 ≤ n) :
    flowLawResidual C M γdot0 ξ n Δt ε εpPrev
      (flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ) = 0 := by
  have h : C.PosDef ∧ 0 ≤ Δt ∧ (∀ α, 0 ≤ γdot0 α) ∧ (∀ α, 0 < ξ α) ∧ 1 ≤ n :=
    ⟨hC, hΔt, hγ, hξ, hn⟩
  rw [flowLawPlasticStrain_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (existsUnique_flowLawResidual_eq_zero C M γdot0 ξ n Δt ε εpPrev
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists

/-- Uniqueness of `flowLawPlasticStrain`: under well-posedness hypotheses, any root of
`flowLawResidual` equals `flowLawPlasticStrain`. -/
theorem flowLawPlasticStrain_eq {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev εp : Fin 6 → ℝ) (hC : C.PosDef) (hΔt : 0 ≤ Δt) (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (hn : 1 ≤ n)
    (hres : flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0) :
    εp = flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ :=
  (existsUnique_flowLawResidual_eq_zero C M γdot0 ξ n Δt ε εpPrev hC hΔt hγ hξ hn).unique
    hres (flowLawPlasticStrain_spec C M γdot0 ξ n Δt ε εpPrev hC hΔt hγ hξ hn)

/-- Nonlinear flow-law slip-increment map $\Gamma(\xi)$ returning $\Delta\gamma^\alpha(\xi)$
evaluated at `flowLawPlasticStrain ... ξ`. -/
noncomputable def flowLawSolverMap {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (ξ : Fin m → ℝ) : Fin m → ℝ :=
  fun α ↦ slipIncrement C M γdot0 ξ n Δt ε (flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ) α

theorem flowLawSolverMap_def {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (ξ : Fin m → ℝ) :
    flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ = fun α ↦
      slipIncrement C M γdot0 ξ n Δt ε (flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ) α := by rfl

@[simp, grind =]
theorem flowLawSolverMap_apply {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (ξ : Fin m → ℝ) (α : Fin m) :
    flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ α =
      slipIncrement C M γdot0 ξ n Δt ε (flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ) α := by rfl

/-- Specification of `flowLawSolverMap`: `εp = flowLawPlasticStrain ... ξ` and
`Δγ = flowLawSolverMap ... ξ` satisfy Eq. (15) and the zero-residual flow law. -/
theorem flowLawSolverMap_spec {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 ξ : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (hC : C.PosDef) (hΔt : 0 ≤ Δt) (hγ : ∀ α, 0 ≤ γdot0 α)
    (hξ : ∀ α, 0 < ξ α) (hn : 1 ≤ n) :
    let εp := flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ
    let Δγ := flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ
    εp = εpPrev + ∑ α, Δγ α • M α ∧ flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0 := by
  have hres := flowLawPlasticStrain_spec C M γdot0 ξ n Δt ε εpPrev hC hΔt hγ hξ hn
  refine ⟨?_, hres⟩; ext i; have hi := congrFun hres i
  simp only [flowLawResidual_def, Pi.zero_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hi
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, flowLawSolverMap_apply]
  linarith

/-- Linear hardening solver map $\Xi(\Delta\gamma, \xi)$ solving the backward-Euler hardening
linear system at slip increments $\Delta\gamma$ and prior-step hardening $\xi_s$. -/
noncomputable def hardeningSolverMap {m : ℕ} (h0 q : ℝ) (ξPrev ξInf : Fin m → ℝ)
    (Δγ _ξ : Fin m → ℝ) : Fin m → ℝ :=
  hardeningSolution h0 q ξPrev ξInf Δγ

theorem hardeningSolverMap_def {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξ : Fin m → ℝ) :
    hardeningSolverMap h0 q ξPrev ξInf Δγ ξ = hardeningSolution h0 q ξPrev ξInf Δγ := by rfl

@[simp, grind =]
theorem hardeningSolverMap_apply {m : ℕ} (h0 q : ℝ) (ξPrev ξInf Δγ ξ : Fin m → ℝ) :
    hardeningSolverMap h0 q ξPrev ξInf Δγ ξ = hardeningSolution h0 q ξPrev ξInf Δγ := by rfl

/-- **End-to-End Coupled Staggered Fixed-Point Equivalence**: under the flow-law and hardening
well-posedness hypotheses at $\xi$, the staggered dynamic-relaxation residual
`staggeredResidual (staggeredOp (flowLawSolverMap ...) (hardeningSolverMap ...)) ξ` vanishes if
and only if $(\boldsymbol{\varepsilon}_{s+1}^p, \xi)$ is an exact simultaneous solution of the
coupled backward-Euler constitutive system (`flowLawResidual = 0` and `hardeningResidual = 0`). -/
theorem staggeredResidual_coupledSystem_iff {m : ℕ} (C : Matrix (Fin 6) (Fin 6) ℝ)
    (M : Fin m → (Fin 6 → ℝ)) (γdot0 : Fin m → ℝ) (n : ℕ) (Δt : ℝ)
    (ε εpPrev : Fin 6 → ℝ) (h0 q : ℝ) (ξPrev ξInf ξ : Fin m → ℝ)
    (hC : C.PosDef) (hΔt : 0 ≤ Δt) (hγ : ∀ α, 0 ≤ γdot0 α) (hξ : ∀ α, 0 < ξ α) (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hd : ∀ γ, 0 ≤ h0 * |flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ γ| / ξInf γ)
    (hμ : ∀ γ, 0 < 1 + (1 - q) *
      (h0 * |flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ γ| / ξInf γ)) :
    staggeredResidual
        (staggeredOp (flowLawSolverMap C M γdot0 n Δt ε εpPrev)
          (hardeningSolverMap h0 q ξPrev ξInf)) ξ = 0 ↔
      ∃ εp : Fin 6 → ℝ,
        flowLawResidual C M γdot0 ξ n Δt ε εpPrev εp = 0 ∧
        hardeningResidual h0 q ξPrev ξInf
          (fun α ↦ slipIncrement C M γdot0 ξ n Δt ε εp α) ξ = 0 := by
  rw [staggeredResidual_staggeredOp_eq_zero_iff]
  constructor
  · rintro ⟨Δγ, hΔγ, hΞ⟩
    rw [hardeningSolverMap_apply] at hΞ
    refine ⟨flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ,
      flowLawPlasticStrain_spec C M γdot0 ξ n Δt ε εpPrev hC hΔt hγ hξ hn, ?_⟩
    have hΔγ_eq : (fun α ↦ slipIncrement C M γdot0 ξ n Δt ε
        (flowLawPlasticStrain C M γdot0 n Δt ε εpPrev ξ) α) = Δγ := by rw [hΔγ]; rfl
    rw [hΔγ_eq, ← hΞ]
    have hd' : ∀ γ, 0 ≤ h0 * |Δγ γ| / ξInf γ := fun γ ↦ by rw [hΔγ]; exact hd γ
    have hμ' : ∀ γ, 0 < 1 + (1 - q) * (h0 * |Δγ γ| / ξInf γ) := fun γ ↦ by rw [hΔγ]; exact hμ γ
    exact (hardeningMatrix_shermanMorrison (ξPrev := ξPrev) hq hd' hμ').2.2.1
  · rintro ⟨εp, hflow, hhard⟩
    have hεp_eq := flowLawPlasticStrain_eq C M γdot0 ξ n Δt ε εpPrev εp hC hΔt hγ hξ hn hflow
    subst hεp_eq
    refine ⟨flowLawSolverMap C M γdot0 n Δt ε εpPrev ξ, rfl, ?_⟩
    rw [hardeningSolverMap_apply]
    exact ((hardeningResidual_eq_zero_iff_eq_hardeningSolution hq hd hμ).mp hhard).symm

/-- **Pure FCC Aluminum End-to-End Coupled Staggered Theorem**: any fixed point $\xi \in
(\mathbb{R}^{12})_{>0}$ of the aluminum staggered constitutive operator (and hence a stationary
trajectory of `dynamicRelaxIter` on `EuclideanSpace ℝ (Fin 12)`) yields a plastic strain
$\boldsymbol{\varepsilon}_{s+1}^p$ and slip increments $\Delta\gamma$ solving the full coupled
backward-Euler constitutive system for aluminum whenever
$h_0 |\Delta\gamma^\gamma| / \xi_\infty^\gamma < 5 / 2$. -/
theorem staggeredOp_fixedPoint_coupledSystem_aluminum {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ε εpPrev : Fin 6 → ℝ) (ξPrev ξInf ξ : Fin 12 → ℝ) (hξ : ∀ α, 0 < ξ α)
    (hξInf : ∀ α, 0 < ξInf α)
    (hd_lt : ∀ γ, aluminumH0 *
      |flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev ξ γ| / ξInf γ < 5 / 2)
    (hfix : staggeredOp
      (flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev)
      (hardeningSolverMap aluminumH0 aluminumQ ξPrev ξInf) ξ = ξ) :
    let εp := flowLawPlasticStrain aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev ξ
    let Δγ := flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev ξ
    let T : EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 12) := fun x ↦
      WithLp.toLp 2 (staggeredOp
        (flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
          (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev)
        (hardeningSolverMap aluminumH0 aluminumQ ξPrev ξInf) (WithLp.ofLp x))
    flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) ξ aluminumN Δt ε εpPrev εp = 0 ∧
      hardeningResidual aluminumH0 aluminumQ ξPrev ξInf Δγ ξ = 0 ∧
      ∀ k : ℕ, (dynamicRelaxIter T (WithLp.toLp 2 ξ) k).r = 0 := by
  intro εp Δγ T
  have hγ : ∀ _ : Fin 12, 0 ≤ aluminumGammaDot0 := fun _ ↦ by
    rw [aluminumGammaDot0_eq]; norm_num
  have hn : 1 ≤ aluminumN := by rw [aluminumN_eq]; norm_num
  have hq : 0 ≤ aluminumQ := by rw [aluminumQ_eq]; norm_num
  have hh0 : 0 ≤ aluminumH0 := by rw [aluminumH0_eq]; norm_num
  have hd : ∀ γ, 0 ≤ aluminumH0 * |Δγ γ| / ξInf γ := fun γ ↦
    div_nonneg (mul_nonneg hh0 (abs_nonneg _)) (hξInf γ).le
  have hμ : ∀ γ, 0 < 1 + (1 - aluminumQ) * (aluminumH0 * |Δγ γ| / ξInf γ) :=
    fun γ ↦ hardeningMatrix_mu_pos_aluminum (hd_lt γ)
  have hres0 := (staggeredResidual_eq_zero_iff _ ξ).mpr hfix
  obtain ⟨εp', hflow', hhard'⟩ := (staggeredResidual_coupledSystem_iff
    aluminumElasticityMatrix fccVoigtFlowVector (fun _ ↦ aluminumGammaDot0) aluminumN Δt ε εpPrev
    aluminumH0 aluminumQ ξPrev ξInf ξ aluminumElasticityMatrix_posDef hΔt hγ hξ hn hq hd hμ).mp
    hres0
  have hεp_eq := flowLawPlasticStrain_eq aluminumElasticityMatrix fccVoigtFlowVector
    (fun _ ↦ aluminumGammaDot0) ξ aluminumN Δt ε εpPrev εp'
    aluminumElasticityMatrix_posDef hΔt hγ hξ hn hflow'
  subst hεp_eq
  have hTfix : T (WithLp.toLp 2 ξ) = WithLp.toLp 2 ξ := by
    simp only [T]; exact congrArg (WithLp.toLp 2) hfix
  refine ⟨hflow', hhard', fun k ↦ (dynamicRelaxIter_fixedPoint hTfix k).2.1⟩

/-- **Pure FCC Aluminum Staggered Equilibrium Witness**: at zero elastic trial strain
($\boldsymbol{\varepsilon} = \boldsymbol{\varepsilon}_s^p = \boldsymbol{0}$) and unit time step
$\Delta t = 1$, the initial aluminum critical stress $\xi_0$ is an exact fixed point of the
aluminum staggered operator solving both `flowLawResidual = 0` and `hardeningResidual = 0`. -/
theorem staggeredOp_fixedPoint_aluminum_equilibrium :
    let ξ : Fin 12 → ℝ := fun _ ↦ aluminumXi0
    let ξInf : Fin 12 → ℝ := fun _ ↦ aluminumXiInf
    staggeredOp
      (flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN 1 0 0)
      (hardeningSolverMap aluminumH0 aluminumQ ξ ξInf) ξ = ξ ∧
    flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) ξ aluminumN 1 0 0
      (flowLawPlasticStrain aluminumElasticityMatrix fccVoigtFlowVector
        (fun _ ↦ aluminumGammaDot0) aluminumN 1 0 0 ξ) = 0 := by
  intro ξ ξInf
  have hγ : ∀ _ : Fin 12, 0 ≤ aluminumGammaDot0 := fun _ ↦ by
    rw [aluminumGammaDot0_eq]; norm_num
  have hξ : ∀ _ : Fin 12, 0 < aluminumXi0 := fun _ ↦ by rw [aluminumXi0_eq]; norm_num
  have hn : 1 ≤ aluminumN := by rw [aluminumN_eq]; norm_num
  have hres0 : flowLawResidual aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) ξ aluminumN 1 0 0 0 = 0 := by
    ext i; simp [flowLawResidual_def, slipIncrement_def, resolvedShearStress_def]
  have hεp0 : flowLawPlasticStrain aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN 1 0 0 ξ = 0 :=
    (flowLawPlasticStrain_eq _ _ _ _ _ _ _ _ _ aluminumElasticityMatrix_posDef zero_le_one hγ hξ hn
      hres0).symm
  have hΔγ0 : flowLawSolverMap aluminumElasticityMatrix fccVoigtFlowVector
      (fun _ ↦ aluminumGammaDot0) aluminumN 1 0 0 ξ = 0 := by
    ext α; simp [hεp0, slipIncrement_def, resolvedShearStress_def]
  have hq : 0 ≤ aluminumQ := by rw [aluminumQ_eq]; norm_num
  have hd : ∀ γ : Fin 12, 0 ≤ aluminumH0 * |(0 : Fin 12 → ℝ) γ| / ξInf γ := fun _ ↦ by simp
  have hμ : ∀ γ : Fin 12,
      0 < 1 + (1 - aluminumQ) * (aluminumH0 * |(0 : Fin 12 → ℝ) γ| / ξInf γ) := fun _ ↦ by simp
  have hhard0 : hardeningResidual aluminumH0 aluminumQ ξ ξInf 0 ξ = 0 := by
    rw [hardeningResidual_eq_zero_iff]; intro α; simp
  refine ⟨?_, by rwa [hεp0]⟩
  rw [staggeredOp_apply, hΔγ0, hardeningSolverMap_apply]
  exact ((hardeningResidual_eq_zero_iff_eq_hardeningSolution hq hd hμ).mp hhard0).symm

end Papers.arxiv_2401_15962.CrystalPlasticity
end
