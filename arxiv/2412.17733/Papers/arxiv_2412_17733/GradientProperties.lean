module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.GradientFormulation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.Sobolev.CircleReal.NemytskiiBoot
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Gradient Structure, Invariances, Joint Regularity, and First Integral for Dimer FPUT Waves

This module formalizes the variational gradient formulation of the periodic dimer FPUT
traveling-wave operator `Phib`, its shift and translation invariances, derivative and constant-mode
orthogonality, joint `C¹` regularity on `SobolevPair 2 × ℝ` (for `Phib`, `PhibFDerivFst`, and
`fderiv ℝ`), and the direct spatial first integral.

## Main declarations

* `Papers.arxiv_2412_17733.kineticEnergyT`, `potentialEnergyP`, `actionFunctionalG`,
  `hasFDerivAt_actionFunctionalG_fst`, `fderiv_actionFunctionalG_fst_apply`: variational kinetic
  and potential energies and the `L²`-gradient identity `D_φ G_c(φ, ω) η = ⟨Φ_c(φ, ω), η⟩`.
* `Papers.arxiv_2412_17733.actionFunctionalG_pairShift`, `PhibAt_pairShift`, `Phib_pairShift`,
  `inner_Phib_pairDeriv_eq_zero`: shift invariance and derivative orthogonality.
* `Papers.arxiv_2412_17733.actionFunctionalG_add_smul_nub0`, `PhibAt_add_smul_nub0`,
  `Phib_add_smul_nub0`, `inner_PhibAt_nub0_eq_zero`, `inner_Phib_nub0_eq_zero`: translation
  invariance and orthogonality to the constant kernel mode `nub0`.
* `Papers.arxiv_2412_17733.PhibDerivSnd`, `hasDerivAt_Phib_snd`, `contDiff_Phib`,
  `contDiff_PhibFDerivFst`, `hasFDerivAt_Phib`, `contDiff_fderiv_Phib`: joint `C¹` regularity of
  `Phib`, `D_φ Phib`, and `fderiv Phib` on `SobolevPair 2 × ℝ`.
* `Papers.arxiv_2412_17733.firstIntegralI`, `firstIntegralJ`, `firstIntegralJ_periodic`,
  `hasDerivAt_firstIntegralJ`, `inner_Phib_pairDeriv_eq_integral_deriv_firstIntegralJ`,
  `inner_Phib_pairDeriv_eq_zero_via_firstIntegral`, `inner_linL_pairDeriv_eq_zero_via_gradient`:
  direct first integral, gradient-free derivative orthogonality, and linearized orthogonality.

## Source correspondence

* `arXiv:2412.17733v1`, Section 3.1 (`thm: G`, `eqn: T`, `eqn: P`, `eqn: Gc`, `eqn: Phib Frechet`,
  `cor: shift`, `eqn: Phib derivative ortho`, `cor: trans invar`), Section 3.2
  (`lem: Phib regularity`), Section 4 (`lem: deriv ortho`, `eqn: Jc`, `eqn: ip Phib phib J`),
  and Appendices B.4–B.5 (`app: proof of lem Phib regularity`, `eqn: Lc ortho cond`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Gradient structure of the traveling-wave operator -/

section GradientStructure

/-- Kinetic energy functional `T(φ, ω) = (ω² / 2) ⟨M φ'', φ⟩` on `SobolevPair 2 × ℝ`. -/
def kineticEnergyT (m : ℝ) (φ : SobolevPair 2) (ω : ℝ) : ℝ :=
  (ω ^ 2 / 2) * inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
    (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ)

theorem kineticEnergyT_def (m : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    kineticEnergyT m φ ω = (ω ^ 2 / 2) *
      inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) := by rfl

/-- Potential energy functional `P(φ, ω) = ⟨Vb(Δ_+(ω) φ), 1⟩` on `SobolevPair 2 × ℝ`. -/
def potentialEnergyP (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) (ω : ℝ) : ℝ :=
  inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
    (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω φ))) oneb

theorem potentialEnergyP_def (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    potentialEnergyP V₁ V₂ φ ω = inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
      (potentialMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω φ))) oneb := by rfl

/-- Action functional `G_c(φ, ω) = c² T(φ, ω) + P(φ, ω)` on `SobolevPair 2 × ℝ`. -/
def actionFunctionalG (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) : ℝ :=
  c ^ 2 * kineticEnergyT m φ ω + potentialEnergyP V₁ V₂ φ ω

theorem actionFunctionalG_def (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    actionFunctionalG V₁ V₂ m c φ ω =
      c ^ 2 * kineticEnergyT m φ ω + potentialEnergyP V₁ V₂ φ ω := by rfl

private theorem inner_secondDeriv_symm (u v : CircleRealSobolev 2) :
    inner ℝ (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1)
          (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2) u))
        (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) v) =
      inner ℝ (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1)
          (CircleRealSobolev.derivative (by norm_num : (0 : ℝ) + 1 + 1 ≤ 2) v))
        (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) := by
  refine (CircleRealSobolev.hasSum_inner _ _).unique ?_
  refine (CircleRealSobolev.hasSum_inner _ _).congr_fun fun n ↦ ?_
  simp only [CircleRealSobolev.coeff_derivative, CircleRealSobolev.coeff_inclusion, mul_zero,
    CircleSobolev.weight_zero_left, one_mul]
  rw [show (I * (n : ℂ)) * ((I * (n : ℂ)) * u.coeff n) = ((-(n : ℝ) ^ 2 : ℝ) : ℂ) * u.coeff n
    by push_cast; linear_combination (n : ℂ) ^ 2 * u.coeff n * Complex.I_sq]
  rw [show (I * (n : ℂ)) * ((I * (n : ℂ)) * v.coeff n) = ((-(n : ℝ) ^ 2 : ℝ) : ℂ) * v.coeff n
    by push_cast; linear_combination (n : ℂ) ^ 2 * v.coeff n * Complex.I_sq]
  rw [← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm]

private theorem inner_mulMassMatrix_pairSecondDeriv_symm (m : ℝ) (φ ψ : SobolevPair 2) :
    inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) =
      inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) ψ))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) := by
  change inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)).fst
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ).fst +
    inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)).snd
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ).snd =
    inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) ψ)).fst
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ).fst +
    inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) ψ)).snd
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ).snd
  simp only [mulMassMatrix_fst, mulMassMatrix_snd, pairSecondDeriv_fst, pairSecondDeriv_snd,
    pairInclusion_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_smul_left]
  rw [inner_secondDeriv_symm φ.fst ψ.fst, inner_secondDeriv_symm φ.snd ψ.snd]

/-- Partial Fréchet differentiability of `kineticEnergyT` with respect to `φ`. -/
theorem hasFDerivAt_kineticEnergyT_fst (m : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    HasFDerivAt (fun ψ ↦ kineticEnergyT m ψ ω)
      ((InnerProductSpace.toDualMap ℝ (SobolevPair 0)
        (ω ^ 2 • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))).comp
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))) φ := by
  let L₁ : SobolevPair 2 →L[ℝ] SobolevPair 0 :=
    (mulMassMatrix m).comp (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))
  let L₂ : SobolevPair 2 →L[ℝ] SobolevPair 0 := pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
  have hinner := (L₁.hasFDerivAt (x := φ)).inner ℝ (L₂.hasFDerivAt (x := φ))
  refine ((hinner.const_mul (ω ^ 2 / 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ψ ↦ (kineticEnergyT_def m ψ ω).symm)).congr_fderiv ?_
  ext η
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDualMap_apply_apply, inner_smul_left, smul_eq_mul,
    starRingEnd_apply, star_trivial, L₁, L₂]
  rw [inner_mulMassMatrix_pairSecondDeriv_symm m η φ]; ring

/-- Partial Fréchet differentiability of `potentialEnergyP` with respect to `φ` for `C³`
potentials. -/
theorem hasFDerivAt_potentialEnergyP_fst {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂) (φ : SobolevPair 2) (ω : ℝ) :
    HasFDerivAt (fun ψ ↦ potentialEnergyP V₁ V₂ ψ ω)
      ((InnerProductSpace.toDualMap ℝ (SobolevPair 0)
        (-DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          (forceMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω φ))))).comp
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))) φ := by
  have hpot := hasFDerivAt_potentialMap le_rfl (by simpa using hV₁) (by simpa using hV₂)
    (DeltaPlus ω φ)
  have hcomp := ((InnerProductSpace.toDualMap ℝ (SobolevPair 0) oneb).comp
    (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))).hasFDerivAt.comp φ
    (hpot.comp φ (DeltaPlus ω).hasFDerivAt)
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ ↦ ?_)).congr_fderiv ?_
  · simp [potentialEnergyP_def, InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
  · ext η
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDualMap_apply_apply,
      potentialMapFDeriv_apply, inner_neg_left]
    rw [real_inner_comm, inner_pairMul_oneb, pairInclusion_DeltaPlus]
    conv_lhs => rw [real_inner_comm, inner_DeltaPlus_eq_neg_inner_DeltaMinus, real_inner_comm]

/-- Gradient formulation: for `V₁, V₂ ∈ C³`, the Fréchet derivative of `G_c(·, ω)` at `φ` is
represented in `L²` by `Phib V₁ V₂ m c φ ω`. -/
theorem hasFDerivAt_actionFunctionalG_fst {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    HasFDerivAt (fun ψ ↦ actionFunctionalG V₁ V₂ m c ψ ω)
      ((InnerProductSpace.toDualMap ℝ (SobolevPair 0) (Phib V₁ V₂ m c φ ω)).comp
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))) φ := by
  have hG := ((hasFDerivAt_kineticEnergyT_fst m φ ω).const_mul (c ^ 2)).add
    (hasFDerivAt_potentialEnergyP_fst hV₁ hV₂ φ ω)
  refine (hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ ↦
    (actionFunctionalG_def V₁ V₂ m c ψ ω).symm)).congr_fderiv ?_
  ext η
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDualMap_apply_apply, smul_eq_mul, starRingEnd_apply, star_trivial,
    Phib_eq_sub_DeltaMinus, inner_sub_left, inner_smul_left, inner_neg_left]
  ring

/-- Pointwise formula `fderiv ℝ (fun ψ ↦ G_c(ψ, ω)) φ η = ⟨Φ_c(φ, ω), η⟩`. -/
theorem fderiv_actionFunctionalG_fst_apply {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    (m c : ℝ) (φ η : SobolevPair 2) (ω : ℝ) :
    fderiv ℝ (fun ψ ↦ actionFunctionalG V₁ V₂ m c ψ ω) φ η =
      inner ℝ (Phib V₁ V₂ m c φ ω) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) η) := by
  rw [(hasFDerivAt_actionFunctionalG_fst hV₁ hV₂ m c φ ω).fderiv]; rfl

end GradientStructure

/-! ### Shift invariance and derivative orthogonality -/

section ShiftInvariance

private theorem mulMassMatrix_pairShift {s : ℝ} (m θ : ℝ) (φ : SobolevPair s) :
    mulMassMatrix m (pairShift θ φ) = pairShift θ (mulMassMatrix m φ) :=
  ext_coeffPair fun n ↦ by simp only [coeffPair_mulMassMatrix, coeffPair_pairShift, map_smul]

private theorem pairSecondDeriv_pairShift {r s : ℝ} (h : r + 2 ≤ s) (θ : ℝ) (φ : SobolevPair s) :
    pairSecondDeriv h (pairShift θ φ) = pairShift θ (pairSecondDeriv h φ) := by
  simp [pairSecondDeriv_def]

/-- Shift invariance of the kinetic energy `T(S^θ φ, ω) = T(φ, ω)`. -/
theorem kineticEnergyT_pairShift (m θ : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    kineticEnergyT m (pairShift θ φ) ω = kineticEnergyT m φ ω := by
  simp only [kineticEnergyT_def, pairSecondDeriv_pairShift, mulMassMatrix_pairShift,
    pairInclusion_pairShift, inner_pairShift_pairShift]

/-- Shift invariance of the potential energy `P(S^θ φ, ω) = P(φ, ω)`. -/
theorem potentialEnergyP_pairShift (V₁ V₂ : ℝ → ℝ) (θ : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    potentialEnergyP V₁ V₂ (pairShift θ φ) ω = potentialEnergyP V₁ V₂ φ ω := by
  have hone : pairShift (-θ) (oneb (s := 0)) = oneb := by
    refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [oneb_def, pairShift_apply, CircleRealSobolev.shift_constMode]
  simp only [potentialEnergyP_def, DeltaPlus_pairShift, potentialMap_pairShift,
    pairInclusion_pairShift, inner_pairShift, hone]

/-- Shift invariance of the action functional `G_c(S^θ φ, ω) = G_c(φ, ω)`. -/
theorem actionFunctionalG_pairShift (V₁ V₂ : ℝ → ℝ) (m c θ : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    actionFunctionalG V₁ V₂ m c (pairShift θ φ) ω = actionFunctionalG V₁ V₂ m c φ ω := by
  rw [actionFunctionalG_def, actionFunctionalG_def, kineticEnergyT_pairShift,
    potentialEnergyP_pairShift]

/-- Shift equivariance `PhibAt ... (pairShift θ φ) ω = pairShift θ (PhibAt ... φ ω)`. -/
theorem PhibAt_pairShift {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ)
    (m c θ : ℝ) (φ : SobolevPair s) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c (pairShift θ φ) ω = pairShift θ (PhibAt hs2 hrs V₁ V₂ m c φ ω) := by
  simp only [PhibAt_eq_sub_DeltaMinus, pairSecondDeriv_pairShift, mulMassMatrix_pairShift,
    DeltaPlus_pairShift, forceMap_pairShift, pairInclusion_pairShift, DeltaMinus_pairShift,
    map_sub, map_smul]

/-- Shift equivariance `Phib ... (pairShift θ φ) ω = pairShift θ (Phib ... φ ω)`. -/
theorem Phib_pairShift (V₁ V₂ : ℝ → ℝ) (m c θ : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    Phib V₁ V₂ m c (pairShift θ φ) ω = pairShift θ (Phib V₁ V₂ m c φ ω) :=
  PhibAt_pairShift le_rfl (by norm_num) V₁ V₂ m c θ φ ω

private def pairTruncate (N : ℕ) (t : ℝ) (φ : SobolevPair 2) : SobolevPair t :=
  WithLp.toLp 2 (CircleRealSobolev.truncate N t φ.fst, CircleRealSobolev.truncate N t φ.snd)

private theorem pairInclusion_pairTruncate (N : ℕ) (φ : SobolevPair 2) :
    pairInclusion (by norm_num : (2 : ℝ) ≤ 3) (pairTruncate N 3 φ) = pairTruncate N 2 φ :=
  ext_coeffPair fun n ↦ by ext i; fin_cases i <;> simp [pairTruncate, pairInclusion_apply]

private theorem inner_Phib_pairDeriv_eq_zero_of_dense {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂) (m c ω : ℝ) (φ : SobolevPair 2)
    (hsmooth : ∀ ψ : SobolevPair 3,
      inner ℝ (Phib V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω)
        (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)
          (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ)) = 0) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ) = 0 := by
  have hdV₁ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₁) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₁ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₁).deriv'
  have hdV₂ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₂) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₂ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₂).deriv'
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) (CircleRealSobolev 2)
  have hforce : Continuous (forceMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂) := by
    rw [forceMap_def]
    exact E.symm.continuous.comp
      (((CircleRealSobolev.continuous_nemytskii le_rfl hdV₁).comp
          (continuous_fst.comp E.continuous)).prodMk
        ((CircleRealSobolev.continuous_nemytskii le_rfl hdV₂).comp
          (continuous_snd.comp E.continuous)))
  have hPhib : Continuous (fun ψ : SobolevPair 2 ↦ Phib V₁ V₂ m c ψ ω) := by
    rw [show (fun ψ : SobolevPair 2 ↦ Phib V₁ V₂ m c ψ ω) = fun ψ ↦
        (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) ψ) -
          DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
            (forceMap (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ (DeltaPlus ω ψ))) from
      funext fun ψ ↦ Phib_eq_sub_DeltaMinus V₁ V₂ m c ψ ω]
    have hlin := ((mulMassMatrix m).comp
      (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))).continuous.const_smul (c ^ 2 * ω ^ 2)
    exact hlin.sub
      (((DeltaMinus (s := 0) ω).comp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))).continuous.comp
        (hforce.comp (DeltaPlus ω).continuous))
  have htend_trunc : Tendsto (fun N : ℕ ↦ pairTruncate N 2 φ) atTop (𝓝 φ) :=
    (E.symm.continuous.tendsto (φ.fst, φ.snd)).comp
      ((CircleRealSobolev.tendsto_truncate 2 φ.fst).prodMk_nhds
        (CircleRealSobolev.tendsto_truncate 2 φ.snd))
  have hcont : Continuous fun ψ : SobolevPair 2 ↦
      inner ℝ (Phib V₁ V₂ m c ψ ω) (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ) :=
    hPhib.inner (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)).continuous
  have htend : Tendsto (fun N : ℕ ↦ inner ℝ (Phib V₁ V₂ m c (pairTruncate N 2 φ) ω)
      (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (pairTruncate N 2 φ))) atTop
      (𝓝 (inner ℝ (Phib V₁ V₂ m c φ ω) (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ))) :=
    (hcont.tendsto φ).comp htend_trunc
  have hzero : (fun N : ℕ ↦ inner ℝ (Phib V₁ V₂ m c (pairTruncate N 2 φ) ω)
      (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (pairTruncate N 2 φ))) = fun _ ↦ 0 :=
    funext fun N ↦ by rw [← pairInclusion_pairTruncate N φ]; exact hsmooth (pairTruncate N 3 φ)
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Derivative orthogonality `⟨Phib V₁ V₂ m c φ ω, φ'⟩ = 0` for all `φ : SobolevPair 2`
when `V₁, V₂ ∈ C³`, proved via shift invariance of `actionFunctionalG` and Fourier density. -/
theorem inner_Phib_pairDeriv_eq_zero {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ) = 0 := by
  refine inner_Phib_pairDeriv_eq_zero_of_dense hV₁ hV₂ m c ω φ fun ψ ↦ ?_
  have hshift : HasDerivAt
      (fun θ ↦ pairShift θ (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ))
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ) 0 := by
    have h0 := hasDerivAt_pairShiftInclusionCLM_apply (by norm_num : (2 : ℝ) + 1 ≤ 3) 0 ψ
    refine h0.congr_deriv ?_
    rw [pairShiftDerivCLM_apply, pairShift_zero]
  have hG0 := (hasFDerivAt_actionFunctionalG_fst hV₁ hV₂ m c
    (pairShift (0 : ℝ) (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ)) ω).comp_hasDerivAt 0 hshift
  rw [pairShift_zero] at hG0
  have hconst : HasDerivAt
      (fun θ ↦ actionFunctionalG V₁ V₂ m c
        (pairShift θ (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ)) ω) 0 0 :=
    (hasDerivAt_const (0 : ℝ)
      (actionFunctionalG V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω)
    ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ actionFunctionalG_pairShift V₁ V₂ m c θ _ ω)
  have hder := hG0.unique hconst
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDualMap_apply_apply,
    pairInclusion_pairDeriv] at hder
  simpa [pairDeriv_pairInclusion] using hder

end ShiftInvariance

/-! ### Translation invariance and orthogonality to constant modes -/

section TranslationInvariance

private theorem pairSecondDeriv_nub0 {r s : ℝ} (h : r + 2 ≤ s) :
    pairSecondDeriv h (nub0 (s := s)) = 0 :=
  ext_coeffPair fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · ext i; fin_cases i <;> simp [nub0_def, pairConstMode_def, hn]

/-- Translation invariance of `kineticEnergyT`: `T(φ + α ν₀, ω) = T(φ, ω)`. -/
theorem kineticEnergyT_add_smul_nub0 (m α : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    kineticEnergyT m (φ + α • nub0) ω = kineticEnergyT m φ ω := by
  have h2nd : pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) (φ + α • nub0) =
      pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ := by
    rw [map_add, map_smul, pairSecondDeriv_nub0, smul_zero, add_zero]
  have hortho : inner ℝ (mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
      (nub0 (s := 0)) = 0 := by
    rw [nub0_def, inner_pairConstMode_right]; simp
  simp only [kineticEnergyT_def, h2nd, map_add, map_smul, pairInclusion_nub0, inner_add_right,
    inner_smul_right, hortho, mul_zero, add_zero]

/-- Translation invariance of `potentialEnergyP`: `P(φ + α ν₀, ω) = P(φ, ω)`. -/
theorem potentialEnergyP_add_smul_nub0 (V₁ V₂ : ℝ → ℝ) (α : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    potentialEnergyP V₁ V₂ (φ + α • nub0) ω = potentialEnergyP V₁ V₂ φ ω := by
  simp [potentialEnergyP_def]

/-- Translation invariance of `actionFunctionalG`: `G_c(φ + α ν₀, ω) = G_c(φ, ω)`. -/
theorem actionFunctionalG_add_smul_nub0 (V₁ V₂ : ℝ → ℝ) (m c α : ℝ)
    (φ : SobolevPair 2) (ω : ℝ) :
    actionFunctionalG V₁ V₂ m c (φ + α • nub0) ω = actionFunctionalG V₁ V₂ m c φ ω := by
  rw [actionFunctionalG_def, actionFunctionalG_def, kineticEnergyT_add_smul_nub0,
    potentialEnergyP_add_smul_nub0]

/-- Translation invariance of `PhibAt`: `PhibAt ... (φ + α ν₀) ω = PhibAt ... φ ω`. -/
theorem PhibAt_add_smul_nub0 {r s : ℝ} (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s) (V₁ V₂ : ℝ → ℝ)
    (m c α : ℝ) (φ : SobolevPair s) (ω : ℝ) :
    PhibAt hs2 hrs V₁ V₂ m c (φ + α • nub0) ω = PhibAt hs2 hrs V₁ V₂ m c φ ω := by
  simp [PhibAt_eq_sub_DeltaMinus, pairSecondDeriv_nub0]

/-- Translation invariance of `Phib`: `Phib V₁ V₂ m c (φ + α ν₀) ω = Phib V₁ V₂ m c φ ω`. -/
theorem Phib_add_smul_nub0 (V₁ V₂ : ℝ → ℝ) (m c α : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    Phib V₁ V₂ m c (φ + α • nub0) ω = Phib V₁ V₂ m c φ ω :=
  PhibAt_add_smul_nub0 le_rfl (by norm_num) V₁ V₂ m c α φ ω

/-- Unconditional orthogonality `⟨ι(PhibAt ... φ ω), ν₀⟩ = 0` for `0 ≤ r`. -/
theorem inner_PhibAt_nub0_eq_zero {r s : ℝ} (hr0 : 0 ≤ r) (hs2 : 2 ≤ s) (hrs : r + 2 ≤ s)
    (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair s) (ω : ℝ) :
    inner ℝ (pairInclusion hr0 (PhibAt hs2 hrs V₁ V₂ m c φ ω)) (nub0 (s := 0)) = 0 := by
  rw [PhibAt_eq_sub_DeltaMinus, map_sub, map_smul, pairInclusion_DeltaMinus]
  have h1 : inner ℝ (pairInclusion hr0 (mulMassMatrix m (pairSecondDeriv hrs φ)))
      (nub0 (s := 0)) = 0 := by
    rw [nub0_def, inner_pairConstMode_right]; simp
  have h2 : inner ℝ (DeltaMinus ω (pairInclusion hr0 (pairInclusion (by linarith : r ≤ s)
      (forceMap (by linarith : 1 / 2 < s) V₁ V₂ (DeltaPlus ω φ))))) (nub0 (s := 0)) = 0 := by
    rw [real_inner_comm, ← neg_eq_zero, ← inner_DeltaPlus_eq_neg_inner_DeltaMinus,
      DeltaPlus_nub0, inner_zero_left]
  simp only [inner_sub_left, inner_smul_left, h1, h2, mul_zero, sub_zero]

/-- Unconditional orthogonality `⟨Phib V₁ V₂ m c φ ω, ν₀⟩ = 0` in `SobolevPair 0`. -/
theorem inner_Phib_nub0_eq_zero (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (nub0 (s := 0)) = 0 := by
  simpa [pairInclusion_refl] using
    inner_PhibAt_nub0_eq_zero le_rfl le_rfl (by norm_num) V₁ V₂ m c φ ω

/-- Gradient-formulation proof of `⟨Phib V₁ V₂ m c φ ω, ν₀⟩ = 0` via differentiating
`α ↦ actionFunctionalG V₁ V₂ m c (φ + α • nub0) ω` at `α = 0`. -/
theorem inner_Phib_nub0_eq_zero_of_actionFunctionalG {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (nub0 (s := 0)) = 0 := by
  have hline : HasDerivAt (fun α : ℝ ↦ φ + α • nub0) (nub0 (s := 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (nub0 (s := 2))).const_add φ
  have hG := (hasFDerivAt_actionFunctionalG_fst hV₁ hV₂ m c (φ + (0 : ℝ) • nub0) ω).comp_hasDerivAt
    0 hline
  simp only [zero_smul, add_zero] at hG
  have hconst : HasDerivAt (fun α : ℝ ↦ actionFunctionalG V₁ V₂ m c (φ + α • nub0) ω) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (actionFunctionalG V₁ V₂ m c φ ω)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun α ↦ actionFunctionalG_add_smul_nub0 V₁ V₂ m c α φ ω)
  simpa [ContinuousLinearMap.comp_apply, InnerProductSpace.toDualMap_apply_apply,
    pairInclusion_nub0] using hG.unique hconst

end TranslationInvariance

/-! ### Joint `C¹` regularity on `SobolevPair 2 × ℝ` -/

section JointRegularity

private def fst2CLM : SobolevPair 2 →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).toContinuousLinearMap

private def snd2CLM : SobolevPair 2 →L[ℝ] CircleRealSobolev 2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 2) _).toContinuousLinearMap

private def in1CLM : CircleRealSobolev 0 →L[ℝ] SobolevPair 0 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 0) _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

private def in2CLM : CircleRealSobolev 0 →L[ℝ] SobolevPair 0 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CircleRealSobolev 0) _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)

private theorem in1CLM_add_in2CLM (a b : CircleRealSobolev 0) :
    in1CLM a + in2CLM b = WithLp.toLp 2 (a, b) := by
  refine WithLp.ofLp_injective 2 ?_; ext1 <;> simp [in1CLM, in2CLM]

private def contArg (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2)
    (p : SobolevPair 2 × ℝ) : C(AddCircle (2 * π), ℝ) :=
  t_sign • CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
    (CircleRealSobolev.shift (s_sign * p.2)
      (CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₁ p.1)) -
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ p.1))

private theorem contArg_eq (t_sign s_sign : ℝ)
    (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (φ : SobolevPair 2) (ω : ℝ) :
    contArg t_sign s_sign L₁ L₂ (φ, ω) =
      CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 2)
        (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ φ) - L₂ φ)) := by
  rw [contArg, map_sub, CircleRealSobolev.toRealContinuousMap_inclusion,
    ← CircleRealSobolev.inclusion_shift, CircleRealSobolev.toRealContinuousMap_inclusion,
    ← map_sub, ← map_smul]

private theorem contDiff_postcomp_contArg {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
    ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
      (⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ p) := by
  have h1 : ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
      CircleRealSobolev.shift (s_sign * p.2)
        (CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₁ p.1)) :=
    (CircleRealSobolev.contDiff_shift (by norm_num : (1 : ℝ) + 1 ≤ 2)).comp
      (((contDiff_const (c := s_sign)).mul contDiff_snd).prodMk (L₁.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
      CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ p.1) :=
    ((CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).comp L₂).contDiff.comp contDiff_fst
  exact (ContinuousMap.contDiff_postcomp 1 ⟨g, hg.continuous⟩ (by exact_mod_cast hg)).comp
    ((contDiff_const (c := t_sign)).smul
      ((CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)).contDiff.comp
        (h1.sub h2)))

private theorem postcomp_contArg_eq (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (t_sign s_sign : ℝ)
    (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (p : SobolevPair 2 × ℝ) :
    (⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ p) =
      CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) g
          (t_sign • (CircleRealSobolev.shift (s_sign * p.2) (L₁ p.1) - L₂ p.1))) := by
  have hg' : ContDiff ℝ ⌈(2 : ℝ)⌉₊ g := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using hg
  ext x
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, contArg_eq,
    CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hg']

private theorem hasDerivAt_ofReal_postcomp {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2)
    (φ : SobolevPair 2) (ω : ℝ) :
    HasDerivAt
      (fun θ ↦ CircleRealSobolev.ofRealContinuousMap
        ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ (φ, θ))))
      (CircleRealSobolev.mulContinuous
        ((⟨deriv g, hg.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
          (contArg t_sign s_sign L₁ L₂ (φ, ω)))
        ((t_sign * s_sign) • CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2)
          (s_sign * ω) (L₁ φ))) ω := by
  let G : C(ℝ, ℝ) := ⟨g, hg.continuous⟩
  have hmul : HasDerivAt (fun θ : ℝ ↦ s_sign * θ) s_sign ω := by
    simpa using (hasDerivAt_id ω).const_mul s_sign
  have hsh := HasDerivAt.scomp ω
    (CircleRealSobolev.hasDerivAt_shift (by norm_num : (1 : ℝ) + 1 ≤ 2) (L₁ φ) (s_sign * ω)) hmul
  have hd : HasDerivAt (fun θ ↦ contArg t_sign s_sign L₁ L₂ (φ, θ))
      (CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
        ((t_sign * s_sign) • CircleRealSobolev.shift (s_sign * ω)
          (CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2) (L₁ φ)))) ω := by
    have hd0 : HasDerivAt (fun θ ↦ CircleRealSobolev.shift (s_sign * θ)
          (CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₁ φ)) -
        CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ φ))
        (s_sign • CircleRealSobolev.shift (s_sign * ω)
          (CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2) (L₁ φ))) ω := by
      simpa [Function.comp_def] using
        hsh.sub_const (CircleRealSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (L₂ φ))
    refine ((t_sign • CircleRealSobolev.toRealContinuousMap
      (by norm_num : (1 / 2 : ℝ) < 1)).hasFDerivAt.comp_hasDerivAt ω hd0).congr_deriv ?_
    simp only [smul_apply, map_smul, smul_smul, mul_comm]
  have hg1 : ContDiff ℝ 1 ⇑G := hg.of_le (by norm_num)
  have hof := CircleRealSobolev.ofRealContinuousMap.hasFDerivAt.comp_hasDerivAt ω
    ((ContinuousMap.hasFDerivAt_postcomp G hg1
      (contArg t_sign s_sign L₁ L₂ (φ, ω))).comp_hasDerivAt ω hd)
  refine hof.congr_deriv ?_
  have hcm : ContinuousMap.applyContinuousLinearMap
      ((⟨fderiv ℝ ⇑G, hg1.continuous_fderiv one_ne_zero⟩ : C(ℝ, ℝ →L[ℝ] ℝ)).comp
        (contArg t_sign s_sign L₁ L₂ (φ, ω)))
      (CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
        ((t_sign * s_sign) • CircleRealSobolev.shift (s_sign * ω)
          (CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2) (L₁ φ)))) =
      ((⟨deriv g, hg.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
          (contArg t_sign s_sign L₁ L₂ (φ, ω))) *
        CircleRealSobolev.toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
          ((t_sign * s_sign) • CircleRealSobolev.shift (s_sign * ω)
            (CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2) (L₁ φ))) := by
    ext x
    rw [ContinuousMap.applyContinuousLinearMap_apply]
    simp [G, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]; ring
  rw [hcm, ← CircleRealSobolev.mulContinuous_ofRealContinuousMap,
    CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap]
  congr 1; simp [CircleRealSobolev.shiftDerivCLM_apply]

/-- Partial `ω`-derivative `∂_ω Φ_c(φ, ω) : SobolevPair 0` of the periodic traveling-wave
operator `Phib`. -/
def PhibDerivSnd (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) : SobolevPair 0 :=
  (2 * c ^ 2 * ω) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ) +
    WithLp.toLp 2
      (CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
          (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
            (deriv (deriv V₂)) (φ.fst - CircleRealSobolev.shift (-ω) φ.snd)))
          (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.snd) -
        CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
          (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
            (deriv (deriv V₁)) (CircleRealSobolev.shift ω φ.snd - φ.fst)))
          (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.snd),
       CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
          (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
            (deriv (deriv V₁)) (φ.snd - CircleRealSobolev.shift (-ω) φ.fst)))
          (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.fst) -
        CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
          (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
            (deriv (deriv V₂)) (CircleRealSobolev.shift ω φ.fst - φ.snd)))
          (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.fst))

theorem PhibDerivSnd_def (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    PhibDerivSnd V₁ V₂ m c φ ω =
      (2 * c ^ 2 * ω) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ) +
        WithLp.toLp 2
          (CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
              (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
                (deriv (deriv V₂)) (φ.fst - CircleRealSobolev.shift (-ω) φ.snd)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.snd) -
            CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
              (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
                (deriv (deriv V₁)) (CircleRealSobolev.shift ω φ.snd - φ.fst)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.snd),
           CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
              (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
                (deriv (deriv V₁)) (φ.snd - CircleRealSobolev.shift (-ω) φ.fst)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.fst) -
            CircleRealSobolev.mulContinuous (CircleRealSobolev.toRealContinuousMap
              (by norm_num : (1 / 2 : ℝ) < 2) (CircleRealSobolev.nemytskii (by norm_num)
                (deriv (deriv V₂)) (CircleRealSobolev.shift ω φ.fst - φ.snd)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.fst)) := by rfl

private theorem PhibDerivSnd_eq_mulContinuous {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    PhibDerivSnd V₁ V₂ m c φ ω =
      (2 * c ^ 2 * ω) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ) +
        (in1CLM
          (CircleRealSobolev.mulContinuous
              ((⟨deriv (deriv V₂), (hV₂.deriv' : ContDiff ℝ 3 _).continuous_deriv (by norm_num)⟩ :
                  C(ℝ, ℝ)).comp (contArg (-1) (-1) snd2CLM fst2CLM (φ, ω)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.snd) -
            CircleRealSobolev.mulContinuous
              ((⟨deriv (deriv V₁), (hV₁.deriv' : ContDiff ℝ 3 _).continuous_deriv (by norm_num)⟩ :
                  C(ℝ, ℝ)).comp (contArg 1 1 snd2CLM fst2CLM (φ, ω)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.snd)) +
        in2CLM
          (CircleRealSobolev.mulContinuous
              ((⟨deriv (deriv V₁), (hV₁.deriv' : ContDiff ℝ 3 _).continuous_deriv (by norm_num)⟩ :
                  C(ℝ, ℝ)).comp (contArg (-1) (-1) fst2CLM snd2CLM (φ, ω)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (-ω) φ.fst) -
            CircleRealSobolev.mulContinuous
              ((⟨deriv (deriv V₂), (hV₂.deriv' : ContDiff ℝ 3 _).continuous_deriv (by norm_num)⟩ :
                  C(ℝ, ℝ)).comp (contArg 1 1 fst2CLM snd2CLM (φ, ω)))
              (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) ω φ.fst))) := by
  have hddV₁ : ContDiff ℝ 2 (deriv (deriv V₁)) := (hV₁.deriv' : ContDiff ℝ 3 _).deriv'
  have hddV₂ : ContDiff ℝ 2 (deriv (deriv V₂)) := (hV₂.deriv' : ContDiff ℝ 3 _).deriv'
  rw [PhibDerivSnd_def, in1CLM_add_in2CLM,
    postcomp_contArg_eq (deriv (deriv V₂)) hddV₂ (-1) (-1) snd2CLM fst2CLM (φ, ω),
    postcomp_contArg_eq (deriv (deriv V₁)) hddV₁ 1 1 snd2CLM fst2CLM (φ, ω),
    postcomp_contArg_eq (deriv (deriv V₁)) hddV₁ (-1) (-1) fst2CLM snd2CLM (φ, ω),
    postcomp_contArg_eq (deriv (deriv V₂)) hddV₂ 1 1 fst2CLM snd2CLM (φ, ω)]
  simp [fst2CLM, snd2CLM, neg_sub]

/-- Partial differentiability of `ω ↦ Phib V₁ V₂ m c φ ω` with derivative `PhibDerivSnd`. -/
theorem hasDerivAt_Phib_snd {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    HasDerivAt (fun θ ↦ Phib V₁ V₂ m c φ θ) (PhibDerivSnd V₁ V₂ m c φ ω) ω := by
  have hV₁' : ContDiff ℝ 3 V₁ := hV₁.of_le (by norm_num)
  have hV₂' : ContDiff ℝ 3 V₂ := hV₂.of_le (by norm_num)
  have hdV₁ : ContDiff ℝ 2 (deriv V₁) := (hV₁' : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₁).deriv'
  have hdV₂ : ContDiff ℝ 2 (deriv V₂) := (hV₂' : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₂).deriv'
  have hPhib (θ : ℝ) : Phib V₁ V₂ m c φ θ =
      (c ^ 2 * θ ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ) +
        (in1CLM
          (CircleRealSobolev.ofRealContinuousMap
            ((⟨deriv V₂, hV₂'.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
              (contArg (-1) (-1) snd2CLM fst2CLM (φ, θ))) -
          CircleRealSobolev.ofRealContinuousMap
            ((⟨deriv V₁, hV₁'.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
              (contArg 1 1 snd2CLM fst2CLM (φ, θ)))) +
        in2CLM
          (CircleRealSobolev.ofRealContinuousMap
            ((⟨deriv V₁, hV₁'.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
              (contArg (-1) (-1) fst2CLM snd2CLM (φ, θ))) -
          CircleRealSobolev.ofRealContinuousMap
            ((⟨deriv V₂, hV₂'.continuous_deriv (by norm_num)⟩ : C(ℝ, ℝ)).comp
              (contArg 1 1 fst2CLM snd2CLM (φ, θ))))) := by
    change PhibAt le_rfl (by norm_num) V₁ V₂ m c φ θ = _
    rw [PhibAt_apply, in1CLM_add_in2CLM,
      postcomp_contArg_eq (deriv V₂) hdV₂ (-1) (-1) snd2CLM fst2CLM (φ, θ),
      postcomp_contArg_eq (deriv V₁) hdV₁ 1 1 snd2CLM fst2CLM (φ, θ),
      postcomp_contArg_eq (deriv V₁) hdV₁ (-1) (-1) fst2CLM snd2CLM (φ, θ),
      postcomp_contArg_eq (deriv V₂) hdV₂ 1 1 fst2CLM snd2CLM (φ, θ),
      CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap,
      CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap,
      CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap,
      CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap]
    congr 1; refine WithLp.ofLp_injective 2 ?_
    ext1 <;> simp [pairInclusion_apply, fst2CLM, snd2CLM, neg_sub]
  have hlin : HasDerivAt
      (fun θ : ℝ ↦ (c ^ 2 * θ ^ 2) • mulMassMatrix m
        (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ))
      ((2 * c ^ 2 * ω) • mulMassMatrix m
        (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) φ)) ω :=
    ((((hasDerivAt_pow 2 ω).const_mul (c ^ 2)).smul_const _).congr_deriv (by congr 1; ring))
  have hnl :=
    (in1CLM.hasFDerivAt.comp_hasDerivAt ω
      ((hasDerivAt_ofReal_postcomp hdV₂ (-1) (-1) snd2CLM fst2CLM φ ω).sub
        (hasDerivAt_ofReal_postcomp hdV₁ 1 1 snd2CLM fst2CLM φ ω))).add
    (in2CLM.hasFDerivAt.comp_hasDerivAt ω
      ((hasDerivAt_ofReal_postcomp hdV₁ (-1) (-1) fst2CLM snd2CLM φ ω).sub
        (hasDerivAt_ofReal_postcomp hdV₂ 1 1 fst2CLM snd2CLM φ ω)))
  refine ((hlin.add hnl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    exact hPhib θ)).congr_deriv ?_
  rw [PhibDerivSnd_eq_mulContinuous hV₁ hV₂ m c φ ω]
  simp [fst2CLM, snd2CLM]

private theorem contDiff_PhibDerivSnd {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fun p : SobolevPair 2 × ℝ ↦ PhibDerivSnd V₁ V₂ m c p.1 p.2) := by
  have hddV₁ : ContDiff ℝ 1 (deriv (deriv V₁)) :=
    ((hV₁.deriv' : ContDiff ℝ 3 _).deriv' : ContDiff ℝ 2 _).of_le (by norm_num)
  have hddV₂ : ContDiff ℝ 1 (deriv (deriv V₂)) :=
    ((hV₂.deriv' : ContDiff ℝ 3 _).deriv' : ContDiff ℝ 2 _).of_le (by norm_num)
  have hshiftD (s_sign : ℝ) (L : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
      ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
        CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2) (s_sign * p.2) (L p.1) := by
    have hcomp := (CircleRealSobolev.contDiff_shift (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
      (((contDiff_const (c := s_sign)).mul contDiff_snd).prodMk
        (((CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)).comp L).contDiff.comp
          contDiff_fst))
    exact contDiffOn_univ.mp ((contDiffOn_univ.mpr hcomp).congr fun p _ ↦ by
      ext n; simp [CircleRealSobolev.shiftDerivCLM_apply])
  have hterm (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (t_sign s_sign : ℝ)
      (L₁ L₂ L : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
      ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
        CircleRealSobolev.mulContinuous
          ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ p))
          (CircleRealSobolev.shiftDerivCLM (by norm_num : (0 : ℝ) + 1 ≤ 2)
            (s_sign * p.2) (L p.1)) :=
    CircleRealSobolev.mulContinuous.isBoundedBilinearMap.contDiff.comp
      ((contDiff_postcomp_contArg hg t_sign s_sign L₁ L₂).prodMk (hshiftD s_sign L))
  have hlin : ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
      (2 * c ^ 2 * p.2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2) p.1) :=
    ((contDiff_const (c := 2 * c ^ 2)).mul contDiff_snd).smul
      (((mulMassMatrix m).comp (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))).contDiff.comp
        contDiff_fst)
  have hall := hlin.add
    ((in1CLM.contDiff.comp ((hterm (deriv (deriv V₂)) hddV₂ (-1) (-1) snd2CLM fst2CLM snd2CLM).sub
      (hterm (deriv (deriv V₁)) hddV₁ 1 1 snd2CLM fst2CLM snd2CLM))).add
    (in2CLM.contDiff.comp ((hterm (deriv (deriv V₁)) hddV₁ (-1) (-1) fst2CLM snd2CLM fst2CLM).sub
      (hterm (deriv (deriv V₂)) hddV₂ 1 1 fst2CLM snd2CLM fst2CLM))))
  refine contDiffOn_univ.mp ((contDiffOn_univ.mpr hall).congr fun p _ ↦ ?_)
  rw [PhibDerivSnd_eq_mulContinuous hV₁ hV₂ m c p.1 p.2]
  simp [fst2CLM, snd2CLM, mul_assoc]

/-- Joint `C¹` regularity of the partial Fréchet derivative
`D_φ Phib : SobolevPair 2 × ℝ → (SobolevPair 2 →L[ℝ] SobolevPair 0)` for `V₁, V₂ ∈ C⁴`. -/
theorem contDiff_PhibFDerivFst {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fun p : SobolevPair 2 × ℝ ↦ PhibFDerivFst V₁ V₂ m c p.1 p.2) := by
  have hddV₁ : ContDiff ℝ 2 (deriv (deriv V₁)) := (hV₁.deriv' : ContDiff ℝ 3 _).deriv'
  have hddV₂ : ContDiff ℝ 2 (deriv (deriv V₂)) := (hV₂.deriv' : ContDiff ℝ 3 _).deriv'
  have hddV₁' : ContDiff ℝ 1 (deriv (deriv V₁)) := hddV₁.of_le (by norm_num)
  have hddV₂' : ContDiff ℝ 1 (deriv (deriv V₂)) := hddV₂.of_le (by norm_num)
  let Dop (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (ω : ℝ) :
      SobolevPair 2 →L[ℝ] CircleRealSobolev 0 :=
    t_sign •
      ((CircleRealSobolev.shiftInclusionCLM (by norm_num : (0 : ℝ) ≤ 2) (s_sign * ω)).comp L₁ -
        (CircleRealSobolev.shiftInclusionCLM (by norm_num : (0 : ℝ) ≤ 2) 0).comp L₂)
  have hDop (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
      ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦ Dop t_sign s_sign L₁ L₂ p.2 :=
    (contDiff_const (c := t_sign)).smul
      ((((CircleRealSobolev.contDiff_shiftInclusionCLM (by norm_num : (0 : ℝ) + 2 ≤ 2)).comp
        ((contDiff_const (c := s_sign)).mul contDiff_snd)).clm_comp
        (contDiff_const (c := L₁))).sub contDiff_const)
  have hterm (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (t_sign s_sign : ℝ)
      (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) :
      ContDiff ℝ 1 fun p : SobolevPair 2 × ℝ ↦
        (CircleRealSobolev.mulContinuous
          ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ p))).comp
          (Dop t_sign s_sign L₁ L₂ p.2) :=
    (CircleRealSobolev.mulContinuous.contDiff.comp
      (contDiff_postcomp_contArg hg t_sign s_sign L₁ L₂)).clm_comp (hDop t_sign s_sign L₁ L₂)
  have hDop_apply (t_sign s_sign : ℝ) (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2)
      (ω : ℝ) (η : SobolevPair 2) :
      Dop t_sign s_sign L₁ L₂ ω η =
        CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (t_sign • (CircleRealSobolev.shift (s_sign * ω) (L₁ η) - L₂ η)) := by
    simp [Dop, CircleRealSobolev.shiftInclusionCLM_apply, ← CircleRealSobolev.inclusion_shift]
  have hterm_apply (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (t_sign s_sign : ℝ)
      (L₁ L₂ : SobolevPair 2 →L[ℝ] CircleRealSobolev 2) (p : SobolevPair 2 × ℝ)
      (η : SobolevPair 2) :
      ((CircleRealSobolev.mulContinuous
          ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp (contArg t_sign s_sign L₁ L₂ p))).comp
          (Dop t_sign s_sign L₁ L₂ p.2)) η =
        CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (CircleRealSobolev.mul (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleRealSobolev.nemytskii (by norm_num : (1 / 2 : ℝ) < 2) g
              (t_sign • (CircleRealSobolev.shift (s_sign * p.2) (L₁ p.1) - L₂ p.1)))
            (t_sign • (CircleRealSobolev.shift (s_sign * p.2) (L₁ η) - L₂ η))) := by
    rw [ContinuousLinearMap.comp_apply, postcomp_contArg_eq g hg, hDop_apply,
      CircleRealSobolev.mulContinuous_toRealContinuousMap_inclusion]
  have hdiff :=
    (((contDiff_const (c := c ^ 2)).mul (contDiff_snd.pow 2)).smul
      (contDiff_const (c := (mulMassMatrix m).comp
        (pairSecondDeriv (by norm_num : (0 : ℝ) + 2 ≤ 2))))).add
    (((contDiff_const (c := in1CLM)).clm_comp
      ((hterm (deriv (deriv V₂)) hddV₂' (-1) (-1) snd2CLM fst2CLM).sub
        (hterm (deriv (deriv V₁)) hddV₁' 1 1 snd2CLM fst2CLM))).add
     ((contDiff_const (c := in2CLM)).clm_comp
      ((hterm (deriv (deriv V₁)) hddV₁' (-1) (-1) fst2CLM snd2CLM).sub
        (hterm (deriv (deriv V₂)) hddV₂' 1 1 fst2CLM snd2CLM))))
  refine contDiffOn_univ.mp ((contDiffOn_univ.mpr hdiff).congr fun p _ ↦ ?_)
  ext η
  rw [PhibFDerivFst_apply]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    hterm_apply (deriv (deriv V₂)) hddV₂ (-1) (-1) snd2CLM fst2CLM,
    hterm_apply (deriv (deriv V₁)) hddV₁ 1 1 snd2CLM fst2CLM,
    hterm_apply (deriv (deriv V₁)) hddV₁ (-1) (-1) fst2CLM snd2CLM,
    hterm_apply (deriv (deriv V₂)) hddV₂ 1 1 fst2CLM snd2CLM,
    in1CLM_add_in2CLM]
  have hfst (q : SobolevPair 2) : fst2CLM q = q.fst := rfl
  have hsnd (q : SobolevPair 2) : snd2CLM q = q.snd := rfl
  simp only [hfst, hsnd, neg_mul, one_mul, neg_one_smul, one_smul, neg_sub, map_sub]
  rw [sub_eq_add_neg]
  congr 1; refine WithLp.ofLp_injective 2 ?_; ext1
  · change -((DeltaMinus p.2 (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (pairMul (by norm_num : (1 / 2 : ℝ) < 2)
          (forceMap (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂) (DeltaPlus p.2 p.1))
          (DeltaPlus p.2 η)))).fst) = _
    simp only [DeltaMinus_fst, pairInclusion_apply, pairMul_fst, pairMul_snd,
      forceMap_fst, forceMap_snd, DeltaPlus_fst, DeltaPlus_snd, map_add, map_sub, map_neg,
      WithLp.toLp_fst, WithLp.toLp_snd]
    abel
  · change -((DeltaMinus p.2 (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (pairMul (by norm_num : (1 / 2 : ℝ) < 2)
          (forceMap (by norm_num : (1 / 2 : ℝ) < 2) (deriv V₁) (deriv V₂) (DeltaPlus p.2 p.1))
          (DeltaPlus p.2 η)))).snd) = _
    simp only [DeltaMinus_snd, pairInclusion_apply, pairMul_fst, pairMul_snd,
      forceMap_fst, forceMap_snd, DeltaPlus_fst, DeltaPlus_snd, map_add, map_sub, map_neg,
      WithLp.toLp_fst, WithLp.toLp_snd, ← CircleRealSobolev.inclusion_shift,
      CircleRealSobolev.shift_mul, CircleRealSobolev.shift_nemytskii,
      ← CircleRealSobolev.shift_add, add_neg_cancel, neg_add_cancel, CircleRealSobolev.shift_zero,
      show -CircleRealSobolev.shift (-p.2) p.1.fst + p.1.snd =
        p.1.snd - CircleRealSobolev.shift (-p.2) p.1.fst by abel]
    abel

/-- Joint Fréchet differentiability of `(φ, ω) ↦ Phib V₁ V₂ m c φ ω` on `SobolevPair 2 × ℝ`. -/
theorem hasFDerivAt_Phib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) (p : SobolevPair 2 × ℝ) :
    HasFDerivAt (fun q : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c q.1 q.2)
      ((PhibFDerivFst V₁ V₂ m c p.1 p.2).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (PhibDerivSnd V₁ V₂ m c p.1 p.2))) p := by
  let f : SobolevPair 2 → ℝ → SobolevPair 0 := fun φ ω ↦ Phib V₁ V₂ m c φ ω
  let f₁ : SobolevPair 2 → ℝ → SobolevPair 2 →L[ℝ] SobolevPair 0 := PhibFDerivFst V₁ V₂ m c
  let f₂ : SobolevPair 2 → ℝ → ℝ →L[ℝ] SobolevPair 0 :=
    fun φ ω ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (PhibDerivSnd V₁ V₂ m c φ ω)
  have cf₁ : Continuous ↿f₁ := (contDiff_PhibFDerivFst hV₁ hV₂ m c).continuous
  have cf₂ : Continuous ↿f₂ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (SobolevPair 0) 1).continuous.comp
      (contDiff_PhibDerivSnd hV₁ hV₂ m c).continuous
  exact (hasStrictFDerivAt_uncurry_coprod (f := f) (f₁ := f₁) (f₂ := f₂)
    (Eventually.of_forall fun q ↦ hasFDerivAt_Phib_fst hV₁ hV₂ m c q.1 q.2)
    (Eventually.of_forall fun q ↦ (hasDerivAt_Phib_snd hV₁ hV₂ m c q.1 q.2).hasFDerivAt)
    cf₁.continuousAt cf₂.continuousAt).hasFDerivAt

/-- Joint `C¹` regularity of the total Fréchet derivative
`fderiv ℝ (fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2)`. -/
theorem contDiff_fderiv_Phib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fderiv ℝ fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2) := by
  have hfeq : (fderiv ℝ fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2) =
      fun p ↦ (PhibFDerivFst V₁ V₂ m c p.1 p.2).comp
          (ContinuousLinearMap.fst ℝ (SobolevPair 2) ℝ) +
        ((1 : ℝ →L[ℝ] ℝ).smulRight (PhibDerivSnd V₁ V₂ m c p.1 p.2)).comp
          (ContinuousLinearMap.snd ℝ (SobolevPair 2) ℝ) := by
    funext p
    rw [(hasFDerivAt_Phib hV₁ hV₂ m c p).fderiv]
    exact ContinuousLinearMap.ext fun q ↦ by simp
  rw [hfeq]
  exact ((contDiff_PhibFDerivFst hV₁ hV₂ m c).clm_comp contDiff_const).add
    (((ContinuousLinearMap.smulRightL ℝ ℝ (SobolevPair 0) 1).contDiff.comp
      (contDiff_PhibDerivSnd hV₁ hV₂ m c)).clm_comp contDiff_const)

/-- Joint `C¹` regularity `Phib ∈ C¹(SobolevPair 2 × ℝ, SobolevPair 0)` for `V₁, V₂ ∈ C⁴`. -/
theorem contDiff_Phib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    (m c : ℝ) :
    ContDiff ℝ 1 (fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2) :=
  contDiff_one_iff_fderiv.2
    ⟨fun p ↦ (hasFDerivAt_Phib hV₁ hV₂ m c p).differentiableAt,
     (contDiff_fderiv_Phib hV₁ hV₂ m c).continuous⟩

/-- Smooth-potential specialization of `contDiff_Phib` for `V₁, V₂ ∈ C^∞`. -/
theorem contDiff_Phib_of_contDiff_top {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2) :=
  contDiff_Phib (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c

/-- Smooth-potential specialization of `contDiff_PhibFDerivFst` for `V₁, V₂ ∈ C^∞`. -/
theorem contDiff_PhibFDerivFst_of_contDiff_top {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fun p : SobolevPair 2 × ℝ ↦ PhibFDerivFst V₁ V₂ m c p.1 p.2) :=
  contDiff_PhibFDerivFst (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c

/-- Smooth-potential specialization of `contDiff_fderiv_Phib` for `V₁, V₂ ∈ C^∞`. -/
theorem contDiff_fderiv_Phib_of_contDiff_top {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (m c : ℝ) :
    ContDiff ℝ 1 (fderiv ℝ fun p : SobolevPair 2 × ℝ ↦ Phib V₁ V₂ m c p.1 p.2) :=
  contDiff_fderiv_Phib (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) m c

end JointRegularity

/-! ### Direct first integral and gradient-free derivative orthogonality -/

section DirectFirstIntegral

/-- Integral correction term `I(φ, ω)(x)` in the spatial first integral `J_c(φ, ω)(x)`. -/
def firstIntegralI (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) (ω x : ℝ) : ℝ :=
  let p := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ
  let p' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
    (pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ)
  (∫ t in x..(x - ω), deriv V₁ ((p (t + ω)).2 - (p t).1) * (p' t).1) +
    (∫ t in x..(x - ω), deriv V₂ ((p (t + ω)).1 - (p t).2) * (p' t).2)

theorem firstIntegralI_def (V₁ V₂ : ℝ → ℝ) (φ : SobolevPair 2) (ω x : ℝ) :
    firstIntegralI V₁ V₂ φ ω x =
      let p := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ
      let p' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
        (pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ)
      (∫ t in x..(x - ω), deriv V₁ ((p (t + ω)).2 - (p t).1) * (p' t).1) +
        (∫ t in x..(x - ω), deriv V₂ ((p (t + ω)).1 - (p t).2) * (p' t).2) := by rfl

/-- Spatial first integral `J_c(φ, ω)(x)` satisfying `∂_x J_c(φ, ω) = Phib_c(φ, ω) · φ'`. -/
def firstIntegralJ (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω x : ℝ) : ℝ :=
  let p := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ
  let p' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
    (pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ)
  c ^ 2 * ω ^ 2 * (p' x).1 ^ 2 / 2 + m * c ^ 2 * ω ^ 2 * (p' x).2 ^ 2 / 2 +
    V₁ ((p x).2 - (p (x - ω)).1) + V₂ ((p x).1 - (p (x - ω)).2) +
    firstIntegralI V₁ V₂ φ ω x

theorem firstIntegralJ_def (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω x : ℝ) :
    firstIntegralJ V₁ V₂ m c φ ω x =
      let p := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ
      let p' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
        (pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ)
      c ^ 2 * ω ^ 2 * (p' x).1 ^ 2 / 2 + m * c ^ 2 * ω ^ 2 * (p' x).2 ^ 2 / 2 +
        V₁ ((p x).2 - (p (x - ω)).1) + V₂ ((p x).1 - (p (x - ω)).2) +
        firstIntegralI V₁ V₂ φ ω x := by rfl

/-- `2π`-periodicity of `firstIntegralJ V₁ V₂ m c φ ω`. -/
theorem firstIntegralJ_periodic (V₁ V₂ : ℝ → ℝ) (m c : ℝ) (φ : SobolevPair 2) (ω x : ℝ) :
    firstIntegralJ V₁ V₂ m c φ ω (x + 2 * π) = firstIntegralJ V₁ V₂ m c φ ω x := by
  have hI : firstIntegralI V₁ V₂ φ ω (x + 2 * π) = firstIntegralI V₁ V₂ φ ω x := by
    simp only [firstIntegralI_def, show x + 2 * π - ω = (x - ω) + 2 * π by ring]
    rw [← intervalIntegral.integral_comp_add_right _ (2 * π),
      ← intervalIntegral.integral_comp_add_right _ (2 * π)]
    congr 1 <;> refine intervalIntegral.integral_congr fun t _ ↦ ?_ <;>
      rw [show t + 2 * π + ω = (t + ω) + 2 * π by ring, evalSobolevPair_periodic,
        evalSobolevPair_periodic, evalSobolevPair_periodic]
  simp only [firstIntegralJ_def, hI, show x + 2 * π - ω = (x - ω) + 2 * π by ring,
    evalSobolevPair_periodic]

/-- Pointwise spatial derivative of `firstIntegralJ` for `φ : SobolevPair 3` and `V₁, V₂ ∈ C¹`. -/
theorem hasDerivAt_firstIntegralJ {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 1 V₁)
    (hV₂ : ContDiff ℝ 1 V₂) (m c : ℝ) (φ : SobolevPair 3) (ω x : ℝ) :
    HasDerivAt (firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω)
      ((c ^ 2 * ω ^ 2 *
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
              (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ) x).1 +
          deriv V₂ ((evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ x).1 -
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ (x - ω)).2) -
          deriv V₁ ((evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ (x + ω)).2 -
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ x).1)) *
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) x).1 +
       (m * c ^ 2 * ω ^ 2 *
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
              (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ) x).2 +
          deriv V₁ ((evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ x).2 -
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ (x - ω)).1) -
          deriv V₂ ((evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ (x + ω)).1 -
            (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ x).2)) *
        (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
          (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) x).2) x := by
  let φ₂ : SobolevPair 2 := pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  let p := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 3) φ
  let p' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2)
    (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)
  let p'' := evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
    (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ)
  have hp1 (y : ℝ) : HasDerivAt (fun z ↦ (p z).1) (p' y).1 y := by
    simpa only [p, p', evalSobolevPair_apply, pairDeriv_apply, WithLp.toLp_fst] using
      CircleRealSobolev.hasDerivAt_toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.fst y
  have hp2 (y : ℝ) : HasDerivAt (fun z ↦ (p z).2) (p' y).2 y := by
    simpa only [p, p', evalSobolevPair_apply, pairDeriv_apply, WithLp.toLp_snd] using
      CircleRealSobolev.hasDerivAt_toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.snd y
  have hp'1 (y : ℝ) : HasDerivAt (fun z ↦ (p' z).1) (p'' y).1 y := by
    have h := CircleRealSobolev.hasDerivAt_toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.fst) y
    have heq : CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.fst) =
        (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ).fst :=
      CircleRealSobolev.ext_coeff fun n ↦ by simp
    simpa only [p', p'', evalSobolevPair_apply, pairDeriv_apply, WithLp.toLp_fst, heq] using h
  have hp'2 (y : ℝ) : HasDerivAt (fun z ↦ (p' z).2) (p'' y).2 y := by
    have h := CircleRealSobolev.hasDerivAt_toRealContinuousMap (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.snd) y
    have heq : CircleRealSobolev.derivative (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleRealSobolev.derivative (by norm_num : (2 : ℝ) + 1 ≤ 3) φ.snd) =
        (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ).snd :=
      CircleRealSobolev.ext_coeff fun n ↦ by simp
    simpa only [p', p'', evalSobolevPair_apply, pairDeriv_apply, WithLp.toLp_snd, heq] using h
  have hshift_sub (y : ℝ) : HasDerivAt (fun z : ℝ ↦ z - ω) 1 y := by
    simpa using (hasDerivAt_id y).sub_const ω
  have hk1 : HasDerivAt (fun z ↦ c ^ 2 * ω ^ 2 * (p' z).1 ^ 2 / 2)
      (c ^ 2 * ω ^ 2 * (p'' x).1 * (p' x).1) x :=
    ((((hp'1 x).pow 2).const_mul (c ^ 2 * ω ^ 2)).div_const 2).congr_deriv (by ring)
  have hk2 : HasDerivAt (fun z ↦ m * c ^ 2 * ω ^ 2 * (p' z).2 ^ 2 / 2)
      (m * c ^ 2 * ω ^ 2 * (p'' x).2 * (p' x).2) x :=
    ((((hp'2 x).pow 2).const_mul (m * c ^ 2 * ω ^ 2)).div_const 2).congr_deriv (by ring)
  have hv1 : HasDerivAt (fun z ↦ V₁ ((p z).2 - (p (z - ω)).1))
      (deriv V₁ ((p x).2 - (p (x - ω)).1) * ((p' x).2 - (p' (x - ω)).1)) x := by
    simpa [Function.comp_def] using ((hV₁.differentiable one_ne_zero _).hasDerivAt).comp x
      ((hp2 x).sub ((hp1 (x - ω)).comp x (hshift_sub x)))
  have hv2 : HasDerivAt (fun z ↦ V₂ ((p z).1 - (p (z - ω)).2))
      (deriv V₂ ((p x).1 - (p (x - ω)).2) * ((p' x).1 - (p' (x - ω)).2)) x := by
    simpa [Function.comp_def] using ((hV₂.differentiable one_ne_zero _).hasDerivAt).comp x
      ((hp1 x).sub ((hp2 (x - ω)).comp x (hshift_sub x)))
  have hint_deriv {F : ℝ → ℝ} (hF : Continuous F) :
      HasDerivAt (fun z ↦ ∫ t in z..(z - ω), F t) (F (x - ω) - F x) x := by
    rw [show (fun z ↦ ∫ t in z..(z - ω), F t) =
        fun z ↦ (∫ t in (0 : ℝ)..(z - ω), F t) - (∫ t in (0 : ℝ)..z, F t) from funext fun z ↦
      (intervalIntegral.integral_interval_sub_left
        (hF.intervalIntegrable 0 (z - ω)) (hF.intervalIntegrable 0 z)).symm]
    have ha := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 (x - ω))
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt).comp x (hshift_sub x)
    have hb := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 x)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    refine (ha.sub hb).congr_deriv ?_
    ring
  have hc_p : Continuous p := (contDiff_evalSobolevPair 0 (by norm_num) φ).continuous
  have hc_p' : Continuous p' :=
    (contDiff_evalSobolevPair 0 (by norm_num)
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)).continuous
  have hi1 := hint_deriv (F := fun t ↦ deriv V₁ ((p (t + ω)).2 - (p t).1) * (p' t).1)
    (((hV₁.continuous_deriv le_rfl).comp ((continuous_snd.comp (hc_p.comp
      (continuous_id.add continuous_const))).sub (continuous_fst.comp hc_p))).mul
      (continuous_fst.comp hc_p'))
  have hi2 := hint_deriv (F := fun t ↦ deriv V₂ ((p (t + ω)).1 - (p t).2) * (p' t).2)
    (((hV₂.continuous_deriv le_rfl).comp ((continuous_fst.comp (hc_p.comp
      (continuous_id.add continuous_const))).sub (continuous_snd.comp hc_p))).mul
      (continuous_snd.comp hc_p'))
  have hderiv_inc : pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂ =
      pairInclusion (by norm_num : (1 : ℝ) ≤ 2) (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) :=
    ext_coeffPair fun n ↦ by simp [φ₂]
  have hp'_inc (t : ℝ) : evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 1)
      (pairDeriv (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂) t = p' t := by
    rw [hderiv_inc, evalSobolevPair_pairInclusion]
  rw [show firstIntegralJ V₁ V₂ m c φ₂ ω = fun z ↦
      c ^ 2 * ω ^ 2 * (p' z).1 ^ 2 / 2 + m * c ^ 2 * ω ^ 2 * (p' z).2 ^ 2 / 2 +
        V₁ ((p z).2 - (p (z - ω)).1) + V₂ ((p z).1 - (p (z - ω)).2) +
        ((∫ t in z..(z - ω), deriv V₁ ((p (t + ω)).2 - (p t).1) * (p' t).1) +
         (∫ t in z..(z - ω), deriv V₂ ((p (t + ω)).1 - (p t).2) * (p' t).2)) from
    funext fun z ↦ by
      simp only [firstIntegralJ_def, firstIntegralI_def, hp'_inc, p, φ₂,
        evalSobolevPair_pairInclusion]]
  refine ((((hk1.add hk2).add hv1).add hv2).add (hi1.add hi2)).congr_deriv ?_
  rw [sub_add_cancel x ω]; ring

/-- Integral representation of `⟨Phib_c(φ, ω), φ'⟩` via `deriv (firstIntegralJ ...)` for
`φ : SobolevPair 3` and `V₁, V₂ ∈ C³`. -/
theorem inner_Phib_pairDeriv_eq_integral_deriv_firstIntegralJ {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    (m c : ℝ) (φ : SobolevPair 3) (ω : ℝ) :
    inner ℝ (Phib V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω)
        (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)
          (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ)) =
      (1 / (2 * π)) *
        ∫ x in (-π)..π,
          deriv (firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ω) x := by
  let φ₂ : SobolevPair 2 := pairInclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hs2 : (1 / 2 : ℝ) < 2 := by norm_num
  have hs3 : (1 / 2 : ℝ) < 3 := by norm_num
  have hdV₁ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₁) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₁ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₁).deriv'
  have hdV₂ : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₂) := by
    simpa [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num] using
      (hV₂ : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) V₂).deriv'
  let w₁ : SobolevPair 1 :=
    (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) φ) +
      pairInclusion (by norm_num : (1 : ℝ) ≤ 2) (WithLp.toLp 2
        (CircleRealSobolev.nemytskii hs2 (deriv V₂)
            (φ₂.fst - CircleRealSobolev.shift (-ω) φ₂.snd) -
          CircleRealSobolev.nemytskii hs2 (deriv V₁) (CircleRealSobolev.shift ω φ₂.snd - φ₂.fst),
         CircleRealSobolev.nemytskii hs2 (deriv V₁)
            (φ₂.snd - CircleRealSobolev.shift (-ω) φ₂.fst) -
          CircleRealSobolev.nemytskii hs2 (deriv V₂) (CircleRealSobolev.shift ω φ₂.fst - φ₂.snd)))
  have hw₁_inc : pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ = Phib V₁ V₂ m c φ₂ ω := by
    change pairInclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ =
      PhibAt (r := 0) (s := 2) le_rfl (by norm_num) V₁ V₂ m c φ₂ ω
    rw [PhibAt_apply]
    dsimp only [w₁]
    rw [map_add, map_smul, pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2)]
    congr 1
    congr 1
    exact ext_coeffPair fun n ↦ by simp [φ₂]
  have hd_inc : pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) =
      pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ₂ := ext_coeffPair fun n ↦ by simp [φ₂]
  rw [← hw₁_inc, ← hd_inc]
  change inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w₁.fst)
      (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ).fst) +
    inner ℝ (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w₁.snd)
      (CircleRealSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ).snd) = _
  rw [CircleRealSobolev.inner_zero_eq_integral_toRealContinuousMap hs1 hs2,
    CircleRealSobolev.inner_zero_eq_integral_toRealContinuousMap hs1 hs2,
    ← mul_add, ← intervalIntegral.integral_add]
  · congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [(hasDerivAt_firstIntegralJ (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num))
      m c φ ω x).deriv]
    have hinc1 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.fst (y : AddCircle (2 * π)) =
        CircleRealSobolev.toRealContinuousMap hs3 φ.fst (y : AddCircle (2 * π)) := by
      simp [φ₂, pairInclusion_apply]
    have hinc2 (y : ℝ) : CircleRealSobolev.toRealContinuousMap hs2 φ₂.snd (y : AddCircle (2 * π)) =
        CircleRealSobolev.toRealContinuousMap hs3 φ.snd (y : AddCircle (2 * π)) := by
      simp [φ₂, pairInclusion_apply]
    have haddx : ((x : ℝ) : AddCircle (2 * π)) + (ω : AddCircle (2 * π)) =
        ((x + ω : ℝ) : AddCircle (2 * π)) := (AddCircle.coe_add _ _ _).symm
    have hsubx : ((x : ℝ) : AddCircle (2 * π)) + ((-ω : ℝ) : AddCircle (2 * π)) =
        ((x - ω : ℝ) : AddCircle (2 * π)) := by rw [← AddCircle.coe_add, sub_eq_add_neg]
    simp only [w₁, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
      mulMassMatrix_fst, mulMassMatrix_snd, pairInclusion_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul,
      CircleRealSobolev.toRealContinuousMap_inclusion hs1 (by norm_num : (1 : ℝ) ≤ 2),
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₁,
      CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdV₂,
      CircleRealSobolev.toRealContinuousMap_shift, haddx, hsubx, hinc1, hinc2]
    simp [evalSobolevPair_apply, pairDeriv_apply]; ring
  · exact ((CircleRealSobolev.toRealContinuousMap hs1 w₁.fst).continuous.comp
      continuous_quotient_mk').mul ((CircleRealSobolev.toRealContinuousMap hs2
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ).fst).continuous.comp
      continuous_quotient_mk') |>.intervalIntegrable _ _
  · exact ((CircleRealSobolev.toRealContinuousMap hs1 w₁.snd).continuous.comp
      continuous_quotient_mk').mul ((CircleRealSobolev.toRealContinuousMap hs2
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) φ).snd).continuous.comp
      continuous_quotient_mk') |>.intervalIntegrable _ _

/-- Gradient-free proof of derivative orthogonality `⟨Phib V₁ V₂ m c φ ω, φ'⟩ = 0` for all
`φ : SobolevPair 2` and `V₁, V₂ ∈ C³`, via `firstIntegralJ` and Fourier truncation density. -/
theorem inner_Phib_pairDeriv_eq_zero_via_firstIntegral {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    (m c : ℝ) (φ : SobolevPair 2) (ω : ℝ) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ) = 0 := by
  refine inner_Phib_pairDeriv_eq_zero_of_dense hV₁ hV₂ m c ω φ fun ψ ↦ ?_
  rw [inner_Phib_pairDeriv_eq_integral_deriv_firstIntegralJ hV₁ hV₂ m c ψ ω]
  have hd (x : ℝ) := hasDerivAt_firstIntegralJ (hV₁.of_le (by norm_num))
    (hV₂.of_le (by norm_num)) m c ψ ω x
  have hcont : Continuous
      (deriv (firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω)) := by
    rw [show deriv (firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω) =
        _ from funext fun x ↦ (hd x).deriv]
    have hc0 := (contDiff_evalSobolevPair 0 (by norm_num) ψ).continuous
    have hc1 := (contDiff_evalSobolevPair 0 (by norm_num)
      (pairDeriv (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ)).continuous
    have hc2 := (contDiff_evalSobolevPair 0 (by norm_num)
      (pairSecondDeriv (by norm_num : (1 : ℝ) + 2 ≤ 3) ψ)).continuous
    have hdv1 := hV₁.continuous_deriv (by norm_num)
    have hdv2 := hV₂.continuous_deriv (by norm_num)
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hd x).congr_deriv (hd x).deriv.symm) (hcont.intervalIntegrable (-π) π)
  have hper : firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω π =
      firstIntegralJ V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ 3) ψ) ω (-π) := by
    conv_lhs => rw [show (π : ℝ) = (-π) + 2 * π by ring, firstIntegralJ_periodic]
  rw [hint, hper, sub_self, mul_zero]

/-- Gradient-based proof that `⟨L_c[ω] φ, φ'⟩ = 0` for all `φ : SobolevPair 2` and `ω : ℝ`,
obtained by applying `inner_Phib_pairDeriv_eq_zero` to quadratic potentials `r² / 2` and
`κ r² / 2`. -/
theorem inner_linL_pairDeriv_eq_zero_via_gradient (κ m c ω : ℝ) (φ : SobolevPair 2) :
    inner ℝ (linL 0 2 (by norm_num) κ m c ω φ)
      (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ) = 0 := by
  let V₁ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
  let V₂ : ℝ → ℝ := fun r ↦ κ * r ^ 2 / 2
  have hV₁ : ContDiff ℝ 3 V₁ := by change ContDiff ℝ 3 (fun r : ℝ ↦ r ^ 2 / 2); fun_prop
  have hV₂ : ContDiff ℝ 3 V₂ := by change ContDiff ℝ 3 (fun r : ℝ ↦ κ * r ^ 2 / 2); fun_prop
  have hd1 : deriv V₁ = id := funext fun r ↦ by
    have h : HasDerivAt V₁ r r := (((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring))
    exact h.deriv
  have hd2 : deriv V₂ = fun r ↦ κ * r := funext fun r ↦
    ((((hasDerivAt_pow 2 r).const_mul κ).div_const 2).congr_deriv (by ring)).deriv
  have hs : (1 / 2 : ℝ) < 2 := by norm_num
  have hfm : forceMap hs V₁ V₂ (DeltaPlus ω φ) =
      WithLp.toLp 2 ((DeltaPlus ω φ).fst, κ • (DeltaPlus ω φ).snd) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (forceMap hs V₁ V₂ (DeltaPlus ω φ)).fst = (DeltaPlus ω φ).fst
      rw [forceMap_fst, hd1, CircleRealSobolev.nemytskii_id]
    · change (forceMap hs V₁ V₂ (DeltaPlus ω φ)).snd = κ • (DeltaPlus ω φ).snd
      rw [forceMap_snd]
      refine CircleRealSobolev.toRealContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_)
      have hdv : ContDiff ℝ ⌈(2 : ℝ)⌉₊ (deriv V₂) := by
        rw [hd2]; exact contDiff_const.mul contDiff_id
      rw [CircleRealSobolev.toRealContinuousMap_nemytskii le_rfl hdv]; simp [hd2]
  have heq : Phib V₁ V₂ m c φ ω = linL 0 2 (by norm_num) κ m c ω φ := by
    rw [Phib_eq_sub_DeltaMinus, hfm]
    apply ext_coeffPair; intro n; ext i; fin_cases i
    · simp only [coeffPair_sub, coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv,
        coeffPair_linL, coeffPair_zero_coord, coeffPair_one_coord, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        Fin.isValue, dimerMassMatrix_zero_zero, dimerMassMatrix_zero_one, symbolL_zero_zero,
        symbolL_zero_one, Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
        Complex.real_smul, smul_eq_mul, DeltaMinus_fst, DeltaPlus_fst, DeltaPlus_snd,
        pairInclusion_apply, CircleRealSobolev.coeff_inclusion, CircleRealSobolev.coeff_add,
        CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_sub,
        CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shift, Complex.ofReal_neg,
        WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show Complex.exp (I * n * ω) = Complex.exp (I * (ω : ℂ) * n) by congr 1; ring,
        show Complex.exp (I * n * -ω) = Complex.exp (-I * (ω : ℂ) * n) by congr 1; ring,
        show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
        show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
      ring
    · simp only [coeffPair_sub, coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv,
        coeffPair_linL, coeffPair_zero_coord, coeffPair_one_coord, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        Fin.isValue, dimerMassMatrix_one_zero, dimerMassMatrix_one_one, symbolL_one_zero,
        symbolL_one_one, Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
        Complex.real_smul, smul_eq_mul, DeltaMinus_snd, DeltaPlus_fst, DeltaPlus_snd,
        pairInclusion_apply, CircleRealSobolev.coeff_inclusion, CircleRealSobolev.coeff_add,
        CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_sub,
        CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shift, Complex.ofReal_neg,
        WithLp.toLp_fst, WithLp.toLp_snd]
      have hexp : Complex.exp (-I * (ω : ℂ) * n) * Complex.exp (I * (ω : ℂ) * n) = 1 := by
        rw [← Complex.exp_add, show -I * (ω : ℂ) * n + I * (ω : ℂ) * n = 0 by ring,
          Complex.exp_zero]
      rw [show Complex.exp (I * n * ω) = Complex.exp (I * (ω : ℂ) * n) by congr 1; ring,
        show Complex.exp (I * n * -ω) = Complex.exp (-I * (ω : ℂ) * n) by congr 1; ring,
        show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
        show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
      linear_combination (φ.snd.coeff n) * hexp + (κ : ℂ) * (φ.snd.coeff n) * hexp
  rw [← heq]
  exact inner_Phib_pairDeriv_eq_zero hV₁ hV₂ m c φ ω

end DirectFirstIntegral

end Papers.arxiv_2412_17733
