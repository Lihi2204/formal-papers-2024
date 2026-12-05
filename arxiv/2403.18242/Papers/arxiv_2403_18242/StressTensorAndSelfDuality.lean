module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.ClassicalLorentz
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basis

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Stress Tensor, Functional Dependence, and Self-Duality for `arXiv:2403.18242`

Formalization of Sections 2.2 and 2.3 of `arXiv:2403.18242v3`:
1. Vielbein coupling and `chiralStressTensor` via both direct and inverse vielbein variations at
   `flatVielbeinLor`, independent of kinetic and topological terms.
2. Stress-tensor trace homogeneity (degree 1), `IsLorentzInvariantObsPDE` preservation for
   `chiralStressTrace` and `chiralStressTraceSq`, Jacobian vanishing, and IFT local dependence.
3. General `rootTTFlowV` solution to `IsLorentzInvariantPDE` and `+opRootTT` flow, plus free
   chiral / anti-chiral fixed points.
4. Auxiliary-field self-duality (`auxSelfDualLagrangian`), generalized Legendre transform, and the
   2D Poincaré lemma recovering the dual action.

Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_18242

open Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace Interval

/-! ### 1. Vielbein Coupling & Stress Tensor Derivation -/

/-- Target-space quadratic form $\sum_{i,j} G_{ij} u^i u^j$. -/
noncomputable def targetMetricNormSq {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ)
    (u : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, G i j * u i * u j

theorem targetMetricNormSq_def {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ)
    (u : EuclideanSpace ℝ (Fin K)) :
    targetMetricNormSq G u = ∑ i : Fin K, ∑ j : Fin K, G i j * u i * u j := by
  unfold targetMetricNormSq; rfl

theorem targetMetricNormSq_one {K : ℕ} (u : EuclideanSpace ℝ (Fin K)) :
    targetMetricNormSq (1 : Matrix (Fin K) (Fin K) ℝ) u = ‖u‖ ^ 2 := by
  rw [targetMetricNormSq_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply, sq]

/-- Vielbein-coupled invariant $S$. -/
noncomputable def vielbeinCoupledS (E : Matrix (Fin 2) (Fin 2) ℝ) (guu gvv : ℝ) : ℝ :=
  -(guu + gvv) / (4 * E 1 1 * E 0 1)

theorem vielbeinCoupledS_def (E : Matrix (Fin 2) (Fin 2) ℝ) (guu gvv : ℝ) :
    vielbeinCoupledS E guu gvv = -(guu + gvv) / (4 * E 1 1 * E 0 1) := by
  unfold vielbeinCoupledS; rfl

/-- Vielbein-coupled invariant $P$. -/
noncomputable def vielbeinCoupledP (E : Matrix (Fin 2) (Fin 2) ℝ) (guu gvv : ℝ) : ℝ :=
  -(guu - gvv) / (4 * E 1 1 * E 0 1)

theorem vielbeinCoupledP_def (E : Matrix (Fin 2) (Fin 2) ℝ) (guu gvv : ℝ) :
    vielbeinCoupledP E guu gvv = -(guu - gvv) / (4 * E 1 1 * E 0 1) := by
  unfold vielbeinCoupledP; rfl

/-- Vielbein-coupled chiral boson Lagrangian density. -/
noncomputable def chiralVielbeinLagrangian (V : ℝ → ℝ → ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ)
    (kin guu gvv ltop : ℝ) : ℝ :=
  kin - (E 1 1 * E 0 0 + E 1 0 * E 0 1) * vielbeinCoupledP E guu gvv -
    E.det * V (vielbeinCoupledS E guu gvv) (vielbeinCoupledP E guu gvv) + ltop

theorem chiralVielbeinLagrangian_def (V : ℝ → ℝ → ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ)
    (kin guu gvv ltop : ℝ) :
    chiralVielbeinLagrangian V E kin guu gvv ltop =
      kin - (E 1 1 * E 0 0 + E 1 0 * E 0 1) * vielbeinCoupledP E guu gvv -
        E.det * V (vielbeinCoupledS E guu gvv) (vielbeinCoupledP E guu gvv) + ltop := by
  unfold chiralVielbeinLagrangian; rfl

private lemma flat_00 : flatVielbeinLor 0 0 = (Real.sqrt 2)⁻¹ := by simp [flatVielbeinLor_apply]
private lemma flat_01 : flatVielbeinLor 0 1 = -(Real.sqrt 2)⁻¹ := by simp [flatVielbeinLor_apply]
private lemma flat_10 : flatVielbeinLor 1 0 = (Real.sqrt 2)⁻¹ := by simp [flatVielbeinLor_apply]
private lemma flat_11 : flatVielbeinLor 1 1 = (Real.sqrt 2)⁻¹ := by simp [flatVielbeinLor_apply]

private lemma sqrt2_inv_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt2_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [sq, sqrt2_inv_mul]

private lemma sqrt2_inv_cube : (Real.sqrt 2)⁻¹ ^ 3 = (Real.sqrt 2)⁻¹ / 2 := by
  rw [pow_succ, sqrt2_inv_sq]; ring

private lemma flatVielbeinLor_off_prod :
    flatVielbeinLor 1 1 * flatVielbeinLor 0 1 = -(1 / 2 : ℝ) := by
  rw [flat_11, flat_01]; linarith [sqrt2_inv_mul]

private lemma flatVielbeinLor_cross_eq_zero :
    flatVielbeinLor 1 1 * flatVielbeinLor 0 0 +
      flatVielbeinLor 1 0 * flatVielbeinLor 0 1 = 0 := by
  rw [flat_00, flat_01, flat_10, flat_11]; ring

theorem vielbeinCoupledS_flat (guu gvv : ℝ) :
    vielbeinCoupledS flatVielbeinLor guu gvv = (guu + gvv) / 2 := by
  rw [vielbeinCoupledS_def, mul_assoc, flatVielbeinLor_off_prod]; ring

theorem vielbeinCoupledP_flat (guu gvv : ℝ) :
    vielbeinCoupledP flatVielbeinLor guu gvv = (guu - gvv) / 2 := by
  rw [vielbeinCoupledP_def, mul_assoc, flatVielbeinLor_off_prod]; ring

theorem chiralVielbeinLagrangian_flat (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ) :
    chiralVielbeinLagrangian V flatVielbeinLor kin guu gvv ltop =
      kin - V ((guu + gvv) / 2) ((guu - gvv) / 2) + ltop := by
  rw [chiralVielbeinLagrangian_def, flatVielbeinLor_cross_eq_zero, flatVielbeinLor_det,
    vielbeinCoupledS_flat, vielbeinCoupledP_flat]; ring

theorem chiralVielbeinLagrangian_flat_target {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (udot u : EuclideanSpace ℝ (Fin N)) (vdot v : EuclideanSpace ℝ (Fin NBar)) :
    chiralVielbeinLagrangian V flatVielbeinLor ((⟪udot, u⟫ - ⟪vdot, v⟫) / 2)
        (targetMetricNormSq 1 u) (targetMetricNormSq 1 v) 0 =
      (⟪udot, u⟫ - ⟪vdot, v⟫) / 2 - V (chiralInvS u v) (chiralInvP u v) := by
  rw [chiralVielbeinLagrangian_flat, targetMetricNormSq_one, targetMetricNormSq_one,
    ← chiralInvS_def, ← chiralInvP_def, add_zero]

/-- Matrix of coordinatewise Fréchet partial derivatives
$(\partial f / \partial E)_{i, j} = Df(E)(e_{ij})$. -/
noncomputable def vielbeinDerivMatrix (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f E (Matrix.single i j 1)

theorem vielbeinDerivMatrix_def (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) :
    vielbeinDerivMatrix f E = Matrix.of fun i j ↦ fderiv ℝ f E (Matrix.single i j 1) := by
  unfold vielbeinDerivMatrix; rfl

/-- Mixed stress tensor $T_\beta{}^a$ in flat Lorentzian tangent frame. -/
noncomputable def flatMixedStressTensor (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun β a ↦ (Real.sqrt 2)⁻¹ *
    match β, a with
    | 0, 0 => -V s p + p
    | 0, 1 => -V s p - p
    | 1, 0 => V s p + p - 2 * (s * partialS V s p + p * partialP V s p)
    | 1, 1 => -V s p + p + 2 * (s * partialS V s p + p * partialP V s p)

theorem flatMixedStressTensor_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    flatMixedStressTensor V s p = Matrix.of fun β a ↦ (Real.sqrt 2)⁻¹ *
      match β, a with
      | 0, 0 => -V s p + p
      | 0, 1 => -V s p - p
      | 1, 0 => V s p + p - 2 * (s * partialS V s p + p * partialP V s p)
      | 1, 1 => -V s p + p + 2 * (s * partialS V s p + p * partialP V s p) := by
  unfold flatMixedStressTensor; rfl

private lemma partialS_partialP_fderiv' {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (s, p)) (ds dp : ℝ) :
    fderiv ℝ (Function.uncurry V) (s, p) (ds, dp) =
      partialS V s p * ds + partialP V s p * dp := by
  have ha := (hV.hasFDerivAt.comp s
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const p s))).hasDerivAt
  have hb := (hV.hasFDerivAt.comp p
    ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))).hasDerivAt
  have h1 : fderiv ℝ (Function.uncurry V) (s, p) (1, 0) = partialS V s p := by
    rw [partialS_def]; simpa [Function.comp_def] using ha.deriv.symm
  have h2 : fderiv ℝ (Function.uncurry V) (s, p) (0, 1) = partialP V s p := by
    rw [partialP_def]; simpa [Function.comp_def] using hb.deriv.symm
  have hdec : (ds, dp) = ds • (1, 0) + dp • (0, 1) := by ext <;> simp
  rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring

private noncomputable def matToProd :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ((M 0 0, M 0 1), (M 1 0, M 1 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      simp only [LinearMap.coe_mk, Prod.norm_def, Real.norm_eq_abs, one_mul]
      exact max_le (max_le (Matrix.norm_apply_le_norm M) (Matrix.norm_apply_le_norm M))
        (max_le (Matrix.norm_apply_le_norm M) (Matrix.norm_apply_le_norm M)))

private lemma matToProd_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matToProd M = ((M 0 0, M 0 1), (M 1 0, M 1 1)) := rfl

private lemma hasFDerivAt_comp_matToProd {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ} {E₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : HasFDerivAt g L (matToProd E₀)) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ (fun E ↦ g (matToProd E)) E₀ H = L (matToProd H) :=
  DFunLike.congr_fun (hg.comp E₀ matToProd.hasFDerivAt).fderiv H

private noncomputable def c00 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private noncomputable def c01 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private noncomputable def c10 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private noncomputable def c11 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private lemma c00_apply (h : (ℝ × ℝ) × (ℝ × ℝ)) : c00 h = h.1.1 := rfl
private lemma c01_apply (h : (ℝ × ℝ) × (ℝ × ℝ)) : c01 h = h.1.2 := rfl
private lemma c10_apply (h : (ℝ × ℝ) × (ℝ × ℝ)) : c10 h = h.2.1 := rfl
private lemma c11_apply (h : (ℝ × ℝ) × (ℝ × ℝ)) : c11 h = h.2.2 := rfl

private noncomputable def linV4 (a b c d : ℝ) : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  a • c00 + b • c01 + c • c10 + d • c11

private lemma linV4_apply (a b c d : ℝ) (h : (ℝ × ℝ) × (ℝ × ℝ)) :
    linV4 a b c d h = a * h.1.1 + b * h.1.2 + c * h.2.1 + d * h.2.2 := by
  simp [linV4, c00_apply, c01_apply, c10_apply, c11_apply, smul_eq_mul]

private noncomputable def lagProd (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  kin - (x.2.2 * x.1.1 + x.2.1 * x.1.2) * (-(guu - gvv) / (4 * x.2.2 * x.1.2)) -
    (x.1.1 * x.2.2 - x.1.2 * x.2.1) *
      V (-(guu + gvv) / (4 * x.2.2 * x.1.2)) (-(guu - gvv) / (4 * x.2.2 * x.1.2)) + ltop

private lemma chiralVielbeinLagrangian_eq_lagProd (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) :
    chiralVielbeinLagrangian V E kin guu gvv ltop =
      lagProd V kin guu gvv ltop (matToProd E) := by
  rw [chiralVielbeinLagrangian_def, vielbeinCoupledS_def, vielbeinCoupledP_def,
    Matrix.det_fin_two E]
  rfl

private noncomputable def lagCLM (V : ℝ → ℝ → ℝ) (guu gvv : ℝ) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  let s := (guu + gvv) / 2
  let p := (guu - gvv) / 2
  let X := s * partialS V s p + p * partialP V s p
  (Real.sqrt 2)⁻¹ •
    linV4 (-(V s p + p)) (V s p - p - 2 * X) (-(V s p - p)) (-(V s p + p) + 2 * X)

private lemma lagProd_hasFDerivAt (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ)
    (hV : DifferentiableAt ℝ (Function.uncurry V) ((guu + gvv) / 2, (guu - gvv) / 2)) :
    HasFDerivAt (lagProd V kin guu gvv ltop) (lagCLM V guu gvv)
      (matToProd flatVielbeinLor) := by
  set x₀ := matToProd flatVielbeinLor
  set s := (guu + gvv) / 2
  set p := (guu - gvv) / 2
  have hx00 : x₀.1.1 = (Real.sqrt 2)⁻¹ := flat_00
  have hx01 : x₀.1.2 = -(Real.sqrt 2)⁻¹ := flat_01
  have hx10 : x₀.2.1 = (Real.sqrt 2)⁻¹ := flat_10
  have hx11 : x₀.2.2 = (Real.sqrt 2)⁻¹ := flat_11
  have hden0 : 4 * x₀.2.2 * x₀.1.2 = -2 := by
    rw [hx11, hx01]; linarith [sqrt2_inv_mul]
  have h4ne : (4 * x₀.2.2 * x₀.1.2 : ℝ) ≠ 0 := by rw [hden0]; norm_num
  have hden : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ 4 * x.2.2 * x.1.2)
      ((4 : ℝ) • (x₀.1.2 • c11 + x₀.2.2 • c01)) x₀ := by
    refine (((c11.hasFDerivAt.const_mul 4).fun_mul c01.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [c11_apply, c01_apply, smul_eq_mul]; ring
  have hinv : ∀ c : ℝ, HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ -c / (4 * x.2.2 * x.1.2))
      ((c * (Real.sqrt 2)⁻¹) • (c01 - c11)) x₀ := fun c ↦ by
    have hd := (((hasFDerivAt_inv h4ne).comp x₀ hden).const_mul (-c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv (-c) _).symm)
    refine hd.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      c01_apply, c11_apply]
    rw [hden0, hx01, hx11]; ring
  have hS : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ -(guu + gvv) / (4 * x.2.2 * x.1.2))
      ((2 * s * (Real.sqrt 2)⁻¹) • (c01 - c11)) x₀ := by
    have hEq : 2 * s * (Real.sqrt 2)⁻¹ = (guu + gvv) * (Real.sqrt 2)⁻¹ := by dsimp [s]; ring
    rw [hEq]; exact hinv (guu + gvv)
  have hP : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ -(guu - gvv) / (4 * x.2.2 * x.1.2))
      ((2 * p * (Real.sqrt 2)⁻¹) • (c01 - c11)) x₀ := by
    have hEq : 2 * p * (Real.sqrt 2)⁻¹ = (guu - gvv) * (Real.sqrt 2)⁻¹ := by dsimp [p]; ring
    rw [hEq]; exact hinv (guu - gvv)
  have hV' : HasFDerivAt (Function.uncurry V) (fderiv ℝ (Function.uncurry V) (s, p))
      (-(guu + gvv) / (4 * x₀.2.2 * x₀.1.2), -(guu - gvv) / (4 * x₀.2.2 * x₀.1.2)) := by
    rw [show -(guu + gvv) / (4 * x₀.2.2 * x₀.1.2) = s by rw [hden0]; dsimp [s]; ring,
      show -(guu - gvv) / (4 * x₀.2.2 * x₀.1.2) = p by rw [hden0]; dsimp [p]; ring]
    exact hV.hasFDerivAt
  have hdet : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1 * x.2.2 - x.1.2 * x.2.1)
      (x₀.2.2 • c00 + x₀.1.1 • c11 - (x₀.1.2 • c10 + x₀.2.1 • c01)) x₀ := by
    refine (((c00.hasFDerivAt.fun_mul c11.hasFDerivAt).fun_sub
      (c01.hasFDerivAt.fun_mul c10.hasFDerivAt))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, smul_eq_mul]; ring
  have hcross : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (x.2.2 * x.1.1 + x.2.1 * x.1.2) * (-(guu - gvv) / (4 * x.2.2 * x.1.2)))
      (p • (x₀.1.1 • c11 + x₀.2.2 • c00 + (x₀.1.2 • c10 + x₀.2.1 • c01))) x₀ := by
    have hc : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2.2 * x.1.1 + x.2.1 * x.1.2)
        (x₀.2.2 • c00 + x₀.1.1 • c11 + (x₀.1.2 • c10 + x₀.2.1 • c01)) x₀ :=
      (((c11.hasFDerivAt.fun_mul c00.hasFDerivAt).fun_add
        (c10.hasFDerivAt.fun_mul c01.hasFDerivAt))).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ by
          simp [c00_apply, c01_apply, c10_apply, c11_apply, smul_eq_mul]; ring)
    refine (hc.fun_mul hP).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    have hcr : x₀.2.2 * x₀.1.1 + x₀.2.1 * x₀.1.2 = 0 := by
      rw [hx00, hx01, hx10, hx11]; ring
    have hPv : -(guu - gvv) / (4 * x₀.2.2 * x₀.1.2) = p := by rw [hden0]; dsimp [p]; ring
    simp only [_root_.smul_apply, _root_.add_apply, c00_apply, c01_apply, c10_apply, c11_apply,
      smul_eq_mul]
    rw [hcr, hPv]; ring
  have htot := (((hasFDerivAt_const kin x₀).fun_sub hcross).fun_sub
    (hdet.fun_mul (hV'.comp x₀ (hS.prodMk hP)))).fun_add (hasFDerivAt_const ltop x₀)
  refine (htot.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hSv : -(guu + gvv) / (4 * x₀.2.2 * x₀.1.2) = s := by rw [hden0]; dsimp [s]; ring
  have hPv : -(guu - gvv) / (4 * x₀.2.2 * x₀.1.2) = p := by rw [hden0]; dsimp [p]; ring
  have hdv : x₀.1.1 * x₀.2.2 - x₀.1.2 * x₀.2.1 = 1 := by
    rw [hx00, hx01, hx10, hx11]; linarith [sqrt2_inv_mul]
  simp only [lagCLM, linV4_apply, _root_.sub_apply, _root_.add_apply, _root_.zero_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_eq_mul, c00_apply, c01_apply, c10_apply, c11_apply, Function.comp_apply,
    Function.uncurry_apply_pair]
  rw [hSv, hPv, hdv, partialS_partialP_fderiv' hV, hx00, hx01, hx10, hx11]; ring

theorem chiralVielbeinLagrangian_direct_variation_flat (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ)
    (hV : DifferentiableAt ℝ (Function.uncurry V) ((guu + gvv) / 2, (guu - gvv) / 2)) :
    let E₀ := flatVielbeinLor
    let dL := vielbeinDerivMatrix (fun E ↦ chiralVielbeinLagrangian V E kin guu gvv ltop) E₀
    (E₀.det)⁻¹ • (E₀ᵀ * dL * E₀ᵀ) =
      flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) := by
  intro E₀ dL
  have hdL : dL = Matrix.of fun a α ↦ lagCLM V guu gvv (matToProd (Matrix.single a α 1)) := by
    ext a α; dsimp only [dL]; rw [vielbeinDerivMatrix_def, Matrix.of_apply]
    simp_rw [chiralVielbeinLagrangian_eq_lagProd V kin guu gvv ltop]
    exact hasFDerivAt_comp_matToProd (lagProd_hasFDerivAt V kin guu gvv ltop hV)
      (Matrix.single a α 1)
  rw [hdL, flatVielbeinLor_det, inv_one, one_smul]; dsimp only [E₀]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lagCLM, linV4_apply, matToProd_apply,
      Matrix.single_apply, flatMixedStressTensor_def] <;>
    ring_nf <;> rw [sqrt2_inv_cube] <;> ring

private noncomputable def matInv2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := M 0 0 * M 1 1 - M 0 1 * M 1 0
  Matrix.of ![![M 1 1 / d, -M 0 1 / d], ![-M 1 0 / d, M 0 0 / d] ]

private lemma matInv2_eq_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hd : M.det ≠ 0) :
    M⁻¹ = matInv2 M := by
  have hmul : M * matInv2 M = 1 := by
    rw [Matrix.det_fin_two] at hd
    have hdiag : (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
        (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ = 1 := mul_inv_cancel₀ hd
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matInv2, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
    · linear_combination hdiag
    · ring
    · ring
    · linear_combination hdiag
  exact Matrix.inv_eq_right_inv hmul

private noncomputable def invProd (x : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let d := x.1.1 * x.2.2 - x.1.2 * x.2.1
  ((x.2.2 / d, -x.1.2 / d), (-x.2.1 / d, x.1.1 / d))

private noncomputable def invCLM : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (linV4 (-1 / 2) (-1 / 2) (1 / 2) (1 / 2) |>.prod
    (linV4 (1 / 2) (-1 / 2) (-1 / 2) (1 / 2))).prod
  ((linV4 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)).prod
    (linV4 (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)))

private lemma matToProd_flatInv :
    matToProd flatVielbeinLor⁻¹ =
      (((Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹), (-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹)) := by
  have hinv := matInv2_eq_inv (by rw [flatVielbeinLor_det]; norm_num : flatVielbeinLor.det ≠ 0)
  have hden : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    linarith [sqrt2_inv_mul]
  rw [hinv]; simp [matToProd_apply, matInv2, hden]

private lemma invProd_flatInv :
    invProd (matToProd flatVielbeinLor⁻¹) = matToProd flatVielbeinLor := by
  rw [matToProd_flatInv]; simp only [invProd]
  have hden : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    linarith [sqrt2_inv_mul]
  simp [hden, matToProd_apply]

private lemma invProd_hasFDerivAt :
    HasFDerivAt invProd invCLM (matToProd flatVielbeinLor⁻¹) := by
  set y₀ := matToProd flatVielbeinLor⁻¹
  have hy00 : y₀.1.1 = (Real.sqrt 2)⁻¹ := by simp [y₀, matToProd_flatInv]
  have hy01 : y₀.1.2 = (Real.sqrt 2)⁻¹ := by simp [y₀, matToProd_flatInv]
  have hy10 : y₀.2.1 = -(Real.sqrt 2)⁻¹ := by simp [y₀, matToProd_flatInv]
  have hy11 : y₀.2.2 = (Real.sqrt 2)⁻¹ := by simp [y₀, matToProd_flatInv]
  have hd0 : y₀.1.1 * y₀.2.2 - y₀.1.2 * y₀.2.1 = 1 := by
    rw [hy00, hy01, hy10, hy11]; linarith [sqrt2_inv_mul]
  have hd : HasFDerivAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.1.1 * x.2.2 - x.1.2 * x.2.1)
      (y₀.2.2 • c00 + y₀.1.1 • c11 - (y₀.1.2 • c10 + y₀.2.1 • c01)) y₀ := by
    refine (((c00.hasFDerivAt.fun_mul c11.hasFDerivAt).fun_sub
      (c01.hasFDerivAt.fun_mul c10.hasFDerivAt))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, smul_eq_mul]; ring
  have hdiv : ∀ (num : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (Lnum Lout : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ),
      HasFDerivAt num Lnum y₀ →
      (∀ h, (Lnum - num y₀ • (y₀.2.2 • c00 + y₀.1.1 • c11 -
        (y₀.1.2 • c10 + y₀.2.1 • c01))) h = Lout h) →
      HasFDerivAt (fun x ↦ num x / (x.1.1 * x.2.2 - x.1.2 * x.2.1)) Lout y₀ := by
    intro num Lnum Lout hnum heq
    have hdin := (hnum.fun_mul ((hasFDerivAt_inv (by rw [hd0]; exact one_ne_zero)).comp y₀
      hd)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
    refine hdin.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    have := heq h
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, smul_eq_mul, hd0, inv_one, one_pow, mul_neg, mul_one,
      one_mul] at this ⊢
    linarith
  have h00 : HasFDerivAt (fun x ↦ x.2.2 / (x.1.1 * x.2.2 - x.1.2 * x.2.1))
      (linV4 (-1 / 2) (-1 / 2) (1 / 2) (1 / 2)) y₀ := by
    refine hdiv _ c11 _ c11.hasFDerivAt fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, linV4_apply, hy00, hy01, hy10, hy11,
      smul_eq_mul]; ring_nf; rw [sqrt2_inv_sq]; ring
  have h01 : HasFDerivAt (fun x ↦ -x.1.2 / (x.1.1 * x.2.2 - x.1.2 * x.2.1))
      (linV4 (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)) y₀ := by
    refine hdiv _ (-c01) _ c01.hasFDerivAt.neg fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, linV4_apply, hy00, hy01, hy10, hy11,
      smul_eq_mul]; ring_nf; rw [sqrt2_inv_sq]; ring
  have h10 : HasFDerivAt (fun x ↦ -x.2.1 / (x.1.1 * x.2.2 - x.1.2 * x.2.1))
      (linV4 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2)) y₀ := by
    refine hdiv _ (-c10) _ c10.hasFDerivAt.neg fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, linV4_apply, hy00, hy01, hy10, hy11,
      smul_eq_mul]; ring_nf; rw [sqrt2_inv_sq]; ring
  have h11 : HasFDerivAt (fun x ↦ x.1.1 / (x.1.1 * x.2.2 - x.1.2 * x.2.1))
      (linV4 (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)) y₀ := by
    refine hdiv _ c00 _ c00.hasFDerivAt fun h ↦ ?_
    simp [c00_apply, c01_apply, c10_apply, c11_apply, linV4_apply, hy00, hy01, hy10, hy11,
      smul_eq_mul]; ring_nf; rw [sqrt2_inv_sq]; ring
  exact (h00.prodMk h01).prodMk (h10.prodMk h11)

theorem chiralVielbeinLagrangian_inverse_variation_flat (V : ℝ → ℝ → ℝ) (kin guu gvv ltop : ℝ)
    (hV : DifferentiableAt ℝ (Function.uncurry V) ((guu + gvv) / 2, (guu - gvv) / 2)) :
    let E₀ := flatVielbeinLor
    let Tmixed := -(E₀.det)⁻¹ •
      vielbeinDerivMatrix (fun EInv ↦ chiralVielbeinLagrangian V EInv⁻¹ kin guu gvv ltop) E₀⁻¹
    Tmixed = flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) ∧
    Tmixed * (E₀⁻¹)ᵀ * minkowskiMetric2D =
      chiralStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) := by
  intro E₀ Tmixed
  have hdet_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((continuous_apply_apply 0 0).mul (continuous_apply_apply 1 1)).sub
      ((continuous_apply_apply 0 1).mul (continuous_apply_apply 1 0))
  have hM₀det : (E₀⁻¹).det ≠ 0 := by
    have hmul : E₀⁻¹ * E₀ = 1 :=
      Matrix.nonsing_inv_mul E₀ (by rw [flatVielbeinLor_det]; norm_num)
    intro h0; have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; norm_num at this
  have hnear : (fun EInv ↦ chiralVielbeinLagrangian V EInv⁻¹ kin guu gvv ltop) =ᶠ[nhds E₀⁻¹]
      fun EInv ↦ lagProd V kin guu gvv ltop (invProd (matToProd EInv)) := by
    filter_upwards [hdet_cont.continuousAt.eventually_ne hM₀det] with M hM
    rw [chiralVielbeinLagrangian_eq_lagProd, matInv2_eq_inv hM]; congr 1
  have hlag_inv : HasFDerivAt (fun x ↦ lagProd V kin guu gvv ltop (invProd x))
      ((lagCLM V guu gvv).comp invCLM) (matToProd E₀⁻¹) := by
    have hlag := lagProd_hasFDerivAt V kin guu gvv ltop hV
    rw [← invProd_flatInv] at hlag; exact hlag.comp (matToProd E₀⁻¹) invProd_hasFDerivAt
  have hT : Tmixed = flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) := by
    dsimp only [Tmixed]; rw [flatVielbeinLor_det, inv_one]; ext β a
    simp only [vielbeinDerivMatrix_def, Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul,
      Matrix.of_apply, hnear.fderiv_eq]
    rw [hasFDerivAt_comp_matToProd hlag_inv (Matrix.single β a 1)]
    fin_cases β <;> fin_cases a <;>
      simp [lagCLM, invCLM, linV4_apply, matToProd_apply, flatMixedStressTensor_def] <;> ring
  refine ⟨hT, ?_⟩
  rw [hT, ← flatVielbeinLor_metric]
  have hEinvT : (E₀⁻¹)ᵀ * E₀ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv E₀ (by rw [flatVielbeinLor_det]; norm_num)]
    simp
  calc flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) * (E₀⁻¹)ᵀ *
        (E₀ᵀ * lightConeMetricLor * E₀)
      = flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) *
          ((E₀⁻¹)ᵀ * E₀ᵀ) * lightConeMetricLor * E₀ := by simp only [Matrix.mul_assoc]
    _ = flatMixedStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) *
          lightConeMetricLor * E₀ := by rw [hEinvT, Matrix.mul_one]
    _ = chiralStressTensor V ((guu + gvv) / 2) ((guu - gvv) / 2) := by
        dsimp only [E₀]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, flatMixedStressTensor_def,
            lightConeMetricLor_apply] <;>
          ring_nf <;> rw [sqrt2_inv_sq] <;> ring

/-! ### 2. Trace Homogeneity, PDE Preservation, and IFT Functional Dependence -/

/-- Euler homogeneity of degree 1 implies vanishing stress-tensor trace
$T^\alpha{}_\alpha = 0$. -/
theorem homog_deg_one_implies_trace_zero {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (s, p))
    (hhom : ∀ᶠ t : ℝ in nhds 1, V (t * s) (t * p) = t * V s p) :
    chiralStressTrace V s p = 0 := by
  have ht := ((hasDerivAt_id (1 : ℝ)).mul_const s).hasFDerivAt.prodMk
    ((hasDerivAt_id (1 : ℝ)).mul_const p).hasFDerivAt
  have hV' : HasFDerivAt (Function.uncurry V) (fderiv ℝ (Function.uncurry V) (s, p))
      (id (1 : ℝ) * s, id (1 : ℝ) * p) := by simpa using hV.hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ ↦ V (t * s) (t * p))
      (s * partialS V s p + p * partialP V s p) 1 := by
    refine ((hV'.comp 1 ht).hasDerivAt).congr_deriv ?_
    simp [partialS_partialP_fderiv' hV]; ring
  have hR : HasDerivAt (fun t : ℝ ↦ t * V s p) (V s p) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (V s p)
  have heq := (hR.congr_of_eventuallyEq hhom).deriv.symm.trans hL.deriv
  rw [chiralStressTrace_def]; linarith

theorem trace_zero_iff_euler (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTrace V s p = 0 ↔ s * partialS V s p + p * partialP V s p = V s p := by
  rw [chiralStressTrace_def]; constructor <;> intro h <;> linarith

theorem trace_zero_implies_ray_homog {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (Function.uncurry V) (t * s, t * p))
    (htr : ∀ t : ℝ, 0 < t → chiralStressTrace V (t * s) (t * p) = 0) :
    ∀ t : ℝ, 0 < t → V (t * s) (t * p) = t * V s p := by
  intro t ht
  let g : ℝ → ℝ := fun τ ↦ V (τ * s) (τ * p) / τ
  have hgderiv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 τ := fun τ (hτ : 0 < τ) ↦ by
    have hτ' := ((hasDerivAt_id τ).mul_const s).hasFDerivAt.prodMk
      ((hasDerivAt_id τ).mul_const p).hasFDerivAt
    have hVd : HasDerivAt (fun u : ℝ ↦ V (u * s) (u * p))
        (s * partialS V (τ * s) (τ * p) + p * partialP V (τ * s) (τ * p)) τ := by
      refine (((hV τ hτ).hasFDerivAt.comp τ hτ').hasDerivAt).congr_deriv ?_
      simp [partialS_partialP_fderiv' (hV τ hτ)]; ring
    have heuler := (trace_zero_iff_euler V (τ * s) (τ * p)).mp (htr τ hτ)
    refine (hVd.fun_div (hasDerivAt_id τ) hτ.ne').congr_deriv ?_
    have hnum : (s * partialS V (τ * s) (τ * p) + p * partialP V (τ * s) (τ * p)) * τ -
        V (τ * s) (τ * p) * 1 = 0 := by linear_combination heuler
    rw [id_eq, hnum, zero_div]
  have hconst := isOpen_Ioi.is_const_of_fderiv_eq_zero isPreconnected_Ioi
    (fun τ hτ ↦ (hgderiv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by ext; simp [(hgderiv τ hτ).deriv]) ht (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  have h1 : V (t * s) (t * p) / t = V s p := by simpa [g] using hconst
  exact ((div_eq_iff ht.ne').mp h1).trans (mul_comm _ _)

private lemma snd_partials_of_contDiff2 {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (s, p)) :
    let D := fderiv ℝ (fderiv ℝ (Function.uncurry V)) (s, p)
    HasDerivAt (fun x ↦ partialS V x p) (D (1, 0) (1, 0)) s ∧
    HasDerivAt (fun y ↦ partialS V s y) (D (0, 1) (1, 0)) p ∧
    HasDerivAt (fun x ↦ partialP V x p) (D (0, 1) (1, 0)) s ∧
    HasDerivAt (fun y ↦ partialP V s y) (D (0, 1) (0, 1)) p := by
  intro D
  have hnear := hV.eventually (by simp)
  have hf1 := (hV.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hsymm : D (1, 0) (0, 1) = D (0, 1) (1, 0) :=
    (hV.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  have mkS : ∀ q : ℝ × ℝ, ContDiffAt ℝ 2 (Function.uncurry V) q →
      partialS V q.1 q.2 = fderiv ℝ (Function.uncurry V) q (1, 0) := fun q hq ↦ by
    have hc := ((hq.differentiableAt two_ne_zero).hasFDerivAt.comp q.1
      ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).hasDerivAt
    rw [partialS_def]; simpa [Function.comp_def] using hc.deriv
  have mkP : ∀ q : ℝ × ℝ, ContDiffAt ℝ 2 (Function.uncurry V) q →
      partialP V q.1 q.2 = fderiv ℝ (Function.uncurry V) q (0, 1) := fun q hq ↦ by
    have hc := ((hq.differentiableAt two_ne_zero).hasFDerivAt.comp q.2
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).hasDerivAt
    rw [partialP_def]; simpa [Function.comp_def] using hc.deriv
  have hx := ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := s)).eventually
    hnear
  have hy := ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := p)).eventually
    hnear
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp s (hf1.hasFDerivAt.comp s
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const p s)))).hasDerivAt
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [D])
    filter_upwards [hx] with x hx'; exact mkS (x, p) hx'
  · have hd := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p (hf1.hasFDerivAt.comp p
      ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)))).hasDerivAt
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [D])
    filter_upwards [hy] with y hy'; exact mkS (s, y) hy'
  · have hd := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp s (hf1.hasFDerivAt.comp s
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const p s)))).hasDerivAt
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [D, hsymm])
    filter_upwards [hx] with x hx'; exact mkP (x, p) hx'
  · have hd := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p (hf1.hasFDerivAt.comp p
      ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)))).hasDerivAt
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [D])
    filter_upwards [hy] with y hy'; exact mkP (s, y) hy'

private lemma lorentzObsOp_V_and_A {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (s, p))
    (hpde : ∀ᶠ q in nhds (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    let Vs := partialS V s p
    let Vp := partialP V s p
    let A := s * Vs + p * Vp
    let B := p * Vs + s * Vp
    let X : ℝ → ℝ → ℝ := fun x y ↦ x * partialS V x y + y * partialP V x y
    B * Vs + A * Vp = p ∧ B * partialS X s p + A * partialP X s p = p ∧
    DifferentiableAt ℝ (fun x ↦ X x p) s ∧ DifferentiableAt ℝ (fun y ↦ X s y) p := by
  intro Vs Vp A B X
  obtain ⟨hSx, hSy, hPx, hPy⟩ := snd_partials_of_contDiff2 hV
  set D := fderiv ℝ (fderiv ℝ (Function.uncurry V)) (s, p)
  have hpde0 : IsLorentzInvariantPDE V s p := hpde.self_of_nhds
  have hBV : B * Vs + A * Vp = p := by
    have h0 := ((isLorentzInvariantPDE_def V s p).mp hpde0).2.2; dsimp [A, B, Vs, Vp]; linarith
  have hRx_zero : (fun x ↦ lorentzPDEResidual V x p) =ᶠ[nhds s] 0 := by
    have hx := ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := s)).eventually
      hpde
    filter_upwards [hx] with x hx'
    obtain ⟨h1, h2, _⟩ := (isLorentzInvariantPDE_def V x p).mp hx'
    exact (isLorentzInvariantPDE_iff_residual_eq_zero V x p h1 h2).mp hx'
  have hRy_zero : (fun y ↦ lorentzPDEResidual V s y) =ᶠ[nhds p] 0 := by
    have hy := ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := p)).eventually
      hpde
    filter_upwards [hy] with y hy'
    obtain ⟨h1, h2, _⟩ := (isLorentzInvariantPDE_def V s y).mp hy'
    exact (isLorentzInvariantPDE_iff_residual_eq_zero V s y h1 h2).mp hy'
  have hRx : HasDerivAt (fun x ↦ lorentzPDEResidual V x p)
      (2 * (B * D (1, 0) (1, 0) + A * D (0, 1) (1, 0) + Vs * Vp)) s := by
    have h1 := (((hSx.pow 2).fun_add (hPx.pow 2)).const_mul p).fun_add
      ((((hasDerivAt_id s).const_mul 2).fun_mul hSx).fun_mul hPx) |>.sub_const p
    refine (h1.congr_deriv (by dsimp [A, B, Vs, Vp]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; simp only [Pi.pow_apply, id_eq]; rw [lorentzPDEResidual_def]
  have hRy : HasDerivAt (fun y ↦ lorentzPDEResidual V s y)
      (2 * (B * D (0, 1) (1, 0) + A * D (0, 1) (0, 1)) + (Vs ^ 2 + Vp ^ 2 - 1)) p := by
    have h1 := (((hasDerivAt_id p).fun_mul ((hSy.pow 2).fun_add (hPy.pow 2))).fun_add
      ((hSy.fun_mul hPy).const_mul (2 * s))).fun_sub (hasDerivAt_id p)
    refine (h1.congr_deriv (by dsimp [A, B, Vs, Vp]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; simp only [Pi.pow_apply, id_eq]; rw [lorentzPDEResidual_def]; ring
  have hdRx : 2 * (B * D (1, 0) (1, 0) + A * D (0, 1) (1, 0) + Vs * Vp) = 0 := by
    simpa [hRx_zero.deriv_eq] using hRx.deriv.symm
  have hdRy : 2 * (B * D (0, 1) (1, 0) + A * D (0, 1) (0, 1)) + (Vs ^ 2 + Vp ^ 2 - 1) = 0 := by
    simpa [hRy_zero.deriv_eq] using hRy.deriv.symm
  have hXx : HasDerivAt (fun x ↦ X x p) (Vs + s * D (1, 0) (1, 0) + p * D (0, 1) (1, 0)) s :=
    (((hasDerivAt_id s).fun_mul hSx).fun_add (hPx.const_mul p)).congr_deriv (by simp [Vs])
  have hXy : HasDerivAt (fun y ↦ X s y) (Vp + s * D (0, 1) (1, 0) + p * D (0, 1) (0, 1)) p :=
    ((hSy.const_mul s).fun_add ((hasDerivAt_id p).fun_mul hPy)).congr_deriv
      (by simp [Vp]; ring)
  have hBA : B * partialS X s p + A * partialP X s p = p := by
    rw [partialS_def, partialP_def, hXx.deriv, hXy.deriv]
    have h1 : B * D (1, 0) (1, 0) + A * D (0, 1) (1, 0) = -Vs * Vp := by linarith
    have h2 : B * D (0, 1) (1, 0) + A * D (0, 1) (0, 1) = (1 - Vs ^ 2 - Vp ^ 2) / 2 := by
      linarith
    have h3 : p * (Vs ^ 2 + Vp ^ 2) + 2 * s * Vs * Vp = p :=
      ((isLorentzInvariantPDE_def V s p).mp hpde0).2.2
    calc B * (Vs + s * D (1, 0) (1, 0) + p * D (0, 1) (1, 0)) +
          A * (Vp + s * D (0, 1) (1, 0) + p * D (0, 1) (0, 1))
        = (B * Vs + A * Vp) + s * (B * D (1, 0) (1, 0) + A * D (0, 1) (1, 0)) +
            p * (B * D (0, 1) (1, 0) + A * D (0, 1) (0, 1)) := by ring
      _ = p + s * (-Vs * Vp) + p * ((1 - Vs ^ 2 - Vp ^ 2) / 2) := by rw [hBV, h1, h2]
      _ = p := by linarith
  exact ⟨hBV, hBA, hXx.differentiableAt, hXy.differentiableAt⟩

private lemma partial_hasDerivAt_of_contDiff2 {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (s, p)) :
    HasDerivAt (fun x ↦ V x p) (partialS V s p) s ∧
    HasDerivAt (fun y ↦ V s y) (partialP V s p) p := by
  refine ⟨?_, ?_⟩
  · rw [partialS_def]
    exact ((hV.differentiableAt two_ne_zero).comp s
      (differentiableAt_id.prodMk (differentiableAt_const p))).hasDerivAt
  · rw [partialP_def]
    exact ((hV.differentiableAt two_ne_zero).comp p
      ((differentiableAt_const s).prodMk differentiableAt_id)).hasDerivAt

/-- The stress-tensor trace `chiralStressTrace V` satisfies `IsLorentzInvariantObsPDE`. -/
theorem chiralStressTrace_isLorentzInvariantObsPDE {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (s, p))
    (hpde : ∀ᶠ q in nhds (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    IsLorentzInvariantObsPDE V (chiralStressTrace V) s p := by
  obtain ⟨hBV, hBA, hXxs, hXyp⟩ := lorentzObsOp_V_and_A hV hpde
  obtain ⟨hVs, hVp⟩ := partial_hasDerivAt_of_contDiff2 hV
  set X : ℝ → ℝ → ℝ := fun x y ↦ x * partialS V x y + y * partialP V x y
  have hXs : deriv (fun x ↦ X x p) s = partialS X s p := (partialS_def X s p).symm
  have hXp : deriv (fun y ↦ X s y) p = partialP X s p := (partialP_def X s p).symm
  have hTs_d : HasDerivAt (fun x ↦ chiralStressTrace V x p)
      (-2 * (partialS V s p - partialS X s p)) s := by
    refine (((hVs.fun_sub hXxs.hasDerivAt).const_mul (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv (by rw [hXs])
    dsimp only; rw [chiralStressTrace_def]; ring
  have hTp_d : HasDerivAt (fun y ↦ chiralStressTrace V s y)
      (-2 * (partialP V s p - partialP X s p)) p := by
    refine (((hVp.fun_sub hXyp.hasDerivAt).const_mul (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv (by rw [hXp])
    dsimp only; rw [chiralStressTrace_def]; ring
  rw [isLorentzInvariantObsPDE_def]
  refine ⟨hVs.differentiableAt, hVp.differentiableAt, hTs_d.differentiableAt,
    hTp_d.differentiableAt, ?_⟩
  rw [partialS_def (chiralStressTrace V), partialP_def (chiralStressTrace V),
    hTs_d.deriv, hTp_d.deriv]
  linear_combination (-2) * (hBV - hBA)

/-- The stress-tensor contraction `chiralStressTraceSq V` satisfies `IsLorentzInvariantObsPDE`. -/
theorem chiralStressTraceSq_isLorentzInvariantObsPDE {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (s, p))
    (hpde : ∀ᶠ q in nhds (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    IsLorentzInvariantObsPDE V (chiralStressTraceSq V) s p := by
  obtain ⟨hBV, hBA, hXxs, hXyp⟩ := lorentzObsOp_V_and_A hV hpde
  obtain ⟨hVs, hVp⟩ := partial_hasDerivAt_of_contDiff2 hV
  set X : ℝ → ℝ → ℝ := fun x y ↦ x * partialS V x y + y * partialP V x y
  have hXs : deriv (fun x ↦ X x p) s = partialS X s p := (partialS_def X s p).symm
  have hXp : deriv (fun y ↦ X s y) p = partialP X s p := (partialP_def X s p).symm
  have hSd : HasDerivAt (fun x ↦ chiralStressTraceSq V x p)
      (2 * V s p * partialS V s p +
        2 * (V s p - 2 * X s p) * (partialS V s p - 2 * partialS X s p)) s := by
    refine ((((hVs.pow 2).sub_const (2 * p ^ 2)).fun_add
      ((hVs.fun_sub (hXxs.hasDerivAt.const_mul 2)).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv (by simp [hXs])
    simp only [Pi.pow_apply, chiralStressTraceSq_def]; ring
  have hPd : HasDerivAt (fun y ↦ chiralStressTraceSq V s y)
      (2 * V s p * partialP V s p - 4 * p +
        2 * (V s p - 2 * X s p) * (partialP V s p - 2 * partialP X s p)) p := by
    refine ((((hVp.pow 2).fun_sub ((hasDerivAt_pow 2 p).const_mul 2)).fun_add
      ((hVp.fun_sub (hXyp.hasDerivAt.const_mul 2)).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv (by simp [hXp]; ring)
    simp only [Pi.pow_apply, chiralStressTraceSq_def]; ring
  rw [isLorentzInvariantObsPDE_def]
  refine ⟨hVs.differentiableAt, hVp.differentiableAt, hSd.differentiableAt,
    hPd.differentiableAt, ?_⟩
  rw [partialS_def (chiralStressTraceSq V), partialP_def (chiralStressTraceSq V),
    hSd.deriv, hPd.deriv]
  dsimp [X] at *
  linear_combination (2 * V s p) * hBV +
    (2 * (V s p - 2 * (s * partialS V s p + p * partialP V s p))) * (hBV - 2 * hBA)

/-- Jacobian determinant $\det J = f_S g_P - f_P g_S$ for observables $f, g$. -/
noncomputable def obsJacobianDet (f g : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  partialS f s p * partialP g s p - partialP f s p * partialS g s p

theorem obsJacobianDet_def (f g : ℝ → ℝ → ℝ) (s p : ℝ) :
    obsJacobianDet f g s p =
      partialS f s p * partialP g s p - partialP f s p * partialS g s p := by
  unfold obsJacobianDet; rfl

theorem obsJacobianDet_eq_zero_of_obsPDE {V f g : ℝ → ℝ → ℝ} {s p : ℝ}
    (hf : IsLorentzInvariantObsPDE V f s p) (hg : IsLorentzInvariantObsPDE V g s p)
    (hnd : p * partialS V s p + s * partialP V s p ≠ 0 ∨
      s * partialS V s p + p * partialP V s p ≠ 0) :
    obsJacobianDet f g s p = 0 := by
  rw [obsJacobianDet_def]
  have hf' := ((isLorentzInvariantObsPDE_def V f s p).mp hf).2.2.2.2
  have hg' := ((isLorentzInvariantObsPDE_def V g s p).mp hg).2.2.2.2
  rcases hnd with hB | hA
  · exact mul_left_cancel₀ hB (by linear_combination partialP g s p * hf' - partialP f s p * hg')
  · exact mul_left_cancel₀ hA (by linear_combination partialS f s p * hg' - partialS g s p * hf')

theorem lorentzPDE_nondegen_of_ne_zero {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hpde : IsLorentzInvariantPDE V s p) (hsp : |p| < s) (hp : p ≠ 0) :
    p * partialS V s p + s * partialP V s p ≠ 0 ∨
      s * partialS V s p + p * partialP V s p ≠ 0 := by
  by_contra h; push Not at h; obtain ⟨hB, hA⟩ := h
  have hsp2 : s ^ 2 - p ^ 2 ≠ 0 := by
    have : p ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos ((abs_nonneg p).trans_lt hsp)]; exact hsp)
    linarith
  have hVs0 : partialS V s p = 0 := mul_left_cancel₀ hsp2 (by linear_combination s * hA - p * hB)
  have hVp0 : partialP V s p = 0 := mul_left_cancel₀ hsp2 (by linear_combination s * hB - p * hA)
  have h0 := ((isLorentzInvariantPDE_def V s p).mp hpde).2.2
  rw [hVs0, hVp0] at h0; exact hp (by linarith)

private lemma exists_local_comp_of_partialP_ne_zero {f g : ℝ → ℝ → ℝ} {s₀ p₀ : ℝ}
    (hf : ∀ᶠ q in nhds (s₀, p₀), ContDiffAt ℝ 1 (Function.uncurry f) q)
    (hg : ∀ᶠ q in nhds (s₀, p₀), ContDiffAt ℝ 1 (Function.uncurry g) q)
    (hjac : ∀ᶠ q in nhds (s₀, p₀), obsJacobianDet f g q.1 q.2 = 0)
    (hgp : partialP g s₀ p₀ ≠ 0) :
    ∃ Φ : ℝ → ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (s₀, p₀) ∈ U ∧
      ContDiffAt ℝ 1 Φ (g s₀ p₀) ∧ ∀ q ∈ U, f q.1 q.2 = Φ (g q.1 q.2) := by
  set y₀ := g s₀ p₀
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ g q.1.1 q.2 - q.1.2
  have hg₀ : ContDiffAt ℝ 1 (Function.uncurry g) (s₀, p₀) := hg.self_of_nhds
  have hf₀ : ContDiffAt ℝ 1 (Function.uncurry f) (s₀, p₀) := hf.self_of_nhds
  have hG : ContDiffAt ℝ 1 G ((s₀, y₀), p₀) :=
    (hg₀.comp ((s₀, y₀), p₀) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  set D := fderiv ℝ G ((s₀, y₀), p₀) ∘L .inr ℝ (ℝ × ℝ) ℝ
  have hD1 : D 1 = partialP g s₀ p₀ := by
    have hGt : HasDerivAt (fun t : ℝ ↦ G ((s₀, y₀), t)) (partialP g s₀ p₀) p₀ := by
      have hdg : DifferentiableAt ℝ (fun t : ℝ ↦ g s₀ t) p₀ :=
        (hg₀.differentiableAt one_ne_zero).comp p₀
          ((differentiableAt_const s₀).prodMk differentiableAt_id)
      rw [partialP_def]; exact hdg.hasDerivAt.sub_const y₀
    have hGc := ((hG.differentiableAt one_ne_zero).hasFDerivAt.comp p₀
      ((hasFDerivAt_const (s₀, y₀) p₀).prodMk (hasFDerivAt_id p₀))).hasDerivAt
    have heq := hGt.deriv.symm.trans hGc.deriv
    simpa [D, Function.comp_def] using heq.symm
  have hDinv : D.IsInvertible := .of_inverse (g := (partialP g s₀ p₀)⁻¹ • .id ℝ ℝ)
    (by ext; simp [smul_eq_mul, hD1, inv_mul_cancel₀ hgp])
    (by ext; simp [smul_eq_mul, hD1, inv_mul_cancel₀ hgp])
  set ψ := hG.implicitFunction one_ne_zero hDinv
  have hψ_cd : ContDiffAt ℝ 1 ψ (s₀, y₀) := hG.contDiffAt_implicitFunction one_ne_zero hDinv
  have hψ_self : ψ (s₀, y₀) = p₀ := hG.implicitFunction_apply_self one_ne_zero hDinv
  have hψ_eval : ∀ᶠ xy in nhds (s₀, y₀), g xy.1 (ψ xy) = xy.2 := by
    filter_upwards [hG.eventually_apply_implicitFunction one_ne_zero hDinv] with xy hxy
    dsimp [G] at hxy; linarith [show G ((s₀, y₀), p₀) = 0 by dsimp [G, y₀]; ring]
  have hψ_uniq : ∀ᶠ q in nhds ((s₀, y₀), p₀), g q.1.1 q.2 = q.1.2 ↔ ψ q.1 = q.2 := by
    filter_upwards [hG.eventually_apply_eq_iff_implicitFunction one_ne_zero hDinv] with q hq
    dsimp [G] at hq; rw [show g s₀ p₀ - y₀ = 0 by simp [y₀], sub_eq_zero] at hq; exact hq
  have hgp_cont : ContinuousAt (fun q : ℝ × ℝ ↦ partialP g q.1 q.2) (s₀, p₀) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) q (0, 1)) (s₀, p₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.continuousAt).comp
        (hg₀.fderiv_right (m := 0) (by norm_num)).continuousAt
    refine hc.congr ?_
    filter_upwards [hg] with q hq
    have hd := ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.2
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).hasDerivAt
    rw [partialP_def]; simpa [Function.comp_def] using hd.deriv.symm
  have hbox_cond : ∀ᶠ xy in nhds (s₀, y₀),
      g xy.1 (ψ xy) = xy.2 ∧ ContDiffAt ℝ 1 ψ xy ∧
      ContDiffAt ℝ 1 (Function.uncurry f) (xy.1, ψ xy) ∧
      ContDiffAt ℝ 1 (Function.uncurry g) (xy.1, ψ xy) ∧
      obsJacobianDet f g xy.1 (ψ xy) = 0 ∧ partialP g xy.1 (ψ xy) ≠ 0 := by
    have ht : Filter.Tendsto (fun xy : ℝ × ℝ ↦ (xy.1, ψ xy)) (nhds (s₀, y₀)) (nhds (s₀, p₀)) := by
      have : ContinuousAt (fun xy : ℝ × ℝ ↦ (xy.1, ψ xy)) (s₀, y₀) :=
        continuousAt_fst.prodMk hψ_cd.continuousAt
      simpa [hψ_self] using this.tendsto
    exact hψ_eval.and ((hψ_cd.eventually (by simp)).and
      ((ht.eventually hf).and ((ht.eventually hg).and
      ((ht.eventually hjac).and (ht.eventually (hgp_cont.eventually_ne hgp))))))
  obtain ⟨Us, hUs_nhd, Uy, hUy_nhd, hbox⟩ := mem_nhds_prod_iff.mp hbox_cond
  obtain ⟨δ, hδpos, hIooUs⟩ := Metric.mem_nhds_iff.mp hUs_nhd
  let Is := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hs₀Is : s₀ ∈ Is := ⟨by linarith, by linarith⟩
  have hIs_sub : Is ⊆ Us := fun s hs ↦
    hIooUs (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
  have hconst_box : ∀ y ∈ Uy, ∀ s ∈ Is, f s (ψ (s, y)) = f s₀ (ψ (s₀, y)) := by
    intro y hy s hs
    have hdiff : DifferentiableOn ℝ (fun t ↦ f t (ψ (t, y))) Is := fun t ht ↦ by
      have hqt := hbox (Set.mk_mem_prod (hIs_sub ht) hy)
      have hψt : DifferentiableAt ℝ (fun t' ↦ ψ (t', y)) t :=
        (hqt.2.1.differentiableAt one_ne_zero).comp t
          (differentiableAt_id.prodMk (differentiableAt_const y))
      have hf_t := (hqt.2.2.1.differentiableAt one_ne_zero).comp t
        (differentiableAt_id.prodMk hψt)
      exact hf_t.differentiableWithinAt
    have hf0 : Is.EqOn (fderiv ℝ (fun t ↦ f t (ψ (t, y)))) 0 := fun t ht ↦ by
      have hqt := hbox (Set.mk_mem_prod (hIs_sub ht) hy)
      have hψt : HasDerivAt (fun t' ↦ ψ (t', y)) (deriv (fun t' ↦ ψ (t', y)) t) t :=
        ((hqt.2.1.differentiableAt one_ne_zero).comp t
          (differentiableAt_id.prodMk (differentiableAt_const y))).hasDerivAt
      have hg_eq : (fun t' ↦ g t' (ψ (t', y))) =ᶠ[nhds t] fun _ ↦ y := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
        exact (hbox (Set.mk_mem_prod (hIs_sub ht') hy)).1
      have hgd : HasDerivAt (fun t' ↦ g t' (ψ (t', y)))
          (partialS g t (ψ (t, y)) +
            partialP g t (ψ (t, y)) * deriv (fun t' ↦ ψ (t', y)) t) t := by
        have hg_f := (hqt.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt
        have hcomp :=
          (hg_f.comp t ((hasDerivAt_id t).hasFDerivAt.prodMk hψt.hasFDerivAt)).hasDerivAt
        refine hcomp.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [partialS_partialP_fderiv' (hqt.2.2.2.1.differentiableAt one_ne_zero)]; ring
      have hfd : HasDerivAt (fun t' ↦ f t' (ψ (t', y)))
          (partialS f t (ψ (t, y)) +
            partialP f t (ψ (t, y)) * deriv (fun t' ↦ ψ (t', y)) t) t := by
        have hf_f := (hqt.2.2.1.differentiableAt one_ne_zero).hasFDerivAt
        have hcomp :=
          (hf_f.comp t ((hasDerivAt_id t).hasFDerivAt.prodMk hψt.hasFDerivAt)).hasDerivAt
        refine hcomp.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [partialS_partialP_fderiv' (hqt.2.2.1.differentiableAt one_ne_zero)]; ring
      have hdg0 : partialS g t (ψ (t, y)) +
          partialP g t (ψ (t, y)) * deriv (fun t' ↦ ψ (t', y)) t = 0 := by
        simpa [hg_eq.deriv_eq] using hgd.deriv.symm
      have hdf0 : deriv (fun t' ↦ f t' (ψ (t', y))) t = 0 := by
        rw [hfd.deriv]
        refine mul_left_cancel₀ hqt.2.2.2.2.2 ?_
        have hj : obsJacobianDet f g t (ψ (t, y)) = 0 := hqt.2.2.2.2.1
        rw [obsJacobianDet_def] at hj
        linear_combination hj + partialP f t (ψ (t, y)) * hdg0
      ext; simp [hdf0]
    exact isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hdiff hf0 hs hs₀Is
  let Φ : ℝ → ℝ := fun y ↦ f s₀ (ψ (s₀, y))
  have hΦ_cd : ContDiffAt ℝ 1 Φ (g s₀ p₀) := by
    have hψ_y : ContDiffAt ℝ 1 (fun y ↦ ψ (s₀, y)) y₀ :=
      hψ_cd.comp y₀ (contDiffAt_const.prodMk contDiffAt_id)
    have hf' : ContDiffAt ℝ 1 (Function.uncurry f) (s₀, ψ (s₀, y₀)) := by
      simpa [hψ_self] using hf₀
    have hres := hf'.comp y₀ ((contDiffAt_const (c := s₀)).prodMk hψ_y)
    exact hres
  have hU_near : ∀ᶠ q : ℝ × ℝ in nhds (s₀, p₀),
      q.1 ∈ Is ∧ g q.1 q.2 ∈ Uy ∧ ψ (q.1, g q.1 q.2) = q.2 := by
    have h1 : ∀ᶠ q : ℝ × ℝ in nhds (s₀, p₀), q.1 ∈ Is :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hs₀Is)
    have h2 : ∀ᶠ q : ℝ × ℝ in nhds (s₀, p₀), g q.1 q.2 ∈ Uy :=
      (hg₀.continuousAt).eventually hUy_nhd
    have h3 : ∀ᶠ q : ℝ × ℝ in nhds (s₀, p₀), ψ (q.1, g q.1 q.2) = q.2 := by
      have ht : Filter.Tendsto (fun q : ℝ × ℝ ↦ ((q.1, g q.1 q.2), q.2))
          (nhds (s₀, p₀)) (nhds ((s₀, y₀), p₀)) := by
        have hc : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.1, g q.1 q.2), q.2)) (s₀, p₀) :=
          (continuousAt_fst.prodMk hg₀.continuousAt).prodMk continuousAt_snd
        simpa [y₀] using hc.tendsto
      filter_upwards [ht.eventually hψ_uniq] with q hq
      exact hq.mp rfl
    exact h1.and (h2.and h3)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := eventually_nhds_iff.mp hU_near
  refine ⟨Φ, U, hU_open, hU_mem, hΦ_cd, fun q hq ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3⟩ := hU_sub q hq
  calc f q.1 q.2 = f q.1 (ψ (q.1, g q.1 q.2)) := by rw [hq3]
    _ = f s₀ (ψ (s₀, g q.1 q.2)) := hconst_box (g q.1 q.2) hq2 q.1 hq1
    _ = Φ (g q.1 q.2) := rfl

/-- Local $C^1$ functional dependence $f = \Phi \circ g$ on an open neighborhood of $(s_0, p_0)$
via the Implicit Function Theorem when $\det J = 0$ and $\nabla g \neq 0$. -/
theorem exists_local_comp_of_obsJacobianDet_eq_zero {f g : ℝ → ℝ → ℝ} {s₀ p₀ : ℝ}
    (hf : ∀ᶠ q in nhds (s₀, p₀), ContDiffAt ℝ 1 (Function.uncurry f) q)
    (hg : ∀ᶠ q in nhds (s₀, p₀), ContDiffAt ℝ 1 (Function.uncurry g) q)
    (hjac : ∀ᶠ q in nhds (s₀, p₀), obsJacobianDet f g q.1 q.2 = 0)
    (hgrad : partialP g s₀ p₀ ≠ 0 ∨ partialS g s₀ p₀ ≠ 0) :
    ∃ Φ : ℝ → ℝ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (s₀, p₀) ∈ U ∧
      ContDiffAt ℝ 1 Φ (g s₀ p₀) ∧ ∀ q ∈ U, f q.1 q.2 = Φ (g q.1 q.2) := by
  rcases hgrad with hgp | hgs
  · exact exists_local_comp_of_partialP_ne_zero hf hg hjac hgp
  · let f' : ℝ → ℝ → ℝ := fun y x ↦ f x y
    let g' : ℝ → ℝ → ℝ := fun y x ↦ g x y
    have hsw : Filter.Tendsto Prod.swap (nhds (p₀, s₀)) (nhds (s₀, p₀)) :=
      continuous_swap.continuousAt.tendsto
    have hf' : ∀ᶠ q in nhds (p₀, s₀), ContDiffAt ℝ 1 (Function.uncurry f') q := by
      filter_upwards [hsw.eventually hf] with q hq
      exact hq.comp q (contDiffAt_snd.prodMk contDiffAt_fst)
    have hg' : ∀ᶠ q in nhds (p₀, s₀), ContDiffAt ℝ 1 (Function.uncurry g') q := by
      filter_upwards [hsw.eventually hg] with q hq
      exact hq.comp q (contDiffAt_snd.prodMk contDiffAt_fst)
    have hjac' : ∀ᶠ q in nhds (p₀, s₀), obsJacobianDet f' g' q.1 q.2 = 0 := by
      filter_upwards [hsw.eventually hjac] with q hq
      rw [obsJacobianDet_def] at hq ⊢
      dsimp only [Prod.fst_swap, Prod.snd_swap] at hq
      have hp1 : partialS f' q.1 q.2 = partialP f q.2 q.1 := by rw [partialS_def, partialP_def]
      have hp2 : partialP f' q.1 q.2 = partialS f q.2 q.1 := by rw [partialS_def, partialP_def]
      have hp3 : partialS g' q.1 q.2 = partialP g q.2 q.1 := by rw [partialS_def, partialP_def]
      have hp4 : partialP g' q.1 q.2 = partialS g q.2 q.1 := by rw [partialS_def, partialP_def]
      rw [hp1, hp2, hp3, hp4]; linarith
    have hgp' : partialP g' p₀ s₀ ≠ 0 := by
      simpa [partialP_def, partialS_def, g'] using hgs
    obtain ⟨Φ, U', hU'o, hU'm, hΦ, hEq⟩ :=
      exists_local_comp_of_partialP_ne_zero hf' hg' hjac' hgp'
    refine ⟨Φ, Prod.swap ⁻¹' U', hU'o.preimage continuous_swap, hU'm, hΦ, fun q hq ↦ ?_⟩
    exact hEq (Prod.swap q) hq

/-! ### 3. General Root-$\TT$ Flow Solution & Chiral/Anti-Chiral Fixed Points -/

private lemma abs_lt_sq_sub_pos {s p : ℝ} (hsp : |p| < s) : 0 < s ^ 2 - p ^ 2 := by
  have : p ^ 2 < s ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos ((abs_nonneg p).trans_lt hsp)]; exact hsp)
  linarith

private lemma rootA_hasDerivAt_s {γ s p : ℝ} (hsp : |p| < s) :
    HasDerivAt (fun x ↦ Real.cosh γ * x + Real.sinh γ * Real.sqrt (x ^ 2 - p ^ 2))
      (Real.cosh γ + Real.sinh γ * (s / Real.sqrt (s ^ 2 - p ^ 2))) s := by
  have hrpos := abs_lt_sq_sub_pos hsp
  have hrne : Real.sqrt (s ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 - p ^ 2)) (s / Real.sqrt (s ^ 2 - p ^ 2)) s :=
    (((hasDerivAt_pow 2 s).sub_const (p ^ 2)).sqrt hrpos.ne').congr_deriv (by
      simp; field_simp [hrne])
  exact (((hasDerivAt_id s).const_mul (Real.cosh γ)).fun_add
    (hsqrt.const_mul (Real.sinh γ))).congr_deriv (by simp)

private lemma rootA_hasDerivAt_p {γ s p : ℝ} (hsp : |p| < s) :
    HasDerivAt (fun y ↦ Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2))
      (-Real.sinh γ * (p / Real.sqrt (s ^ 2 - p ^ 2))) p := by
  have hrpos := abs_lt_sq_sub_pos hsp
  have hrne : Real.sqrt (s ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsub : HasDerivAt (fun y ↦ s ^ 2 - y ^ 2) (-2 * p) p := by
    simpa [neg_mul] using (hasDerivAt_pow 2 p).const_sub (s ^ 2)
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (s ^ 2 - y ^ 2))
      (-(p / Real.sqrt (s ^ 2 - p ^ 2))) p :=
    (hsub.sqrt hrpos.ne').congr_deriv (by field_simp [hrne])
  exact ((hsqrt.const_mul (Real.sinh γ)).const_add (Real.cosh γ * s)).congr_deriv (by ring)

theorem rootTTFlowV_partialS {V₀ : ℝ → ℝ → ℝ} {γ s p : ℝ} (hsp : |p| < s)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀)
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2), p)) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    partialS (rootTTFlowV V₀ γ) s p =
      partialS V₀ a p * (Real.cosh γ + Real.sinh γ * (s / r)) := by
  intro r a; rw [partialS_def]
  have hcomp := (hV₀.hasFDerivAt.comp s ((rootA_hasDerivAt_s hsp).hasFDerivAt.prodMk
    (hasFDerivAt_const p s))).hasDerivAt
  have hEq : (fun x ↦ rootTTFlowV V₀ γ x p) = (Function.uncurry V₀ ∘ fun x ↦
      (Real.cosh γ * x + Real.sinh γ * Real.sqrt (x ^ 2 - p ^ 2), p)) :=
    funext fun x ↦ rootTTFlowV_def V₀ γ x p
  rw [hEq, hcomp.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, zero_apply, one_smul]
  dsimp only [r, a]; rw [partialS_partialP_fderiv' hV₀]; ring

theorem rootTTFlowV_partialP {V₀ : ℝ → ℝ → ℝ} {γ s p : ℝ} (hsp : |p| < s)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀)
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2), p)) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    partialP (rootTTFlowV V₀ γ) s p =
      partialS V₀ a p * (-Real.sinh γ * (p / r)) + partialP V₀ a p := by
  intro r a; rw [partialP_def]
  have hcomp := (hV₀.hasFDerivAt.comp (f := fun y : ℝ ↦
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2), y)) p
    ((rootA_hasDerivAt_p hsp).hasFDerivAt.prodMk (hasFDerivAt_id p))).hasDerivAt
  have hEq : (fun y ↦ rootTTFlowV V₀ γ s y) = (Function.uncurry V₀ ∘ fun y ↦
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2), y)) :=
    funext fun y ↦ rootTTFlowV_def V₀ γ s y
  rw [hEq, hcomp.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_id', id_eq, one_smul]
  dsimp only [r, a]; rw [partialS_partialP_fderiv' hV₀]; ring

/-- General root-$\TT$ solution `rootTTFlowV V₀ γ` preserves `IsLorentzInvariantPDE`
on $|P| < S$. -/
theorem rootTTFlowV_isLorentzInvariantPDE {V₀ : ℝ → ℝ → ℝ} {γ s p : ℝ} (hsp : |p| < s)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀)
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2), p))
    (hpde₀ : IsLorentzInvariantPDE V₀
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) p) :
    IsLorentzInvariantPDE (rootTTFlowV V₀ γ) s p := by
  rw [isLorentzInvariantPDE_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [rootTTFlowV_def]
    have h := hV₀.hasFDerivAt.comp s
      ((rootA_hasDerivAt_s hsp).hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) p s))
    exact h.differentiableAt
  · simp only [rootTTFlowV_def]
    have h := hV₀.hasFDerivAt.comp (f := fun y : ℝ ↦
        (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2), y)) p
      ((rootA_hasDerivAt_p hsp).hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
    exact h.differentiableAt
  rw [rootTTFlowV_partialS hsp hV₀, rootTTFlowV_partialP hsp hV₀]
  obtain ⟨_, _, hpde₀⟩ := (isLorentzInvariantPDE_def _ _ _).mp hpde₀
  set r := Real.sqrt (s ^ 2 - p ^ 2)
  set a := Real.cosh γ * s + Real.sinh γ * r
  have hrpos := abs_lt_sq_sub_pos hsp
  have hr2 : r ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt hrpos.le
  have hrne : r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hch : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  field_simp [hrne]
  linear_combination (r ^ 2) * hpde₀ +
    (p * r ^ 2 * partialS V₀ a p ^ 2) * hch +
    (p * Real.sinh γ ^ 2 * partialS V₀ a p ^ 2 -
      2 * r * Real.sinh γ * partialS V₀ a p * partialP V₀ a p) * hr2

/-- Repaired general root-$\TT$ flow equation $\partial_\gamma V = +\mathcal{R}$. -/
theorem rootTTFlowV_hasDerivAt_gamma {V₀ : ℝ → ℝ → ℝ} {γ s p : ℝ} (hsp : |p| < s)
    (hV₀ : DifferentiableAt ℝ (Function.uncurry V₀)
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2), p))
    (hpde₀ : IsLorentzInvariantPDE V₀
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) p)
    (hgpos : 0 ≤ Real.sinh γ * s + Real.cosh γ * Real.sqrt (s ^ 2 - p ^ 2))
    (hVspos : 0 ≤ partialS V₀
      (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) p) :
    HasDerivAt (fun γ' ↦ rootTTFlowV V₀ γ' s p)
      (opRootTT (chiralStressTensor (rootTTFlowV V₀ γ) s p) minkowskiMetric2D) γ := by
  rw [opRootTT_chiralStressTensor, rootTTFlowV_partialS hsp hV₀, rootTTFlowV_partialP hsp hV₀]
  obtain ⟨_, _, hpde₀⟩ := (isLorentzInvariantPDE_def _ _ _).mp hpde₀
  set r := Real.sqrt (s ^ 2 - p ^ 2)
  set a := Real.cosh γ * s + Real.sinh γ * r
  set da := Real.sinh γ * s + Real.cosh γ * r
  have hrpos := abs_lt_sq_sub_pos hsp
  have hr2 : r ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt hrpos.le
  have hrne : r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hch : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  have hdot : s * (partialS V₀ a p * (Real.cosh γ + Real.sinh γ * (s / r))) +
      p * (partialS V₀ a p * (-Real.sinh γ * (p / r)) + partialP V₀ a p) =
      a * partialS V₀ a p + p * partialP V₀ a p := by
    dsimp only [a]; field_simp [hrne]; ring_nf; rw [hr2]; ring
  rw [hdot]
  have hda2 : a ^ 2 - p ^ 2 = da ^ 2 := by
    dsimp [a, da]; linear_combination (s ^ 2 - r ^ 2) * hch - hr2
  have hsq : (a * partialS V₀ a p + p * partialP V₀ a p + p) *
      (a * partialS V₀ a p + p * partialP V₀ a p - p) = (partialS V₀ a p * da) ^ 2 := by
    linear_combination p * hpde₀ + (partialS V₀ a p ^ 2) * hda2
  rw [hsq, Real.sqrt_sq (mul_nonneg hVspos hgpos)]
  have ha_g : HasDerivAt (fun g ↦ Real.cosh g * s + Real.sinh g * r) da γ :=
    ((Real.hasDerivAt_cosh γ).mul_const s).fun_add ((Real.hasDerivAt_sinh γ).mul_const r)
  have hcomp := (hV₀.hasFDerivAt.comp γ (ha_g.hasFDerivAt.prodMk
    (hasFDerivAt_const p γ))).hasDerivAt
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦
    rootTTFlowV_def V₀ g s p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, zero_apply, one_smul]
  dsimp only [a]; rw [partialS_partialP_fderiv' hV₀]; ring

theorem chiral_free_stressTensor (s : ℝ) :
    chiralStressTensor (fun x _ ↦ x) s s = Matrix.of ![![s, -s], ![-s, s] ] := by
  have hs : partialS (fun x _ : ℝ ↦ x) s s = 1 := by rw [partialS_def, deriv_id'']
  have hp : partialP (fun x _ : ℝ ↦ x) s s = 0 := by rw [partialP_def, deriv_const]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hs, hp]; ring

theorem chiral_free_fixed_point (s : ℝ) :
    chiralStressTrace (fun x _ ↦ x) s s = 0 ∧
    chiralStressTraceSq (fun x _ ↦ x) s s = 0 ∧
    opTTbar (chiralStressTensor (fun x _ ↦ x) s s) minkowskiMetric2D = 0 ∧
    opRootTT (chiralStressTensor (fun x _ ↦ x) s s) minkowskiMetric2D = 0 := by
  have hs : partialS (fun x _ : ℝ ↦ x) s s = 1 := by rw [partialS_def, deriv_id'']
  have hp : partialP (fun x _ : ℝ ↦ x) s s = 0 := by rw [partialP_def, deriv_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chiralStressTrace_def, hs, hp]; ring
  · rw [chiralStressTraceSq_def, hs, hp]; ring
  · rw [opTTbar_chiralStressTensor, hs, hp]; ring
  · rw [opRootTT_chiralStressTensor, hs, hp]; norm_num

theorem antichiral_free_fixed_point (s : ℝ) :
    chiralStressTensor (fun x _ ↦ x) s (-s) = Matrix.of ![![s, s], ![s, s] ] ∧
    chiralStressTrace (fun x _ ↦ x) s (-s) = 0 ∧
    chiralStressTraceSq (fun x _ ↦ x) s (-s) = 0 ∧
    opTTbar (chiralStressTensor (fun x _ ↦ x) s (-s)) minkowskiMetric2D = 0 ∧
    opRootTT (chiralStressTensor (fun x _ ↦ x) s (-s)) minkowskiMetric2D = 0 := by
  have hs : partialS (fun x _ : ℝ ↦ x) s (-s) = 1 := by rw [partialS_def, deriv_id'']
  have hp : partialP (fun x _ : ℝ ↦ x) s (-s) = 0 := by rw [partialP_def, deriv_const]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hs, hp]; ring
  · rw [chiralStressTrace_def, hs, hp]; ring
  · rw [chiralStressTraceSq_def, hs, hp]; ring
  · rw [opTTbar_chiralStressTensor, hs, hp]; ring
  · rw [opRootTT_chiralStressTensor, hs, hp]; norm_num

/-! ### 4. Auxiliary-Field Self-Duality & 2D Poincaré Lemma -/

/-- Auxiliary Lagrangian $\mathcal{L}_A$ obtained by replacing $\partial_\alpha \phi$ with
$A_\alpha$. -/
noncomputable def auxLagrangianA {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar)) : ℝ :=
  (⟪a₀, a₁⟫ - ⟪abar₀, abar₁⟫) / 2 - V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁)

theorem auxLagrangianA_def {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar)) :
    auxLagrangianA V a₀ a₁ abar₀ abar₁ =
      (⟪a₀, a₁⟫ - ⟪abar₀, abar₁⟫) / 2 - V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) := by
  unfold auxLagrangianA; rfl

/-- First-order auxiliary self-duality Lagrangian with Lagrange multipliers $\lambda^\alpha$,
$\overbar{\lambda}^\alpha$. -/
noncomputable def auxSelfDualLagrangian {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar)) : ℝ :=
  auxLagrangianA V a₀ a₁ abar₀ abar₁ +
    (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 -
    (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2

theorem auxSelfDualLagrangian_def {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar)) :
    auxSelfDualLagrangian V φt φx φbart φbarx a₀ a₁ abar₀ abar₁ lam₀ lam₁ lambar₀ lambar₁ =
      auxLagrangianA V a₀ a₁ abar₀ abar₁ +
        (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 -
        (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2 := by
  unfold auxSelfDualLagrangian; rfl

private lemma inner_const_right_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c x : E) :
    HasFDerivAt (fun y : E ↦ ⟪y, c⟫) (innerSL ℝ c) x :=
  ((innerSL ℝ c).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (real_inner_comm y c).symm)

private lemma fderiv_aff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (a b : ℝ) (c x : E) (hf : ∀ y, f y = a + b * ⟪y, c⟫) :
    fderiv ℝ f x = b • innerSL ℝ c := by
  have hd : HasFDerivAt (fun y ↦ a + b * ⟪y, c⟫) (b • innerSL ℝ c) x :=
    ((inner_const_right_hasFDerivAt c x).const_mul b).const_add a
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ hf y)).fderiv

private lemma fderiv_aff_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → ℝ) (a b d : ℝ) (c x : E) (hg : HasFDerivAt g (d • innerSL ℝ x) x)
    (hf : ∀ y, f y = a + b * ⟪y, c⟫ - g y) :
    fderiv ℝ f x = innerSL ℝ (b • c - d • x) := by
  have hd : HasFDerivAt (fun y ↦ a + b * ⟪y, c⟫ - g y) (innerSL ℝ (b • c - d • x)) x := by
    refine (((((inner_const_right_hasFDerivAt c x).const_mul b).const_add a).fun_sub
      hg)).congr_fderiv ?_
    ext dx; simp
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ hf y)).fderiv

theorem auxSelfDualLagrangian_lam_stationarity {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar)) :
    (fderiv ℝ (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ abar₀ abar₁ l lam₁ lambar₀ lambar₁) lam₀ = 0 ∧
      fderiv ℝ (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ abar₀ abar₁ lam₀ l lambar₀ lambar₁) lam₁ = 0 ∧
      fderiv ℝ (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ abar₀ abar₁ lam₀ lam₁ l lambar₁) lambar₀ = 0 ∧
      fderiv ℝ (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ abar₀ abar₁ lam₀ lam₁ lambar₀ l) lambar₁ = 0) ↔
      (a₀ = φt ∧ a₁ = φx ∧ abar₀ = φbart ∧ abar₁ = φbarx) := by
  have h0 := fderiv_aff (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ abar₀ abar₁ l lam₁ lambar₀ lambar₁)
    (auxLagrangianA V a₀ a₁ abar₀ abar₁ + ⟪lam₁, a₁ - φx⟫ / 2 -
      (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2)
    (2⁻¹) (a₀ - φt) lam₀ fun l ↦ by rw [auxSelfDualLagrangian_def]; ring
  have h1 := fderiv_aff (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ abar₀ abar₁ lam₀ l lambar₀ lambar₁)
    (auxLagrangianA V a₀ a₁ abar₀ abar₁ + ⟪lam₀, a₀ - φt⟫ / 2 -
      (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2)
    (2⁻¹) (a₁ - φx) lam₁ fun l ↦ by rw [auxSelfDualLagrangian_def]; ring
  have hb0 := fderiv_aff (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ abar₀ abar₁ lam₀ lam₁ l lambar₁)
    (auxLagrangianA V a₀ a₁ abar₀ abar₁ +
      (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 - ⟪lambar₁, abar₁ - φbarx⟫ / 2)
    (-2⁻¹) (abar₀ - φbart) lambar₀ fun l ↦ by rw [auxSelfDualLagrangian_def]; ring
  have hb1 := fderiv_aff (fun l ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ abar₀ abar₁ lam₀ lam₁ lambar₀ l)
    (auxLagrangianA V a₀ a₁ abar₀ abar₁ +
      (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 - ⟪lambar₀, abar₀ - φbart⟫ / 2)
    (-2⁻¹) (abar₁ - φbarx) lambar₁ fun l ↦ by rw [auxSelfDualLagrangian_def]; ring
  rw [h0, h1, hb0, hb1]
  have eq0 : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (hc : c ≠ 0)
      (x y : E), c • innerSL ℝ (x - y) = 0 ↔ x = y := fun c hc x y ↦ by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h (x - y)
      rw [_root_.smul_apply, _root_.zero_apply, innerSL_apply_apply, smul_eq_mul] at h0
      exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc))
    · rintro rfl; simp
  rw [eq0 _ (by norm_num), eq0 _ (by norm_num), eq0 _ (by norm_num), eq0 _ (by norm_num)]

theorem auxSelfDualLagrangian_on_lam_shell {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar)) :
    auxSelfDualLagrangian V φt φx φbart φbarx φt φx φbart φbarx lam₀ lam₁ lambar₀ lambar₁ =
      (⟪φt, φx⟫ - ⟪φbart, φbarx⟫) / 2 - V (chiralInvS φx φbarx) (chiralInvP φx φbarx) := by
  rw [auxSelfDualLagrangian_def, auxLagrangianA_def]; simp

private lemma inv_inner_fderiv_chiral {N NBar : ℕ} {V : ℝ → ℝ → ℝ}
    {a₁ : EuclideanSpace ℝ (Fin N)} {abar₁ : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (chiralInvS a₁ abar₁, chiralInvP a₁ abar₁)) :
    HasFDerivAt (fun x ↦ V (chiralInvS x abar₁) (chiralInvP x abar₁))
      ((partialS V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) +
        partialP V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁)) • innerSL ℝ a₁) a₁ := by
  have hS : HasFDerivAt (fun x ↦ chiralInvS x abar₁) (innerSL ℝ a₁) a₁ := by
    have h1 := ((hasStrictFDerivAt_norm_sq a₁).hasFDerivAt.fun_add
      (hasFDerivAt_const (‖abar₁‖ ^ 2) a₁)).const_mul (2⁻¹ : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [chiralInvS_def]; ring)
    ext dx; simp [two_smul, innerSL_apply_apply]; ring
  have hP : HasFDerivAt (fun x ↦ chiralInvP x abar₁) (innerSL ℝ a₁) a₁ := by
    have h1 := ((hasStrictFDerivAt_norm_sq a₁).hasFDerivAt.fun_sub
      (hasFDerivAt_const (‖abar₁‖ ^ 2) a₁)).const_mul (2⁻¹ : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [chiralInvP_def]; ring)
    ext dx; simp [two_smul, innerSL_apply_apply]; ring
  refine (hV.hasFDerivAt.comp a₁ (hS.prodMk hP)).congr_fderiv ?_
  ext dx; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [partialS_partialP_fderiv' hV]; ring

private lemma inv_inner_fderiv_anti {N NBar : ℕ} {V : ℝ → ℝ → ℝ}
    {a₁ : EuclideanSpace ℝ (Fin N)} {abar₁ : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (chiralInvS a₁ abar₁, chiralInvP a₁ abar₁)) :
    HasFDerivAt (fun y ↦ V (chiralInvS a₁ y) (chiralInvP a₁ y))
      ((partialS V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) -
        partialP V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁)) • innerSL ℝ abar₁) abar₁ := by
  have hS : HasFDerivAt (fun y ↦ chiralInvS a₁ y) (innerSL ℝ abar₁) abar₁ := by
    have h1 := ((hasFDerivAt_const (‖a₁‖ ^ 2) abar₁).fun_add
      (hasStrictFDerivAt_norm_sq abar₁).hasFDerivAt).const_mul (2⁻¹ : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [chiralInvS_def]; ring)
    ext dy; simp [two_smul, innerSL_apply_apply]; ring
  have hP : HasFDerivAt (fun y ↦ chiralInvP a₁ y) (-innerSL ℝ abar₁) abar₁ := by
    have h1 := ((hasFDerivAt_const (‖a₁‖ ^ 2) abar₁).fun_sub
      (hasStrictFDerivAt_norm_sq abar₁).hasFDerivAt).const_mul (2⁻¹ : ℝ)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [chiralInvP_def]; ring)
    ext dy; simp [two_smul, innerSL_apply_apply]; ring
  refine (hV.hasFDerivAt.comp abar₁ (hS.prodMk hP)).congr_fderiv ?_
  ext dy; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.neg_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [partialS_partialP_fderiv' hV]; ring

/-- $A$-stationarity of `auxSelfDualLagrangian` yields the generalized Legendre relations and
their exact solution. -/
theorem auxSelfDualLagrangian_A_stationarity {N NBar : ℕ} {V : ℝ → ℝ → ℝ}
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (a₀ a₁ : EuclideanSpace ℝ (Fin N)) (abar₀ abar₁ : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar))
    (hV : DifferentiableAt ℝ (Function.uncurry V) (chiralInvS a₁ abar₁, chiralInvP a₁ abar₁)) :
    (fderiv ℝ (fun x ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        x a₁ abar₀ abar₁ lam₀ lam₁ lambar₀ lambar₁) a₀ = 0 ∧
      fderiv ℝ (fun x ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ x abar₀ abar₁ lam₀ lam₁ lambar₀ lambar₁) a₁ = 0 ∧
      fderiv ℝ (fun y ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ y abar₁ lam₀ lam₁ lambar₀ lambar₁) abar₀ = 0 ∧
      fderiv ℝ (fun y ↦ auxSelfDualLagrangian V φt φx φbart φbarx
        a₀ a₁ abar₀ y lam₀ lam₁ lambar₀ lambar₁) abar₁ = 0) ↔
      (a₁ = -lam₀ ∧
        a₀ = -lam₁ - (2 * (partialS V (chiralInvS lam₀ lambar₀) (chiralInvP lam₀ lambar₀) +
          partialP V (chiralInvS lam₀ lambar₀) (chiralInvP lam₀ lambar₀))) • lam₀ ∧
        abar₁ = -lambar₀ ∧
        abar₀ = -lambar₁ + (2 * (partialS V (chiralInvS lam₀ lambar₀) (chiralInvP lam₀ lambar₀) -
          partialP V (chiralInvS lam₀ lambar₀) (chiralInvP lam₀ lambar₀))) • lambar₀) := by
  have smul_isl : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (r : ℝ) (w : E), r • innerSL ℝ w = innerSL ℝ (r • w) := fun r w ↦ by ext dx; simp
  have ha0 : fderiv ℝ (fun x ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      x a₁ abar₀ abar₁ lam₀ lam₁ lambar₀ lambar₁) a₀ =
      innerSL ℝ ((2⁻¹ : ℝ) • (a₁ + lam₀)) := by
    rw [← smul_isl]
    refine fderiv_aff _ (-⟪abar₀, abar₁⟫ / 2 -
      V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) - ⟪lam₀, φt⟫ / 2 + ⟪lam₁, a₁ - φx⟫ / 2 -
      (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2)
      (2⁻¹) (a₁ + lam₀) a₀ fun x ↦ ?_
    rw [auxSelfDualLagrangian_def, auxLagrangianA_def]
    simp only [inner_add_right, inner_sub_right]; rw [real_inner_comm lam₀ x]; ring
  have ha1 := fderiv_aff_sub (fun x ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ x abar₀ abar₁ lam₀ lam₁ lambar₀ lambar₁)
    (fun x ↦ V (chiralInvS x abar₁) (chiralInvP x abar₁))
    (-⟪abar₀, abar₁⟫ / 2 + ⟪lam₀, a₀ - φt⟫ / 2 - ⟪lam₁, φx⟫ / 2 -
      (⟪lambar₀, abar₀ - φbart⟫ + ⟪lambar₁, abar₁ - φbarx⟫) / 2)
    (2⁻¹) (partialS V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) +
      partialP V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁))
    (a₀ + lam₁) a₁ (inv_inner_fderiv_chiral hV) fun x ↦ by
    rw [auxSelfDualLagrangian_def, auxLagrangianA_def]
    simp only [inner_add_right, inner_sub_right]
    rw [real_inner_comm a₀ x, real_inner_comm lam₁ x]; ring
  have hb0 : fderiv ℝ (fun y ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ y abar₁ lam₀ lam₁ lambar₀ lambar₁) abar₀ =
      innerSL ℝ ((-2⁻¹ : ℝ) • (abar₁ + lambar₀)) := by
    rw [← smul_isl]
    refine fderiv_aff _ (⟪a₀, a₁⟫ / 2 - V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) +
      (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 + ⟪lambar₀, φbart⟫ / 2 -
      ⟪lambar₁, abar₁ - φbarx⟫ / 2)
      (-2⁻¹) (abar₁ + lambar₀) abar₀ fun y ↦ ?_
    rw [auxSelfDualLagrangian_def, auxLagrangianA_def]
    simp only [inner_add_right, inner_sub_right]; rw [real_inner_comm lambar₀ y]; ring
  have hb1 := fderiv_aff_sub (fun y ↦ auxSelfDualLagrangian V φt φx φbart φbarx
      a₀ a₁ abar₀ y lam₀ lam₁ lambar₀ lambar₁)
    (fun y ↦ V (chiralInvS a₁ y) (chiralInvP a₁ y))
    (⟪a₀, a₁⟫ / 2 + (⟪lam₀, a₀ - φt⟫ + ⟪lam₁, a₁ - φx⟫) / 2 -
      ⟪lambar₀, abar₀ - φbart⟫ / 2 + ⟪lambar₁, φbarx⟫ / 2)
    (-2⁻¹) (partialS V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁) -
      partialP V (chiralInvS a₁ abar₁) (chiralInvP a₁ abar₁))
    (abar₀ + lambar₁) abar₁ (inv_inner_fderiv_anti hV) fun y ↦ by
    rw [auxSelfDualLagrangian_def, auxLagrangianA_def]
    simp only [inner_add_right, inner_sub_right]
    rw [real_inner_comm abar₀ y, real_inner_comm lambar₁ y]; ring
  have hzero : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : E),
      innerSL ℝ w = 0 ↔ w = 0 := fun w ↦ by
    constructor
    · intro hw
      have h0 := DFunLike.congr_fun hw w
      rw [innerSL_apply_apply, _root_.zero_apply] at h0
      exact inner_self_eq_zero.mp h0
    · rintro rfl; simp
  rw [ha0, ha1, hb0, hb1, hzero, hzero, hzero, hzero]
  have hSneg : chiralInvS (-lam₀) (-lambar₀) = chiralInvS lam₀ lambar₀ := by simp [chiralInvS_def]
  have hPneg : chiralInvP (-lam₀) (-lambar₀) = chiralInvP lam₀ lambar₀ := by simp [chiralInvP_def]
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    have ha1_eq : a₁ = -lam₀ := by
      have := congrArg ((2 : ℝ) • ·) e1
      rw [smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, smul_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have hab1_eq : abar₁ = -lambar₀ := by
      have := congrArg ((-2 : ℝ) • ·) e3
      rw [smul_smul, show (-2 : ℝ) * -2⁻¹ = 1 by norm_num, one_smul, smul_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    refine ⟨ha1_eq, ?_, hab1_eq, ?_⟩
    · have := congrArg ((2 : ℝ) • ·) e2
      rw [smul_sub, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, smul_smul,
        smul_zero, sub_eq_zero, ha1_eq, hab1_eq, hSneg, hPneg, smul_neg] at this
      rw [← add_sub_cancel_right a₀ lam₁, this]; abel
    · have := congrArg ((-2 : ℝ) • ·) e4
      rw [smul_sub, smul_smul, show (-2 : ℝ) * -2⁻¹ = 1 by norm_num, one_smul, smul_smul,
        smul_zero, sub_eq_zero, ha1_eq, hab1_eq, hSneg, hPneg, smul_neg] at this
      rw [← add_sub_cancel_right abar₀ lambar₁, this]; module
  · rintro ⟨ha1_eq, ha0_eq, hab1_eq, hab0_eq⟩
    refine ⟨by simp [ha1_eq], ?_, by simp [hab1_eq], ?_⟩
    · rw [ha0_eq, ha1_eq, hab1_eq, hSneg, hPneg]; module
    · rw [hab0_eq, ha1_eq, hab1_eq, hSneg, hPneg]; module

theorem auxSelfDualLagrangian_dual_eval {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (φbart φbarx : EuclideanSpace ℝ (Fin NBar))
    (lam₀ lam₁ : EuclideanSpace ℝ (Fin N))
    (lambar₀ lambar₁ : EuclideanSpace ℝ (Fin NBar)) :
    let s := chiralInvS lam₀ lambar₀
    let p := chiralInvP lam₀ lambar₀
    let a₀ := -lam₁ - (2 * (partialS V s p + partialP V s p)) • lam₀
    let abar₀ := -lambar₁ + (2 * (partialS V s p - partialP V s p)) • lambar₀
    auxSelfDualLagrangian V φt φx φbart φbarx a₀ (-lam₀) abar₀ (-lambar₀)
        lam₀ lam₁ lambar₀ lambar₁ =
      (⟪lambar₀, lambar₁⟫ - ⟪lam₀, lam₁⟫) / 2 - V s p -
        ((⟪lam₀, φt⟫ + ⟪lam₁, φx⟫) - (⟪lambar₀, φbart⟫ + ⟪lambar₁, φbarx⟫)) / 2 := by
  intro s p a₀ abar₀
  rw [auxSelfDualLagrangian_def, auxLagrangianA_def]
  have hS : chiralInvS (-lam₀) (-lambar₀) = s := by simp [s, chiralInvS_def]
  have hP : chiralInvP (-lam₀) (-lambar₀) = p := by simp [p, chiralInvP_def]
  rw [hS, hP]
  simp only [inner_neg_right, inner_sub_right, real_inner_comm a₀ lam₀,
    real_inner_comm abar₀ lambar₀, real_inner_comm lam₁ lam₀, real_inner_comm lambar₁ lambar₀]
  ring

/-- Explicit 2D Poincaré potential $\psi(t, x) = \int_0^x \lambda^0(t, u)\,du -
\int_0^t \lambda^1(\tau, 0)\,d\tau$ solving $\lambda^0 = \partial_x \psi$,
$\lambda^1 = -\partial_t \psi$. -/
noncomputable def poincarePotential (lam0 lam1 : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..x, lam0 t u) - ∫ τ in (0 : ℝ)..t, lam1 τ 0

theorem poincarePotential_def (lam0 lam1 : ℝ → ℝ → ℝ) (t x : ℝ) :
    poincarePotential lam0 lam1 t x =
      (∫ u in (0 : ℝ)..x, lam0 t u) - ∫ τ in (0 : ℝ)..t, lam1 τ 0 := by
  unfold poincarePotential; rfl

/-- 2D Poincaré lemma: any $C^1$ conserved current
$\partial_t \lambda^0 + \partial_x \lambda^1 = 0$ admits a global potential $\psi$ with
$\partial_x \psi = \lambda^0$ and $-\partial_t \psi = \lambda^1$. -/
theorem poincare_lemma_2d {lam0 lam1 : ℝ → ℝ → ℝ}
    (h0 : ContDiff ℝ 1 (Function.uncurry lam0))
    (h1 : ContDiff ℝ 1 (Function.uncurry lam1))
    (hdiv : ∀ t x, deriv (fun s ↦ lam0 s x) t + deriv (lam1 t) x = 0) :
    ∀ t x, HasDerivAt (poincarePotential lam0 lam1 t) (lam0 t x) x ∧
      HasDerivAt (fun s ↦ poincarePotential lam0 lam1 s x) (-lam1 t x) t := by
  intro t x
  have h0_cont_u : Continuous (fun u ↦ lam0 t u) :=
    h0.continuous.comp (continuous_const.prodMk continuous_id)
  have h1_cont_t : Continuous (fun τ ↦ lam1 τ 0) :=
    h1.continuous.comp (continuous_id.prodMk continuous_const)
  have hdx : HasDerivAt (poincarePotential lam0 lam1 t) (lam0 t x) x := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (h0_cont_u.intervalIntegrable 0 x) (h0_cont_u.stronglyMeasurableAtFilter _ _)
      h0_cont_u.continuousAt
    refine (hint.sub_const (∫ τ in (0 : ℝ)..t, lam1 τ 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (poincarePotential_def lam0 lam1 t y).symm)
  have hdt : HasDerivAt (fun s ↦ poincarePotential lam0 lam1 s x) (-lam1 t x) t := by
    have hF : ContDiffOn ℝ 1 (Function.uncurry lam0) (Set.univ ×ˢ Set.uIcc (0 : ℝ) x) :=
      h0.contDiffOn.mono (Set.subset_univ _)
    have hfint := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := lam0) (x₀ := t) Filter.univ_mem hF
    have hcont_l : Continuous (fun u ↦ fderiv ℝ (fun s ↦ lam0 s u) t) := by
      have hcont_fd : Continuous (fun u ↦ fderiv ℝ (Function.uncurry lam0) (t, u)) :=
        (h0.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
      refine (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
        (.inl ℝ ℝ ℝ)).continuous.comp hcont_fd).congr fun u ↦ ?_
      have hdu := (h0.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp t
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const u t))
      exact hdu.fderiv.symm
    have hs : ∀ u, DifferentiableAt ℝ (fun s ↦ lam0 s u) t := fun u ↦
      (h0.contDiffAt.differentiableAt one_ne_zero).comp t
        (differentiableAt_id.prodMk (differentiableAt_const u))
    have hint_t : IntervalIntegrable (fun u ↦ fderiv ℝ (fun s ↦ lam0 s u) t)
        MeasureTheory.volume 0 x := hcont_l.intervalIntegrable 0 x
    have happ : (∫ u in (0 : ℝ)..x, fderiv ℝ (fun s ↦ lam0 s u) t) 1 =
        ∫ u in (0 : ℝ)..x, deriv (fun s ↦ lam0 s u) t := by
      change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
          (∫ u in (0 : ℝ)..x, fderiv ℝ (fun s ↦ lam0 s u) t) = _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_t]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [(hs u).hasDerivAt.hasFDerivAt.fderiv]; simp
    have hftc : ∫ u in (0 : ℝ)..x, deriv (fun s ↦ lam0 s u) t = lam1 t 0 - lam1 t x := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun y ↦ -lam1 t y) (deriv (fun s ↦ lam0 s u) t) u := fun u _ ↦ by
        have hdu : DifferentiableAt ℝ (lam1 t) u :=
          (h1.contDiffAt.differentiableAt one_ne_zero).comp u
            ((differentiableAt_const t).prodMk differentiableAt_id)
        exact hdu.hasDerivAt.neg.congr_deriv (by linarith [hdiv t u])
      have hcont_d : Continuous (fun u ↦ deriv (fun s ↦ lam0 s u) t) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcont_l).congr fun u ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
          rw [(hs u).hasDerivAt.hasFDerivAt.fderiv]; simp
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_d.intervalIntegrable 0 x)
      linarith
    have hint1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..x, lam0 s u) (lam1 t 0 - lam1 t x) t := by
      refine hfint.hasDerivAt.congr_deriv ?_; simp [happ, hftc]
    have hint2 := intervalIntegral.integral_hasDerivAt_right
      (h1_cont_t.intervalIntegrable 0 t) (h1_cont_t.stronglyMeasurableAtFilter _ _)
      h1_cont_t.continuousAt
    refine ((hint1.fun_sub hint2).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (poincarePotential_def lam0 lam1 s x).symm)
  exact ⟨hdx, hdt⟩

/-- Substituting $\lambda^0 = \psi'$, $\lambda^1 = -\dot{\psi}$ into the dual Lagrangian yields
the dual chiral boson Lagrangian. -/
theorem poincare_dual_lagrangian_eq912 {N NBar : ℕ} (V : ℝ → ℝ → ℝ)
    (ψt ψx : EuclideanSpace ℝ (Fin N)) (ψbart ψbarx : EuclideanSpace ℝ (Fin NBar)) :
    let lam₀ := ψx
    let lam₁ := -ψt
    let lambar₀ := ψbarx
    let lambar₁ := -ψbart
    (⟪lambar₀, lambar₁⟫ - ⟪lam₀, lam₁⟫) / 2 -
        V (chiralInvS lam₀ lambar₀) (chiralInvP lam₀ lambar₀) =
      (⟪ψt, ψx⟫ - ⟪ψbart, ψbarx⟫) / 2 - V (chiralInvS ψx ψbarx) (chiralInvP ψx ψbarx) := by
  intro lam₀ lam₁ lambar₀ lambar₁
  simp [lam₀, lam₁, lambar₀, lambar₁, inner_neg_right, real_inner_comm]; ring

end Papers.arxiv_2403_18242
