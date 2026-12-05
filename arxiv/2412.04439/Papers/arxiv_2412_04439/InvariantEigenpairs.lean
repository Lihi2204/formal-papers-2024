module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.InvariantLines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Characteristic Speeds, Eigenpairs, and Secondary Bifurcation along Invariant Lines

Formalizes the spectral reduction of Section 4.2 of `arXiv:2412.04439` along `[G, D]`, `[W, E]`,
and `[O, B]`:

1. **Characteristic speeds**: transverse speed `lambdaA` and longitudinal speed `lambdaB`, the
   derivative identity `f'(s) = λ_b(s)` (`Remark \ref{rem:charspeed}`), and the global transverse
   factor `transverseFactor`.
2. **Eigenpairs of `coreyJacobian`**: `invOpposite - invVertex` as a right eigenvector for
   `λ_b(s)`, `invNormalVec` as a left eigenvector for `λ_a(s)`, exact trace/determinant
   identities, and identifications `slowSpeed_invState`, `fastSpeed_invState`.
3. **Umbilic ordering and secondary bifurcation**: `sUmbilic = ν_Γ / (1 + ν_Γ)`, speed ordering
   `λ_a < λ_b` below `s_U` and `λ_b < λ_a` above `s_U`, and `InSecondaryBifurcationLocus`
   membership (`def:seconBif`).

## Main declarations

* `lambdaA`, `lambdaB`, `transverseFactor`, `hasDerivAt_reducedFlux`,
  `invFunctional_coreyFlux_sub_invVertex`, `isRightEigenvec_lambdaB_invState`,
  `isLeftEigenvec_lambdaA_invState`, `coreyJacobian_invState_trace_det`, `slowSpeed_invState`,
  `fastSpeed_invState`, `sUmbilic`, `sUmbilic_mem_Ioo`, `lambdaA_sub_lambdaB`,
  `lambdaA_lt_lambdaB_of_lt_sUmbilic`, `lambdaB_lt_lambdaA_of_sUmbilic_lt`,
  `speeds_invState_of_le_sUmbilic`, `speeds_invState_of_sUmbilic_le`,
  `inSecondaryBifurcationLocus_invState_of_rh`.

## Source correspondence

* `main.tex` Section 4.2 (`\eqref{eigenoverbif}`,
  `Remark \ref{rem:charspeed}`, `\eqref{eq:charadef}`, `\eqref{eq:umbilic}`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Characteristic Speeds, Eigenpairs, and Secondary Bifurcation Locus -/

section CharacteristicSpeeds

/-- Transverse characteristic speed `λ_a(s) = 2 s / (μ_{αβ} D(s))` (`\eqref{eigenoverbif}`). -/
def lambdaA (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) : ℝ :=
  2 * s / (effVisc μw μo μg Γ * lineDenom μw μo μg Γ s)

lemma lambdaA_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    lambdaA μw μo μg Γ = fun s ↦ 2 * s / (effVisc μw μo μg Γ * lineDenom μw μo μg Γ s) := (rfl)
@[simp] lemma lambdaA_apply (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) :
    lambdaA μw μo μg Γ s = 2 * s / (effVisc μw μo μg Γ * lineDenom μw μo μg Γ s) := (rfl)

/-- Longitudinal characteristic speed `λ_b(s) = 2 s (1 - s) / (μ_{αβ} μ_γ D(s)^2)`
(`\eqref{eigenoverbif}`). -/
def lambdaB (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) : ℝ :=
  2 * s * (1 - s) / (effVisc μw μo μg Γ * gammaVisc μw μo μg Γ * (lineDenom μw μo μg Γ s) ^ 2)

lemma lambdaB_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    lambdaB μw μo μg Γ = fun s ↦ 2 * s * (1 - s) /
      (effVisc μw μo μg Γ * gammaVisc μw μo μg Γ * (lineDenom μw μo μg Γ s) ^ 2) := (rfl)
@[simp] lemma lambdaB_apply (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) :
    lambdaB μw μo μg Γ s = 2 * s * (1 - s) /
      (effVisc μw μo μg Γ * gammaVisc μw μo μg Γ * (lineDenom μw μo μg Γ s) ^ 2) := (rfl)

/-- Reduced expression `λ_a(s) = 2 s / reducedDenom ν_Γ s`. -/
theorem lambdaA_eq_reduced {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    lambdaA μw μo μg Γ s = 2 * s / reducedDenom (viscRatio μw μo μg Γ) s := by
  rw [lambdaA_apply, lineDenom_eq_reducedDenom_div hμw hμo hμg Γ s,
    mul_div_cancel₀ _ (effVisc_pos hμw hμo hμg Γ).ne']

/-- Reduced expression `λ_b(s) = 2 ν_Γ s (1 - s) / (reducedDenom ν_Γ s)^2`. -/
theorem lambdaB_eq_reduced {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    lambdaB μw μo μg Γ s =
      2 * viscRatio μw μo μg Γ * s * (1 - s) / (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  have hgam := (gammaVisc_pos hμw hμo hμg Γ).ne'
  have hD := (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s).ne'
  rw [lambdaB_apply, lineDenom_eq_reducedDenom_div hμw hμo hμg Γ s]
  simp only [viscRatio_apply] at hD ⊢; field_simp [heff, hgam, hD]

/-- Derivative of the reduced Buckley–Leverett flux equals `λ_b(s)`
(`Remark \ref{rem:charspeed}`). -/
theorem hasDerivAt_reducedFlux {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    HasDerivAt (reducedFlux (viscRatio μw μo μg Γ)) (lambdaB μw μo μg Γ s) s := by
  set ν := viscRatio μw μo μg Γ
  have hD : reducedDenom ν s ≠ 0 := (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s).ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have h1s : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-(2 * (1 - s))) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
      (HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_id s)).congr_deriv (by ring)
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 - s)).comp s hsub
  have hden : HasDerivAt (reducedDenom ν) (2 * s - 2 * ν * (1 - s)) s := by
    have hsum : HasDerivAt (reducedDenom ν) (2 * s + ν * -(2 * (1 - s))) s := by
      rw [show reducedDenom ν = (fun x ↦ x ^ 2) + (fun x ↦ ν * (1 - x) ^ 2) from
        funext fun x ↦ reducedDenom_apply ν x]
      exact HasDerivAt.add hnum (h1s.const_mul ν)
    exact hsum.congr_deriv (by ring)
  rw [lambdaB_eq_reduced hμw hμo hμg Γ s, reducedFlux_def]
  convert hnum.div hden hD using 1
  simp only [reducedDenom_apply] at hD ⊢; field_simp [hD]; ring

/-- Global transverse factor `α_Γ(U)` satisfying
`invFunctional Γ (coreyFlux U - invVertex Γ) = α_Γ(U) * invFunctional Γ (U - invVertex Γ)`. -/
def transverseFactor (μw μo μg : ℝ) : InvariantVertex → (Fin 2 → ℝ) → ℝ
  | .gas, U => (U 0 / μw + U 1 / μo) / totalMobility μw μo μg U
  | .water, U => (U 1 / μo + satGas U / μg) / totalMobility μw μo μg U
  | .oil, U => (U 0 / μw + satGas U / μg) / totalMobility μw μo μg U

@[simp] lemma transverseFactor_gas (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    transverseFactor μw μo μg .gas U = (U 0 / μw + U 1 / μo) / totalMobility μw μo μg U := (rfl)
@[simp] lemma transverseFactor_water (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    transverseFactor μw μo μg .water U =
      (U 1 / μo + satGas U / μg) / totalMobility μw μo μg U := (rfl)
@[simp] lemma transverseFactor_oil (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    transverseFactor μw μo μg .oil U =
      (U 0 / μw + satGas U / μg) / totalMobility μw μo μg U := (rfl)

/-- Exact global factorization of `invFunctional Γ` composed with the Corey flux. -/
theorem invFunctional_coreyFlux_sub_invVertex {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (U : Fin 2 → ℝ) :
    invFunctional μw μo μg Γ (coreyFlux μw μo μg U - invVertex Γ) =
      transverseFactor μw μo μg Γ U * invFunctional μw μo μg Γ (U - invVertex Γ) := by
  have hT := (totalMobility_pos hμw hμo hμg U).ne'
  cases Γ
  · simp only [invFunctional_gas, transverseFactor_gas, Pi.sub_apply, coreyFlux_zero,
      coreyFlux_one, coreyFracW_apply, coreyFracO_apply, invVertex_gas, vertexG_zero,
      vertexG_one, sub_zero]
    field_simp [hμw.ne', hμo.ne', hT]; ring
  · simp only [invFunctional_water, transverseFactor_water, Pi.sub_apply, coreyFlux_zero,
      coreyFlux_one, coreyFracW_apply, coreyFracO_apply, invVertex_water, vertexW_zero,
      vertexW_one, sub_zero]
    have hsum : U 0 ^ 2 / μw / totalMobility μw μo μg U +
        U 1 ^ 2 / μo / totalMobility μw μo μg U +
        satGas U ^ 2 / μg / totalMobility μw μo μg U = 1 := by
      rw [← add_div, ← add_div, ← totalMobility_apply, div_self hT]
    have hdiff : U 0 ^ 2 / μw / totalMobility μw μo μg U - 1 =
        -(U 1 ^ 2 / μo / totalMobility μw μo μg U +
          satGas U ^ 2 / μg / totalMobility μw μo μg U) := by linarith
    have hU0 : U 0 - 1 = -(U 1 + satGas U) := by simp [satGas_apply]
    rw [hdiff, hU0]; field_simp [hμo.ne', hμg.ne', hT]; ring
  · simp only [invFunctional_oil, transverseFactor_oil, Pi.sub_apply, coreyFlux_zero,
      coreyFlux_one, coreyFracW_apply, coreyFracO_apply, invVertex_oil, vertexO_zero,
      vertexO_one, sub_zero]
    have hsum : U 0 ^ 2 / μw / totalMobility μw μo μg U +
        U 1 ^ 2 / μo / totalMobility μw μo μg U +
        satGas U ^ 2 / μg / totalMobility μw μo μg U = 1 := by
      rw [← add_div, ← add_div, ← totalMobility_apply, div_self hT]
    have hdiff : U 1 ^ 2 / μo / totalMobility μw μo μg U - 1 =
        -(U 0 ^ 2 / μw / totalMobility μw μo μg U +
          satGas U ^ 2 / μg / totalMobility μw μo μg U) := by linarith
    have hU1 : U 1 - 1 = -(U 0 + satGas U) := by simp [satGas_apply]; ring
    rw [hdiff, hU1]; field_simp [hμw.ne', hμg.ne', hT]; ring

/-- Along the invariant line, `transverseFactor` evaluates to `lambdaA`. -/
theorem transverseFactor_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    transverseFactor μw μo μg Γ (invState μw μo μg Γ s) = lambdaA μw μo μg Γ s := by
  have hT := totalMobility_invState hμw hμo hμg Γ s
  have hL := (lineDenom_pos hμw hμo hμg Γ s).ne'
  cases Γ
  · have hwo : μw + μo ≠ 0 := by linarith
    simp only [transverseFactor_gas, hT, invState_gas_zero, invState_gas_one, lambdaA_apply,
      effVisc_gas]; field_simp [hμw.ne', hμo.ne', hwo, hL]; ring
  · have hog : μo + μg ≠ 0 := by linarith
    simp only [transverseFactor_water, hT, invState_water_one, satGas_invState_water hog,
      lambdaA_apply, effVisc_water]; field_simp [hμo.ne', hμg.ne', hog, hL]; ring
  · have hwg : μw + μg ≠ 0 := by linarith
    simp only [transverseFactor_oil, hT, invState_oil_zero, satGas_invState_oil hwg,
      lambdaA_apply, effVisc_oil]; field_simp [hμw.ne', hμg.ne', hwg, hL]; ring

/-- Global continuity of `transverseFactor` for positive viscosities. -/
theorem continuous_transverseFactor {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    Continuous (transverseFactor μw μo μg Γ) := by
  have hsg : Continuous satGas := by
    rw [satGas_def]; exact (continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)
  have hT_cont : Continuous (totalMobility μw μo μg) := by
    rw [totalMobility_def]
    exact ((((continuous_apply 0).pow 2).div_const μw).add
      (((continuous_apply 1).pow 2).div_const μo)).add ((hsg.pow 2).div_const μg)
  have hT_ne : ∀ U : Fin 2 → ℝ, totalMobility μw μo μg U ≠ 0 :=
    fun U ↦ (totalMobility_pos hμw hμo hμg U).ne'
  cases Γ
  · exact (((continuous_apply 0).div_const μw).add ((continuous_apply 1).div_const μo)).div
      hT_cont hT_ne
  · exact (((continuous_apply 1).div_const μo).add (hsg.div_const μg)).div hT_cont hT_ne
  · exact (((continuous_apply 0).div_const μw).add (hsg.div_const μg)).div hT_cont hT_ne

/-- Right eigenpair along an invariant line: `invOpposite - invVertex` is a right eigenvector
of `DF(invState s)` with eigenvalue `λ_b(s)`. -/
theorem isRightEigenvec_lambdaB_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    IsRightEigenvec (coreyJacobian μw μo μg (invState μw μo μg Γ s))
      (lambdaB μw μo μg Γ s) (invOpposite μw μo μg Γ - invVertex Γ) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [isRightEigenvec_iff]
  refine ⟨invOpposite_sub_invVertex_ne_zero heff, ?_⟩
  have hlin : ∀ t : ℝ, invState μw μo μg Γ t =
      invVertex Γ + t • (invOpposite μw μo μg Γ - invVertex Γ) := fun t ↦ by
    have := invState_sub μw μo μg Γ 0 t; rw [invState_zero, sub_zero] at this
    exact eq_add_of_sub_eq' this
  have hinv_d : ∀ t : ℝ, HasDerivAt (invState μw μo μg Γ)
      (invOpposite μw μo μg Γ - invVertex Γ) t := fun t ↦ by
    rw [funext hlin]
    have hadd : HasDerivAt (fun y : ℝ ↦ invVertex Γ +
        y • (invOpposite μw μo μg Γ - invVertex Γ))
        (0 + (1 : ℝ) • (invOpposite μw μo μg Γ - invVertex Γ)) t :=
      HasDerivAt.add (hasDerivAt_const t (invVertex Γ))
        ((hasDerivAt_id t).smul_const (invOpposite μw μo μg Γ - invVertex Γ))
    exact hadd.congr_deriv (by simp)
  have hF := hasFDerivAt_coreyFlux hμw.ne' hμo.ne' hμg.ne'
    (totalMobility_pos hμw hμo hμg (invState μw μo μg Γ s)).ne'
  have hL : HasDerivAt (fun t ↦ coreyFlux μw μo μg (invState μw μo μg Γ t))
      ((coreyJacobian μw μo μg (invState μw μo μg Γ s)) *ᵥ
        (invOpposite μw μo μg Γ - invVertex Γ)) s :=
    hF.comp_hasDerivAt s (hinv_d s)
  have hR : HasDerivAt (fun t ↦ coreyFlux μw μo μg (invState μw μo μg Γ t))
      (lambdaB μw μo μg Γ s • (invOpposite μw μo μg Γ - invVertex Γ)) s := by
    have hcomp := (hinv_d (reducedFlux (viscRatio μw μo μg Γ) s)).scomp s
      (hasDerivAt_reducedFlux hμw hμo hμg Γ s)
    rw [show (fun t ↦ coreyFlux μw μo μg (invState μw μo μg Γ t)) =
      invState μw μo μg Γ ∘ reducedFlux (viscRatio μw μo μg Γ) from
      funext fun t ↦ coreyFlux_invState hμw hμo hμg Γ t]
    exact hcomp
  exact hL.unique hR

/-- Left eigenpair along an invariant line: `invNormalVec` is a left eigenvector of
`DF(invState s)` with eigenvalue `λ_a(s)`. -/
theorem isLeftEigenvec_lambdaA_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    IsLeftEigenvec (coreyJacobian μw μo μg (invState μw μo μg Γ s))
      (lambdaA μw μo μg Γ s) (invNormalVec μw μo μg Γ) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [isLeftEigenvec_iff]
  refine ⟨invNormalVec_ne_zero hμw hμo Γ, ?_⟩
  let U₀ := invState μw μo μg Γ s
  let φ := invFunctional μw μo μg Γ
  have hF := hasFDerivAt_coreyFlux hμw.ne' hμo.ne' hμg.ne'
    (totalMobility_pos hμw hμo hμg U₀).ne'
  have hL : HasFDerivAt (fun U ↦ φ (coreyFlux μw μo μg U - invVertex Γ))
      (φ.comp (coreyJacobian μw μo μg U₀).mulVecLin.toContinuousLinearMap) U₀ := by
    simpa [Function.comp_def] using φ.hasFDerivAt.comp U₀ (hF.sub_const (invVertex Γ))
  have hR : HasFDerivAt (fun U ↦ φ (coreyFlux μw μo μg U - invVertex Γ))
      (lambdaA μw μo μg Γ s • φ) U₀ := by
    rw [show (fun U ↦ φ (coreyFlux μw μo μg U - invVertex Γ)) =
      fun U ↦ transverseFactor μw μo μg Γ U * φ (U - invVertex Γ) from
      funext fun U ↦ invFunctional_coreyFlux_sub_invVertex hμw hμo hμg Γ U]
    have hφ0 : φ (U₀ - invVertex Γ) = 0 := invFunctional_invState_sub_invVertex heff s
    have hcont : ContinuousAt (transverseFactor μw μo μg Γ) U₀ :=
      (continuous_transverseFactor hμw hμo hμg Γ).continuousAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : transverseFactor μw μo μg Γ U₀ * φ (U₀ - invVertex Γ) = 0 := by rw [hφ0, mul_zero]
    simp only [h0, sub_zero, smul_apply, smul_eq_mul]
    have hsplit : (fun h : Fin 2 → ℝ ↦
        transverseFactor μw μo μg Γ (U₀ + h) * φ (U₀ + h - invVertex Γ) -
          lambdaA μw μo μg Γ s * φ h) =
        fun h ↦ (transverseFactor μw μo μg Γ (U₀ + h) -
          transverseFactor μw μo μg Γ U₀) * φ h := by
      funext h
      have hlin : φ (U₀ + h - invVertex Γ) = φ h := by
        rw [show U₀ + h - invVertex Γ = (U₀ - invVertex Γ) + h by abel, map_add, hφ0, zero_add]
      rw [hlin, transverseFactor_invState hμw hμo hμg Γ s]; ring
    rw [hsplit]
    have h1 : (fun h : Fin 2 → ℝ ↦
        transverseFactor μw μo μg Γ (U₀ + h) - transverseFactor μw μo μg Γ U₀) =o[𝓝 0]
        fun _ : Fin 2 → ℝ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have hadd : Tendsto (fun h : Fin 2 → ℝ ↦ U₀ + h) (𝓝 0) (𝓝 U₀) := by
        simpa only [id_eq, add_zero] using
          (tendsto_const_nhds (x := U₀)).add
            (tendsto_id : Tendsto (fun h : Fin 2 → ℝ ↦ h) (𝓝 0) (𝓝 0))
      have ht : Tendsto (fun h : Fin 2 → ℝ ↦ transverseFactor μw μo μg Γ (U₀ + h))
          (𝓝 0) (𝓝 (transverseFactor μw μo μg Γ U₀)) := hcont.tendsto.comp hadd
      have hts := ht.sub (tendsto_const_nhds (x := transverseFactor μw μo μg Γ U₀))
      simpa only [sub_self] using hts
    have h2 : (fun h : Fin 2 → ℝ ↦ φ h) =O[𝓝 0] fun h : Fin 2 → ℝ ↦ ‖h‖ :=
      Asymptotics.IsBigO.of_bound ‖φ‖ (Eventually.of_forall fun h ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h)] using φ.le_opNorm h)
    have hm := h1.mul_isBigO h2
    simp only [one_mul] at hm
    exact Asymptotics.isLittleO_norm_right.mp hm
  ext j
  have hv := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (hL.unique hR)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, smul_apply, smul_eq_mul, φ, invFunctional_apply,
    Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hv
  exact hv

private lemma trace_det_of_biorthogonal_eigenvecs {A : Matrix (Fin 2) (Fin 2) ℝ}
    {l r : Fin 2 → ℝ} {a b : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) (horth : l ⬝ᵥ r = 0)
    (hle : l ᵥ* A = a • l) (hre : A *ᵥ r = b • r) :
    A.trace = a + b ∧ A.det = a * b := by
  have hlr : l 0 * r 0 + l 1 * r 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using horth
  have hl0 : l 0 * A 0 0 + l 1 * A 1 0 = a * l 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hle 0
  have hl1 : l 0 * A 0 1 + l 1 * A 1 1 = a * l 1 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hle 1
  have hr0 : A 0 0 * r 0 + A 0 1 * r 1 = b * r 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 0
  have hr1 : A 1 0 * r 0 + A 1 1 * r 1 = b * r 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hre 1
  have hnz_sq : ∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < u 0 ^ 2 + u 1 ^ 2 := fun u hu ↦ by
    by_contra h
    have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    have h0' : u 0 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1)]) (sq_nonneg _))
    have h1' : u 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 0)]) (sq_nonneg _))
    exact hu (by ext i; fin_cases i <;> simp [h0', h1'])
  have hd_sq : (r 0 * l 1 - r 1 * l 0) ^ 2 = (l 0 ^ 2 + l 1 ^ 2) * (r 0 ^ 2 + r 1 ^ 2) := by
    linear_combination -(l 0 * r 0 + l 1 * r 1) * hlr
  have hd_ne : r 0 * l 1 - r 1 * l 0 ≠ 0 := by
    intro h; have : (l 0 ^ 2 + l 1 ^ 2) * (r 0 ^ 2 + r 1 ^ 2) = 0 := by nlinarith
    nlinarith [mul_pos (hnz_sq l hl) (hnz_sq r hr)]
  constructor
  · rw [Matrix.trace_fin_two]
    apply mul_right_cancel₀ hd_ne
    linear_combination l 1 * hr0 - l 0 * hr1 + r 0 * hl1 - r 1 * hl0 + (A 1 0 - A 0 1) * hlr
  · rw [Matrix.det_fin_two]
    apply mul_right_cancel₀ (pow_ne_zero 2 hd_ne)
    have hM1 : Matrix.of ![![l 0, l 1], ![r 0, r 1]] * A * Matrix.of ![![r 0, l 0], ![r 1, l 1]] =
        Matrix.of ![![0, a * (l 0 ^ 2 + l 1 ^ 2)],
          ![b * (r 0 ^ 2 + r 1 ^ 2),
            r 0 * (A 0 0 * l 0 + A 0 1 * l 1) + r 1 * (A 1 0 * l 0 + A 1 1 * l 1)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.sum_univ_two]
      · linear_combination l 0 * hr0 + l 1 * hr1 + b * hlr
      · linear_combination l 0 * hl0 + l 1 * hl1
      · linear_combination r 0 * hr0 + r 1 * hr1
      · ring
    have hdet := congrArg Matrix.det hM1
    simp only [Matrix.det_mul, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdet
    linear_combination -hdet - a * b * hd_sq

/-- Trace and determinant of `DF(invState s)` are `λ_a(s) + λ_b(s)` and `λ_a(s) λ_b(s)`. -/
theorem coreyJacobian_invState_trace_det {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    (coreyJacobian μw μo μg (invState μw μo μg Γ s)).trace =
        lambdaA μw μo μg Γ s + lambdaB μw μo μg Γ s ∧
      (coreyJacobian μw μo μg (invState μw μo μg Γ s)).det =
        lambdaA μw μo μg Γ s * lambdaB μw μo μg Γ s := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  have hl := (isLeftEigenvec_iff).mp (isLeftEigenvec_lambdaA_invState hμw hμo hμg Γ s)
  have hr := (isRightEigenvec_iff).mp (isRightEigenvec_lambdaB_invState hμw hμo hμg Γ s)
  exact trace_det_of_biorthogonal_eigenvecs hl.1 hr.1
    (invNormalVec_dotProduct_invOpposite_sub heff) hl.2 hr.2

/-- Slow characteristic speed along an invariant line equals `min (λ_a(s)) (λ_b(s))`
(`\eqref{eq:charadef}`). -/
theorem slowSpeed_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    slowSpeed μw μo μg (invState μw μo μg Γ s) =
      min (lambdaA μw μo μg Γ s) (lambdaB μw μo μg Γ s) := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_invState_trace_det hμw hμo hμg Γ s
  rw [slowSpeed_apply, jacDiscr_apply, htr, hdet, show
    (lambdaA μw μo μg Γ s + lambdaB μw μo μg Γ s) ^ 2 -
      4 * (lambdaA μw μo μg Γ s * lambdaB μw μo μg Γ s) =
      (lambdaA μw μo μg Γ s - lambdaB μw μo μg Γ s) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, min_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring

/-- Fast characteristic speed along an invariant line equals `max (λ_a(s)) (λ_b(s))`
(`\eqref{eq:charadef}`). -/
theorem fastSpeed_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    fastSpeed μw μo μg (invState μw μo μg Γ s) =
      max (lambdaA μw μo μg Γ s) (lambdaB μw μo μg Γ s) := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_invState_trace_det hμw hμo hμg Γ s
  rw [fastSpeed_apply, jacDiscr_apply, htr, hdet, show
    (lambdaA μw μo μg Γ s + lambdaB μw μo μg Γ s) ^ 2 -
      4 * (lambdaA μw μo μg Γ s * lambdaB μw μo μg Γ s) =
      (lambdaA μw μo μg Γ s - lambdaB μw μo μg Γ s) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring

/-- Effective saturation of the umbilic point `s_U = ν / (1 + ν)` (`\eqref{eq:umbilic}`). -/
def sUmbilic (ν : ℝ) : ℝ := ν / (1 + ν)

lemma sUmbilic_def : sUmbilic = fun ν ↦ ν / (1 + ν) := (rfl)
@[simp] lemma sUmbilic_apply (ν : ℝ) : sUmbilic ν = ν / (1 + ν) := (rfl)

/-- For `ν > 0`, the umbilic effective saturation lies in `(0, 1)`. -/
theorem sUmbilic_mem_Ioo {ν : ℝ} (hν : 0 < ν) : sUmbilic ν ∈ Ioo (0 : ℝ) 1 := by
  rw [sUmbilic_apply, mem_Ioo]
  exact ⟨div_pos hν (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Exact sign identity `λ_a(s) - λ_b(s) = 2 s^2 ((1 + ν) s - ν) / reducedDenom^2`. -/
theorem lambdaA_sub_lambdaB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    lambdaA μw μo μg Γ s - lambdaB μw μo μg Γ s =
      2 * s ^ 2 * ((1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ) /
        (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 := by
  have hD := (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s).ne'
  rw [lambdaA_eq_reduced hμw hμo hμg Γ s, lambdaB_eq_reduced hμw hμo hμg Γ s]
  simp only [reducedDenom_apply] at hD ⊢; field_simp [hD]; ring

/-- Between the vertex and the umbilic point (`0 < s < s_U`), `λ_a(s) < λ_b(s)`
(`Remark \ref{rem:charspeed}`). -/
theorem lambdaA_lt_lambdaB_of_lt_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs0 : 0 < s) (hsU : s < sUmbilic (viscRatio μw μo μg Γ)) :
    lambdaA μw μo μg Γ s < lambdaB μw μo μg Γ s := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hD := reducedDenom_pos hν s
  have hlin : (1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ < 0 := by
    rw [sUmbilic_apply, lt_div_iff₀ (by linarith)] at hsU; linarith
  have hdiff := lambdaA_sub_lambdaB hμw hμo hμg Γ s
  have hneg : 2 * s ^ 2 * ((1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ) /
      (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hlin) (pow_pos hD 2)
  linarith

/-- Beyond the umbilic point (`s_U < s`), `λ_b(s) < λ_a(s)` (`Remark \ref{rem:charspeed}`). -/
theorem lambdaB_lt_lambdaA_of_sUmbilic_lt {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hsU : sUmbilic (viscRatio μw μo μg Γ) < s) :
    lambdaB μw μo μg Γ s < lambdaA μw μo μg Γ s := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hD := reducedDenom_pos hν s
  have hs0 : 0 < s := (sUmbilic_mem_Ioo hν).1.trans hsU
  have hlin : 0 < (1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ := by
    rw [sUmbilic_apply, div_lt_iff₀ (by linarith)] at hsU; linarith
  have hdiff := lambdaA_sub_lambdaB hμw hμo hμg Γ s
  have hpos : 0 < 2 * s ^ 2 * ((1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ) /
      (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 :=
    div_pos (mul_pos (by positivity) hlin) (pow_pos hD 2)
  linarith

/-- For `s ≤ s_U`, `λ_s = λ_a` and `λ_f = λ_b` along the invariant line. -/
theorem speeds_invState_of_le_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hsU : s ≤ sUmbilic (viscRatio μw μo μg Γ)) :
    slowSpeed μw μo μg (invState μw μo μg Γ s) = lambdaA μw μo μg Γ s ∧
      fastSpeed μw μo μg (invState μw μo μg Γ s) = lambdaB μw μo μg Γ s := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hlin : (1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ ≤ 0 := by
    rw [sUmbilic_apply, le_div_iff₀ (by linarith)] at hsU; linarith
  have hdiff := lambdaA_sub_lambdaB hμw hμo hμg Γ s
  have hnp : 2 * s ^ 2 * ((1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ) /
      (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg s)) hlin) (sq_nonneg _)
  have hle : lambdaA μw μo μg Γ s ≤ lambdaB μw μo μg Γ s := by linarith
  rw [slowSpeed_invState hμw hμo hμg Γ s, fastSpeed_invState hμw hμo hμg Γ s,
    min_eq_left hle, max_eq_right hle]
  exact ⟨rfl, rfl⟩

/-- For `s_U ≤ s`, `λ_s = λ_b` and `λ_f = λ_a` along the invariant line. -/
theorem speeds_invState_of_sUmbilic_le {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hsU : sUmbilic (viscRatio μw μo μg Γ) ≤ s) :
    slowSpeed μw μo μg (invState μw μo μg Γ s) = lambdaB μw μo μg Γ s ∧
      fastSpeed μw μo μg (invState μw μo μg Γ s) = lambdaA μw μo μg Γ s := by
  have hν := viscRatio_pos hμw hμo hμg Γ
  have hlin : 0 ≤ (1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ := by
    rw [sUmbilic_apply, div_le_iff₀ (by linarith)] at hsU; linarith
  have hdiff := lambdaA_sub_lambdaB hμw hμo hμg Γ s
  have hnn : 0 ≤ 2 * s ^ 2 * ((1 + viscRatio μw μo μg Γ) * s - viscRatio μw μo μg Γ) /
      (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hlin) (sq_nonneg _)
  have hle : lambdaB μw μo μg Γ s ≤ lambdaA μw μo μg Γ s := by linarith
  rw [slowSpeed_invState hμw hμo hμg Γ s, fastSpeed_invState hμw hμo hμg Γ s,
    min_eq_right hle, max_eq_left hle]
  exact ⟨rfl, rfl⟩

/-- Secondary bifurcation membership (`def:seconBif`): `invState Γ s` lies in
`InSecondaryBifurcationLocus` whenever a distinct `s' ∈ [0, 1]` connects to `s` by a shock of
speed `σ = λ_a(s') = λ_i(s')`. -/
theorem inSecondaryBifurcationLocus_invState_of_rh {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (isFast : Bool)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : s' ≠ s)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ))
      (lambdaA μw μo μg Γ s') s s')
    (hfam : familySpeed μw μo μg isFast (invState μw μo μg Γ s') = lambdaA μw μo μg Γ s') :
    InSecondaryBifurcationLocus μw μo μg isFast (invState μw μo μg Γ s) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [inSecondaryBifurcationLocus_iff]
  refine ⟨invState_mem_satTriangle hμw hμo hμg Γ hs, invState μw μo μg Γ s',
    invState_mem_satTriangle hμw hμo hμg Γ hs',
    fun h ↦ hne (invState_injective heff h), lambdaA μw μo μg Γ s',
    (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ _ s s').mpr hRH, hfam,
    invNormalVec μw μo μg Γ, isLeftEigenvec_lambdaA_invState hμw hμo hμg Γ s', ?_⟩
  rw [invState_sub, dotProduct_smul, smul_eq_mul,
    invNormalVec_dotProduct_invOpposite_sub heff, mul_zero]

end CharacteristicSpeeds

end Papers.arxiv_2412_04439
