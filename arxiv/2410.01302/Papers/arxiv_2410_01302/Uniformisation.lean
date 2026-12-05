module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Papers.arxiv_2410_01302.Defs

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Uniformisation of Hyperbolic Metrics from $\mathrm{SL}(2,\mathbb{R})$ Gauge Theory

Formalization of §3.1–3.8 of Blau and Youmans (`arXiv:2410.01302v1`) under standard Lean axioms.

## Main declarations
- **§3.1–3.2**: `deriv_hillPrepotentialReal`, `schwarzian_hillPrepotentialReal`,
  `hillPrepotentialProj_{smul,add_period}`, `pureGauge_{wronskianMatrix,hillGaugeField}`,
  `hillGaugeField_{smul,add_period}`, `holonomy_{hillGaugeField,canonicalHillBasis}_eq`,
  `isConj_holonomyRho_monodromyMatrix`, `coe_{swapConj_smul,uniformisationMap}`,
  `parabolicCuspBasis`, `{coe,uhpReflection}_uniformisationMap_parabolicCuspBasis`.
- **§3.3**: `im_uniformisationMap`, `contDiff_uniformisationMap`, `uhpMetricPullback`,
  `partial{Rho,Phi}_uniformisationMap`, `uniformisationMap_{pullback_uhpMetric,smul,add_period}`,
  `jacobianDet_uniformisationMap`, `erratum_eq_3_40_counterexample`, `not_eq_3_40_jacobianDet`,
  `hasStrictFDerivAt_uniformisationMap`, `localDiffeo_uniformisationMap`,
  `tendsto_uniformisationMap_{atTop_of_ne_zero,onePoint}`,
  `tendsto_exp_mul_sub_hillPrepotentialReal`.
- **§3.4–3.8**: `hillBasisPullback`, `hillPrepotentialProj_pullback`, `metricPullback`,
  `metricPullback_fgMetricTensor_of_uniformisationMap_eq`, `gaugeTransform_fgConn_fgBulkGaugeRel`,
  `fgBulkGaugeRel_add_period_of_monodromy_eq`, `isConj_holonomy{A0,Rho}_virasoroAct`,
  `exists_rotation_of_uniformisationMap_eq`, `uhpReflection_swapConj_*`, `coveringHillBasis`,
  `schwarzian_comp_nat_mul`, `monodromyMatrix_coveringHillBasis`, `fgMetricGφφ_covering`,
  `erratum_eq_3_{85,86}_counterexample`, `uniformisationMap_coveringHillBasis`,
  `psl_fgBulkGaugeRel_add_period`, `fgBulkGaugeRel_add_period_ne_of_monodromy_eq_neg`,
  `ellipticHillBasis`, `monodromyMatrix_ellipticHillBasis`, `fgBulkGaugeRel_ellipticHillBasis`.

## Source correspondence & formalization notes
`main.tex` §3.1–3.8 (`sec:Hill_and_gauge_theory`–`sec:G`, eqs. (3.1)–(3.90)). Errata: (1) §3.3
eqs. (3.39)–(3.40) (`main.tex:1960–1967`) drop $e^\rho$ (`erratum_eq_3_40_counterexample`,
`not_eq_3_40_jacobianDet`; repaired in `jacobianDet_uniformisationMap`); (2) §3.7 eqs.
(3.85)–(3.86) (`main.tex:2604, 2619`) write $\tilde\rho=\rho+\log n$ and omit the shift in
$z_{L_{\sigma,n}}$ (`erratum_eq_3_{85,86}_counterexample`; repaired $\tilde\rho=\rho-\log n$ in
`fgMetricGφφ_covering`, `uniformisationMap_coveringHillBasis`).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.Operator Topology UpperHalfPlane
/-! ### Private Calculus and Matrix Helpers -/
private noncomputable def mat2U (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
@[simp] private lemma mat2U_00 (a b c d : ℝ) : mat2U a b c d 0 0 = a := rfl
@[simp] private lemma mat2U_01 (a b c d : ℝ) : mat2U a b c d 0 1 = b := rfl
@[simp] private lemma mat2U_10 (a b c d : ℝ) : mat2U a b c d 1 0 = c := rfl
@[simp] private lemma mat2U_11 (a b c d : ℝ) : mat2U a b c d 1 1 = d := rfl
private lemma coe_inv_mul_coe (g : SL(2, ℝ)) :
    ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * g = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
private lemma coe_mul_coe_inv (g : SL(2, ℝ)) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
private noncomputable def matInv2CLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ mat2U (A 1 1) (-A 0 1) (-A 1 0) (A 0 0),
    map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm],
    map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
private lemma coe_inv_eq_matInv2CLM (g : SL(2, ℝ)) :
    ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = matInv2CLM g := by
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matInv2CLM]
private lemma mapGL_swapConj_apply (S : SL(2, ℝ)) :
    ((SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.swapConj S) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = mat2U (S 1 1) (S 1 0) (S 0 1) (S 0 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2
private lemma hasDerivAt_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt
private lemma hasDerivAt_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa [iteratedDeriv_succ] using hasDerivAt_infty (contDiff_deriv_infty hf) x
private lemma complex_ofReal_add_I_mul (a b : ℝ) : (a : ℂ) + Complex.I * b = ⟨a, b⟩ :=
  Complex.ext (by simp) (by simp)
private lemma re_I_mul_ofReal_div (a b : ℝ) : (Complex.I * (a : ℂ) / (b : ℂ)).re = 0 := by
  rw [div_eq_mul_inv, mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.mul_re]; simp
private lemma ofReal_exp_mul_exp_neg (ρ : ℝ) : (Real.exp ρ : ℂ) * Real.exp (-ρ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
private lemma deriv_conj_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    deriv (fun t ↦ conj (f t)) x = conj f' :=
  (by simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf :
    HasDerivAt (fun t ↦ conj (f t)) (conj f') x).deriv
/-! ### 1. Hill's Equation, Prepotentials, and $\mathrm{SL}(2,\mathbb{R})$ Gauge Theory (§3.1) -/
/-- First derivative of $F_\Psi = \psi_2 / \psi_1$ away from zeros of $\psi_1$ (eq. (3.5)). -/
theorem deriv_hillPrepotentialReal {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : deriv (hillPrepotentialReal Ψ) φ = 1 / Ψ.ψ₁ φ ^ 2 := by
  rw [funext (hillPrepotentialReal_def Ψ),
    ((hasDerivAt_infty Ψ.contDiff_ψ₂ φ).fun_div (hasDerivAt_infty Ψ.contDiff_ψ₁ φ) hψ₁).deriv]
  linear_combination (Ψ.wronskian_eq_one φ) / Ψ.ψ₁ φ ^ 2
/-- Strict positivity of `deriv (hillPrepotentialReal Ψ) φ` wherever $\psi_1(\varphi) \neq 0$. -/
theorem deriv_hillPrepotentialReal_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : 0 < deriv (hillPrepotentialReal Ψ) φ := by
  rw [deriv_hillPrepotentialReal Ψ hψ₁]; positivity
/-- Schwarzian identity $\frac{1}{2} \mathrm{Sch}(F_\Psi)(\varphi) = L(\varphi)$ (eq. (3.5)). -/
theorem schwarzian_hillPrepotentialReal {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : (1 / 2 : ℝ) * Dynamics.schwarzian (hillPrepotentialReal Ψ) φ = L φ := by
  have hnhds := Ψ.contDiff_ψ₁.continuous.continuousAt.eventually_ne hψ₁
  have hd1 : deriv (hillPrepotentialReal Ψ) =ᶠ[𝓝 φ] fun x ↦ 1 / Ψ.ψ₁ x ^ 2 :=
    hnhds.mono fun _ hx ↦ deriv_hillPrepotentialReal Ψ hx
  have hd2 : iteratedDeriv 2 (hillPrepotentialReal Ψ) =ᶠ[𝓝 φ]
      fun x ↦ -2 * deriv Ψ.ψ₁ x / Ψ.ψ₁ x ^ 3 := by
    filter_upwards [hnhds, hd1.eventually_nhds] with x hx hdx
    have hd : HasDerivAt (fun y ↦ 1 / Ψ.ψ₁ y ^ 2) (-2 * deriv Ψ.ψ₁ x / Ψ.ψ₁ x ^ 3) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_infty Ψ.contDiff_ψ₁ x).fun_pow 2)
        (pow_ne_zero 2 hx)).congr_deriv (by field_simp; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      Filter.EventuallyEq.deriv_eq hdx, hd.deriv]
  have hd3 := (((hasDerivAt_deriv_infty Ψ.contDiff_ψ₁ φ).const_mul (-2)).fun_div
    ((hasDerivAt_infty Ψ.contDiff_ψ₁ φ).fun_pow 3) (pow_ne_zero 3 hψ₁)).deriv
  have hhill : iteratedDeriv 2 Ψ.ψ₁ φ = -L φ * Ψ.ψ₁ φ := by linarith [Ψ.hill_ψ₁ φ]
  rw [Dynamics.schwarzian_def, deriv_hillPrepotentialReal Ψ hψ₁, hd2.self_of_nhds,
    iteratedDeriv_succ, hd2.deriv_eq, hd3, hhill]; norm_num; field_simp; ring
/-- $\mathrm{SL}(2, \mathbb{R})$ equivariance $F_{S\Psi} = S \cdot F_\Psi$ (eq. (A.16)). -/
theorem hillPrepotentialProj_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L) (φ : ℝ) :
    hillPrepotentialProj (S • Ψ) φ =
      SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.swapConj S) •
        hillPrepotentialProj Ψ φ := by
  simp only [hillPrepotentialProj_def, ODE.smul_ψ₁, ODE.smul_ψ₂]
  by_cases h1 : Ψ.ψ₁ φ = 0
  · have h2 : Ψ.ψ₂ φ ≠ 0 := (Ψ.not_both_zero φ).resolve_left (not_not.mpr h1)
    simp only [h1, ite_true, mul_zero, zero_add, OnePoint.smul_infty_eq_ite,
      mapGL_swapConj_apply, mat2U_10, mat2U_00]
    by_cases hs : S 0 1 = 0 <;> simp [hs, h2]; field_simp
  · simp only [h1, ite_false, OnePoint.smul_some_eq_ite, mapGL_swapConj_apply, mat2U_00,
      mat2U_01, mat2U_10, mat2U_11]
    have hden : S 0 1 * (Ψ.ψ₂ φ / Ψ.ψ₁ φ) + S 0 0 = 0 ↔
        S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ = 0 := by
      rw [show S 0 1 * (Ψ.ψ₂ φ / Ψ.ψ₁ φ) + S 0 0 = (S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ) / Ψ.ψ₁ φ
        by field_simp; ring, div_eq_zero_iff]; exact or_iff_left h1
    by_cases hd : S 0 0 * Ψ.ψ₁ φ + S 0 1 * Ψ.ψ₂ φ = 0
    · simp [hd, hden.2 hd]
    · simp only [hd, mt hden.1 hd, ite_false]; congr 1; field_simp; ring
/-- Periodicity monodromy $F_\Psi(\varphi + 2\pi) = M_\Psi \cdot F_\Psi(\varphi)$ (eq. (A.17)). -/
theorem hillPrepotentialProj_add_period {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (φ : ℝ) :
    hillPrepotentialProj Ψ (φ + 2 * Real.pi) =
      SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.swapConj (Ψ.monodromyMatrix (2 * Real.pi))) •
        hillPrepotentialProj Ψ φ := by
  have hshift := Ψ.shift_eq_monodromyMatrix_smul hper
  rw [← hillPrepotentialProj_smul (Ψ.monodromyMatrix (2 * Real.pi)) Ψ φ]
  simp only [hillPrepotentialProj_def, ← ODE.HillBasis.shift_ψ₁ Ψ hper φ,
    ← ODE.HillBasis.shift_ψ₂ Ψ hper φ, hshift]
/-- Pure-gauge identity $W_\Psi(\varphi)^{-1} dW_\Psi(\varphi) = A_0(L)$ (eq. (3.12)). -/
theorem pureGauge_wronskianMatrix {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    ConnForm.pureGauge (fun p ↦ ODE.wronskianMatrix Ψ p.2) = a0Conn L := by
  ext p i j
  · simp [ConnForm.pureGauge_rhoPart, partialRho_def]
  · rw [ConnForm.pureGauge_phiPart, partialPhi_def, (ODE.hasDerivAt_wronskianMatrix Ψ p.2).deriv,
      ← Matrix.mul_assoc, coe_inv_mul_coe, Matrix.one_mul]; fin_cases i <;> fin_cases j <;> simp
private lemma hasDerivAt_hillGaugeField_rho {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ (hillGaugeField Ψ (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ))
      ((ODE.wronskianMatrix Ψ p.2 : Matrix (Fin 2) (Fin 2) ℝ) *
        (fgScaleMat p.1 : Matrix (Fin 2) (Fin 2) ℝ) * mat2U (1 / 2) 0 0 (-1 / 2)) p.1 := by
  have hd : HasDerivAt (fun r ↦ (fgScaleMat r : Matrix (Fin 2) (Fin 2) ℝ))
      ((fgScaleMat p.1 : Matrix (Fin 2) (Fin 2) ℝ) * mat2U (1 / 2) 0 0 (-1 / 2)) p.1 := by
    rw [show (fun r ↦ (fgScaleMat r : Matrix (Fin 2) (Fin 2) ℝ)) = fun r ↦
        Real.exp (r / 2) • mat2U 1 0 0 0 + Real.exp (-(r / 2)) • mat2U 0 0 0 1 from
      funext fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp]
    refine ((((hasDerivAt_id' p.1).div_const 2).exp.smul_const (mat2U 1 0 0 0)).add
      ((((hasDerivAt_id' p.1).div_const 2).neg.exp).smul_const (mat2U 0 0 0 1))).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  simp only [hillGaugeField_def, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  exact hd.const_mul _
private lemma hasDerivAt_hillGaugeField_phi {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    HasDerivAt (fun φ ↦ (hillGaugeField Ψ (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ))
      ((ODE.wronskianMatrix Ψ p.2 : Matrix (Fin 2) (Fin 2) ℝ) * mat2U 0 (-L p.2) 1 0 *
        (fgScaleMat p.1 : Matrix (Fin 2) (Fin 2) ℝ)) p.2 := by
  simp only [hillGaugeField_def, Matrix.SpecialLinearGroup.coe_mul]
  exact (ODE.hasDerivAt_wronskianMatrix Ψ p.2).mul_const _
private lemma fgScaleMat_conj_a0 (L ρ : ℝ) :
    (((fgScaleMat ρ)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * mat2U 0 (-L) 1 0 *
        (fgScaleMat ρ : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2U 0 (-L * Real.exp (-ρ)) (Real.exp ρ) 0 := by
  rw [fgScaleMat_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp only [
    Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, fgScaleMat_00, fgScaleMat_01,
    fgScaleMat_10, fgScaleMat_11, mat2U_00, mat2U_01, mat2U_10, mat2U_11, mul_zero, zero_mul,
    add_zero, zero_add, mul_one]
  · rw [mul_neg, neg_mul, neg_mul, mul_right_comm, ← Real.exp_add, mul_comm _ L,
      show -ρ / 2 + -(ρ / 2) = -ρ by ring]
  · rw [← Real.exp_add, show -(-ρ / 2) + ρ / 2 = ρ by ring]
/-- Pure-gauge identity $g_\Psi^{-1} dg_\Psi = A(L)$ for the bulk Hill gauge field (eq. (3.15)).
-/
theorem pureGauge_hillGaugeField {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    ConnForm.pureGauge (hillGaugeField Ψ) = fgConn L := by
  ext p i j
  · rw [ConnForm.pureGauge_rhoPart, partialRho_def, (hasDerivAt_hillGaugeField_rho Ψ p).deriv,
      ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, ← hillGaugeField_def,
      coe_inv_mul_coe, Matrix.one_mul]; fin_cases i <;> fin_cases j <;> simp
  · rw [ConnForm.pureGauge_phiPart, partialPhi_def, (hasDerivAt_hillGaugeField_phi Ψ p).deriv,
      hillGaugeField_def, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc ((ODE.wronskianMatrix Ψ p.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.mul_assoc (((fgScaleMat p.1)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ),
      ← Matrix.mul_assoc (((ODE.wronskianMatrix Ψ p.2)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ),
      coe_inv_mul_coe, Matrix.one_mul, ← Matrix.mul_assoc, fgScaleMat_conj_a0]
    fin_cases i <;> fin_cases j <;> simp
/-- Left-equivariance of `hillGaugeField` under $\mathrm{SL}(2, \mathbb{R})$ change of basis. -/
theorem hillGaugeField_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField (S • Ψ) p = S * hillGaugeField Ψ p := by
  rw [hillGaugeField_def, hillGaugeField_def, ODE.wronskianMatrix_smul, mul_assoc]
/-- Monodromy law $g_\Psi(\rho, \varphi + 2\pi) = M_\Psi g_\Psi(\rho, \varphi)$ (eq. (3.17)). -/
theorem hillGaugeField_add_period {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (p : ℝ × ℝ) :
    hillGaugeField Ψ (p.1, p.2 + 2 * Real.pi) =
      Ψ.monodromyMatrix (2 * Real.pi) * hillGaugeField Ψ p := by
  rw [hillGaugeField_def, hillGaugeField_def, ODE.wronskianMatrix_add_period Ψ hper, mul_assoc]
/-- Holonomy of $g_\Psi$ around $[0, 2\pi]$ via the monodromy matrix (eqs. (3.20)–(3.22)). -/
theorem holonomy_hillGaugeField_eq {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (ρ : ℝ) :
    (hillGaugeField Ψ (ρ, 0))⁻¹ * hillGaugeField Ψ (ρ, 2 * Real.pi) = (fgScaleMat ρ)⁻¹ *
      ((ODE.wronskianMatrix Ψ 0)⁻¹ * Ψ.monodromyMatrix (2 * Real.pi) * ODE.wronskianMatrix Ψ 0) *
      fgScaleMat ρ := by
  simp only [hillGaugeField_def, _root_.mul_inv_rev, mul_assoc]
  rw [← mul_assoc (ODE.wronskianMatrix Ψ 0)⁻¹ (ODE.wronskianMatrix Ψ (2 * Real.pi)),
    ODE.inv_wronskianMatrix_zero_mul_eq_conj_monodromyMatrix]; simp only [mul_assoc]
/-- Loop ratio for the canonical Hill basis equals `holonomyRho L hL ρ` (eq. (3.22)). -/
theorem holonomy_canonicalHillBasis_eq (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (ρ : ℝ) :
    (hillGaugeField (ODE.canonicalHillBasis L hL) (ρ, 0))⁻¹ *
        hillGaugeField (ODE.canonicalHillBasis L hL) (ρ, 2 * Real.pi) = holonomyRho L hL ρ := by
  rw [holonomy_hillGaugeField_eq, ODE.wronskianMatrix_canonicalHillBasis_zero, inv_one, one_mul,
    mul_one, holonomyRho_def, holonomyA0_def]
private lemma isConj_holonomyRho_holonomyA0 {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (ρ : ℝ) :
    IsConj (holonomyRho L hL ρ) (holonomyA0 L hL) := by
  rw [holonomyRho_def, isConj_iff]; exact ⟨(Group.isUnit (fgScaleMat ρ)).unit, by dsimp; group⟩
/-- Conjugacy between `holonomyRho L hL ρ` and `Ψ.monodromyMatrix (2 * Real.pi)` (eq. (3.23)). -/
theorem isConj_holonomyRho_monodromyMatrix {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (Ψ : ODE.HillBasis L) (ρ : ℝ) :
    IsConj (holonomyRho L hL ρ) (Ψ.monodromyMatrix (2 * Real.pi)) :=
  (isConj_holonomyRho_holonomyA0 hL ρ).trans <| by
    rw [holonomyA0_def]
    exact ODE.HillBasis.isConj_monodromyMatrix (ODE.canonicalHillBasis L hL) Ψ (2 * Real.pi)
/-! ### 2. Uniformisation Map from Flat Connections (§3.2) -/
/-- Fractional linear action `swapConj M • z = (M₁₀ + M₁₁ z) / (M₀₀ + M₀₁ z)` (eq. (3.26)). -/
theorem coe_swapConj_smul (M : SL(2, ℝ)) (z : UpperHalfPlane) :
    ((SpecialLinearGroup.swapConj M • z : UpperHalfPlane) : ℂ) =
      (M 1 0 + M 1 1 * (z : ℂ)) / (M 0 0 + M 0 1 * (z : ℂ)) := by
  rw [← SpecialLinearGroup.mapGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, mapGL_swapConj_apply, mat2U_00, mat2U_01,
    mat2U_10, mat2U_11]; ring
/-- Squared modulus of the uniformisation map denominator $e^\rho \psi_1 + i \psi_1'$. -/
theorem uniformisationMap_denom_normSq {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    Complex.normSq ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) =
      Real.exp (2 * p.1) * Ψ.ψ₁ p.2 ^ 2 + deriv Ψ.ψ₁ p.2 ^ 2 := by
  rw [← Complex.ofReal_mul, complex_ofReal_add_I_mul, Complex.normSq_mk, ← sq, ← sq, mul_pow, sq,
    ← Real.exp_add, two_mul]
/-- The denominator $e^\rho \psi_1(\varphi) + i \psi_1'(\varphi)$ never vanishes. -/
theorem uniformisationMap_denom_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    (Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2 ≠ 0 := by
  intro h
  have hns : Real.exp (2 * p.1) * Ψ.ψ₁ p.2 ^ 2 + deriv Ψ.ψ₁ p.2 ^ 2 = 0 := by
    rw [← uniformisationMap_denom_normSq, h, map_zero]
  rcases (add_eq_zero_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (sq_nonneg _)).mp hns with ⟨h1, h2⟩
  have hw := Ψ.wronskian_eq_one p.2
  rw [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero _)),
    eq_zero_of_pow_eq_zero h2] at hw; norm_num at hw

/-- Explicit complex formula for `uniformisationMap` (eq. (3.29)). -/
theorem coe_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    ((uniformisationMap Ψ p : UpperHalfPlane) : ℂ) =
      (Real.exp p.1 * Ψ.ψ₂ p.2 + Complex.I * deriv Ψ.ψ₂ p.2) /
        (Real.exp p.1 * Ψ.ψ₁ p.2 + Complex.I * deriv Ψ.ψ₁ p.2) := by
  rw [uniformisationMap_def, coe_swapConj_smul]
  simp only [hillGaugeField_00, hillGaugeField_01, hillGaugeField_10, hillGaugeField_11,
    UpperHalfPlane.coe_I]
  have h1 : (Real.exp (p.1 / 2) : ℂ) * Real.exp (p.1 / 2) = Real.exp p.1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  have hmul : ∀ a b : ℂ, (Real.exp (p.1 / 2) : ℂ) * ((Real.exp (p.1 / 2) : ℂ) * a +
      ((Real.exp (-(p.1 / 2)) : ℂ) * b) * Complex.I) = Real.exp p.1 * a + Complex.I * b :=
    fun a b ↦ by linear_combination a * h1 + Complex.I * b * ofReal_exp_mul_exp_neg (p.1 / 2)
  rw [← mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (p.1 / 2)))]
  simp only [Complex.ofReal_mul, hmul]

/-- Parabolic cusp basis $(\sqrt{2\pi}, \varphi / \sqrt{2\pi})$ for $L_{+,0}=0$ (eq. (3.31)). -/
noncomputable def parabolicCuspBasis : ODE.HillBasis (fun _ ↦ 0) where
  ψ₁ _ := Real.sqrt (2 * Real.pi)
  ψ₂ φ := φ / Real.sqrt (2 * Real.pi)
  contDiff_ψ₁ := contDiff_const
  contDiff_ψ₂ := contDiff_id.div_const _
  hill_ψ₁ _ := by simp [iteratedDeriv_succ]
  hill_ψ₂ _ := by simp [iteratedDeriv_succ, iteratedDeriv_zero, div_eq_mul_inv]
  wronskian_eq_one φ := by
    rw [deriv_const, zero_mul, sub_zero, show deriv (fun x : ℝ ↦ x / Real.sqrt (2 * Real.pi)) φ =
      1 / Real.sqrt (2 * Real.pi) by simp]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi)]
@[simp] theorem parabolicCuspBasis_ψ₁ (φ : ℝ) :
    parabolicCuspBasis.ψ₁ φ = Real.sqrt (2 * Real.pi) := by rfl
@[simp] theorem parabolicCuspBasis_ψ₂ (φ : ℝ) :
    parabolicCuspBasis.ψ₂ φ = φ / Real.sqrt (2 * Real.pi) := by rfl

/-- Explicit uniformisation map for the parabolic cusp $L_{+,0} = 0$ (eq. (3.31)). -/
theorem coe_uniformisationMap_parabolicCuspBasis (ρ φ : ℝ) :
    ((uniformisationMap parabolicCuspBasis (ρ, φ) : UpperHalfPlane) : ℂ) =
      (1 / (2 * Real.pi)) * (φ + Complex.I * Real.exp (-ρ)) := by
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [coe_uniformisationMap, funext parabolicCuspBasis_ψ₁, funext parabolicCuspBasis_ψ₂,
    deriv_const, show deriv (fun x : ℝ ↦ x / Real.sqrt (2 * Real.pi)) (ρ, φ).2 =
      1 / Real.sqrt (2 * Real.pi) by simp, Real.exp_neg]
  dsimp only; simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_one]
  field_simp [Complex.ofReal_ne_zero.mpr hsq, Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero ρ),
    Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_mul,
    Complex.ofReal_ofNat]; ring

/-- Reflection $P(z)=-\bar z$ acts on `parabolicCuspBasis` by $\varphi\mapsto-\varphi$ (3.32). -/
theorem uhpReflection_uniformisationMap_parabolicCuspBasis (ρ φ : ℝ) :
    uhpReflection (uniformisationMap parabolicCuspBasis (ρ, φ)) =
      uniformisationMap parabolicCuspBasis (ρ, -φ) := by
  apply UpperHalfPlane.ext
  rw [show (uhpReflection (uniformisationMap parabolicCuspBasis (ρ, φ)) : ℂ) =
      -conj ((uniformisationMap parabolicCuspBasis (ρ, φ) : UpperHalfPlane) : ℂ) from
    Complex.ext (by simp) (by simp),
    coe_uniformisationMap_parabolicCuspBasis, coe_uniformisationMap_parabolicCuspBasis]
  simp only [map_mul, map_div₀, map_one, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]; ring

/-! ### 3. Local Properties of the Uniformisation Map and Jacobian Erratum (§3.3) -/

/-- Imaginary part of the uniformisation map $\mathrm{Im}(z_L(\rho, \varphi))$ (eq. (3.33)). -/
theorem im_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    (uniformisationMap Ψ p).im =
      Real.exp p.1 / (Real.exp (2 * p.1) * Ψ.ψ₁ p.2 ^ 2 + deriv Ψ.ψ₁ p.2 ^ 2) := by
  change ((uniformisationMap Ψ p : UpperHalfPlane) : ℂ).im = _
  rw [coe_uniformisationMap, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    complex_ofReal_add_I_mul, complex_ofReal_add_I_mul, Complex.div_im, Complex.normSq_mk,
    ← sub_div]
  congr 1
  · linear_combination Real.exp p.1 * Ψ.wronskian_eq_one p.2
  · rw [← sq, ← sq, mul_pow, sq, ← Real.exp_add, two_mul]
private lemma hasDerivAt_coe_uniformisationMap_rho {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (p : ℝ × ℝ) :
    HasDerivAt (fun r ↦ ((uniformisationMap Ψ (r, p.2) : UpperHalfPlane) : ℂ))
      (-(Complex.I * Real.exp p.1) /
        ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2) p.1 := by
  simp only [fun r ↦ coe_uniformisationMap Ψ (r, p.2)]
  have hexp := (Real.hasDerivAt_exp p.1).ofReal_comp
  refine (((hexp.mul_const (Ψ.ψ₂ p.2 : ℂ)).add_const _).fun_div ((hexp.mul_const
    (Ψ.ψ₁ p.2 : ℂ)).add_const _) (uniformisationMap_denom_ne_zero Ψ p)).congr_deriv ?_
  have hw : (Ψ.ψ₁ p.2 : ℂ) * deriv Ψ.ψ₂ p.2 - deriv Ψ.ψ₁ p.2 * Ψ.ψ₂ p.2 = 1 := by
    exact_mod_cast Ψ.wronskian_eq_one p.2
  linear_combination -Complex.I * Real.exp p.1 * hw /
    ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2
private lemma hasDerivAt_coe_uniformisationMap_phi {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (p : ℝ × ℝ) :
    HasDerivAt (fun φ ↦ ((uniformisationMap Ψ (p.1, φ) : UpperHalfPlane) : ℂ))
      (((Real.exp (2 * p.1) - L p.2 : ℝ) : ℂ) /
        ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2) p.2 := by
  simp only [fun φ ↦ coe_uniformisationMap Ψ (p.1, φ)]
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun φ ↦ (Real.exp p.1 : ℂ) * f φ + Complex.I * deriv f φ)
        ((Real.exp p.1 : ℂ) * deriv f p.2 + Complex.I * iteratedDeriv 2 f p.2) p.2 := fun hf ↦
    ((hasDerivAt_infty hf p.2).ofReal_comp.const_mul _).fun_add
      ((hasDerivAt_deriv_infty hf p.2).ofReal_comp.const_mul Complex.I)
  refine ((hd Ψ.contDiff_ψ₂).fun_div (hd Ψ.contDiff_ψ₁)
    (uniformisationMap_denom_ne_zero Ψ p)).congr_deriv ?_
  have hw : (Ψ.ψ₁ p.2 : ℂ) * deriv Ψ.ψ₂ p.2 - deriv Ψ.ψ₁ p.2 * Ψ.ψ₂ p.2 = 1 := by
    exact_mod_cast Ψ.wronskian_eq_one p.2
  have hh : ∀ f : ℝ → ℝ, iteratedDeriv 2 f p.2 = -L p.2 * f p.2 →
      ((iteratedDeriv 2 f p.2 : ℝ) : ℂ) = -(L p.2 : ℂ) * f p.2 := fun _ h ↦ by exact_mod_cast h
  rw [hh Ψ.ψ₁ (by linarith [Ψ.hill_ψ₁ p.2]), hh Ψ.ψ₂ (by linarith [Ψ.hill_ψ₂ p.2]),
    Complex.ofReal_sub, show (Real.exp (2 * p.1) : ℂ) = (Real.exp p.1 : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, sq, ← Real.exp_add, two_mul]]
  congr 1; rw [← mul_one ((Real.exp p.1 : ℂ) ^ 2 - L p.2), ← hw]
  ring_nf; simp [Complex.I_sq]; ring

/-- Smoothness ($C^\infty$) of the uniformisation map as a map $\mathbb{R}^2 \to \mathbb{C}$. -/
theorem contDiff_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((uniformisationMap Ψ p : UpperHalfPlane) : ℂ)) := by
  rw [funext (coe_uniformisationMap Ψ)]
  have hc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.2 : ℂ)) :=
    fun f hf ↦ by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp hf).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.exp p.1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).comp contDiff_fst
  have hd := ((h1.mul (hc _ Ψ.contDiff_ψ₂)).add ((contDiff_const (c := Complex.I)).mul
      (hc _ (contDiff_deriv_infty Ψ.contDiff_ψ₂)))).mul
    (((h1.mul (hc _ Ψ.contDiff_ψ₁)).add ((contDiff_const (c := Complex.I)).mul
      (hc _ (contDiff_deriv_infty Ψ.contDiff_ψ₁)))).inv (uniformisationMap_denom_ne_zero Ψ))
  convert hd using 1; ext p; exact div_eq_mul_inv _ _

/-- Radial partial derivative $\partial_\rho z_L$ (eq. (3.34)). -/
theorem partialRho_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    partialRho (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p =
      -(Complex.I * Real.exp p.1) /
        ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2 := by
  rw [partialRho_def, (hasDerivAt_coe_uniformisationMap_rho Ψ p).deriv]

/-- Angular partial derivative $\partial_\varphi z_L$ (eq. (3.34)). -/
theorem partialPhi_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    partialPhi (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p =
      ((Real.exp (2 * p.1) - L p.2 : ℝ) : ℂ) /
        ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2 := by
  rw [partialPhi_def, (hasDerivAt_coe_uniformisationMap_phi Ψ p).deriv]

/-- Pullback of the Poincaré metric $ds^2_{\mathbb{H}} = dz\, d\bar z / \mathrm{Im}(z)^2$. -/
noncomputable def uhpMetricPullback (z : ℝ × ℝ → UpperHalfPlane) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let dz : Fin 2 → ℂ := ![partialRho (fun q ↦ (z q : ℂ)) p, partialPhi (fun q ↦ (z q : ℂ)) p]
  Matrix.of fun i j : Fin 2 ↦ (dz i * conj (dz j)).re / (z p).im ^ 2
theorem uhpMetricPullback_def (z : ℝ × ℝ → UpperHalfPlane) (p : ℝ × ℝ) :
    uhpMetricPullback z p =
      let dz : Fin 2 → ℂ := ![partialRho (fun q ↦ (z q : ℂ)) p, partialPhi (fun q ↦ (z q : ℂ)) p]
      Matrix.of fun i j : Fin 2 ↦ (dz i * conj (dz j)).re / (z p).im ^ 2 := by rfl
@[simp] theorem uhpMetricPullback_apply (z : ℝ × ℝ → UpperHalfPlane) (p : ℝ × ℝ) (i j : Fin 2) :
    uhpMetricPullback z p i j =
      (![partialRho (fun q ↦ (z q : ℂ)) p, partialPhi (fun q ↦ (z q : ℂ)) p] i *
        conj (![partialRho (fun q ↦ (z q : ℂ)) p, partialPhi (fun q ↦ (z q : ℂ)) p] j)).re /
        (z p).im ^ 2 := by rfl

/-- Pullback of Poincaré metric by `uniformisationMap Ψ` is $ds^2(L)$ (eqs. (3.34)–(3.36)). -/
theorem uniformisationMap_pullback_uhpMetric {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    uhpMetricPullback (uniformisationMap Ψ) p = fgMetricTensor L p := by
  set D : ℂ := (Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2
  have hN : 0 < Complex.normSq D := Complex.normSq_pos.mpr (uniformisationMap_denom_ne_zero Ψ p)
  have him : (uniformisationMap Ψ p).im = Real.exp p.1 / Complex.normSq D := by
    rw [im_uniformisationMap, uniformisationMap_denom_normSq]
  have hdiv : ∀ a b d : ℂ, (a / d ^ 2) * conj (b / d ^ 2) =
      a * conj b / ((Complex.normSq d ^ 2 : ℝ) : ℂ) := fun a b d ↦ by
    rw [map_div₀, div_mul_div_comm, map_pow, ← mul_pow, Complex.mul_conj, Complex.ofReal_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [uhpMetricPullback_apply,
    partialRho_uniformisationMap, partialPhi_uniformisationMap, him, Fin.zero_eta, Fin.mk_one,
    cons_val_zero, cons_val_one, cons_val_fin_one, hdiv] <;>
    rw [← show D = (Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2 from rfl]
  · have hnum : -(Complex.I * Real.exp p.1) * conj (-(Complex.I * Real.exp p.1)) =
        ((Real.exp p.1 ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_pow]
      linear_combination -(Real.exp p.1 : ℂ) ^ 2 * Complex.I_sq
    rw [hnum, ← Complex.ofReal_div, Complex.ofReal_re, fgMetricTensor_00]; field_simp
  · rw [show -(Complex.I * Real.exp p.1) * conj ((Real.exp (2 * p.1) - L p.2 : ℝ) : ℂ) =
        Complex.I * ((-Real.exp p.1 * (Real.exp (2 * p.1) - L p.2) : ℝ) : ℂ) by
      rw [Complex.conj_ofReal]; push_cast; ring, re_I_mul_ofReal_div, zero_div, fgMetricTensor_01]
  · rw [show ((Real.exp (2 * p.1) - L p.2 : ℝ) : ℂ) * conj (-(Complex.I * Real.exp p.1)) =
        Complex.I * ((Real.exp p.1 * (Real.exp (2 * p.1) - L p.2) : ℝ) : ℂ) by
      rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring,
      re_I_mul_ofReal_div, zero_div, fgMetricTensor_10]
  · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re,
      fgMetricTensor_11, fgMetricGφφ_def, show Real.exp (2 * p.1) = Real.exp p.1 * Real.exp p.1 by
        rw [← Real.exp_add, two_mul], Real.exp_neg]; field_simp

/-- Change-of-basis covariance of `uniformisationMap` (eq. (3.37)). -/
theorem uniformisationMap_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    uniformisationMap (S • Ψ) p = SpecialLinearGroup.swapConj S • uniformisationMap Ψ p := by
  rw [uniformisationMap_def, uniformisationMap_def, hillGaugeField_smul, map_mul, mul_smul]
private lemma partialRho_conj_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    partialRho (fun q ↦ conj ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p =
      conj (partialRho (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p) := by
  rw [partialRho_def, partialRho_def, (hasDerivAt_coe_uniformisationMap_rho Ψ p).deriv,
    deriv_conj_hasDerivAt (hasDerivAt_coe_uniformisationMap_rho Ψ p)]
private lemma partialPhi_conj_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    partialPhi (fun q ↦ conj ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p =
      conj (partialPhi (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p) := by
  rw [partialPhi_def, partialPhi_def, (hasDerivAt_coe_uniformisationMap_phi Ψ p).deriv,
    deriv_conj_hasDerivAt (hasDerivAt_coe_uniformisationMap_phi Ψ p)]

/-- Corrected complex Jacobian determinant of $(z_L, \bar z_L)$ (repairing eq. (3.40)). -/
theorem jacobianDet_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    let z : ℝ × ℝ → ℂ := fun q ↦ (uniformisationMap Ψ q : ℂ)
    partialRho z p * partialPhi (fun q ↦ conj (z q)) p -
        partialPhi z p * partialRho (fun q ↦ conj (z q)) p =
      -2 * Complex.I * Real.exp p.1 * (Real.exp (2 * p.1) - L p.2) /
        ((‖(Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2‖ ^ 4 : ℝ) : ℂ) := by
  dsimp only; have hD := uniformisationMap_denom_ne_zero Ψ p
  rw [partialRho_conj_uniformisationMap, partialPhi_conj_uniformisationMap,
    partialRho_uniformisationMap, partialPhi_uniformisationMap,
    show ((‖(Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2‖ ^ 4 : ℝ) : ℂ) =
      ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2 *
        conj ((Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
        ← Complex.mul_conj]; ring]
  simp only [map_div₀, map_neg, map_sub, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_sub]
  field_simp [pow_ne_zero 2 hD, pow_ne_zero 2 (star_ne_zero.mpr hD)]; ring
private lemma denom_norm_pow4_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    ((‖(Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr
    (uniformisationMap_denom_ne_zero Ψ p)))

/-- The uniformisation map Jacobian determinant vanishes iff $e^{2\rho} = L(\varphi)$. -/
theorem jacobianDet_uniformisationMap_eq_zero_iff {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    let z : ℝ × ℝ → ℂ := fun q ↦ (uniformisationMap Ψ q : ℂ)
    partialRho z p * partialPhi (fun q ↦ conj (z q)) p -
        partialPhi z p * partialRho (fun q ↦ conj (z q)) p = 0 ↔
      Real.exp (2 * p.1) = L p.2 := by
  dsimp only; rw [jacobianDet_uniformisationMap Ψ p, div_eq_zero_iff,
    or_iff_left (denom_norm_pow4_ne_zero Ψ p), mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [show (-2 : ℂ) ≠ 0 by norm_num, Complex.I_ne_zero,
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero p.1), false_or]
  rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero, sub_eq_zero]

/-- **Erratum counterexample for §3.3 eq. (3.40)**: at `ODE.freeHillBasis`, $p = (1, 0)$, the
true Jacobian is $-2 i e^{-1}$, whereas literal eq. (3.40) yields $-2 i e^{-2}$. -/
theorem erratum_eq_3_40_counterexample :
    let z : ℝ × ℝ → ℂ := fun q ↦ (uniformisationMap ODE.freeHillBasis q : ℂ)
    let p : ℝ × ℝ := (1, 0)
    partialRho z p * partialPhi (fun q ↦ conj (z q)) p -
        partialPhi z p * partialRho (fun q ↦ conj (z q)) p ≠
      -2 * Complex.I * ((Real.exp (2 * p.1) - 0 : ℝ) : ℂ) /
        ((‖(Real.exp p.1 * ODE.freeHillBasis.ψ₁ p.2 : ℂ) +
          Complex.I * deriv ODE.freeHillBasis.ψ₁ p.2‖ ^ 4 : ℝ) : ℂ) := by
  dsimp only; rw [jacobianDet_uniformisationMap]; dsimp only; intro h
  have h1 : (-2 * Complex.I * (Real.exp 1 : ℂ)) * (Real.exp 2 : ℂ) =
      (-2 * Complex.I) * (Real.exp 2 : ℂ) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_zero, sub_zero, mul_one,
      show (2 : ℝ) * 1 = 2 from by norm_num] using
      (div_left_inj₀ (denom_norm_pow4_ne_zero ODE.freeHillBasis (1, 0))).mp h
  have h2 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 2)) h1
  exact (Real.one_lt_exp_iff.mpr one_pos).ne' (Complex.ofReal_injective <| by
    simpa only [Complex.ofReal_one] using mul_left_cancel₀
      (mul_ne_zero (by norm_num) Complex.I_ne_zero) (h2.trans (mul_one _).symm))

/-- Negation of the literal universal Jacobian formula eq. (3.40) (`main.tex:1965`). -/
theorem not_eq_3_40_jacobianDet :
    ¬ ∀ {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ),
      let z : ℝ × ℝ → ℂ := fun q ↦ (uniformisationMap Ψ q : ℂ)
      partialRho z p * partialPhi (fun q ↦ conj (z q)) p -
          partialPhi z p * partialRho (fun q ↦ conj (z q)) p =
        -2 * Complex.I * ((Real.exp (2 * p.1) - L p.2 : ℝ) : ℂ) /
          ((‖(Real.exp p.1 * Ψ.ψ₁ p.2 : ℂ) + Complex.I * deriv Ψ.ψ₁ p.2‖ ^ 4 : ℝ) : ℂ) :=
  fun h ↦ erratum_eq_3_40_counterexample (h ODE.freeHillBasis (1, 0))
private lemma partialRho_eq_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialRho g p = fderiv ℝ g p (1, 0) := by
  have hp : HasDerivAt (fun r : ℝ ↦ (r, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  rw [partialRho_def]; exact (hg.hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
private lemma partialPhi_eq_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    partialPhi g p = fderiv ℝ g p (0, 1) := by
  have hp : HasDerivAt (fun φ : ℝ ↦ (p.1, φ)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  rw [partialPhi_def]; exact (hg.hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
private lemma fderiv_coe_uniformisationMap_basis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p (1, 0) =
      partialRho (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p ∧
    fderiv ℝ (fun q : ℝ × ℝ ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p (0, 1) =
      partialPhi (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p :=
  have hd := ((contDiff_uniformisationMap Ψ).differentiable (by simp)).differentiableAt (x := p)
  ⟨(partialRho_eq_fderiv hd).symm, (partialPhi_eq_fderiv hd).symm⟩
private noncomputable def linearEquivOfDetNeZero (F : (ℝ × ℝ) →L[ℝ] ℂ)
    (hdet : (F (1, 0)).re * (F (0, 1)).im - (F (1, 0)).im * (F (0, 1)).re ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] ℂ :=
  let u := F (1, 0); let v := F (0, 1); let detR := u.re * v.im - u.im * v.re
  let invL : ℂ →L[ℝ] (ℝ × ℝ) :=
    ((detR⁻¹ : ℝ) • (v.im • Complex.reCLM - v.re • Complex.imCLM)).prod
      ((detR⁻¹ : ℝ) • ((-u.im) • Complex.reCLM + u.re • Complex.imCLM))
  have hF : ∀ x : ℝ × ℝ, F x = x.1 • u + x.2 • v := fun x ↦ by
    conv_lhs => rw [show x = x.1 • (1, (0 : ℝ)) + x.2 • ((0 : ℝ), 1) by ext <;> simp,
      map_add, map_smul, map_smul]
  have hinv : ∀ w : ℂ, invL w = (detR⁻¹ * (v.im * w.re - v.re * w.im),
      detR⁻¹ * (-u.im * w.re + u.re * w.im)) := fun _ ↦ by
    ext <;> simp [invL, smul_eq_mul]; ring
  have hi : detR⁻¹ * (u.re * v.im - u.im * v.re) = 1 := inv_mul_cancel₀ hdet
  have hL : Function.LeftInverse invL F := fun x ↦ by
    rw [hF, hinv]; ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im] <;> first | linear_combination x.1 * hi | linear_combination x.2 * hi
  have hR : Function.RightInverse invL F := fun w ↦ by
    rw [hinv, hF]; apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im] <;>
      first | linear_combination w.re * hi | linear_combination w.im * hi
  ContinuousLinearEquiv.equivOfInverse F invL hL hR

/-- Invertible derivative $\mathbb{R}^2 \simeq_L \mathbb{C}$ when $e^{2\rho}\ne L$ (3.40). -/
theorem hasStrictFDerivAt_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {p : ℝ × ℝ}
    (hreg : Real.exp (2 * p.1) ≠ L p.2) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasStrictFDerivAt (fun q : ℝ × ℝ ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ))
        e.toContinuousLinearMap p := by
  set F : (ℝ × ℝ) →L[ℝ] ℂ :=
    fderiv ℝ (fun q : ℝ × ℝ ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) p
  obtain ⟨hF1, hF2⟩ := fderiv_coe_uniformisationMap_basis Ψ p
  have hdetR : (F (1, 0)).re * (F (0, 1)).im - (F (1, 0)).im * (F (0, 1)).re ≠ 0 := by
    intro h0; apply (jacobianDet_uniformisationMap_eq_zero_iff Ψ p).not.mpr hreg
    rw [partialRho_conj_uniformisationMap, partialPhi_conj_uniformisationMap, ← hF1, ← hF2]
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] <;>
      linarith
  exact ⟨linearEquivOfDetNeZero F hdetR,
    (contDiff_uniformisationMap Ψ).hasStrictFDerivAt (by simp) (x := p)⟩

/-- Local diffeomorphism of `uniformisationMap Ψ` where $e^{2\rho}\neq L(\varphi)$ (3.39). -/
theorem localDiffeo_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {p : ℝ × ℝ}
    (hreg : Real.exp (2 * p.1) ≠ L p.2) :
    ∃ U : Set (ℝ × ℝ), p ∈ U ∧ IsOpen U ∧
      IsOpen (uniformisationMap Ψ '' U) ∧ Set.InjOn (uniformisationMap Ψ) U := by
  obtain ⟨e, he⟩ := hasStrictFDerivAt_uniformisationMap Ψ hreg
  let φ := @HasStrictFDerivAt.toOpenPartialHomeomorph ℝ _ _ _ _ _ _ _
    (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) e p _ he
  refine ⟨φ.source, he.mem_toOpenPartialHomeomorph_source, φ.open_source,
    isOpen_induced_iff.mpr ⟨φ.target, φ.open_target, by
      ext w; simp only [mem_preimage, mem_image]
      exact ⟨fun hw ↦ let ⟨q, hq, hqw⟩ := φ.surjOn hw; ⟨q, hq, UpperHalfPlane.ext hqw⟩,
        fun ⟨_, hq, hqw⟩ ↦ hqw ▸ φ.map_source hq⟩⟩,
    fun _ hq₁ _ hq₂ hq ↦ φ.injOn hq₁ hq₂ (congrArg UpperHalfPlane.coe hq)⟩

/-- Monodromy $z_L(\rho, \varphi + 2\pi) = M_\Psi \cdot z_L(\rho, \varphi)$ (eq. (3.41)). -/
theorem uniformisationMap_add_period {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (p : ℝ × ℝ) :
    uniformisationMap Ψ (p.1, p.2 + 2 * Real.pi) =
      SpecialLinearGroup.swapConj (Ψ.monodromyMatrix (2 * Real.pi)) •
        uniformisationMap Ψ p := by
  rw [uniformisationMap_def, uniformisationMap_def, hillGaugeField_add_period Ψ hper, map_mul,
    mul_smul]
private lemma tendsto_ofReal_add_I_mul_exp_neg (a b : ℝ) :
    Tendsto (fun ρ ↦ (a : ℂ) + Complex.I * b * Real.exp (-ρ)) atTop (𝓝 (a : ℂ)) := by
  simpa using (tendsto_const_nhds (x := (a : ℂ))).add ((tendsto_const_nhds
    (x := Complex.I * b)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    Real.tendsto_exp_neg_atTop_nhds_zero))
private lemma coe_uniformisationMap_div_exp {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (ρ φ : ℝ) :
    ((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) =
      ((Ψ.ψ₂ φ : ℂ) + Complex.I * deriv Ψ.ψ₂ φ * Real.exp (-ρ)) /
        ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ)) := by
  rw [coe_uniformisationMap, ← mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-ρ)))]
  have hexp : (Real.exp (-ρ) : ℂ) * Real.exp ρ = 1 := by rw [mul_comm, ofReal_exp_mul_exp_neg]
  congr 1 <;> · rw [mul_add, ← mul_assoc, hexp, one_mul, mul_comm (Real.exp (-ρ) : ℂ) _]

/-- Boundary limit $\lim_{\rho\to\infty} z_L(\rho,\varphi) = F_\Psi(\varphi)$ (eq. (3.44)). -/
theorem tendsto_uniformisationMap_atTop_of_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    Tendsto (fun ρ ↦ ((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ)) atTop
      (𝓝 (hillPrepotentialReal Ψ φ : ℂ)) := by
  rw [funext fun ρ ↦ coe_uniformisationMap_div_exp Ψ ρ φ, hillPrepotentialReal_def,
    Complex.ofReal_div]
  exact (tendsto_ofReal_add_I_mul_exp_neg _ _).div (tendsto_ofReal_add_I_mul_exp_neg _ _)
    (Complex.ofReal_ne_zero.mpr hψ₁)

/-- First-order asymptotic $\lim_{\rho \to \infty} e^\rho (z_L(\rho, \varphi) - F_\Psi(\varphi))
= i F_\Psi'(\varphi)$ away from zeros of $\psi_1$ (eq. (3.42)). -/
theorem tendsto_exp_mul_sub_hillPrepotentialReal {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    Tendsto (fun ρ ↦ (Real.exp ρ : ℂ) *
        (((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) - hillPrepotentialReal Ψ φ))
      atTop (𝓝 (Complex.I * deriv (hillPrepotentialReal Ψ) φ)) := by
  have hψc : (Ψ.ψ₁ φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ₁
  have hfun : (fun ρ ↦ (Real.exp ρ : ℂ) * (((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) -
      hillPrepotentialReal Ψ φ)) = fun ρ ↦ Complex.I /
        ((Ψ.ψ₁ φ : ℂ) * ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ))) := by
    ext ρ; rw [coe_uniformisationMap_div_exp, hillPrepotentialReal_def, Complex.ofReal_div]
    have hden : (Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ) ≠ 0 := fun h0 ↦
      uniformisationMap_denom_ne_zero Ψ (ρ, φ) <| by
        linear_combination congrArg ((Real.exp ρ : ℂ) * ·) h0 -
          Complex.I * (deriv Ψ.ψ₁ φ : ℝ) * ofReal_exp_mul_exp_neg ρ
    have hw : (Ψ.ψ₁ φ : ℂ) * deriv Ψ.ψ₂ φ - deriv Ψ.ψ₁ φ * Ψ.ψ₂ φ = 1 := by
      exact_mod_cast Ψ.wronskian_eq_one φ
    rw [div_sub_div _ _ hden hψc, show ((Ψ.ψ₂ φ : ℂ) + Complex.I * deriv Ψ.ψ₂ φ * Real.exp (-ρ)) *
        Ψ.ψ₁ φ - ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ)) * Ψ.ψ₂ φ =
        Complex.I * Real.exp (-ρ) * ((Ψ.ψ₁ φ : ℂ) * deriv Ψ.ψ₂ φ - deriv Ψ.ψ₁ φ * Ψ.ψ₂ φ) by
        ring, hw, mul_one, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero hden hψc) (mul_ne_zero hψc hden)]
    linear_combination Complex.I * (Ψ.ψ₁ φ : ℂ) *
      ((Ψ.ψ₁ φ : ℂ) + Complex.I * (deriv Ψ.ψ₁ φ : ℝ) * Real.exp (-ρ)) * ofReal_exp_mul_exp_neg ρ
  rw [hfun, deriv_hillPrepotentialReal Ψ hψ₁, show Complex.I * ((1 / Ψ.ψ₁ φ ^ 2 : ℝ) : ℂ) =
    Complex.I / (Ψ.ψ₁ φ : ℂ) ^ 2 by push_cast; ring]
  exact tendsto_const_nhds.div (by simpa [sq] using ((tendsto_const_nhds
    (x := (Ψ.ψ₁ φ : ℂ))).mul (tendsto_ofReal_add_I_mul_exp_neg (Ψ.ψ₁ φ) (deriv Ψ.ψ₁ φ))))
    (pow_ne_zero 2 hψc)

/-- Full asymptotic expansion $z_L(\rho, \varphi) = F_\Psi(\varphi) + i e^{-\rho} F_\Psi'(\varphi)
+ \mathcal{O}(e^{-2\rho})$ as $\rho \to \infty$ away from zeros of $\psi_1$ (eq. (3.42)). -/
theorem isBigO_uniformisationMap_sub_hillPrepotentialReal {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    (fun ρ : ℝ ↦ ((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) -
        (hillPrepotentialReal Ψ φ : ℂ) -
        Complex.I * Real.exp (-ρ) * deriv (hillPrepotentialReal Ψ) φ) =O[atTop]
      fun ρ : ℝ ↦ Real.exp (-2 * ρ) := by
  have hψc : (Ψ.ψ₁ φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ₁
  have hw : (Ψ.ψ₁ φ : ℂ) * deriv Ψ.ψ₂ φ - deriv Ψ.ψ₁ φ * Ψ.ψ₂ φ = 1 := by
    exact_mod_cast Ψ.wronskian_eq_one φ
  have hident : ∀ ρ : ℝ,
      ((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) - (hillPrepotentialReal Ψ φ : ℂ) -
        Complex.I * Real.exp (-ρ) * deriv (hillPrepotentialReal Ψ) φ =
      (Real.exp (-2 * ρ) : ℂ) * (deriv Ψ.ψ₁ φ /
        ((Ψ.ψ₁ φ : ℂ) ^ 2 * ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ)))) := by
    intro ρ
    rw [coe_uniformisationMap_div_exp, hillPrepotentialReal_def, Complex.ofReal_div,
      deriv_hillPrepotentialReal Ψ hψ₁]
    have hden : (Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ) ≠ 0 := fun h0 ↦
      uniformisationMap_denom_ne_zero Ψ (ρ, φ) <| by
        linear_combination congrArg ((Real.exp ρ : ℂ) * ·) h0 -
          Complex.I * (deriv Ψ.ψ₁ φ : ℝ) * ofReal_exp_mul_exp_neg ρ
    have hexp2 : (Real.exp (-2 * ρ) : ℂ) = (Real.exp (-ρ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; ring_nf
    rw [div_sub_div _ _ hden hψc, hexp2, show ((Ψ.ψ₂ φ : ℂ) + Complex.I * deriv Ψ.ψ₂ φ *
        Real.exp (-ρ)) * Ψ.ψ₁ φ - ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ)) *
        Ψ.ψ₂ φ = Complex.I * Real.exp (-ρ) by linear_combination Complex.I * Real.exp (-ρ) * hw]
    rw [show ((1 / Ψ.ψ₁ φ ^ 2 : ℝ) : ℂ) = 1 / (Ψ.ψ₁ φ : ℂ) ^ 2 by push_cast; ring]
    set a : ℂ := (Ψ.ψ₁ φ : ℂ)
    set b : ℂ := ((deriv Ψ.ψ₁ φ : ℝ) : ℂ)
    set e : ℂ := (Real.exp (-ρ) : ℂ)
    have hmul_ne : a ^ 2 * (a + Complex.I * b * e) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hψc) hden
    rw [show Complex.I * e / ((a + Complex.I * b * e) * a) -
        Complex.I * e * (1 / a ^ 2) =
        (-Complex.I * e * Complex.I * b * e) / (a ^ 2 * (a + Complex.I * b * e)) by
      rw [one_div, ← div_eq_mul_inv, div_sub_div _ _ (mul_ne_zero hden hψc) (pow_ne_zero 2 hψc),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hden hψc) (pow_ne_zero 2 hψc)) hmul_ne]
      ring]
    rw [show (-Complex.I * e * Complex.I * b * e) = e ^ 2 * b by
      calc (-Complex.I * e * Complex.I * b * e)
          = (-(Complex.I ^ 2)) * e ^ 2 * b := by ring
        _ = e ^ 2 * b := by simp]
    ring
  simp_rw [hident]
  let g : ℝ → ℂ := fun ρ ↦ ((deriv Ψ.ψ₁ φ : ℝ) : ℂ) /
    ((Ψ.ψ₁ φ : ℂ) ^ 2 * ((Ψ.ψ₁ φ : ℂ) + Complex.I * deriv Ψ.ψ₁ φ * Real.exp (-ρ)))
  have hg : Tendsto g atTop
      (𝓝 (((deriv Ψ.ψ₁ φ : ℝ) : ℂ) / ((Ψ.ψ₁ φ : ℂ) ^ 2 * (Ψ.ψ₁ φ : ℂ)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul
      (tendsto_ofReal_add_I_mul_exp_neg (Ψ.ψ₁ φ) (deriv Ψ.ψ₁ φ)))
      (mul_ne_zero (pow_ne_zero 2 hψc) hψc)
  have hbd : ∀ᶠ ρ in atTop, ‖g ρ‖ ≤
      ‖((deriv Ψ.ψ₁ φ : ℝ) : ℂ) / ((Ψ.ψ₁ φ : ℂ) ^ 2 * (Ψ.ψ₁ φ : ℂ))‖ + 1 :=
    (hg.norm.eventually_le_const (lt_add_one _)).mono fun _ h ↦ h
  refine Asymptotics.IsBigO.of_bound
    (‖((deriv Ψ.ψ₁ φ : ℝ) : ℂ) / ((Ψ.ψ₁ φ : ℂ) ^ 2 * (Ψ.ψ₁ φ : ℂ))‖ + 1)
    (hbd.mono fun ρ hρ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le

/-- $\mathrm{Im}(z_L(\rho,\varphi))\to 0$ as $\rho\to\infty$ when $\psi_1(\varphi)\ne 0$. -/
theorem tendsto_im_uniformisationMap_atTop_of_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) : Tendsto (fun ρ ↦ (uniformisationMap Ψ (ρ, φ)).im) atTop (𝓝 0) := by
  change Tendsto (fun ρ ↦ ((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ).im) atTop (𝓝 0)
  simpa only [Function.comp_def, Complex.ofReal_im] using Complex.continuous_im.continuousAt
    |>.tendsto.comp (tendsto_uniformisationMap_atTop_of_ne_zero Ψ hψ₁)

/-- At any zero of $\psi_1$, the derivative $\psi_1'$ cannot vanish. -/
theorem deriv_psi₁_ne_zero_of_psi₁_eq_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ = 0) : deriv Ψ.ψ₁ φ ≠ 0 := by
  intro h0; have hw := Ψ.wronskian_eq_one φ; rw [hψ₁, h0] at hw; norm_num at hw

/-- At a zero of $\psi_1$, $\mathrm{Im}(z_L(\rho, \varphi)) \to +\infty$ (`main.tex:2020`). -/
theorem tendsto_im_uniformisationMap_atTop_of_eq_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ = 0) : Tendsto (fun ρ ↦ (uniformisationMap Ψ (ρ, φ)).im) atTop atTop := by
  have hd : 0 < deriv Ψ.ψ₁ φ ^ 2 := sq_pos_of_ne_zero (deriv_psi₁_ne_zero_of_psi₁_eq_zero Ψ hψ₁)
  rw [show (fun ρ ↦ (uniformisationMap Ψ (ρ, φ)).im) = fun ρ ↦ Real.exp ρ / deriv Ψ.ψ₁ φ ^ 2 from
    funext fun ρ ↦ by rw [im_uniformisationMap, hψ₁, zero_pow two_ne_zero, mul_zero, zero_add]]
  exact Real.tendsto_exp_atTop.atTop_div_const hd

/-- At a zero of $\psi_1$, $z_L(\rho, \varphi) \to \infty$ in `OnePoint ℂ` (eq. (3.44)). -/
theorem tendsto_uniformisationMap_onePoint_infty_of_eq_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ = 0) :
    Tendsto (fun ρ ↦ (((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) : OnePoint ℂ))
      atTop (𝓝 OnePoint.infty) := by
  apply TauCeti.tendsto_coe_infty_of_tendsto_cobounded; rw [← tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono (fun ρ ↦ le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
    (tendsto_im_uniformisationMap_atTop_of_eq_zero Ψ hψ₁)

/-- Global boundary limit $\lim_{\rho \to \infty} z_L(\rho, \varphi) = F_\Psi(\varphi)$ in
`OnePoint ℂ` for every $\varphi \in \mathbb{R}$ (eq. (3.44)). -/
theorem tendsto_uniformisationMap_onePoint {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    Tendsto (fun ρ ↦ (((uniformisationMap Ψ (ρ, φ) : UpperHalfPlane) : ℂ) : OnePoint ℂ))
      atTop (𝓝 (OnePoint.map Complex.ofRealHom (hillPrepotentialProj Ψ φ))) := by
  rw [hillPrepotentialProj_def]; split_ifs with hψ₁
  · rw [OnePoint.map_infty]; exact tendsto_uniformisationMap_onePoint_infty_of_eq_zero Ψ hψ₁
  · rw [OnePoint.map_some, Complex.ofRealHom_eq_coe, ← hillPrepotentialReal_def]
    exact OnePoint.continuous_coe.continuousAt.tendsto.comp
      (tendsto_uniformisationMap_atTop_of_ne_zero Ψ hψ₁)

/-! ### 4. Bulk $\mathrm{Diff}^+(S^1)$ Action and Gauge Equivalence (§3.4–3.5) -/

/-- Package `Ψ.pullback f.contDiff f.deriv_pos` with type `ODE.HillBasis (virasoroAct f L₀)`. -/
noncomputable def hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) : ODE.HillBasis (virasoroAct f L₀) :=
  let B := Ψ.pullback f.contDiff f.deriv_pos
  { ψ₁ := B.ψ₁, ψ₂ := B.ψ₂, contDiff_ψ₁ := B.contDiff_ψ₁, contDiff_ψ₂ := B.contDiff_ψ₂,
    hill_ψ₁ := fun x ↦ virasoroAct_apply f L₀ x ▸ B.hill_ψ₁ x,
    hill_ψ₂ := fun x ↦ virasoroAct_apply f L₀ x ▸ B.hill_ψ₂ x,
    wronskian_eq_one := B.wronskian_eq_one }
@[simp] theorem hillBasisPullback_ψ₁ {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    (hillBasisPullback Ψ f).ψ₁ φ = Ψ.ψ₁ (f φ) / Real.sqrt (deriv f φ) :=
  ODE.HillBasis.pullback_ψ₁ Ψ f.contDiff f.deriv_pos φ
@[simp] theorem hillBasisPullback_ψ₂ {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    (hillBasisPullback Ψ f).ψ₂ φ = Ψ.ψ₂ (f φ) / Real.sqrt (deriv f φ) :=
  ODE.HillBasis.pullback_ψ₂ Ψ f.contDiff f.deriv_pos φ
@[simp] theorem hillBasisPullback_smul {L₀ : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    hillBasisPullback (S • Ψ) f = S • hillBasisPullback Ψ f := by
  ext φ <;> simp [ODE.smul_ψ₁, ODE.smul_ψ₂] <;> ring
private lemma wronskianMatrix_hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    ODE.wronskianMatrix (hillBasisPullback Ψ f) φ =
      ODE.wronskianMatrix (Ψ.pullback f.contDiff f.deriv_pos) φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> rfl
theorem hillGaugeField_hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (p : ℝ × ℝ) :
    hillGaugeField (hillBasisPullback Ψ f) p =
      hillGaugeField (Ψ.pullback f.contDiff f.deriv_pos) p := by
  rw [hillGaugeField_def, hillGaugeField_def, wronskianMatrix_hillBasisPullback]
theorem uniformisationMap_hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (p : ℝ × ℝ) :
    uniformisationMap (hillBasisPullback Ψ f) p =
      uniformisationMap (Ψ.pullback f.contDiff f.deriv_pos) p := by
  rw [uniformisationMap_def, uniformisationMap_def, hillGaugeField_hillBasisPullback]
theorem monodromyMatrix_hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (hper : Function.Periodic L₀ (2 * Real.pi)) :
    (hillBasisPullback Ψ f).monodromyMatrix (2 * Real.pi) = Ψ.monodromyMatrix (2 * Real.pi) := by
  rw [ODE.HillBasis.monodromyMatrix_def, wronskianMatrix_hillBasisPullback,
    wronskianMatrix_hillBasisPullback, ← ODE.HillBasis.monodromyMatrix_def]
  exact ODE.HillBasis.monodromyMatrix_pullback Ψ hper f.contDiff f.deriv_pos f.add_period
theorem fgBulkGaugeRel_hillBasisPullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (p : ℝ × ℝ) :
    fgBulkGaugeRel Ψ (hillBasisPullback Ψ f) p =
      fgBulkGaugeRel Ψ (Ψ.pullback f.contDiff f.deriv_pos) p := by
  rw [fgBulkGaugeRel_def, fgBulkGaugeRel_def, hillGaugeField_hillBasisPullback]

/-- Scalar transformation $F_{\Psi^f}(\varphi) = F_\Psi(f(\varphi))$ (eq. (3.51)). -/
theorem hillPrepotentialReal_pullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    hillPrepotentialReal (Ψ.pullback f.contDiff f.deriv_pos) φ =
      hillPrepotentialReal Ψ (f φ) := by
  simp only [hillPrepotentialReal_def, ODE.HillBasis.pullback_ψ₁, ODE.HillBasis.pullback_ψ₂]
  have hs : Real.sqrt (deriv f φ) ≠ 0 := Real.sqrt_ne_zero'.mpr (f.deriv_pos φ); field_simp
private lemma hillPrepotentialProj_div_pos {a b c : ℝ} (hc : c ≠ 0) :
    (if a / c = 0 then OnePoint.infty else ((b / c / (a / c) : ℝ) : OnePoint ℝ)) =
      if a = 0 then OnePoint.infty else ((b / a : ℝ) : OnePoint ℝ) := by
  by_cases h : a = 0 <;> simp [h, hc, div_div_div_cancel_right₀]

/-- Projective prepotential law $F_{\Psi^f}(\varphi) = F_\Psi(f(\varphi))$ (eq. (3.51)). -/
theorem hillPrepotentialProj_pullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    hillPrepotentialProj (Ψ.pullback f.contDiff f.deriv_pos) φ =
      hillPrepotentialProj Ψ (f φ) := by
  simp only [hillPrepotentialProj_def, ODE.HillBasis.pullback_ψ₁, ODE.HillBasis.pullback_ψ₂]
  exact hillPrepotentialProj_div_pos (Real.sqrt_ne_zero'.mpr (f.deriv_pos φ))

/-- Boundary convergence of $z_{L_0^f}(\rho, \varphi)$ to $F_\Psi(f(\varphi))$ (eq. (3.52)). -/
theorem tendsto_uniformisationMap_pullback_onePoint {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ (((uniformisationMap (Ψ.pullback f.contDiff f.deriv_pos) (ρ, φ) :
        UpperHalfPlane) : ℂ) : OnePoint ℂ))
      atTop (𝓝 (OnePoint.map Complex.ofRealHom (hillPrepotentialProj Ψ (f φ)))) := by
  rw [← hillPrepotentialProj_pullback Ψ f φ]
  exact tendsto_uniformisationMap_onePoint (Ψ.pullback f.contDiff f.deriv_pos) φ

/-- Basis independence of $z_{L_0}(q) = z_{L_0^f}(p)$ (eq. (3.49)). -/
theorem uniformisationMap_pullback_eq_iff_smul {L₀ : ℝ → ℝ} (S : SL(2, ℝ))
    (Ψ : ODE.HillBasis L₀) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (p q : ℝ × ℝ) :
    uniformisationMap (S • Ψ) q =
        uniformisationMap ((S • Ψ).pullback f.contDiff f.deriv_pos) p ↔
      uniformisationMap Ψ q = uniformisationMap (Ψ.pullback f.contDiff f.deriv_pos) p := by
  rw [ODE.HillBasis.pullback_smul, uniformisationMap_smul, uniformisationMap_smul,
    smul_left_cancel_iff]

/-- $2\pi$-periodicity of the bulk matching relation $z_{L_0}(q) = z_{L_0^f}(p)$ (eq. (3.50)). -/
theorem uniformisationMap_pullback_add_period {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (hper : Function.Periodic L₀ (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi))
    {p q : ℝ × ℝ}
    (h : uniformisationMap Ψ q = uniformisationMap (Ψ.pullback f.contDiff f.deriv_pos) p) :
    uniformisationMap Ψ (q.1, q.2 + 2 * Real.pi) =
      uniformisationMap (Ψ.pullback f.contDiff f.deriv_pos) (p.1, p.2 + 2 * Real.pi) := by
  rw [uniformisationMap_add_period Ψ hper q,
    uniformisationMap_add_period (Ψ.pullback f.contDiff f.deriv_pos)
      (ODE.periodic_pullback_potential hper f.contDiff f.add_period) p,
    ODE.HillBasis.monodromyMatrix_pullback Ψ hper f.contDiff f.deriv_pos f.add_period, h]

/-- Coordinate pullback $(\tilde f^* g)(p) = (J_{\tilde f}(p))^T g(\tilde f(p)) J_{\tilde f}(p)$
along $\tilde f : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def metricPullback (tf : ℝ × ℝ → ℝ × ℝ)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J : Fin 2 → Fin 2 → ℝ :=
    ![![partialRho (fun q ↦ (tf q).1) p, partialPhi (fun q ↦ (tf q).1) p],
      ![partialRho (fun q ↦ (tf q).2) p, partialPhi (fun q ↦ (tf q).2) p]]
  Matrix.of fun i j : Fin 2 ↦ ∑ k : Fin 2, ∑ l : Fin 2, J k i * g (tf p) k l * J l j
theorem metricPullback_def (tf : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : ℝ × ℝ) : metricPullback tf g p =
      let J : Fin 2 → Fin 2 → ℝ :=
        ![![partialRho (fun q ↦ (tf q).1) p, partialPhi (fun q ↦ (tf q).1) p],
          ![partialRho (fun q ↦ (tf q).2) p, partialPhi (fun q ↦ (tf q).2) p]]
      Matrix.of fun i j : Fin 2 ↦ ∑ k : Fin 2, ∑ l : Fin 2, J k i * g (tf p) k l * J l j := by rfl
@[simp] theorem metricPullback_apply (tf : ℝ × ℝ → ℝ × ℝ)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    metricPullback tf g p i j = ∑ k : Fin 2, ∑ l : Fin 2,
      ![![partialRho (fun q ↦ (tf q).1) p, partialPhi (fun q ↦ (tf q).1) p],
        ![partialRho (fun q ↦ (tf q).2) p, partialPhi (fun q ↦ (tf q).2) p]] k i * g (tf p) k l *
        ![![partialRho (fun q ↦ (tf q).1) p, partialPhi (fun q ↦ (tf q).1) p],
          ![partialRho (fun q ↦ (tf q).2) p, partialPhi (fun q ↦ (tf q).2) p]] l j := by rfl
private lemma partial_comp_uhp {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {tf : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (htf : DifferentiableAt ℝ tf p)
    (heq : ∀ᶠ q in 𝓝 p, uniformisationMap Ψ (tf q) =
      uniformisationMap (hillBasisPullback Ψ f) q) (v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ ((uniformisationMap (hillBasisPullback Ψ f) q : UpperHalfPlane) : ℂ))
        p v =
      (fderiv ℝ (fun q ↦ (tf q).1) p v : ℂ) *
          partialRho (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) (tf p) +
        (fderiv ℝ (fun q ↦ (tf q).2) p v : ℂ) *
          partialPhi (fun q ↦ ((uniformisationMap Ψ q : UpperHalfPlane) : ℂ)) (tf p) := by
  have hz₀ : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (uniformisationMap Ψ q : ℂ)) (tf p) :=
    ((contDiff_uniformisationMap Ψ).differentiable (by simp)).differentiableAt
  have hev : (fun q ↦ ((uniformisationMap (hillBasisPullback Ψ f) q : UpperHalfPlane) : ℂ))
      =ᶠ[𝓝 p] fun q ↦ (uniformisationMap Ψ (tf q) : ℂ) :=
    heq.mono fun _ h ↦ congrArg UpperHalfPlane.coe h.symm
  rw [hev.fderiv_eq, show (fun q ↦ (uniformisationMap Ψ (tf q) : ℂ)) =
      (fun q ↦ (uniformisationMap Ψ q : ℂ)) ∘ tf from rfl,
    fderiv_comp p hz₀ htf, ContinuousLinearMap.comp_apply]
  obtain ⟨hz1, hz2⟩ := fderiv_coe_uniformisationMap_basis Ψ (tf p)
  have hf1 : (fderiv ℝ tf p v).1 = fderiv ℝ (fun q ↦ (tf q).1) p v :=
    (congrArg (· v) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
      htf.hasFDerivAt).fderiv).symm
  have hf2 : (fderiv ℝ tf p v).2 = fderiv ℝ (fun q ↦ (tf q).2) p v :=
    (congrArg (· v) ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p
      htf.hasFDerivAt).fderiv).symm
  rw [show fderiv ℝ tf p v = (fderiv ℝ tf p v).1 • (1, (0 : ℝ)) +
      (fderiv ℝ tf p v).2 • ((0 : ℝ), 1) from by ext <;> simp, map_add, map_smul, map_smul,
    hz1, hz2, hf1, hf2]
  simp [Complex.real_smul]

/-- Pullback of `fgMetricTensor L₀` along a differentiable local bulk extension `tf` with
$z_{L_0}\circ\tilde f = z_{L_0^f}$ near $p$ is `fgMetricTensor (virasoroAct f L₀) p` (3.48). -/
theorem metricPullback_fgMetricTensor_of_uniformisationMap_eq {L₀ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₀) (f : Dynamics.CircleDiffLift (2 * Real.pi)) {tf : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (htf : DifferentiableAt ℝ tf p)
    (heq : ∀ᶠ q in 𝓝 p, uniformisationMap Ψ (tf q) =
      uniformisationMap (hillBasisPullback Ψ f) q) :
    metricPullback tf (fgMetricTensor L₀) p = fgMetricTensor (virasoroAct f L₀) p := by
  obtain ⟨hb1, hb2⟩ := fderiv_coe_uniformisationMap_basis (hillBasisPullback Ψ f) p
  have him_eq : (uniformisationMap (hillBasisPullback Ψ f) p).im =
      (uniformisationMap Ψ (tf p)).im := congrArg UpperHalfPlane.im heq.self_of_nhds.symm
  rw [← uniformisationMap_pullback_uhpMetric (hillBasisPullback Ψ f) p]; ext i j
  rw [metricPullback_apply, ← uniformisationMap_pullback_uhpMetric Ψ (tf p)]
  fin_cases i <;> fin_cases j <;>
    simp only [uhpMetricPullback_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, cons_val_fin_one, him_eq, ← hb1, ← hb2,
      partial_comp_uhp Ψ f htf heq, partialRho_eq_fderiv htf.fst, partialRho_eq_fderiv htf.snd,
      partialPhi_eq_fderiv htf.fst, partialPhi_eq_fderiv htf.snd, map_add, map_mul,
      Complex.conj_ofReal, add_mul, mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] <;> ring
private lemma pureGauge_inv_mul_1d (g₀ g₁ : ℝ → SL(2, ℝ)) (x : ℝ)
    (hg₀ : DifferentiableAt ℝ (fun t ↦ (g₀ t : Matrix (Fin 2) (Fin 2) ℝ)) x)
    (hg₁ : DifferentiableAt ℝ (fun t ↦ (g₁ t : Matrix (Fin 2) (Fin 2) ℝ)) x) :
    ((((g₀ x)⁻¹ * g₁ x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((((g₀ x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          deriv (fun t ↦ (g₀ t : Matrix (Fin 2) (Fin 2) ℝ)) x) *
          (((g₀ x)⁻¹ * g₁ x : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) +
        ((((g₀ x)⁻¹ * g₁ x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          deriv (fun t ↦ (((g₀ t)⁻¹ * g₁ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) x =
      (((g₁ x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        deriv (fun t ↦ (g₁ t : Matrix (Fin 2) (Fin 2) ℝ)) x := by
  let I₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (((g₀ t)⁻¹ : SL(2, ℝ)) : _)
  have hinv : DifferentiableAt ℝ I₀ x := by simpa only [I₀, coe_inv_eq_matInv2CLM,
    Function.comp_def] using matInv2CLM.differentiableAt.comp x hg₀
  have h0 : deriv I₀ x * (g₀ x : Matrix (Fin 2) (Fin 2) ℝ) +
      I₀ x * deriv (fun t ↦ (g₀ t : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 := by
    have hd0 := (hinv.hasDerivAt.fun_mul hg₀.hasDerivAt).deriv
    rw [show (fun t ↦ I₀ t * (g₀ t : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 1 from
      funext fun _ ↦ coe_inv_mul_coe _, deriv_const'] at hd0; exact hd0.symm
  have hr : deriv I₀ x =
      -(I₀ x * deriv (fun t ↦ (g₀ t : Matrix (Fin 2) (Fin 2) ℝ)) x * I₀ x) := by
    have h0' := congrArg (· * I₀ x) h0
    rw [add_mul, zero_mul, Matrix.mul_assoc (deriv I₀ x), coe_mul_coe_inv (g₀ x),
      Matrix.mul_one] at h0'; exact eq_neg_of_add_eq_zero_left h0'
  have hd : deriv (fun t ↦ (((g₀ t)⁻¹ * g₁ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) x =
      deriv I₀ x * (g₁ x : Matrix (Fin 2) (Fin 2) ℝ) +
        I₀ x * deriv (fun t ↦ (g₁ t : Matrix (Fin 2) (Fin 2) ℝ)) x := by
    rw [show (fun t ↦ (((g₀ t)⁻¹ * g₁ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun t ↦ I₀ t * (g₁ t : Matrix (Fin 2) (Fin 2) ℝ) from
      funext fun _ ↦ Matrix.SpecialLinearGroup.coe_mul _ _]
    exact (hinv.hasDerivAt.fun_mul hg₁.hasDerivAt).deriv
  rw [hd, hr, _root_.mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  have halg : ∀ A B C D E F : Matrix (Fin 2) (Fin 2) ℝ, B * C = 1 →
      A * B * (C * D) * (C * E) + A * B * (-(C * D * C) * E + C * F) = A * F :=
    fun A B C D E F h ↦ by
      simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B C (D * (C * E)), ← Matrix.mul_assoc B C F, h, Matrix.one_mul,
        Matrix.one_mul]; abel
  exact halg _ _ _ _ _ _ (coe_mul_coe_inv (g₀ x))

/-- General pure-gauge transition identity: the gauge transform of $g_0^{-1} dg_0$ by
$g_0^{-1} g_1$ is $g_1^{-1} dg_1$ (eq. (3.55)). -/
theorem gaugeTransform_pureGauge_inv_mul (g₀ g₁ : ℝ × ℝ → SL(2, ℝ))
    (hg₀_rho : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun r ↦ (g₀ (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) p.1)
    (hg₀_phi : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun φ ↦ (g₀ (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) p.2)
    (hg₁_rho : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun r ↦ (g₁ (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) p.1)
    (hg₁_phi : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun φ ↦ (g₁ (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) p.2) :
    (ConnForm.pureGauge g₀).gaugeTransform (fun p ↦ (g₀ p)⁻¹ * g₁ p) =
      ConnForm.pureGauge g₁ := by
  ext ⟨r, φ⟩ i j
  · simp only [ConnForm.gaugeTransform_rhoPart, ConnForm.pureGauge_rhoPart, partialRho_def]
    exact congrArg (· i j) (pureGauge_inv_mul_1d (fun s ↦ g₀ (s, φ)) (fun s ↦ g₁ (s, φ)) r
      (hg₀_rho (r, φ)) (hg₁_rho (r, φ)))
  · simp only [ConnForm.gaugeTransform_phiPart, ConnForm.pureGauge_phiPart, partialPhi_def]
    exact congrArg (· i j) (pureGauge_inv_mul_1d (fun s ↦ g₀ (r, s)) (fun s ↦ g₁ (r, s)) φ
      (hg₀_phi (r, φ)) (hg₁_phi (r, φ)))

/-- `fgBulkGaugeRel Ψ₀ Ψ₁` gauge-transforms `fgConn L₀` to `fgConn L₁` (eq. (3.55)). -/
theorem gaugeTransform_fgConn_fgBulkGaugeRel {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) : (fgConn L₀).gaugeTransform (fgBulkGaugeRel Ψ₀ Ψ₁) = fgConn L₁ := by
  rw [← pureGauge_hillGaugeField Ψ₀, ← pureGauge_hillGaugeField Ψ₁,
    show fgBulkGaugeRel Ψ₀ Ψ₁ = fun p ↦ (hillGaugeField Ψ₀ p)⁻¹ * hillGaugeField Ψ₁ p from
      funext (fgBulkGaugeRel_def Ψ₀ Ψ₁)]
  exact gaugeTransform_pureGauge_inv_mul (hillGaugeField Ψ₀) (hillGaugeField Ψ₁)
    (fun p ↦ (hasDerivAt_hillGaugeField_rho Ψ₀ p).differentiableAt)
    (fun p ↦ (hasDerivAt_hillGaugeField_phi Ψ₀ p).differentiableAt)
    (fun p ↦ (hasDerivAt_hillGaugeField_rho Ψ₁ p).differentiableAt)
    (fun p ↦ (hasDerivAt_hillGaugeField_phi Ψ₁ p).differentiableAt)

/-- `fgBulkGaugeRel Ψ₀ Ψ₁` is $2\pi$-periodic when monodromies match (eq. (3.57)). -/
theorem fgBulkGaugeRel_add_period_of_monodromy_eq {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (hper₀ : Function.Periodic L₀ (2 * Real.pi))
    (hper₁ : Function.Periodic L₁ (2 * Real.pi))
    (hmon : Ψ₀.monodromyMatrix (2 * Real.pi) = Ψ₁.monodromyMatrix (2 * Real.pi)) (p : ℝ × ℝ) :
    fgBulkGaugeRel Ψ₀ Ψ₁ (p.1, p.2 + 2 * Real.pi) = fgBulkGaugeRel Ψ₀ Ψ₁ p := by
  rw [fgBulkGaugeRel_def, fgBulkGaugeRel_def, hillGaugeField_add_period Ψ₀ hper₀ p,
    hillGaugeField_add_period Ψ₁ hper₁ p, hmon, _root_.mul_inv_rev]; group

/-- $2\pi$-periodicity of the Virasoro bulk gauge transformation $h_{L_0, L_0^f}$ (eq. (3.58)). -/
theorem fgBulkGaugeRel_pullback_add_period {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (hper : Function.Periodic L₀ (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (p : ℝ × ℝ) :
    fgBulkGaugeRel Ψ (hillBasisPullback Ψ f) (p.1, p.2 + 2 * Real.pi) =
      fgBulkGaugeRel Ψ (hillBasisPullback Ψ f) p :=
  fgBulkGaugeRel_add_period_of_monodromy_eq Ψ (hillBasisPullback Ψ f) hper
    (by rw [virasoroAct_def]; exact Dynamics.periodic_virasoroCoadjointAction (1 / 2) f hper)
    (monodromyMatrix_hillBasisPullback Ψ f hper).symm p

/-- Gauge equivalence between `fgConn L₀` and `fgConn (virasoroAct f L₀)` (eq. (3.59)). -/
theorem gaugeTransform_fgConn_pullback {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    (fgConn L₀).gaugeTransform (fgBulkGaugeRel Ψ (hillBasisPullback Ψ f)) =
      fgConn (virasoroAct f L₀) := gaugeTransform_fgConn_fgBulkGaugeRel Ψ (hillBasisPullback Ψ f)

/-- Conjugacy invariance of `holonomyA0` along a Virasoro coadjoint orbit (eq. (3.60)). -/
theorem isConj_holonomyA0_virasoroAct {L₀ : ℝ → ℝ}
    (hper : Function.Periodic L₀ (2 * Real.pi)) (hL : ContDiff ℝ ∞ L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (hfL : ContDiff ℝ ∞ (virasoroAct f L₀)) :
    IsConj (holonomyA0 (virasoroAct f L₀) hfL) (holonomyA0 L₀ hL) := by
  rw [holonomyA0_def, holonomyA0_def]
  have h1 := ODE.HillBasis.isConj_monodromyMatrix (ODE.canonicalHillBasis (virasoroAct f L₀) hfL)
    (hillBasisPullback (ODE.canonicalHillBasis L₀ hL) f) (2 * Real.pi)
  rwa [monodromyMatrix_hillBasisPullback (ODE.canonicalHillBasis L₀ hL) f hper] at h1

/-- Conjugacy invariance of `holonomyRho` along a Virasoro coadjoint orbit (eq. (3.60)). -/
theorem isConj_holonomyRho_virasoroAct {L₀ : ℝ → ℝ}
    (hper : Function.Periodic L₀ (2 * Real.pi)) (hL : ContDiff ℝ ∞ L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (hfL : ContDiff ℝ ∞ (virasoroAct f L₀)) (ρ : ℝ) :
    IsConj (holonomyRho (virasoroAct f L₀) hfL ρ) (holonomyRho L₀ hL ρ) :=
  (isConj_holonomyRho_holonomyA0 hfL ρ).trans ((isConj_holonomyA0_virasoroAct hper hL f hfL).trans
    (isConj_holonomyRho_holonomyA0 hL ρ).symm)
private lemma swapConj_rotation (θ : ℝ) :
    SpecialLinearGroup.swapConj (SpecialLinearGroup.rotation θ) =
      SpecialLinearGroup.rotation (-θ) := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma neg_rotation (θ : ℝ) :
    -(SpecialLinearGroup.rotation θ) = SpecialLinearGroup.rotation (θ + Real.pi) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Stabilizer $\mathrm{SO}(2)$ rotation: if $z_{L_0}(q) = z_{L_0^f}(p)$, then
$(g_{\Psi^f}(p))^{-1} g_\Psi(q) = R(\theta)$ for some $\theta \in \mathbb{R}$ (3.62–3.64). -/
theorem exists_rotation_of_uniformisationMap_eq {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {p q : ℝ × ℝ}
    (h : uniformisationMap Ψ q = uniformisationMap (hillBasisPullback Ψ f) p) :
    ∃ θ : ℝ, (hillGaugeField (hillBasisPullback Ψ f) p)⁻¹ * hillGaugeField Ψ q =
      SpecialLinearGroup.rotation θ := by
  set R : SL(2, ℝ) := (hillGaugeField (hillBasisPullback Ψ f) p)⁻¹ * hillGaugeField Ψ q
  have hI_psl : ((SpecialLinearGroup.swapConj R : SL(2, ℝ)) : PSL(2, ℝ)) • UpperHalfPlane.I =
      UpperHalfPlane.I := by
    rw [UpperHalfPlane.pslMk_smul, map_mul, map_inv, mul_smul, inv_smul_eq_iff,
      ← uniformisationMap_def, ← uniformisationMap_def, h]
  obtain ⟨θ₀, hθ₀⟩ := ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hI_psl
  rw [QuotientGroup.eq] at hθ₀
  rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hθ₀ with hpos | hneg
  · exact ⟨-θ₀, by rw [← SpecialLinearGroup.swapConj_swapConj R, inv_mul_eq_one.mp hpos,
      swapConj_rotation]⟩
  · have h'' := congrArg (SpecialLinearGroup.swapConj R * ·) hneg
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_neg, mul_one] at h''
    refine ⟨-(θ₀ + Real.pi), ?_⟩
    rw [← SpecialLinearGroup.swapConj_swapConj R, show SpecialLinearGroup.swapConj R =
      SpecialLinearGroup.rotation (θ₀ + Real.pi) from
        (neg_eq_iff_eq_neg.mp h''.symm).trans (neg_rotation θ₀), swapConj_rotation]

/-- Coframe rotation factorization $\tilde f^* g_{L_0} = g_{L_0} h_{L_0 L_0^f} R(\theta)$ at
$z_{L_0}(q) = z_{L_0^f}(p)$ (eq. (3.63)). -/
theorem hillGaugeField_eq_mul_fgBulkGaugeRel_mul_rotation {L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {p q : ℝ × ℝ}
    (h : uniformisationMap Ψ q = uniformisationMap (hillBasisPullback Ψ f) p) :
    ∃ θ : ℝ, hillGaugeField Ψ q = hillGaugeField Ψ p *
      fgBulkGaugeRel Ψ (hillBasisPullback Ψ f) p * SpecialLinearGroup.rotation θ := by
  obtain ⟨θ, hθ⟩ := exists_rotation_of_uniformisationMap_eq Ψ f h
  exact ⟨θ, by rw [fgBulkGaugeRel_def, ← hθ]; group⟩

/-- Transition relation $z_{L_1} = (g_{L_1} g_{L_0}^{-1}) \cdot z_{L_0}$ (eq. (3.65)). -/
theorem uniformisationMap_eq_swapConj_smul {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    uniformisationMap Ψ₁ p = SpecialLinearGroup.swapConj
      (hillGaugeField Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹) • uniformisationMap Ψ₀ p := by
  rw [uniformisationMap_def, uniformisationMap_def, ← mul_smul, ← map_mul, mul_assoc,
    inv_mul_cancel, mul_one]

/-- Conjugacy identity $g_{L_1} g_{L_0}^{-1} = g_{L_0} h_{L_0 L_1} g_{L_0}^{-1}$ (eq. (3.66)). -/
theorem hillGaugeField_mul_inv_eq_conj_fgBulkGaugeRel {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    hillGaugeField Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹ =
      hillGaugeField Ψ₀ p * fgBulkGaugeRel Ψ₀ Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹ := by
  rw [fgBulkGaugeRel_def, mul_inv_cancel_left]

/-! ### 5. Orientation Reversal $P(z) = -\bar z$ on Monodromies (§3.6) -/

/-- Reflection identity $P(\mathrm{swapConj}(M)\cdot z)=\mathrm{swapConj}(\mathrm{conjJ}(M))
\cdot P(z)$ (eq. (3.74)). -/
theorem uhpReflection_swapConj_smul (M : SL(2, ℝ)) (z : UpperHalfPlane) :
    uhpReflection (SpecialLinearGroup.swapConj M • z) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.conjJ M) • uhpReflection z := by
  have hcomm : SpecialLinearGroup.conjJ (SpecialLinearGroup.swapConj M) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.conjJ M) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [uhpReflection_def, uhpReflection_def, ← SpecialLinearGroup.mapGL_smul, ← mul_smul,
    SpecialLinearGroup.J_mul_mapGL, hcomm, mul_smul, SpecialLinearGroup.mapGL_smul]

/-- Explicit $\mathrm{diag}(-1, 1)$ conjugation form of `uhpReflection_swapConj_smul`. -/
theorem uhpReflection_swapConj_smul_diagonal (M : SL(2, ℝ)) (z : UpperHalfPlane) :
    let J' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, (1 : ℝ)]
    have hdet : (J' * (M : Matrix (Fin 2) (Fin 2) ℝ) * J').det = 1 := by
      simp [J', Matrix.det_diagonal]
    uhpReflection (SpecialLinearGroup.swapConj M • z) =
      SpecialLinearGroup.swapConj ⟨J' * (M : Matrix (Fin 2) (Fin 2) ℝ) * J', hdet⟩ •
        uhpReflection z := by
  intro J' hdet; rw [show (⟨J' * (M : Matrix (Fin 2) (Fin 2) ℝ) * J', hdet⟩ : SL(2, ℝ)) =
      SpecialLinearGroup.conjJ M from by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J', mul_diagonal, diagonal_mul]]
  exact uhpReflection_swapConj_smul M z

/-- Reflection $P$ inverts the elliptic parameter: $M_\alpha \mapsto M_{-\alpha}$ (eq. (3.74)). -/
theorem uhpReflection_swapConj_ellipticModel (α : ℝ) (z : UpperHalfPlane) :
    uhpReflection (SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel α) • z) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (-α)) • uhpReflection z := by
  rw [uhpReflection_swapConj_smul, SpecialLinearGroup.conjJ_ellipticModel]

/-- In $\mathrm{PSL}(2,\mathbb{R})$ and on $\mathbb{H}$, $M_{-\alpha}$ equals $M_{1-\alpha}$
(eq. (3.74)). -/
theorem uhpReflection_swapConj_ellipticModel_one_sub (α : ℝ) (z : UpperHalfPlane) :
    ((SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (-α)) : SL(2, ℝ)) :
        PSL(2, ℝ)) =
      ((SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (1 - α)) : SL(2, ℝ)) :
        PSL(2, ℝ)) ∧
    uhpReflection (SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel α) • z) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (1 - α)) •
        uhpReflection z := by
  have hpsl : ((SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (-α)) : SL(2, ℝ)) :
      PSL(2, ℝ)) =
      ((SpecialLinearGroup.swapConj (SpecialLinearGroup.ellipticModel (1 - α)) : SL(2, ℝ)) :
        PSL(2, ℝ)) := by
    rw [SpecialLinearGroup.ellipticModel_one_sub, SpecialLinearGroup.swapConj_neg,
      ProjectiveSpecialLinearGroup.mk_neg]
  exact ⟨hpsl, by rw [uhpReflection_swapConj_ellipticModel, ← UpperHalfPlane.pslMk_smul, hpsl,
    UpperHalfPlane.pslMk_smul]⟩

/-- Reflection $P$ fixes the hyperbolic model monodromy $M_\ell \mapsto M_\ell$ (eq. (3.74)). -/
theorem uhpReflection_swapConj_hyperbolicModel (ℓ : ℝ) (z : UpperHalfPlane) :
    uhpReflection (SpecialLinearGroup.swapConj (SpecialLinearGroup.hyperbolicModel ℓ) • z) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.hyperbolicModel ℓ) • uhpReflection z := by
  rw [uhpReflection_swapConj_smul, SpecialLinearGroup.conjJ_hyperbolicModel]

/-- Reflection $P$ reverses the parabolic sign $M_{\pm} \mapsto M_{\mp}$ (eq. (3.74)). -/
theorem uhpReflection_swapConj_parabolicLowerModel (s : ℝ) (z : UpperHalfPlane) :
    uhpReflection (SpecialLinearGroup.swapConj (SpecialLinearGroup.parabolicLowerModel s) • z) =
      SpecialLinearGroup.swapConj (SpecialLinearGroup.parabolicLowerModel (-s)) •
        uhpReflection z := by
  rw [uhpReflection_swapConj_smul, SpecialLinearGroup.conjJ_parabolicLowerModel]

/-! ### 6. $n$-Fold Coverings and Radial Shift Erratum (§3.7) -/
private lemma deriv_comp_nat_mul_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    deriv (fun s ↦ f ((n : ℝ) * s) / Real.sqrt n) x =
      (n : ℝ) * deriv f ((n : ℝ) * x) / Real.sqrt n := by
  simpa [Function.comp_def, mul_comm, mul_div_assoc] using (((hasDerivAt_infty hf
    ((n : ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (n : ℝ))).div_const (Real.sqrt n)).deriv
private lemma iteratedDeriv_two_comp_nat_mul_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (φ : ℝ) : iteratedDeriv 2 (fun s ↦ f ((n : ℝ) * s) / Real.sqrt n) φ =
      (n : ℝ) ^ 2 * iteratedDeriv 2 f ((n : ℝ) * φ) / Real.sqrt n := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    funext (deriv_comp_nat_mul_div hf n)]
  have hc : HasDerivAt (fun x ↦ (n : ℝ) * deriv f ((n : ℝ) * x) / Real.sqrt n)
      ((n : ℝ) * (iteratedDeriv 2 f ((n : ℝ) * φ) * ((n : ℝ) * 1)) / Real.sqrt n) φ :=
    (((hasDerivAt_deriv_infty hf ((n : ℝ) * φ)).comp φ
      ((hasDerivAt_id φ).const_mul (n : ℝ))).const_mul (n : ℝ)).div_const (Real.sqrt n)
  rw [hc.deriv]; ring

/-- $n$-fold covering Hill basis $(\psi_1(n\varphi)/\sqrt{n}, \psi_2(n\varphi)/\sqrt{n})$. -/
noncomputable def coveringHillBasis (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₁) : ODE.HillBasis (fun φ ↦ (n : ℝ) ^ 2 * L₁ ((n : ℝ) * φ)) where
  ψ₁ φ := Ψ.ψ₁ ((n : ℝ) * φ) / Real.sqrt n
  ψ₂ φ := Ψ.ψ₂ ((n : ℝ) * φ) / Real.sqrt n
  contDiff_ψ₁ := (Ψ.contDiff_ψ₁.comp (contDiff_const.mul contDiff_id)).div_const _
  contDiff_ψ₂ := (Ψ.contDiff_ψ₂.comp (contDiff_const.mul contDiff_id)).div_const _
  hill_ψ₁ φ := by
    rw [iteratedDeriv_two_comp_nat_mul_div Ψ.contDiff_ψ₁]
    linear_combination (n : ℝ) ^ 2 / Real.sqrt n * Ψ.hill_ψ₁ ((n : ℝ) * φ)
  hill_ψ₂ φ := by
    rw [iteratedDeriv_two_comp_nat_mul_div Ψ.contDiff_ψ₂]
    linear_combination (n : ℝ) ^ 2 / Real.sqrt n * Ψ.hill_ψ₂ ((n : ℝ) * φ)
  wronskian_eq_one φ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [deriv_comp_nat_mul_div Ψ.contDiff_ψ₁, deriv_comp_nat_mul_div Ψ.contDiff_ψ₂]
    field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; rw [Real.sq_sqrt hn_pos.le]
    linear_combination (n : ℝ) * Ψ.wronskian_eq_one ((n : ℝ) * φ)
@[simp] theorem coveringHillBasis_ψ₁ (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ} (Ψ : ODE.HillBasis L₁)
    (φ : ℝ) : (coveringHillBasis n hn Ψ).ψ₁ φ = Ψ.ψ₁ ((n : ℝ) * φ) / Real.sqrt n := by rfl
@[simp] theorem coveringHillBasis_ψ₂ (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ} (Ψ : ODE.HillBasis L₁)
    (φ : ℝ) : (coveringHillBasis n hn Ψ).ψ₂ φ = Ψ.ψ₂ ((n : ℝ) * φ) / Real.sqrt n := by rfl

/-- Schwarzian scaling $\mathrm{Sch}(x\mapsto F(nx)) = n^2 \mathrm{Sch}(F)(n\cdot)$ (3.83). -/
theorem schwarzian_comp_nat_mul {F : ℝ → ℝ} (n : ℕ) {φ : ℝ}
    (hF : ContDiffAt ℝ 3 F ((n : ℝ) * φ)) :
    Dynamics.schwarzian (fun x ↦ F ((n : ℝ) * x)) φ =
      (n : ℝ) ^ 2 * Dynamics.schwarzian F ((n : ℝ) * φ) := by
  let g : ℝ → ℝ := fun x ↦ (n : ℝ) * x
  have hg : ContDiffAt ℝ 3 g φ := (contDiff_const.mul contDiff_id).contDiffAt
  have hgs : Dynamics.schwarzian g φ = 0 :=
    (show g = fun x ↦ ((n : ℝ) * x + 0) / (0 * x + 1) from funext fun _ ↦ by simp [g]) ▸
      Dynamics.schwarzian_moebius (by norm_num)
  by_cases hFd : deriv F (g φ) = 0
  · have hc0 : deriv (F ∘ g) φ = 0 := by
      rw [deriv_comp φ (hF.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
        hFd, zero_mul]
    rw [show (fun x ↦ F ((n : ℝ) * x)) = F ∘ g from rfl, Dynamics.schwarzian_of_deriv_eq_zero hc0,
      Dynamics.schwarzian_of_deriv_eq_zero hFd, mul_zero]
  · change Dynamics.schwarzian (F ∘ g) φ = _
    rw [Dynamics.schwarzian_comp hg hF hFd, show deriv g φ = (n : ℝ) by simp [g], hgs, add_zero,
      mul_comm]
private lemma covering_shift_add_period {L₁ : ℝ → ℝ} (Ψ : ODE.HillBasis L₁)
    (hper : Function.Periodic L₁ (2 * Real.pi)) (k : ℕ) (x : ℝ) :
    Ψ.ψ₁ (x + k * (2 * Real.pi)) = (Ψ.monodromyMatrix (2 * Real.pi) ^ k) 0 0 * Ψ.ψ₁ x +
        (Ψ.monodromyMatrix (2 * Real.pi) ^ k) 0 1 * Ψ.ψ₂ x ∧
      Ψ.ψ₂ (x + k * (2 * Real.pi)) = (Ψ.monodromyMatrix (2 * Real.pi) ^ k) 1 0 * Ψ.ψ₁ x +
        (Ψ.monodromyMatrix (2 * Real.pi) ^ k) 1 1 * Ψ.ψ₂ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + k * (2 * Real.pi)) + 2 * Real.pi by
      push_cast; ring, Ψ.ψ₁_add_period hper, Ψ.ψ₂_add_period hper, ih.1, ih.2]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
    exact ⟨by ring, by ring⟩

/-- Covering monodromy $M_{\Psi_n}(2\pi) = M_{\Psi_1}(2\pi)^n$ for periodic $L_1$ (eq. (3.81)). -/
theorem monodromyMatrix_coveringHillBasis (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₁) (hper : Function.Periodic L₁ (2 * Real.pi)) :
    (coveringHillBasis n hn Ψ).monodromyMatrix (2 * Real.pi) =
      Ψ.monodromyMatrix (2 * Real.pi) ^ n := by
  have hper' : Function.Periodic (fun φ ↦ (n : ℝ) ^ 2 * L₁ ((n : ℝ) * φ)) (2 * Real.pi) :=
    fun φ ↦ congrArg ((n : ℝ) ^ 2 * ·)
      (by simpa only [mul_add] using hper.nat_mul n ((n : ℝ) * φ))
  symm; rw [← (coveringHillBasis n hn Ψ).shift_eq_smul_iff hper']; ext φ
  · rw [ODE.HillBasis.shift_ψ₁, ODE.smul_ψ₁, coveringHillBasis_ψ₁, coveringHillBasis_ψ₁,
      coveringHillBasis_ψ₂, mul_add, (covering_shift_add_period Ψ hper n ((n : ℝ) * φ)).1]; ring
  · rw [ODE.HillBasis.shift_ψ₂, ODE.smul_ψ₂, coveringHillBasis_ψ₁, coveringHillBasis_ψ₂,
      coveringHillBasis_ψ₂, mul_add, (covering_shift_add_period Ψ hper n ((n : ℝ) * φ)).2]; ring

/-- Real prepotential of the $n$-fold covering satisfies $F_n(\varphi)=F_1(n\varphi)$ (3.79). -/
theorem hillPrepotentialReal_coveringHillBasis (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₁) (φ : ℝ) :
    hillPrepotentialReal (coveringHillBasis n hn Ψ) φ = hillPrepotentialReal Ψ ((n : ℝ) * φ) := by
  simp only [hillPrepotentialReal_def, coveringHillBasis_ψ₁, coveringHillBasis_ψ₂]
  have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn); field_simp

/-- Projective prepotential of the $n$-fold covering satisfies $F_n(\varphi)=F_1(n\varphi)$. -/
theorem hillPrepotentialProj_coveringHillBasis (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₁) (φ : ℝ) :
    hillPrepotentialProj (coveringHillBasis n hn Ψ) φ = hillPrepotentialProj Ψ ((n : ℝ) * φ) := by
  simp only [hillPrepotentialProj_def, coveringHillBasis_ψ₁, coveringHillBasis_ψ₂]
  exact hillPrepotentialProj_div_pos (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))

/-- **Erratum counterexample for §3.7 eq. (3.85)**: at $n=2, L_1=0, \rho=\varphi=0$, $1\ne 16$. -/
theorem erratum_eq_3_85_counterexample :
    fgMetricGφφ (fun φ ↦ ((2 : ℕ) : ℝ) ^ 2 * (fun _ : ℝ ↦ 0) (((2 : ℕ) : ℝ) * φ)) 0 0 ≠
      ((2 : ℕ) : ℝ) ^ 2 *
        fgMetricGφφ (fun _ : ℝ ↦ 0) (0 + Real.log ((2 : ℕ) : ℝ)) (((2 : ℕ) : ℝ) * 0) := by
  simp only [fgMetricGφφ_def, zero_mul, sub_zero, zero_add, Real.exp_zero]
  rw [Real.exp_log (by norm_num)]; norm_num

/-- Negation of literal §3.7 eq. (3.85) (`\tilde\rho = \rho + \log n`, `main.tex:2604`). -/
theorem not_eq_3_85_coveringMetric :
    ¬ ∀ (n : ℕ) (_ : 0 < n) (L₁ : ℝ → ℝ) (ρ φ : ℝ),
      fgMetricGφφ (fun x ↦ (n : ℝ) ^ 2 * L₁ ((n : ℝ) * x)) ρ φ =
        (n : ℝ) ^ 2 * fgMetricGφφ L₁ (ρ + Real.log n) ((n : ℝ) * φ) :=
  fun h ↦ erratum_eq_3_85_counterexample (h 2 (by norm_num) (fun _ ↦ 0) 0 0)

/-- **Erratum counterexample for §3.7 eq. (3.86)**: at $n = 2$, `ODE.freeHillBasis`,
$z_{L_{\sigma,2}}(0, 0) = 2i \neq i = z_{L_{\sigma/2,1}}(0, 0)$. -/
theorem erratum_eq_3_86_counterexample :
    uniformisationMap (coveringHillBasis 2 (by norm_num) ODE.freeHillBasis) (0, 0) ≠
      uniformisationMap ODE.freeHillBasis (0, (2 : ℝ) * 0) := by
  intro h; have him := congrArg UpperHalfPlane.im h
  rw [im_uniformisationMap, im_uniformisationMap, mul_zero,
    show (coveringHillBasis 2 (by norm_num) ODE.freeHillBasis).ψ₁ = fun _ ↦ 1 / Real.sqrt (2 : ℕ)
      from funext fun x ↦ by rw [coveringHillBasis_ψ₁, ODE.freeHillBasis_ψ₁],
    funext ODE.freeHillBasis_ψ₁, deriv_const, deriv_const] at him
  simp only [Real.exp_zero, one_mul, one_pow, zero_pow two_ne_zero, add_zero, div_one] at him
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at him; norm_num at him

/-- Negation of literal §3.7 eq. (3.86) (`main.tex:2619`). -/
theorem not_eq_3_86_coveringUniformisation :
    ¬ ∀ (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ} (Ψ : ODE.HillBasis L₁) (ρ φ : ℝ),
      uniformisationMap (coveringHillBasis n hn Ψ) (ρ, φ) =
        uniformisationMap Ψ (ρ, (n : ℝ) * φ) :=
  fun h ↦ erratum_eq_3_86_counterexample (h 2 (by norm_num) ODE.freeHillBasis 0 0)

/-- **Sharp covering metric (§3.7 eq. (3.85))**: $\tilde\rho=\rho-\log n$ restores equality. -/
theorem fgMetricGφφ_covering (n : ℕ) (hn : 0 < n) (L₁ : ℝ → ℝ) (ρ φ : ℝ) :
    fgMetricGφφ (fun x ↦ (n : ℝ) ^ 2 * L₁ ((n : ℝ) * x)) ρ φ =
      (n : ℝ) ^ 2 * fgMetricGφφ L₁ (ρ - Real.log n) ((n : ℝ) * φ) := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [fgMetricGφφ_def, fgMetricGφφ_def, Real.exp_sub, Real.exp_log h,
    show Real.exp (-(ρ - Real.log n)) = n * Real.exp (-ρ) by
      rw [neg_sub, Real.exp_sub, Real.exp_log h, Real.exp_neg]; ring]; field_simp

/-- **Sharp covering uniformisation (§3.7 eq. (3.86))**: $\tilde\rho=\rho-\log n$ shift. -/
theorem uniformisationMap_coveringHillBasis (n : ℕ) (hn : 0 < n) {L₁ : ℝ → ℝ}
    (Ψ : ODE.HillBasis L₁) (ρ φ : ℝ) :
    uniformisationMap (coveringHillBasis n hn Ψ) (ρ, φ) =
      uniformisationMap Ψ (ρ - Real.log n, (n : ℝ) * φ) := by
  apply UpperHalfPlane.ext; rw [coe_uniformisationMap, coe_uniformisationMap]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hp
  have hd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      deriv (fun s ↦ f ((n : ℝ) * s) / Real.sqrt n) φ = Real.sqrt n * deriv f ((n : ℝ) * φ) :=
    fun f hf ↦ (deriv_comp_nat_mul_div hf n φ).trans <|
      div_eq_of_eq_mul hsq (by rw [mul_right_comm, Real.mul_self_sqrt hp.le, mul_comm])
  rw [funext (coveringHillBasis_ψ₁ n hn Ψ), funext (coveringHillBasis_ψ₂ n hn Ψ),
    hd _ Ψ.contDiff_ψ₁, hd _ Ψ.contDiff_ψ₂, Real.exp_sub, Real.exp_log hp]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [Complex.ofReal_ne_zero.mpr hsq, (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0)]
  rw [show (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le, Complex.ofReal_natCast]]; ring

/-! ### 7. Large $\mathrm{PSL}(2,\mathbb{R})$ Gauge Transformations and Winding (§3.8) -/

/-- `fgBulkGaugeRel Ψ₀ Ψ₁` is $2\pi$-periodic in $\mathrm{PSL}(2,\mathbb{R})$ (§3.8). -/
theorem psl_fgBulkGaugeRel_add_period {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (hper₀ : Function.Periodic L₀ (2 * Real.pi))
    (hper₁ : Function.Periodic L₁ (2 * Real.pi))
    (hmon : (Ψ₀.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (Ψ₁.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))) (ρ φ : ℝ) :
    ((fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ + 2 * Real.pi) : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [fgBulkGaugeRel_def, fgBulkGaugeRel_def, hillGaugeField_add_period Ψ₀ hper₀ (ρ, φ),
    hillGaugeField_add_period Ψ₁ hper₁ (ρ, φ), _root_.mul_inv_rev]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hmon, mul_assoc]
  rw [← mul_assoc ((Ψ₀.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))⁻¹), inv_mul_cancel, one_mul]

/-- If $M_{\Psi_1}(2\pi)=-M_{\Psi_0}(2\pi)$, `fgBulkGaugeRel` is anti-periodic (§3.8). -/
theorem fgBulkGaugeRel_add_period_of_monodromy_eq_neg {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (hper₀ : Function.Periodic L₀ (2 * Real.pi))
    (hper₁ : Function.Periodic L₁ (2 * Real.pi))
    (hmon : Ψ₁.monodromyMatrix (2 * Real.pi) = -(Ψ₀.monodromyMatrix (2 * Real.pi))) (ρ φ : ℝ) :
    fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ + 2 * Real.pi) = -(fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ)) := by
  rw [fgBulkGaugeRel_def, fgBulkGaugeRel_def, hillGaugeField_add_period Ψ₀ hper₀ (ρ, φ),
    hillGaugeField_add_period Ψ₁ hper₁ (ρ, φ), hmon, _root_.mul_inv_rev, mul_assoc, neg_mul,
    mul_neg, inv_mul_cancel_left, mul_neg]

/-- If $M_{\Psi_1}(2\pi)=-M_{\Psi_0}(2\pi)$, `fgBulkGaugeRel` is not $\mathrm{SL}$-periodic. -/
theorem fgBulkGaugeRel_add_period_ne_of_monodromy_eq_neg {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (hper₀ : Function.Periodic L₀ (2 * Real.pi))
    (hper₁ : Function.Periodic L₁ (2 * Real.pi))
    (hmon : Ψ₁.monodromyMatrix (2 * Real.pi) = -(Ψ₀.monodromyMatrix (2 * Real.pi))) (ρ φ : ℝ) :
    fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ + 2 * Real.pi) ≠ fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ) := by
  rw [fgBulkGaugeRel_add_period_of_monodromy_eq_neg Ψ₀ Ψ₁ hper₀ hper₁ hmon ρ φ]; intro h
  have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
  have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
  simp [Matrix.SpecialLinearGroup.coe_neg] at h00 h10
  have hdet := (fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ)).det_coe
  rw [Matrix.det_fin_two, show fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ) 0 0 = 0 by linarith,
    show fgBulkGaugeRel Ψ₀ Ψ₁ (ρ, φ) 1 0 = 0 by linarith] at hdet; norm_num at hdet
private lemma hasDerivAt_half_mul (c x : ℝ) : HasDerivAt (fun s ↦ c * s / 2) (c / 2) x := by
  simpa using ((hasDerivAt_id x).const_mul c).div_const 2
private lemma deriv_cos_div_sqrt (c x : ℝ) :
    deriv (fun s ↦ Real.cos (c * s / 2) / Real.sqrt (c / 2)) x =
      -(c / 2) * Real.sin (c * x / 2) / Real.sqrt (c / 2) := by
  rw [((hasDerivAt_half_mul c x).cos.div_const (Real.sqrt (c / 2))).deriv]; ring
private lemma deriv_sin_div_sqrt (c x : ℝ) :
    deriv (fun s ↦ Real.sin (c * s / 2) / Real.sqrt (c / 2)) x =
      (c / 2) * Real.cos (c * x / 2) / Real.sqrt (c / 2) := by
  rw [((hasDerivAt_half_mul c x).sin.div_const (Real.sqrt (c / 2))).deriv]; ring

/-- Elliptic basis $(\cos(c\varphi/2)/\sqrt{c/2}, \sin(c\varphi/2)/\sqrt{c/2})$ for $c^2/4$. -/
noncomputable def ellipticHillBasis (c : ℝ) (hc : 0 < c) : ODE.HillBasis (fun _ ↦ c ^ 2 / 4) where
  ψ₁ φ := Real.cos (c * φ / 2) / Real.sqrt (c / 2)
  ψ₂ φ := Real.sin (c * φ / 2) / Real.sqrt (c / 2)
  contDiff_ψ₁ :=
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)).div_const _
  contDiff_ψ₂ :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2)).div_const _
  hill_ψ₁ φ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, funext (deriv_cos_div_sqrt c),
      ((hasDerivAt_half_mul c φ).sin.const_mul (-(c / 2)) |>.div_const _).deriv]; ring
  hill_ψ₂ φ := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, funext (deriv_sin_div_sqrt c),
      ((hasDerivAt_half_mul c φ).cos.const_mul (c / 2) |>.div_const _).deriv]; ring
  wronskian_eq_one φ := by
    rw [deriv_cos_div_sqrt, deriv_sin_div_sqrt]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < c / 2)]
    rw [Real.sq_sqrt (by positivity)]; linear_combination c * Real.cos_sq_add_sin_sq (c * φ / 2)
@[simp] theorem ellipticHillBasis_ψ₁ (c : ℝ) (hc : 0 < c) (φ : ℝ) :
    (ellipticHillBasis c hc).ψ₁ φ = Real.cos (c * φ / 2) / Real.sqrt (c / 2) := by rfl
@[simp] theorem ellipticHillBasis_ψ₂ (c : ℝ) (hc : 0 < c) (φ : ℝ) :
    (ellipticHillBasis c hc).ψ₂ φ = Real.sin (c * φ / 2) / Real.sqrt (c / 2) := by rfl

/-- Factorization $W_{\Psi(c)}(\varphi) = R(-c\varphi/2) s(-\log(c/2))$ of elliptic frame. -/
theorem wronskianMatrix_ellipticHillBasis (c : ℝ) (hc : 0 < c) (φ : ℝ) :
    ODE.wronskianMatrix (ellipticHillBasis c hc) φ =
      SpecialLinearGroup.rotation (-(c * φ / 2)) * fgScaleMat (-Real.log (c / 2)) := by
  have hexp : Real.exp (Real.log (c / 2) / 2) = Real.sqrt (c / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; ring_nf
  have hne : Real.sqrt (c / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp only [
    Fin.zero_eta, Fin.mk_one, ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
    ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_rotation, fgScaleMat_00,
    fgScaleMat_01, fgScaleMat_10, fgScaleMat_11, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_div, Real.exp_neg, hexp, Real.cos_neg,
    Real.sin_neg, mul_zero, add_zero, zero_add, neg_neg]
  · rw [ellipticHillBasis_ψ₁, div_eq_mul_inv]
  · rw [funext (ellipticHillBasis_ψ₁ c hc), deriv_cos_div_sqrt]; field_simp [hne]
    rw [Real.sq_sqrt (by positivity)]; ring
  · rw [ellipticHillBasis_ψ₂, div_eq_mul_inv]
  · rw [funext (ellipticHillBasis_ψ₂ c hc), deriv_sin_div_sqrt]; field_simp [hne]
    rw [Real.sq_sqrt (by positivity)]; ring

/-- Monodromy matrix of `ellipticHillBasis c hc` at period $2\pi$ equals `ellipticModel c`. -/
theorem monodromyMatrix_ellipticHillBasis (c : ℝ) (hc : 0 < c) :
    (ellipticHillBasis c hc).monodromyMatrix (2 * Real.pi) =
      SpecialLinearGroup.ellipticModel c := by
  rw [ODE.HillBasis.monodromyMatrix_def, wronskianMatrix_ellipticHillBasis,
    wronskianMatrix_ellipticHillBasis, mul_zero, zero_div, neg_zero,
    SpecialLinearGroup.rotation_zero, one_mul, mul_inv_cancel_right,
    SpecialLinearGroup.ellipticModel_def]; congr 1; ring

/-- Winding eq. (3.90): `fgBulkGaugeRel` between elliptic bases winds by $-(c_2-c_1)\varphi/2$. -/
theorem fgBulkGaugeRel_ellipticHillBasis {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ρ φ : ℝ) :
    fgBulkGaugeRel (ellipticHillBasis c₁ hc₁) (ellipticHillBasis c₂ hc₂) (ρ, φ) =
      fgScaleMat (Real.log (c₁ / 2) - ρ) * SpecialLinearGroup.rotation (-((c₂ - c₁) * φ / 2)) *
        fgScaleMat (ρ - Real.log (c₂ / 2)) := by
  have hg : ∀ c (hc : 0 < c), hillGaugeField (ellipticHillBasis c hc) (ρ, φ) =
      SpecialLinearGroup.rotation (-(c * φ / 2)) * fgScaleMat (ρ - Real.log (c / 2)) := by
    intro c hc; rw [hillGaugeField_def, wronskianMatrix_ellipticHillBasis, mul_assoc,
      ← fgScaleMat_add]; congr 2; ring
  rw [fgBulkGaugeRel_def, hg c₁ hc₁, hg c₂ hc₂, _root_.mul_inv_rev, fgScaleMat_inv,
    SpecialLinearGroup.rotation_inv, neg_neg, mul_assoc,
    ← mul_assoc (SpecialLinearGroup.rotation (c₁ * φ / 2)), ← SpecialLinearGroup.rotation_add,
    ← mul_assoc (fgScaleMat _)]; congr 2 <;> congr 1 <;> ring

/-- Eq. (3.90) at $c_1=\alpha+n_0, c_2=\alpha+p_0$: odd $p_0-n_0$ winds in $\mathrm{PSL}$. -/
theorem fgBulkGaugeRel_ellipticHillBasis_nat {α : ℝ} {n₀ p₀ : ℕ} (hc₁ : 0 < α + n₀)
    (hc₂ : 0 < α + p₀) (ρ φ : ℝ) :
    fgBulkGaugeRel (ellipticHillBasis (α + n₀) hc₁) (ellipticHillBasis (α + p₀) hc₂) (ρ, φ) =
      fgScaleMat (Real.log ((α + n₀) / 2) - ρ) *
        SpecialLinearGroup.rotation (-(((p₀ : ℝ) - n₀) * φ / 2)) *
        fgScaleMat (ρ - Real.log ((α + p₀) / 2)) := by
  rw [fgBulkGaugeRel_ellipticHillBasis hc₁ hc₂]; congr 2; congr 1; ring

end Papers.arxiv_2410_01302
