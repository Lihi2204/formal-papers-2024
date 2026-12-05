module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.Circuits
public import Papers.arxiv_2401_17973.MooreCriterion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Moore Boxes and Interval Certification (`algo:M`)

Formalizes Section 3.4 of
*Validated numerics for algebraic path tracking* (`arXiv:2401.17973v1`):

1. **Moore boxes (`IsMooreBox`, `mooreBox_criterion`)**: box criterion
   $-r^{-1} A f(x) + (I_n - A\, df(x + r B)) B \subseteq \rho B$ in the real $\infty$-norm and
   its bridge to Theorem 2.1 (`moore_criterion`).
2. **Interval certification (`algoMBox`, `algoM`, `lem_moore_interval`)**: Algorithm 1 (`algo:M`)
   and its soundness proof (`lem_moore_interval`, `lem_moore_interval_circuit`).

## Source correspondence

- Section 3.4, `\label{lem:moore-interval}`
  (`path-continuation.tex:498-549`): `IsMooreBox`, `mooreBox_criterion`, `algoMBox`, `algoM`,
  `lem_moore_interval`, `lem_moore_interval_circuit`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section MooreBoxes

/-- A triple `(x, r, A)` is a `ρ`-Moore box for `(f, df)` if `ρ ∈ (0, 1)`, `r > 0`, and
`-r⁻¹ A f(x) + (I_n - A df(x + r B)) B ⊆ ρ B` in `realInfNorm`. -/
@[expose]
def IsMooreBox {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (df : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) (x : Fin n → ℂ) (r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ 0 < r ∧
    ∀ u v : Fin n → ℂ, realInfNorm u ≤ 1 → realInfNorm v ≤ 1 →
      realInfNorm (-((r⁻¹ : ℂ) • (A *ᵥ f x)) + (1 - A * df (x + (r : ℂ) • u)) *ᵥ v) ≤ ρ

/-- Definitional expansion of `IsMooreBox`. -/
theorem IsMooreBox_def {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (df : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) (x : Fin n → ℂ) (r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    IsMooreBox f df ρ x r A ↔
      0 < ρ ∧ ρ < 1 ∧ 0 < r ∧
        ∀ u v : Fin n → ℂ, realInfNorm u ≤ 1 → realInfNorm v ≤ 1 →
          realInfNorm (-((r⁻¹ : ℂ) • (A *ᵥ f x)) + (1 - A * df (x + (r : ℂ) • u)) *ᵥ v) ≤ ρ :=
  Iff.rfl

private abbrev RealCoord (n : ℕ) := Fin n ⊕ Fin n → ℝ

private theorem moore_criterion_realCoord {n : ℕ} {fR : RealCoord n → RealCoord n} {ρ r : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    {xR : RealCoord n} {AR : RealCoord n →L[ℝ] RealCoord n} (hfR : ContDiff ℝ 1 fR)
    (hmooreR : ∀ u ∈ Metric.closedBall (0 : RealCoord n) r,
      ∀ v ∈ Metric.closedBall (0 : RealCoord n) r,
        -AR (fR xR) + (ContinuousLinearMap.id ℝ (RealCoord n) - AR.comp (fderiv ℝ fR (xR + u))) v ∈
          Metric.closedBall (0 : RealCoord n) (ρ * r)) :
    ∃ ζR ∈ Metric.closedBall xR r,
      fR ζR = 0 ∧
      (∀ ζ' ∈ Metric.closedBall xR r, fR ζ' = 0 → ζ' = ζR) ∧
      ‖xR - ζR‖ ≤ ρ * r ∧
      ∀ yR ∈ Metric.closedBall xR r,
        AR.IsInvertible ∧
        (fderiv ℝ fR yR).IsInvertible ∧
        ‖(fderiv ℝ fR yR).inverse.comp AR.inverse‖ ≤ (1 - ρ)⁻¹ ∧
        ‖AR‖ ≤ (1 + ρ) * ‖(fderiv ℝ fR yR).inverse‖ ∧
        (1 - ρ) * ‖yR - ζR‖ ≤ ‖AR (fR yR)‖ ∧
        ‖AR (fR yR)‖ ≤ (1 + ρ) * ‖yR - ζR‖ :=
  moore_criterion (V := RealCoord n) hρ0 hρ1 hr hfR hmooreR

/-- Bridge from `IsMooreBox` on an arithmetic circuit `C` to `moore_criterion`
over `Fin n ⊕ Fin n → ℝ` via `TauCeti.complexToRealPi`. -/
theorem mooreBox_criterion {n : ℕ} (C : ArithCircuit n n) {ρ : ℝ} {x : Fin n → ℂ} {r : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox C.eval (fun z ↦ TauCeti.jacobiMatrixAt C.toMvPolynomial z) ρ x r A) :
    ∃ ζ : Fin n → ℂ, realInfNorm (ζ - x) ≤ r ∧
      C.eval ζ = 0 ∧
      (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - x) ≤ r → C.eval ζ' = 0 → ζ' = ζ) ∧
      realInfNorm (x - ζ) ≤ ρ * r ∧
      ∀ y : Fin n → ℂ, realInfNorm (y - x) ≤ r →
        IsUnit A.det ∧
        IsUnit (TauCeti.jacobiMatrixAt C.toMvPolynomial y).det ∧
        realInfMatNorm ((TauCeti.jacobiMatrixAt C.toMvPolynomial y)⁻¹ * A⁻¹) ≤ (1 - ρ)⁻¹ ∧
        realInfMatNorm A ≤ (1 + ρ) * realInfMatNorm (TauCeti.jacobiMatrixAt C.toMvPolynomial y)⁻¹ ∧
        (1 - ρ) * realInfNorm (y - ζ) ≤ realInfNorm (A *ᵥ C.eval y) ∧
        realInfNorm (A *ᵥ C.eval y) ≤ (1 + ρ) * realInfNorm (y - ζ) := by
  rcases hm with ⟨hρ0, hρ1, hr, hbox⟩
  let fR : RealCoord n → RealCoord n :=
    fun w ↦ TauCeti.complexToRealPi (Fin n) (C.eval ((TauCeti.complexToRealPi (Fin n)).symm w))
  let xR : RealCoord n := TauCeti.complexToRealPi (Fin n) x
  let AR : RealCoord n →L[ℝ] RealCoord n := complexMatCLM A
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfR : ContDiff ℝ 1 fR :=
    (TauCeti.complexToRealPi (Fin n)).toContinuousLinearMap.contDiff.comp
      (C.contDiff_real_eval.comp
        (TauCeti.complexToRealPi (Fin n)).symm.toContinuousLinearMap.contDiff)
  have hfderiv : ∀ y : Fin n → ℂ,
      fderiv ℝ fR (TauCeti.complexToRealPi (Fin n) y) =
        complexMatCLM (TauCeti.jacobiMatrixAt C.toMvPolynomial y) := by
    intro y
    set π := TauCeti.complexToRealPi (Fin n)
    have hcomp : HasFDerivAt fR
        (π.toContinuousLinearMap.comp
          ((fderiv ℝ C.eval y).comp π.symm.toContinuousLinearMap)) (π y) := by
      have h1 : HasFDerivAt (fun w ↦ C.eval (π.symm w))
          ((fderiv ℝ C.eval y).comp π.symm.toContinuousLinearMap) (π y) := by
        have hdiff : HasFDerivAt C.eval (fderiv ℝ C.eval (π.symm (π y))) (π.symm (π y)) :=
          (C.contDiff_real_eval.differentiable one_ne_zero _).hasFDerivAt
        have hsymm : HasFDerivAt (fun w ↦ π.symm w) π.symm.toContinuousLinearMap (π y) := by
          simpa only [ContinuousLinearEquiv.coe_coe] using
            π.symm.toContinuousLinearMap.hasFDerivAt
        have hc := hdiff.comp (π y) hsymm
        rwa [π.symm_apply_apply] at hc
      exact π.toContinuousLinearMap.hasFDerivAt.comp (π y) h1
    rw [hcomp.fderiv]
    ext v k
    have hv : v = π (π.symm v) := (π.apply_symm_apply v).symm
    have happly := (complexMatCLM_apply (TauCeti.jacobiMatrixAt C.toMvPolynomial y)
      (π.symm v)).symm
    rw [← hv] at happly
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      C.fderiv_real_eval_apply]
    exact congrFun happly k
  have hmooreR : ∀ u ∈ Metric.closedBall (0 : RealCoord n) r,
      ∀ v ∈ Metric.closedBall (0 : RealCoord n) r,
        -AR (fR xR) + (ContinuousLinearMap.id ℝ (RealCoord n) - AR.comp (fderiv ℝ fR (xR + u))) v ∈
          Metric.closedBall (0 : RealCoord n) (ρ * r) := by
    intro u hu v hv
    set π := TauCeti.complexToRealPi (Fin n)
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv ⊢
    let uC : Fin n → ℂ := (r⁻¹ : ℝ) • π.symm u
    let vC : Fin n → ℂ := (r⁻¹ : ℝ) • π.symm v
    have huC : realInfNorm uC ≤ 1 := by
      rw [realInfNorm_smul, abs_of_pos (inv_pos.mpr hr), realInfNorm_def, π.apply_symm_apply]
      exact (inv_mul_le_one₀ hr).mpr hu
    have hvC : realInfNorm vC ≤ 1 := by
      rw [realInfNorm_smul, abs_of_pos (inv_pos.mpr hr), realInfNorm_def, π.apply_symm_apply]
      exact (inv_mul_le_one₀ hr).mpr hv
    have hxru : xR + u = π (x + (r : ℂ) • uC) := by
      have hru : (r : ℂ) • uC = π.symm u := by
        ext i
        simp only [uC, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
      rw [map_add, hru, π.apply_symm_apply]
    have hv_eq : v = π ((r : ℂ) • vC) := by
      have hrv : (r : ℂ) • vC = π.symm v := by
        ext i
        simp only [vC, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
      rw [hrv, π.apply_symm_apply]
    have hpt := hbox uC vC huC hvC
    set J_u := TauCeti.jacobiMatrixAt C.toMvPolynomial (x + (r : ℂ) • uC)
    have hscaled : realInfNorm
        (-((A *ᵥ C.eval x)) + (1 - A * J_u) *ᵥ ((r : ℂ) • vC)) ≤ ρ * r := by
      have hid : -((A *ᵥ C.eval x)) + (1 - A * J_u) *ᵥ ((r : ℂ) • vC) =
          r • (-((r⁻¹ : ℂ) • (A *ᵥ C.eval x)) + (1 - A * J_u) *ᵥ vC) := by
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul,
          Matrix.mulVec_smul, smul_eq_mul, mul_add, mul_neg]
        rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
      rw [hid, realInfNorm_smul, abs_of_pos hr, mul_comm]
      exact mul_le_mul_of_nonneg_right hpt hr.le
    have hπ_eq : -AR (fR xR) +
        (ContinuousLinearMap.id ℝ (RealCoord n) - AR.comp (fderiv ℝ fR (xR + u))) v =
        π (-((A *ᵥ C.eval x)) + (1 - A * J_u) *ᵥ ((r : ℂ) • vC)) := by
      have h1 : AR (fR xR) = π (A *ᵥ C.eval x) := by
        dsimp only [AR, fR, xR]
        rw [π.symm_apply_apply, complexMatCLM_apply]
      have h2 : (ContinuousLinearMap.id ℝ (RealCoord n) - AR.comp (fderiv ℝ fR (xR + u))) v =
          π ((1 - A * J_u) *ᵥ ((r : ℂ) • vC)) := by
        rw [hxru, hfderiv, hv_eq, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply]
        dsimp only [AR, J_u]
        rw [complexMatCLM_apply, complexMatCLM_apply, ← map_sub, Matrix.sub_mulVec,
          Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, h2, ← map_neg, ← map_add]
    rw [hπ_eq, ← realInfNorm_def]
    exact hscaled
  obtain ⟨ζR, hζR_mem, hfζR, huniqR, hlocR, hptR⟩ :=
    moore_criterion_realCoord hρ0 hρ1 hr hfR hmooreR
  set π := TauCeti.complexToRealPi (Fin n)
  let ζ : Fin n → ℂ := π.symm ζR
  have hζ_mem : realInfNorm (ζ - x) ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hζR_mem
    rw [realInfNorm_def, map_sub]
    change ‖π (π.symm ζR) - xR‖ ≤ r
    rwa [π.apply_symm_apply]
  have hfζ : C.eval ζ = 0 := by
    have h0 : π (C.eval ζ) = 0 := hfζR
    rw [← map_zero π] at h0
    exact π.injective h0
  have huniq : ∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - x) ≤ r → C.eval ζ' = 0 → ζ' = ζ := by
    intro ζ' hζ'_mem hfζ'
    have hmem' : π ζ' ∈ Metric.closedBall xR r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖π ζ' - π x‖ ≤ r
      rwa [← map_sub, ← realInfNorm_def]
    have hf' : fR (π ζ') = 0 := by
      dsimp only [fR]
      rw [π.symm_apply_apply, hfζ', map_zero]
    have heq : π ζ' = ζR := huniqR (π ζ') hmem' hf'
    dsimp only [ζ]
    rw [← heq, π.symm_apply_apply]
  have hloc : realInfNorm (x - ζ) ≤ ρ * r := by
    rw [realInfNorm_def, map_sub]
    change ‖xR - π (π.symm ζR)‖ ≤ ρ * r
    rwa [π.apply_symm_apply]
  refine ⟨ζ, hζ_mem, hfζ, huniq, hloc, fun y hy ↦ ?_⟩
  have hyR : π y ∈ Metric.closedBall xR r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖π y - π x‖ ≤ r
    rwa [← map_sub, ← realInfNorm_def]
  obtain ⟨hA_inv, hDf_inv, hinv_le, hA_le, hv_lo, hv_hi⟩ := hptR (π y) hyR
  rw [hfderiv y] at hDf_inv hinv_le hA_le
  have hA_det : IsUnit A.det := (complexMatCLM_isInvertible_iff A).mp hA_inv
  have hJ_det : IsUnit (TauCeti.jacobiMatrixAt C.toMvPolynomial y).det :=
    (complexMatCLM_isInvertible_iff _).mp hDf_inv
  have hinv_eq : (complexMatCLM (TauCeti.jacobiMatrixAt C.toMvPolynomial y)).inverse.comp
      (complexMatCLM A).inverse =
      complexMatCLM ((TauCeti.jacobiMatrixAt C.toMvPolynomial y)⁻¹ * A⁻¹) := by
    rw [complexMatCLM_inverse hJ_det, complexMatCLM_inverse hA_det, ← complexMatCLM_mul]
  have hJinv_eq : (complexMatCLM (TauCeti.jacobiMatrixAt C.toMvPolynomial y)).inverse =
      complexMatCLM (TauCeti.jacobiMatrixAt C.toMvPolynomial y)⁻¹ :=
    complexMatCLM_inverse hJ_det
  have hy_sub : ‖π y - ζR‖ = realInfNorm (y - ζ) := by
    rw [show ζR = π ζ from (π.apply_symm_apply ζR).symm, ← map_sub, realInfNorm_def]
  have hAy : ‖AR (fR (π y))‖ = realInfNorm (A *ᵥ C.eval y) := by
    dsimp only [AR, fR]
    rw [π.symm_apply_apply, complexMatCLM_apply, realInfNorm_def]
  rw [hinv_eq, ← realInfMatNorm_def] at hinv_le
  rw [hJinv_eq, ← realInfMatNorm_def] at hA_le
  have hA_le' : realInfMatNorm A ≤
      (1 + ρ) * realInfMatNorm (TauCeti.jacobiMatrixAt C.toMvPolynomial y)⁻¹ := by
    simpa only [AR, realInfMatNorm_def] using hA_le
  rw [hy_sub, hAy] at hv_lo hv_hi
  exact ⟨hA_det, hJ_det, hinv_le, hA_le', hv_lo, hv_hi⟩

/-- Box `K` computed in Algorithm 1 (`\label{algo:M}`, `path-continuation.tex:534`). -/
@[expose]
def algoMBox {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ComplexRectInterval :=
  let e := boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
    (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))
  let delta := boxMatSub mInt u hu0 hu1 (idMatBox n)
    (mInt.boxMatMul u hu0 hu1 (singletonMatBox A) (bdf (centeredUnitVecBox mInt u hu0 hu1 x r)))
  mInt.boxVecAdd u hu0 hu1 (AdaptiveIntervalModel.boxVecNeg e)
    (mInt.boxMatMulVec u hu0 hu1 delta (unitVecBox n))

/-- Definitional expansion of `algoMBox`. -/
theorem algoMBox_def {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    algoMBox mInt u hu0 hu1 bf bdf x r A =
      mInt.boxVecAdd u hu0 hu1
        (AdaptiveIntervalModel.boxVecNeg
          (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
            (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))))
        (mInt.boxMatMulVec u hu0 hu1
          (boxMatSub mInt u hu0 hu1 (idMatBox n)
            (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
              (bdf (centeredUnitVecBox mInt u hu0 hu1 x r))))
          (unitVecBox n)) := rfl

/-- Boolean certification test `algo:M` (`path-continuation.tex:518-542`). -/
def algoM {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) : Bool := by
  classical
  exact decide (vecBoxNorm (algoMBox mInt u hu0 hu1 bf bdf x r A) ≤ ρ)

/-- Equivalence between `algoM ... = true` and `vecBoxNorm (algoMBox ...) ≤ ρ`. -/
@[simp]
theorem algoM_eq_true_iff {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval)
    (bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval)
    (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) :
    algoM mInt u hu0 hu1 bf bdf x r A ρ = true ↔
      vecBoxNorm (algoMBox mInt u hu0 hu1 bf bdf x r A) ≤ ρ := by
  classical
  simp [algoM]

/-- Representability of `algoMBox` whenever `bf` and `bdf` preserve representability. -/
theorem rep_algoMBox {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    {bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval}
    {bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval}
    (hbf : ∀ {X}, IsRepComplexVec F X → IsRepComplexVec F (bf X))
    (hbdf : ∀ {X}, IsRepComplexVec F X → IsRepComplexMat F (bdf X))
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hx : IsRepComplexVecPt F x) (hr0 : 0 < r) (hr : r ∈ F) (hA : IsRepComplexMatPt F A) :
    IsRepComplexVec F (algoMBox mInt u hu0 hu1 bf bdf x r A) := by
  dsimp only [algoMBox]
  have he : IsRepComplexVec F
      (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))) :=
    rep_boxVecSmulReal mInt hu0 hu1 (mInt.rep_boxInvPos hu0 hu1 hr0 hr)
      (mInt.rep_boxMatMulVec hu0 hu1 (rep_singletonMatBox hA) (hbf (rep_singletonVecBox hx)))
  have hdelta : IsRepComplexMat F
      (boxMatSub mInt u hu0 hu1 (idMatBox n)
        (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
          (bdf (centeredUnitVecBox mInt u hu0 hu1 x r)))) :=
    rep_boxMatSub mInt hu0 hu1 (rep_idMatBox mInt n)
      (mInt.rep_boxMatMul hu0 hu1 (rep_singletonMatBox hA)
        (hbdf (rep_centeredUnitVecBox mInt hu0 hu1 hx hr)))
  have hneg : IsRepComplexVec F (AdaptiveIntervalModel.boxVecNeg _) :=
    mInt.rep_boxVecNeg he
  have hunit : IsRepComplexVec F (unitVecBox n) := fun _ ↦
    ⟨⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩, ⟨mInt.neg_mem mInt.one_mem, mInt.one_mem⟩⟩
  have hmul : IsRepComplexVec F (mInt.boxMatMulVec u hu0 hu1 _ (unitVecBox n)) :=
    mInt.rep_boxMatMulVec hu0 hu1 hdelta hunit
  exact mInt.rep_boxVecAdd hu0 hu1 hneg hmul

/-- **Lemma 3.2 (`\label{lem:moore-interval}`, Correctness of Algorithm 1):**
Let `f` and `df` have interval extensions `bf` and `bdf`. For any `x`, `A`, `r > 0`, and
`ρ ∈ (0, 1)`, if `algoM mInt u hu0 hu1 bf bdf x r A ρ = true`, then `(x, r, A)` is a
`ρ`-Moore box for `(f, df)`. -/
theorem lem_moore_interval {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {df : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {bf : (Fin n → ComplexRectInterval) → Fin n → ComplexRectInterval}
    {bdf : (Fin n → ComplexRectInterval) → Matrix (Fin n) (Fin n) ComplexRectInterval}
    (hbf : ∀ {X z}, memVecBox X z → memVecBox (bf X) (f z))
    (hbdf : ∀ {X z}, memVecBox X z → memMatBox (bdf X) (df z))
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (halgo : algoM mInt u hu0 hu1 bf bdf x r A ρ = true) :
    IsMooreBox f df ρ x r A := by
  refine ⟨hρ0, hρ1, hr, fun u₀ v₀ hu₀ hv₀ ↦ ?_⟩
  have hnorm : vecBoxNorm (algoMBox mInt u hu0 hu1 bf bdf x r A) ≤ ρ :=
    (algoM_eq_true_iff mInt hu0 hu1 bf bdf x r A ρ).mp halgo
  refine (realInfNorm_le_vecBoxNorm ?_).trans hnorm
  have h1 : memVecBox
      (AdaptiveIntervalModel.boxVecNeg
        (boxVecSmulReal mInt u hu0 hu1 (mInt.boxInvPos u hu0 hu1 r)
          (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) (bf (singletonVecBox x)))))
      (-((r⁻¹ : ℂ) • (A *ᵥ f x))) := by
    refine AdaptiveIntervalModel.memVecBox_boxVecNeg ?_
    have hsmul := memVecBox_boxVecSmulReal mInt hu0 hu1 (mInt.mem_boxInvPos hu0 hu1 hr)
      (mInt.memVecBox_boxMatMulVec hu0 hu1 ((memMatBox_singletonMatBox_iff A A).mpr rfl)
        (hbf ((memVecBox_singletonVecBox_iff x x).mpr rfl)))
    simpa only [Complex.ofReal_inv] using hsmul
  have h2 : memVecBox
      (mInt.boxMatMulVec u hu0 hu1
        (boxMatSub mInt u hu0 hu1 (idMatBox n)
          (mInt.boxMatMul u hu0 hu1 (singletonMatBox A)
            (bdf (centeredUnitVecBox mInt u hu0 hu1 x r))))
        (unitVecBox n))
      ((1 - A * df (x + (r : ℂ) • u₀)) *ᵥ v₀) := by
    refine mInt.memVecBox_boxMatMulVec hu0 hu1 ?_ ((memVecBox_unitVecBox_iff v₀).mpr hv₀)
    exact memMatBox_boxMatSub mInt hu0 hu1 (memMatBox_idMatBox n)
      (mInt.memMatBox_boxMatMul hu0 hu1 ((memMatBox_singletonMatBox_iff A A).mpr rfl)
        (hbdf (memVecBox_centeredUnitVecBox mInt hu0 hu1 hu₀)))
  exact mInt.memVecBox_boxVecAdd hu0 hu1 h1 h2

/-- Specialization of `lem_moore_interval` to an arithmetic circuit `C` and its forward-AD
Jacobian interval extension `C.evalJacBox`. -/
theorem lem_moore_interval_circuit {n : ℕ} (C : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (halgo : algoM mInt u hu0 hu1 (C.evalBox mInt u hu0 hu1)
      (C.evalJacBox mInt u hu0 hu1) x r A ρ = true) :
    IsMooreBox C.eval (fun z ↦ TauCeti.jacobiMatrixAt C.toMvPolynomial z) ρ x r A :=
  lem_moore_interval mInt hu0 hu1
    (fun hz ↦ C.memVecBox_evalBox mInt hu0 hu1 hz)
    (fun hz ↦ C.memMatBox_evalJacBox mInt hu0 hu1 hz)
    hρ0 hρ1 hr halgo

end MooreBoxes

end

end Papers.arxiv_2401_17973
