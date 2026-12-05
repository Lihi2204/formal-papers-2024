module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17476.Superspace
public import PaperLib.Algebra.DifferentialGraded.FilteredLie
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.RingTheory.PowerSeries.Exp

/-!
# Maurer--Cartan Equation, Gauge Group, and Twisted Differential on Eigensystems

Formalizes Section 2.2 of Losev--Sulimov
(`arXiv:2401.17476v1`):

1. **Maurer--Cartan equation**: `eigensystemMCSet` (`MC(ℋ̂)` via `TauCeti.IsShiftedMaurerCartan`)
   and equivalence with the eigenvalue problem (`mem_eigensystemMCSet_iff_exists`).
2. **Entire scalar kernels and BCH**: `phi1`, `phi2`, `realPhi1`, analytic BCH kernels
   `bchCoeff1`, `bchCoeff2` on `IsBCHRegular`, formal BCH (`bchSeries1`, `bchSeries2`,
   `formalBCHVec`), real group `RealGaugeElem`, and quotient complex gauge group `GaugeGroup`.
3. **Adjoint exponentiation and gauge action**: `adOperator`, powers `(adOperator Φ)^n`, closed
   forms and `HasSum` series of `expAd` and `phiOneAd`, left action `gaugeAction` on
   `eigensystemMCSet H`, and gauge-fixing of normalization and `im(H - E)` components.
4. **Twisted differential**: `eigensystemTwistedDiff` (`Q̃`), its DG Lie structure via
   `IsShiftedMaurerCartan.isDGLieAlgebra_twisted`, explicit matrix action, and relative
   Maurer--Cartan equivalence via `IsShiftedMaurerCartan.add_iff`.

## Main declarations

* `eigensystemCoordEquiv`, `eigensystemMCSet`, `mem_eigensystemMCSet_iff_exists`,
  `isShiftedMaurerCartan_eigensystem_iff`
* `phi1`, `phi2`, `realPhi1`, `IsBCHRegular`, `bchCoeff1`, `bchCoeff2`, `adOperator`, `expAd`,
  `phiOneAd`, `hasSum_eigensystemCoordEquiv_expAd`, `hasSum_eigensystemCoordEquiv_phiOneAd`
* `bchSeries1`, `bchSeries2`, `formalBCHVec`, `GaugeGroup`, `gradeZeroToGaugeGroup`,
  `RealGaugeElem`, `realToGaugeHom`, `erratum1_expAd_noninjective`,
  `erratum1_no_bch_with_additive_scalar`, `erratum1_no_bch_coeffs`
* `gaugeAction`, `gaugeAction_mem_eigensystemMCSet_iff`, `gaugeMulAction`,
  `gaugeAction_cancel_range`, `gaugeAction_normalize_norm`, `eigensystemTwistedDiff`,
  `isDGLieAlgebra_eigensystemTwistedDiff`, `add_mem_eigensystemMCSet_iff`

## Source correspondence

* `main.tex`: Section 2.2 (`\label{sub:maurer_cartan_equation}`,
  Definition 1 `\label{eq:mc}`, Statement 1 `\label{eq:equiv}`, Definition 2, Theorem 1,
  Corollaries 1--2).

## Formalization Notes

* `main.tex:320--352` (`arXiv:2401.17476v1`, Definition 2 and
  Remark): `\ln(\exp \Psi \exp \Phi)` is not globally well-defined or scalar-additive on
  `ℋ̂₀ = ℋ ⊕ ℂ` due to `2π i ℤ` periodicity (`erratum1_expAd_noninjective`,
  `erratum1_no_bch_with_additive_scalar`, `erratum1_no_bch_coeffs`). Repaired via `RealGaugeElem`,
  formal power series (`bchSeries1`, `bchSeries2`), analytic domain `IsBCHRegular`, and quotient
  group `GaugeGroup`.
-/

public section

namespace Papers.arxiv_2401_17476

/-! ### 1. Maurer--Cartan equation and eigenvalue equivalence -/

section MaurerCartan

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Six-component linear isomorphism `ℋ̂ ≃ₗ[ℂ] ℋ × ℋ × ℋ × ℋ × ℂ × ℂ`. -/
noncomputable def eigensystemCoordEquiv :
    EigensystemSuperspace ℋ ≃ₗ[ℂ] ℋ × ℋ × ℋ × ℋ × ℂ × ℂ where
  toFun Ψ := (comp1 Ψ, compTheta Ψ, compGhost Ψ, compGhostTheta Ψ,
    compScalar0 Ψ, compScalarGhost Ψ)
  invFun t := mkEigensystem t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv Ψ := (eigensystem_decompose Ψ).symm
  right_inv _ := by simp

@[simp] theorem eigensystemCoordEquiv_apply (Ψ : EigensystemSuperspace ℋ) :
    eigensystemCoordEquiv Ψ = (comp1 Ψ, compTheta Ψ, compGhost Ψ, compGhostTheta Ψ,
      compScalar0 Ψ, compScalarGhost Ψ) := by rfl
@[simp] theorem eigensystemCoordEquiv_symm_apply (t : ℋ × ℋ × ℋ × ℋ × ℂ × ℂ) :
    (eigensystemCoordEquiv (ℋ := ℋ)).symm t =
      mkEigensystem t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by rfl

/-- The set `MC(ℋ̂)` of degree-`1` shifted Maurer--Cartan elements of `(ℋ̂, eigensystemDiff H)`.
-/
def eigensystemMCSet (H : ℋ →ₗ[ℂ] ℋ) : Set (EigensystemSuperspace ℋ) :=
  {Ψ | TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0
    (eigensystemBracket ℋ) (eigensystemDiff H) Ψ}

theorem eigensystemMCSet_def (H : ℋ →ₗ[ℂ] ℋ) :
    eigensystemMCSet H = {Ψ | TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0
      (eigensystemBracket ℋ) (eigensystemDiff H) Ψ} := by rfl

@[simp] theorem mem_eigensystemMCSet_iff {H : ℋ →ₗ[ℂ] ℋ} {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemMCSet H ↔ TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0
      (eigensystemBracket ℋ) (eigensystemDiff H) Ψ := by rfl

/-- Explicit shifted Maurer--Cartan curvature on `ℋ̂₁`. -/
@[simp] theorem shiftedMCCurvature_eigensystem_mk (H : ℋ →ₗ[ℂ] ℋ) (ψ φ : ℋ) (E : ℂ) :
    TauCeti.shiftedMCCurvature (eigensystemBracket ℋ) (eigensystemDiff H)
        (mkEigensystem 0 ψ φ 0 0 E) = mkEigensystem 0 0 0 (H ψ - E • ψ) 0 0 := by
  rw [TauCeti.shiftedMCCurvature_eq_inv, eigensystemDiff_mkEigensystem,
    eigensystemBracket_gradeOne, smul_neg, mkEigensystem_smul, mkEigensystem_neg,
    mkEigensystem_add, ← two_smul ℂ (E • ψ), smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ),
    one_smul, mkEigensystem_inj]
  simp [sub_eq_add_neg]

theorem eigensystemMC_mkEigensystem_iff (H : ℋ →ₗ[ℂ] ℋ) (ψ φ : ℋ) (E : ℂ) :
    mkEigensystem 0 ψ φ 0 0 E ∈ eigensystemMCSet H ↔ H ψ = E • ψ := by
  rw [mem_eigensystemMCSet_iff, TauCeti.isShiftedMaurerCartan_iff, sub_zero,
    shiftedMCCurvature_eigensystem_mk, ← mkEigensystem_zero (ℋ := ℋ), mkEigensystem_inj]
  simp [mkEigensystem_mem_grading_one, sub_eq_zero]

/-- Characterization of the Maurer--Cartan locus: `Ψ ∈ MC(ℋ̂)` iff `Ψ = (θ ψ + c φ, c E)` for
some `φ : ℋ` and eigenpair `(ψ, E)` with `H ψ = E • ψ`. -/
theorem mem_eigensystemMCSet_iff_exists (H : ℋ →ₗ[ℂ] ℋ) (Ψ : EigensystemSuperspace ℋ) :
    Ψ ∈ eigensystemMCSet H ↔
      ∃ ψ φ : ℋ, ∃ E : ℂ, Ψ = mkEigensystem 0 ψ φ 0 0 E ∧ H ψ = E • ψ := by
  constructor
  · intro hΨ
    rcases mem_eigensystemGrading_one_iff.mp (mem_eigensystemMCSet_iff.mp hΨ).mem with
      ⟨h1, h4, h5⟩
    have hΨ' : Ψ = mkEigensystem 0 (compTheta Ψ) (compGhost Ψ) 0 0 (compScalarGhost Ψ) := by
      rw [eigensystem_ext_iff]; simp [h1, h4, h5]
    exact ⟨compTheta Ψ, compGhost Ψ, compScalarGhost Ψ, hΨ',
      (eigensystemMC_mkEigensystem_iff H _ _ _).mp (hΨ' ▸ hΨ)⟩
  · rintro ⟨ψ, φ, E, rfl, heig⟩; exact (eigensystemMC_mkEigensystem_iff H ψ φ E).mpr heig

/-- Direct `TauCeti.IsShiftedMaurerCartan` characterization of eigensystem solutions `H ψ = E • ψ`.
-/
theorem isShiftedMaurerCartan_eigensystem_iff (H : ℋ →ₗ[ℂ] ℋ) (Ψ : EigensystemSuperspace ℋ) :
    TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0
        (eigensystemBracket ℋ) (eigensystemDiff H) Ψ ↔
      ∃ ψ φ : ℋ, ∃ E : ℂ, Ψ = mkEigensystem 0 ψ φ 0 0 E ∧ H ψ = E • ψ :=
  mem_eigensystemMCSet_iff.symm.trans (mem_eigensystemMCSet_iff_exists H Ψ)

theorem eigensystemMC_zero_vec (H : ℋ →ₗ[ℂ] ℋ) (φ : ℋ) (E : ℂ) :
    mkEigensystem 0 0 φ 0 0 E ∈ eigensystemMCSet H :=
  (eigensystemMC_mkEigensystem_iff H 0 φ E).mpr (by simp)

end MaurerCartan

/-! ### 2. Entire scalar kernels and analytic BCH coefficients -/

section ScalarKernels

/-- Entire kernel `φ₁(z) = (exp z - 1) / z` (`φ₁(0) = 1`). -/
noncomputable def phi1 (z : ℂ) : ℂ := if z = 0 then 1 else (Complex.exp z - 1) / z
theorem phi1_def (z : ℂ) : phi1 z = if z = 0 then 1 else (Complex.exp z - 1) / z := by rfl
@[simp] theorem phi1_zero : phi1 0 = 1 := by rw [phi1_def]; simp
theorem phi1_of_ne_zero {z : ℂ} (hz : z ≠ 0) : phi1 z = (Complex.exp z - 1) / z := by
  rw [phi1_def, ite_eq_right_iff]; exact fun h ↦ absurd h hz
@[simp] theorem mul_phi1 (z : ℂ) : z * phi1 z = Complex.exp z - 1 := by
  by_cases hz : z = 0 <;> simp [phi1_of_ne_zero, hz, mul_div_cancel₀]
@[simp] theorem phi1_mul (z : ℂ) : phi1 z * z = Complex.exp z - 1 := by rw [mul_comm, mul_phi1]

theorem exp_neg_mul_phi1 (z : ℂ) : Complex.exp (-z) * phi1 z = phi1 (-z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [phi1_of_ne_zero hz, phi1_of_ne_zero (neg_ne_zero.mpr hz), mul_div_assoc', mul_sub,
      mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      ← neg_sub (Complex.exp (-z)) 1, neg_div, div_neg]

theorem phi1_eq_zero_iff (z : ℂ) :
    phi1 z = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ z = 2 * Real.pi * Complex.I * n := by
  by_cases hz : z = 0
  · subst hz; simp [Real.pi_ne_zero, Complex.I_ne_zero]
  · rw [phi1_of_ne_zero hz, div_eq_zero_iff, sub_eq_zero, Complex.exp_eq_one_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨n, fun h0 ↦ hz (by subst h0; simpa using hn),
        by linear_combination hn⟩) (absurd · hz),
      fun ⟨n, _, hn⟩ ↦ Or.inl ⟨n, by linear_combination hn⟩⟩

theorem phi1_neg_eq_zero_iff (z : ℂ) :
    phi1 (-z) = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ z = 2 * Real.pi * Complex.I * n := by
  rw [phi1_eq_zero_iff]
  constructor <;> rintro ⟨n, hn, h⟩ <;> refine ⟨-n, neg_ne_zero.mpr hn, ?_⟩ <;>
    (push_cast; linear_combination -h)

theorem hasSum_phi1 (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n + 1).factorial : ℂ)) (phi1 z) := by
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have htail :
      HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp z - 1) := by
    simpa using (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ z ^ n / (n.factorial : ℂ))).mpr hexp
  by_cases hz : z = 0
  · subst hz; rw [phi1_zero]
    convert hasSum_pi_single 0 (1 : ℂ) using 1; ext n; cases n <;> simp
  · rw [phi1_of_ne_zero hz, div_eq_inv_mul]
    simpa [pow_succ', mul_div_assoc, inv_mul_cancel_left₀ hz] using htail.mul_left z⁻¹

/-- Entire second-order kernel `φ₂(z) = (φ₁(z) - 1) / z` (`φ₂(0) = 1 / 2`). -/
noncomputable def phi2 (z : ℂ) : ℂ := if z = 0 then (2 : ℂ)⁻¹ else (phi1 z - 1) / z
theorem phi2_def (z : ℂ) : phi2 z = if z = 0 then (2 : ℂ)⁻¹ else (phi1 z - 1) / z := by rfl
@[simp] theorem phi2_zero : phi2 0 = (2 : ℂ)⁻¹ := by rw [phi2_def]; simp
theorem phi2_of_ne_zero {z : ℂ} (hz : z ≠ 0) : phi2 z = (phi1 z - 1) / z := by
  rw [phi2_def, ite_eq_right_iff]; exact fun h ↦ absurd h hz
@[simp] theorem mul_phi2 (z : ℂ) : z * phi2 z = phi1 z - 1 := by
  by_cases hz : z = 0 <;> simp [phi2_of_ne_zero, hz, mul_div_cancel₀]

theorem hasSum_phi2 (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / ((n + 2).factorial : ℂ)) (phi2 z) := by
  have htail : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 2).factorial : ℂ)) (phi1 z - 1) := by
    simpa [Nat.add_assoc] using (hasSum_nat_add_iff' 1
      (f := fun n : ℕ ↦ z ^ n / ((n + 1).factorial : ℂ))).mpr (hasSum_phi1 z)
  by_cases hz : z = 0
  · subst hz; rw [phi2_zero]
    convert hasSum_pi_single 0 ((2 : ℂ)⁻¹) using 1; ext n; cases n <;> simp [Nat.factorial]
  · rw [phi2_of_ne_zero hz, div_eq_inv_mul]
    simpa [pow_succ', mul_div_assoc, inv_mul_cancel_left₀ hz] using htail.mul_left z⁻¹

/-- Real entire kernel `φ₁(x) = (exp x - 1) / x` (`φ₁(0) = 1`), strictly positive on `ℝ`. -/
noncomputable def realPhi1 (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x
theorem realPhi1_def (x : ℝ) : realPhi1 x = if x = 0 then 1 else (Real.exp x - 1) / x := by rfl
@[simp] theorem realPhi1_zero : realPhi1 0 = 1 := by rw [realPhi1_def]; simp
theorem realPhi1_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realPhi1 x = (Real.exp x - 1) / x := by
  rw [realPhi1_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx

theorem realPhi1_pos (x : ℝ) : 0 < realPhi1 x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realPhi1_of_ne_zero hx.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)) hx
  · simp
  · rw [realPhi1_of_ne_zero hx.ne']; exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) hx

theorem realPhi1_ne_zero (x : ℝ) : realPhi1 x ≠ 0 := (realPhi1_pos x).ne'

@[simp] theorem phi1_ofReal (x : ℝ) : phi1 (x : ℂ) = (realPhi1 x : ℂ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [phi1_of_ne_zero (Complex.ofReal_ne_zero.mpr hx), realPhi1_of_ne_zero hx]
    push_cast [Complex.ofReal_exp]; rfl

theorem exp_neg_mul_realPhi1 (x : ℝ) : Real.exp (-x) * realPhi1 x = realPhi1 (-x) := by
  simpa [← Complex.ofReal_exp, ← Complex.ofReal_neg, phi1_ofReal] using
    congrArg Complex.re (exp_neg_mul_phi1 (x : ℂ))

/-- Analytic regularity condition `z ∉ 2π i (ℤ \ {0})` for complex BCH composition. -/
def IsBCHRegular (z : ℂ) : Prop := ∀ n : ℤ, n ≠ 0 → z ≠ 2 * Real.pi * Complex.I * n
theorem isBCHRegular_def (z : ℂ) :
    IsBCHRegular z = ∀ n : ℤ, n ≠ 0 → z ≠ 2 * Real.pi * Complex.I * n := by rfl
@[simp] theorem isBCHRegular_iff {z : ℂ} : IsBCHRegular z ↔ phi1 (-z) ≠ 0 := by
  rw [isBCHRegular_def, ne_eq, phi1_neg_eq_zero_iff]; simp
theorem isBCHRegular_ofReal (x : ℝ) : IsBCHRegular (x : ℂ) := by
  rw [isBCHRegular_iff, ← Complex.ofReal_neg, phi1_ofReal, Complex.ofReal_ne_zero]
  exact realPhi1_ne_zero (-x)

/-- First complex BCH scalar kernel `f₁(E, ℰ) = φ₁(-E) / φ₁(-(E + ℰ))`. -/
noncomputable def bchCoeff1 (E ℰ : ℂ) : ℂ := phi1 (-E) / phi1 (-(E + ℰ))
/-- Second complex BCH scalar kernel `f₂(E, ℰ) = exp(-E) φ₁(-ℰ) / φ₁(-(E + ℰ))`. -/
noncomputable def bchCoeff2 (E ℰ : ℂ) : ℂ := Complex.exp (-E) * phi1 (-ℰ) / phi1 (-(E + ℰ))
/-- First real BCH scalar kernel `f₁(E, ℰ)` on `ℝ`. -/
noncomputable def realBchCoeff1 (E ℰ : ℝ) : ℝ := realPhi1 (-E) / realPhi1 (-(E + ℰ))
/-- Second real BCH scalar kernel `f₂(E, ℰ)` on `ℝ`. -/
noncomputable def realBchCoeff2 (E ℰ : ℝ) : ℝ :=
  Real.exp (-E) * realPhi1 (-ℰ) / realPhi1 (-(E + ℰ))

theorem bchCoeff1_def (E ℰ : ℂ) : bchCoeff1 E ℰ = phi1 (-E) / phi1 (-(E + ℰ)) := by rfl
theorem bchCoeff2_def (E ℰ : ℂ) :
    bchCoeff2 E ℰ = Complex.exp (-E) * phi1 (-ℰ) / phi1 (-(E + ℰ)) := by rfl

@[simp] theorem bchCoeff1_ofReal (E ℰ : ℝ) :
    bchCoeff1 (E : ℂ) (ℰ : ℂ) = (realBchCoeff1 E ℰ : ℂ) := by
  simp [bchCoeff1_def, realBchCoeff1, ← Complex.ofReal_add, ← Complex.ofReal_neg]
@[simp] theorem bchCoeff2_ofReal (E ℰ : ℝ) :
    bchCoeff2 (E : ℂ) (ℰ : ℂ) = (realBchCoeff2 E ℰ : ℂ) := by
  simp [bchCoeff2_def, realBchCoeff2, ← Complex.ofReal_exp, ← Complex.ofReal_add,
    ← Complex.ofReal_neg]

theorem phi1_neg_add_mul_bchCoeff1 {E ℰ : ℂ} (h : IsBCHRegular (E + ℰ)) :
    phi1 (-(E + ℰ)) * bchCoeff1 E ℰ = phi1 (-E) := mul_div_cancel₀ _ (isBCHRegular_iff.mp h)
theorem phi1_neg_add_mul_bchCoeff2 {E ℰ : ℂ} (h : IsBCHRegular (E + ℰ)) :
    phi1 (-(E + ℰ)) * bchCoeff2 E ℰ = Complex.exp (-E) * phi1 (-ℰ) :=
  mul_div_cancel₀ _ (isBCHRegular_iff.mp h)

theorem bchCoeff1_add_bchCoeff2_self {E : ℂ} (h : IsBCHRegular (E + E)) :
    bchCoeff1 E E + bchCoeff2 E E = 2 := by
  rw [bchCoeff1_def, bchCoeff2_def, ← add_div, div_eq_iff (isBCHRegular_iff.mp h)]
  by_cases hE : E = 0
  · subst hE; norm_num
  · have h2E : E + E ≠ 0 := fun h0 ↦ hE (by linear_combination (1 / 2 : ℂ) * h0)
    rw [phi1_of_ne_zero (neg_ne_zero.mpr hE), phi1_of_ne_zero (neg_ne_zero.mpr h2E),
      show -(E + E) = (-E) + (-E) by ring, Complex.exp_add]
    field_simp [hE, h2E]; ring

end ScalarKernels

/-! ### 3. Adjoint operator `adOperator`, powers, `expAd`, `phiOneAd`, and `HasSum` -/

section AdjointExponentiation

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Adjoint linear operator `ad_Φ = {Φ, ·}` on `EigensystemSuperspace ℋ`. -/
noncomputable def adOperator (Φ : EigensystemSuperspace ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ := eigensystemBracket ℋ Φ
theorem adOperator_def (Φ : EigensystemSuperspace ℋ) :
    adOperator Φ = eigensystemBracket ℋ Φ := by rfl
@[simp] theorem adOperator_apply (Φ Ψ : EigensystemSuperspace ℋ) :
    adOperator Φ Ψ = eigensystemBracket ℋ Φ Ψ := by rfl

theorem adOperator_mkEigensystem (φ ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (ℰ E₁ E₂ : ℂ) :
    adOperator (mkEigensystem φ 0 0 0 ℰ 0) (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (E₁ • φ - ℰ • ψ₁) (-(ℰ • ψ₂)) (-(ℰ • ψ₃) + E₂ • φ)
        (-(ℰ • ψ₄)) 0 0 := by simp [sub_eq_add_neg, add_comm]

/-- Explicit `2 × 2` block action of `ad_Φ` for `Φ ∈ ℋ̂₀` on `ℋ̂₁`. -/
theorem adOperator_gradeZero_on_gradeOne (φ ψ φc : ℋ) (ℰ E : ℂ) :
    adOperator (mkEigensystem φ 0 0 0 ℰ 0) (mkEigensystem 0 ψ φc 0 0 E) =
      mkEigensystem 0 (-(ℰ • ψ)) (-(ℰ • φc) + E • φ) 0 0 0 := by
  simp [sub_eq_add_neg, add_comm]

theorem adOperator_pow_succ_mkEigensystem (φ : ℋ) (ℰ : ℂ) (n : ℕ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    ((adOperator (mkEigensystem φ 0 0 0 ℰ 0)) ^ (n + 1))
        (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem ((-ℰ) ^ (n + 1) • ψ₁ + (-ℰ) ^ n • E₁ • φ) ((-ℰ) ^ (n + 1) • ψ₂)
        ((-ℰ) ^ (n + 1) • ψ₃ + (-ℰ) ^ n • E₂ • φ) ((-ℰ) ^ (n + 1) • ψ₄) 0 0 := by
  induction n with
  | zero => rw [zero_add, pow_one, adOperator_mkEigensystem]; simp [sub_eq_add_neg, add_comm]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, adOperator_mkEigensystem]
    simp only [zero_smul, zero_sub, add_zero, smul_add, neg_add, ← neg_smul, smul_smul, pow_succ',
      ← neg_mul, mul_left_comm (-ℰ), mul_comm ((-ℰ) ^ n), mul_assoc]

theorem adOperator_pow_eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ) (φ : ℋ) (ℰ : ℂ) (n : ℕ) :
    ((adOperator (mkEigensystem φ 0 0 0 ℰ 0)) ^ n)
        (eigensystemDiff H (mkEigensystem φ 0 0 0 ℰ 0)) =
      mkEigensystem 0 0 ((-ℰ) ^ n • H φ) 0 0 0 := by
  rw [eigensystemDiff_mkEigensystem]
  cases n with
  | zero => simp [one_apply_eq_self]
  | succ n => rw [adOperator_pow_succ_mkEigensystem]; simp

/-- Closed-form exponential `exp(ad_Φ)` for `Φ ∈ ℋ̂₀`. -/
noncomputable def expAd (Φ : EigensystemSuperspace ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := mkEigensystem
    (Complex.exp (-compScalar0 Φ) • comp1 Ψ + phi1 (-compScalar0 Φ) • compScalar0 Ψ • comp1 Φ)
    (Complex.exp (-compScalar0 Φ) • compTheta Ψ)
    (Complex.exp (-compScalar0 Φ) • compGhost Ψ +
      phi1 (-compScalar0 Φ) • compScalarGhost Ψ • comp1 Φ)
    (Complex.exp (-compScalar0 Φ) • compGhostTheta Ψ) (compScalar0 Ψ) (compScalarGhost Ψ)
  map_add' _ _ := by
    simp only [map_add, smul_add, add_smul, mkEigensystem_add]; rw [mkEigensystem_inj]
    exact ⟨by abel, rfl, by abel, rfl, rfl, rfl⟩
  map_smul' z _ := by
    simp only [map_smul, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply, mkEigensystem_smul]
    rw [mkEigensystem_inj]
    exact ⟨by rw [mul_comm _ z, mul_left_comm _ z], by rw [mul_comm _ z],
      by rw [mul_comm _ z, mul_left_comm _ z], by rw [mul_comm _ z], rfl, rfl⟩

theorem expAd_def (Φ Ψ : EigensystemSuperspace ℋ) :
    expAd Φ Ψ = mkEigensystem
      (Complex.exp (-compScalar0 Φ) • comp1 Ψ + phi1 (-compScalar0 Φ) • compScalar0 Ψ • comp1 Φ)
      (Complex.exp (-compScalar0 Φ) • compTheta Ψ)
      (Complex.exp (-compScalar0 Φ) • compGhost Ψ +
        phi1 (-compScalar0 Φ) • compScalarGhost Ψ • comp1 Φ)
      (Complex.exp (-compScalar0 Φ) • compGhostTheta Ψ)
      (compScalar0 Ψ) (compScalarGhost Ψ) := by rfl

@[simp] theorem expAd_mkEigensystem (φ ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (ℰ E₁ E₂ : ℂ) :
    expAd (mkEigensystem φ 0 0 0 ℰ 0) (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (Complex.exp (-ℰ) • ψ₁ + phi1 (-ℰ) • E₁ • φ) (Complex.exp (-ℰ) • ψ₂)
        (Complex.exp (-ℰ) • ψ₃ + phi1 (-ℰ) • E₂ • φ) (Complex.exp (-ℰ) • ψ₄) E₁ E₂ := by
  simp [expAd_def]

@[simp] theorem expAd_zero : expAd (0 : EigensystemSuperspace ℋ) = LinearMap.id := by
  refine LinearMap.ext fun Ψ ↦ ?_
  conv_lhs => rw [eigensystem_decompose Ψ, ← mkEigensystem_zero]
  simp only [expAd_mkEigensystem, neg_zero, Complex.exp_zero, one_smul, phi1_zero, smul_zero,
    add_zero, LinearMap.id_apply]
  exact (eigensystem_decompose Ψ).symm

/-- Closed-form `(1 - exp(ad_Φ)) / ad_Φ` for `Φ ∈ ℋ̂₀`. -/
noncomputable def phiOneAd (Φ : EigensystemSuperspace ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := mkEigensystem
    (-(phi1 (-compScalar0 Φ) • comp1 Ψ + phi2 (-compScalar0 Φ) • compScalar0 Ψ • comp1 Φ))
    (-(phi1 (-compScalar0 Φ) • compTheta Ψ))
    (-(phi1 (-compScalar0 Φ) • compGhost Ψ +
      phi2 (-compScalar0 Φ) • compScalarGhost Ψ • comp1 Φ))
    (-(phi1 (-compScalar0 Φ) • compGhostTheta Ψ)) (-compScalar0 Ψ) (-compScalarGhost Ψ)
  map_add' _ _ := by
    simp only [map_add, smul_add, add_smul, neg_add, mkEigensystem_add]; rw [mkEigensystem_inj]
    exact ⟨by abel, rfl, by abel, rfl, rfl, rfl⟩
  map_smul' z _ := by
    simp only [map_smul, smul_eq_mul, smul_add, smul_neg, smul_smul, RingHom.id_apply,
      mkEigensystem_smul]
    rw [mkEigensystem_inj]
    exact ⟨by rw [mul_comm _ z, mul_left_comm _ z], by rw [mul_comm _ z],
      by rw [mul_comm _ z, mul_left_comm _ z], by rw [mul_comm _ z], by ring, by ring⟩

theorem phiOneAd_def (Φ Ψ : EigensystemSuperspace ℋ) :
    phiOneAd Φ Ψ = mkEigensystem
      (-(phi1 (-compScalar0 Φ) • comp1 Ψ + phi2 (-compScalar0 Φ) • compScalar0 Ψ • comp1 Φ))
      (-(phi1 (-compScalar0 Φ) • compTheta Ψ))
      (-(phi1 (-compScalar0 Φ) • compGhost Ψ +
        phi2 (-compScalar0 Φ) • compScalarGhost Ψ • comp1 Φ))
      (-(phi1 (-compScalar0 Φ) • compGhostTheta Ψ)) (-compScalar0 Ψ) (-compScalarGhost Ψ) := by
  rfl

@[simp] theorem phiOneAd_mkEigensystem (φ ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (ℰ E₁ E₂ : ℂ) :
    phiOneAd (mkEigensystem φ 0 0 0 ℰ 0) (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (-(phi1 (-ℰ) • ψ₁ + phi2 (-ℰ) • E₁ • φ)) (-(phi1 (-ℰ) • ψ₂))
        (-(phi1 (-ℰ) • ψ₃ + phi2 (-ℰ) • E₂ • φ)) (-(phi1 (-ℰ) • ψ₄)) (-E₁) (-E₂) := by
  simp [phiOneAd_def]

@[simp] theorem phiOneAd_zero : phiOneAd (0 : EigensystemSuperspace ℋ) = -LinearMap.id := by
  refine LinearMap.ext fun Ψ ↦ ?_
  conv_lhs => rw [eigensystem_decompose Ψ, ← mkEigensystem_zero]
  simp only [phiOneAd_mkEigensystem, neg_zero, phi1_zero, one_smul, smul_zero, add_zero,
    LinearMap.neg_apply, LinearMap.id_apply, ← mkEigensystem_neg]
  exact congrArg Neg.neg (eigensystem_decompose Ψ).symm

private lemma grading_zero_eq {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) :
    Φ = mkEigensystem (comp1 Φ) 0 0 0 (compScalar0 Φ) 0 := by
  rcases mem_eigensystemGrading_zero_iff.mp hΦ with ⟨h2, h3, h4, h6⟩
  rw [eigensystem_ext_iff]; simp [h2, h3, h4, h6]

/-- Algebraic identity `ad_Φ ∘ ((1 - exp(ad_Φ)) / ad_Φ) = 1 - exp(ad_Φ)` for `Φ ∈ ℋ̂₀`. -/
theorem adOperator_phiOneAd {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) (Ψ : EigensystemSuperspace ℋ) :
    adOperator Φ (phiOneAd Φ Ψ) = Ψ - expAd Φ Ψ := by
  rw [grading_zero_eq hΦ, eigensystem_decompose Ψ]
  simp only [phiOneAd_mkEigensystem, adOperator_mkEigensystem, expAd_mkEigensystem,
    mkEigensystem_sub, sub_self]
  rw [mkEigensystem_inj]
  have hm1 (ℰ : ℂ) (v : ℋ) : -(ℰ • -(phi1 (-ℰ) • v)) = v - Complex.exp (-ℰ) • v := by
    rw [smul_neg, neg_neg, smul_smul,
      show ℰ * phi1 (-ℰ) = 1 - Complex.exp (-ℰ) by linear_combination -mul_phi1 (-ℰ),
      sub_smul, one_smul]
  have hm2 (ℰ E : ℂ) (v φ : ℋ) :
      (-E) • φ - ℰ • -(phi1 (-ℰ) • v + phi2 (-ℰ) • E • φ) =
        v - (Complex.exp (-ℰ) • v + phi1 (-ℰ) • E • φ) := by
    rw [smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul,
      show ℰ * phi1 (-ℰ) = 1 - Complex.exp (-ℰ) by linear_combination -mul_phi1 (-ℰ),
      show ℰ * phi2 (-ℰ) = 1 - phi1 (-ℰ) by linear_combination -mul_phi2 (-ℰ),
      sub_smul, sub_smul, one_smul, one_smul, neg_smul]; abel
  exact ⟨hm2 _ _ _ _, hm1 _ _, by rw [add_comm, ← sub_eq_add_neg]; exact hm2 _ _ _ _,
    hm1 _ _, rfl, rfl⟩

/-- Algebraic identity `((1 - exp(ad_Φ)) / ad_Φ) ∘ ad_Φ = 1 - exp(ad_Φ)` for `Φ ∈ ℋ̂₀`. -/
theorem phiOneAd_adOperator {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) (Ψ : EigensystemSuperspace ℋ) :
    phiOneAd Φ (adOperator Φ Ψ) = Ψ - expAd Φ Ψ := by
  rw [grading_zero_eq hΦ, eigensystem_decompose Ψ]
  simp only [adOperator_mkEigensystem, phiOneAd_mkEigensystem, expAd_mkEigensystem,
    mkEigensystem_sub, zero_smul, smul_zero, add_zero, neg_zero, sub_self]
  rw [mkEigensystem_inj]
  have h1 (ℰ : ℂ) (v : ℋ) : -(phi1 (-ℰ) • -(ℰ • v)) = v - Complex.exp (-ℰ) • v := by
    rw [smul_neg, neg_neg, smul_smul, mul_comm,
      show ℰ * phi1 (-ℰ) = 1 - Complex.exp (-ℰ) by linear_combination -mul_phi1 (-ℰ),
      sub_smul, one_smul]
  have h2 (ℰ E : ℂ) (v φ : ℋ) :
      -(phi1 (-ℰ) • (E • φ - ℰ • v)) = v - (Complex.exp (-ℰ) • v + phi1 (-ℰ) • E • φ) := by
    rw [smul_sub, smul_smul, smul_smul, mul_comm (phi1 (-ℰ)) ℰ,
      show ℰ * phi1 (-ℰ) = 1 - Complex.exp (-ℰ) by linear_combination -mul_phi1 (-ℰ),
      sub_smul, one_smul]; abel
  exact ⟨h2 _ _ _ _, h1 _ _, by rw [add_comm, ← sub_eq_add_neg]; exact h2 _ _ _ _,
    h1 _ _, rfl, rfl⟩

theorem phiOneAd_eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ) (φ : ℋ) (ℰ : ℂ) :
    phiOneAd (mkEigensystem φ 0 0 0 ℰ 0) (eigensystemDiff H (mkEigensystem φ 0 0 0 ℰ 0)) =
      mkEigensystem 0 0 (-(phi1 (-ℰ) • H φ)) 0 0 0 := by simp

/-- Analytic BCH composition of `expAd` on `E + ℰ ∉ 2π i (ℤ \ {0})`. -/
theorem expAd_comp_expAd_of_isBCHRegular (ψ φ : ℋ) {E ℰ : ℂ} (hreg : IsBCHRegular (E + ℰ)) :
    (expAd (mkEigensystem ψ 0 0 0 E 0)).comp (expAd (mkEigensystem φ 0 0 0 ℰ 0)) =
      expAd (mkEigensystem (bchCoeff1 E ℰ • ψ + bchCoeff2 E ℰ • φ) 0 0 0 (E + ℰ) 0) := by
  refine LinearMap.ext fun Ψ ↦ ?_; rw [eigensystem_decompose Ψ]
  simp only [LinearMap.comp_apply, expAd_mkEigensystem, neg_add, Complex.exp_add]
  rw [mkEigensystem_inj]
  have h1 : phi1 (-E + -ℰ) * bchCoeff1 E ℰ = phi1 (-E) := by
    rw [← neg_add]; exact phi1_neg_add_mul_bchCoeff1 hreg
  have h2 : phi1 (-E + -ℰ) * bchCoeff2 E ℰ = Complex.exp (-E) * phi1 (-ℰ) := by
    rw [← neg_add]; exact phi1_neg_add_mul_bchCoeff2 hreg
  have aux (v : ℋ) (s : ℂ) :
      Complex.exp (-E) • (Complex.exp (-ℰ) • v + phi1 (-ℰ) • s • φ) + phi1 (-E) • s • ψ =
        (Complex.exp (-E) * Complex.exp (-ℰ)) • v +
          phi1 (-E + -ℰ) • s • (bchCoeff1 E ℰ • ψ + bchCoeff2 E ℰ • φ) := by
    simp only [smul_add, smul_smul]
    rw [show phi1 (-E + -ℰ) * (s * bchCoeff1 E ℰ) = phi1 (-E) * s by
        rw [mul_left_comm, h1, mul_comm],
      show phi1 (-E + -ℰ) * (s * bchCoeff2 E ℰ) = Complex.exp (-E) * (phi1 (-ℰ) * s) by
        rw [mul_left_comm, h2]; ring]; abel
  exact ⟨aux _ _, smul_smul _ _ _, aux _ _, smul_smul _ _ _, rfl, rfl⟩

end AdjointExponentiation

section NormedSeries

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

private lemma hasSum_exp_add_phi1 (z : ℂ) (v w : ℋ) :
    HasSum (fun n : ℕ ↦ match n with
      | 0 => v | k + 1 => ((k + 1).factorial : ℂ)⁻¹ • (z ^ (k + 1) • v + z ^ k • w))
      (Complex.exp z • v + phi1 z • w) := by
  have hexp : HasSum (fun n : ℕ ↦ (z ^ n / (n.factorial : ℂ)) • v) (Complex.exp z • v) := by
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp z).smul_const v
  let g : ℕ → ℋ := fun n ↦ match n with | 0 => 0 | k + 1 => (z ^ k / ((k + 1).factorial : ℂ)) • w
  have hphi : HasSum g (phi1 z • w) := by
    rw [← hasSum_nat_add_iff' (k := 1) (f := g)]; simpa [g] using (hasSum_phi1 z).smul_const w
  convert hexp.add hphi using 1; ext n; cases n with
  | zero => simp [g] | succ k => simp only [g, smul_add, smul_smul, div_eq_inv_mul]

private lemma hasSum_neg_phi1_add_phi2 (z : ℂ) (v w : ℋ) :
    HasSum (fun n : ℕ ↦ -(((n + 1).factorial : ℂ)⁻¹ • (match n with
      | 0 => v | k + 1 => z ^ (k + 1) • v + z ^ k • w))) (-(phi1 z • v + phi2 z • w)) := by
  have h1 : HasSum (fun n : ℕ ↦ -((z ^ n / ((n + 1).factorial : ℂ)) • v)) (-(phi1 z • v)) :=
    ((hasSum_phi1 z).smul_const v).neg
  let g : ℕ → ℋ := fun n ↦ match n with
    | 0 => 0 | k + 1 => -((z ^ k / ((k + 2).factorial : ℂ)) • w)
  have h2 : HasSum g (-(phi2 z • w)) := by
    rw [← hasSum_nat_add_iff' (k := 1) (f := g)]
    simpa [g, Nat.add_assoc] using ((hasSum_phi2 z).smul_const w).neg
  convert h1.add h2 using 1
  · ext n; cases n with
    | zero => simp [g]
    | succ k =>
      simp only [g, smul_add, smul_smul, div_eq_inv_mul, neg_add_rev, Nat.add_assoc]
      rw [add_comm]
  · rw [neg_add]

private lemma hasSum_coord_series {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) (Ψ : EigensystemSuperspace ℋ)
    (a : ℕ → ℂ) (lv : ℋ → ℋ → ℋ) (ls : ℂ → ℂ)
    (hv : ∀ v w : ℋ, HasSum (fun n : ℕ ↦ a n • match n with
      | 0 => v | k + 1 => (-compScalar0 Φ) ^ (k + 1) • v + (-compScalar0 Φ) ^ k • w) (lv v w))
    (hs : ∀ c : ℂ, a 0 • c = ls c) :
    HasSum (fun n : ℕ ↦ a n • eigensystemCoordEquiv ((adOperator Φ ^ n) Ψ))
      (lv (comp1 Ψ) (compScalar0 Ψ • comp1 Φ), lv (compTheta Ψ) 0,
        lv (compGhost Ψ) (compScalarGhost Ψ • comp1 Φ), lv (compGhostTheta Ψ) 0,
        ls (compScalar0 Ψ), ls (compScalarGhost Ψ)) := by
  set Φ₀ := mkEigensystem (comp1 Φ) 0 0 0 (compScalar0 Φ) 0
  set Ψ₀ := mkEigensystem (comp1 Ψ) (compTheta Ψ) (compGhost Ψ) (compGhostTheta Ψ)
    (compScalar0 Ψ) (compScalarGhost Ψ)
  have hΦeq : Φ = Φ₀ := grading_zero_eq hΦ
  have hΨeq : Ψ = Ψ₀ := eigensystem_decompose Ψ
  have hp1 (f : EigensystemSuperspace ℋ →ₗ[ℂ] ℋ) (v w : ℋ) (h0 : f Ψ₀ = v)
      (hrec : ∀ k : ℕ, f ((adOperator Φ₀ ^ (k + 1)) Ψ₀) =
        (-compScalar0 Φ) ^ (k + 1) • v + (-compScalar0 Φ) ^ k • w) :
      HasSum (fun n : ℕ ↦ a n • f ((adOperator Φ ^ n) Ψ)) (lv v w) := by
    rw [hΦeq, hΨeq]; convert hv v w using 1
    ext n; cases n with | zero => simp [one_apply_eq_self, h0] | succ k => rw [hrec k]
  have hp2 (f : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ) (c : ℂ) (h0 : f Ψ₀ = c)
      (hrec : ∀ k : ℕ, f ((adOperator Φ₀ ^ (k + 1)) Ψ₀) = 0) :
      HasSum (fun n : ℕ ↦ a n • f ((adOperator Φ ^ n) Ψ)) (ls c) := by
    rw [hΦeq, hΨeq]
    have hp : (fun n : ℕ ↦ a n • f ((adOperator Φ₀ ^ n) Ψ₀)) = Pi.single 0 (ls c) := by
      ext n; cases n with
      | zero => simp only [pow_zero, one_apply_eq_self, h0, Pi.single_eq_same]; exact hs c
      | succ k => simp [hrec k]
    rw [hp]; exact hasSum_pi_single 0 (ls c)
  have h1 := hp1 comp1 (comp1 Ψ) (compScalar0 Ψ • comp1 Φ) (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, comp1_mkEigensystem])
  have h2 := hp1 compTheta (compTheta Ψ) 0 (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, compTheta_mkEigensystem, smul_zero,
      add_zero])
  have h3 := hp1 compGhost (compGhost Ψ) (compScalarGhost Ψ • comp1 Φ) (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, compGhost_mkEigensystem])
  have h4 := hp1 compGhostTheta (compGhostTheta Ψ) 0 (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, compGhostTheta_mkEigensystem, smul_zero,
      add_zero])
  have h5 := hp2 compScalar0 (compScalar0 Ψ) (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, compScalar0_mkEigensystem])
  have h6 := hp2 compScalarGhost (compScalarGhost Ψ) (by simp [Ψ₀])
    (fun k ↦ by rw [adOperator_pow_succ_mkEigensystem, compScalarGhost_mkEigensystem])
  simpa [eigensystemCoordEquiv_apply] using
    h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6))))

/-- Infinite series convergence `∑ (ad_Φ)^n Ψ / n! = expAd Φ Ψ` in `ℋ⁴ × ℂ²` for `Φ ∈ ℋ̂₀`. -/
theorem hasSum_eigensystemCoordEquiv_expAd {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) (Ψ : EigensystemSuperspace ℋ) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • eigensystemCoordEquiv ((adOperator Φ ^ n) Ψ))
      (eigensystemCoordEquiv (expAd Φ Ψ)) := by
  simpa [eigensystemCoordEquiv_apply, expAd_def] using hasSum_coord_series hΦ Ψ
    (fun n ↦ (n.factorial : ℂ)⁻¹)
    (fun v w ↦ Complex.exp (-compScalar0 Φ) • v + phi1 (-compScalar0 Φ) • w) id
    (fun v w ↦ by
      convert hasSum_exp_add_phi1 (-compScalar0 Φ) v w using 1
      ext n; cases n with | zero => simp | succ k => simp [smul_add, smul_smul])
    (fun _ ↦ by simp)

/-- Infinite series convergence `-∑ (ad_Φ)^n Ψ / (n+1)! = phiOneAd Φ Ψ` in `ℋ⁴ × ℂ²`. -/
theorem hasSum_eigensystemCoordEquiv_phiOneAd {Φ : EigensystemSuperspace ℋ}
    (hΦ : Φ ∈ eigensystemGrading ℋ 0) (Ψ : EigensystemSuperspace ℋ) :
    HasSum (fun n : ℕ ↦ -(((n + 1).factorial : ℂ)⁻¹ •
        eigensystemCoordEquiv ((adOperator Φ ^ n) Ψ)))
      (eigensystemCoordEquiv (phiOneAd Φ Ψ)) := by
  simpa [eigensystemCoordEquiv_apply, phiOneAd_def, neg_smul] using hasSum_coord_series hΦ Ψ
    (fun n ↦ -(((n + 1).factorial : ℂ)⁻¹))
    (fun v w ↦ -(phi1 (-compScalar0 Φ) • v + phi2 (-compScalar0 Φ) • w)) (-·)
    (fun v w ↦ by
      convert hasSum_neg_phi1_add_phi2 (-compScalar0 Φ) v w using 1
      ext n; cases n with | zero => simp | succ k => simp [neg_smul, add_comm])
    (fun _ ↦ by simp)

theorem hasSum_eigensystemCoordEquiv_phiOneAd_diff (H : ℋ →ₗ[ℂ] ℋ)
    {Φ : EigensystemSuperspace ℋ} (hΦ : Φ ∈ eigensystemGrading ℋ 0) :
    HasSum (fun n : ℕ ↦ -(((n + 1).factorial : ℂ)⁻¹ •
        eigensystemCoordEquiv ((adOperator Φ ^ n) (eigensystemDiff H Φ))))
      (eigensystemCoordEquiv (phiOneAd Φ (eigensystemDiff H Φ))) :=
  hasSum_eigensystemCoordEquiv_phiOneAd hΦ (eigensystemDiff H Φ)

end NormedSeries

/-! ### 4. Formal BCH series, `RealGaugeElem`, `GaugeGroup`, and periodicity counterexamples -/

section GaugeGroupsAndBCH

/-- Formal power series `φ₁(X) = ∑_{n≥0} Xⁿ / (n + 1)!` in `PowerSeries ℂ`. -/
noncomputable def phi1Series : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (1 / ((n + 1).factorial : ℂ))
@[simp] theorem coeff_phi1Series (n : ℕ) :
    PowerSeries.coeff n phi1Series = (1 / ((n + 1).factorial : ℂ)) := by
  rw [phi1Series, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_phi1Series : PowerSeries.constantCoeff phi1Series = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phi1Series]; simp
theorem X_mul_phi1Series : PowerSeries.X * phi1Series = PowerSeries.exp ℂ - 1 := by
  ext n; cases n with | zero => simp | succ n => simp [PowerSeries.coeff_exp]
theorem isUnit_rescale_phi1Series (z : ℂ) : IsUnit (PowerSeries.rescale z phi1Series) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [PowerSeries.constantCoeff_rescale, constantCoeff_phi1Series]; exact isUnit_one)

/-- First formal BCH coefficient series `f₁(X E, X ℰ)` in `PowerSeries ℂ`. -/
noncomputable def bchSeries1 (E ℰ : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale (-E) phi1Series * ((isUnit_rescale_phi1Series (-(E + ℰ))).unit⁻¹.val)
/-- Second formal BCH coefficient series `f₂(X E, X ℰ)` in `PowerSeries ℂ`. -/
noncomputable def bchSeries2 (E ℰ : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale (-E) (PowerSeries.exp ℂ) * PowerSeries.rescale (-ℰ) phi1Series *
    ((isUnit_rescale_phi1Series (-(E + ℰ))).unit⁻¹.val)

theorem formalBCH_mul_identity (E ℰ : ℂ) :
    PowerSeries.rescale (-E) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (-ℰ) (PowerSeries.exp ℂ) =
      PowerSeries.rescale (-(E + ℰ)) (PowerSeries.exp ℂ) ∧
    PowerSeries.X * (PowerSeries.rescale (-(E + ℰ)) phi1Series * bchSeries1 E ℰ) =
      PowerSeries.X * PowerSeries.rescale (-E) phi1Series ∧
    PowerSeries.X * (PowerSeries.rescale (-(E + ℰ)) phi1Series * bchSeries2 E ℰ) =
      PowerSeries.rescale (-E) (PowerSeries.exp ℂ) *
        (PowerSeries.X * PowerSeries.rescale (-ℰ) phi1Series) := by
  have hu := (isUnit_rescale_phi1Series (-(E + ℰ))).mul_val_inv
  refine ⟨by rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add], ?_, ?_⟩
  · rw [bchSeries1, mul_left_comm (PowerSeries.rescale (-(E + ℰ)) phi1Series), hu, mul_one]
  · rw [bchSeries2, mul_left_comm (PowerSeries.rescale (-(E + ℰ)) phi1Series), hu, mul_one,
      mul_left_comm PowerSeries.X]

/-- Order-`n` vector term in the formal Baker--Campbell--Hausdorff series for `(X Φ₁) · (X Φ₂)`. -/
noncomputable def formalBCHVec {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (E ℰ : ℂ) (ψ φ : ℋ) (n : ℕ) : ℋ :=
  PowerSeries.coeff n (PowerSeries.X * bchSeries1 E ℰ) • ψ +
    PowerSeries.coeff n (PowerSeries.X * bchSeries2 E ℰ) • φ

private lemma coeff_bchSeries_low (E ℰ : ℂ) :
    (PowerSeries.coeff 0 (bchSeries1 E ℰ) = 1 ∧
     PowerSeries.coeff 1 (bchSeries1 E ℰ) = ℰ / 2 ∧
     PowerSeries.coeff 2 (bchSeries1 E ℰ) = (ℰ ^ 2 - E * ℰ) / 12) ∧
    (PowerSeries.coeff 0 (bchSeries2 E ℰ) = 1 ∧
     PowerSeries.coeff 1 (bchSeries2 E ℰ) = -E / 2 ∧
     PowerSeries.coeff 2 (bchSeries2 E ℰ) = (E ^ 2 - E * ℰ) / 12) := by
  have hu := (isUnit_rescale_phi1Series (-(E + ℰ))).mul_val_inv
  have hmul1 : PowerSeries.rescale (-(E + ℰ)) phi1Series * bchSeries1 E ℰ =
      PowerSeries.rescale (-E) phi1Series := by rw [bchSeries1, mul_left_comm, hu, mul_one]
  have hmul2 : PowerSeries.rescale (-(E + ℰ)) phi1Series * bchSeries2 E ℰ =
      PowerSeries.rescale (-E) (PowerSeries.exp ℂ) * PowerSeries.rescale (-ℰ) phi1Series := by
    rw [bchSeries2, mul_left_comm, hu, mul_one]
  have step (p : PowerSeries ℂ) (c0 c1 c2 : ℂ) (h0 : PowerSeries.coeff 0 p = c0)
      (h1 : PowerSeries.coeff 1 p = c1) (h2 : PowerSeries.coeff 2 p = c2)
      (f : PowerSeries ℂ) (hf : PowerSeries.rescale (-(E + ℰ)) phi1Series * f = p) :
      PowerSeries.coeff 0 f = c0 ∧ PowerSeries.coeff 1 f = c1 + (E + ℰ) / 2 * c0 ∧
      PowerSeries.coeff 2 f = c2 + (E + ℰ) / 2 * (c1 + (E + ℰ) / 2 * c0) -
        (E + ℰ) ^ 2 / 6 * c0 := by
    have e0 := congrArg (PowerSeries.coeff 0) hf
    have e1 := congrArg (PowerSeries.coeff 1) hf
    have e2 := congrArg (PowerSeries.coeff 2) hf
    rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_rescale,
      coeff_phi1Series] at e0 e1 e2
    norm_num [Nat.factorial] at e0 e1 e2
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at e0 e1 e2
    have f1 : PowerSeries.coeff 1 f = c1 + (E + ℰ) / 2 * c0 := by
      rw [e0] at e1; linear_combination e1
    rw [e0, f1] at e2; exact ⟨e0, f1, by linear_combination e2⟩
  have s1 := step _ 1 (-E / 2) ((-E) ^ 2 / 6)
    (by simp) (by simp [PowerSeries.coeff_rescale]; ring)
    (by simp [PowerSeries.coeff_rescale, Nat.factorial]; ring) _ hmul1
  have s2 := step _ 1 (-(E + ℰ / 2)) ((E ^ 2 + E * ℰ + ℰ ^ 2 / 3) / 2)
    (by simp)
    (by simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; ring)
    (by simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.factorial]; ring) _ hmul2
  exact ⟨⟨s1.1, by rw [s1.2.1]; ring, by rw [s1.2.2]; ring⟩,
    ⟨s2.1, by rw [s2.2.1]; ring, by rw [s2.2.2]; ring⟩⟩

theorem formalBCHVec_low_orders {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (E ℰ : ℂ) (ψ φ : ℋ) :
    formalBCHVec E ℰ ψ φ 0 = 0 ∧
    formalBCHVec E ℰ ψ φ 1 = ψ + φ ∧
    formalBCHVec E ℰ ψ φ 2 =
      (2 : ℂ)⁻¹ • comp1 (eigensystemBracket ℋ (mkEigensystem ψ 0 0 0 E 0)
        (mkEigensystem φ 0 0 0 ℰ 0)) ∧
    formalBCHVec E ℰ ψ φ 3 = (12 : ℂ)⁻¹ •
      (comp1 (eigensystemBracket ℋ (mkEigensystem ψ 0 0 0 E 0)
        (eigensystemBracket ℋ (mkEigensystem ψ 0 0 0 E 0) (mkEigensystem φ 0 0 0 ℰ 0))) +
       comp1 (eigensystemBracket ℋ (mkEigensystem φ 0 0 0 ℰ 0)
        (eigensystemBracket ℋ (mkEigensystem φ 0 0 0 ℰ 0) (mkEigensystem ψ 0 0 0 E 0)))) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := coeff_bchSeries_low E ℰ
  refine ⟨by simp [formalBCHVec], ?_, ?_, ?_⟩
  · simp [formalBCHVec, PowerSeries.coeff_succ_X_mul, a0, b0]
  · simp only [formalBCHVec, PowerSeries.coeff_succ_X_mul, a1, b1,
      eigensystemBracket_mkEigensystem, comp1_mkEigensystem, div_eq_inv_mul]; module
  · simp only [formalBCHVec, PowerSeries.coeff_succ_X_mul, a2, b2,
      eigensystemBracket_mkEigensystem, comp1_mkEigensystem, zero_smul, zero_sub,
      div_eq_inv_mul, sq]; module

/-- Quotient complex gauge group `ℋ ⋊ ℂˣ` with `(a, u) * (b, v) = (a + u • b, u v)`. -/
@[ext] structure GaugeGroup (ℋ : Type*) where
  /-- Affine shift component in `ℋ`. -/
  shift : ℋ
  /-- Multiplicative scaling unit in `ℂˣ`. -/
  unit : ℂˣ

section GaugeGroupOps

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Multiplication in `GaugeGroup ℋ`: `(a, u) * (b, v) = (a + u • b, u v)`. -/
@[expose] def GaugeGroup.mulOp (g₁ g₂ : GaugeGroup ℋ) : GaugeGroup ℋ :=
  ⟨g₁.shift + (g₁.unit : ℂ) • g₂.shift, g₁.unit * g₂.unit⟩
/-- Inversion in `GaugeGroup ℋ`: `(a, u)⁻¹ = (-u⁻¹ • a, u⁻¹)`. -/
@[expose] def GaugeGroup.invOp (g : GaugeGroup ℋ) : GaugeGroup ℋ :=
  ⟨-((g.unit⁻¹ : ℂˣ) : ℂ) • g.shift, g.unit⁻¹⟩

instance instGroupGaugeGroup : Group (GaugeGroup ℋ) where
  one := ⟨0, 1⟩
  mul := GaugeGroup.mulOp
  inv := GaugeGroup.invOp
  mul_assoc g₁ g₂ g₃ :=
    GaugeGroup.ext (by
      change (GaugeGroup.mulOp (GaugeGroup.mulOp g₁ g₂) g₃).shift =
        (GaugeGroup.mulOp g₁ (GaugeGroup.mulOp g₂ g₃)).shift
      simp [GaugeGroup.mulOp, smul_add, smul_smul, add_assoc]) (mul_assoc _ _ _)
  one_mul g := GaugeGroup.ext (by
    change (GaugeGroup.mulOp ⟨0, 1⟩ g).shift = g.shift; simp [GaugeGroup.mulOp]) (one_mul _)
  mul_one g := GaugeGroup.ext (by
    change (GaugeGroup.mulOp g ⟨0, 1⟩).shift = g.shift; simp [GaugeGroup.mulOp]) (mul_one _)
  inv_mul_cancel g := GaugeGroup.ext (by
    change (GaugeGroup.mulOp (GaugeGroup.invOp g) g).shift = 0
    simp only [GaugeGroup.mulOp, GaugeGroup.invOp, inv_mul_cancel]; module) (inv_mul_cancel _)

@[simp] theorem GaugeGroup.one_shift : (1 : GaugeGroup ℋ).shift = 0 := by rfl
@[simp] theorem GaugeGroup.one_unit : (1 : GaugeGroup ℋ).unit = 1 := by rfl
@[simp] theorem GaugeGroup.mul_shift (g₁ g₂ : GaugeGroup ℋ) :
    (g₁ * g₂).shift = g₁.shift + (g₁.unit : ℂ) • g₂.shift := by rfl
@[simp] theorem GaugeGroup.mul_unit (g₁ g₂ : GaugeGroup ℋ) :
    (g₁ * g₂).unit = g₁.unit * g₂.unit := by rfl
@[simp] theorem GaugeGroup.inv_shift (g : GaugeGroup ℋ) :
    (g⁻¹).shift = -((g.unit⁻¹ : ℂˣ) : ℂ) • g.shift := by rfl
@[simp] theorem GaugeGroup.inv_unit (g : GaugeGroup ℋ) : (g⁻¹).unit = g.unit⁻¹ := by rfl

/-- Canonical quotient map `(φ, ℰ) ↦ (φ₁(-ℰ) • φ, exp(-ℰ))` from `ℋ̂₀` to `GaugeGroup ℋ`. -/
noncomputable def gradeZeroToGaugeGroup (φ : ℋ) (ℰ : ℂ) : GaugeGroup ℋ :=
  ⟨phi1 (-ℰ) • φ, ⟨Complex.exp (-ℰ), Complex.exp ℰ,
    by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero],
    by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩⟩
@[simp] theorem gradeZeroToGaugeGroup_shift (φ : ℋ) (ℰ : ℂ) :
    (gradeZeroToGaugeGroup φ ℰ).shift = phi1 (-ℰ) • φ := by rfl
@[simp] theorem gradeZeroToGaugeGroup_unit (φ : ℋ) (ℰ : ℂ) :
    ((gradeZeroToGaugeGroup φ ℰ).unit : ℂ) = Complex.exp (-ℰ) := by rfl

theorem gradeZeroToGaugeGroup_surjective :
    Function.Surjective (fun p : ℋ × ℂ ↦ gradeZeroToGaugeGroup p.1 p.2) := by
  rintro ⟨a, u⟩
  by_cases hu : (u : ℂ) = 1
  · exact ⟨(a, 0), GaugeGroup.ext (by simp) (Units.ext (by simp [hu]))⟩
  · refine ⟨((phi1 (Complex.log (u : ℂ)))⁻¹ • a, -Complex.log (u : ℂ)), ?_⟩
    have hne : phi1 (Complex.log (u : ℂ)) ≠ 0 := by
      rw [ne_eq, phi1_eq_zero_iff]; rintro ⟨n, _, h⟩; apply hu
      rw [← Complex.exp_log u.ne_zero, h, mul_comm, Complex.exp_int_mul,
        Complex.exp_two_pi_mul_I, one_zpow]
    exact GaugeGroup.ext (by simp [smul_smul, mul_inv_cancel₀ hne])
      (Units.ext (by simp [Complex.exp_log u.ne_zero]))

theorem gradeZeroToGaugeGroup_mul_of_isBCHRegular (ψ φ : ℋ) {E ℰ : ℂ}
    (hreg : IsBCHRegular (E + ℰ)) :
    gradeZeroToGaugeGroup ψ E * gradeZeroToGaugeGroup φ ℰ =
      gradeZeroToGaugeGroup (bchCoeff1 E ℰ • ψ + bchCoeff2 E ℰ • φ) (E + ℰ) := by
  refine GaugeGroup.ext ?_ (Units.ext (by simp [← Complex.exp_add, add_comm]))
  simp only [GaugeGroup.mul_shift, gradeZeroToGaugeGroup_shift, gradeZeroToGaugeGroup_unit,
    smul_add, smul_smul, mul_comm (phi1 (-(E + ℰ)))]
  rw [mul_comm (bchCoeff1 E ℰ), phi1_neg_add_mul_bchCoeff1 hreg,
    mul_comm (bchCoeff2 E ℰ), phi1_neg_add_mul_bchCoeff2 hreg]

end GaugeGroupOps

/-- Real degree-`0` gauge Lie group `RealGaugeElem ℋ` (`ℋ ⊕ ℝ`) equipped with the global exact
Baker--Campbell--Hausdorff group product. -/
@[ext] structure RealGaugeElem (ℋ : Type*) where
  /-- Real gauge vector component `ψ ∈ ℋ`. -/
  vec : ℋ
  /-- Real energy-shift component `E ∈ ℝ`. -/
  scalar : ℝ

section RealGaugeOps

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Embed a real gauge element `(ψ, E)` into `ℋ̂₀`. -/
def RealGaugeElem.toSuperspace (x : RealGaugeElem ℋ) : EigensystemSuperspace ℋ :=
  mkEigensystem x.vec 0 0 0 (x.scalar : ℂ) 0
@[simp] theorem RealGaugeElem.toSuperspace_mem_grading_zero (x : RealGaugeElem ℋ) :
    x.toSuperspace ∈ eigensystemGrading ℋ 0 :=
  mkEigensystem_mem_grading_zero x.vec (x.scalar : ℂ)

/-- Map `RealGaugeElem ℋ → GaugeGroup ℋ` sending `(ψ, E)` to `(φ₁(-E) • ψ, exp(-E))`. -/
noncomputable def realToGauge (x : RealGaugeElem ℋ) : GaugeGroup ℋ :=
  ⟨(realPhi1 (-x.scalar) : ℂ) • x.vec, ⟨(Real.exp (-x.scalar) : ℂ), (Real.exp x.scalar : ℂ),
    by rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one],
    by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]⟩⟩
@[simp] theorem realToGauge_shift (x : RealGaugeElem ℋ) :
    (realToGauge x).shift = (realPhi1 (-x.scalar) : ℂ) • x.vec := by rfl
@[simp] theorem realToGauge_unit (x : RealGaugeElem ℋ) :
    ((realToGauge x).unit : ℂ) = (Real.exp (-x.scalar) : ℂ) := by rfl

theorem realToGauge_eq_gradeZeroToGaugeGroup (x : RealGaugeElem ℋ) :
    realToGauge x = gradeZeroToGaugeGroup x.vec (x.scalar : ℂ) :=
  GaugeGroup.ext (by simp [← Complex.ofReal_neg])
    (Units.ext (by simp [← Complex.ofReal_neg, ← Complex.ofReal_exp]))

theorem realToGauge_injective : Function.Injective (realToGauge (ℋ := ℋ)) := by
  intro x y hxy
  have hre := congrArg (fun g : GaugeGroup ℋ ↦ (g.unit : ℂ).re) hxy
  simp only [realToGauge_unit, Complex.ofReal_re] at hre
  have hsc : x.scalar = y.scalar := neg_inj.mp (Real.exp_injective hre)
  have hs : (realPhi1 (-x.scalar) : ℂ) • x.vec = (realPhi1 (-x.scalar) : ℂ) • y.vec := by
    simpa [hsc] using congrArg GaugeGroup.shift hxy
  exact RealGaugeElem.ext (smul_right_injective ℋ
    (Complex.ofReal_ne_zero.mpr (realPhi1_ne_zero (-x.scalar))) hs) hsc

/-- Global BCH multiplication in `RealGaugeElem ℋ`. -/
@[expose] noncomputable def RealGaugeElem.mulOp (x y : RealGaugeElem ℋ) : RealGaugeElem ℋ :=
  ⟨(realBchCoeff1 x.scalar y.scalar : ℂ) • x.vec +
    (realBchCoeff2 x.scalar y.scalar : ℂ) • y.vec, x.scalar + y.scalar⟩
/-- Inversion in `RealGaugeElem ℋ`. -/
@[expose] def RealGaugeElem.invOp (x : RealGaugeElem ℋ) : RealGaugeElem ℋ := ⟨-x.vec, -x.scalar⟩

noncomputable instance instGroupRealGaugeElem : Group (RealGaugeElem ℋ) where
  one := ⟨0, 0⟩
  mul := RealGaugeElem.mulOp
  inv := RealGaugeElem.invOp
  mul_assoc x y z := by
    apply realToGauge_injective
    have hmul (a b : RealGaugeElem ℋ) :
        realToGauge (RealGaugeElem.mulOp a b) = realToGauge a * realToGauge b := by
      rw [realToGauge_eq_gradeZeroToGaugeGroup, realToGauge_eq_gradeZeroToGaugeGroup,
        realToGauge_eq_gradeZeroToGaugeGroup, RealGaugeElem.mulOp, Complex.ofReal_add,
        gradeZeroToGaugeGroup_mul_of_isBCHRegular a.vec b.vec
          (by simpa [← Complex.ofReal_add] using isBCHRegular_ofReal (a.scalar + b.scalar))]
      simp
    change realToGauge (RealGaugeElem.mulOp (RealGaugeElem.mulOp x y) z) =
      realToGauge (RealGaugeElem.mulOp x (RealGaugeElem.mulOp y z))
    rw [hmul, hmul, hmul, hmul, mul_assoc]
  one_mul x := RealGaugeElem.ext (by
    change (RealGaugeElem.mulOp ⟨0, 0⟩ x).vec = x.vec
    simp [RealGaugeElem.mulOp, realBchCoeff1, realBchCoeff2, div_self (realPhi1_ne_zero _)])
    (zero_add _)
  mul_one x := RealGaugeElem.ext (by
    change (RealGaugeElem.mulOp x ⟨0, 0⟩).vec = x.vec
    simp [RealGaugeElem.mulOp, realBchCoeff1, realBchCoeff2, div_self (realPhi1_ne_zero _)])
    (add_zero _)
  inv_mul_cancel x := by
    refine RealGaugeElem.ext ?_ (neg_add_cancel _)
    have hb : realBchCoeff2 (-x.scalar) x.scalar = realPhi1 x.scalar := by
      rw [realBchCoeff2, neg_neg, neg_add_cancel, neg_zero, realPhi1_zero, div_one]
      simpa using exp_neg_mul_realPhi1 (-x.scalar)
    change (RealGaugeElem.mulOp (RealGaugeElem.invOp x) x).vec = 0
    simp only [RealGaugeElem.mulOp, RealGaugeElem.invOp, realBchCoeff1, neg_neg, neg_add_cancel,
      neg_zero, realPhi1_zero, div_one, hb, smul_neg]

@[simp] theorem RealGaugeElem.one_vec : (1 : RealGaugeElem ℋ).vec = 0 := by rfl
@[simp] theorem RealGaugeElem.one_scalar : (1 : RealGaugeElem ℋ).scalar = 0 := by rfl
@[simp] theorem RealGaugeElem.mul_vec (x y : RealGaugeElem ℋ) :
    (x * y).vec = (realBchCoeff1 x.scalar y.scalar : ℂ) • x.vec +
      (realBchCoeff2 x.scalar y.scalar : ℂ) • y.vec := by rfl
@[simp] theorem RealGaugeElem.mul_scalar (x y : RealGaugeElem ℋ) :
    (x * y).scalar = x.scalar + y.scalar := by rfl
@[simp] theorem RealGaugeElem.inv_vec (x : RealGaugeElem ℋ) : (x⁻¹).vec = -x.vec := by rfl
@[simp] theorem RealGaugeElem.inv_scalar (x : RealGaugeElem ℋ) :
    (x⁻¹).scalar = -x.scalar := by rfl

/-- Injective group homomorphism `RealGaugeElem ℋ →* GaugeGroup ℋ`. -/
noncomputable def realToGaugeHom : RealGaugeElem ℋ →* GaugeGroup ℋ where
  toFun := realToGauge
  map_one' := GaugeGroup.ext (by simp) (Units.ext (by simp))
  map_mul' x y := by
    rw [realToGauge_eq_gradeZeroToGaugeGroup, realToGauge_eq_gradeZeroToGaugeGroup,
      realToGauge_eq_gradeZeroToGaugeGroup, RealGaugeElem.mul_vec, RealGaugeElem.mul_scalar,
      Complex.ofReal_add, gradeZeroToGaugeGroup_mul_of_isBCHRegular x.vec y.vec
        (by simpa [← Complex.ofReal_add] using isBCHRegular_ofReal (x.scalar + y.scalar))]
    simp

@[simp] theorem realToGaugeHom_apply (x : RealGaugeElem ℋ) :
    realToGaugeHom x = realToGauge x := by rfl
theorem realToGaugeHom_injective : Function.Injective (@realToGaugeHom ℋ _ _) :=
  realToGauge_injective

theorem expAd_realGaugeElem_mul (x y : RealGaugeElem ℋ) :
    (expAd x.toSuperspace).comp (expAd y.toSuperspace) = expAd (x * y).toSuperspace := by
  have hreg : IsBCHRegular ((x.scalar : ℂ) + (y.scalar : ℂ)) := by
    simpa [← Complex.ofReal_add] using isBCHRegular_ofReal (x.scalar + y.scalar)
  simpa [RealGaugeElem.toSuperspace, RealGaugeElem.mul_vec, RealGaugeElem.mul_scalar,
    Complex.ofReal_add] using expAd_comp_expAd_of_isBCHRegular x.vec y.vec hreg

end RealGaugeOps

end GaugeGroupsAndBCH

/-! #### Periodicity counterexamples to global complex BCH on `ℋ̂₀` -/

section Erratum1

/-- `expAd` is not injective on `ℋ̂₀`: `(0, 2π i) ≠ 0` has `exp(ad_{(0, 2π i)}) = exp(ad_0)`. -/
theorem erratum1_expAd_noninjective :
    let Φp : EigensystemSuperspace ℂ := mkEigensystem 0 0 0 0 (2 * Real.pi * Complex.I) 0
    Φp ∈ eigensystemGrading ℂ 0 ∧ Φp ≠ 0 ∧ expAd Φp = expAd 0 := by
  refine ⟨mkEigensystem_mem_grading_zero _ _, ?_, ?_⟩
  · intro h; simpa [Real.pi_ne_zero, Complex.I_ne_zero] using congrArg compScalar0 h
  · refine LinearMap.ext fun Ψ ↦ ?_; rw [eigensystem_decompose Ψ]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    simp [expAd_mkEigensystem, hexp]

/-- Periodicity counterexample: at `Φ₁ = (1, π i)` and `Φ₂ = (0, π i)` in `ℋ̂₀` (`ℋ = ℂ`),
there is no `X ∈ ℋ̂₀` with additive scalar `compScalar0 X = compScalar0 Φ₁ + compScalar0 Φ₂`
such that `expAd X = expAd Φ₁ ∘ expAd Φ₂`. -/
theorem erratum1_no_bch_with_additive_scalar :
    let Φ₁ : EigensystemSuperspace ℂ := mkEigensystem 1 0 0 0 (Real.pi * Complex.I) 0
    let Φ₂ : EigensystemSuperspace ℂ := mkEigensystem 0 0 0 0 (Real.pi * Complex.I) 0
    Φ₁ ∈ eigensystemGrading ℂ 0 ∧ Φ₂ ∈ eigensystemGrading ℂ 0 ∧
    ¬ ∃ X : EigensystemSuperspace ℂ, X ∈ eigensystemGrading ℂ 0 ∧
      compScalar0 X = compScalar0 Φ₁ + compScalar0 Φ₂ ∧
      expAd X = (expAd Φ₁).comp (expAd Φ₂) := by
  refine ⟨mkEigensystem_mem_grading_zero _ _, mkEigensystem_mem_grading_zero _ _, ?_⟩
  rintro ⟨X, hX0, hXsc, hXexp⟩
  have hsc : compScalar0 X = 2 * Real.pi * Complex.I := by
    rw [compScalar0_mkEigensystem, compScalar0_mkEigensystem] at hXsc; linear_combination hXsc
  have hphi2pi : phi1 (-(2 * Real.pi * Complex.I)) = 0 :=
    (phi1_neg_eq_zero_iff _).mpr ⟨1, one_ne_zero, by simp⟩
  have hphipi : phi1 (-(Real.pi * Complex.I)) ≠ 0 := by
    intro h0; rcases (phi1_neg_eq_zero_iff _).mp h0 with ⟨n, _, hEq⟩
    have h1 : (1 : ℂ) = 2 * (n : ℂ) := by
      apply mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        Complex.I_ne_zero)
      linear_combination hEq
    have hre : (1 : ℤ) = 2 * n := by exact_mod_cast congrArg Complex.re h1
    omega
  have hev := LinearMap.congr_fun hXexp (mkEigensystem 0 0 0 0 0 1)
  rw [grading_zero_eq hX0, hsc] at hev
  simp only [expAd_mkEigensystem, LinearMap.comp_apply, one_smul, smul_zero, add_zero,
    hphi2pi, zero_smul, mkEigensystem_inj, true_and, and_true] at hev
  exact hphipi (by simpa using hev.symm)

/-- No binary operation on `ℋ̂₀` (`ℋ = ℂ`) simultaneously has additive scalar components and
intertwines `expAd` with operator composition. -/
theorem erratum1_no_scalar_additive_bch_mul :
    ¬ ∃ m : EigensystemSuperspace ℂ → EigensystemSuperspace ℂ → EigensystemSuperspace ℂ,
      (∀ x ∈ eigensystemGrading ℂ 0, ∀ y ∈ eigensystemGrading ℂ 0,
        m x y ∈ eigensystemGrading ℂ 0 ∧ compScalar0 (m x y) = compScalar0 x + compScalar0 y ∧
        expAd (m x y) = (expAd x).comp (expAd y)) := by
  rintro ⟨m, hm⟩
  obtain ⟨h1, h2, hno⟩ := erratum1_no_bch_with_additive_scalar
  obtain ⟨hm0, hms, hme⟩ := hm _ h1 _ h2; exact hno ⟨_, hm0, hms, hme⟩

/-- Non-existence of scalar BCH coefficients `f₁, f₂ : ℂ` realizing the adjoint exponential
product at `E = ℰ = π i`. -/
theorem erratum1_no_bch_coeffs :
    let Φ₁ : EigensystemSuperspace ℂ := mkEigensystem 1 0 0 0 (Real.pi * Complex.I) 0
    let Φ₂ : EigensystemSuperspace ℂ := mkEigensystem 0 0 0 0 (Real.pi * Complex.I) 0
    ¬ ∃ f₁ f₂ : ℂ,
      expAd (mkEigensystem (f₁ • (1 : ℂ) + f₂ • (0 : ℂ)) 0 0 0
        (Real.pi * Complex.I + Real.pi * Complex.I) 0) =
      (expAd Φ₁).comp (expAd Φ₂) := by
  dsimp only; rintro ⟨f₁, f₂, hf⟩
  exact erratum1_no_bch_with_additive_scalar.2.2
    ⟨_, mkEigensystem_mem_grading_zero _ _, by simp, hf⟩

end Erratum1

/-! ### 5. Left gauge action on `MC(ℋ̂)` and gauge fixing -/

section GaugeAction

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Left gauge action `g • Ψ` of `g : GaugeGroup ℋ` on `EigensystemSuperspace ℋ`. -/
noncomputable def gaugeAction (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    (Ψ : EigensystemSuperspace ℋ) : EigensystemSuperspace ℋ :=
  mkEigensystem ((g.unit : ℂ) • comp1 Ψ + compScalar0 Ψ • g.shift) ((g.unit : ℂ) • compTheta Ψ)
    ((g.unit : ℂ) • compGhost Ψ + compScalarGhost Ψ • g.shift - H g.shift)
    ((g.unit : ℂ) • compGhostTheta Ψ) (compScalar0 Ψ) (compScalarGhost Ψ)

theorem gaugeAction_def (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ) (Ψ : EigensystemSuperspace ℋ) :
    gaugeAction H g Ψ = mkEigensystem
      ((g.unit : ℂ) • comp1 Ψ + compScalar0 Ψ • g.shift) ((g.unit : ℂ) • compTheta Ψ)
      ((g.unit : ℂ) • compGhost Ψ + compScalarGhost Ψ • g.shift - H g.shift)
      ((g.unit : ℂ) • compGhostTheta Ψ) (compScalar0 Ψ) (compScalarGhost Ψ) := by rfl

@[simp] theorem gaugeAction_mkEigensystem (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    gaugeAction H g (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem ((g.unit : ℂ) • ψ₁ + E₁ • g.shift) ((g.unit : ℂ) • ψ₂)
        ((g.unit : ℂ) • ψ₃ + E₂ • g.shift - H g.shift) ((g.unit : ℂ) • ψ₄) E₁ E₂ := by
  simp [gaugeAction_def]

@[simp] theorem compTheta_gaugeAction (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    (Ψ : EigensystemSuperspace ℋ) :
    compTheta (gaugeAction H g Ψ) = (g.unit : ℂ) • compTheta Ψ := by simp [gaugeAction_def]
@[simp] theorem compGhost_gaugeAction (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    (Ψ : EigensystemSuperspace ℋ) :
    compGhost (gaugeAction H g Ψ) =
      (g.unit : ℂ) • compGhost Ψ + compScalarGhost Ψ • g.shift - H g.shift := by
  simp [gaugeAction_def]
@[simp] theorem compScalarGhost_gaugeAction (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    (Ψ : EigensystemSuperspace ℋ) :
    compScalarGhost (gaugeAction H g Ψ) = compScalarGhost Ψ := by simp [gaugeAction_def]

/-- Connection between `gaugeAction` and `((1 - exp(ad_Φ))/ad_Φ)(Q Φ) + exp(ad_Φ) Ψ`. -/
theorem gaugeAction_eq_phiOneAd_add_expAd (H : ℋ →ₗ[ℂ] ℋ) (φ : ℋ) (ℰ : ℂ)
    (Ψ : EigensystemSuperspace ℋ) :
    gaugeAction H (gradeZeroToGaugeGroup φ ℰ) Ψ =
      phiOneAd (mkEigensystem φ 0 0 0 ℰ 0) (eigensystemDiff H (mkEigensystem φ 0 0 0 ℰ 0)) +
        expAd (mkEigensystem φ 0 0 0 ℰ 0) Ψ := by
  rw [eigensystem_decompose Ψ]
  simp only [gaugeAction_mkEigensystem, gradeZeroToGaugeGroup_shift, gradeZeroToGaugeGroup_unit,
    phiOneAd_eigensystemDiff, expAd_mkEigensystem, mkEigensystem_add, zero_add,
    map_smul, smul_comm (compScalar0 Ψ) (phi1 (-ℰ)),
    smul_comm (compScalarGhost Ψ) (phi1 (-ℰ))]
  rw [mkEigensystem_inj]
  exact ⟨rfl, rfl, by rw [sub_eq_add_neg, add_comm (-((phi1 (-ℰ)) • H φ))], rfl, rfl, rfl⟩

@[simp] theorem gaugeAction_one (H : ℋ →ₗ[ℂ] ℋ) (Ψ : EigensystemSuperspace ℋ) :
    gaugeAction H 1 Ψ = Ψ := by
  conv_lhs => rw [eigensystem_decompose Ψ]
  simp only [gaugeAction_mkEigensystem, GaugeGroup.one_unit, Units.val_one, one_smul,
    GaugeGroup.one_shift, smul_zero, add_zero, map_zero, sub_zero]
  exact (eigensystem_decompose Ψ).symm

theorem gaugeAction_mul (H : ℋ →ₗ[ℂ] ℋ) (g₁ g₂ : GaugeGroup ℋ)
    (Ψ : EigensystemSuperspace ℋ) :
    gaugeAction H (g₁ * g₂) Ψ = gaugeAction H g₁ (gaugeAction H g₂ Ψ) := by
  rw [eigensystem_decompose Ψ]
  simp only [gaugeAction_mkEigensystem, GaugeGroup.mul_unit, GaugeGroup.mul_shift, Units.val_mul,
    smul_add, smul_sub, smul_smul, map_add, map_smul, mul_comm (compScalar0 Ψ),
    mul_comm (compScalarGhost Ψ)]
  rw [mkEigensystem_inj]; exact ⟨by abel, rfl, by abel, rfl, rfl, rfl⟩

theorem gaugeAction_mem_grading_one (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    {Ψ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemGrading ℋ 1) :
    gaugeAction H g Ψ ∈ eigensystemGrading ℋ 1 := by
  rcases mem_eigensystemGrading_one_iff.mp hΨ with ⟨h1, h4, h5⟩
  rw [mem_eigensystemGrading_one_iff]; simp [gaugeAction_def, h1, h4, h5]

/-- Invariance of the Maurer--Cartan locus `eigensystemMCSet H` under `gaugeAction H g`. -/
theorem gaugeAction_mem_eigensystemMCSet_iff (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    {Ψ : EigensystemSuperspace ℋ} :
    gaugeAction H g Ψ ∈ eigensystemMCSet H ↔ Ψ ∈ eigensystemMCSet H := by
  constructor
  · intro hg
    rcases (mem_eigensystemMCSet_iff_exists H _).mp hg with ⟨ψ', φ', E', hΨ', heig'⟩
    have hinv := congrArg (gaugeAction H g⁻¹) hΨ'
    rw [← gaugeAction_mul, inv_mul_cancel, gaugeAction_one] at hinv
    rw [hinv, gaugeAction_mkEigensystem]
    simp only [smul_zero, zero_smul, add_zero]
    rw [eigensystemMC_mkEigensystem_iff, map_smul, heig', smul_comm]
  · intro hΨ
    rcases (mem_eigensystemMCSet_iff_exists H Ψ).mp hΨ with ⟨ψ, φ, E, rfl, heig⟩
    rw [gaugeAction_mkEigensystem]
    simp only [smul_zero, zero_smul, add_zero]
    rw [eigensystemMC_mkEigensystem_iff, map_smul, heig, smul_comm]

theorem gaugeAction_mem_eigensystemMCSet (H : ℋ →ₗ[ℂ] ℋ) (g : GaugeGroup ℋ)
    {Ψ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemMCSet H) :
    gaugeAction H g Ψ ∈ eigensystemMCSet H :=
  (gaugeAction_mem_eigensystemMCSet_iff H g).mpr hΨ

/-- Explicit formula for the gauge action of `(φ, ℰ) ∈ ℋ̂₀` on `(θ ψ + c φc, c E) ∈ ℋ̂₁`. -/
theorem gaugeAction_gradeZero_gradeOne (H : ℋ →ₗ[ℂ] ℋ) (φ ψ φc : ℋ) (ℰ E : ℂ) :
    gaugeAction H (gradeZeroToGaugeGroup φ ℰ) (mkEigensystem 0 ψ φc 0 0 E) =
      mkEigensystem 0 (Complex.exp (-ℰ) • ψ)
        (Complex.exp (-ℰ) • φc - phi1 (-ℰ) • (H φ - E • φ)) 0 0 E := by
  simp only [gaugeAction_mkEigensystem, gradeZeroToGaugeGroup_shift, gradeZeroToGaugeGroup_unit,
    smul_zero, zero_smul, add_zero, map_smul, smul_sub, smul_comm E (phi1 (-ℰ))]
  rw [mkEigensystem_inj]; exact ⟨rfl, rfl, by abel, rfl, rfl, rfl⟩

/-- Component formula for the gauge action of `(φ, ℰ)` on `(θ ψ + c φc, c E)` when `ℰ ≠ 0`. -/
theorem gaugeAction_gradeZero_gradeOne_of_ne_zero (H : ℋ →ₗ[ℂ] ℋ) (φ ψ φc : ℋ)
    {ℰ : ℂ} (hℰ : ℰ ≠ 0) (E : ℂ) :
    gaugeAction H (gradeZeroToGaugeGroup φ ℰ) (mkEigensystem 0 ψ φc 0 0 E) =
      mkEigensystem 0 (Complex.exp (-ℰ) • ψ)
        (Complex.exp (-ℰ) • φc + ((Complex.exp (-ℰ) - 1) / ℰ) • (H φ - E • φ)) 0 0 E := by
  rw [gaugeAction_gradeZero_gradeOne, phi1_of_ne_zero (neg_ne_zero.mpr hℰ), div_neg,
    neg_smul, sub_neg_eq_add]

/-- Bundled left `MulAction` of `GaugeGroup ℋ` on `eigensystemMCSet H`. -/
@[instance_reducible] noncomputable def gaugeMulAction (H : ℋ →ₗ[ℂ] ℋ) :
    MulAction (GaugeGroup ℋ) (eigensystemMCSet H) where
  smul g Ψ := ⟨gaugeAction H g Ψ.1, gaugeAction_mem_eigensystemMCSet H g Ψ.2⟩
  one_smul Ψ := Subtype.ext (gaugeAction_one H Ψ.1)
  mul_smul g₁ g₂ Ψ := Subtype.ext (gaugeAction_mul H g₁ g₂ Ψ.1)

/-- Bundled left `MulAction` of `RealGaugeElem ℋ` on `eigensystemMCSet H`. -/
@[instance_reducible] noncomputable def realGaugeMulAction (H : ℋ →ₗ[ℂ] ℋ) :
    MulAction (RealGaugeElem ℋ) (eigensystemMCSet H) where
  smul g Ψ :=
    ⟨gaugeAction H (realToGaugeHom g) Ψ.1,
      gaugeAction_mem_eigensystemMCSet H (realToGaugeHom g) Ψ.2⟩
  one_smul Ψ := Subtype.ext (by
    change gaugeAction H (realToGaugeHom 1) Ψ.1 = Ψ.1; rw [map_one, gaugeAction_one])
  mul_smul g₁ g₂ Ψ := Subtype.ext (by
    change gaugeAction H (realToGaugeHom (g₁ * g₂)) Ψ.1 =
      gaugeAction H (realToGaugeHom g₁) (gaugeAction H (realToGaugeHom g₂) Ψ.1)
    rw [map_mul, gaugeAction_mul])

/-- Gauge transformation removing `im(H - E)` components from the ghost-vector slot `φ`. -/
theorem gaugeAction_cancel_range (H : ℋ →ₗ[ℂ] ℋ) (ψ φ₀ χ : ℋ) (E : ℂ) :
    gaugeAction H (realToGaugeHom ⟨χ, 0⟩)
        (mkEigensystem 0 ψ (φ₀ + (H χ - E • χ)) 0 0 E) =
      mkEigensystem 0 ψ φ₀ 0 0 E := by
  simp only [realToGaugeHom_apply, realToGauge_eq_gradeZeroToGaugeGroup, Complex.ofReal_zero,
    gaugeAction_gradeZero_gradeOne, neg_zero, Complex.exp_zero, one_smul, phi1_zero]
  rw [mkEigensystem_inj]; exact ⟨rfl, rfl, by abel, rfl, rfl, rfl⟩

/-- Gauge elements `(χ, 0)` with `H χ = E • χ` fix `(θ ψ + c φ, c E)`. -/
theorem gaugeAction_fixed_of_mem_ker (H : ℋ →ₗ[ℂ] ℋ) {χ : ℋ} {E : ℂ} (hχ : H χ = E • χ)
    (ψ φ : ℋ) :
    gaugeAction H (realToGaugeHom ⟨χ, 0⟩) (mkEigensystem 0 ψ φ 0 0 E) =
      mkEigensystem 0 ψ φ 0 0 E := by simp [hχ]

end GaugeAction

section GaugeNormalization

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

/-- Normalizing any nonzero eigenvector `ψ ≠ 0` to unit norm via a pure-scalar real gauge
transformation. -/
theorem gaugeAction_normalize_norm (H : ℋ →ₗ[ℂ] ℋ) {ψ : ℋ} (hψ : ψ ≠ 0) (φ : ℋ) (E : ℂ) :
    ∃ g : RealGaugeElem ℋ, g.vec = 0 ∧
      ‖compTheta (gaugeAction H (realToGaugeHom g) (mkEigensystem 0 ψ φ 0 0 E))‖ = 1 := by
  refine ⟨⟨0, Real.log ‖ψ‖⟩, rfl, ?_⟩
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  simp only [compTheta_gaugeAction, realToGaugeHom_apply, realToGauge_unit,
    compTheta_mkEigensystem]
  rw [Real.exp_neg, Real.exp_log hpos, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

end GaugeNormalization

/-! ### 6. Twisted differential and relative Maurer--Cartan equation -/

section TwistedDifferential

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- The **twisted differential** `Q̃ = Q + {Ψ, ·}` on `EigensystemSuperspace ℋ`. -/
noncomputable def eigensystemTwistedDiff (H : ℋ →ₗ[ℂ] ℋ) (Ψ : EigensystemSuperspace ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  TauCeti.shiftedTwistDiff (eigensystemBracket ℋ) (eigensystemDiff H) Ψ
theorem eigensystemTwistedDiff_def (H : ℋ →ₗ[ℂ] ℋ) (Ψ : EigensystemSuperspace ℋ) :
    eigensystemTwistedDiff H Ψ =
      TauCeti.shiftedTwistDiff (eigensystemBracket ℋ) (eigensystemDiff H) Ψ := by rfl
@[simp] theorem eigensystemTwistedDiff_apply (H : ℋ →ₗ[ℂ] ℋ)
    (Ψ Φ : EigensystemSuperspace ℋ) :
    eigensystemTwistedDiff H Ψ Φ = eigensystemDiff H Φ + eigensystemBracket ℋ Ψ Φ := by rfl

/-- Twisting `eigensystemDiff H` by any `Ψ ∈ eigensystemMCSet H` yields a differential graded Lie
algebra `(ℋ̂, eigensystemTwistedDiff H Ψ, eigensystemBracket ℋ)`. -/
theorem isDGLieAlgebra_eigensystemTwistedDiff (H : ℋ →ₗ[ℂ] ℋ)
    {Ψ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemMCSet H) :
    TauCeti.IsDGLieAlgebra (eigensystemGrading ℋ) 0
      (eigensystemBracket ℋ) (eigensystemTwistedDiff H Ψ) :=
  (mem_eigensystemMCSet_iff.mp hΨ).isDGLieAlgebra_twisted (isDGLieAlgebra_eigensystem H)

/-- General explicit action of `Q̃ = Q + {mkEigensystem 0 ψ φ 0 0 E, ·}`. -/
theorem eigensystemTwistedDiff_mkEigensystem_general (H : ℋ →ₗ[ℂ] ℋ)
    (ψ φ ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E E₁ E₂ : ℂ) :
    eigensystemTwistedDiff H (mkEigensystem 0 ψ φ 0 0 E)
        (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem 0 (E₁ • ψ) (H ψ₁ - E • ψ₁ + E₁ • φ)
        (H ψ₂ - E • ψ₂ - E₂ • ψ) 0 0 := by
  simp only [eigensystemTwistedDiff_apply, eigensystemDiff_mkEigensystem,
    eigensystemBracket_mkEigensystem, zero_smul, smul_zero, sub_zero, add_zero, zero_add,
    mkEigensystem_add]
  rw [mkEigensystem_inj]; exact ⟨rfl, rfl, by abel, by abel, rfl, rfl⟩

/-- Explicit six-component matrix action of `eigensystemTwistedDiff H (mkEigensystem 0 ψ 0 0 0 E)`.
-/
theorem eigensystemTwistedDiff_mkEigensystem (H : ℋ →ₗ[ℂ] ℋ)
    (ψ ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E E₁ E₂ : ℂ) :
    eigensystemTwistedDiff H (mkEigensystem 0 ψ 0 0 0 E)
        (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem 0 (E₁ • ψ) (H ψ₁ - E • ψ₁) (H ψ₂ - E • ψ₂ - E₂ • ψ) 0 0 := by
  rw [eigensystemTwistedDiff_mkEigensystem_general, smul_zero, add_zero]

/-- Relative Maurer--Cartan equivalence: for `Ψ ∈ eigensystemMCSet H`, `Ψ + Φ ∈ eigensystemMCSet H`
iff `Φ` is shifted Maurer--Cartan for `eigensystemTwistedDiff H Ψ`. -/
theorem add_mem_eigensystemMCSet_iff (H : ℋ →ₗ[ℂ] ℋ)
    {Ψ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemMCSet H)
    (Φ : EigensystemSuperspace ℋ) :
    Ψ + Φ ∈ eigensystemMCSet H ↔
      TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0
        (eigensystemBracket ℋ) (eigensystemTwistedDiff H Ψ) Φ :=
  (mem_eigensystemMCSet_iff.mp hΨ).add_iff (isDGLieAlgebra_eigensystem H).toIsGradedLieAlgebra Φ

/-- Explicit equation form `Q̃ Φ + (1/2) {Φ, Φ} = 0` when `Ψ, Ψ + Φ ∈ eigensystemMCSet H`. -/
theorem eigensystemTwistedMC_of_add_mem (H : ℋ →ₗ[ℂ] ℋ)
    {Ψ Φ : EigensystemSuperspace ℋ} (hΨ : Ψ ∈ eigensystemMCSet H)
    (hsum : Ψ + Φ ∈ eigensystemMCSet H) :
    Φ ∈ eigensystemGrading ℋ 1 ∧
      eigensystemTwistedDiff H Ψ Φ + (2 : ℂ)⁻¹ • eigensystemBracket ℋ Φ Φ = 0 := by
  have htw := (add_mem_eigensystemMCSet_iff H hΨ Φ).mp hsum
  rw [TauCeti.isShiftedMaurerCartan_iff, sub_zero, TauCeti.shiftedMCCurvature_eq_inv] at htw
  exact htw

end TwistedDifferential

end Papers.arxiv_2401_17476
