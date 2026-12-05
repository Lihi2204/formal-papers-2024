/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_04595.DiracMatrices
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Energy Edge Modes, Normalization, and Charge Conjugation

Formalization of Section III.B of
`manuscript.tex`:
zero-energy matrix and scalar ODEs, $\sigma_z$ sublattice eigenvectors, hard-wall sublattice-$A$
selection, exact $L^2([-L/2, L/2])$ normalization (`zemNormFactor`, `zemPlus`), chiral polarization,
delocalization at the Dirac point $\kappa_y \to 0$, opposite-sublattice boundary mode `zemMinus`,
charge conjugation $\Xi = \sigma_x K$, non-Majorana character, and valley-flip substitution.

## Formalization Notes

None.
-/

public section

open Matrix Complex MeasureTheory
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2409_04595

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun z : ℂ ↦ c * z) (c * 1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).const_mul c
  simpa [mul_comm (Complex.exp _)] using hlin.cexp.comp_ofReal

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ x : ℝ, HasDerivAt f 0 x) (x : ℝ) :
    f x = f 0 :=
  is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) x 0

private lemma SolvesValleyDirac.hasDerivAt_components_zero_field {v : Valley} {κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    HasDerivAt (fun t ↦ ψ t 0) (-(v.sign * κ_y : ℂ) * ψ x 0 + I * (ε : ℂ) * ψ x 1) x ∧
      HasDerivAt (fun t ↦ ψ t 1) ((v.sign * κ_y : ℂ) * ψ x 1 + I * (ε : ℂ) * ψ x 0) x := by
  obtain ⟨φA', φB', hdA, hdB, heqA, heqB⟩ := (solvesValleyDirac_iff_components v 0 κ_y ε ψ).mp h x
  simp only [zero_mul, add_zero] at heqA heqB
  have hA : φA' = -(v.sign * κ_y : ℂ) * ψ x 0 + I * (ε : ℂ) * ψ x 1 := by linear_combination heqA
  have hB : φB' = (v.sign * κ_y : ℂ) * ψ x 1 + I * (ε : ℂ) * ψ x 0 := by linear_combination heqB
  exact ⟨hA ▸ hdA, hB ▸ hdB⟩

/-! ## Section III.B: Zero-energy edge modes, normalization, and charge conjugation -/

/-- **Zero-energy matrix ODE**: at $F = 0$ and $\varepsilon = 0$, `SolvesValleyDirac v 0 κ_y 0 ψ`
is equivalent to $\psi'(x) = -\mathrm{sign}(v) \kappa_y \sigma_z \psi(x)$ on $\mathbb{R}$. -/
theorem solvesValleyDirac_zero_energy_iff (v : Valley) (κ_y : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y 0 ψ ↔
      ∀ x : ℝ, HasDerivAt ψ (-((v.sign * κ_y : ℝ) : ℂ) • (sigmaZ *ᵥ ψ x)) x := by
  rw [solvesValleyDirac_iff_canonical]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨ψ', hd, hres⟩
    rw [valleyCanonicalRes_def] at hres
    simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
      add_eq_zero_iff_eq_neg] at hres
    rw [hres, ← neg_smul] at hd; exact hd
  · intro hd; exact ⟨_, hd, by rw [valleyCanonicalRes_def]; simp⟩

/-- Sublattice-$A$ basis spinor $V_+ = (1, 0)^T$ with $\sigma_z$-eigenvalue $+1$. -/
def sublatticeBasisPlus : Fin 2 → ℂ := ![1, 0]
/-- Defining formula for `Papers.arxiv_2409_04595.sublatticeBasisPlus`. -/
theorem sublatticeBasisPlus_def : sublatticeBasisPlus = ![1, 0] := (rfl)
@[simp] theorem sublatticeBasisPlus_apply_zero : sublatticeBasisPlus 0 = 1 := (rfl)
@[simp] theorem sublatticeBasisPlus_apply_one : sublatticeBasisPlus 1 = 0 := (rfl)
/-- `sublatticeBasisPlus` is a $+1$-eigenvector of `sigmaZ`. -/
@[simp] theorem sigmaZ_mulVec_sublatticeBasisPlus :
    sigmaZ *ᵥ sublatticeBasisPlus = sublatticeBasisPlus := by ext i; fin_cases i <;> simp

/-- Sublattice-$B$ basis spinor $V_- = (0, 1)^T$ with $\sigma_z$-eigenvalue $-1$. -/
def sublatticeBasisMinus : Fin 2 → ℂ := ![0, 1]
/-- Defining formula for `Papers.arxiv_2409_04595.sublatticeBasisMinus`. -/
theorem sublatticeBasisMinus_def : sublatticeBasisMinus = ![0, 1] := (rfl)
@[simp] theorem sublatticeBasisMinus_apply_zero : sublatticeBasisMinus 0 = 0 := (rfl)
@[simp] theorem sublatticeBasisMinus_apply_one : sublatticeBasisMinus 1 = 1 := (rfl)
/-- `sublatticeBasisMinus` is a $-1$-eigenvector of `sigmaZ`. -/
@[simp] theorem sigmaZ_mulVec_sublatticeBasisMinus :
    sigmaZ *ᵥ sublatticeBasisMinus = -sublatticeBasisMinus := by ext i; fin_cases i <;> simp

/-- **Scalar ZEM ODE reduction**: for any nonzero $\sigma_z$-eigenvector $w$ with
$\sigma_z w = \lambda w$, $\psi(x) = \chi(x) w$ solves `SolvesValleyDirac v 0 κ_y 0` iff
$\chi'(x) = -\lambda \mathrm{sign}(v) \kappa_y \chi(x)$ on $\mathbb{R}$. -/
theorem solvesValleyDirac_zero_energy_smul_iff (v : Valley) (κ_y : ℝ) {w : Fin 2 → ℂ} {lam : ℝ}
    (hw : w ≠ 0) (hσ : sigmaZ *ᵥ w = (lam : ℂ) • w) (χ : ℝ → ℂ) :
    SolvesValleyDirac v 0 κ_y 0 (fun x ↦ χ x • w) ↔
      ∀ x : ℝ, HasDerivAt χ (-((lam * v.sign * κ_y : ℝ) : ℂ) * χ x) x := by
  rw [solvesValleyDirac_zero_energy_iff]
  have hrhs : ∀ x : ℝ, -((v.sign * κ_y : ℝ) : ℂ) • (sigmaZ *ᵥ (χ x • w)) =
      (-((lam * v.sign * κ_y : ℝ) : ℂ) * χ x) • w := fun x ↦ by
    rw [mulVec_smul, hσ, smul_smul, smul_smul]; congr 1; push_cast; ring
  refine forall_congr' fun x ↦ ?_
  rw [hrhs x]
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.smul_const w⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hi] using
    (hasDerivAt_pi.mp hd i).mul_const (w i)⁻¹

/-- **General zero-energy spinor decomposition**: `SolvesValleyDirac v 0 κ_y 0 ψ` holds iff
$\psi(x) = C_1 e^{-\mathrm{sign}(v) \kappa_y x} V_+ + C_2 e^{\mathrm{sign}(v) \kappa_y x} V_-$ for
constants $C_1, C_2 \in \mathbb{C}$. -/
theorem solvesValleyDirac_zero_energy_iff_exp (v : Valley) (κ_y : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y 0 ψ ↔
      ∃ C₁ C₂ : ℂ, ∀ x : ℝ, ψ x =
        (C₁ * Complex.exp (-(v.sign * κ_y : ℂ) * x)) • sublatticeBasisPlus +
          (C₂ * Complex.exp ((v.sign * κ_y : ℂ) * x)) • sublatticeBasisMinus := by
  constructor
  · intro h
    have hc0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((v.sign * κ_y : ℂ) * t) * ψ t 0)
        0 x := fun x ↦ by
      have he := hasDerivAt_cexp_const_mul (v.sign * κ_y : ℂ) x
      have h0 := (h.hasDerivAt_components_zero_field x).1
      simp only [Complex.ofReal_zero, mul_zero] at h0
      convert he.fun_mul h0 using 1; ring
    have hc1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-(v.sign * κ_y : ℂ) * t) * ψ t 1)
        0 x := fun x ↦ by
      have he := hasDerivAt_cexp_const_mul (-(v.sign * κ_y : ℂ)) x
      have h1 := (h.hasDerivAt_components_zero_field x).2
      simp only [Complex.ofReal_zero, mul_zero] at h1
      convert he.fun_mul h1 using 1; ring
    refine ⟨ψ 0 0, ψ 0 1, fun x ↦ ?_⟩
    have h0_eq := eq_const_of_hasDerivAt_zero hc0 x
    have h1_eq := eq_const_of_hasDerivAt_zero hc1 x
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0_eq h1_eq
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp only [Pi.add_apply, Pi.smul_apply, sublatticeBasisPlus_apply_zero,
        sublatticeBasisMinus_apply_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
      calc ψ x 0
          = Complex.exp (-(v.sign * κ_y : ℂ) * x) *
              (Complex.exp ((v.sign * κ_y : ℂ) * x) * ψ x 0) := by
            rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = ψ 0 0 * Complex.exp (-(v.sign * κ_y : ℂ) * x) := by rw [h0_eq, mul_comm]
    · simp only [Pi.add_apply, Pi.smul_apply, sublatticeBasisPlus_apply_one,
        sublatticeBasisMinus_apply_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      calc ψ x 1
          = Complex.exp ((v.sign * κ_y : ℂ) * x) *
              (Complex.exp (-(v.sign * κ_y : ℂ) * x) * ψ x 1) := by
            rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = ψ 0 1 * Complex.exp ((v.sign * κ_y : ℂ) * x) := by rw [h1_eq, mul_comm]
  · rintro ⟨C₁, C₂, hψ⟩
    rw [solvesValleyDirac_iff_components]
    intro x
    have hfun0 : (fun t ↦ ψ t 0) = fun t : ℝ ↦ C₁ * Complex.exp (-(v.sign * κ_y : ℂ) * t) := by
      ext t; simp [hψ t]
    have hfun1 : (fun t ↦ ψ t 1) = fun t : ℝ ↦ C₂ * Complex.exp ((v.sign * κ_y : ℂ) * t) := by
      ext t; simp [hψ t]
    rw [hfun0, hfun1]
    refine ⟨C₁ * (-(v.sign * κ_y : ℂ) * Complex.exp (-(v.sign * κ_y : ℂ) * x)),
      C₂ * ((v.sign * κ_y : ℂ) * Complex.exp ((v.sign * κ_y : ℂ) * x)),
      (hasDerivAt_cexp_const_mul (-(v.sign * κ_y : ℂ)) x).const_mul C₁,
      (hasDerivAt_cexp_const_mul (v.sign * κ_y : ℂ) x).const_mul C₂, ?_, ?_⟩ <;>
      (simp [hψ x]; ring)

/-- **Hard-wall selection of the sublattice-$A$ zero-energy mode**: `IsValleyDiracMode v 0 κ_y 0 L
ψ` holds iff $\psi(x) = (C_1 e^{-\mathrm{sign}(v) \kappa_y x}, 0)^T$ for some $C_1 \in \mathbb{C}$.
-/
theorem isValleyDiracMode_zero_energy_iff (v : Valley) (κ_y L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    IsValleyDiracMode v 0 κ_y 0 L ψ ↔
      ∃ C₁ : ℂ, ∀ x : ℝ, ψ x = ![C₁ * Complex.exp (-(v.sign * κ_y : ℂ) * x), 0] := by
  rw [isValleyDiracMode_iff, solvesValleyDirac_zero_energy_iff_exp, satisfiesHardWallBC_iff]
  constructor
  · rintro ⟨⟨C₁, C₂, hψ⟩, hbc, -⟩
    have hC₂ : C₂ = 0 := by
      have h1 := hbc; rw [hψ (-L / 2)] at h1
      simp only [Pi.add_apply, Pi.smul_apply, sublatticeBasisPlus_apply_one,
        sublatticeBasisMinus_apply_one, smul_eq_mul, mul_zero, mul_one, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Complex.exp_ne_zero _)
    exact ⟨C₁, fun x ↦ by ext i; fin_cases i <;> simp [hψ x, hC₂]⟩
  · rintro ⟨C₁, hψ⟩
    exact ⟨⟨C₁, 0, fun x ↦ by ext i; fin_cases i <;> simp [hψ x]⟩,
      by simp [hψ (-L / 2)], by simp [hψ (L / 2)]⟩

/-- Normalization factor $\sqrt{\kappa_y / \sinh(\kappa_y L)}$ of the confined zero-energy modes. -/
noncomputable def zemNormFactor (κ_y L : ℝ) : ℝ := Real.sqrt (κ_y / Real.sinh (κ_y * L))
/-- Defining formula for `Papers.arxiv_2409_04595.zemNormFactor`. -/
theorem zemNormFactor_def (κ_y L : ℝ) :
    zemNormFactor κ_y L = Real.sqrt (κ_y / Real.sinh (κ_y * L)) := (rfl)
/-- `zemNormFactor` is an even function of the longitudinal momentum $\kappa_y$. -/
@[simp] theorem zemNormFactor_neg (κ_y L : ℝ) :
    zemNormFactor (-κ_y) L = zemNormFactor κ_y L := by
  rw [zemNormFactor_def, zemNormFactor_def, neg_mul, Real.sinh_neg, neg_div_neg_eq]

/-- Normalized sublattice-$A$-polarized zero-energy edge mode $\Psi_+(x)$ satisfying
$(I - \sigma_z)\Psi_+(\pm L / 2) = 0$. -/
noncomputable def zemPlus (v : Valley) (κ_y L : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  ![(zemNormFactor κ_y L : ℂ) * Complex.exp (-(v.sign * κ_y : ℂ) * x), 0]
/-- Defining formula for `Papers.arxiv_2409_04595.zemPlus`. -/
theorem zemPlus_def (v : Valley) (κ_y L : ℝ) (x : ℝ) :
    zemPlus v κ_y L x =
      ![(zemNormFactor κ_y L : ℂ) * Complex.exp (-(v.sign * κ_y : ℂ) * x), 0] := (rfl)
@[simp] theorem zemPlus_apply_zero (v : Valley) (κ_y L x : ℝ) :
    zemPlus v κ_y L x 0 = (zemNormFactor κ_y L : ℂ) * Complex.exp (-(v.sign * κ_y : ℂ) * x) :=
  (rfl)
@[simp] theorem zemPlus_apply_one (v : Valley) (κ_y L x : ℝ) : zemPlus v κ_y L x 1 = 0 := (rfl)

/-- For $\kappa_y \neq 0$ and $0 < L$, $\kappa_y / \sinh(\kappa_y L)$ is strictly positive. -/
theorem div_sinh_mul_pos {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    0 < κ_y / Real.sinh (κ_y * L) := by
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · have h1 : 0 < -κ_y := neg_pos.mpr hneg
    have h2 : 0 < Real.sinh ((-κ_y) * L) := Real.sinh_pos_iff.mpr (mul_pos h1 hL)
    have heq : κ_y / Real.sinh (κ_y * L) = (-κ_y) / Real.sinh ((-κ_y) * L) := by
      rw [neg_mul, Real.sinh_neg, neg_div_neg_eq]
    rw [heq]; exact div_pos h1 h2
  · exact div_pos hpos (Real.sinh_pos_iff.mpr (mul_pos hpos hL))

/-- For $\kappa_y \neq 0$ and $0 < L$, `zemNormFactor κ_y L` is strictly positive. -/
theorem zemNormFactor_pos {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) : 0 < zemNormFactor κ_y L :=
  Real.sqrt_pos.mpr (div_sinh_mul_pos hκ hL)

/-- For $\kappa_y \neq 0$ and $0 < L$, `(zemNormFactor κ_y L) ^ 2 = κ_y / Real.sinh (κ_y L)`. -/
theorem zemNormFactor_sq {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    (zemNormFactor κ_y L) ^ 2 = κ_y / Real.sinh (κ_y * L) :=
  Real.sq_sqrt (div_sinh_mul_pos hκ hL).le

/-- `zemPlus v κ_y L` is a confined zero-energy valley Dirac mode for all $v, \kappa_y, L$. -/
theorem isValleyDiracMode_zemPlus (v : Valley) (κ_y L : ℝ) :
    IsValleyDiracMode v 0 κ_y 0 L (zemPlus v κ_y L) :=
  (isValleyDiracMode_zero_energy_iff v κ_y L _).mpr
    ⟨zemNormFactor κ_y L, fun x ↦ zemPlus_def v κ_y L x⟩

/-- `zemPlus` is a $+1$-eigenstate of the sublattice chiral operator $\mathcal{S} = \sigma_z$. -/
@[simp] theorem sigmaZ_mulVec_zemPlus (v : Valley) (κ_y L x : ℝ) :
    sigmaZ *ᵥ zemPlus v κ_y L x = zemPlus v κ_y L x := by ext i; fin_cases i <;> simp

private lemma spinorNormSq_zemPlus_eq (v : Valley) (κ_y L x : ℝ) :
    spinorNormSq (zemPlus v κ_y L) x =
      (zemNormFactor κ_y L) ^ 2 * Real.exp (-2 * v.sign * κ_y * x) := by
  rw [spinorNormSq_def, zemPlus_apply_zero, zemPlus_apply_one, norm_zero, zero_pow two_ne_zero,
    add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  have harg : -(v.sign * κ_y : ℂ) * (x : ℂ) = ((-v.sign * κ_y * x : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal, sq, ← Real.exp_add]; congr 1; ring

/-- `spinorNormSq (zemPlus v κ_y L)` is interval-integrable on $[-L/2, L/2]$. -/
theorem intervalIntegrable_spinorNormSq_zemPlus (v : Valley) (κ_y L : ℝ) :
    IntervalIntegrable (spinorNormSq (zemPlus v κ_y L)) volume (-L / 2) (L / 2) := by
  have hfun : spinorNormSq (zemPlus v κ_y L) =
      fun x ↦ (zemNormFactor κ_y L) ^ 2 * Real.exp (-2 * v.sign * κ_y * x) :=
    funext (spinorNormSq_zemPlus_eq v κ_y L)
  rw [hfun]; exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- **Unit normalization of `zemPlus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\int_{-L/2}^{L/2} \|\Psi_+(x)\|^2 \, dx = 1$. -/
theorem integral_spinorNormSq_zemPlus (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (zemPlus v κ_y L) x = 1 := by
  let a : ℝ := -2 * v.sign * κ_y
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) v.sign_ne_zero) hκ
  let F : ℝ → ℝ := fun x ↦ (zemNormFactor κ_y L) ^ 2 * (Real.exp (a * x) / a)
  have hF_deriv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt F (spinorNormSq (zemPlus v κ_y L) x) x := by
    intro x _
    rw [spinorNormSq_zemPlus_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) x := (hasDerivAt_id' x).const_mul a
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t) / a) (Real.exp (a * x)) x := by
      convert (hlin.exp).div_const a using 1
      field_simp [ha]
    simpa [F, a, mul_assoc] using hexp.const_mul ((zemNormFactor κ_y L) ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (intervalIntegrable_spinorNormSq_zemPlus v κ_y L)]
  dsimp only [F, a]
  rw [zemNormFactor_sq hκ hL]
  have hsinh_ne : Real.sinh (κ_y * L) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hκ hL.ne')
  cases v <;> simp only [Valley.sign_K, Valley.sign_KPrime]
  · have h1 : -2 * (1 : ℝ) * κ_y * (L / 2) = -(κ_y * L) := by ring
    have h2 : -2 * (1 : ℝ) * κ_y * (-L / 2) = κ_y * L := by ring
    have h3 : -2 * (1 : ℝ) * κ_y = -(2 * κ_y) := by ring
    rw [h1, h2, h3]; field_simp [hκ, hsinh_ne]; rw [Real.sinh_eq]; ring
  · have h1 : -2 * (-1 : ℝ) * κ_y * (L / 2) = κ_y * L := by ring
    have h2 : -2 * (-1 : ℝ) * κ_y * (-L / 2) = -(κ_y * L) := by ring
    have h3 : -2 * (-1 : ℝ) * κ_y = 2 * κ_y := by ring
    rw [h1, h2, h3]; field_simp [hκ, hsinh_ne]; rw [Real.sinh_eq]; ring

/-- **Delocalization limit of `zemNormFactor` at the Dirac point**: for $0 < L$,
$\lim_{\kappa_y \to 0, \kappa_y \neq 0} \sqrt{\kappa_y / \sinh(\kappa_y L)} = 1 / \sqrt{L}$. -/
theorem tendsto_zemNormFactor_zero {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (fun κ_y ↦ zemNormFactor κ_y L) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / Real.sqrt L)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * L)) L 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * L) (1 * L) 0 := (hasDerivAt_id' (0 : ℝ)).mul_const L
    simpa using hlin.sinh
  have hslope := hderiv.tendsto_slope_zero
  simp only [zero_add, zero_mul, Real.sinh_zero, sub_zero, smul_eq_mul] at hslope
  have hcongr : Filter.Tendsto (fun κ_y : ℝ ↦ κ_y / Real.sinh (κ_y * L))
      (nhdsWithin 0 {0}ᶜ) (nhds L⁻¹) :=
    (hslope.inv₀ hL.ne').congr' (by
      filter_upwards [self_mem_nhdsWithin] with κ_y _
      simp [div_eq_inv_mul, mul_comm])
  simpa [Function.comp_def, zemNormFactor_def, Real.sqrt_inv, one_div] using
    (Real.continuous_sqrt.continuousAt.tendsto).comp hcongr

/-- **Pointwise delocalization of `zemPlus` as $\kappa_y \to 0$**: for $0 < L$ and $x \in
\mathbb{R}$, $\Psi_+(x) \to (1 / \sqrt{L}, 0)^T$ as $\kappa_y \to 0$ ($\kappa_y \neq 0$). -/
theorem tendsto_zemPlus_zero (v : Valley) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    Filter.Tendsto (fun κ_y ↦ zemPlus v κ_y L x) (nhdsWithin 0 {0}ᶜ)
      (nhds ![(1 / Real.sqrt L : ℂ), 0]) := by
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  refine ⟨?_, by simp⟩
  have hnorm_c : Filter.Tendsto (fun κ_y : ℝ ↦ (zemNormFactor κ_y L : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 / Real.sqrt L : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 / Real.sqrt L)).comp (tendsto_zemNormFactor_zero hL)
  have hexp : Filter.Tendsto (fun κ_y : ℝ ↦ Complex.exp (-(v.sign * κ_y : ℂ) * x))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hcont : Continuous (fun κ_y : ℝ ↦ Complex.exp (-(v.sign * κ_y : ℂ) * x)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [zemPlus_apply_zero] using hnorm_c.mul hexp

/-- Unit $L^2([-L/2, L/2])$ normalization of the delocalized Dirac-point spinor
$(1 / \sqrt{L}, 0)^T$ for $0 < L$. -/
theorem integral_spinorNormSq_delocalizedPlus {L : ℝ} (hL : 0 < L) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (fun _ ↦ ![(1 / Real.sqrt L : ℂ), 0]) x = 1 := by
  have hconst : ∀ x : ℝ, spinorNormSq (fun _ ↦ ![(1 / Real.sqrt L : ℂ), 0]) x = 1 / L := fun x ↦ by
    rw [spinorNormSq_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
      add_zero, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, div_pow, one_pow,
      sq_abs, Real.sq_sqrt hL.le]
  simp only [hconst, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hL.ne']; ring

/-! ## Opposite-sublattice zero-energy mode, charge conjugation, and valley flip -/

/-- Opposite-sublattice hard-wall boundary condition $(I + \sigma_z) \psi(\pm L / 2) = 0$. -/
def SatisfiesOppositeHardWallBC (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  (1 + sigmaZ) *ᵥ ψ (-L / 2) = 0 ∧ (1 + sigmaZ) *ᵥ ψ (L / 2) = 0
/-- Defining formula for `Papers.arxiv_2409_04595.SatisfiesOppositeHardWallBC`. -/
theorem satisfiesOppositeHardWallBC_def (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SatisfiesOppositeHardWallBC L ψ =
      ((1 + sigmaZ) *ᵥ ψ (-L / 2) = 0 ∧ (1 + sigmaZ) *ᵥ ψ (L / 2) = 0) := (rfl)
/-- `SatisfiesOppositeHardWallBC L ψ` is equivalent to $\psi(-L/2)_0 = 0 \wedge \psi(L/2)_0 = 0$. -/
@[simp] theorem satisfiesOppositeHardWallBC_iff (L : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SatisfiesOppositeHardWallBC L ψ ↔ ψ (-L / 2) 0 = 0 ∧ ψ (L / 2) 0 = 0 := by
  rw [satisfiesOppositeHardWallBC_def, one_add_sigmaZ_mulVec_eq_zero_iff,
    one_add_sigmaZ_mulVec_eq_zero_iff]

/-- Normalized sublattice-$B$-polarized zero-energy edge mode $\Psi_-(x)$ satisfying
$(I + \sigma_z)\Psi_-(\pm L / 2) = 0$. -/
noncomputable def zemMinus (v : Valley) (κ_y L : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  ![0, (zemNormFactor κ_y L : ℂ) * Complex.exp ((v.sign * κ_y : ℂ) * x)]
/-- Defining formula for `Papers.arxiv_2409_04595.zemMinus`. -/
theorem zemMinus_def (v : Valley) (κ_y L : ℝ) (x : ℝ) :
    zemMinus v κ_y L x =
      ![0, (zemNormFactor κ_y L : ℂ) * Complex.exp ((v.sign * κ_y : ℂ) * x)] := (rfl)
@[simp] theorem zemMinus_apply_zero (v : Valley) (κ_y L x : ℝ) : zemMinus v κ_y L x 0 = 0 := (rfl)
@[simp] theorem zemMinus_apply_one (v : Valley) (κ_y L x : ℝ) :
    zemMinus v κ_y L x 1 = (zemNormFactor κ_y L : ℂ) * Complex.exp ((v.sign * κ_y : ℂ) * x) :=
  (rfl)

/-- `zemMinus v κ_y L` solves the zero-energy, zero-field valley Dirac equation. -/
theorem solvesValleyDirac_zemMinus (v : Valley) (κ_y L : ℝ) :
    SolvesValleyDirac v 0 κ_y 0 (zemMinus v κ_y L) :=
  (solvesValleyDirac_zero_energy_iff_exp v κ_y _).mpr
    ⟨0, zemNormFactor κ_y L, fun x ↦ by ext i; fin_cases i <;> simp⟩

/-- `zemMinus v κ_y L` satisfies `SatisfiesOppositeHardWallBC L`. -/
theorem satisfiesOppositeHardWallBC_zemMinus (v : Valley) (κ_y L : ℝ) :
    SatisfiesOppositeHardWallBC L (zemMinus v κ_y L) := by simp

/-- `zemMinus` is a $-1$-eigenstate of $\sigma_z$. -/
@[simp] theorem sigmaZ_mulVec_zemMinus (v : Valley) (κ_y L x : ℝ) :
    sigmaZ *ᵥ zemMinus v κ_y L x = -zemMinus v κ_y L x := by ext i; fin_cases i <;> simp

/-- **One-dimensional characterization of opposite-boundary zero-energy modes**: $\psi$ solves
`SolvesValleyDirac v 0 κ_y 0 ψ` and `SatisfiesOppositeHardWallBC L ψ` iff
$\psi(x) = (0, C_2 e^{\mathrm{sign}(v) \kappa_y x})^T$ for some $C_2 \in \mathbb{C}$. -/
theorem solvesValleyDirac_zero_energy_and_oppositeBC_iff (v : Valley) (κ_y L : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y 0 ψ ∧ SatisfiesOppositeHardWallBC L ψ ↔
      ∃ C₂ : ℂ, ∀ x : ℝ, ψ x = ![0, C₂ * Complex.exp ((v.sign * κ_y : ℂ) * x)] := by
  rw [solvesValleyDirac_zero_energy_iff_exp, satisfiesOppositeHardWallBC_iff]
  constructor
  · rintro ⟨⟨C₁, C₂, hψ⟩, hbc, -⟩
    have hC₁ : C₁ = 0 := by
      have h0 := hbc; rw [hψ (-L / 2)] at h0
      simp only [Pi.add_apply, Pi.smul_apply, sublatticeBasisPlus_apply_zero,
        sublatticeBasisMinus_apply_zero, smul_eq_mul, mul_one, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
    exact ⟨C₂, fun x ↦ by ext i; fin_cases i <;> simp [hψ x, hC₁]⟩
  · rintro ⟨C₂, hψ⟩
    exact ⟨⟨0, C₂, fun x ↦ by ext i; fin_cases i <;> simp [hψ x]⟩,
      by simp [hψ (-L / 2)], by simp [hψ (L / 2)]⟩

private lemma spinorNormSq_zemMinus_eq_zemPlus_neg (v : Valley) (κ_y L x : ℝ) :
    spinorNormSq (zemMinus v κ_y L) x = spinorNormSq (zemPlus v (-κ_y) L) x := by
  rw [spinorNormSq_def, spinorNormSq_def]
  simp only [zemMinus_apply_zero, zemMinus_apply_one, zemPlus_apply_zero, zemPlus_apply_one,
    zemNormFactor_neg, Complex.ofReal_neg, mul_neg, neg_neg, add_comm]

/-- `spinorNormSq (zemMinus v κ_y L)` is interval-integrable on $[-L/2, L/2]$. -/
theorem intervalIntegrable_spinorNormSq_zemMinus (v : Valley) (κ_y L : ℝ) :
    IntervalIntegrable (spinorNormSq (zemMinus v κ_y L)) volume (-L / 2) (L / 2) := by
  rw [funext (spinorNormSq_zemMinus_eq_zemPlus_neg v κ_y L)]
  exact intervalIntegrable_spinorNormSq_zemPlus v (-κ_y) L

/-- **Unit normalization of `zemMinus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\int_{-L/2}^{L/2} \|\Psi_-(x)\|^2 \, dx = 1$. -/
theorem integral_spinorNormSq_zemMinus (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (zemMinus v κ_y L) x = 1 := by
  rw [funext (spinorNormSq_zemMinus_eq_zemPlus_neg v κ_y L)]
  exact integral_spinorNormSq_zemPlus v (neg_ne_zero.mpr hκ) hL

/-- Charge conjugation (particle-hole) operator $\Xi = \sigma_x K$ on two-component spinors. -/
def chargeConj (w : Fin 2 → ℂ) : Fin 2 → ℂ := sigmaX *ᵥ star w
/-- Defining formula for `Papers.arxiv_2409_04595.chargeConj`. -/
theorem chargeConj_def (w : Fin 2 → ℂ) : chargeConj w = sigmaX *ᵥ star w := (rfl)
@[simp] theorem chargeConj_apply_zero (w : Fin 2 → ℂ) : chargeConj w 0 = star (w 1) := by
  simp [chargeConj_def]
@[simp] theorem chargeConj_apply_one (w : Fin 2 → ℂ) : chargeConj w 1 = star (w 0) := by
  simp [chargeConj_def]
/-- Charge conjugation $\Xi = \sigma_x K$ is an involution: $\Xi^2 = I$. -/
@[simp] theorem chargeConj_chargeConj (w : Fin 2 → ℂ) : chargeConj (chargeConj w) = w := by
  ext i; fin_cases i <;> simp
@[simp] theorem chargeConj_zero : chargeConj 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem chargeConj_add (u w : Fin 2 → ℂ) :
    chargeConj (u + w) = chargeConj u + chargeConj w := by ext i; fin_cases i <;> simp
/-- Antilinearity of charge conjugation: $\Xi(c w) = \bar{c} \, \Xi(w)$. -/
@[simp] theorem chargeConj_smul (c : ℂ) (w : Fin 2 → ℂ) :
    chargeConj (c • w) = star c • chargeConj w := by ext i; fin_cases i <;> simp

/-- **Particle-hole symmetry of the zero-field valley Dirac equation**: $\psi$ solves
`SolvesValleyDirac v 0 κ_y ε` iff $x \mapsto \Xi(\psi(x))$ solves
`SolvesValleyDirac v 0 (-κ_y) (-ε)`. -/
theorem solvesValleyDirac_zero_field_chargeConj_iff (v : Valley) (κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y ε ψ ↔
      SolvesValleyDirac v 0 (-κ_y) (-ε) (fun x ↦ chargeConj (ψ x)) := by
  have hforward : ∀ {κ_y' ε' : ℝ} {φ : ℝ → Fin 2 → ℂ}, SolvesValleyDirac v 0 κ_y' ε' φ →
      SolvesValleyDirac v 0 (-κ_y') (-ε') (fun x ↦ chargeConj (φ x)) := by
    intro κ_y' ε' φ hφ
    rw [solvesValleyDirac_iff_components] at hφ ⊢
    intro x
    obtain ⟨φA', φB', hdA, hdB, heqA, heqB⟩ := hφ x
    refine ⟨star φB', star φA', by simpa only [chargeConj_apply_zero] using hdB.star,
      by simpa only [chargeConj_apply_one] using hdA.star, ?_, ?_⟩
    · have h := congrArg star heqB
      simp only [zero_mul, add_zero, chargeConj_apply_zero, chargeConj_apply_one, star_sub,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_zero] at h ⊢
      push_cast; linear_combination h
    · have h := congrArg star heqA
      simp only [zero_mul, add_zero, chargeConj_apply_zero, chargeConj_apply_one, star_sub,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        map_zero] at h ⊢
      push_cast; linear_combination h
  exact ⟨hforward, fun h ↦ by simpa using hforward h⟩

/-- **Valley-flipped particle-hole symmetry**: at fixed longitudinal momentum $\kappa_y$,
`SolvesValleyDirac v 0 κ_y ε ψ` is equivalent to `SolvesValleyDirac v.flip 0 κ_y (-ε) (Xi ∘ ψ)`. -/
theorem solvesValleyDirac_zero_field_flip_chargeConj_iff (v : Valley) (κ_y ε : ℝ)
    (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y ε ψ ↔
      SolvesValleyDirac v.flip 0 κ_y (-ε) (fun x ↦ chargeConj (ψ x)) := by
  rw [solvesValleyDirac_zero_field_chargeConj_iff, ← solvesValleyDirac_flip_neg_iff, neg_neg]

/-- Charge conjugation maps `zemPlus v κ_y L x` to `zemMinus v (-κ_y) L x`. -/
theorem chargeConj_zemPlus (v : Valley) (κ_y L x : ℝ) :
    chargeConj (zemPlus v κ_y L x) = zemMinus v (-κ_y) L x := by
  have hexp_real : (-(v.sign * κ_y : ℂ) * (x : ℂ)) = ((-v.sign * κ_y * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨by simp, ?_⟩
  rw [chargeConj_apply_one, zemPlus_apply_zero, zemMinus_apply_one, zemNormFactor_neg, hexp_real,
    ← Complex.ofReal_exp]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Charge conjugation maps `zemMinus v κ_y L x` to `zemPlus v (-κ_y) L x`. -/
theorem chargeConj_zemMinus (v : Valley) (κ_y L x : ℝ) :
    chargeConj (zemMinus v κ_y L x) = zemPlus v (-κ_y) L x := by
  simpa using (congrArg chargeConj (chargeConj_zemPlus v (-κ_y) L x)).symm

/-- **Pointwise non-Majorana property of `zemPlus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\Xi(\Psi_+(x)) \neq \Psi_+(x)$ for all $x \in \mathbb{R}$. -/
theorem zemPlus_not_majorana_at (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) (x : ℝ) :
    chargeConj (zemPlus v κ_y L x) ≠ zemPlus v κ_y L x := by
  intro h
  have h0 := congrArg (· 0) h
  simp only [chargeConj_apply_zero, zemPlus_apply_one, star_zero, zemPlus_apply_zero] at h0
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (zemNormFactor_pos hκ hL).ne')
    (Complex.exp_ne_zero _) h0.symm

/-- **Functional non-Majorana property of `zemPlus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\Xi \Psi_+ \neq \Psi_+$. -/
theorem zemPlus_not_majorana (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    (fun x ↦ chargeConj (zemPlus v κ_y L x)) ≠ zemPlus v κ_y L :=
  fun h ↦ zemPlus_not_majorana_at v hκ hL 0 (congrFun h 0)

/-- **Pointwise non-Majorana property of `zemMinus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\Xi(\Psi_-(x)) \neq \Psi_-(x)$ for all $x \in \mathbb{R}$. -/
theorem zemMinus_not_majorana_at (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) (x : ℝ) :
    chargeConj (zemMinus v κ_y L x) ≠ zemMinus v κ_y L x := by
  intro h
  have h1 := congrArg (· 1) h
  simp only [chargeConj_apply_one, zemMinus_apply_zero, star_zero, zemMinus_apply_one] at h1
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (zemNormFactor_pos hκ hL).ne')
    (Complex.exp_ne_zero _) h1.symm

/-- **Functional non-Majorana property of `zemMinus`**: for $\kappa_y \neq 0$ and $0 < L$,
$\Xi \Psi_- \neq \Psi_-$. -/
theorem zemMinus_not_majorana (v : Valley) {κ_y L : ℝ} (hκ : κ_y ≠ 0) (hL : 0 < L) :
    (fun x ↦ chargeConj (zemMinus v κ_y L x)) ≠ zemMinus v κ_y L :=
  fun h ↦ zemMinus_not_majorana_at v hκ hL 0 (congrFun h 0)

/-- **Valley substitution for `zemPlus`**: exchanging $\mathbf{K} \leftrightarrow \mathbf{K}'$ is
identical to negating $\kappa_y \mapsto -\kappa_y$. -/
@[simp] theorem zemPlus_flip (v : Valley) (κ_y L : ℝ) :
    zemPlus v.flip κ_y L = zemPlus v (-κ_y) L := by ext x i; fin_cases i <;> simp

/-- **Valley substitution for `zemMinus`**: exchanging $\mathbf{K} \leftrightarrow \mathbf{K}'$ is
identical to negating $\kappa_y \mapsto -\kappa_y$. -/
@[simp] theorem zemMinus_flip (v : Valley) (κ_y L : ℝ) :
    zemMinus v.flip κ_y L = zemMinus v (-κ_y) L := by ext x i; fin_cases i <;> simp

end Papers.arxiv_2409_04595

end
