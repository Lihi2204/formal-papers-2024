module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07973.SolitaryAndPeriodicWaves

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# One- and Two-Soliton Solutions of the Focusing and Defocusing mKdV and Gardner Equations

This module formalizes the Hirota one- and two-soliton solutions of the focusing and defocusing
mKdV and Gardner equations from Sections 12 and 14 of Hereman and Göktaş (*Using Symmetries to
Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of the Gardner
Equation*, `arXiv:2408.07973v1`), together with elastic-scattering phase-shift asymptotics and the
defocusing Hirota bilinear factorization under standard Lean axioms.

## Main declarations

- **Focusing mKdV 1-soliton**: `mkdvFocusOneSolitonF`, `mkdvFocusOneSolitonG`,
  `hirota_mkdvFocusOneSoliton_first`, `hirota_mkdvFocusOneSoliton_dispersion_iff`,
  `hirota_mkdvFocusOneSoliton_second`, `hirotaField_mkdvFocusOneSoliton_eq_mkdvSechSol`,
  `hirotaField_mkdvFocusOneSoliton_eq_half_k`, `isMKdVSolution_mkdvFocusOneSoliton`.
- **Focusing mKdV 2-soliton**: `solitonInteractionCoeff`, `mkdvFocusTwoSolitonF`,
  `mkdvFocusTwoSolitonG`, `focusTwoSolitonRatio`, `mkdvFocusTwoSoliton`,
  `mkdvFocusTwoSoliton_sq_add_sq_pos`, `hirota_mkdvFocusTwoSoliton_first`,
  `hirota_mkdvFocusTwoSoliton_second`, `hirotaField_mkdvFocusTwoSoliton`,
  `contDiff_mkdvFocusTwoSoliton`, `isMKdVSolution_mkdvFocusTwoSoliton`.
- **Focusing Gardner 2-soliton & elastic scattering**: `gardnerFocusTwoSoliton`,
  `gardnerFocusTwoSoliton_eq_galileanToGardner`, `isGardnerSolution_gardnerFocusTwoSoliton`,
  `tendsto_gardnerFocusTwoSoliton_soliton1_atTop`, `tendsto_gardnerFocusTwoSoliton_soliton1_atBot`,
  `tendsto_gardnerFocusTwoSoliton_soliton2_atTop`, `tendsto_gardnerFocusTwoSoliton_soliton2_atBot`,
  `gardnerFocusTwoSoliton_phaseShift_soliton1_pos`,
  `gardnerFocusTwoSoliton_phaseShift_soliton2_neg`.
- **Defocusing Hirota bilinear theorem & 2-solitons**: `defocusHirotaField`,
  `defocusHirota_integrated_identity`, `isMKdVSolution_defocusHirotaField`,
  `defocusTwoSolitonRatio`, `mkdvDefocusTwoSolitonM`, `mkdvDefocusTwoSolitonN`,
  `mkdvDefocusTwoSoliton`, `defocusHirotaField_mkdvDefocusTwoSoliton`,
  `isMKdVSolution_mkdvDefocusTwoSoliton`, `gardnerDefocusTwoSoliton`,
  `gardnerDefocusTwoSoliton_eq_galileanToGardner`, `isGardnerSolution_gardnerDefocusTwoSoliton`.
- **Plotted parameter witnesses**: `isGardnerSolution_gardnerFocusTwoSoliton_plotted`,
  `isGardnerSolution_gardnerDefocusTwoSoliton_plotted_pt65`,
  `isGardnerSolution_gardnerDefocusTwoSoliton_plotted_three`.

## Source correspondence

- `arXiv:2408.07973v1`, Section 12 (`\ref{mkdv1solFG}`, `\ref{mkdv2solFG}`,
  `\ref{mkdvfocustwosol}`, `\ref{mkdvdefoctwosol}`), Section 14 (`\ref{gardnersolugeneral}`,
  `\ref{gardnertwosoliton}`, `\ref{gardnerdefoctwosolitonMucalica}`, Figures 6–9).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open Filter
open scoped Topology

/-! ### 0. Private calculus, exponential, and hyperbolic helpers -/

section PrivateHelpers

private lemma hasDerivAt_prod_left (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasDerivAt_prod_right (t x : ℝ) : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma contDiff_iteratedDeriv_of_add {n k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + k : ℕ) f) : ContDiff ℝ (n : ℕ) (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) :=
      ih (n := n + 1) (by convert hf using 2; omega)
    have hfun : deriv (iteratedDeriv k f) = fun x ↦ fderiv ℝ (iteratedDeriv k f) x 1 := by
      funext x
      have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact ((h1.of_le hle).differentiable (by norm_num) x).hasFDerivAt.hasDerivAt.deriv
    rw [iteratedDeriv_succ, hfun]; exact (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_iteratedDeriv_of_contDiff {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have h1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) :=
    contDiff_iteratedDeriv_of_add (n := 1) (k := k) (by convert hf using 2; omega)
  simpa only [iteratedDeriv_succ] using (h1.differentiable (by norm_num) x).hasDerivAt

private lemma contDiff_spatial_deriv {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry f)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry fun t x ↦ deriv (f t) x) := by
  have hfun : (Function.uncurry fun t x ↦ deriv (f t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext ⟨t, x⟩; rw [Function.uncurry_apply_pair]
    have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    exact (((hf.of_le hle).differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_prod_right t x)).deriv
  rw [hfun]; exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_spatial_deriv_t {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (f s) x) (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) t ∧
    HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t) (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) x := by
  have hcd_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (t, x))
  have hfd := (hcd_fd.differentiable (by norm_num) (t, x)).hasFDerivAt
  have hfx_eq : ∀ s, deriv (f s) x = fderiv ℝ (Function.uncurry f) (s, x) (0, 1) := fun s ↦
    ((hf.differentiable (by norm_num) (s, x)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_prod_right s x)).deriv
  have hft_eq : ∀ y, deriv (fun s ↦ f s y) t = fderiv ℝ (Function.uncurry f) (t, y) (1, 0) :=
    fun y ↦ by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        ((hf.differentiable (by norm_num) (t, y)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_prod_left t y)).deriv
  have hdt_fx : HasDerivAt (fun s ↦ deriv (f s) x)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0)) t := by
    rw [show (fun s ↦ deriv (f s) x) = fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1) from
      funext hfx_eq]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)
  have hdx_ft : HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1)) x := by
    rw [show (fun y ↦ deriv (fun s ↦ f s y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) from funext hft_eq]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)
  have hschwarz :
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1) := by
    have hl := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    have hr := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (1, 0) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (0, 1)
    rw [hl, hr]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
      (hsym (0, 1) (1, 0)).symm
  rw [hdx_ft.deriv]; exact ⟨hschwarz ▸ hdt_fx, hdx_ft⟩

private lemma iteratedDeriv_const_succ (n : ℕ) (c x : ℝ) :
    iteratedDeriv (n + 1) (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_succ',
    show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ c]
  induction n generalizing x with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, funext ih, deriv_const]

private lemma deriv_exp_affine (a b x : ℝ) :
    deriv (fun y : ℝ ↦ Real.exp (a * y + b)) x = a * Real.exp (a * x + b) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_exp (a * x + b)).comp x hlin).deriv

private lemma iteratedDeriv_exp_affine (n : ℕ) (a b x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (a * y + b)) x = a ^ n * Real.exp (a * x + b) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field, deriv_exp_affine]; ring

private lemma two_mul_exp_div_one_add_sq (z : ℝ) :
    2 * Real.exp z / (1 + Real.exp z ^ 2) = (Real.cosh z)⁻¹ := by
  have h1 : 1 + Real.exp z ^ 2 = Real.exp z * (2 * Real.cosh z) := by
    rw [Real.cosh_eq, show Real.exp z * (2 * ((Real.exp z + Real.exp (-z)) / 2)) =
      Real.exp z ^ 2 + Real.exp z * Real.exp (-z) by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]; ring
  rw [h1]
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  field_simp [hexp, hc]

private lemma abs_sinh_lt_cosh (x : ℝ) : |Real.sinh x| < Real.cosh x := by
  have habs : |Real.sinh x| < |Real.cosh x| :=
    sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq x])
  rwa [abs_of_pos (Real.cosh_pos x)] at habs

private lemma exp_two_eq_sq (y : ℝ) : Real.exp (2 * y) = Real.exp y ^ 2 := by
  rw [show 2 * y = y + y by ring, Real.exp_add, sq]

private lemma exp_neg_two_add_sub (y : ℝ) :
    Real.exp (-2 * y) + Real.exp (2 * y) = 2 * (Real.cosh y ^ 2 + Real.sinh y ^ 2) ∧
    Real.exp (-2 * y) - Real.exp (2 * y) = -4 * Real.sinh y * Real.cosh y := by
  have hneg : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
    simpa [mul_neg, neg_mul] using exp_two_eq_sq (-y)
  rw [Real.cosh_eq, Real.sinh_eq, exp_two_eq_sq, hneg]; constructor <;> ring

private lemma hasDerivAt_hyp_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (a * y + b)) (a * Real.sinh (a * x + b)) x ∧
    HasDerivAt (fun y : ℝ ↦ Real.sinh (a * y + b)) (a * Real.cosh (a * x + b)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  exact ⟨by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (a * x + b)).comp x hlin,
    by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (a * x + b)).comp x hlin⟩

end PrivateHelpers

/-! ### 1. Focusing mKdV 1-soliton via Hirota (Section 12) -/

section FocusingOneSoliton

/-- First Hirota auxiliary function $F(T, X) = \exp(k X - \omega T + \delta)$ for the focusing
mKdV one-soliton. -/
noncomputable def mkdvFocusOneSolitonF (k ω δ T X : ℝ) : ℝ := Real.exp (k * X - ω * T + δ)

/-- Definitional characterization of `mkdvFocusOneSolitonF`. -/
lemma mkdvFocusOneSolitonF_def (k ω δ : ℝ) :
    mkdvFocusOneSolitonF k ω δ = fun T X ↦ Real.exp (k * X - ω * T + δ) := by rfl

/-- Pointwise evaluation of `mkdvFocusOneSolitonF`. -/
@[simp, grind =]
lemma mkdvFocusOneSolitonF_apply (k ω δ T X : ℝ) :
    mkdvFocusOneSolitonF k ω δ T X = Real.exp (k * X - ω * T + δ) := by rfl

/-- Second Hirota auxiliary function $G(T, X) = 1$ for the focusing mKdV one-soliton. -/
def mkdvFocusOneSolitonG : ℝ → ℝ → ℝ := fun _ _ ↦ 1

/-- Definitional characterization of `mkdvFocusOneSolitonG`. -/
lemma mkdvFocusOneSolitonG_def : mkdvFocusOneSolitonG = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Pointwise evaluation of `mkdvFocusOneSolitonG`. -/
@[simp, grind =]
lemma mkdvFocusOneSolitonG_apply (T X : ℝ) : mkdvFocusOneSolitonG T X = 1 := by rfl

private lemma iteratedDeriv_mkdvFocusOneSolitonF_x (n : ℕ) (k ω δ T X : ℝ) :
    iteratedDeriv n (mkdvFocusOneSolitonF k ω δ T) X = k ^ n * Real.exp (k * X - ω * T + δ) := by
  have hfun : mkdvFocusOneSolitonF k ω δ T = fun y ↦ Real.exp (k * y + (-(ω * T) + δ)) :=
    funext fun y ↦ by simp only [mkdvFocusOneSolitonF_apply]; congr 1; ring
  rw [hfun, iteratedDeriv_exp_affine]; congr 2; ring

private lemma deriv_mkdvFocusOneSolitonF_t (k ω δ T X : ℝ) :
    deriv (fun s ↦ mkdvFocusOneSolitonF k ω δ s X) T = -ω * Real.exp (k * X - ω * T + δ) := by
  have hfun : (fun s ↦ mkdvFocusOneSolitonF k ω δ s X) =
      fun s ↦ Real.exp ((-ω) * s + (k * X + δ)) :=
    funext fun s ↦ by simp only [mkdvFocusOneSolitonF_apply]; congr 1; ring
  rw [hfun, deriv_exp_affine]; congr 2; ring

/-- Exact evaluation of $(D_T + D_X^3)(F \cdot G)$ on the focusing one-soliton ansatz. -/
theorem hirota_mkdvFocusOneSoliton_first (k ω δ T X : ℝ) :
    hirotaDt 1 (mkdvFocusOneSolitonF k ω δ) mkdvFocusOneSolitonG T X +
      hirotaDx 3 (mkdvFocusOneSolitonF k ω δ) mkdvFocusOneSolitonG T X =
      (k ^ 3 - ω) * Real.exp (k * X - ω * T + δ) := by
  rw [hirotaDt_one, hirotaDx_three, deriv_mkdvFocusOneSolitonF_t,
    iteratedDeriv_mkdvFocusOneSolitonF_x 3, mkdvFocusOneSolitonG_def]
  simp only [deriv_const, iteratedDeriv_const_succ 1, iteratedDeriv_const_succ 2]; ring

/-- Hirota dispersion relation: $(D_T + D_X^3)(F \cdot G) = 0$ if and only if $\omega = k^3$. -/
theorem hirota_mkdvFocusOneSoliton_dispersion_iff (k ω δ T X : ℝ) :
    (hirotaDt 1 (mkdvFocusOneSolitonF k ω δ) mkdvFocusOneSolitonG T X +
      hirotaDx 3 (mkdvFocusOneSolitonF k ω δ) mkdvFocusOneSolitonG T X = 0) ↔ ω = k ^ 3 := by
  rw [hirota_mkdvFocusOneSoliton_first, mul_eq_zero]
  simp [(Real.exp_pos _).ne', sub_eq_zero, eq_comm]

/-- The second Hirota bilinear equation $D_X^2(F \cdot F) + D_X^2(G \cdot G) = 0$ holds
identically for the focusing one-soliton ansatz. -/
theorem hirota_mkdvFocusOneSoliton_second (k ω δ T X : ℝ) :
    hirotaDx 2 (mkdvFocusOneSolitonF k ω δ) (mkdvFocusOneSolitonF k ω δ) T X +
      hirotaDx 2 mkdvFocusOneSolitonG mkdvFocusOneSolitonG T X = 0 := by
  rw [hirotaDx_two_self_add, ← iteratedDeriv_one (f := mkdvFocusOneSolitonF k ω δ T),
    iteratedDeriv_mkdvFocusOneSolitonF_x 1, iteratedDeriv_mkdvFocusOneSolitonF_x 2,
    mkdvFocusOneSolitonF_apply, mkdvFocusOneSolitonG_def]
  simp only [deriv_const, iteratedDeriv_const_succ 1]; ring

/-- The focusing Hirota one-soliton field coincides with `mkdvSechSol β k δ 1`. -/
theorem hirotaField_mkdvFocusOneSoliton_eq_mkdvSechSol (β k δ T X : ℝ) :
    hirotaField β (mkdvFocusOneSolitonF k (k ^ 3) δ) mkdvFocusOneSolitonG T X =
      mkdvSechSol β k δ 1 T X := by
  rw [hirotaField_apply, mkdvSechSol_apply,
    ← iteratedDeriv_one (f := mkdvFocusOneSolitonF k (k ^ 3) δ T),
    iteratedDeriv_mkdvFocusOneSolitonF_x 1, mkdvFocusOneSolitonF_apply, mkdvFocusOneSolitonG_def]
  simp only [deriv_const, pow_one, mul_one, mul_zero, sub_zero, one_pow, one_mul]
  rw [← two_mul_exp_div_one_add_sq]; ring

/-- Half-wavenumber form $2 \sqrt{6 / \beta} \, K \, \mathrm{sech}(2 K X - 8 K^3 T + \delta)$
with $K = k / 2$ of the focusing Hirota one-soliton field. -/
theorem hirotaField_mkdvFocusOneSoliton_eq_half_k (β k δ T X : ℝ) :
    hirotaField β (mkdvFocusOneSolitonF k (k ^ 3) δ) mkdvFocusOneSolitonG T X =
      2 * Real.sqrt (6 / β) * (k / 2) *
        (Real.cosh (2 * (k / 2) * X - 8 * (k / 2) ^ 3 * T + δ))⁻¹ := by
  rw [hirotaField_mkdvFocusOneSoliton_eq_mkdvSechSol, mkdvSechSol_apply,
    show 2 * (k / 2) * X - 8 * (k / 2) ^ 3 * T + δ = k * X - k ^ 3 * T + δ by ring]; ring

/-- For $\beta > 0$, the focusing Hirota one-soliton solves the mKdV equation via the Hirota
bilinear theorem. -/
theorem isMKdVSolution_mkdvFocusOneSoliton {β : ℝ} (hβ : 0 < β) (k δ : ℝ) :
    IsMKdVSolution β (hirotaField β (mkdvFocusOneSolitonF k (k ^ 3) δ) mkdvFocusOneSolitonG) :=
  isMKdVSolution_hirotaField hβ
    (Real.contDiff_exp.comp
      (((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add
        contDiff_const))
    contDiff_const
    (fun _ _ ↦ by simp only [mkdvFocusOneSolitonG_apply]; positivity)
    (fun T X ↦ (hirota_mkdvFocusOneSoliton_dispersion_iff k (k ^ 3) δ T X).mpr rfl)
    (hirota_mkdvFocusOneSoliton_second k (k ^ 3) δ)

end FocusingOneSoliton

/-! ### 2. Focusing mKdV 2-soliton via Hirota (Section 12) -/

section FocusingTwoSoliton

/-- Two-soliton phase interaction coefficient $a_{12} = \left(\frac{k_1 - k_2}{k_1 + k_2}\right)^2$.
-/
noncomputable def solitonInteractionCoeff (k₁ k₂ : ℝ) : ℝ := ((k₁ - k₂) / (k₁ + k₂)) ^ 2

/-- Definitional characterization of `solitonInteractionCoeff`. -/
lemma solitonInteractionCoeff_def (k₁ k₂ : ℝ) :
    solitonInteractionCoeff k₁ k₂ = ((k₁ - k₂) / (k₁ + k₂)) ^ 2 := by rfl

/-- Pointwise evaluation of `solitonInteractionCoeff`. -/
@[simp, grind =]
lemma solitonInteractionCoeff_apply (k₁ k₂ : ℝ) :
    solitonInteractionCoeff k₁ k₂ = ((k₁ - k₂) / (k₁ + k₂)) ^ 2 := by rfl

/-- First Hirota auxiliary function $F = e^{\Theta_1} + e^{\Theta_2}$ for the focusing mKdV
two-soliton, with $\Theta_i = k_i X - k_i^3 T + \delta_i$. -/
noncomputable def mkdvFocusTwoSolitonF (k₁ k₂ δ₁ δ₂ T X : ℝ) : ℝ :=
  Real.exp (k₁ * X - k₁ ^ 3 * T + δ₁) + Real.exp (k₂ * X - k₂ ^ 3 * T + δ₂)

/-- Definitional characterization of `mkdvFocusTwoSolitonF`. -/
lemma mkdvFocusTwoSolitonF_def (k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ = fun T X ↦
      Real.exp (k₁ * X - k₁ ^ 3 * T + δ₁) + Real.exp (k₂ * X - k₂ ^ 3 * T + δ₂) := by rfl

/-- Pointwise evaluation of `mkdvFocusTwoSolitonF`. -/
@[simp, grind =]
lemma mkdvFocusTwoSolitonF_apply (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T X =
      Real.exp (k₁ * X - k₁ ^ 3 * T + δ₁) + Real.exp (k₂ * X - k₂ ^ 3 * T + δ₂) := by rfl

/-- Second Hirota auxiliary function $G = 1 - a_{12} e^{\Theta_1 + \Theta_2}$ for the focusing
mKdV two-soliton. -/
noncomputable def mkdvFocusTwoSolitonG (k₁ k₂ δ₁ δ₂ T X : ℝ) : ℝ :=
  1 - solitonInteractionCoeff k₁ k₂ *
    Real.exp ((k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂))

/-- Definitional characterization of `mkdvFocusTwoSolitonG`. -/
lemma mkdvFocusTwoSolitonG_def (k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ = fun T X ↦
      1 - solitonInteractionCoeff k₁ k₂ *
        Real.exp ((k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂)) := by rfl

/-- Pointwise evaluation of `mkdvFocusTwoSolitonG`. -/
@[simp, grind =]
lemma mkdvFocusTwoSolitonG_apply (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T X =
      1 - solitonInteractionCoeff k₁ k₂ *
        Real.exp ((k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂)) := by rfl

/-- Focusing two-soliton rational core in terms of phases $(\Theta_1, \Theta_2)$. -/
noncomputable def focusTwoSolitonRatio (k₁ k₂ θ₁ θ₂ : ℝ) : ℝ :=
  (k₁ * Real.exp θ₁ + k₂ * Real.exp θ₂ +
      solitonInteractionCoeff k₁ k₂ * (k₁ * Real.exp θ₂ + k₂ * Real.exp θ₁) *
        Real.exp (θ₁ + θ₂)) /
    (1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
      8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * Real.exp (θ₁ + θ₂) +
      solitonInteractionCoeff k₁ k₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂))

/-- Definitional characterization of `focusTwoSolitonRatio`. -/
lemma focusTwoSolitonRatio_def (k₁ k₂ : ℝ) :
    focusTwoSolitonRatio k₁ k₂ = fun θ₁ θ₂ ↦
      (k₁ * Real.exp θ₁ + k₂ * Real.exp θ₂ +
          solitonInteractionCoeff k₁ k₂ * (k₁ * Real.exp θ₂ + k₂ * Real.exp θ₁) *
            Real.exp (θ₁ + θ₂)) /
        (1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
          8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * Real.exp (θ₁ + θ₂) +
          solitonInteractionCoeff k₁ k₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂)) := by rfl

/-- Pointwise evaluation of `focusTwoSolitonRatio`. -/
@[simp, grind =]
lemma focusTwoSolitonRatio_apply (k₁ k₂ θ₁ θ₂ : ℝ) :
    focusTwoSolitonRatio k₁ k₂ θ₁ θ₂ =
      (k₁ * Real.exp θ₁ + k₂ * Real.exp θ₂ +
          solitonInteractionCoeff k₁ k₂ * (k₁ * Real.exp θ₂ + k₂ * Real.exp θ₁) *
            Real.exp (θ₁ + θ₂)) /
        (1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
          8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * Real.exp (θ₁ + θ₂) +
          solitonInteractionCoeff k₁ k₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂)) := by rfl

/-- Explicit focusing mKdV two-soliton profile in exponential rational form. -/
noncomputable def mkdvFocusTwoSoliton (β k₁ k₂ δ₁ δ₂ T X : ℝ) : ℝ :=
  2 * Real.sqrt (6 / β) *
    focusTwoSolitonRatio k₁ k₂ (k₁ * X - k₁ ^ 3 * T + δ₁) (k₂ * X - k₂ ^ 3 * T + δ₂)

/-- Definitional characterization of `mkdvFocusTwoSoliton`. -/
lemma mkdvFocusTwoSoliton_def (β k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂ = fun T X ↦
      2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₁ k₂ (k₁ * X - k₁ ^ 3 * T + δ₁) (k₂ * X - k₂ ^ 3 * T + δ₂) := by rfl

/-- Pointwise evaluation of `mkdvFocusTwoSoliton`. -/
@[simp, grind =]
lemma mkdvFocusTwoSoliton_apply (β k₁ k₂ δ₁ δ₂ T X : ℝ) :
    mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂ T X =
      2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₁ k₂ (k₁ * X - k₁ ^ 3 * T + δ₁) (k₂ * X - k₂ ^ 3 * T + δ₂) := by rfl

/-- Strict positivity of $F^2 + G^2$ for the focusing two-soliton pair on all of $\mathbb{R}^2$,
since $F = e^{\Theta_1} + e^{\Theta_2} > 0$. -/
theorem mkdvFocusTwoSoliton_sq_add_sq_pos (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    0 < mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T X ^ 2 +
      mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T X ^ 2 := by
  have hF : 0 < mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T X := by
    rw [mkdvFocusTwoSolitonF_apply]; positivity
  positivity

private lemma iteratedDeriv_mkdvFocusTwoSolitonF_x (n : ℕ) (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    iteratedDeriv n (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T) X =
      k₁ ^ n * Real.exp (k₁ * X - k₁ ^ 3 * T + δ₁) +
        k₂ ^ n * Real.exp (k₂ * X - k₂ ^ 3 * T + δ₂) := by
  have hfun : mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T =
      (fun y ↦ Real.exp (k₁ * y + (-(k₁ ^ 3 * T) + δ₁))) +
        (fun y ↦ Real.exp (k₂ * y + (-(k₂ ^ 3 * T) + δ₂))) := funext fun y ↦ by
    simp only [mkdvFocusTwoSolitonF_apply, Pi.add_apply]; congr 2 <;> ring
  have hc : ∀ k δ : ℝ, ContDiffAt ℝ n (fun y ↦ Real.exp (k * y + (-(k ^ 3 * T) + δ))) X :=
    fun _ _ ↦ (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffAt
  rw [hfun, iteratedDeriv_add (hc k₁ δ₁) (hc k₂ δ₂), iteratedDeriv_exp_affine,
    iteratedDeriv_exp_affine]
  congr 2 <;> congr 1 <;> ring

private lemma deriv_mkdvFocusTwoSolitonF_t (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    deriv (fun s ↦ mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ s X) T =
      -(k₁ ^ 3) * Real.exp (k₁ * X - k₁ ^ 3 * T + δ₁) -
        k₂ ^ 3 * Real.exp (k₂ * X - k₂ ^ 3 * T + δ₂) := by
  have hfun : (fun s ↦ mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ s X) =
      (fun s ↦ Real.exp ((-(k₁ ^ 3)) * s + (k₁ * X + δ₁))) +
        (fun s ↦ Real.exp ((-(k₂ ^ 3)) * s + (k₂ * X + δ₂))) := funext fun s ↦ by
    simp only [mkdvFocusTwoSolitonF_apply, Pi.add_apply]; congr 2 <;> ring
  have hd : ∀ k δ : ℝ, DifferentiableAt ℝ (fun s ↦ Real.exp ((-(k ^ 3)) * s + (k * X + δ))) T :=
    fun _ _ ↦ ((Real.contDiff_exp (n := 1)).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).differentiable (by norm_num) T
  rw [hfun, deriv_add (hd k₁ δ₁) (hd k₂ δ₂), deriv_exp_affine, deriv_exp_affine,
    show -(k₁ ^ 3) * T + (k₁ * X + δ₁) = k₁ * X - k₁ ^ 3 * T + δ₁ by ring,
    show -(k₂ ^ 3) * T + (k₂ * X + δ₂) = k₂ * X - k₂ ^ 3 * T + δ₂ by ring]; ring

private lemma iteratedDeriv_mkdvFocusTwoSolitonG_x (n : ℕ) (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    iteratedDeriv (n + 1) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T) X =
      -solitonInteractionCoeff k₁ k₂ * (k₁ + k₂) ^ (n + 1) *
        Real.exp ((k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂)) := by
  set a := solitonInteractionCoeff k₁ k₂; set b := -((k₁ ^ 3 + k₂ ^ 3) * T) + (δ₁ + δ₂)
  have hfun : mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T =
      (fun _ : ℝ ↦ (1 : ℝ)) - a • (fun y : ℝ ↦ Real.exp ((k₁ + k₂) * y + b)) := funext fun y ↦ by
    simp only [mkdvFocusTwoSolitonG_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    congr 3; ring
  have hc2 : ContDiffAt ℝ (n + 1 : ℕ) (a • fun y : ℝ ↦ Real.exp ((k₁ + k₂) * y + b)) X :=
    (contDiff_const.smul
      (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const))).contDiffAt
  rw [hfun, iteratedDeriv_sub contDiff_const.contDiffAt hc2, iteratedDeriv_const_succ,
    iteratedDeriv_const_smul_field, iteratedDeriv_exp_affine, smul_eq_mul,
    show (k₁ + k₂) * X + b = (k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂) by
      dsimp only [b]; ring]; ring

private lemma deriv_mkdvFocusTwoSolitonG_t (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    deriv (fun s ↦ mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ s X) T =
      solitonInteractionCoeff k₁ k₂ * (k₁ ^ 3 + k₂ ^ 3) *
        Real.exp ((k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂)) := by
  set a := solitonInteractionCoeff k₁ k₂; set c := k₁ * X + δ₁ + (k₂ * X + δ₂)
  have hfun : (fun s ↦ mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ s X) =
      fun s ↦ (1 : ℝ) - a * Real.exp ((-(k₁ ^ 3 + k₂ ^ 3)) * s + c) := funext fun s ↦ by
    simp only [mkdvFocusTwoSolitonG_apply, a, c]; congr 3; ring
  rw [hfun, deriv_const_sub, deriv_const_mul_field, deriv_exp_affine,
    show -(k₁ ^ 3 + k₂ ^ 3) * T + c = (k₁ * X - k₁ ^ 3 * T + δ₁) + (k₂ * X - k₂ ^ 3 * T + δ₂) by
      dsimp only [c]; ring]; ring

/-- The focusing two-soliton Hirota pair $(F, G)$ satisfies $(D_T + D_X^3)(F \cdot G) = 0$
identically on $\mathbb{R}^2$. -/
theorem hirota_mkdvFocusTwoSoliton_first (k₁ k₂ δ₁ δ₂ T X : ℝ) :
    hirotaDt 1 (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) T X +
      hirotaDx 3 (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) T X = 0 := by
  rw [hirotaDt_one, hirotaDx_three, deriv_mkdvFocusTwoSolitonF_t, deriv_mkdvFocusTwoSolitonG_t,
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T),
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T),
    iteratedDeriv_mkdvFocusTwoSolitonF_x 1, iteratedDeriv_mkdvFocusTwoSolitonF_x 2,
    iteratedDeriv_mkdvFocusTwoSolitonF_x 3,
    iteratedDeriv_mkdvFocusTwoSolitonG_x 0, iteratedDeriv_mkdvFocusTwoSolitonG_x 1,
    iteratedDeriv_mkdvFocusTwoSolitonG_x 2]
  simp only [mkdvFocusTwoSolitonF_apply, mkdvFocusTwoSolitonG_apply, Real.exp_add]; ring

/-- The focusing two-soliton Hirota pair $(F, G)$ satisfies
$D_X^2(F \cdot F) + D_X^2(G \cdot G) = 0$ whenever $k_1 + k_2 \ne 0$. -/
theorem hirota_mkdvFocusTwoSoliton_second {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (δ₁ δ₂ T X : ℝ) :
    hirotaDx 2 (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) T X +
      hirotaDx 2 (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) T X = 0 := by
  rw [hirotaDx_two_self_add,
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T),
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T),
    iteratedDeriv_mkdvFocusTwoSolitonF_x 1, iteratedDeriv_mkdvFocusTwoSolitonF_x 2,
    iteratedDeriv_mkdvFocusTwoSolitonG_x 0, iteratedDeriv_mkdvFocusTwoSolitonG_x 1]
  simp only [mkdvFocusTwoSolitonF_apply, mkdvFocusTwoSolitonG_apply, solitonInteractionCoeff_apply,
    Real.exp_add]
  field_simp [hk]; ring

private lemma focusTwoSoliton_denom_eq {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (θ₁ θ₂ : ℝ) :
    (Real.exp θ₁ + Real.exp θ₂) ^ 2 +
        (1 - solitonInteractionCoeff k₁ k₂ * Real.exp (θ₁ + θ₂)) ^ 2 =
      1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
        8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * Real.exp (θ₁ + θ₂) +
        solitonInteractionCoeff k₁ k₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂) := by
  rw [exp_two_eq_sq θ₁, exp_two_eq_sq θ₂,
    show Real.exp (2 * θ₁ + 2 * θ₂) = Real.exp (θ₁ + θ₂) ^ 2 by
      rw [show 2 * θ₁ + 2 * θ₂ = 2 * (θ₁ + θ₂) by ring, exp_two_eq_sq],
    Real.exp_add, solitonInteractionCoeff_apply]
  field_simp [hk]; ring

/-- For $k_1 + k_2 \ne 0$, the Hirota field built from $(F, G)$ agrees pointwise with
`mkdvFocusTwoSoliton`. -/
theorem hirotaField_mkdvFocusTwoSoliton {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (β δ₁ δ₂ T X : ℝ) :
    hirotaField β (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) T X =
      mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂ T X := by
  rw [hirotaField_apply, mkdvFocusTwoSoliton_apply, focusTwoSolitonRatio_apply,
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂ T),
    ← iteratedDeriv_one (f := mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂ T),
    iteratedDeriv_mkdvFocusTwoSolitonF_x 1, iteratedDeriv_mkdvFocusTwoSolitonG_x 0]
  simp only [mkdvFocusTwoSolitonF_apply, mkdvFocusTwoSolitonG_apply]
  rw [focusTwoSoliton_denom_eq hk]; congr 2; ring

private lemma contDiff_focusTwoSolitonRatio {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) :
    ContDiff ℝ ⊤ (Function.uncurry (focusTwoSolitonRatio k₁ k₂)) := by
  have he1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp p.1) := Real.contDiff_exp.comp contDiff_fst
  have he2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp p.2) := Real.contDiff_exp.comp contDiff_snd
  have he12 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) :=
    Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd)
  refine (((contDiff_const.mul he1).add (contDiff_const.mul he2)).add
      ((contDiff_const.mul ((contDiff_const.mul he2).add (contDiff_const.mul he1))).mul he12)).div
    ((((contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).add
      (contDiff_const.mul he12)).add
      (contDiff_const.mul (Real.contDiff_exp.comp
        ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))))) fun p ↦ ?_
  rw [← focusTwoSoliton_denom_eq hk]; positivity

/-- Joint smoothness of `mkdvFocusTwoSoliton` on $\mathbb{R} \times \mathbb{R}$ for
$k_1 + k_2 \ne 0$. -/
theorem contDiff_mkdvFocusTwoSoliton {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (β δ₁ δ₂ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂)) :=
  contDiff_const.mul ((contDiff_focusTwoSolitonRatio hk).comp
    ((((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add
        contDiff_const).prodMk
      (((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add
        contDiff_const)))

/-- For $\beta > 0$ and $k_1 + k_2 \ne 0$, `mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂` solves the focusing
mKdV equation via `isMKdVSolution_hirotaField`. -/
theorem isMKdVSolution_mkdvFocusTwoSoliton {β k₁ k₂ : ℝ} (hβ : 0 < β) (hk : k₁ + k₂ ≠ 0)
    (δ₁ δ₂ : ℝ) : IsMKdVSolution β (mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂) := by
  rw [show mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂ =
      hirotaField β (mkdvFocusTwoSolitonF k₁ k₂ δ₁ δ₂) (mkdvFocusTwoSolitonG k₁ k₂ δ₁ δ₂) from
    funext fun T ↦ funext fun X ↦ (hirotaField_mkdvFocusTwoSoliton hk β δ₁ δ₂ T X).symm]
  have hΘ₁ : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ k₁ * p.2 - k₁ ^ 3 * p.1 + δ₁) :=
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add contDiff_const
  have hΘ₂ : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ k₂ * p.2 - k₂ ^ 3 * p.1 + δ₂) :=
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).add contDiff_const
  exact isMKdVSolution_hirotaField hβ
    ((Real.contDiff_exp.comp hΘ₁).add (Real.contDiff_exp.comp hΘ₂))
    (contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp (hΘ₁.add hΘ₂))))
    (fun T X ↦ (mkdvFocusTwoSoliton_sq_add_sq_pos k₁ k₂ δ₁ δ₂ T X).ne')
    (hirota_mkdvFocusTwoSoliton_first k₁ k₂ δ₁ δ₂)
    (hirota_mkdvFocusTwoSoliton_second hk δ₁ δ₂)

end FocusingTwoSoliton

/-! ### 3. Focusing Gardner 2-soliton and elastic scattering phase shifts (Section 14) -/

section FocusingGardnerTwoSoliton

/-- Explicit focusing Gardner two-soliton profile in exponential rational form, with phases
$\theta_i = k_i x - (k_i^2 - \frac{\alpha^2}{4\beta}) k_i t + \delta_i$. -/
noncomputable def gardnerFocusTwoSoliton (α β k₁ k₂ δ₁ δ₂ t x : ℝ) : ℝ :=
  -(α / (2 * β)) + 2 * Real.sqrt (6 / β) *
    focusTwoSolitonRatio k₁ k₂
      (k₁ * x - (k₁ ^ 2 - α ^ 2 / (4 * β)) * k₁ * t + δ₁)
      (k₂ * x - (k₂ ^ 2 - α ^ 2 / (4 * β)) * k₂ * t + δ₂)

/-- Definitional characterization of `gardnerFocusTwoSoliton`. -/
lemma gardnerFocusTwoSoliton_def (α β k₁ k₂ δ₁ δ₂ : ℝ) :
    gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ = fun t x ↦
      -(α / (2 * β)) + 2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₁ k₂
          (k₁ * x - (k₁ ^ 2 - α ^ 2 / (4 * β)) * k₁ * t + δ₁)
          (k₂ * x - (k₂ ^ 2 - α ^ 2 / (4 * β)) * k₂ * t + δ₂) := by rfl

/-- Pointwise evaluation of `gardnerFocusTwoSoliton`. -/
@[simp, grind =]
lemma gardnerFocusTwoSoliton_apply (α β k₁ k₂ δ₁ δ₂ t x : ℝ) :
    gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t x =
      -(α / (2 * β)) + 2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₁ k₂
          (k₁ * x - (k₁ ^ 2 - α ^ 2 / (4 * β)) * k₁ * t + δ₁)
          (k₂ * x - (k₂ ^ 2 - α ^ 2 / (4 * β)) * k₂ * t + δ₂) := by rfl

/-- Exact Galilean generation of `gardnerFocusTwoSoliton` from `mkdvFocusTwoSoliton`. -/
theorem gardnerFocusTwoSoliton_eq_galileanToGardner (α β k₁ k₂ δ₁ δ₂ : ℝ) :
    gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ =
      galileanToGardner α β (mkdvFocusTwoSoliton β k₁ k₂ δ₁ δ₂) := by
  funext t x
  simp only [gardnerFocusTwoSoliton_apply, galileanToGardner_apply, mkdvFocusTwoSoliton_apply]
  rw [show k₁ * (x + α ^ 2 / (4 * β) * t) - k₁ ^ 3 * t + δ₁ =
      k₁ * x - (k₁ ^ 2 - α ^ 2 / (4 * β)) * k₁ * t + δ₁ by ring,
    show k₂ * (x + α ^ 2 / (4 * β) * t) - k₂ ^ 3 * t + δ₂ =
      k₂ * x - (k₂ ^ 2 - α ^ 2 / (4 * β)) * k₂ * t + δ₂ by ring]; ring

/-- For $\beta > 0$ and $k_1 + k_2 \ne 0$, `gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂` solves the
focusing Gardner equation. -/
theorem isGardnerSolution_gardnerFocusTwoSoliton {β k₁ k₂ : ℝ} (hβ : 0 < β) (hk : k₁ + k₂ ≠ 0)
    (α δ₁ δ₂ : ℝ) : IsGardnerSolution α β (gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂) := by
  rw [gardnerFocusTwoSoliton_eq_galileanToGardner]
  exact (isMKdVSolution_mkdvFocusTwoSoliton hβ hk δ₁ δ₂).toGardner hβ.ne'
    ((contDiff_mkdvFocusTwoSoliton hk β δ₁ δ₂).differentiable (by norm_num))

/-- For distinct positive wavenumbers $0 < k_2 < k_1$, $0 < a_{12} < 1$. -/
theorem solitonInteractionCoeff_pos_lt_one {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁) :
    0 < solitonInteractionCoeff k₁ k₂ ∧ solitonInteractionCoeff k₁ k₂ < 1 := by
  rw [solitonInteractionCoeff_apply]
  have hsum : 0 < k₁ + k₂ := by linarith
  have hq_pos : 0 < (k₁ - k₂) / (k₁ + k₂) := div_pos (by linarith) hsum
  have hq_lt : (k₁ - k₂) / (k₁ + k₂) < 1 := (div_lt_one hsum).mpr (by linarith)
  exact ⟨sq_pos_of_pos hq_pos, by nlinarith⟩

/-- Forward phase shift of the taller (faster) soliton: $-(1 / k_1) \log a_{12} > 0$. -/
theorem gardnerFocusTwoSoliton_phaseShift_soliton1_pos {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁) :
    0 < -(1 / k₁) * Real.log (solitonInteractionCoeff k₁ k₂) := by
  obtain ⟨hpos, hlt⟩ := solitonInteractionCoeff_pos_lt_one hk₂ hk
  have hlog : Real.log (solitonInteractionCoeff k₁ k₂) < 0 := Real.log_neg hpos hlt
  have hinv : 0 < 1 / k₁ := one_div_pos.mpr (by linarith)
  nlinarith

/-- Backward phase shift of the shorter (slower) soliton: $(1 / k_2) \log a_{12} < 0$. -/
theorem gardnerFocusTwoSoliton_phaseShift_soliton2_neg {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁) :
    (1 / k₂) * Real.log (solitonInteractionCoeff k₁ k₂) < 0 := by
  obtain ⟨hpos, hlt⟩ := solitonInteractionCoeff_pos_lt_one hk₂ hk
  have hlog : Real.log (solitonInteractionCoeff k₁ k₂) < 0 := Real.log_neg hpos hlt
  have hinv : 0 < 1 / k₂ := one_div_pos.mpr hk₂
  nlinarith

private lemma focusTwoSolitonRatio_tendsto_atBot (k₁ k₂ θ₁ : ℝ)
    {L : Filter ℝ} {θ₂ : ℝ → ℝ} (hθ₂ : Tendsto θ₂ L atBot) :
    Tendsto (fun t ↦ focusTwoSolitonRatio k₁ k₂ θ₁ (θ₂ t))
      L (𝓝 (k₁ * (Real.cosh θ₁)⁻¹ / 2)) := by
  have he₂ : Tendsto (fun t ↦ Real.exp (θ₂ t)) L (𝓝 0) := Real.tendsto_exp_atBot.comp hθ₂
  set a := solitonInteractionCoeff k₁ k₂; set e₁ := Real.exp θ₁
  have hnum : Tendsto (fun t ↦ k₁ * e₁ + k₂ * Real.exp (θ₂ t) +
      a * (k₁ * Real.exp (θ₂ t) + k₂ * e₁) * (e₁ * Real.exp (θ₂ t))) L (𝓝 (k₁ * e₁)) := by
    simpa using (tendsto_const_nhds.add (he₂.const_mul k₂)).add
      ((((he₂.const_mul k₁).add tendsto_const_nhds).const_mul a).mul (he₂.const_mul e₁))
  have hden : Tendsto (fun t ↦ 1 + e₁ ^ 2 + Real.exp (θ₂ t) ^ 2 +
      8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * (e₁ * Real.exp (θ₂ t)) +
      a ^ 2 * (e₁ ^ 2 * Real.exp (θ₂ t) ^ 2)) L (𝓝 (1 + e₁ ^ 2)) := by
    simpa using ((tendsto_const_nhds.add (he₂.pow 2)).add
      ((he₂.const_mul e₁).const_mul _)).add (((he₂.pow 2).const_mul _).const_mul _)
  have hlim : k₁ * e₁ / (1 + e₁ ^ 2) = k₁ * (Real.cosh θ₁)⁻¹ / 2 := by
    rw [← two_mul_exp_div_one_add_sq]; ring
  rw [← hlim]
  refine (hnum.div hden (by positivity : (1 + e₁ ^ 2) ≠ 0)).congr fun t ↦ ?_
  simp only [Pi.div_apply, focusTwoSolitonRatio_apply]
  rw [exp_two_eq_sq θ₁, exp_two_eq_sq (θ₂ t), Real.exp_add,
    show Real.exp (2 * θ₁ + 2 * θ₂ t) = e₁ ^ 2 * Real.exp (θ₂ t) ^ 2 by
      rw [Real.exp_add, exp_two_eq_sq, exp_two_eq_sq]]

private lemma focusTwoSolitonRatio_tendsto_atTop {k₁ k₂ : ℝ}
    (ha : 0 < solitonInteractionCoeff k₁ k₂)
    (θ₁ : ℝ) {L : Filter ℝ} {θ₂ : ℝ → ℝ} (hθ₂ : Tendsto θ₂ L atTop) :
    Tendsto (fun t ↦ focusTwoSolitonRatio k₁ k₂ θ₁ (θ₂ t))
      L (𝓝 (k₁ * (Real.cosh (θ₁ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹ / 2)) := by
  have hinv : Tendsto (fun t ↦ (Real.exp (θ₂ t))⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hθ₂)
  set a := solitonInteractionCoeff k₁ k₂; set e₁ := Real.exp θ₁
  have hnum : Tendsto (fun t ↦ k₁ * e₁ * (Real.exp (θ₂ t))⁻¹ ^ 2 + k₂ * (Real.exp (θ₂ t))⁻¹ +
      a * k₁ * e₁ + a * k₂ * e₁ ^ 2 * (Real.exp (θ₂ t))⁻¹) L (𝓝 (a * k₁ * e₁)) := by
    simpa [add_assoc] using (((hinv.pow 2).const_mul (k₁ * e₁)).add (hinv.const_mul k₂)).add
      ((tendsto_const_nhds (x := a * k₁ * e₁)).add (hinv.const_mul (a * k₂ * e₁ ^ 2)))
  have hden : Tendsto (fun t ↦ (Real.exp (θ₂ t))⁻¹ ^ 2 + e₁ ^ 2 * (Real.exp (θ₂ t))⁻¹ ^ 2 + 1 +
      8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * e₁ * (Real.exp (θ₂ t))⁻¹ + a ^ 2 * e₁ ^ 2)
      L (𝓝 (1 + (a * e₁) ^ 2)) := by
    simpa [add_assoc, mul_pow] using (((hinv.pow 2).add ((hinv.pow 2).const_mul (e₁ ^ 2))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hinv.const_mul (8 * k₁ * k₂ / (k₁ + k₂) ^ 2 * e₁)))).add
      (tendsto_const_nhds (x := a ^ 2 * e₁ ^ 2))
  have hlim : a * k₁ * e₁ / (1 + (a * e₁) ^ 2) = k₁ * (Real.cosh (θ₁ + Real.log a))⁻¹ / 2 := by
    rw [← two_mul_exp_div_one_add_sq, Real.exp_add, Real.exp_log ha]; ring
  rw [← hlim]
  refine (hnum.div hden (by positivity : (1 + (a * e₁) ^ 2) ≠ 0)).congr fun t ↦ ?_
  simp only [Pi.div_apply, focusTwoSolitonRatio_apply]
  have he2_ne : Real.exp (θ₂ t) ≠ 0 := (Real.exp_pos _).ne'
  rw [exp_two_eq_sq θ₁, exp_two_eq_sq (θ₂ t), Real.exp_add,
    show Real.exp (2 * θ₁ + 2 * θ₂ t) = e₁ ^ 2 * Real.exp (θ₂ t) ^ 2 by
      rw [Real.exp_add, exp_two_eq_sq, exp_two_eq_sq]]
  field_simp [he2_ne]; ring

private lemma solitonInteractionCoeff_comm (k₁ k₂ : ℝ) :
    solitonInteractionCoeff k₁ k₂ = solitonInteractionCoeff k₂ k₁ := by
  simp only [solitonInteractionCoeff_apply]
  rw [show k₂ + k₁ = k₁ + k₂ by ring, show k₂ - k₁ = -(k₁ - k₂) by ring, neg_div, neg_sq]

private lemma focusTwoSolitonRatio_swap (k₁ k₂ θ₁ θ₂ : ℝ) :
    focusTwoSolitonRatio k₁ k₂ θ₁ θ₂ = focusTwoSolitonRatio k₂ k₁ θ₂ θ₁ := by
  simp only [focusTwoSolitonRatio_apply, solitonInteractionCoeff_comm k₁ k₂]
  rw [show θ₁ + θ₂ = θ₂ + θ₁ by ring, show 2 * θ₁ + 2 * θ₂ = 2 * θ₂ + 2 * θ₁ by ring,
    show k₁ + k₂ = k₂ + k₁ by ring]; ring

private lemma gardnerFocusTwoSoliton_along_soliton1 (α β k₁ k₂ δ₁ δ₂ ξ t : ℝ) :
    gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t ((k₁ ^ 2 - α ^ 2 / (4 * β)) * t + ξ) =
      -(α / (2 * β)) + 2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₁ k₂ (k₁ * ξ + δ₁) (k₂ * (k₁ ^ 2 - k₂ ^ 2) * t + (k₂ * ξ + δ₂)) := by
  simp only [gardnerFocusTwoSoliton_apply]
  congr 3 <;> ring

private lemma gardnerFocusTwoSoliton_along_soliton2 (α β k₁ k₂ δ₁ δ₂ ξ t : ℝ) :
    gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t ((k₂ ^ 2 - α ^ 2 / (4 * β)) * t + ξ) =
      -(α / (2 * β)) + 2 * Real.sqrt (6 / β) *
        focusTwoSolitonRatio k₂ k₁ (k₂ * ξ + δ₂) (k₁ * (k₂ ^ 2 - k₁ ^ 2) * t + (k₁ * ξ + δ₁)) := by
  simp only [gardnerFocusTwoSoliton_apply]
  rw [focusTwoSolitonRatio_swap]
  congr 3 <;> ring

/-- Along the faster soliton trajectory $x(t) = (k_1^2 - \frac{\alpha^2}{4\beta}) t + \xi$, as
$t \to +\infty$ the focusing Gardner two-soliton converges to the phase-shifted one-soliton profile
shifted by $\log a_{12}$. -/
theorem tendsto_gardnerFocusTwoSoliton_soliton1_atTop {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁)
    (α β δ₁ δ₂ ξ : ℝ) :
    Tendsto
      (fun t ↦ gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t
        ((k₁ ^ 2 - α ^ 2 / (4 * β)) * t + ξ))
      atTop
      (𝓝 (-(α / (2 * β)) + Real.sqrt (6 / β) * k₁ *
        (Real.cosh (k₁ * ξ + δ₁ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹)) := by
  have hθ₂ : Tendsto (fun t : ℝ ↦ k₂ * (k₁ ^ 2 - k₂ ^ 2) * t + (k₂ * ξ + δ₂)) atTop atTop :=
    (tendsto_id.const_mul_atTop (mul_pos hk₂ (by nlinarith))).atTop_add tendsto_const_nhds
  simpa only [gardnerFocusTwoSoliton_along_soliton1, mul_div_cancel₀,
    show 2 * Real.sqrt (6 / β) * (k₁ *
      (Real.cosh (k₁ * ξ + δ₁ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹ / 2) =
      Real.sqrt (6 / β) * k₁ *
      (Real.cosh (k₁ * ξ + δ₁ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹ by ring] using
    ((focusTwoSolitonRatio_tendsto_atTop (solitonInteractionCoeff_pos_lt_one hk₂ hk).1
      (k₁ * ξ + δ₁) hθ₂).const_mul (2 * Real.sqrt (6 / β))).const_add (-(α / (2 * β)))

/-- Along the faster soliton trajectory $x(t) = (k_1^2 - \frac{\alpha^2}{4\beta}) t + \xi$, as
$t \to -\infty$ the focusing Gardner two-soliton converges to the unshifted one-soliton profile. -/
theorem tendsto_gardnerFocusTwoSoliton_soliton1_atBot {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁)
    (α β δ₁ δ₂ ξ : ℝ) :
    Tendsto
      (fun t ↦ gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t
        ((k₁ ^ 2 - α ^ 2 / (4 * β)) * t + ξ))
      atBot
      (𝓝 (-(α / (2 * β)) + Real.sqrt (6 / β) * k₁ * (Real.cosh (k₁ * ξ + δ₁))⁻¹)) := by
  have hθ₂ : Tendsto (fun t : ℝ ↦ k₂ * (k₁ ^ 2 - k₂ ^ 2) * t + (k₂ * ξ + δ₂)) atBot atBot :=
    (tendsto_id.const_mul_atBot (mul_pos hk₂ (by nlinarith))).atBot_add tendsto_const_nhds
  simpa only [gardnerFocusTwoSoliton_along_soliton1,
    show 2 * Real.sqrt (6 / β) * (k₁ * (Real.cosh (k₁ * ξ + δ₁))⁻¹ / 2) =
      Real.sqrt (6 / β) * k₁ * (Real.cosh (k₁ * ξ + δ₁))⁻¹ by ring] using
    ((focusTwoSolitonRatio_tendsto_atBot k₁ k₂ (k₁ * ξ + δ₁) hθ₂).const_mul
      (2 * Real.sqrt (6 / β))).const_add (-(α / (2 * β)))

/-- Along the slower soliton trajectory $x(t) = (k_2^2 - \frac{\alpha^2}{4\beta}) t + \xi$, as
$t \to +\infty$ the focusing Gardner two-soliton converges to the unshifted one-soliton profile. -/
theorem tendsto_gardnerFocusTwoSoliton_soliton2_atTop {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁)
    (α β δ₁ δ₂ ξ : ℝ) :
    Tendsto
      (fun t ↦ gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t
        ((k₂ ^ 2 - α ^ 2 / (4 * β)) * t + ξ))
      atTop
      (𝓝 (-(α / (2 * β)) + Real.sqrt (6 / β) * k₂ * (Real.cosh (k₂ * ξ + δ₂))⁻¹)) := by
  have hθ₁ : Tendsto (fun t : ℝ ↦ k₁ * (k₂ ^ 2 - k₁ ^ 2) * t + (k₁ * ξ + δ₁)) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg
      (mul_neg_of_pos_of_neg (by linarith) (by nlinarith))).atBot_add tendsto_const_nhds
  simpa only [gardnerFocusTwoSoliton_along_soliton2,
    show 2 * Real.sqrt (6 / β) * (k₂ * (Real.cosh (k₂ * ξ + δ₂))⁻¹ / 2) =
      Real.sqrt (6 / β) * k₂ * (Real.cosh (k₂ * ξ + δ₂))⁻¹ by ring] using
    ((focusTwoSolitonRatio_tendsto_atBot k₂ k₁ (k₂ * ξ + δ₂) hθ₁).const_mul
      (2 * Real.sqrt (6 / β))).const_add (-(α / (2 * β)))

/-- Along the slower soliton trajectory $x(t) = (k_2^2 - \frac{\alpha^2}{4\beta}) t + \xi$, as
$t \to -\infty$ the focusing Gardner two-soliton converges to the phase-shifted one-soliton profile
shifted by $\log a_{12}$. -/
theorem tendsto_gardnerFocusTwoSoliton_soliton2_atBot {k₁ k₂ : ℝ} (hk₂ : 0 < k₂) (hk : k₂ < k₁)
    (α β δ₁ δ₂ ξ : ℝ) :
    Tendsto
      (fun t ↦ gardnerFocusTwoSoliton α β k₁ k₂ δ₁ δ₂ t
        ((k₂ ^ 2 - α ^ 2 / (4 * β)) * t + ξ))
      atBot
      (𝓝 (-(α / (2 * β)) + Real.sqrt (6 / β) * k₂ *
        (Real.cosh (k₂ * ξ + δ₂ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹)) := by
  have ha_pos : 0 < solitonInteractionCoeff k₂ k₁ := by
    rw [solitonInteractionCoeff_comm]; exact (solitonInteractionCoeff_pos_lt_one hk₂ hk).1
  have hθ₁ : Tendsto (fun t : ℝ ↦ k₁ * (k₂ ^ 2 - k₁ ^ 2) * t + (k₁ * ξ + δ₁)) atBot atTop :=
    (tendsto_id.const_mul_atBot_of_neg
      (mul_neg_of_pos_of_neg (by linarith) (by nlinarith))).atTop_add tendsto_const_nhds
  simpa only [gardnerFocusTwoSoliton_along_soliton2, solitonInteractionCoeff_comm k₂ k₁,
    show 2 * Real.sqrt (6 / β) * (k₂ *
      (Real.cosh (k₂ * ξ + δ₂ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹ / 2) =
      Real.sqrt (6 / β) * k₂ *
      (Real.cosh (k₂ * ξ + δ₂ + Real.log (solitonInteractionCoeff k₁ k₂)))⁻¹ by ring] using
    ((focusTwoSolitonRatio_tendsto_atTop ha_pos (k₂ * ξ + δ₂) hθ₁).const_mul
      (2 * Real.sqrt (6 / β))).const_add (-(α / (2 * β)))

end FocusingGardnerTwoSoliton

/-! ### 4. Defocusing Hirota bilinear theorem and defocusing 2-solitons (Sections 12 & 14) -/

section DefocusingTwoSolitons

/-- Defocusing Hirota field transformation
$w(t, x) = \sqrt{-6 / \beta} \, \frac{M_x N - M N_x}{M N}$ for $\beta < 0$. -/
noncomputable def defocusHirotaField (β : ℝ) (M N : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.sqrt (-6 / β) * ((deriv (M t) x * N t x - M t x * deriv (N t) x) / (M t x * N t x))

/-- Definitional characterization of `defocusHirotaField`. -/
lemma defocusHirotaField_def (β : ℝ) (M N : ℝ → ℝ → ℝ) :
    defocusHirotaField β M N = fun t x ↦
      Real.sqrt (-6 / β) *
        ((deriv (M t) x * N t x - M t x * deriv (N t) x) / (M t x * N t x)) := by rfl

/-- Pointwise evaluation of `defocusHirotaField`. -/
@[simp, grind =]
lemma defocusHirotaField_apply (β : ℝ) (M N : ℝ → ℝ → ℝ) (t x : ℝ) :
    defocusHirotaField β M N t x =
      Real.sqrt (-6 / β) *
        ((deriv (M t) x * N t x - M t x * deriv (N t) x) / (M t x * N t x)) := by rfl

private lemma iteratedDeriv_two_logDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : ∀ y, f y ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ deriv f y / f y) x =
      (iteratedDeriv 3 f x * f x ^ 2 - 3 * iteratedDeriv 2 f x * deriv f x * f x +
        2 * deriv f x ^ 3) / f x ^ 3 := by
  have hf0d : ∀ y, HasDerivAt f (deriv f y) y :=
    fun y ↦ (hf.differentiable (by norm_num) y).hasDerivAt
  have hf1d : ∀ y, HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (hf.of_le (by norm_num)) y
  have hd1 : deriv (fun y ↦ deriv f y / f y) =
      fun y ↦ (iteratedDeriv 2 f y * f y - deriv f y ^ 2) / f y ^ 2 := funext fun y ↦ by
    rw [show (fun y ↦ deriv f y / f y) = deriv f / f from rfl,
      ((hf1d y).div (hf0d y) (hf0 y)).deriv]; ring
  have hnum : HasDerivAt (fun y ↦ iteratedDeriv 2 f y * f y - deriv f y ^ 2)
      (iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x) x := by
    convert ((hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf x).mul (hf0d x)).sub
      ((hf1d x).pow 2) using 1; ring
  have hden : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * deriv f x) x := by
    convert (hf0d x).pow 2 using 1; ring
  have hdiv : HasDerivAt (fun y ↦ (iteratedDeriv 2 f y * f y - deriv f y ^ 2) / f y ^ 2)
      (((iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x) * f x ^ 2 -
        (iteratedDeriv 2 f x * f x - deriv f x ^ 2) * (2 * f x * deriv f x)) / (f x ^ 2) ^ 2) x :=
    hnum.div hden (pow_ne_zero 2 (hf0 x))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hdiv.deriv]
  have hfx := hf0 x; field_simp [hfx]; ring

/-- Exact integrated Hirota bilinear identity in the defocusing regime ($\beta < 0$). -/
theorem defocusHirota_integrated_identity {β : ℝ} (hβ : β < 0) {M N : ℝ → ℝ → ℝ} {t : ℝ}
    (hM : ContDiff ℝ 3 (M t)) (hN : ContDiff ℝ 3 (N t))
    (hM0 : ∀ y, M t y ≠ 0) (hN0 : ∀ y, N t y ≠ 0) (x : ℝ) :
    Real.sqrt (-6 / β) * (hirotaDt 1 M N t x / (M t x * N t x)) +
      (1 / 3) * β * defocusHirotaField β M N t x ^ 3 +
      iteratedDeriv 2 (defocusHirotaField β M N t) x =
      Real.sqrt (-6 / β) *
        ((hirotaDt 1 M N t x + hirotaDx 3 M N t x) / (M t x * N t x) -
          3 * hirotaDx 1 M N t x * hirotaDx 2 M N t x / (M t x * N t x) ^ 2) := by
  have hfun : defocusHirotaField β M N t =
      Real.sqrt (-6 / β) • ((fun y ↦ deriv (M t) y / M t y) - (fun y ↦ deriv (N t) y / N t y)) :=
    funext fun y ↦ by
      simp only [defocusHirotaField_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hMy := hM0 y; have hNy := hN0 y; field_simp [hMy, hNy]
  have hcd : ∀ {f : ℝ → ℝ}, ContDiff ℝ 3 f → (∀ y, f y ≠ 0) →
      ContDiffAt ℝ 2 (fun y ↦ deriv f y / f y) x := fun {f} hf hf0 ↦ by
    have h1 : ContDiff ℝ 2 (deriv f) := by
      simpa only [iteratedDeriv_one, Nat.cast_ofNat] using
        contDiff_iteratedDeriv_of_add (n := 2) (k := 1) hf
    exact (h1.div (hf.of_le (by norm_num)) hf0).contDiffAt
  have h2 : iteratedDeriv 2 (defocusHirotaField β M N t) x =
      Real.sqrt (-6 / β) *
        (iteratedDeriv 2 (fun y ↦ deriv (M t) y / M t y) x -
          iteratedDeriv 2 (fun y ↦ deriv (N t) y / N t y) x) := by
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_sub (hcd hM hM0) (hcd hN hN0),
      smul_eq_mul]
  rw [h2, iteratedDeriv_two_logDeriv hM hM0 x, iteratedDeriv_two_logDeriv hN hN0 x,
    defocusHirotaField_apply, hirotaDt_one, hirotaDx_one, hirotaDx_two, hirotaDx_three,
    mul_pow, pow_succ (Real.sqrt _), Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hβ.le)]
  have hMx := hM0 x; have hNx := hN0 x; have hβne : β ≠ 0 := hβ.ne
  field_simp [hMx, hNx, hβne]; ring

private lemma hasDerivAt_logDeriv_t_x {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hf0 : ∀ t x, f t x ≠ 0) (t x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t / f t y)
      (deriv (fun s ↦ deriv (f s) x / f s x) t) x := by
  have hft : HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t :=
    ((hf.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      (by norm_num) t).hasDerivAt
  have hfx : HasDerivAt (f t) (deriv (f t) x) x :=
    ((hf.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
      (by norm_num) x).hasDerivAt
  obtain ⟨hfxt, hftx⟩ := hasDerivAt_spatial_deriv_t hf t x
  have hdiv : HasDerivAt (fun s ↦ deriv (f s) x / f s x)
      ((deriv (fun y ↦ deriv (fun s ↦ f s y) t) x * f t x -
        deriv (f t) x * deriv (fun s ↦ f s x) t) / f t x ^ 2) t :=
    hfxt.div hft (hf0 t x)
  rw [hdiv.deriv]; convert hftx.div hfx (hf0 t x) using 1; ring

/-- Defocusing Hirota bilinear theorem ($\beta < 0$): if $C^4$ nonvanishing functions $M, N$ satisfy
$D_x^2(M \cdot N) = c_0 M N$ and $(D_t + D_x^3 - 3 c_0 D_x)(M \cdot N) = 0$ for some constant
$c_0 \in \mathbb{R}$, then `defocusHirotaField β M N` solves the defocusing mKdV equation. -/
theorem isMKdVSolution_defocusHirotaField {β : ℝ} (hβ : β < 0) {M N : ℝ → ℝ → ℝ} (c₀ : ℝ)
    (hM : ContDiff ℝ 4 (Function.uncurry M)) (hN : ContDiff ℝ 4 (Function.uncurry N))
    (hM0 : ∀ t x, M t x ≠ 0) (hN0 : ∀ t x, N t x ≠ 0)
    (hB₂ : ∀ t x, hirotaDx 2 M N t x = c₀ * (M t x * N t x))
    (hB₁ : ∀ t x, hirotaDt 1 M N t x + hirotaDx 3 M N t x -
      3 * c₀ * hirotaDx 1 M N t x = 0) :
    IsMKdVSolution β (defocusHirotaField β M N) := by
  have hM3 := hM.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hN3 := hN.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hw_cd : ContDiff ℝ 3 (Function.uncurry (defocusHirotaField β M N)) :=
    contDiff_const.mul ((((contDiff_spatial_deriv (n := 3) hM).mul hN3).sub
      (hM3.mul (contDiff_spatial_deriv (n := 3) hN))).div (hM3.mul hN3) fun p ↦
        mul_ne_zero (hM0 p.1 p.2) (hN0 p.1 p.2))
  rw [isMKdVSolution_def, isGardnerSolution_iff]
  refine ⟨fun t x ↦ (hw_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t,
    fun t ↦ hw_cd.comp (contDiff_const.prodMk contDiff_id), fun t x ↦ ?_⟩
  have hzero : (fun y ↦
      Real.sqrt (-6 / β) * (hirotaDt 1 M N t y / (M t y * N t y)) +
        (1 / 3) * β * defocusHirotaField β M N t y ^ 3 +
        iteratedDeriv 2 (defocusHirotaField β M N t) y) = fun _ ↦ 0 := funext fun y ↦ by
    rw [defocusHirota_integrated_identity hβ
      (hM3.comp (contDiff_const.prodMk contDiff_id))
      (hN3.comp (contDiff_const.prodMk contDiff_id)) (hM0 t) (hN0 t) y, hB₂ t y]
    have hMN := mul_ne_zero (hM0 t y) (hN0 t y)
    rw [show (hirotaDt 1 M N t y + hirotaDx 3 M N t y) / (M t y * N t y) -
        3 * hirotaDx 1 M N t y * (c₀ * (M t y * N t y)) / (M t y * N t y) ^ 2 =
        (hirotaDt 1 M N t y + hirotaDx 3 M N t y - 3 * c₀ * hirotaDx 1 M N t y) /
          (M t y * N t y) by field_simp [hMN], hB₁ t y, zero_div, mul_zero]
  have hd_t : HasDerivAt
      (fun y ↦ Real.sqrt (-6 / β) * (hirotaDt 1 M N t y / (M t y * N t y)))
      (deriv (fun s ↦ defocusHirotaField β M N s x) t) x := by
    have hEq_y : (fun y ↦ Real.sqrt (-6 / β) * (hirotaDt 1 M N t y / (M t y * N t y))) =
        fun y ↦ Real.sqrt (-6 / β) *
          (deriv (fun s ↦ M s y) t / M t y - deriv (fun s ↦ N s y) t / N t y) := funext fun y ↦ by
      rw [hirotaDt_one]; have hMy := hM0 t y; have hNy := hN0 t y; field_simp [hMy, hNy]
    have hEq_s : (fun s ↦ defocusHirotaField β M N s x) =
        fun s ↦ Real.sqrt (-6 / β) *
          (deriv (M s) x / M s x - deriv (N s) x / N s x) := funext fun s ↦ by
      rw [defocusHirotaField_apply]; have hMs := hM0 s x; have hNs := hN0 s x; field_simp [hMs, hNs]
    have hdiff : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ 4 (Function.uncurry F) → (∀ s y, F s y ≠ 0) →
        DifferentiableAt ℝ (fun s ↦ deriv (F s) x / F s x) t := fun hF hF0 ↦
      (((contDiff_spatial_deriv (n := 1) (hF.of_le (by norm_num))).comp
        (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by norm_num) t).div
        ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t) (hF0 t x)
    have hsub : HasDerivAt (fun s ↦ deriv (M s) x / M s x - deriv (N s) x / N s x)
        (deriv (fun s ↦ deriv (M s) x / M s x) t - deriv (fun s ↦ deriv (N s) x / N s x) t) t :=
      (hdiff hM hM0).hasDerivAt.sub (hdiff hN hN0).hasDerivAt
    rw [hEq_y, hEq_s, deriv_const_mul_field, hsub.deriv]
    exact ((hasDerivAt_logDeriv_t_x (hM.of_le (by norm_num)) hM0 t x).sub
      (hasDerivAt_logDeriv_t_x (hN.of_le (by norm_num)) hN0 t x)).const_mul (Real.sqrt (-6 / β))
  have hw_x : ContDiff ℝ 3 (defocusHirotaField β M N t) :=
    hw_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hd3 : HasDerivAt (fun y ↦ (1 / 3) * β * defocusHirotaField β M N t y ^ 3)
      (β * defocusHirotaField β M N t x ^ 2 * deriv (defocusHirotaField β M N t) x) x := by
    convert (((hw_x.differentiable (by norm_num) x).hasDerivAt).pow 3).const_mul ((1 / 3) * β)
      using 1; ring
  have hsum : HasDerivAt (fun y ↦
      Real.sqrt (-6 / β) * (hirotaDt 1 M N t y / (M t y * N t y)) +
        (1 / 3) * β * defocusHirotaField β M N t y ^ 3 +
        iteratedDeriv 2 (defocusHirotaField β M N t) y)
      (deriv (fun s ↦ defocusHirotaField β M N s x) t +
        β * defocusHirotaField β M N t x ^ 2 * deriv (defocusHirotaField β M N t) x +
        iteratedDeriv 3 (defocusHirotaField β M N t) x) x :=
    (hd_t.add hd3).add (hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hw_x x)
  rw [hzero] at hsum
  have hres := hsum.unique (hasDerivAt_const x (0 : ℝ))
  rw [gardnerResidual_def]; linarith

/-- Defocusing two-soliton hyperbolic-exponential rational core in terms of $(\delta, \Phi, \Psi)$.
-/
noncomputable def defocusTwoSolitonRatio (δ Φ Ψ : ℝ) : ℝ :=
  (Real.sinh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.sinh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
      2 * Real.sinh Φ * (1 - Real.sinh (2 * δ) ^ 2) * (Real.cosh (2 * δ))⁻¹) /
    (Real.cosh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.cosh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
      2 * Real.cosh Φ * Real.cosh (2 * δ))

/-- Definitional characterization of `defocusTwoSolitonRatio`. -/
lemma defocusTwoSolitonRatio_def (δ : ℝ) :
    defocusTwoSolitonRatio δ = fun Φ Ψ ↦
      (Real.sinh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.sinh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
          2 * Real.sinh Φ * (1 - Real.sinh (2 * δ) ^ 2) * (Real.cosh (2 * δ))⁻¹) /
        (Real.cosh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.cosh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
          2 * Real.cosh Φ * Real.cosh (2 * δ)) := by rfl

/-- Pointwise evaluation of `defocusTwoSolitonRatio`. -/
@[simp, grind =]
lemma defocusTwoSolitonRatio_apply (δ Φ Ψ : ℝ) :
    defocusTwoSolitonRatio δ Φ Ψ =
      (Real.sinh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.sinh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
          2 * Real.sinh Φ * (1 - Real.sinh (2 * δ) ^ 2) * (Real.cosh (2 * δ))⁻¹) /
        (Real.cosh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.cosh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
          2 * Real.cosh Φ * Real.cosh (2 * δ)) := by rfl

/-- Explicit defocusing mKdV two-soliton profile with $\Phi = X + 2 T$ and
$\Psi = (X + 2(1 + 2\,\mathrm{sech}^2(2\delta)) T + X_0)\tanh(2\delta)$. -/
noncomputable def mkdvDefocusTwoSoliton (β δ X₀ T X : ℝ) : ℝ :=
  Real.sqrt (-6 / β) *
    defocusTwoSolitonRatio δ (X + 2 * T)
      ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ))

/-- Definitional characterization of `mkdvDefocusTwoSoliton`. -/
lemma mkdvDefocusTwoSoliton_def (β δ X₀ : ℝ) :
    mkdvDefocusTwoSoliton β δ X₀ = fun T X ↦
      Real.sqrt (-6 / β) *
        defocusTwoSolitonRatio δ (X + 2 * T)
          ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) := by rfl

/-- Pointwise evaluation of `mkdvDefocusTwoSoliton`. -/
@[simp, grind =]
lemma mkdvDefocusTwoSoliton_apply (β δ X₀ T X : ℝ) :
    mkdvDefocusTwoSoliton β δ X₀ T X =
      Real.sqrt (-6 / β) *
        defocusTwoSolitonRatio δ (X + 2 * T)
          ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) := by rfl

/-- First Hirota auxiliary function
$M = \cosh(2\delta)\cosh\Phi\cosh\Psi - \sinh(2\delta)\sinh\Phi\sinh\Psi$ for the defocusing
mKdV two-soliton. -/
noncomputable def mkdvDefocusTwoSolitonM (δ X₀ T X : ℝ) : ℝ :=
  Real.cosh (2 * δ) * Real.cosh (X + 2 * T) *
      Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) -
    Real.sinh (2 * δ) * Real.sinh (X + 2 * T) *
      Real.sinh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ))

/-- Definitional characterization of `mkdvDefocusTwoSolitonM`. -/
lemma mkdvDefocusTwoSolitonM_def (δ X₀ : ℝ) :
    mkdvDefocusTwoSolitonM δ X₀ = fun T X ↦
      Real.cosh (2 * δ) * Real.cosh (X + 2 * T) *
          Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) -
        Real.sinh (2 * δ) * Real.sinh (X + 2 * T) *
          Real.sinh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
            Real.tanh (2 * δ)) := by rfl

/-- Pointwise evaluation of `mkdvDefocusTwoSolitonM`. -/
@[simp, grind =]
lemma mkdvDefocusTwoSolitonM_apply (δ X₀ T X : ℝ) :
    mkdvDefocusTwoSolitonM δ X₀ T X =
      Real.cosh (2 * δ) * Real.cosh (X + 2 * T) *
          Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) -
        Real.sinh (2 * δ) * Real.sinh (X + 2 * T) *
          Real.sinh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
            Real.tanh (2 * δ)) := by rfl

/-- Second Hirota auxiliary function $N = \cosh\Psi$ for the defocusing mKdV two-soliton. -/
noncomputable def mkdvDefocusTwoSolitonN (δ X₀ T X : ℝ) : ℝ :=
  Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ))

/-- Definitional characterization of `mkdvDefocusTwoSolitonN`. -/
lemma mkdvDefocusTwoSolitonN_def (δ X₀ : ℝ) :
    mkdvDefocusTwoSolitonN δ X₀ = fun T X ↦
      Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) := by
  rfl

/-- Pointwise evaluation of `mkdvDefocusTwoSolitonN`. -/
@[simp, grind =]
lemma mkdvDefocusTwoSolitonN_apply (δ X₀ T X : ℝ) :
    mkdvDefocusTwoSolitonN δ X₀ T X =
      Real.cosh ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) := by
  rfl

private lemma defocusM_core_pos (δ Φ Ψ : ℝ) :
    0 < Real.cosh (2 * δ) * Real.cosh Φ * Real.cosh Ψ -
      Real.sinh (2 * δ) * Real.sinh Φ * Real.sinh Ψ := by
  have h12 : |Real.sinh (2 * δ)| * |Real.sinh Φ| < Real.cosh (2 * δ) * Real.cosh Φ :=
    mul_lt_mul'' (abs_sinh_lt_cosh _) (abs_sinh_lt_cosh _) (abs_nonneg _) (abs_nonneg _)
  have h123 : |Real.sinh (2 * δ) * Real.sinh Φ * Real.sinh Ψ| <
      Real.cosh (2 * δ) * Real.cosh Φ * Real.cosh Ψ := by
    rw [abs_mul, abs_mul]
    exact mul_lt_mul'' h12 (abs_sinh_lt_cosh _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)
  linarith [le_abs_self (Real.sinh (2 * δ) * Real.sinh Φ * Real.sinh Ψ)]

private lemma defocus_denom_core_eq (δ Φ Ψ : ℝ) :
    Real.cosh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.cosh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
        2 * Real.cosh Φ * Real.cosh (2 * δ) =
      4 * Real.cosh Ψ * (Real.cosh (2 * δ) * Real.cosh Φ * Real.cosh Ψ -
        Real.sinh (2 * δ) * Real.sinh Φ * Real.sinh Ψ) := by
  rw [Real.cosh_add, Real.cosh_sub]
  obtain ⟨hadd, hsub⟩ := exp_neg_two_add_sub Ψ
  linear_combination (Real.cosh Φ * Real.cosh (2 * δ)) *
      (hadd - 2 * Real.cosh_sq_sub_sinh_sq Ψ) + (Real.sinh Φ * Real.sinh (2 * δ)) * hsub

/-- Strict positivity of `mkdvDefocusTwoSolitonM` for all real parameters and spacetime points. -/
theorem mkdvDefocusTwoSolitonM_pos (δ X₀ T X : ℝ) : 0 < mkdvDefocusTwoSolitonM δ X₀ T X :=
  defocusM_core_pos δ _ _

/-- Strict positivity of `mkdvDefocusTwoSolitonN` for all real parameters and spacetime points. -/
theorem mkdvDefocusTwoSolitonN_pos (δ X₀ T X : ℝ) : 0 < mkdvDefocusTwoSolitonN δ X₀ T X :=
  Real.cosh_pos _

/-- Exact factorization of the denominator of `mkdvDefocusTwoSoliton` as $4 N M$. -/
theorem mkdvDefocusTwoSoliton_denom_eq (δ X₀ T X : ℝ) :
    Real.cosh (X + 2 * T + 2 * δ) *
        Real.exp (-2 * ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
          Real.tanh (2 * δ))) +
      Real.cosh (X + 2 * T - 2 * δ) *
        Real.exp (2 * ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
          Real.tanh (2 * δ))) +
      2 * Real.cosh (X + 2 * T) * Real.cosh (2 * δ) =
      4 * mkdvDefocusTwoSolitonN δ X₀ T X * mkdvDefocusTwoSolitonM δ X₀ T X :=
  defocus_denom_core_eq δ _ _

/-- Strict positivity of the denominator of `mkdvDefocusTwoSoliton` everywhere on $\mathbb{R}^2$. -/
theorem mkdvDefocusTwoSoliton_denom_pos (δ X₀ T X : ℝ) :
    0 < Real.cosh (X + 2 * T + 2 * δ) *
          Real.exp (-2 * ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
            Real.tanh (2 * δ))) +
        Real.cosh (X + 2 * T - 2 * δ) *
          Real.exp (2 * ((X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) *
            Real.tanh (2 * δ))) +
        2 * Real.cosh (X + 2 * T) * Real.cosh (2 * δ) := by
  rw [mkdvDefocusTwoSoliton_denom_eq]
  have hM := mkdvDefocusTwoSolitonM_pos δ X₀ T X
  have hN := mkdvDefocusTwoSolitonN_pos δ X₀ T X
  positivity

private noncomputable def defocusPsi (δ X₀ T X : ℝ) : ℝ :=
  (X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)

private lemma defocusPsi_eq (δ X₀ T X : ℝ) :
    defocusPsi δ X₀ T X =
      (X + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ) := rfl

private lemma mkdvDefocusTwoSolitonN_eq_psi (δ X₀ T X : ℝ) :
    mkdvDefocusTwoSolitonN δ X₀ T X = Real.cosh (defocusPsi δ X₀ T X) := rfl

private lemma mkdvDefocusTwoSolitonM_eq_psi (δ X₀ T X : ℝ) :
    mkdvDefocusTwoSolitonM δ X₀ T X =
      Real.cosh (2 * δ) * Real.cosh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) -
        Real.sinh (2 * δ) * Real.sinh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X) := rfl

private lemma hasDerivAt_defocusPsi_x (δ X₀ T X : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (defocusPsi δ X₀ T y))
      (Real.tanh (2 * δ) * Real.sinh (defocusPsi δ X₀ T X)) X ∧
    HasDerivAt (fun y ↦ Real.sinh (defocusPsi δ X₀ T y))
      (Real.tanh (2 * δ) * Real.cosh (defocusPsi δ X₀ T X)) X := by
  have heq : ∀ y, Real.tanh (2 * δ) * y +
      (2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ) =
      defocusPsi δ X₀ T y := fun y ↦ by rw [defocusPsi_eq]; ring
  have h := hasDerivAt_hyp_affine (Real.tanh (2 * δ))
    ((2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * T + X₀) * Real.tanh (2 * δ)) X
  simp only [heq] at h
  exact h

private lemma hasDerivAt_defocusPsi_t (δ X₀ T X : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (defocusPsi δ X₀ s X))
      (2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) *
        Real.sinh (defocusPsi δ X₀ T X)) T ∧
    HasDerivAt (fun s ↦ Real.sinh (defocusPsi δ X₀ s X))
      (2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) *
        Real.cosh (defocusPsi δ X₀ T X)) T := by
  have heq : ∀ s, 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) * s +
      (X + X₀) * Real.tanh (2 * δ) = defocusPsi δ X₀ s X := fun s ↦ by rw [defocusPsi_eq]; ring
  have h := hasDerivAt_hyp_affine
    (2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ)) ((X + X₀) * Real.tanh (2 * δ)) T
  simp only [heq] at h
  exact h

private lemma mkdvDefocusTwoSolitonN_derivs (δ X₀ T X : ℝ) :
    deriv (mkdvDefocusTwoSolitonN δ X₀ T) X = Real.tanh (2 * δ) * Real.sinh (defocusPsi δ X₀ T X) ∧
    iteratedDeriv 2 (mkdvDefocusTwoSolitonN δ X₀ T) X =
      Real.tanh (2 * δ) ^ 2 * Real.cosh (defocusPsi δ X₀ T X) ∧
    iteratedDeriv 3 (mkdvDefocusTwoSolitonN δ X₀ T) X =
      Real.tanh (2 * δ) ^ 3 * Real.sinh (defocusPsi δ X₀ T X) ∧
    deriv (fun s ↦ mkdvDefocusTwoSolitonN δ X₀ s X) T =
      2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) *
        Real.sinh (defocusPsi δ X₀ T X) := by
  have hd1 : ∀ y, deriv (mkdvDefocusTwoSolitonN δ X₀ T) y =
      Real.tanh (2 * δ) * Real.sinh (defocusPsi δ X₀ T y) := fun y ↦
    (hasDerivAt_defocusPsi_x δ X₀ T y).1.deriv
  have hd2 : ∀ y, iteratedDeriv 2 (mkdvDefocusTwoSolitonN δ X₀ T) y =
      Real.tanh (2 * δ) ^ 2 * Real.cosh (defocusPsi δ X₀ T y) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1,
      ((hasDerivAt_defocusPsi_x δ X₀ T y).2.const_mul (Real.tanh (2 * δ))).deriv]; ring
  refine ⟨hd1 X, hd2 X, ?_, (hasDerivAt_defocusPsi_t δ X₀ T X).1.deriv⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hd2,
    ((hasDerivAt_defocusPsi_x δ X₀ T X).1.const_mul (Real.tanh (2 * δ) ^ 2)).deriv]; ring

private lemma mkdvDefocusTwoSolitonM_derivs (δ X₀ T X : ℝ) :
    deriv (mkdvDefocusTwoSolitonM δ X₀ T) X =
      (Real.cosh (2 * δ))⁻¹ * Real.sinh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) ∧
    iteratedDeriv 2 (mkdvDefocusTwoSolitonM δ X₀ T) X =
      (Real.cosh (2 * δ))⁻¹ *
        (Real.cosh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) +
          Real.tanh (2 * δ) * Real.sinh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X)) ∧
    iteratedDeriv 3 (mkdvDefocusTwoSolitonM δ X₀ T) X =
      (Real.cosh (2 * δ))⁻¹ *
        ((1 + Real.tanh (2 * δ) ^ 2) * Real.sinh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) +
          2 * Real.tanh (2 * δ) * Real.cosh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X)) ∧
    deriv (fun s ↦ mkdvDefocusTwoSolitonM δ X₀ s X) T =
      Real.cosh (2 * δ) * (2 * Real.sinh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) +
          2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) * Real.cosh (X + 2 * T) *
            Real.sinh (defocusPsi δ X₀ T X)) -
        Real.sinh (2 * δ) * (2 * Real.cosh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X) +
          2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * Real.tanh (2 * δ) * Real.sinh (X + 2 * T) *
            Real.cosh (defocusPsi δ X₀ T X)) := by
  have hΦx : ∀ y, HasDerivAt (fun z ↦ Real.cosh (z + 2 * T)) (Real.sinh (y + 2 * T)) y ∧
      HasDerivAt (fun z ↦ Real.sinh (z + 2 * T)) (Real.cosh (y + 2 * T)) y := fun y ↦ by
    simpa only [one_mul] using hasDerivAt_hyp_affine 1 (2 * T) y
  have hd1 : ∀ y, deriv (mkdvDefocusTwoSolitonM δ X₀ T) y =
      (Real.cosh (2 * δ))⁻¹ * Real.sinh (y + 2 * T) * Real.cosh (defocusPsi δ X₀ T y) := fun y ↦ by
    obtain ⟨hcΦ, hsΦ⟩ := hΦx y; obtain ⟨hcΨ, hsΨ⟩ := hasDerivAt_defocusPsi_x δ X₀ T y
    have hM : HasDerivAt (fun z ↦ Real.cosh (2 * δ) * Real.cosh (z + 2 * T) *
          Real.cosh (defocusPsi δ X₀ T z) - Real.sinh (2 * δ) * Real.sinh (z + 2 * T) *
          Real.sinh (defocusPsi δ X₀ T z)) _ y :=
      ((hcΦ.const_mul _).mul hcΨ).sub ((hsΦ.const_mul _).mul hsΨ)
    rw [show mkdvDefocusTwoSolitonM δ X₀ T = fun z ↦
        Real.cosh (2 * δ) * Real.cosh (z + 2 * T) * Real.cosh (defocusPsi δ X₀ T z) -
          Real.sinh (2 * δ) * Real.sinh (z + 2 * T) * Real.sinh (defocusPsi δ X₀ T z) from
      funext (mkdvDefocusTwoSolitonM_eq_psi δ X₀ T), hM.deriv, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (2 * δ) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hc]
    linear_combination Real.sinh (y + 2 * T) * Real.cosh (defocusPsi δ X₀ T y) *
      Real.cosh_sq_sub_sinh_sq (2 * δ)
  have hd2 : ∀ y, iteratedDeriv 2 (mkdvDefocusTwoSolitonM δ X₀ T) y = (Real.cosh (2 * δ))⁻¹ *
      (Real.cosh (y + 2 * T) * Real.cosh (defocusPsi δ X₀ T y) +
        Real.tanh (2 * δ) * Real.sinh (y + 2 * T) * Real.sinh (defocusPsi δ X₀ T y)) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have h : HasDerivAt (fun z ↦ (Real.cosh (2 * δ))⁻¹ * Real.sinh (z + 2 * T) *
        Real.cosh (defocusPsi δ X₀ T z)) _ y :=
      ((hΦx y).2.const_mul _).mul (hasDerivAt_defocusPsi_x δ X₀ T y).1
    rw [h.deriv]; ring
  refine ⟨hd1 X, hd2 X, ?_, ?_⟩
  · obtain ⟨hcΦ, hsΦ⟩ := hΦx X; obtain ⟨hcΨ, hsΨ⟩ := hasDerivAt_defocusPsi_x δ X₀ T X
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hd2]
    have h : HasDerivAt (fun z ↦ (Real.cosh (2 * δ))⁻¹ *
        (Real.cosh (z + 2 * T) * Real.cosh (defocusPsi δ X₀ T z) +
          Real.tanh (2 * δ) * Real.sinh (z + 2 * T) * Real.sinh (defocusPsi δ X₀ T z))) _ X :=
      ((hcΦ.mul hcΨ).add ((hsΦ.const_mul _).mul hsΨ)).const_mul _
    rw [h.deriv]; ring
  · obtain ⟨hcΦ, hsΦ⟩ : HasDerivAt (fun s ↦ Real.cosh (X + 2 * s)) (2 * Real.sinh (X + 2 * T)) T ∧
        HasDerivAt (fun s ↦ Real.sinh (X + 2 * s)) (2 * Real.cosh (X + 2 * T)) T := by
      simpa only [add_comm X] using hasDerivAt_hyp_affine 2 X T
    obtain ⟨hcΨ, hsΨ⟩ := hasDerivAt_defocusPsi_t δ X₀ T X
    have hMt : HasDerivAt (fun s ↦ Real.cosh (2 * δ) * Real.cosh (X + 2 * s) *
          Real.cosh (defocusPsi δ X₀ s X) - Real.sinh (2 * δ) * Real.sinh (X + 2 * s) *
          Real.sinh (defocusPsi δ X₀ s X)) _ T :=
      ((hcΦ.const_mul _).mul hcΨ).sub ((hsΦ.const_mul _).mul hsΨ)
    rw [show (fun s ↦ mkdvDefocusTwoSolitonM δ X₀ s X) = fun s ↦
        Real.cosh (2 * δ) * Real.cosh (X + 2 * s) * Real.cosh (defocusPsi δ X₀ s X) -
          Real.sinh (2 * δ) * Real.sinh (X + 2 * s) * Real.sinh (defocusPsi δ X₀ s X) from
      funext fun s ↦ mkdvDefocusTwoSolitonM_eq_psi δ X₀ s X, hMt.deriv]; ring

/-- Exact identity connecting `defocusHirotaField` on $(M, N)$ to `mkdvDefocusTwoSoliton`. -/
theorem defocusHirotaField_mkdvDefocusTwoSoliton (β δ X₀ T X : ℝ) :
    defocusHirotaField β (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) T X =
      mkdvDefocusTwoSoliton β δ X₀ T X := by
  rw [defocusHirotaField_apply, mkdvDefocusTwoSoliton_apply, defocusTwoSolitonRatio_apply,
    mkdvDefocusTwoSoliton_denom_eq, (mkdvDefocusTwoSolitonM_derivs δ X₀ T X).1,
    (mkdvDefocusTwoSolitonN_derivs δ X₀ T X).1]
  have hM := (mkdvDefocusTwoSolitonM_pos δ X₀ T X).ne'
  have hN := (mkdvDefocusTwoSolitonN_pos δ X₀ T X).ne'
  have hnum : ∀ Φ Ψ : ℝ,
      Real.sinh (Φ + 2 * δ) * Real.exp (-2 * Ψ) + Real.sinh (Φ - 2 * δ) * Real.exp (2 * Ψ) +
        2 * Real.sinh Φ * (1 - Real.sinh (2 * δ) ^ 2) * (Real.cosh (2 * δ))⁻¹ =
        4 * ((Real.cosh (2 * δ))⁻¹ * Real.sinh Φ * Real.cosh Ψ * Real.cosh Ψ -
          (Real.cosh (2 * δ) * Real.cosh Φ * Real.cosh Ψ -
            Real.sinh (2 * δ) * Real.sinh Φ * Real.sinh Ψ) *
            (Real.tanh (2 * δ) * Real.sinh Ψ)) := fun Φ Ψ ↦ by
    have hc : Real.cosh (2 * δ) ≠ 0 := (Real.cosh_pos _).ne'
    rw [Real.sinh_add, Real.sinh_sub, Real.tanh_eq_sinh_div_cosh]; field_simp [hc]
    obtain ⟨hadd, hsub⟩ := exp_neg_two_add_sub Ψ
    rw [neg_mul] at hadd hsub
    linear_combination (Real.sinh Φ * Real.cosh (2 * δ) ^ 2) * hadd +
      (Real.cosh Φ * Real.sinh (2 * δ) * Real.cosh (2 * δ)) * hsub +
      (2 * Real.sinh Φ * (Real.cosh Ψ ^ 2 + Real.sinh Ψ ^ 2)) * Real.cosh_sq_sub_sinh_sq (2 * δ) -
      (2 * Real.sinh Φ * (1 - Real.sinh (2 * δ) ^ 2)) * Real.cosh_sq_sub_sinh_sq Ψ
  rw [← defocusPsi_eq δ X₀ T X, hnum]
  simp only [mkdvDefocusTwoSolitonM_eq_psi, mkdvDefocusTwoSolitonN_eq_psi] at hM hN ⊢
  congr 1; field_simp [hM, hN]

/-- The defocusing two-soliton Hirota pair $(M, N)$ satisfies $D_X^2(M \cdot N) = M N$
($c_0 = 1$) identically on $\mathbb{R}^2$. -/
theorem hirota_mkdvDefocusTwoSoliton_second (δ X₀ T X : ℝ) :
    hirotaDx 2 (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) T X =
      mkdvDefocusTwoSolitonM δ X₀ T X * mkdvDefocusTwoSolitonN δ X₀ T X := by
  obtain ⟨hMx, hMxx, _, _⟩ := mkdvDefocusTwoSolitonM_derivs δ X₀ T X
  obtain ⟨hNx, hNxx, _, _⟩ := mkdvDefocusTwoSolitonN_derivs δ X₀ T X
  rw [hirotaDx_two, hMx, hMxx, hNx, hNxx, mkdvDefocusTwoSolitonM_eq_psi,
    mkdvDefocusTwoSolitonN_eq_psi, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (2 * δ) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc]
  linear_combination (Real.sinh (2 * δ) * Real.sinh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X) -
      Real.cosh (2 * δ) * Real.cosh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X)) *
    Real.cosh_sq_sub_sinh_sq (2 * δ)

/-- The defocusing two-soliton Hirota pair $(M, N)$ satisfies
$(D_T + D_X^3 - 3 D_X)(M \cdot N) = 0$ identically on $\mathbb{R}^2$. -/
theorem hirota_mkdvDefocusTwoSoliton_first (δ X₀ T X : ℝ) :
    hirotaDt 1 (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) T X +
      hirotaDx 3 (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) T X -
      3 * hirotaDx 1 (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) T X = 0 := by
  obtain ⟨hMx, hMxx, hMxxx, hMt⟩ := mkdvDefocusTwoSolitonM_derivs δ X₀ T X
  obtain ⟨hNx, hNxx, hNxxx, hNt⟩ := mkdvDefocusTwoSolitonN_derivs δ X₀ T X
  rw [hirotaDt_one, hirotaDx_three, hirotaDx_one, hMt, hNt, hMx, hNx, hMxx, hNxx, hMxxx, hNxxx,
    mkdvDefocusTwoSolitonM_eq_psi, mkdvDefocusTwoSolitonN_eq_psi, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (2 * δ) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hc]
  linear_combination
    (2 * Real.cosh (2 * δ) ^ 2 * Real.sinh (X + 2 * T) * Real.cosh (defocusPsi δ X₀ T X) ^ 2 +
      Real.cosh (2 * δ) * Real.sinh (2 * δ) * Real.cosh (X + 2 * T) *
        Real.cosh (defocusPsi δ X₀ T X) * Real.sinh (defocusPsi δ X₀ T X) -
      Real.sinh (2 * δ) ^ 2 * Real.sinh (X + 2 * T) * Real.sinh (defocusPsi δ X₀ T X) ^ 2) *
    Real.cosh_sq_sub_sinh_sq (2 * δ)

private lemma contDiff_defocusTwoSolitonRatio (δ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (defocusTwoSolitonRatio δ)) := by
  have heM : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-2 * p.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have heP : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (2 * p.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  refine ((((Real.contDiff_sinh.comp (contDiff_fst.add contDiff_const)).mul heM).add
      ((Real.contDiff_sinh.comp (contDiff_fst.sub contDiff_const)).mul heP)).add
      (((contDiff_const.mul (Real.contDiff_sinh.comp contDiff_fst)).mul contDiff_const).mul
        contDiff_const)).div
    ((((Real.contDiff_cosh.comp (contDiff_fst.add contDiff_const)).mul heM).add
      ((Real.contDiff_cosh.comp (contDiff_fst.sub contDiff_const)).mul heP)).add
      ((contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).mul contDiff_const)) fun p ↦ ?_
  rw [defocus_denom_core_eq]
  have hM := defocusM_core_pos δ p.1 p.2
  have hN := Real.cosh_pos p.2
  positivity

/-- Joint smoothness of `mkdvDefocusTwoSoliton` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_mkdvDefocusTwoSoliton (β δ X₀ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (mkdvDefocusTwoSoliton β δ X₀)) := by
  have hΨ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (p.2 + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * p.1 + X₀) * Real.tanh (2 * δ)) :=
    ((contDiff_snd.add (contDiff_const.mul contDiff_fst)).add contDiff_const).mul contDiff_const
  exact (contDiff_const.mul ((contDiff_defocusTwoSolitonRatio δ).comp
    ((contDiff_snd.add (contDiff_const.mul contDiff_fst)).prodMk hΨ)) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sqrt (-6 / β) * Function.uncurry (defocusTwoSolitonRatio δ)
      (p.2 + 2 * p.1, (p.2 + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * p.1 + X₀) *
        Real.tanh (2 * δ))))

/-- For $\beta < 0$ and arbitrary real $\delta, X_0$, `mkdvDefocusTwoSoliton β δ X₀` solves the
defocusing mKdV equation. -/
theorem isMKdVSolution_mkdvDefocusTwoSoliton {β : ℝ} (hβ : β < 0) (δ X₀ : ℝ) :
    IsMKdVSolution β (mkdvDefocusTwoSoliton β δ X₀) := by
  rw [show mkdvDefocusTwoSoliton β δ X₀ =
      defocusHirotaField β (mkdvDefocusTwoSolitonM δ X₀) (mkdvDefocusTwoSolitonN δ X₀) from
    funext fun T ↦ funext fun X ↦ (defocusHirotaField_mkdvDefocusTwoSoliton β δ X₀ T X).symm]
  have hΦ : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ p.2 + 2 * p.1) :=
    contDiff_snd.add (contDiff_const.mul contDiff_fst)
  have hΨ : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ defocusPsi δ X₀ p.1 p.2) := by
    have hEq : (fun p : ℝ × ℝ ↦ defocusPsi δ X₀ p.1 p.2) = fun p : ℝ × ℝ ↦
        (p.2 + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * p.1 + X₀) * Real.tanh (2 * δ) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact ((contDiff_snd.add (contDiff_const.mul contDiff_fst)).add contDiff_const).mul
      contDiff_const
  have hM_cd : ContDiff ℝ 4 (Function.uncurry (mkdvDefocusTwoSolitonM δ X₀)) := by
    have hEq : Function.uncurry (mkdvDefocusTwoSolitonM δ X₀) = fun p : ℝ × ℝ ↦
        Real.cosh (2 * δ) * Real.cosh (p.2 + 2 * p.1) * Real.cosh (defocusPsi δ X₀ p.1 p.2) -
          Real.sinh (2 * δ) * Real.sinh (p.2 + 2 * p.1) * Real.sinh (defocusPsi δ X₀ p.1 p.2) :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hEq]
    exact ((contDiff_const.mul (Real.contDiff_cosh.comp hΦ)).mul (Real.contDiff_cosh.comp hΨ)).sub
      ((contDiff_const.mul (Real.contDiff_sinh.comp hΦ)).mul (Real.contDiff_sinh.comp hΨ))
  have hN_cd : ContDiff ℝ 4 (Function.uncurry (mkdvDefocusTwoSolitonN δ X₀)) :=
    Real.contDiff_cosh.comp hΨ
  exact isMKdVSolution_defocusHirotaField hβ 1 hM_cd hN_cd
    (fun T X ↦ (mkdvDefocusTwoSolitonM_pos δ X₀ T X).ne')
    (fun T X ↦ (mkdvDefocusTwoSolitonN_pos δ X₀ T X).ne')
    (fun T X ↦ by simpa only [one_mul] using hirota_mkdvDefocusTwoSoliton_second δ X₀ T X)
    (fun T X ↦ by simpa only [mul_one] using hirota_mkdvDefocusTwoSoliton_first δ X₀ T X)

/-- Explicit defocusing Gardner two-soliton profile with phases
$\theta = x + (2 + \frac{\alpha^2}{4\beta}) t$ and
$\eta = (x + (2 + \frac{\alpha^2}{4\beta} + 4\,\mathrm{sech}^2(2\delta)) t + x_0)\tanh(2\delta)$. -/
noncomputable def gardnerDefocusTwoSoliton (α β δ x₀ t x : ℝ) : ℝ :=
  -(α / (2 * β)) + Real.sqrt (-6 / β) *
    defocusTwoSolitonRatio δ (x + (2 + α ^ 2 / (4 * β)) * t)
      ((x + (2 + α ^ 2 / (4 * β) + 4 * (Real.cosh (2 * δ))⁻¹ ^ 2) * t + x₀) * Real.tanh (2 * δ))

/-- Definitional characterization of `gardnerDefocusTwoSoliton`. -/
lemma gardnerDefocusTwoSoliton_def (α β δ x₀ : ℝ) :
    gardnerDefocusTwoSoliton α β δ x₀ = fun t x ↦
      -(α / (2 * β)) + Real.sqrt (-6 / β) *
        defocusTwoSolitonRatio δ (x + (2 + α ^ 2 / (4 * β)) * t)
          ((x + (2 + α ^ 2 / (4 * β) + 4 * (Real.cosh (2 * δ))⁻¹ ^ 2) * t + x₀) *
            Real.tanh (2 * δ)) := by rfl

/-- Pointwise evaluation of `gardnerDefocusTwoSoliton`. -/
@[simp, grind =]
lemma gardnerDefocusTwoSoliton_apply (α β δ x₀ t x : ℝ) :
    gardnerDefocusTwoSoliton α β δ x₀ t x =
      -(α / (2 * β)) + Real.sqrt (-6 / β) *
        defocusTwoSolitonRatio δ (x + (2 + α ^ 2 / (4 * β)) * t)
          ((x + (2 + α ^ 2 / (4 * β) + 4 * (Real.cosh (2 * δ))⁻¹ ^ 2) * t + x₀) *
            Real.tanh (2 * δ)) := by rfl

/-- Exact Galilean generation of `gardnerDefocusTwoSoliton` from `mkdvDefocusTwoSoliton`. -/
theorem gardnerDefocusTwoSoliton_eq_galileanToGardner (α β δ x₀ : ℝ) :
    gardnerDefocusTwoSoliton α β δ x₀ =
      galileanToGardner α β (mkdvDefocusTwoSoliton β δ x₀) := by
  funext t x
  simp only [gardnerDefocusTwoSoliton_apply, galileanToGardner_apply, mkdvDefocusTwoSoliton_apply]
  rw [show x + α ^ 2 / (4 * β) * t + 2 * t = x + (2 + α ^ 2 / (4 * β)) * t by ring,
    show (x + α ^ 2 / (4 * β) * t + 2 * (1 + 2 * (Real.cosh (2 * δ))⁻¹ ^ 2) * t + x₀) *
        Real.tanh (2 * δ) =
      (x + (2 + α ^ 2 / (4 * β) + 4 * (Real.cosh (2 * δ))⁻¹ ^ 2) * t + x₀) *
        Real.tanh (2 * δ) by ring]; ring

/-- For $\beta < 0$ and arbitrary real $\alpha, \delta, x_0$, `gardnerDefocusTwoSoliton α β δ x₀`
solves the defocusing Gardner equation. -/
theorem isGardnerSolution_gardnerDefocusTwoSoliton {β : ℝ} (hβ : β < 0) (α δ x₀ : ℝ) :
    IsGardnerSolution α β (gardnerDefocusTwoSoliton α β δ x₀) :=
  gardnerDefocusTwoSoliton_eq_galileanToGardner α β δ x₀ ▸
    (isMKdVSolution_mkdvDefocusTwoSoliton hβ δ x₀).toGardner hβ.ne
      ((contDiff_mkdvDefocusTwoSoliton β δ x₀).differentiable (by norm_num))

end DefocusingTwoSolitons

/-! ### 5. Concrete non-vacuity witnesses at the plotted parameter values (Section 14) -/

section ConcreteWitnesses

/-- Concrete focusing Gardner two-soliton solution at $\alpha = 6$, $\beta = 6$, $k_1 = 3 / 2$,
$k_2 = 1 / 2$, $\delta_1 = \delta_2 = 0$, verifying $a_{12} = 1 / 4$ and nontrivial wave height at
the origin. -/
theorem isGardnerSolution_gardnerFocusTwoSoliton_plotted :
    IsGardnerSolution (6 : ℝ) 6 (gardnerFocusTwoSoliton 6 6 (3 / 2) (1 / 2) 0 0) ∧
      solitonInteractionCoeff (3 / 2) (1 / 2) = 1 / 4 ∧
      gardnerFocusTwoSoliton 6 6 (3 / 2) (1 / 2) 0 0 0 0 = 87 / 146 := by
  refine ⟨isGardnerSolution_gardnerFocusTwoSoliton (by norm_num) (by norm_num) 6 0 0,
    by rw [solitonInteractionCoeff_apply]; norm_num,
    by simp [gardnerFocusTwoSoliton_apply, focusTwoSolitonRatio_apply]; norm_num⟩

private lemma gardnerDefocusTwoSoliton_nonconst {δ : ℝ} (hδ : 0 < δ) :
    gardnerDefocusTwoSoliton 6 (-6) δ 0 0 0 ≠ gardnerDefocusTwoSoliton 6 (-6) δ 0 1 (-1 / 2) := by
  set ψ := 4 * (Real.cosh (2 * δ))⁻¹ ^ 2 * Real.tanh (2 * δ)
  have hψ : 0 < ψ := mul_pos (by positivity) (Real.tanh_eq_sinh_div_cosh (2 * δ) ▸
    div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by positivity))
  have hr : defocusTwoSolitonRatio δ 0 ψ < 0 := by
    rw [defocusTwoSolitonRatio_apply, zero_add, zero_sub, Real.sinh_neg, Real.sinh_zero]
    have hs := Real.sinh_pos_iff.mpr (by linarith : 0 < 2 * δ)
    have he := Real.exp_lt_exp.mpr (by linarith : -2 * ψ < 2 * ψ)
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have h0 : defocusTwoSolitonRatio δ 0 0 = 0 := by
    simp [defocusTwoSolitonRatio_apply, Real.sinh_neg]
  simp only [gardnerDefocusTwoSoliton_apply, mul_zero, add_zero, zero_mul, h0,
    show (-1 / 2 : ℝ) + (2 + 6 ^ 2 / (4 * (-6))) * 1 = 0 by norm_num,
    show ((-1 / 2 : ℝ) + (2 + 6 ^ 2 / (4 * (-6)) + 4 * (Real.cosh (2 * δ))⁻¹ ^ 2) * 1) *
      Real.tanh (2 * δ) = ψ by dsimp [ψ]; ring,
    show Real.sqrt (-6 / (-6 : ℝ)) = 1 by norm_num]
  exact ne_of_gt (by linarith)

/-- Defocusing Gardner two-soliton witness ($\alpha = 6, \beta = -6, \delta = 65/100, x_0 = 0$). -/
theorem isGardnerSolution_gardnerDefocusTwoSoliton_plotted_pt65 :
    let u := gardnerDefocusTwoSoliton (6 : ℝ) (-6) (65 / 100) 0
    IsGardnerSolution (6 : ℝ) (-6) u ∧ u 0 0 ≠ u 1 (-1 / 2) :=
  ⟨isGardnerSolution_gardnerDefocusTwoSoliton (by norm_num) 6 (65 / 100) 0,
    gardnerDefocusTwoSoliton_nonconst (by norm_num)⟩

/-- Defocusing Gardner two-soliton witness ($\alpha = 6, \beta = -6, \delta = 3, x_0 = 0$). -/
theorem isGardnerSolution_gardnerDefocusTwoSoliton_plotted_three :
    let u := gardnerDefocusTwoSoliton (6 : ℝ) (-6) 3 0
    IsGardnerSolution (6 : ℝ) (-6) u ∧ u 0 0 ≠ u 1 (-1 / 2) :=
  ⟨isGardnerSolution_gardnerDefocusTwoSoliton (by norm_num) 6 3 0,
    gardnerDefocusTwoSoliton_nonconst (by norm_num)⟩

end ConcreteWitnesses

end Papers.arxiv_2408_07973
