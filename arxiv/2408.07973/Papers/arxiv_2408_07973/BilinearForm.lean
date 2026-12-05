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

public import PaperLib.Analysis.PDE.HirotaBilinear
public import PaperLib.Analysis.PDE.HirotaSoliton
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2408_07973.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Hirota Bilinear Form and Galilean Reduction for the Gardner Equation

This module formalizes Section 9 (and the general soliton-formula reduction in Section 14) of
Hereman and Göktaş (*Using Symmetries to Investigate the Complete Integrability, Solitary Wave
Solutions and Solitons of the Gardner Equation*, `arXiv:2408.07973v1`).

## Main declarations

- `Papers.arxiv_2408_07973.shiftedMKdVResidual` and `gardnerResidual_shift`: removal of the
  quadratic term $\alpha u u_x$ via $u = \tilde{u} - \alpha / (2\beta)$.
- `Papers.arxiv_2408_07973.galileanToGardner`, `galileanToMKdV`, `IsMKdVSolution.toGardner`,
  `IsGardnerSolution.toMKdV`, and `isGardnerSolution_galileanToGardner_iff`: exact Galilean
  equivalence between solutions of the Gardner equation ($\beta \ne 0$) and the mKdV equation.
- `Papers.arxiv_2408_07973.hirotaDx`, `hirotaDt`, and `hirotaField`, aligned with
  `Hirota.hirotaD2` and `Hirota.mkdvRatioPotential` (`hirotaDx_eq_hirotaD2`,
  `hirotaDt_eq_hirotaD2`, `hirotaField_eq_mkdvRatioPotential`), together with the `Real.arctan`
  and `Complex.log` derivative representations (`hasDerivAt_hirota_arctan`,
  `hasDerivAt_hirota_complex_log`, `hasDerivAt_hirota_complex_log_quot`) and the
  undetermined-coefficient classification (`hirota_bilinear_first_coeffs_iff`,
  `hirota_bilinear_second_coeff_iff`).
- `Papers.arxiv_2408_07973.hirota_integrated_identity`, `isGardnerSolution_hirotaField_shift`,
  `isMKdVSolution_hirotaField`, and `isGardnerSolution_galileanToGardner_hirotaField`: the
  integrated bilinear factorization and resulting solution theorems for the focusing Gardner and
  mKdV equations ($\beta > 0$).

## Source correspondence

- `arXiv:2408.07973v1`, Section 9 (`\ref{mkdvutilde}`–`\ref{gardnersolu}`) and Section 14
  (`\ref{gardnersolugeneral}`).

## Formalization notes

- In `arXiv:2408.07973v1`, Section 9 (`\ref{gardnerinfg}`, `\ref{gardnerinfgfirst}`, Step 2, and
  `\ref{gardnerbilinearfinal}`), the linear term in the first bilinear equation in original
  variables $(x, t)$ appears as $-\frac{\alpha^2}{4\beta}(f g_x - g f_x) =
  +\frac{\alpha^2}{4\beta} D_x(f \cdot g)$ instead of
  $-\frac{\alpha^2}{4\beta}(g f_x - f g_x) = -\frac{\alpha^2}{4\beta} D_x(f \cdot g)$
  (corresponding to $c_3 = -\frac{1}{4\beta}$ rather than $+\frac{1}{4\beta}$). The sharp repaired
  bilinear theorem is proved in `isGardnerSolution_hirotaField_shift`, and explicit focusing
  1-soliton counterexamples are verified in `errata_bilinear_sign_counterexample` and
  `errata_bilinear_plus_not_gardnerSolution`.
-/

public section

namespace Papers.arxiv_2408_07973

/-! ### 0. Shared private calculus helpers -/

section PrivateCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private lemma hasDerivAt_prod_left (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasDerivAt_prod_right (t x : ℝ) : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma iteratedDeriv_sub_const_succ (n : ℕ) (f : ℝ → 𝕜) (c : 𝕜) (x : ℝ) :
    iteratedDeriv (n + 1) (fun y ↦ f y - c) x = iteratedDeriv (n + 1) f x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ',
    show deriv (fun y ↦ f y - c) = deriv f from funext fun _ ↦ deriv_sub_const c]

private lemma iteratedDeriv_comp_add_right (n : ℕ) (f : ℝ → 𝕜) (a x : ℝ) :
    iteratedDeriv n (fun y ↦ f (y + a)) x = iteratedDeriv n f (x + a) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv m (fun y ↦ f (y + a)) = fun y ↦ iteratedDeriv m f (y + a) from funext ih,
      deriv_comp_add_const]

private lemma contDiff_iteratedDeriv_of_add {n k : ℕ} {f : ℝ → 𝕜}
    (hf : ContDiff ℝ (n + k : ℕ) f) : ContDiff ℝ (n : ℕ) (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) :=
      ih (n := n + 1) (by
        have hc : ((n + 1 + k : ℕ) : WithTop ℕ∞) = ((n + (k + 1) : ℕ) : WithTop ℕ∞) := by
          congr 1; omega
        rwa [hc])
    have hfun : deriv (iteratedDeriv k f) = fun x ↦ fderiv ℝ (iteratedDeriv k f) x 1 := by
      funext x
      have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      exact ((h1.of_le hle).differentiable (by norm_num) x).hasFDerivAt.hasDerivAt.deriv
    rw [hfun]
    exact (h1.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_iteratedDeriv_of_contDiff {k : ℕ} {f : ℝ → 𝕜}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have h1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) :=
    contDiff_iteratedDeriv_of_add (n := 1) (k := k) (by
      have hc : ((1 + k : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) := by congr 1; omega
      rwa [hc])
  have hd := (h1.differentiable (by norm_num) x).hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma contDiff_spatial_slice {m : WithTop ℕ∞} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ m (Function.uncurry f)) (t : ℝ) : ContDiff ℝ m (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_time_slice {m : WithTop ℕ∞} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ m (Function.uncurry f)) (x : ℝ) : ContDiff ℝ m (fun s ↦ f s x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_spatial_deriv {n : ℕ} {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry f)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry fun t x ↦ deriv (f t) x) := by
  have hfun : (Function.uncurry fun t x ↦ deriv (f t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    funext ⟨t, x⟩
    rw [Function.uncurry_apply_pair]
    have hle : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hdiff := (hf.of_le hle).differentiable (by norm_num) (t, x)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)).deriv
  rw [hfun]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma hasDerivAt_spatial_deriv_t {f : ℝ → ℝ → 𝕜}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (f s) x)
      (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) t ∧
    HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t)
      (deriv (fun y ↦ deriv (fun s ↦ f s y) t) x) x := by
  have hcd_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (t, x))
  have hfd := (hcd_fd.differentiable (by norm_num) (t, x)).hasFDerivAt
  have hfx_eq : ∀ s y, deriv (f s) y = fderiv ℝ (Function.uncurry f) (s, y) (0, 1) := fun s y ↦ by
    have hd := (hf.differentiable (by norm_num) (s, y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_prod_right s y)
    exact hd.deriv
  have hft_eq : ∀ s y, deriv (fun τ ↦ f τ y) s = fderiv ℝ (Function.uncurry f) (s, y) (1, 0) :=
    fun s y ↦ by
      have hd := (hf.differentiable (by norm_num) (s, y)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_prod_left s y)
      exact hd.deriv
  have hdt_fx : HasDerivAt (fun s ↦ deriv (f s) x)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0)) t := by
    rw [show (fun s ↦ deriv (f s) x) = fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1) from
      funext fun s ↦ hfx_eq s x]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_left t x)
  have hdx_ft : HasDerivAt (fun y ↦ deriv (fun s ↦ f s y) t)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1)) x := by
    rw [show (fun y ↦ deriv (fun s ↦ f s y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) from funext fun y ↦ hft_eq t y]
    exact ((hcd_fd.clm_apply contDiff_const).differentiable (by norm_num)
      (t, x)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_right t x)
  have hschwarz :
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) (1, 0) =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) (0, 1) := by
    have hl := ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    have hr := ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (t, x) hfd).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (1, 0) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))) ∘
        fderiv ℝ (Function.uncurry f)) (t, x) (0, 1)
    rw [hl, hr]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
      (hsym (0, 1) (1, 0)).symm
  rw [hdx_ft.deriv]
  exact ⟨hschwarz ▸ hdt_fx, hdx_ft⟩

end PrivateCalculus

/-! ### 1. Shift and Galilean reductions between Gardner and mKdV (Section 9) -/

section ShiftAndGalilean

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Pointwise residual of the shifted mKdV equation:
$\tilde{u}_t - \frac{\alpha^2}{4\beta}\tilde{u}_x + \beta\tilde{u}^2\tilde{u}_x + \tilde{u}_{3x}$.
-/
noncomputable def shiftedMKdVResidual (α β : 𝕜) (uTilde : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  deriv (fun s ↦ uTilde s x) t - (α ^ 2 / (4 * β)) * deriv (uTilde t) x +
    β * uTilde t x ^ 2 * deriv (uTilde t) x + iteratedDeriv 3 (uTilde t) x

/-- Definitional characterization of `shiftedMKdVResidual`. -/
lemma shiftedMKdVResidual_def (α β : 𝕜) (uTilde : ℝ → ℝ → 𝕜) (t x : ℝ) :
    shiftedMKdVResidual α β uTilde t x =
      deriv (fun s ↦ uTilde s x) t - (α ^ 2 / (4 * β)) * deriv (uTilde t) x +
        β * uTilde t x ^ 2 * deriv (uTilde t) x + iteratedDeriv 3 (uTilde t) x := by
  rfl

/-- Exact residual identity for the shift $u = \tilde{u} - \frac{\alpha}{2\beta}$ removing the
quadratic nonlinearity $\alpha u u_x$. -/
theorem gardnerResidual_shift {α β : 𝕜} (hβ : β ≠ 0) (uTilde : ℝ → ℝ → 𝕜) (t x : ℝ) :
    gardnerResidual α β (fun s y ↦ uTilde s y - α / (2 * β)) t x =
      shiftedMKdVResidual α β uTilde t x := by
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h0
    have h1 : algebraMap ℝ 𝕜 (2 : ℝ) = 0 := by rw [map_ofNat, h0]
    exact (by norm_num : (2 : ℝ) ≠ 0) ((map_eq_zero (algebraMap ℝ 𝕜)).mp h1)
  have h4 : (4 : 𝕜) ≠ 0 := by simpa [show (4 : 𝕜) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  rw [gardnerResidual_def, shiftedMKdVResidual_def, deriv_sub_const, deriv_sub_const,
    iteratedDeriv_sub_const_succ 2]
  field_simp [hβ, h2, h4]
  ring

/-- Equivalence between Gardner solutions of the form $u = \tilde{u} - \frac{\alpha}{2\beta}$ and
classical solutions of the shifted mKdV equation. -/
theorem isGardnerSolution_shift_iff {α β : 𝕜} (hβ : β ≠ 0) {uTilde : ℝ → ℝ → 𝕜} :
    IsGardnerSolution α β (fun s y ↦ uTilde s y - α / (2 * β)) ↔
      (∀ t x, DifferentiableAt ℝ (fun s ↦ uTilde s x) t) ∧
      (∀ t, ContDiff ℝ 3 (uTilde t)) ∧
      (∀ t x, shiftedMKdVResidual α β uTilde t x = 0) := by
  rw [isGardnerSolution_iff]
  refine ⟨fun ⟨ht, hx, hres⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨ht, hx, hres⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t x; simpa [sub_add_cancel] using (ht t x).add (differentiableAt_const (α / (2 * β)))
  · intro t; simpa [sub_add_cancel] using (hx t).add (contDiff_const (c := α / (2 * β)))
  · intro t x; rw [← gardnerResidual_shift hβ uTilde t x]; exact hres t x
  · intro t x; exact (ht t x).sub (differentiableAt_const (α / (2 * β)))
  · intro t; exact (hx t).sub contDiff_const
  · intro t x; rw [gardnerResidual_shift hβ uTilde t x]; exact hres t x

/-- Galilean transformation mapping a real mKdV field $U(T, X)$ to a Gardner field
$u(t, x) = U\left(t, x + \frac{\alpha^2}{4\beta} t\right) - \frac{\alpha}{2\beta}$. -/
noncomputable def galileanToGardner (α β : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  U t (x + α ^ 2 / (4 * β) * t) - α / (2 * β)

/-- Definitional characterization of `galileanToGardner`. -/
lemma galileanToGardner_def (α β : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    galileanToGardner α β U t x = U t (x + α ^ 2 / (4 * β) * t) - α / (2 * β) := by
  rfl

/-- Pointwise evaluation of `galileanToGardner`. -/
@[simp]
lemma galileanToGardner_apply (α β : ℝ) (U : ℝ → ℝ → ℝ) (t x : ℝ) :
    galileanToGardner α β U t x = U t (x + α ^ 2 / (4 * β) * t) - α / (2 * β) := by
  rfl

/-- Inverse Galilean transformation mapping a Gardner field $u(t, x)$ to an mKdV field
$U(T, X) = u\left(T, X - \frac{\alpha^2}{4\beta} T\right) + \frac{\alpha}{2\beta}$. -/
noncomputable def galileanToMKdV (α β : ℝ) (u : ℝ → ℝ → ℝ) (T X : ℝ) : ℝ :=
  u T (X - α ^ 2 / (4 * β) * T) + α / (2 * β)

/-- Definitional characterization of `galileanToMKdV`. -/
lemma galileanToMKdV_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (T X : ℝ) :
    galileanToMKdV α β u T X = u T (X - α ^ 2 / (4 * β) * T) + α / (2 * β) := by
  rfl

/-- Pointwise evaluation of `galileanToMKdV`. -/
@[simp]
lemma galileanToMKdV_apply (α β : ℝ) (u : ℝ → ℝ → ℝ) (T X : ℝ) :
    galileanToMKdV α β u T X = u T (X - α ^ 2 / (4 * β) * T) + α / (2 * β) := by
  rfl

/-- `galileanToMKdV` is a left inverse to `galileanToGardner`. -/
@[simp]
lemma galileanToMKdV_galileanToGardner (α β : ℝ) (U : ℝ → ℝ → ℝ) :
    galileanToMKdV α β (galileanToGardner α β U) = U := by
  funext T X; simp only [galileanToMKdV_apply, galileanToGardner_apply, sub_add_cancel]

/-- `galileanToGardner` is a left inverse to `galileanToMKdV`. -/
@[simp]
lemma galileanToGardner_galileanToMKdV (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    galileanToGardner α β (galileanToMKdV α β u) = u := by
  funext t x; simp only [galileanToGardner_apply, galileanToMKdV_apply, add_sub_cancel_right]

private lemma hasDerivAt_galilean_time (c : ℝ) {U : ℝ → ℝ → ℝ} (t x : ℝ)
    (hdiff : DifferentiableAt ℝ (Function.uncurry U) (t, x + c * t)) :
    HasDerivAt (fun s ↦ U s (x + c * s))
      (deriv (fun s ↦ U s (x + c * t)) t + c * deriv (U t) (x + c * t)) t := by
  set L := fderiv ℝ (Function.uncurry U) (t, x + c * t)
  have hU := hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ U s (x + c * t)) (L (1, 0)) t := by
    simpa [Function.comp_def] using hU.comp_hasDerivAt t (hasDerivAt_prod_left t (x + c * t))
  have h2 : HasDerivAt (U t) (L (0, 1)) (x + c * t) := by
    simpa [Function.comp_def] using hU.comp_hasDerivAt (x + c * t)
      (hasDerivAt_prod_right t (x + c * t))
  have hlin : HasDerivAt (fun s : ℝ ↦ x + c * s) (0 + c * 1) t :=
    (hasDerivAt_const t x).add ((hasDerivAt_id t).const_mul c)
  rw [zero_add, mul_one] at hlin
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x + c * s)) (1, c) t :=
    (hasDerivAt_id t).prodMk hlin
  have hcomp : HasDerivAt (fun s ↦ U s (x + c * s)) (L (1, c)) t := by
    simpa [Function.comp_def] using hU.comp_hasDerivAt t hline
  have hsplit : L (1, c) = deriv (fun s ↦ U s (x + c * t)) t + c * deriv (U t) (x + c * t) := by
    rw [show ((1 : ℝ), c) = (1, 0) + c • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul,
      ← h1.deriv, ← h2.deriv]
  rwa [hsplit] at hcomp

/-- Exact pointwise residual identity under the Galilean transformation: the Gardner residual of
`galileanToGardner α β U` at `(t, x)` equals the mKdV residual of `U` at
`(t, x + α^2 / (4 * β) * t)`. -/
theorem gardnerResidual_galileanToGardner {α β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ → ℝ} {t x : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry U) (t, x + α ^ 2 / (4 * β) * t)) :
    gardnerResidual α β (galileanToGardner α β U) t x =
      gardnerResidual 0 β U t (x + α ^ 2 / (4 * β) * t) := by
  set c := α ^ 2 / (4 * β)
  change gardnerResidual α β (fun s y ↦ U s (y + c * s) - α / (2 * β)) t x = _
  rw [gardnerResidual_shift (α := α) hβ (fun s y ↦ U s (y + c * s)) t x,
    shiftedMKdVResidual_def, gardnerResidual_def,
    (hasDerivAt_galilean_time c t x hdiff).deriv,
    deriv_comp_add_const (U t) (c * t) x,
    iteratedDeriv_comp_add_right 3 (U t) (c * t) x]
  ring

/-- Any jointly differentiable mKdV solution $U$ maps under the Galilean transformation to a
Gardner solution. -/
theorem IsMKdVSolution.toGardner {α β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ → ℝ}
    (hU : IsMKdVSolution β U) (hdiff : Differentiable ℝ (Function.uncurry U)) :
    IsGardnerSolution α β (galileanToGardner α β U) := by
  rw [isMKdVSolution_def, isGardnerSolution_iff] at hU
  refine isGardnerSolution_iff.mpr ⟨?_, ?_, ?_⟩
  · intro t x
    exact (hasDerivAt_galilean_time (α ^ 2 / (4 * β)) t x
      (hdiff (t, x + α ^ 2 / (4 * β) * t))).differentiableAt.sub (differentiableAt_const _)
  · intro t
    exact ((hU.2.1 t).comp (contDiff_id.add contDiff_const)).sub contDiff_const
  · intro t x
    rw [gardnerResidual_galileanToGardner hβ (hdiff _)]
    exact hU.2.2 t (x + α ^ 2 / (4 * β) * t)

/-- Any jointly differentiable Gardner solution $u$ ($\beta \ne 0$) maps under the inverse Galilean
transformation to an mKdV solution. -/
theorem IsGardnerSolution.toMKdV {α β : ℝ} (hβ : β ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : IsGardnerSolution α β u) (hdiff : Differentiable ℝ (Function.uncurry u)) :
    IsMKdVSolution β (galileanToMKdV α β u) := by
  rw [isGardnerSolution_iff] at hu
  rw [isMKdVSolution_def, isGardnerSolution_iff]
  set c := α ^ 2 / (4 * β)
  have hdiffU : Differentiable ℝ (Function.uncurry (galileanToMKdV α β u)) :=
    (hdiff.comp (differentiable_fst.prodMk
      (differentiable_snd.sub (differentiable_fst.const_mul c)))).add (differentiable_const _)
  refine ⟨fun T X ↦ (hdiffU.comp (differentiable_id.prodMk (differentiable_const X))) T,
    fun T ↦ ((hu.2.1 T).comp (contDiff_id.sub contDiff_const)).add contDiff_const, ?_⟩
  intro T X
  have hback := gardnerResidual_galileanToGardner (α := α) hβ
    (U := galileanToMKdV α β u) (t := T) (x := X - c * T)
    (by simpa [c, sub_add_cancel] using hdiffU (T, X))
  rw [galileanToGardner_galileanToMKdV, show X - c * T + α ^ 2 / (4 * β) * T = X by ring] at hback
  rw [← hback]
  exact hu.2.2 T (X - c * T)

/-- Full Galilean equivalence between Gardner solutions and mKdV solutions for $\beta \ne 0$. -/
theorem isGardnerSolution_galileanToGardner_iff {α β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ → ℝ}
    (hdiff : Differentiable ℝ (Function.uncurry U)) :
    IsGardnerSolution α β (galileanToGardner α β U) ↔ IsMKdVSolution β U := by
  refine ⟨fun hG ↦ ?_, fun hM ↦ hM.toGardner hβ hdiff⟩
  have hdiffG : Differentiable ℝ (Function.uncurry (galileanToGardner α β U)) :=
    (hdiff.comp (differentiable_fst.prodMk
      (differentiable_snd.add (differentiable_fst.const_mul _)))).sub (differentiable_const _)
  simpa only [galileanToMKdV_galileanToGardner] using hG.toMKdV hβ hdiffG

end ShiftAndGalilean

/-! ### 2. Hirota bilinear operators and bilinear representation (Section 9) -/

section HirotaBilinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- Spatial Hirota bilinear operator $D_x^m(f \cdot g)$:
$\sum_{j=0}^m (-1)^{m-j} \binom{m}{j} (\partial_x^j f)(\partial_x^{m-j} g)$. -/
noncomputable def hirotaDx (m : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  ∑ j ∈ Finset.range (m + 1),
    ((-1 : 𝕜) ^ (m - j) * (Nat.choose m j : 𝕜)) *
      iteratedDeriv j (f t) x * iteratedDeriv (m - j) (g t) x

/-- Definitional characterization of `hirotaDx`. -/
lemma hirotaDx_def (m : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx m f g t x =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : 𝕜) ^ (m - j) * (Nat.choose m j : 𝕜)) *
          iteratedDeriv j (f t) x * iteratedDeriv (m - j) (g t) x := by
  rfl

/-- Temporal Hirota bilinear operator $D_t^n(f \cdot g)$:
$\sum_{j=0}^n (-1)^{n-j} \binom{n}{j} (\partial_t^j f)(\partial_t^{n-j} g)$. -/
noncomputable def hirotaDt (n : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  ∑ j ∈ Finset.range (n + 1),
    ((-1 : 𝕜) ^ (n - j) * (Nat.choose n j : 𝕜)) *
      iteratedDeriv j (fun s ↦ f s x) t * iteratedDeriv (n - j) (fun s ↦ g s x) t

/-- Definitional characterization of `hirotaDt`. -/
lemma hirotaDt_def (n : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDt n f g t x =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ (n - j) * (Nat.choose n j : 𝕜)) *
          iteratedDeriv j (fun s ↦ f s x) t * iteratedDeriv (n - j) (fun s ↦ g s x) t := by
  rfl

private lemma hirotaDx_eq_hirotaD1 (m : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx m f g t x = Hirota.hirotaD1 m (f t) (g t) x := by
  rw [hirotaDx_def, Hirota.hirotaD1_apply, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hkm, Nat.choose_symm hkm]

/-- Alignment of the spatial Hirota operator `hirotaDx` with `Hirota.hirotaD2 m 0` from
`PaperLib.Analysis.PDE.HirotaBilinear` (accounting for `(t, x)` vs `(x, t)` argument order). -/
theorem hirotaDx_eq_hirotaD2 (m : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx m f g t x = Hirota.hirotaD2 m 0 (fun s r ↦ f r s) (fun s r ↦ g r s) x t := by
  rw [Hirota.hirotaD2_eq_hirotaD1_left]
  exact hirotaDx_eq_hirotaD1 m f g t x

/-- Alignment of the temporal Hirota operator `hirotaDt` with `Hirota.hirotaD2 0 n` from
`PaperLib.Analysis.PDE.HirotaBilinear`. -/
theorem hirotaDt_eq_hirotaD2 (n : ℕ) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDt n f g t x = Hirota.hirotaD2 0 n (fun s r ↦ f r s) (fun s r ↦ g r s) x t := by
  rw [Hirota.hirotaD2_eq_hirotaD1_right]
  exact hirotaDx_eq_hirotaD1 n (fun s y ↦ f y s) (fun s y ↦ g y s) x t

/-- Explicit formula $D_x(f \cdot g) = f_x g - f g_x$. -/
lemma hirotaDx_one (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx 1 f g t x = deriv (f t) x * g t x - f t x * deriv (g t) x := by
  rw [hirotaDx_eq_hirotaD2, Hirota.hirotaD2_one_zero]

/-- Explicit formula $D_t(f \cdot g) = f_t g - f g_t$. -/
lemma hirotaDt_one (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDt 1 f g t x = deriv (fun s ↦ f s x) t * g t x - f t x * deriv (fun s ↦ g s x) t := by
  rw [hirotaDt_eq_hirotaD2, Hirota.hirotaD2_zero_one]

/-- Explicit formula $D_x^2(f \cdot g) = f_{xx} g - 2 f_x g_x + f g_{xx}$. -/
lemma hirotaDx_two (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx 2 f g t x =
      iteratedDeriv 2 (f t) x * g t x - 2 * deriv (f t) x * deriv (g t) x +
        f t x * iteratedDeriv 2 (g t) x := by
  rw [hirotaDx_eq_hirotaD2, Hirota.hirotaD2_two_zero]

/-- Explicit formula
$D_x^2(f \cdot f) + D_x^2(g \cdot g) = 2(f f_{xx} + g g_{xx} - f_x^2 - g_x^2)$. -/
lemma hirotaDx_two_self_add (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx 2 f f t x + hirotaDx 2 g g t x =
      2 * (f t x * iteratedDeriv 2 (f t) x + g t x * iteratedDeriv 2 (g t) x -
        deriv (f t) x ^ 2 - deriv (g t) x ^ 2) := by
  rw [hirotaDx_two, hirotaDx_two]; ring

/-- Explicit formula $D_x^3(f \cdot g) = f_{3x} g - 3 f_{xx} g_x + 3 f_x g_{xx} - f g_{3x}$. -/
lemma hirotaDx_three (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    hirotaDx 3 f g t x =
      iteratedDeriv 3 (f t) x * g t x - 3 * iteratedDeriv 2 (f t) x * deriv (g t) x +
        3 * deriv (f t) x * iteratedDeriv 2 (g t) x - f t x * iteratedDeriv 3 (g t) x := by
  rw [hirotaDx_eq_hirotaD2, Hirota.hirotaD2_three_zero]

/-- Explicit derivative expansion of $(c_1 D_t + c_2 D_x^3 + \alpha^2 c_3 D_x)(f \cdot g)$. -/
theorem hirota_bilinear_first_explicit (c₁ c₂ c₃ α : 𝕜) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    c₁ * hirotaDt 1 f g t x + c₂ * hirotaDx 3 f g t x + α ^ 2 * c₃ * hirotaDx 1 f g t x =
      c₁ * (g t x * deriv (fun s ↦ f s x) t - f t x * deriv (fun s ↦ g s x) t) +
      c₂ * (3 * deriv (f t) x * iteratedDeriv 2 (g t) x -
        3 * deriv (g t) x * iteratedDeriv 2 (f t) x +
        g t x * iteratedDeriv 3 (f t) x - f t x * iteratedDeriv 3 (g t) x) +
      α ^ 2 * c₃ * (g t x * deriv (f t) x - f t x * deriv (g t) x) := by
  rw [hirotaDt_one, hirotaDx_three, hirotaDx_one]; ring

/-- Explicit derivative expansion of $c_4 D_x^2(f \cdot f + g \cdot g)$. -/
theorem hirota_bilinear_second_explicit (c₄ : 𝕜) (f g : ℝ → ℝ → 𝕜) (t x : ℝ) :
    c₄ * (hirotaDx 2 f f t x + hirotaDx 2 g g t x) =
      2 * c₄ * (f t x * iteratedDeriv 2 (f t) x + g t x * iteratedDeriv 2 (g t) x -
        deriv (f t) x ^ 2 - deriv (g t) x ^ 2) := by
  rw [hirotaDx_two_self_add]; ring

private lemma hasDerivAt_algebraMap (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) (1 : 𝕜) x := by
  have h : (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) = fun y : ℝ ↦ y • (1 : 𝕜) :=
    funext fun y ↦ by rw [Algebra.smul_def, mul_one]
  rw [h]
  simpa using (hasDerivAt_id x).smul_const (1 : 𝕜)

private lemma natCast_ne_zero_of_real {n : ℕ} (hn : n ≠ 0) : (n : 𝕜) ≠ 0 := by
  intro h0
  have h1 : algebraMap ℝ 𝕜 (n : ℝ) = 0 := by rw [map_natCast, h0]
  have h2 : (n : ℝ) = 0 := (map_eq_zero (algebraMap ℝ 𝕜)).mp h1
  exact hn (Nat.cast_eq_zero.mp h2)

private lemma iteratedDeriv_const_succ (n : ℕ) (c : 𝕜) (x : ℝ) :
    iteratedDeriv (n + 1) (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_succ',
    show deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : 𝕜) from funext fun _ ↦ deriv_const _ c]
  induction n generalizing x with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, funext ih, deriv_const]

private lemma deriv_algebraMap_one (x : ℝ) : deriv (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) x = 1 :=
  (hasDerivAt_algebraMap (𝕜 := 𝕜) x).deriv

private lemma iteratedDeriv_algebraMap_two (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) = fun _ ↦ (1 : 𝕜) from
      funext (deriv_algebraMap_one (𝕜 := 𝕜)), deriv_const]

private lemma iteratedDeriv_algebraMap_three (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) x = 0 := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y) = fun _ ↦ (0 : 𝕜) from
      funext (iteratedDeriv_algebraMap_two (𝕜 := 𝕜)), deriv_const]

private lemma iteratedDeriv_algebraMap_cube_zero :
    deriv (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) 0 = 0 ∧
    iteratedDeriv 2 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) 0 = 0 ∧
    iteratedDeriv 3 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) 0 = 6 := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ algebraMap ℝ 𝕜 z) 1 y :=
    hasDerivAt_algebraMap (𝕜 := 𝕜)
  have hd1 : deriv (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) = fun y ↦ 3 * algebraMap ℝ 𝕜 y ^ 2 :=
    funext fun y ↦ by convert ((h1 y).pow 3).deriv using 1; ring
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) =
      fun y ↦ 6 * algebraMap ℝ 𝕜 y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact funext fun y ↦ by convert (((h1 y).pow 2).const_mul 3).deriv using 1; ring
  have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ algebraMap ℝ 𝕜 y ^ 3) 0 = 6 := by
    rw [iteratedDeriv_succ, hd2]
    convert ((h1 0).const_mul 6).deriv using 1; ring
  refine ⟨?_, ?_, hd3⟩ <;> simp [hd1, hd2]

/-- Undetermined-coefficient classification for the first Hirota bilinear equation: for
$\alpha \ne 0$ and $\beta \ne 0$, $(c_1 D_t + c_2 D_x^3 + \alpha^2 c_3 D_x)(f \cdot g)$ matches
the bilinear derivative expression identically for all $f, g$ if and only if $c_1 = 1$,
$c_2 = 1$, and $c_3 = -\frac{1}{4\beta}$. -/
theorem hirota_bilinear_first_coeffs_iff {α β c₁ c₂ c₃ : 𝕜} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (∀ f g : ℝ → ℝ → 𝕜, ∀ t x : ℝ,
      c₁ * hirotaDt 1 f g t x + c₂ * hirotaDx 3 f g t x + α ^ 2 * c₃ * hirotaDx 1 f g t x =
        (g t x * deriv (fun s ↦ f s x) t - f t x * deriv (fun s ↦ g s x) t) +
        (3 * deriv (f t) x * iteratedDeriv 2 (g t) x -
          3 * deriv (g t) x * iteratedDeriv 2 (f t) x +
          g t x * iteratedDeriv 3 (f t) x - f t x * iteratedDeriv 3 (g t) x) -
        (α ^ 2 / (4 * β)) * (g t x * deriv (f t) x - f t x * deriv (g t) x)) ↔
      c₁ = 1 ∧ c₂ = 1 ∧ c₃ = -1 / (4 * β) := by
  have h4 : (4 : 𝕜) ≠ 0 := by
    simpa [Nat.cast_ofNat] using natCast_ne_zero_of_real (𝕜 := 𝕜) (n := 4) (by omega)
  have h6 : (6 : 𝕜) ≠ 0 := by
    simpa [Nat.cast_ofNat] using natCast_ne_zero_of_real (𝕜 := 𝕜) (n := 6) (by omega)
  constructor
  · intro h
    have hc1 : c₁ = 1 := by
      have h1 := h (fun s _ ↦ algebraMap ℝ 𝕜 s) (fun _ _ ↦ 1) 0 0
      rw [hirota_bilinear_first_explicit] at h1
      simp only [map_zero, deriv_const, deriv_algebraMap_one,
        iteratedDeriv_const_succ (𝕜 := 𝕜), mul_zero, sub_zero, add_zero, mul_one] at h1
      exact h1
    have hc3 : c₃ = -1 / (4 * β) := by
      have h3 := h (fun _ y ↦ algebraMap ℝ 𝕜 y) (fun _ _ ↦ 1) 0 0
      rw [hirota_bilinear_first_explicit] at h3
      simp only [map_zero, deriv_const, deriv_algebraMap_one,
        iteratedDeriv_algebraMap_two, iteratedDeriv_algebraMap_three,
        iteratedDeriv_const_succ (𝕜 := 𝕜), mul_zero, sub_zero, add_zero, zero_add, mul_one] at h3
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
      have h4β : 4 * β ≠ 0 := mul_ne_zero h4 hβ
      have h3' : α ^ 2 * c₃ = α ^ 2 * (-1 / (4 * β)) := by
        rw [h3]; field_simp [h4β]; ring
      exact mul_left_cancel₀ hα2 h3'
    obtain ⟨hd1, hd2, hd3⟩ := iteratedDeriv_algebraMap_cube_zero (𝕜 := 𝕜)
    have hc2 : c₂ = 1 := by
      have h2 := h (fun _ y ↦ algebraMap ℝ 𝕜 y ^ 3) (fun _ _ ↦ 1) 0 0
      rw [hirota_bilinear_first_explicit] at h2
      simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        deriv_const, hd1, hd2, hd3, iteratedDeriv_const_succ (𝕜 := 𝕜),
        mul_zero, sub_zero, add_zero, zero_add, one_mul] at h2
      exact mul_right_cancel₀ h6 (by linear_combination h2)
    exact ⟨hc1, hc2, hc3⟩
  · rintro ⟨rfl, rfl, rfl⟩ f g t x
    rw [hirota_bilinear_first_explicit]
    ring

/-- Undetermined-coefficient classification for the second Hirota bilinear equation:
$c_4 D_x^2(f \cdot f + g \cdot g) = f f_{xx} + g g_{xx} - f_x^2 - g_x^2$ identically for all
$f, g$ if and only if $c_4 = \frac{1}{2}$. -/
theorem hirota_bilinear_second_coeff_iff {c₄ : 𝕜} :
    (∀ f g : ℝ → ℝ → 𝕜, ∀ t x : ℝ,
      c₄ * (hirotaDx 2 f f t x + hirotaDx 2 g g t x) =
        f t x * iteratedDeriv 2 (f t) x + g t x * iteratedDeriv 2 (g t) x -
          deriv (f t) x ^ 2 - deriv (g t) x ^ 2) ↔
      c₄ = 1 / 2 := by
  have h2 : (2 : 𝕜) ≠ 0 := by
    simpa [Nat.cast_ofNat] using natCast_ne_zero_of_real (𝕜 := 𝕜) (n := 2) (by omega)
  constructor
  · intro h
    have h0 := h (fun _ y ↦ algebraMap ℝ 𝕜 y) (fun _ _ ↦ 0) 0 0
    rw [hirota_bilinear_second_explicit] at h0
    simp only [map_zero, deriv_const, deriv_algebraMap_one, iteratedDeriv_algebraMap_two,
      zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      one_pow] at h0
    have h0' : 2 * c₄ = 1 := by linear_combination -h0
    exact eq_div_of_mul_eq h2 (by linear_combination h0')
  · rintro rfl f g t x
    rw [hirota_bilinear_second_explicit]
    field_simp [h2]

/-- Hirota field transformation:
$\tilde{u}(t, x) = 2\sqrt{6/\beta} \frac{f_x g - f g_x}{f^2 + g^2}$. -/
noncomputable def hirotaField (β : ℝ) (f g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * Real.sqrt (6 / β) *
    ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2))

/-- Definitional characterization of `hirotaField`. -/
lemma hirotaField_def (β : ℝ) (f g : ℝ → ℝ → ℝ) (t x : ℝ) :
    hirotaField β f g t x =
      2 * Real.sqrt (6 / β) *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) := by
  rfl

/-- Pointwise evaluation of `hirotaField`. -/
@[simp]
lemma hirotaField_apply (β : ℝ) (f g : ℝ → ℝ → ℝ) (t x : ℝ) :
    hirotaField β f g t x =
      2 * Real.sqrt (6 / β) *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) := by
  rfl

/-- Alignment of `hirotaField` with `Hirota.mkdvRatioPotential` from
`PaperLib.Analysis.PDE.HirotaSoliton`. -/
theorem hirotaField_eq_mkdvRatioPotential (β : ℝ) (f g : ℝ → ℝ → ℝ) (t x : ℝ) :
    hirotaField β f g t x =
      2 * Real.sqrt (6 / β) *
        Hirota.mkdvRatioPotential (fun s r ↦ f r s) (fun s r ↦ g r s) x t := by
  rw [hirotaField_def, Hirota.mkdvRatioPotential_apply]

/-- Arctangent derivative representation of the Hirota field:
$\partial_x \left(2\sqrt{6/\beta}\arctan(f/g)\right) = \mathrm{hirotaField}\;\beta\;f\;g$
wherever $g(t, x) \ne 0$. -/
theorem hasDerivAt_hirota_arctan {β : ℝ} {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hg : g t x ≠ 0) (hdf : DifferentiableAt ℝ (f t) x) (hdg : DifferentiableAt ℝ (g t) x) :
    HasDerivAt (fun y ↦ 2 * Real.sqrt (6 / β) * Real.arctan (f t y / g t y))
      (hirotaField β f g t x) x := by
  have hdiv := hdf.hasDerivAt.div hdg.hasDerivAt hg
  have hatan : HasDerivAt (fun y ↦ Real.arctan (f t y / g t y))
      ((1 + (f t x / g t x) ^ 2)⁻¹ *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / g t x ^ 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (f t x / g t x)).comp x hdiv
  have hden : f t x ^ 2 + g t x ^ 2 ≠ 0 := by positivity
  convert hatan.const_mul (2 * Real.sqrt (6 / β)) using 1
  rw [hirotaField_def]
  field_simp [hg, hden]
  ring

/-- Complex logarithmic-derivative algebraic identity:
$i\left(\frac{f_x + i g_x}{f + i g} - \frac{f_x - i g_x}{f - i g}\right) =
2\frac{f_x g - f g_x}{f^2 + g^2}$. -/
theorem hirota_complex_log_quotient {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hfg : f t x ^ 2 + g t x ^ 2 ≠ 0) :
    Complex.I *
        ((((deriv (f t) x : ℝ) : ℂ) + Complex.I * ((deriv (g t) x : ℝ) : ℂ)) /
            ((f t x : ℂ) + Complex.I * (g t x : ℂ)) -
          (((deriv (f t) x : ℝ) : ℂ) - Complex.I * ((deriv (g t) x : ℝ) : ℂ)) /
            ((f t x : ℂ) - Complex.I * (g t x : ℂ))) =
      ((2 * ((deriv (f t) x * g t x - f t x * deriv (g t) x) /
        (f t x ^ 2 + g t x ^ 2)) : ℝ) : ℂ) := by
  have hsum : (f t x : ℂ) ^ 2 + (g t x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hfg
  have hprod : ((f t x : ℂ) + Complex.I * (g t x : ℂ)) *
      ((f t x : ℂ) - Complex.I * (g t x : ℂ)) = (f t x : ℂ) ^ 2 + (g t x : ℂ) ^ 2 := by
    ring_nf; simp [Complex.I_sq]
  have hp : (f t x : ℂ) + Complex.I * (g t x : ℂ) ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hsum)
  have hm : (f t x : ℂ) - Complex.I * (g t x : ℂ) ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hsum)
  push_cast
  field_simp [hp, hm, hsum]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Complex logarithm derivative representation of the Hirota field on the branch-cut-free locus
where $f \pm i g \in \mathrm{Complex.slitPlane}$. -/
theorem hasDerivAt_hirota_complex_log {β : ℝ} {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hdf : DifferentiableAt ℝ (f t) x) (hdg : DifferentiableAt ℝ (g t) x)
    (hp : (f t x : ℂ) + Complex.I * (g t x : ℂ) ∈ Complex.slitPlane)
    (hm : (f t x : ℂ) - Complex.I * (g t x : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.I * (Real.sqrt (6 / β) : ℂ) *
        (Complex.log ((f t y : ℂ) + Complex.I * (g t y : ℂ)) -
          Complex.log ((f t y : ℂ) - Complex.I * (g t y : ℂ))))
      (hirotaField β f g t x : ℂ) x := by
  have hdfC : HasDerivAt (fun y : ℝ ↦ (f t y : ℂ)) ((deriv (f t) x : ℝ) : ℂ) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdf.hasDerivAt
  have hdgC : HasDerivAt (fun y : ℝ ↦ (g t y : ℂ)) ((deriv (g t) x : ℝ) : ℂ) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdg.hasDerivAt
  have hzp := hdfC.add (hdgC.const_mul Complex.I)
  have hzm := hdfC.sub (hdgC.const_mul Complex.I)
  have hlogp : HasDerivAt (fun y : ℝ ↦ Complex.log ((f t y : ℂ) + Complex.I * (g t y : ℂ)))
      ((((deriv (f t) x : ℝ) : ℂ) + Complex.I * ((deriv (g t) x : ℝ) : ℂ)) /
        ((f t x : ℂ) + Complex.I * (g t x : ℂ))) x := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      ((Complex.hasDerivAt_log hp).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hzp
  have hlogm : HasDerivAt (fun y : ℝ ↦ Complex.log ((f t y : ℂ) - Complex.I * (g t y : ℂ)))
      ((((deriv (f t) x : ℝ) : ℂ) - Complex.I * ((deriv (g t) x : ℝ) : ℂ)) /
        ((f t x : ℂ) - Complex.I * (g t x : ℂ))) x := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      ((Complex.hasDerivAt_log hm).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hzm
  have hfg : f t x ^ 2 + g t x ^ 2 ≠ 0 := fun h0 ↦ by
    have hf0 : f t x = 0 := by nlinarith [sq_nonneg (f t x), sq_nonneg (g t x)]
    have hg0 : g t x = 0 := by nlinarith [sq_nonneg (f t x), sq_nonneg (g t x)]
    exact Complex.slitPlane_ne_zero hp (by simp [hf0, hg0])
  convert (hlogp.sub hlogm).const_mul (Complex.I * (Real.sqrt (6 / β) : ℂ)) using 1
  have hq := hirota_complex_log_quotient hfg
  rw [hirotaField_def]
  have h1 : ((2 * Real.sqrt (6 / β) *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) : ℝ) : ℂ) =
      (Real.sqrt (6 / β) : ℂ) *
        ((2 * ((deriv (f t) x * g t x - f t x * deriv (g t) x) /
          (f t x ^ 2 + g t x ^ 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← hq]; ring

/-- Single-quotient complex logarithm derivative representation of the Hirota field
($i\sqrt{6/\beta}(\ln((f+ig)/(f-ig)))_x$) on the slit-plane locus where
$(f + ig)/(f - ig) \in \mathrm{Complex.slitPlane}$. -/
theorem hasDerivAt_hirota_complex_log_quot {β : ℝ} {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hdf : DifferentiableAt ℝ (f t) x) (hdg : DifferentiableAt ℝ (g t) x)
    (hq : (((f t x : ℂ) + Complex.I * (g t x : ℂ)) /
      ((f t x : ℂ) - Complex.I * (g t x : ℂ))) ∈ Complex.slitPlane) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.I * (Real.sqrt (6 / β) : ℂ) *
        Complex.log (((f t y : ℂ) + Complex.I * (g t y : ℂ)) /
          ((f t y : ℂ) - Complex.I * (g t y : ℂ))))
      (hirotaField β f g t x : ℂ) x := by
  set zp : ℂ := (f t x : ℂ) + Complex.I * (g t x : ℂ)
  set zm : ℂ := (f t x : ℂ) - Complex.I * (g t x : ℂ)
  have hzp0 : zp ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hq (by simp [zp, h0])
  have hzm0 : zm ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hq (by simp [zm, h0])
  have hdfC : HasDerivAt (fun y : ℝ ↦ (f t y : ℂ)) ((deriv (f t) x : ℝ) : ℂ) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdf.hasDerivAt
  have hdgC : HasDerivAt (fun y : ℝ ↦ (g t y : ℂ)) ((deriv (g t) x : ℝ) : ℂ) x := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdg.hasDerivAt
  have hquot := (hdfC.add (hdgC.const_mul Complex.I)).div
    (hdfC.sub (hdgC.const_mul Complex.I)) hzm0
  have hlog : HasDerivAt
      (fun y : ℝ ↦ Complex.log (((f t y : ℂ) + Complex.I * (g t y : ℂ)) /
        ((f t y : ℂ) - Complex.I * (g t y : ℂ))))
      ((((((deriv (f t) x : ℝ) : ℂ) + Complex.I * ((deriv (g t) x : ℝ) : ℂ)) * zm -
          zp * (((deriv (f t) x : ℝ) : ℂ) - Complex.I * ((deriv (g t) x : ℝ) : ℂ))) /
        zm ^ 2) / (zp / zm)) x := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, zp, zm] using
      ((Complex.hasDerivAt_log hq).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hquot
  have hfg : f t x ^ 2 + g t x ^ 2 ≠ 0 := fun h0 ↦ by
    have hf0 : f t x = 0 := by nlinarith [sq_nonneg (f t x), sq_nonneg (g t x)]
    have hg0 : g t x = 0 := by nlinarith [sq_nonneg (f t x), sq_nonneg (g t x)]
    exact hzp0 (by simp [zp, hf0, hg0])
  convert hlog.const_mul (Complex.I * (Real.sqrt (6 / β) : ℂ)) using 1
  have halg :
      Complex.I *
          ((((((deriv (f t) x : ℝ) : ℂ) + Complex.I * ((deriv (g t) x : ℝ) : ℂ)) * zm -
              zp * (((deriv (f t) x : ℝ) : ℂ) - Complex.I * ((deriv (g t) x : ℝ) : ℂ))) /
            zm ^ 2) / (zp / zm)) =
        Complex.I *
          ((((deriv (f t) x : ℝ) : ℂ) + Complex.I * ((deriv (g t) x : ℝ) : ℂ)) / zp -
            (((deriv (f t) x : ℝ) : ℂ) - Complex.I * ((deriv (g t) x : ℝ) : ℂ)) / zm) := by
    field_simp [hzp0, hzm0]
  rw [hirotaField_def]
  have hq_id := hirota_complex_log_quotient hfg
  have h1 : ((2 * Real.sqrt (6 / β) *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) : ℝ) : ℂ) =
      (Real.sqrt (6 / β) : ℂ) *
        ((2 * ((deriv (f t) x * g t x - f t x * deriv (g t) x) /
          (f t x ^ 2 + g t x ^ 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← hq_id, ← halg]
  ring

private lemma contDiff_hirotaField_uncurry {β : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hg : ContDiff ℝ 4 (Function.uncurry g))
    (hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0) :
    ContDiff ℝ 3 (Function.uncurry (hirotaField β f g)) := by
  have hfx := contDiff_spatial_deriv (n := 3) hf
  have hgx := contDiff_spatial_deriv (n := 3) hg
  have hf3 := hf.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hg3 := hg.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  exact contDiff_const.mul
    (((hfx.mul hg3).sub (hf3.mul hgx)).div ((hf3.pow 2).add (hg3.pow 2)) fun p ↦ hfg p.1 p.2)

private lemma hasDerivAt_hirota_spatial_2 {f g : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 3 (f t)) (hg : ContDiff ℝ 3 (g t))
    (hfg : ∀ y, f t y ^ 2 + g t y ^ 2 ≠ 0) (x : ℝ) :
    let W := fun y ↦ deriv (f t) y * g t y - f t y * deriv (g t) y
    let S := fun y ↦ f t y ^ 2 + g t y ^ 2
    iteratedDeriv 2 (fun y ↦ W y / S y) x =
      ((iteratedDeriv 3 (f t) x * g t x + iteratedDeriv 2 (f t) x * deriv (g t) x -
          deriv (f t) x * iteratedDeriv 2 (g t) x - f t x * iteratedDeriv 3 (g t) x) * S x ^ 2 -
        2 * (iteratedDeriv 2 (f t) x * g t x - f t x * iteratedDeriv 2 (g t) x) *
          S x * (2 * (f t x * deriv (f t) x + g t x * deriv (g t) x)) -
        W x * S x * (2 * (f t x * iteratedDeriv 2 (f t) x + g t x * iteratedDeriv 2 (g t) x +
          deriv (f t) x ^ 2 + deriv (g t) x ^ 2)) +
        2 * W x * (2 * (f t x * deriv (f t) x + g t x * deriv (g t) x)) ^ 2) / S x ^ 3 := by
  intro W S
  have hf0 : ∀ y, HasDerivAt (f t) (deriv (f t) y) y :=
    fun y ↦ (hf.differentiable (by norm_num) y).hasDerivAt
  have hg0 : ∀ y, HasDerivAt (g t) (deriv (g t) y) y :=
    fun y ↦ (hg.differentiable (by norm_num) y).hasDerivAt
  have hf1 : ∀ y, HasDerivAt (deriv (f t)) (iteratedDeriv 2 (f t) y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (hf.of_le (by norm_num)) y
  have hg1 : ∀ y, HasDerivAt (deriv (g t)) (iteratedDeriv 2 (g t) y) y := fun y ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (hg.of_le (by norm_num)) y
  have hW1 : ∀ y, HasDerivAt W
      (iteratedDeriv 2 (f t) y * g t y - f t y * iteratedDeriv 2 (g t) y) y := fun y ↦ by
    convert ((hf1 y).mul (hg0 y)).sub ((hf0 y).mul (hg1 y)) using 1; ring
  have hS1 : ∀ y, HasDerivAt S (2 * (f t y * deriv (f t) y + g t y * deriv (g t) y)) y :=
    fun y ↦ by convert ((hf0 y).pow 2).add ((hg0 y).pow 2) using 1; ring
  have hdiv1 : deriv (fun z ↦ W z / S z) = fun y ↦
      ((iteratedDeriv 2 (f t) y * g t y - f t y * iteratedDeriv 2 (g t) y) * S y -
        W y * (2 * (f t y * deriv (f t) y + g t y * deriv (g t) y))) / S y ^ 2 :=
    funext fun y ↦ ((hW1 y).div (hS1 y) (hfg y)).deriv
  have hW2 : HasDerivAt (fun y ↦ iteratedDeriv 2 (f t) y * g t y - f t y * iteratedDeriv 2 (g t) y)
      (iteratedDeriv 3 (f t) x * g t x + iteratedDeriv 2 (f t) x * deriv (g t) x -
        deriv (f t) x * iteratedDeriv 2 (g t) x - f t x * iteratedDeriv 3 (g t) x) x := by
    have hf2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf x
    have hg2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hg x
    convert (hf2.mul (hg0 x)).sub ((hf0 x).mul hg2) using 1; ring
  have hS2 : HasDerivAt (fun y ↦ 2 * (f t y * deriv (f t) y + g t y * deriv (g t) y))
      (2 * (f t x * iteratedDeriv 2 (f t) x + g t x * iteratedDeriv 2 (g t) x +
        deriv (f t) x ^ 2 + deriv (g t) x ^ 2)) x := by
    convert (((hf0 x).mul (hf1 x)).add ((hg0 x).mul (hg1 x))).const_mul 2 using 1; ring
  have hden : HasDerivAt (fun y ↦ S y ^ 2)
      (2 * S x * (2 * (f t x * deriv (f t) x + g t x * deriv (g t) x))) x := by
    convert (hS1 x).pow 2 using 1; ring
  have h2 : deriv (fun y ↦
      ((iteratedDeriv 2 (f t) y * g t y - f t y * iteratedDeriv 2 (g t) y) * S y -
        W y * (2 * (f t y * deriv (f t) y + g t y * deriv (g t) y))) / S y ^ 2) x = _ :=
    (((hW2.mul (hS1 x)).sub ((hW1 x).mul hS2)).div hden (pow_ne_zero 2 (hfg x))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdiv1, h2]
  simp only [Pi.sub_apply, Pi.mul_apply]
  have hSx : S x ≠ 0 := hfg x
  field_simp [hSx]
  ring

/-- Exact integrated bilinear identity for the focusing Gardner equation: for $\beta > 0$ and
spatially $C^3$ functions $f, g$ with $f^2 + g^2 \ne 0$, the integrated shifted-mKdV expression
factors directly in terms of the two Hirota bilinear operators
$(D_t + D_x^3 - \frac{\alpha^2}{4\beta} D_x)(f \cdot g)$ and
$D_x^2(f \cdot f + g \cdot g)$. -/
theorem hirota_integrated_identity (α : ℝ) {β : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 3 (f t)) (hg : ContDiff ℝ 3 (g t))
    (hfg : ∀ y, f t y ^ 2 + g t y ^ 2 ≠ 0) (x : ℝ) :
    2 * Real.sqrt (6 / β) *
        ((deriv (fun s ↦ f s x) t * g t x - f t x * deriv (fun s ↦ g s x) t) /
          (f t x ^ 2 + g t x ^ 2)) -
      (α ^ 2 / (4 * β)) * hirotaField β f g t x +
      (1 / 3) * β * hirotaField β f g t x ^ 3 +
      iteratedDeriv 2 (hirotaField β f g t) x =
    2 * Real.sqrt (6 / β) *
      (((f t x ^ 2 + g t x ^ 2) *
          (hirotaDt 1 f g t x + hirotaDx 3 f g t x -
            (α ^ 2 / (4 * β)) * hirotaDx 1 f g t x) -
        3 * hirotaDx 1 f g t x * (hirotaDx 2 f f t x + hirotaDx 2 g g t x)) /
        (f t x ^ 2 + g t x ^ 2) ^ 2) := by
  have h2_scale : iteratedDeriv 2 (hirotaField β f g t) x =
      2 * Real.sqrt (6 / β) *
        iteratedDeriv 2 (fun y ↦ (deriv (f t) y * g t y - f t y * deriv (g t) y) /
          (f t y ^ 2 + g t y ^ 2)) x := by
    have hfun : hirotaField β f g t =
        (2 * Real.sqrt (6 / β)) • fun y ↦ (deriv (f t) y * g t y - f t y * deriv (g t) y) /
          (f t y ^ 2 + g t y ^ 2) := funext fun y ↦ by simp [smul_eq_mul]
    rw [hfun, iteratedDeriv_const_smul_field, smul_eq_mul]
  rw [h2_scale, hasDerivAt_hirota_spatial_2 hf hg hfg x,
    hirotaField_def, hirotaDt_one, hirotaDx_three, hirotaDx_one, hirotaDx_two_self_add]
  have hsq : Real.sqrt (6 / β) ^ 2 = 6 / β := Real.sq_sqrt (by positivity)
  have hS : f t x ^ 2 + g t x ^ 2 ≠ 0 := hfg x
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hpow : (2 * Real.sqrt (6 / β) *
      ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2))) ^ 3 =
      8 * (6 / β) * Real.sqrt (6 / β) *
        ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) ^ 3 := by
    have hcube : Real.sqrt (6 / β) ^ 3 = (6 / β) * Real.sqrt (6 / β) := by
      rw [pow_succ, hsq, mul_comm]
    calc _ = 8 * Real.sqrt (6 / β) ^ 3 *
            ((deriv (f t) x * g t x - f t x * deriv (g t) x) / (f t x ^ 2 + g t x ^ 2)) ^ 3 := by
          ring
      _ = _ := by rw [hcube]; ring
  rw [hpow]
  field_simp [hS, hβne]
  ring

private lemma hasDerivAt_hirota_closed_form {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0) (t x : ℝ) :
    HasDerivAt
      (fun y ↦ (deriv (fun s ↦ f s y) t * g t y - f t y * deriv (fun s ↦ g s y) t) /
        (f t y ^ 2 + g t y ^ 2))
      (deriv (fun s ↦ (deriv (f s) x * g s x - f s x * deriv (g s) x) /
        (f s x ^ 2 + g s x ^ 2)) t) x := by
  have hft := ((contDiff_time_slice hf x).differentiable (by norm_num) t).hasDerivAt
  have hgt := ((contDiff_time_slice hg x).differentiable (by norm_num) t).hasDerivAt
  have hfx := ((contDiff_spatial_slice hf t).differentiable (by norm_num) x).hasDerivAt
  have hgx := ((contDiff_spatial_slice hg t).differentiable (by norm_num) x).hasDerivAt
  obtain ⟨hfxt, hftx⟩ := hasDerivAt_spatial_deriv_t hf t x
  obtain ⟨hgxt, hgtx⟩ := hasDerivAt_spatial_deriv_t hg t x
  have hden_x : HasDerivAt (fun y ↦ f t y ^ 2 + g t y ^ 2)
      (2 * f t x * deriv (f t) x + 2 * g t x * deriv (g t) x) x := by
    convert (hfx.pow 2).add (hgx.pow 2) using 1; ring
  have hpx := ((hftx.mul hgx).sub (hfx.mul hgtx)).div hden_x (hfg t x)
  have hden_t : HasDerivAt (fun s ↦ f s x ^ 2 + g s x ^ 2)
      (2 * f t x * deriv (fun s ↦ f s x) t + 2 * g t x * deriv (fun s ↦ g s x) t) t := by
    convert (hft.pow 2).add (hgt.pow 2) using 1; ring
  have hht : deriv (fun s ↦ (deriv (f s) x * g s x - f s x * deriv (g s) x) /
      (f s x ^ 2 + g s x ^ 2)) t = _ :=
    (((hfxt.mul hgt).sub (hft.mul hgxt)).div hden_t (hfg t x)).deriv
  rw [hht]
  convert hpx using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  have hS : f t x ^ 2 + g t x ^ 2 ≠ 0 := hfg t x
  field_simp [hS]
  ring

private lemma hasDerivAt_hirota_integrated_lhs (α β : ℝ) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hg : ContDiff ℝ 4 (Function.uncurry g))
    (hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0) (t x : ℝ) :
    HasDerivAt
      (fun y ↦ 2 * Real.sqrt (6 / β) *
          ((deriv (fun s ↦ f s y) t * g t y - f t y * deriv (fun s ↦ g s y) t) /
            (f t y ^ 2 + g t y ^ 2)) -
        (α ^ 2 / (4 * β)) * hirotaField β f g t y +
        (1 / 3) * β * hirotaField β f g t y ^ 3 +
        iteratedDeriv 2 (hirotaField β f g t) y)
      (shiftedMKdVResidual α β (hirotaField β f g) t x) x := by
  have hu_cd := contDiff_hirotaField_uncurry (β := β) hf hg hfg
  have hu_x := contDiff_spatial_slice hu_cd t
  have hd1 : HasDerivAt
      (fun y ↦ 2 * Real.sqrt (6 / β) *
        ((deriv (fun s ↦ f s y) t * g t y - f t y * deriv (fun s ↦ g s y) t) /
          (f t y ^ 2 + g t y ^ 2)))
      (deriv (fun s ↦ hirotaField β f g s x) t) x := by
    have hcm := (hasDerivAt_hirota_closed_form (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) hfg t x).const_mul (2 * Real.sqrt (6 / β))
    have hdt : deriv (fun s ↦ hirotaField β f g s x) t =
        2 * Real.sqrt (6 / β) *
          deriv (fun s ↦ (deriv (f s) x * g s x - f s x * deriv (g s) x) /
            (f s x ^ 2 + g s x ^ 2)) t := deriv_const_mul_field (2 * Real.sqrt (6 / β))
    rwa [← hdt] at hcm
  have hux := (hu_x.differentiable (by norm_num) x).hasDerivAt
  have hd3 : HasDerivAt (fun y ↦ (1 / 3) * β * hirotaField β f g t y ^ 3)
      (β * hirotaField β f g t x ^ 2 * deriv (hirotaField β f g t) x) x := by
    convert (hux.pow 3).const_mul ((1 / 3) * β) using 1; ring
  have hd4 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hu_x x
  rw [shiftedMKdVResidual_def]
  exact ((hd1.sub (hux.const_mul (α ^ 2 / (4 * β)))).add hd3).add hd4

/-- Solutions $(f, g)$ of the Hirota bilinear system with $-\frac{\alpha^2}{4\beta} D_x$ yield
solutions $\tilde{u} = \mathrm{hirotaField}\;\beta\;f\;g$ of the shifted mKdV equation. -/
theorem shiftedMKdVResidual_hirotaField_eq_zero {α β : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hg : ContDiff ℝ 4 (Function.uncurry g))
    (hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0)
    (hB₁ : ∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x -
      (α ^ 2 / (4 * β)) * hirotaDx 1 f g t x = 0)
    (hB₂ : ∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0) (t x : ℝ) :
    shiftedMKdVResidual α β (hirotaField β f g) t x = 0 := by
  have hzero : (fun y ↦
      2 * Real.sqrt (6 / β) *
          ((deriv (fun s ↦ f s y) t * g t y - f t y * deriv (fun s ↦ g s y) t) /
            (f t y ^ 2 + g t y ^ 2)) -
        (α ^ 2 / (4 * β)) * hirotaField β f g t y +
        (1 / 3) * β * hirotaField β f g t y ^ 3 +
        iteratedDeriv 2 (hirotaField β f g t) y) = fun _ ↦ 0 := funext fun y ↦ by
    rw [hirota_integrated_identity α hβ ((contDiff_spatial_slice hf t).of_le (by norm_num))
      ((contDiff_spatial_slice hg t).of_le (by norm_num)) (hfg t) y, hB₁ t y, hB₂ t y]
    ring
  have hsum := hasDerivAt_hirota_integrated_lhs α β hf hg hfg t x
  rw [hzero] at hsum
  exact hsum.unique (hasDerivAt_const x (0 : ℝ))

/-- Hirota bilinear theorem for the focusing Gardner equation ($\beta > 0$): if $(f, g)$ solves
$(D_t + D_x^3 - \frac{\alpha^2}{4\beta} D_x)(f \cdot g) = 0$ and
$D_x^2(f \cdot f + g \cdot g) = 0$ with $f^2 + g^2 \ne 0$, then
$u(t, x) = \mathrm{hirotaField}\;\beta\;f\;g\;t\;x - \frac{\alpha}{2\beta}$ solves the Gardner
equation. -/
theorem isGardnerSolution_hirotaField_shift {α β : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f)) (hg : ContDiff ℝ 4 (Function.uncurry g))
    (hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0)
    (hB₁ : ∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x -
      (α ^ 2 / (4 * β)) * hirotaDx 1 f g t x = 0)
    (hB₂ : ∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0) :
    IsGardnerSolution α β (fun t x ↦ hirotaField β f g t x - α / (2 * β)) := by
  have hu_cd := contDiff_hirotaField_uncurry (β := β) hf hg hfg
  rw [isGardnerSolution_shift_iff (ne_of_gt hβ)]
  exact ⟨fun t x ↦ (contDiff_time_slice hu_cd x).differentiable (by norm_num) t,
    fun t ↦ contDiff_spatial_slice hu_cd t,
    shiftedMKdVResidual_hirotaField_eq_zero hβ hf hg hfg hB₁ hB₂⟩

/-- Hirota bilinear theorem for the focusing mKdV equation ($\beta > 0$): if $(F, G)$ solves
$(D_T + D_X^3)(F \cdot G) = 0$ and $D_X^2(F \cdot F + G \cdot G) = 0$ with $F^2 + G^2 \ne 0$,
then `hirotaField β F G` solves the mKdV equation. -/
theorem isMKdVSolution_hirotaField {β : ℝ} (hβ : 0 < β) {F G : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hG : ContDiff ℝ 4 (Function.uncurry G))
    (hFG : ∀ t x, F t x ^ 2 + G t x ^ 2 ≠ 0)
    (hB₁ : ∀ t x, hirotaDt 1 F G t x + hirotaDx 3 F G t x = 0)
    (hB₂ : ∀ t x, hirotaDx 2 F F t x + hirotaDx 2 G G t x = 0) :
    IsMKdVSolution β (hirotaField β F G) := by
  have hsol := isGardnerSolution_hirotaField_shift (α := 0) hβ hF hG hFG
    (fun t x ↦ by simpa using hB₁ t x) hB₂
  rw [isMKdVSolution_def]
  simpa only [zero_div, sub_zero] using hsol

/-- Combined Hirota bilinear and Galilean solution formula for the focusing Gardner equation:
if $(F, G)$ solves the mKdV bilinear system, then `galileanToGardner α β (hirotaField β F G)`
solves the Gardner equation. -/
theorem isGardnerSolution_galileanToGardner_hirotaField {α β : ℝ} (hβ : 0 < β) {F G : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hG : ContDiff ℝ 4 (Function.uncurry G))
    (hFG : ∀ t x, F t x ^ 2 + G t x ^ 2 ≠ 0)
    (hB₁ : ∀ t x, hirotaDt 1 F G t x + hirotaDx 3 F G t x = 0)
    (hB₂ : ∀ t x, hirotaDx 2 F F t x + hirotaDx 2 G G t x = 0) :
    IsGardnerSolution α β (galileanToGardner α β (hirotaField β F G)) :=
  (isMKdVSolution_hirotaField hβ hF hG hFG hB₁ hB₂).toGardner (ne_of_gt hβ)
    ((contDiff_hirotaField_uncurry hF hG hFG).differentiable (by norm_num))

private lemma deriv_exp_linear_x (c t x : ℝ) :
    deriv (fun y ↦ Real.exp (y - c * t)) x = Real.exp (x - c * t) := by
  have h : HasDerivAt (fun y ↦ Real.exp (y - c * t)) (Real.exp (x - c * t) * 1) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (x - c * t)).comp x ((hasDerivAt_id x).sub_const (c * t))
  rw [h.deriv, mul_one]

private lemma deriv_exp_linear_t (c t x : ℝ) :
    deriv (fun s ↦ Real.exp (x - c * s)) t = -c * Real.exp (x - c * t) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (0 - c * 1) t :=
    (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
  rw [zero_sub, mul_one] at hlin
  have h : HasDerivAt (fun s ↦ Real.exp (x - c * s)) (Real.exp (x - c * t) * (-c)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (x - c * t)).comp t hlin
  rw [h.deriv]; ring

private lemma iteratedDeriv_exp_linear_x (n : ℕ) (c t x : ℝ) :
    iteratedDeriv n (fun y ↦ Real.exp (y - c * t)) x = Real.exp (x - c * t) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun y ↦ Real.exp (y - c * t)) = fun y ↦ Real.exp (y - c * t) from
        funext ih, deriv_exp_linear_x]

/-- Compiling counterexample for the bilinear linear-term sign discrepancy: for $\alpha = 2$,
$\beta = 6 > 0$, the focusing 1-soliton pair $f(t, x) = \exp(x - (1 - \tfrac{1}{6}) t)$,
$g(t, x) = 1$ produces a non-constant ($u(0, 0) \ne u(0, 1)$) classical Gardner solution and
satisfies the bilinear system with $-\frac{\alpha^2}{4\beta} D_x$, whereas the opposite-sign
$+\frac{\alpha^2}{4\beta} D_x$ operator evaluates to $\frac{1}{3} \ne 0$ at $(0, 0)$. -/
theorem errata_bilinear_sign_counterexample :
    let f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (x - (1 - (1 : ℝ) / 6) * t)
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u : ℝ → ℝ → ℝ := fun t x ↦ hirotaField 6 f g t x - 2 / (2 * 6)
    IsGardnerSolution (2 : ℝ) 6 u ∧
    u 0 0 ≠ u 0 1 ∧
    (∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x -
      ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g t x = 0) ∧
    (∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0) ∧
    hirotaDt 1 f g 0 0 + hirotaDx 3 f g 0 0 +
      ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g 0 0 = 1 / 3 := by
  intro f g u
  have hf_cd : ContDiff ℝ 4 (Function.uncurry f) :=
    Real.contDiff_exp.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hg_cd : ContDiff ℝ 4 (Function.uncurry g) := contDiff_const
  have hfg : ∀ t x, f t x ^ 2 + g t x ^ 2 ≠ 0 := fun t x ↦ by dsimp only [g]; positivity
  have hu_ne : u 0 0 ≠ u 0 1 := by
    simp only [u, hirotaField_apply, f, g, deriv_const, deriv_exp_linear_x, mul_zero, sub_zero,
      Real.exp_zero, mul_one, one_pow]
    have hsqrt : Real.sqrt ((6 : ℝ) / 6) = 1 := by norm_num
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hden : Real.exp 1 ^ 2 + 1 ≠ 0 := by positivity
    rw [hsqrt]
    intro heq
    have h1 : 2 * Real.exp 1 / (Real.exp 1 ^ 2 + 1) = 1 := by
      linarith [show 2 * 1 * (Real.exp 1 / (Real.exp 1 ^ 2 + 1)) =
        2 * Real.exp 1 / (Real.exp 1 ^ 2 + 1) by ring]
    rw [div_eq_one_iff_eq hden] at h1
    nlinarith
  have hB₁ : ∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x -
      ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g t x = 0 := fun t x ↦ by
    rw [hirotaDt_one, hirotaDx_three, hirotaDx_one]
    simp only [f, g, deriv_const, iteratedDeriv_const_succ 1, iteratedDeriv_const_succ 2,
      deriv_exp_linear_t, deriv_exp_linear_x, iteratedDeriv_exp_linear_x]
    ring
  have hB₂ : ∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0 := fun t x ↦ by
    rw [hirotaDx_two_self_add]
    simp only [f, g, deriv_const, iteratedDeriv_const_succ 1, deriv_exp_linear_x,
      iteratedDeriv_exp_linear_x]
    ring
  refine ⟨isGardnerSolution_hirotaField_shift (by norm_num) hf_cd hg_cd hfg hB₁ hB₂,
    hu_ne, hB₁, hB₂, ?_⟩
  rw [hirotaDt_one, hirotaDx_three, hirotaDx_one]
  simp only [f, g, deriv_const, iteratedDeriv_const_succ 1, iteratedDeriv_const_succ 2,
    deriv_exp_linear_t, deriv_exp_linear_x, iteratedDeriv_exp_linear_x]
  norm_num

/-- Sufficiency counterexample for the $+\frac{\alpha^2}{4\beta} D_x$ bilinear system: for
$\alpha = 2$, $\beta = 6 > 0$, the smooth positive pair
$f(t, x) = \exp(x - (1 + \tfrac{1}{6}) t)$, $g(t, x) = 1$ satisfies both bilinear equations
globally on $\mathbb{R}^2$, yet $u(t, x) = \mathrm{hirotaField}\;6\;f\;g\;t\;x - \frac{2}{12}$
fails to solve the Gardner equation. -/
theorem errata_bilinear_plus_not_gardnerSolution :
    let f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (x - (1 + (1 : ℝ) / 6) * t)
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ t x, 0 < f t x ^ 2 + g t x ^ 2) ∧
    (∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x +
      ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g t x = 0) ∧
    (∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0) ∧
    ¬ IsGardnerSolution (2 : ℝ) 6 (fun t x ↦ hirotaField 6 f g t x - 2 / (2 * 6)) := by
  intro f g
  have hpos : ∀ t x, 0 < f t x ^ 2 + g t x ^ 2 := fun t x ↦ by dsimp only [g]; positivity
  have hB₁_plus : ∀ t x, hirotaDt 1 f g t x + hirotaDx 3 f g t x +
      ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g t x = 0 := fun t x ↦ by
    rw [hirotaDt_one, hirotaDx_three, hirotaDx_one]
    simp only [f, g, deriv_const, iteratedDeriv_const_succ 1, iteratedDeriv_const_succ 2,
      deriv_exp_linear_t, deriv_exp_linear_x, iteratedDeriv_exp_linear_x]
    ring
  have hB₂ : ∀ t x, hirotaDx 2 f f t x + hirotaDx 2 g g t x = 0 := fun t x ↦ by
    rw [hirotaDx_two_self_add]
    simp only [f, g, deriv_const, iteratedDeriv_const_succ 1, deriv_exp_linear_x,
      iteratedDeriv_exp_linear_x]
    ring
  refine ⟨hpos, hB₁_plus, hB₂, ?_⟩
  intro hsol
  rw [isGardnerSolution_shift_iff (by norm_num : (6 : ℝ) ≠ 0)] at hsol
  have hf_cd : ContDiff ℝ 4 (Function.uncurry f) :=
    Real.contDiff_exp.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hg_cd : ContDiff ℝ 4 (Function.uncurry g) := contDiff_const
  have hint : ∀ y,
      2 * Real.sqrt (6 / 6) *
          ((deriv (fun s ↦ f s y) 0 * g 0 y - f 0 y * deriv (fun s ↦ g s y) 0) /
            (f 0 y ^ 2 + g 0 y ^ 2)) -
        ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaField 6 f g 0 y +
        (1 / 3) * 6 * hirotaField 6 f g 0 y ^ 3 +
        iteratedDeriv 2 (hirotaField 6 f g 0) y =
      -((2 : ℝ) / 3) * (Real.exp y / (Real.exp y ^ 2 + 1)) := fun y ↦ by
    rw [hirota_integrated_identity 2 (by norm_num)
      ((contDiff_spatial_slice hf_cd 0).of_le (by norm_num))
      ((contDiff_spatial_slice hg_cd 0).of_le (by norm_num))
      (fun z ↦ ne_of_gt (hpos 0 z)) y, hB₂ 0 y]
    have hdiff : hirotaDt 1 f g 0 y + hirotaDx 3 f g 0 y -
        ((2 : ℝ) ^ 2 / (4 * 6)) * hirotaDx 1 f g 0 y = -((1 : ℝ) / 3) * Real.exp y := by
      have h1 := hB₁_plus 0 y
      have hdx1 : hirotaDx 1 f g 0 y = Real.exp y := by
        rw [hirotaDx_one]
        dsimp only [f, g]
        rw [deriv_exp_linear_x, deriv_const]
        simp
      linarith
    rw [hdiff]
    have hden : Real.exp y ^ 2 + 1 ≠ 0 := by positivity
    simp only [f, g, mul_zero, sub_zero, one_pow, mul_zero, sub_zero]
    field_simp [hden]
    norm_num
  have hd_lhs := hasDerivAt_hirota_integrated_lhs 2 6 hf_cd hg_cd
    (fun t x ↦ ne_of_gt (hpos t x)) 0 1
  have hd_rhs : HasDerivAt (fun y ↦ -((2 : ℝ) / 3) * (Real.exp y / (Real.exp y ^ 2 + 1)))
      (-((2 : ℝ) / 3) * ((Real.exp 1 * (1 - Real.exp 1 ^ 2)) / (Real.exp 1 ^ 2 + 1) ^ 2)) 1 := by
    have he := Real.hasDerivAt_exp 1
    have hden : HasDerivAt (fun y ↦ Real.exp y ^ 2 + 1) (2 * Real.exp 1 * Real.exp 1) 1 := by
      convert (he.pow 2).add_const (1 : ℝ) using 1; ring
    convert (he.div hden (by positivity : Real.exp 1 ^ 2 + 1 ≠ 0)).const_mul (-((2 : ℝ) / 3))
      using 1
    ring
  rw [funext hint] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  rw [hsol.2.2 0 1] at heq
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hfrac_neg : (Real.exp 1 * (1 - Real.exp 1 ^ 2)) / (Real.exp 1 ^ 2 + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos 1) (by nlinarith)) (by positivity)
  linarith

end HirotaBilinear

end Papers.arxiv_2408_07973
