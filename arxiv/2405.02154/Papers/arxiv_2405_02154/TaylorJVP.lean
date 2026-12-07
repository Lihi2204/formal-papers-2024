module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v6), https://arxiv.org/abs/2405.02154v6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2405_02154.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order JVP Taylor Expansion (`arXiv:2405.02154v6`)

This module formalizes the Jacobian-Vector Product (JVP) derivative identity and the second-order
context Taylor expansion purely in terms of nested JVPs established in Roussel Desmond Nzoyem,
David A. W. Barton, and Tom Deakin, *"Neural Context Flows for Meta-Learning of Dynamical
Systems"* (`arXiv:2405.02154v6`), together with specializations to the Neural Context Flow
surrogates (`taylor1Field`, `taylor2Field`, `taylorSurrogate`, `ThreeNetworksField.eval`),
quadratic exactness, and `C¹`-sharpness witnesses, all proved under standard Lean axioms.

## Main declarations

- `jvpDir`, `hasFDerivAt_jvpDir`, `fderiv_jvpDir`, `fderiv_jvpDir_apply`,
  `fderiv₂_eq_fderiv_jvpDir_add`, `fderiv₂_diag_eq_fderiv_jvpDir_add`: directional JVP map
  `g(y) = Dφ(y)(x - y)` on general real normed spaces and its Fréchet derivative via Schwarz
  symmetry of the second derivative.
- `sndOrder_taylor_sub_eq_intervalIntegral`, `jvp_taylor2_sub_eq_intervalIntegral`: exact integral
  remainder representations along the segment `γ(t) = x₀ + t • (x - x₀)` on Banach spaces.
- `contDiffAt_taylor2_isLittleO_at_center`, `contDiff_taylor2_isLittleO_at_center`,
  `contDiffAt_taylor2_isLittleO_at_eval`, `contDiff_taylor2_isLittleO_at_eval`: second-order JVP
  Taylor expansion with `o(‖x - x₀‖²)` remainder both as `x₀ → x` (fixed target `x`) and as
  `x → x₀` (fixed expansion center `x₀`).
- `proposition_t2_center`, `proposition_t2_eval`, `taylor1Field_isLittleO`,
  `taylor1Field_isLittleO_center`, `threeNetworksField_taylor2_isLittleO`,
  `threeNetworksField_taylor2_isLittleO_eval`: specializations to `taylor2Field`, `taylor1Field`,
  and `ThreeNetworksField.eval`.
- `jvp_taylor2_quadratic_exact`, `taylor2Field_quadratic_exact`, `taylor1Field_quadratic_sub`:
  exactness of `taylor2Field` on general continuous quadratic context maps `c₀ + L ξ + B ξ ξ`.
- `contDiff_one_mul_abs`, `not_differentiableAt_jvpDir_abs_mul`,
  `not_taylor2_isLittleO_eval_abs_mul`: `C¹` sharpness witness `φ(t) = t |t|` showing that `C¹`
  regularity without `C²` does not ensure differentiability of `jvpDir φ x` at `0` or `o(|x|²)`
  accuracy of the nested-JVP surrogate.

## Source correspondence

- `eq:2` (`main.tex`, lines 1180–1195): `jvpDir`,
  `hasFDerivAt_jvpDir`, `fderiv_jvpDir_apply`, `fderiv₂_eq_fderiv_jvpDir_add`,
  `fderiv₂_diag_eq_fderiv_jvpDir_add`.
- `eq:1`, `prop:t2`, `app:proofs`, `app:code` (`main.tex`, lines 449–463, 1162–1205, 2352–2365):
  `contDiff_taylor2_isLittleO_at_center`, `contDiff_taylor2_isLittleO_at_eval`,
  `proposition_t2_center`, `proposition_t2_eval`, `threeNetworksField_taylor2_isLittleO`.
- `eq:talor_1` (`main.tex`, lines 439–443): `taylor1Field_isLittleO`,
  `taylor1Field_isLittleO_center`.
-/

public section
namespace Papers.arxiv_2405_02154

open Asymptotics Filter Set
open scoped Topology Interval

/-! ### Directional JVP map and Schwarz-symmetric derivative identity -/

section JVPIdentity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Auxiliary directional Jacobian-Vector Product map `g(y) = Dφ(y)(x - y)` on normed spaces `E`
and `F` for a fixed target vector `x : E`. -/
noncomputable def jvpDir (φ : E → F) (x y : E) : F :=
  fderiv ℝ φ y (x - y)

theorem jvpDir_def (φ : E → F) :
    jvpDir φ = fun x y ↦ fderiv ℝ φ y (x - y) := by rfl

@[grind =] theorem jvpDir_apply (φ : E → F) (x y : E) :
    jvpDir φ x y = fderiv ℝ φ y (x - y) := by rfl

@[simp, grind =] theorem jvpDir_self (φ : E → F) (x : E) :
    jvpDir φ x x = 0 := by simp [jvpDir_apply]

/-- Agreement between the context JVP helper `jvpCtx f x` and `jvpDir (f x)`. -/
theorem jvpCtx_eq_jvpDir {d d_ξ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jvpCtx f x = jvpDir (f x) := by
  ext ξ_e ξ_bar
  rw [jvpCtx_apply, jvpDir_apply]

/-- Expressing `taylor2Field f x` in terms of `jvpDir (f x)`. -/
theorem taylor2Field_eq_jvpDir {d d_ξ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ξ_e ξ_j : EuclideanSpace ℝ (Fin d_ξ)) :
    taylor2Field f x ξ_e ξ_j =
      f x ξ_j + (3 / 2 : ℝ) • jvpDir (f x) ξ_e ξ_j +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir (f x) ξ_e) ξ_j (ξ_e - ξ_j) := by
  rw [taylor2Field_apply, jvpCtx_eq_jvpDir]

/-- Fréchet derivative of `y ↦ jvpDir φ x y` whenever `fderiv ℝ φ` is differentiable at `y`
(prior to symmetrizing the second derivative). -/
theorem hasFDerivAt_jvpDir_of_differentiableAt {φ : E → F} {y : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ φ) y) (x : E) :
    HasFDerivAt (jvpDir φ x)
      ((fderiv ℝ (fderiv ℝ φ) y).flip (x - y) - fderiv ℝ φ y) y := by
  have hsub : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have hbil := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).hasFDerivAt_of_bilinear
    hd.hasFDerivAt hsub
  refine hbil.congr_fderiv ?_
  ext h
  simp [sub_eq_add_neg, add_comm]

/-- Fréchet derivative of `jvpDir φ x` at `y` under `ContDiffAt ℝ 2 φ y`: the derivative map acts
by `h ↦ fderiv ℝ (fderiv ℝ φ) y h (x - y) - fderiv ℝ φ y h`. -/
theorem hasFDerivAt_jvpDir {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    HasFDerivAt (jvpDir φ x)
      ((fderiv ℝ (fderiv ℝ φ) y).flip (x - y) - fderiv ℝ φ y) y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hasFDerivAt_jvpDir_of_differentiableAt hd x

/-- Symmetrized Fréchet derivative of `jvpDir φ x` at `y` under `ContDiffAt ℝ 2 φ y`, using
Schwarz symmetry of `fderiv ℝ (fderiv ℝ φ) y`. -/
theorem hasFDerivAt_jvpDir_symm {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    HasFDerivAt (jvpDir φ x)
      (fderiv ℝ (fderiv ℝ φ) y (x - y) - fderiv ℝ φ y) y := by
  have hsymm : IsSymmSndFDerivAt ℝ φ y := hφ.isSymmSndFDerivAt (n := 2) (by simp)
  refine (hasFDerivAt_jvpDir hφ x).congr_fderiv ?_
  ext h
  simp only [sub_apply, ContinuousLinearMap.flip_apply, hsymm.eq h (x - y)]

/-- Differentiability of `jvpDir φ x` at `y` whenever `ContDiffAt ℝ 2 φ y`. -/
theorem differentiableAt_jvpDir {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    DifferentiableAt ℝ (jvpDir φ x) y :=
  (hasFDerivAt_jvpDir_symm hφ x).differentiableAt

/-- Operator identity `Dg(y) = D²φ(y)(x - y) - Dφ(y)` for `g = jvpDir φ x` at any `C²` point `y`. -/
theorem fderiv_jvpDir {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    fderiv ℝ (jvpDir φ x) y = fderiv ℝ (fderiv ℝ φ) y (x - y) - fderiv ℝ φ y :=
  (hasFDerivAt_jvpDir_symm hφ x).fderiv

/-- Pointwise evaluation of `fderiv ℝ (jvpDir φ x) y` on a perturbation `h : E` via Schwarz
symmetry of the second derivative. -/
theorem fderiv_jvpDir_apply {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x h : E) :
    fderiv ℝ (jvpDir φ x) y h =
      fderiv ℝ (fderiv ℝ φ) y (x - y) h - fderiv ℝ φ y h := by
  rw [fderiv_jvpDir hφ x, sub_apply]

/-- Operator-level JVP identity `D²φ(y)(x - y) = D(jvpDir φ x)(y) + Dφ(y)` at any `C²` point `y`. -/
theorem fderiv₂_eq_fderiv_jvpDir_add {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    fderiv ℝ (fderiv ℝ φ) y (x - y) = fderiv ℝ (jvpDir φ x) y + fderiv ℝ φ y := by
  rw [fderiv_jvpDir hφ x, sub_add_cancel]

/-- Diagonal second-derivative JVP identity
`D²φ(y)(x - y)(x - y) = D(jvpDir φ x)(y)(x - y) + Dφ(y)(x - y)` at any `C²` point `y`. -/
theorem fderiv₂_diag_eq_fderiv_jvpDir_add {φ : E → F} {y : E}
    (hφ : ContDiffAt ℝ 2 φ y) (x : E) :
    fderiv ℝ (fderiv ℝ φ) y (x - y) (x - y) =
      fderiv ℝ (jvpDir φ x) y (x - y) + fderiv ℝ φ y (x - y) := by
  rw [fderiv_jvpDir_apply hφ x (x - y), sub_add_cancel]

/-- Algebraic equivalence between the standard quadratic Taylor polynomial at `x₀` and the
nested-JVP quadratic surrogate `φ(x₀) + (3/2) g(x₀) + (1/2) Dg(x₀)(x - x₀)` whenever `φ` is `C²`
at `x₀`. -/
theorem sndOrder_taylor_eq_jvp_taylor2 {φ : E → F} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) (x : E) :
    φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀) =
      φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀) := by
  have h32 : (3 / 2 : ℝ) • fderiv ℝ φ x₀ (x - x₀) =
      fderiv ℝ φ x₀ (x - x₀) + (1 / 2 : ℝ) • fderiv ℝ φ x₀ (x - x₀) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, add_smul, one_smul]
  rw [fderiv₂_diag_eq_fderiv_jvpDir_add hφ x, jvpDir_apply, smul_add, h32]
  abel

end JVPIdentity

/-! ### Integral remainder and general normed-space second-order JVP Taylor theorem -/

section BanachTaylor2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Auxiliary path antiderivative whose derivative along `t ∈ [0, 1]` equals the weighted
second-derivative increment `(1 - t) • (D²φ(x₀ + t • v) v v - D²φ(x₀) v v)`. -/
private noncomputable def taylor2PathAux (φ : E → F) (x x₀ : E) (t : ℝ) : F :=
  let v := x - x₀
  φ (x₀ + t • v) + (1 - t) • fderiv ℝ φ (x₀ + t • v) v -
    (φ x₀ + fderiv ℝ φ x₀ v) - (t - t ^ 2 / 2) • fderiv ℝ (fderiv ℝ φ) x₀ v v

private theorem taylor2PathAux_zero (φ : E → F) (x x₀ : E) :
    taylor2PathAux φ x x₀ 0 = 0 := by
  simp [taylor2PathAux]

private theorem taylor2PathAux_one (φ : E → F) (x x₀ : E) :
    taylor2PathAux φ x x₀ 1 =
      φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) := by
  simp only [taylor2PathAux, one_smul, add_sub_cancel, sub_self, zero_smul, add_zero]
  have h12 : (1 : ℝ) - 1 ^ 2 / 2 = 1 / 2 := by norm_num
  rw [h12, sub_sub]

private theorem hasDerivAt_taylor2PathAux {φ : E → F} {x x₀ : E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (x₀ + t • (x - x₀))) :
    HasDerivAt (taylor2PathAux φ x x₀)
      ((1 - t) • (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) t := by
  let v := x - x₀
  have hγ : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • v) v t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hdφ : DifferentiableAt ℝ φ (x₀ + t • v) := hφ.differentiableAt (by simp)
  have hd2φ : DifferentiableAt ℝ (fderiv ℝ φ) (x₀ + t • v) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm1 : HasDerivAt (fun τ : ℝ ↦ φ (x₀ + τ • v)) (fderiv ℝ φ (x₀ + t • v) v) t :=
    hdφ.hasFDerivAt.comp_hasDerivAt t hγ
  have hfderiv_path : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ φ (x₀ + τ • v) v)
      (fderiv ℝ (fderiv ℝ φ) (x₀ + t • v) v v) t := by
    have hclm := ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp (x₀ + t • v)
      hd2φ.hasFDerivAt).comp_hasDerivAt t hγ
    exact (hclm.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp)
  have h1mt : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1 : ℝ) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hterm2 := h1mt.smul hfderiv_path
  have hpoly : HasDerivAt (fun τ : ℝ ↦ τ - τ ^ 2 / 2) (1 - t) t := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    exact ((hasDerivAt_id t).sub hsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp)
  have hterm4 : HasDerivAt
      (fun τ : ℝ ↦ (τ - τ ^ 2 / 2) • fderiv ℝ (fderiv ℝ φ) x₀ v v)
      ((1 - t) • fderiv ℝ (fderiv ℝ φ) x₀ v v) t :=
    hpoly.smul_const (fderiv ℝ (fderiv ℝ φ) x₀ v v)
  have hsum := ((hterm1.add hterm2).sub_const (φ x₀ + fderiv ℝ φ x₀ v)).sub hterm4
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp [taylor2PathAux, v]
  · simp [v, sub_eq_add_neg, smul_add]
    abel

/-- Exact Bochner integral remainder representation of the second-order Taylor expansion along
`γ(t) = x₀ + t • (x - x₀)` on a Banach codomain `F`. -/
theorem sndOrder_taylor_sub_eq_intervalIntegral [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 2 φ) (x x₀ : E) :
    φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
          fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (taylor2PathAux φ x x₀)
      ((1 - t) • (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) t :=
    fun t _ ↦ hasDerivAt_taylor2PathAux hφ.contDiffAt
  have hcont_d2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hcont_integrand : Continuous (fun t : ℝ ↦ (1 - t) •
      (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) := by
    have hγ : Continuous (fun t : ℝ ↦ x₀ + t • (x - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have heval : Continuous (fun t : ℝ ↦
        fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀)) := by
      have h1 := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (x - x₀)).continuous.comp
        (hcont_d2.comp hγ))
      exact (ContinuousLinearMap.apply ℝ F (x - x₀)).continuous.comp h1
    exact (continuous_const.sub continuous_id).smul (heval.sub continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_integrand.intervalIntegrable 0 1), taylor2PathAux_one, taylor2PathAux_zero, sub_zero]

/-- Exact Bochner integral remainder representation for the nested-JVP second-order Taylor
surrogate on a Banach codomain `F`. -/
theorem jvp_taylor2_sub_eq_intervalIntegral [CompleteSpace F]
    {φ : E → F} (hφ : ContDiff ℝ 2 φ) (x x₀ : E) :
    φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)) =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
          fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) := by
  rw [← sndOrder_taylor_eq_jvp_taylor2 hφ.contDiffAt x,
    sndOrder_taylor_sub_eq_intervalIntegral hφ x x₀]

/-- Quantitative second-order Taylor remainder bound along the segment `[x₀, x]` on any convex
set where `φ` is `C²` at every point and `D²φ(z) - D²φ(x₀)` has operator norm at most `c`. -/
private theorem norm_sndOrder_taylor_sub_le {φ : E → F} {s : Set E} {x x₀ : E} {c : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hx₀ : x₀ ∈ s)
    (hφ : ∀ z ∈ s, ContDiffAt ℝ 2 φ z)
    (hbound : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x₀‖ ≤ c) :
    ‖φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))‖ ≤
      c * ‖x - x₀‖ ^ 2 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ s := by
    intro t ⟨ht0, ht1⟩
    have hconv := hs hx₀ hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert hconv using 1
    module
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (taylor2PathAux φ x x₀)
      ((1 - t) • (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) (Icc 0 1) t :=
    fun t ht ↦ (hasDerivAt_taylor2PathAux (hφ _ (hmem t ht))).hasDerivWithinAt
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - t) • (fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))‖ ≤ c * ‖x - x₀‖ ^ 2 := by
    intro t ht
    have ht1 : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1]
    have hdiff : fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) (x - x₀) (x - x₀) -
        fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀) =
        ((fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) - fderiv ℝ (fderiv ℝ φ) x₀)
          (x - x₀)) (x - x₀) := by simp
    rw [norm_smul, Real.norm_eq_abs, hdiff]
    have hop := ((fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) -
      fderiv ℝ (fderiv ℝ φ) x₀).le_opNorm₂ (x - x₀) (x - x₀)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound _ (hmem t ht)) (norm_nonneg _)) (norm_nonneg _))
    calc |1 - t| * ‖((fderiv ℝ (fderiv ℝ φ) (x₀ + t • (x - x₀)) -
            fderiv ℝ (fderiv ℝ φ) x₀) (x - x₀)) (x - x₀)‖
        ≤ 1 * (c * ‖x - x₀‖ * ‖x - x₀‖) :=
          mul_le_mul ht1 hop (norm_nonneg _) zero_le_one
      _ = c * ‖x - x₀‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [taylor2PathAux_one, taylor2PathAux_zero, sub_zero] at hmvt
  simpa using hmvt

/-- Local second-order Taylor theorem around a moving expansion center `x₀ → x` for a fixed target
point `x` at which `φ` is `C²`. -/
theorem contDiffAt_sndOrder_taylor_isLittleO_at_center {φ : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun x₀ ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)))
      =o[𝓝 x] (fun x₀ ↦ ‖x - x₀‖ ^ 2) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcont_d2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x :=
    (((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num))).continuousAt
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_d2 (c / 2) (half_pos hc)
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  filter_upwards [Metric.ball_mem_nhds x hr_pos] with x₀ hx₀
  have hcd_ball : ∀ z ∈ Metric.ball x r, ContDiffAt ℝ 2 φ z := fun z hz ↦
    (hu_cd.mono (Metric.ball_subset_ball (min_le_left r₁ r₂) |>.trans hr₁_sub)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hbd_ball : ∀ z ∈ Metric.ball x r,
      ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x₀‖ ≤ c := by
    intro z hz
    have hz2 : dist z x < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right r₁ r₂)
    have hx₀2 : dist x₀ x < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hx₀) (min_le_right r₁ r₂)
    have h1 : ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x‖ < c / 2 := by
      simpa [dist_eq_norm] using hr₂ hz2
    have h2 : ‖fderiv ℝ (fderiv ℝ φ) x₀ - fderiv ℝ (fderiv ℝ φ) x‖ < c / 2 := by
      simpa [dist_eq_norm] using hr₂ hx₀2
    calc ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x₀‖
        = ‖(fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x) -
            (fderiv ℝ (fderiv ℝ φ) x₀ - fderiv ℝ (fderiv ℝ φ) x)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x‖ +
            ‖fderiv ℝ (fderiv ℝ φ) x₀ - fderiv ℝ (fderiv ℝ φ) x‖ := norm_sub_le _ _
      _ ≤ c := by linarith
  have hle := norm_sndOrder_taylor_sub_le (convex_ball x r) (Metric.mem_ball_self hr_pos) hx₀
    hcd_ball hbd_ball
  simpa [Real.norm_of_nonneg (sq_nonneg ‖x - x₀‖)] using hle

/-- Local second-order Taylor theorem as `x → x₀` around a fixed expansion center `x₀` at which
`φ` is `C²`. -/
theorem contDiffAt_sndOrder_taylor_isLittleO_at_eval {φ : E → F} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    (fun x ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)))
      =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ 2) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcont_d2 : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x₀ :=
    (((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num))).continuousAt
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_d2 c hc
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx
  have hcd_ball : ∀ z ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 φ z := fun z hz ↦
    (hu_cd.mono (Metric.ball_subset_ball (min_le_left r₁ r₂) |>.trans hr₁_sub)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hbd_ball : ∀ z ∈ Metric.ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x₀‖ ≤ c := by
    intro z hz
    have hz2 : dist z x₀ < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right r₁ r₂)
    exact le_of_lt (by simpa [dist_eq_norm] using hr₂ hz2)
  have hle := norm_sndOrder_taylor_sub_le (convex_ball x₀ r) hx (Metric.mem_ball_self hr_pos)
    hcd_ball hbd_ball
  simpa [Real.norm_of_nonneg (sq_nonneg ‖x - x₀‖)] using hle

/-- Local second-order JVP Taylor expansion around a moving center `x₀ → x` for a fixed target
point `x` where `φ` is `C²`:
`φ(x) = φ(x₀) + (3/2) g(x₀) + (1/2) Dg(x₀)(x - x₀) + o(‖x - x₀‖²)` with `g = jvpDir φ x`. -/
theorem contDiffAt_taylor2_isLittleO_at_center {φ : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun x₀ ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)))
      =o[𝓝 x] (fun x₀ ↦ ‖x - x₀‖ ^ 2) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨v, hv_sub, hv_open, hxv⟩ := mem_nhds_iff.mp hu_nhds
  have heq :
      (fun x₀ ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
          (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)))
        =ᶠ[𝓝 x]
      (fun x₀ ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) := by
    filter_upwards [hv_open.mem_nhds hxv] with x₀ hx₀
    have hx₀_cd : ContDiffAt ℝ 2 φ x₀ :=
      (hu_cd.mono hv_sub).contDiffAt (hv_open.mem_nhds hx₀)
    rw [sndOrder_taylor_eq_jvp_taylor2 hx₀_cd x]
  exact (contDiffAt_sndOrder_taylor_isLittleO_at_center hφ).congr' heq.symm EventuallyEq.rfl

/-- Second-order JVP Taylor expansion around `x₀ → x` for a `C²` map `φ : E → F` and fixed `x : E`:
`φ(x) = φ(x₀) + (3/2) g(x₀) + (1/2) Dg(x₀)(x - x₀) + o(‖x - x₀‖²)` where `g = jvpDir φ x`. -/
theorem contDiff_taylor2_isLittleO_at_center {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (x : E) :
    (fun x₀ ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)))
      =o[𝓝 x] (fun x₀ ↦ ‖x - x₀‖ ^ 2) :=
  contDiffAt_taylor2_isLittleO_at_center hφ.contDiffAt

/-- Local second-order JVP Taylor expansion as `x → x₀` around a fixed center `x₀` where `φ` is
`C²`. -/
theorem contDiffAt_taylor2_isLittleO_at_eval {φ : E → F} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    (fun x ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)))
      =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ 2) := by
  have heq :
      (fun x ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
          (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀))) =
      (fun x ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀))) := by
    ext x
    rw [sndOrder_taylor_eq_jvp_taylor2 hφ x]
  rw [heq]
  exact contDiffAt_sndOrder_taylor_isLittleO_at_eval hφ

/-- Second-order JVP Taylor expansion as `x → x₀` for a `C²` map `φ : E → F` and fixed center
`x₀ : E`. -/
theorem contDiff_taylor2_isLittleO_at_eval {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (x₀ : E) :
    (fun x ↦ φ x - (φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ +
        (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀)))
      =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖ ^ 2) :=
  contDiffAt_taylor2_isLittleO_at_eval hφ.contDiffAt

/-- First-order Taylor remainder `o(‖x - x₀‖)` as `x → x₀` when `φ` is differentiable at `x₀`. -/
theorem differentiableAt_taylor1_isLittleO_at_eval {φ : E → F} {x₀ : E}
    (hφ : DifferentiableAt ℝ φ x₀) :
    (fun x ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀)))
      =o[𝓝 x₀] (fun x ↦ ‖x - x₀‖) := by
  have h := hφ.hasFDerivAt.isLittleO.norm_right
  refine h.congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [sub_add_eq_sub_sub]

/-- First-order Taylor remainder `o(‖x - x₀‖)` around a moving center `x₀ → x` when `φ` is `C¹`
at `x`. -/
theorem contDiffAt_taylor1_isLittleO_at_center {φ : E → F} {x : E}
    (hφ : ContDiffAt ℝ 1 φ x) :
    (fun x₀ ↦ φ x - (φ x₀ + fderiv ℝ φ x₀ (x - x₀)))
      =o[𝓝 x] (fun x₀ ↦ ‖x - x₀‖) := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiableAt one_ne_zero
  have hcont : ContinuousAt (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h1 : (fun x₀ ↦ φ x₀ - φ x - fderiv ℝ φ x (x₀ - x)) =o[𝓝 x] (fun x₀ ↦ ‖x - x₀‖) := by
    refine hd.hasFDerivAt.isLittleO.norm_right.congr' EventuallyEq.rfl ?_
    exact Filter.Eventually.of_forall fun x₀ ↦ norm_sub_rev x₀ x
  have h2 : (fun x₀ ↦ (fderiv ℝ φ x - fderiv ℝ φ x₀) (x - x₀)) =o[𝓝 x]
      (fun x₀ ↦ ‖x - x₀‖) := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont c hc
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with x₀ hx₀
    have hle : ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ ≤ c := by
      rw [norm_sub_rev]
      exact le_of_lt (by simpa [dist_eq_norm] using hr hx₀)
    calc ‖(fderiv ℝ φ x - fderiv ℝ φ x₀) (x - x₀)‖
        ≤ ‖fderiv ℝ φ x - fderiv ℝ φ x₀‖ * ‖x - x₀‖ :=
          (fderiv ℝ φ x - fderiv ℝ φ x₀).le_opNorm (x - x₀)
      _ ≤ c * ‖‖x - x₀‖‖ := by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  refine (h2.sub h1).congr' ?_ EventuallyEq.rfl
  refine Filter.Eventually.of_forall fun x₀ ↦ ?_
  have hneg : fderiv ℝ φ x (x₀ - x) = -fderiv ℝ φ x (x - x₀) := by
    rw [← map_neg, neg_sub]
  simp only [sub_apply, hneg]
  abel

end BanachTaylor2

/-! ### Specializations to Neural Context Flow Taylor surrogates and 3-networks fields -/

section ContextFlowSpecializations
variable {d d_ξ d_s d_c : ℕ}

/-- Pointwise derivative of `jvpCtx f x ξ` at `ξ_tilde` for a `C²` context map `f x`. -/
theorem fderiv_jvpCtx_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f x))
    (ξ ξ_tilde h : EuclideanSpace ℝ (Fin d_ξ)) :
    fderiv ℝ (jvpCtx f x ξ) ξ_tilde h =
      fderiv ℝ (fderiv ℝ (f x)) ξ_tilde (ξ - ξ_tilde) h - fderiv ℝ (f x) ξ_tilde h := by
  rw [jvpCtx_eq_jvpDir, fderiv_jvpDir_apply hf.contDiffAt ξ h]

/-- Identification of `taylor2Field f x ξ ξ_tilde` with the standard second-order Hessian Taylor
polynomial around `ξ_tilde` whenever `f x` is `C²`. -/
theorem taylor2Field_eq_sndOrder_taylor
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f x))
    (ξ ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    taylor2Field f x ξ ξ_tilde =
      f x ξ_tilde + fderiv ℝ (f x) ξ_tilde (ξ - ξ_tilde) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (f x)) ξ_tilde (ξ - ξ_tilde) (ξ - ξ_tilde) := by
  rw [taylor2Field_eq_jvpDir, ← sndOrder_taylor_eq_jvp_taylor2 hf.contDiffAt ξ]

/-- Exact integral remainder for `f x ξ - taylor2Field f x ξ ξ_tilde` along `[ξ_tilde, ξ]`. -/
theorem taylor2Field_sub_eq_intervalIntegral
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f x))
    (ξ ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    f x ξ - taylor2Field f x ξ ξ_tilde =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        (fderiv ℝ (fderiv ℝ (f x)) (ξ_tilde + t • (ξ - ξ_tilde)) (ξ - ξ_tilde) (ξ - ξ_tilde) -
          fderiv ℝ (fderiv ℝ (f x)) ξ_tilde (ξ - ξ_tilde) (ξ - ξ_tilde)) := by
  rw [taylor2Field_eq_jvpDir, jvp_taylor2_sub_eq_intervalIntegral hf ξ ξ_tilde]

/-- Second-order JVP Taylor expansion of `f(x, ·)` around a pool context `ξ_tilde → ξ` for fixed
state `x` and target context `ξ`:
`f(x, ξ) - taylor2Field f x ξ ξ_tilde = o(‖ξ - ξ_tilde‖²)`. -/
theorem proposition_t2_center
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f x))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) :
    (fun ξ_tilde ↦ f x ξ - taylor2Field f x ξ ξ_tilde)
      =o[𝓝 ξ] (fun ξ_tilde ↦ ‖ξ - ξ_tilde‖ ^ 2) := by
  simpa [taylor2Field_eq_jvpDir] using contDiff_taylor2_isLittleO_at_center hf ξ

/-- Second-order JVP Taylor expansion of `f(x, ·)` as the evaluation context `ξ → ξ_tilde` around
a fixed pool context `ξ_tilde`:
`f(x, ξ) - taylor2Field f x ξ ξ_tilde = o(‖ξ - ξ_tilde‖²)`. -/
theorem proposition_t2_eval
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 2 (f x))
    (ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    (fun ξ ↦ f x ξ - taylor2Field f x ξ ξ_tilde)
      =o[𝓝 ξ_tilde] (fun ξ ↦ ‖ξ - ξ_tilde‖ ^ 2) := by
  simpa [taylor2Field_eq_jvpDir] using contDiff_taylor2_isLittleO_at_eval hf ξ_tilde

/-- First-order JVP Taylor expansion `f(x, ξ_e) - taylor1Field f x ξ_e ξ_j = o(‖ξ_e - ξ_j‖)` as
`ξ_e → ξ_j` whenever `f x` is differentiable at `ξ_j`. -/
theorem taylor1Field_isLittleO
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {ξ_j : EuclideanSpace ℝ (Fin d_ξ)}
    (hf : DifferentiableAt ℝ (f x) ξ_j) :
    (fun ξ_e ↦ f x ξ_e - taylor1Field f x ξ_e ξ_j)
      =o[𝓝 ξ_j] (fun ξ_e ↦ ‖ξ_e - ξ_j‖) := by
  simpa [taylor1Field_apply] using differentiableAt_taylor1_isLittleO_at_eval hf

/-- First-order JVP Taylor expansion `f(x, ξ_e) - taylor1Field f x ξ_e ξ_j = o(‖ξ_e - ξ_j‖)` around
a moving pool context `ξ_j → ξ_e` whenever `f x` is `C¹`. -/
theorem taylor1Field_isLittleO_center
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 (f x))
    (ξ_e : EuclideanSpace ℝ (Fin d_ξ)) :
    (fun ξ_j ↦ f x ξ_e - taylor1Field f x ξ_e ξ_j)
      =o[𝓝 ξ_e] (fun ξ_j ↦ ‖ξ_e - ξ_j‖) := by
  simpa [taylor1Field_apply] using contDiffAt_taylor1_isLittleO_at_center hf.contDiffAt

/-- Second-order JVP Taylor remainder `o(‖ξ - ξ_tilde‖²)` as `ξ_tilde → ξ` for a
`ThreeNetworksField` whose `ctxNet`, `mainNet (stateNet x, ·)`, and `physicsPrior x` are `C²`. -/
theorem threeNetworksField_taylor2_isLittleO
    (net : ThreeNetworksField d d_ξ d_s d_c) (x : EuclideanSpace ℝ (Fin d))
    (hctx : ContDiff ℝ 2 net.ctxNet)
    (hmain : ContDiff ℝ 2 (fun z ↦ net.mainNet (net.stateNet x, z)))
    (hphys : ContDiff ℝ 2 (net.physicsPrior x))
    (ξ : EuclideanSpace ℝ (Fin d_ξ)) :
    (fun ξ_tilde ↦ net.eval x ξ - taylor2Field net.eval x ξ ξ_tilde)
      =o[𝓝 ξ] (fun ξ_tilde ↦ ‖ξ - ξ_tilde‖ ^ 2) :=
  proposition_t2_center net.eval x (net.contDiff_eval_snd x hctx hmain hphys) ξ

/-- Second-order JVP Taylor remainder `o(‖ξ - ξ_tilde‖²)` as `ξ → ξ_tilde` for a
`ThreeNetworksField` whose `ctxNet`, `mainNet (stateNet x, ·)`, and `physicsPrior x` are `C²`. -/
theorem threeNetworksField_taylor2_isLittleO_eval
    (net : ThreeNetworksField d d_ξ d_s d_c) (x : EuclideanSpace ℝ (Fin d))
    (hctx : ContDiff ℝ 2 net.ctxNet)
    (hmain : ContDiff ℝ 2 (fun z ↦ net.mainNet (net.stateNet x, z)))
    (hphys : ContDiff ℝ 2 (net.physicsPrior x))
    (ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    (fun ξ ↦ net.eval x ξ - taylor2Field net.eval x ξ ξ_tilde)
      =o[𝓝 ξ_tilde] (fun ξ ↦ ‖ξ - ξ_tilde‖ ^ 2) :=
  proposition_t2_eval net.eval x (net.contDiff_eval_snd x hctx hmain hphys) ξ_tilde

end ContextFlowSpecializations

/-! ### Quadratic exactness and `C¹`-sharpness witnesses -/

section QuadraticAndSharpness

/-- Exactness of the nested-JVP second-order Taylor surrogate for any continuous quadratic map
`φ(z) = c₀ + L z + B z z` on normed spaces `E` and `F`. -/
theorem jvp_taylor2_quadratic_exact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c₀ : F) (L : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (x x₀ : E) :
    let φ : E → F := fun z ↦ c₀ + L z + B z z
    φ x₀ + (3 / 2 : ℝ) • jvpDir φ x x₀ + (1 / 2 : ℝ) • fderiv ℝ (jvpDir φ x) x₀ (x - x₀) =
      φ x := by
  intro φ
  have hφ_cd : ContDiff ℝ 2 φ := by
    refine (contDiff_const.add L.contDiff).add ?_
    exact B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hfderiv1 : ∀ y : E, fderiv ℝ φ y = L + (B + B.flip) y := by
    intro y
    have hbil := B.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
    have hsum := ((L.hasFDerivAt (x := y)).const_add c₀).add hbil
    refine ((hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [φ])).congr_fderiv ?_).fderiv
    ext h
    simp
  have hfderiv2 : fderiv ℝ (fderiv ℝ φ) x₀ = B + B.flip := by
    have h1 : fderiv ℝ φ = fun y ↦ L + (B + B.flip) y := funext hfderiv1
    rw [h1]
    exact (((B + B.flip).hasFDerivAt (x := x₀)).const_add L).fderiv
  rw [← sndOrder_taylor_eq_jvp_taylor2 hφ_cd.contDiffAt x, hfderiv1 x₀, hfderiv2]
  have hdecomp : x = x₀ + (x - x₀) := (add_sub_cancel x₀ x).symm
  simp only [φ, add_apply, ContinuousLinearMap.flip_apply, smul_add, ← add_smul]
  have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h12, one_smul]
  conv_rhs => rw [hdecomp]
  simp only [map_add, add_apply]
  abel

/-- Exactness of `taylor2Field` on any vector field whose context dependence at state `x` is a
continuous quadratic map `f x ξ = c₀ + L ξ + B ξ ξ`. -/
theorem taylor2Field_quadratic_exact {d d_ξ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d_ξ) →L[ℝ]
      EuclideanSpace ℝ (Fin d))
    (hf : ∀ ξ, f x ξ = c₀ + L ξ + B ξ ξ)
    (ξ ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    taylor2Field f x ξ ξ_tilde = f x ξ := by
  have hfeq : f x = fun z ↦ c₀ + L z + B z z := funext hf
  rw [taylor2Field_eq_jvpDir, hfeq]
  exact jvp_taylor2_quadratic_exact c₀ L B ξ ξ_tilde

/-- For a quadratic context map `f x ξ = c₀ + L ξ + B ξ ξ`, the first-order surrogate
`taylor1Field` leaves the exact quadratic residual `B (ξ - ξ_tilde) (ξ - ξ_tilde)`. -/
theorem taylor1Field_quadratic_sub {d d_ξ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_ξ) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (c₀ : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d_ξ) →L[ℝ] EuclideanSpace ℝ (Fin d_ξ) →L[ℝ]
      EuclideanSpace ℝ (Fin d))
    (hf : ∀ ξ, f x ξ = c₀ + L ξ + B ξ ξ)
    (ξ ξ_tilde : EuclideanSpace ℝ (Fin d_ξ)) :
    f x ξ - taylor1Field f x ξ ξ_tilde = B (ξ - ξ_tilde) (ξ - ξ_tilde) := by
  have hfeq : f x = fun z ↦ c₀ + L z + B z z := funext hf
  have hfderiv1 : fderiv ℝ (f x) ξ_tilde = L + (B + B.flip) ξ_tilde := by
    rw [hfeq]
    have hbil := B.hasFDerivAt_of_bilinear (hasFDerivAt_id ξ_tilde) (hasFDerivAt_id ξ_tilde)
    have hsum := ((L.hasFDerivAt (x := ξ_tilde)).const_add c₀).add hbil
    refine ((hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)).congr_fderiv ?_).fderiv
    ext h
    simp
  rw [taylor1Field_apply, hfderiv1, hf ξ, hf ξ_tilde]
  have hdecomp : ξ = ξ_tilde + (ξ - ξ_tilde) := (add_sub_cancel ξ_tilde ξ).symm
  conv_lhs => enter [1]; rw [hdecomp]
  simp only [map_add, add_apply, ContinuousLinearMap.flip_apply]
  abel

/-- Pointwise derivative `2 |t|` of the signed-square function `s ↦ s * |s|` on `ℝ`. -/
theorem hasDerivAt_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] (fun s : ℝ ↦ -(s ^ 2)) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (2 * |t|) t := by
      have hpow := (hasDerivAt_pow 2 t).neg
      rw [abs_of_neg ht]
      convert hpow using 1
      ring
    exact hd.congr_of_eventuallyEq hneg
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun h : ℝ ↦ h⁻¹ • ((0 + h) * |0 + h| - 0 * |0|)) =ᶠ[𝓝[≠] 0] abs := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp [smul_eq_mul, inv_mul_cancel_left₀ hh]
    exact Filter.Tendsto.congr' hsl.symm
      ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds)
  · have hpos : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * |t|) t := by
      have hpow := hasDerivAt_pow 2 t
      rw [abs_of_pos ht]
      convert hpow using 1
      ring
    exact hd.congr_of_eventuallyEq hpos

/-- The signed-square function `t ↦ t * |t|` is `C¹` on `ℝ`. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mul_abs t).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ t * |t|) = fun t : ℝ ↦ 2 * |t| :=
    funext fun t ↦ (hasDerivAt_mul_abs t).deriv
  rw [hderiv]
  exact continuous_const.mul continuous_abs

/-- Explicit formula `jvpDir (fun t ↦ t * |t|) x y = 2 * |y| * (x - y)` on `ℝ`. -/
theorem jvpDir_mul_abs_apply (x y : ℝ) :
    jvpDir (fun t : ℝ ↦ t * |t|) x y = 2 * |y| * (x - y) := by
  rw [jvpDir_apply, (hasDerivAt_mul_abs y).hasFDerivAt.fderiv]
  simp [mul_comm]

/-- `C¹`-sharpness witness: although `φ(t) = t * |t|` satisfies `ContDiff ℝ 1 φ`, the auxiliary
JVP map `jvpDir φ x` fails to be differentiable at `0` for every nonzero target `x ≠ 0`. -/
theorem not_differentiableAt_jvpDir_abs_mul {x : ℝ} (hx : x ≠ 0) :
    ¬ DifferentiableAt ℝ (jvpDir (fun t : ℝ ↦ t * |t|) x) 0 := by
  intro hd
  have hlin : (fun y : ℝ ↦ (2 * x) * |y|) =
      fun y : ℝ ↦ jvpDir (fun t : ℝ ↦ t * |t|) x y + 2 * (y * |y|) := by
    ext y
    rw [jvpDir_mul_abs_apply]
    ring
  have hd_mul : DifferentiableAt ℝ (fun y : ℝ ↦ (2 * x) * |y|) 0 := by
    rw [hlin]
    exact hd.add (((hasDerivAt_mul_abs 0).differentiableAt).const_mul 2)
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have hd_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have h := hd_mul.const_mul (2 * x)⁻¹
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ h2x, one_mul]
  exact not_differentiableAt_abs_zero hd_abs

/-- Failure of `o(|x|²)` second-order JVP Taylor accuracy around `x₀ = 0` for the `C¹` function
`φ(t) = t * |t|`, confirming that `C¹` regularity cannot replace `C²`. -/
theorem not_taylor2_isLittleO_eval_abs_mul :
    ¬ ((fun x : ℝ ↦ x * |x| - ((0 : ℝ) * |0| +
          (3 / 2 : ℝ) • jvpDir (fun t : ℝ ↦ t * |t|) x 0 +
          (1 / 2 : ℝ) • fderiv ℝ (jvpDir (fun t : ℝ ↦ t * |t|) x) 0 (x - 0)))
        =o[𝓝 0] (fun x : ℝ ↦ ‖x - 0‖ ^ 2)) := by
  intro ho
  rw [isLittleO_iff] at ho
  have hhalf := ho (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hhalf
  let x := r / 2
  have hx_pos : 0 < x := half_pos hr_pos
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_dist : dist x 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    dsimp [x]
    linarith
  have hndiff := not_differentiableAt_jvpDir_abs_mul hx_ne
  have hfderiv0 : fderiv ℝ (jvpDir (fun t : ℝ ↦ t * |t|) x) 0 = 0 :=
    fderiv_zero_of_not_differentiableAt hndiff
  have hjvp0 : jvpDir (fun t : ℝ ↦ t * |t|) x 0 = 0 := by
    rw [jvpDir_mul_abs_apply, abs_zero, mul_zero, zero_mul]
  have hbound := hr hx_dist
  simp only [zero_mul, hjvp0, hfderiv0, zero_apply, smul_zero, add_zero,
    sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hx_pos] at hbound
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hsq : x * x = x ^ 2 := (sq x).symm
  rw [hsq, abs_of_pos hx2_pos] at hbound
  linarith

end QuadraticAndSharpness

end Papers.arxiv_2405_02154
end
