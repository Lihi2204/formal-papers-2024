module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.MovingFrames
public import PaperLib.Geometry.PseudoRiemannian.BilinSurface

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Surfaces Swept by Moving Null Curves and NLS-System Surfaces (Sections 4–5)

Formalization of Sections 4 and 5 (lines 235–315) of Gürses and Pekcan, *Moving null curves and
integrability* (`arXiv:2401.12841v1`), built on `MovingFrames` and `PseudoEuclidean.BilinSurface`
under standard Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **Sec. 4 (integrability)**: `IsMovingNullSurfaceAt`, `nullSurface_integrability_of_slices`,
  `IsMovingNullSurfaceAt.integrability_nhds`, `IsMovingNullSurfaceAt.integrability`,
  `IsMovingNullSurfaceAt.solve_B_eq`, `IsMovingNullSurfaceAt.solve_A_eq`,
  `IsMovingNullSurfaceAt.c_pde`.
- **Sec. 4 (first form & unit normal)**: `bilinFirstFundForm_nullSurface`,
  `bilinFirstFundForm_nullSurface_det`, `isBilinSurfaceRegularAt_nullSurface_iff`,
  `bilinFirstFundForm_nullSurface_inv`, `nullSurfaceNormal`, `nullSurfaceNormal_inner_self`,
  `isBilinUnitNormalAt_nullSurface`.
- **Sec. 4 (Gauss, Weingarten & curvatures)**: `nullSurfaceSecondFundForm`,
  `nullSurfaceChristoffel`, `nullSurfaceWeingarten`, `IsMovingNullSurfaceAt.secondFundForm`,
  `paramSecondPartial_eq_christoffel_add_secondFundForm`, `paramVec_nullSurfaceNormal`,
  `paramVec_nullSurfaceNormal_deriv`, `nullSurface_weingarten_and_curvatures`,
  `nullSurface_curvatures_deriv`, `erratum_sec4_weingarten_sign`,
  `erratum_sec4_meanCurvature_sign`, `exists_regular_nullSurface_witness`,
  `erratum_sec4_concrete_witness`.
- **Sec. 5 (NLS-system surfaces)**: `nlsSpecialization_zeroCurvature_iff`,
  `IsMovingNullSurfaceAt.nls_A_B_eq`, `IsMovingNullSurfaceAt.nls_c_pde`,
  `IsMovingNullSurfaceAt.nls_curvatures`, `erratum_sec5_nls_A_misprint`.

## Source correspondence

- `Nullcurves-January23-2024.tex`, Sec. 4 (lines 235–290): eqs. (241)–(248), (252)–(253), (257),
  (261), line 263, eqs. (265)–(268), (271)–(272), (277)–(278), (282)–(283), (287)–(288).
- `Nullcurves-January23-2024.tex`, Sec. 5 (lines 293–315): eqs. (295)–(299), (302), (306),
  (310)–(311).

## Formalization Notes

- **Erratum #3 (Sec. 4, eqs. (271) & (282))**: Eq. (271) omits the minus sign in
  `N_{,a} = -h_{ac} g^{ce} x_{,e}` (`erratum_sec4_weingarten_sign`), and eq. (282) equates
  `+(1/2) g^{ab} h_{ab}` with `-(1/2) g^{ab} h_{ab}` (`erratum_sec4_meanCurvature_sign`);
  both are realized jointly in `erratum_sec4_concrete_witness`.
- **Erratum #4 (Sec. 5, eq. (302))**: Eq. (302) prints `(C / κ)_s` instead of `(C_s / κ)_s` in
  `A`; refuted on a concrete NLS surface in `erratum_sec5_nls_A_misprint`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12841

/-! ### 1. General Null-Curve Surfaces and Integrability (Section 4) -/

section MovingNullSurfaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local setup for a surface `x(s, t)` swept by moving null curves (eqs. (241)–(242),
(139)–(141), (145)–(147)): `x` is `C²`, `tVec, nVec` are differentiable, `A, B, C` are `C¹`,
and near `(s, t)` `(tVec, nVec, bVec)` is an `η`-anti-diagonal Darboux frame with the
prescribed derivatives. -/
def IsMovingNullSurfaceAt (η : V →L[ℝ] V →L[ℝ] ℝ) (x tVec nVec bVec : ℝ → ℝ → V)
    (κ τ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry x) (s, t) ∧
  DifferentiableAt ℝ (Function.uncurry tVec) (s, t) ∧
  DifferentiableAt ℝ (Function.uncurry nVec) (s, t) ∧
  ContDiffAt ℝ 1 (Function.uncurry A) (s, t) ∧ ContDiffAt ℝ 1 (Function.uncurry B) (s, t) ∧
  ContDiffAt ℝ 1 (Function.uncurry C) (s, t) ∧
  (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), PseudoEuclidean.IsAntiDiagFrame η
    (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2))) ∧
  (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1) ∧
  (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun r ↦ x p.1 r)
    (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2) ∧
  (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
    HasDerivAt (fun y ↦ darbouxFrame3 (tVec y p.2) (nVec y p.2) (bVec y p.2) a)
      (∑ c : Fin 3, darbouxLambda3 (κ p.1 p.2) (τ p.1 p.2) a c •
        darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.1) ∧
  (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
    HasDerivAt (fun r ↦ darbouxFrame3 (tVec p.1 r) (nVec p.1 r) (bVec p.1 r) a)
      (∑ c : Fin 3, movingTimeMat (f p.1 p.2) (g p.1 p.2) (h p.1 p.2) a c •
        darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.2)

/-- Definitional unfolding of `IsMovingNullSurfaceAt`. -/
theorem isMovingNullSurfaceAt_def :
    IsMovingNullSurfaceAt = fun (η : V →L[ℝ] V →L[ℝ] ℝ) (x tVec nVec bVec : ℝ → ℝ → V)
      (κ τ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ) ↦
      ContDiffAt ℝ 2 (Function.uncurry x) (s, t) ∧
      DifferentiableAt ℝ (Function.uncurry tVec) (s, t) ∧
      DifferentiableAt ℝ (Function.uncurry nVec) (s, t) ∧
      ContDiffAt ℝ 1 (Function.uncurry A) (s, t) ∧ ContDiffAt ℝ 1 (Function.uncurry B) (s, t) ∧
      ContDiffAt ℝ 1 (Function.uncurry C) (s, t) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), PseudoEuclidean.IsAntiDiagFrame η
        (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2))) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun r ↦ x p.1 r)
        (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
        HasDerivAt (fun y ↦ darbouxFrame3 (tVec y p.2) (nVec y p.2) (bVec y p.2) a)
          (∑ c : Fin 3, darbouxLambda3 (κ p.1 p.2) (τ p.1 p.2) a c •
            darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.1) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
        HasDerivAt (fun r ↦ darbouxFrame3 (tVec p.1 r) (nVec p.1 r) (bVec p.1 r) a)
          (∑ c : Fin 3, movingTimeMat (f p.1 p.2) (g p.1 p.2) (h p.1 p.2) a c •
            darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.2) := by rfl

/-- Characterization of `IsMovingNullSurfaceAt`. -/
@[simp, grind =] theorem isMovingNullSurfaceAt_iff (η : V →L[ℝ] V →L[ℝ] ℝ)
    (x tVec nVec bVec : ℝ → ℝ → V) (κ τ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ) :
    IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t ↔
      ContDiffAt ℝ 2 (Function.uncurry x) (s, t) ∧
      DifferentiableAt ℝ (Function.uncurry tVec) (s, t) ∧
      DifferentiableAt ℝ (Function.uncurry nVec) (s, t) ∧
      ContDiffAt ℝ 1 (Function.uncurry A) (s, t) ∧ ContDiffAt ℝ 1 (Function.uncurry B) (s, t) ∧
      ContDiffAt ℝ 1 (Function.uncurry C) (s, t) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), PseudoEuclidean.IsAntiDiagFrame η
        (darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2))) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun y ↦ x y p.2) (tVec p.1 p.2) p.1) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun r ↦ x p.1 r)
        (A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 + C p.1 p.2 • bVec p.1 p.2) p.2) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
        HasDerivAt (fun y ↦ darbouxFrame3 (tVec y p.2) (nVec y p.2) (bVec y p.2) a)
          (∑ c : Fin 3, darbouxLambda3 (κ p.1 p.2) (τ p.1 p.2) a c •
            darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.1) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), ∀ a : Fin 3,
        HasDerivAt (fun r ↦ darbouxFrame3 (tVec p.1 r) (nVec p.1 r) (bVec p.1 r) a)
          (∑ c : Fin 3, movingTimeMat (f p.1 p.2) (g p.1 p.2) (h p.1 p.2) a c •
            darbouxFrame3 (tVec p.1 p.2) (nVec p.1 p.2) (bVec p.1 p.2) c) p.2) := by rfl

private lemma slice_s_ev {P : ℝ × ℝ → Prop} {s t : ℝ} (hp : ∀ᶠ p in 𝓝 (s, t), P p) :
    ∀ᶠ y in 𝓝 s, P (y, t) :=
  (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hp

private lemma slice_t_ev {P : ℝ × ℝ → Prop} {s t : ℝ} (hp : ∀ᶠ p in 𝓝 (s, t), P p) :
    ∀ᶠ r in 𝓝 t, P (s, r) :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hp

private lemma diff_s_uncurry {F : ℝ → ℝ → ℝ} {y r : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (y, r)) :
    DifferentiableAt ℝ (fun z ↦ F z r) y := by
  change DifferentiableAt ℝ (Function.uncurry F ∘ fun z ↦ (z, r)) y
  exact hF.comp y (differentiableAt_id.prodMk (differentiableAt_const r))

private lemma diff_t_uncurry {F : ℝ → ℝ → ℝ} {y r : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (y, r)) :
    DifferentiableAt ℝ (fun q ↦ F y q) r := by
  change DifferentiableAt ℝ (Function.uncurry F ∘ fun q ↦ (y, q)) r
  exact hF.comp r ((differentiableAt_const y).prodMk differentiableAt_id)

private lemma paramVec0_eq {x tVec : ℝ → ℝ → V} {s t : ℝ}
    (hx : HasDerivAt (fun y ↦ x y t) (tVec s t) s) :
    PseudoEuclidean.paramVec x s t 0 = tVec s t := by
  rw [PseudoEuclidean.paramVec_zero, PseudoEuclidean.hasDerivAt_paramPartialS hx]

private lemma paramVec1_eq {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hx : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t) :
    PseudoEuclidean.paramVec x s t 1 =
      A s t • tVec s t + B s t • nVec s t + C s t • bVec s t := by
  rw [PseudoEuclidean.paramVec_one, PseudoEuclidean.hasDerivAt_paramPartialT hx]

/-- Pointwise moving-surface integrability equations (246)–(248) from `paramSecondPartial_comm`
and `IsAntiDiagFrame.linearIndependent`. -/
theorem nullSurface_integrability_of_slices {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t))
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : ∀ᶠ r in 𝓝 t, HasDerivAt (fun y ↦ x y r) (tVec s r) s)
    (hxt : ∀ᶠ y in 𝓝 s, HasDerivAt (fun r ↦ x y r)
      (A y t • tVec y t + B y t • nVec y t + C y t • bVec y t) t)
    (hA : DifferentiableAt ℝ (fun y ↦ A y t) s) (hB : DifferentiableAt ℝ (fun y ↦ B y t) s)
    (hC : DifferentiableAt ℝ (fun y ↦ C y t) s)
    (hfrenet : ∀ a : Fin 3,
      HasDerivAt (fun y ↦ darbouxFrame3 (tVec y t) (nVec y t) (bVec y t) a)
        (∑ c : Fin 3, darbouxLambda3 (κ s t) (τ s t) a c •
          darbouxFrame3 (tVec s t) (nVec s t) (bVec s t) c) s)
    (htime : ∀ a : Fin 3,
      HasDerivAt (fun r ↦ darbouxFrame3 (tVec s r) (nVec s r) (bVec s r) a)
        (∑ c : Fin 3, movingTimeMat (f s t) (g s t) (h s t) a c •
          darbouxFrame3 (tVec s t) (nVec s t) (bVec s t) c) t) :
    deriv (fun y ↦ A y t) s + τ s t * B s t = f s t ∧
      deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t = g s t ∧
      deriv (fun y ↦ C y t) s - κ s t * B s t = 0 := by
  have ⟨ht_s, hn_s, hb_s⟩ := hasDerivAt_darbouxFrame3_frenet_iff.mp hfrenet
  have ⟨ht_t, _, _⟩ := hasDerivAt_darbouxFrame3_movingTime_iff.mp htime
  have h01 : PseudoEuclidean.paramSecondPartial x s t 0 1 =
      (deriv (fun y ↦ A y t) s + τ s t * B s t) • tVec s t +
        (deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t) • nVec s t +
        (deriv (fun y ↦ C y t) s - κ s t * B s t) • bVec s t := by
    have hdrv : HasDerivAt (fun y ↦ A y t • tVec y t + B y t • nVec y t + C y t • bVec y t)
        ((deriv (fun y ↦ A y t) s + τ s t * B s t) • tVec s t +
          (deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t) • nVec s t +
          (deriv (fun y ↦ C y t) s - κ s t * B s t) • bVec s t) s := by
      convert ((hA.hasDerivAt.smul ht_s).add (hB.hasDerivAt.smul hn_s)).add
        (hC.hasDerivAt.smul hb_s) using 1; module
    have hev : (fun y ↦ PseudoEuclidean.paramVec x y t 1) =ᶠ[𝓝 s]
        fun y ↦ A y t • tVec y t + B y t • nVec y t + C y t • bVec y t :=
      hxt.mono fun y hy ↦ paramVec1_eq hy
    rw [PseudoEuclidean.paramSecondPartial_zero, hev.deriv_eq, hdrv.deriv]
  have h10 : PseudoEuclidean.paramSecondPartial x s t 1 0 =
      f s t • tVec s t + g s t • nVec s t := by
    have hev : (fun r ↦ PseudoEuclidean.paramVec x s r 0) =ᶠ[𝓝 t] fun r ↦ tVec s r :=
      hxs.mono fun r hr ↦ paramVec0_eq hr
    rw [PseudoEuclidean.paramSecondPartial_one, hev.deriv_eq, ht_t.deriv]
  have hcomm := PseudoEuclidean.paramSecondPartial_comm hx 0 1
  rw [h01, h10] at hcomm
  let c : Fin 3 → ℝ := ![deriv (fun y ↦ A y t) s + τ s t * B s t - f s t,
    deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t - g s t,
    deriv (fun y ↦ C y t) s - κ s t * B s t]
  have hlin : ∑ i : Fin 3, c i • darbouxFrame3 (tVec s t) (nVec s t) (bVec s t) i = 0 := by
    simp only [c, Fin.sum_univ_three, darbouxFrame3_apply_zero, darbouxFrame3_apply_one,
      darbouxFrame3_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [← sub_eq_zero.mpr hcomm]; module
  have hc := (linearIndependent_iff'.mp hframe.linearIndependent) Finset.univ c hlin
  exact ⟨sub_eq_zero.mp (hc 0 (Finset.mem_univ _)),
    sub_eq_zero.mp (hc 1 (Finset.mem_univ _)), hc 2 (Finset.mem_univ _)⟩

/-- Moving-surface integrability equations (246)–(248) on a neighborhood of `(s, t)`:
`A_s + τ B = f`, `B_s + κ A - τ C = g`, `C_s - κ B = 0`. -/
theorem IsMovingNullSurfaceAt.integrability_nhds {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      deriv (fun y ↦ A y p.2) p.1 + τ p.1 p.2 * B p.1 p.2 = f p.1 p.2 ∧
      deriv (fun y ↦ B y p.2) p.1 + κ p.1 p.2 * A p.1 p.2 -
        τ p.1 p.2 * C p.1 p.2 = g p.1 p.2 ∧
      deriv (fun y ↦ C y p.2) p.1 - κ p.1 p.2 * B p.1 p.2 = 0 := by
  have hdA := (hS.2.2.2.1.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hdB := (hS.2.2.2.2.1.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hdC :=
    (hS.2.2.2.2.2.1.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  filter_upwards [hS.1.eventually (by simp), hdA, hdB, hdC, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1.eventually_nhds, hS.2.2.2.2.2.2.2.2.1.eventually_nhds,
    hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2] with
    p hx hdAp hdBp hdCp hfr hxs_p hxt_p hfen htm
  exact nullSurface_integrability_of_slices hx hfr (slice_t_ev hxs_p) (slice_s_ev hxt_p)
    (diff_s_uncurry hdAp) (diff_s_uncurry hdBp) (diff_s_uncurry hdCp) hfen htm

/-- Moving-surface integrability equations (246)–(248) at `(s, t)`. -/
theorem IsMovingNullSurfaceAt.integrability {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) :
    deriv (fun y ↦ A y t) s + τ s t * B s t = f s t ∧
      deriv (fun y ↦ B y t) s + κ s t * A s t - τ s t * C s t = g s t ∧
      deriv (fun y ↦ C y t) s - κ s t * B s t = 0 :=
  hS.integrability_nhds.self_of_nhds

/-- Solution for `B` (eq. (253)): `B = C_s / κ` when `κ s t ≠ 0`. -/
theorem IsMovingNullSurfaceAt.solve_B_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) (hκ : κ s t ≠ 0) :
    B s t = deriv (fun y ↦ C y t) s / κ s t := by
  have h248 := hS.integrability.2.2; field_simp [hκ]; linarith

/-- Solution for `A` (eq. (252)): `A = (τ C - (C_s / κ)_s + g) / κ` when `κ ≠ 0` near `s`. -/
theorem IsMovingNullSurfaceAt.solve_A_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    A s t = (τ s t * C s t - deriv (fun y ↦ deriv (fun z ↦ C z t) y / κ y t) s + g s t) /
      κ s t := by
  have hev : (fun y ↦ B y t) =ᶠ[𝓝 s] fun y ↦ deriv (fun z ↦ C z t) y / κ y t := by
    filter_upwards [slice_s_ev hS.integrability_nhds, hκ] with y hy hyκ
    field_simp [hyκ]; linarith [hy.2.2]
  have h247 := hS.integrability.2.1; rw [hev.deriv_eq] at h247
  field_simp [hκ.self_of_nhds]; linarith

/-- Compatibility PDE for `C` (eq. (257)) when `κ ≠ 0` along the `s`-slice near `s`. -/
theorem IsMovingNullSurfaceAt.c_pde {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    deriv (fun y ↦ (τ y t / κ y t) * C y t -
        (1 / κ y t) * deriv (fun z ↦ deriv (fun w ↦ C w t) z / κ z t) y + g y t / κ y t) s +
      (τ s t / κ s t) * deriv (fun y ↦ C y t) s = f s t := by
  have hint := slice_s_ev hS.integrability_nhds
  have hB_ev : (fun y ↦ B y t) =ᶠ[𝓝 s] fun y ↦ deriv (fun z ↦ C z t) y / κ y t := by
    filter_upwards [hint, hκ] with y hy hyκ; field_simp [hyκ]; linarith [hy.2.2]
  have hA_ev : (fun y ↦ A y t) =ᶠ[𝓝 s] fun y ↦ (τ y t / κ y t) * C y t -
      (1 / κ y t) * deriv (fun z ↦ deriv (fun w ↦ C w t) z / κ z t) y + g y t / κ y t := by
    filter_upwards [hint, hκ, hB_ev.eventually_nhds] with y hy hyκ hyB
    have h247 := hy.2.1; rw [Filter.EventuallyEq.deriv_eq hyB] at h247
    field_simp [hyκ]; linarith
  have h246 := hS.integrability.1; have hκ0 := hκ.self_of_nhds
  rw [hA_ev.deriv_eq, hS.solve_B_eq hκ0] at h246
  convert h246 using 1; field_simp [hκ0]

end MovingNullSurfaces

/-! ### 2. First Fundamental Form and Spacelike Unit Normal (Section 4) -/

section FirstFundFormAndNormal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma frame_inner_entries {η : V →L[ℝ] V →L[ℝ] ℝ} {tVec nVec bVec : V}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 tVec nVec bVec)) :
    η tVec tVec = 0 ∧ η tVec nVec = 0 ∧ η tVec bVec = 1 ∧
      η nVec tVec = 0 ∧ η nVec nVec = 1 ∧ η nVec bVec = 0 ∧
      η bVec tVec = 1 ∧ η bVec nVec = 0 ∧ η bVec bVec = 0 := by
  have h (a c : Fin 3) := hframe.apply a c
  simp only [PseudoEuclidean.antiDiagMatrix_three, Matrix.of_apply] at h
  exact ⟨by simpa using h 0 0, by simpa using h 0 1, by simpa using h 0 2,
    by simpa using h 1 0, by simpa using h 1 1, by simpa using h 1 2,
    by simpa using h 2 0, by simpa using h 2 1, by simpa using h 2 2⟩

/-- First fundamental form matrix of a moving null-curve surface (eq. (261)):
`g = ![![0, C], ![C, 2 * A * C + B ^ 2]]`. -/
theorem bilinFirstFundForm_nullSurface {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : HasDerivAt (fun y ↦ x y t) (tVec s t) s)
    (hxt : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t) :
    PseudoEuclidean.bilinFirstFundForm η x s t =
      Matrix.of ![![0, C s t], ![C s t, 2 * A s t * C s t + B s t ^ 2]] := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := frame_inner_entries hframe
  have hp0 := paramVec0_eq hxs; have hp1 := paramVec1_eq hxt
  ext i j; rw [PseudoEuclidean.bilinFirstFundForm_apply]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [hp0]; simp [h00]
  · rw [hp0, hp1]; simp [h00, h01, h02]
  · rw [hp0, hp1]; simp [h00, h10, h20]
  · rw [hp1]; simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring

/-- Determinant of the first fundamental form: `det g = -C ^ 2`. -/
theorem bilinFirstFundForm_nullSurface_det {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : HasDerivAt (fun y ↦ x y t) (tVec s t) s)
    (hxt : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t) :
    (PseudoEuclidean.bilinFirstFundForm η x s t).det = -(C s t) ^ 2 := by
  rw [bilinFirstFundForm_nullSurface hframe hxs hxt, Matrix.det_fin_two]; simp; ring

/-- Surface regularity (line 263): `IsBilinSurfaceRegularAt η x s t ↔ C s t ≠ 0`. -/
theorem isBilinSurfaceRegularAt_nullSurface_iff {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : HasDerivAt (fun y ↦ x y t) (tVec s t) s)
    (hxt : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t) :
    PseudoEuclidean.IsBilinSurfaceRegularAt η x s t ↔ C s t ≠ 0 := by
  rw [PseudoEuclidean.isBilinSurfaceRegularAt_iff,
    bilinFirstFundForm_nullSurface_det hframe hxs hxt, neg_ne_zero, sq_eq_zero_iff.ne]

/-- Regularity on `IsMovingNullSurfaceAt`: `IsBilinSurfaceRegularAt η x s t ↔ C s t ≠ 0`. -/
theorem IsMovingNullSurfaceAt.isBilinSurfaceRegularAt_iff {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) :
    PseudoEuclidean.IsBilinSurfaceRegularAt η x s t ↔ C s t ≠ 0 :=
  isBilinSurfaceRegularAt_nullSurface_iff hS.2.2.2.2.2.2.1.self_of_nhds
    hS.2.2.2.2.2.2.2.1.self_of_nhds hS.2.2.2.2.2.2.2.2.1.self_of_nhds

/-- Explicit inverse of the first fundamental form when `C s t ≠ 0`. -/
theorem bilinFirstFundForm_nullSurface_inv {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : HasDerivAt (fun y ↦ x y t) (tVec s t) s)
    (hxt : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t) (hC : C s t ≠ 0) :
    (PseudoEuclidean.bilinFirstFundForm η x s t)⁻¹ =
      Matrix.of ![![-(2 * A s t * C s t + B s t ^ 2) / C s t ^ 2, 1 / C s t],
        ![1 / C s t, 0]] := by
  have hreg := (isBilinSurfaceRegularAt_nullSurface_iff hframe hxs hxt).mpr hC
  rw [PseudoEuclidean.bilinFirstFundForm_inv hreg,
    bilinFirstFundForm_nullSurface_det hframe hxs hxt,
    bilinFirstFundForm_nullSurface hframe hxs hxt]
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp; field_simp [hC]; ring
  · simp; field_simp [hC]
  · simp; field_simp [hC]
  · simp

/-- Unit normal `N = ε • ((B / C) • t - n)` to a moving null-curve surface (eq. (265)). -/
noncomputable def nullSurfaceNormal {W : Type*} [Sub W] [SMul ℝ W]
    (ε : ℝ) (B C : ℝ → ℝ → ℝ) (tVec nVec : ℝ → ℝ → W) (s t : ℝ) : W :=
  ε • ((B s t / C s t) • tVec s t - nVec s t)

/-- Definitional unfolding of `nullSurfaceNormal`. -/
theorem nullSurfaceNormal_def {W : Type*} [Sub W] [SMul ℝ W] :
    nullSurfaceNormal (W := W) = fun ε B C tVec nVec s t ↦
      ε • ((B s t / C s t) • tVec s t - nVec s t) := by rfl

/-- Evaluation of `nullSurfaceNormal` at `(s, t)`. -/
@[simp, grind =] theorem nullSurfaceNormal_apply {W : Type*} [Sub W] [SMul ℝ W]
    (ε : ℝ) (B C : ℝ → ℝ → ℝ) (tVec nVec : ℝ → ℝ → W) (s t : ℝ) :
    nullSurfaceNormal ε B C tVec nVec s t =
      ε • ((B s t / C s t) • tVec s t - nVec s t) := by rfl

/-- Derivative expression `N = ε • ((C_s / (κ C)) • t - n)` when `κ ≠ 0` (eq. (265)). -/
theorem IsMovingNullSurfaceAt.nullSurfaceNormal_eq_deriv {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (ε : ℝ) (hκ : κ s t ≠ 0) :
    nullSurfaceNormal ε B C tVec nVec s t =
      ε • ((deriv (fun y ↦ C y t) s / (κ s t * C s t)) • tVec s t - nVec s t) := by
  rw [nullSurfaceNormal_apply, hS.solve_B_eq hκ, div_div]

/-- Spacelike unit norm `η(N, N) = 1` for `ε ^ 2 = 1` (eq. (267)). -/
theorem nullSurfaceNormal_inner_self {η : V →L[ℝ] V →L[ℝ] ℝ}
    {tVec nVec bVec : ℝ → ℝ → V} {B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hε : ε ^ 2 = 1) :
    η (nullSurfaceNormal ε B C tVec nVec s t) (nullSurfaceNormal ε B C tVec nVec s t) = 1 := by
  obtain ⟨h00, h01, _, h10, h11, _, _, _, _⟩ := frame_inner_entries hframe
  simp only [nullSurfaceNormal_apply, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
    h00, h01, h10, h11]
  calc _ = ε ^ 2 := by ring
    _ = 1 := hε

/-- Orthogonality and unit-norm property `IsBilinUnitNormalAt` (eqs. (265)–(267)) when `C ≠ 0`. -/
theorem isBilinUnitNormalAt_nullSurface {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hframe : PseudoEuclidean.IsAntiDiagFrame η (darbouxFrame3 (tVec s t) (nVec s t) (bVec s t)))
    (hxs : HasDerivAt (fun y ↦ x y t) (tVec s t) s)
    (hxt : HasDerivAt (fun r ↦ x s r)
      (A s t • tVec s t + B s t • nVec s t + C s t • bVec s t) t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) :
    PseudoEuclidean.IsBilinUnitNormalAt η x (nullSurfaceNormal ε B C tVec nVec) s t := by
  obtain ⟨h00, h01, _, h10, h11, _, h20, h21, _⟩ := frame_inner_entries hframe
  have hp0 := paramVec0_eq hxs; have hp1 := paramVec1_eq hxt
  rw [PseudoEuclidean.isBilinUnitNormalAt_iff]
  refine ⟨by rw [nullSurfaceNormal_inner_self hframe hε, one_pow], fun i ↦ ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [hp0]; simp [h00, h01]
  · rw [hp1]
    simp only [nullSurfaceNormal_apply, map_add, map_smul, map_sub, add_apply, smul_apply,
      smul_eq_mul, h00, h01, h10, h11, h20, h21]
    field_simp [hC]; ring

/-- Unit normal property on `IsMovingNullSurfaceAt`. -/
theorem IsMovingNullSurfaceAt.isBilinUnitNormalAt {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) :
    PseudoEuclidean.IsBilinUnitNormalAt η x (nullSurfaceNormal ε B C tVec nVec) s t :=
  isBilinUnitNormalAt_nullSurface hS.2.2.2.2.2.2.1.self_of_nhds
    hS.2.2.2.2.2.2.2.1.self_of_nhds hS.2.2.2.2.2.2.2.2.1.self_of_nhds hε hC

end FirstFundFormAndNormal

/-! ### 3. Second Fundamental Form, Gauss & Weingarten Equations, Curvatures (Section 4) -/

section SecondFundFormAndCurvatures

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Explicit second fundamental form matrix `h` of a moving null-curve surface (eqs. (287)–(288)):
`h_11 = -ε κ`, `h_12 = h_21 = -ε g`, `h_22 = -ε [A g + B_t - h C - (B/C)(C_t - B g - C f)]`. -/
noncomputable def nullSurfaceSecondFundForm (ε : ℝ) (κ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(ε * κ s t), -(ε * g s t)],
    ![-(ε * g s t), -(ε * (A s t * g s t + deriv (fun r ↦ B s r) t - h s t * C s t -
      (B s t / C s t) * (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t)))]]

/-- Definitional unfolding of `nullSurfaceSecondFundForm`. -/
theorem nullSurfaceSecondFundForm_def :
    nullSurfaceSecondFundForm = fun ε κ f g h A B C s t ↦
      Matrix.of ![![-(ε * κ s t), -(ε * g s t)],
        ![-(ε * g s t), -(ε * (A s t * g s t + deriv (fun r ↦ B s r) t - h s t * C s t -
          (B s t / C s t) *
            (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t)))]] := by rfl

/-- Entrywise evaluation of `nullSurfaceSecondFundForm`. -/
@[simp, grind =] theorem nullSurfaceSecondFundForm_apply (ε : ℝ) (κ f g h A B C : ℝ → ℝ → ℝ)
    (s t : ℝ) (i j : Fin 2) :
    nullSurfaceSecondFundForm ε κ f g h A B C s t i j =
      if i = 0 ∧ j = 0 then -(ε * κ s t)
      else if i = 1 ∧ j = 1 then
        -(ε * (A s t * g s t + deriv (fun r ↦ B s r) t - h s t * C s t -
          (B s t / C s t) * (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t)))
      else -(ε * g s t) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  all_goals rfl

/-- Explicit Christoffel symbols `Γ^c_{ab}` (`c a b : Fin 2`) for the Gauss equation (272). -/
noncomputable def nullSurfaceChristoffel (κ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ)
    (c a b : Fin 2) : ℝ :=
  match c, a, b with
  | 0, 0, 0 => κ s t * B s t / C s t
  | 0, 0, 1 | 0, 1, 0 => f s t + g s t * B s t / C s t
  | 0, 1, 1 => (deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t) +
      (A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t) * (B s t / C s t) -
      (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) *
        ((A s t * C s t + B s t ^ 2) / C s t ^ 2)
  | 1, 1, 1 => (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) / C s t
  | 1, _, _ => 0

/-- Definitional unfolding of `nullSurfaceChristoffel`. -/
theorem nullSurfaceChristoffel_def :
    nullSurfaceChristoffel = fun κ f g h A B C s t c a b ↦
      match c, a, b with
      | 0, 0, 0 => κ s t * B s t / C s t
      | 0, 0, 1 | 0, 1, 0 => f s t + g s t * B s t / C s t
      | 0, 1, 1 => (deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t) +
          (A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t) * (B s t / C s t) -
          (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) *
            ((A s t * C s t + B s t ^ 2) / C s t ^ 2)
      | 1, 1, 1 => (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) / C s t
      | 1, _, _ => 0 := by rfl

/-- Entrywise evaluation of `nullSurfaceChristoffel`. -/
@[simp, grind =] theorem nullSurfaceChristoffel_apply (κ f g h A B C : ℝ → ℝ → ℝ)
    (s t : ℝ) (c a b : Fin 2) :
    nullSurfaceChristoffel κ f g h A B C s t c a b =
      match c, a, b with
      | 0, 0, 0 => κ s t * B s t / C s t
      | 0, 0, 1 | 0, 1, 0 => f s t + g s t * B s t / C s t
      | 0, 1, 1 => (deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t) +
          (A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t) * (B s t / C s t) -
          (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) *
            ((A s t * C s t + B s t ^ 2) / C s t ^ 2)
      | 1, 1, 1 => (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) / C s t
      | 1, _, _ => 0 := by rfl

/-- Symmetry `Γ^c_{ab} = Γ^c_{ba}` of `nullSurfaceChristoffel`. -/
theorem nullSurfaceChristoffel_comm (κ f g h A B C : ℝ → ℝ → ℝ) (s t : ℝ) (c a b : Fin 2) :
    nullSurfaceChristoffel κ f g h A B C s t c a b =
      nullSurfaceChristoffel κ f g h A B C s t c b a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> rfl

/-- Explicit Weingarten matrix `W` satisfying `paramVec N s t i = ∑ e, W i e • paramVec x s t e`
(eqs. (277)–(278), in `B / C` form). -/
noncomputable def nullSurfaceWeingarten (ε : ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t),
        ε * (κ s t / C s t)],
      ![ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
        (g s t / C s t) * A s t - h s t), ε * (g s t / C s t)]]

/-- Definitional unfolding of `nullSurfaceWeingarten`. -/
theorem nullSurfaceWeingarten_def :
    nullSurfaceWeingarten = fun ε κ τ f g h A B C s t ↦ Matrix.of
      ![![ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t),
          ε * (κ s t / C s t)],
        ![ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
          (g s t / C s t) * A s t - h s t), ε * (g s t / C s t)]] := by rfl

/-- Entrywise evaluation of `nullSurfaceWeingarten`. -/
@[simp, grind =] theorem nullSurfaceWeingarten_apply (ε : ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ)
    (s t : ℝ) (i j : Fin 2) :
    nullSurfaceWeingarten ε κ τ f g h A B C s t i j =
      if i = 0 then
        if j = 0 then ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t)
        else ε * (κ s t / C s t)
      else
        if j = 0 then ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
          (g s t / C s t) * A s t - h s t)
        else ε * (g s t / C s t) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  all_goals rfl

private lemma IsMovingNullSurfaceAt.secondPartial_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) (a b : Fin 2) :
    PseudoEuclidean.paramSecondPartial x s t a b =
      match a, b with
      | 0, 0 => κ s t • nVec s t
      | 0, 1 | 1, 0 => f s t • tVec s t + g s t • nVec s t
      | 1, 1 => (deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t) • tVec s t +
          (A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t) • nVec s t +
          (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) • bVec s t := by
  have ⟨ht_s, _, _⟩ := hasDerivAt_darbouxFrame3_frenet_iff.mp hS.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have ⟨ht_t, hn_t, hb_t⟩ :=
    hasDerivAt_darbouxFrame3_movingTime_iff.mp hS.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  have h10 : PseudoEuclidean.paramSecondPartial x s t 1 0 =
      f s t • tVec s t + g s t • nVec s t := by
    have hev : (fun r ↦ PseudoEuclidean.paramVec x s r 0) =ᶠ[𝓝 t] fun r ↦ tVec s r :=
      (slice_t_ev hS.2.2.2.2.2.2.2.1).mono fun r hr ↦ paramVec0_eq hr
    rw [PseudoEuclidean.paramSecondPartial_one, hev.deriv_eq, ht_t.deriv]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have hev : (fun y ↦ PseudoEuclidean.paramVec x y t 0) =ᶠ[𝓝 s] fun y ↦ tVec y t :=
        (slice_s_ev hS.2.2.2.2.2.2.2.1).mono fun y hy ↦ paramVec0_eq hy
      rw [PseudoEuclidean.paramSecondPartial_zero, hev.deriv_eq, ht_s.deriv]
    · rw [PseudoEuclidean.paramSecondPartial_comm hS.1 0 1, h10]
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · exact h10
    · have hev : (fun r ↦ PseudoEuclidean.paramVec x s r 1) =ᶠ[𝓝 t]
          fun r ↦ A s r • tVec s r + B s r • nVec s r + C s r • bVec s r :=
        (slice_t_ev hS.2.2.2.2.2.2.2.2.1).mono fun r hr ↦ paramVec1_eq hr
      have hdA := (diff_t_uncurry (hS.2.2.2.1.differentiableAt one_ne_zero)).hasDerivAt
      have hdB := (diff_t_uncurry (hS.2.2.2.2.1.differentiableAt one_ne_zero)).hasDerivAt
      have hdC := (diff_t_uncurry (hS.2.2.2.2.2.1.differentiableAt one_ne_zero)).hasDerivAt
      have hdrv : HasDerivAt (fun r ↦ A s r • tVec s r + B s r • nVec s r + C s r • bVec s r)
          ((deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t) • tVec s t +
            (A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t) • nVec s t +
            (deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t) • bVec s t) t := by
        convert ((hdA.smul ht_t).add (hdB.smul hn_t)).add (hdC.smul hb_t) using 1; module
      rw [PseudoEuclidean.paramSecondPartial_one, hev.deriv_eq, hdrv.deriv]

/-- Second fundamental form matrix (eqs. (287)–(288)) of a moving null-curve surface. -/
theorem IsMovingNullSurfaceAt.secondFundForm {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) (ε : ℝ) :
    PseudoEuclidean.bilinSecondFundForm η x (nullSurfaceNormal ε B C tVec nVec) s t =
      nullSurfaceSecondFundForm ε κ f g h A B C s t := by
  obtain ⟨h00, h01, _, h10, h11, _, h20, h21, _⟩ :=
    frame_inner_entries hS.2.2.2.2.2.2.1.self_of_nhds
  ext i j; rw [PseudoEuclidean.bilinSecondFundForm_apply, hS.secondPartial_eq i j]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp [h10, h11]
  · simp [h00, h01, h10, h11]
  · simp [h00, h01, h10, h11]
  · simp [h00, h01, h10, h11, h20, h21]; ring

/-- **Gauss equation (272)** with explicit Christoffel symbols `nullSurfaceChristoffel` and
second fundamental form `bilinSecondFundForm`: `x_{,ab} = Γ^c_{ab} x_{,c} + h_{ab} N`. -/
theorem paramSecondPartial_eq_christoffel_add_secondFundForm {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (a b : Fin 2) :
    PseudoEuclidean.paramSecondPartial x s t a b =
      ∑ c : Fin 2, nullSurfaceChristoffel κ f g h A B C s t c a b •
        PseudoEuclidean.paramVec x s t c +
        PseudoEuclidean.bilinSecondFundForm η x (nullSurfaceNormal ε B C tVec nVec) s t a b •
          nullSurfaceNormal ε B C tVec nVec s t := by
  have hp0 := paramVec0_eq hS.2.2.2.2.2.2.2.1.self_of_nhds
  have hp1 := paramVec1_eq hS.2.2.2.2.2.2.2.2.1.self_of_nhds
  have h10_eq : PseudoEuclidean.paramSecondPartial x s t 1 0 =
      ∑ c : Fin 2, nullSurfaceChristoffel κ f g h A B C s t c 1 0 •
        PseudoEuclidean.paramVec x s t c +
        PseudoEuclidean.bilinSecondFundForm η x (nullSurfaceNormal ε B C tVec nVec) s t 1 0 •
          nullSurfaceNormal ε B C tVec nVec s t := by
    have hc0 : f s t + g s t * B s t / C s t + -(ε * g s t) * (ε * (B s t / C s t)) = f s t := by
      calc _ = f s t + g s t * B s t / C s t * (1 - ε ^ 2) := by ring
        _ = f s t := by rw [hε, sub_self, mul_zero, add_zero]
    have hc1 : -(ε * g s t) * -ε = g s t := by
      rw [show -(ε * g s t) * -ε = ε ^ 2 * g s t by ring, hε, one_mul]
    rw [hS.secondFundForm ε, hS.secondPartial_eq 1 0, Fin.sum_univ_two, hp0, hp1,
      show nullSurfaceSecondFundForm ε κ f g h A B C s t 1 0 = -(ε * g s t) from rfl]
    simp only [nullSurfaceChristoffel_apply, nullSurfaceNormal_apply, zero_smul, add_zero]
    have hrew : f s t • tVec s t + g s t • nVec s t =
        (f s t + g s t * B s t / C s t + -(ε * g s t) * (ε * (B s t / C s t))) • tVec s t +
          (-(ε * g s t) * -ε) • nVec s t := by rw [hc0, hc1]
    rw [hrew]; module
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have hc0 : κ s t * B s t / C s t + -(ε * κ s t) * (ε * (B s t / C s t)) = 0 := by
        calc _ = κ s t * B s t / C s t * (1 - ε ^ 2) := by ring
          _ = 0 := by rw [hε, sub_self, mul_zero]
      have hc1 : -(ε * κ s t) * -ε = κ s t := by
        rw [show -(ε * κ s t) * -ε = ε ^ 2 * κ s t by ring, hε, one_mul]
      rw [hS.secondFundForm ε, hS.secondPartial_eq 0 0, Fin.sum_univ_two, hp0, hp1,
        show nullSurfaceSecondFundForm ε κ f g h A B C s t 0 0 = -(ε * κ s t) from rfl]
      simp only [nullSurfaceChristoffel_apply, nullSurfaceNormal_apply, zero_smul, add_zero]
      have hrew : (0 : ℝ) • tVec s t + κ s t • nVec s t =
          (κ s t * B s t / C s t + -(ε * κ s t) * (ε * (B s t / C s t))) • tVec s t +
            (-(ε * κ s t) * -ε) • nVec s t := by rw [hc0, hc1]
      calc κ s t • nVec s t = (0 : ℝ) • tVec s t + κ s t • nVec s t := by module
        _ = _ := by rw [hrew]; module
    · have hsymm := (PseudoEuclidean.isSymm_bilinSecondFundForm η hS.1
        (nullSurfaceNormal ε B C tVec nVec)).apply 0 1
      rw [PseudoEuclidean.paramSecondPartial_comm hS.1 0 1, ← hsymm]
      simp_rw [nullSurfaceChristoffel_comm κ f g h A B C s t _ 0 1]; exact h10_eq
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · exact h10_eq
    · set P := deriv (fun r ↦ A s r) t + A s t * f s t + B s t * h s t
      set Q := A s t * g s t + deriv (fun r ↦ B s r) t - C s t * h s t
      set R := deriv (fun r ↦ C s r) t - B s t * g s t - C s t * f s t
      have hP : (P + Q * (B s t / C s t) - R * ((A s t * C s t + B s t ^ 2) / C s t ^ 2)) +
          (R / C s t) * A s t + -(ε * (Q - (B s t / C s t) * R)) * (ε * (B s t / C s t)) = P := by
        calc _ = P + (Q * (B s t / C s t) - R * (B s t ^ 2 / C s t ^ 2)) * (1 - ε ^ 2) := by
                field_simp [hC]; ring
          _ = P := by rw [hε, sub_self, mul_zero, add_zero]
      have hQ : (R / C s t) * B s t + -(ε * (Q - (B s t / C s t) * R)) * -ε = Q := by
        calc _ = Q * ε ^ 2 + (R * B s t / C s t) * (1 - ε ^ 2) := by field_simp [hC]; ring
          _ = Q := by rw [hε, sub_self, mul_zero, add_zero, mul_one]
      have hR : (R / C s t) * C s t = R := by field_simp [hC]
      have hsf11 : nullSurfaceSecondFundForm ε κ f g h A B C s t 1 1 =
          -(ε * (Q - (B s t / C s t) * R)) := by
        simp only [nullSurfaceSecondFundForm_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          and_self, Q, R]
        ring
      rw [hS.secondFundForm ε, hS.secondPartial_eq 1 1, Fin.sum_univ_two, hp0, hp1, hsf11]
      simp only [nullSurfaceChristoffel_apply, nullSurfaceNormal_apply]
      have hrew : P • tVec s t + Q • nVec s t + R • bVec s t =
          ((P + Q * (B s t / C s t) - R * ((A s t * C s t + B s t ^ 2) / C s t ^ 2)) +
            (R / C s t) * A s t + -(ε * (Q - (B s t / C s t) * R)) * (ε * (B s t / C s t))) •
              tVec s t +
            ((R / C s t) * B s t + -(ε * (Q - (B s t / C s t) * R)) * -ε) • nVec s t +
            ((R / C s t) * C s t) • bVec s t := by rw [hP, hQ, hR]
      rw [hrew]; module

/-- **Weingarten derivative expansion (eqs. (277)–(278))** in `B / C` form. -/
theorem paramVec_nullSurfaceNormal {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) (hC : C s t ≠ 0)
    (i : Fin 2) :
    PseudoEuclidean.paramVec (nullSurfaceNormal ε B C tVec nVec) s t i =
      ∑ e : Fin 2, nullSurfaceWeingarten ε κ τ f g h A B C s t i e •
        PseudoEuclidean.paramVec x s t e := by
  have hp0 := paramVec0_eq hS.2.2.2.2.2.2.2.1.self_of_nhds
  have hp1 := paramVec1_eq hS.2.2.2.2.2.2.2.2.1.self_of_nhds
  have ⟨ht_s, hn_s, _⟩ :=
    hasDerivAt_darbouxFrame3_frenet_iff.mp hS.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have ⟨ht_t, hn_t, _⟩ :=
    hasDerivAt_darbouxFrame3_movingTime_iff.mp hS.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  rw [Fin.sum_univ_two, hp0, hp1]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hdBC : HasDerivAt (fun y ↦ B y t / C y t) (deriv (fun y ↦ B y t / C y t) s) s :=
      ((diff_s_uncurry (hS.2.2.2.2.1.differentiableAt one_ne_zero)).div
        (diff_s_uncurry (hS.2.2.2.2.2.1.differentiableAt one_ne_zero)) hC).hasDerivAt
    have hN : HasDerivAt (fun y ↦ nullSurfaceNormal ε B C tVec nVec y t)
        (ε • ((deriv (fun y ↦ B y t / C y t) s • tVec s t +
          (B s t / C s t) • (κ s t • nVec s t)) - (τ s t • tVec s t - κ s t • bVec s t))) s :=
      (((hdBC.smul ht_s).sub hn_s).const_smul ε).congr_deriv (by module)
    rw [PseudoEuclidean.paramVec_zero, PseudoEuclidean.hasDerivAt_paramPartialS hN,
      show nullSurfaceWeingarten ε κ τ f g h A B C s t 0 0 =
        ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t) from rfl,
      show nullSurfaceWeingarten ε κ τ f g h A B C s t 0 1 = ε * (κ s t / C s t) from rfl]
    have hkb : ε * (κ s t / C s t) * C s t = ε * κ s t := by field_simp [hC]
    have hkn : ε * (κ s t / C s t) * B s t = ε * ((B s t / C s t) * κ s t) := by ring
    calc _ = (ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t) +
            ε * (κ s t / C s t) * A s t) • tVec s t +
          (ε * (κ s t / C s t) * B s t) • nVec s t +
          (ε * (κ s t / C s t) * C s t) • bVec s t := by rw [hkn, hkb]; module
      _ = _ := by module
  · have hdBC : HasDerivAt (fun r ↦ B s r / C s r) (deriv (fun r ↦ B s r / C s r) t) t :=
      ((diff_t_uncurry (hS.2.2.2.2.1.differentiableAt one_ne_zero)).div
        (diff_t_uncurry (hS.2.2.2.2.2.1.differentiableAt one_ne_zero)) hC).hasDerivAt
    have hN : HasDerivAt (fun r ↦ nullSurfaceNormal ε B C tVec nVec s r)
        (ε • ((deriv (fun r ↦ B s r / C s r) t • tVec s t +
          (B s t / C s t) • (f s t • tVec s t + g s t • nVec s t)) -
          (h s t • tVec s t - g s t • bVec s t))) t :=
      (((hdBC.smul ht_t).sub hn_t).const_smul ε).congr_deriv (by module)
    rw [PseudoEuclidean.paramVec_one, PseudoEuclidean.hasDerivAt_paramPartialT hN,
      show nullSurfaceWeingarten ε κ τ f g h A B C s t 1 0 =
        ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
          (g s t / C s t) * A s t - h s t) from rfl,
      show nullSurfaceWeingarten ε κ τ f g h A B C s t 1 1 = ε * (g s t / C s t) from rfl]
    have hgb : ε * (g s t / C s t) * C s t = ε * g s t := by field_simp [hC]
    have hgn : ε * (g s t / C s t) * B s t = ε * ((B s t / C s t) * g s t) := by ring
    calc _ = (ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
              (g s t / C s t) * A s t - h s t) + ε * (g s t / C s t) * A s t) • tVec s t +
            (ε * (g s t / C s t) * B s t) • nVec s t +
            (ε * (g s t / C s t) * C s t) • bVec s t := by rw [hgn, hgb]; module
      _ = _ := by module

private lemma IsMovingNullSurfaceAt.deriv_B_div_C_s {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    deriv (fun y ↦ B y t / C y t) s =
      deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [slice_s_ev hS.integrability_nhds, hκ] with y hy hyκ
  rw [show B y t = deriv (fun z ↦ C z t) y / κ y t from by
    field_simp [hyκ]; linarith [hy.2.2], div_div]

private lemma IsMovingNullSurfaceAt.deriv_B_div_C_t {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hκ : ∀ᶠ r in 𝓝 t, κ s r ≠ 0) :
    deriv (fun r ↦ B s r / C s r) t =
      deriv (fun r ↦ deriv (fun z ↦ C z r) s / (κ s r * C s r)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [slice_t_ev hS.integrability_nhds, hκ] with r hr hrκ
  rw [show B s r = deriv (fun z ↦ C z r) s / κ s r from by
    field_simp [hrκ]; linarith [hr.2.2], div_div]

/-- Explicit derivative form of the Weingarten equations (277)–(278) in terms of `C_s / (κ C)`
when `κ ≠ 0` near `(s, t)`. -/
theorem paramVec_nullSurfaceNormal_deriv {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t) (hC : C s t ≠ 0)
    (hκ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), κ p.1 p.2 ≠ 0) :
    PseudoEuclidean.paramVec (nullSurfaceNormal ε B C tVec nVec) s t 0 =
      (ε * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ s t)) • PseudoEuclidean.paramVec x s t 0 +
        (ε * (κ s t / C s t)) • PseudoEuclidean.paramVec x s t 1 ∧
    PseudoEuclidean.paramVec (nullSurfaceNormal ε B C tVec nVec) s t 1 =
      (ε * (deriv (fun r ↦ deriv (fun z ↦ C z r) s / (κ s r * C s r)) t +
          (deriv (fun y ↦ C y t) s / (κ s t * C s t)) * f s t -
          (g s t / C s t) * A s t - h s t)) • PseudoEuclidean.paramVec x s t 0 +
        (ε * (g s t / C s t)) • PseudoEuclidean.paramVec x s t 1 := by
  have h0 := paramVec_nullSurfaceNormal (ε := ε) hS hC 0
  have h1 := paramVec_nullSurfaceNormal (ε := ε) hS hC 1
  rw [Fin.sum_univ_two,
    show nullSurfaceWeingarten ε κ τ f g h A B C s t 0 0 =
      ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t) from rfl,
    show nullSurfaceWeingarten ε κ τ f g h A B C s t 0 1 = ε * (κ s t / C s t) from rfl,
    hS.deriv_B_div_C_s (slice_s_ev hκ)] at h0
  rw [Fin.sum_univ_two,
    show nullSurfaceWeingarten ε κ τ f g h A B C s t 1 0 =
      ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
        (g s t / C s t) * A s t - h s t) from rfl,
    show nullSurfaceWeingarten ε κ τ f g h A B C s t 1 1 = ε * (g s t / C s t) from rfl,
    hS.deriv_B_div_C_t (slice_t_ev hκ), hS.solve_B_eq hκ.self_of_nhds, div_div] at h1
  exact ⟨h0, h1⟩

/-- **Complete Weingarten and curvature relations (eqs. (282)–(283))** via
`PseudoEuclidean.weingarten_curvature_relations`: `W * g = -h`, `W = -h * g⁻¹`,
`bilinGaussCurvature`, and `bilinWeingartenMeanCurvature W = -bilinMeanCurvature` together with
explicit `B / C` curvature formulas. -/
theorem nullSurface_weingarten_and_curvatures {η : V →L[ℝ] V →L[ℝ] ℝ}
    (hη : η.toBilinForm.IsSymm) {x tVec nVec bVec : ℝ → ℝ → V}
    {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ τ f g h A B C s t
    W * PseudoEuclidean.bilinFirstFundForm η x s t =
        -(PseudoEuclidean.bilinSecondFundForm η x N s t) ∧
      W = -(PseudoEuclidean.bilinSecondFundForm η x N s t) *
        (PseudoEuclidean.bilinFirstFundForm η x s t)⁻¹ ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t = W.det ∧
      PseudoEuclidean.bilinWeingartenMeanCurvature W =
        -PseudoEuclidean.bilinMeanCurvature η x N s t ∧
      PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (ε / 2) * (deriv (fun y ↦ B y t / C y t) s -
          (κ s t / C s t) * A s t - τ s t + g s t / C s t) ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t =
        (g s t / C s t) * (deriv (fun y ↦ B y t / C y t) s - τ s t) -
        (κ s t / C s t) * (deriv (fun r ↦ B s r / C s r) t +
          (B s t / C s t) * f s t - h s t) := by
  intro N W
  have hC_nhds := hS.2.2.2.2.2.1.continuousAt.eventually_ne hC
  have hunit_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      PseudoEuclidean.IsBilinUnitNormalAt η x N p.1 p.2 := by
    filter_upwards [hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hC_nhds] with
      p hfr hxs hxt hpC
    exact isBilinUnitNormalAt_nullSurface hfr hxs hxt hε hpC
  have hC_prod : (fun p : ℝ × ℝ ↦ C p.1 p.2) (s, t) ≠ 0 := hC
  have hdBC : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ B p.1 p.2 / C p.1 p.2) (s, t) :=
    (hS.2.2.2.2.1.div hS.2.2.2.2.2.1 hC_prod).differentiableAt one_ne_zero
  have hN1 : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ (B p.1 p.2 / C p.1 p.2) • tVec p.1 p.2 - nVec p.1 p.2) (s, t) :=
    (hdBC.smul hS.2.1).sub hS.2.2.1
  have hN_diff : DifferentiableAt ℝ (Function.uncurry N) (s, t) := hN1.const_smul ε
  have hNN := nullSurfaceNormal_inner_self (B := B) (C := C)
    hS.2.2.2.2.2.2.1.self_of_nhds hε
  have ⟨hmul, hmat, hK, hH⟩ := PseudoEuclidean.weingarten_curvature_relations hη hS.1 hN_diff
    hunit_nhds hNN (hS.isBilinSurfaceRegularAt_iff.mpr hC) (paramVec_nullSurfaceNormal hS hC)
  have hW_tr : PseudoEuclidean.bilinWeingartenMeanCurvature W =
      (ε / 2) * (deriv (fun y ↦ B y t / C y t) s -
        (κ s t / C s t) * A s t - τ s t + g s t / C s t) := by
    rw [PseudoEuclidean.bilinWeingartenMeanCurvature_def, Matrix.trace_fin_two,
      show W 0 0 = ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t)
        from rfl,
      show W 1 1 = ε * (g s t / C s t) from rfl]
    ring
  have hW_det : W.det = (g s t / C s t) * (deriv (fun y ↦ B y t / C y t) s - τ s t) -
      (κ s t / C s t) * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t - h s t) := by
    rw [Matrix.det_fin_two,
      show W 0 0 = ε * (deriv (fun y ↦ B y t / C y t) s - (κ s t / C s t) * A s t - τ s t)
        from rfl,
      show W 0 1 = ε * (κ s t / C s t) from rfl,
      show W 1 0 = ε * (deriv (fun r ↦ B s r / C s r) t + (B s t / C s t) * f s t -
        (g s t / C s t) * A s t - h s t) from rfl,
      show W 1 1 = ε * (g s t / C s t) from rfl]
    calc _ = ε ^ 2 * ((g s t / C s t) * (deriv (fun y ↦ B y t / C y t) s - τ s t) -
          (κ s t / C s t) * (deriv (fun r ↦ B s r / C s r) t +
            (B s t / C s t) * f s t - h s t)) := by ring
      _ = _ := by rw [hε, one_mul]
  exact ⟨hmul, hmat, hK.symm, hH, hW_tr, hK.symm.trans hW_det⟩

/-- Derivative form of the mean and Gauss curvature formulas (eqs. (282)–(283)) when `κ ≠ 0`
near `(s, t)`. -/
theorem nullSurface_curvatures_deriv {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : η.toBilinForm.IsSymm)
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (hκ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), κ p.1 p.2 ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ τ f g h A B C s t
    PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ s t + g s t / C s t) ∧
      -PseudoEuclidean.bilinMeanCurvature η x N s t =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ s t + g s t / C s t) ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t =
        (g s t / C s t) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s - τ s t) -
        (κ s t / C s t) * (deriv (fun r ↦ deriv (fun z ↦ C z r) s / (κ s r * C s r)) t +
          (deriv (fun y ↦ C y t) s / (κ s t * C s t)) * f s t - h s t) := by
  have ⟨_, _, _, hH_eq, hW_tr, hK_eq⟩ := nullSurface_weingarten_and_curvatures hη hS hε hC
  rw [hS.deriv_B_div_C_s (slice_s_ev hκ)] at hW_tr hK_eq
  rw [hS.deriv_B_div_C_t (slice_t_ev hκ), hS.solve_B_eq hκ.self_of_nhds, div_div] at hK_eq
  exact ⟨hW_tr, hH_eq.symm.trans hW_tr, hK_eq⟩

/-- **Erratum #3a (Sec. 4, eq. (271))**: The paper prints `N_{,a} = +h_{ac} g^{ce} x_{,e}`
without the minus sign. Whenever `κ ≠ 0`, both `W = +h * g⁻¹` and
`N_{,a} = (h * g⁻¹)_{ae} x_{,e}` fail. -/
theorem erratum_sec4_weingarten_sign {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : η.toBilinForm.IsSymm)
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (hκ : κ s t ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ τ f g h A B C s t
    let hmat := PseudoEuclidean.bilinSecondFundForm η x N s t
    let ginv := (PseudoEuclidean.bilinFirstFundForm η x s t)⁻¹
    W ≠ hmat * ginv ∧
      ¬ (∀ a : Fin 2, PseudoEuclidean.paramVec N s t a =
        ∑ e : Fin 2, (hmat * ginv) a e • PseudoEuclidean.paramVec x s t e) := by
  intro N W hmat ginv
  have hp0 := paramVec0_eq hS.2.2.2.2.2.2.2.1.self_of_nhds
  have hp1 := paramVec1_eq hS.2.2.2.2.2.2.2.2.1.self_of_nhds
  obtain ⟨h00, _, _, h10_fr, _, _, h20_fr, _, _⟩ :=
    frame_inner_entries hS.2.2.2.2.2.2.1.self_of_nhds
  have ⟨_, hW_eq, _, _, _, _⟩ := nullSurface_weingarten_and_curvatures hη hS hε hC
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε; norm_num at hε
  have h01_ne : W 0 1 ≠ (hmat * ginv) 0 1 := by
    have hc := congrFun (congrFun hW_eq 0) 1
    rw [Matrix.neg_mul, Matrix.neg_apply] at hc
    intro heq
    have hzero : W 0 1 = 0 := by linarith
    rw [show W 0 1 = ε * (κ s t / C s t) from rfl] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h1
    · exact hε0 h1
    · rcases div_eq_zero_iff.mp h1 with h2 | h2 <;> [exact hκ h2; exact hC h2]
  refine ⟨fun hW ↦ h01_ne (by rw [hW]), fun hvec ↦ h01_ne ?_⟩
  have h0 := hvec 0
  rw [paramVec_nullSurfaceNormal hS hC 0, Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1] at h0
  have h_inner := congrArg (fun v ↦ η v (tVec s t)) h0
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h10_fr, h20_fr,
    mul_zero, mul_one, zero_add] at h_inner
  exact mul_right_cancel₀ hC h_inner

/-- **Erratum #3b (Sec. 4, eq. (282))**: Eq. (282) equates `+(1/2) g^{ab} h_{ab}` with
`(ε/2)[(C_s/(κ C))_s - (κ/C) A - τ + g/C] = -(1/2) g^{ab} h_{ab}`, failing whenever `H ≠ 0`. -/
theorem erratum_sec4_meanCurvature_sign {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : η.toBilinForm.IsSymm)
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ f g h A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ f g h A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (hκ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), κ p.1 p.2 ≠ 0)
    (hH : PseudoEuclidean.bilinMeanCurvature η x (nullSurfaceNormal ε B C tVec nVec) s t ≠ 0) :
    PseudoEuclidean.bilinMeanCurvature η x (nullSurfaceNormal ε B C tVec nVec) s t ≠
      (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
        (κ s t / C s t) * A s t - τ s t + g s t / C s t) := by
  have ⟨_, hneg, _⟩ := nullSurface_curvatures_deriv hη hS hε hC hκ
  rw [← hneg]; intro heq; exact hH (by linarith)

private lemma antiDiagContBilin3_isSymm :
    (PseudoEuclidean.antiDiagContBilin 3).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simpa [PseudoEuclidean.antiDiagContBilin_toBilinForm] using
      (PseudoEuclidean.isSymm_antiDiagBilin 3).eq u v⟩

private noncomputable def polyX (c s t : ℝ) : Fin 3 → ℝ :=
  ![s + c * t, (s + c * t) ^ 2 / 2 + t, -(s + c * t) ^ 3 / 6 - c * t ^ 2 / 2 + c * t]

private noncomputable def polyT (c s t : ℝ) : Fin 3 → ℝ :=
  ![1, s + c * t, -(s + c * t) ^ 2 / 2]

private def polyN (c s t : ℝ) : Fin 3 → ℝ := ![0, 1, -(s + c * t)]

private def polyB (_ _ : ℝ) : Fin 3 → ℝ := ![0, 0, 1]

private lemma polyNullSurface_isMoving (c s0 t0 : ℝ) :
    IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      (polyX c) (polyT c) (polyN c) polyB (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ c) (fun _ _ ↦ 0) (fun _ _ ↦ c) (fun _ _ ↦ 1) (fun s _ ↦ s + c) s0 t0 := by
  have hU : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + c * p.2) :=
    contDiff_fst.add (contDiff_const.mul contDiff_snd)
  have hx_cd : ContDiffAt ℝ 2 (Function.uncurry (polyX c)) (s0, t0) :=
    (contDiff_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact hU
      · exact ((hU.pow 2).div_const 2).add contDiff_snd
      · exact (((hU.pow 3).neg.div_const 6).sub
          ((contDiff_const.mul (contDiff_snd.pow 2)).div_const 2)).add
          (contDiff_const.mul contDiff_snd)).contDiffAt
  have hUd := hU.differentiable (by norm_num) (s0, t0)
  have ht_diff : DifferentiableAt ℝ (Function.uncurry (polyT c)) (s0, t0) :=
    differentiableAt_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact differentiableAt_const 1
      · exact hUd
      · exact ((hUd.pow 2).neg).mul_const (2⁻¹ : ℝ)
  have hn_diff : DifferentiableAt ℝ (Function.uncurry (polyN c)) (s0, t0) :=
    differentiableAt_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact differentiableAt_const 0
      · exact differentiableAt_const 1
      · exact hUd.neg
  have hls (s t : ℝ) : HasDerivAt (fun y ↦ y + c * t) 1 s := by
    simpa using (hasDerivAt_id' s).add_const (c * t)
  have hlt (s t : ℝ) : HasDerivAt (fun r ↦ s + c * r) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add s
  have hfd (u : ℝ) : HasDerivAt (fun z ↦ (![1, z, -z ^ 2 / 2] : Fin 3 → ℝ))
      ![0, 1, -u] u := hasDerivAt_pi.mpr fun k ↦ by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact hasDerivAt_const u 1
    · exact hasDerivAt_id' u
    · exact ((hasDerivAt_pow 2 u).fun_neg.div_const 2).congr_deriv (by simp; ring)
  have hnd (u : ℝ) : HasDerivAt (fun z ↦ (![0, 1, -z] : Fin 3 → ℝ)) ![0, 0, -1] u :=
    hasDerivAt_pi.mpr fun k ↦ by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      · exact hasDerivAt_const u 0
      · exact hasDerivAt_const u 1
      · simpa using (hasDerivAt_id' u).fun_neg
  refine ⟨hx_cd, ht_diff, hn_diff, contDiffAt_const, contDiffAt_const,
    (contDiff_fst.add contDiff_const).contDiffAt, ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_isSymm.eq a b)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp [polyT, polyN, polyB]
      rw [← PseudoEuclidean.antiDiagInner_def, PseudoEuclidean.antiDiagInner_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)
  · refine Filter.Eventually.of_forall fun p ↦ hasDerivAt_pi.mpr fun k ↦ ?_
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact hls p.1 p.2
    · exact (((hls p.1 p.2).fun_pow 2).div_const 2 |>.add_const p.2).congr_deriv (by simp [polyT])
    · exact (((((hls p.1 p.2).fun_pow 3).fun_neg.div_const 6).sub_const _).add_const
        _).congr_deriv (by simp [polyT]; ring)
  · refine Filter.Eventually.of_forall fun p ↦ hasDerivAt_pi.mpr fun k ↦ ?_
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · dsimp [polyX, polyT, polyN, polyB]; exact (hlt p.1 p.2).congr_deriv (by ring)
    · exact ((((hlt p.1 p.2).fun_pow 2).div_const 2).add (hasDerivAt_id' p.2)).congr_deriv
        (by simp [polyT, polyN, polyB]; ring)
    · exact (((((hlt p.1 p.2).fun_pow 3).fun_neg.div_const 6).sub
        (((hasDerivAt_pow 2 p.2).const_mul c).div_const 2)).add
        ((hasDerivAt_id' p.2).const_mul c)).congr_deriv (by simp [polyT, polyN, polyB]; ring)
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hasDerivAt_darbouxFrame3_frenet_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [polyT, polyN]
      refine ((hfd (p.1 + c * p.2)).scomp p.1 (hls p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · dsimp [polyT, polyN, polyB]
      refine ((hnd (p.1 + c * p.2)).scomp p.1 (hls p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · refine hasDerivAt_pi.mpr fun k ↦ ?_
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals simpa [polyN, polyB] using hasDerivAt_const p.1 _
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hasDerivAt_darbouxFrame3_movingTime_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [polyT, polyN]
      refine ((hfd (p.1 + c * p.2)).scomp p.2 (hlt p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · dsimp [polyT, polyN, polyB]
      refine ((hnd (p.1 + c * p.2)).scomp p.2 (hlt p.1 p.2)).congr_deriv ?_
      ext k; fin_cases k <;> simp
    · refine hasDerivAt_pi.mpr fun k ↦ ?_
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      all_goals simpa [polyN, polyB] using hasDerivAt_const p.2 _

/-- Joint regular non-vacuity witness for Section 4 (`c = 1` polynomial surface at `(0, 0)`):
`C = 1 ≠ 0`, `κ = 1 ≠ 0`, `IsBilinSurfaceRegularAt`, `IsBilinUnitNormalAt`, `B(N, N) = 1`,
`K = -1 ≠ 0`, `H = 1/2 ≠ 0`, and `H_W = -1/2`. -/
theorem exists_regular_nullSurface_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ κ 0 0 ≠ 0 ∧ (∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), κ p.1 p.2 ≠ 0) ∧
      PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x 0 0 ∧
      PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 ∧
      PseudoEuclidean.antiDiagContBilin 3 (nullSurfaceNormal 1 B C tVec nVec 0 0)
        (nullSurfaceNormal 1 B C tVec nVec 0 0) = 1 ∧
      PseudoEuclidean.bilinGaussCurvature (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 = -1 ∧
      PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 = 1 / 2 ∧
      PseudoEuclidean.bilinWeingartenMeanCurvature
        (nullSurfaceWeingarten 1 κ τ f g h A B C 0 0) = -1 / 2 := by
  have hS := polyNullSurface_isMoving 1 0 0
  have hC0 : (fun s _ : ℝ ↦ s + 1) 0 0 ≠ 0 := by norm_num
  have ⟨_, _, _, hH_eq, hW_tr, hK_det⟩ :=
    nullSurface_weingarten_and_curvatures antiDiagContBilin3_isSymm hS (one_pow 2) hC0
  have hd_s : deriv (fun y : ℝ ↦ (1 : ℝ) / (y + 1)) 0 = -1 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).add_const 1
    simp_rw [one_div]
    exact ((h1.inv (by norm_num)).congr_deriv (by norm_num)).deriv
  have hd_t : deriv (fun _ : ℝ ↦ (1 : ℝ) / ((0 : ℝ) + 1)) 0 = 0 := deriv_const _ _
  have hW_val : PseudoEuclidean.bilinWeingartenMeanCurvature
      (nullSurfaceWeingarten 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun s _ ↦ s + 1) 0 0) = -1 / 2 := by
    rw [hW_tr, hd_s]; norm_num
  have hH_val : PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3)
      (polyX 1) (nullSurfaceNormal 1 (fun _ _ ↦ 1) (fun s _ ↦ s + 1) (polyT 1) (polyN 1))
      0 0 = 1 / 2 := by linarith [hH_eq, hW_val]
  have hK_val : PseudoEuclidean.bilinGaussCurvature (PseudoEuclidean.antiDiagContBilin 3)
      (polyX 1) (nullSurfaceNormal 1 (fun _ _ ↦ 1) (fun s _ ↦ s + 1) (polyT 1) (polyN 1))
      0 0 = -1 := by rw [hK_det, hd_s, hd_t]; norm_num
  exact ⟨polyX 1, polyT 1, polyN 1, polyB, _, _, _, _, _, _, _, _, hS, hC0, one_ne_zero,
    Filter.Eventually.of_forall fun _ ↦ one_ne_zero, hS.isBilinSurfaceRegularAt_iff.mpr hC0,
    hS.isBilinUnitNormalAt (one_pow 2) hC0,
    nullSurfaceNormal_inner_self hS.2.2.2.2.2.2.1.self_of_nhds (one_pow 2),
    hK_val, hH_val, hW_val⟩

/-- Concrete polynomial counterexample realizing both parts of **Erratum #3** simultaneously. -/
theorem erratum_sec4_concrete_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C 0 0 ∧
      C 0 0 ≠ 0 ∧ κ 0 0 ≠ 0 ∧
      PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 ≠ 0 ∧
      nullSurfaceWeingarten 1 κ τ f g h A B C 0 0 ≠
        PseudoEuclidean.bilinSecondFundForm (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) 0 0 *
          (PseudoEuclidean.bilinFirstFundForm (PseudoEuclidean.antiDiagContBilin 3) x 0 0)⁻¹ ∧
      PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 0 0 ≠
        (1 / 2 : ℝ) * (deriv (fun y ↦ deriv (fun z ↦ C z 0) y / (κ y 0 * C y 0)) 0 -
          (κ 0 0 / C 0 0) * A 0 0 - τ 0 0 + g 0 0 / C 0 0) := by
  rcases exists_regular_nullSurface_witness with
    ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, A, B, C, hS, hC0, hκ0, hκ_nhds, _, _, _, _, hH_val, _⟩
  have hH_ne : PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3) x
      (nullSurfaceNormal 1 B C tVec nVec) 0 0 ≠ 0 := by rw [hH_val]; norm_num
  have ⟨hW_ne, _⟩ := erratum_sec4_weingarten_sign antiDiagContBilin3_isSymm hS (one_pow 2) hC0 hκ0
  exact ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, A, B, C, hS, hC0, hκ0, hH_ne, hW_ne,
    erratum_sec4_meanCurvature_sign antiDiagContBilin3_isSymm hS (one_pow 2) hC0 hκ_nhds hH_ne⟩

end SecondFundFormAndCurvatures

/-! ### 4. NLS-System Surfaces (Section 5) -/

section NlsSurfaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Section 5 specialization (eqs. (295)–(299))**: With `g = κ_s`, `h = -τ_s`, and `f = -κ τ`,
the third zero-curvature equation `f_s = κ h - τ g` holds identically, so `IsZeroCurvatureAt` is
equivalent to the NLS system `κ_t = κ_{ss} - κ² τ`, `τ_t = -τ_{ss} + τ² κ`. -/
theorem nlsSpecialization_zeroCurvature_iff {κ τ : ℝ → ℝ → ℝ} {s t : ℝ}
    (hκt : DifferentiableAt ℝ (fun r ↦ κ s r) t)
    (hτt : DifferentiableAt ℝ (fun r ↦ τ s r) t)
    (hκs : DifferentiableAt ℝ (fun y ↦ κ y t) s)
    (hτs : DifferentiableAt ℝ (fun y ↦ τ y t) s)
    (hκss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ κ z t) y) s)
    (hτss : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ τ z t) y) s) :
    Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
      (fun y r ↦ movingTimeMat (-(κ y r * τ y r)) (deriv (fun z ↦ κ z r) y)
        (-(deriv (fun z ↦ τ z r) y))) s t ↔
      deriv (fun r ↦ κ s r) t = deriv (fun y ↦ deriv (fun z ↦ κ z t) y) s -
        κ s t ^ 2 * τ s t ∧
      deriv (fun r ↦ τ s r) t = -deriv (fun y ↦ deriv (fun z ↦ τ z t) y) s +
        τ s t ^ 2 * κ s t := by
  rw [isZeroCurvatureAt_darboux3_iff hκt hτt (hκs.mul hτs).neg hκss hτss.neg]
  have hf_deriv : deriv (fun y ↦ -(κ y t * τ y t)) s =
      κ s t * -(deriv (fun z ↦ τ z t) s) - τ s t * deriv (fun z ↦ κ z t) s := by
    simpa [Pi.neg_def] using (hκs.hasDerivAt.mul hτs.hasDerivAt).neg.deriv.trans (by ring)
  rw [hf_deriv, deriv.fun_neg]
  exact ⟨fun ⟨hk, ht, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hk, ht⟩ ↦ ⟨by linarith, by linarith, rfl⟩⟩

/-- Repaired NLS coefficient equations (302): `B = C_s / κ` and
`A = (τ C - (C_s / κ)_s + κ_s) / κ`. -/
theorem IsMovingNullSurfaceAt.nls_A_B_eq {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ (fun y r ↦ -(κ y r * τ y r))
      (fun y r ↦ deriv (fun z ↦ κ z r) y) (fun y r ↦ -(deriv (fun z ↦ τ z r) y)) A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    B s t = deriv (fun y ↦ C y t) s / κ s t ∧
      A s t = (τ s t * C s t - deriv (fun y ↦ deriv (fun z ↦ C z t) y / κ y t) s +
        deriv (fun y ↦ κ y t) s) / κ s t :=
  ⟨hS.solve_B_eq hκ.self_of_nhds, hS.solve_A_eq hκ⟩

/-- NLS compatibility PDE for `C` (eq. (306)). -/
theorem IsMovingNullSurfaceAt.nls_c_pde {η : V →L[ℝ] V →L[ℝ] ℝ}
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ A B C : ℝ → ℝ → ℝ} {s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ (fun y r ↦ -(κ y r * τ y r))
      (fun y r ↦ deriv (fun z ↦ κ z r) y) (fun y r ↦ -(deriv (fun z ↦ τ z r) y)) A B C s t)
    (hκ : ∀ᶠ y in 𝓝 s, κ y t ≠ 0) :
    deriv (fun y ↦ (τ y t / κ y t) * C y t -
        (1 / κ y t) * deriv (fun z ↦ deriv (fun w ↦ C w t) z / κ z t) y +
        deriv (fun z ↦ κ z t) y / κ y t) s +
      (τ s t / κ s t) * deriv (fun y ↦ C y t) s = -(κ s t * τ s t) :=
  hS.c_pde hκ

/-- NLS mean and Gauss curvatures (eqs. (310)–(311)) deduced directly from Section 4. -/
theorem IsMovingNullSurfaceAt.nls_curvatures {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : η.toBilinForm.IsSymm)
    {x tVec nVec bVec : ℝ → ℝ → V} {κ τ A B C : ℝ → ℝ → ℝ} {ε s t : ℝ}
    (hS : IsMovingNullSurfaceAt η x tVec nVec bVec κ τ (fun y r ↦ -(κ y r * τ y r))
      (fun y r ↦ deriv (fun z ↦ κ z r) y) (fun y r ↦ -(deriv (fun z ↦ τ z r) y)) A B C s t)
    (hε : ε ^ 2 = 1) (hC : C s t ≠ 0) (hκ : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), κ p.1 p.2 ≠ 0) :
    let N := nullSurfaceNormal ε B C tVec nVec
    let W := nullSurfaceWeingarten ε κ τ (fun y r ↦ -(κ y r * τ y r))
      (fun y r ↦ deriv (fun z ↦ κ z r) y) (fun y r ↦ -(deriv (fun z ↦ τ z r) y)) A B C s t
    PseudoEuclidean.bilinWeingartenMeanCurvature W =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ s t + deriv (fun y ↦ κ y t) s / C s t) ∧
      -PseudoEuclidean.bilinMeanCurvature η x N s t =
        (ε / 2) * (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s -
          (κ s t / C s t) * A s t - τ s t + deriv (fun y ↦ κ y t) s / C s t) ∧
      PseudoEuclidean.bilinGaussCurvature η x N s t =
        (deriv (fun y ↦ κ y t) s / C s t) *
          (deriv (fun y ↦ deriv (fun z ↦ C z t) y / (κ y t * C y t)) s - τ s t) -
        (κ s t / C s t) *
          (deriv (fun r ↦ deriv (fun z ↦ C z r) s / (κ s r * C s r)) t -
            (deriv (fun y ↦ C y t) s / C s t) * τ s t + deriv (fun y ↦ τ y t) s) := by
  have ⟨hW_tr, hH_eq, hK_eq⟩ := nullSurface_curvatures_deriv hη hS hε hC hκ
  have hκ0 := hκ.self_of_nhds
  refine ⟨hW_tr, hH_eq, ?_⟩
  rw [hK_eq]; congr 1; congr 1; field_simp [hκ0, hC]; ring

/-- **Erratum #4 (Sec. 5, eq. (302))**: With `κ = 1, τ = 0, A = 0, B = 1, C(s, t) = s` on
`x(s, t) = ![s, s² / 2 + t, -s³ / 6]` at `(1, 0)`, the surface is a regular NLS-system surface,
the repaired `(C_s / κ)_s` formula equals `A = 0`, whereas `(C / κ)_s` gives `-1`. -/
theorem erratum_sec5_nls_A_misprint :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ A B C : ℝ → ℝ → ℝ),
      IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ (fun y r ↦ -(κ y r * τ y r))
        (fun y r ↦ deriv (fun z ↦ κ z r) y) (fun y r ↦ -(deriv (fun z ↦ τ z r) y)) A B C 1 0 ∧
      Matrix.IsZeroCurvatureAt (fun y r ↦ darbouxLambda3 (κ y r) (τ y r))
        (fun y r ↦ movingTimeMat (-(κ y r * τ y r)) (deriv (fun z ↦ κ z r) y)
          (-(deriv (fun z ↦ τ z r) y))) 1 0 ∧
      C 1 0 ≠ 0 ∧ κ 1 0 ≠ 0 ∧
      PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x 1 0 ∧
      PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
        (nullSurfaceNormal 1 B C tVec nVec) 1 0 ∧
      A 1 0 = (τ 1 0 * C 1 0 - deriv (fun y ↦ deriv (fun z ↦ C z 0) y / κ y 0) 1 +
        deriv (fun y ↦ κ y 0) 1) / κ 1 0 ∧
      A 1 0 ≠ (τ 1 0 * C 1 0 - deriv (fun y ↦ C y 0 / κ y 0) 1 +
        deriv (fun y ↦ κ y 0) 1) / κ 1 0 := by
  have hf_eq : (fun y r : ℝ ↦ -((1 : ℝ) * (0 : ℝ))) = fun _ _ ↦ (0 : ℝ) := by
    funext _ _; norm_num
  have hg_eq : (fun y r : ℝ ↦ deriv (fun _ : ℝ ↦ (1 : ℝ)) y) = fun _ _ ↦ (0 : ℝ) := by
    funext _ _; simp
  have hh_eq : (fun y r : ℝ ↦ -(deriv (fun _ : ℝ ↦ (0 : ℝ)) y)) = fun _ _ ↦ (0 : ℝ) := by
    funext _ _; simp
  have hS : IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3) (polyX 0) (polyT 0)
      (polyN 0) polyB (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun y r ↦ -((1 : ℝ) * 0))
      (fun y r ↦ deriv (fun _ ↦ (1 : ℝ)) y) (fun y r ↦ -(deriv (fun _ ↦ (0 : ℝ)) y))
      (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun s _ ↦ s + 0) 1 0 := by
    rw [hf_eq, hg_eq, hh_eq]; exact polyNullSurface_isMoving 0 1 0
  have hzc : Matrix.IsZeroCurvatureAt (fun _ _ : ℝ ↦ darbouxLambda3 1 0)
      (fun y r ↦ movingTimeMat (-(1 * 0)) (deriv (fun _ ↦ (1 : ℝ)) y)
        (-(deriv (fun _ ↦ (0 : ℝ)) y))) 1 0 := by
    rw [nlsSpecialization_zeroCurvature_iff (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const _) (by simp) (by simp)]
    simp
  have hC0 : (fun s _ : ℝ ↦ s + 0) 1 0 ≠ 0 := by norm_num
  have hA_rep := (hS.nls_A_B_eq (Filter.Eventually.of_forall fun _ ↦ one_ne_zero)).2
  have hA_mis : (0 : ℝ) ≠ (0 * (1 + 0) - deriv (fun y : ℝ ↦ (y + 0) / 1) 1 +
      deriv (fun _ : ℝ ↦ (1 : ℝ)) 1) / 1 := by
    have hdC : deriv (fun y : ℝ ↦ (y + 0) / 1) 1 = 1 := by
      simp [(hasDerivAt_id' (1 : ℝ)).deriv]
    rw [hdC]; norm_num
  exact ⟨polyX 0, polyT 0, polyN 0, polyB, _, _, _, _, _, hS, hzc, hC0, one_ne_zero,
    hS.isBilinSurfaceRegularAt_iff.mpr hC0, hS.isBilinUnitNormalAt (one_pow 2) hC0,
    hA_rep, hA_mis⟩

end NlsSurfaces

end Papers.arxiv_2401_12841
