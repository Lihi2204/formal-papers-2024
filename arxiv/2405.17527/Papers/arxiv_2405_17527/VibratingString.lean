module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen
   Wang, Mingsheng Long, "Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE
   Solvers", arXiv:2405.17527 (v5), https://arxiv.org/abs/2405.17527. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.Basic
public import PaperLib.Analysis.Calculus.PeriodicExtension.OddPeriodic
public import Papers.arxiv_2405_17527.WaveOperators

import Papers.arxiv_2405_17527.BoundaryReduction
import PaperLib.Analysis.PDE.Wave1D.Cone
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Solution of the Inhomogeneous Vibrating String IBVP

This module formalizes Section 3.1 (Eqs. (1a)–(1c)) and the analytical completion of Appendix F
(following Evans 2022) of Zhou et al. (2025):

* `IsVibratingStringSol`: classical $C^2([0, T] \times [0, L])$ solution predicate for the
  inhomogeneous Dirichlet IBVP (1a)–(1c).
* `IsUpperHalfWaveSol`: classical $C^2([0, T] \times \mathbb{R})$ solution predicate for the
  odd-periodically extended upper-half-plane Cauchy problem (Appendix F).
* `oddPeriodicForce` and `vibratingStringSol`: the odd $2L$-periodic forcing extension
  $F(\cdot, t)$ and explicit analytical solution $u(x, t) = (U_1 + U_2 + U_3)(x, t)$.
* `lemma_integral_on_Icc`: characteristic-splitting integral representation on
  $\mathbb{R} \times [0, T]$.
* `vibratingStringSol_isUpperHalfWaveSol`, `eqOn_upperHalfWaveSol_of_isUpperHalfWaveSol`,
  `vibratingStringSol_odd`, `vibratingStringSol_periodic`, `vibratingStringSol_int_mul_eq_zero`:
  upper-half-plane Cauchy existence/uniqueness, odd $2L$-periodicity, and lattice vanishing
  $U(k L, t) = 0$.
* `vibratingStringSol_isVibratingStringSol`, `eqOn_of_isVibratingStringSol`,
  `theorem_understanding`: existence, explicit integral representation, and uniqueness under the
  minimal compatibility conditions $a^2 \phi''(0) + f(0, 0) = a^2 \phi''(L) + f(L, 0) = 0$.
* `compatibility_of_isVibratingStringSol`, `vibratingString_nonvacuity_witness`, and
  `vibratingString_boundaryForcing_nonvacuity_witness`: necessity of all six compatibility
  conditions and closed-form witnesses (both homogeneous-endpoint and non-zero boundary forcing).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_17527

open Filter Function MeasureTheory PaperLib Set Topology
open scoped ContDiff Pointwise

/-! ### 1. Problem Predicates and Analytical Solution Formula -/

/-- Classical $C^2([0, T] \times [0, L])$ solution predicate for the inhomogeneous vibrating string
Dirichlet IBVP (1a)–(1c):
* $\partial_{tt} u - a^2 \partial_{xx} u = f(x, t)$ on $(0, L) \times (0, T)$,
* $u(0, t) = 0$ and $u(L, t) = 0$ for $t \in (0, T]$,
* $u(x, 0) = \phi(x)$ and $\partial_t u(x, 0) = \psi(x)$ for $x \in [0, L]$. -/
def IsVibratingStringSol (a L T : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc 0 L) ∧
    (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = f x t) ∧
    (∀ t ∈ Ioc 0 T, u 0 t = 0) ∧
    (∀ t ∈ Ioc 0 T, u L t = 0) ∧
    (∀ x ∈ Icc 0 L, u x 0 = φ x) ∧
    (∀ x ∈ Icc 0 L, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s) 0 x = ψ x)

/-- Definitional unfolding of `IsVibratingStringSol`. -/
theorem isVibratingStringSol_def (a L T : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ) :
    IsVibratingStringSol a L T φ ψ f u =
      (ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc 0 L) ∧
        (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
            a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = f x t) ∧
        (∀ t ∈ Ioc 0 T, u 0 t = 0) ∧
        (∀ t ∈ Ioc 0 T, u L t = 0) ∧
        (∀ x ∈ Icc 0 L, u x 0 = φ x) ∧
        (∀ x ∈ Icc 0 L, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s) 0 x = ψ x)) := by
  rfl

/-- Characterization of `IsVibratingStringSol`. -/
theorem isVibratingStringSol_iff {a L T : ℝ} {φ ψ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ} :
    IsVibratingStringSol a L T φ ψ f u ↔
      ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc 0 L) ∧
        (∀ x ∈ Ioo 0 L, ∀ t ∈ Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
            a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = f x t) ∧
        (∀ t ∈ Ioc 0 T, u 0 t = 0) ∧
        (∀ t ∈ Ioc 0 T, u L t = 0) ∧
        (∀ x ∈ Icc 0 L, u x 0 = φ x) ∧
        (∀ x ∈ Icc 0 L, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s) 0 x = ψ x) := by
  rfl

/-- Classical $C^2([0, T] \times \mathbb{R})$ solution predicate for the extended upper-half-plane
Cauchy problem (Appendix F):
$\partial_{tt} U - a^2 \partial_{xx} U = F(x, t)$ on $\mathbb{R} \times (0, T)$,
$U(x, 0) = \Phi(x)$, $\partial_t U(x, 0) = \Psi(x)$. -/
def IsUpperHalfWaveSol (a T : ℝ) (Φ Ψ : ℝ → ℝ) (F U : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (uncurry fun t x ↦ U x t) (Icc 0 T ×ˢ univ) ∧
    (∀ x : ℝ, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ U x r) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) x = F x t) ∧
    (∀ x : ℝ, U x 0 = Φ x) ∧
    (∀ x : ℝ, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ U y s) 0 x = Ψ x)

/-- Definitional unfolding of `IsUpperHalfWaveSol`. -/
theorem isUpperHalfWaveSol_def (a T : ℝ) (Φ Ψ : ℝ → ℝ) (F U : ℝ → ℝ → ℝ) :
    IsUpperHalfWaveSol a T Φ Ψ F U =
      (ContDiffOn ℝ 2 (uncurry fun t x ↦ U x t) (Icc 0 T ×ˢ univ) ∧
        (∀ x : ℝ, ∀ t ∈ Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ U x r) s) t -
            a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) x = F x t) ∧
        (∀ x : ℝ, U x 0 = Φ x) ∧
        (∀ x : ℝ, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ U y s) 0 x = Ψ x)) := by
  rfl

/-- Characterization of `IsUpperHalfWaveSol`. -/
theorem isUpperHalfWaveSol_iff {a T : ℝ} {Φ Ψ : ℝ → ℝ} {F U : ℝ → ℝ → ℝ} :
    IsUpperHalfWaveSol a T Φ Ψ F U ↔
      ContDiffOn ℝ 2 (uncurry fun t x ↦ U x t) (Icc 0 T ×ˢ univ) ∧
        (∀ x : ℝ, ∀ t ∈ Ioo 0 T,
          deriv (fun s ↦ deriv (fun r ↦ U x r) s) t -
            a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) x = F x t) ∧
        (∀ x : ℝ, U x 0 = Φ x) ∧
        (∀ x : ℝ, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ U y s) 0 x = Ψ x) := by
  rfl

/-- Odd $2L$-periodic spatial extension $F(x, t)$ of the forcing term $f(x, t)$ from
$[0, L]$. -/
def oddPeriodicForce (L : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  PeriodicExtension.oddPeriodicExtend L (fun ξ ↦ f ξ t) x

/-- Definitional equality for `oddPeriodicForce`. -/
theorem oddPeriodicForce_def (L : ℝ) (f : ℝ → ℝ → ℝ) :
    oddPeriodicForce L f = fun x t ↦ PeriodicExtension.oddPeriodicExtend L (fun ξ ↦ f ξ t) x := by
  rfl

/-- Pointwise evaluation of `oddPeriodicForce`. -/
@[simp]
theorem oddPeriodicForce_apply (L : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    oddPeriodicForce L f x t = PeriodicExtension.oddPeriodicExtend L (fun ξ ↦ f ξ t) x := by
  rfl

/-- Explicit analytical solution formula for the vibrating string IBVP (Appendix F), constructed
from the odd $2L$-periodic extensions $\Phi$, $\Psi$, $F$ of $\phi$, $\psi$, $f$. -/
def vibratingStringSol (a L : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  waveCauchySol a
    (PeriodicExtension.oddPeriodicExtend L φ)
    (PeriodicExtension.oddPeriodicExtend L ψ)
    (oddPeriodicForce L f) x t

/-- Definitional equality for `vibratingStringSol`. -/
theorem vibratingStringSol_def (a L : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    vibratingStringSol a L φ ψ f =
      waveCauchySol a
        (PeriodicExtension.oddPeriodicExtend L φ)
        (PeriodicExtension.oddPeriodicExtend L ψ)
        (oddPeriodicForce L f) := by
  rfl

/-- Pointwise evaluation of `vibratingStringSol`. -/
@[simp]
theorem vibratingStringSol_apply (a L : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    vibratingStringSol a L φ ψ f x t =
      waveCauchySol a
        (PeriodicExtension.oddPeriodicExtend L φ)
        (PeriodicExtension.oddPeriodicExtend L ψ)
        (oddPeriodicForce L f) x t := by
  rfl

/-- Explicit three-term integral expansion of `vibratingStringSol a L φ ψ f x t`
(Appendix F). -/
theorem vibratingStringSol_eq_formula (a L : ℝ) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    let Φ := PeriodicExtension.oddPeriodicExtend L φ
    let Ψ := PeriodicExtension.oddPeriodicExtend L ψ
    let F := oddPeriodicForce L f
    vibratingStringSol a L φ ψ f x t =
      (2 : ℝ)⁻¹ * (Φ (x + a * t) + Φ (x - a * t)) +
        (2 * a)⁻¹ * (∫ ξ in x - a * t..x + a * t, Ψ ξ) +
        (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..t,
          ∫ ξ in x - a * (t - τ)..x + a * (t - τ), F ξ τ := by
  simp only [vibratingStringSol_apply, waveCauchySol_apply, wavePosSol_apply, waveVelSolOp_apply,
    waveForceSol_eq_double_integral]

/-! ### 2. Odd Periodic Forcing Symmetry, Joint Continuity, and Spatial Derivative -/

/-- Any odd $(2L)$-periodic function on $\mathbb{R}$ vanishes at every integer multiple
$k L$ ($k \in \mathbb{Z}$). -/
theorem odd_periodic_int_mul_eq_zero {L : ℝ} {G : ℝ → ℝ}
    (hodd : Function.Odd G) (hper : Function.Periodic G (2 * L)) (k : ℤ) :
    G ((k : ℝ) * L) = 0 := by
  have hG0 : G 0 = 0 := by
    have h0 := hodd 0
    rw [neg_zero] at h0
    linarith
  have hGL : G L = 0 := by
    have h1 := hodd L
    have h2 := hper (-L)
    rw [show -L + 2 * L = L by ring] at h2
    linarith
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have harg : ((m + m : ℤ) : ℝ) * L = 0 + (m : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [harg, hper.int_mul m 0, hG0]
  · have harg : ((2 * m + 1 : ℤ) : ℝ) * L = L + (m : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [harg, hper.int_mul m L, hGL]

/-- Spatial oddness of `oddPeriodicForce L f · t` when `f 0 t = 0` and `f L t = 0`. -/
theorem oddPeriodicForce_odd {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf0 : f 0 t = 0) (hfL : f L t = 0) :
    Function.Odd (fun x ↦ oddPeriodicForce L f x t) :=
  PeriodicExtension.odd_oddPeriodicExtend hL hf0 hfL

/-- Spatial $(2L)$-periodicity of `oddPeriodicForce L f · t` when `L ≠ 0`. -/
theorem oddPeriodicForce_periodic {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    Function.Periodic (fun x ↦ oddPeriodicForce L f x t) (2 * L) :=
  PeriodicExtension.periodic_oddPeriodicExtend hL (fun ξ ↦ f ξ t)

/-- Agreement of `oddPeriodicForce L f · t` with `f · t` on `[0, L]` when `f L t = 0`. -/
theorem eqOn_oddPeriodicForce_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hfL : f L t = 0) :
    EqOn (fun x ↦ oddPeriodicForce L f x t) (fun x ↦ f x t) (Icc 0 L) :=
  PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hfL

/-- Joint continuity of `(t, x) ↦ oddPeriodicForce L f x t` on `Icc 0 T ×ˢ univ`. -/
theorem continuousOn_oddPeriodicForce {L T : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0) :
    ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t) (Icc 0 T ×ˢ univ) := by
  have hneg_piece : ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t)
      (Icc 0 T ×ˢ Icc (-L) 0) := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ -f (-p.2) p.1) (Icc 0 T ×ˢ Icc (-L) 0) := by
      refine (hf_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn ?_).neg
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht, by dsimp; linarith [hx.2], by dsimp; linarith [hx.1]⟩
    refine hcomp.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc hL (hf0 t ht) hx
  have hmid_piece : ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t)
      (Icc 0 T ×ˢ Icc 0 L) := by
    refine hf_cont.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact eqOn_oddPeriodicForce_Icc hL (hfL t ht) hx
  have hpos_piece : ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t)
      (Icc 0 T ×ˢ Icc L (2 * L)) := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ -f (2 * L - p.2) p.1)
        (Icc 0 T ×ˢ Icc L (2 * L)) := by
      refine (hf_cont.comp (continuous_fst.prodMk
        (continuous_const.sub continuous_snd)).continuousOn ?_).neg
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht, by dsimp; linarith [hx.2], by dsimp; linarith [hx.1]⟩
    refine hcomp.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact oddPeriodicExtend_eq_neg_reflect_Icc hL (hf0 t ht) (hfL t ht) hx
  have h_neg_L : ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t)
      (Icc 0 T ×ˢ Icc (-L) L) := by
    have hcl1 : IsClosed (Icc 0 T ×ˢ Icc (-L) 0) := isClosed_Icc.prod isClosed_Icc
    have hcl2 : IsClosed (Icc 0 T ×ˢ Icc 0 L) := isClosed_Icc.prod isClosed_Icc
    have hunion : (Icc 0 T ×ˢ Icc (-L) 0) ∪ (Icc 0 T ×ˢ Icc 0 L) = Icc 0 T ×ˢ Icc (-L) L := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by linarith) hL.le]
    rw [← hunion]
    exact hneg_piece.union_of_isClosed hmid_piece hcl1 hcl2
  have h_0_2L : ContinuousOn (uncurry fun t x ↦ oddPeriodicForce L f x t)
      (Icc 0 T ×ˢ Icc 0 (2 * L)) := by
    have hcl1 : IsClosed (Icc 0 T ×ˢ Icc 0 L) := isClosed_Icc.prod isClosed_Icc
    have hcl2 : IsClosed (Icc 0 T ×ˢ Icc L (2 * L)) := isClosed_Icc.prod isClosed_Icc
    have hunion : (Icc 0 T ×ˢ Icc 0 L) ∪ (Icc 0 T ×ˢ Icc L (2 * L)) =
        Icc 0 T ×ˢ Icc 0 (2 * L) := by
      rw [← prod_union, Icc_union_Icc_eq_Icc hL.le (by linarith)]
    rw [← hunion]
    exact hmid_piece.union_of_isClosed hpos_piece hcl1 hcl2
  exact continuousOn_Icc_periodic_param hL
    (fun t _ ↦ oddPeriodicForce_periodic hL.ne' f t) h_neg_L h_0_2L

/-- Spatial differentiability of `oddPeriodicForce L f · t` for every `t ∈ Icc 0 T`. -/
theorem differentiable_oddPeriodicForce {L T : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ}
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Differentiable ℝ (fun x ↦ oddPeriodicForce L f x t) :=
  (PeriodicExtension.contDiff_oddPeriodicExtend_one hL (hf_cd t ht) (hf0 t ht)
    (hfL t ht)).differentiable one_ne_zero

/-- Joint continuity of `(t, x) ↦ deriv (fun y ↦ oddPeriodicForce L f y t) x` on
`Icc 0 T ×ˢ univ`. -/
theorem continuousOn_deriv_oddPeriodicForce {L T : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ}
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0) :
    ContinuousOn (uncurry fun t x ↦ deriv (fun y ↦ oddPeriodicForce L f y t) x)
      (Icc 0 T ×ˢ univ) := by
  let DF : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun y ↦ oddPeriodicForce L f y t) x
  have hper : ∀ t ∈ Icc 0 T, Function.Periodic (DF t) (2 * L) := fun t _ x ↦ by
    have hcomp : (fun y ↦ oddPeriodicForce L f (y + 2 * L) t) =
        fun y ↦ oddPeriodicForce L f y t :=
      funext fun y ↦ oddPeriodicForce_periodic hL.ne' f t y
    dsimp [DF]
    rw [← deriv_comp_add_const (fun y ↦ oddPeriodicForce L f y t) (2 * L) x]
    change deriv (fun y ↦ oddPeriodicForce L f (y + 2 * L) t) x = _
    rw [hcomp]
  have hneg_piece : ContinuousOn (uncurry DF) (Icc 0 T ×ˢ Icc (-L) 0) := by
    have hcomp : ContinuousOn
        (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ f y p.1) (Icc 0 L) (-p.2))
        (Icc 0 T ×ˢ Icc (-L) 0) := by
      refine hfx_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht, by dsimp; linarith [hx.2], by dsimp; linarith [hx.1]⟩
    refine hcomp.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact deriv_oddPeriodicExtend_neg_Icc hL (hf_cd t ht) (hf0 t ht) (hfL t ht) hx
  have hmid_piece : ContinuousOn (uncurry DF) (Icc 0 T ×ˢ Icc 0 L) := by
    refine hfx_cont.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact deriv_oddPeriodicExtend_Icc hL (hf_cd t ht) (hf0 t ht) (hfL t ht) hx
  have hpos_piece : ContinuousOn (uncurry DF) (Icc 0 T ×ˢ Icc L (2 * L)) := by
    have hcomp : ContinuousOn
        (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ f y p.1) (Icc 0 L) (2 * L - p.2))
        (Icc 0 T ×ˢ Icc L (2 * L)) := by
      refine hfx_cont.comp (continuous_fst.prodMk
        (continuous_const.sub continuous_snd)).continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht, by dsimp; linarith [hx.2], by dsimp; linarith [hx.1]⟩
    refine hcomp.congr ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact deriv_oddPeriodicExtend_Icc_right hL (hf_cd t ht) (hf0 t ht) (hfL t ht) hx
  have h_neg_L : ContinuousOn (uncurry DF) (Icc 0 T ×ˢ Icc (-L) L) := by
    have hcl1 : IsClosed (Icc 0 T ×ˢ Icc (-L) 0) := isClosed_Icc.prod isClosed_Icc
    have hcl2 : IsClosed (Icc 0 T ×ˢ Icc 0 L) := isClosed_Icc.prod isClosed_Icc
    have hunion : (Icc 0 T ×ˢ Icc (-L) 0) ∪ (Icc 0 T ×ˢ Icc 0 L) = Icc 0 T ×ˢ Icc (-L) L := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by linarith) hL.le]
    rw [← hunion]
    exact hneg_piece.union_of_isClosed hmid_piece hcl1 hcl2
  have h_0_2L : ContinuousOn (uncurry DF) (Icc 0 T ×ˢ Icc 0 (2 * L)) := by
    have hcl1 : IsClosed (Icc 0 T ×ˢ Icc 0 L) := isClosed_Icc.prod isClosed_Icc
    have hcl2 : IsClosed (Icc 0 T ×ˢ Icc L (2 * L)) := isClosed_Icc.prod isClosed_Icc
    have hunion : (Icc 0 T ×ˢ Icc 0 L) ∪ (Icc 0 T ×ˢ Icc L (2 * L)) =
        Icc 0 T ×ˢ Icc 0 (2 * L) := by
      rw [← prod_union, Icc_union_Icc_eq_Icc hL.le (by linarith)]
    rw [← hunion]
    exact hmid_piece.union_of_isClosed hpos_piece hcl1 hcl2
  exact continuousOn_Icc_periodic_param hL hper h_neg_L h_0_2L

/-! ### 3. PDE Bridge, Upper-Half-Plane Cauchy Problem, and IBVP Reduction -/

/-- **Characteristic-splitting representation on $\mathbb{R} \times [0, T]$** (Appendix F): any
$C^2([0, T] \times \mathbb{R})$ solution $U$ of $\partial_{tt} U - a^2 \partial_{xx} U = 0$ on
$\mathbb{R} \times (0, T)$ ($a \neq 0$, $T > 0$) with $U(x, 0) = 0$ and
$\partial_t U(x, 0) = \Psi(x)$ ($\Psi \in C^1(\mathbb{R})$) equals $S_\Psi(x, t)$. -/
theorem lemma_integral_on_Icc {a T : ℝ} (hT : 0 < T) (ha : a ≠ 0) {U : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ 1 Ψ)
    (hU : ContDiffOn ℝ 2 (uncurry fun t x ↦ U x t) (Icc 0 T ×ˢ univ))
    (hpde : ∀ x : ℝ, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ U x r) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ U z t) y) x = 0)
    (h0 : ∀ x : ℝ, U x 0 = 0)
    (h1 : ∀ x : ℝ, Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ U y s) 0 x = Ψ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    U x t = waveVelSolOp a Ψ x t := by
  let X_A : ℝ := x - |a| * T - 1
  let X_B : ℝ := x + |a| * T + 1
  have hAB : X_A < X_B := by
    have : 0 ≤ |a| * T := mul_nonneg (abs_nonneg a) hT.le
    linarith
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have hsol_U : Wave1D.IsWave1DSolOn |a| (Icc 0 T) (Icc X_A X_B) (fun s y ↦ U y s) :=
    (isWave1DSolOn_abs_iff a (Icc 0 T) (Icc X_A X_B) (fun s y ↦ U y s)).mpr
      (isWave1DSolOn_Icc_of_open_hom hT hAB (hU.mono (prod_mono Subset.rfl (subset_univ _)))
        (fun y _ s hs ↦ hpde y s hs))
  have hsol_S : Wave1D.IsWave1DSolOn |a| (Icc 0 T) (Icc X_A X_B)
      (fun s y ↦ waveVelSolOp a Ψ y s) :=
    (isWave1DSolOn_abs_iff a (Icc 0 T) (Icc X_A X_B) _).mpr
      (isWave1DSolOn_waveVelSolOp a hΨ hI hΩ)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hconeL : X_A + |a| * (t - 0) ≤ x := by
    have : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
    dsimp [X_A]
    linarith
  have hconeR : x + |a| * (t - 0) ≤ X_B := by
    have : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
    dsimp [X_B]
    linarith
  have hx_mem : x ∈ Icc X_A X_B := by
    have : 0 ≤ |a| * T := mul_nonneg (abs_nonneg a) hT.le
    exact ⟨by dsimp [X_A]; linarith, by dsimp [X_B]; linarith⟩
  exact Wave1D.eqOn_interiorCone_of_isWave1DSolOn (abs_nonneg a) hT.le hAB hsol_U hsol_S
    (fun y _ ↦ by rw [h0 y, waveVelSolOp_time_zero])
    (fun y _ ↦ by rw [h1 y, timeDerivWithin_waveVelSolOp_time_zero ha hΨ.continuous hI h0_mem y])
    ht hx_mem hconeL hconeR

/-- **Extended upper-half-plane Cauchy existence** (Appendix F): under
endpoint compatibility and classical regularity, `vibratingStringSol a L φ ψ f` satisfies
`IsUpperHalfWaveSol` with $\Phi = \mathcal{O}_L \phi$, $\Psi = \mathcal{O}_L \psi$, and
$F = \mathrm{oddPeriodicForce}\,L\,f$. -/
theorem vibratingStringSol_isUpperHalfWaveSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : a ≠ 0) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hφ0'' : iteratedDerivWithin 2 φ (Icc 0 L) 0 = 0)
    (hφL'' : iteratedDerivWithin 2 φ (Icc 0 L) L = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 L)) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0) :
    IsUpperHalfWaveSol a T
      (PeriodicExtension.oddPeriodicExtend L φ)
      (PeriodicExtension.oddPeriodicExtend L ψ)
      (oddPeriodicForce L f)
      (vibratingStringSol a L φ ψ f) := by
  have hΦ : ContDiff ℝ 2 (PeriodicExtension.oddPeriodicExtend L φ) :=
    PeriodicExtension.contDiff_oddPeriodicExtend_two hL hφ hφ0 hφL hφ0'' hφL''
  have hΨ : ContDiff ℝ 1 (PeriodicExtension.oddPeriodicExtend L ψ) :=
    PeriodicExtension.contDiff_oddPeriodicExtend_one hL hψ hψ0 hψL
  have hF_cont := continuousOn_oddPeriodicForce hL hf_cont hf0 hfL
  have hFx_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ oddPeriodicForce L f x t) :=
    fun t ht ↦ differentiable_oddPeriodicForce hL hf_cd hf0 hfL ht
  have hFx_cont := continuousOn_deriv_oddPeriodicForce hL hf_cd hfx_cont hf0 hfL
  refine ⟨waveCauchySol_contDiffOn hT hΦ hΨ hF_cont hFx_diff hFx_cont, ?_, ?_, ?_⟩
  · intro x t ht
    exact waveCauchySol_pde_open ha hΦ hΨ hF_cont hFx_diff hFx_cont ht x
  · intro x
    exact waveCauchySol_time_zero a _ _ _ x
  · intro x
    exact waveCauchySol_deriv_time_zero hT ha hΦ hΨ hF_cont hFx_diff hFx_cont x

/-- **Upper-half-plane Cauchy uniqueness**: any two solutions of `IsUpperHalfWaveSol a T Φ Ψ F`
coincide on $\mathbb{R} \times [0, T]$. -/
theorem eqOn_upperHalfWaveSol_of_isUpperHalfWaveSol {a T : ℝ} (hT : 0 < T)
    {Φ Ψ : ℝ → ℝ} {F U V : ℝ → ℝ → ℝ}
    (hU : IsUpperHalfWaveSol a T Φ Ψ F U) (hV : IsUpperHalfWaveSol a T Φ Ψ F V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    U x t = V x t := by
  let X_A : ℝ := x - |a| * T - 1
  let X_B : ℝ := x + |a| * T + 1
  have hAB : X_A < X_B := by
    have : 0 ≤ |a| * T := mul_nonneg (abs_nonneg a) hT.le
    linarith
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have hsub : Icc 0 T ×ˢ Icc X_A X_B ⊆ Icc 0 T ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hU_cd : ContDiffOn ℝ 2 (uncurry fun s y ↦ U y s) (Icc 0 T ×ˢ Icc X_A X_B) :=
    hU.1.mono hsub
  have hV_cd : ContDiffOn ℝ 2 (uncurry fun s y ↦ V y s) (Icc 0 T ×ˢ Icc X_A X_B) :=
    hV.1.mono hsub
  have hW_cd : ContDiffOn ℝ 2 (uncurry fun s y ↦ U y s - V y s) (Icc 0 T ×ˢ Icc X_A X_B) :=
    hU_cd.sub hV_cd
  have hW_pde : ∀ y ∈ Ioo X_A X_B, ∀ s ∈ Ioo 0 T,
      deriv (fun r ↦ deriv (fun q ↦ U y q - V y q) r) s -
        a ^ 2 * deriv (fun z ↦ deriv (fun w ↦ U w s - V w s) z) y = 0 := by
    intro y hy s hs
    have hdU := wave_within_eq_open_on_Ioo hU_cd hs hy
    have hdV := wave_within_eq_open_on_Ioo hV_cd hs hy
    have hs_Icc := Ioo_subset_Icc_self hs
    have hy_Icc := Ioo_subset_Icc_self hy
    have hdt_eq : ∀ τ ∈ Icc 0 T,
        Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ U z r - V z r) τ y =
          Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ U z r) τ y -
            Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ V z r) τ y := fun τ hτ ↦
      Wave1D.timeDerivWithin_sub hU_cd hV_cd hI hτ hy_Icc
    have hdx_eq : ∀ z ∈ Icc X_A X_B,
        Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r w ↦ U w r - V w r) s z =
          Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r w ↦ U w r) s z -
            Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r w ↦ V w r) s z := fun z hz ↦
      Wave1D.spaceDerivWithin_sub hU_cd hV_cd hΩ hs_Icc hz
    have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ U z r - V z r)) s y =
        Wave1D.timeDerivWithin (Icc 0 T)
          (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ U z r)) s y -
          Wave1D.timeDerivWithin (Icc 0 T)
            (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ V z r)) s y := by
      rw [Wave1D.timeDerivWithin_congrOn
        (v := fun τ z ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r w ↦ U w r) τ z -
          Wave1D.timeDerivWithin (Icc 0 T) (fun r w ↦ V w r) τ z) hs_Icc hdt_eq]
      exact ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hU_cd hI hΩ hs_Icc hy_Icc).sub
        (Wave1D.hasDerivWithinAt_timeDerivWithin_time hV_cd hI hΩ hs_Icc hy_Icc)).derivWithin
        (hI s hs_Icc)
    have hdx2 : Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r z ↦ U z r - V z r)) s y =
        Wave1D.spaceDerivWithin (Icc X_A X_B)
          (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r z ↦ U z r)) s y -
          Wave1D.spaceDerivWithin (Icc X_A X_B)
            (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r z ↦ V z r)) s y := by
      rw [Wave1D.spaceDerivWithin_congrOn
        (v := fun r z ↦ Wave1D.spaceDerivWithin (Icc X_A X_B) (fun q w ↦ U w q) r z -
          Wave1D.spaceDerivWithin (Icc X_A X_B) (fun q w ↦ V w q) r z) hy_Icc hdx_eq]
      exact ((Wave1D.hasDerivWithinAt_spaceDerivWithin_space hU_cd hI hΩ hs_Icc hy_Icc).sub
        (Wave1D.hasDerivWithinAt_spaceDerivWithin_space hV_cd hI hΩ hs_Icc hy_Icc)).derivWithin
        (hΩ y hy_Icc)
    have hdW := wave_within_eq_open_on_Ioo hW_cd hs hy
    rw [← hdW.1, ← hdW.2, hdt2, hdx2, hdU.1, hdU.2, hdV.1, hdV.2]
    have h1 := hU.2.1 y s hs
    have h2 := hV.2.1 y s hs
    linarith
  have hsol : Wave1D.IsWave1DSolOn |a| (Icc 0 T) (Icc X_A X_B) (fun s y ↦ U y s - V y s) :=
    (isWave1DSolOn_abs_iff a _ _ _).mpr (isWave1DSolOn_Icc_of_open_hom hT hAB hW_cd hW_pde)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hconeL : X_A + |a| * (t - 0) ≤ x := by
    have : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
    dsimp [X_A]
    linarith
  have hconeR : x + |a| * (t - 0) ≤ X_B := by
    have : |a| * t ≤ |a| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
    dsimp [X_B]
    linarith
  have hx_mem : x ∈ Icc X_A X_B := by
    have : 0 ≤ |a| * T := mul_nonneg (abs_nonneg a) hT.le
    exact ⟨by dsimp [X_A]; linarith, by dsimp [X_B]; linarith⟩
  have hz := Wave1D.eqOn_interiorCone_of_isWave1DSolOn (abs_nonneg a) hT.le hAB hsol
    (Wave1D.IsWave1DSolOn.zero |a| (Icc 0 T) (Icc X_A X_B))
    (fun y _ ↦ by simp [hU.2.2.1 y, hV.2.2.1 y])
    (fun y hy ↦ by
      have hsub_fn : (fun s z ↦ U z s - V z s) = (fun s z ↦ U z s) - (fun s z ↦ V z s) := rfl
      rw [hsub_fn, Wave1D.timeDerivWithin_sub hU_cd hV_cd hI h0_mem hy, Wave1D.timeDerivWithin_zero,
        hU.2.2.2 y, hV.2.2.2 y, sub_self])
    ht hx_mem hconeL hconeR
  exact sub_eq_zero.mp hz

/-- Spatial oddness of `vibratingStringSol a L φ ψ f · t` for `t ∈ [0, T]` (Appendix F). -/
theorem vibratingStringSol_odd {a L T : ℝ} (hL : 0 < L) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφL : φ L = 0) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf0 : ∀ τ ∈ Icc 0 T, f 0 τ = 0) (hfL : ∀ τ ∈ Icc 0 T, f L τ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Function.Odd (fun x ↦ vibratingStringSol a L φ ψ f x t) := by
  refine waveCauchySol_odd_of_oddOn
    (PeriodicExtension.odd_oddPeriodicExtend hL hφ0 hφL)
    (PeriodicExtension.odd_oddPeriodicExtend hL hψ0 hψL) ?_
  intro τ hτ
  have hτ_Icc : τ ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hτ
    exact Icc_subset_Icc_right ht.2 hτ
  exact oddPeriodicForce_odd hL (hf0 τ hτ_Icc) (hfL τ hτ_Icc)

/-- Spatial `(2 * L)`-periodicity of `vibratingStringSol a L φ ψ f · t` (Appendix F). -/
theorem vibratingStringSol_periodic {a L : ℝ} (hL : L ≠ 0) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (t : ℝ) :
    Function.Periodic (fun x ↦ vibratingStringSol a L φ ψ f x t) (2 * L) :=
  waveCauchySol_periodic_of_periodic
    (PeriodicExtension.periodic_oddPeriodicExtend hL φ)
    (PeriodicExtension.periodic_oddPeriodicExtend hL ψ)
    (fun τ ↦ oddPeriodicForce_periodic hL f τ) t

/-- Lattice vanishing $U(k L, t) = 0$ for all $k \in \mathbb{Z}$ and $t \in [0, T]$
(Appendix F). -/
theorem vibratingStringSol_int_mul_eq_zero {a L T : ℝ} (hL : 0 < L) {φ ψ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (hφ0 : φ 0 = 0) (hφL : φ L = 0) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf0 : ∀ τ ∈ Icc 0 T, f 0 τ = 0) (hfL : ∀ τ ∈ Icc 0 T, f L τ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℤ) :
    vibratingStringSol a L φ ψ f ((k : ℝ) * L) t = 0 :=
  odd_periodic_int_mul_eq_zero
    (vibratingStringSol_odd hL hφ0 hφL hψ0 hψL hf0 hfL ht)
    (vibratingStringSol_periodic hL.ne' φ ψ f t) k

private lemma isVibratingStringSol_congrOn {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    {φ ψ : ℝ → ℝ} {f u v : ℝ → ℝ → ℝ}
    (hu : IsVibratingStringSol a L T φ ψ f u)
    (huv : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, u x t = v x t) :
    IsVibratingStringSol a L T φ ψ f v := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  refine ⟨hu.1.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (huv x hx t ht).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hdt : (fun s ↦ deriv (fun r ↦ u x r) s) =ᶠ[𝓝 t] fun s ↦ deriv (fun r ↦ v x r) s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact Filter.EventuallyEq.deriv_eq
        (eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
          huv x (Ioo_subset_Icc_self hx) r (Ioo_subset_Icc_self hr))
    have hdx : (fun y ↦ deriv (fun z ↦ u z t) y) =ᶠ[𝓝 x] fun y ↦ deriv (fun z ↦ v z t) y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact Filter.EventuallyEq.deriv_eq
        (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          huv z (Ioo_subset_Icc_self hz) t (Ioo_subset_Icc_self ht))
    rw [← hdt.deriv_eq, ← hdx.deriv_eq]
    exact hu.2.1 x hx t ht
  · intro t ht
    rw [← huv 0 h0L t (Ioc_subset_Icc_self ht)]
    exact hu.2.2.1 t ht
  · intro t ht
    rw [← huv L hLL t (Ioc_subset_Icc_self ht)]
    exact hu.2.2.2.1 t ht
  · intro x hx
    rw [← huv x hx 0 h0T]
    exact hu.2.2.2.2.1 x hx
  · intro x hx
    rw [Wave1D.timeDerivWithin_congrOn (v := fun s y ↦ u y s) h0T
      (fun s hs ↦ (huv x hx s hs).symm)]
    exact hu.2.2.2.2.2 x hx

private lemma deriv_deriv_add_of_contDiffAt {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun s ↦ f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have hev : deriv (fun s ↦ f s + g s) =ᶠ[𝓝 t] fun s ↦ deriv f s + deriv g s := by
    filter_upwards [(hf.eventually (by norm_num)).and (hg.eventually (by norm_num))] with s hs
    exact deriv_add (hs.1.differentiableAt (by norm_num)) (hs.2.differentiableAt (by norm_num))
  rw [hev.deriv_eq]
  exact deriv_add ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma isVibratingStringSol_add {a L T : ℝ} (hT : 0 < T)
    {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {f₁ f₂ u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsVibratingStringSol a L T φ₁ ψ₁ f₁ u₁)
    (h₂ : IsVibratingStringSol a L T φ₂ ψ₂ f₂ u₂) :
    IsVibratingStringSol a L T (φ₁ + φ₂) (ψ₁ + ψ₂) (fun x t ↦ f₁ x t + f₂ x t)
      (fun x t ↦ u₁ x t + u₂ x t) := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  refine ⟨h₁.1.add h₂.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have ht_nhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hx_nhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have ht1 : ContDiffAt ℝ 2 (fun r ↦ u₁ x r) t :=
      (h₁.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hr ↦ ⟨hr, Ioo_subset_Icc_self hx⟩)).contDiffAt ht_nhds
    have ht2 : ContDiffAt ℝ 2 (fun r ↦ u₂ x r) t :=
      (h₂.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hr ↦ ⟨hr, Ioo_subset_Icc_self hx⟩)).contDiffAt ht_nhds
    have hx1 : ContDiffAt ℝ 2 (fun z ↦ u₁ z t) x :=
      (h₁.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hz ↦ ⟨Ioo_subset_Icc_self ht, hz⟩)).contDiffAt hx_nhds
    have hx2 : ContDiffAt ℝ 2 (fun z ↦ u₂ z t) x :=
      (h₂.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hz ↦ ⟨Ioo_subset_Icc_self ht, hz⟩)).contDiffAt hx_nhds
    rw [show (fun s ↦ deriv (fun r ↦ u₁ x r + u₂ x r) s) =
        deriv (fun r ↦ u₁ x r + u₂ x r) from rfl,
      deriv_deriv_add_of_contDiffAt ht1 ht2,
      show (fun y ↦ deriv (fun z ↦ u₁ z t + u₂ z t) y) =
        deriv (fun z ↦ u₁ z t + u₂ z t) from rfl,
      deriv_deriv_add_of_contDiffAt hx1 hx2]
    have hp1 := h₁.2.1 x hx t ht
    have hp2 := h₂.2.1 x hx t ht
    linarith
  · intro t ht; simp [h₁.2.2.1 t ht, h₂.2.2.1 t ht]
  · intro t ht; simp [h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht]
  · intro x hx; simp [h₁.2.2.2.2.1 x hx, h₂.2.2.2.2.1 x hx]
  · intro x hx
    have hadd_fn : (fun s y ↦ u₁ y s + u₂ y s) = (fun s y ↦ u₁ y s) + (fun s y ↦ u₂ y s) := rfl
    rw [hadd_fn, Wave1D.timeDerivWithin_add h₁.1 h₂.1 hI h0T hx,
      h₁.2.2.2.2.2 x hx, h₂.2.2.2.2.2 x hx]
    rfl

private lemma isVibratingStringSol_comp_reflect {a L T : ℝ}
    {φ ψ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ} (hu : IsVibratingStringSol a L T φ ψ f u) :
    IsVibratingStringSol a L T (fun x ↦ φ (L - x)) (fun x ↦ ψ (L - x))
      (fun x t ↦ f (L - x) t) (fun x t ↦ u (L - x) t) := by
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, L - p.2)) (Icc 0 T ×ˢ Icc 0 L) (Icc 0 T ×ˢ Icc 0 L) :=
    fun ⟨_, _⟩ ⟨ht, hx⟩ ↦ ⟨ht, by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hu.1.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn hmap,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hx' : L - x ∈ Ioo 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hut : ContDiffOn ℝ 2 (fun z ↦ u z t) (Icc 0 L) :=
      hu.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ hz ↦ ⟨Ioo_subset_Icc_self ht, hz⟩
    have hdx1 : (fun y ↦ deriv (fun z ↦ u (L - z) t) y) =ᶠ[𝓝 x]
        fun y ↦ -deriv (fun w ↦ u w t) (L - y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hy' : L - y ∈ Ioo 0 L := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hdiff : DifferentiableAt ℝ (fun w ↦ u w t) (L - y) :=
        (hut.contDiffAt (Icc_mem_nhds hy'.1 hy'.2)).differentiableAt (by norm_num)
      exact (hdiff.hasDerivAt.comp_const_sub L).deriv
    have hd_ut : DifferentiableAt ℝ (deriv (fun w ↦ u w t)) (L - x) :=
      ((hut.contDiffAt (Icc_mem_nhds hx'.1 hx'.2)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hdx2 : deriv (fun y ↦ deriv (fun z ↦ u (L - z) t) y) x =
        deriv (fun y ↦ deriv (fun w ↦ u w t) y) (L - x) := by
      rw [hdx1.deriv_eq]
      exact ((hd_ut.hasDerivAt.comp_const_sub L).neg.congr_deriv (by ring)).deriv
    rw [hdx2]
    exact hu.2.1 (L - x) hx' t ht
  · intro t ht; simpa using hu.2.2.2.1 t ht
  · intro t ht; simpa using hu.2.2.1 t ht
  · intro x hx; exact hu.2.2.2.2.1 (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx; exact hu.2.2.2.2.2 (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma vibratingStringSol_left_const_isVibratingStringSol {a L T : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hT : 0 < T) (C : ℝ) :
    IsVibratingStringSol a L T
      (fun y ↦ (C / a ^ 2) * leftCubicProfile L y) 0
      (fun y _ ↦ leftLinearProfile L y * C)
      (vibratingStringSol a L
        (fun y ↦ (C / a ^ 2) * leftCubicProfile L y) 0
        (fun y _ ↦ leftLinearProfile L y * C)) := by
  let u : ℝ → ℝ → ℝ := fun x _ ↦ (C / a ^ 2) * leftCubicProfile L x
  have hu : IsVibratingStringSol a L T
      (fun y ↦ (C / a ^ 2) * leftCubicProfile L y) 0
      (fun y _ ↦ leftLinearProfile L y * C) u := by
    refine ⟨(contDiff_const.mul ((contDiff_leftCubicProfile L).comp contDiff_snd)).contDiffOn,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t _
      have hdt1 : (fun s ↦ deriv (fun r ↦ u x r) s) = fun _ ↦ (0 : ℝ) := by
        ext s; exact (hasDerivAt_const s (u x s)).deriv
      have hdt2 : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = 0 := by rw [hdt1, deriv_const]
      have hdx1 : (fun y ↦ deriv (fun z ↦ u z t) y) =
          fun y ↦ (C / a ^ 2) * ((3 * y ^ 2 - 6 * L * y + 2 * L ^ 2) / (6 * L)) := by
        ext y; exact ((hasDerivAt_leftCubicProfile hL.ne' y).const_mul (C / a ^ 2)).deriv
      have hdx2 : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = (C / a ^ 2) * (x / L - 1) := by
        rw [hdx1]; exact ((hasDerivAt_leftCubicProfile_deriv hL.ne' x).const_mul (C / a ^ 2)).deriv
      rw [hdt2, hdx2]
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
      simp only [leftLinearProfile_apply]
      field_simp; ring
    · intro _ _; simp [u, leftCubicProfile_zero]
    · intro _ _; simp [u, leftCubicProfile_length]
    · intro _ _; rfl
    · intro x _; exact Wave1D.timeDerivWithin_const (Icc 0 T) (u x 0) 0 x
  refine isVibratingStringSol_congrOn hT hL hu fun x hx t _ ↦ ?_
  simpa [vibratingStringSol_apply, oddPeriodicForce_def] using
    (waveCauchySol_left_const_eq hL ha.ne' C hx t).symm

private lemma vibratingStringSol_left_var_isVibratingStringSol {a L T : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 0) :
    IsVibratingStringSol a L T 0 0 (fun y τ ↦ leftLinearProfile L y * g τ)
      (vibratingStringSol a L 0 0 (fun y τ ↦ leftLinearProfile L y * g τ)) := by
  let N : ℕ := Nat.floor ((L + a * T) / (2 * L))
  have hN : L + a * T < 2 * ((N : ℝ) + 1) * L := by
    have hmul := (div_lt_iff₀ (by linarith : 0 < 2 * L)).mp
      (Nat.lt_floor_add_one ((L + a * T) / (2 * L)))
    dsimp [N]; linarith
  have hu : IsVibratingStringSol a L T 0 0 (fun y τ ↦ leftLinearProfile L y * g τ)
      (boundaryVarSol a L T g N) := by
    refine ⟨(contDiff_boundaryVarSol hT.le hg N).contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t ht
      dsimp only
      rw [leftLinearProfile_apply]
      exact boundaryVarSol_pde ha.ne' hT hg N x ht
    · intro t _; exact boundaryVarSol_zero a L T g N t
    · intro t ht; exact boundaryVarSol_length ha hL hT.le hg0 hN (Ioc_subset_Icc_self ht)
    · intro x hx; exact boundaryVarSol_time_zero ha hL hT.le hg0 N hx
    · intro x hx; exact boundaryVarSol_deriv_time_zero ha hL hT hg hg0 N hx
  refine isVibratingStringSol_congrOn hT hL hu fun x hx t ht ↦ ?_
  simpa [vibratingStringSol_apply, oddPeriodicForce_def] using
    (waveCauchySol_left_var_eq ha hL hT hg hg0 hN hx ht).symm

private lemma isVibratingStringSol_zero_endpoints {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : a ≠ 0) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hφ0'' : iteratedDerivWithin 2 φ (Icc 0 L) 0 = 0)
    (hφL'' : iteratedDerivWithin 2 φ (Icc 0 L) L = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 L)) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0) :
    IsVibratingStringSol a L T φ ψ f (vibratingStringSol a L φ ψ f) := by
  have hU := vibratingStringSol_isUpperHalfWaveSol hT hL ha hφ hφ0 hφL hφ0'' hφL'' hψ hψ0 hψL
    hf_cont hf_cd hfx_cont hf0 hfL
  refine ⟨hU.1.mono (prod_mono Subset.rfl (subset_univ _)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    have hp := hU.2.1 x t ht
    have hf_eq : oddPeriodicForce L f x t = f x t :=
      eqOn_oddPeriodicForce_Icc hL (hfL t (Ioo_subset_Icc_self ht)) (Ioo_subset_Icc_self hx)
    rwa [hf_eq] at hp
  · intro t ht
    simpa using vibratingStringSol_int_mul_eq_zero (a := a) hL hφ0 hφL hψ0 hψL hf0 hfL
      (Ioc_subset_Icc_self ht) 0
  · intro t ht
    simpa using vibratingStringSol_int_mul_eq_zero (a := a) hL hφ0 hφL hψ0 hψL hf0 hfL
      (Ioc_subset_Icc_self ht) 1
  · intro x hx; rw [hU.2.2.1 x]; exact PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hφL hx
  · intro x hx; rw [hU.2.2.2 x]; exact PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hψL hx

private lemma hasWaveForceInt_of_continuousOn {a L T : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf0 : ∀ t ∈ Icc 0 T, f 0 t = 0) (hfL : ∀ t ∈ Icc 0 T, f L t = 0) :
    HasWaveForceInt a L T f := by
  have hF := continuousOn_oddPeriodicForce hL hf_cont hf0 hfL
  intro x t ht
  have hIcc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have hτ' : τ ∈ Icc 0 T := hIcc (uIcc_of_le ht.1 ▸ hτ)
    exact (hF.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hτ', trivial⟩).intervalIntegrable _ _
  · have hF_swapped : ContinuousOn (uncurry fun ξ τ ↦ oddPeriodicForce L f ξ τ)
        (Icc (x - |a| * t) (x + |a| * t) ×ˢ Icc 0 t) :=
      hF.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun ⟨_, τ⟩ ⟨_, hτ⟩ ↦ ⟨hIcc hτ, trivial⟩
    have hbd : ∀ τ ∈ Icc 0 t, |a * (t - τ)| ≤ |a| * t := fun τ hτ ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (abs_nonneg a)
    have hr : ContinuousOn (fun τ ↦ x - a * (t - τ)) (Icc 0 t) :=
      (continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hs : ContinuousOn (fun τ ↦ x + a * (t - τ)) (Icc 0 t) :=
      (continuous_const.add
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hrm : MapsTo (fun τ ↦ x - a * (t - τ)) (Icc 0 t) (Icc (x - |a| * t) (x + |a| * t)) :=
      fun τ hτ ↦ by have := abs_le.mp (hbd τ hτ); exact ⟨by linarith, by linarith⟩
    have hsm : MapsTo (fun τ ↦ x + a * (t - τ)) (Icc 0 t) (Icc (x - |a| * t) (x + |a| * t)) :=
      fun τ hτ ↦ by have := abs_le.mp (hbd τ hτ); exact ⟨by linarith, by linarith⟩
    have hint : ContinuousOn
        (fun τ ↦ waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ))
          x (t - τ))
        (Icc 0 t) := by
      simpa only [waveVelSolOp_apply, oddPeriodicForce_def] using
        (intervalIntegral.continuousOn_integral_of_continuousOn hF_swapped hr hs hrm hsm).const_mul
          ((2 * a)⁻¹)
    rw [← uIcc_of_le ht.1] at hint
    exact hint.intervalIntegrable

private lemma vibratingStringSol_add {a L T : ℝ} (hL : 0 < L)
    {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ (Icc 0 L)) (hψ₂ : ContinuousOn ψ₂ (Icc 0 L))
    (hf₁ : HasWaveForceInt a L T f₁) (hf₂ : HasWaveForceInt a L T f₂)
    {x t : ℝ} (ht : t ∈ Icc 0 T) :
    vibratingStringSol a L (φ₁ + φ₂) (ψ₁ + ψ₂) (fun y τ ↦ f₁ y τ + f₂ y τ) x t =
      vibratingStringSol a L φ₁ ψ₁ f₁ x t + vibratingStringSol a L φ₂ ψ₂ f₂ x t := by
  simp only [vibratingStringSol_apply, oddPeriodicForce_def]
  have hφ : PeriodicExtension.oddPeriodicExtend L (φ₁ + φ₂) =
      PeriodicExtension.oddPeriodicExtend L φ₁ + PeriodicExtension.oddPeriodicExtend L φ₂ :=
    funext fun ξ ↦ PeriodicExtension.oddPeriodicExtend_add L φ₁ φ₂ ξ
  have hψ : PeriodicExtension.oddPeriodicExtend L (ψ₁ + ψ₂) =
      PeriodicExtension.oddPeriodicExtend L ψ₁ + PeriodicExtension.oddPeriodicExtend L ψ₂ :=
    funext fun ξ ↦ PeriodicExtension.oddPeriodicExtend_add L ψ₁ ψ₂ ξ
  have hf : (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ + f₂ y τ) ξ) =
      fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ) ξ +
        PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₂ y τ) ξ := by
    ext ξ τ; exact PeriodicExtension.oddPeriodicExtend_add L (fun y ↦ f₁ y τ) (fun y ↦ f₂ y τ) ξ
  rw [hφ, hψ, hf]
  exact waveCauchySol_add
    (intervalIntegrable_oddPeriodicExtend hL hψ₁ _ _)
    (intervalIntegrable_oddPeriodicExtend hL hψ₂ _ _)
    (hf₁ x t ht).1 (hf₂ x t ht).1 (hf₁ x t ht).2 (hf₂ x t ht).2

private lemma vibratingStringSol_isVibratingStringSol_pos {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : 0 < a) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hcomp0 : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) 0 + f 0 0 = 0)
    (hcompL : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) L + f L 0 = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 L)) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L)) :
    IsVibratingStringSol a L T φ ψ f (vibratingStringSol a L φ ψ f) := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  let C₀ : ℝ := f 0 0
  let C_L : ℝ := f L 0
  let g₀ : ℝ → ℝ := fun t ↦ f 0 t - C₀
  let g_L : ℝ → ℝ := fun t ↦ f L t - C_L
  let φ₀ : ℝ → ℝ := fun x ↦ (C₀ / a ^ 2) * leftCubicProfile L x
  let φ_L_base : ℝ → ℝ := fun x ↦ (C_L / a ^ 2) * leftCubicProfile L x
  let φ_L : ℝ → ℝ := fun x ↦ φ_L_base (L - x)
  let phiRem : ℝ → ℝ := fun x ↦ φ x - φ₀ x - φ_L x
  let f₀ : ℝ → ℝ → ℝ := fun x _ ↦ leftLinearProfile L x * C₀
  let f₁ : ℝ → ℝ → ℝ := fun x t ↦ leftLinearProfile L x * g₀ t
  let f_L_base : ℝ → ℝ → ℝ := fun x _ ↦ leftLinearProfile L x * C_L
  let f_L : ℝ → ℝ → ℝ := fun x t ↦ f_L_base (L - x) t
  let f₂_base : ℝ → ℝ → ℝ := fun x t ↦ leftLinearProfile L x * g_L t
  let f₂ : ℝ → ℝ → ℝ := fun x t ↦ f₂_base (L - x) t
  let fRem : ℝ → ℝ → ℝ := fun x t ↦ f x t - f₀ x t - f₁ x t - f_L x t - f₂ x t
  have hg₀_cont : ContinuousOn g₀ (Icc 0 T) :=
    (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, h0L⟩).sub continuousOn_const
  have hgL_cont : ContinuousOn g_L (Icc 0 T) :=
    (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, hLL⟩).sub continuousOn_const
  have hu₀ := vibratingStringSol_left_const_isVibratingStringSol ha hL hT C₀
  have hu₁ := vibratingStringSol_left_var_isVibratingStringSol ha hL hT hg₀_cont (sub_self C₀)
  have huL_base := isVibratingStringSol_comp_reflect
    (vibratingStringSol_left_const_isVibratingStringSol ha hL hT C_L)
  have huL : IsVibratingStringSol a L T φ_L 0 f_L (vibratingStringSol a L φ_L 0 f_L) := by
    refine isVibratingStringSol_congrOn hT hL huL_base fun x _ t _ ↦ ?_
    exact (waveCauchySol_reflect hL (by simp [leftCubicProfile_zero])
      (by simp [leftCubicProfile_length]) x t).symm
  have hu₂_base := isVibratingStringSol_comp_reflect
    (vibratingStringSol_left_var_isVibratingStringSol ha hL hT hgL_cont (sub_self C_L))
  have hu₂ : IsVibratingStringSol a L T 0 0 f₂ (vibratingStringSol a L 0 0 f₂) := by
    refine isVibratingStringSol_congrOn hT hL hu₂_base fun x _ t _ ↦ ?_
    exact (waveCauchySol_reflect hL rfl rfl x t).symm
  have hφ₀_cd : ContDiff ℝ 2 φ₀ := contDiff_const.mul (contDiff_leftCubicProfile L)
  have hφL_cd : ContDiff ℝ 2 φ_L :=
    (contDiff_const.mul (contDiff_leftCubicProfile L)).comp (contDiff_const.sub contDiff_id)
  have hphiRem_cd : ContDiffOn ℝ 2 phiRem (Icc 0 L) :=
    (hφ.sub hφ₀_cd.contDiffOn).sub hφL_cd.contDiffOn
  have hφ₀0 : φ₀ 0 = 0 := by simp [φ₀, leftCubicProfile_zero]
  have hφ₀L : φ₀ L = 0 := by simp [φ₀, leftCubicProfile_length]
  have hφL0 : φ_L 0 = 0 := by simp [φ_L, φ_L_base, leftCubicProfile_length]
  have hφLL : φ_L L = 0 := by simp [φ_L, φ_L_base, leftCubicProfile_zero]
  have hphiRem0 : phiRem 0 = 0 := by simp [phiRem, hφ0, hφ₀0, hφL0]
  have hphiRemL : phiRem L = 0 := by simp [phiRem, hφL, hφ₀L, hφLL]
  have hvadd : L +ᵥ -(Icc 0 L) = Icc 0 L := by
    ext y; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨z, ⟨hz1, hz2⟩, hzy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - L, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hφL_d2 : ∀ x ∈ Icc 0 L, iteratedDerivWithin 2 φ_L (Icc 0 L) x =
      (C_L / a ^ 2) * iteratedDerivWithin 2 (leftCubicProfile L) (Icc 0 L) (L - x) := fun x _ ↦ by
    have h1 : iteratedDerivWithin 2 φ_L (Icc 0 L) x =
        (C_L / a ^ 2) * iteratedDerivWithin 2 (fun y ↦ leftCubicProfile L (L - y)) (Icc 0 L) x :=
      iteratedDerivWithin_const_mul_field (C_L / a ^ 2) _
    rw [h1, iteratedDerivWithin_comp_const_sub L, hvadd]
    simp
  have hsub2 : ∀ {p q : ℝ → ℝ} {x : ℝ}, x ∈ Icc 0 L →
      ContDiffOn ℝ 2 p (Icc 0 L) → ContDiffOn ℝ 2 q (Icc 0 L) →
      iteratedDerivWithin 2 (fun y ↦ p y - q y) (Icc 0 L) x =
        iteratedDerivWithin 2 p (Icc 0 L) x - iteratedDerivWithin 2 q (Icc 0 L) x :=
    fun {p q x} hx hp hq ↦ iteratedDerivWithin_sub hx hΩ (hp x hx) (hq x hx)
  have hphiRem0'' : iteratedDerivWithin 2 phiRem (Icc 0 L) 0 = 0 := by
    change iteratedDerivWithin 2 (fun x ↦ (φ x - φ₀ x) - φ_L x) (Icc 0 L) 0 = 0
    rw [hsub2 h0L (hφ.sub hφ₀_cd.contDiffOn) hφL_cd.contDiffOn,
      hsub2 h0L hφ hφ₀_cd.contDiffOn,
      iteratedDerivWithin_const_mul_field (C₀ / a ^ 2),
      hφL_d2 0 h0L, sub_zero, iteratedDerivWithin_two_leftCubicProfile_zero hL,
      iteratedDerivWithin_two_leftCubicProfile_length hL]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    field_simp
    simpa [C₀, mul_comm] using hcomp0
  have hphiRemL'' : iteratedDerivWithin 2 phiRem (Icc 0 L) L = 0 := by
    change iteratedDerivWithin 2 (fun x ↦ (φ x - φ₀ x) - φ_L x) (Icc 0 L) L = 0
    rw [hsub2 hLL (hφ.sub hφ₀_cd.contDiffOn) hφL_cd.contDiffOn,
      hsub2 hLL hφ hφ₀_cd.contDiffOn,
      iteratedDerivWithin_const_mul_field (C₀ / a ^ 2),
      hφL_d2 L hLL, iteratedDerivWithin_two_leftCubicProfile_length hL,
      sub_self, iteratedDerivWithin_two_leftCubicProfile_zero hL]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    field_simp
    simpa [C_L, mul_comm] using hcompL
  have hfRem_eq : ∀ x t, fRem x t =
      f x t - (leftLinearProfile L x * f 0 t + leftLinearProfile L (L - x) * f L t) := by
    intro x t; simp only [fRem, f₀, f₁, f_L, f_L_base, f₂, f₂_base, g₀, g_L]; ring
  have hfRem_cont : ContinuousOn (uncurry fun t x ↦ fRem x t) (Icc 0 T ×ˢ Icc 0 L) := by
    have hlinL : Continuous (fun x ↦ leftLinearProfile L x) := by
      simp_rw [leftLinearProfile_apply]; exact continuous_const.sub (continuous_id.div_const L)
    have hf0t : ContinuousOn (fun p : ℝ × ℝ ↦ f 0 p.1) (Icc 0 T ×ˢ Icc 0 L) :=
      hf_cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, h0L⟩
    have hfLt : ContinuousOn (fun p : ℝ × ℝ ↦ f L p.1) (Icc 0 T ×ˢ Icc 0 L) :=
      hf_cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, hLL⟩
    have hrem : ContinuousOn
        (uncurry fun t x ↦ f x t -
          (leftLinearProfile L x * f 0 t + leftLinearProfile L (L - x) * f L t))
        (Icc 0 T ×ˢ Icc 0 L) :=
      hf_cont.sub (((hlinL.comp continuous_snd).continuousOn.mul hf0t).add
        (((hlinL.comp (continuous_const.sub continuous_snd)).continuousOn).mul hfLt))
    exact hrem.congr fun ⟨t, x⟩ _ ↦ hfRem_eq x t
  have hcorr_cd : ∀ t, ContDiff ℝ 1
      (fun x ↦ leftLinearProfile L x * f 0 t + leftLinearProfile L (L - x) * f L t) := by
    intro t
    have h1 : ContDiff ℝ 1 (fun x ↦ leftLinearProfile L x) := by
      simp_rw [leftLinearProfile_apply]; exact contDiff_const.sub (contDiff_id.div_const L)
    exact (h1.mul contDiff_const).add
      ((h1.comp (contDiff_const.sub contDiff_id)).mul contDiff_const)
  have hfRem_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ fRem x t) (Icc 0 L) := by
    intro t ht
    refine ((hf_cd t ht).sub (hcorr_cd t).contDiffOn).congr fun x _ ↦ hfRem_eq x t
  have hcorr_deriv : ∀ t x,
      HasDerivAt (fun y ↦ leftLinearProfile L y * f 0 t + leftLinearProfile L (L - y) * f L t)
        ((-1 / L) * f 0 t + (1 / L) * f L t) x := fun t x ↦ by
    have hl1 : HasDerivAt (fun y ↦ leftLinearProfile L y) (-1 / L) x := by
      simp_rw [leftLinearProfile_apply]
      exact (((hasDerivAt_id x).div_const L).const_sub 1).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun y ↦ leftLinearProfile L (L - y)) (1 / L) x := by
      simp_rw [leftLinearProfile_apply]
      have hsub := (hasDerivAt_id x).const_sub L
      simpa [neg_div] using (hsub.div_const L).const_sub 1
    exact (hl1.mul_const (f 0 t)).add (hl2.mul_const (f L t))
  have hfxRem_cont : ContinuousOn
      (uncurry fun t x ↦ derivWithin (fun y ↦ fRem y t) (Icc 0 L) x) (Icc 0 T ×ˢ Icc 0 L) := by
    have hf0t : ContinuousOn (fun p : ℝ × ℝ ↦ f 0 p.1) (Icc 0 T ×ˢ Icc 0 L) :=
      hf_cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, h0L⟩
    have hfLt : ContinuousOn (fun p : ℝ × ℝ ↦ f L p.1) (Icc 0 T ×ˢ Icc 0 L) :=
      hf_cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, hLL⟩
    have hrhs := hfx_cont.sub
      ((hf0t.const_mul (-1 / L)).add (hfLt.const_mul (1 / L)))
    refine hrhs.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ?_
    dsimp only [uncurry_apply_pair]
    have hd1 : HasDerivWithinAt (fun y ↦ f y t)
        (derivWithin (fun y ↦ f y t) (Icc 0 L) x) (Icc 0 L) x :=
      ((hf_cd t ht).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hd2 := (hd1.sub (hcorr_deriv t x).hasDerivWithinAt).congr
      (fun y _ ↦ hfRem_eq y t) (hfRem_eq x t)
    exact hd2.derivWithin (hΩ x hx)
  have hfRem0 : ∀ t ∈ Icc 0 T, fRem 0 t = 0 := fun t _ ↦ by
    rw [hfRem_eq, leftLinearProfile_zero, show L - 0 = L by ring,
      leftLinearProfile_length hL.ne']; ring
  have hfRemL : ∀ t ∈ Icc 0 T, fRem L t = 0 := fun t _ ↦ by
    rw [hfRem_eq, leftLinearProfile_length hL.ne', sub_self, leftLinearProfile_zero]; ring
  have huRem := isVibratingStringSol_zero_endpoints hT hL ha.ne' hphiRem_cd hphiRem0 hphiRemL
    hphiRem0'' hphiRemL'' hψ hψ0 hψL hfRem_cont hfRem_cd hfxRem_cont hfRem0 hfRemL
  have hψ_cont : ContinuousOn ψ (Icc 0 L) := hψ.continuousOn
  have hi0 := hasWaveForceInt_leftLinearProfile_mul (a := a) hL
    (continuousOn_const : ContinuousOn (fun _ ↦ C₀) (Icc 0 T))
  have hi1 := hasWaveForceInt_leftLinearProfile_mul (a := a) hL hg₀_cont
  have hiL := hasWaveForceInt_reflect hL
    (hasWaveForceInt_leftLinearProfile_mul (a := a) hL
      (continuousOn_const : ContinuousOn (fun _ ↦ C_L) (Icc 0 T)))
  have hi2 := hasWaveForceInt_reflect hL
    (hasWaveForceInt_leftLinearProfile_mul (a := a) hL hgL_cont)
  have hiRem := hasWaveForceInt_of_continuousOn (a := a) hL hfRem_cont hfRem0 hfRemL
  have hi01 := hasWaveForceInt_add hi0 hi1
  have hi01L := hasWaveForceInt_add hi01 hiL
  have hi01L2 := hasWaveForceInt_add hi01L hi2
  have hsum_sol := isVibratingStringSol_add hT
    (isVibratingStringSol_add hT
      (isVibratingStringSol_add hT (isVibratingStringSol_add hT hu₀ hu₁) huL) hu₂) huRem
  have hsum_eq : IsVibratingStringSol a L T φ ψ f
      (fun x t ↦ vibratingStringSol a L φ₀ 0 f₀ x t +
        vibratingStringSol a L 0 0 f₁ x t +
        vibratingStringSol a L φ_L 0 f_L x t +
        vibratingStringSol a L 0 0 f₂ x t +
        vibratingStringSol a L phiRem ψ fRem x t) := by
    convert hsum_sol using 1
    · ext x; simp [phiRem]; ring
    · ext x; simp
    · ext x t; simp [fRem]; ring
  refine isVibratingStringSol_congrOn hT hL hsum_eq fun x _ t ht ↦ ?_
  have hcombine : vibratingStringSol a L (φ₀ + 0 + φ_L + 0 + phiRem) (0 + 0 + 0 + 0 + ψ)
      (fun y τ ↦ f₀ y τ + f₁ y τ + f_L y τ + f₂ y τ + fRem y τ) x t =
      vibratingStringSol a L φ ψ f x t := by
    have hp : φ₀ + 0 + φ_L + 0 + phiRem = φ := by ext y; simp [phiRem]
    have hq : (0 : ℝ → ℝ) + 0 + 0 + 0 + ψ = ψ := by ext y; simp
    have hf' : (fun y τ ↦ f₀ y τ + f₁ y τ + f_L y τ + f₂ y τ + fRem y τ) = f := by
      ext y τ; simp [fRem]
    rw [hp, hq, hf']
  have h0_cont : ContinuousOn (0 : ℝ → ℝ) (Icc 0 L) := continuousOn_const
  rw [← hcombine,
    vibratingStringSol_add (φ₁ := φ₀ + 0 + φ_L + 0) (φ₂ := phiRem)
      (ψ₁ := (0 : ℝ → ℝ) + 0 + 0 + 0) (ψ₂ := ψ)
      hL (((h0_cont.add h0_cont).add h0_cont).add h0_cont) hψ_cont hi01L2 hiRem ht,
    vibratingStringSol_add (φ₁ := φ₀ + 0 + φ_L) (φ₂ := 0)
      (ψ₁ := (0 : ℝ → ℝ) + 0 + 0) (ψ₂ := 0)
      hL ((h0_cont.add h0_cont).add h0_cont) h0_cont hi01L hi2 ht,
    vibratingStringSol_add (φ₁ := φ₀ + 0) (φ₂ := φ_L)
      (ψ₁ := (0 : ℝ → ℝ) + 0) (ψ₂ := 0)
      hL (h0_cont.add h0_cont) h0_cont hi01 hiL ht,
    vibratingStringSol_add (φ₁ := φ₀) (φ₂ := 0)
      (ψ₁ := 0) (ψ₂ := 0)
      hL h0_cont h0_cont hi0 hi1 ht]

/-- **Analytical IBVP existence (Section 3.1, Eqs. (1a)–(1c))**: under classical regularity and
the minimal compatibility conditions ($\phi(0) = \phi(L) = 0$, $\psi(0) = \psi(L) = 0$,
$a^2 \phi''(0) + f(0, 0) = a^2 \phi''(L) + f(L, 0) = 0$), `vibratingStringSol a L φ ψ f`
solves the inhomogeneous vibrating string Dirichlet IBVP (1a)–(1c) on `[0, L] × [0, T]`. -/
theorem vibratingStringSol_isVibratingStringSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : a ≠ 0) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hcomp0 : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) 0 + f 0 0 = 0)
    (hcompL : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) L + f L 0 = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 L)) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L)) :
    IsVibratingStringSol a L T φ ψ f (vibratingStringSol a L φ ψ f) := by
  have hpos := vibratingStringSol_isVibratingStringSol_pos hT hL (abs_pos.mpr ha)
    hφ hφ0 hφL (by simpa [sq_abs] using hcomp0) (by simpa [sq_abs] using hcompL)
    hψ hψ0 hψL hf_cont hf_cd hfx_cont
  have heq : ∀ x t, vibratingStringSol |a| L φ ψ f x t = vibratingStringSol a L φ ψ f x t :=
    fun x t ↦ waveCauchySol_abs_speed a _ _ _ x t
  refine ⟨hpos.1.congr (fun ⟨t, x⟩ _ ↦ (heq x t).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    simpa only [heq, sq_abs] using hpos.2.1 x hx t ht
  · intro t ht; simpa only [heq] using hpos.2.2.1 t ht
  · intro t ht; simpa only [heq] using hpos.2.2.2.1 t ht
  · intro x hx; simpa only [heq] using hpos.2.2.2.2.1 x hx
  · intro x hx; simpa only [heq] using hpos.2.2.2.2.2 x hx

/-- **Analytical IBVP uniqueness (Section 3.1, Eqs. (1a)–(1c))**: any two classical solutions of
the vibrating string Dirichlet IBVP (1a)–(1c) coincide on `[0, L] × [0, T]`. -/
theorem eqOn_of_isVibratingStringSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    {φ ψ : ℝ → ℝ} {f u v : ℝ → ℝ → ℝ}
    (hu : IsVibratingStringSol a L T φ ψ f u) (hv : IsVibratingStringSol a L T φ ψ f v)
    {x t : ℝ} (hx : x ∈ Icc 0 L) (ht : t ∈ Icc 0 T) :
    u x t = v x t := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hw_cd : ContDiffOn ℝ 2 (uncurry fun s y ↦ u y s - v y s) (Icc 0 T ×ˢ Icc 0 L) :=
    hu.1.sub hv.1
  have hw_pde : ∀ y ∈ Ioo 0 L, ∀ s ∈ Ioo 0 T,
      deriv (fun r ↦ deriv (fun q ↦ u y q - v y q) r) s -
        a ^ 2 * deriv (fun z ↦ deriv (fun w ↦ u w s - v w s) z) y = 0 := by
    intro y hy s hs
    have hdU := wave_within_eq_open_on_Ioo hu.1 hs hy
    have hdV := wave_within_eq_open_on_Ioo hv.1 hs hy
    have hs_Icc := Ioo_subset_Icc_self hs
    have hy_Icc := Ioo_subset_Icc_self hy
    have hdt_eq : ∀ τ ∈ Icc 0 T,
        Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ u z r - v z r) τ y =
          Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ u z r) τ y -
            Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ v z r) τ y := fun τ hτ ↦
      Wave1D.timeDerivWithin_sub hu.1 hv.1 hI hτ hy_Icc
    have hdx_eq : ∀ z ∈ Icc 0 L,
        Wave1D.spaceDerivWithin (Icc 0 L) (fun r w ↦ u w r - v w r) s z =
          Wave1D.spaceDerivWithin (Icc 0 L) (fun r w ↦ u w r) s z -
            Wave1D.spaceDerivWithin (Icc 0 L) (fun r w ↦ v w r) s z := fun z hz ↦
      Wave1D.spaceDerivWithin_sub hu.1 hv.1 hΩ hs_Icc hz
    have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ u z r - v z r)) s y =
        Wave1D.timeDerivWithin (Icc 0 T)
          (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ u z r)) s y -
          Wave1D.timeDerivWithin (Icc 0 T)
            (Wave1D.timeDerivWithin (Icc 0 T) (fun r z ↦ v z r)) s y := by
      rw [Wave1D.timeDerivWithin_congrOn
        (v := fun τ z ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r w ↦ u w r) τ z -
          Wave1D.timeDerivWithin (Icc 0 T) (fun r w ↦ v w r) τ z) hs_Icc hdt_eq]
      exact ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hu.1 hI hΩ hs_Icc hy_Icc).sub
        (Wave1D.hasDerivWithinAt_timeDerivWithin_time hv.1 hI hΩ hs_Icc hy_Icc)).derivWithin
        (hI s hs_Icc)
    have hdx2 : Wave1D.spaceDerivWithin (Icc 0 L)
        (Wave1D.spaceDerivWithin (Icc 0 L) (fun r z ↦ u z r - v z r)) s y =
        Wave1D.spaceDerivWithin (Icc 0 L)
          (Wave1D.spaceDerivWithin (Icc 0 L) (fun r z ↦ u z r)) s y -
          Wave1D.spaceDerivWithin (Icc 0 L)
            (Wave1D.spaceDerivWithin (Icc 0 L) (fun r z ↦ v z r)) s y := by
      rw [Wave1D.spaceDerivWithin_congrOn
        (v := fun r z ↦ Wave1D.spaceDerivWithin (Icc 0 L) (fun q w ↦ u w q) r z -
          Wave1D.spaceDerivWithin (Icc 0 L) (fun q w ↦ v w q) r z) hy_Icc hdx_eq]
      exact ((Wave1D.hasDerivWithinAt_spaceDerivWithin_space hu.1 hI hΩ hs_Icc hy_Icc).sub
        (Wave1D.hasDerivWithinAt_spaceDerivWithin_space hv.1 hI hΩ hs_Icc hy_Icc)).derivWithin
        (hΩ y hy_Icc)
    have hdw := wave_within_eq_open_on_Ioo hw_cd hs hy
    rw [← hdw.1, ← hdw.2, hdt2, hdx2, hdU.1, hdU.2, hdV.1, hdV.2]
    have h1 := hu.2.1 y hy s hs
    have h2 := hv.2.1 y hy s hs
    linarith
  have hsol : Wave1D.IsWave1DSolOn a (Icc 0 T) (Icc 0 L) (fun s y ↦ u y s - v y s) :=
    isWave1DSolOn_Icc_of_open_hom hT hL hw_cd hw_pde
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hz := Wave1D.eq_zero_of_isWave1DSolOn_zero_bc hT.le hL hsol
    (fun y hy ↦ by simp [hu.2.2.2.2.1 y hy, hv.2.2.2.2.1 y hy])
    (fun y hy ↦ by
      have hsub_fn : (fun s z ↦ u z s - v z s) = (fun s z ↦ u z s) - (fun s z ↦ v z s) := rfl
      rw [hsub_fn, Wave1D.timeDerivWithin_sub hu.1 hv.1 hI h0_mem hy,
        hu.2.2.2.2.2 y hy, hv.2.2.2.2.2 y hy, sub_self])
    (Or.inl fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [hu.2.2.2.2.1 0 ⟨le_rfl, hL.le⟩, hv.2.2.2.2.1 0 ⟨le_rfl, hL.le⟩]
      · simp [hu.2.2.1 s ⟨hs0, hs.2⟩, hv.2.2.1 s ⟨hs0, hs.2⟩])
    (Or.inl fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [hu.2.2.2.2.1 L ⟨hL.le, le_rfl⟩, hv.2.2.2.2.1 L ⟨hL.le, le_rfl⟩]
      · simp [hu.2.2.2.1 s ⟨hs0, hs.2⟩, hv.2.2.2.1 s ⟨hs0, hs.2⟩])
    ht hx
  exact sub_eq_zero.mp hz

/-- **Vibrating string well-posedness and representation (Section 3.1, Eqs. (1a)–(1c);
Appendix F)**: under classical regularity and the minimal compatibility conditions
($\phi(0) = \phi(L) = 0$, $\psi(0) = \psi(L) = 0$,
$a^2 \phi''(0) + f(0, 0) = a^2 \phi''(L) + f(L, 0) = 0$), the inhomogeneous vibrating string
Dirichlet IBVP (1a)–(1c) admits a unique classical solution on `[0, L] × [0, T]`, given
explicitly by `vibratingStringSol a L φ ψ f`. -/
theorem theorem_understanding {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : a ≠ 0) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 L)) (hφ0 : φ 0 = 0) (hφL : φ L = 0)
    (hcomp0 : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) 0 + f 0 0 = 0)
    (hcompL : a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) L + f L 0 = 0)
    (hψ : ContDiffOn ℝ 1 ψ (Icc 0 L)) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 L))
    (hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 L) x)
      (Icc 0 T ×ˢ Icc 0 L)) :
    IsVibratingStringSol a L T φ ψ f (vibratingStringSol a L φ ψ f) ∧
      ∀ v : ℝ → ℝ → ℝ, IsVibratingStringSol a L T φ ψ f v →
        ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, v x t = vibratingStringSol a L φ ψ f x t := by
  have hsol := vibratingStringSol_isVibratingStringSol hT hL ha hφ hφ0 hφL hcomp0 hcompL hψ hψ0
    hψL hf_cont hf_cd hfx_cont
  refine ⟨hsol, fun v hv x hx t ht ↦ ?_⟩
  exact eqOn_of_isVibratingStringSol hT hL hv hsol hx ht

/-! ### 4. Endpoint Compatibility Necessity and Non-Vacuity Witnesses -/

/-- Any classical solution of `IsVibratingStringSol a L T φ ψ f` ($0 < L$, $0 < T$) forces
$\phi(0) = \phi(L) = 0$ and $\psi(0) = \psi(L) = 0$; moreover, when $f$ is continuous on
$[0, T] \times [0, L]$, it forces the minimal corner PDE compatibility conditions
$a^2 \phi''(0) + f(0, 0) = 0$ and $a^2 \phi''(L) + f(L, 0) = 0$ within $[0, L]$. -/
theorem compatibility_of_isVibratingStringSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    {φ ψ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    (hu : IsVibratingStringSol a L T φ ψ f u)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L)) :
    φ 0 = 0 ∧ φ L = 0 ∧ ψ 0 = 0 ∧ ψ L = 0 ∧
      a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) 0 + f 0 0 = 0 ∧
      a ^ 2 * iteratedDerivWithin 2 φ (Icc 0 L) L + f L 0 = 0 := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hu_cont : ContinuousOn (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc 0 L) := hu.1.continuousOn
  have hu0_cont : ContinuousOn (fun s ↦ u 0 s) (Icc 0 T) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, h0L⟩
  have huL_cont : ContinuousOn (fun s ↦ u L s) (Icc 0 T) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hLL⟩
  have hcl_Ioc : (0 : ℝ) ∈ closure (Ioc 0 T) := by rw [closure_Ioc hT.ne]; exact h0T
  have hu0_zero : ∀ s ∈ Icc 0 T, u 0 s = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_Ioc
      have ht1 := (hu0_cont 0 h0T).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have hev : (fun r ↦ u 0 r) =ᶠ[𝓝[Ioc 0 T] 0] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun r hr ↦ hu.2.2.1 r hr
      exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev.symm)
    · exact hu.2.2.1 s ⟨hs0, hs.2⟩
  have huL_zero : ∀ s ∈ Icc 0 T, u L s = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_Ioc
      have ht1 := (huL_cont 0 h0T).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have hev : (fun r ↦ u L r) =ᶠ[𝓝[Ioc 0 T] 0] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun r hr ↦ hu.2.2.2.1 r hr
      exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev.symm)
    · exact hu.2.2.2.1 s ⟨hs0, hs.2⟩
  have hφ0 : φ 0 = 0 := by rw [← hu.2.2.2.2.1 0 h0L]; exact hu0_zero 0 h0T
  have hφL : φ L = 0 := by rw [← hu.2.2.2.2.1 L hLL]; exact huL_zero 0 h0T
  have hψ0 : ψ 0 = 0 := by
    rw [← hu.2.2.2.2.2 0 h0L]
    exact Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary hu0_zero h0T
  have hψL : ψ L = 0 := by
    rw [← hu.2.2.2.2.2 L hLL]
    exact Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary huL_zero h0T
  have hcontL : ContinuousOn
      (fun p : ℝ × ℝ ↦
        Wave1D.timeDerivWithin (Icc 0 T)
          (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) p.1 p.2 -
        a ^ 2 * Wave1D.spaceDerivWithin (Icc 0 L)
          (Wave1D.spaceDerivWithin (Icc 0 L) (fun s y ↦ u y s)) p.1 p.2)
      (Icc 0 T ×ˢ Icc 0 L) :=
    (Wave1D.continuousOn_timeDerivWithin_timeDerivWithin hu.1 hI hΩ).sub
      (continuousOn_const.mul (Wave1D.continuousOn_spaceDerivWithin_spaceDerivWithin hu.1 hI hΩ))
  have heq_open : EqOn
      (fun p : ℝ × ℝ ↦
        Wave1D.timeDerivWithin (Icc 0 T)
          (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) p.1 p.2 -
        a ^ 2 * Wave1D.spaceDerivWithin (Icc 0 L)
          (Wave1D.spaceDerivWithin (Icc 0 L) (fun s y ↦ u y s)) p.1 p.2)
      (uncurry fun t x ↦ f x t) (Ioo 0 T ×ˢ Ioo 0 L) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨hdt2, hdx2⟩ := wave_within_eq_open_on_Ioo hu.1 ht hx
    dsimp only [uncurry_apply_pair]
    rw [hdt2, hdx2]
    exact hu.2.1 x hx t ht
  have heq_closed := eqOn_Icc_of_open_continuousOn hT hL hcontL hf_cont heq_open
  have hut0_0 : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) 0 0 = 0 :=
    Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary
      (fun s hs ↦ Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary hu0_zero hs) h0T
  have hut0_L : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) 0 L = 0 :=
    Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary
      (fun s hs ↦ Wave1D.timeDerivWithin_eq_zero_of_eq_zero_boundary huL_zero hs) h0T
  have hsp_eq : ∀ y ∈ Icc 0 L, Wave1D.spaceDerivWithin (Icc 0 L) (fun s z ↦ u z s) 0 y =
      derivWithin φ (Icc 0 L) y := fun y hy ↦ by
    rw [Wave1D.spaceDerivWithin_def]
    exact derivWithin_congr (fun z hz ↦ hu.2.2.2.2.1 z hz) (hu.2.2.2.2.1 y hy)
  have hsp2_0 : Wave1D.spaceDerivWithin (Icc 0 L)
      (Wave1D.spaceDerivWithin (Icc 0 L) (fun s y ↦ u y s)) 0 0 =
      iteratedDerivWithin 2 φ (Icc 0 L) 0 := by
    rw [Wave1D.spaceDerivWithin_congrOn (v := fun _ y ↦ derivWithin φ (Icc 0 L) y) h0L hsp_eq,
      Wave1D.spaceDerivWithin_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hsp2_L : Wave1D.spaceDerivWithin (Icc 0 L)
      (Wave1D.spaceDerivWithin (Icc 0 L) (fun s y ↦ u y s)) 0 L =
      iteratedDerivWithin 2 φ (Icc 0 L) L := by
    rw [Wave1D.spaceDerivWithin_congrOn (v := fun _ y ↦ derivWithin φ (Icc 0 L) y) hLL hsp_eq,
      Wave1D.spaceDerivWithin_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have h00 := @heq_closed (0, 0) ⟨h0T, h0L⟩
  have hL0 := @heq_closed (0, L) ⟨h0T, hLL⟩
  dsimp only [uncurry_apply_pair] at h00 hL0
  rw [hut0_0, hsp2_0] at h00
  rw [hut0_L, hsp2_L] at hL0
  exact ⟨hφ0, hφL, hψ0, hψL, by linarith, by linarith⟩

/-- **Non-vacuity and exact closed-form witness (homogeneous-endpoint forcing)**: for `a = 1`,
`L = π`, `T = 1`, `φ(x) = sin x`, `ψ(x) = sin x`, and `f(x, t) = sin x`, all IBVP regularity and
compatibility hypotheses hold jointly, the analytical solution satisfies
`vibratingStringSol 1 π sin sin (fun x _ ↦ sin x) x t = (sin t + 1) * sin x` on `[0, π] × [0, 1]`,
and all three components are genuinely nonzero. -/
theorem vibratingString_nonvacuity_witness :
    IsVibratingStringSol 1 Real.pi 1 Real.sin Real.sin (fun x _ ↦ Real.sin x)
      (vibratingStringSol 1 Real.pi Real.sin Real.sin (fun x _ ↦ Real.sin x)) ∧
    (∀ x ∈ Icc 0 Real.pi, ∀ t ∈ Icc 0 1,
      vibratingStringSol 1 Real.pi Real.sin Real.sin (fun x _ ↦ Real.sin x) x t =
        (Real.sin t + 1) * Real.sin x) ∧
    vibratingStringSol 1 Real.pi Real.sin Real.sin (fun x _ ↦ Real.sin x) (Real.pi / 2) 1 =
      Real.sin 1 + 1 := by
  have hL : (0 : ℝ) < Real.pi := Real.pi_pos
  have hT : (0 : ℝ) < 1 := one_pos
  have hφ : ContDiffOn ℝ 2 Real.sin (Icc 0 Real.pi) := Real.contDiff_sin.contDiffOn
  have hφ0 : Real.sin 0 = 0 := Real.sin_zero
  have hφL : Real.sin Real.pi = 0 := Real.sin_pi
  have hφ2 : ∀ x, iteratedDeriv 2 Real.sin x = -Real.sin x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  have hcomp0 : (1 : ℝ) ^ 2 * iteratedDerivWithin 2 Real.sin (Icc 0 Real.pi) 0 +
      Real.sin 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      Real.contDiff_sin.contDiffAt (left_mem_Icc.2 hL.le), hφ2 0, Real.sin_zero]
    ring
  have hcompL : (1 : ℝ) ^ 2 * iteratedDerivWithin 2 Real.sin (Icc 0 Real.pi) Real.pi +
      Real.sin Real.pi = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      Real.contDiff_sin.contDiffAt (right_mem_Icc.2 hL.le), hφ2 Real.pi, Real.sin_pi]
    ring
  have hψ : ContDiffOn ℝ 1 Real.sin (Icc 0 Real.pi) := Real.contDiff_sin.contDiffOn
  have hf_cont : ContinuousOn (uncurry fun (_ : ℝ) x ↦ Real.sin x) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hf_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun x ↦ Real.sin x) (Icc 0 Real.pi) :=
    fun _ _ ↦ Real.contDiff_sin.contDiffOn
  have hfx_cont : ContinuousOn
      (uncurry fun (_ : ℝ) x ↦ derivWithin Real.sin (Icc 0 Real.pi) x)
      (Icc 0 1 ×ˢ Icc 0 Real.pi) := by
    have hcos : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos p.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    refine hcos.congr ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    dsimp only [uncurry_apply_pair]
    rw [(Real.hasDerivAt_sin x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
  have hthm := theorem_understanding hT hL one_ne_zero hφ hφ0 hφL hcomp0 hcompL hψ hφ0 hφL
    hf_cont hf_cd hfx_cont
  let u : ℝ → ℝ → ℝ := fun x t ↦ (Real.sin t + 1) * Real.sin x
  have hu_cd : ContDiff ℝ 2 (uncurry fun t x ↦ u x t) :=
    ((Real.contDiff_sin.comp contDiff_fst).add contDiff_const).mul
      (Real.contDiff_sin.comp contDiff_snd)
  have hu_sol : IsVibratingStringSol 1 Real.pi 1 Real.sin Real.sin (fun x _ ↦ Real.sin x) u := by
    refine ⟨hu_cd.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t _
      have hdt1 : (fun s ↦ deriv (fun r ↦ u x r) s) = fun s ↦ Real.cos s * Real.sin x := by
        ext s; exact (((Real.hasDerivAt_sin s).add_const 1).mul_const (Real.sin x)).deriv
      have hdt2 : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = -Real.sin t * Real.sin x := by
        rw [hdt1]
        exact (by simpa [neg_mul] using (Real.hasDerivAt_cos t).mul_const (Real.sin x) :
          HasDerivAt (fun s ↦ Real.cos s * Real.sin x) (-Real.sin t * Real.sin x) t).deriv
      have hdx1 : (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ (Real.sin t + 1) * Real.cos y := by
        ext y; exact ((Real.hasDerivAt_sin y).const_mul (Real.sin t + 1)).deriv
      have hdx2 : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x =
          -(Real.sin t + 1) * Real.sin x := by
        rw [hdx1]; rw [((Real.hasDerivAt_cos x).const_mul (Real.sin t + 1)).deriv]; ring
      rw [hdt2, hdx2]; ring
    · intro t _; simp [u]
    · intro t _; simp [u]
    · intro x _; simp [u]
    · intro x _
      have hd : HasDerivWithinAt (fun s ↦ u x s) (Real.cos 0 * Real.sin x) (Icc 0 1) 0 :=
        ((Real.hasDerivAt_sin 0).add_const 1).mul_const (Real.sin x) |>.hasDerivWithinAt
      rw [Wave1D.timeDerivWithin_def, hd.derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, zero_le_one⟩),
        Real.cos_zero, one_mul]
  have heq : ∀ x ∈ Icc 0 Real.pi, ∀ t ∈ Icc 0 1,
      vibratingStringSol 1 Real.pi Real.sin Real.sin (fun x _ ↦ Real.sin x) x t = u x t :=
    fun x hx t ht ↦ (hthm.2 u hu_sol x hx t ht).symm
  refine ⟨hthm.1, heq, ?_⟩
  have hev := heq (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ 1
    ⟨zero_le_one, le_rfl⟩
  simpa [u, Real.sin_pi_div_two] using hev

/-- **Non-vacuity witness with nonzero, time-varying boundary forcing**: for `a = 1`, `L = 1`,
`T = 1`, `φ(x) = x * (1 - x) / 2`, `ψ = 0`, and `f(x, t) = x * (1 - x) + t ^ 2 + 1`, we have
$f(0, t) = f(1, t) = t^2 + 1 \neq 0$ and $\phi''(0) = \phi''(1) = -1 \neq 0$ while the minimal
compatibility conditions $a^2 \phi''(0) + f(0, 0) = a^2 \phi''(1) + f(1, 0) = 0$ hold, and
`vibratingStringSol 1 1 φ 0 f` equals `(x * (1 - x) * (t ^ 2 + 1)) / 2` on `[0, 1] × [0, 1]`. -/
theorem vibratingString_boundaryForcing_nonvacuity_witness :
    let φ : ℝ → ℝ := fun x ↦ x * (1 - x) / 2
    let f : ℝ → ℝ → ℝ := fun x t ↦ x * (1 - x) + t ^ 2 + 1
    f 0 1 ≠ 0 ∧ f 1 1 ≠ 0 ∧
      iteratedDerivWithin 2 φ (Icc 0 1) 0 ≠ 0 ∧
      iteratedDerivWithin 2 φ (Icc 0 1) 1 ≠ 0 ∧
      IsVibratingStringSol 1 1 1 φ 0 f (vibratingStringSol 1 1 φ 0 f) ∧
      (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        vibratingStringSol 1 1 φ 0 f x t = x * (1 - x) * (t ^ 2 + 1) / 2) := by
  intro φ f
  have hL : (0 : ℝ) < 1 := one_pos
  have hT : (0 : ℝ) < 1 := one_pos
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const 2
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφL : φ 1 = 0 := by simp [φ]
  have hφ_d2 : ∀ x, iteratedDeriv 2 φ x = -1 := fun x ↦ by
    have hd1 : deriv φ = fun y ↦ 1 / 2 - y := by
      ext y
      have h : HasDerivAt φ (1 / 2 - y) y := by
        simpa [φ] using (((hasDerivAt_id y).mul
          ((hasDerivAt_id y).const_sub 1)).div_const 2).congr_deriv (by simp only [id_eq]; ring)
      exact h.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_id x).const_sub (1 / 2)).congr_deriv (by ring)).deriv
  have h0'' : iteratedDerivWithin 2 φ (Icc 0 1) 0 = -1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) hφ_cd.contDiffAt
      ⟨le_rfl, zero_le_one⟩, hφ_d2 0]
  have h1'' : iteratedDerivWithin 2 φ (Icc 0 1) 1 = -1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) hφ_cd.contDiffAt
      ⟨zero_le_one, le_rfl⟩, hφ_d2 1]
  have hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 1 ×ˢ Icc 0 1) :=
    (((continuous_snd.mul (continuous_const.sub continuous_snd)).add
      (continuous_fst.pow 2)).add continuous_const).continuousOn
  have hf_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun x ↦ f x t) (Icc 0 1) := fun _ _ ↦
    (((contDiff_id.mul (contDiff_const.sub contDiff_id)).add contDiff_const).add
      contDiff_const).contDiffOn
  have hfx_cont : ContinuousOn (uncurry fun t x ↦ derivWithin (fun y ↦ f y t) (Icc 0 1) x)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    have hlin : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - 2 * p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (continuous_const.sub (continuous_const.mul continuous_snd)).continuousOn
    refine hlin.congr fun ⟨t, x⟩ ⟨_, hx⟩ ↦ ?_
    dsimp only [uncurry_apply_pair]
    have hd : HasDerivAt (fun y ↦ f y t) (1 - 2 * x) x := by
      have h0 : HasDerivAt (fun y ↦ y * (1 - y)) (1 - 2 * x) x :=
        ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv
          (by simp only [id_eq]; ring)
      simpa [f] using (h0.add_const (t ^ 2)).add_const 1
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)
  have hthm := theorem_understanding hT hL one_ne_zero hφ_cd.contDiffOn hφ0 hφL
    (by rw [h0'']; norm_num [f]) (by rw [h1'']; norm_num [f])
    contDiffOn_const rfl rfl hf_cont hf_cd hfx_cont
  let u : ℝ → ℝ → ℝ := fun x t ↦ x * (1 - x) * (t ^ 2 + 1) / 2
  have hu_cd : ContDiff ℝ 2 (uncurry fun t x ↦ u x t) :=
    (((contDiff_snd.mul (contDiff_const.sub contDiff_snd)).mul
      ((contDiff_fst.pow 2).add contDiff_const)).div_const 2)
  have hu_sol : IsVibratingStringSol 1 1 1 φ 0 f u := by
    refine ⟨hu_cd.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t _
      have hdt1 : (fun s ↦ deriv (fun r ↦ u x r) s) = fun s ↦ x * (1 - x) * s := by
        ext s
        have h : HasDerivAt (fun r ↦ u x r) (x * (1 - x) * s) s := by
          have hp := ((((hasDerivAt_id s).mul (hasDerivAt_id s)).add_const 1).const_mul
            (x * (1 - x))).div_const 2
          simpa [u, pow_two] using hp.congr_deriv (by simp only [id_eq]; ring)
        exact h.deriv
      have hdt2 : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = x * (1 - x) := by
        rw [hdt1]; exact ((hasDerivAt_id t).const_mul (x * (1 - x)) |>.congr_deriv (by ring)).deriv
      have hdx1 : (fun y ↦ deriv (fun z ↦ u z t) y) =
          fun y ↦ (1 - 2 * y) * (t ^ 2 + 1) / 2 := by
        ext y
        have h : HasDerivAt (fun z ↦ u z t) ((1 - 2 * y) * (t ^ 2 + 1) / 2) y := by
          have h0 := ((hasDerivAt_id y).mul ((hasDerivAt_id y).const_sub 1)).mul_const (t ^ 2 + 1)
          simpa [u] using (h0.div_const 2).congr_deriv (by simp only [id_eq]; ring)
        exact h.deriv
      have hdx2 : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = -(t ^ 2 + 1) := by
        rw [hdx1]
        have h : HasDerivAt (fun y ↦ (1 - 2 * y) * (t ^ 2 + 1) / 2) (-(t ^ 2 + 1)) x := by
          have h0 := (((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const (t ^ 2 + 1)
          exact (h0.div_const 2).congr_deriv (by ring)
        exact h.deriv
      rw [hdt2, hdx2]; dsimp [f]; ring
    · intro t _; simp [u]
    · intro t _; simp [u]
    · intro x _; simp [u, φ]
    · intro x _
      have hd : HasDerivWithinAt (fun s ↦ u x s) 0 (Icc 0 1) 0 := by
        have hp := ((((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).add_const 1).const_mul
          (x * (1 - x))).div_const 2
        simpa [u, pow_two] using hp.hasDerivWithinAt
      rw [Wave1D.timeDerivWithin_def, hd.derivWithin (uniqueDiffOn_Icc hT 0 ⟨le_rfl, zero_le_one⟩)]
      rfl
  refine ⟨by norm_num [f], by norm_num [f], by rw [h0'']; norm_num, by rw [h1'']; norm_num,
    hthm.1, fun x hx t ht ↦ (hthm.2 u hu_sol x hx t ht).symm⟩

end Papers.arxiv_2405_17527

end

end
