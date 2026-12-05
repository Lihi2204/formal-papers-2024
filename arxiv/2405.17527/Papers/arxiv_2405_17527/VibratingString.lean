module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen
   Wang, Mingsheng Long, "Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE
   Solvers", arXiv:2405.17527 (v1), https://arxiv.org/abs/2405.17527. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.Basic
public import PaperLib.Analysis.Calculus.PeriodicExtension.OddPeriodic
public import Papers.arxiv_2405_17527.WaveOperators

import PaperLib.Analysis.PDE.Wave1D.Cone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Solution of the Inhomogeneous Vibrating String IBVP

This module formalizes Section 3.1 (`\label{eq:1a}`–`\label{eq:1c}`) and the completion of
Appendix B (`\label{appendix:proof}`,
lines 800–918) of Zhou et al. (2025):

* `IsVibratingStringSol`: classical $C^2([0, T] \times [0, L])$ solution predicate for the
  inhomogeneous Dirichlet IBVP (1a)–(1c).
* `IsUpperHalfWaveSol`: classical $C^2([0, T] \times \mathbb{R})$ solution predicate for the
  odd-periodically extended upper-half-plane Cauchy problem (8).
* `oddPeriodicForce` and `vibratingStringSol`: the odd $2L$-periodic forcing extension
  $F(\cdot, t)$ and explicit analytical solution $u(x, t) = (U_1 + U_2 + U_3)(x, t)$.
* `lemma_integral_on_Icc`: Lemma 1 on $\mathbb{R} \times [0, T]$.
* `vibratingStringSol_isUpperHalfWaveSol`, `eqOn_upperHalfWaveSol_of_isUpperHalfWaveSol`,
  `vibratingStringSol_odd`, `vibratingStringSol_periodic`, `vibratingStringSol_int_mul_eq_zero`:
  upper-half-plane Cauchy existence/uniqueness, odd $2L$-periodicity, and lattice vanishing
  $U(k L, t) = 0$.
* `vibratingStringSol_isVibratingStringSol`, `eqOn_vibratingStringSol_of_isVibratingStringSol`,
  `theorem_understanding`: existence, explicit integral representation, and uniqueness for
  Theorem 1.
* `compatibility_of_isVibratingStringSol` and `vibratingString_nonvacuity_witness`: necessity of
  the endpoint compatibility conditions and a closed-form nonzero trigonometric witness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_17527

open Filter Function MeasureTheory PaperLib Set Topology
open scoped ContDiff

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
@[simp]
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
Cauchy problem (8):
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
@[simp]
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

/-- Explicit analytical solution formula for the vibrating string IBVP (Theorem 1), constructed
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

/-- Explicit Theorem 1 three-term integral expansion of
`vibratingStringSol a L φ ψ f x t`. -/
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

private lemma oddPeriodicExtend_eq_neg_reflect_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hgL : g L = 0) {x : ℝ} (hx : x ∈ Icc L (2 * L)) :
    PeriodicExtension.oddPeriodicExtend L g x = -g (2 * L - x) := by
  have hper := PeriodicExtension.periodic_oddPeriodicExtend hL.ne' g
  have hodd := PeriodicExtension.odd_oddPeriodicExtend hL hg0 hgL
  have hshift : x - 2 * L + 2 * L = x := by ring
  have hmem : 2 * L - x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  calc PeriodicExtension.oddPeriodicExtend L g x
      = PeriodicExtension.oddPeriodicExtend L g (x - 2 * L) := by
          conv_lhs => rw [← hshift]
          exact hper (x - 2 * L)
    _ = -PeriodicExtension.oddPeriodicExtend L g (2 * L - x) := by
          have := hodd (2 * L - x)
          rw [show -(2 * L - x) = x - 2 * L by ring] at this
          exact this
    _ = -g (2 * L - x) := by
          rw [PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hmem]

private lemma continuousOn_Icc_periodic_param {L T : ℝ} (hL : 0 < L) {H : ℝ → ℝ → ℝ}
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (H t) (2 * L))
    (hH_neg : ContinuousOn (uncurry H) (Icc 0 T ×ˢ Icc (-L) L))
    (hH_pos : ContinuousOn (uncurry H) (Icc 0 T ×ˢ Icc 0 (2 * L))) :
    ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let k : ℤ := ⌊x₀ / (2 * L)⌋
  let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - (k : ℝ) * (2 * L))
  have hshift_cont : Continuous shift :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have heq_shift : EqOn (uncurry H) (uncurry H ∘ shift) (Icc 0 T ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp only [Function.comp_def, uncurry_apply_pair, shift]
    have hp := (hper t ht).int_mul (-k) x
    have hadd : x + ((-k : ℤ) : ℝ) * (2 * L) = x - (k : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [← hadd, hp]
  have hx₀_mod : x₀ - (k : ℝ) * (2 * L) ∈ Ico 0 (2 * L) := by
    have h2L : (0 : ℝ) < 2 * L := by linarith
    have hfloor := Int.floor_le (x₀ / (2 * L))
    have hceil := Int.lt_floor_add_one (x₀ / (2 * L))
    have h1 : (k : ℝ) * (2 * L) ≤ x₀ := (le_div_iff₀ h2L).mp hfloor
    have h2 : x₀ < ((k : ℝ) + 1) * (2 * L) := (div_lt_iff₀ h2L).mp hceil
    exact ⟨by linarith, by linarith⟩
  by_cases hlt : x₀ - (k : ℝ) * (2 * L) < L
  · let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc ((k : ℝ) * (2 * L) - L) ((k : ℝ) * (2 * L) + L)
    have hU_mem : U ∈ 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀) := by
      refine mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioo ((k : ℝ) * (2 * L) - L) ((k : ℝ) * (2 * L) + L),
          isOpen_univ.prod isOpen_Ioo,
          ⟨trivial, by linarith [hx₀_mod.1], by linarith⟩, ?_⟩
      rintro ⟨t, x⟩ ⟨⟨_, hx⟩, ⟨ht, _⟩⟩
      exact ⟨ht, hx.1.le, hx.2.le⟩
    have hcontU : ContinuousOn (uncurry H ∘ shift) U := by
      refine hH_neg.comp hshift_cont.continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩
      exact ⟨ht, by dsimp [shift]; linarith, by dsimp [shift]; linarith⟩
    have hpt := hcontU (t₀, x₀) ⟨ht₀, by linarith [hx₀_mod.1], by linarith⟩
    exact (hpt.mono_of_mem_nhdsWithin hU_mem).congr heq_shift (heq_shift ⟨ht₀, trivial⟩)
  · let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc ((k : ℝ) * (2 * L)) ((k : ℝ) * (2 * L) + 2 * L)
    have hge : L ≤ x₀ - (k : ℝ) * (2 * L) := not_lt.mp hlt
    have hU_mem : U ∈ 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀) := by
      refine mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioo ((k : ℝ) * (2 * L)) ((k : ℝ) * (2 * L) + 2 * L),
          isOpen_univ.prod isOpen_Ioo,
          ⟨trivial, by linarith, by linarith [hx₀_mod.2]⟩, ?_⟩
      rintro ⟨t, x⟩ ⟨⟨_, hx⟩, ⟨ht, _⟩⟩
      exact ⟨ht, hx.1.le, hx.2.le⟩
    have hcontU : ContinuousOn (uncurry H ∘ shift) U := by
      refine hH_pos.comp hshift_cont.continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩
      exact ⟨ht, by dsimp [shift]; linarith, by dsimp [shift]; linarith⟩
    have hpt := hcontU (t₀, x₀) ⟨ht₀, by linarith, by linarith [hx₀_mod.2]⟩
    exact (hpt.mono_of_mem_nhdsWithin hU_mem).congr heq_shift (heq_shift ⟨ht₀, trivial⟩)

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

private lemma deriv_oddPeriodicExtend_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) x := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc 0 L) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) x) (Icc 0 L) x :=
    (hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) x) (Icc 0 L) x :=
    hdg.congr (fun y hy ↦ PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hy)
      (PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hx)
  have hu := uniqueDiffOn_Icc hL x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

private lemma deriv_oddPeriodicExtend_neg_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc (-L) 0) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) (-x) := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hneg_lt : -L < (0 : ℝ) := by linarith
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc (-L) 0) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hx_mem : -x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) (-x)) (Icc 0 L) (-x) :=
    (hg.differentiableOn one_ne_zero (-x) hx_mem).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Icc (-L) 0) (Icc 0 L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcomp : HasDerivWithinAt (fun y ↦ -g (-y))
      (derivWithin g (Icc 0 L) (-x)) (Icc (-L) 0) x := by
    have hc := ((hdg.comp x (hasDerivWithinAt_id x (Icc (-L) 0)).neg hmap).neg).congr_deriv
      (by ring)
    exact hc
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) (-x)) (Icc (-L) 0) x :=
    hcomp.congr (fun y hy ↦ PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc hL hg0 hy)
      (PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc hL hg0 hx)
  have hu := uniqueDiffOn_Icc hneg_lt x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

private lemma deriv_oddPeriodicExtend_Icc_right {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc L (2 * L)) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) (2 * L - x) := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hL2 : L < 2 * L := by linarith
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc L (2 * L)) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hx_mem : 2 * L - x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) (2 * L - x)) (Icc 0 L) (2 * L - x) :=
    (hg.differentiableOn one_ne_zero (2 * L - x) hx_mem).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ 2 * L - y) (Icc L (2 * L)) (Icc 0 L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ 2 * L - y) (-1) (Icc L (2 * L)) x :=
    ((hasDerivWithinAt_id x (Icc L (2 * L))).const_sub (2 * L)).congr_deriv (by ring)
  have hcomp : HasDerivWithinAt (fun y ↦ -g (2 * L - y))
      (derivWithin g (Icc 0 L) (2 * L - x)) (Icc L (2 * L)) x := by
    have hc := ((hdg.comp x hlin hmap).neg).congr_deriv (by ring)
    exact hc
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) (2 * L - x)) (Icc L (2 * L)) x :=
    hcomp.congr (fun y hy ↦ oddPeriodicExtend_eq_neg_reflect_Icc hL hg0 hgL hy)
      (oddPeriodicExtend_eq_neg_reflect_Icc hL hg0 hgL hx)
  have hu := uniqueDiffOn_Icc hL2 x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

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

/-! ### 3. PDE Bridge, Upper-Half-Plane Cauchy Problem, and Theorem 1 -/

private lemma wave_within_eq_open_on_Ioo {T X_A X_B : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc X_A X_B))
    {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo X_A X_B) :
    Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) t x =
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
    Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) t x =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  have hT : 0 < T := ht.1.trans ht.2
  have hAB : X_A < X_B := hx.1.trans hx.2
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have ht_nhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hx_nhds : Icc X_A X_B ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hdt_ev : (fun s ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r y ↦ u y r) s x) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun r ↦ u x r) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hd := Wave1D.hasDerivWithinAt_timeDerivWithin hu hI (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self hx)
    rw [Wave1D.timeDerivWithin_def, hd.derivWithin (hI s (Ioo_subset_Icc_self hs)),
      (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) t x =
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by
    have h1 := ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hu hI hΩ
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)).hasDerivAt ht_nhds).deriv
    rw [← h1]
    exact Filter.EventuallyEq.deriv_eq hdt_ev
  have hdx_ev : (fun y ↦ Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r z ↦ u z r) t y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ u z t) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hd := Wave1D.hasDerivWithinAt_spaceDerivWithin hu hΩ (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hy)
    rw [Wave1D.spaceDerivWithin_def, hd.derivWithin (hΩ y (Ioo_subset_Icc_self hy)),
      (hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv]
  have hdx2 : Wave1D.spaceDerivWithin (Icc X_A X_B)
      (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) t x =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
    have h1 := ((Wave1D.hasDerivWithinAt_spaceDerivWithin_space hu hI hΩ
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)).hasDerivAt hx_nhds).deriv
    rw [← h1]
    exact Filter.EventuallyEq.deriv_eq hdx_ev
  exact ⟨hdt2, hdx2⟩

private lemma eqOn_Icc_of_open_continuousOn {T X_A X_B : ℝ} (hT : 0 < T) (hAB : X_A < X_B)
    {L R : ℝ × ℝ → ℝ} (hL : ContinuousOn L (Icc 0 T ×ˢ Icc X_A X_B))
    (hR : ContinuousOn R (Icc 0 T ×ˢ Icc X_A X_B))
    (heq : EqOn L R (Ioo 0 T ×ˢ Ioo X_A X_B)) :
    EqOn L R (Icc 0 T ×ˢ Icc X_A X_B) := by
  intro p hp
  have hsub : Ioo 0 T ×ˢ Ioo X_A X_B ⊆ Icc 0 T ×ˢ Icc X_A X_B :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : closure (Ioo 0 T ×ˢ Ioo X_A X_B) = Icc 0 T ×ˢ Icc X_A X_B := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hAB.ne]
  have hmem : p ∈ closure (Ioo 0 T ×ˢ Ioo X_A X_B) := hcl ▸ hp
  have : (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have htL : Tendsto L (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p) (𝓝 (L p)) :=
    (hL p hp).mono_left (nhdsWithin_mono p hsub)
  have htR : Tendsto R (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p) (𝓝 (R p)) :=
    (hR p hp).mono_left (nhdsWithin_mono p hsub)
  have hev : L =ᶠ[𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p] R :=
    eventually_nhdsWithin_of_forall fun q hq ↦ heq hq
  exact tendsto_nhds_unique htL (htR.congr' hev.symm)

private lemma isWave1DSolOn_Icc_of_open_hom {a T X_A X_B : ℝ} (hT : 0 < T) (hAB : X_A < X_B)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc X_A X_B))
    (hpde : ∀ x ∈ Ioo X_A X_B, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = 0) :
    Wave1D.IsWave1DSolOn a (Icc 0 T) (Icc X_A X_B) (fun t x ↦ u x t) := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  refine ⟨hu, ?_⟩
  have heq_open : EqOn
      (uncurry (Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s))))
      (fun p ↦ a ^ 2 * Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) p.1 p.2)
      (Ioo 0 T ×ˢ Ioo X_A X_B) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨hdt2, hdx2⟩ := wave_within_eq_open_on_Ioo hu ht hx
    dsimp only [uncurry_apply_pair]
    rw [hdt2, hdx2]
    exact sub_eq_zero.mp (hpde x hx t ht)
  have hcontL := Wave1D.continuousOn_timeDerivWithin_timeDerivWithin hu hI hΩ
  have hcontR : ContinuousOn
      (fun p : ℝ × ℝ ↦ a ^ 2 * Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) p.1 p.2)
      (Icc 0 T ×ˢ Icc X_A X_B) :=
    continuousOn_const.mul (Wave1D.continuousOn_spaceDerivWithin_spaceDerivWithin hu hI hΩ)
  have heq_closed := eqOn_Icc_of_open_continuousOn hT hAB hcontL hcontR heq_open
  intro t ht x hx
  exact @heq_closed (t, x) ⟨ht, hx⟩

private lemma isWave1DSolOn_abs_iff (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) :
    Wave1D.IsWave1DSolOn |a| I Ω u ↔ Wave1D.IsWave1DSolOn a I Ω u := by
  simp [Wave1D.isWave1DSolOn_iff, sq_abs]

/-- **Lemma 1 on $\mathbb{R} \times [0, T]$** (`\label{lemma:integral}` / eq. (9)): any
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

/-- **Extended upper-half-plane Cauchy existence** (eq. (8)): under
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

/-- Spatial oddness of `vibratingStringSol a L φ ψ f · t` for `t ∈ [0, T]` (Appendix B,
line 914). -/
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

/-- Spatial `(2 * L)`-periodicity of `vibratingStringSol a L φ ψ f · t` (Appendix B,
line 914). -/
theorem vibratingStringSol_periodic {a L : ℝ} (hL : L ≠ 0) (φ ψ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (t : ℝ) :
    Function.Periodic (fun x ↦ vibratingStringSol a L φ ψ f x t) (2 * L) :=
  waveCauchySol_periodic_of_periodic
    (PeriodicExtension.periodic_oddPeriodicExtend hL φ)
    (PeriodicExtension.periodic_oddPeriodicExtend hL ψ)
    (fun τ ↦ oddPeriodicForce_periodic hL f τ) t

/-- Lattice vanishing $U(k L, t) = 0$ for all $k \in \mathbb{Z}$ and $t \in [0, T]$ (Appendix B,
line 914). -/
theorem vibratingStringSol_int_mul_eq_zero {a L T : ℝ} (hL : 0 < L) {φ ψ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (hφ0 : φ 0 = 0) (hφL : φ L = 0) (hψ0 : ψ 0 = 0) (hψL : ψ L = 0)
    (hf0 : ∀ τ ∈ Icc 0 T, f 0 τ = 0) (hfL : ∀ τ ∈ Icc 0 T, f L τ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℤ) :
    vibratingStringSol a L φ ψ f ((k : ℝ) * L) t = 0 :=
  odd_periodic_int_mul_eq_zero
    (vibratingStringSol_odd hL hφ0 hφL hψ0 hψL hf0 hfL ht)
    (vibratingStringSol_periodic hL.ne' φ ψ f t) k

/-- **Theorem 1 existence**: `vibratingStringSol a L φ ψ f`
solves the inhomogeneous vibrating string Dirichlet IBVP (1a)–(1c) on `[0, L] × [0, T]`. -/
theorem vibratingStringSol_isVibratingStringSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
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
    have h0 := vibratingStringSol_int_mul_eq_zero (a := a) hL hφ0 hφL hψ0 hψL hf0 hfL
      (Ioc_subset_Icc_self ht) 0
    simpa using h0
  · intro t ht
    have h1 := vibratingStringSol_int_mul_eq_zero (a := a) hL hφ0 hφL hψ0 hψL hf0 hfL
      (Ioc_subset_Icc_self ht) 1
    simpa using h1
  · intro x hx
    rw [hU.2.2.1 x]
    exact PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hφL hx
  · intro x hx
    rw [hU.2.2.2 x]
    exact PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hψL hx

/-- **Theorem 1 uniqueness**: any two classical solutions of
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

/-- **Theorem 1**: under classical regularity and endpoint
compatibility, the inhomogeneous vibrating string Dirichlet IBVP (1a)–(1c) admits a unique
classical solution on `[0, L] × [0, T]`, given explicitly by the odd $2L$-periodic d'Alembert +
Duhamel formula `vibratingStringSol a L φ ψ f`. -/
theorem theorem_understanding {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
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
    IsVibratingStringSol a L T φ ψ f (vibratingStringSol a L φ ψ f) ∧
      ∀ v : ℝ → ℝ → ℝ, IsVibratingStringSol a L T φ ψ f v →
        ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, v x t = vibratingStringSol a L φ ψ f x t := by
  have hsol := vibratingStringSol_isVibratingStringSol hT hL ha hφ hφ0 hφL hφ0'' hφL'' hψ hψ0
    hψL hf_cont hf_cd hfx_cont hf0 hfL
  refine ⟨hsol, fun v hv x hx t ht ↦ ?_⟩
  exact eqOn_of_isVibratingStringSol hT hL hv hsol hx ht

/-! ### 4. Endpoint Compatibility Necessity and Non-Vacuity Witness -/

/-- Any classical solution of `IsVibratingStringSol a L T φ ψ f` ($0 < L$, $0 < T$) forces
$\phi(0) = \phi(L) = 0$ and $\psi(0) = \psi(L) = 0$; moreover, when $a \neq 0$ and $f$ is
continuous at the initial corners $(0, 0)$ and $(L, 0)$ with $f(0, 0) = f(L, 0) = 0$, it forces
$\phi''(0) = \phi''(L) = 0$ within $[0, L]$. -/
theorem compatibility_of_isVibratingStringSol {a L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : a ≠ 0) {φ ψ : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    (hu : IsVibratingStringSol a L T φ ψ f u)
    (hf_cont : ContinuousOn (uncurry fun t x ↦ f x t) (Icc 0 T ×ˢ Icc 0 L))
    (hf00 : f 0 0 = 0) (hfL0 : f L 0 = 0) :
    φ 0 = 0 ∧ φ L = 0 ∧ ψ 0 = 0 ∧ ψ L = 0 ∧
      iteratedDerivWithin 2 φ (Icc 0 L) 0 = 0 ∧
      iteratedDerivWithin 2 φ (Icc 0 L) L = 0 := by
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
  have hcl_Ioc : (0 : ℝ) ∈ closure (Ioc 0 T) := by
    rw [closure_Ioc hT.ne]
    exact h0T
  have hu0_zero : ∀ s ∈ Icc 0 T, u 0 s = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_Ioc
      have ht1 : Tendsto (fun r ↦ u 0 r) (𝓝[Ioc 0 T] 0) (𝓝 (u 0 0)) :=
        (hu0_cont 0 h0T).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have ht2 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Ioc 0 T] 0) (𝓝 0) := tendsto_const_nhds
      have hev : (fun r ↦ u 0 r) =ᶠ[𝓝[Ioc 0 T] 0] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun r hr ↦ hu.2.2.1 r hr
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    · exact hu.2.2.1 s ⟨hs0, hs.2⟩
  have huL_zero : ∀ s ∈ Icc 0 T, u L s = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_Ioc
      have ht1 : Tendsto (fun r ↦ u L r) (𝓝[Ioc 0 T] 0) (𝓝 (u L 0)) :=
        (huL_cont 0 h0T).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have ht2 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Ioc 0 T] 0) (𝓝 0) := tendsto_const_nhds
      have hev : (fun r ↦ u L r) =ᶠ[𝓝[Ioc 0 T] 0] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun r hr ↦ hu.2.2.2.1 r hr
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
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
  rw [hut0_0, hsp2_0, hf00, zero_sub, neg_eq_zero, mul_eq_zero] at h00
  rw [hut0_L, hsp2_L, hfL0, zero_sub, neg_eq_zero, mul_eq_zero] at hL0
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  exact ⟨hφ0, hφL, hψ0, hψL, h00.resolve_left ha2, hL0.resolve_left ha2⟩

/-- **Non-vacuity and exact closed-form witness**: for `a = 1`, `L = π`, `T = 1`,
`φ(x) = sin x`, `ψ(x) = sin x`, and `f(x, t) = sin x`, all Theorem 1 regularity and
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
  have hφ0'' : iteratedDerivWithin 2 Real.sin (Icc 0 Real.pi) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      Real.contDiff_sin.contDiffAt (left_mem_Icc.2 hL.le), hφ2 0, Real.sin_zero, neg_zero]
  have hφL'' : iteratedDerivWithin 2 Real.sin (Icc 0 Real.pi) Real.pi = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      Real.contDiff_sin.contDiffAt (right_mem_Icc.2 hL.le), hφ2 Real.pi, Real.sin_pi, neg_zero]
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
  have hthm := theorem_understanding hT hL one_ne_zero hφ hφ0 hφL hφ0'' hφL'' hψ hφ0 hφL
    hf_cont hf_cd hfx_cont (fun _ _ ↦ Real.sin_zero) (fun _ _ ↦ Real.sin_pi)
  let u : ℝ → ℝ → ℝ := fun x t ↦ (Real.sin t + 1) * Real.sin x
  have hu_cd : ContDiff ℝ 2 (uncurry fun t x ↦ u x t) :=
    ((Real.contDiff_sin.comp contDiff_fst).add contDiff_const).mul
      (Real.contDiff_sin.comp contDiff_snd)
  have hu_sol : IsVibratingStringSol 1 Real.pi 1 Real.sin Real.sin (fun x _ ↦ Real.sin x) u := by
    refine ⟨hu_cd.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ t _
      have hdt1 : (fun s ↦ deriv (fun r ↦ u x r) s) = fun s ↦ Real.cos s * Real.sin x := by
        ext s
        have hd := ((Real.hasDerivAt_sin s).add_const 1).mul_const (Real.sin x)
        exact hd.deriv
      have hdt2 : deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = -Real.sin t * Real.sin x := by
        rw [hdt1]
        have hd : HasDerivAt (fun s ↦ Real.cos s * Real.sin x)
            (-Real.sin t * Real.sin x) t := by
          simpa [neg_mul] using (Real.hasDerivAt_cos t).mul_const (Real.sin x)
        exact hd.deriv
      have hdx1 : (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ (Real.sin t + 1) * Real.cos y := by
        ext y
        exact ((Real.hasDerivAt_sin y).const_mul (Real.sin t + 1)).deriv
      have hdx2 : deriv (fun y ↦ deriv (fun z ↦ u z t) y) x =
          -(Real.sin t + 1) * Real.sin x := by
        rw [hdx1]
        have hd := (Real.hasDerivAt_cos x).const_mul (Real.sin t + 1)
        rw [hd.deriv]
        ring
      rw [hdt2, hdx2]
      ring
    · intro t _
      simp [u]
    · intro t _
      simp [u]
    · intro x _
      simp [u]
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

end Papers.arxiv_2405_17527

end

end
