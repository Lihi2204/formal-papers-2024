module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serdar Çite, Oğul Esen, "Locally Conformal
   Higher Order Lagrangian Dynamics", arXiv:2411.17300 (v1), https://arxiv.org/abs/2411.17300v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17300/README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# Locally Conformal First- and Second-Order Lagrangian Dynamics

This module formalizes Sections 3, 4, and 5 of Serdar Çite and Oğul Esen,
*Locally Conformal Higher Order Lagrangian Dynamics* (`arXiv:2411.17300v1`), covering
first-order locally conformal Euler–Lagrange equations, the local Legendre transformation,
higher-order preliminaries, and second-order locally conformal Euler–Lagrange equations.

## Main declarations

* `conformalLagrangian1`: local first-order Lagrangian `L_α(q, v) = exp(-σ(q)) * L(q, v)` on a
  space `E`.
* `linearLegendreMap_conformalLagrangian1`: scaling of `TauCeti.linearLegendreMap` under a
  position-dependent conformal factor.
* `eulerLagrange1`, `conformalForcing1`: coordinate first-order Euler–Lagrange operator and
  conformal forcing operator `𝒜¹_i[L]`.
* `locallyConformalEulerLagrange1_iff`: **Proposition 3.1**, equivalence between the local
  Euler–Lagrange equations for `exp(-σ) L` and
  `eulerLagrange1 L q t i = conformalForcing1 σ L q t i`.
* `conformalForcing1_const`: vanishing of `𝒜¹_i[L]` for constant conformal factors, recovering
  the classical Euler–Lagrange equations.
* `conformalLagrangian2`: local second-order Lagrangian `L_α(q, v, a) = exp(-σ(q)) * L(q, v, a)`.
* `eulerLagrange2`, `conformalForcing2`: coordinate second-order Euler–Lagrange operator and
  conformal forcing operator `𝒜²_i[L]`.
* `eulerLagrange2_conformalLagrangian2_expanded`: expanded variational equation for `exp(-σ) L`.
* `locallyConformalEulerLagrange2_iff`: **Proposition 5.1**, equivalence between the local
  second-order Euler–Lagrange equations for `exp(-σ) L` and
  `eulerLagrange2 L q t i = conformalForcing2 σ L q t i`.
* `conformalForcing2_const`, `conformalForcing2_of_accel_indep`: reductions of Proposition 5.1 to
  the classical second-order Euler–Lagrange equations (constant `σ`) and to Proposition 3.1
  (acceleration-independent `L`).

## Source correspondence

* Section 3:
  - Chart gluing: `conformalLagrangian1_overlap`
  - Local Lagrangian: `conformalLagrangian1`
  - Proposition 3.1: `conformalForcing1`,
    `eulerLagrange1_conformalLagrangian1`, `locallyConformalEulerLagrange1_iff`
  - Local Legendre map: `linearLegendreMap_conformalLagrangian1`,
    `linearLegendreMap_conformalLagrangian1_coord`
  - Classical limit: `conformalForcing1_const`,
    `eulerLagrange1_conformalLagrangian1_const_iff`
* Section 4:
  - Second-order Euler–Lagrange expression: `eulerLagrange2`
* Section 5:
  - Local second-order equations and gluing: `conformalLagrangian2`,
    `conformalLagrangian2_overlap`
  - Expanded variational equation: `eulerLagrange2_conformalLagrangian2_expanded`
  - Proposition 5.1:
    `conformalForcing2`, `eulerLagrange2_conformalLagrangian2`, `locallyConformalEulerLagrange2_iff`
  - Trivial-factor and acceleration-independent reductions: `conformalForcing2_const`,
    `conformalForcing2_of_accel_indep`, `locallyConformalEulerLagrange2_of_accel_indep_iff`

All theorems are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17300

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### Coordinate calculus helpers -/

private lemma pi_basis_expansion {r : ℕ} (v : Fin r → ℝ) :
    v = ∑ j : Fin r, v j • Pi.single j 1 := by
  ext i
  simp [Pi.single_apply]

private lemma fderiv_pi_eq_sum {r : ℕ} (f : (Fin r → ℝ) → ℝ) (x v : Fin r → ℝ) :
    fderiv ℝ f x v = ∑ j : Fin r, fderiv ℝ f x (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_basis_expansion v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_fderiv_pi_eq_sum {r : ℕ} {f : (Fin r → ℝ) → ℝ} {x : Fin r → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : Fin r → ℝ) :
    fderiv ℝ (fderiv ℝ f) x v w =
      ∑ k : Fin r, ∑ l : Fin r,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single l 1)) x (Pi.single k 1) * v k * w l := by
  have hcomp (k l : Fin r) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single l 1)) x (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    have hc : HasFDerivAt
        (fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1) (fderiv ℝ f y))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).hasFDerivAt.comp x hf.hasFDerivAt
    exact congrArg (fun L ↦ L (Pi.single k 1)) hc.fderiv
  conv_lhs => rw [pi_basis_expansion v]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply]
  conv_lhs => rw [pi_basis_expansion w]
  rw [map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, hcomp]
  ring

private lemma deriv_comp_pi {r : ℕ} {f : (Fin r → ℝ) → ℝ} {γ : ℝ → Fin r → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ f (γ s)) t =
      ∑ j : Fin r, fderiv ℝ f (γ t) (Pi.single j 1) * deriv γ t j := by
  have h1 : HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ t) (deriv γ t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [h1.deriv, fderiv_pi_eq_sum]

private lemma iteratedDeriv_two_comp_pi {r : ℕ} {f : (Fin r → ℝ) → ℝ} {γ : ℝ → Fin r → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (γ t)) (hγ : ContDiffAt ℝ 2 γ t) :
    iteratedDeriv 2 (fun s ↦ f (γ s)) t =
      (∑ k : Fin r, ∑ l : Fin r,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single l 1)) (γ t) (Pi.single k 1) *
          deriv γ t k * deriv γ t l) +
        ∑ k : Fin r, fderiv ℝ f (γ t) (Pi.single k 1) * iteratedDeriv 2 γ t k := by
  have h1 : iteratedDeriv 2 (f ∘ γ) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (deriv γ t) (deriv γ t) +
        fderiv ℝ f (γ t) (iteratedDeriv 2 γ t) :=
    TauCeti.iteratedDeriv_two_comp hf hγ
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (γ t) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [show (fun s ↦ f (γ s)) = f ∘ γ from rfl, h1, fderiv_fderiv_pi_eq_sum hfd,
    fderiv_pi_eq_sum]

private lemma deriv_exp_neg_comp {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ (q t)) (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ Real.exp (-σ (q s))) t =
      -Real.exp (-σ (q t)) *
        ∑ k : Fin r, fderiv ℝ σ (q t) (Pi.single k 1) * deriv q t k := by
  have h1 : HasDerivAt (fun s ↦ σ (q s)) (deriv (fun s ↦ σ (q s)) t) t :=
    (hσ.comp t hq).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ Real.exp (-σ (q s)))
      (Real.exp (-σ (q t)) * (-deriv (fun s ↦ σ (q s)) t)) t :=
    (h1.neg).exp
  rw [h2.deriv, deriv_comp_pi hσ hq]
  ring

private lemma iteratedDeriv_two_exp_neg_comp {r : ℕ} {σ : (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    {t : ℝ} (hσ : ContDiffAt ℝ 2 σ (q t)) (hq : ContDiffAt ℝ 2 q t) :
    iteratedDeriv 2 (fun s ↦ Real.exp (-σ (q s))) t =
      Real.exp (-σ (q t)) *
        ((∑ k : Fin r, ∑ l : Fin r,
            fderiv ℝ σ (q t) (Pi.single k 1) * fderiv ℝ σ (q t) (Pi.single l 1) *
              deriv q t k * deriv q t l) -
          (∑ k : Fin r, fderiv ℝ σ (q t) (Pi.single k 1) * iteratedDeriv 2 q t k) -
          (∑ k : Fin r, ∑ l : Fin r,
            fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1) *
              deriv q t k * deriv q t l)) := by
  have hexp : ContDiff ℝ 2 (fun u : ℝ ↦ Real.exp (-u)) :=
    (contDiff_neg.exp).of_le le_top
  have hσq : ContDiffAt ℝ 2 (σ ∘ q) t := hσ.comp t hq
  have hcomp : iteratedDeriv 2 ((fun u : ℝ ↦ Real.exp (-u)) ∘ (σ ∘ q)) t =
      fderiv ℝ (fderiv ℝ (fun u : ℝ ↦ Real.exp (-u))) (σ (q t))
        (deriv (σ ∘ q) t) (deriv (σ ∘ q) t) +
        fderiv ℝ (fun u : ℝ ↦ Real.exp (-u)) (σ (q t)) (iteratedDeriv 2 (σ ∘ q) t) :=
    TauCeti.iteratedDeriv_two_comp hexp.contDiffAt hσq
  have hd1 (u : ℝ) : deriv (fun x : ℝ ↦ Real.exp (-x)) u = -Real.exp (-u) := by
    simpa using ((hasDerivAt_id' u).neg.exp).deriv
  have hfd1 : fderiv ℝ (fun u : ℝ ↦ Real.exp (-u)) (σ (q t))
      (iteratedDeriv 2 (σ ∘ q) t) =
      -Real.exp (-σ (q t)) * iteratedDeriv 2 (σ ∘ q) t := by
    rw [fderiv_eq_smul_deriv, hd1, smul_eq_mul]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ (fun u : ℝ ↦ Real.exp (-u))) (σ (q t))
      (deriv (σ ∘ q) t) (deriv (σ ∘ q) t) =
      Real.exp (-σ (q t)) * (deriv (σ ∘ q) t * deriv (σ ∘ q) t) := by
    have hfd_eq : fderiv ℝ (fun u : ℝ ↦ Real.exp (-u)) =
        fun y ↦ (-Real.exp (-y)) • ContinuousLinearMap.id ℝ ℝ := by
      funext y
      refine ContinuousLinearMap.ext fun a ↦ ?_
      rw [fderiv_eq_smul_deriv, hd1, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        smul_eq_mul, mul_comm]
    have hfd_deriv : HasDerivAt (fderiv ℝ (fun u : ℝ ↦ Real.exp (-u)))
        (Real.exp (-σ (q t)) • ContinuousLinearMap.id ℝ ℝ) (σ (q t)) := by
      rw [hfd_eq]
      simpa using (((hasDerivAt_id' (σ (q t))).neg.exp).neg).smul_const
        (ContinuousLinearMap.id ℝ ℝ)
    rw [fderiv_eq_smul_deriv, hfd_deriv.deriv, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hsq : deriv (σ ∘ q) t * deriv (σ ∘ q) t =
      ∑ k : Fin r, ∑ l : Fin r,
        fderiv ℝ σ (q t) (Pi.single k 1) * fderiv ℝ σ (q t) (Pi.single l 1) *
          deriv q t k * deriv q t l := by
    rw [show (σ ∘ q) = fun s ↦ σ (q s) from rfl,
      deriv_comp_pi (hσ.differentiableAt two_ne_zero) (hq.differentiableAt two_ne_zero),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  change iteratedDeriv 2 ((fun u : ℝ ↦ Real.exp (-u)) ∘ (σ ∘ q)) t = _
  rw [hcomp, hfd1, hfd2, hsq, show iteratedDeriv 2 (σ ∘ q) t =
    iteratedDeriv 2 (fun s ↦ σ (q s)) t from rfl, iteratedDeriv_two_comp_pi hσ hq]
  ring

/-! ### Section 3: First-Order Locally Conformal Lagrangian Dynamics -/

section FirstOrder

/-- The local first-order Lagrangian `L_α(q, v) = exp(-σ(q)) * L(q, v)` associated to a global
Lagrangian `L : E × E → ℝ` and conformal factor `σ : E → ℝ`. -/
noncomputable def conformalLagrangian1 {E : Type*} (σ : E → ℝ) (L : E × E → ℝ)
    (x : E × E) : ℝ :=
  Real.exp (-σ x.1) * L x

@[simp]
theorem conformalLagrangian1_apply {E : Type*} (σ : E → ℝ) (L : E × E → ℝ) (x : E × E) :
    conformalLagrangian1 σ L x = Real.exp (-σ x.1) * L x :=
  rfl

/-- **Chart gluing of local first-order Lagrangians**.
If `exp(σ_α(q)) * L_α(q, v) = exp(σ_β(q)) * L_β(q, v)` on a chart overlap, then `L_α` and `L_β`
both arise as conformal rescalings of the common glued Lagrangian `L`. -/
theorem conformalLagrangian1_overlap {E : Type*} {σ_α σ_β : E → ℝ} {L_α L_β : E × E → ℝ}
    (hglue : ∀ x, Real.exp (σ_α x.1) * L_α x = Real.exp (σ_β x.1) * L_β x) :
    let L : E × E → ℝ := fun x ↦ Real.exp (σ_α x.1) * L_α x
    L_α = conformalLagrangian1 σ_α L ∧ L_β = conformalLagrangian1 σ_β L := by
  intro L
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · simp [L, conformalLagrangian1, ← mul_assoc, ← Real.exp_add]
  · simp only [L, conformalLagrangian1]
    rw [hglue x, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The action integral of the locally conformal Lagrangian `conformalLagrangian1 σ L` along a
curve `q` on `[a, b]` (`TauCeti.lagrangianAction`). -/
theorem lagrangianAction_conformalLagrangian1 (σ : E → ℝ) (L : E × E → ℝ) (q : ℝ → E)
    (a b : ℝ) :
    TauCeti.lagrangianAction (fun _ ↦ conformalLagrangian1 σ L) q a b =
      ∫ t in a..b, Real.exp (-σ (q t)) * L (q t, deriv q t) := by
  rw [TauCeti.lagrangianAction_def]
  rfl

/-- For a constant conformal factor `σ(q) = c`, the action scales by `exp(-c)`. -/
theorem lagrangianAction_conformalLagrangian1_const (c : ℝ) (L : E × E → ℝ) (q : ℝ → E)
    (a b : ℝ) :
    TauCeti.lagrangianAction (fun _ ↦ conformalLagrangian1 (fun _ ↦ c) L) q a b =
      Real.exp (-c) * TauCeti.lagrangianAction (fun _ ↦ L) q a b := by
  simp [TauCeti.lagrangianAction_def, conformalLagrangian1, intervalIntegral.integral_const_mul]

/-- For a constant conformal factor `σ(q) = c`, stationary curves of the rescaled action coincide
with stationary curves of the original action (`TauCeti.IsActionStationary`). -/
theorem isActionStationary_conformalLagrangian1_const_iff (n : WithTop ℕ∞) (c : ℝ)
    (L : E × E → ℝ) (q : ℝ → E) (a b : ℝ) :
    TauCeti.IsActionStationary n (fun _ ↦ conformalLagrangian1 (fun _ ↦ c) L) q a b ↔
      TauCeti.IsActionStationary n (fun _ ↦ L) q a b := by
  have hc : Real.exp (-c) ≠ 0 := Real.exp_ne_zero (-c)
  constructor
  · intro h
    refine ⟨h.contDiffAt, fun hQ0 hQ ↦ ?_⟩
    have hd := h.hasDerivAt hQ0 hQ
    simp only [lagrangianAction_conformalLagrangian1_const] at hd
    have hd' := hd.const_mul (Real.exp (-c))⁻¹
    simpa [hc] using hd'
  · intro h
    refine ⟨h.contDiffAt, fun hQ0 hQ ↦ ?_⟩
    have hd := h.hasDerivAt hQ0 hQ
    simp only [lagrangianAction_conformalLagrangian1_const]
    simpa using hd.const_mul (Real.exp (-c))

/-- **Local Legendre transformation**. For `L_α(q, v) = exp(-σ(q)) * L(q, v)`,
the fiber derivative scales the canonical momentum by `exp(-σ(q))`:
`FL_α(q, v) = (q, exp(-σ(q)) • (FL(q, v)).2)`. -/
theorem linearLegendreMap_conformalLagrangian1 (σ : E → ℝ) (L : E × E → ℝ) (q v : E) :
    TauCeti.linearLegendreMap (fun p ↦ Real.exp (-σ p.1) * L p) (q, v) =
      (q, Real.exp (-σ q) • (TauCeti.linearLegendreMap L (q, v)).2) := by
  refine Prod.ext (by simp [TauCeti.linearLegendreMap_fst]) ?_
  simp only [TauCeti.linearLegendreMap_snd]
  by_cases hL : DifferentiableAt ℝ (fun u ↦ L (q, u)) v
  · exact fderiv_const_mul hL (Real.exp (-σ q))
  · have hnot : ¬DifferentiableAt ℝ (fun u ↦ Real.exp (-σ q) * L (q, u)) v := by
      intro hmul
      apply hL
      have hinv := hmul.const_mul (Real.exp (-σ q))⁻¹
      simpa [Real.exp_ne_zero (-σ q)] using hinv
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hL,
      smul_zero]

/-- On the image of the local Legendre map, the local Legendre Hamiltonian scales by
`exp(-σ(q))`. -/
theorem legendreHamiltonian_linearLegendreMap_conformalLagrangian1 (σ : E → ℝ) (L : E × E → ℝ)
    {w : E × StrongDual ℝ E → E} {q v : E}
    (hw : w (TauCeti.linearLegendreMap (conformalLagrangian1 σ L) (q, v)) = v) :
    TauCeti.legendreHamiltonian (conformalLagrangian1 σ L) w
        (TauCeti.linearLegendreMap (conformalLagrangian1 σ L) (q, v)) =
      Real.exp (-σ q) *
        (fderiv ℝ (fun u ↦ L (q, u)) v v - L (q, v)) := by
  rw [TauCeti.legendreHamiltonian_linearLegendreMap hw]
  have h1 : fderiv ℝ (fun u ↦ conformalLagrangian1 σ L (q, u)) v =
      Real.exp (-σ q) • fderiv ℝ (fun u ↦ L (q, u)) v := by
    have h := congrArg Prod.snd (linearLegendreMap_conformalLagrangian1 σ L q v)
    simpa [TauCeti.linearLegendreMap_snd, conformalLagrangian1] using h
  rw [h1, smul_apply, smul_eq_mul, conformalLagrangian1_apply]
  ring

end FirstOrder

/-- **Coordinate local Legendre transformation**: in coordinates
`q, v : Fin r → ℝ`, the local momentum components satisfy `r_i = exp(-σ(q)) * p_i`. -/
theorem linearLegendreMap_conformalLagrangian1_coord {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ) (q v : Fin r → ℝ) (i : Fin r) :
    (TauCeti.linearLegendreMap (conformalLagrangian1 σ L) (q, v)).2 (Pi.single i 1) =
      Real.exp (-σ q) * (TauCeti.linearLegendreMap L (q, v)).2 (Pi.single i 1) := by
  have h := congrArg (fun z ↦ z.2 (Pi.single i 1))
    (linearLegendreMap_conformalLagrangian1 σ L q v)
  simpa [conformalLagrangian1] using h

/-- The classical first-order coordinate Euler–Lagrange expression:
`∂L/∂q^i (q(t), q̇(t)) - d/dt (∂L/∂q̇^i (q(s), q̇(s)))(t)`. -/
noncomputable def eulerLagrange1 {r : ℕ} (L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  fderiv ℝ (fun y ↦ L (y, deriv q t)) (q t) (Pi.single i 1) -
    deriv (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1)) t

/-- The first-order locally conformal forcing operator:
`𝒜¹_i[L](t) = (∂σ/∂q^i) L - ∑_j (∂σ/∂q^j) q̇^j (∂L/∂q̇^i)`. -/
noncomputable def conformalForcing1 {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  fderiv ℝ σ (q t) (Pi.single i 1) * L (q t, deriv q t) -
    ∑ j : Fin r, fderiv ℝ σ (q t) (Pi.single j 1) * deriv q t j *
      fderiv ℝ (fun u ↦ L (q t, u)) (deriv q t) (Pi.single i 1)

/-- Explicit relation between the Euler–Lagrange expression of `L_α = exp(-σ) * L` and the
locally conformal forcing operator `𝒜¹_i[L]`:
`eulerLagrange1 (exp(-σ) * L) q t i = exp(-σ(q(t))) * (eulerLagrange1 L q t i - 𝒜¹_i[L](t))`. -/
theorem eulerLagrange1_conformalLagrangian1 {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 2 L) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 2 q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange1 (conformalLagrangian1 σ L) q t i =
      Real.exp (-σ (q t)) * (eulerLagrange1 L q t i - conformalForcing1 σ L q t i) := by
  have hσd : Differentiable ℝ σ := (hσ.of_le one_le_two).differentiable one_ne_zero
  have hqd : Differentiable ℝ q := (hq.of_le one_le_two).differentiable one_ne_zero
  have hLd : Differentiable ℝ L := (hL.of_le one_le_two).differentiable one_ne_zero
  -- Position partial derivative of `exp(-σ(y)) * L(y, deriv q t)`.
  have hq_part :
      fderiv ℝ (fun y ↦ conformalLagrangian1 σ L (y, deriv q t)) (q t) (Pi.single i 1) =
        -Real.exp (-σ (q t)) * fderiv ℝ σ (q t) (Pi.single i 1) * L (q t, deriv q t) +
          Real.exp (-σ (q t)) *
            fderiv ℝ (fun y ↦ L (y, deriv q t)) (q t) (Pi.single i 1) := by
    have h1 : DifferentiableAt ℝ (fun y ↦ Real.exp (-σ y)) (q t) :=
      ((hσd (q t)).neg).exp
    have h2 : DifferentiableAt ℝ (fun y ↦ L (y, deriv q t)) (q t) :=
      (hLd (q t, deriv q t)).comp (q t) (differentiableAt_id.prodMk (differentiableAt_const _))
    have hprod : fderiv ℝ ((fun y ↦ Real.exp (-σ y)) * fun y ↦ L (y, deriv q t)) (q t) =
        Real.exp (-σ (q t)) • fderiv ℝ (fun y ↦ L (y, deriv q t)) (q t) +
          L (q t, deriv q t) • fderiv ℝ (fun y ↦ Real.exp (-σ y)) (q t) :=
      fderiv_mul h1 h2
    have hexp : fderiv ℝ (fun y ↦ Real.exp (-σ y)) (q t) (Pi.single i 1) =
        -Real.exp (-σ (q t)) * fderiv ℝ σ (q t) (Pi.single i 1) := by
      have hc : HasFDerivAt (fun y ↦ Real.exp (-σ y))
          (Real.exp (-σ (q t)) • (-(fderiv ℝ σ (q t)))) (q t) :=
        ((hσd (q t)).hasFDerivAt.neg).exp
      rw [hc.fderiv, smul_apply, neg_apply, smul_eq_mul]
      ring
    change fderiv ℝ ((fun y ↦ Real.exp (-σ y)) * fun y ↦ L (y, deriv q t)) (q t) (Pi.single i 1) = _
    rw [hprod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hexp]
    ring
  -- Velocity partial derivative of `exp(-σ(q s)) * L(q s, u)` along the curve `q`.
  have hv_fun : (fun s ↦ fderiv ℝ (fun u ↦ conformalLagrangian1 σ L (q s, u)) (deriv q s)
      (Pi.single i 1)) =
      fun s ↦ Real.exp (-σ (q s)) *
        fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1) := by
    funext s
    have hLs : DifferentiableAt ℝ (fun u ↦ L (q s, u)) (deriv q s) :=
      (hLd (q s, deriv q s)).comp (deriv q s)
        ((differentiableAt_const _).prodMk differentiableAt_id)
    change fderiv ℝ (fun u ↦ Real.exp (-σ (q s)) * L (q s, u)) (deriv q s) (Pi.single i 1) = _
    rw [fderiv_const_mul hLs, smul_apply, smul_eq_mul]
  -- Smoothness of the momentum component along `q`.
  have hp_cd : ContDiff ℝ 1
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1)) := by
    have hLcomp : ContDiff ℝ 2 (Function.uncurry fun s u ↦ L (q s, u)) :=
      hL.comp ((hq.comp contDiff_fst).prodMk contDiff_snd)
    have hq' : ContDiff ℝ 1 (deriv q) := by
      simpa [fderiv_apply_one_eq_deriv] using
        (hq.fderiv_right (m := 1) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
      (ContDiff.fderiv hLcomp hq' le_rfl)
  have hp_diff : DifferentiableAt ℝ
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1)) t :=
    (hp_cd.differentiable one_ne_zero) t
  have he_diff : DifferentiableAt ℝ (fun s ↦ Real.exp (-σ (q s))) t :=
    (((hσd (q t)).comp t (hqd t)).neg).exp
  rw [eulerLagrange1, hq_part, hv_fun,
    show (fun s ↦ Real.exp (-σ (q s)) *
      fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1)) =
      (fun s ↦ Real.exp (-σ (q s))) *
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (deriv q s) (Pi.single i 1)) from rfl,
    deriv_mul he_diff hp_diff,
    deriv_exp_neg_comp (hσd (q t)) (hqd t), eulerLagrange1, conformalForcing1]
  simp only [← Finset.sum_mul]
  ring

/-- **Proposition 3.1**: For a `C²` Lagrangian `L`, a `C²`
conformal factor `σ`, and a `C²` curve `q`, the curve `q` satisfies the classical first-order
Euler–Lagrange equations for the local Lagrangian `L_α(q, v) = exp(-σ(q)) * L(q, v)` if and only
if it satisfies the locally conformal first-order Euler–Lagrange equations
`eulerLagrange1 L q t i = conformalForcing1 σ L q t i`. -/
theorem locallyConformalEulerLagrange1_iff {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 2 L) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 2 q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange1 (conformalLagrangian1 σ L) q t i = 0 ↔
      eulerLagrange1 L q t i = conformalForcing1 σ L q t i := by
  rw [eulerLagrange1_conformalLagrangian1 hL hσ hq t i,
    mul_eq_zero, or_iff_right (Real.exp_ne_zero (-σ (q t))), sub_eq_zero]

/-- When the conformal factor `σ` is constant (`φ_k = 0`), the first-order conformal forcing
operator vanishes identically. -/
theorem conformalForcing1_const {r : ℕ} (c : ℝ) (L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcing1 (fun _ ↦ c) L q t i = 0 := by
  simp [conformalForcing1]

/-- For a constant conformal factor `σ(q) = c`, Proposition 3.1 reduces to the classical
first-order Euler–Lagrange equation. -/
theorem eulerLagrange1_conformalLagrangian1_const_iff {r : ℕ} (c : ℝ)
    {L : (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) (t : ℝ) (i : Fin r) :
    eulerLagrange1 (conformalLagrangian1 (fun _ ↦ c) L) q t i = 0 ↔
      eulerLagrange1 L q t i = 0 := by
  rw [locallyConformalEulerLagrange1_iff hL contDiff_const hq t i, conformalForcing1_const]

/-! ### Sections 4 and 5: Second-Order Locally Conformal Lagrangian Dynamics -/

section SecondOrder

/-- The local second-order Lagrangian `L_α(q, v, a) = exp(-σ(q)) * L(q, v, a)`. -/
noncomputable def conformalLagrangian2 {E : Type*} (σ : E → ℝ) (L : E × E × E → ℝ)
    (x : E × E × E) : ℝ :=
  Real.exp (-σ x.1) * L x

@[simp]
theorem conformalLagrangian2_apply {E : Type*} (σ : E → ℝ) (L : E × E × E → ℝ)
    (x : E × E × E) :
    conformalLagrangian2 σ L x = Real.exp (-σ x.1) * L x :=
  rfl

/-- **Chart gluing of local second-order Lagrangians**. -/
theorem conformalLagrangian2_overlap {E : Type*} {σ_α σ_β : E → ℝ} {L_α L_β : E × E × E → ℝ}
    (hglue : ∀ x, Real.exp (σ_α x.1) * L_α x = Real.exp (σ_β x.1) * L_β x) :
    let L : E × E × E → ℝ := fun x ↦ Real.exp (σ_α x.1) * L_α x
    L_α = conformalLagrangian2 σ_α L ∧ L_β = conformalLagrangian2 σ_β L := by
  intro L
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · simp [L, conformalLagrangian2, ← mul_assoc, ← Real.exp_add]
  · simp only [L, conformalLagrangian2]
    rw [hglue x, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end SecondOrder

/-- The classical second-order coordinate Euler–Lagrange expression:
`∂L/∂q^i - d/dt (∂L/∂q̇^i) + d²/dt² (∂L/∂q̈^i)`. -/
noncomputable def eulerLagrange2 {r : ℕ}
    (L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  fderiv ℝ (fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) (Pi.single i 1) -
    deriv (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s))
      (deriv q s) (Pi.single i 1)) t +
    iteratedDeriv 2 (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
      (iteratedDeriv 2 q s) (Pi.single i 1)) t

/-- The second-order locally conformal forcing operator:
`𝒜²_i[L](t) = φ_i L - ∑_k φ_k q̇^k (∂L/∂q̇^i) + (∑_k φ_k q̈^k + ∑_{k,l} φ_{kl} q̇^k q̇^l -`
`∑_{k,l} φ_k φ_l q̇^k q̇^l) (∂L/∂q̈^i) + 2 (∑_k φ_k q̇^k) d/dt (∂L/∂q̈^i)`. -/
noncomputable def conformalForcing2 {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) : ℝ :=
  let φ : Fin r → ℝ := fun k ↦ fderiv ℝ σ (q t) (Pi.single k 1)
  let φ₂ : Fin r → Fin r → ℝ := fun k l ↦
    fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1)
  φ i * L (q t, deriv q t, iteratedDeriv 2 q t) -
    (∑ k : Fin r, φ k * deriv q t k) *
      fderiv ℝ (fun u ↦ L (q t, u, iteratedDeriv 2 q t)) (deriv q t) (Pi.single i 1) +
    ((∑ k : Fin r, φ k * iteratedDeriv 2 q t k) +
      (∑ k : Fin r, ∑ l : Fin r, φ₂ k l * deriv q t k * deriv q t l) -
      (∑ k : Fin r, ∑ l : Fin r, φ k * φ l * deriv q t k * deriv q t l)) *
      fderiv ℝ (fun w ↦ L (q t, deriv q t, w)) (iteratedDeriv 2 q t) (Pi.single i 1) +
    2 * (∑ k : Fin r, φ k * deriv q t k) *
      deriv (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) t

/-- **Expanded second-order variational equation**:
`eulerLagrange2 (exp(-σ) * L) q t i = exp(-σ(q(t))) * (∂L/∂q^i) -`
`d/dt (exp(-σ(q)) * ∂L/∂q̇^i) + d²/dt² (exp(-σ(q)) * ∂L/∂q̈^i) - exp(-σ(q(t))) * (∂σ/∂q^i) * L`. -/
theorem eulerLagrange2_conformalLagrangian2_expanded {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 1 L) (hσ : ContDiff ℝ 1 σ) (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 σ L) q t i =
      Real.exp (-σ (q t)) *
          fderiv ℝ (fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) (Pi.single i 1) -
        deriv (fun s ↦ Real.exp (-σ (q s)) *
          fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s)) (deriv q s) (Pi.single i 1)) t +
        iteratedDeriv 2 (fun s ↦ Real.exp (-σ (q s)) *
          fderiv ℝ (fun w ↦ L (q s, deriv q s, w)) (iteratedDeriv 2 q s) (Pi.single i 1)) t -
        Real.exp (-σ (q t)) * fderiv ℝ σ (q t) (Pi.single i 1) *
          L (q t, deriv q t, iteratedDeriv 2 q t) := by
  have hσd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hLd : Differentiable ℝ L := hL.differentiable one_ne_zero
  let x := (q t, deriv q t, iteratedDeriv 2 q t)
  have hq_part :
      fderiv ℝ (fun y ↦ conformalLagrangian2 σ L (y, deriv q t, iteratedDeriv 2 q t))
        (q t) (Pi.single i 1) =
        -Real.exp (-σ (q t)) * fderiv ℝ σ (q t) (Pi.single i 1) * L x +
          Real.exp (-σ (q t)) *
            fderiv ℝ (fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) (Pi.single i 1) := by
    have h1 : DifferentiableAt ℝ (fun y ↦ Real.exp (-σ y)) (q t) :=
      ((hσd (q t)).neg).exp
    have h2 : DifferentiableAt ℝ (fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) :=
      (hLd x).comp (q t) (differentiableAt_id.prodMk (differentiableAt_const _))
    have hprod : fderiv ℝ ((fun y ↦ Real.exp (-σ y)) *
        fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) =
        Real.exp (-σ (q t)) • fderiv ℝ (fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) +
          L (q t, deriv q t, iteratedDeriv 2 q t) • fderiv ℝ (fun y ↦ Real.exp (-σ y)) (q t) :=
      fderiv_mul h1 h2
    have hexp : fderiv ℝ (fun y ↦ Real.exp (-σ y)) (q t) (Pi.single i 1) =
        -Real.exp (-σ (q t)) * fderiv ℝ σ (q t) (Pi.single i 1) := by
      have hc : HasFDerivAt (fun y ↦ Real.exp (-σ y))
          (Real.exp (-σ (q t)) • (-(fderiv ℝ σ (q t)))) (q t) :=
        ((hσd (q t)).hasFDerivAt.neg).exp
      rw [hc.fderiv, smul_apply, neg_apply, smul_eq_mul]
      ring
    change fderiv ℝ ((fun y ↦ Real.exp (-σ y)) *
      fun y ↦ L (y, deriv q t, iteratedDeriv 2 q t)) (q t) (Pi.single i 1) = _
    rw [hprod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hexp]
    ring
  have hv_fun :
      (fun s ↦ fderiv ℝ (fun u ↦ conformalLagrangian2 σ L (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) =
      fun s ↦ Real.exp (-σ (q s)) *
        fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s)) (deriv q s) (Pi.single i 1) := by
    funext s
    have hLs : DifferentiableAt ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s)) (deriv q s) :=
      (hLd (q s, deriv q s, iteratedDeriv 2 q s)).comp (deriv q s)
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    change fderiv ℝ (fun u ↦ Real.exp (-σ (q s)) * L (q s, u, iteratedDeriv 2 q s))
      (deriv q s) (Pi.single i 1) = _
    rw [fderiv_const_mul hLs, smul_apply, smul_eq_mul]
  have ha_fun :
      (fun s ↦ fderiv ℝ (fun w ↦ conformalLagrangian2 σ L (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) =
      fun s ↦ Real.exp (-σ (q s)) *
        fderiv ℝ (fun w ↦ L (q s, deriv q s, w)) (iteratedDeriv 2 q s) (Pi.single i 1) := by
    funext s
    have hLs : DifferentiableAt ℝ (fun w ↦ L (q s, deriv q s, w)) (iteratedDeriv 2 q s) :=
      (hLd (q s, deriv q s, iteratedDeriv 2 q s)).comp (iteratedDeriv 2 q s)
        ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk differentiableAt_id))
    change fderiv ℝ (fun w ↦ Real.exp (-σ (q s)) * L (q s, deriv q s, w))
      (iteratedDeriv 2 q s) (Pi.single i 1) = _
    rw [fderiv_const_mul hLs, smul_apply, smul_eq_mul]
  rw [eulerLagrange2, hq_part, hv_fun, ha_fun]
  ring

/-- Explicit relation between the second-order Euler–Lagrange expression of `L_α = exp(-σ) * L`
and the second-order locally conformal forcing operator `𝒜²_i[L]`:
`eulerLagrange2 (exp(-σ) * L) q t i = exp(-σ(q(t))) * (eulerLagrange2 L q t i - 𝒜²_i[L](t))`. -/
theorem eulerLagrange2_conformalLagrangian2 {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 3 L) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 4 q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 σ L) q t i =
      Real.exp (-σ (q t)) * (eulerLagrange2 L q t i - conformalForcing2 σ L q t i) := by
  have hσ1 : Differentiable ℝ σ := (hσ.of_le one_le_two).differentiable one_ne_zero
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hq1 : Differentiable ℝ q := (hq2.of_le one_le_two).differentiable one_ne_zero
  have hq'3 : ContDiff ℝ 3 (deriv q) := by
    simpa [fderiv_apply_one_eq_deriv] using
      (hq.fderiv_right (m := 3) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))
  have hq''2 : ContDiff ℝ 2 (iteratedDeriv 2 q) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa [fderiv_apply_one_eq_deriv] using
      (hq'3.fderiv_right (m := 2) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))
  -- Smoothness of the velocity-momentum component along `q`.
  have hp1_cd : ContDiff ℝ 1
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) := by
    have hLcomp : ContDiff ℝ 2 (Function.uncurry fun s u ↦ L (q s, u, iteratedDeriv 2 q s)) :=
      (hL.of_le (by norm_num)).comp
        ((hq2.comp contDiff_fst).prodMk (contDiff_snd.prodMk (hq''2.comp contDiff_fst)))
    have hq'1 : ContDiff ℝ 1 (deriv q) := hq'3.of_le (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
      (ContDiff.fderiv hLcomp hq'1 le_rfl)
  -- Smoothness of the acceleration-momentum component along `q`.
  have hp2_cd : ContDiff ℝ 2
      (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) := by
    have hLcomp : ContDiff ℝ 3 (Function.uncurry fun s w ↦ L (q s, deriv q s, w)) :=
      hL.comp (((hq.of_le (by norm_num)).comp contDiff_fst).prodMk
        ((hq'3.comp contDiff_fst).prodMk contDiff_snd))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
      (ContDiff.fderiv hLcomp hq''2 le_rfl)
  have he_cd : ContDiff ℝ 2 (fun s ↦ Real.exp (-σ (q s))) :=
    ((hσ.comp hq2).neg).exp
  have hp1_diff : DifferentiableAt ℝ
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) t :=
    (hp1_cd.differentiable one_ne_zero) t
  have he_diff : DifferentiableAt ℝ (fun s ↦ Real.exp (-σ (q s))) t :=
    (he_cd.of_le one_le_two).differentiable one_ne_zero t
  -- Second derivative of the product `exp(-σ(q s)) * ∂L/∂q̈^i`.
  have hmul2 :
      iteratedDeriv 2 (fun s ↦ Real.exp (-σ (q s)) *
        fderiv ℝ (fun w ↦ L (q s, deriv q s, w)) (iteratedDeriv 2 q s) (Pi.single i 1)) t =
      Real.exp (-σ (q t)) *
        iteratedDeriv 2 (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
          (iteratedDeriv 2 q s) (Pi.single i 1)) t +
      2 * deriv (fun s ↦ Real.exp (-σ (q s))) t *
        deriv (fun s ↦ fderiv ℝ (fun w ↦ L (q s, deriv q s, w))
          (iteratedDeriv 2 q s) (Pi.single i 1)) t +
      iteratedDeriv 2 (fun s ↦ Real.exp (-σ (q s))) t *
        fderiv ℝ (fun w ↦ L (q t, deriv q t, w)) (iteratedDeriv 2 q t) (Pi.single i 1) := by
    have hm := iteratedDeriv_mul (n := 2) (x := t) he_cd.contDiffAt hp2_cd.contDiffAt
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self] at hm
    have h21 : (2 : ℕ).choose 1 = 2 := rfl
    have h2sub1 : (2 : ℕ) - 1 = 1 := rfl
    rw [h21, h2sub1, iteratedDeriv_one] at hm
    push_cast at hm
    exact hm
  rw [eulerLagrange2_conformalLagrangian2_expanded (hL.of_le (by norm_num))
    (hσ.of_le one_le_two) t i,
    show (fun s ↦ Real.exp (-σ (q s)) *
      fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s)) (deriv q s) (Pi.single i 1)) =
      (fun s ↦ Real.exp (-σ (q s))) *
      (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) from rfl,
    deriv_mul he_diff hp1_diff, hmul2,
    deriv_exp_neg_comp (hσ1 (q t)) (hq1 t),
    iteratedDeriv_two_exp_neg_comp hσ.contDiffAt hq2.contDiffAt,
    eulerLagrange2, conformalForcing2]
  dsimp only
  ring

/-- **Proposition 5.1**: A curve `q` solves the
classical second-order Euler–Lagrange equations for the local Lagrangian
`L_α(q, v, a) = exp(-σ(q)) * L(q, v, a)` if and only if it satisfies the locally conformal
second-order Euler–Lagrange equations
`eulerLagrange2 L q t i = conformalForcing2 σ L q t i`. -/
theorem locallyConformalEulerLagrange2_iff {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 3 L) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 4 q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 σ L) q t i = 0 ↔
      eulerLagrange2 L q t i = conformalForcing2 σ L q t i := by
  rw [eulerLagrange2_conformalLagrangian2 hL hσ hq t i,
    mul_eq_zero, or_iff_right (Real.exp_ne_zero (-σ (q t))), sub_eq_zero]

/-- Smooth (`C^∞`) specialization of Proposition 5.1. -/
theorem locallyConformalEulerLagrange2_iff_smooth {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ ⊤ L) (hσ : ContDiff ℝ ⊤ σ) (hq : ContDiff ℝ ⊤ q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 σ L) q t i = 0 ↔
      eulerLagrange2 L q t i = conformalForcing2 σ L q t i :=
  locallyConformalEulerLagrange2_iff (hL.of_le le_top) (hσ.of_le le_top) (hq.of_le le_top) t i

/-- **Trivial-factor reduction (Section 5)**: when the conformal factor `σ` is constant
(`φ_k = 0`, `φ_{kl} = 0`), the second-order conformal forcing operator `𝒜²_i[L]` vanishes
identically. -/
theorem conformalForcing2_const {r : ℕ} (c : ℝ)
    (L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcing2 (fun _ ↦ c) L q t i = 0 := by
  simp [conformalForcing2]

/-- For a constant conformal factor `σ(q) = c`, Proposition 5.1 reduces to the classical
second-order Euler–Lagrange equation. -/
theorem eulerLagrange2_conformalLagrangian2_const_iff {r : ℕ} (c : ℝ)
    {L : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL : ContDiff ℝ 3 L) (hq : ContDiff ℝ 4 q) (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 (fun _ ↦ c) L) q t i = 0 ↔
      eulerLagrange2 L q t i = 0 := by
  rw [locallyConformalEulerLagrange2_iff hL contDiff_const hq t i, conformalForcing2_const]

/-- **Acceleration-independent reduction (Section 5)**: when `L(q, v, a) = L₀(q, v)` does not
depend on acceleration `a`, the second-order Euler–Lagrange expression `eulerLagrange2` reduces
to the first-order Euler–Lagrange expression `eulerLagrange1 L₀`. -/
theorem eulerLagrange2_of_accel_indep {r : ℕ} (L₀ : (Fin r → ℝ) × (Fin r → ℝ) → ℝ)
    (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    eulerLagrange2 (fun x ↦ L₀ (x.1, x.2.1)) q t i = eulerLagrange1 L₀ q t i := by
  have ha_zero :
      (fun s ↦ fderiv ℝ (fun w : Fin r → ℝ ↦ L₀ (q s, deriv q s))
        (iteratedDeriv 2 q s) (Pi.single i 1)) = fun _ ↦ 0 := by
    funext s
    change fderiv ℝ (Function.const (Fin r → ℝ) (L₀ (q s, deriv q s)))
      (iteratedDeriv 2 q s) (Pi.single i 1) = 0
    rw [fderiv_const]
    simp
  simp [eulerLagrange2, eulerLagrange1]

/-- **Acceleration-independent reduction of `𝒜²_i[L]` (Section 5)**: when `L(q, v, a) = L₀(q, v)`
does not depend on acceleration `a`, the second-order conformal forcing operator `𝒜²_i[L]`
reduces identically to the first-order conformal forcing operator `𝒜¹_i[L₀]`. -/
theorem conformalForcing2_of_accel_indep {r : ℕ} (σ : (Fin r → ℝ) → ℝ)
    (L₀ : (Fin r → ℝ) × (Fin r → ℝ) → ℝ) (q : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin r) :
    conformalForcing2 σ (fun x ↦ L₀ (x.1, x.2.1)) q t i = conformalForcing1 σ L₀ q t i := by
  have ha_zero :
      (fun s ↦ fderiv ℝ (fun w : Fin r → ℝ ↦ L₀ (q s, deriv q s))
        (iteratedDeriv 2 q s) (Pi.single i 1)) = fun _ ↦ 0 := by
    funext s
    change fderiv ℝ (Function.const (Fin r → ℝ) (L₀ (q s, deriv q s)))
      (iteratedDeriv 2 q s) (Pi.single i 1) = 0
    rw [fderiv_const]
    simp
  have ha_t :
      fderiv ℝ (fun w : Fin r → ℝ ↦ L₀ (q t, deriv q t))
        (iteratedDeriv 2 q t) (Pi.single i 1) = 0 :=
    congrFun ha_zero t
  simp only [conformalForcing2, conformalForcing1, ha_zero, ha_t, deriv_const, ← Finset.sum_mul]
  ring

/-- Combining `eulerLagrange2_of_accel_indep` and `conformalForcing2_of_accel_indep`,
Proposition 5.1 for an acceleration-independent Lagrangian `L(q, v, a) = L₀(q, v)` reduces directly
to Proposition 3.1. -/
theorem locallyConformalEulerLagrange2_of_accel_indep_iff {r : ℕ} {σ : (Fin r → ℝ) → ℝ}
    {L₀ : (Fin r → ℝ) × (Fin r → ℝ) → ℝ} {q : ℝ → Fin r → ℝ}
    (hL₀ : ContDiff ℝ 3 L₀) (hσ : ContDiff ℝ 2 σ) (hq : ContDiff ℝ 4 q)
    (t : ℝ) (i : Fin r) :
    eulerLagrange2 (conformalLagrangian2 σ (fun x ↦ L₀ (x.1, x.2.1))) q t i = 0 ↔
      eulerLagrange1 L₀ q t i = conformalForcing1 σ L₀ q t i := by
  let proj : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) → (Fin r → ℝ) × (Fin r → ℝ) :=
    fun x ↦ (x.1, x.2.1)
  have hproj : ContDiff ℝ 3 proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hL : ContDiff ℝ 3 (fun x ↦ L₀ (proj x)) := hL₀.comp hproj
  rw [locallyConformalEulerLagrange2_iff hL hσ hq t i,
    eulerLagrange2_of_accel_indep, conformalForcing2_of_accel_indep]

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity check on a genuine 1-dimensional system with linear conformal factor
`σ(q) = c * q 0` and quadratic acceleration Lagrangian `L(q, v, a) = (1 / 2) * a 0 ^ 2`: the
hypotheses of Proposition 5.1 are jointly satisfied. -/
theorem conformalForcing2_accelQuad_witness (c : ℝ) (q : ℝ → Fin 1 → ℝ)
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    eulerLagrange2 (conformalLagrangian2 (fun y : Fin 1 → ℝ ↦ c * y 0)
        (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * x.2.2 0 ^ 2))
        q t 0 = 0 ↔
      eulerLagrange2
        (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * x.2.2 0 ^ 2)
        q t 0 =
      conformalForcing2 (fun y : Fin 1 → ℝ ↦ c * y 0)
        (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * x.2.2 0 ^ 2)
        q t 0 := by
  have hσ : ContDiff ℝ 2 (fun y : Fin 1 → ℝ ↦ c * y 0) :=
    contDiff_const.mul ((contDiff_pi.mp contDiff_id) 0)
  have hL : ContDiff ℝ 3
      (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * x.2.2 0 ^ 2) :=
    contDiff_const.mul (((contDiff_pi.mp (contDiff_snd.comp contDiff_snd)) 0).pow 2)
  exact locallyConformalEulerLagrange2_iff hL hσ hq t 0

end Papers.arxiv_2411_17300
