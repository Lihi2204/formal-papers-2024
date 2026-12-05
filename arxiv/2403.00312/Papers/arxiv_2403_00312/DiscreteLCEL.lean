module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.Geometry.Symplectic.LocallyConformal
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2403_00312.DiscreteClassical
public import TauCeti.Geometry.Manifold.DeRham.Witten

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Locally Conformally Discrete Lagrangian Dynamics (Section 3.2)

Formalization of Section 3.2 of Oğul Esen, Ayten Gezici, and Hasan Gümral,
*Discrete Dynamics on Locally Conformal Framework* (`arXiv:2403.00312v1`, lines 566–771),
on real normed spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Conformal local discrete Lagrangians $L^d_\alpha(q_0, q_1) = e^{-\sigma_\alpha(q_0)}
   L^d(q_0, q_1)$, open-cover conformal gluing $L^d|_\alpha = e^{\sigma_\alpha} L^d_\alpha$,
   overlap compatibility (`conformalDiscreteLagrangian_overlap_eq`), and local discrete
   Euler–Lagrange equivalence.
2. Conformal discrete action sum $S^d([q])$, exact first variation, discrete locally conformally
   Euler–Lagrange (dLCEL) equations, and reduction to dEL at constant
   conformal factor.
3. Local and global discrete Legendre transformations (`r`-momenta and `p`-momenta), exact
   momentum scaling $r = e^{-\sigma} p$, and single-node momentum characterizations.
4. Local Poincaré–Cartan forms $\theta^\pm_\alpha, \omega^+_\alpha$, twisted Poincaré–Cartan
   two-form $\omega_\varphi^{d+} = -d_\varphi \theta^{d+} = \omega^{d+} + d\sigma \wedge
   \theta^{d+} = e^\sigma \omega^+_\alpha$, twisted mixed Hessian, coordinate formula,
   $d_\varphi$-closedness, and locally conformal symplecticity under regularity.
5. Joint non-vacuity witness on $\mathbb{R}$ with $\sigma(q) = q$ and
   $L^d(q_0, q_1) = \frac{1}{2} e^{q_0}(q_1 - q_0)^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00312

open TopologicalSpace VariationalIntegrator TauCeti
open scoped ContDiff Manifold

/-! ### 1. Conformal Discrete Lagrangians and Open-Cover Gluing -/

section LocalConformalLagrangian

/-- Local conformal discrete Lagrangian $L^d_\alpha(q_0, q_1) = e^{-\sigma(q_0)} L^d(q_0, q_1)$.
-/
def localConformalDiscreteLagrangian {E : Type*} (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) : ℝ :=
  Real.exp (-σ q₀) * Ld q₀ q₁

/-- Defining formula for `localConformalDiscreteLagrangian`. -/
theorem localConformalDiscreteLagrangian_def {E : Type*} (σ : E → ℝ) (Ld : E → E → ℝ) :
    localConformalDiscreteLagrangian σ Ld =
      fun q₀ q₁ ↦ Real.exp (-σ q₀) * Ld q₀ q₁ := by rfl

/-- Pointwise evaluation of `localConformalDiscreteLagrangian`. -/
@[simp, grind =] theorem localConformalDiscreteLagrangian_apply {E : Type*}
    (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    localConformalDiscreteLagrangian σ Ld q₀ q₁ = Real.exp (-σ q₀) * Ld q₀ q₁ := by rfl

/-- Global-to-local relation $e^{\sigma(q_0)} L^d_\alpha(q_0, q_1) = L^d(q_0, q_1)$. -/
theorem exp_mul_localConformalDiscreteLagrangian {E : Type*} (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) :
    Real.exp (σ q₀) * localConformalDiscreteLagrangian σ Ld q₀ q₁ = Ld q₀ q₁ := by
  rw [localConformalDiscreteLagrangian_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

/-- At a constant conformal factor $\sigma \equiv c$, `localConformalDiscreteLagrangian` reduces
to scaling $L^d$ by $e^{-c}$. -/
theorem localConformalDiscreteLagrangian_const {E : Type*} (c : ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) :
    localConformalDiscreteLagrangian (fun _ ↦ c) Ld q₀ q₁ = Real.exp (-c) * Ld q₀ q₁ := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiability of `localConformalDiscreteLagrangian`. -/
theorem differentiableAt_localConformalDiscreteLagrangian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀ q₁ : E} (hσ : DifferentiableAt ℝ σ q₀)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    DifferentiableAt ℝ (Function.uncurry (localConformalDiscreteLagrangian σ Ld)) (q₀, q₁) := by
  have hexp : DifferentiableAt ℝ (fun x : E × E ↦ Real.exp (-σ x.1)) (q₀, q₁) :=
    (hσ.comp (q₀, q₁) differentiableAt_fst).neg.exp
  have hfun : Function.uncurry (localConformalDiscreteLagrangian σ Ld) =
      fun x : E × E ↦ Real.exp (-σ x.1) * Function.uncurry Ld x :=
    funext fun ⟨a, b⟩ ↦ localConformalDiscreteLagrangian_apply σ Ld a b
  rw [hfun]; exact hexp.mul hLd

/-- Smoothness of `localConformalDiscreteLagrangian`. -/
theorem contDiff_localConformalDiscreteLagrangian {n : WithTop ℕ∞} {σ : E → ℝ} {Ld : E → E → ℝ}
    (hσ : ContDiff ℝ n σ) (hLd : ContDiff ℝ n (Function.uncurry Ld)) :
    ContDiff ℝ n (Function.uncurry (localConformalDiscreteLagrangian σ Ld)) := by
  have hfun : Function.uncurry (localConformalDiscreteLagrangian σ Ld) =
      fun x : E × E ↦ Real.exp (-σ x.1) * Function.uncurry Ld x :=
    funext fun ⟨a, b⟩ ↦ localConformalDiscreteLagrangian_apply σ Ld a b
  rw [hfun]; exact (Real.contDiff_exp.comp (hσ.comp contDiff_fst).neg).mul hLd

/-- Second-slot partial Fréchet derivative of `localConformalDiscreteLagrangian`. -/
theorem fderiv_localConformalDiscreteLagrangian_snd {σ : E → ℝ} {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hLd : DifferentiableAt ℝ (fun y ↦ Ld q₀ y) q₁) :
    fderiv ℝ (fun y ↦ localConformalDiscreteLagrangian σ Ld q₀ y) q₁ =
      Real.exp (-σ q₀) • fderiv ℝ (fun y ↦ Ld q₀ y) q₁ := by
  have hfun : (fun y ↦ localConformalDiscreteLagrangian σ Ld q₀ y) =
      fun y ↦ Real.exp (-σ q₀) * Ld q₀ y :=
    funext (localConformalDiscreteLagrangian_apply σ Ld q₀)
  rw [hfun, fderiv_const_mul hLd]

/-- First-slot partial Fréchet derivative of `localConformalDiscreteLagrangian`. -/
theorem fderiv_localConformalDiscreteLagrangian_fst {σ : E → ℝ} {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hσ : DifferentiableAt ℝ σ q₀) (hLd : DifferentiableAt ℝ (fun x ↦ Ld x q₁) q₀) :
    fderiv ℝ (fun x ↦ localConformalDiscreteLagrangian σ Ld x q₁) q₀ =
      Real.exp (-σ q₀) • (fderiv ℝ (fun x ↦ Ld x q₁) q₀ - Ld q₀ q₁ • fderiv ℝ σ q₀) := by
  have hfun : (fun x ↦ localConformalDiscreteLagrangian σ Ld x q₁) =
      fun x ↦ Real.exp (-σ x) * Ld x q₁ :=
    funext fun x ↦ localConformalDiscreteLagrangian_apply σ Ld x q₁
  have hexp : HasFDerivAt (fun x ↦ Real.exp (-σ x))
      ((-Real.exp (-σ q₀)) • fderiv ℝ σ q₀) q₀ := by
    have hcomp := (Real.hasDerivAt_exp (-σ q₀)).comp_hasFDerivAt q₀ hσ.hasFDerivAt.neg
    change HasFDerivAt (fun x ↦ Real.exp (-σ x)) _ q₀ at hcomp
    convert hcomp using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hmul : HasFDerivAt (fun x ↦ Real.exp (-σ x) * Ld x q₁)
      ((-Real.exp (-σ q₀)) • fderiv ℝ σ q₀ |> fun dσ ↦
        Real.exp (-σ q₀) • fderiv ℝ (fun x ↦ Ld x q₁) q₀ + Ld q₀ q₁ • dσ) q₀ :=
    hexp.mul hLd.hasFDerivAt
  rw [hfun, hmul.fderiv]
  apply ContinuousLinearMap.ext; intro v
  simp [smul_eq_mul]; ring

end LocalConformalLagrangian

section OpenCoverGluing

/-- Glued global discrete Lagrangian $L^d$ built from locally conformal discrete Lagrangians
$L^d_\alpha : V_\alpha \times V_\alpha \to \mathbb{R}$ and conformal factors $\sigma_\alpha$. -/
def conformalDiscreteLagrangianGlue {E : Type*} [TopologicalSpace E] {ι : Type*}
    (V : ι → Opens E) (σ : ι → E → ℝ) (LdLoc : ι → E → E → ℝ) (q₀ q₁ : E) : ℝ :=
  @dite ℝ (∃ α, q₀ ∈ V α ∧ q₁ ∈ V α) (Classical.propDecidable _)
    (fun h ↦ let α := Classical.choose h; Real.exp (σ α q₀) * LdLoc α q₀ q₁) (fun _ ↦ 0)

/-- Defining formula for `conformalDiscreteLagrangianGlue`. -/
theorem conformalDiscreteLagrangianGlue_def {E : Type*} [TopologicalSpace E] {ι : Type*}
    (V : ι → Opens E) (σ : ι → E → ℝ) (LdLoc : ι → E → E → ℝ) (q₀ q₁ : E) :
    conformalDiscreteLagrangianGlue V σ LdLoc q₀ q₁ =
      @dite ℝ (∃ α, q₀ ∈ V α ∧ q₁ ∈ V α) (Classical.propDecidable _)
        (fun h ↦ let α := Classical.choose h; Real.exp (σ α q₀) * LdLoc α q₀ q₁)
        (fun _ ↦ 0) := by rfl

/-- Local realization $L^d|_\alpha = e^{\sigma_\alpha} L^d_\alpha$ on every chart $V_\alpha$
under the overlap condition $e^{\sigma_\alpha} L^d_\alpha = e^{\sigma_\beta} L^d_\beta$ on
$(V_\alpha \cap V_\beta) \times (V_\alpha \cap V_\beta)$. -/
theorem conformalDiscreteLagrangianGlue_eq_of_mem {E : Type*} [TopologicalSpace E] {ι : Type*}
    {V : ι → Opens E} {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    {α : ι} {q₀ q₁ : E} (hq₀ : q₀ ∈ V α) (hq₁ : q₁ ∈ V α) :
    conformalDiscreteLagrangianGlue V σ LdLoc q₀ q₁ = Real.exp (σ α q₀) * LdLoc α q₀ q₁ := by
  have hex : ∃ β, q₀ ∈ V β ∧ q₁ ∈ V β := ⟨α, hq₀, hq₁⟩
  rw [conformalDiscreteLagrangianGlue_def, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  exact hagree (Classical.choose hex) α q₀ q₁ ⟨hspec.1, hq₀⟩ ⟨hspec.2, hq₁⟩

/-- Recovering the local discrete Lagrangian from the glued global discrete Lagrangian on $V_\alpha
\times V_\alpha$. -/
theorem localConformalDiscreteLagrangian_glue_eq_of_mem {E : Type*} [TopologicalSpace E]
    {ι : Type*} {V : ι → Opens E} {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    {α : ι} {q₀ q₁ : E} (hq₀ : q₀ ∈ V α) (hq₁ : q₁ ∈ V α) :
    localConformalDiscreteLagrangian (σ α)
        (conformalDiscreteLagrangianGlue V σ LdLoc) q₀ q₁ = LdLoc α q₀ q₁ := by
  rw [localConformalDiscreteLagrangian_apply,
    conformalDiscreteLagrangianGlue_eq_of_mem hagree hq₀ hq₁, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- Overlap compatibility: if $L^d$ restricts to $e^{\sigma_\alpha} L^d_\alpha$ on every chart
$V_\alpha \times V_\alpha$, then $e^{\sigma_\alpha} L^d_\alpha = e^{\sigma_\beta} L^d_\beta$ on
$(V_\alpha \cap V_\beta) \times (V_\alpha \cap V_\beta)$. -/
theorem conformalDiscreteLagrangian_overlap_eq {E : Type*} [TopologicalSpace E] {ι : Type*}
    (V : ι → Opens E) (σ : ι → E → ℝ) (LdLoc : ι → E → E → ℝ) (Ld : E → E → ℝ)
    (hLd : ∀ α q₀ q₁, q₀ ∈ V α → q₁ ∈ V α → Ld q₀ q₁ = Real.exp (σ α q₀) * LdLoc α q₀ q₁)
    (α β : ι) {q₀ q₁ : E} (hq₀ : q₀ ∈ V α ⊓ V β) (hq₁ : q₁ ∈ V α ⊓ V β) :
    Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁ := by
  rw [← hLd α q₀ q₁ hq₀.1 hq₁.1, ← hLd β q₀ q₁ hq₀.2 hq₁.2]

/-- Local discrete Euler–Lagrange equations for $L^d_\alpha$ on a chart $V_\alpha$ coincide with
`IsDiscreteEulerLagrange` for `localConformalDiscreteLagrangian (σ α) Ld` along any trajectory in
$V_\alpha$. -/
theorem isDiscreteEulerLagrange_local_iff_conformal_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {V : ι → Opens E} {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    (α : ι) {N : ℕ} {q : Fin (N + 1) → E} (hq : ∀ i : Fin (N + 1), q i ∈ V α) :
    IsDiscreteEulerLagrange (LdLoc α) q ↔
      IsDiscreteEulerLagrange
        (localConformalDiscreteLagrangian (σ α) (conformalDiscreteLagrangianGlue V σ LdLoc)) q := by
  simp only [isDiscreteEulerLagrange_iff]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have heq₂ : (fun y ↦ LdLoc α (q j.castSucc) y) =ᶠ[nhds (q j.succ)]
      fun y ↦ localConformalDiscreteLagrangian (σ α)
        (conformalDiscreteLagrangianGlue V σ LdLoc) (q j.castSucc) y :=
    Filter.eventually_of_mem ((V α).isOpen.mem_nhds (hq j.succ)) fun y hy ↦
      (localConformalDiscreteLagrangian_glue_eq_of_mem hagree (hq j.castSucc) hy).symm
  have heq₁ : (fun x ↦ LdLoc α x (q ⟨j.1 + 2, by omega⟩)) =ᶠ[nhds (q j.succ)]
      fun x ↦ localConformalDiscreteLagrangian (σ α)
        (conformalDiscreteLagrangianGlue V σ LdLoc) x (q ⟨j.1 + 2, by omega⟩) :=
    Filter.eventually_of_mem ((V α).isOpen.mem_nhds (hq j.succ)) fun x hx ↦
      (localConformalDiscreteLagrangian_glue_eq_of_mem hagree hx
        (hq ⟨j.1 + 2, by omega⟩)).symm
  rw [heq₂.fderiv_eq, heq₁.fderiv_eq]

end OpenCoverGluing

/-! ### 2. Discrete Locally Conformally Euler–Lagrange Equations -/

section DiscreteLCEL

variable {E : Type*}

/-- Conformal discrete action sum $S^d([q]) = \sum_{\kappa=0}^{N-1} e^{-\sigma(q_\kappa)}
L^d(q_\kappa, q_{\kappa+1})$. -/
def conformalDiscreteActionSum (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) : ℝ :=
  discreteActionSum (localConformalDiscreteLagrangian σ Ld) q

/-- Defining formula for `conformalDiscreteActionSum`. -/
theorem conformalDiscreteActionSum_def (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    conformalDiscreteActionSum σ Ld q =
      discreteActionSum (localConformalDiscreteLagrangian σ Ld) q := by rfl

/-- Explicit finite-sum expansion of `conformalDiscreteActionSum`. -/
theorem conformalDiscreteActionSum_eq_sum (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    conformalDiscreteActionSum σ Ld q =
      ∑ j : Fin N, Real.exp (-σ (q j.castSucc)) * Ld (q j.castSucc) (q j.succ) := by
  rw [conformalDiscreteActionSum_def, discreteActionSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ localConformalDiscreteLagrangian_apply σ Ld _ _

/-- On a trivial trajectory ($N = 0$), `conformalDiscreteActionSum` vanishes. -/
@[simp, grind =] theorem conformalDiscreteActionSum_zero (σ : E → ℝ) (Ld : E → E → ℝ)
    (q : Fin 1 → E) :
    conformalDiscreteActionSum σ Ld q = 0 := by
  rw [conformalDiscreteActionSum_def, discreteActionSum_zero]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete locally conformally Euler–Lagrange (dLCEL) equations: for every
interior index $1 \le \kappa < N$,
$e^{\sigma(q_\kappa) - \sigma(q_{\kappa-1})} D_2 L^d(q_{\kappa-1}, q_\kappa) =
L^d(q_\kappa, q_{\kappa+1}) D\sigma(q_\kappa) - D_1 L^d(q_\kappa, q_{\kappa+1})$. -/
def IsDiscreteLCEL (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  ∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
    Real.exp (σ (q κ) - σ (q ⟨κ.1 - 1, by omega⟩)) •
        discreteMomentumPlus Ld (q ⟨κ.1 - 1, by omega⟩) (q κ) =
      Ld (q κ) (q ⟨κ.1 + 1, by omega⟩) • fderiv ℝ σ (q κ) -
        fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ)

/-- Defining formula for `IsDiscreteLCEL`. -/
theorem isDiscreteLCEL_def (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    IsDiscreteLCEL σ Ld q =
      (∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
        Real.exp (σ (q κ) - σ (q ⟨κ.1 - 1, by omega⟩)) •
            discreteMomentumPlus Ld (q ⟨κ.1 - 1, by omega⟩) (q κ) =
          Ld (q κ) (q ⟨κ.1 + 1, by omega⟩) • fderiv ℝ σ (q κ) -
            fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ)) := by rfl

/-- Unfolding characterization of `IsDiscreteLCEL`. -/
@[simp, grind =] theorem isDiscreteLCEL_iff {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} :
    IsDiscreteLCEL σ Ld q ↔
      ∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
        Real.exp (σ (q κ) - σ (q ⟨κ.1 - 1, by omega⟩)) •
            discreteMomentumPlus Ld (q ⟨κ.1 - 1, by omega⟩) (q κ) =
          Ld (q κ) (q ⟨κ.1 + 1, by omega⟩) • fderiv ℝ σ (q κ) -
            fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ) := Iff.rfl

/-- Explicit `fderiv` characterization of `IsDiscreteLCEL`. -/
theorem isDiscreteLCEL_iff_fderiv (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsDiscreteLCEL σ Ld q ↔
      ∀ (κ : Fin (N + 1)) (hκ₀ : 1 ≤ κ.1) (hκN : κ.1 < N),
        Real.exp (σ (q κ) - σ (q ⟨κ.1 - 1, by omega⟩)) •
            fderiv ℝ (fun y ↦ Ld (q ⟨κ.1 - 1, by omega⟩) y) (q κ) =
          Ld (q κ) (q ⟨κ.1 + 1, by omega⟩) • fderiv ℝ σ (q κ) -
            fderiv ℝ (fun x ↦ Ld x (q ⟨κ.1 + 1, by omega⟩)) (q κ) := by
  simp only [isDiscreteLCEL_iff, discreteMomentumPlus_def]

/-- Panel-index characterization of `IsDiscreteLCEL` for $j \in \mathrm{Fin}\,N$ with $j + 1 < N$.
-/
theorem isDiscreteLCEL_iff_step (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    IsDiscreteLCEL σ Ld q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
            discreteMomentumPlus Ld (q j.castSucc) (q j.succ) =
          Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩) • fderiv ℝ σ (q j.succ) -
            fderiv ℝ (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) := by
  rw [isDiscreteLCEL_iff]; refine ⟨fun h j hj ↦ ?_, fun h κ hκ₀ hκN ↦ ?_⟩
  · have hjs : j.succ.1 = j.1 + 1 := Fin.val_succ j
    have h₁ : (⟨j.succ.1 - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; simp
    have h₃ : (⟨j.succ.1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.1 + 2, by omega⟩ := by ext; simp
    have hg := h j.succ (by simp) (by simpa using hj)
    rwa [h₁, h₃] at hg
  · let j : Fin N := ⟨κ.1 - 1, by omega⟩
    have hjv : j.1 = κ.1 - 1 := rfl
    have h₁ : (⟨κ.1 - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; simp [hjv]
    have h₂ : κ = j.succ := by ext; simp [hjv]; omega
    have h₃ : (⟨κ.1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.1 + 2, by omega⟩ := by
      ext; simp [hjv]; omega
    have hg := h j (by omega)
    rwa [← h₁, ← h₃, ← h₂] at hg

private lemma differentiableAt_fst_of_uncurry {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    DifferentiableAt ℝ (fun x ↦ Ld x q₁) q₀ :=
  DifferentiableAt.comp (g := Function.uncurry Ld) (f := fun x ↦ (x, q₁)) q₀ hLd
    (differentiableAt_id.prodMk (differentiableAt_const q₁))

private lemma differentiableAt_snd_of_uncurry {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    DifferentiableAt ℝ (fun y ↦ Ld q₀ y) q₁ :=
  DifferentiableAt.comp (g := Function.uncurry Ld) (f := fun y ↦ (q₀, y)) q₁ hLd
    ((differentiableAt_const q₀).prodMk differentiableAt_id)

/-- Exact first variation of `conformalDiscreteActionSum` with boundary and interior terms. -/
theorem hasDerivAt_conformalDiscreteActionSum {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    (q δq : Fin (N + 2) → E)
    (hσ : ∀ i : Fin (N + 2), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ conformalDiscreteActionSum σ Ld (fun i ↦ q i + ε • δq i))
      (-(Real.exp (-σ (q 0)) •
          (Ld (q 0) (q 1) • fderiv ℝ σ (q 0) - fderiv ℝ (fun x ↦ Ld x (q 1)) (q 0))) (δq 0) +
        (Real.exp (-σ (q (Fin.last N).castSucc)) •
          discreteMomentumPlus Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1))))
          (δq (Fin.last (N + 1))) +
        ∑ k : Fin N,
          (Real.exp (-σ (q k.castSucc.castSucc)) •
              discreteMomentumPlus Ld (q k.castSucc.castSucc) (q k.castSucc.succ) +
            Real.exp (-σ (q k.castSucc.succ)) •
              (fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ) -
                Ld (q k.castSucc.succ) (q k.succ.succ) • fderiv ℝ σ (q k.castSucc.succ)))
            (δq k.castSucc.succ)) 0 := by
  have hLloc : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry (localConformalDiscreteLagrangian σ Ld))
        (q j.castSucc, q j.succ) := fun j ↦
    differentiableAt_localConformalDiscreteLagrangian (hσ j.castSucc) (hLd j)
  have h := hasDerivAt_discreteActionSum q δq hLloc
  simp_rw [← conformalDiscreteActionSum_def] at h
  convert h using 1
  congr 1
  · congr 1
    · rw [discreteMomentumMinus_apply, fderiv_localConformalDiscreteLagrangian_fst (hσ 0)
        (by simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one] using
          differentiableAt_fst_of_uncurry (hLd 0))]
      simp [smul_eq_mul]; ring
    · rw [discreteMomentumPlus_apply, fderiv_localConformalDiscreteLagrangian_snd
        (by simpa [Fin.succ_last] using differentiableAt_snd_of_uncurry (hLd (Fin.last N)))]
      rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_localConformalDiscreteLagrangian_snd
        (differentiableAt_snd_of_uncurry (hLd k.castSucc)),
      fderiv_localConformalDiscreteLagrangian_fst (hσ k.castSucc.succ)
        (by rw [Fin.succ_castSucc]; exact differentiableAt_fst_of_uncurry (hLd k.succ))]
    rfl

/-- Fixed-endpoint first variation of `conformalDiscreteActionSum` (matching `\label{serkan}`):
boundary variations vanish and the interior sum reduces to the dLCEL pairing. -/
theorem hasDerivAt_conformalDiscreteActionSum_of_isFixedEndpointVariation {σ : E → ℝ}
    {Ld : E → E → ℝ} {N : ℕ} (q δq : Fin (N + 2) → E)
    (hσ : ∀ i : Fin (N + 2), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hfix : IsFixedEndpointVariation δq) :
    HasDerivAt (fun ε : ℝ ↦ conformalDiscreteActionSum σ Ld (fun i ↦ q i + ε • δq i))
      (∑ k : Fin N,
        (Real.exp (-σ (q k.castSucc.castSucc)) •
            discreteMomentumPlus Ld (q k.castSucc.castSucc) (q k.castSucc.succ) +
          Real.exp (-σ (q k.castSucc.succ)) •
            (fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ) -
              Ld (q k.castSucc.succ) (q k.succ.succ) • fderiv ℝ σ (q k.castSucc.succ)))
          (δq k.castSucc.succ)) 0 := by
  have h := hasDerivAt_conformalDiscreteActionSum q δq hσ hLd
  rw [hfix.1, hfix.2, map_zero, map_zero, neg_zero, add_zero, zero_add] at h
  exact h

/-- **Proposition (`\label{dLCEL-prop}`, part (a))**: `IsDiscreteLCEL σ Ld q` is equivalent to
`IsDiscreteEulerLagrange` for the local conformal discrete Lagrangian $e^{-\sigma(q_0)}
L^d(q_0, q_1)$. -/
theorem isDiscreteLCEL_iff_isDiscreteEulerLagrange {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsDiscreteLCEL σ Ld q ↔ IsDiscreteEulerLagrange (localConformalDiscreteLagrangian σ Ld) q := by
  rw [isDiscreteLCEL_iff_step, isDiscreteEulerLagrange_iff]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  let j' : Fin N := ⟨j.1 + 1, hj⟩
  have hj'1 : j'.castSucc = j.succ := rfl
  have hj'2 : j'.succ = (⟨j.1 + 2, by omega⟩ : Fin (N + 1)) := by ext; simp [j']
  have hL₂ := fderiv_localConformalDiscreteLagrangian_snd (σ := σ)
    (differentiableAt_snd_of_uncurry (hLd j))
  have hL₁ := fderiv_localConformalDiscreteLagrangian_fst
    (hσ j.succ) (hj'1 ▸ hj'2 ▸ differentiableAt_fst_of_uncurry (hLd j'))
  rw [hL₂, hL₁, ← discreteMomentumPlus_def]
  constructor
  · intro heq
    have hs := congrArg (Real.exp (-(σ (q j.succ) - σ (q j.castSucc))) • ·) heq
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, neg_sub] at hs
    rw [hs, smul_smul, ← Real.exp_add]
    have hexp : -σ (q j.castSucc) + (σ (q j.castSucc) - σ (q j.succ)) = -σ (q j.succ) := by ring
    rw [hexp, ← smul_add]
    apply ContinuousLinearMap.ext; intro v; simp
  · intro heq
    have hs := congrArg (Real.exp (σ (q j.succ)) • ·) heq
    rw [smul_add, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul, smul_zero, add_eq_zero_iff_eq_neg, ← sub_eq_add_neg] at hs
    rw [hs]; apply ContinuousLinearMap.ext; intro v; simp

/-- **Proposition (`\label{dLCEL-prop}`, part (b))**: `IsDiscreteLCEL σ Ld q` holds if and only
if the conformal discrete action sum is stationary under all fixed-endpoint variations. -/
theorem isDiscreteLCEL_iff_stationary_action {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsDiscreteLCEL σ Ld q ↔
      ∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
        HasDerivAt (fun ε : ℝ ↦ conformalDiscreteActionSum σ Ld (fun i ↦ q i + ε • δq i)) 0 0 := by
  have hLloc : ∀ j : Fin N,
      DifferentiableAt ℝ (Function.uncurry (localConformalDiscreteLagrangian σ Ld))
        (q j.castSucc, q j.succ) := fun j ↦
    differentiableAt_localConformalDiscreteLagrangian (hσ j.castSucc) (hLd j)
  exact (isDiscreteLCEL_iff_isDiscreteEulerLagrange hσ hLd).trans
    (isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLloc).symm

/-- Local-to-global dEL equivalence (`\label{dEL-loc}` ↔ `\label{dLCEL}`): on a chart $V_\alpha$
containing a trajectory $q$, the local dEL equations for $L^d_\alpha$ hold iff `IsDiscreteLCEL`
holds for the glued global Lagrangian $L^d$. -/
theorem isDiscreteLCEL_glue_iff_local_dEL {ι : Type*} {V : ι → Opens E}
    {σ : ι → E → ℝ} {LdLoc : ι → E → E → ℝ}
    (hagree : ∀ α β q₀ q₁, q₀ ∈ V α ⊓ V β → q₁ ∈ V α ⊓ V β →
      Real.exp (σ α q₀) * LdLoc α q₀ q₁ = Real.exp (σ β q₀) * LdLoc β q₀ q₁)
    (α : ι) {N : ℕ} {q : Fin (N + 1) → E} (hq : ∀ i : Fin (N + 1), q i ∈ V α)
    (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ (σ α) (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry (LdLoc α)) (q j.castSucc, q j.succ)) :
    IsDiscreteEulerLagrange (LdLoc α) q ↔
      IsDiscreteLCEL (σ α) (conformalDiscreteLagrangianGlue V σ LdLoc) q := by
  have hglue : ∀ j : Fin N,
      DifferentiableAt ℝ (Function.uncurry (conformalDiscreteLagrangianGlue V σ LdLoc))
        (q j.castSucc, q j.succ) := by
    intro j
    have heq : Function.uncurry (conformalDiscreteLagrangianGlue V σ LdLoc) =ᶠ[nhds
        (q j.castSucc, q j.succ)]
        fun x : E × E ↦ Real.exp (σ α x.1) * Function.uncurry (LdLoc α) x :=
      Filter.eventually_of_mem
        (((V α).isOpen.prod (V α).isOpen).mem_nhds ⟨hq j.castSucc, hq j.succ⟩)
        fun x hx ↦ conformalDiscreteLagrangianGlue_eq_of_mem hagree hx.1 hx.2
    have hdiff : DifferentiableAt ℝ
        (fun x : E × E ↦ Real.exp (σ α x.1) * Function.uncurry (LdLoc α) x)
        (q j.castSucc, q j.succ) :=
      ((hσ j.castSucc).comp (q j.castSucc, q j.succ) differentiableAt_fst).exp.mul (hLd j)
    exact hdiff.congr_of_eventuallyEq heq
  exact (isDiscreteEulerLagrange_local_iff_conformal_of_mem hagree α hq).trans
    (isDiscreteLCEL_iff_isDiscreteEulerLagrange hσ hglue).symm

/-- Bottom horizontal arrow of Diagram `\label{d-d}` ($\varphi = 0$): when $\sigma \equiv c$ is
constant, `IsDiscreteLCEL` reduces directly to `IsDiscreteEulerLagrange`. -/
theorem isDiscreteLCEL_const_iff (c : ℝ) (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    IsDiscreteLCEL (fun _ ↦ c) Ld q ↔ IsDiscreteEulerLagrange Ld q := by
  rw [isDiscreteLCEL_iff_step, isDiscreteEulerLagrange_iff]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have hfc : fderiv ℝ (fun _ : E ↦ c) (q j.succ) = 0 := by ext v; simp
  simp only [sub_self, Real.exp_zero, one_smul, hfc, smul_zero, zero_sub, discreteMomentumPlus_def]
  exact eq_neg_iff_add_eq_zero

end DiscreteLCEL

/-! ### 3. Discrete Legendre Transformations and `r`/`p`-Momenta -/

section DiscreteLCSLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local right discrete momentum $r^+_{01} = D_2 L^d_\alpha(q_0, q_1)$. -/
def discreteLCSLocalMomentumPlus (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ q₁

/-- Defining formula for `discreteLCSLocalMomentumPlus`. -/
theorem discreteLCSLocalMomentumPlus_def (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSLocalMomentumPlus σ Ld q₀ q₁ =
      discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ := by rfl

/-- Pointwise evaluation of `discreteLCSLocalMomentumPlus`. -/
@[simp, grind =] theorem discreteLCSLocalMomentumPlus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ v : E) :
    discreteLCSLocalMomentumPlus σ Ld q₀ q₁ v =
      discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ v := by rfl

/-- Local left discrete momentum $r^-_{01} = -D_1 L^d_\alpha(q_0, q_1)$. -/
def discreteLCSLocalMomentumMinus (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld) q₀ q₁

/-- Defining formula for `discreteLCSLocalMomentumMinus`. -/
theorem discreteLCSLocalMomentumMinus_def (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSLocalMomentumMinus σ Ld q₀ q₁ =
      discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ := by rfl

/-- Pointwise evaluation of `discreteLCSLocalMomentumMinus`. -/
@[simp, grind =] theorem discreteLCSLocalMomentumMinus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ v : E) :
    discreteLCSLocalMomentumMinus σ Ld q₀ q₁ v =
      discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ v := by rfl

/-- Global right discrete momentum $p^+_{01} = D_2 L^d(q_0, q_1)$. -/
def discreteLCSMomentumPlus (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  discreteMomentumPlus Ld q₀ q₁

/-- Defining formula for `discreteLCSMomentumPlus`. -/
theorem discreteLCSMomentumPlus_def (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSMomentumPlus Ld q₀ q₁ = discreteMomentumPlus Ld q₀ q₁ := by rfl

/-- Pointwise evaluation of `discreteLCSMomentumPlus`. -/
@[simp, grind =] theorem discreteLCSMomentumPlus_apply (Ld : E → E → ℝ) (q₀ q₁ v : E) :
    discreteLCSMomentumPlus Ld q₀ q₁ v = discreteMomentumPlus Ld q₀ q₁ v := by rfl

/-- Global left discrete momentum $p^-_{01} = L^d(q_0, q_1)\, D\sigma(q_0) - D_1 L^d(q_0, q_1)$.
-/
def discreteLCSMomentumMinus (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  Ld q₀ q₁ • fderiv ℝ σ q₀ - fderiv ℝ (fun x ↦ Ld x q₁) q₀

/-- Defining formula for `discreteLCSMomentumMinus`. -/
theorem discreteLCSMomentumMinus_def (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSMomentumMinus σ Ld q₀ q₁ =
      Ld q₀ q₁ • fderiv ℝ σ q₀ - fderiv ℝ (fun x ↦ Ld x q₁) q₀ := by rfl

/-- Pointwise evaluation of `discreteLCSMomentumMinus`. -/
@[simp, grind =] theorem discreteLCSMomentumMinus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ v : E) :
    discreteLCSMomentumMinus σ Ld q₀ q₁ v =
      Ld q₀ q₁ * fderiv ℝ σ q₀ v - fderiv ℝ (fun x ↦ Ld x q₁) q₀ v := by rfl

/-- Local right discrete Legendre transformation $\mathbb{F}^+ L^d_\alpha$. -/
def discreteLCSLocalLegendrePlus (σ : E → ℝ) (Ld : E → E → ℝ) (x : E × E) :
    E × StrongDual ℝ E :=
  discreteLegendrePlus (localConformalDiscreteLagrangian σ Ld) x

/-- Defining formula for `discreteLCSLocalLegendrePlus`. -/
theorem discreteLCSLocalLegendrePlus_def (σ : E → ℝ) (Ld : E → E → ℝ) :
    discreteLCSLocalLegendrePlus σ Ld =
      discreteLegendrePlus (localConformalDiscreteLagrangian σ Ld) := by rfl

/-- Pointwise evaluation of `discreteLCSLocalLegendrePlus`. -/
@[simp, grind =] theorem discreteLCSLocalLegendrePlus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) :
    discreteLCSLocalLegendrePlus σ Ld (q₀, q₁) =
      (q₁, discreteLCSLocalMomentumPlus σ Ld q₀ q₁) := by
  rw [discreteLCSLocalLegendrePlus_def, discreteLegendrePlus_apply]; rfl

/-- Local left discrete Legendre transformation $\mathbb{F}^- L^d_\alpha$. -/
def discreteLCSLocalLegendreMinus (σ : E → ℝ) (Ld : E → E → ℝ) (x : E × E) :
    E × StrongDual ℝ E :=
  discreteLegendreMinus (localConformalDiscreteLagrangian σ Ld) x

/-- Defining formula for `discreteLCSLocalLegendreMinus`. -/
theorem discreteLCSLocalLegendreMinus_def (σ : E → ℝ) (Ld : E → E → ℝ) :
    discreteLCSLocalLegendreMinus σ Ld =
      discreteLegendreMinus (localConformalDiscreteLagrangian σ Ld) := by rfl

/-- Pointwise evaluation of `discreteLCSLocalLegendreMinus`. -/
@[simp, grind =] theorem discreteLCSLocalLegendreMinus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) :
    discreteLCSLocalLegendreMinus σ Ld (q₀, q₁) =
      (q₀, discreteLCSLocalMomentumMinus σ Ld q₀ q₁) := by
  rw [discreteLCSLocalLegendreMinus_def, discreteLegendreMinus_apply]; rfl

/-- Global right discrete Legendre transformation $\mathbb{F}^+ L^d$ in terms of $p^+$. -/
def discreteLCSLegendrePlus (Ld : E → E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.2, discreteLCSMomentumPlus Ld x.1 x.2)

/-- Defining formula for `discreteLCSLegendrePlus`. -/
theorem discreteLCSLegendrePlus_def (Ld : E → E → ℝ) :
    discreteLCSLegendrePlus Ld = discreteLegendrePlus Ld := by
  rw [discreteLegendrePlus_def]; rfl

/-- Pointwise evaluation of `discreteLCSLegendrePlus`. -/
@[simp, grind =] theorem discreteLCSLegendrePlus_apply (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSLegendrePlus Ld (q₀, q₁) = (q₁, discreteLCSMomentumPlus Ld q₀ q₁) := by rfl

/-- Global left discrete Legendre transformation $\mathbb{F}^-_\sigma L^d$ in terms of $p^-$. -/
def discreteLCSLegendreMinus (σ : E → ℝ) (Ld : E → E → ℝ) (x : E × E) : E × StrongDual ℝ E :=
  (x.1, discreteLCSMomentumMinus σ Ld x.1 x.2)

/-- Defining formula for `discreteLCSLegendreMinus`. -/
theorem discreteLCSLegendreMinus_def (σ : E → ℝ) (Ld : E → E → ℝ) :
    discreteLCSLegendreMinus σ Ld =
      fun x : E × E ↦ (x.1, discreteLCSMomentumMinus σ Ld x.1 x.2) := by rfl

/-- Pointwise evaluation of `discreteLCSLegendreMinus`. -/
@[simp, grind =] theorem discreteLCSLegendreMinus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ : E) :
    discreteLCSLegendreMinus σ Ld (q₀, q₁) = (q₀, discreteLCSMomentumMinus σ Ld q₀ q₁) := by rfl

/-- Exact formula: $r^+_{01} = e^{-\sigma(q_0)} p^+_{01}$. -/
theorem discreteMomentumPlus_localConformalDiscreteLagrangian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀ q₁ : E} (hLd : DifferentiableAt ℝ (fun y ↦ Ld q₀ y) q₁) :
    discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ =
      Real.exp (-σ q₀) • discreteLCSMomentumPlus Ld q₀ q₁ := by
  rw [discreteMomentumPlus_def, fderiv_localConformalDiscreteLagrangian_snd hLd,
    discreteLCSMomentumPlus_def, discreteMomentumPlus_def]

/-- Exact formula: $r^-_{01} = e^{-\sigma(q_0)} p^-_{01}$. -/
theorem discreteMomentumMinus_localConformalDiscreteLagrangian {σ : E → ℝ} {Ld : E → E → ℝ}
    {q₀ q₁ : E} (hσ : DifferentiableAt ℝ σ q₀)
    (hLd : DifferentiableAt ℝ (fun x ↦ Ld x q₁) q₀) :
    discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld) q₀ q₁ =
      Real.exp (-σ q₀) • discreteLCSMomentumMinus σ Ld q₀ q₁ := by
  rw [discreteMomentumMinus_def, fderiv_localConformalDiscreteLagrangian_fst hσ hLd,
    discreteLCSMomentumMinus_def]
  apply ContinuousLinearMap.ext; intro v
  simp; ring

/-- Local-to-global right momentum relation $r^+_{01} = e^{-\sigma(q_0)} p^+_{01}$. -/
theorem discreteLCSLocalMomentumPlus_eq {σ : E → ℝ} {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hLd : DifferentiableAt ℝ (fun y ↦ Ld q₀ y) q₁) :
    discreteLCSLocalMomentumPlus σ Ld q₀ q₁ =
      Real.exp (-σ q₀) • discreteLCSMomentumPlus Ld q₀ q₁ :=
  discreteMomentumPlus_localConformalDiscreteLagrangian hLd

/-- Local-to-global left momentum relation $r^-_{01} = e^{-\sigma(q_0)} p^-_{01}$. -/
theorem discreteLCSLocalMomentumMinus_eq {σ : E → ℝ} {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hσ : DifferentiableAt ℝ σ q₀) (hLd : DifferentiableAt ℝ (fun x ↦ Ld x q₁) q₀) :
    discreteLCSLocalMomentumMinus σ Ld q₀ q₁ =
      Real.exp (-σ q₀) • discreteLCSMomentumMinus σ Ld q₀ q₁ :=
  discreteMomentumMinus_localConformalDiscreteLagrangian hσ hLd

/-- At constant $\sigma \equiv c$, $p^-_{01}$ reduces to the classical left discrete momentum. -/
theorem discreteLCSMomentumMinus_const (c : ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSMomentumMinus (fun _ ↦ c) Ld q₀ q₁ = discreteMomentumMinus Ld q₀ q₁ := by
  have hc : fderiv ℝ (fun _ : E ↦ c) q₀ = 0 := by ext v; simp
  rw [discreteLCSMomentumMinus_def, hc, smul_zero, zero_sub, discreteMomentumMinus_def]

/-- At constant $\sigma \equiv c$, `discreteLCSLegendreMinus` reduces to `discreteLegendreMinus`.
-/
theorem discreteLCSLegendreMinus_const (c : ℝ) (Ld : E → E → ℝ) :
    discreteLCSLegendreMinus (fun _ ↦ c) Ld = discreteLegendreMinus Ld := by
  funext x; rw [discreteLCSLegendreMinus_def, discreteLegendreMinus_def]
  exact Prod.ext rfl (discreteLCSMomentumMinus_const c Ld x.1 x.2)

/-- Single-node $r$-momentum characterization of `IsDiscreteLCEL`:
$r_\kappa = r^+_{\kappa-1, \kappa} = r^-_{\kappa, \kappa+1}$. -/
theorem isDiscreteLCEL_iff_exists_r_momentum {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    IsDiscreteLCEL σ Ld q ↔
      ∃ r : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        r j.castSucc =
          discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld)
            (q j.castSucc) (q j.succ) ∧
        r j.succ =
          discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld)
            (q j.castSucc) (q j.succ) :=
  (isDiscreteLCEL_iff_isDiscreteEulerLagrange hσ hLd).trans
    (isDiscreteEulerLagrange_iff_exists_momentum (localConformalDiscreteLagrangian σ Ld) q)

/-- Single-node $p$-momentum characterization of `IsDiscreteLCEL`:
$p_\kappa = e^{\sigma(q_\kappa) - \sigma(q_{\kappa-1})} p^+_{\kappa-1, \kappa} =
p^-_{\kappa, \kappa+1}$. -/
theorem isDiscreteLCEL_iff_exists_p_momentum (σ : E → ℝ) (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsDiscreteLCEL σ Ld q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = discreteLCSMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
        p j.succ = Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
          discreteLCSMomentumPlus Ld (q j.castSucc) (q j.succ) := by
  rw [isDiscreteLCEL_iff_step]
  constructor
  · intro hmatch
    refine ⟨fun i ↦
      if hi : i.1 < N then
        discreteLCSMomentumMinus σ Ld (q ⟨i.1, by omega⟩) (q ⟨i.1 + 1, by omega⟩)
      else if hN : 0 < N then
        Real.exp (σ (q ⟨N, by omega⟩) - σ (q ⟨N - 1, by omega⟩)) •
          discreteLCSMomentumPlus Ld (q ⟨N - 1, by omega⟩) (q ⟨N, by omega⟩)
      else 0, fun j ↦ ⟨?_, ?_⟩⟩
    · simp only [Fin.val_castSucc, j.2, ↓reduceDIte]; rfl
    · by_cases hj : j.1 + 1 < N
      · simp only [Fin.val_succ, hj, ↓reduceDIte]
        have h' := hmatch j hj
        rw [← discreteLCSMomentumPlus_def, ← discreteLCSMomentumMinus_def] at h'
        exact h'.symm
      · have hN : 0 < N := by omega
        have hjN : j.1 = N - 1 := by omega
        simp only [Fin.val_succ, hj, ↓reduceDIte, hN]
        have h1 : (⟨N - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; simp [hjN]
        have h2 : (⟨N, by omega⟩ : Fin (N + 1)) = j.succ := by ext; simp [hjN]; omega
        rw [h1, h2]
  · rintro ⟨p, hp⟩ j hj
    let j' : Fin N := ⟨j.1 + 1, hj⟩
    have heq := (hp j).2.symm.trans ((Fin.ext rfl : j'.castSucc = j.succ) ▸ (hp j').1)
    rwa [discreteLCSMomentumPlus_def, discreteLCSMomentumMinus_def] at heq

/-- Rescaling a $p$-momentum sequence by $r_\kappa = e^{-\sigma(q_\kappa)} p_\kappa$ yields an
$r$-momentum sequence. -/
theorem r_momentum_of_p_momentum {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ} {q : Fin (N + 1) → E}
    (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    {p : Fin (N + 1) → StrongDual ℝ E}
    (hp : ∀ j : Fin N,
      p j.castSucc = discreteLCSMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      p j.succ = Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
        discreteLCSMomentumPlus Ld (q j.castSucc) (q j.succ)) :
    ∀ j : Fin N,
      Real.exp (-σ (q j.castSucc)) • p j.castSucc =
        discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld)
          (q j.castSucc) (q j.succ) ∧
      Real.exp (-σ (q j.succ)) • p j.succ =
        discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld)
          (q j.castSucc) (q j.succ) := by
  intro j
  refine ⟨?_, ?_⟩
  · rw [(hp j).1, discreteMomentumMinus_localConformalDiscreteLagrangian (hσ j.castSucc)
      (differentiableAt_fst_of_uncurry (hLd j))]
  · rw [(hp j).2, discreteMomentumPlus_localConformalDiscreteLagrangian
      (differentiableAt_snd_of_uncurry (hLd j)), smul_smul, ← Real.exp_add]
    have hexp : -σ (q j.succ) + (σ (q j.succ) - σ (q j.castSucc)) = -σ (q j.castSucc) := by ring
    rw [hexp]

/-- Exact $r$–$p$ momentum relation: $r_\kappa = e^{-\sigma(q_\kappa)}
p_\kappa$ at every node $\kappa$ (for $N \ge 1$). -/
theorem r_momentum_eq_exp_neg_smul_p_momentum {σ : E → ℝ} {Ld : E → E → ℝ} {N : ℕ}
    (hN : 1 ≤ N) {q : Fin (N + 1) → E} (hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ σ (q i))
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    {r p : Fin (N + 1) → StrongDual ℝ E}
    (hr : ∀ j : Fin N,
      r j.castSucc =
        discreteMomentumMinus (localConformalDiscreteLagrangian σ Ld)
          (q j.castSucc) (q j.succ) ∧
      r j.succ =
        discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld)
          (q j.castSucc) (q j.succ))
    (hp : ∀ j : Fin N,
      p j.castSucc = discreteLCSMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      p j.succ = Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
        discreteLCSMomentumPlus Ld (q j.castSucc) (q j.succ)) :
    ∀ i : Fin (N + 1), r i = Real.exp (-σ (q i)) • p i := by
  intro i
  have hrp := r_momentum_of_p_momentum hσ hLd hp
  by_cases hi : i.1 < N
  · let j : Fin N := ⟨i.1, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    exact hj ▸ (hr j).1.trans (hrp j).1.symm
  · have hi0 : 1 ≤ i.1 := by omega
    let j : Fin N := ⟨i.1 - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    exact hj ▸ (hr j).2.trans (hrp j).2.symm

end DiscreteLCSLegendre

/-! ### 4. Discrete Locally Conformally Poincaré–Cartan Forms -/

section DiscreteLCSPoincareCartan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conformal factor lifted to $E \times E$ via the first projection: $(q_0, q_1) \mapsto
\sigma(q_0)$. -/
def discreteBaseFactor (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) : C^∞⟮𝓘(ℝ, E × E), E × E; ℝ⟯ :=
  ⟨fun x ↦ σ x.1, (hσ.comp contDiff_fst).contMDiff⟩

/-- Defining formula for `discreteBaseFactor`. -/
theorem discreteBaseFactor_def (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    (discreteBaseFactor σ hσ : E × E → ℝ) = fun x ↦ σ x.1 := by rfl

/-- Pointwise evaluation of `discreteBaseFactor`. -/
@[simp, grind =] theorem discreteBaseFactor_apply (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (x : E × E) :
    discreteBaseFactor σ hσ x = σ x.1 := by rfl

/-- Discrete Lee one-form $\varphi_d = d(\sigma \circ \mathrm{fst})$ on $E \times E$. -/
def discreteLeeForm (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, E × E) 0 (SmoothForm.ofFunction (discreteBaseFactor σ hσ))

/-- Defining formula for `discreteLeeForm`. -/
theorem discreteLeeForm_def (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    discreteLeeForm σ hσ =
      mextDerivₗ 𝓘(ℝ, E × E) 0 (SmoothForm.ofFunction (discreteBaseFactor σ hσ)) := by rfl

/-- Pointwise evaluation of `discreteLeeForm`: $(\varphi_d)_{(q_0, q_1)}(v_0, v_1) =
D\sigma(q_0)(v_0)$. -/
@[simp, grind =] theorem discreteLeeForm_apply (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (x : E × E) (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (discreteLeeForm σ hσ).1 x v = fderiv ℝ σ x.1 (v 0).1 := by
  let u : E × E := v 0
  have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [discreteLeeForm_def, hv, mextDerivₗ_zero_apply,
    SmoothForm.ofFunction_apply_zero (discreteBaseFactor σ hσ), mvfderiv_eq_fderiv_apply]
  have hcomp : (discreteBaseFactor σ hσ : E × E → ℝ) = σ ∘ Prod.fst := rfl
  have hdiff : DifferentiableAt ℝ σ x.1 := (hσ.differentiable (by simp)) x.1
  change fderiv ℝ (discreteBaseFactor σ hσ : E × E → ℝ) x u = fderiv ℝ σ x.1 u.1
  rw [hcomp, fderiv_comp x hdiff differentiableAt_fst, ContinuousLinearMap.comp_apply, fderiv_fst]
  rfl

/-- The discrete Lee one-form $\varphi_d = d(\sigma \circ \mathrm{fst})$ is closed. -/
theorem isClosed_discreteLeeForm (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) :
    (discreteLeeForm σ hσ).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ _

/-- At a constant conformal factor $\sigma \equiv c$, `discreteLeeForm` vanishes. -/
theorem discreteLeeForm_const (c : ℝ) :
    discreteLeeForm (fun _ : E ↦ c) contDiff_const = 0 := by
  apply Subtype.ext; funext x; ext v
  have hc : fderiv ℝ (fun _ : E ↦ c) x.1 = 0 := by ext w; simp
  rw [discreteLeeForm_apply, hc]; rfl

/-- Local right discrete Poincaré–Cartan one-form $\theta^+_\alpha = (\mathbb{F}^+ L^d_\alpha)^*
\Theta_\alpha$. -/
def discreteLCSLocalPoincareCartanOnePlus (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  discretePoincareCartanOnePlus (localConformalDiscreteLagrangian σ Ld)
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- Defining formula for `discreteLCSLocalPoincareCartanOnePlus`. -/
theorem discreteLCSLocalPoincareCartanOnePlus_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSLocalPoincareCartanOnePlus σ Ld hσ hLd =
      discretePoincareCartanOnePlus (localConformalDiscreteLagrangian σ Ld)
        (contDiff_localConformalDiscreteLagrangian hσ hLd) := by rfl

/-- Pointwise evaluation of $\theta^+_\alpha$. -/
@[simp, grind =] theorem discreteLCSLocalPoincareCartanOnePlus_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (x : E × E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (discreteLCSLocalPoincareCartanOnePlus σ Ld hσ hLd).1 x v =
      Real.exp (-σ x.1) * discreteMomentumPlus Ld x.1 x.2 (v 0).2 := by
  rw [discreteLCSLocalPoincareCartanOnePlus_def, discretePoincareCartanOnePlus_apply,
    discreteMomentumPlus_localConformalDiscreteLagrangian
      (differentiableAt_snd_of_uncurry (hLd.differentiable (by simp) x))]
  rfl

/-- Local left discrete Poincaré–Cartan one-form $\theta^-_\alpha = (\mathbb{F}^- L^d_\alpha)^*
\Theta_\alpha$. -/
def discreteLCSLocalPoincareCartanOneMinus (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  discretePoincareCartanOneMinus (localConformalDiscreteLagrangian σ Ld)
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- Defining formula for `discreteLCSLocalPoincareCartanOneMinus`. -/
theorem discreteLCSLocalPoincareCartanOneMinus_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSLocalPoincareCartanOneMinus σ Ld hσ hLd =
      discretePoincareCartanOneMinus (localConformalDiscreteLagrangian σ Ld)
        (contDiff_localConformalDiscreteLagrangian hσ hLd) := by rfl

/-- Pointwise evaluation of $\theta^-_\alpha$. -/
@[simp, grind =] theorem discreteLCSLocalPoincareCartanOneMinus_apply (σ : E → ℝ)
    (Ld : E → E → ℝ) (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (x : E × E) (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (discreteLCSLocalPoincareCartanOneMinus σ Ld hσ hLd).1 x v =
      Real.exp (-σ x.1) * discreteLCSMomentumMinus σ Ld x.1 x.2 (v 0).1 := by
  rw [discreteLCSLocalPoincareCartanOneMinus_def, discretePoincareCartanOneMinus_apply,
    discreteMomentumMinus_localConformalDiscreteLagrangian (hσ.differentiable (by simp) x.1)
      (differentiableAt_fst_of_uncurry (hLd.differentiable (by simp) x))]
  rfl

/-- Local discrete Poincaré–Cartan two-form $\omega^+_\alpha = -d\theta^+_\alpha$. -/
def discreteLCSLocalPoincareCartanTwo (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothTwoForm 𝓘(ℝ, E × E) (E × E) :=
  discretePoincareCartanTwo (localConformalDiscreteLagrangian σ Ld)
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- Defining formula for `discreteLCSLocalPoincareCartanTwo`. -/
theorem discreteLCSLocalPoincareCartanTwo_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSLocalPoincareCartanTwo σ Ld hσ hLd =
      discretePoincareCartanTwo (localConformalDiscreteLagrangian σ Ld)
        (contDiff_localConformalDiscreteLagrangian hσ hLd) := by rfl

/-- The exterior derivatives of $\theta^+_\alpha$ and $\theta^-_\alpha$ coincide:
$-d\theta^-_\alpha = \omega^+_\alpha$. -/
theorem neg_mextDerivₗ_discreteLCSLocalPoincareCartanOneMinus (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    -mextDerivₗ 𝓘(ℝ, E × E) 1 (discreteLCSLocalPoincareCartanOneMinus σ Ld hσ hLd) =
      discreteLCSLocalPoincareCartanTwo σ Ld hσ hLd :=
  neg_mextDerivₗ_discretePoincareCartanOneMinus (localConformalDiscreteLagrangian σ Ld)
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- Conformal rescaling of the right Poincaré–Cartan one-form: $\theta^+_\alpha = e^{-\sigma}
\theta^{d+}$. -/
theorem discreteLCSLocalPoincareCartanOnePlus_eq_expSMul (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSLocalPoincareCartanOnePlus σ Ld hσ hLd =
      expSMulEquiv 1 (discreteBaseFactor σ hσ) (-1) (discretePoincareCartanOnePlus Ld hLd) := by
  apply Subtype.ext; funext x; ext v
  rw [discreteLCSLocalPoincareCartanOnePlus_apply, coe_expSMulEquiv,
    ContinuousAlternatingMap.smul_apply, discretePoincareCartanOnePlus_apply,
    discreteBaseFactor_apply, smul_eq_mul, neg_one_mul]

/-- Global realization of the right Poincaré–Cartan one-form: $\theta^{d+} = e^\sigma
\theta^+_\alpha$. -/
theorem expSMul_discreteLCSLocalPoincareCartanOnePlus (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    expSMulEquiv 1 (discreteBaseFactor σ hσ) 1
        (discreteLCSLocalPoincareCartanOnePlus σ Ld hσ hLd) =
      discretePoincareCartanOnePlus Ld hLd := by
  rw [discreteLCSLocalPoincareCartanOnePlus_eq_expSMul, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.apply_symm_apply]

/-- Discrete locally conformally Poincaré–Cartan two-form $\omega_\varphi^{d+} = -d_\varphi
\theta^{d+}$. -/
def discreteLCSPoincareCartanTwo (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothTwoForm 𝓘(ℝ, E × E) (E × E) :=
  -SmoothForm.lichnerowiczDerivₗ (discreteLeeForm σ hσ) 1 (discretePoincareCartanOnePlus Ld hLd)

/-- Defining formula $\omega_\varphi^{d+} = -d_\varphi \theta^{d+}$ for
`discreteLCSPoincareCartanTwo`. -/
theorem discreteLCSPoincareCartanTwo_def (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSPoincareCartanTwo σ Ld hσ hLd =
      -SmoothForm.lichnerowiczDerivₗ (discreteLeeForm σ hσ) 1
        (discretePoincareCartanOnePlus Ld hLd) := by rfl

/-- Splitting formula: $\omega_\varphi^{d+} = \omega^{d+} + d\sigma \wedge
\theta^{d+}$. -/
theorem discreteLCSPoincareCartanTwo_eq_add_wedge (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSPoincareCartanTwo σ Ld hσ hLd =
      discretePoincareCartanTwo Ld hLd +
        SmoothForm.wedge (discreteLeeForm σ hσ) (discretePoincareCartanOnePlus Ld hLd) := by
  apply Subtype.ext; funext x; ext v
  rw [discreteLCSPoincareCartanTwo_def, SmoothForm.lichnerowiczDerivₗ_def,
    discretePoincareCartanTwo_def]
  change -((mextDerivₗ 𝓘(ℝ, E × E) 1 (discretePoincareCartanOnePlus Ld hLd)).1 x v -
      (SmoothForm.wedge (discreteLeeForm σ hσ) (discretePoincareCartanOnePlus Ld hLd)).1 x v) =
    -(mextDerivₗ 𝓘(ℝ, E × E) 1 (discretePoincareCartanOnePlus Ld hLd)).1 x v +
      (SmoothForm.wedge (discreteLeeForm σ hσ) (discretePoincareCartanOnePlus Ld hLd)).1 x v
  ring

/-- Local-to-global conformal identity: $\omega_\varphi^{d+} = e^\sigma \omega^+_\alpha$. -/
theorem discreteLCSPoincareCartanTwo_eq_expSMul_local (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSPoincareCartanTwo σ Ld hσ hLd =
      expSMulEquiv 2 (discreteBaseFactor σ hσ) 1
        (discreteLCSLocalPoincareCartanTwo σ Ld hσ hLd) := by
  have hgauge := SmoothForm.lichnerowiczDerivₗ_add_mextDeriv (discreteBaseFactor σ hσ)
    (0 : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1) (discretePoincareCartanOnePlus Ld hLd)
  rw [zero_add, SmoothForm.lichnerowiczDerivₗ_zero_oneForm, ← discreteLeeForm_def,
    ← discreteLCSLocalPoincareCartanOnePlus_eq_expSMul] at hgauge
  rw [discreteLCSPoincareCartanTwo_def, hgauge, discreteLCSLocalPoincareCartanTwo_def,
    discretePoincareCartanTwo_def, discreteLCSLocalPoincareCartanOnePlus_def, map_neg]

private theorem expSMulEquiv_wedge_one_one (f : C^∞⟮𝓘(ℝ, E × E), E × E; ℝ⟯)
    (η θ : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1) :
    expSMulEquiv 2 f 1 (SmoothForm.wedge η θ) = SmoothForm.wedge η (expSMulEquiv 1 f 1 θ) := by
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply,
    SmoothForm.wedge_apply_one_one, SmoothForm.wedge_apply_one_one, coe_expSMulEquiv,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Relation between global and local discrete Poincaré–Cartan two-forms:
$\omega^{d+} = e^\sigma (\omega^+_\alpha - d\sigma \wedge \theta^+_\alpha)$. -/
theorem discretePoincareCartanTwo_eq_expSMul_local_sub_wedge (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discretePoincareCartanTwo Ld hLd =
      expSMulEquiv 2 (discreteBaseFactor σ hσ) 1
        (discreteLCSLocalPoincareCartanTwo σ Ld hσ hLd -
          SmoothForm.wedge (discreteLeeForm σ hσ)
            (discreteLCSLocalPoincareCartanOnePlus σ Ld hσ hLd)) := by
  rw [map_sub, ← discreteLCSPoincareCartanTwo_eq_expSMul_local, expSMulEquiv_wedge_one_one,
    expSMul_discreteLCSLocalPoincareCartanOnePlus, discreteLCSPoincareCartanTwo_eq_add_wedge,
    add_sub_cancel_right]

/-- Twisted mixed Hessian operator $D_1 D_2 L^d(q_0, q_1) - D\sigma(q_0) \otimes D_2 L^d(q_0,
q_1) : E \to_L E^*$. -/
def discreteLCSMixedHessian (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    E →L[ℝ] StrongDual ℝ E :=
  discreteMixedHessian Ld q₀ q₁ - (fderiv ℝ σ q₀).smulRight (discreteMomentumPlus Ld q₀ q₁)

/-- Defining formula for `discreteLCSMixedHessian`. -/
theorem discreteLCSMixedHessian_def (σ : E → ℝ) (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteLCSMixedHessian σ Ld q₀ q₁ =
      discreteMixedHessian Ld q₀ q₁ -
        (fderiv ℝ σ q₀).smulRight (discreteMomentumPlus Ld q₀ q₁) := by rfl

/-- Pointwise evaluation of `discreteLCSMixedHessian`. -/
@[simp, grind =] theorem discreteLCSMixedHessian_apply (σ : E → ℝ) (Ld : E → E → ℝ)
    (q₀ q₁ u₀ v₁ : E) :
    discreteLCSMixedHessian σ Ld q₀ q₁ u₀ v₁ =
      discreteMixedHessian Ld q₀ q₁ u₀ v₁ -
        fderiv ℝ σ q₀ u₀ * discreteMomentumPlus Ld q₀ q₁ v₁ := by
  rw [discreteLCSMixedHessian_def]; rfl

/-- The mixed Hessian of $L^d_\alpha = e^{-\sigma} L^d$ equals $e^{-\sigma(q_0)}$ times
`discreteLCSMixedHessian`. -/
theorem discreteMixedHessian_localConformalDiscreteLagrangian {σ : E → ℝ} {Ld : E → E → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : E) :
    discreteMixedHessian (localConformalDiscreteLagrangian σ Ld) q₀ q₁ =
      Real.exp (-σ q₀) • discreteLCSMixedHessian σ Ld q₀ q₁ := by
  have hfun : (fun x : E ↦ discreteMomentumPlus (localConformalDiscreteLagrangian σ Ld) x q₁) =
      fun x : E ↦ Real.exp (-σ x) • discreteMomentumPlus Ld x q₁ := funext fun x ↦
    discreteMomentumPlus_localConformalDiscreteLagrangian
      (differentiableAt_snd_of_uncurry (hLd.differentiable (by simp) (x, q₁)))
  have hσd : DifferentiableAt ℝ σ q₀ := (hσ.differentiable (by simp)) q₀
  have hexp : HasFDerivAt (fun x ↦ Real.exp (-σ x))
      ((-Real.exp (-σ q₀)) • fderiv ℝ σ q₀) q₀ := by
    have hcomp := (Real.hasDerivAt_exp (-σ q₀)).comp_hasFDerivAt q₀ hσd.hasFDerivAt.neg
    change HasFDerivAt (fun x ↦ Real.exp (-σ x)) _ q₀ at hcomp
    convert hcomp using 1
    apply ContinuousLinearMap.ext; intro v; simp
  have hp : DifferentiableAt ℝ (fun x ↦ discreteMomentumPlus Ld x q₁) q₀ := by
    simpa [Function.comp_def] using
      ((contDiff_discreteMomentumPlus (n := ∞) (by simpa using hLd)).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q₀
  have hsmul := hexp.smul hp.hasFDerivAt
  change HasFDerivAt (fun x ↦ Real.exp (-σ x) • discreteMomentumPlus Ld x q₁) _ q₀ at hsmul
  rw [discreteMixedHessian_def, hfun, hsmul.fderiv, ← discreteMixedHessian_def]
  ext u₀ v₁; simp [smul_eq_mul]; ring

/-- Regularity of the local conformal discrete Lagrangian is equivalent to invertibility of
`discreteLCSMixedHessian` everywhere. -/
theorem isRegularDiscreteLagrangian_localConformal_iff {σ : E → ℝ} {Ld : E → E → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) ↔
      ∀ q₀ q₁ : E, (discreteLCSMixedHessian σ Ld q₀ q₁).IsInvertible := by
  rw [isRegularDiscreteLagrangian_iff]
  refine forall_congr' fun q₀ ↦ forall_congr' fun q₁ ↦ ?_
  rw [discreteMixedHessian_localConformalDiscreteLagrangian hσ hLd q₀ q₁,
    ContinuousLinearMap.isInvertible_smul_iff (Real.exp_pos _).ne']

/-- Explicit bilinear evaluation formula for $\omega_\varphi^{d+}$ (matching lines 739–743, with
the $dq_1 \wedge dq_1$ second-derivative term vanishing by symmetry of mixed partials). -/
theorem eval₂_discreteLCSPoincareCartanTwo (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : E)
    (u v : TangentSpace 𝓘(ℝ, E × E) (q₀, q₁)) :
    SmoothBundleForm.eval₂ (discreteLCSPoincareCartanTwo σ Ld hσ hLd) (q₀, q₁) u v =
      (fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ u.2) q₀ v.1 -
        fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ v.2) q₀ u.1) +
      (fderiv ℝ σ q₀ u.1 * fderiv ℝ (fun y ↦ Ld q₀ y) q₁ v.2 -
        fderiv ℝ σ q₀ v.1 * fderiv ℝ (fun y ↦ Ld q₀ y) q₁ u.2) := by
  rw [discreteLCSPoincareCartanTwo_eq_add_wedge, SmoothBundleForm.eval₂_add,
    eval₂_discretePoincareCartanTwo, SmoothForm.eval₂_wedge_one_one, discreteLeeForm_apply,
    discreteLeeForm_apply, discretePoincareCartanOnePlus_apply,
    discretePoincareCartanOnePlus_apply]
  rfl

/-- Evaluation of `discreteLCSPoincareCartanTwo` in terms of `discreteLCSMixedHessian`. -/
theorem eval₂_discreteLCSPoincareCartanTwo_eq_mixedHessian (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : E)
    (u v : TangentSpace 𝓘(ℝ, E × E) (q₀, q₁)) :
    SmoothBundleForm.eval₂ (discreteLCSPoincareCartanTwo σ Ld hσ hLd) (q₀, q₁) u v =
      discreteLCSMixedHessian σ Ld q₀ q₁ v.1 u.2 -
        discreteLCSMixedHessian σ Ld q₀ q₁ u.1 v.2 := by
  rw [eval₂_discreteLCSPoincareCartanTwo, discreteLCSMixedHessian_apply,
    discreteLCSMixedHessian_apply, discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ v.1 u.2,
    discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ u.1 v.2, discreteMomentumPlus_apply,
    discreteMomentumPlus_apply]
  ring

private lemma fderiv_fin_eq_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ) (q w : Fin n → ℝ) :
    fderiv ℝ f q w = ∑ i : Fin n, fderiv ℝ f q (Pi.single i 1) * w i := by
  have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) :=
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, mul_comm]

/-- Coordinate expansion of $\omega_\varphi^{d+}$ on $\mathbb{R}^n \times \mathbb{R}^n$
(matching lines 741–742). -/
theorem eval₂_discreteLCSPoincareCartanTwo_fin {n : ℕ} (σ : (Fin n → ℝ) → ℝ)
    (Ld : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) (q₀ q₁ : Fin n → ℝ)
    (u v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (q₀, q₁)) :
    SmoothBundleForm.eval₂ (discreteLCSPoincareCartanTwo σ Ld hσ hLd) (q₀, q₁) u v =
      ∑ i : Fin n, ∑ j : Fin n,
        (-fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1)) q₀ (Pi.single i 1) +
          fderiv ℝ σ q₀ (Pi.single i 1) * fderiv ℝ (fun y ↦ Ld q₀ y) q₁ (Pi.single j 1)) *
          (u.1 i * v.2 j - v.1 i * u.2 j) := by
  rw [eval₂_discreteLCSPoincareCartanTwo_eq_mixedHessian]
  have hM : ∀ a b : Fin n → ℝ,
      discreteLCSMixedHessian σ Ld q₀ q₁ a b =
        ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1)) q₀ (Pi.single i 1) -
            fderiv ℝ σ q₀ (Pi.single i 1) * fderiv ℝ (fun y ↦ Ld q₀ y) q₁ (Pi.single j 1)) *
            (a i * b j) := by
    intro a b
    rw [discreteLCSMixedHessian_apply, discreteMixedHessian_apply_eq_fderiv Ld hLd q₀ q₁ a b,
      discreteMomentumPlus_apply, fderiv_fin_eq_sum _ q₀ a, fderiv_fin_eq_sum _ q₀ a,
      fderiv_fin_eq_sum (fun y ↦ Ld q₀ y) q₁ b]
    have hlin : (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ b) =
        fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1) * b j :=
      funext fun x ↦ fderiv_fin_eq_sum (fun y ↦ Ld x y) q₁ b
    have hfsum : ∀ i : Fin n,
        fderiv ℝ (fun x ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1) * b j) q₀
            (Pi.single i 1) =
          ∑ j : Fin n, fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1)) q₀
            (Pi.single i 1) * b j := by
      intro i
      have hd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasFDerivAt (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1) * b j)
            (b j • fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1)) q₀) q₀ := by
        intro j _
        have hdj : DifferentiableAt ℝ
            (fun x ↦ fderiv ℝ (fun y ↦ Ld x y) q₁ (Pi.single j 1)) q₀ := by
          simp_rw [← discreteMomentumPlus_apply]
          simpa [Function.comp_def] using
            (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiableAt.comp q₀
              (((contDiff_discreteMomentumPlus (n := ∞) (by simpa using hLd)).comp
                (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q₀)
        simpa [mul_comm] using (hdj.hasFDerivAt.mul_const (b j))
      rw [(HasFDerivAt.fun_sum hd).fderiv]
      simp [smul_eq_mul, mul_comm]
    rw [hlin]; simp_rw [hfsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hM v.1 u.2, hM u.1 v.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Lichnerowicz closedness (lines 748–753)**: $d_{\varphi_d} \omega_\varphi^{d+} = 0$. -/
theorem lichnerowiczDeriv_discreteLCSPoincareCartanTwo_eq_zero (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothForm.lichnerowiczDerivₗ (discreteLeeForm σ hσ) 2
        (discreteLCSPoincareCartanTwo σ Ld hσ hLd) = 0 := by
  rw [discreteLeeForm_def, SmoothForm.lichnerowiczDerivₗ_mextDeriv_eq_zero_iff_isClosed,
    discreteLCSPoincareCartanTwo_eq_expSMul_local, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.symm_apply_apply]
  exact isClosed_discretePoincareCartanTwo (localConformalDiscreteLagrangian σ Ld)
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- Exterior derivative identity (line 750): $d\omega_\varphi^{d+} = d\sigma \wedge
\omega_\varphi^{d+}$. -/
theorem mextDeriv_discreteLCSPoincareCartanTwo_eq_wedge (σ : E → ℝ) (Ld : E → E → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    mextDerivₗ 𝓘(ℝ, E × E) 2 (discreteLCSPoincareCartanTwo σ Ld hσ hLd) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ q)
        (show 1 + 2 = 2 + 1 by omega)
        (SmoothForm.wedge (discreteLeeForm σ hσ) (discreteLCSPoincareCartanTwo σ Ld hσ hLd)) := by
  have h0 := lichnerowiczDeriv_discreteLCSPoincareCartanTwo_eq_zero σ Ld hσ hLd
  rwa [SmoothForm.lichnerowiczDerivₗ_def, sub_eq_zero] at h0

/-- **Proposition (lines 732–734)**: whenever $L^d_\alpha = e^{-\sigma} L^d$ is regular,
$(\varphi_d, \omega_\varphi^{d+})$ is a locally conformal symplectic structure on $E \times E$. -/
theorem isLocallyConformalSymplectic_discreteLCSPoincareCartanTwo_of_isRegular {σ : E → ℝ}
    {Ld : E → E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld)) :
    SmoothTwoForm.IsLocallyConformalSymplectic (discreteLeeForm σ hσ)
      (discreteLCSPoincareCartanTwo σ Ld hσ hLd) := by
  rw [discreteLeeForm_def, SmoothTwoForm.isLocallyConformalSymplectic_mextDeriv_iff,
    discreteLCSPoincareCartanTwo_eq_expSMul_local, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.symm_apply_apply]
  exact hreg.isSymplectic_discretePoincareCartanTwo
    (contDiff_localConformalDiscreteLagrangian hσ hLd)

/-- **Proposition (lines 732–734)** via `discreteLCSMixedHessian`: invertibility of
$D_1 D_2 L^d - D\sigma \otimes D_2 L^d$ implies $(\varphi_d, \omega_\varphi^{d+})$ is LCS. -/
theorem isLocallyConformalSymplectic_discreteLCSPoincareCartanTwo_of_mixedHessian {σ : E → ℝ}
    {Ld : E → E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hLd : ContDiff ℝ ∞ (Function.uncurry Ld))
    (hreg : ∀ q₀ q₁ : E, (discreteLCSMixedHessian σ Ld q₀ q₁).IsInvertible) :
    SmoothTwoForm.IsLocallyConformalSymplectic (discreteLeeForm σ hσ)
      (discreteLCSPoincareCartanTwo σ Ld hσ hLd) :=
  isLocallyConformalSymplectic_discreteLCSPoincareCartanTwo_of_isRegular hσ hLd
    ((isRegularDiscreteLagrangian_localConformal_iff hσ hLd).mpr hreg)

/-- On finite-dimensional $E$, $(\varphi_d, \omega_\varphi^{d+})$ is LCS if and only if
$L^d_\alpha$ is regular (equivalently `discreteLCSMixedHessian` is invertible everywhere). -/
theorem isLocallyConformalSymplectic_discreteLCSPoincareCartanTwo_iff [FiniteDimensional ℝ E]
    (σ : E → ℝ) (Ld : E → E → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    SmoothTwoForm.IsLocallyConformalSymplectic (discreteLeeForm σ hσ)
        (discreteLCSPoincareCartanTwo σ Ld hσ hLd) ↔
      IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) := by
  rw [discreteLeeForm_def, SmoothTwoForm.isLocallyConformalSymplectic_mextDeriv_iff,
    discreteLCSPoincareCartanTwo_eq_expSMul_local, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.symm_apply_apply, discreteLCSLocalPoincareCartanTwo_def,
    isRegularDiscreteLagrangian_iff_isSymplectic_discretePoincareCartanTwo
      (hLd := contDiff_localConformalDiscreteLagrangian hσ hLd)]

/-- At constant $\sigma \equiv c$, $\omega_\varphi^{d+}$ reduces to $\omega^{d+}$. -/
theorem discreteLCSPoincareCartanTwo_const (c : ℝ) (Ld : E → E → ℝ)
    (hLd : ContDiff ℝ ∞ (Function.uncurry Ld)) :
    discreteLCSPoincareCartanTwo (fun _ : E ↦ c) Ld contDiff_const hLd =
      discretePoincareCartanTwo Ld hLd := by
  rw [discreteLCSPoincareCartanTwo_eq_add_wedge, discreteLeeForm_const, map_zero,
    LinearMap.zero_apply, add_zero]

end DiscreteLCSPoincareCartan

/-! ### 5. Joint Non-Vacuity Witness on `ℝ` -/

section DiscreteLCSWitness

/-- Exponentially weighted free-particle discrete Lagrangian
$L^d(q_0, q_1) = \frac{1}{2} e^{q_0} (q_1 - q_0)^2$ on $\mathbb{R}$. -/
def expFreeParticleDiscreteLagrangian (q₀ q₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp q₀ * (q₁ - q₀) ^ 2

/-- Defining formula for `expFreeParticleDiscreteLagrangian`. -/
theorem expFreeParticleDiscreteLagrangian_def :
    expFreeParticleDiscreteLagrangian =
      fun q₀ q₁ : ℝ ↦ (1 / 2 : ℝ) * Real.exp q₀ * (q₁ - q₀) ^ 2 := by rfl

/-- Pointwise evaluation of `expFreeParticleDiscreteLagrangian`. -/
@[simp, grind =] theorem expFreeParticleDiscreteLagrangian_apply (q₀ q₁ : ℝ) :
    expFreeParticleDiscreteLagrangian q₀ q₁ =
      (1 / 2 : ℝ) * Real.exp q₀ * (q₁ - q₀) ^ 2 := by rfl

/-- Smoothness of `expFreeParticleDiscreteLagrangian` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_expFreeParticleDiscreteLagrangian :
    ContDiff ℝ ∞ (Function.uncurry expFreeParticleDiscreteLagrangian) := by
  rw [show Function.uncurry expFreeParticleDiscreteLagrangian =
      fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.exp x.1 * (x.2 - x.1) ^ 2 from
    funext fun ⟨q₀, q₁⟩ ↦ expFreeParticleDiscreteLagrangian_apply q₀ q₁]
  exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).mul
    ((contDiff_snd.sub contDiff_fst).pow 2)

/-- For $\sigma(q) = q$, the local conformal discrete Lagrangian of
`expFreeParticleDiscreteLagrangian` is `freeParticleDiscreteLagrangian`. -/
theorem localConformalDiscreteLagrangian_id_expFreeParticle :
    localConformalDiscreteLagrangian id expFreeParticleDiscreteLagrangian =
      freeParticleDiscreteLagrangian := by
  funext q₀ q₁
  rw [localConformalDiscreteLagrangian_apply, expFreeParticleDiscreteLagrangian_apply,
    freeParticleDiscreteLagrangian_apply, id_eq]
  have hexp : Real.exp (-q₀) * ((1 / 2 : ℝ) * Real.exp q₀ * (q₁ - q₀) ^ 2) =
      (Real.exp (-q₀) * Real.exp q₀) * ((1 / 2 : ℝ) * (q₁ - q₀) ^ 2) := by ring
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Every arithmetic progression $q_\kappa = q_0 + \kappa v$ satisfies `IsDiscreteLCEL` for
$\sigma(q) = q$ and `expFreeParticleDiscreteLagrangian`. -/
theorem isDiscreteLCEL_id_expFreeParticle_affine {N : ℕ} (q₀ v : ℝ) :
    IsDiscreteLCEL id expFreeParticleDiscreteLagrangian
      (fun i : Fin (N + 1) ↦ q₀ + (i.1 : ℝ) * v) := by
  let q : Fin (N + 1) → ℝ := fun i ↦ q₀ + (i.1 : ℝ) * v
  have hσ : ∀ i : Fin (N + 1), DifferentiableAt ℝ id (q i) := fun _ ↦ differentiableAt_id
  have hLd : ∀ j : Fin N,
      DifferentiableAt ℝ (Function.uncurry expFreeParticleDiscreteLagrangian)
        (q j.castSucc, q j.succ) := fun j ↦
    contDiff_expFreeParticleDiscreteLagrangian.differentiable (by simp) _
  rw [isDiscreteLCEL_iff_isDiscreteEulerLagrange hσ hLd,
    localConformalDiscreteLagrangian_id_expFreeParticle,
    isDiscreteEulerLagrange_iff]
  intro j hj; apply ContinuousLinearMap.ext; intro w
  rw [add_apply, ← discreteMomentumPlus_apply, discreteMomentumPlus_freeParticle]
  have h1 : fderiv ℝ (fun x ↦ freeParticleDiscreteLagrangian x (q ⟨j.1 + 2, by omega⟩))
      (q j.succ) w = -discreteMomentumMinus freeParticleDiscreteLagrangian (q j.succ)
        (q ⟨j.1 + 2, by omega⟩) w := by
    rw [discreteMomentumMinus_apply]; simp
  rw [h1, discreteMomentumMinus_freeParticle]
  simp only [q, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, zero_apply]
  ring

private lemma differentiableAt_expFreeParticle_fst (q₀ q₁ : ℝ) :
    DifferentiableAt ℝ (fun x ↦ expFreeParticleDiscreteLagrangian x q₁) q₀ :=
  differentiableAt_fst_of_uncurry
    (contDiff_expFreeParticleDiscreteLagrangian.differentiable (by simp) (q₀, q₁))

private lemma differentiableAt_expFreeParticle_snd (q₀ q₁ : ℝ) :
    DifferentiableAt ℝ (fun y ↦ expFreeParticleDiscreteLagrangian q₀ y) q₁ :=
  differentiableAt_snd_of_uncurry
    (contDiff_expFreeParticleDiscreteLagrangian.differentiable (by simp) (q₀, q₁))

/-- **Joint non-vacuity witness**: for $\sigma(q) = q$ and $L^d(q_0, q_1) = \frac{1}{2} e^{q_0}
(q_1 - q_0)^2$ on $\mathbb{R}$, $L^d_\alpha$ is regular, $\omega_\varphi^{d+}$ is a genuine
LCS two-form with nonvanishing Lee form $\varphi_d = dq_0 \ne 0$, the 3-point trajectory
$q = (0, 1, 2)$ satisfies `IsDiscreteLCEL`, and the explicit $r$- and $p$-momenta satisfy both
momentum matchings and $r_\kappa = e^{-q_\kappa} p_\kappa$. -/
theorem discreteLCS_expFreeParticle_witness :
    let σ : ℝ → ℝ := id
    let Ld := expFreeParticleDiscreteLagrangian
    let q : Fin 3 → ℝ := ![0, 1, 2]
    let r : Fin 3 → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let p : Fin 3 → StrongDual ℝ ℝ := fun i ↦ Real.exp (q i) • ContinuousLinearMap.id ℝ ℝ
    IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) ∧
    SmoothTwoForm.IsLocallyConformalSymplectic (discreteLeeForm σ contDiff_id)
      (discreteLCSPoincareCartanTwo σ Ld contDiff_id contDiff_expFreeParticleDiscreteLagrangian) ∧
    discreteLeeForm σ contDiff_id ≠ 0 ∧
    IsDiscreteLCEL σ Ld q ∧
    (∀ j : Fin 2,
      r j.castSucc = discreteLCSLocalMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      r j.succ = discreteLCSLocalMomentumPlus σ Ld (q j.castSucc) (q j.succ)) ∧
    (∀ j : Fin 2,
      p j.castSucc = discreteLCSMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      p j.succ = Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
        discreteLCSMomentumPlus Ld (q j.castSucc) (q j.succ)) ∧
    (∀ i : Fin 3, r i = Real.exp (-σ (q i)) • p i) := by
  intro σ Ld q r p
  have hreg : IsRegularDiscreteLagrangian (localConformalDiscreteLagrangian σ Ld) := by
    rw [localConformalDiscreteLagrangian_id_expFreeParticle]
    exact isRegularDiscreteLagrangian_freeParticle
  have hLCS : SmoothTwoForm.IsLocallyConformalSymplectic (discreteLeeForm σ contDiff_id)
      (discreteLCSPoincareCartanTwo σ Ld contDiff_id contDiff_expFreeParticleDiscreteLagrangian) :=
    isLocallyConformalSymplectic_discreteLCSPoincareCartanTwo_of_isRegular
      contDiff_id contDiff_expFreeParticleDiscreteLagrangian hreg
  have hlee : discreteLeeForm σ contDiff_id ≠ 0 := by
    intro h0
    have heval := congrArg (fun α : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 ↦
      α.1 (0, 0) ![((1 : ℝ), (0 : ℝ))]) h0
    rw [discreteLeeForm_apply] at heval
    change fderiv ℝ id (0 : ℝ) (1 : ℝ) = 0 at heval
    simp at heval
  have hqeq : q = fun i : Fin 3 ↦ (0 : ℝ) + (i.1 : ℝ) * (1 : ℝ) := by
    ext i; fin_cases i <;> simp [q]
  have hdLCEL : IsDiscreteLCEL σ Ld q := by
    rw [hqeq]; exact isDiscreteLCEL_id_expFreeParticle_affine 0 1
  have hr : ∀ j : Fin 2,
      r j.castSucc = discreteLCSLocalMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      r j.succ = discreteLCSLocalMomentumPlus σ Ld (q j.castSucc) (q j.succ) := by
    intro j
    have hstep : q j.succ - q j.castSucc = 1 := by fin_cases j <;> norm_num [q]
    refine ⟨?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro v
      rw [discreteLCSLocalMomentumMinus_apply, discreteMomentumMinus_apply]
      change v = -fderiv ℝ (fun x ↦ localConformalDiscreteLagrangian σ Ld x (q j.succ))
        (q j.castSucc) v
      rw [localConformalDiscreteLagrangian_id_expFreeParticle, ← discreteMomentumMinus_apply,
        discreteMomentumMinus_freeParticle, hstep, one_mul]
    · apply ContinuousLinearMap.ext; intro v
      rw [discreteLCSLocalMomentumPlus_apply, discreteMomentumPlus_apply]
      change v = fderiv ℝ (fun y ↦ localConformalDiscreteLagrangian σ Ld (q j.castSucc) y)
        (q j.succ) v
      rw [localConformalDiscreteLagrangian_id_expFreeParticle, ← discreteMomentumPlus_apply,
        discreteMomentumPlus_freeParticle, hstep, one_mul]
  have hp : ∀ j : Fin 2,
      p j.castSucc = discreteLCSMomentumMinus σ Ld (q j.castSucc) (q j.succ) ∧
      p j.succ = Real.exp (σ (q j.succ) - σ (q j.castSucc)) •
        discreteLCSMomentumPlus Ld (q j.castSucc) (q j.succ) := by
    intro j
    obtain ⟨hr₁, hr₂⟩ := hr j
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (Real.exp (σ (q j.castSucc)) • ·) hr₁
      rw [discreteLCSLocalMomentumMinus_eq (differentiableAt_id)
        (differentiableAt_expFreeParticle_fst _ _), smul_smul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_smul] at h1
      simpa [p, r, σ] using h1
    · have h2 := congrArg (Real.exp (σ (q j.succ)) • ·) hr₂
      rw [discreteLCSLocalMomentumPlus_eq (differentiableAt_expFreeParticle_snd _ _), smul_smul,
        ← Real.exp_add] at h2
      simpa [p, r, σ, sub_eq_add_neg] using h2
  have hrp : ∀ i : Fin 3, r i = Real.exp (-σ (q i)) • p i := by
    intro i; simp [r, p, σ, smul_smul, ← Real.exp_add]
  exact ⟨hreg, hLCS, hlee, hdLCEL, hr, hp, hrp⟩

end DiscreteLCSWitness

end Papers.arxiv_2403_00312

end
