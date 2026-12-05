module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Elliptic geometry definitions, regularity, and cap geometry

This module formalizes the parabolic `C^{2,1}` regularity predicate, Dirichlet reaction-diffusion
solutions, the uniform `ω`-limit set, nonlinearity conditions `(F1)`–`(F3)`, and the elliptic
metric, totally geodesic planes, elliptic caps, reflections, and conformal comparison functions
of Liu and Yang (`arXiv:2409.05366v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.IsParabolicC21On` and
  `Papers.arxiv_2409_05366.IsReactionDiffusionSolution`: `C^{2,1}` parabolic regularity and
  Dirichlet reaction-diffusion solutions on `B_1(0) × (0, ∞)`.
* `Papers.arxiv_2409_05366.omegaLimitSet`: the uniform `ω`-limit set on `closedBall 0 1`.
* `Papers.arxiv_2409_05366.SatisfiesF1`, `Papers.arxiv_2409_05366.SatisfiesF2`, and
  `Papers.arxiv_2409_05366.SatisfiesF3`: Lipschitz, parabolic Hölder, and elliptic
  monotonicity conditions on the reaction nonlinearity.
* `Papers.arxiv_2409_05366.ellipticCenter`, `Papers.arxiv_2409_05366.ellipticRadius`,
  `Papers.arxiv_2409_05366.geodesicPlane`, `Papers.arxiv_2409_05366.ellipticCap`, and
  `Papers.arxiv_2409_05366.ellipticReflect`: totally geodesic planes, elliptic caps, and
  spherical inversions in `(B_1(0), g)`.
* `Papers.arxiv_2409_05366.ellipticLaplaceBeltrami`,
  `Papers.arxiv_2409_05366.conformalWeight`, `Papers.arxiv_2409_05366.weightedSol`,
  `Papers.arxiv_2409_05366.comparedSol`, and `Papers.arxiv_2409_05366.psiLambda`: the
  elliptic Laplace-Beltrami operator and conformal comparison functions.

## Source correspondence

* `IsReactionDiffusionSolution`: `\label{main_problem}` in `arXiv:2409.05366v1`.
* `omegaLimitSet`: `\label{omegau_definition}` in `arXiv:2409.05366v1`.
* `ellipticMetricScale`: `\label{def:2.1}` in `arXiv:2409.05366v1`.
* `geodesicPlane`: `\label{Tlambda_definition}` in `arXiv:2409.05366v1`.
* `ellipticCenter`: `\label{elambda_definition}` in `arXiv:2409.05366v1`.
* `ellipticCap`: `\label{sigma_definition}` in `arXiv:2409.05366v1`.
* `ellipticReflect`: `\label{xlambda_definition}` in `arXiv:2409.05366v1`.
* `norm_ellipticReflect_lt_norm` and `one_add_norm_sq_div_one_add_norm_ellipticReflect_sq`:
  `\label{xlambda_distance}` and `\label{proof_of_xlambda_distance}` in `arXiv:2409.05366v1`.
* `ellipticLaplaceBeltrami`: `\label{operatordefinition}` in `arXiv:2409.05366v1`.
* `weightedSol`, `reflectedDiff`, `comparedSol`, `comparedSol_eq`, `psiLambda`:
  `\label{v_definition}`, and `\label{psilambda_definition}` in `arXiv:2409.05366v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Parabolic regularity, solutions, `ω`-limit set, and `(F1)`–`(F3)` -/

/-- A function `u : ℝ^N → ℝ → ℝ` belongs to `C^{2,1}(Ω × I)` when it is jointly continuous on
`Ω ×ˢ I`, twice continuously differentiable in space and once differentiable in time at every
point of `Ω ×ˢ I`, and its first two spatial Fréchet derivatives as well as its time derivative
are jointly continuous on `Ω ×ˢ I`. -/
def IsParabolicC21On {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
    (∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (u x) t) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fun y ↦ u y p.2) p.1) (Ω ×ˢ I) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) p.1) (Ω ×ˢ I) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u p.1) p.2) (Ω ×ˢ I)

theorem isParabolicC21On_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsParabolicC21On Ω I u ↔
      ContinuousOn (Function.uncurry u) (Ω ×ˢ I) ∧
        (∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (fun y ↦ u y t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (u x) t) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          fderiv ℝ (fun y ↦ u y p.2) p.1) (Ω ×ˢ I) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) p.1) (Ω ×ˢ I) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u p.1) p.2) (Ω ×ˢ I) :=
  Iff.rfl

namespace IsParabolicC21On

variable {N : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
  {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}

theorem mono (hu : IsParabolicC21On Ω I u) (hΩ : Ω' ⊆ Ω) (hI : J ⊆ I) :
    IsParabolicC21On Ω' J u := by
  have hprod : Ω' ×ˢ J ⊆ Ω ×ˢ I := Set.prod_mono hΩ hI
  exact ⟨hu.1.mono hprod, fun x hx t ht ↦ hu.2.1 x (hΩ hx) t (hI ht),
    fun x hx t ht ↦ hu.2.2.1 x (hΩ hx) t (hI ht), hu.2.2.2.1.mono hprod,
    hu.2.2.2.2.1.mono hprod, hu.2.2.2.2.2.mono hprod⟩

theorem continuousOn (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (Function.uncurry u) (Ω ×ˢ I) := hu.1

theorem contDiffAt (hu : IsParabolicC21On Ω I u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t ∈ I) : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
  hu.2.1 x hx t ht

theorem differentiableAt_time (hu : IsParabolicC21On Ω I u) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ (u x) t :=
  hu.2.2.1 x hx t ht

theorem continuousOn_fderiv_space (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fun y ↦ u y p.2) p.1) (Ω ×ˢ I) := hu.2.2.2.1

theorem continuousOn_fderiv_fderiv_space (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) p.1) (Ω ×ˢ I) := hu.2.2.2.2.1

theorem continuousOn_deriv_time (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u p.1) p.2) (Ω ×ˢ I) :=
  hu.2.2.2.2.2

theorem continuousOn_gradient (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ∇ (fun y ↦ u y p.2) p.1) (Ω ×ˢ I) := by
  have hL : Continuous (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous
  exact hL.comp_continuousOn hu.2.2.2.1

theorem continuousOn_laplacian (hu : IsParabolicC21On Ω I u) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ u y p.2) p.1) (Ω ×ˢ I) := by
  have htr :=
    (TauCeti.traceL (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)).continuous.comp_continuousOn
      hu.2.2.2.2.1
  refine htr.congr fun p _ ↦ ?_
  exact (TauCeti.laplacian_eq_traceL (fun y ↦ u y p.2) p.1)

theorem timeShift (hu : IsParabolicC21On Ω I u) {s : ℝ} (hJ : ∀ t ∈ J, t + s ∈ I) :
    IsParabolicC21On Ω J (fun x t ↦ u x (t + s)) := by
  have hmap : MapsTo (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ (p.1, p.2 + s))
      (Ω ×ˢ J) (Ω ×ˢ I) := fun p hp ↦ ⟨hp.1, hJ p.2 hp.2⟩
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ (p.1, p.2 + s)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨hu.1.comp hcont.continuousOn hmap, fun x hx t ht ↦ hu.2.1 x hx (t + s) (hJ t ht),
    fun x hx t ht ↦ (hu.2.2.1 x hx (t + s) (hJ t ht)).comp t
      (differentiableAt_id.add (differentiableAt_const s)),
    hu.2.2.2.1.comp hcont.continuousOn hmap, hu.2.2.2.2.1.comp hcont.continuousOn hmap, ?_⟩
  refine (hu.2.2.2.2.2.comp hcont.continuousOn hmap).congr fun p hp ↦ ?_
  change deriv (fun r ↦ u p.1 (r + s)) p.2 = deriv (u p.1) (p.2 + s)
  exact deriv_comp_add_const (u p.1) s p.2

theorem add (hu : IsParabolicC21On Ω I u) (hv : IsParabolicC21On Ω I v) :
    IsParabolicC21On Ω I (fun x t ↦ u x t + v x t) := by
  refine ⟨hu.1.add hv.1, fun x hx t ht ↦ (hu.2.1 x hx t ht).add (hv.2.1 x hx t ht),
    fun x hx t ht ↦ (hu.2.2.1 x hx t ht).add (hv.2.2.1 x hx t ht), ?_, ?_, ?_⟩
  · refine (hu.2.2.2.1.add hv.2.2.2.1).congr fun p hp ↦ ?_
    exact fderiv_add ((hu.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
      ((hv.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
  · refine (hu.2.2.2.2.1.add hv.2.2.2.2.1).congr fun p hp ↦ ?_
    have h1 : fderiv ℝ (fun y ↦ u y p.2 + v y p.2) =ᶠ[𝓝 p.1]
        (fderiv ℝ (fun z ↦ u z p.2) + fderiv ℝ (fun z ↦ v z p.2)) := by
      filter_upwards [(hu.2.1 p.1 hp.1 p.2 hp.2).eventually (by simp),
        (hv.2.1 p.1 hp.1 p.2 hp.2).eventually (by simp)] with y hyu hyv
      exact fderiv_add (hyu.differentiableAt (by norm_num)) (hyv.differentiableAt (by norm_num))
    rw [h1.fderiv_eq, fderiv_add
      (((hu.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num))
      (((hv.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num))]
    rfl
  · refine (hu.2.2.2.2.2.add hv.2.2.2.2.2).congr fun p hp ↦ ?_
    exact deriv_add (hu.2.2.1 p.1 hp.1 p.2 hp.2) (hv.2.2.1 p.1 hp.1 p.2 hp.2)

theorem const_mul (c : ℝ) (hu : IsParabolicC21On Ω I u) :
    IsParabolicC21On Ω I (fun x t ↦ c * u x t) := by
  refine ⟨continuousOn_const.mul hu.1, fun x hx t ht ↦ contDiffAt_const.mul (hu.2.1 x hx t ht),
    fun x hx t ht ↦ (hu.2.2.1 x hx t ht).const_mul c, ?_, ?_, ?_⟩
  · refine ((continuousOn_const (c := c)).smul hu.2.2.2.1).congr fun p hp ↦ ?_
    exact fderiv_const_mul ((hu.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num)) c
  · refine ((continuousOn_const (c := c)).smul hu.2.2.2.2.1).congr fun p hp ↦ ?_
    have h1 : fderiv ℝ (fun y ↦ c * u y p.2) =ᶠ[𝓝 p.1]
        (c • fderiv ℝ (fun z ↦ u z p.2)) := by
      filter_upwards [(hu.2.1 p.1 hp.1 p.2 hp.2).eventually (by simp)] with y hyu
      exact fderiv_const_mul (hyu.differentiableAt (by norm_num)) c
    rw [h1.fderiv_eq, fderiv_const_smul
      (((hu.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) c]
    rfl
  · refine ((continuousOn_const (c := c)).mul hu.2.2.2.2.2).congr fun p hp ↦ ?_
    exact deriv_const_mul c (hu.2.2.1 p.1 hp.1 p.2 hp.2)

theorem sub (hu : IsParabolicC21On Ω I u) (hv : IsParabolicC21On Ω I v) :
    IsParabolicC21On Ω I (fun x t ↦ u x t - v x t) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hu.add (hv.const_mul (-1))

theorem mul_spatial {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ∀ x ∈ Ω, ContDiffAt ℝ 2 ψ x)
    (hu : IsParabolicC21On Ω I u) : IsParabolicC21On Ω I (fun x t ↦ ψ x * u x t) := by
  have hψ_c : ContinuousOn ψ Ω := fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  have hψ_c1 : ContinuousOn (fderiv ℝ ψ) Ω :=
    fun x hx ↦ ((hψ x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hψ_c2 : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) Ω := fun x hx ↦
    (((hψ x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hψ_d1 : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x :=
    fun x hx ↦ (hψ x hx).differentiableAt (by norm_num)
  have hψ_d2 : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    fun x hx ↦ ((hψ x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmap_fst : MapsTo (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (Ω ×ˢ I) Ω := fun _ hp ↦ hp.1
  have hψ_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ψ p.1) (Ω ×ˢ I) :=
    hψ_c.comp continuousOn_fst hmap_fst
  have hψ1_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ ψ p.1) (Ω ×ˢ I) :=
    hψ_c1.comp continuousOn_fst hmap_fst
  have hψ2_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fderiv ℝ ψ) p.1) (Ω ×ˢ I) :=
    hψ_c2.comp continuousOn_fst hmap_fst
  refine ⟨hψ_p.mul hu.1, fun x hx t ht ↦ (hψ x hx).mul (hu.2.1 x hx t ht),
    fun x hx t ht ↦ (hu.2.2.1 x hx t ht).const_mul (ψ x), ?_, ?_, ?_⟩
  · refine ((hψ_p.smul hu.2.2.2.1).add (hu.1.smul hψ1_p)).congr fun p hp ↦ ?_
    exact fderiv_mul (hψ_d1 p.1 hp.1) ((hu.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
  · have hA : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        ψ p.1 • fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) p.1) (Ω ×ˢ I) :=
      hψ_p.smul hu.2.2.2.2.1
    have hB : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (fderiv ℝ ψ p.1).smulRight (fderiv ℝ (fun y ↦ u y p.2) p.1)) (Ω ×ˢ I) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin N))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin N)))).continuous₂.comp_continuousOn
        (hψ1_p.prodMk hu.2.2.2.1)
    have hC : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        u p.1 p.2 • fderiv ℝ (fderiv ℝ ψ) p.1) (Ω ×ˢ I) :=
      hu.1.smul hψ2_p
    have hD : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (fderiv ℝ (fun y ↦ u y p.2) p.1).smulRight (fderiv ℝ ψ p.1)) (Ω ×ˢ I) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin N))
        (StrongDual ℝ (EuclideanSpace ℝ (Fin N)))).continuous₂.comp_continuousOn
        (hu.2.2.2.1.prodMk hψ1_p)
    refine (((hA.add hB).add hC).add hD).congr fun p hp ↦ ?_
    have hev : fderiv ℝ (fun y ↦ ψ y * u y p.2) =ᶠ[𝓝 p.1]
        (ψ • fderiv ℝ (fun z ↦ u z p.2)) + ((fun z ↦ u z p.2) • fderiv ℝ ψ) := by
      filter_upwards [(hψ p.1 hp.1).eventually (by simp),
        (hu.2.1 p.1 hp.1 p.2 hp.2).eventually (by simp)] with y hyψ hyu
      exact fderiv_mul (hyψ.differentiableAt (by norm_num)) (hyu.differentiableAt (by norm_num))
    have hu_d1 : DifferentiableAt ℝ (fun y ↦ u y p.2) p.1 :=
      (hu.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num)
    have hu_d2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y p.2)) p.1 :=
      ((hu.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    rw [hev.fderiv_eq, fderiv_add ((hψ_d1 p.1 hp.1).smul hu_d2) (hu_d1.smul (hψ_d2 p.1 hp.1)),
      fderiv_smul (hψ_d1 p.1 hp.1) hu_d2, fderiv_smul hu_d1 (hψ_d2 p.1 hp.1)]
    ext v w
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  · refine (hψ_p.mul hu.2.2.2.2.2).congr fun p hp ↦ ?_
    exact deriv_const_mul (ψ p.1) (hu.2.2.1 p.1 hp.1 p.2 hp.2)

theorem comp_spatial {M : ℕ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {Φ : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ∀ x ∈ U, ContDiffAt ℝ 2 Φ x) (hmap : MapsTo Φ U Ω)
    (hu : IsParabolicC21On Ω I u) : IsParabolicC21On U I (fun x t ↦ u (Φ x) t) := by
  have hΦ_c : ContinuousOn Φ U := fun x hx ↦ (hΦ x hx).continuousAt.continuousWithinAt
  have hΦ_c1 : ContinuousOn (fderiv ℝ Φ) U :=
    fun x hx ↦ ((hΦ x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hΦ_c2 : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) U := fun x hx ↦
    (((hΦ x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hΦ_d1 : ∀ x ∈ U, DifferentiableAt ℝ Φ x :=
    fun x hx ↦ (hΦ x hx).differentiableAt (by norm_num)
  have hΦ_d2 : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    fun x hx ↦ ((hΦ x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmap_fst : MapsTo (Prod.fst : EuclideanSpace ℝ (Fin M) × ℝ → EuclideanSpace ℝ (Fin M))
      (U ×ˢ I) U := fun _ hp ↦ hp.1
  have hmp : MapsTo (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦ (Φ p.1, p.2)) (U ×ˢ I) (Ω ×ˢ I) :=
    fun p hp ↦ ⟨hmap hp.1, hp.2⟩
  have hΦ_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦ Φ p.1) (U ×ˢ I) :=
    hΦ_c.comp continuousOn_fst hmap_fst
  have hΦ1_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦ fderiv ℝ Φ p.1) (U ×ˢ I) :=
    hΦ_c1.comp continuousOn_fst hmap_fst
  have hΦ2_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
      fderiv ℝ (fderiv ℝ Φ) p.1) (U ×ˢ I) :=
    hΦ_c2.comp continuousOn_fst hmap_fst
  have hcont_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦ (Φ p.1, p.2)) (U ×ˢ I) :=
    hΦ_p.prodMk continuousOn_snd
  set compL₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin M))
    (EuclideanSpace ℝ (Fin N)) ℝ
  refine ⟨hu.1.comp hcont_p hmp, fun x hx t ht ↦ (hu.2.1 (Φ x) (hmap hx) t ht).comp x (hΦ x hx),
    fun x hx t ht ↦ hu.2.2.1 (Φ x) (hmap hx) t ht, ?_, ?_,
    hu.2.2.2.2.2.comp hcont_p hmp⟩
  · have hcompL : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
        (fderiv ℝ (fun y ↦ u y p.2) (Φ p.1)).comp (fderiv ℝ Φ p.1)) (U ×ˢ I) :=
      compL₁.continuous₂.comp_continuousOn ((hu.2.2.2.1.comp hcont_p hmp).prodMk hΦ1_p)
    refine hcompL.congr fun p hp ↦ ?_
    have hu_d : DifferentiableAt ℝ (fun y ↦ u y p.2) (Φ p.1) :=
      (hu.2.1 (Φ p.1) (hmap hp.1) p.2 hp.2).differentiableAt (by norm_num)
    exact fderiv_comp p.1 hu_d (hΦ_d1 p.1 hp.1)
  · have hdu_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
        fderiv ℝ (fun y ↦ u y p.2) (Φ p.1)) (U ×ˢ I) :=
      hu.2.2.2.1.comp hcont_p hmp
    have hd2u_p : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) (Φ p.1)) (U ×ˢ I) :=
      hu.2.2.2.2.1.comp hcont_p hmp
    have hsum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
        compL₁.precompR (EuclideanSpace ℝ (Fin M))
          (fderiv ℝ (fun y ↦ u y p.2) (Φ p.1)) (fderiv ℝ (fderiv ℝ Φ) p.1) +
        compL₁.precompL (EuclideanSpace ℝ (Fin M))
          ((fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) (Φ p.1)).comp (fderiv ℝ Φ p.1))
          (fderiv ℝ Φ p.1)) (U ×ˢ I) := by
      refine continuousOn_clm_apply.2 fun v ↦ continuousOn_clm_apply.2 fun w ↦ ?_
      have hc_v : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin M) × ℝ ↦ v) (U ×ˢ I) :=
        continuousOn_const
      have hc_w : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin M) × ℝ ↦ w) (U ×ˢ I) :=
        continuousOn_const
      have ht1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
          fderiv ℝ (fun y ↦ u y p.2) (Φ p.1) ((fderiv ℝ (fderiv ℝ Φ) p.1 v) w)) (U ×ˢ I) :=
        hdu_p.clm_apply ((hΦ2_p.clm_apply hc_v).clm_apply hc_w)
      have ht2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin M) × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) (Φ p.1)
            (fderiv ℝ Φ p.1 v) (fderiv ℝ Φ p.1 w)) (U ×ˢ I) :=
        (hd2u_p.clm_apply (hΦ1_p.clm_apply hc_v)).clm_apply (hΦ1_p.clm_apply hc_w)
      exact ht1.add ht2
    refine hsum.congr fun p hp ↦ ?_
    have hev : fderiv ℝ (fun x ↦ u (Φ x) p.2) =ᶠ[𝓝 p.1]
        fun x ↦ compL₁ (fderiv ℝ (fun y ↦ u y p.2) (Φ x)) (fderiv ℝ Φ x) := by
      filter_upwards [(hΦ p.1 hp.1).eventually (by simp),
        (hΦ p.1 hp.1).continuousAt.eventually
          ((hu.2.1 (Φ p.1) (hmap hp.1) p.2 hp.2).eventually (by simp))] with x hxΦ hxu
      exact fderiv_comp x (hxu.differentiableAt (by norm_num)) (hxΦ.differentiableAt (by norm_num))
    have hcomp_du : HasFDerivAt (fun x ↦ fderiv ℝ (fun y ↦ u y p.2) (Φ x))
        ((fderiv ℝ (fderiv ℝ (fun y ↦ u y p.2)) (Φ p.1)).comp (fderiv ℝ Φ p.1)) p.1 :=
      (((hu.2.1 (Φ p.1) (hmap hp.1) p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt.comp p.1 (hΦ_d1 p.1 hp.1).hasFDerivAt
    have hcomp_prod := compL₁.hasFDerivAt_of_bilinear hcomp_du (hΦ_d2 p.1 hp.1).hasFDerivAt
    rw [hev.fderiv_eq, hcomp_prod.fderiv]

theorem comp_linearIsometryEquiv (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hu : IsParabolicC21On Ω I u) :
    IsParabolicC21On (O ⁻¹' Ω) I (fun x t ↦ u (O x) t) :=
  hu.comp_spatial (fun _ _ ↦ O.toContinuousLinearEquiv.contDiff.contDiffAt)
    (fun _ hx ↦ hx)

theorem comp_linearIsometryEquiv_ball (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hu : IsParabolicC21On (Metric.ball 0 1) I u) :
    IsParabolicC21On (Metric.ball 0 1) I (fun x t ↦ u (O x) t) := by
  have hpre : O ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 = Metric.ball 0 1 := by
    ext x; simp
  simpa only [hpre] using hu.comp_linearIsometryEquiv O

end IsParabolicC21On

/-- A classical solution of the reaction-diffusion Dirichlet problem on `B_1(0) × (0, ∞)`. -/
def IsReactionDiffusionSolution {N : ℕ} (f : ℝ → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  IsParabolicC21On (Metric.ball 0 1) (Set.Ioi 0) u ∧
    ContinuousOn (Function.uncurry u) (Metric.closedBall 0 1 ×ˢ Set.Ici 0) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      deriv (u x) t - Δ (fun y ↦ u y t) x = f ‖x‖ (u x t) t) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, u x t = 0)

theorem isReactionDiffusionSolution_def {N : ℕ} (f : ℝ → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    IsReactionDiffusionSolution f u ↔
      IsParabolicC21On (Metric.ball 0 1) (Set.Ioi 0) u ∧
        ContinuousOn (Function.uncurry u) (Metric.closedBall 0 1 ×ˢ Set.Ici 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
          deriv (u x) t - Δ (fun y ↦ u y t) x = f ‖x‖ (u x t) t) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, u x t = 0) :=
  Iff.rfl

namespace IsReactionDiffusionSolution

variable {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}

theorem parabolicC21On (hu : IsReactionDiffusionSolution f u) :
    IsParabolicC21On (Metric.ball 0 1) (Set.Ioi 0) u := hu.1

theorem continuousOn_closedBall (hu : IsReactionDiffusionSolution f u) :
    ContinuousOn (Function.uncurry u) (Metric.closedBall 0 1 ×ˢ Set.Ici 0) := hu.2.1

theorem pde_eq (hu : IsReactionDiffusionSolution f u) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) {t : ℝ} (ht : 0 < t) :
    deriv (u x) t - Δ (fun y ↦ u y t) x = f ‖x‖ (u x t) t :=
  hu.2.2.1 x hx t ht

theorem zero_on_sphere (hu : IsReactionDiffusionSolution f u) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) {t : ℝ} (ht : 0 < t) : u x t = 0 :=
  hu.2.2.2 x hx t ht

theorem zero_on_sphere_Ici (hu : IsReactionDiffusionSolution f u) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) {t : ℝ} (ht : 0 ≤ t) : u x t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hx).le
    have htend : Tendsto (fun s : ℝ ↦ (x, s)) (𝓝[>] 0)
        (𝓝[Metric.closedBall 0 1 ×ˢ Set.Ici 0] (x, 0)) := by
      rw [nhdsWithin_prod_eq]
      refine tendsto_const_nhdsWithin hmem |>.prodMk ?_
      exact tendsto_nhdsWithin_mono_left Ioi_subset_Ici_self tendsto_id
    have hcont : ContinuousWithinAt (Function.uncurry u)
        (Metric.closedBall 0 1 ×ˢ Set.Ici 0) (x, 0) :=
      hu.2.1 (x, 0) ⟨hmem, le_rfl⟩
    have hlim : Tendsto (fun s : ℝ ↦ u x s) (𝓝[>] 0) (𝓝 (u x 0)) := hcont.tendsto.comp htend
    have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    have heq : (fun s : ℝ ↦ u x s) =ᶠ[𝓝[>] 0] fun _ ↦ 0 :=
      eventually_mem_nhdsWithin.mono fun s hs ↦ hu.2.2.2 x hx s hs
    exact tendsto_nhds_unique (hlim.congr' heq) hzero
  · exact hu.2.2.2 x hx t hpos

theorem comp_linearIsometryEquiv (hu : IsReactionDiffusionSolution f u)
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    IsReactionDiffusionSolution f (fun x t ↦ u (O x) t) := by
  refine ⟨hu.1.comp_linearIsometryEquiv_ball O, ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
  · have hmap : MapsTo (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ (O p.1, p.2))
        (Metric.closedBall 0 1 ×ˢ Set.Ici 0) (Metric.closedBall 0 1 ×ˢ Set.Ici 0) := by
      intro p hp
      exact ⟨by simpa [O.norm_map] using hp.1, hp.2⟩
    exact hu.2.1.comp (O.continuous.comp continuous_fst |>.prodMk continuous_snd).continuousOn hmap
  · have hOx : O x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      simpa [O.norm_map] using hx
    have hlap : Δ (fun y ↦ u (O y) t) x = Δ (fun y ↦ u y t) (O x) :=
      congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right O (fun y ↦ u y t)) x
    rw [hlap, hu.2.2.1 (O x) hOx t ht, O.norm_map]
  · have hOx : O x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      simpa [O.norm_map] using hx
    exact hu.2.2.2 (O x) hOx t ht

end IsReactionDiffusionSolution

/-- The `ω`-limit set of `u` in `C_0(\overline{B_1(0)})`. -/
def omegaLimitSet {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin N) → ℝ) :=
  {φ | ContinuousOn φ (Metric.closedBall 0 1) ∧
    (∀ x ∈ Metric.sphere 0 1, φ x = 0) ∧
    ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      TendstoUniformlyOn (fun k x ↦ u x (t k)) φ Filter.atTop (Metric.closedBall 0 1)}

theorem mem_omegaLimitSet_iff {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    φ ∈ omegaLimitSet u ↔
      ContinuousOn φ (Metric.closedBall 0 1) ∧
        (∀ x ∈ Metric.sphere 0 1, φ x = 0) ∧
        ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
          TendstoUniformlyOn (fun k x ↦ u x (t k)) φ Filter.atTop (Metric.closedBall 0 1) :=
  Iff.rfl

theorem comp_mem_omegaLimitSet_of_linearIsometryEquiv {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    (fun x ↦ φ (O x)) ∈ omegaLimitSet (fun x t ↦ u (O x) t) := by
  rcases hφ with ⟨hcont, hsphere, t, ht_top, ht_unif⟩
  refine ⟨hcont.comp O.continuous.continuousOn (fun x hx ↦ by simpa [O.norm_map] using hx),
    fun x hx ↦ hsphere (O x) (by simpa [O.norm_map] using hx), t, ht_top, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at ht_unif ⊢
  intro ε hε
  filter_upwards [ht_unif ε hε] with k hk x hx
  exact hk (O x) (by simpa [O.norm_map] using hx)

/-- Condition `(F1)`: uniform local Lipschitz continuity of `f(r, u, t)` in `u`. -/
def SatisfiesF1 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ M > 0, ∃ L ≥ 0, ∀ r ∈ Set.Ioo 0 1, ∀ u₁ ∈ Set.Icc (-M) M, ∀ u₂ ∈ Set.Icc (-M) M,
    ∀ t ≥ 0, |f r u₁ t - f r u₂ t| ≤ L * |u₁ - u₂|

theorem satisfiesF1_def (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesF1 f ↔
      ∀ M > 0, ∃ L ≥ 0, ∀ r ∈ Set.Ioo 0 1, ∀ u₁ ∈ Set.Icc (-M) M, ∀ u₂ ∈ Set.Icc (-M) M,
        ∀ t ≥ 0, |f r u₁ t - f r u₂ t| ≤ L * |u₁ - u₂| :=
  Iff.rfl

theorem SatisfiesF1.continuousOn_u {f : ℝ → ℝ → ℝ → ℝ} (hf : SatisfiesF1 f)
    {r t : ℝ} (hr : r ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    Continuous (fun s ↦ f r s t) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨L, hL0, hLip⟩ := hf (|s₀| + 1) (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (L + 1)), by positivity, fun s hs ↦ ?_⟩
  have hs_lt : |s - s₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_left _ _)
  have hs₀_mem : s₀ ∈ Set.Icc (-(|s₀| + 1)) (|s₀| + 1) := by
    constructor <;> linarith [neg_abs_le s₀, le_abs_self s₀]
  have hs_mem : s ∈ Set.Icc (-(|s₀| + 1)) (|s₀| + 1) := by
    rw [abs_sub_lt_iff] at hs_lt
    constructor <;> linarith [neg_abs_le s₀, le_abs_self s₀, hs_lt.1, hs_lt.2]
  have h1 := hLip r hr s hs_mem s₀ hs₀_mem t ht
  have h2 : |s - s₀| < ε / (L + 1) :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_right _ _)
  rw [Real.dist_eq]
  have hden : 0 < L + 1 := by linarith
  calc |f r s t - f r s₀ t| ≤ L * |s - s₀| := h1
    _ ≤ (L + 1) * |s - s₀| := by gcongr; linarith
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left h2 hden
    _ = ε := mul_div_cancel₀ ε hden.ne'

/-- Condition `(F2)` with explicit Hölder parameters `(α, ε₀, H)`. -/
def SatisfiesF2With (α ε₀ H : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < ε₀ ∧ 0 ≤ H ∧
    ∀ τ > 0, ∀ u > 0, ∀ r₁ ∈ Set.Ioo 0 1, ∀ r₂ ∈ Set.Ioo 0 1,
      ∀ t₁ ∈ Set.Icc (max 0 (τ - ε₀)) (τ + ε₀), ∀ t₂ ∈ Set.Icc (max 0 (τ - ε₀)) (τ + ε₀),
        |f r₁ u t₁ - f r₂ u t₂| ≤ H * (|r₁ - r₂| ^ α + |t₁ - t₂| ^ (α / 2))

theorem satisfiesF2With_def (α ε₀ H : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesF2With α ε₀ H f ↔
      0 < α ∧ α < 1 ∧ 0 < ε₀ ∧ 0 ≤ H ∧
        ∀ τ > 0, ∀ u > 0, ∀ r₁ ∈ Set.Ioo 0 1, ∀ r₂ ∈ Set.Ioo 0 1,
          ∀ t₁ ∈ Set.Icc (max 0 (τ - ε₀)) (τ + ε₀), ∀ t₂ ∈ Set.Icc (max 0 (τ - ε₀)) (τ + ε₀),
            |f r₁ u t₁ - f r₂ u t₂| ≤ H * (|r₁ - r₂| ^ α + |t₁ - t₂| ^ (α / 2)) :=
  Iff.rfl

/-- Condition `(F2)`: uniform parabolic Hölder continuity of `f` in `(r, t)`. -/
def SatisfiesF2 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ α ε₀ H : ℝ, SatisfiesF2With α ε₀ H f

theorem satisfiesF2_def (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesF2 f ↔ ∃ α ε₀ H : ℝ, SatisfiesF2With α ε₀ H f :=
  Iff.rfl

/-- Condition `(F3)`: conformal elliptic monotonicity of `f` in `r ∈ (0, 1)`. -/
def SatisfiesF3 (N : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ u > 0, ∀ r₁ ∈ Set.Ioo 0 1, ∀ r₂ ∈ Set.Ioo 0 1, r₁ ≤ r₂ →
    (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
      f r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t ≤
      (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t

theorem satisfiesF3_def (N : ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesF3 N f ↔
      ∀ t ≥ 0, ∀ u > 0, ∀ r₁ ∈ Set.Ioo 0 1, ∀ r₂ ∈ Set.Ioo 0 1, r₁ ≤ r₂ →
        (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
          f r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t ≤
          (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
            f r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t :=
  Iff.rfl

/-! ### Section 2: Elliptic geometry definitions and basic APIs -/

/-- Conformal factor `4 / (1 + |x|^2)^2` of the elliptic metric `g`. -/
def ellipticMetricScale {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  4 / (1 + ‖x‖ ^ 2) ^ 2

theorem ellipticMetricScale_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ellipticMetricScale x = 4 / (1 + ‖x‖ ^ 2) ^ 2 := rfl

@[simp]
theorem ellipticMetricScale_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    0 < ellipticMetricScale x := by
  unfold ellipticMetricScale; positivity

/-- First standard basis vector in `EuclideanSpace ℝ (Fin N)` (or `0` when `N = 0`). -/
def firstBasis (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  if h : 0 < N then EuclideanSpace.single ⟨0, h⟩ 1 else 0

theorem firstBasis_of_pos {N : ℕ} (h : 0 < N) :
    firstBasis N = EuclideanSpace.single ⟨0, h⟩ 1 := by
  simp [firstBasis, h]

@[simp]
theorem norm_firstBasis {N : ℕ} (h : 0 < N) : ‖firstBasis N‖ = 1 := by
  rw [firstBasis_of_pos h]
  simp

@[simp]
theorem firstBasis_ne_zero {N : ℕ} (h : 0 < N) : firstBasis N ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h])

/-- First coordinate `x_1 = ⟪x, firstBasis N⟫` of `x ∈ EuclideanSpace ℝ (Fin N)`. -/
def coord0 {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪x, firstBasis N⟫_ℝ

theorem coord0_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    coord0 x = ⟪x, firstBasis N⟫_ℝ := rfl

@[simp]
theorem coord0_firstBasis {N : ℕ} (h : 0 < N) : coord0 (firstBasis N) = 1 := by
  simp [coord0, h]

@[simp]
theorem coord0_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    coord0 (c • x) = c * coord0 x := by
  simp [coord0, real_inner_smul_left]

@[simp]
theorem coord0_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    coord0 (x + y) = coord0 x + coord0 y := by
  simp [coord0, inner_add_left]

@[simp]
theorem coord0_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    coord0 (x - y) = coord0 x - coord0 y := by
  simp [coord0, inner_sub_left]

@[simp]
theorem coord0_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    coord0 (-x) = -coord0 x := by
  simp [coord0]

theorem abs_coord0_le_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (h : 0 < N) :
    |coord0 x| ≤ ‖x‖ := by
  simpa [coord0, norm_firstBasis h] using abs_real_inner_le_norm x (firstBasis N)

theorem coord0_le_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (h : 0 < N) :
    coord0 x ≤ ‖x‖ :=
  (le_abs_self _).trans (abs_coord0_le_norm x h)

/-- Center `e_λ = (-(1 - λ^2)/(2λ), 0, ..., 0)` of the totally geodesic plane `T_λ`. -/
def ellipticCenter (N : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if h : 0 < N then (-(1 - lam ^ 2) / (2 * lam)) • EuclideanSpace.single ⟨0, h⟩ 1 else 0

theorem ellipticCenter_def (N : ℕ) (lam : ℝ) :
    ellipticCenter N lam = (-(1 - lam ^ 2) / (2 * lam)) • firstBasis N := by
  by_cases h : 0 < N
  · simp [ellipticCenter, firstBasis, h]
  · simp [ellipticCenter, firstBasis, h]

@[simp]
theorem ellipticCenter_of_pos {N : ℕ} (_h : 0 < N) (lam : ℝ) :
    ellipticCenter N lam = (-(1 - lam ^ 2) / (2 * lam)) • firstBasis N :=
  ellipticCenter_def N lam

/-- Radius `(1 + λ^2)/(2λ)` of the Euclidean sphere defining `T_λ`. -/
def ellipticRadius (lam : ℝ) : ℝ :=
  (1 + lam ^ 2) / (2 * lam)

theorem ellipticRadius_def (lam : ℝ) :
    ellipticRadius lam = (1 + lam ^ 2) / (2 * lam) := rfl

@[simp]
theorem ellipticRadius_pos {lam : ℝ} (hlam : 0 < lam) : 0 < ellipticRadius lam := by
  unfold ellipticRadius; positivity

/-- Totally geodesic plane `T_λ = {x ∈ B_1(0) | ‖x - e_λ‖ = (1 + λ^2)/(2λ)}`. -/
def geodesicPlane (N : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ Metric.ball 0 1 | ‖x - ellipticCenter N lam‖ = ellipticRadius lam}

@[simp]
theorem mem_geodesicPlane {N : ℕ} {lam : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ geodesicPlane N lam ↔
      x ∈ Metric.ball 0 1 ∧ ‖x - ellipticCenter N lam‖ = ellipticRadius lam :=
  Iff.rfl

/-- Elliptic cap `Σ_λ = {x ∈ B_1(0) | ‖x - e_λ‖ > (1 + λ^2)/(2λ)}`. -/
def ellipticCap (N : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ Metric.ball 0 1 | ellipticRadius lam < ‖x - ellipticCenter N lam‖}

theorem mem_ellipticCap_raw_iff {N : ℕ} {lam : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ ellipticCap N lam ↔ x ∈ Metric.ball 0 1 ∧ ellipticRadius lam < ‖x - ellipticCenter N lam‖ :=
  Iff.rfl

/-- Elliptic reflection `x^λ` across `T_λ`. -/
def ellipticReflect {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  ellipticCenter N lam +
    (ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ ^ 2) • (x - ellipticCenter N lam)

theorem ellipticReflect_def {N : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ellipticReflect lam x = ellipticCenter N lam +
      (ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ ^ 2) • (x - ellipticCenter N lam) :=
  rfl

/-- Unit outer normal `n(x₀) = -‖x₀ - e_λ‖⁻¹ • (x₀ - e_λ)` to `∂Σ_λ` along `T_λ`. -/
def unitOuterNormal {N : ℕ} (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  -‖x₀ - ellipticCenter N lam‖⁻¹ • (x₀ - ellipticCenter N lam)

theorem unitOuterNormal_def {N : ℕ} (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) :
    unitOuterNormal lam x₀ = -‖x₀ - ellipticCenter N lam‖⁻¹ • (x₀ - ellipticCenter N lam) :=
  rfl

/-- Outer normal derivative `∂g/∂n (x₀)` computed as the left directional derivative at `0`. -/
def normalDeriv {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ) (n x₀ : EuclideanSpace ℝ (Fin N)) :
    ℝ :=
  derivWithin (fun s : ℝ ↦ g (x₀ + s • n)) (Set.Iic 0) 0

theorem normalDeriv_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (n x₀ : EuclideanSpace ℝ (Fin N)) :
    normalDeriv g n x₀ = derivWithin (fun s : ℝ ↦ g (x₀ + s • n)) (Set.Iic 0) 0 := rfl

theorem normalDeriv_eq_fderiv_of_differentiableAt {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {n x₀ : EuclideanSpace ℝ (Fin N)} (hg : DifferentiableAt ℝ g x₀) :
    normalDeriv g n x₀ = fderiv ℝ g x₀ n := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • n) n 0 := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • n) ((1 : ℝ) • n) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const n
    rw [one_smul] at hsm
    convert (hasDerivAt_const (0 : ℝ) x₀).add hsm using 1
    simp
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (x₀ + s • n)) (fderiv ℝ g x₀ n) 0 := by
    have h0 : x₀ + (0 : ℝ) • n = x₀ := by simp
    have hfd : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • n) := by
      rw [h0]; exact hg.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  exact hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)

theorem normalDeriv_eq_deriv_of_differentiableAt {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {n x₀ : EuclideanSpace ℝ (Fin N)} (hg : DifferentiableAt ℝ g x₀) :
    normalDeriv g n x₀ = deriv (fun s : ℝ ↦ g (x₀ + s • n)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • n) n 0 := by
    have hsm : HasDerivAt (fun s : ℝ ↦ s • n) ((1 : ℝ) • n) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const n
    rw [one_smul] at hsm
    convert (hasDerivAt_const (0 : ℝ) x₀).add hsm using 1
    simp
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (x₀ + s • n)) (fderiv ℝ g x₀ n) 0 := by
    have h0 : x₀ + (0 : ℝ) • n = x₀ := by simp
    have hfd : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • n) := by
      rw [h0]; exact hg.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  rw [normalDeriv_eq_fderiv_of_differentiableAt hg, hcomp.deriv]

/-- Laplace-Beltrami operator `Δ_{(g, x)}` on `(B_1(0), g)`. -/
def ellipticLaplaceBeltrami {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 + ‖x‖ ^ 2) / 2) ^ 2 *
    (Δ g x - (2 * ((N : ℝ) - 2) / (1 + ‖x‖ ^ 2)) * ⟪x, ∇ g x⟫_ℝ)

theorem ellipticLaplaceBeltrami_def {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ellipticLaplaceBeltrami g x = ((1 + ‖x‖ ^ 2) / 2) ^ 2 *
      (Δ g x - (2 * ((N : ℝ) - 2) / (1 + ‖x‖ ^ 2)) * ⟪x, ∇ g x⟫_ℝ) := rfl

/-- Conformal weight `(1 + |x|^2)^{(N - 2) / 2}`. -/
def conformalWeight (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2)

theorem conformalWeight_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    conformalWeight N x = (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) := rfl

@[simp]
theorem conformalWeight_pos (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    0 < conformalWeight N x := by
  unfold conformalWeight; positivity

@[simp]
theorem conformalWeight_ne_zero (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    conformalWeight N x ≠ 0 :=
  (conformalWeight_pos N x).ne'

theorem contDiff_conformalWeight (N : ℕ) (m : ℕ) :
    ContDiff ℝ m (conformalWeight N) :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity)

/-- Weighted solution `v(x, t) = (1 + |x|^2)^{(N-2)/2} u(x, t)`. -/
def weightedSol (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  conformalWeight N x * u x t

theorem weightedSol_def (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    weightedSol N u x t = conformalWeight N x * u x t := rfl

/-- Reflected weighted difference `w_λ(x, t) = v(x^λ, t) - v(x, t)`. -/
def reflectedDiff (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  weightedSol N u (ellipticReflect lam x) t - weightedSol N u x t

theorem reflectedDiff_def (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    reflectedDiff N lam u x t = weightedSol N u (ellipticReflect lam x) t - weightedSol N u x t :=
  rfl

/-- Compared solution `z_λ(x, t) = (1 + |x|^2)^{-(N-2)/2} w_λ(x, t)`. -/
def comparedSol (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (conformalWeight N x)⁻¹ * reflectedDiff N lam u x t

theorem comparedSol_def (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    comparedSol N lam u x t = (conformalWeight N x)⁻¹ * reflectedDiff N lam u x t := rfl

/-- Ratio formula `\label{zlambda_ulambda_u}` for `z_λ(x, t)`. -/
theorem comparedSol_eq (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    comparedSol N lam u x t =
      ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
        u (ellipticReflect lam x) t - u x t := by
  have h1 : 0 ≤ 1 + ‖ellipticReflect lam x‖ ^ 2 := by positivity
  have h2 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  have hw : conformalWeight N x ≠ 0 := conformalWeight_ne_zero N x
  rw [comparedSol, reflectedDiff, weightedSol, weightedSol, conformalWeight, conformalWeight,
    Real.div_rpow h1 h2]
  field_simp [hw]

/-- Limit comparison function `ψ_λ(x)` for `φ ∈ ω(u)`. -/
def psiLambda (N : ℕ) (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
    φ (ellipticReflect lam x) - φ x

theorem psiLambda_def (N : ℕ) (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    psiLambda N lam φ x =
      ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
        φ (ellipticReflect lam x) - φ x := rfl

theorem psiLambda_eq_conformalWeight (N : ℕ) (lam : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    psiLambda N lam φ x =
      (conformalWeight N x)⁻¹ *
        (conformalWeight N (ellipticReflect lam x) * φ (ellipticReflect lam x) -
          conformalWeight N x * φ x) := by
  have h1 : 0 ≤ 1 + ‖ellipticReflect lam x‖ ^ 2 := by positivity
  have h2 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  have hw : conformalWeight N x ≠ 0 := conformalWeight_ne_zero N x
  rw [psiLambda, conformalWeight, conformalWeight, Real.div_rpow h1 h2]
  field_simp [hw]

theorem comparedSol_eq_psiLambda (N : ℕ) (lam : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    comparedSol N lam u x t = psiLambda N lam (fun y ↦ u y t) x :=
  comparedSol_eq N lam u x t

/-- Secant coefficient `c_λ(x, t)` in Lemma 2.1. -/
def secantCoeff (N : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  let s₁ := ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
    u (ellipticReflect lam x) t
  let s₂ := u x t
  if s₁ = s₂ then 0 else (f ‖x‖ s₁ t - f ‖x‖ s₂ t) / (s₁ - s₂)

theorem secantCoeff_def (N : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    secantCoeff N f u lam x t =
      let s₁ := ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
        u (ellipticReflect lam x) t
      let s₂ := u x t
      if s₁ = s₂ then 0 else (f ‖x‖ s₁ t - f ‖x‖ s₂ t) / (s₁ - s₂) := rfl

theorem secantCoeff_mul_comparedSol (N : ℕ) (f : ℝ → ℝ → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    secantCoeff N f u lam x t * comparedSol N lam u x t =
      f ‖x‖ (((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
        u (ellipticReflect lam x) t) t - f ‖x‖ (u x t) t := by
  rw [secantCoeff_def, comparedSol_eq]
  dsimp only
  split_ifs with h
  · simp [h]
  · have hsub :
        ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
            u (ellipticReflect lam x) t - u x t ≠ 0 := sub_ne_zero.2 h
    field_simp [hsub]

/-! ### Section 3: Geometry of `e_λ`, `T_λ`, `Σ_λ`, and Lemma 5.1 -/

/-- `|e_λ|^2 + 1 = ((1 + λ^2)/(2λ))^2`. -/
theorem norm_ellipticCenter_sq_add_one {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) :
    ‖ellipticCenter N lam‖ ^ 2 + 1 = ellipticRadius lam ^ 2 := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlam0 : lam ≠ 0 := hlam.1.ne'
  rw [ellipticCenter_of_pos hpos, norm_smul, norm_firstBasis hpos, mul_one, Real.norm_eq_abs,
    sq_abs, ellipticRadius]
  field_simp [hlam0]
  ring

theorem norm_sub_ellipticCenter_sq {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x - ellipticCenter N lam‖ ^ 2 - ellipticRadius lam ^ 2 =
      ‖x‖ ^ 2 + ((1 - lam ^ 2) / lam) * coord0 x - 1 := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hlam0 : lam ≠ 0 := hlam.1.ne'
  have hce : ‖ellipticCenter N lam‖ ^ 2 = ellipticRadius lam ^ 2 - 1 := by
    linarith [norm_ellipticCenter_sq_add_one hN hlam]
  have hinner : ⟪x, ellipticCenter N lam⟫_ℝ = (-(1 - lam ^ 2) / (2 * lam)) * coord0 x := by
    rw [ellipticCenter_of_pos hpos, real_inner_smul_right, coord0]
  rw [norm_sub_sq_real, hinner, hce]
  field_simp [hlam0]
  ring

theorem mem_ellipticCap_iff {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ ellipticCap N lam ↔
      ‖x‖ < 1 ∧ 1 < ‖x‖ ^ 2 + ((1 - lam ^ 2) / lam) * coord0 x := by
  have hR : 0 ≤ ellipticRadius lam := (ellipticRadius_pos hlam.1).le
  rw [mem_ellipticCap_raw_iff, mem_ball_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← sq_lt_sq₀ hR (norm_nonneg _), ← sub_pos, norm_sub_ellipticCenter_sq hN hlam]
  constructor <;> intro h <;> linarith

theorem coord0_pos_of_mem_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam) :
    0 < coord0 x := by
  rw [mem_ellipticCap_iff hN hlam] at hx
  have h1 : 0 < ((1 - lam ^ 2) / lam) * coord0 x := by
    nlinarith [sq_lt_sq₀ (norm_nonneg x) zero_le_one |>.2 hx.1, sq_nonneg ‖x‖]
  have hcoeff : 0 < (1 - lam ^ 2) / lam := by
    have hlam2 : lam ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
    exact div_pos (by linarith) hlam.1
  exact pos_of_mul_pos_right h1 hcoeff.le

theorem ne_zero_of_mem_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam) : x ≠ 0 := by
  intro h0
  have hc := coord0_pos_of_mem_ellipticCap hN hlam hx
  simp [h0, coord0] at hc

theorem ne_ellipticCenter_of_mem_ellipticCap {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam) :
    x ≠ ellipticCenter N lam := by
  intro h
  have hgt := (mem_ellipticCap_raw_iff.1 hx).2
  rw [h, sub_self, norm_zero] at hgt
  linarith [ellipticRadius_pos hlam]

theorem isOpen_ellipticCap (N : ℕ) (lam : ℝ) : IsOpen (ellipticCap N lam) := by
  have heq : ellipticCap N lam =
      Metric.ball 0 1 ∩ {x | ellipticRadius lam < ‖x - ellipticCenter N lam‖} := by
    ext x; rfl
  rw [heq]
  refine Metric.isOpen_ball.inter ?_
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - ellipticCenter N lam‖) :=
    (continuous_id.sub
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin N) ↦
        ellipticCenter N lam))).norm
  exact isOpen_lt
    (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin N) ↦ ellipticRadius lam)) hc

theorem nonempty_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    (ellipticCap N lam).Nonempty := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  set r : ℝ := (1 + lam) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [hlam.1]
  refine ⟨r • firstBasis N, ?_⟩
  rw [mem_ellipticCap_iff hN hlam, norm_smul, norm_firstBasis hpos, mul_one,
    Real.norm_of_nonneg hr0, coord0_smul, coord0_firstBasis hpos, mul_one]
  refine ⟨by dsimp [r]; linarith [hlam.2], ?_⟩
  have hdiff : (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam =
      (r - lam) * (1 + r * lam) := by
    field_simp [hlam.1.ne']
    ring
  have hpos_rhs : 0 < (r - lam) * (1 + r * lam) := by
    have hrl : 0 < r - lam := by dsimp [r]; linarith [hlam.2]
    have h1rl : 0 < 1 + r * lam := by nlinarith [hr0, hlam.1]
    exact mul_pos hrl h1rl
  have hmul : 0 < (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam := hdiff.symm ▸ hpos_rhs
  have hsub : 0 < r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1 :=
    (mul_pos_iff_of_pos_right hlam.1).1 hmul
  linarith

theorem isConnected_ellipticCap {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) :
    IsConnected (ellipticCap N lam) := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  set r₀ : ℝ := (1 + lam) / 2
  set p₀ : EuclideanSpace ℝ (Fin N) := r₀ • firstBasis N
  have hp₀ : p₀ ∈ ellipticCap N lam := by
    have h1 : (r₀ ^ 2 + ((1 - lam ^ 2) / lam) * r₀ - 1) * lam =
        (r₀ - lam) * (1 + r₀ * lam) := by
      field_simp [hlam.1.ne']; ring
    have hr₀0 : 0 ≤ r₀ := by dsimp [r₀]; linarith [hlam.1]
    have h2 : 0 < (r₀ - lam) * (1 + r₀ * lam) :=
      mul_pos (by dsimp [r₀]; linarith [hlam.2]) (by nlinarith [hr₀0, hlam.1])
    have hmul : 0 < (r₀ ^ 2 + ((1 - lam ^ 2) / lam) * r₀ - 1) * lam := h1.symm ▸ h2
    have hsub : 0 < r₀ ^ 2 + ((1 - lam ^ 2) / lam) * r₀ - 1 :=
      (mul_pos_iff_of_pos_right hlam.1).1 hmul
    rw [mem_ellipticCap_iff hN hlam, norm_smul, norm_firstBasis hpos, mul_one,
      Real.norm_of_nonneg hr₀0, coord0_smul, coord0_firstBasis hpos, mul_one]
    exact ⟨by dsimp [r₀]; linarith [hlam.2], by linarith⟩
  refine IsPathConnected.isConnected ⟨p₀, hp₀, fun x hx ↦ ?_⟩
  -- Join `x` to `‖x‖ • firstBasis N` along a normalized chord, then radially to `p₀`.
  have hx_iff := (mem_ellipticCap_iff hN hlam).1 hx
  have hx0 : 0 < coord0 x := coord0_pos_of_mem_ellipticCap hN hlam hx
  have hxn : 0 < ‖x‖ := lt_of_lt_of_le hx0 (coord0_le_norm x hpos)
  set r : ℝ := ‖x‖
  set e₁ : EuclideanSpace ℝ (Fin N) := firstBasis N
  set w : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ (1 - s) • x + s • (r • e₁)
  have hw_coord : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < coord0 (w s) := by
    intro s hs
    simp only [w, coord0_add, coord0_smul]
    rw [coord0_firstBasis hpos, mul_one]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa using hx0
    · nlinarith [hs.2, hx0, hxn]
  have hw_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, w s ≠ 0 := by
    intro s hs h0
    have := hw_coord s hs
    simp [h0, coord0] at this
  have hw_norm_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < ‖w s‖ :=
    fun s hs ↦ norm_pos_iff.2 (hw_ne s hs)
  have hw_norm_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w s‖ ≤ r := by
    intro s hs
    calc ‖(1 - s) • x + s • (r • e₁)‖ ≤ ‖(1 - s) • x‖ + ‖s • (r • e₁)‖ := norm_add_le _ _
      _ = (1 - s) * r + s * r := by
        simp [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2),
          Real.norm_of_nonneg hs.1, r, e₁, hpos]
      _ = r := by ring
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ (r / ‖w s‖) • w s
  have hγ₁_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ₁ s ∈ ellipticCap N lam := by
    intro s hs
    have hns : 0 < ‖w s‖ := hw_norm_pos s hs
    have hnorm : ‖γ₁ s‖ = r := by
      simp only [γ₁, norm_smul, Real.norm_of_nonneg (div_nonneg hxn.le hns.le)]
      field_simp [hns.ne']
    have hcoord : coord0 x ≤ coord0 (γ₁ s) := by
      have hc0 : coord0 (γ₁ s) = (r / ‖w s‖) * ((1 - s) * coord0 x + s * r) := by
        simp only [γ₁, w, coord0_smul, coord0_add]
        rw [coord0_firstBasis hpos, mul_one]
      have hscale : 1 ≤ r / ‖w s‖ := (one_le_div hns).2 (hw_norm_le s hs)
      have hmid : coord0 x ≤ (1 - s) * coord0 x + s * r := by
        have hcr : coord0 x ≤ r := coord0_le_norm x hpos
        nlinarith [hs.1, hs.2]
      have hmid_pos : 0 ≤ (1 - s) * coord0 x + s * r := le_trans hx0.le hmid
      rw [hc0]
      exact hmid.trans (le_mul_of_one_le_left hmid_pos hscale)
    rw [mem_ellipticCap_iff hN hlam, hnorm]
    have hcoeff : 0 ≤ (1 - lam ^ 2) / lam := by
      have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
      exact div_nonneg (by linarith) hlam.1.le
    refine ⟨hx_iff.1, ?_⟩
    nlinarith [hx_iff.2, hcoord, hcoeff]
  have hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1) := by
    have hw_cont : Continuous w :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (continuousOn_const.div hw_cont.norm.continuousOn fun s hs ↦
      (hw_norm_pos s hs).ne').smul hw_cont.continuousOn
  have hj₁ : JoinedIn (ellipticCap N lam) x (r • e₁) := by
    have hγ₁_0 : γ₁ 0 = x := by
      simp [γ₁, w, r, hxn.ne']
    have hγ₁_1 : γ₁ 1 = r • e₁ := by
      have hnre₁ : ‖r • e₁‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hxn.le, norm_firstBasis hpos, mul_one]
      simp only [γ₁, w, sub_self, zero_smul, zero_add, one_smul, hnre₁, div_self hxn.ne']
    exact ⟨⟨⟨fun s : unitInterval ↦ γ₁ s.1,
      (continuousOn_iff_continuous_domRestrict (s := unitInterval)).1 hγ₁_cont⟩,
      hγ₁_0, hγ₁_1⟩, fun s ↦ hγ₁_mem s.1 s.2⟩
  have hr_gt_lam : lam < r := by
    have hcr : coord0 x ≤ r := coord0_le_norm x hpos
    have hcoeff : 0 < (1 - lam ^ 2) / lam := by
      have : lam ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
      exact div_pos (by linarith) hlam.1
    have hquad : 1 < r ^ 2 + ((1 - lam ^ 2) / lam) * r := by
      nlinarith [hx_iff.2]
    have hfac : 0 < (r - lam) * (1 + r * lam) := by
      have h1 : (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam =
          (r - lam) * (1 + r * lam) := by
        field_simp [hlam.1.ne']; ring
      have hpos_mul : 0 < (r ^ 2 + ((1 - lam ^ 2) / lam) * r - 1) * lam :=
        mul_pos (by linarith) hlam.1
      linarith
    have h1rl : 0 < 1 + r * lam := by nlinarith [hxn, hlam.1]
    have hpos_sub : 0 < r - lam := pos_of_mul_pos_left hfac h1rl.le
    linarith
  -- Radial segment joining `r • e₁` to `p₀ = r₀ • e₁`.
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ ((1 - s) * r + s * r₀) • e₁
  have hγ₂_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ₂ s ∈ ellipticCap N lam := by
    intro s hs
    set ρ := (1 - s) * r + s * r₀
    have hρ_lo : lam < ρ := by
      have : lam < r₀ := by dsimp [r₀]; linarith [hlam.2]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa [ρ] using hr_gt_lam
      · nlinarith [hs.1, hs.2, hr_gt_lam, this]
    have hρ_hi : ρ < 1 := by
      have h1r : r < 1 := hx_iff.1
      have h1r₀ : r₀ < 1 := by dsimp [r₀]; linarith [hlam.2]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa [ρ] using h1r
      · nlinarith [hs.1, hs.2, h1r, h1r₀]
    have hρ_pos : 0 < ρ := lt_trans hlam.1 hρ_lo
    rw [mem_ellipticCap_iff hN hlam, norm_smul, norm_firstBasis hpos, mul_one,
      Real.norm_of_nonneg hρ_pos.le, coord0_smul, coord0_firstBasis hpos, mul_one]
    refine ⟨hρ_hi, ?_⟩
    have hfac : (ρ ^ 2 + ((1 - lam ^ 2) / lam) * ρ - 1) * lam =
        (ρ - lam) * (1 + ρ * lam) := by
      field_simp [hlam.1.ne']; ring
    have hpos_div : 0 < (ρ - lam) * (1 + ρ * lam) :=
      mul_pos (by linarith) (by nlinarith [hρ_pos, hlam.1])
    have hpos_mul : 0 < (ρ ^ 2 + ((1 - lam ^ 2) / lam) * ρ - 1) * lam := hfac.symm ▸ hpos_div
    have hpos_sub : 0 < ρ ^ 2 + ((1 - lam ^ 2) / lam) * ρ - 1 :=
      (mul_pos_iff_of_pos_right hlam.1).1 hpos_mul
    linarith
  have hγ₂_cont : Continuous γ₂ :=
    ((((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).smul continuous_const)
  have hj₂ : JoinedIn (ellipticCap N lam) (r • e₁) p₀ :=
    ⟨⟨⟨fun s : unitInterval ↦ γ₂ s.1, hγ₂_cont.comp continuous_subtype_val⟩,
      by simp [γ₂], by simp [γ₂, p₀, e₁]⟩, fun s ↦ hγ₂_mem s.1 s.2⟩
  exact (hj₁.trans hj₂).symm

theorem interior_closure_ellipticCap_eq {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) :
    interior (closure (ellipticCap N lam)) = ellipticCap N lam := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  refine Subset.antisymm ?_ (isOpen_ellipticCap N lam).subset_interior_closure
  have hcl_sub : closure (ellipticCap N lam) ⊆
      Metric.closedBall 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖} := by
    refine closure_minimal (fun x hx ↦ ?_) ?_
    · exact ⟨Metric.ball_subset_closedBall hx.1, hx.2.le⟩
    · exact Metric.isClosed_closedBall.inter (isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm)
  intro x hx
  have hx_int : x ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ∩
      {y | ellipticRadius lam ≤ ‖y - ellipticCenter N lam‖}) :=
    interior_mono hcl_sub hx
  rw [interior_inter] at hx_int
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨firstBasis N, 0, firstBasis_ne_zero hpos⟩⟩
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin N)) one_ne_zero] at hx_int
    exact hx_int.1
  rcases hx_int with ⟨_, hx_int2⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int2
  rcases hx_int2 with ⟨δ, hδ_pos, hδ_sub⟩
  have hx_ge : ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖ :=
    (hδ_sub (Metric.mem_ball_self hδ_pos) : _)
  refine ⟨hx_ball, lt_of_le_of_ne hx_ge ?_⟩
  intro heq
  set d := x - ellipticCenter N lam
  have hd_norm : ‖d‖ = ellipticRadius lam := heq.symm
  have hd_pos : 0 < ‖d‖ := by rw [hd_norm]; exact ellipticRadius_pos hlam.1
  set t : ℝ := min (1 / 2) (δ / (2 * ‖d‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set y : EuclideanSpace ℝ (Fin N) := x - t • d
  have hy_ball : y ∈ Metric.ball x δ := by
    have hyx : y - x = -t • d := by simp [y]
    rw [Metric.mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos ht_pos]
    have ht_le : t ≤ δ / (2 * ‖d‖) := min_le_right _ _
    have hmul : t * (2 * ‖d‖) ≤ δ := (le_div_iff₀ (by positivity)).1 ht_le
    linarith
  have hy_ge : ellipticRadius lam ≤ ‖y - ellipticCenter N lam‖ := hδ_sub hy_ball
  have hy_eq : ‖y - ellipticCenter N lam‖ = (1 - t) * ellipticRadius lam := by
    rw [show y - ellipticCenter N lam = (1 - t) • d by simp [y, d, sub_smul]; abel, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 ht_lt1.le), hd_norm]
  have hR_pos : 0 < ellipticRadius lam := ellipticRadius_pos hlam.1
  linarith [mul_pos ht_pos hR_pos]

theorem frontier_ellipticCap_subset (N : ℕ) (lam : ℝ) :
    frontier (ellipticCap N lam) ⊆
      geodesicPlane N lam ∪
        (Metric.sphere 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖}) := by
  have hcl_sub : closure (ellipticCap N lam) ⊆
      Metric.closedBall 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖} :=
    closure_minimal (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2.le⟩)
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm))
  intro x hx
  have hx_cl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ∧
      ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖ := hcl_sub hx.1
  have hx_not_open : x ∉ ellipticCap N lam := by
    intro hmem
    exact hx.2 ((isOpen_ellipticCap N lam).interior_eq.symm ▸ hmem)
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hx_cl.1) with hsphere | hball
  · exact Or.inr ⟨mem_sphere_zero_iff_norm.2 hsphere, hx_cl.2⟩
  · refine Or.inl ⟨mem_ball_zero_iff.2 hball, le_antisymm ?_ hx_cl.2⟩
    by_contra hgt
    exact hx_not_open ⟨mem_ball_zero_iff.2 hball, not_le.1 hgt⟩

/-- **Lemma 5.1 (identity)**. -/
theorem one_add_norm_sq_div_one_add_norm_ellipticReflect_sq {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ ellipticCenter N lam) :
    (1 + ‖x‖ ^ 2) / (1 + ‖ellipticReflect lam x‖ ^ 2) =
      (2 * lam / (1 + lam ^ 2)) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2 := by
  set c := ellipticCenter N lam
  set R := ellipticRadius lam
  set d := x - c
  have hd : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hR : R ≠ 0 := (ellipticRadius_pos hlam.1).ne'
  have hc2 : ‖c‖ ^ 2 + 1 = R ^ 2 := norm_ellipticCenter_sq_add_one hN hlam
  set t : ℝ := R ^ 2 / ‖d‖ ^ 2
  have ht0 : 0 ≤ t := by positivity
  have hx_eq : x = c + d := (add_sub_cancel c x).symm
  have href_eq : ellipticReflect lam x = c + t • d := rfl
  have h1x : 1 + ‖x‖ ^ 2 = R ^ 2 + 2 * ⟪c, d⟫_ℝ + ‖d‖ ^ 2 := by
    rw [hx_eq, norm_add_sq_real]; linarith
  have h1ref : 1 + ‖ellipticReflect lam x‖ ^ 2 =
      R ^ 2 + 2 * t * ⟪c, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
    rw [href_eq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0,
      mul_pow]
    linarith
  have hrel : 1 + ‖ellipticReflect lam x‖ ^ 2 = (R ^ 2 / ‖d‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [h1x, h1ref]
    dsimp [t]
    field_simp [hd]
    ring
  have h1x_pos : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1ref_pos : 1 + ‖ellipticReflect lam x‖ ^ 2 ≠ 0 := by positivity
  rw [hrel]
  dsimp [R, ellipticRadius]
  field_simp [hR, hd, h1x_pos, hlam.1.ne']

/-- **Lemma 5.1 (distance inequality)**. -/
theorem norm_ellipticReflect_lt_norm {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam) :
    ‖ellipticReflect lam x‖ < ‖x‖ ∧ ellipticReflect lam x ∈ Metric.ball 0 1 := by
  have hx_ne : x ≠ ellipticCenter N lam := ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx
  have hid := one_add_norm_sq_div_one_add_norm_ellipticReflect_sq hN hlam hx_ne
  have hR_pos : 0 < ellipticRadius lam := ellipticRadius_pos hlam.1
  have hR_lt : ellipticRadius lam < ‖x - ellipticCenter N lam‖ := (mem_ellipticCap_raw_iff.1 hx).2
  have hfac_pos : 0 < 2 * lam / (1 + lam ^ 2) := by positivity [hlam.1]
  have hprod : 1 < (2 * lam / (1 + lam ^ 2)) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2 := by
    have hmul : 1 < (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ := by
      have : (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam = 1 := by
        rw [ellipticRadius]; field_simp [hlam.1.ne']
      calc 1 = (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam := this.symm
        _ < (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ :=
          mul_lt_mul_of_pos_left hR_lt hfac_pos
    nlinarith
  rw [← hid, one_lt_div (by positivity)] at hprod
  have hsq : ‖ellipticReflect lam x‖ ^ 2 < ‖x‖ ^ 2 := by linarith
  have hlt : ‖ellipticReflect lam x‖ < ‖x‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact ⟨hlt, mem_ball_zero_iff.2
    (lt_trans hlt (mem_ball_zero_iff.1 (mem_ellipticCap_raw_iff.1 hx).1))⟩

theorem ellipticReflect_mem_ball_of_closedBall_of_gt {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {x : EuclideanSpace ℝ (Fin N)}
    (hx_ball : x ∈ Metric.closedBall 0 1)
    (hx_gt : ellipticRadius lam < ‖x - ellipticCenter N lam‖) :
    ellipticReflect lam x ∈ Metric.ball 0 1 := by
  have hx_ne : x ≠ ellipticCenter N lam := by
    intro h; rw [h, sub_self, norm_zero] at hx_gt; linarith [ellipticRadius_pos hlam.1]
  have hid := one_add_norm_sq_div_one_add_norm_ellipticReflect_sq hN hlam hx_ne
  have hfac_pos : 0 < 2 * lam / (1 + lam ^ 2) := by positivity [hlam.1]
  have hprod : 1 < (2 * lam / (1 + lam ^ 2)) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2 := by
    have hmul : 1 < (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ := by
      have : (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam = 1 := by
        rw [ellipticRadius]; field_simp [hlam.1.ne']
      calc 1 = (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam := this.symm
        _ < (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ :=
          mul_lt_mul_of_pos_left hx_gt hfac_pos
    nlinarith
  rw [← hid, one_lt_div (by positivity)] at hprod
  have hsq : ‖ellipticReflect lam x‖ ^ 2 < ‖x‖ ^ 2 := by linarith
  have hlt : ‖ellipticReflect lam x‖ < ‖x‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact mem_ball_zero_iff.2 (lt_of_lt_of_le hlt (mem_closedBall_zero_iff.1 hx_ball))

theorem ellipticReflect_mem_closedBall_of_closedBall_of_ge {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {x : EuclideanSpace ℝ (Fin N)}
    (hx_ball : x ∈ Metric.closedBall 0 1)
    (hx_ge : ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖) :
    ellipticReflect lam x ∈ Metric.closedBall 0 1 := by
  have hx_ne : x ≠ ellipticCenter N lam := by
    intro h; rw [h, sub_self, norm_zero] at hx_ge; linarith [ellipticRadius_pos hlam.1]
  have hid := one_add_norm_sq_div_one_add_norm_ellipticReflect_sq hN hlam hx_ne
  have hfac_pos : 0 < 2 * lam / (1 + lam ^ 2) := by positivity [hlam.1]
  have hprod : 1 ≤ (2 * lam / (1 + lam ^ 2)) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2 := by
    have hmul : 1 ≤ (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ := by
      have : (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam = 1 := by
        rw [ellipticRadius]; field_simp [hlam.1.ne']
      calc 1 = (2 * lam / (1 + lam ^ 2)) * ellipticRadius lam := this.symm
        _ ≤ (2 * lam / (1 + lam ^ 2)) * ‖x - ellipticCenter N lam‖ :=
          mul_le_mul_of_nonneg_left hx_ge hfac_pos.le
    nlinarith
  rw [← hid, one_le_div (by positivity)] at hprod
  have hsq : ‖ellipticReflect lam x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  have hle : ‖ellipticReflect lam x‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  exact mem_closedBall_zero_iff.2 (hle.trans (mem_closedBall_zero_iff.1 hx_ball))

theorem ellipticReflect_involutive {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ ellipticCenter N lam) :
    ellipticReflect lam (ellipticReflect lam x) = x := by
  set c := ellipticCenter N lam
  set R := ellipticRadius lam
  set d := x - c
  have hd : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have hR : R ≠ 0 := by
    dsimp [R, ellipticRadius]
    exact div_ne_zero (by positivity) (by positivity)
  have hsub : ellipticReflect lam x - c = (R ^ 2 / ‖d‖ ^ 2) • d := by
    simp [ellipticReflect, c, R, d]
  have hnorm : ‖ellipticReflect lam x - c‖ = R ^ 2 / ‖d‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hd]
  rw [ellipticReflect_def]
  change c + (R ^ 2 / ‖ellipticReflect lam x - c‖ ^ 2) • (ellipticReflect lam x - c) = x
  rw [hnorm, hsub, smul_smul]
  have hcoeff : R ^ 2 / (R ^ 2 / ‖d‖) ^ 2 * (R ^ 2 / ‖d‖ ^ 2) = 1 := by
    field_simp [hR, hd]
  rw [hcoeff, one_smul]
  exact add_sub_cancel c x

theorem ellipticReflect_eq_self_of_mem_geodesicPlane {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ geodesicPlane N lam) :
    ellipticReflect lam x = x := by
  have hR : ellipticRadius lam ≠ 0 := (ellipticRadius_pos hlam).ne'
  rw [ellipticReflect_def, hx.2, div_self (pow_ne_zero 2 hR), one_smul]
  exact add_sub_cancel _ x

theorem norm_ellipticReflect_sub_ellipticCenter {N : ℕ} {lam : ℝ} (_hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ ellipticCenter N lam) :
    ‖ellipticReflect lam x - ellipticCenter N lam‖ =
      ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ := by
  have hd : ‖x - ellipticCenter N lam‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [ellipticReflect_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hd]

theorem tendsto_ellipticReflect_nhdsGT_zero {N : ℕ} (hN : 2 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx_ball : x ∈ Metric.ball 0 1) (hx0 : 0 < coord0 x) :
    (∀ᶠ lam in 𝓝[>] (0 : ℝ), x ∈ ellipticCap N lam) ∧
      Tendsto (fun lam ↦ ellipticReflect lam x) (𝓝[>] 0)
        (𝓝 (x - (2 * coord0 x) • firstBasis N)) := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  set e₁ := firstBasis N
  set δ : ℝ := min (1 / 2) (coord0 x / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hev_cap : ∀ᶠ lam in 𝓝[>] (0 : ℝ), x ∈ ellipticCap N lam := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun lam hlam ↦ ?_
    have hlam01 : lam ∈ Set.Ioo 0 1 :=
      ⟨hlam.1, lt_of_lt_of_le hlam.2 (by dsimp [δ]; linarith [min_le_left (1 / 2) (coord0 x / 2)])⟩
    change x ∈ ellipticCap N lam
    rw [mem_ellipticCap_iff hN hlam01]
    refine ⟨mem_ball_zero_iff.1 hx_ball, ?_⟩
    have hlam_small : lam ≤ coord0 x / 2 := le_trans hlam.2.le (min_le_right _ _)
    have hlam2 : lam ^ 2 ≤ 1 / 4 := by
      have : lam ≤ 1 / 2 := le_trans hlam.2.le (min_le_left _ _)
      nlinarith [hlam01.1]
    have hmul : 1 < ((1 - lam ^ 2) / lam) * coord0 x := by
      have h34 : 3 / 4 * coord0 x ≤ ((1 - lam ^ 2) / lam) * coord0 x * lam := by
        have h34' : 3 / 4 ≤ ((1 - lam ^ 2) / lam) * lam := by
          field_simp [hlam.1.ne']; linarith
        nlinarith [hx0]
      have hlam_c : lam < 3 / 4 * coord0 x := by linarith
      nlinarith [hlam.1]
    nlinarith [sq_nonneg ‖x‖]
  refine ⟨hev_cap, ?_⟩
  set w : ℝ → EuclideanSpace ℝ (Fin N) := fun lam ↦ (2 * lam) • x + (1 - lam ^ 2) • e₁
  set num : ℝ → ℝ := fun lam ↦ 2 * lam * (1 - ‖x‖ ^ 2) - 2 * (1 - lam ^ 2) * coord0 x
  set g : ℝ → EuclideanSpace ℝ (Fin N) := fun lam ↦ x + (num lam / ‖w lam‖ ^ 2) • w lam
  have heq : (fun lam ↦ ellipticReflect lam x) =ᶠ[𝓝[>] 0] g := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)) fun lam hlam ↦ ?_
    have hlam01 : lam ∈ Set.Ioo 0 1 := ⟨hlam.1, lt_trans hlam.2 (by norm_num)⟩
    have hlam0 : lam ≠ 0 := hlam.1.ne'
    have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam0
    have hw_eq : w lam = (2 * lam) • (x - ellipticCenter N lam) := by
      rw [ellipticCenter_of_pos hpos, smul_sub, smul_smul]
      have hcoeff : 2 * lam * (-(1 - lam ^ 2) / (2 * lam)) = -(1 - lam ^ 2) := by
        field_simp [hlam0]
      rw [hcoeff, neg_smul, sub_neg_eq_add]
    have hd_ne : x - ellipticCenter N lam ≠ 0 := by
      intro h0
      have hnorm_eq : x = ellipticCenter N lam := sub_eq_zero.1 h0
      have hc_coord : coord0 (ellipticCenter N lam) = -(1 - lam ^ 2) / (2 * lam) := by
        rw [ellipticCenter_of_pos hpos, coord0_smul, coord0_firstBasis hpos, mul_one]
      have hneg_c : coord0 x < 0 := by
        rw [hnorm_eq, hc_coord]
        have : lam ^ 2 < 1 := by nlinarith [hlam01.1, hlam01.2]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith [hlam01.1])
      linarith
    have hw_ne : ‖w lam‖ ^ 2 ≠ 0 := by
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (by linarith [hlam.1])]
      exact pow_ne_zero 2 (mul_ne_zero h2lam (norm_ne_zero_iff.2 hd_ne))
    have hdiff_sq : ellipticRadius lam ^ 2 - ‖x - ellipticCenter N lam‖ ^ 2 =
        num lam / (2 * lam) := by
      have h1 := norm_sub_ellipticCenter_sq hN hlam01 x
      have h1' : (‖x - ellipticCenter N lam‖ ^ 2 - ellipticRadius lam ^ 2) * (2 * lam) =
          (‖x‖ ^ 2 + ((1 - lam ^ 2) / lam) * coord0 x - 1) * (2 * lam) :=
        congrArg (· * (2 * lam)) h1
      have h2' : (‖x‖ ^ 2 + ((1 - lam ^ 2) / lam) * coord0 x - 1) * (2 * lam) =
          -num lam := by
        dsimp [num]
        field_simp [hlam0]
        ring
      have hmul : (ellipticRadius lam ^ 2 - ‖x - ellipticCenter N lam‖ ^ 2) * (2 * lam) =
          num lam := by linarith
      exact eq_div_of_mul_eq h2lam hmul
    have hnorm_w : ‖w lam‖ ^ 2 = (2 * lam) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2 := by
      rw [hw_eq, norm_smul, Real.norm_of_nonneg (by linarith [hlam.1]), mul_pow]
    dsimp [g]
    rw [ellipticReflect_def]
    calc ellipticCenter N lam +
          (ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ ^ 2) • (x - ellipticCenter N lam)
        = x + (ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ ^ 2 - 1) •
            (x - ellipticCenter N lam) := by
          rw [sub_smul, one_smul]; abel
      _ = x + ((ellipticRadius lam ^ 2 - ‖x - ellipticCenter N lam‖ ^ 2) /
            ‖x - ellipticCenter N lam‖ ^ 2) • (x - ellipticCenter N lam) := by
          have hd2 : ‖x - ellipticCenter N lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd_ne)
          field_simp [hd2]
      _ = x + (num lam / ‖w lam‖ ^ 2) • w lam := by
          rw [hdiff_sq, hnorm_w, hw_eq, smul_smul]
          congr 1
          have hd2 : ‖x - ellipticCenter N lam‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd_ne)
          have hsc : num lam / (2 * lam) / ‖x - ellipticCenter N lam‖ ^ 2 =
              (num lam / ((2 * lam) ^ 2 * ‖x - ellipticCenter N lam‖ ^ 2)) * (2 * lam) := by
            field_simp [hlam0, hd2]
          rw [hsc]
  have hw_cont : Continuous w :=
    ((continuous_const.mul continuous_id).smul continuous_const).add
      ((continuous_const.sub (continuous_id.pow 2)).smul continuous_const)
  have hnum_cont : Continuous num :=
    ((continuous_const.mul continuous_id).mul continuous_const).sub
      ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul continuous_const)
  have hw0 : w 0 = e₁ := by simp [w]
  have hnw0 : ‖w 0‖ ^ 2 = 1 := by simp [hw0, e₁, norm_firstBasis hpos]
  have hnw0_ne : ‖w 0‖ ^ 2 ≠ 0 := by rw [hnw0]; norm_num
  have hg_cont : ContinuousAt g 0 := by
    refine continuousAt_const.add ((hnum_cont.continuousAt.div
      ((hw_cont.norm.pow 2).continuousAt) hnw0_ne).smul hw_cont.continuousAt)
  have hg0 : g 0 = x - (2 * coord0 x) • e₁ := by
    simp [g, num, hw0, e₁, norm_firstBasis hpos, sub_eq_add_neg]
  rw [← hg0]
  exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

end Papers.arxiv_2409_05366
