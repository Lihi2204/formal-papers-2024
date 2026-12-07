module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v1,
   https://arxiv.org/abs/2410.04998v1, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04998.DomainAndGreen
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Forward Kerr Fixed-Point Operator and Contraction Bounds (`arXiv:2410.04998` §2)

This module formalizes the forward nonlinear fixed-point operator `T` (eq. (98)) and
Proposition 1 (`bounds`, lines 102–109) of DeFilippis–Moskow–Schotland (`arXiv:2410.04998`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fixed-point operator `T`**: defines `kerrFixedPointOp` on `C(closure Ω, ℝ)` via
   `T(u) = u₀ + bornBilinearSingleOp hΩ k hG (u ^ 3) β`, with `_def` and `@[simp]` `_apply`
   lemmas, the equivalence `isFixedPt_kerrFixedPointOp_iff_integralEquation`, the PDE-to-fixed-
   point bridge for constant and variable linear coefficients, and `kerrFixedPointOpUnsigned` for
   errata comparison.
2. **Contraction and self-mapping estimates**: proves cubic Lipschitz bounds on
   `Metric.closedBall u₀ (‖u₀‖ / 2)` (`norm_cube_sub_cube_le`,
   `norm_cube_sub_cube_le_of_mem_closedBall`, `dist_kerrFixedPointOp_le`,
   `dist_kerrFixedPointOp_center_le`).
3. **Proposition 1 (`bounds`)**: establishes `ContractingWith` on `Metric.closedBall u₀ (‖u₀‖ / 2)`
   with contraction factor `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖ < 1`, unique fixed point
   `kerrFixedPoint` inside `Metric.ball u₀ (‖u₀‖ / 2)` and `Metric.closedBall u₀ (‖u₀‖ / 2)`,
   iterate convergence in `C(closure Ω, ℝ)` and uniformly on `closure Ω` and `Ω` (plus `C(Ω, ℝ)`),
   and a non-division variant `bounds_proposition_of_mul_lt_one` handling `u₀ = 0` or `μ = 0`.

## Main declarations

* `Papers.«arxiv-2410.04998».kerrFixedPointOp`
* `Papers.«arxiv-2410.04998».kerrFixedPointOpUnsigned`
* `Papers.«arxiv-2410.04998».isFixedPt_kerrFixedPointOp_iff_integralEquation`
* `Papers.«arxiv-2410.04998».isFixedPt_kerrFixedPointOp_of_solution`
* `Papers.«arxiv-2410.04998».isFixedPt_kerrFixedPointOp_of_varLinear_solution`
* `Papers.«arxiv-2410.04998».norm_cube_sub_cube_le`
* `Papers.«arxiv-2410.04998».dist_kerrFixedPointOp_le`
* `Papers.«arxiv-2410.04998».dist_kerrFixedPointOp_center_le`
* `Papers.«arxiv-2410.04998».kerrFixedPoint`
* `Papers.«arxiv-2410.04998».kerrFixedPointOfMul`
* `Papers.«arxiv-2410.04998».existsUnique_fixedPoint_closedBall`
* `Papers.«arxiv-2410.04998».existsUnique_fixedPoint_ball`
* `Papers.«arxiv-2410.04998».tendsto_iterate_kerrFixedPoint`
* `Papers.«arxiv-2410.04998».bounds_proposition`
* `Papers.«arxiv-2410.04998».bounds_proposition_of_mul_lt_one`

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 2,
  lines 96–111, eqs. (89), (98), and Proposition 1 `bounds` / `mudef1`).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2410_04998

section FixedPointOperator

variable {d : ℕ}

/-- The nonlinear forward fixed-point operator `T : C(closure Ω, ℝ) → C(closure Ω, ℝ)` from
eq. (98): `T(u)(x) = u₀(x) - k^2 ∫_Ω G(x, y) β(y) u(y)^3 dy`. -/
noncomputable def kerrFixedPointOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) : C(closure Ω, ℝ) :=
  u₀ + bornBilinearSingleOp hΩ k hG (u ^ 3) β

theorem kerrFixedPointOp_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) :
    kerrFixedPointOp hΩ k hG u₀ β u = u₀ + bornBilinearSingleOp hΩ k hG (u ^ 3) β := by
  rw [kerrFixedPointOp]

@[simp]
theorem kerrFixedPointOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) (x : closure Ω) :
    kerrFixedPointOp hΩ k hG u₀ β u x =
      u₀ x - k ^ 2 * ∫ y in Ω, G x.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then u ⟨y, hy⟩ else 0) ^ 3 := by
  rw [kerrFixedPointOp_def, ContinuousMap.add_apply, bornBilinearSingleOp_apply]
  have hint :
      (∫ y in Ω, G x.1 y * β y *
          (by classical exact if hy : y ∈ closure Ω then (u ^ 3) ⟨y, hy⟩ else 0)) =
        ∫ y in Ω, G x.1 y * β y *
          (by classical exact if hy : y ∈ closure Ω then u ⟨y, hy⟩ else 0) ^ 3 := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ ?_
    have hycl : y ∈ closure Ω := subset_closure hy
    simp only [hycl, ↓reduceDIte, ContinuousMap.pow_apply]
  rw [hint, neg_mul, sub_eq_add_neg]

theorem kerrFixedPointOp_apply_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ y (hy : y ∈ Ω), u ⟨y, subset_closure hy⟩ = w y) (x : closure Ω) :
    kerrFixedPointOp hΩ k hG u₀ β u x =
      u₀ x - k ^ 2 * ∫ y in Ω, G x.1 y * β y * w y ^ 3 := by
  rw [kerrFixedPointOp_def, ContinuousMap.add_apply,
    bornBilinearSingleOp_apply_of_continuousOn hΩ k hG (u ^ 3)
      (w := fun y ↦ w y ^ 3) (fun y hy ↦ by simp [ContinuousMap.pow_apply, hw y hy]) β x]
  ring

/-- The literal unsigned variant of `kerrFixedPointOp` using `bornBilinearSingleOpUnsigned`
(`+k^2` instead of `-k^2`) for errata verification. -/
noncomputable def kerrFixedPointOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) : C(closure Ω, ℝ) :=
  u₀ + bornBilinearSingleOpUnsigned hΩ k hG (u ^ 3) β

theorem kerrFixedPointOpUnsigned_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) :
    kerrFixedPointOpUnsigned hΩ k hG u₀ β u =
      u₀ + bornBilinearSingleOpUnsigned hΩ k hG (u ^ 3) β := by
  rw [kerrFixedPointOpUnsigned]

@[simp]
theorem kerrFixedPointOpUnsigned_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) (x : closure Ω) :
    kerrFixedPointOpUnsigned hΩ k hG u₀ β u x =
      u₀ x + k ^ 2 * ∫ y in Ω, G x.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then u ⟨y, hy⟩ else 0) ^ 3 := by
  rw [kerrFixedPointOpUnsigned_def, ContinuousMap.add_apply, bornBilinearSingleOpUnsigned_apply]
  have hint :
      (∫ y in Ω, G x.1 y * β y *
          (by classical exact if hy : y ∈ closure Ω then (u ^ 3) ⟨y, hy⟩ else 0)) =
        ∫ y in Ω, G x.1 y * β y *
          (by classical exact if hy : y ∈ closure Ω then u ⟨y, hy⟩ else 0) ^ 3 := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ ?_
    have hycl : y ∈ closure Ω := subset_closure hy
    simp only [hycl, ↓reduceDIte, ContinuousMap.pow_apply]
  rw [hint]

/-- A continuous function `u ∈ C(closure Ω, ℝ)` is a fixed point of `kerrFixedPointOp` iff it
satisfies the integral equation on `closure Ω`. -/
theorem isFixedPt_kerrFixedPointOp_iff_integralEquation {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (u : C(closure Ω, ℝ)) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β) u ↔
      ∀ x : closure Ω, u x = u₀ x - k ^ 2 * ∫ y in Ω, G x.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then u ⟨y, hy⟩ else 0) ^ 3 := by
  rw [Function.IsFixedPt, ContinuousMap.ext_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa [kerrFixedPointOp_apply] using (h x).symm
  · simpa [kerrFixedPointOp_apply] using (h x).symm

/-- A fixed point `u` of `kerrFixedPointOp` matching `w` on `Ω` satisfies the interior integral
equation (89) at every `x ∈ Ω`. -/
theorem integralEquation_interior_of_isFixedPt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    {u : C(closure Ω, ℝ)} (hu : Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β) u)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ y (hy : y ∈ Ω), u ⟨y, subset_closure hy⟩ = w y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    u ⟨x, subset_closure hx⟩ =
      u₀ ⟨x, subset_closure hx⟩ - k ^ 2 * ∫ y in Ω, G x y * β y * w y ^ 3 := by
  have hfix : kerrFixedPointOp hΩ k hG u₀ β u ⟨x, subset_closure hx⟩ =
      u ⟨x, subset_closure hx⟩ := congrFun (congrArg DFunLike.coe hu) ⟨x, subset_closure hx⟩
  rw [kerrFixedPointOp_apply_of_continuousOn hΩ k hG u₀ β u hw ⟨x, subset_closure hx⟩] at hfix
  exact hfix.symm

/-- Interior integral equation (89) at `x ∈ Ω` for a fixed point of `kerrFixedPointOp`, without an
auxiliary extension `w`. -/
theorem integralEquation_interior_of_isFixedPt' {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    {u : C(closure Ω, ℝ)} (hu : Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β) u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    u ⟨x, subset_closure hx⟩ = u₀ ⟨x, subset_closure hx⟩ - k ^ 2 * ∫ y in Ω, G x y * β y *
      (by classical exact if hy : y ∈ Ω then u ⟨y, subset_closure hy⟩ else 0) ^ 3 := by
  refine integralEquation_interior_of_isFixedPt hΩ k hG u₀ β hu ?_ hx
  intro y hy
  simp only [hy, ↓reduceDIte]

private lemma dense_interior_in_closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Dense {x : closure Ω | x.1 ∈ Ω} := by
  rw [dense_iff_inter_open]
  rintro U hU_open ⟨x, hxU⟩
  rcases isOpen_induced_iff.mp hU_open with ⟨V, hV_open, rfl⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hV_open x.1 hxU
  obtain ⟨y, hyΩ, hxy⟩ := Metric.mem_closure_iff.mp x.2 ε hε_pos
  exact ⟨⟨y, subset_closure hyΩ⟩, hε_sub (by simpa [Metric.mem_ball, dist_comm] using hxy), hyΩ⟩

/-- Variable-coefficient PDE bridge: if `u₀_fn` and `u_fn` solve the background and Kerr Neumann
problems with variable-coefficient Green's kernel `G`, then the continuous restriction of `u_fn`
to `closure Ω` is a fixed point of `kerrFixedPointOp`. -/
theorem isFixedPt_kerrFixedPointOp_of_varLinear_solution (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] {k : ℝ} {q β_fn g u₀_fn u_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ContinuousOn q (closure Ω))
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsVarLinearNeumannGreenKernel Ω k q G)
    (hu₀ : IsClassicalVarLinearBackgroundNeumannSolution Ω k q g u₀_fn)
    (hu : IsClassicalVarLinearKerrNeumannSolution Ω k q β_fn g u_fn)
    (β : LInfty Ω)
    (hβ : (β : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω] β_fn)
    (u₀ u : C(closure Ω, ℝ))
    (hu₀_eq : ∀ x : closure Ω, u₀ x = u₀_fn x.1)
    (hu_eq : ∀ x : closure Ω, u x = u_fn x.1) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG.isL1ContinuousKernel u₀ β) u := by
  let Tu : C(closure Ω, ℝ) := kerrFixedPointOp hΩ k hG.isL1ContinuousKernel u₀ β u
  change Tu = u
  refine ContinuousMap.ext fun x ↦ ?_
  have heq : (Tu : closure Ω → ℝ) = (u : closure Ω → ℝ) := by
    refine Continuous.ext_on (dense_interior_in_closure Ω) Tu.continuous u.continuous ?_
    intro z hz
    have hw : ∀ y (hy : y ∈ Ω), u ⟨y, subset_closure hy⟩ = u_fn y := fun y hy ↦ hu_eq _
    have hTu_z : Tu z = u₀ z - k ^ 2 * ∫ y in Ω, G z.1 y * β y * u_fn y ^ 3 :=
      kerrFixedPointOp_apply_of_continuousOn hΩ k hG.isL1ContinuousKernel u₀ β u hw z
    have hint_eq :
        (∫ y in Ω, G z.1 y * β y * u_fn y ^ 3) = ∫ y in Ω, G z.1 y * β_fn y * u_fn y ^ 3 := by
      refine integral_congr_ae ?_
      filter_upwards [hβ] with y hy
      rw [hy]
    have hpde := hG.integralEquation_of_kerr_solution hd hΩ hq hu₀ hu hz
    rw [hTu_z, hint_eq, hu₀_eq z, hu_eq z]
    exact hpde.symm
  exact congrFun heq x

/-- Constant-coefficient PDE bridge (eqs. (71)–(74), (84)–(86), (89), (98)): if `u₀_fn` and
`u_fn` solve the background and Kerr Helmholtz Neumann problems with Neumann Green's kernel `G`,
then the continuous restriction of `u_fn` to `closure Ω` is a fixed point of `kerrFixedPointOp`. -/
theorem isFixedPt_kerrFixedPointOp_of_solution (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] {k : ℝ} {β_fn g u₀_fn u_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G)
    (hu₀ : IsClassicalBackgroundNeumannSolution Ω k g u₀_fn)
    (hu : IsClassicalKerrNeumannSolution Ω k β_fn g u_fn)
    (β : LInfty Ω)
    (hβ : (β : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω] β_fn)
    (u₀ u : C(closure Ω, ℝ))
    (hu₀_eq : ∀ x : closure Ω, u₀ x = u₀_fn x.1)
    (hu_eq : ∀ x : closure Ω, u x = u_fn x.1) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG.isL1ContinuousKernel u₀ β) u := by
  let Tu : C(closure Ω, ℝ) := kerrFixedPointOp hΩ k hG.isL1ContinuousKernel u₀ β u
  change Tu = u
  refine ContinuousMap.ext fun x ↦ ?_
  have heq : (Tu : closure Ω → ℝ) = (u : closure Ω → ℝ) := by
    refine Continuous.ext_on (dense_interior_in_closure Ω) Tu.continuous u.continuous ?_
    intro z hz
    have hw : ∀ y (hy : y ∈ Ω), u ⟨y, subset_closure hy⟩ = u_fn y := fun y hy ↦ hu_eq _
    have hTu_z : Tu z = u₀ z - k ^ 2 * ∫ y in Ω, G z.1 y * β y * u_fn y ^ 3 :=
      kerrFixedPointOp_apply_of_continuousOn hΩ k hG.isL1ContinuousKernel u₀ β u hw z
    have hint_eq :
        (∫ y in Ω, G z.1 y * β y * u_fn y ^ 3) = ∫ y in Ω, G z.1 y * β_fn y * u_fn y ^ 3 := by
      refine integral_congr_ae ?_
      filter_upwards [hβ] with y hy
      rw [hy]
    have hpde := hG.integralEquation_of_solution hd hΩ hu₀ hu hz
    rw [hTu_z, hint_eq, hu₀_eq z, hu_eq z]
    exact hpde.symm
  exact congrFun heq x

/-- Existence of continuous restrictions `u₀, u : C(closure Ω, ℝ)` of classical background and
Kerr Neumann solutions such that `u` is a fixed point of `kerrFixedPointOp`. -/
theorem exists_isFixedPt_kerrFixedPointOp_of_solution (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] {k : ℝ} {β_fn g u₀_fn u_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G)
    (hu₀ : IsClassicalBackgroundNeumannSolution Ω k g u₀_fn)
    (hu : IsClassicalKerrNeumannSolution Ω k β_fn g u_fn)
    (hu₀_cont : ContinuousOn u₀_fn (closure Ω)) (hu_cont : ContinuousOn u_fn (closure Ω))
    (β : LInfty Ω)
    (hβ : (β : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[MeasureTheory.volume.restrict Ω] β_fn) :
    ∃ u₀ u : C(closure Ω, ℝ),
      (∀ x : closure Ω, u₀ x = u₀_fn x.1) ∧
      (∀ x : closure Ω, u x = u_fn x.1) ∧
      Function.IsFixedPt (kerrFixedPointOp hΩ k hG.isL1ContinuousKernel u₀ β) u := by
  let u₀ : C(closure Ω, ℝ) :=
    ⟨fun x ↦ u₀_fn x.1, continuousOn_iff_continuous_domRestrict.mp hu₀_cont⟩
  let u : C(closure Ω, ℝ) :=
    ⟨fun x ↦ u_fn x.1, continuousOn_iff_continuous_domRestrict.mp hu_cont⟩
  refine ⟨u₀, u, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact isFixedPt_kerrFixedPointOp_of_solution hd hΩ hG hu₀ hu β hβ u₀ u
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end FixedPointOperator

section ContractionEstimates

variable {d : ℕ}

/-- Difference-of-cubes norm bound on `C(closure Ω, ℝ)`:
`‖u^3 - v^3‖ ≤ ‖u - v‖ * (‖u‖^2 + ‖u‖ * ‖v‖ + ‖v‖^2)`. -/
theorem norm_cube_sub_cube_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (u v : C(closure Ω, ℝ)) :
    ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by
  have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  have h1 : ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ * ‖u ^ 2 + u * v + v ^ 2‖ := by
    rw [hfac]
    exact norm_mul_le (u - v) (u ^ 2 + u * v + v ^ 2)
  have hu2 : ‖u ^ 2‖ ≤ ‖u‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact norm_mul_le u u
  have hv2 : ‖v ^ 2‖ ≤ ‖v‖ ^ 2 := by
    rw [pow_two, pow_two]
    exact norm_mul_le v v
  have huv : ‖u * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le u v
  have h2 : ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 :=
    (norm_add_le (u ^ 2 + u * v) (v ^ 2)).trans
      (add_le_add ((norm_add_le (u ^ 2) (u * v)).trans (add_le_add hu2 huv)) hv2)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg (u - v)))

/-- Any `u ∈ Metric.closedBall u₀ (‖u₀‖ / 2)` satisfies `‖u‖ ≤ (3 / 2) * ‖u₀‖`. -/
theorem norm_le_three_halves_of_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {u₀ u : C(closure Ω, ℝ)}
    (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2)) :
    ‖u‖ ≤ (3 / 2 : ℝ) * ‖u₀‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (u - u₀) u₀
  linarith

/-- On `Metric.closedBall u₀ (‖u₀‖ / 2)`, the cubic map is Lipschitz with constant
`(27 / 4) * ‖u₀‖^2`: `‖u^3 - v^3‖ ≤ (27 / 4) * ‖u₀‖^2 * ‖u - v‖`. -/
theorem norm_cube_sub_cube_le_of_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {u₀ u v : C(closure Ω, ℝ)}
    (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2))
    (hv : v ∈ Metric.closedBall u₀ (‖u₀‖ / 2)) :
    ‖u ^ 3 - v ^ 3‖ ≤ (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * ‖u - v‖ := by
  have hu_le : ‖u‖ ≤ (3 / 2 : ℝ) * ‖u₀‖ := norm_le_three_halves_of_mem_closedBall hu
  have hv_le : ‖v‖ ≤ (3 / 2 : ℝ) * ‖u₀‖ := norm_le_three_halves_of_mem_closedBall hv
  have hsum : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ (27 / 4 : ℝ) * ‖u₀‖ ^ 2 := by
    have hu2 : ‖u‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖u₀‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg u₀]) hu_le
    have hv2 : ‖v‖ ^ 2 ≤ ((3 / 2 : ℝ) * ‖u₀‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg u₀]) hv_le
    have huv : ‖u‖ * ‖v‖ ≤ ((3 / 2 : ℝ) * ‖u₀‖) * ((3 / 2 : ℝ) * ‖u₀‖) :=
      mul_le_mul hu_le hv_le (norm_nonneg v) (by positivity)
    linarith
  calc
    ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) :=
      norm_cube_sub_cube_le u v
    _ ≤ ‖u - v‖ * ((27 / 4 : ℝ) * ‖u₀‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg (u - v))
    _ = (27 / 4 : ℝ) * ‖u₀‖ ^ 2 * ‖u - v‖ := by ring

/-- Lipschitz norm estimate for `kerrFixedPointOp` on `Metric.closedBall u₀ (‖u₀‖ / 2)`. -/
theorem norm_kerrFixedPointOp_sub_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    {u v : C(closure Ω, ℝ)} (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2))
    (hv : v ∈ Metric.closedBall u₀ (‖u₀‖ / 2)) :
    ‖kerrFixedPointOp hΩ k hG u₀ β u - kerrFixedPointOp hΩ k hG u₀ β v‖ ≤
      ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * ‖u - v‖ := by
  have hsub :
      kerrFixedPointOp hΩ k hG u₀ β u - kerrFixedPointOp hΩ k hG u₀ β v =
        bornBilinearSingleOp hΩ k hG (u ^ 3 - v ^ 3) β := by
    rw [kerrFixedPointOp_def, kerrFixedPointOp_def, map_sub, sub_apply]
    abel
  rw [hsub]
  have hb := norm_bornBilinearSingleOp_apply_le hΩ k hG (u ^ 3 - v ^ 3) β
  have hc := norm_cube_sub_cube_le_of_mem_closedBall hu hv
  have hμ := kernelMu_nonneg Ω k G
  calc
    ‖bornBilinearSingleOp hΩ k hG (u ^ 3 - v ^ 3) β‖
        ≤ kernelMu Ω k G * ‖u ^ 3 - v ^ 3‖ * ‖β‖ := hb
    _ ≤ kernelMu Ω k G * ((27 / 4 : ℝ) * ‖u₀‖ ^ 2 * ‖u - v‖) * ‖β‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg β)
          exact mul_le_mul_of_nonneg_left hc hμ
    _ = ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * ‖u - v‖ := by ring

/-- Lipschitz distance estimate for `kerrFixedPointOp` on `Metric.closedBall u₀ (‖u₀‖ / 2)`. -/
theorem dist_kerrFixedPointOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    {u v : C(closure Ω, ℝ)} (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2))
    (hv : v ∈ Metric.closedBall u₀ (‖u₀‖ / 2)) :
    dist (kerrFixedPointOp hΩ k hG u₀ β u) (kerrFixedPointOp hΩ k hG u₀ β v) ≤
      ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * dist u v := by
  simpa only [dist_eq_norm] using norm_kerrFixedPointOp_sub_le hΩ k hG u₀ β hu hv

/-- Displacement from the center `u₀` under `kerrFixedPointOp` on
`Metric.closedBall u₀ (‖u₀‖ / 2)`. -/
theorem dist_kerrFixedPointOp_center_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    {u : C(closure Ω, ℝ)} (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2)) :
    ‖kerrFixedPointOp hΩ k hG u₀ β u - u₀‖ ≤
      ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * (‖u₀‖ / 2) := by
  have hsub : kerrFixedPointOp hΩ k hG u₀ β u - u₀ = bornBilinearSingleOp hΩ k hG (u ^ 3) β := by
    rw [kerrFixedPointOp_def]
    abel
  rw [hsub]
  have hcube : ‖u ^ 3‖ ≤ ‖u‖ ^ 3 := by
    have h1 : u ^ 3 = u * (u * u) := by ring
    rw [h1]
    have h2 : ‖u * (u * u)‖ ≤ ‖u‖ * ‖u * u‖ := norm_mul_le u (u * u)
    have h3 : ‖u * u‖ ≤ ‖u‖ * ‖u‖ := norm_mul_le u u
    calc
      ‖u * (u * u)‖ ≤ ‖u‖ * ‖u * u‖ := h2
      _ ≤ ‖u‖ * (‖u‖ * ‖u‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg u)
      _ = ‖u‖ ^ 3 := by ring
  have hu_le : ‖u‖ ≤ (3 / 2 : ℝ) * ‖u₀‖ := norm_le_three_halves_of_mem_closedBall hu
  have hu3_le : ‖u ^ 3‖ ≤ ((3 / 2 : ℝ) * ‖u₀‖) ^ 3 :=
    hcube.trans (pow_le_pow_left₀ (norm_nonneg u) hu_le 3)
  have hμ := kernelMu_nonneg Ω k G
  calc
    ‖bornBilinearSingleOp hΩ k hG (u ^ 3) β‖
        ≤ kernelMu Ω k G * ‖u ^ 3‖ * ‖β‖ :=
          norm_bornBilinearSingleOp_apply_le hΩ k hG (u ^ 3) β
    _ ≤ kernelMu Ω k G * ((3 / 2 : ℝ) * ‖u₀‖) ^ 3 * ‖β‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg β)
          exact mul_le_mul_of_nonneg_left hu3_le hμ
    _ = ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * (‖u₀‖ / 2) := by ring

end ContractionEstimates

section Proposition1

variable {d : ℕ}

/-- Nonnegativity of the contraction constant `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖`. -/
theorem contractionConst_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {α : Type*} [TopologicalSpace α] [CompactSpace α] (u₀ : C(α, ℝ)) (β : LInfty Ω) :
    0 ≤ (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (kernelMu_nonneg Ω k G)) (sq_nonneg _))
    (norm_nonneg β)

/-- The paper hypothesis `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)` forces
`0 < kernelMu Ω k G` (since `0 ≤ ‖β‖` and `4 / 0 = 0`). -/
theorem kernelMu_pos_of_norm_lt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    0 < kernelMu Ω k G := by
  have hpos : 0 < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := lt_of_le_of_lt (norm_nonneg β) hβ
  have hdenom : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv : 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  rcases lt_or_eq_of_le (kernelMu_nonneg Ω k G) with h | heq
  · exact h
  · rw [← heq, mul_zero, zero_mul] at hdenom
    linarith

/-- The paper hypothesis `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)` forces `0 < ‖u₀‖`
(since `0 ≤ ‖β‖` and `4 / 0 = 0`). -/
theorem norm_u0_pos_of_norm_lt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    0 < ‖u₀‖ := by
  have hpos : 0 < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) := lt_of_le_of_lt (norm_nonneg β) hβ
  have hdenom : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiv : 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  rcases lt_or_eq_of_le (norm_nonneg u₀) with h | heq
  · exact h
  · rw [← heq] at hdenom
    norm_num at hdenom

/-- The paper hypothesis `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)` implies the non-division
contraction bound `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖ < 1`. -/
theorem contractionConst_lt_one_of_norm_lt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1 := by
  have hμ := kernelMu_pos_of_norm_lt k u₀ β hβ
  have hu₀ := norm_u0_pos_of_norm_lt k u₀ β hβ
  have hdenom : 0 < 27 * kernelMu Ω k G * ‖u₀‖ ^ 2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hβ hdenom
  rw [div_mul_cancel₀ _ hdenom.ne'] at hmul
  linarith

/-- Self-mapping of `Metric.closedBall u₀ (‖u₀‖ / 2)` under the non-division contraction
condition. -/
theorem mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    MapsTo (kerrFixedPointOp hΩ k hG u₀ β)
      (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.closedBall u₀ (‖u₀‖ / 2)) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcenter := dist_kerrFixedPointOp_center_le hΩ k hG u₀ β hu
  have hhalf : 0 ≤ ‖u₀‖ / 2 := by positivity
  calc
    ‖kerrFixedPointOp hΩ k hG u₀ β u - u₀‖
        ≤ ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * (‖u₀‖ / 2) := hcenter
    _ ≤ 1 * (‖u₀‖ / 2) := mul_le_mul_of_nonneg_right hβ.le hhalf
    _ = ‖u₀‖ / 2 := one_mul _

/-- Strict self-mapping from `Metric.closedBall u₀ (‖u₀‖ / 2)` into `Metric.ball u₀ (‖u₀‖ / 2)`
under the paper hypothesis `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)`. -/
theorem mapsTo_kerrFixedPointOp_closedBall_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    MapsTo (kerrFixedPointOp hΩ k hG u₀ β)
      (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.ball u₀ (‖u₀‖ / 2)) := by
  intro u hu
  rw [Metric.mem_ball, dist_eq_norm]
  have hcenter := dist_kerrFixedPointOp_center_le hΩ k hG u₀ β hu
  have hlt := contractionConst_lt_one_of_norm_lt k u₀ β hβ
  have hhalf : 0 < ‖u₀‖ / 2 := half_pos (norm_u0_pos_of_norm_lt k u₀ β hβ)
  calc
    ‖kerrFixedPointOp hΩ k hG u₀ β u - u₀‖
        ≤ ((27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖) * (‖u₀‖ / 2) := hcenter
    _ < 1 * (‖u₀‖ / 2) := mul_lt_mul_of_pos_right hlt hhalf
    _ = ‖u₀‖ / 2 := one_mul _

/-- Contraction property of `kerrFixedPointOp` restricted to `Metric.closedBall u₀ (‖u₀‖ / 2)`
under the non-division condition `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖ < 1`. -/
theorem contractingWith_kerrFixedPointOp_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    ContractingWith
      ⟨(27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖, contractionConst_nonneg Ω k G u₀ β⟩
      ((mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one hΩ k hG u₀ β hβ).restrict
        (kerrFixedPointOp hΩ k hG u₀ β)
        (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.closedBall u₀ (‖u₀‖ / 2))) := by
  refine ⟨by exact_mod_cast hβ, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  exact dist_kerrFixedPointOp_le hΩ k hG u₀ β u.2 v.2

/-- Contraction property of `kerrFixedPointOp` restricted to `Metric.closedBall u₀ (‖u₀‖ / 2)`
under the paper hypothesis `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)`. -/
theorem contractingWith_kerrFixedPointOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    ContractingWith
      ⟨(27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖, contractionConst_nonneg Ω k G u₀ β⟩
      ((mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one hΩ k hG u₀ β
        (contractionConst_lt_one_of_norm_lt k u₀ β hβ)).restrict
        (kerrFixedPointOp hΩ k hG u₀ β)
        (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.closedBall u₀ (‖u₀‖ / 2))) :=
  contractingWith_kerrFixedPointOp_of_mul_lt_one hΩ k hG u₀ β
    (contractionConst_lt_one_of_norm_lt k u₀ β hβ)

private lemma isComplete_closedBall_continuousMap {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (u₀ : C(closure Ω, ℝ)) :
    IsComplete (Metric.closedBall u₀ (‖u₀‖ / 2)) := by
  have : CompleteSpace C(closure Ω, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ).completeSpace
  exact Metric.isClosed_closedBall.isComplete

private lemma mem_closedBall_center {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (u₀ : C(closure Ω, ℝ)) :
    u₀ ∈ Metric.closedBall u₀ (‖u₀‖ / 2) :=
  Metric.mem_closedBall_self (by positivity)

/-- The unique fixed point of `kerrFixedPointOp` in `Metric.closedBall u₀ (‖u₀‖ / 2)` under
the non-division contraction bound `(27 / 4) * kernelMu Ω k G * ‖u₀‖^2 * ‖β‖ < 1`. -/
noncomputable def kerrFixedPointOfMul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) : C(closure Ω, ℝ) :=
  ContractingWith.efixedPoint'
    (kerrFixedPointOp hΩ k hG u₀ β)
    (isComplete_closedBall_continuousMap u₀)
    (mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one hΩ k hG u₀ β hβ)
    (contractingWith_kerrFixedPointOp_of_mul_lt_one hΩ k hG u₀ β hβ)
    u₀ (mem_closedBall_center u₀) (edist_ne_top _ _)

theorem kerrFixedPointOfMul_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    kerrFixedPointOfMul hΩ k hG u₀ β hβ ∈ Metric.closedBall u₀ (‖u₀‖ / 2) := by
  rw [kerrFixedPointOfMul]
  exact ContractingWith.efixedPoint_mem' _ _ _ _ _

theorem kerrFixedPointOfMul_isFixedPt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β)
      (kerrFixedPointOfMul hΩ k hG u₀ β hβ) := by
  rw [kerrFixedPointOfMul]
  exact ContractingWith.efixedPoint_isFixedPt' _ _ _ _ _

theorem kerrFixedPointOfMul_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    kerrFixedPointOp hΩ k hG u₀ β (kerrFixedPointOfMul hΩ k hG u₀ β hβ) =
      kerrFixedPointOfMul hΩ k hG u₀ β hβ :=
  kerrFixedPointOfMul_isFixedPt hΩ k hG u₀ β hβ

theorem eq_kerrFixedPointOfMul_of_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1)
    {u : C(closure Ω, ℝ)} (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2))
    (hfix : kerrFixedPointOp hΩ k hG u₀ β u = u) :
    u = kerrFixedPointOfMul hΩ k hG u₀ β hβ := by
  have hc := contractingWith_kerrFixedPointOp_of_mul_lt_one hΩ k hG u₀ β hβ
  have h1 : Function.IsFixedPt
      ((mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one hΩ k hG u₀ β hβ).restrict
        (kerrFixedPointOp hΩ k hG u₀ β)
        (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.closedBall u₀ (‖u₀‖ / 2)))
      ⟨u, hu⟩ := Subtype.ext hfix
  have h2 : Function.IsFixedPt
      ((mapsTo_kerrFixedPointOp_closedBall_of_mul_lt_one hΩ k hG u₀ β hβ).restrict
        (kerrFixedPointOp hΩ k hG u₀ β)
        (Metric.closedBall u₀ (‖u₀‖ / 2)) (Metric.closedBall u₀ (‖u₀‖ / 2)))
      ⟨kerrFixedPointOfMul hΩ k hG u₀ β hβ,
        kerrFixedPointOfMul_mem_closedBall hΩ k hG u₀ β hβ⟩ :=
    Subtype.ext (kerrFixedPointOfMul_eq hΩ k hG u₀ β hβ)
  exact congrArg Subtype.val (hc.fixedPoint_unique' h1 h2)

theorem tendsto_iterate_kerrFixedPointOfMul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    Tendsto (fun n ↦ (kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) atTop
      (𝓝 (kerrFixedPointOfMul hΩ k hG u₀ β hβ)) := by
  rw [kerrFixedPointOfMul]
  exact ContractingWith.tendsto_iterate_efixedPoint' _ _ _ _ _

/-- The unique fixed point of `kerrFixedPointOp` in `Metric.ball u₀ (‖u₀‖ / 2)` (and in
`Metric.closedBall u₀ (‖u₀‖ / 2)`) from Proposition 1 (`bounds`, lines 102–109). -/
noncomputable def kerrFixedPoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) : C(closure Ω, ℝ) :=
  kerrFixedPointOfMul hΩ k hG u₀ β (contractionConst_lt_one_of_norm_lt k u₀ β hβ)

theorem kerrFixedPoint_def {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    kerrFixedPoint hΩ k hG u₀ β hβ =
      kerrFixedPointOfMul hΩ k hG u₀ β (contractionConst_lt_one_of_norm_lt k u₀ β hβ) := by
  rw [kerrFixedPoint]

theorem kerrFixedPoint_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    kerrFixedPoint hΩ k hG u₀ β hβ ∈ Metric.closedBall u₀ (‖u₀‖ / 2) := by
  rw [kerrFixedPoint_def]
  exact kerrFixedPointOfMul_mem_closedBall hΩ k hG u₀ β _

theorem kerrFixedPoint_mem_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    kerrFixedPoint hΩ k hG u₀ β hβ ∈ Metric.ball u₀ (‖u₀‖ / 2) := by
  rw [kerrFixedPoint_def, ← kerrFixedPointOfMul_eq hΩ k hG u₀ β
    (contractionConst_lt_one_of_norm_lt k u₀ β hβ)]
  exact mapsTo_kerrFixedPointOp_closedBall_ball hΩ k hG u₀ β hβ
    (kerrFixedPointOfMul_mem_closedBall hΩ k hG u₀ β _)

theorem kerrFixedPoint_isFixedPt {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    Function.IsFixedPt (kerrFixedPointOp hΩ k hG u₀ β)
      (kerrFixedPoint hΩ k hG u₀ β hβ) := by
  rw [kerrFixedPoint_def]
  exact kerrFixedPointOfMul_isFixedPt hΩ k hG u₀ β _

theorem kerrFixedPoint_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    kerrFixedPointOp hΩ k hG u₀ β (kerrFixedPoint hΩ k hG u₀ β hβ) =
      kerrFixedPoint hΩ k hG u₀ β hβ :=
  kerrFixedPoint_isFixedPt hΩ k hG u₀ β hβ

theorem eq_kerrFixedPoint_of_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2))
    {u : C(closure Ω, ℝ)} (hu : u ∈ Metric.closedBall u₀ (‖u₀‖ / 2))
    (hfix : kerrFixedPointOp hΩ k hG u₀ β u = u) :
    u = kerrFixedPoint hΩ k hG u₀ β hβ := by
  rw [kerrFixedPoint_def]
  exact eq_kerrFixedPointOfMul_of_mem_closedBall hΩ k hG u₀ β _ hu hfix

theorem eq_kerrFixedPoint_of_mem_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2))
    {u : C(closure Ω, ℝ)} (hu : u ∈ Metric.ball u₀ (‖u₀‖ / 2))
    (hfix : kerrFixedPointOp hΩ k hG u₀ β u = u) :
    u = kerrFixedPoint hΩ k hG u₀ β hβ :=
  eq_kerrFixedPoint_of_mem_closedBall hΩ k hG u₀ β hβ (Metric.ball_subset_closedBall hu) hfix

/-- Existence and uniqueness of the fixed point of `kerrFixedPointOp` in the closed ball
`Metric.closedBall u₀ (‖u₀‖ / 2)`. -/
theorem existsUnique_fixedPoint_closedBall {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    ∃! u, u ∈ Metric.closedBall u₀ (‖u₀‖ / 2) ∧ kerrFixedPointOp hΩ k hG u₀ β u = u := by
  refine ⟨kerrFixedPoint hΩ k hG u₀ β hβ,
    ⟨kerrFixedPoint_mem_closedBall hΩ k hG u₀ β hβ, kerrFixedPoint_eq hΩ k hG u₀ β hβ⟩, ?_⟩
  rintro u ⟨hu, hfix⟩
  exact eq_kerrFixedPoint_of_mem_closedBall hΩ k hG u₀ β hβ hu hfix

/-- Existence and uniqueness of the fixed point of `kerrFixedPointOp` in the open ball
`Metric.ball u₀ (‖u₀‖ / 2)`. -/
theorem existsUnique_fixedPoint_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    ∃! u, u ∈ Metric.ball u₀ (‖u₀‖ / 2) ∧ kerrFixedPointOp hΩ k hG u₀ β u = u := by
  refine ⟨kerrFixedPoint hΩ k hG u₀ β hβ,
    ⟨kerrFixedPoint_mem_ball hΩ k hG u₀ β hβ, kerrFixedPoint_eq hΩ k hG u₀ β hβ⟩, ?_⟩
  rintro u ⟨hu, hfix⟩
  exact eq_kerrFixedPoint_of_mem_ball hΩ k hG u₀ β hβ hu hfix

/-- Convergence of the fixed-point iteration `(kerrFixedPointOp ...)^[n] u₀` in `C(closure Ω, ℝ)`
to `kerrFixedPoint`. -/
theorem tendsto_iterate_kerrFixedPoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    Tendsto (fun n ↦ (kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) atTop
      (𝓝 (kerrFixedPoint hΩ k hG u₀ β hβ)) := by
  rw [kerrFixedPoint_def]
  exact tendsto_iterate_kerrFixedPointOfMul hΩ k hG u₀ β _

private lemma tendstoUniformly_closure_of_tendsto {α : Type*} [TopologicalSpace α]
    [CompactSpace α] {F : ℕ → C(α, ℝ)} {u : C(α, ℝ)}
    (hF : Tendsto F atTop (𝓝 u)) :
    TendstoUniformly (fun n (x : α) ↦ F n x) u atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hF ε hε] with n hn x
  rw [dist_comm]
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hn

private lemma tendstoUniformly_interior_of_tendsto {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] {F : ℕ → C(closure Ω, ℝ)} {u : C(closure Ω, ℝ)}
    (hF : Tendsto F atTop (𝓝 u)) :
    TendstoUniformly (fun n (x : Ω) ↦ F n ⟨x.1, subset_closure x.2⟩)
      (fun x : Ω ↦ u ⟨x.1, subset_closure x.2⟩) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hF ε hε] with n hn x
  rw [dist_comm]
  exact lt_of_le_of_lt
    (ContinuousMap.dist_apply_le_dist (⟨x.1, subset_closure x.2⟩ : closure Ω)) hn

/-- Uniform convergence on `closure Ω` of the fixed-point iteration starting from `u₀`. -/
theorem tendstoUniformly_iterate_kerrFixedPoint_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    TendstoUniformly (fun n (x : closure Ω) ↦ ((kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) x)
      (kerrFixedPoint hΩ k hG u₀ β hβ) atTop :=
  tendstoUniformly_closure_of_tendsto (tendsto_iterate_kerrFixedPoint hΩ k hG u₀ β hβ)

/-- Uniform convergence on `Ω` of the fixed-point iteration starting from `u₀`
(Proposition 1: convergence in `C(Ω)`). -/
theorem tendstoUniformly_iterate_kerrFixedPoint_interior {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    TendstoUniformly
      (fun n (x : Ω) ↦ ((kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) ⟨x.1, subset_closure x.2⟩)
      (fun x : Ω ↦ kerrFixedPoint hΩ k hG u₀ β hβ ⟨x.1, subset_closure x.2⟩) atTop :=
  tendstoUniformly_interior_of_tendsto (tendsto_iterate_kerrFixedPoint hΩ k hG u₀ β hβ)

/-- Restriction convergence in `C(Ω, ℝ)` (compact-open topology) of the fixed-point iteration
starting from `u₀`. -/
theorem tendsto_restrict_iterate_kerrFixedPoint {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    let incl : C(Ω, closure Ω) :=
      ⟨fun x ↦ ⟨x.1, subset_closure x.2⟩,
        continuous_subtype_val.subtype_mk (fun x : Ω ↦ subset_closure x.2)⟩
    Tendsto (fun n ↦ ((kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀).comp incl) atTop
      (𝓝 ((kerrFixedPoint hΩ k hG u₀ β hβ).comp incl)) := by
  intro incl
  exact (ContinuousMap.continuous_precomp incl).continuousAt.tendsto.comp
    (tendsto_iterate_kerrFixedPoint hΩ k hG u₀ β hβ)

/-- **Proposition 1 (`bounds`, `nonlninearonly.tex:102-109`)**:
If `‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖^2)`, then `kerrFixedPointOp` has a unique fixed point
`kerrFixedPoint` on the ball (both open and closed) of radius `‖u₀‖ / 2` about `u₀` in
`C(closure Ω, ℝ)`, and the fixed-point iteration starting from `u₀` converges in `C(closure Ω, ℝ)`
(and uniformly on `closure Ω` and `Ω`) to `kerrFixedPoint`. -/
theorem bounds_proposition {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : ‖β‖ < 4 / (27 * kernelMu Ω k G * ‖u₀‖ ^ 2)) :
    (∃! u, u ∈ Metric.ball u₀ (‖u₀‖ / 2) ∧ kerrFixedPointOp hΩ k hG u₀ β u = u) ∧
    (∃! u, u ∈ Metric.closedBall u₀ (‖u₀‖ / 2) ∧ kerrFixedPointOp hΩ k hG u₀ β u = u) ∧
    kerrFixedPoint hΩ k hG u₀ β hβ ∈ Metric.ball u₀ (‖u₀‖ / 2) ∧
    kerrFixedPointOp hΩ k hG u₀ β (kerrFixedPoint hΩ k hG u₀ β hβ) =
      kerrFixedPoint hΩ k hG u₀ β hβ ∧
    Tendsto (fun n ↦ (kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) atTop
      (𝓝 (kerrFixedPoint hΩ k hG u₀ β hβ)) ∧
    TendstoUniformly
      (fun n (x : Ω) ↦ ((kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) ⟨x.1, subset_closure x.2⟩)
      (fun x : Ω ↦ kerrFixedPoint hΩ k hG u₀ β hβ ⟨x.1, subset_closure x.2⟩) atTop :=
  ⟨existsUnique_fixedPoint_ball hΩ k hG u₀ β hβ,
    existsUnique_fixedPoint_closedBall hΩ k hG u₀ β hβ,
    kerrFixedPoint_mem_ball hΩ k hG u₀ β hβ,
    kerrFixedPoint_eq hΩ k hG u₀ β hβ,
    tendsto_iterate_kerrFixedPoint hΩ k hG u₀ β hβ,
    tendstoUniformly_iterate_kerrFixedPoint_interior hΩ k hG u₀ β hβ⟩

/-- Non-division variant of Proposition 1 (`bounds`), handling `u₀ = 0` and `kernelMu Ω k G = 0`
cleanly on `Metric.closedBall u₀ (‖u₀‖ / 2)`. -/
theorem bounds_proposition_of_mul_lt_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (u₀ : C(closure Ω, ℝ)) (β : LInfty Ω)
    (hβ : (27 / 4 : ℝ) * kernelMu Ω k G * ‖u₀‖ ^ 2 * ‖β‖ < 1) :
    (∃! u, u ∈ Metric.closedBall u₀ (‖u₀‖ / 2) ∧ kerrFixedPointOp hΩ k hG u₀ β u = u) ∧
    kerrFixedPointOfMul hΩ k hG u₀ β hβ ∈ Metric.closedBall u₀ (‖u₀‖ / 2) ∧
    kerrFixedPointOp hΩ k hG u₀ β (kerrFixedPointOfMul hΩ k hG u₀ β hβ) =
      kerrFixedPointOfMul hΩ k hG u₀ β hβ ∧
    Tendsto (fun n ↦ (kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) atTop
      (𝓝 (kerrFixedPointOfMul hΩ k hG u₀ β hβ)) ∧
    TendstoUniformly
      (fun n (x : Ω) ↦ ((kerrFixedPointOp hΩ k hG u₀ β)^[n] u₀) ⟨x.1, subset_closure x.2⟩)
      (fun x : Ω ↦ kerrFixedPointOfMul hΩ k hG u₀ β hβ ⟨x.1, subset_closure x.2⟩) atTop := by
  refine ⟨⟨kerrFixedPointOfMul hΩ k hG u₀ β hβ,
      ⟨kerrFixedPointOfMul_mem_closedBall hΩ k hG u₀ β hβ,
        kerrFixedPointOfMul_eq hΩ k hG u₀ β hβ⟩,
      fun u ⟨hu, hfix⟩ ↦ eq_kerrFixedPointOfMul_of_mem_closedBall hΩ k hG u₀ β hβ hu hfix⟩,
    kerrFixedPointOfMul_mem_closedBall hΩ k hG u₀ β hβ,
    kerrFixedPointOfMul_eq hΩ k hG u₀ β hβ,
    tendsto_iterate_kerrFixedPointOfMul hΩ k hG u₀ β hβ,
    tendstoUniformly_interior_of_tendsto (tendsto_iterate_kerrFixedPointOfMul hΩ k hG u₀ β hβ)⟩

end Proposition1

end Papers.arxiv_2410_04998
