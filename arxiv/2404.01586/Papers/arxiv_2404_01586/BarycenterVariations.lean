module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2404_01586.BarycenterLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# MFC Barycenter Critical-Point System, First Variation, and Saddle-Point Necessity

Formalizes the first-order critical-point PDE system `IsMFCBarycenterSolutionBox`, first-order
variational criticality `IsLagrangianCriticalPointBox`, the Gateaux first-variation formula for
`mfcLagrangianBox`, and the implication from interior saddle points to critical points from
`arXiv:2404.01586v1`, Section 2.4. All declarations depend only on standard Lean axioms.

## Main declarations

* `IsMFCBarycenterSolutionBox`, `IsLagrangianCriticalPointBox`: first-order MFC barycenter PDE
  system and `C¹` variational criticality predicate for `mfcLagrangianBox`.
* `continuousOn_V2_partial_fst`, `continuousOn_V2_partial_snd`: joint continuity of the partial
  derivatives of `C¹` reaction mobilities `V₂`.
* `hasDerivAt_spacetimeBoxIntegral_param`, `hasDerivAt_mfcLagrangianBox_variation`: parametric
  spacetime box differentiation and first variation of `mfcLagrangianBox`.
* `isLagrangianCriticalPointBox_of_isSaddlePointOn`: interior saddle points of `mfcLagrangianBox`
  are first-order critical points.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.4, Proposition 2.1:
  `IsMFCBarycenterSolutionBox`, `IsLagrangianCriticalPointBox`,
  `hasDerivAt_mfcLagrangianBox_variation`, `isLagrangianCriticalPointBox_of_isSaddlePointOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

/-- First-order critical-point PDE system for the MFC barycenter saddle-point problem on
`[0, T] × boxDomain a b`, coupling flux/reaction constitutive relations, forward density transport,
backward Hamilton–Jacobi–Bellman equations, endpoint matching, terminal multiplier zero-sum, and
homogeneous Neumann boundary conditions. -/
def IsMFCBarycenterSolutionBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
    (V₁ i (ρ i t x))⁻¹ • m i t x = euclidGrad (φ i t) x ∧
      s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) = cycDiff (fun j ↦ φ j t x) i) ∧
  (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
    deriv (fun τ ↦ ρ i τ x) t + euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x -
        V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i +
        V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) * cycDiff (fun j ↦ φ j t x) (cycPrev i) = 0 ∧
      deriv (fun τ ↦ φ i τ x) t + (1 / 2) * ‖euclidGrad (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) i) ^ 2 *
          deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) +
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i)) ^ 2 *
          deriv (fun r ↦ V₂ (cycPrev i) (ρ (cycPrev i) t x) r) (ρ i t x) +
        deriv (F i) (ρ i t x) = 0) ∧
  (∀ x ∈ boxDomain a b,
    (∀ i, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) ∧ ∑ i : Fin N, φ i T x = 0) ∧
  (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t))

theorem isMFCBarycenterSolutionBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ V₂ F ρ₀ ρ m s ϱ φ) :
    IsMFCBarycenterSolutionBox (d := d) (N := N) T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ↔
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        (V₁ i (ρ i t x))⁻¹ • m i t x = euclidGrad (φ i t) x ∧
          s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) = cycDiff (fun j ↦ φ j t x) i) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x -
            V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i +
            V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) *
              cycDiff (fun j ↦ φ j t x) (cycPrev i) = 0 ∧
          deriv (fun τ ↦ φ i τ x) t +
            (1 / 2) * ‖euclidGrad (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) i) ^ 2 *
              deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) +
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i)) ^ 2 *
              deriv (fun r ↦ V₂ (cycPrev i) (ρ (cycPrev i) t x) r) (ρ i t x) +
            deriv (F i) (ρ i t x) = 0) ∧
      (∀ x ∈ boxDomain a b,
        (∀ i, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) ∧ ∑ i : Fin N, φ i T x = 0) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) := by rfl

@[simp, grind =]
theorem isMFCBarycenterSolutionBox_iff {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ F ρ₀ ρ m s ϱ φ} :
    IsMFCBarycenterSolutionBox (d := d) (N := N) T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ↔
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        (V₁ i (ρ i t x))⁻¹ • m i t x = euclidGrad (φ i t) x ∧
          s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) = cycDiff (fun j ↦ φ j t x) i) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        deriv (fun τ ↦ ρ i τ x) t + euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x -
            V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i +
            V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) *
              cycDiff (fun j ↦ φ j t x) (cycPrev i) = 0 ∧
          deriv (fun τ ↦ φ i τ x) t +
            (1 / 2) * ‖euclidGrad (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) i) ^ 2 *
              deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) +
            (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i)) ^ 2 *
              deriv (fun r ↦ V₂ (cycPrev i) (ρ (cycPrev i) t x) r) (ρ i t x) +
            deriv (F i) (ρ i t x) = 0) ∧
      (∀ x ∈ boxDomain a b,
        (∀ i, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ϱ x) ∧ ∑ i : Fin N, φ i T x = 0) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 T, IsHomogeneousNeumannBox a b (m i t)) := by rfl

/-- First-order variational criticality of `(ρ, m, s, ϱ, φ)` for `mfcLagrangianBox` along all
`C¹` perturbations `(δρ, δm, δs, δϱ, δφ)`. -/
def IsLagrangianCriticalPointBox {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (δϱ : EuclideanSpace ℝ (Fin d) → ℝ)
    (δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, ContDiff ℝ 1 (Function.uncurry (δρ i))) →
    (∀ i, ContDiff ℝ 1 (Function.uncurry (δm i))) →
    (∀ i, ContDiff ℝ 1 (Function.uncurry (δs i))) →
    ContDiff ℝ 1 δϱ → (∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) →
    HasDerivAt (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
      (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ)) 0 0

theorem isLagrangianCriticalPointBox_def {d N : ℕ} (T : ℝ) (a b : Fin d → ℝ)
    (V₁ V₂ F ρ₀ ρ m s ϱ φ) :
    IsLagrangianCriticalPointBox (d := d) (N := N) T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ↔
      ∀ (δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (δϱ : EuclideanSpace ℝ (Fin d) → ℝ)
        (δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δρ i))) →
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δm i))) →
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δs i))) →
        ContDiff ℝ 1 δϱ → (∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) →
        HasDerivAt (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
          (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ)) 0 0 := by rfl

@[simp, grind =]
theorem isLagrangianCriticalPointBox_iff {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {V₁ V₂ F ρ₀ ρ m s ϱ φ} :
    IsLagrangianCriticalPointBox (d := d) (N := N) T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ↔
      ∀ (δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (δϱ : EuclideanSpace ℝ (Fin d) → ℝ)
        (δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δρ i))) →
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δm i))) →
        (∀ i, ContDiff ℝ 1 (Function.uncurry (δs i))) →
        ContDiff ℝ 1 δϱ → (∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) →
        HasDerivAt (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
          (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ)) 0 0 := by rfl

private theorem cont_uncurry_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuousOn_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (deriv f) U :=
  (hf.derivWithin hU.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr
    fun _ hx ↦ (derivWithin_of_isOpen hU hx).symm

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (fderiv ℝ f) U :=
  fun _ hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt

/-- Joint continuity of the first partial derivative `p ↦ deriv (fun r ↦ V₂ r (r₂ p)) (r₁ p)`
on `S` for a `C¹` bivariate reaction mobility `V₂` on `(0, ∞) × (0, ∞)` and continuous positive
densities `r₁, r₂` on `S`. -/
theorem continuousOn_V2_partial_fst {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {V₂ : ℝ → ℝ → ℝ} (hV₂ : ContDiffOn ℝ 1 (Function.uncurry V₂) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {r₁ r₂ : Y → ℝ} (hr₁ : ContinuousOn r₁ S) (hr₂ : ContinuousOn r₂ S)
    (hr₁_pos : ∀ p ∈ S, 0 < r₁ p) (hr₂_pos : ∀ p ∈ S, 0 < r₂ p) :
    ContinuousOn (fun p ↦ deriv (fun r ↦ V₂ r (r₂ p)) (r₁ p)) S := by
  have hf₂ : ContinuousOn (fun p ↦ fderiv ℝ (Function.uncurry V₂) (r₁ p, r₂ p)) S :=
    (continuousOn_fderiv_of_contDiffOn (isOpen_Ioi.prod isOpen_Ioi) hV₂).comp
      (hr₁.prodMk hr₂) fun p hp ↦ ⟨hr₁_pos p hp, hr₂_pos p hp⟩
  refine (hf₂.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hcd2 : ContDiffAt ℝ 1 (Function.uncurry V₂) (r₁ p, r₂ p) :=
    hV₂.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hr₁_pos p hp, hr₂_pos p hp⟩)
  exact (((hcd2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt (r₁ p)
    ((hasDerivAt_id (r₁ p)).prodMk (hasDerivAt_const (r₁ p) (r₂ p)))).deriv

/-- Joint continuity of the second partial derivative `p ↦ deriv (fun r ↦ V₂ (r₁ p) r) (r₂ p)`
on `S` for a `C¹` bivariate reaction mobility `V₂` on `(0, ∞) × (0, ∞)` and continuous positive
densities `r₁, r₂` on `S`. -/
theorem continuousOn_V2_partial_snd {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    {V₂ : ℝ → ℝ → ℝ} (hV₂ : ContDiffOn ℝ 1 (Function.uncurry V₂) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {r₁ r₂ : Y → ℝ} (hr₁ : ContinuousOn r₁ S) (hr₂ : ContinuousOn r₂ S)
    (hr₁_pos : ∀ p ∈ S, 0 < r₁ p) (hr₂_pos : ∀ p ∈ S, 0 < r₂ p) :
    ContinuousOn (fun p ↦ deriv (fun r ↦ V₂ (r₁ p) r) (r₂ p)) S := by
  have hf₂ : ContinuousOn (fun p ↦ fderiv ℝ (Function.uncurry V₂) (r₁ p, r₂ p)) S :=
    (continuousOn_fderiv_of_contDiffOn (isOpen_Ioi.prod isOpen_Ioi) hV₂).comp
      (hr₁.prodMk hr₂) fun p hp ↦ ⟨hr₁_pos p hp, hr₂_pos p hp⟩
  refine (hf₂.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hcd2 : ContDiffAt ℝ 1 (Function.uncurry V₂) (r₁ p, r₂ p) :=
    hV₂.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hr₁_pos p hp, hr₂_pos p hp⟩)
  exact (((hcd2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt (r₂ p)
    ((hasDerivAt_const (r₂ p) (r₁ p)).prodMk (hasDerivAt_id (r₂ p)))).deriv

/-- Differentiation under the spacetime integral `ε ↦ spacetimeBoxIntegral T a b (G ε)` at
`ε = 0` for jointly continuous `G` and `G'`. -/
theorem hasDerivAt_spacetimeBoxIntegral_param {d : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {G G' : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hGc : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ G q.1 q.2.1 q.2.2)
      (Set.Icc (-ε₀) ε₀ ×ˢ (Set.Icc 0 T ×ˢ boxDomain a b)))
    (hG'c : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ G' q.1 q.2.1 q.2.2)
      (Set.Icc (-ε₀) ε₀ ×ˢ (Set.Icc 0 T ×ˢ boxDomain a b)))
    (hGd : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, ∀ ε ∈ Set.Ioo (-ε₀) ε₀,
      HasDerivAt (fun r ↦ G r t x) (G' ε t x) ε) :
    HasDerivAt (fun ε ↦ spacetimeBoxIntegral T a b (G ε))
      (spacetimeBoxIntegral T a b (G' 0)) 0 := by
  let K := Set.Icc 0 T ×ˢ boxDomain a b
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_boxDomain a b)
  have hKm : MeasurableSet K := measurableSet_Icc.prod (measurableSet_boxDomain a b)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  rcases (isCompact_Icc.prod hK).exists_bound_of_continuousOn hG'c with ⟨B, hB⟩
  have heq (ε : ℝ) (hε : ε ∈ Set.Icc (-ε₀) ε₀) :
      spacetimeBoxIntegral T a b (G ε) = ∫ p in K, G ε p.1 p.2 := by
    rw [spacetimeBoxIntegral_def]
    have hcε : ContinuousOn (Function.uncurry (G ε)) K :=
      hGc.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hε, hp⟩
    have hpr : Integrable (Function.uncurry (G ε))
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hcε.integrableOn_compact hK
    have hp := integral_prod (Function.uncurry (G ε)) hpr
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp; exact hp.symm
  have heq' : spacetimeBoxIntegral T a b (G' 0) = ∫ p in K, G' 0 p.1 p.2 := by
    rw [spacetimeBoxIntegral_def]
    have hc0 : ContinuousOn (Function.uncurry (G' 0)) K :=
      hG'c.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨⟨by linarith, hε₀.le⟩, hp⟩
    have hpr : Integrable (Function.uncurry (G' 0))
        ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (boxDomain a b))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hc0.integrableOn_compact hK
    have hp := integral_prod (Function.uncurry (G' 0)) hpr
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp; exact hp.symm
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  have hcG0 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ G 0 p.1 p.2) K :=
    hGc.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦
      ⟨Set.Ioo_subset_Icc_self h0_mem, hp⟩
  have hcG'0 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ G' 0 p.1 p.2) K :=
    hG'c.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦
      ⟨Set.Ioo_subset_Icc_self h0_mem, hp⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (s := Set.Ioo (-ε₀) ε₀) (F := fun ε p ↦ G ε p.1 p.2) (F' := fun ε p ↦ G' ε p.1 p.2)
    (bound := fun _ ↦ B) (Ioo_mem_nhds (by linarith) hε₀)
    (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hε₀) fun ε hε ↦
      (hGc.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦
        ⟨Set.Ioo_subset_Icc_self hε, hp⟩).aestronglyMeasurable hKm)
    (hcG0.integrableOn_compact hK) (hcG'0.aestronglyMeasurable hKm)
    ((ae_restrict_mem hKm).mono fun p hp ε hε ↦ hB (ε, p) ⟨Set.Ioo_subset_Icc_self hε, hp⟩)
    (integrable_const B)
    ((ae_restrict_mem hKm).mono fun p hp ε hε ↦ hGd p.1 hp.1 p.2 hp.2 ε hε)).2
  rw [← heq'] at hmain
  exact hmain.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hε₀)
    fun ε hε ↦ heq ε (Set.Ioo_subset_Icc_self hε))

/-- Exact Gateaux first-variation derivative of `mfcLagrangianBox` at a positive-density `C¹`
configuration `(ρ, m, s, ϱ, φ)` along continuous primal perturbations `(δρ, δm, δs, δϱ)` and
`C¹` multiplier perturbations `δφ`. -/
theorem hasDerivAt_mfcLagrangianBox_variation {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0))
    (hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0))
    {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ϱ δϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b))
    (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hV₁p : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < V₁ i (ρ i t x))
    (hV₂p : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
      0 < V₂ i (ρ i t x) (ρ (cycNext i) t x))
    (hδρ : ∀ i, Continuous (Function.uncurry (δρ i)))
    (hδm : ∀ i, Continuous (Function.uncurry (δm i)))
    (hδs : ∀ i, Continuous (Function.uncurry (δs i)))
    (hδϱ : ContinuousOn δϱ (boxDomain a b))
    (hδφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) :
    HasDerivAt (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
        (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ))
      ((∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ⟪(V₁ i (ρ i t x))⁻¹ • m i t x - euclidGrad (φ i t) x, δm i t x⟫_ℝ +
          (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) - cycDiff (fun j ↦ φ j t x) i) *
            δs i t x +
          (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
            deriv (fun τ ↦ φ i τ x) t * δρ i t x)) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦ deriv (F i) (ρ i t x) * δρ i t x) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp δφ i t x).2.2) +
        sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x) +
        sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) -
        ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0)) 0 := by
  let K := Set.Icc 0 T ×ˢ boxDomain a b
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_boxDomain a b)
  have hkin_d (i : Fin N) : HasDerivAt (fun ε : ℝ ↦ spacetimeBoxIntegral T a b fun t x ↦
        ‖m i t x + ε • δm i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * δρ i t x)) +
          (s i t x + ε * δs i t x) ^ 2 /
            (2 * V₂ i (ρ i t x + ε * δρ i t x) (ρ (cycNext i) t x + ε * δρ (cycNext i) t x)))
      (spacetimeBoxIntegral T a b fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x, δm i t x⟫_ℝ +
          (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x)) * δs i t x -
          ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x)) 0 := by
    let r₁ (q : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := ρ i q.2.1 q.2.2 + q.1 * δρ i q.2.1 q.2.2
    let r₂ (q : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
      ρ (cycNext i) q.2.1 q.2.2 + q.1 * δρ (cycNext i) q.2.1 q.2.2
    let G (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      ‖m i t x + ε • δm i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * δρ i t x)) +
        (s i t x + ε * δs i t x) ^ 2 /
          (2 * V₂ i (ρ i t x + ε * δρ i t x) (ρ (cycNext i) t x + ε * δρ (cycNext i) t x))
    let dV₂_1 (q : ℝ × ℝ) := fderiv ℝ (Function.uncurry (V₂ i)) q (1, 0)
    let dV₂_2 (q : ℝ × ℝ) := fderiv ℝ (Function.uncurry (V₂ i)) q (0, 1)
    have hc_r₁ : Continuous r₁ := ((hρ i).continuous.comp continuous_snd).add
      (continuous_fst.mul ((hδρ i).comp continuous_snd))
    have hc_r₂ : Continuous r₂ := ((hρ (cycNext i)).continuous.comp continuous_snd).add
      (continuous_fst.mul ((hδρ (cycNext i)).comp continuous_snd))
    let Ω₁ : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := {q | 0 < r₁ q ∧ 0 < r₂ q}
    have hΩ₁ : IsOpen Ω₁ := (isOpen_Ioi.preimage hc_r₁).inter (isOpen_Ioi.preimage hc_r₂)
    have hV₁_cOn : ContinuousOn (fun q ↦ V₁ i (r₁ q)) Ω₁ :=
      (hV₁ i).continuousOn.comp hc_r₁.continuousOn fun _ hq ↦ hq.1
    have hV₂_cOn : ContinuousOn (fun q ↦ V₂ i (r₁ q) (r₂ q)) Ω₁ :=
      (hV₂ i).continuousOn.comp (hc_r₁.prodMk hc_r₂).continuousOn fun _ hq ↦ ⟨hq.1, hq.2⟩
    let Ω : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :=
      {q | (0 < r₁ q ∧ 0 < r₂ q) ∧ 0 < V₁ i (r₁ q) ∧ 0 < V₂ i (r₁ q) (r₂ q)}
    have hΩ_eq : Ω = (Ω₁ ∩ (fun q ↦ V₁ i (r₁ q)) ⁻¹' Set.Ioi 0) ∩
        (Ω₁ ∩ (fun q ↦ V₂ i (r₁ q) (r₂ q)) ⁻¹' Set.Ioi 0) := by
      ext q; simp only [Ω, Ω₁, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
        Set.mem_ofPred_eq]; tauto
    have hΩ : IsOpen Ω := hΩ_eq ▸
      (hV₁_cOn.isOpen_inter_preimage hΩ₁ isOpen_Ioi).inter
        (hV₂_cOn.isOpen_inter_preimage hΩ₁ isOpen_Ioi)
    have hsub : ({0} : Set ℝ) ×ˢ K ⊆ Ω := fun q hq ↦ by
      rcases hq with ⟨h0, ht, hx⟩
      have hq0 : q.1 = 0 := Set.mem_singleton_iff.mp h0
      exact ⟨⟨by simpa [r₁, hq0] using hρ_pos i q.2.1 ht q.2.2 hx,
        by simpa [r₂, hq0] using hρ_pos (cycNext i) q.2.1 ht q.2.2 hx⟩,
        by simpa [r₁, hq0] using hV₁p i q.2.1 ht q.2.2 hx,
        by simpa [r₁, r₂, hq0] using hV₂p i q.2.1 ht q.2.2 hx⟩
    rcases (isCompact_singleton.prod hK).exists_thickening_subset_open hΩ hsub with ⟨δ, hδ, hth⟩
    let ε₀ := δ / 2; have hε₀ : 0 < ε₀ := half_pos hδ
    have hmem {ε : ℝ} (hε : ε ∈ Set.Icc (-ε₀) ε₀) {p : ℝ × EuclideanSpace ℝ (Fin d)}
        (hp : p ∈ K) : (ε, p) ∈ Ω := by
      refine hth (Metric.mem_thickening_iff.mpr ⟨(0, p), ⟨rfl, hp⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr hε) (half_lt_self hδ)
    let G' (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      let a₁ := ρ i t x + ε * δρ i t x; let a₂ := ρ (cycNext i) t x + ε * δρ (cycNext i) t x
      let mε := m i t x + ε • δm i t x; let sε := s i t x + ε * δs i t x
      ⟪(V₁ i a₁)⁻¹ • mε, δm i t x⟫_ℝ + (sε / V₂ i a₁ a₂) * δs i t x -
        ‖mε‖ ^ 2 / (2 * (V₁ i a₁) ^ 2) * deriv (V₁ i) a₁ * δρ i t x -
        sε ^ 2 / (2 * (V₂ i a₁ a₂) ^ 2) *
          (dV₂_1 (a₁, a₂) * δρ i t x + dV₂_2 (a₁, a₂) * δρ (cycNext i) t x)
    let S := Set.Icc (-ε₀) ε₀ ×ˢ K
    have hcm : Continuous fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
        m i q.2.1 q.2.2 + q.1 • δm i q.2.1 q.2.2 :=
      ((hm i).continuous.comp continuous_snd).add
        (continuous_fst.smul ((hδm i).comp continuous_snd))
    have hcs : Continuous fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
        s i q.2.1 q.2.2 + q.1 * δs i q.2.1 q.2.2 :=
      ((hs i).comp continuous_snd).add (continuous_fst.mul ((hδs i).comp continuous_snd))
    have hV₁_cS : ContinuousOn (fun q ↦ V₁ i (r₁ q)) S :=
      (hV₁ i).continuousOn.comp hc_r₁.continuousOn fun q (hq : q ∈ S) ↦ (hmem hq.1 hq.2).1.1
    have hV₂_cS : ContinuousOn (fun q ↦ V₂ i (r₁ q) (r₂ q)) S :=
      (hV₂ i).continuousOn.comp (hc_r₁.prodMk hc_r₂).continuousOn fun q (hq : q ∈ S) ↦
        (hmem hq.1 hq.2).1
    have hdV₁_cS : ContinuousOn (fun q ↦ deriv (V₁ i) (r₁ q)) S :=
      (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hV₁ i)).comp hc_r₁.continuousOn
        fun q (hq : q ∈ S) ↦ (hmem hq.1 hq.2).1.1
    have hfV₂_cS : ContinuousOn (fun q ↦ fderiv ℝ (Function.uncurry (V₂ i)) (r₁ q, r₂ q)) S :=
      (continuousOn_fderiv_of_contDiffOn (isOpen_Ioi.prod isOpen_Ioi) (hV₂ i)).comp
        (hc_r₁.prodMk hc_r₂).continuousOn fun q (hq : q ∈ S) ↦ (hmem hq.1 hq.2).1
    have hGc : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ G q.1 q.2.1 q.2.2) S :=
      (((hcm.norm.pow 2).continuousOn.div (continuousOn_const.mul hV₁_cS)
        fun q (hq : q ∈ S) ↦ (mul_pos zero_lt_two (hmem hq.1 hq.2).2.1).ne').add
        ((hcs.pow 2).continuousOn.div (continuousOn_const.mul hV₂_cS)
          fun q (hq : q ∈ S) ↦ (mul_pos zero_lt_two (hmem hq.1 hq.2).2.2).ne'))
    have hG'c : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ G' q.1 q.2.1 q.2.2) S :=
      (((((hV₁_cS.inv₀ fun q (hq : q ∈ S) ↦
          (hmem hq.1 hq.2).2.1.ne').smul hcm.continuousOn).inner
        ((hδm i).comp continuous_snd).continuousOn).add
        ((hcs.continuousOn.div hV₂_cS fun q (hq : q ∈ S) ↦ (hmem hq.1 hq.2).2.2.ne').mul
          ((hδs i).comp continuous_snd).continuousOn)).sub
        ((((hcm.norm.pow 2).continuousOn.div (continuousOn_const.mul (hV₁_cS.pow 2))
          fun q (hq : q ∈ S) ↦ (mul_pos zero_lt_two (sq_pos_of_pos (hmem hq.1 hq.2).2.1)).ne').mul
          hdV₁_cS).mul ((hδρ i).comp continuous_snd).continuousOn)).sub
        (((hcs.pow 2).continuousOn.div (continuousOn_const.mul (hV₂_cS.pow 2))
          fun q (hq : q ∈ S) ↦ (mul_pos zero_lt_two (sq_pos_of_pos (hmem hq.1 hq.2).2.2)).ne').mul
          (((hfV₂_cS.clm_apply continuousOn_const).mul
            ((hδρ i).comp continuous_snd).continuousOn).add
            ((hfV₂_cS.clm_apply continuousOn_const).mul
              ((hδρ (cycNext i)).comp continuous_snd).continuousOn)))
    have hGd (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
        (hx : x ∈ boxDomain a b) (ε : ℝ) (hε : ε ∈ Set.Ioo (-ε₀) ε₀) :
        HasDerivAt (fun r ↦ G r t x) (G' ε t x) ε := by
      have hv_ok := hmem (Set.Ioo_subset_Icc_self hε) (p := (t, x)) ⟨ht, hx⟩
      have hm_d := HasDerivAt.norm_sq
        (((hasDerivAt_id ε).smul_const (δm i t x)).const_add (m i t x))
      have hr₁_d : HasDerivAt (fun r ↦ ρ i t x + r * δρ i t x) (δρ i t x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (δρ i t x)).const_add (ρ i t x)
      have hr₂_d : HasDerivAt (fun r ↦ ρ (cycNext i) t x + r * δρ (cycNext i) t x)
          (δρ (cycNext i) t x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (δρ (cycNext i) t x)).const_add
          (ρ (cycNext i) t x)
      have hv₁_at : ContDiffAt ℝ 1 (V₁ i) (ρ i t x + ε * δρ i t x) :=
        (hV₁ i).contDiffAt (isOpen_Ioi.mem_nhds hv_ok.1.1)
      have hv₁_d := (((hv₁_at.differentiableAt one_ne_zero).hasDerivAt).comp ε hr₁_d).const_mul 2
      have hv₂_d : HasDerivAt (fun r ↦ 2 * V₂ i (ρ i t x + r * δρ i t x)
            (ρ (cycNext i) t x + r * δρ (cycNext i) t x))
          (2 * (dV₂_1 (ρ i t x + ε * δρ i t x, ρ (cycNext i) t x + ε * δρ (cycNext i) t x) *
              δρ i t x + dV₂_2 (ρ i t x + ε * δρ i t x,
                ρ (cycNext i) t x + ε * δρ (cycNext i) t x) * δρ (cycNext i) t x)) ε := by
        let qε := (ρ i t x + ε * δρ i t x, ρ (cycNext i) t x + ε * δρ (cycNext i) t x)
        have hcd2 : ContDiffAt ℝ 1 (Function.uncurry (V₂ i)) qε :=
          (hV₂ i).contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hv_ok.1)
        have hf := ((hcd2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt ε
          (hr₁_d.prodMk hr₂_d)
        have hsplit : (δρ i t x, δρ (cycNext i) t x) =
            δρ i t x • ((1 : ℝ), (0 : ℝ)) + δρ (cycNext i) t x • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [show fderiv ℝ (Function.uncurry (V₂ i)) qε (δρ i t x, δρ (cycNext i) t x) =
            dV₂_1 qε * δρ i t x + dV₂_2 qε * δρ (cycNext i) t x from by
          rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring] at hf
        exact hf.const_mul 2
      have hs_d : HasDerivAt (fun r ↦ (s i t x + r * δs i t x) ^ 2)
          (2 * (s i t x + ε * δs i t x) * δs i t x) ε := by
        have hl : HasDerivAt (fun r ↦ s i t x + r * δs i t x) (δs i t x) ε := by
          simpa using ((hasDerivAt_id ε).mul_const (δs i t x)).const_add (s i t x)
        convert hl.pow 2 using 1; ring
      have hq := (hm_d.div hv₁_d (mul_pos zero_lt_two hv_ok.2.1).ne').add
        (hs_d.div hv₂_d (mul_pos zero_lt_two hv_ok.2.2).ne')
      refine hq.congr_deriv ?_
      dsimp only [G', Function.comp_apply, id_eq]; rw [one_smul, real_inner_smul_left]
      have hv1_ne : V₁ i (ρ i t x + ε * δρ i t x) ≠ 0 := hv_ok.2.1.ne'
      have hv2_ne : V₂ i (ρ i t x + ε * δρ i t x)
          (ρ (cycNext i) t x + ε * δρ (cycNext i) t x) ≠ 0 := hv_ok.2.2.ne'
      field_simp; ring
    have hmain := hasDerivAt_spacetimeBoxIntegral_param hε₀ hGc hG'c hGd
    have hG'0_eq : spacetimeBoxIntegral T a b (G' 0) = spacetimeBoxIntegral T a b fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x, δm i t x⟫_ℝ +
          (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x)) * δs i t x -
          ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) := by
      simp only [spacetimeBoxIntegral_def]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦
        setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ ?_
      have hcd2 : ContDiffAt ℝ 1 (Function.uncurry (V₂ i)) (ρ i t x, ρ (cycNext i) t x) :=
        (hV₂ i).contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
          ⟨hρ_pos i t ht x hx, hρ_pos (cycNext i) t ht x hx⟩)
      have h1d : HasDerivAt (fun r ↦ V₂ i r (ρ (cycNext i) t x))
          (dV₂_1 (ρ i t x, ρ (cycNext i) t x)) (ρ i t x) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          ((hcd2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt (ρ i t x)
            ((hasDerivAt_id (ρ i t x)).prodMk (hasDerivAt_const (ρ i t x) (ρ (cycNext i) t x)))
      have h2d : HasDerivAt (fun r ↦ V₂ i (ρ i t x) r)
          (dV₂_2 (ρ i t x, ρ (cycNext i) t x)) (ρ (cycNext i) t x) := by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          ((hcd2.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt (ρ (cycNext i) t x)
            ((hasDerivAt_const (ρ (cycNext i) t x) (ρ i t x)).prodMk
              (hasDerivAt_id (ρ (cycNext i) t x)))
      have hd1 : dV₂_1 (ρ i t x, ρ (cycNext i) t x) =
          deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) := h1d.deriv.symm
      have hd2 : dV₂_2 (ρ i t x, ρ (cycNext i) t x) =
          deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) := h2d.deriv.symm
      simp [G', hd1, hd2]
    rw [← hG'0_eq]; exact hmain
  have hpot_d : HasDerivAt (fun ε : ℝ ↦
        ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x + ε * δρ i t x))
      (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦ deriv (F i) (ρ i t x) * δρ i t x) 0 := by
    have hi (i : Fin N) : ∃ ε₀ > 0, (∀ ε ∈ Set.Icc (-ε₀) ε₀, ContinuousOn (Function.uncurry
        fun t x ↦ F i (ρ i t x + ε * δρ i t x)) K) ∧
        HasDerivAt (fun ε : ℝ ↦ spacetimeBoxIntegral T a b fun t x ↦
            F i (ρ i t x + ε * δρ i t x))
          (spacetimeBoxIntegral T a b fun t x ↦ deriv (F i) (ρ i t x) * δρ i t x) 0 := by
      let r (q : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := ρ i q.2.1 q.2.2 + q.1 * δρ i q.2.1 q.2.2
      have hcr : Continuous r := ((hρ i).continuous.comp continuous_snd).add
        (continuous_fst.mul ((hδρ i).comp continuous_snd))
      let Ωp : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := {q | 0 < r q}
      have hsub : ({0} : Set ℝ) ×ˢ K ⊆ Ωp := fun q hq ↦ by
        rcases hq with ⟨h0, ht, hx⟩
        simpa [Ωp, r, Set.mem_singleton_iff.mp h0] using hρ_pos i q.2.1 ht q.2.2 hx
      rcases (isCompact_singleton.prod hK).exists_thickening_subset_open
        (isOpen_Ioi.preimage hcr) hsub with ⟨δ, hδ, hth⟩
      let ε₀ := δ / 2; have hε₀ : 0 < ε₀ := half_pos hδ
      have hmem {ε : ℝ} (hε : ε ∈ Set.Icc (-ε₀) ε₀) {p : ℝ × EuclideanSpace ℝ (Fin d)}
          (hp : p ∈ K) : 0 < r (ε, p) := by
        refine hth (Metric.mem_thickening_iff.mpr ⟨(0, p), ⟨rfl, hp⟩, ?_⟩)
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_le.mpr hε) (half_lt_self hδ)
      let S := Set.Icc (-ε₀) ε₀ ×ˢ K
      let Gf (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)) := F i (ρ i t x + ε * δρ i t x)
      let Gf' (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
        deriv (F i) (ρ i t x + ε * δρ i t x) * δρ i t x
      have hcG : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ Gf q.1 q.2.1 q.2.2) S :=
        (hF i).continuousOn.comp hcr.continuousOn fun q (hq : q ∈ S) ↦ hmem hq.1 hq.2
      have hcG' : ContinuousOn
          (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ Gf' q.1 q.2.1 q.2.2) S :=
        ((continuousOn_deriv_of_contDiffOn isOpen_Ioi (hF i)).comp hcr.continuousOn
          fun q (hq : q ∈ S) ↦ hmem hq.1 hq.2).mul
          ((hδρ i).comp continuous_snd).continuousOn
      have hmain := hasDerivAt_spacetimeBoxIntegral_param (G := Gf) (G' := Gf') hε₀ hcG hcG'
        (fun t ht x hx ε hε ↦ by
          have hat := (hF i).contDiffAt
            (isOpen_Ioi.mem_nhds (hmem (Set.Ioo_subset_Icc_self hε) (p := (t, x)) ⟨ht, hx⟩))
          have hr_d : HasDerivAt (fun ε' ↦ ρ i t x + ε' * δρ i t x) (δρ i t x) ε :=
            (((hasDerivAt_id ε).mul_const (δρ i t x)).const_add (ρ i t x)).congr_deriv
              (one_mul _)
          exact ((hat.differentiableAt one_ne_zero).hasDerivAt).comp ε hr_d)
      refine ⟨ε₀, hε₀, fun ε hε ↦ hcG.comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp ↦ ⟨hε, hp⟩, hmain.congr_deriv (by simp only [Gf', zero_mul, add_zero])⟩
    choose ε₀ hε₀ hc_pot hd_pot using hi
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hd_pot i
    have hev : ∀ᶠ ε in nhds (0 : ℝ),
        (∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x + ε * δρ i t x)) =
          (∑ i : Fin N, fun ε ↦ spacetimeBoxIntegral T a b fun t x ↦
            F i (ρ i t x + ε * δρ i t x)) ε := by
      have h_all : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin N, ε ∈ Set.Icc (-ε₀ i) (ε₀ i) := by
        rw [Filter.eventually_all]; intro i
        exact Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [hε₀ i]) (hε₀ i))
          fun _ h ↦ Set.Ioo_subset_Icc_self h
      filter_upwards [h_all] with ε hε
      simp only [Finset.sum_apply, spacetimeBoxIntegral_def]
      exact integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hc_pot i ε (hε i))
    exact hsum.congr_of_eventuallyEq hev
  have hpair_d (i : Fin N) : HasDerivAt (fun ε : ℝ ↦ spacetimeBoxIntegral T a b fun t x ↦
        (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
          ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
          (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2)
      ((spacetimeBoxIntegral T a b fun t x ↦
          deriv (fun τ ↦ φ i τ x) t * δρ i t x + ⟪euclidGrad (φ i t) x, δm i t x⟫_ℝ +
            cycDiff (fun j ↦ φ j t x) i * δs i t x) +
        spacetimeBoxIntegral T a b fun t x ↦
          ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp δφ i t x).2.2) 0 := by
    let P₀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      ρ i t x * deriv (fun τ ↦ φ i τ x) t + ⟪m i t x, euclidGrad (φ i t) x⟫_ℝ +
        s i t x * cycDiff (fun j ↦ φ j t x) i
    let P₁a (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      deriv (fun τ ↦ φ i τ x) t * δρ i t x + ⟪euclidGrad (φ i t) x, δm i t x⟫_ℝ +
        cycDiff (fun j ↦ φ j t x) i * δs i t x
    let P₁b (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ +
        s i t x * cycDiff (fun j ↦ δφ j t x) i
    let P₂ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
      δρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪δm i t x, euclidGrad (δφ i t) x⟫_ℝ +
        δs i t x * cycDiff (fun j ↦ δφ j t x) i
    have hc_cd (ψ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (hψ : ∀ j, ContDiff ℝ 1 (Function.uncurry (ψ j))) :
        Continuous (Function.uncurry fun t x ↦ cycDiff (fun j ↦ ψ j t x) i) :=
      (show (Function.uncurry fun t x ↦ cycDiff (fun j ↦ ψ j t x) i) =
        fun p ↦ ψ i p.1 p.2 - ψ (cycNext i) p.1 p.2 from by ext ⟨t, x⟩; simp) ▸
          (hψ i).continuous.sub (hψ (cycNext i)).continuous
    have hcP₀ : Continuous (Function.uncurry P₀) :=
      (((hρ i).continuous.mul (cont_uncurry_dt (hφ i))).add
        (Continuous.inner (𝕜 := ℝ) (hm i).continuous (cont_uncurry_grad (hφ i)))).add
        ((hs i).mul (hc_cd φ hφ))
    have hcP₁a : Continuous (Function.uncurry P₁a) :=
      (((cont_uncurry_dt (hφ i)).mul (hδρ i)).add
        (Continuous.inner (𝕜 := ℝ) (cont_uncurry_grad (hφ i)) (hδm i))).add
        ((hc_cd φ hφ).mul (hδs i))
    have hcP₁b : Continuous (Function.uncurry P₁b) :=
      (((hρ i).continuous.mul (cont_uncurry_dt (hδφ i))).add
        (Continuous.inner (𝕜 := ℝ) (hm i).continuous (cont_uncurry_grad (hδφ i)))).add
        ((hs i).mul (hc_cd δφ hδφ))
    have hcP₂ : Continuous (Function.uncurry P₂) :=
      (((hδρ i).mul (cont_uncurry_dt (hδφ i))).add
        (Continuous.inner (𝕜 := ℝ) (hδm i) (cont_uncurry_grad (hδφ i)))).add
        ((hδs i).mul (hc_cd δφ hδφ))
    have hpoly (ε : ℝ) : (spacetimeBoxIntegral T a b fun t x ↦
        (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
          ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
          (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2) =
        spacetimeBoxIntegral T a b P₀ +
          ε * (spacetimeBoxIntegral T a b P₁a + spacetimeBoxIntegral T a b P₁b) +
          ε ^ 2 * spacetimeBoxIntegral T a b P₂ := by
      have hpt : (fun t x ↦
          (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
            ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
            (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2) =
          fun t x ↦ (P₀ t x + ε * (P₁a t x + P₁b t x)) + ε ^ 2 * P₂ t x := by
        ext t x
        have hdt : (mfcDualOp (φ + ε • δφ) i t x).1 =
            deriv (fun τ ↦ φ i τ x) t + ε * deriv (fun τ ↦ δφ i τ x) t := by
          rw [mfcDualOp_apply]
          exact ((((hφ i).comp (contDiff_id.prodMk
            (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ x)))).differentiable one_ne_zero t
            |>.hasDerivAt).add ((((hδφ i).comp (contDiff_id.prodMk
              (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ x)))).differentiable
              one_ne_zero t).hasDerivAt.const_mul ε)).deriv
        have hgr : (mfcDualOp (φ + ε • δφ) i t x).2.1 =
            euclidGrad (φ i t) x + ε • euclidGrad (δφ i t) x := by
          rw [mfcDualOp_apply]; change euclidGrad (fun y ↦ φ i t y + ε * δφ i t y) x = _
          have hφx : DifferentiableAt ℝ (φ i t) x := ((hφ i).comp ((contDiff_const :
              ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk
              contDiff_id)).differentiable one_ne_zero x
          have hδφx : DifferentiableAt ℝ (δφ i t) x := ((hδφ i).comp ((contDiff_const :
              ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk
              contDiff_id)).differentiable one_ne_zero x
          rw [euclidGrad_add hφx (hδφx.const_mul ε), euclidGrad_smul_const]
        have hcd : (mfcDualOp (φ + ε • δφ) i t x).2.2 =
            cycDiff (fun j ↦ φ j t x) i + ε * cycDiff (fun j ↦ δφ j t x) i := by
          simp [mfcDualOp_apply, cycDiff_apply]; ring
        rw [hdt, hgr, hcd]; dsimp only [P₀, P₁a, P₁b, P₂]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm (δm i t x) (euclidGrad (φ i t) x)]; ring
      have hc1 : ContinuousOn (Function.uncurry fun t x ↦ ε * (P₁a t x + P₁b t x)) K :=
        (continuousOn_const (c := ε)).mul (hcP₁a.add hcP₁b).continuousOn
      have hc2 : ContinuousOn (Function.uncurry fun t x ↦ ε ^ 2 * P₂ t x) K :=
        (continuousOn_const (c := ε ^ 2)).mul hcP₂.continuousOn
      rw [hpt, spacetimeBoxIntegral_add ((intOn_stBox hcP₀.continuousOn).add (intOn_stBox hc1))
          (intOn_stBox hc2),
        spacetimeBoxIntegral_add (intOn_stBox hcP₀.continuousOn) (intOn_stBox hc1),
        spacetimeBoxIntegral_const_mul, spacetimeBoxIntegral_const_mul,
        spacetimeBoxIntegral_add (intOn_stBox hcP₁a.continuousOn) (intOn_stBox hcP₁b.continuousOn)]
    simp_rw [hpoly]
    have hd_poly := (((hasDerivAt_const (0 : ℝ) (spacetimeBoxIntegral T a b P₀)).fun_add
      ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_const 0
        (spacetimeBoxIntegral T a b P₁a + spacetimeBoxIntegral T a b P₁b)))).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_mul (hasDerivAt_const 0
        (spacetimeBoxIntegral T a b P₂))))
    refine hd_poly.congr_deriv ?_
    simp only [P₁a, P₁b, mfcDualOp_apply, id_eq, zero_mul, mul_zero, add_zero, zero_add,
      Nat.add_one_sub_one, pow_one, mul_one, one_mul]
  have hslice_d : HasDerivAt (fun ε : ℝ ↦
        sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0))
      (sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x) +
        sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) -
        ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0)) 0 := by
    have hφT : ContinuousOn (fun x ↦ ∑ i : Fin N, φ i T x) (boxDomain a b) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hδφT : ContinuousOn (fun x ↦ ∑ i : Fin N, δφ i T x) (boxDomain a b) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hδφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hint_b {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (boxDomain a b))
        (hh : ContinuousOn h (boxDomain a b)) : IntegrableOn (fun x ↦ g x * h x) (boxDomain a b) :=
      (hg.mul hh).integrableOn_compact (isCompact_boxDomain a b)
    have hexp (ε : ℝ) :
        sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) -
          (∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0)) =
        (sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, φ i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (φ i 0)) +
        ε * (sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x) +
          sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0)) +
        ε ^ 2 * sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, δφ i T x) := by
      have hsum_eq : (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) =
          fun x ↦ (∑ i : Fin N, φ i T x) + ε * ∑ i : Fin N, δφ i T x := by
        ext x; simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsum_eq]
      change sliceBoxPairing a b (fun x ↦ ϱ x + ε * δϱ x)
          (fun x ↦ (∑ i : Fin N, φ i T x) + ε * ∑ i : Fin N, δφ i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0) = _
      have hε_δϱ : ContinuousOn (fun x ↦ ε * δϱ x) (boxDomain a b) := continuousOn_const.mul hδϱ
      have hε_δφT : ContinuousOn (fun x ↦ ε * ∑ i : Fin N, δφ i T x) (boxDomain a b) :=
        continuousOn_const.mul hδφT
      have hT_comb : ContinuousOn (fun x ↦ (∑ i : Fin N, φ i T x) + ε * ∑ i : Fin N, δφ i T x)
          (boxDomain a b) := hφT.add hε_δφT
      rw [sliceBoxPairing_add_left (hint_b hϱ hT_comb) (hint_b hε_δϱ hT_comb),
        sliceBoxPairing_add_right (hint_b hϱ hφT) (hint_b hϱ hε_δφT),
        sliceBoxPairing_add_right (hint_b hε_δϱ hφT) (hint_b hε_δϱ hε_δφT),
        sliceBoxPairing_const_mul_right, sliceBoxPairing_const_mul_left,
        sliceBoxPairing_const_mul_left, sliceBoxPairing_const_mul_right]
      have hs0 (i : Fin N) : sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0) =
          sliceBoxPairing a b (ρ₀ i) (φ i 0) + ε * sliceBoxPairing a b (ρ₀ i) (δφ i 0) := by
        change sliceBoxPairing a b (ρ₀ i) (fun x ↦ φ i 0 x + ε * δφ i 0 x) = _
        have hcφ0 : ContinuousOn (fun x ↦ φ i 0 x) (boxDomain a b) :=
          ((hφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hcδφ0 : ContinuousOn (fun x ↦ ε * δφ i 0 x) (boxDomain a b) :=
          continuousOn_const.mul
            ((hδφ i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        rw [sliceBoxPairing_add_right (hint_b (hρ₀ i) hcφ0) (hint_b (hρ₀ i) hcδφ0),
          sliceBoxPairing_const_mul_right]
      simp_rw [hs0, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp_rw [hexp]
    refine ((((hasDerivAt_const (0 : ℝ) _).fun_add
      ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_const 0 _))).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_mul (hasDerivAt_const 0 _)))).congr_deriv ?_
    simp
  have hfull : (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
      (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ)) =
      fun ε ↦ ((∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ‖m i t x + ε • δm i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * δρ i t x)) +
            (s i t x + ε * δs i t x) ^ 2 /
              (2 * V₂ i (ρ i t x + ε * δρ i t x)
                (ρ (cycNext i) t x + ε * δρ (cycNext i) t x))) -
        ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x + ε * δρ i t x)) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
            ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
            (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2) +
        (sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0)) := by
    ext ε; rw [mfcLagrangianBox_def, mfcActionBox_def]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfull]
  have hcomb_d := (((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hkin_d i).sub hpot_d).sub
    (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hpair_d i) |>.add hslice_d)
  have hcomb_fn :
      ((((∑ i : Fin N, fun ε : ℝ ↦ spacetimeBoxIntegral T a b fun t x ↦
            ‖m i t x + ε • δm i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * δρ i t x)) +
              (s i t x + ε * δs i t x) ^ 2 /
                (2 * V₂ i (ρ i t x + ε * δρ i t x)
                  (ρ (cycNext i) t x + ε * δρ (cycNext i) t x))) -
          fun ε : ℝ ↦
            ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b,
              F i (ρ i t x + ε * δρ i t x)) -
        ∑ i : Fin N, fun ε : ℝ ↦ spacetimeBoxIntegral T a b fun t x ↦
          (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
            ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
            (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2) +
        fun ε : ℝ ↦
          sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) -
            ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0)) =
      fun ε ↦ ((∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ‖m i t x + ε • δm i t x‖ ^ 2 / (2 * V₁ i (ρ i t x + ε * δρ i t x)) +
            (s i t x + ε * δs i t x) ^ 2 /
              (2 * V₂ i (ρ i t x + ε * δρ i t x)
                (ρ (cycNext i) t x + ε * δρ (cycNext i) t x))) -
        ∫ t in Set.Icc 0 T, ∑ i : Fin N, ∫ x in boxDomain a b, F i (ρ i t x + ε * δρ i t x)) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          (ρ i t x + ε * δρ i t x) * (mfcDualOp (φ + ε • δφ) i t x).1 +
            ⟪m i t x + ε • δm i t x, (mfcDualOp (φ + ε • δφ) i t x).2.1⟫_ℝ +
            (s i t x + ε * δs i t x) * (mfcDualOp (φ + ε • δφ) i t x).2.2) +
        (sliceBoxPairing a b (ϱ + ε • δϱ) (fun x ↦ ∑ i : Fin N, (φ + ε • δφ) i T x) -
          ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) ((φ + ε • δφ) i 0)) := by
    ext ε; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  rw [← hcomb_fn]
  refine hcomb_d.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hmerge (i : Fin N) :
      (spacetimeBoxIntegral T a b fun t x ↦
          ⟪(V₁ i (ρ i t x))⁻¹ • m i t x, δm i t x⟫_ℝ +
            (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x)) * δs i t x -
            ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x)) -
        (spacetimeBoxIntegral T a b fun t x ↦
          deriv (fun τ ↦ φ i τ x) t * δρ i t x + ⟪euclidGrad (φ i t) x, δm i t x⟫_ℝ +
            cycDiff (fun j ↦ φ j t x) i * δs i t x) =
      spacetimeBoxIntegral T a b fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x - euclidGrad (φ i t) x, δm i t x⟫_ℝ +
        (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) - cycDiff (fun j ↦ φ j t x) i) * δs i t x +
        (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x) := by
    have hc_cd : Continuous (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) i) :=
      (show (Function.uncurry fun t x ↦ cycDiff (fun j ↦ φ j t x) i) =
        fun p ↦ φ i p.1 p.2 - φ (cycNext i) p.1 p.2 from by ext ⟨t, x⟩; simp) ▸
          (hφ i).continuous.sub (hφ (cycNext i)).continuous
    have hv₁c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ i (ρ i p.1 p.2)) K :=
      (hV₁ i).continuousOn.comp (hρ i).continuous.continuousOn fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2
    have hv₂c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        V₂ i (ρ i p.1 p.2) (ρ (cycNext i) p.1 p.2)) K :=
      (hV₂ i).continuousOn.comp ((hρ i).continuous.prodMk (hρ (cycNext i)).continuous).continuousOn
        fun p hp ↦ ⟨hρ_pos i p.1 hp.1 p.2 hp.2, hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2⟩
    have hd₁_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun r ↦ V₂ i r (ρ (cycNext i) p.1 p.2)) (ρ i p.1 p.2)) K :=
      continuousOn_V2_partial_fst (hV₂ i) (hρ i).continuous.continuousOn
        (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
        (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
    have hd₂_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun r ↦ V₂ i (ρ i p.1 p.2) r) (ρ (cycNext i) p.1 p.2)) K :=
      continuousOn_V2_partial_snd (hV₂ i) (hρ i).continuous.continuousOn
        (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
        (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
    have hdV₁_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (V₁ i) (ρ i p.1 p.2)) K :=
      (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hV₁ i)).comp (hρ i).continuous.continuousOn
        fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2
    have hcA : ContinuousOn (Function.uncurry fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x, δm i t x⟫_ℝ +
          (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x)) * δs i t x -
          ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x)) K :=
      (((ContinuousOn.inner ((hv₁c.inv₀ fun p hp ↦ (hV₁p i p.1 hp.1 p.2 hp.2).ne').smul
          (hm i).continuous.continuousOn) (hδm i).continuousOn).add
        (((hs i).continuousOn.div hv₂c fun p hp ↦ (hV₂p i p.1 hp.1 p.2 hp.2).ne').mul
          (hδs i).continuousOn)).sub
        (((((hm i).continuous.norm.pow 2).continuousOn.div
          (continuousOn_const.mul (hv₁c.pow 2)) fun p hp ↦
            (mul_pos zero_lt_two (sq_pos_of_pos (hV₁p i p.1 hp.1 p.2 hp.2))).ne').mul
          hdV₁_c).mul (hδρ i).continuousOn)).sub
        ((((hs i).pow 2).continuousOn.div (continuousOn_const.mul (hv₂c.pow 2)) fun p hp ↦
          (mul_pos zero_lt_two (sq_pos_of_pos (hV₂p i p.1 hp.1 p.2 hp.2))).ne').mul
          ((hd₁_c.mul (hδρ i).continuousOn).add
            (hd₂_c.mul (hδρ (cycNext i)).continuousOn)))
    have hcB : Continuous (Function.uncurry fun t x ↦
        deriv (fun τ ↦ φ i τ x) t * δρ i t x + ⟪euclidGrad (φ i t) x, δm i t x⟫_ℝ +
          cycDiff (fun j ↦ φ j t x) i * δs i t x) :=
      (((cont_uncurry_dt (hφ i)).mul (hδρ i)).add
        (Continuous.inner (𝕜 := ℝ) (cont_uncurry_grad (hφ i)) (hδm i))).add
        (hc_cd.mul (hδs i))
    rw [← spacetimeBoxIntegral_sub (intOn_stBox hcA) (intOn_stBox hcB.continuousOn)]
    congr 1; ext t x; rw [inner_sub_left]; ring
  have hdiff :
      (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ⟪(V₁ i (ρ i t x))⁻¹ • m i t x, δm i t x⟫_ℝ +
            (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x)) * δs i t x -
            ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x)) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          deriv (fun τ ↦ φ i τ x) t * δρ i t x + ⟪euclidGrad (φ i t) x, δm i t x⟫_ℝ +
            cycDiff (fun j ↦ φ j t x) i * δs i t x) =
      ∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x - euclidGrad (φ i t) x, δm i t x⟫_ℝ +
        (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) - cycDiff (fun j ↦ φ j t x) i) * δs i t x +
        (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hmerge i
  linarith [hdiff]

private lemma eventually_pos_on_compact {Y : Type*} [TopologicalSpace Y] {L : Set Y}
    (hL : IsCompact L) {u δu : Y → ℝ} (huc : ContinuousOn u L) (hδuc : ContinuousOn δu L)
    (hup : ∀ y ∈ L, 0 < u y) : ∀ᶠ ε : ℝ in nhds 0, ∀ y ∈ L, 0 < u y + ε * δu y := by
  by_cases hLe : L = ∅
  · exact Filter.Eventually.of_forall fun _ y hy ↦ False.elim (Set.notMem_empty y (hLe ▸ hy))
  rcases hL.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hLe) huc with ⟨y₀, hy₀, hmin⟩
  rcases hL.exists_bound_of_continuousOn hδuc with ⟨M, hM⟩
  let η := (u y₀ / 2) / (max M 1)
  have hη : 0 < η := div_pos (half_pos (hup y₀ hy₀)) (by positivity)
  refine Filter.eventually_of_mem
    (Ioo_mem_nhds (a := -η) (b := η) (neg_lt_zero.mpr hη) hη) fun ε hε y hy ↦ ?_
  have hb : |ε * δu y| < u y₀ / 2 := by
    rw [abs_mul]
    calc |ε| * |δu y| ≤ |ε| * max M 1 := mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)) (abs_nonneg _)
      _ < η * max M 1 := mul_lt_mul_of_pos_right (abs_lt.mpr hε) (by positivity)
      _ = u y₀ / 2 := div_mul_cancel₀ _ (by positivity)
  have hle : u y₀ ≤ u y := hmin hy
  linarith [hle, (abs_lt.mp hb).1, hup y₀ hy₀]

/-- **Interior Saddle Point Implies Critical Point**: any `C¹` saddle point `(ρ, m, s, ϱ, φ)` of
`mfcLagrangianBox` on the cone of `C¹` positive-density primal tuples and `C¹` multipliers is a
first-order critical point (`IsLagrangianCriticalPointBox`). -/
theorem isLagrangianCriticalPointBox_of_isSaddlePointOn {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0))
    (hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0))
    {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, ContDiff ℝ 1 (Function.uncurry (s i)))
    (hϱ : ContDiff ℝ 1 ϱ) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hϱ_pos : ∀ x ∈ boxDomain a b, 0 < ϱ x)
    (hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r) (hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂)
    (hsaddle : IsSaddlePointOn
      {q : (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (EuclideanSpace ℝ (Fin d) → ℝ) |
        (∀ i, ContDiff ℝ 1 (Function.uncurry (q.1 i))) ∧
        (∀ i, ContDiff ℝ 1 (Function.uncurry (q.2.1 i))) ∧
        (∀ i, ContDiff ℝ 1 (Function.uncurry (q.2.2.1 i))) ∧ ContDiff ℝ 1 q.2.2.2 ∧
        (∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < q.1 i t x) ∧
        (∀ x ∈ boxDomain a b, 0 < q.2.2.2 x)}
      {ψ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ | ∀ i, ContDiff ℝ 1 (Function.uncurry (ψ i))}
      (fun q ψ ↦ mfcLagrangianBox (d := d) (N := N) T a b V₁ V₂ F ρ₀
        q.1 q.2.1 q.2.2.1 q.2.2.2 ψ) (ρ, m, s, ϱ) φ) :
    IsLagrangianCriticalPointBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ := by
  intro δρ δm δs δϱ δφ hδρ hδm hδs hδϱ hδφ
  let K := Set.Icc 0 T ×ˢ boxDomain a b
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_boxDomain a b)
  have hprim_d := hasDerivAt_mfcLagrangianBox_variation hV₁ hV₂ hF hρ₀ hρ hm
    (fun i ↦ (hs i).continuous) hϱ.continuous.continuousOn hφ hρ_pos
    (fun i t ht x hx ↦ hV₁p i _ (hρ_pos i t ht x hx))
    (fun i t ht x hx ↦ hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx))
    (fun i ↦ (hδρ i).continuous) (fun i ↦ (hδm i).continuous) (fun i ↦ (hδs i).continuous)
    hδϱ.continuous.continuousOn (δφ := fun _ _ _ ↦ (0 : ℝ)) (fun _ ↦ contDiff_const)
  have hdual_d := hasDerivAt_mfcLagrangianBox_variation hV₁ hV₂ hF hρ₀ hρ hm
    (fun i ↦ (hs i).continuous) hϱ.continuous.continuousOn hφ hρ_pos
    (fun i t ht x hx ↦ hV₁p i _ (hρ_pos i t ht x hx))
    (fun i t ht x hx ↦ hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx))
    (δρ := fun _ _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const)
    (δm := fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ ↦ continuous_const)
    (δs := fun _ _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const)
    (δϱ := fun _ ↦ (0 : ℝ)) continuousOn_const hδφ
  have hprim_loc : IsLocalMin (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
      (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) φ) 0 := by
    have hev_ρ : ∀ᶠ ε : ℝ in nhds 0, ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b,
        0 < ρ i t x + ε * δρ i t x := by
      rw [Filter.eventually_all]; intro i
      filter_upwards [eventually_pos_on_compact hK (hρ i).continuous.continuousOn
        (hδρ i).continuous.continuousOn
        fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2] with ε hε t ht x hx using hε (t, x) ⟨ht, hx⟩
    have hev_ϱ := eventually_pos_on_compact (isCompact_boxDomain a b) hϱ.continuous.continuousOn
      hδϱ.continuous.continuousOn hϱ_pos
    have hev : ∀ᶠ ε : ℝ in nhds 0,
        mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ ≤
          mfcLagrangianBox T a b V₁ V₂ F ρ₀
            (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) φ := by
      filter_upwards [hev_ρ, hev_ϱ] with ε hε_ρ hε_ϱ
      exact hsaddle (ρ + ε • δρ, m + ε • δm, s + ε • δs, ϱ + ε • δϱ)
        ⟨fun i ↦ (hρ i).add ((hδρ i).const_smul ε),
         fun i ↦ (hm i).add ((hδm i).const_smul ε),
         fun i ↦ (hs i).add ((hδs i).const_smul ε),
         hϱ.add (hδϱ.const_smul ε), hε_ρ, hε_ϱ⟩ φ hφ
    simpa only [IsLocalMin, IsMinFilter, zero_smul, add_zero] using hev
  have hdual_loc : IsLocalMax (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
      ρ m s ϱ (φ + ε • δφ)) 0 := by
    have hev : ∀ᶠ ε : ℝ in nhds 0,
        mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ (φ + ε • δφ) ≤
          mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ :=
      Filter.Eventually.of_forall fun ε ↦
        hsaddle (ρ, m, s, ϱ) ⟨hρ, hm, hs, hϱ, hρ_pos, hϱ_pos⟩ (φ + ε • δφ)
          fun i ↦ (hφ i).add ((hδφ i).const_smul ε)
    simpa only [IsLocalMax, IsMaxFilter, zero_smul, add_zero] using hev
  have hprim_eq : (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀ (ρ + ε • δρ) (m + ε • δm)
      (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • fun _ _ _ ↦ (0 : ℝ))) =
      fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀ (ρ + ε • δρ) (m + ε • δm)
        (s + ε • δs) (ϱ + ε • δϱ) φ := by
    ext ε; rw [show φ + ε • (fun _ _ _ ↦ (0 : ℝ)) = φ from by ext; simp]
  have hdual_eq : (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
      (ρ + ε • fun _ _ _ ↦ (0 : ℝ)) (m + ε • fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (s + ε • fun _ _ _ ↦ (0 : ℝ)) (ϱ + ε • fun _ ↦ (0 : ℝ)) (φ + ε • δφ)) =
      fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀ ρ m s ϱ (φ + ε • δφ) := by
    ext ε
    rw [show ρ + ε • (fun _ _ _ ↦ (0 : ℝ)) = ρ from by ext; simp,
      show m + ε • (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) = m from by ext; simp,
      show s + ε • (fun _ _ _ ↦ (0 : ℝ)) = s from by ext; simp,
      show ϱ + ε • (fun _ ↦ (0 : ℝ)) = ϱ from by ext; simp]
  have hp0 := hprim_loc.hasDerivAt_eq_zero (hprim_eq ▸ hprim_d)
  have hd0 := hdual_loc.hasDerivAt_eq_zero (hdual_eq ▸ hdual_d)
  have hfull := hasDerivAt_mfcLagrangianBox_variation hV₁ hV₂ hF hρ₀ hρ hm
    (fun i ↦ (hs i).continuous) hϱ.continuous.continuousOn hφ hρ_pos
    (fun i t ht x hx ↦ hV₁p i _ (hρ_pos i t ht x hx))
    (fun i t ht x hx ↦ hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx))
    (fun i ↦ (hδρ i).continuous) (fun i ↦ (hδm i).continuous) (fun i ↦ (hδs i).continuous)
    hδϱ.continuous.continuousOn hδφ
  have hpair_zero : (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
          s i t x * (mfcDualOp δφ i t x).2.2) -
      sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) +
      ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0) = 0 := by
    simp only [spacetimeBoxIntegral_def, sliceBoxPairing_def, mul_zero,
      inner_zero_right, cycDiff_apply, zero_mul, add_zero, sub_self,
      integral_zero, Finset.sum_const_zero] at hd0 ⊢
    linarith
  have hzero_op (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      mfcDualOp (fun _ _ _ ↦ (0 : ℝ)) i t x = (0, 0, 0) := by
    simp [mfcDualOp_apply]
  simp only [hzero_op, mul_zero, inner_zero_right, add_zero, spacetimeBoxIntegral_def,
    sliceBoxPairing_def, integral_zero, Finset.sum_const_zero, sub_zero] at hp0
  refine hfull.congr_deriv ?_
  have hpart1 : (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b,
      ⟪(V₁ i (ρ i t x))⁻¹ • m i t x - euclidGrad (φ i t) x, δm i t x⟫_ℝ +
        (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) - cycDiff (fun j ↦ φ j t x) i) * δs i t x +
        (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x)) -
      (∑ i : Fin N, ∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, deriv (F i) (ρ i t x) * δρ i t x) +
      ∫ x in boxDomain a b, δϱ x * ∑ i : Fin N, φ i T x = 0 := hp0
  simp only [spacetimeBoxIntegral_def, sliceBoxPairing_def] at hpair_zero ⊢
  linarith

end Papers.arxiv_2404_01586
end
end
