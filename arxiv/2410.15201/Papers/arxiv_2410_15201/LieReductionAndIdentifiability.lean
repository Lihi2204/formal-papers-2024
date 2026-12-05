module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyue Wang, Anthony Bloch, "Learning
   Nonholonomic Dynamics with Constraint Discovery", arXiv:2410.15201 (v1),
   https://arxiv.org/abs/2410.15201. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15201.EhresmannAndConstraints
public import Papers.arxiv_2410_15201.HamelFormalism
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Distribution
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Left-Invariant Reduction, Adapted Frames, and Connection Identifiability

This module formalizes Section 3.3 (`sec:reduction`), Section 4 (`sec:learning-nhc`), and
Appendix B (`app:proof`) of Baiyue Wang and Anthony Bloch, *Learning Nonholonomic Dynamics with
Constraint Discovery* (`arXiv:2410.15201`):

* Left-invariant vector fields `leftPushforwardVec I ξ g = L_g^* ξ` on a Lie group `G`, the
  Maurer–Cartan pullback identity `TauCeti.leftMaurerCartanEval (leftPushforwardVec I ξ) g = ξ`,
  vertical Lie algebra frames `lieVerticalFrame I e a g` (`eq:u_sigma`), and reduction of a
  left-invariant Lagrangian `L(r, g, ṙ, L_g^* ξ) = L(r, 1, ṙ, ξ)` (`main.tex:204, 246`).
* Adapted coordinate moving frames `adaptedFrameMatrix ψ_G 𝒜 q` on `(ιr ⊕ ιg) → ℝ`
  (`eq:u_alpha`, `eq:u_sigma`), invertibility when `ψ_G` is invertible, and the quasi-velocity
  decomposition `q̇ = ṙ^α u_α + Ω^a u_{σ+a} = ṙ^α ∂_{r^α} + ξ^a u_{σ+a}` with
  `Ω = ξ + 𝒜(q) ṙ` (`main.tex:204`).
* Coadjoint Lie-bracket pairing `coadjointBracketPair`, instantiation of Hamel's equations
  (`hamel_of_eulerLagrange`) for `adaptedFrameMatrix ψ_G 𝒜`, and reduction of the horizontal
  Hamel equations (`i = Sum.inl α`) under the nonholonomic constraint `Ω = 0` (`ξ = -𝒜(q) ṙ`) to
  an unconstrained ODE (`main.tex:74, 215, 255`).
* The Neural ODE discrete trajectory momentum loss `trajectoryMomentumLoss` (`eq:loss`,
  `main.tex:258`), non-negativity, and zero-loss characterization.
* Four sharp repaired identifiability theorems for `thm:uniqueA` (`main.tex:262-265`) and
  Appendix B (`appendices.tex:40-95`)—noting that unconditional uniqueness without non-degeneracy
  assumptions fails for constant connection perturbations `δ`:
  1. `hamel_rhs_uniquely_determined_by_connection`: given `(L, ψ_G)` and `𝒜`, the adapted frame,
     structure coefficients, quasi-momenta, and Hamel right-hand side are uniquely determined
     functions of `(q, ṙ, Ω)` (and depend only on the germ of `𝒜` at `q`).
  2. `connection_unique_of_directionalDeriv_eq`: equality of horizontal directional derivatives
     `u_α[f_k](q) = u'_α[f_k](q)` across a family of observables `{f_k}_{k : κ}` whose
     vertical directional derivatives `{u_{σ+a}[f_k](q)}` have trivial common kernel implies
     `𝒜 q = 𝒜' q`.
  3. `vertical_bracket_perturbation_zero_of_regular`: if `b_{σ+a, α} * p_{σ+a} * v_{σ+a} = 0` with
     `p_{σ+a} ≠ 0` and `v_{σ+a} ≠ 0`, then `b_{σ+a, α} = 0` (`appendices.tex:85-92`).
  4. `connection_unique_of_spanning_trajectories`: if `r` trajectories at `q` have invertible
     base-velocity matrix and lie in `ker (connectionBlockMatrix (𝒜 q))` and
     `ker (connectionBlockMatrix (𝒜' q))`, then `𝒜' q = 𝒜 q` (`prop:Ahor` (3), `main.tex:337`).

## Main declarations

* `Papers.«arxiv-2410.15201».leftPushforwardVec`,
  `Papers.«arxiv-2410.15201».lieVerticalFrame`: left-invariant vector fields (`eq:u_sigma`).
* `Papers.«arxiv-2410.15201».IsLeftInvariantLagrangian`,
  `Papers.«arxiv-2410.15201».isLeftInvariantLagrangian_reduce`: Lagrangian reduction to `𝔤`.
* `Papers.«arxiv-2410.15201».adaptedFrameMatrix`: adapted frame `[[I_r, 0], [-ψ_G 𝒜, ψ_G]]`.
* `Papers.«arxiv-2410.15201».coadjointBracketPair`,
  `Papers.«arxiv-2410.15201».horizontal_hamel_of_nonholonomic_constraint`: horizontal Hamel ODE.
* `Papers.«arxiv-2410.15201».trajectoryMomentumLoss`: Neural ODE trajectory momentum loss.
* `Papers.«arxiv-2410.15201».hamel_rhs_uniquely_determined_by_connection`,
  `Papers.«arxiv-2410.15201».connection_unique_of_directionalDeriv_eq`,
  `Papers.«arxiv-2410.15201».vertical_bracket_perturbation_zero_of_regular`,
  `Papers.«arxiv-2410.15201».connection_unique_of_spanning_trajectories`: sharp identifiability.

## Source correspondence

* `main.tex:190-205` (`sec:reduction`, `eq:u_alpha`, `eq:u_sigma`): Lie-algebra reduction.
* `main.tex:213-225` (`eq:hamel`): coadjoint pairing and Hamel dynamics.
* `main.tex:254-266` (`eq:loss`, `thm:uniqueA`): Neural ODE momentum loss and uniqueness.
* `appendices.tex:38-95` (`app:proof`): perturbation analysis of Hamel dynamics.
-/

@[expose] public section

namespace Papers.arxiv_2410_15201

open Bundle ContinuousLinearMap Filter Manifold Matrix Set TauCeti VectorField
open scoped ContDiff LieGroup Manifold Topology

/-! ### Lie Group Left-Invariant Frame and Lagrangian Reduction (`sec:reduction`) -/

section LieReduction

variable {EG HG G : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (I : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- Left-translation pushforward `(dL_g)_1 ξ = L_g^* ξ` of a Lie algebra element
`ξ : GroupLieAlgebra I G` (`appendices.tex:30`, `main.tex:192`). -/
noncomputable def leftPushforwardVec (ξ : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
  mulInvariantVectorField (I := I) ξ g

theorem leftPushforwardVec_def (ξ : GroupLieAlgebra I G) (g : G) :
    leftPushforwardVec I ξ g = mulInvariantVectorField (I := I) ξ g :=
  rfl

/-- At the identity element `1 : G`, `leftPushforwardVec I ξ 1 = ξ`. -/
@[simp]
theorem leftPushforwardVec_one (ξ : GroupLieAlgebra I G) :
    leftPushforwardVec I ξ (1 : G) = ξ :=
  mulInvariantVectorField_one (I := I) ξ

/-- Pulling `leftPushforwardVec I ξ g` back to the identity via `d(L_{g⁻¹})_g` recovers `ξ`
(`main.tex:204`, `ξ = L_{g^{-1}}^* ġ`). -/
theorem mfderiv_inv_mul_leftPushforwardVec [ContMDiffMul I 1 G]
    (ξ : GroupLieAlgebra I G) (g : G) :
    mfderiv I I (g⁻¹ * ·) g (leftPushforwardVec I ξ g) = ξ :=
  TauCeti.mfderiv_inv_mul_mulInvariantVectorField (I := I) ξ g

/-- Evaluating the left Maurer–Cartan form on `leftPushforwardVec I ξ` yields `ξ` identically on
`G`. -/
@[simp]
theorem leftMaurerCartanEval_leftPushforwardVec [ContMDiffMul I 1 G]
    (ξ : GroupLieAlgebra I G) (g : G) :
    TauCeti.leftMaurerCartanEval (leftPushforwardVec I ξ) g = ξ :=
  TauCeti.leftMaurerCartanEval_mulInvariantVectorField (I := I) ξ g

/-- Left translation by `h` intertwines `leftPushforwardVec I ξ` with itself. -/
@[simp]
theorem mfderiv_mul_left_leftPushforwardVec [ContMDiffMul I 1 G]
    (h g : G) (ξ : GroupLieAlgebra I G) :
    mfderiv I I (fun y : G ↦ h * y) g (leftPushforwardVec I ξ g) =
      leftPushforwardVec I ξ (h * g) :=
  mfderiv_mul_left_mulInvariantVectorField (I := I) h g ξ

/-- Vertical frame `u_{σ+a}(g) = L_g^* e_a` generated by a Lie algebra frame
`e : ιg → GroupLieAlgebra I G` (`eq:u_sigma`, `main.tex:200`). -/
noncomputable def lieVerticalFrame {ιg : Type*} (e : ιg → GroupLieAlgebra I G)
    (a : ιg) (g : G) : TangentSpace I g :=
  leftPushforwardVec I (e a) g

theorem lieVerticalFrame_def {ιg : Type*} (e : ιg → GroupLieAlgebra I G)
    (a : ιg) (g : G) :
    lieVerticalFrame I e a g = leftPushforwardVec I (e a) g :=
  rfl

@[simp]
theorem lieVerticalFrame_one {ιg : Type*} (e : ιg → GroupLieAlgebra I G) (a : ιg) :
    lieVerticalFrame I e a (1 : G) = e a :=
  leftPushforwardVec_one I (e a)

@[simp]
theorem leftMaurerCartanEval_lieVerticalFrame [ContMDiffMul I 1 G]
    {ιg : Type*} (e : ιg → GroupLieAlgebra I G) (a : ιg) (g : G) :
    TauCeti.leftMaurerCartanEval (lieVerticalFrame I e a) g = e a :=
  leftMaurerCartanEval_leftPushforwardVec I (e a) g

/-- Each vertical frame vector `lieVerticalFrame I e a g` lies in the left-invariant distribution
generated by any subspace `S` containing `e a`. -/
theorem lieVerticalFrame_mem_mulInvariantDistribution
    {ιg : Type*} {e : ιg → GroupLieAlgebra I G} {S : Submodule ℝ (GroupLieAlgebra I G)}
    {a : ιg} (ha : e a ∈ S) (g : G) :
    lieVerticalFrame I e a g ∈ TauCeti.mulInvariantDistribution S g :=
  TauCeti.mulInvariantVectorField_mem_mulInvariantDistribution ha g

section LagrangianReduction

variable {Er : Type*} [NormedAddCommGroup Er] [NormedSpace ℝ Er]

/-- A Lagrangian `L : (Er × G) × (Er × EG) → ℝ` on `T(Q/G × G)` is **left-invariant** under `G`
if `L ((r, h * g), (dr, (dL_h)_g vg)) = L ((r, g), (dr, vg))` for all `h, g : G`, `r, dr : Er`, and
`vg : TangentSpace I g` (`main.tex:204, 246`). -/
def IsLeftInvariantLagrangian (L : (Er × G) × (Er × EG) → ℝ) : Prop :=
  ∀ (h g : G) (r dr : Er) (vg : TangentSpace I g),
    L ((r, h * g), (dr, mfderiv I I (h * ·) g vg)) = L ((r, g), (dr, vg))

omit [NormedAddCommGroup Er] [NormedSpace ℝ Er] in
/-- Left-invariant Lagrangian reduction (`main.tex:204, 246`): evaluating a left-invariant
Lagrangian on `(r, g, ṙ, L_g^* ξ)` reduces to `(r, 1, ṙ, ξ)` on `(Q/G) × 𝔤`. -/
theorem isLeftInvariantLagrangian_reduce {L : (Er × G) × (Er × EG) → ℝ}
    (hL : IsLeftInvariantLagrangian I L) (r dr : Er) (g : G)
    (ξ : GroupLieAlgebra I G) :
    L ((r, g), (dr, leftPushforwardVec I ξ g)) = L ((r, 1), (dr, ξ)) := by
  have h := hL g 1 r dr ξ
  rwa [mul_one] at h

omit [NormedAddCommGroup Er] [NormedSpace ℝ Er] in
/-- Pulling back any group velocity `vg : TangentSpace I g` via `ξ = (dL_{g⁻¹})_g vg` reduces
`L ((r, g), (dr, vg))` to `L ((r, 1), (dr, ξ))` (`main.tex:246`). -/
theorem isLeftInvariantLagrangian_reduce_tangent [ContMDiffMul I 1 G]
    {L : (Er × G) × (Er × EG) → ℝ}
    (hL : IsLeftInvariantLagrangian I L) (r dr : Er) (g : G)
    (vg : TangentSpace I g) :
    L ((r, g), (dr, vg)) = L ((r, 1), (dr, mfderiv I I (g⁻¹ * ·) g vg)) := by
  conv_lhs =>
    rw [← TauCeti.mulInvariantVectorField_mfderiv_inv_mul (I := I) vg]
  exact isLeftInvariantLagrangian_reduce I hL r dr g _

end LagrangianReduction

end LieReduction

/-! ### Adapted Block Frame and Quasi-Velocity Decomposition (`eq:u_alpha`, `eq:u_sigma`) -/

section AdaptedFrame

variable {ιr ιg : Type*}

/-- Adapted block frame matrix `ψ(r, g) = [[I_r, 0], [-ψ_G(g) 𝒜(r, g), ψ_G(g)]]` on
`(ιr ⊕ ιg) → ℝ`, whose columns are `u_α = ∂_{r^α} - 𝒜^a_α L_g^* e_a` (`eq:u_alpha`) and
`u_{σ+a} = L_g^* e_a` (`eq:u_sigma`) (`main.tex:193-204`). -/
def adaptedFrameMatrix [DecidableEq ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) : Matrix (ιr ⊕ ιg) (ιr ⊕ ιg) ℝ :=
  Matrix.fromBlocks 1 0 (-ψ_G (q ∘ Sum.inr) * 𝒜 q) (ψ_G (q ∘ Sum.inr))

theorem adaptedFrameMatrix_def [DecidableEq ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) :
    adaptedFrameMatrix ψ_G 𝒜 q =
      Matrix.fromBlocks 1 0 (-ψ_G (q ∘ Sum.inr) * 𝒜 q) (ψ_G (q ∘ Sum.inr)) :=
  rfl

/-- Horizontal adapted frame vector field `u_α(q) = ∂/∂r^α - ψ_G(g) (𝒜(q) e_α)`
(`eq:u_alpha`, `main.tex:195`). -/
theorem frameVec_adaptedFrameMatrix_inl [DecidableEq ιr] [Fintype ιg] [Fintype ιr]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (α : ιr) :
    frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α) q =
      Sum.elim (Pi.single α 1) (-(ψ_G (q ∘ Sum.inr) *ᵥ (𝒜 q *ᵥ Pi.single α 1))) := by
  ext (β | b)
  · simp [frameVec_apply, adaptedFrameMatrix_def, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [frameVec_apply, adaptedFrameMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Vertical adapted frame vector field `u_{σ+a}(q) = (0, (ψ_G(g))_a)`
(`eq:u_sigma`, `main.tex:200`). -/
theorem frameVec_adaptedFrameMatrix_inr [DecidableEq ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (a : ιg) :
    frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a) q =
      Sum.elim (0 : ιr → ℝ) (frameVec ψ_G a (q ∘ Sum.inr)) := by
  ext (β | b) <;> simp [frameVec_apply, adaptedFrameMatrix_def]

/-- Expansion `u_α(q) = ∂/∂r^α - ∑ a, 𝒜(q)_{a, α} u_{σ+a}(q)` in terms of the vertical frame
(`eq:u_alpha`). -/
theorem frameVec_adaptedFrameMatrix_inl_eq_sub_sum [DecidableEq ιr] [Fintype ιg] [Finite ιr]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (α : ιr) :
    frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α) q =
      Sum.elim (Pi.single α 1) (0 : ιg → ℝ) -
        ∑ a : ιg, (𝒜 q a α) • frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a) q := by
  cases nonempty_fintype ιr
  rw [frameVec_adaptedFrameMatrix_inl]
  ext (β | b)
  · simp [frameVec_adaptedFrameMatrix_inr, Finset.sum_apply]
  · simp [frameVec_adaptedFrameMatrix_inr, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Determinant of the lower block-triangular adapted frame matrix equals `det (ψ_G(g))`. -/
theorem det_adaptedFrameMatrix [DecidableEq ιr] [DecidableEq ιg] [Fintype ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) :
    (adaptedFrameMatrix ψ_G 𝒜 q).det = (ψ_G (q ∘ Sum.inr)).det := by
  rw [adaptedFrameMatrix_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- The adapted frame matrix is invertible whenever the Lie group frame `ψ_G(g)` is
invertible (`main.tex:202`). -/
theorem isUnit_det_adaptedFrameMatrix [DecidableEq ιr] [DecidableEq ιg]
    [Fintype ιr] [Fintype ιg]
    {ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ}
    {𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {q : (ιr ⊕ ιg) → ℝ}
    (hψ : IsUnit (ψ_G (q ∘ Sum.inr)).det) :
    IsUnit (adaptedFrameMatrix ψ_G 𝒜 q).det := by
  rwa [det_adaptedFrameMatrix]

/-- Velocity expansion in the adapted frame (`main.tex:204`):
`adaptedFrameMatrix ψ_G 𝒜 q *ᵥ [ṙ, Ω] = [ṙ, ψ_G(g) *ᵥ (Ω - 𝒜(q) *ᵥ ṙ)]`. -/
theorem adaptedFrameMatrix_mulVec [DecidableEq ιr] [Fintype ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (dr : ιr → ℝ) (Ω : ιg → ℝ) :
    adaptedFrameMatrix ψ_G 𝒜 q *ᵥ Sum.elim dr Ω =
      Sum.elim dr (ψ_G (q ∘ Sum.inr) *ᵥ (Ω - 𝒜 q *ᵥ dr)) := by
  ext (α | b)
  · simp [adaptedFrameMatrix_def, Matrix.fromBlocks_mulVec]
  · simp only [adaptedFrameMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply]
    rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    simp only [Pi.neg_apply, Pi.sub_apply, sub_eq_neg_add]

/-- Quasi-velocity relation (`main.tex:204`): setting `Ω = ξ + 𝒜(q) *ᵥ ṙ` yields
`ṙ^α u_α + Ω^a u_{σ+a} = ṙ^α ∂_{r^α} + ξ^a u_{σ+a}`. -/
theorem adaptedFrameMatrix_mulVec_quasiVel [DecidableEq ιr] [Fintype ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (dr : ιr → ℝ) (ξ : ιg → ℝ) :
    adaptedFrameMatrix ψ_G 𝒜 q *ᵥ Sum.elim dr (ξ + 𝒜 q *ᵥ dr) =
      Sum.elim dr (ψ_G (q ∘ Sum.inr) *ᵥ ξ) := by
  rw [adaptedFrameMatrix_mulVec, add_sub_cancel_right]

/-- Under the nonholonomic constraint `Ω = 0` (`ξ = -𝒜(q) *ᵥ ṙ`), the full velocity is
purely horizontal: `q̇ = ṙ^α u_α = [ṙ, -ψ_G(g) *ᵥ (𝒜(q) *ᵥ ṙ)]`. -/
theorem adaptedFrameMatrix_mulVec_zero_vertical [DecidableEq ιr] [Fintype ιr] [Fintype ιg]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (dr : ιr → ℝ) :
    adaptedFrameMatrix ψ_G 𝒜 q *ᵥ Sum.elim dr 0 =
      Sum.elim dr (-(ψ_G (q ∘ Sum.inr) *ᵥ (𝒜 q *ᵥ dr))) := by
  rw [adaptedFrameMatrix_mulVec, zero_sub, Matrix.mulVec_neg]

/-- Compatibility with `connectionBlockMatrix`: the constrained velocity
`[-ψ_G(g) *ᵥ (𝒜(q) *ᵥ ṙ), ṙ]` lies in `ker (connectionBlockMatrix (ψ_G(g) * 𝒜(q)))`. -/
theorem connectionBlockMatrix_mulVec_adaptedFrame_zero
    [DecidableEq ιg] [Fintype ιg] [Fintype ιr]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (dr : ιr → ℝ) :
    connectionBlockMatrix (ψ_G (q ∘ Sum.inr) * 𝒜 q) *ᵥ
      Sum.elim (-(ψ_G (q ∘ Sum.inr) *ᵥ (𝒜 q *ᵥ dr))) dr = 0 := by
  rw [connectionBlockMatrix_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  ext (a | α) <;> rfl

end AdaptedFrame

/-! ### Coadjoint Bracket Pairing and Horizontal Hamel Reduction (`eq:hamel`, `main.tex:74, 255`) -/

section HorizontalHamel

/-- Coadjoint Lie-bracket pairing `[v, p]_q^*(u_i) = ∑ j m, c_{ji}^m(q) p_m v^j` on the
right-hand side of Hamel's equations (`eq:hamel`, `main.tex:215, 219`). -/
noncomputable def coadjointBracketPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → Matrix ι ι ℝ) (q v p : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, ∑ m : ι, structureCoeff ψ j i m q * p m * v j

theorem coadjointBracketPair_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → ℝ) → Matrix ι ι ℝ) (q v p : ι → ℝ) (i : ι) :
    coadjointBracketPair ψ q v p i =
      ∑ j : ι, ∑ m : ι, structureCoeff ψ j i m q * p m * v j :=
  rfl

/-- When the vertical quasi-velocity vanishes (`Ω = 0`), all vertical summands `j = Sum.inr a` in
`coadjointBracketPair` drop out. -/
theorem coadjointBracketPair_elim_zero {ιr ιg : Type*}
    [Fintype ιr] [Fintype ιg] [DecidableEq ιr] [DecidableEq ιg]
    (ψ : ((ιr ⊕ ιg) → ℝ) → Matrix (ιr ⊕ ιg) (ιr ⊕ ιg) ℝ)
    (q : (ιr ⊕ ιg) → ℝ) (dr : ιr → ℝ) (p : (ιr ⊕ ιg) → ℝ)
    (i : ιr ⊕ ιg) :
    coadjointBracketPair ψ q (Sum.elim dr 0) p i =
      ∑ β : ιr, ∑ m : ιr ⊕ ιg,
        structureCoeff ψ (Sum.inl β) i m q * p m * dr β := by
  rw [coadjointBracketPair_def, Fintype.sum_sum_type]
  simp

/-- Instantiation of Hamel's equations (`hamel_of_eulerLagrange`, `thm:hamel`) in the adapted
moving frame `adaptedFrameMatrix ψ_G 𝒜` with quasi-velocities `v(s) = [ṙ(s), Ω(s)]`. -/
theorem hamel_adaptedFrame_of_eulerLagrange {ιr ιg : Type*}
    [Fintype ιr] [Fintype ιg] [DecidableEq ιr] [DecidableEq ιg]
    {L : ((ιr ⊕ ιg → ℝ) × (ιr ⊕ ιg → ℝ)) → ℝ}
    {ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ}
    {𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {q : ℝ → (ιr ⊕ ιg) → ℝ} {dr : ℝ → ιr → ℝ} {Ω : ℝ → ιg → ℝ} {t : ℝ}
    (hq : HasDerivAt q (adaptedFrameMatrix ψ_G 𝒜 (q t) *ᵥ Sum.elim (dr t) (Ω t)) t)
    (hEL : HasDerivAt
      (fun s ↦ fderiv ℝ (fun w ↦ L (q s, w))
        (adaptedFrameMatrix ψ_G 𝒜 (q s) *ᵥ Sum.elim (dr s) (Ω s)))
      (fderiv ℝ (fun y ↦ L (y, adaptedFrameMatrix ψ_G 𝒜 (q t) *ᵥ Sum.elim (dr t) (Ω t))) (q t))
      t)
    (hL : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ L (q s, adaptedFrameMatrix ψ_G 𝒜 (q s) *ᵥ Sum.elim (dr s) (Ω s)))
    (hψ : ∀ j k : ιr ⊕ ιg, DifferentiableAt ℝ (fun y ↦ adaptedFrameMatrix ψ_G 𝒜 y j k) (q t))
    (hdet : IsUnit (ψ_G (q t ∘ Sum.inr)).det) (i : ιr ⊕ ιg) :
    HasDerivAt
      (fun s ↦ velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)) i (q s)
        (Sum.elim (dr s) (Ω s)))
      (coadjointBracketPair (adaptedFrameMatrix ψ_G 𝒜) (q t)
        (Sum.elim (dr t) (Ω t))
        (fun m ↦ velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)) m (q t)
          (Sum.elim (dr t) (Ω t))) i +
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) i)
          (fun y ↦ reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)
            (y, Sum.elim (dr t) (Ω t))) (q t)) t := by
  simpa only [coadjointBracketPair_def] using
    hamel_of_eulerLagrange hq hEL hL hψ (isUnit_det_adaptedFrameMatrix hdet) i

/-- **Horizontal Hamel ODE under Lagrange–d'Alembert and `Ω = 0` (`main.tex:74, 255`)**: when the
nonholonomic constraint `Ω(t) = 0` (`ξ(t) = -𝒜(q(t)) ṙ(t)`) holds at time `t` and `(q, dr, Ω)`
satisfies the Lagrange–d'Alembert equations with a constraint force `F_c` annihilating the
horizontal distribution `H_q = span {u_α}`, the horizontal Hamel equation (`i = Sum.inl α`)
reduces to an unconstrained ODE where both `F_c` and all vertical velocity summands (`j =
Sum.inr a`)
vanish identically. -/
theorem horizontal_hamel_of_nonholonomic_constraint {ιr ιg : Type*}
    [Fintype ιr] [Fintype ιg] [DecidableEq ιr] [DecidableEq ιg]
    {L : ((ιr ⊕ ιg → ℝ) × (ιr ⊕ ιg → ℝ)) → ℝ}
    {ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ}
    {𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {q : ℝ → (ιr ⊕ ιg) → ℝ} {dr : ℝ → ιr → ℝ} {Ω : ℝ → ιg → ℝ} {t : ℝ}
    (hΩ : Ω t = 0)
    (hq : HasDerivAt q (adaptedFrameMatrix ψ_G 𝒜 (q t) *ᵥ Sum.elim (dr t) (Ω t)) t)
    (hLdA : ∃ F_c : ((ιr ⊕ ιg) → ℝ) →L[ℝ] ℝ,
      (∀ β : ιr, F_c (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl β) (q t)) = 0) ∧
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun w ↦ L (q s, w))
          (adaptedFrameMatrix ψ_G 𝒜 (q s) *ᵥ Sum.elim (dr s) (Ω s)))
        (fderiv ℝ (fun y ↦ L (y, adaptedFrameMatrix ψ_G 𝒜 (q t) *ᵥ Sum.elim (dr t) (Ω t))) (q t) +
          F_c)
        t)
    (hL : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ L (q s, adaptedFrameMatrix ψ_G 𝒜 (q s) *ᵥ Sum.elim (dr s) (Ω s)))
    (hψ : ∀ j k : ιr ⊕ ιg, DifferentiableAt ℝ (fun y ↦ adaptedFrameMatrix ψ_G 𝒜 y j k) (q t))
    (hdet : IsUnit (ψ_G (q t ∘ Sum.inr)).det) (α : ιr) :
    HasDerivAt
      (fun s ↦ velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)) (Sum.inl α) (q s)
        (Sum.elim (dr s) (Ω s)))
      ((∑ β : ιr, ∑ m : ιr ⊕ ιg,
          structureCoeff (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl β) (Sum.inl α) m (q t) *
            velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)) m (q t)
              (Sum.elim (dr t) 0) * dr t β) +
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α))
          (fun y ↦ reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜)
            (y, Sum.elim (dr t) 0)) (q t)) t := by
  obtain ⟨F_c, hFc_hor, hEL⟩ := hLdA
  let ψ := adaptedFrameMatrix ψ_G 𝒜
  let v : ℝ → ιr ⊕ ιg → ℝ := fun s ↦ Sum.elim (dr s) (Ω s)
  have hψ_diff : ∀ j : ιr ⊕ ιg, DifferentiableAt ℝ (frameVec ψ j) (q t) := by
    intro j
    have hpi : HasFDerivAt (fun y : ιr ⊕ ιg → ℝ ↦ fun k : ιr ⊕ ιg ↦ ψ y k j)
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun y ↦ ψ y k j) (q t)) (q t) :=
      (hasFDerivAt_pi (φ := fun k y ↦ ψ y k j)
        (φ' := fun k ↦ fderiv ℝ (fun y ↦ ψ y k j) (q t)) (x := q t)).mpr
        fun k ↦ (hψ k j).hasFDerivAt
    exact hpi.differentiableAt
  have hu : HasDerivAt (fun s ↦ frameVec ψ (Sum.inl α) (q s))
      (fderiv ℝ (frameVec ψ (Sum.inl α)) (q t) (ψ (q t) *ᵥ v t)) t :=
    (hψ_diff (Sum.inl α)).hasFDerivAt.comp_hasDerivAt t hq
  have hprod := hEL.clm_apply hu
  have hev : (fun s ↦ velPartial (reducedLagrangian L ψ) (Sum.inl α) (q s) (v s)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun w ↦ L (q s, w)) (ψ (q s) *ᵥ v s) (frameVec ψ (Sum.inl α) (q s)) :=
    hL.mono fun s hs ↦ velPartial_reducedLagrangian hs (Sum.inl α)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hLt : DifferentiableAt ℝ L (q t, ψ (q t) *ᵥ Sum.elim (dr t) 0) := by
    have h0 := hL.self_of_nhds
    rwa [hΩ] at h0
  have hdet' := isUnit_det_adaptedFrameMatrix hdet (ψ_G := ψ_G) (𝒜 := 𝒜) (q := q t)
  change (fderiv ℝ (fun y ↦ L (y, ψ (q t) *ᵥ Sum.elim (dr t) (Ω t))) (q t) + F_c)
      (frameVec ψ (Sum.inl α) (q t)) +
    fderiv ℝ (fun w ↦ L (q t, w)) (ψ (q t) *ᵥ Sum.elim (dr t) (Ω t))
      (fderiv ℝ (frameVec ψ (Sum.inl α)) (q t) (ψ (q t) *ᵥ Sum.elim (dr t) (Ω t))) =
    (∑ β : ιr, ∑ m : ιr ⊕ ιg,
        structureCoeff ψ (Sum.inl β) (Sum.inl α) m (q t) *
          velPartial (reducedLagrangian L ψ) m (q t) (Sum.elim (dr t) 0) * dr t β) +
      directionalDeriv (frameVec ψ (Sum.inl α))
        (fun y ↦ reducedLagrangian L ψ (y, Sum.elim (dr t) 0)) (q t)
  rw [hΩ]
  rw [directionalDeriv_reducedLagrangian hLt hψ (Sum.inl α)]
  set p := fderiv ℝ (fun w ↦ L (q t, w)) (ψ (q t) *ᵥ Sum.elim (dr t) 0)
  have hu_expand : p (fderiv ℝ (frameVec ψ (Sum.inl α)) (q t) (ψ (q t) *ᵥ Sum.elim (dr t) 0)) =
      ∑ β : ιr, dr t β *
        p (fderiv ℝ (frameVec ψ (Sum.inl α)) (q t) (frameVec ψ (Sum.inl β) (q t))) := by
    rw [mulVec_eq_sum_frameVec, map_sum, map_sum, Fintype.sum_sum_type]
    have hzero : (∑ a : ιg, p (fderiv ℝ (frameVec ψ (Sum.inl α)) (q t)
        ((Sum.elim (dr t) 0) (Sum.inr a) • frameVec ψ (Sum.inr a) (q t)))) = 0 := by
      simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Sum.elim_inl, map_smul, map_smul, smul_eq_mul]
  have hbracket_sum : ∑ β : ιr, ∑ m : ιr ⊕ ιg,
        structureCoeff ψ (Sum.inl β) (Sum.inl α) m (q t) *
          velPartial (reducedLagrangian L ψ) m (q t) (Sum.elim (dr t) 0) * dr t β =
      ∑ β : ιr, dr t β *
        p (VectorField.lieBracket ℝ (frameVec ψ (Sum.inl β)) (frameVec ψ (Sum.inl α)) (q t)) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [lieBracket_frameVec_eq_sum hdet' (Sum.inl β) (Sum.inl α), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, velPartial_reducedLagrangian hLt m]
    ring
  have hFc_term :
      (fderiv ℝ (fun y ↦ L (y, ψ (q t) *ᵥ Sum.elim (dr t) 0)) (q t) + F_c)
        (frameVec ψ (Sum.inl α) (q t)) =
      fderiv ℝ (fun y ↦ L (y, ψ (q t) *ᵥ Sum.elim (dr t) 0)) (q t)
        (frameVec ψ (Sum.inl α) (q t)) := by
    rw [add_apply, hFc_hor α, add_zero]
  have hdir_sum :
      ∑ j : ιr ⊕ ιg, (Sum.elim (dr t) 0) j *
        p (fderiv ℝ (frameVec ψ j) (q t) (frameVec ψ (Sum.inl α) (q t))) =
      ∑ β : ιr, dr t β *
        p (fderiv ℝ (frameVec ψ (Sum.inl β)) (q t) (frameVec ψ (Sum.inl α) (q t))) := by
    rw [Fintype.sum_sum_type]
    simp
  rw [hFc_term, hdir_sum, hu_expand, hbracket_sum]
  have hcomm :
      ∑ β : ιr, dr t β *
          p (VectorField.lieBracket ℝ (frameVec ψ (Sum.inl β)) (frameVec ψ (Sum.inl α)) (q t)) +
        (fderiv ℝ (fun y ↦ L (y, ψ (q t) *ᵥ Sum.elim (dr t) 0)) (q t)
            (frameVec ψ (Sum.inl α) (q t)) +
          ∑ β : ιr, dr t β *
            p (fderiv ℝ (frameVec ψ (Sum.inl β)) (q t) (frameVec ψ (Sum.inl α) (q t)))) =
      fderiv ℝ (fun y ↦ L (y, ψ (q t) *ᵥ Sum.elim (dr t) 0)) (q t)
          (frameVec ψ (Sum.inl α) (q t)) +
        ∑ β : ιr, dr t β *
          (p (VectorField.lieBracket ℝ (frameVec ψ (Sum.inl β)) (frameVec ψ (Sum.inl α)) (q t)) +
            p (fderiv ℝ (frameVec ψ (Sum.inl β)) (q t) (frameVec ψ (Sum.inl α) (q t)))) := by
    rw [add_left_comm, ← Finset.sum_add_distrib]
    simp_rw [mul_add]
  rw [hcomm]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← map_add, VectorField.lieBracket_eq, sub_add_cancel]

end HorizontalHamel

/-! ### Neural ODE Discrete Trajectory Momentum Loss (`eq:loss`, `main.tex:258`) -/

section TrajectoryLoss

/-- Neural ODE discrete trajectory momentum loss (`eq:loss`, `main.tex:258`):
`ℒ = ∑_{i=0}^{N-1} ‖∫_{t_i}^{t_{i+1}} (d/dt) p̃^i dt - p^{i+1}‖₂²`. -/
def trajectoryMomentumLoss {N : ℕ} {ι : Type*} [Fintype ι]
    (p_data : Fin (N + 1) → ι → ℝ) (integral_dp : Fin N → ι → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ m : ι, (integral_dp i m - p_data i.succ m) ^ 2

theorem trajectoryMomentumLoss_def {N : ℕ} {ι : Type*} [Fintype ι]
    (p_data : Fin (N + 1) → ι → ℝ) (integral_dp : Fin N → ι → ℝ) :
    trajectoryMomentumLoss p_data integral_dp =
      ∑ i : Fin N, ∑ m : ι, (integral_dp i m - p_data i.succ m) ^ 2 :=
  rfl

/-- Non-negativity of the discrete trajectory momentum loss (`eq:loss`). -/
theorem trajectoryMomentumLoss_nonneg {N : ℕ} {ι : Type*} [Fintype ι]
    (p_data : Fin (N + 1) → ι → ℝ) (integral_dp : Fin N → ι → ℝ) :
    0 ≤ trajectoryMomentumLoss p_data integral_dp :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of global zero-loss minimizers: `trajectoryMomentumLoss p_data integral_dp = 0`
iff every integrated step matches the observed momentum `p_data i.succ` componentwise. -/
theorem trajectoryMomentumLoss_eq_zero_iff {N : ℕ} {ι : Type*} [Fintype ι]
    (p_data : Fin (N + 1) → ι → ℝ) (integral_dp : Fin N → ι → ℝ) :
    trajectoryMomentumLoss p_data integral_dp = 0 ↔
      ∀ (i : Fin N) (m : ι), integral_dp i m = p_data i.succ m := by
  rw [trajectoryMomentumLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h i m ↦ ?_, fun h i ↦ ?_⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h i) m
      (Finset.mem_univ m)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · exact Finset.sum_eq_zero fun m _ ↦ by rw [h i m, sub_self, sq, zero_mul]

/-- When each step integral `integral_dp i` evaluates `p_pred i t_{i+1} - p_pred i t_i` along a
trajectory matching `p_data` at the grid nodes, the trajectory momentum loss vanishes. -/
theorem trajectoryMomentumLoss_eq_zero_of_endpoint_match {N : ℕ} {ι : Type*} [Fintype ι]
    (p_data : Fin (N + 1) → ι → ℝ) (p_pred : Fin N → ℝ → ι → ℝ) (t_grid : Fin (N + 1) → ℝ)
    (h0 : ∀ i : Fin N, p_pred i (t_grid i.castSucc) = 0)
    (h1 : ∀ i : Fin N, p_pred i (t_grid i.succ) = p_data i.succ) :
    trajectoryMomentumLoss p_data
      (fun i m ↦ p_pred i (t_grid i.succ) m - p_pred i (t_grid i.castSucc) m) = 0 := by
  rw [trajectoryMomentumLoss_eq_zero_iff]
  intro i m
  simp [h0 i, h1 i]

end TrajectoryLoss

/-! ### Sharp Identifiability Theorems (`thm:uniqueA`, `app:proof`) -/

section Identifiability

/-- Right-hand side of Hamel's equations (`eq:hamel`, `main.tex:219`) in a moving frame `ψ` at
state `(q, v)`:
`HamelRHS L ψ q v i = ∑ j m, c_{ji}^m(q) (∂l/∂v^m)(q, v) v^j + u_i[l(·, v)](q)`. -/
noncomputable def hamelRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) × (ι → ℝ) → ℝ) (ψ : (ι → ℝ) → Matrix ι ι ℝ)
    (q v : ι → ℝ) (i : ι) : ℝ :=
  coadjointBracketPair ψ q v
    (fun m ↦ velPartial (reducedLagrangian L ψ) m q v) i +
    directionalDeriv (frameVec ψ i) (fun y ↦ reducedLagrangian L ψ (y, v)) q

theorem hamelRHS_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) × (ι → ℝ) → ℝ) (ψ : (ι → ℝ) → Matrix ι ι ℝ)
    (q v : ι → ℝ) (i : ι) :
    hamelRHS L ψ q v i =
      coadjointBracketPair ψ q v
        (fun m ↦ velPartial (reducedLagrangian L ψ) m q v) i +
        directionalDeriv (frameVec ψ i) (fun y ↦ reducedLagrangian L ψ (y, v)) q :=
  rfl

/-- **Sharp Theorem 2.1 (Forward Determinacy, `thm:uniqueA`, `main.tex:262-265`)**: given `(L, ψ_G)`
and a connection `𝒜`, the adapted frame, structure coefficients, quasi-momenta, and Hamel
equation right-hand side are uniquely determined functions of `(q, ṙ, Ω)`—and at any point `q`
they depend only on the local germ of `𝒜` in `𝓝 q`. -/
theorem hamel_rhs_uniquely_determined_by_connection {ιr ιg : Type*}
    [Fintype ιr] [Fintype ιg] [DecidableEq ιr] [DecidableEq ιg]
    (L : ((ιr ⊕ ιg → ℝ) × (ιr ⊕ ιg → ℝ)) → ℝ)
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    {𝒜₁ 𝒜₂ : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {q : (ιr ⊕ ιg) → ℝ} (hgerm : 𝒜₁ =ᶠ[𝓝 q] 𝒜₂) :
    adaptedFrameMatrix ψ_G 𝒜₁ q = adaptedFrameMatrix ψ_G 𝒜₂ q ∧
      (∀ (j i m : ιr ⊕ ιg),
        structureCoeff (adaptedFrameMatrix ψ_G 𝒜₁) j i m q =
          structureCoeff (adaptedFrameMatrix ψ_G 𝒜₂) j i m q) ∧
      (∀ (dr : ιr → ℝ) (Ω : ιg → ℝ) (m : ιr ⊕ ιg),
        velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₁)) m q (Sum.elim dr Ω) =
          velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₂)) m q (Sum.elim dr Ω)) ∧
      (∀ (dr : ιr → ℝ) (Ω : ιg → ℝ) (i : ιr ⊕ ιg),
        hamelRHS L (adaptedFrameMatrix ψ_G 𝒜₁) q (Sum.elim dr Ω) i =
          hamelRHS L (adaptedFrameMatrix ψ_G 𝒜₂) q (Sum.elim dr Ω) i) := by
  have hq : 𝒜₁ q = 𝒜₂ q := hgerm.self_of_nhds
  have hframe_ev : ∀ i : ιr ⊕ ιg,
      frameVec (adaptedFrameMatrix ψ_G 𝒜₁) i =ᶠ[𝓝 q]
        frameVec (adaptedFrameMatrix ψ_G 𝒜₂) i := by
    intro i
    refine hgerm.mono fun y hy ↦ ?_
    ext k
    simp [frameVec_apply, adaptedFrameMatrix_def, hy]
  have hframe_q : adaptedFrameMatrix ψ_G 𝒜₁ q = adaptedFrameMatrix ψ_G 𝒜₂ q := by
    simp [adaptedFrameMatrix_def, hq]
  have hcoeff : ∀ j i m : ιr ⊕ ιg,
      structureCoeff (adaptedFrameMatrix ψ_G 𝒜₁) j i m q =
        structureCoeff (adaptedFrameMatrix ψ_G 𝒜₂) j i m q := by
    intro j i m
    have hbr : VectorField.lieBracket ℝ
          (frameVec (adaptedFrameMatrix ψ_G 𝒜₁) j)
          (frameVec (adaptedFrameMatrix ψ_G 𝒜₁) i) q =
        VectorField.lieBracket ℝ
          (frameVec (adaptedFrameMatrix ψ_G 𝒜₂) j)
          (frameVec (adaptedFrameMatrix ψ_G 𝒜₂) i) q := by
      simp only [VectorField.lieBracket_eq]
      rw [(hframe_ev i).fderiv_eq, (hframe_ev j).fderiv_eq,
        (hframe_ev j).self_of_nhds, (hframe_ev i).self_of_nhds]
    simp only [structureCoeff_def, hframe_q, hbr]
  have hmom : ∀ (dr : ιr → ℝ) (Ω : ιg → ℝ) (m : ιr ⊕ ιg),
      velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₁)) m q (Sum.elim dr Ω) =
        velPartial (reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₂)) m q (Sum.elim dr Ω) := by
    intro dr Ω m
    simp only [velPartial_def, reducedLagrangian_def, hframe_q]
  refine ⟨hframe_q, hcoeff, hmom, fun dr Ω i ↦ ?_⟩
  simp only [hamelRHS_def, coadjointBracketPair_def, hcoeff, hmom]
  congr 1
  rw [directionalDeriv_def, directionalDeriv_def, (hframe_ev i).self_of_nhds]
  have hl_ev : (fun y ↦ reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₁) (y, Sum.elim dr Ω)) =ᶠ[𝓝 q]
      fun y ↦ reducedLagrangian L (adaptedFrameMatrix ψ_G 𝒜₂) (y, Sum.elim dr Ω) :=
    hgerm.mono fun y hy ↦ by simp [reducedLagrangian_def, adaptedFrameMatrix_def, hy]
  rw [hl_ev.fderiv_eq]

/-- Difference of horizontal directional derivatives along two adapted frames (`appendices.tex:65`):
`u_α[f](q) - u'_α[f](q) = ∑ a, (𝒜'(q)_{a, α} - 𝒜(q)_{a, α}) * u_{σ+a}[f](q)`. -/
theorem directionalDeriv_adaptedFrame_inl_sub {ιr ιg : Type*}
    [Fintype ιg] [DecidableEq ιr] [Finite ιr]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 𝒜' : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (f : ((ιr ⊕ ιg) → ℝ) → ℝ) (q : (ιr ⊕ ιg) → ℝ) (α : ιr) :
    directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α)) f q -
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜') (Sum.inl α)) f q =
      ∑ a : ιg, (𝒜' q a α - 𝒜 q a α) *
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a)) f q := by
  have hvec : frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α) q -
      frameVec (adaptedFrameMatrix ψ_G 𝒜') (Sum.inl α) q =
      ∑ a : ιg, (𝒜' q a α - 𝒜 q a α) •
        frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a) q := by
    rw [frameVec_adaptedFrameMatrix_inl_eq_sub_sum, frameVec_adaptedFrameMatrix_inl_eq_sub_sum]
    have hvert : ∀ a : ιg,
        frameVec (adaptedFrameMatrix ψ_G 𝒜') (Sum.inr a) q =
          frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a) q := fun a ↦ by
      simp [frameVec_adaptedFrameMatrix_inr]
    simp_rw [hvert]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sub_smul]
  rw [directionalDeriv_def, directionalDeriv_def, ← map_sub, hvec, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, directionalDeriv_def]

/-- **Sharp Theorem 2.2 (Identifiability from Horizontal Directional Derivatives,
`appendices.tex:65`)**: if `𝒜` and `𝒜'` induce the same horizontal directional derivatives
`u_α[f_k](q) = u'_α[f_k](q)` for all `α : ιr` across a family of observables `f : κ → ...`,
and the vertical directional derivatives `{u_{σ+a}[f_k](q)}_{a : ιg, k : κ}` have trivial
common linear kernel (non-degenerate fiber variation, e.g. `κ = ιg` with `dim G` independent
observables, or `κ = Unit` when `dim G = 1`), then `𝒜 q = 𝒜' q`. -/
theorem connection_unique_of_directionalDeriv_eq {ιr ιg κ : Type*}
    [Fintype ιg] [DecidableEq ιr] [Finite ιr]
    {ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ}
    {𝒜 𝒜' : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {f : κ → ((ιr ⊕ ιg) → ℝ) → ℝ} {q : (ιr ⊕ ιg) → ℝ}
    (hhor : ∀ (k : κ) (α : ιr),
      directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inl α)) (f k) q =
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜') (Sum.inl α)) (f k) q)
    (hvert : ∀ c : ιg → ℝ,
      (∀ k : κ, (∑ a : ιg, c a *
        directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a)) (f k) q) = 0) →
      c = 0) :
    𝒜 q = 𝒜' q := by
  ext a α
  have hdiff : ∀ k : κ, ∑ b : ιg, (𝒜' q b α - 𝒜 q b α) *
      directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr b)) (f k) q = 0 := by
    intro k
    rw [← directionalDeriv_adaptedFrame_inl_sub, hhor k α, sub_self]
  have hc0 := hvert (fun b ↦ 𝒜' q b α - 𝒜 q b α) hdiff
  exact (sub_eq_zero.mp (congr_fun hc0 a)).symm

/-- Lie bracket expansion along a vertical field (`appendices.tex:72-77`):
`[u, -δ • u](q) = -u[δ](q) • u(q)` for any differentiable vector field `u` and scalar
perturbation `δ`. -/
theorem lieBracket_vertical_neg_smul {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → (ι → ℝ)} {δ : (ι → ℝ) → ℝ} {q : ι → ℝ}
    (hu : DifferentiableAt ℝ u q) (hδ : DifferentiableAt ℝ δ q) :
    VectorField.lieBracket ℝ u (fun y ↦ -(δ y) • u y) q =
      -(directionalDeriv u δ q) • u q := by
  have hnegδ : HasFDerivAt (fun y ↦ -δ y) (-fderiv ℝ δ q) q := hδ.hasFDerivAt.neg
  have hsmul : HasFDerivAt (fun y ↦ -δ y • u y)
      (-δ q • fderiv ℝ u q + (-fderiv ℝ δ q).smulRight (u q)) q :=
    hnegδ.smul hu.hasFDerivAt
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [hsmul.fderiv, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    map_smul, directionalDeriv_def]
  abel

/-- **Sharp Theorem 2.3 (Vertical Bracket Perturbation Regularity, `appendices.tex:85-92`)**:
if `b_{σ+a, α} * p_{σ+a} * v_{σ+a} = 0` at a regular point where `p_{σ+a} ≠ 0` and
`v_{σ+a} ≠ 0`, then `b_{σ+a, α} = 0`. -/
theorem vertical_bracket_perturbation_zero_of_regular
    {b p_vert v_vert : ℝ}
    (hb : b * p_vert * v_vert = 0)
    (hp : p_vert ≠ 0) (hv : v_vert ≠ 0) :
    b = 0 :=
  (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hv)).resolve_right hp

/-- Corollary of `vertical_bracket_perturbation_zero_of_regular` for the vertical directional
derivative coefficient `b_{σ+a, α}(q) = -u_{σ+a}[δ](q)` (`appendices.tex:89-90`). -/
theorem directionalDeriv_vertical_perturbation_eq_zero_of_regular {ιr ιg : Type*}
    [Fintype ιg] [DecidableEq ιr]
    (ψ_G : (ιg → ℝ) → Matrix ιg ιg ℝ)
    (𝒜 : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ)
    (δ : ((ιr ⊕ ιg) → ℝ) → ℝ) (q : (ιr ⊕ ιg) → ℝ) (a : ιg)
    {p_vert v_vert : ℝ}
    (hb : (-directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a)) δ q) *
      p_vert * v_vert = 0)
    (hp : p_vert ≠ 0) (hv : v_vert ≠ 0) :
    directionalDeriv (frameVec (adaptedFrameMatrix ψ_G 𝒜) (Sum.inr a)) δ q = 0 :=
  neg_eq_zero.mp (vertical_bracket_perturbation_zero_of_regular hb hp hv)

/-- **Sharp Theorem 2.4 (Multi-Trajectory Spanning Identifiability, `prop:Ahor` (3) +
`main.tex:337`)**: if at `q` we have `r` trajectories whose base velocities `dr k : ιr → ℝ`
(`k : ιr`) form an invertible matrix (`IsUnit (Matrix.of dr).det`) and whose full velocities
`Sum.elim (dg k) (dr k)` lie in `ker (connectionBlockMatrix (𝒜 q))` and in
`ker (connectionBlockMatrix (𝒜' q))`, then `𝒜' q = 𝒜 q`. -/
theorem connection_unique_of_spanning_trajectories {ιr ιg : Type*}
    [Fintype ιr] [Fintype ιg] [DecidableEq ιr] [DecidableEq ιg]
    {𝒜 𝒜' : ((ιr ⊕ ιg) → ℝ) → Matrix ιg ιr ℝ}
    {q : (ιr ⊕ ιg) → ℝ}
    (dr : ιr → ιr → ℝ) (dg : ιr → ιg → ℝ)
    (hspan : IsUnit (Matrix.of dr).det)
    (hker : ∀ k : ιr, connectionBlockMatrix (𝒜 q) *ᵥ Sum.elim (dg k) (dr k) = 0)
    (hker' : ∀ k : ιr, connectionBlockMatrix (𝒜' q) *ᵥ Sum.elim (dg k) (dr k) = 0) :
    𝒜' q = 𝒜 q := by
  have hmulVec : ∀ k : ιr, 𝒜' q *ᵥ dr k = 𝒜 q *ᵥ dr k := by
    intro k
    have h1 := hker k
    have h2 := hker' k
    rw [connectionBlockMatrix_mulVec] at h1 h2
    have h1' : dg k + 𝒜 q *ᵥ dr k = 0 := by
      ext a
      simpa using congr_fun h1 (Sum.inl a)
    have h2' : dg k + 𝒜' q *ᵥ dr k = 0 := by
      ext a
      simpa using congr_fun h2 (Sum.inl a)
    have hsub : 𝒜' q *ᵥ dr k - 𝒜 q *ᵥ dr k = 0 := by
      calc
        𝒜' q *ᵥ dr k - 𝒜 q *ᵥ dr k = (dg k + 𝒜' q *ᵥ dr k) - (dg k + 𝒜 q *ᵥ dr k) := by
          abel
        _ = 0 := by rw [h2', h1', sub_zero]
    exact sub_eq_zero.mp hsub
  let D : Matrix ιr ιr ℝ := (Matrix.of dr)ᵀ
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_transpose]
    exact hspan
  have hmat : 𝒜' q * D = 𝒜 q * D := by
    ext a k
    simpa [D, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hmulVec k) a
  calc
    𝒜' q = 𝒜' q * (D * D⁻¹) := by rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]
    _ = (𝒜' q * D) * D⁻¹ := by rw [Matrix.mul_assoc]
    _ = (𝒜 q * D) * D⁻¹ := by rw [hmat]
    _ = 𝒜 q * (D * D⁻¹) := by rw [Matrix.mul_assoc]
    _ = 𝒜 q := by rw [Matrix.mul_nonsing_inv D hD_det, Matrix.mul_one]

end Identifiability

end Papers.arxiv_2410_15201
