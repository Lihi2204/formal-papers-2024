module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Revati Gunjal, Syed Shadab Nayyer, Sushama
   Wagh, Navdeep Singh, "Unified Control Framework: A Novel Perspective on Constrained
   Optimization, Optimization-based Control, and Parameter Estimation", arXiv:2407.00780,
   https://arxiv.org/abs/2407.00780. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Passivity and Immersion (P&I) Framework

Formalization of the four-step Passivity and Immersion (P&I) stabilization framework `(S_1)`–`(S_4)`
for control-affine systems `x' = F x lam`, `lam' = u` under standard Lean axioms.

## Main declarations

* `(S_1)` Implicit manifold and target immersion: `piPsi`, `piManifold`, `piImmersion`,
  `piImmersion_mem_piManifold`, `range_piImmersion_eq_piManifold`, `hasDerivAt_piImmersion`.
* `(S_2)` Pseudo-Riemannian metric and tangent-bundle splitting: `piNormalVec`, `prMetricBilin`,
  `prBlock₁₁`, `prBlock₁₂`, `prBlock₂₁`, `prBlock₂₂` (`prBlock₁₁_def`, `prBlock₁₂_def`,
  `prBlock₂₁_def`, `prBlock₂₂_def`), `prMetricMatrix`, `prMetricMatrix_posSemidef`,
  `not_posDef_prMetricMatrix`, `piHorizSpace`, `piVertSpace`, `isCompl_piHorizSpace_piVertSpace`,
  `piHorizProj`, `piVertProj`, `piTangent_splitting`,
  `prMetricBilin_eq_zero_of_mem_horiz_left`, `prMetricBilin_eq_vertProj`.
* `(S_3)` Integrable connection and passive output: `prBlock₂₂_inv_mul_prBlock₂₁_eq_iff`,
  `exists_add_const_of_neg_gradient_eq_gradient`,
  `exists_add_const_on_isOpen_of_neg_gradient_eq_gradient`,
  `add_eq_on_convex_of_neg_gradient_eq_gradient`, `passiveOutput_integral_eq_sub`,
  `passiveOutput_integral_eq_sub_of_continuous`.
* `(S_4)` Storage function, P&I control law, exponential attractivity, invariance, and stability:
  `piStorage`, `piControlLaw`, `hasDerivAt_piStorage`, `piStorage_le_mul_exp`,
  `piResidual_eq_mul_exp`, `add_eq_zero_invariant`, `piManifold_invariant`,
  `tendsto_pi_closedLoop_of_lyapunov`, `tendsto_pi_closedLoop`.
* Multi-input extension and 2D nonlinear witness: `piManifoldMulti`, `piStorageMulti`,
  `piControlLawMulti`, `hasDerivAt_piStorageMulti`, `piStorageMulti_le_mul_exp`,
  `piManifoldMulti_invariant`, `piWitnessF`, `piWitnessPhi`, `piWitnessQ`,
  `piNonlinear2D_witness`.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2407.00780`, `2024-06-30`),
  Appendix "The P&I Approach".
- `(S_1)` Implicit manifold construction: `piPsi`, `piManifold`, `piImmersion`,
  `piImmersion_mem_piManifold`, `hasDerivAt_piImmersion`.
- `(S_2)` Tangent space structure and semi-Riemannian metric: `piNormalVec`, `prMetricBilin`,
  `prMetricMatrix`, `prMetricMatrix_posSemidef`, `piHorizSpace`, `piVertSpace`,
  `isCompl_piHorizSpace_piVertSpace`, `piTangent_splitting`.
- `(S_3)` Integrable connection and passive output: `prBlock₂₂_inv_mul_prBlock₂₁_eq_iff`,
  `exists_add_const_of_neg_gradient_eq_gradient`, `passiveOutput_integral_eq_sub`.
- `(S_4)` Storage function, P&I control law, manifold attractivity, and stabilization:
  `piStorage`, `piControlLaw`, `hasDerivAt_piStorage`, `piStorage_le_mul_exp`,
  `piManifold_invariant`, `tendsto_pi_closedLoop_of_lyapunov`, `tendsto_pi_closedLoop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Matrix MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00780

/-! ### `(S_1)` Implicit Manifold and Target Immersion -/

section ImplicitManifold

variable {E : Type*}

/-- Implicit manifold function `\Psi(x, \lambda) = \lambda - \varphi(x)`. -/
def piPsi (φ : E → ℝ) (p : E × ℝ) : ℝ :=
  p.2 - φ p.1

/-- Definitional equation for `piPsi`. -/
lemma piPsi_def (φ : E → ℝ) (p : E × ℝ) : piPsi φ p = p.2 - φ p.1 := rfl

/-- Evaluation of `piPsi` on a pair `(x, lam)`. -/
@[simp, grind =]
theorem piPsi_apply (φ : E → ℝ) (x : E) (lam : ℝ) : piPsi φ (x, lam) = lam - φ x := rfl

/-- Implicit manifold `{(x, \lambda) \in E \times \mathbb{R} \mid \lambda - \varphi(x) = 0}`. -/
def piManifold (φ : E → ℝ) : Set (E × ℝ) :=
  {p | p.2 - φ p.1 = 0}

/-- Definitional equation for `piManifold`. -/
lemma piManifold_def (φ : E → ℝ) : piManifold φ = {p : E × ℝ | p.2 - φ p.1 = 0} := rfl

/-- Membership characterization for `piManifold` in residual form. -/
theorem mem_piManifold_sub_iff (φ : E → ℝ) (p : E × ℝ) :
    p ∈ piManifold φ ↔ p.2 - φ p.1 = 0 :=
  Iff.rfl

/-- Membership characterization for `piManifold`. -/
@[simp, grind =]
theorem mem_piManifold_iff (φ : E → ℝ) (p : E × ℝ) :
    p ∈ piManifold φ ↔ p.2 = φ p.1 :=
  sub_eq_zero

/-- Immersion map `\pi(\eta) = (\eta, \varphi(\eta))` embedding `E` onto `piManifold φ`. -/
def piImmersion (φ : E → ℝ) (η : E) : E × ℝ :=
  (η, φ η)

/-- Definitional equation for `piImmersion`. -/
lemma piImmersion_def (φ : E → ℝ) (η : E) : piImmersion φ η = (η, φ η) := rfl

/-- First coordinate of `piImmersion`. -/
@[simp, grind =]
theorem piImmersion_fst (φ : E → ℝ) (η : E) : (piImmersion φ η).1 = η := rfl

/-- Second coordinate of `piImmersion`. -/
@[simp, grind =]
theorem piImmersion_snd (φ : E → ℝ) (η : E) : (piImmersion φ η).2 = φ η := rfl

/-- Every point in the image of `piImmersion φ` lies on `piManifold φ`. -/
theorem piImmersion_mem_piManifold (φ : E → ℝ) (η : E) :
    piImmersion φ η ∈ piManifold φ := by
  simp

/-- The immersion `piImmersion φ` is injective. -/
theorem piImmersion_injective (φ : E → ℝ) : Function.Injective (piImmersion φ) :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- The range of `piImmersion φ` coincides with `piManifold φ`. -/
@[simp, grind =]
theorem range_piImmersion_eq_piManifold (φ : E → ℝ) :
    Set.range (piImmersion φ) = piManifold φ := by
  ext ⟨x, lam⟩
  simp [piImmersion_def, eq_comm]

end ImplicitManifold

private lemma hasDerivAt_comp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℝ → E} {x' : E} {t : ℝ}
    (hf : HasGradientAt f (gradient f (x t)) (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ f (x s)) ⟪gradient f (x t), x'⟫_ℝ t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t hx
  rw [toDual_apply_apply] at h
  convert h; rfl

section TargetDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Velocity of an immersed trajectory `t ↦ piImmersion φ (η t)` along the target subsystem
`\eta' = F(\eta, \varphi(\eta))`. -/
theorem hasDerivAt_piImmersion {F : E → ℝ → E} {φ : E → ℝ} {η : ℝ → E} {t : ℝ}
    (hη : HasDerivAt η (F (η t) (φ (η t))) t) (hφ : DifferentiableAt ℝ φ (η t)) :
    HasDerivAt (fun s ↦ piImmersion φ (η s))
      (F (η t) (φ (η t)), ⟪gradient φ (η t), F (η t) (φ (η t))⟫_ℝ) t :=
  hη.prodMk (hasDerivAt_comp_inner hφ.hasGradientAt hη)

end TargetDynamics

/-! ### `(S_2)` Pseudo-Riemannian Metric and Tangent-Bundle Splitting -/

section VerticalSubspace

/-- Vertical fiber subspace `\mathbb{V}_p = \{(0, v_2)\}` of `E \times \mathbb{R}`. -/
def piVertSpace {E : Type*} [AddCommGroup E] [Module ℝ E] : Submodule ℝ (E × ℝ) where
  carrier := {v : E × ℝ | v.1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change c • a.1 = 0
    rw [ha, smul_zero]

/-- Membership characterization for `piVertSpace`. -/
@[simp, grind =]
theorem mem_piVertSpace_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E × ℝ) :
    v ∈ (piVertSpace : Submodule ℝ (E × ℝ)) ↔ v.1 = 0 :=
  Iff.rfl

end VerticalSubspace

section PRMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normal vector `(-\nabla\varphi(x), 1)` to `piManifold φ` at `(x, \lambda)`. -/
noncomputable def piNormalVec (φ : E → ℝ) (x : E) : E × ℝ :=
  (-gradient φ x, 1)

/-- Definitional equation for `piNormalVec`. -/
lemma piNormalVec_def (φ : E → ℝ) (x : E) :
    piNormalVec φ x = (-gradient φ x, 1) := rfl

/-- First component of `piNormalVec`. -/
@[simp, grind =]
theorem piNormalVec_fst (φ : E → ℝ) (x : E) : (piNormalVec φ x).1 = -gradient φ x := rfl

/-- Second component of `piNormalVec`. -/
@[simp, grind =]
theorem piNormalVec_snd (φ : E → ℝ) (x : E) : (piNormalVec φ x).2 = 1 := rfl

/-- Fréchet derivative of `piPsi φ` at `(x, lam)` when `φ` is differentiable at `x`. -/
theorem hasFDerivAt_piPsi {φ : E → ℝ} {x : E} (lam : ℝ) (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (piPsi φ)
      (ContinuousLinearMap.snd ℝ E ℝ -
        (toDual ℝ E (gradient φ x)).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, lam) := by
  have h1 : HasFDerivAt (fun p : E × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ E ℝ) (x, lam) :=
    ContinuousLinearMap.snd ℝ E ℝ |>.hasFDerivAt
  have h2 : HasFDerivAt (fun p : E × ℝ ↦ φ p.1)
      ((toDual ℝ E (gradient φ x)).comp (ContinuousLinearMap.fst ℝ E ℝ)) (x, lam) :=
    hφ.hasGradientAt.hasFDerivAt.comp (x, lam) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  exact h1.sub h2

/-- Pairing of the Fréchet derivative of `piPsi φ` with a tangent vector `v` equals
`\langle -\nabla\varphi(x), v_1\rangle + v_2`. -/
theorem inner_piNormalVec_eq (φ : E → ℝ) (x : E) (v : E × ℝ) :
    ⟪(piNormalVec φ x).1, v.1⟫_ℝ + (piNormalVec φ x).2 * v.2 =
      ⟪-gradient φ x, v.1⟫_ℝ + v.2 := by
  simp

/-- Degenerate pseudo-Riemannian metric bilinear form
`R(v, w) = (\nabla \Psi \cdot v)(\nabla \Psi \cdot w)` on `E \times \mathbb{R}`. -/
noncomputable def prMetricBilin (φ : E → ℝ) (x : E) (v w : E × ℝ) : ℝ :=
  (⟪-gradient φ x, v.1⟫_ℝ + v.2) * (⟪-gradient φ x, w.1⟫_ℝ + w.2)

/-- Definitional equation for `prMetricBilin`. -/
lemma prMetricBilin_def (φ : E → ℝ) (x : E) (v w : E × ℝ) :
    prMetricBilin φ x v w =
      (⟪-gradient φ x, v.1⟫_ℝ + v.2) * (⟪-gradient φ x, w.1⟫_ℝ + w.2) := rfl

/-- Symmetry of `prMetricBilin`. -/
theorem prMetricBilin_symm (φ : E → ℝ) (x : E) (v w : E × ℝ) :
    prMetricBilin φ x v w = prMetricBilin φ x w v :=
  mul_comm _ _

/-- Positive semidefiniteness of `prMetricBilin`. -/
theorem prMetricBilin_self_nonneg (φ : E → ℝ) (x : E) (v : E × ℝ) :
    0 ≤ prMetricBilin φ x v v :=
  mul_self_nonneg _

/-- Left additivity of `prMetricBilin`. -/
theorem prMetricBilin_add_left (φ : E → ℝ) (x : E) (u v w : E × ℝ) :
    prMetricBilin φ x (u + v) w = prMetricBilin φ x u w + prMetricBilin φ x v w := by
  simp only [prMetricBilin_def, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

/-- Left homogeneity of `prMetricBilin`. -/
theorem prMetricBilin_smul_left (φ : E → ℝ) (x : E) (c : ℝ) (v w : E × ℝ) :
    prMetricBilin φ x (c • v) w = c * prMetricBilin φ x v w := by
  change (⟪-gradient φ x, c • v.1⟫_ℝ + c * v.2) * (⟪-gradient φ x, w.1⟫_ℝ + w.2) =
    c * ((⟪-gradient φ x, v.1⟫_ℝ + v.2) * (⟪-gradient φ x, w.1⟫_ℝ + w.2))
  rw [inner_smul_right]
  ring

/-- Horizontal subspace `\mathbb{H}_p = \{(v_1, \langle\nabla\varphi(x), v_1\rangle)\}` of the
tangent space `E \times \mathbb{R}`. -/
noncomputable def piHorizSpace (φ : E → ℝ) (x : E) : Submodule ℝ (E × ℝ) where
  carrier := {v : E × ℝ | v.2 = ⟪gradient φ x, v.1⟫_ℝ}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_right] at ha hb ⊢
    linarith
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change c * a.2 = ⟪gradient φ x, c • a.1⟫_ℝ
    rw [inner_smul_right, ha]

/-- Membership characterization for `piHorizSpace`. -/
@[simp, grind =]
theorem mem_piHorizSpace_iff (φ : E → ℝ) (x : E) (v : E × ℝ) :
    v ∈ piHorizSpace φ x ↔ v.2 = ⟪gradient φ x, v.1⟫_ℝ :=
  Iff.rfl

/-- Orthogonal characterization of `piHorizSpace` via `piNormalVec`. -/
theorem mem_piHorizSpace_iff_normal (φ : E → ℝ) (x : E) (v : E × ℝ) :
    v ∈ piHorizSpace φ x ↔ ⟪-gradient φ x, v.1⟫_ℝ + v.2 = 0 := by
  rw [mem_piHorizSpace_iff, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Disjointness `piHorizSpace φ x ⊓ piVertSpace = ⊥`. -/
theorem piHorizSpace_inf_piVertSpace (φ : E → ℝ) (x : E) :
    piHorizSpace φ x ⊓ piVertSpace = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hvH, hvV⟩
  change v ∈ piHorizSpace φ x at hvH
  change v ∈ (piVertSpace : Submodule ℝ (E × ℝ)) at hvV
  rw [mem_piHorizSpace_iff] at hvH
  rw [mem_piVertSpace_iff] at hvV
  rw [Submodule.mem_bot]
  ext
  · exact hvV
  · simp [hvH, hvV]

/-- Spanning property `piHorizSpace φ x ⊔ piVertSpace = ⊤`. -/
theorem piHorizSpace_sup_piVertSpace (φ : E → ℝ) (x : E) :
    piHorizSpace φ x ⊔ piVertSpace = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [Submodule.mem_sup]
  refine ⟨(v.1, ⟪gradient φ x, v.1⟫_ℝ), ?_, (0, v.2 - ⟪gradient φ x, v.1⟫_ℝ), ?_, ?_⟩
  · rfl
  · rfl
  · ext <;> simp

/-- Direct-sum complementarity of `piHorizSpace φ x` and `piVertSpace`. -/
theorem isCompl_piHorizSpace_piVertSpace (φ : E → ℝ) (x : E) :
    IsCompl (piHorizSpace φ x) piVertSpace :=
  ⟨disjoint_iff.mpr (piHorizSpace_inf_piVertSpace φ x),
    codisjoint_iff.mpr (piHorizSpace_sup_piVertSpace φ x)⟩

/-- Horizontal projection of a tangent vector `v = (v_1, v_2)` onto `piHorizSpace φ x`. -/
noncomputable def piHorizProj (φ : E → ℝ) (x : E) (v : E × ℝ) : E × ℝ :=
  (v.1, ⟪gradient φ x, v.1⟫_ℝ)

/-- Vertical projection of a tangent vector `v = (v_1, v_2)` onto `piVertSpace`. -/
noncomputable def piVertProj (φ : E → ℝ) (x : E) (v : E × ℝ) : E × ℝ :=
  (0, v.2 - ⟪gradient φ x, v.1⟫_ℝ)

/-- Definitional equation for `piHorizProj`. -/
lemma piHorizProj_def (φ : E → ℝ) (x : E) (v : E × ℝ) :
    piHorizProj φ x v = (v.1, ⟪gradient φ x, v.1⟫_ℝ) := rfl

/-- Definitional equation for `piVertProj`. -/
lemma piVertProj_def (φ : E → ℝ) (x : E) (v : E × ℝ) :
    piVertProj φ x v = (0, v.2 - ⟪gradient φ x, v.1⟫_ℝ) := rfl

/-- The horizontal projection lands in `piHorizSpace φ x`. -/
theorem piHorizProj_mem (φ : E → ℝ) (x : E) (v : E × ℝ) :
    piHorizProj φ x v ∈ piHorizSpace φ x := by
  rw [mem_piHorizSpace_iff]; rfl

/-- The vertical projection lands in `piVertSpace`. -/
theorem piVertProj_mem (φ : E → ℝ) (x : E) (v : E × ℝ) :
    piVertProj φ x v ∈ (piVertSpace : Submodule ℝ (E × ℝ)) := by
  rw [mem_piVertSpace_iff]; rfl

/-- Explicit tangent-bundle splitting `v = piHorizProj φ x v + piVertProj φ x v`. -/
theorem piTangent_splitting (φ : E → ℝ) (x : E) (v : E × ℝ) :
    v = piHorizProj φ x v + piVertProj φ x v := by
  ext <;> simp [piHorizProj, piVertProj]

/-- Explicit coordinate tangent-bundle splitting
`(v_1, v_2) = (v_1, \langle\nabla\varphi(x), v_1\rangle) +`
`(0, v_2 - \langle\nabla\varphi(x), v_1\rangle)`. -/
theorem piTangent_splitting_pair (φ : E → ℝ) (x : E) (v₁ : E) (v₂ : ℝ) :
    (v₁, v₂) = (v₁, ⟪gradient φ x, v₁⟫_ℝ) + (0, v₂ - ⟪gradient φ x, v₁⟫_ℝ) := by
  ext <;> simp

/-- Uniqueness of the horizontal-vertical decomposition of a tangent vector. -/
theorem piTangent_splitting_unique (φ : E → ℝ) (x : E) {v h w : E × ℝ}
    (hh : h ∈ piHorizSpace φ x) (hw : w ∈ (piVertSpace : Submodule ℝ (E × ℝ)))
    (hsum : v = h + w) :
    h = piHorizProj φ x v ∧ w = piVertProj φ x v := by
  rw [mem_piHorizSpace_iff] at hh
  rw [mem_piVertSpace_iff] at hw
  have hv1 : v.1 = h.1 := by simp [hsum, hw]
  have hv2 : v.2 = h.2 + w.2 := by simp [hsum]
  refine ⟨?_, ?_⟩
  · ext <;> simp [piHorizProj, hv1, hh]
  · ext
    · exact hw
    · simp [piVertProj, hv1, hv2, hh]

/-- Pseudo-Riemannian nullity on the horizontal subspace (left argument). -/
@[simp]
theorem prMetricBilin_eq_zero_of_mem_horiz_left (φ : E → ℝ) (x : E) {v w : E × ℝ}
    (hv : v ∈ piHorizSpace φ x) :
    prMetricBilin φ x v w = 0 := by
  rw [mem_piHorizSpace_iff_normal] at hv
  rw [prMetricBilin_def, hv, zero_mul]

/-- Pseudo-Riemannian nullity on the horizontal subspace (right argument). -/
@[simp]
theorem prMetricBilin_eq_zero_of_mem_horiz_right (φ : E → ℝ) (x : E) {v w : E × ℝ}
    (hw : w ∈ piHorizSpace φ x) :
    prMetricBilin φ x v w = 0 := by
  rw [prMetricBilin_symm]
  exact prMetricBilin_eq_zero_of_mem_horiz_left φ x hw

/-- The pseudo-Riemannian metric depends only on the vertical projections of its arguments. -/
theorem prMetricBilin_eq_vertProj (φ : E → ℝ) (x : E) (v w : E × ℝ) :
    prMetricBilin φ x v w = (piVertProj φ x v).2 * (piVertProj φ x w).2 := by
  simp only [prMetricBilin_def, piVertProj_def, inner_neg_left]
  ring

/-- The velocity of an immersed trajectory lies in `piHorizSpace`. -/
theorem piImmersion_tangent_mem_horiz (φ : E → ℝ) (x : E) (v₁ : E) :
    (v₁, ⟪gradient φ x, v₁⟫_ℝ) ∈ piHorizSpace φ x := by
  rw [mem_piHorizSpace_iff]

end PRMetric

section PRMetricMatrix

variable {d : ℕ}

/-- Identification of `EuclideanSpace \mathbb{R} (\mathrm{Fin}\,d) \times \mathbb{R}` with
coordinate vectors on `\mathrm{Fin}\,d \oplus \mathrm{Fin}\,1`. -/
def piTangentToVec (v : EuclideanSpace ℝ (Fin d) × ℝ) : Fin d ⊕ Fin 1 → ℝ :=
  Sum.elim v.1 (fun _ ↦ v.2)

/-- Definitional equation for `piTangentToVec`. -/
lemma piTangentToVec_def (v : EuclideanSpace ℝ (Fin d) × ℝ) :
    piTangentToVec v = Sum.elim v.1 (fun _ ↦ v.2) := rfl

/-- Left-block evaluation of `piTangentToVec`. -/
@[simp, grind =]
theorem piTangentToVec_inl (v : EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin d) :
    piTangentToVec v (Sum.inl i) = v.1 i := rfl

/-- Right-block evaluation of `piTangentToVec`. -/
@[simp, grind =]
theorem piTangentToVec_inr (v : EuclideanSpace ℝ (Fin d) × ℝ) (j : Fin 1) :
    piTangentToVec v (Sum.inr j) = v.2 := rfl

/-- Injectivity of `piTangentToVec`. -/
theorem piTangentToVec_injective : Function.Injective (piTangentToVec (d := d)) := by
  intro v w h
  ext i
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr 0)

/-- Top-left block `m_{11} = (\nabla\varphi(x))(\nabla\varphi(x))^T` of the PR metric matrix. -/
noncomputable def prBlock₁₁ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ gradient φ x i * gradient φ x j

/-- Top-right block `m_{12} = -\nabla\varphi(x)` of the PR metric matrix. -/
noncomputable def prBlock₁₂ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ -(gradient φ x i)

/-- Bottom-left block `m_{21} = -(\nabla\varphi(x))^T` of the PR metric matrix. -/
noncomputable def prBlock₂₁ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ -(gradient φ x j)

/-- Bottom-right block `m_{22} = I_1` of the PR metric matrix. -/
def prBlock₂₂ : Matrix (Fin 1) (Fin 1) ℝ :=
  1

/-- Definitional equation for `prBlock₁₁`. -/
lemma prBlock₁₁_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    prBlock₁₁ φ x = Matrix.of fun i j ↦ gradient φ x i * gradient φ x j := rfl

/-- Definitional equation for `prBlock₁₂`. -/
lemma prBlock₁₂_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    prBlock₁₂ φ x = Matrix.of fun i _ ↦ -(gradient φ x i) := rfl

/-- Definitional equation for `prBlock₂₁`. -/
lemma prBlock₂₁_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    prBlock₂₁ φ x = Matrix.of fun _ j ↦ -(gradient φ x j) := rfl

/-- Definitional equation for `prBlock₂₂`. -/
lemma prBlock₂₂_def : (prBlock₂₂ : Matrix (Fin 1) (Fin 1) ℝ) = 1 := rfl

/-- Block matrix `R = \nabla\Psi(x,\lambda)^T \nabla\Psi(x,\lambda)` on
`\mathrm{Fin}\,d \oplus \mathrm{Fin}\,1`. -/
noncomputable def prMetricMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (prBlock₁₁ φ x) (prBlock₁₂ φ x) (prBlock₂₁ φ x) prBlock₂₂

/-- Definitional equation for `prMetricMatrix`. -/
lemma prMetricMatrix_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    prMetricMatrix φ x =
      Matrix.fromBlocks (prBlock₁₁ φ x) (prBlock₁₂ φ x) (prBlock₂₁ φ x) prBlock₂₂ := rfl

/-- Rank-one outer product representation `R = (\nabla\Psi)^T (\nabla\Psi)`. -/
theorem prMetricMatrix_eq_vecMulVec (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    prMetricMatrix φ x =
      Matrix.vecMulVec (piTangentToVec (piNormalVec φ x)) (piTangentToVec (piNormalVec φ x)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [prMetricMatrix, prBlock₁₁, Matrix.vecMulVec]
  · simp [prMetricMatrix, prBlock₁₂, Matrix.vecMulVec]
  · simp [prMetricMatrix, prBlock₂₁, Matrix.vecMulVec]
  · simp [prMetricMatrix, prBlock₂₂, Fin.eq_zero i, Fin.eq_zero j, Matrix.vecMulVec]

/-- Gram matrix factorization `R = J^T J` for the `1 \times (d + 1)` row matrix
`J = \nabla\Psi(x, \lambda)`. -/
theorem prMetricMatrix_eq_conjTranspose_mul_self (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let J : Matrix Unit (Fin d ⊕ Fin 1) ℝ :=
      Matrix.replicateRow Unit (piTangentToVec (piNormalVec φ x))
    prMetricMatrix φ x = Jᴴ * J := by
  intro J
  rw [prMetricMatrix_eq_vecMulVec]
  simp [J, Matrix.vecMulVec_eq Unit]

private lemma vecMulVec_mulVec_eq {ι : Type*} [Fintype ι] (a b u : ι → ℝ) :
    Matrix.vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The pseudo-Riemannian metric matrix `prMetricMatrix φ x` is positive semidefinite. -/
theorem prMetricMatrix_posSemidef (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (prMetricMatrix φ x).PosSemidef := by
  rw [prMetricMatrix_eq_vecMulVec]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.vecMulVec, mul_comm]
  · intro u
    let g := piTangentToVec (piNormalVec φ x)
    rw [vecMulVec_mulVec_eq, star_trivial, dotProduct_smul, smul_eq_mul, dotProduct_comm u g]
    exact mul_self_nonneg _

/-- Agreement of the matrix quadratic form `prMetricMatrix φ x` with `prMetricBilin φ x`. -/
theorem dotProduct_prMetricMatrix_mulVec (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v w : EuclideanSpace ℝ (Fin d) × ℝ) :
    piTangentToVec v ⬝ᵥ (prMetricMatrix φ x *ᵥ piTangentToVec w) = prMetricBilin φ x v w := by
  rw [prMetricMatrix_eq_vecMulVec]
  let g := piTangentToVec (piNormalVec φ x)
  change piTangentToVec v ⬝ᵥ (Matrix.vecMulVec g g *ᵥ piTangentToVec w) = _
  rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hdot (u : EuclideanSpace ℝ (Fin d) × ℝ) :
      g ⬝ᵥ piTangentToVec u = ⟪-gradient φ x, u.1⟫_ℝ + u.2 := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [g, piTangentToVec_inl, piTangentToVec_inr, piNormalVec_fst, piNormalVec_snd,
      PiLp.neg_apply, one_mul, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hleft : piTangentToVec v ⬝ᵥ g = ⟪-gradient φ x, v.1⟫_ℝ + v.2 := by
    rw [dotProduct_comm]
    exact hdot v
  rw [hdot w, hleft, mul_comm, prMetricBilin_def]

/-- When `0 < d`, `prMetricMatrix φ x` is degenerate (never positive definite). -/
theorem not_posDef_prMetricMatrix (hd : 0 < d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ¬ (prMetricMatrix φ x).PosDef := by
  intro hpd
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ 1)
  let v : EuclideanSpace ℝ (Fin d) × ℝ := (e₀, ⟪gradient φ x, e₀⟫_ℝ)
  have hv_ne : piTangentToVec v ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero (Sum.inl i₀)
    simp [v, e₀, i₀] at h0
  have hpos : 0 < star (piTangentToVec v) ⬝ᵥ (prMetricMatrix φ x *ᵥ piTangentToVec v) :=
    hpd.dotProduct_mulVec_pos hv_ne
  have hv_horiz : v ∈ piHorizSpace φ x := (mem_piHorizSpace_iff φ x v).mpr rfl
  have hzero : star (piTangentToVec v) ⬝ᵥ (prMetricMatrix φ x *ᵥ piTangentToVec v) = 0 := by
    simpa [dotProduct_prMetricMatrix_mulVec] using
      prMetricBilin_eq_zero_of_mem_horiz_left φ x (w := v) hv_horiz
  linarith

end PRMetricMatrix

/-! ### `(S_3)` Integrable Connection and Passive Output -/

section PassiveOutput

variable {d : ℕ}

/-- The integrability condition `m_{22}^{-1} m_{21}(x) = \nabla q(x)` in block-matrix form is
equivalent to `-\nabla\varphi(x) = \nabla q(x)`. -/
theorem prBlock₂₂_inv_mul_prBlock₂₁_eq_iff (φ q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((prBlock₂₂⁻¹ * prBlock₂₁ φ x) 0 : Fin d → ℝ) = (gradient q x).ofLp ↔
      -gradient φ x = gradient q x := by
  simp only [prBlock₂₂, inv_one, prBlock₂₁]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simpa using hi
  · intro h
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) h
    simpa using hi

end PassiveOutput

section IntegrabilityAndIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On all of `E`, the integrable-connection condition `-\nabla\varphi = \nabla q` implies that
`q + \varphi` is globally constant. -/
theorem add_eq_of_neg_gradient_eq_gradient {φ q : E → ℝ}
    (hφ : Differentiable ℝ φ) (hq : Differentiable ℝ q)
    (hint : ∀ x, -gradient φ x = gradient q x) (x y : E) :
    q x + φ x = q y + φ y := by
  refine is_const_of_fderiv_eq_zero (hq.fun_add hφ) (fun z ↦ ?_) x y
  have hsum : HasGradientAt (fun w ↦ q w + φ w) (gradient q z + gradient φ z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hq z).hasGradientAt.hasFDerivAt.add (hφ z).hasGradientAt.hasFDerivAt
  rw [← hint z, neg_add_cancel] at hsum
  simpa using hsum.hasFDerivAt.fderiv

/-- Existence of a global constant `c` with `q x + \varphi x = c` whenever
`-\nabla\varphi = \nabla q` on `E`. -/
theorem exists_add_const_of_neg_gradient_eq_gradient [Nonempty E] {φ q : E → ℝ}
    (hφ : Differentiable ℝ φ) (hq : Differentiable ℝ q)
    (hint : ∀ x, -gradient φ x = gradient q x) :
    ∃ c : ℝ, ∀ x, q x + φ x = c := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨q x₀ + φ x₀, fun x ↦ add_eq_of_neg_gradient_eq_gradient hφ hq hint x x₀⟩

/-- On an open connected domain `U`, the integrable-connection condition
`-\nabla\varphi(x) = \nabla q(x)` implies that `q + \varphi` is constant on `U`. -/
theorem exists_add_const_on_isOpen_of_neg_gradient_eq_gradient {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {φ q : E → ℝ}
    (hφ : DifferentiableOn ℝ φ U) (hq : DifferentiableOn ℝ q U)
    (hint : ∀ x ∈ U, -gradient φ x = gradient q x) :
    ∃ c : ℝ, ∀ x ∈ U, q x + φ x = c := by
  refine hU.exists_is_const_of_fderiv_eq_zero hUc (hq.fun_add hφ) fun x hx ↦ ?_
  have hq' : DifferentiableAt ℝ q x := hq.differentiableAt (hU.mem_nhds hx)
  have hφ' : DifferentiableAt ℝ φ x := hφ.differentiableAt (hU.mem_nhds hx)
  have hsum : HasGradientAt (fun w ↦ q w + φ w) (gradient q x + gradient φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hq'.hasGradientAt.hasFDerivAt.add hφ'.hasGradientAt.hasFDerivAt
  rw [← hint x hx, neg_add_cancel] at hsum
  simpa using hsum.hasFDerivAt.fderiv

/-- On any convex set `U`, `-\nabla\varphi(x) = \nabla q(x)` implies `q + \varphi` is constant on
`U`. -/
theorem add_eq_on_convex_of_neg_gradient_eq_gradient {U : Set E} (hU : Convex ℝ U)
    {φ q : E → ℝ} (hφ : ∀ x ∈ U, HasGradientAt φ (gradient φ x) x)
    (hq : ∀ x ∈ U, HasGradientAt q (gradient q x) x)
    (hint : ∀ x ∈ U, -gradient φ x = gradient q x)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    q x + φ x = q y + φ y := by
  have hf : ∀ z ∈ U, HasFDerivWithinAt (fun w ↦ q w + φ w) (0 : E →L[ℝ] ℝ) U z := fun z hz ↦ by
    have hsum : HasFDerivAt (fun w ↦ q w + φ w)
        (toDual ℝ E (gradient q z) + toDual ℝ E (gradient φ z)) z :=
      (hq z hz).hasFDerivAt.add (hφ z hz).hasFDerivAt
    rw [← map_add, ← hint z hz, neg_add_cancel, map_zero] at hsum
    exact hsum.hasFDerivWithinAt
  have hle : ‖(q y + φ y) - (q x + φ x)‖ ≤ 0 * ‖y - x‖ :=
    hU.norm_image_sub_le_of_norm_hasFDerivWithin_le hf (fun _ _ ↦ by simp) hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Passive output integral identity
`\int_0^t (\lambda'(s) + \langle\nabla q(x(s)), x'(s)\rangle)\,ds`
`= (\lambda(t) + q(x(t))) - (\lambda(0) + q(x(0)))`. -/
theorem passiveOutput_integral_eq_sub {q : E → ℝ} {x x' : ℝ → E} {lam lam' : ℝ → ℝ} {t : ℝ}
    (hx : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt x (x' s) s)
    (hlam : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt lam (lam' s) s)
    (hq : ∀ s ∈ uIcc (0 : ℝ) t, HasGradientAt q (gradient q (x s)) (x s))
    (hint : IntervalIntegrable (fun s ↦ lam' s + ⟪gradient q (x s), x' s⟫_ℝ) volume 0 t) :
    ∫ s in (0 : ℝ)..t, (lam' s + ⟪gradient q (x s), x' s⟫_ℝ) =
      (lam t + q (x t)) - (lam 0 + q (x 0)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ lam s + q (x s))
    (fun s hs ↦ (hlam s hs).add (hasDerivAt_comp_inner (hq s hs) (hx s hs))) hint

/-- `C^1` form of the passive output integral identity on `[0, t]` for `0 ≤ t`. -/
theorem passiveOutput_integral_eq_sub_of_continuous {q : E → ℝ} {x x' : ℝ → E}
    {lam lam' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt x (x' s) s)
    (hlam : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt lam (lam' s) s)
    (hq : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ q (x s))
    (hx' : ContinuousOn x' (Icc 0 t)) (hlam' : ContinuousOn lam' (Icc 0 t))
    (hgq : ContinuousOn (fun s ↦ gradient q (x s)) (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t, (lam' s + ⟪gradient q (x s), x' s⟫_ℝ) =
      (lam t + q (x t)) - (lam 0 + q (x 0)) := by
  have hint : ContinuousOn (fun s ↦ lam' s + ⟪gradient q (x s), x' s⟫_ℝ) (Icc 0 t) :=
    hlam'.add (hgq.inner hx')
  have hx_u : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt x (x' s) s := by rwa [uIcc_of_le ht]
  have hlam_u : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt lam (lam' s) s := by rwa [uIcc_of_le ht]
  have hq_u : ∀ s ∈ uIcc (0 : ℝ) t, HasGradientAt q (gradient q (x s)) (x s) := by
    rw [uIcc_of_le ht]
    exact fun s hs ↦ (hq s hs).hasGradientAt
  exact passiveOutput_integral_eq_sub hx_u hlam_u hq_u (hint.intervalIntegrable_of_Icc ht)

end IntegrabilityAndIntegral

/-! ### `(S_4)` Storage Function, P&I Control Law, Attractivity, Invariance, and Convergence -/

section StorageAndControl

/-- Storage function `S(x, \lambda) = \frac{1}{2}(\lambda + q(x))^2`. -/
noncomputable def piStorage {E : Type*} (q : E → ℝ) (x : E) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (lam + q x) ^ 2

/-- Definitional equation for `piStorage`. -/
lemma piStorage_def {E : Type*} (q : E → ℝ) (x : E) (lam : ℝ) :
    piStorage q x lam = (1 / 2 : ℝ) * (lam + q x) ^ 2 := rfl

/-- Nonnegativity of `piStorage`. -/
theorem piStorage_nonneg {E : Type*} (q : E → ℝ) (x : E) (lam : ℝ) :
    0 ≤ piStorage q x lam :=
  mul_nonneg (by positivity) (sq_nonneg _)

/-- Zero-locus characterization of `piStorage`. -/
@[simp, grind =]
theorem piStorage_eq_zero_iff {E : Type*} (q : E → ℝ) (x : E) (lam : ℝ) :
    piStorage q x lam = 0 ↔ lam + q x = 0 := by
  rw [piStorage_def, mul_eq_zero]
  simp

/-- When `q = -\varphi`, vanishing of `piStorage q x lam` characterizes membership in
`piManifold \varphi`. -/
theorem piStorage_neg_eq_zero_iff_mem_piManifold {E : Type*} (φ : E → ℝ) (x : E) (lam : ℝ) :
    piStorage (fun y ↦ -φ y) x lam = 0 ↔ (x, lam) ∈ piManifold φ := by
  rw [piStorage_eq_zero_iff, mem_piManifold_iff, ← sub_eq_add_neg, sub_eq_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- P&I control law `u(x, \lambda) = -\frac{\alpha}{2}(\lambda + q(x)) - `
`\langle\nabla q(x), F(x, \lambda)\rangle`. -/
noncomputable def piControlLaw (F : E → ℝ → E) (q : E → ℝ) (α : ℝ) (x : E) (lam : ℝ) : ℝ :=
  -(α / 2) * lam - (α / 2) * q x - ⟪gradient q x, F x lam⟫_ℝ

/-- Definitional equation for `piControlLaw`. -/
lemma piControlLaw_def (F : E → ℝ → E) (q : E → ℝ) (α : ℝ) (x : E) (lam : ℝ) :
    piControlLaw F q α x lam =
      -(α / 2) * lam - (α / 2) * q x - ⟪gradient q x, F x lam⟫_ℝ := rfl

/-- Gradient of the negated scalar function `-φ`. -/
private lemma gradient_neg_apply (φ : E → ℝ) (x : E) :
    gradient (fun y ↦ -φ y) x = -gradient φ x := by
  change (toDual ℝ E).symm (fderiv ℝ (-φ) x) = -(toDual ℝ E).symm (fderiv ℝ φ x)
  rw [fderiv_neg, map_neg]

/-- On `piManifold φ` with `q = -φ`, `piControlLaw` reduces to the manifold tangency rate
`\langle\nabla\varphi(x), F(x, \varphi(x))\rangle`. -/
theorem piControlLaw_on_piManifold (F : E → ℝ → E) (φ : E → ℝ) (α : ℝ) (x : E) :
    piControlLaw F (fun y ↦ -φ y) α x (φ x) = ⟪gradient φ x, F x (φ x)⟫_ℝ := by
  simp only [piControlLaw_def, gradient_neg_apply, inner_neg_left]
  ring

/-- Closed-loop derivative identity for the residual `y(s) = \lambda(s) + q(x(s))`. -/
theorem hasDerivAt_piResidual {F : E → ℝ → E} {q : E → ℝ} {α : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (F (x t) (lam t)) t)
    (hlam : HasDerivAt lam (piControlLaw F q α (x t) (lam t)) t)
    (hq : DifferentiableAt ℝ q (x t)) :
    HasDerivAt (fun s ↦ lam s + q (x s)) (-(α / 2) * (lam t + q (x t))) t := by
  have hqx := hasDerivAt_comp_inner hq.hasGradientAt hx
  refine (hlam.add hqx).congr_deriv ?_
  rw [piControlLaw_def]
  ring

/-- Closed-loop storage derivative identity: along solutions of `x' = F(x, \lambda)` and
`\lambda' = piControlLaw F q \alpha x \lambda`, `(S(x, \lambda))' = -\alpha S(x, \lambda)`. -/
theorem hasDerivAt_piStorage {F : E → ℝ → E} {q : E → ℝ} {α : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (F (x t) (lam t)) t)
    (hlam : HasDerivAt lam (piControlLaw F q α (x t) (lam t)) t)
    (hq : DifferentiableAt ℝ q (x t)) :
    HasDerivAt (fun s ↦ piStorage q (x s) (lam s)) (-α * piStorage q (x t) (lam t)) t := by
  have hy := hasDerivAt_piResidual hx hlam hq
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (lam s + q (x s)) ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) * (lam t + q (x t)) ^ 1 * (-(α / 2) * (lam t + q (x t))))) t :=
    (hy.pow 2).const_mul (1 / 2 : ℝ)
  refine hsq.congr_deriv ?_
  rw [piStorage_def]
  ring

/-- Exponential manifold attractivity:
`S(x(t), \lambda(t)) \le S(x(t_0), \lambda(t_0)) \exp(-\alpha (t - t_0))` for `t \ge t_0`. -/
theorem piStorage_le_mul_exp {F : E → ℝ → E} {q : E → ℝ} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLaw F q α (x s) (lam s)) s)
    (hq : ∀ s ∈ Ici t₀, DifferentiableAt ℝ q (x s)) :
    piStorage q (x t) (lam t) ≤ piStorage q (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) := by
  let V : ℝ → ℝ := fun s ↦ piStorage q (x s) (lam s)
  let V' : ℝ → ℝ := fun s ↦ -α * piStorage q (x s) (lam s)
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_piStorage (hx s hs) (hlam s hs) (hq s hs)
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) ht

/-- Exact closed-loop residual evolution
`\lambda(t) + q(x(t)) = (\lambda(t_0) + q(x(t_0))) \exp(-(\alpha / 2)(t - t_0))`. -/
theorem piResidual_eq_mul_exp {F : E → ℝ → E} {q : E → ℝ} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Icc t₀ t, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Icc t₀ t, HasDerivAt lam (piControlLaw F q α (x s) (lam s)) s)
    (hq : ∀ s ∈ Icc t₀ t, DifferentiableAt ℝ q (x s)) :
    lam t + q (x t) = (lam t₀ + q (x t₀)) * Real.exp (-(α / 2) * (t - t₀)) := by
  let w : ℝ → ℝ := fun s ↦ Real.exp ((α / 2) * s) * (lam s + q (x s))
  have hw_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt w 0 s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp ((α / 2) * r))
        ((α / 2) * Real.exp ((α / 2) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (α / 2)).exp
    have hy := hasDerivAt_piResidual (hx s hs) (hlam s hs) (hq s hs)
    refine (hexp.mul hy).congr_deriv ?_
    ring
  have hconst : w t = w t₀ :=
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hw_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  calc lam t + q (x t) = Real.exp (-((α / 2) * t)) * w t := by
        dsimp [w]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-((α / 2) * t)) * w t₀ := by rw [hconst]
    _ = (lam t₀ + q (x t₀)) * Real.exp (-(α / 2) * (t - t₀)) := by
        dsimp [w]
        rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp (-((α / 2) * t) + (α / 2) * t₀))]
        congr 2
        ring

/-- Forward invariance of the zero-residual locus `\lambda + q(x) = 0`. -/
theorem add_eq_zero_invariant {F : E → ℝ → E} {q : E → ℝ} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLaw F q α (x s) (lam s)) s)
    (hq : ∀ s ∈ Ici t₀, DifferentiableAt ℝ q (x s))
    (h₀ : lam t₀ + q (x t₀) = 0) :
    lam t + q (x t) = 0 := by
  have hbd := piStorage_le_mul_exp ht hx hlam hq
  have hS0 : piStorage q (x t₀) (lam t₀) = 0 := (piStorage_eq_zero_iff q (x t₀) (lam t₀)).mpr h₀
  rw [hS0, zero_mul] at hbd
  exact (piStorage_eq_zero_iff q (x t) (lam t)).mp
    (le_antisymm hbd (piStorage_nonneg q (x t) (lam t)))

/-- Forward invariance of the implicit manifold `piManifold φ` under the P&I control law
when `q = -\varphi`. -/
theorem piManifold_invariant {F : E → ℝ → E} {φ : E → ℝ} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLaw F (fun y ↦ -φ y) α (x s) (lam s)) s)
    (hφ : ∀ s ∈ Ici t₀, DifferentiableAt ℝ φ (x s))
    (h₀ : (x t₀, lam t₀) ∈ piManifold φ) :
    (x t, lam t) ∈ piManifold φ := by
  rw [← piStorage_neg_eq_zero_iff_mem_piManifold, piStorage_eq_zero_iff] at h₀ ⊢
  exact add_eq_zero_invariant ht hx hlam (fun s hs ↦ (hφ s hs).neg) h₀

/-- Full closed-loop state convergence `(x(t), \lambda(t)) \to (0, \varphi(0))` under a quadratic
Lyapunov function `V` for the target dynamics `F(\cdot, \varphi(\cdot))` and Lipschitz dependence
of `F` on `\lambda`. -/
theorem tendsto_pi_closedLoop_of_lyapunov {F : E → ℝ → E} {φ q V : E → ℝ}
    {α t₀ c₁ c₂ c₃ c₄ L : ℝ} {x : ℝ → E} {lam : ℝ → ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄)
    (hφ : Differentiable ℝ φ) (hq_eq : ∀ y, q y = -φ y) (hV : Differentiable ℝ V)
    (hV_low : ∀ y, c₁ * ‖y‖ ^ 2 ≤ V y) (hV_up : ∀ y, V y ≤ c₂ * ‖y‖ ^ 2)
    (hV_grad : ∀ y, ‖gradient V y‖ ≤ c₄ * ‖y‖)
    (hV_dec : ∀ y, ⟪gradient V y, F y (φ y)⟫_ℝ ≤ -c₃ * ‖y‖ ^ 2)
    (hF_lip : ∀ y l, ‖F y l - F y (φ y)‖ ≤ L * |l - φ y|)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLaw F q α (x s) (lam s)) s) :
    Tendsto (fun t ↦ (x t, lam t)) atTop (𝓝 (0, φ 0)) := by
  let M : ℝ := 2 * (c₄ * L) ^ 2 / (α * c₃) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let μ : ℝ := min (c₃ / (2 * c₂)) (α / 2)
  have hμ : 0 < μ := lt_min (by positivity) (half_pos hα)
  let W : ℝ → ℝ := fun s ↦ V (x s) + M * piStorage q (x s) (lam s)
  let W' : ℝ → ℝ := fun s ↦
    ⟪gradient V (x s), F (x s) (lam s)⟫_ℝ + M * (-α * piStorage q (x s) (lam s))
  have hq_diff : Differentiable ℝ q := by
    rw [show q = fun y ↦ -φ y from funext hq_eq]
    exact hφ.fun_neg
  have hWd : ∀ s ∈ Ici t₀, HasDerivAt W (W' s) s := fun s hs ↦ by
    have hVx := hasDerivAt_comp_inner (hV (x s)).hasGradientAt (hx s hs)
    have hSx := hasDerivAt_piStorage (hx s hs) (hlam s hs) (hq_diff (x s))
    exact hVx.add (hSx.const_mul M)
  have hW_le : ∀ s ∈ Ici t₀, W' s ≤ -μ * W s := fun s _ ↦ by
    have hpert : ⟪gradient V (x s), F (x s) (lam s) - F (x s) (φ (x s))⟫_ℝ ≤
        (c₄ * L) * ‖x s‖ * |lam s - φ (x s)| := by
      calc ⟪gradient V (x s), F (x s) (lam s) - F (x s) (φ (x s))⟫_ℝ
          ≤ ‖gradient V (x s)‖ * ‖F (x s) (lam s) - F (x s) (φ (x s))‖ :=
            real_inner_le_norm _ _
        _ ≤ (c₄ * ‖x s‖) * (L * |lam s - φ (x s)|) :=
            mul_le_mul (hV_grad (x s)) (hF_lip (x s) (lam s)) (norm_nonneg _) (by positivity)
        _ = (c₄ * L) * ‖x s‖ * |lam s - φ (x s)| := by ring
    have hyoung : (c₄ * L) * ‖x s‖ * |lam s - φ (x s)| ≤
        (c₃ / 2) * ‖x s‖ ^ 2 + ((c₄ * L) ^ 2 / (2 * c₃)) * (lam s - φ (x s)) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (c₃ / 2) * ‖x s‖ -
          ((c₄ * L) / Real.sqrt (2 * c₃)) * |lam s - φ (x s)|) ^ 2 := sq_nonneg _
      have hs1 : (Real.sqrt (c₃ / 2)) ^ 2 = c₃ / 2 := Real.sq_sqrt (by positivity)
      have hs2 : (Real.sqrt (2 * c₃)) ^ 2 = 2 * c₃ := Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (c₃ / 2) / Real.sqrt (2 * c₃) = 1 / 2 := by
        rw [← Real.sqrt_div (by positivity)]
        have heq : (c₃ / 2) / (2 * c₃) = (1 / 2 : ℝ) ^ 2 := by field_simp [hc₃.ne']
        rw [heq, Real.sqrt_sq (by norm_num)]
      have hcross : 2 * (Real.sqrt (c₃ / 2) * ‖x s‖) *
          (((c₄ * L) / Real.sqrt (2 * c₃)) * |lam s - φ (x s)|) =
          (c₄ * L) * ‖x s‖ * |lam s - φ (x s)| := by
        calc 2 * (Real.sqrt (c₃ / 2) * ‖x s‖) *
              (((c₄ * L) / Real.sqrt (2 * c₃)) * |lam s - φ (x s)|)
            = (2 * (Real.sqrt (c₃ / 2) / Real.sqrt (2 * c₃))) *
              ((c₄ * L) * ‖x s‖ * |lam s - φ (x s)|) := by ring
          _ = (c₄ * L) * ‖x s‖ * |lam s - φ (x s)| := by rw [hprod]; ring
      have hsq_abs : |lam s - φ (x s)| ^ 2 = (lam s - φ (x s)) ^ 2 := sq_abs _
      nlinarith [sq_nonneg ((c₄ * L) * |lam s - φ (x s)|), hs1, hs2, hcross, hsq_abs,
        show ((c₄ * L) / Real.sqrt (2 * c₃)) ^ 2 = (c₄ * L) ^ 2 / (2 * c₃) by
          rw [div_pow, hs2]]
    have hS_eq : piStorage q (x s) (lam s) = (1 / 2 : ℝ) * (lam s - φ (x s)) ^ 2 := by
      rw [piStorage_def, hq_eq, ← sub_eq_add_neg]
    have hsplit : ⟪gradient V (x s), F (x s) (lam s)⟫_ℝ =
        ⟪gradient V (x s), F (x s) (φ (x s))⟫_ℝ +
          ⟪gradient V (x s), F (x s) (lam s) - F (x s) (φ (x s))⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    have hVx_bd : ⟪gradient V (x s), F (x s) (lam s)⟫_ℝ ≤
        -(c₃ / 2) * ‖x s‖ ^ 2 + ((c₄ * L) ^ 2 / c₃) * piStorage q (x s) (lam s) := by
      have h2 : ((c₄ * L) ^ 2 / (2 * c₃)) * (lam s - φ (x s)) ^ 2 =
          ((c₄ * L) ^ 2 / c₃) * piStorage q (x s) (lam s) := by
        rw [hS_eq]; ring
      linarith [hsplit, hV_dec (x s), hpert, hyoung, h2]
    have hV_term : -(c₃ / 2) * ‖x s‖ ^ 2 ≤ -(c₃ / (2 * c₂)) * V (x s) := by
      have hdiv : V (x s) / c₂ ≤ ‖x s‖ ^ 2 :=
        (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hV_up (x s))
      have hmul := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr (by positivity : 0 ≤ c₃ / 2))
      linarith [show -(c₃ / 2) * (V (x s) / c₂) = -(c₃ / (2 * c₂)) * V (x s) by ring]
    have hS_term : ((c₄ * L) ^ 2 / c₃) - α * M ≤ -(α / 2) * M := by
      have heq : (α / 2) * M = (c₄ * L) ^ 2 / c₃ + α / 2 := by
        dsimp [M]
        field_simp [hα.ne', hc₃.ne']
      linarith
    have hμV : -(c₃ / (2 * c₂)) * V (x s) ≤ -μ * V (x s) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        ((mul_nonneg hc₁.le (sq_nonneg _)).trans (hV_low (x s)))
    have hμS : (-(α / 2) * M) * piStorage q (x s) (lam s) ≤
        -μ * (M * piStorage q (x s) (lam s)) := by
      have hle : -(α / 2) ≤ -μ := neg_le_neg (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hle
        (mul_nonneg hM.le (piStorage_nonneg q (x s) (lam s)))
      linarith [mul_assoc (-(α / 2)) M (piStorage q (x s) (lam s)),
        mul_assoc (-μ) M (piStorage q (x s) (lam s))]
    calc W' s
        = ⟪gradient V (x s), F (x s) (lam s)⟫_ℝ + (-α * M) * piStorage q (x s) (lam s) := by
          dsimp [W']; ring
      _ ≤ -(c₃ / 2) * ‖x s‖ ^ 2 +
          (((c₄ * L) ^ 2 / c₃) - α * M) * piStorage q (x s) (lam s) := by linarith
      _ ≤ -(c₃ / (2 * c₂)) * V (x s) + (-(α / 2) * M) * piStorage q (x s) (lam s) := by
          gcongr
          exact piStorage_nonneg q (x s) (lam s)
      _ ≤ -μ * V (x s) + -μ * (M * piStorage q (x s) (lam s)) := add_le_add hμV hμS
      _ = -μ * W s := by dsimp [W]; ring
  have hW_exp : ∀ t ≥ t₀, W t ≤ W t₀ * Real.exp (-μ * (t - t₀)) := fun t ht ↦
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (fun s hs ↦ (hWd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hWd s hs).hasDerivWithinAt) hW_le ht
  have hS_exp : ∀ t ≥ t₀,
      piStorage q (x t) (lam t) ≤ piStorage q (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) :=
    fun t ht ↦ piStorage_le_mul_exp ht hx hlam (fun s _ ↦ hq_diff (x s))
  have hx_zero : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_bound : ∀ᶠ t in atTop,
        ‖x t‖ ^ 2 ≤ (max (W t₀) 0 / c₁) * Real.exp (-μ * (t - t₀)) := by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have h1 : c₁ * ‖x t‖ ^ 2 ≤ W t := by
        have hSnn : 0 ≤ M * piStorage q (x t) (lam t) :=
          mul_nonneg hM.le (piStorage_nonneg q (x t) (lam t))
        linarith [hV_low (x t)]
      have h2 : W t ≤ max (W t₀) 0 * Real.exp (-μ * (t - t₀)) :=
        (hW_exp t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith
    have hsq_lim : Tendsto (fun t ↦ (max (W t₀) 0 / c₁) * Real.exp (-μ * (t - t₀)))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun t ↦ -μ * (t - t₀)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
          (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hexp)
    have hnorm_sq : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_bound
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hres_zero : Tendsto (fun t ↦ lam t - φ (x t)) atTop (𝓝 0) := by
    have hS_lim : Tendsto (fun t ↦ piStorage q (x t) (lam t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t ↦ -α * (t - t₀)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
          (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
      have hup : Tendsto (fun t ↦ piStorage q (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hexp)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun t ↦ piStorage_nonneg q (x t) (lam t))
        (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hS_exp t ht)
    have hsq_lim : Tendsto (fun t ↦ (lam t - φ (x t)) ^ 2) atTop (𝓝 0) := by
      have heq : (fun t ↦ (lam t - φ (x t)) ^ 2) = fun t ↦ 2 * piStorage q (x t) (lam t) := by
        ext t
        rw [piStorage_def, hq_eq, ← sub_eq_add_neg]
        ring
      simpa [heq] using hS_lim.const_mul 2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt
  have hφ_lim : Tendsto (fun t ↦ φ (x t)) atTop (𝓝 (φ 0)) :=
    (hφ 0).continuousAt.tendsto.comp hx_zero
  have hlam_lim : Tendsto lam atTop (𝓝 (φ 0)) := by
    simpa using hres_zero.add hφ_lim
  exact hx_zero.prodMk_nhds hlam_lim

/-- Closed-loop convergence `(x(t), \lambda(t)) \to (0, \varphi(0))` when the target dynamics
satisfies `\langle x, F(x, \varphi(x))\rangle \le -c \|x\|^2` and `F` is Lipschitz in `\lambda`. -/
theorem tendsto_pi_closedLoop {F : E → ℝ → E} {φ q : E → ℝ} {α t₀ c L : ℝ}
    {x : ℝ → E} {lam : ℝ → ℝ}
    (hα : 0 < α) (hc : 0 < c)
    (hφ : Differentiable ℝ φ) (hq_eq : ∀ y, q y = -φ y)
    (h_diss : ∀ y, ⟪y, F y (φ y)⟫_ℝ ≤ -c * ‖y‖ ^ 2)
    (hF_lip : ∀ y l, ‖F y l - F y (φ y)‖ ≤ L * |l - φ y|)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLaw F q α (x s) (lam s)) s) :
    Tendsto (fun t ↦ (x t, lam t)) atTop (𝓝 (0, φ 0)) := by
  let V : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hV_grad : ∀ y, gradient V y = y := fun y ↦ by
    have hf : HasFDerivAt V (toDual ℝ E y) y := by
      refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp [two_smul]
      ring
    simpa using hf.hasGradientAt.gradient
  exact tendsto_pi_closedLoop_of_lyapunov (V := V) (c₁ := 1 / 2) (c₂ := 1 / 2) (c₃ := c)
    (c₄ := 1) (L := L) hα (by norm_num) (by norm_num) hc zero_le_one hφ hq_eq
    (fun y ↦ (differentiableAt_id.norm_sq ℝ).const_mul (1 / 2))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun y ↦ by simp [hV_grad y]) (fun y ↦ by simpa [hV_grad y] using h_diss y) hF_lip hx hlam

end StorageAndControl

/-! ### Multi-Input Extension on Inner Product Spaces -/

section MultiInputBasic

/-- Multi-input implicit manifold `{(x, \lambda) \in E \times L \mid \lambda - \varphi(x) = 0}`. -/
def piManifoldMulti {E L : Type*} [Sub L] [Zero L] (φ : E → L) : Set (E × L) :=
  {p | p.2 - φ p.1 = 0}

/-- Definitional equation for `piManifoldMulti`. -/
lemma piManifoldMulti_def {E L : Type*} [Sub L] [Zero L] (φ : E → L) :
    piManifoldMulti φ = {p : E × L | p.2 - φ p.1 = 0} := rfl

/-- Membership characterization for `piManifoldMulti`. -/
@[simp, grind =]
theorem mem_piManifoldMulti_iff {E L : Type*} [AddGroup L] (φ : E → L) (p : E × L) :
    p ∈ piManifoldMulti φ ↔ p.2 = φ p.1 :=
  sub_eq_zero

/-- Multi-input storage function `S(x, \lambda) = \frac{1}{2} \|\lambda + q(x)\|^2`. -/
noncomputable def piStorageMulti {E L : Type*} [NormedAddCommGroup L]
    (q : E → L) (x : E) (lam : L) : ℝ :=
  (1 / 2 : ℝ) * ‖lam + q x‖ ^ 2

/-- Definitional equation for `piStorageMulti`. -/
lemma piStorageMulti_def {E L : Type*} [NormedAddCommGroup L]
    (q : E → L) (x : E) (lam : L) :
    piStorageMulti q x lam = (1 / 2 : ℝ) * ‖lam + q x‖ ^ 2 := rfl

/-- Nonnegativity of `piStorageMulti`. -/
theorem piStorageMulti_nonneg {E L : Type*} [NormedAddCommGroup L]
    (q : E → L) (x : E) (lam : L) :
    0 ≤ piStorageMulti q x lam :=
  mul_nonneg (by positivity) (sq_nonneg _)

/-- Zero-locus characterization of `piStorageMulti`. -/
@[simp, grind =]
theorem piStorageMulti_eq_zero_iff {E L : Type*} [NormedAddCommGroup L]
    (q : E → L) (x : E) (lam : L) :
    piStorageMulti q x lam = 0 ↔ lam + q x = 0 := by
  rw [piStorageMulti_def, mul_eq_zero]
  simp

end MultiInputBasic

section MultiInput

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Multi-input P&I control law
`u(x, \lambda) = -\frac{\alpha}{2}(\lambda + q(x)) - Dq(x)(F(x, \lambda))`. -/
noncomputable def piControlLawMulti (F : E → L → E) (q : E → L) (α : ℝ) (x : E) (lam : L) : L :=
  -(α / 2) • (lam + q x) - fderiv ℝ q x (F x lam)

/-- Definitional equation for `piControlLawMulti`. -/
lemma piControlLawMulti_def (F : E → L → E) (q : E → L) (α : ℝ) (x : E) (lam : L) :
    piControlLawMulti F q α x lam = -(α / 2) • (lam + q x) - fderiv ℝ q x (F x lam) := rfl

/-- Multi-input closed-loop storage derivative identity
`(S(x, \lambda))' = -\alpha S(x, \lambda)`. -/
theorem hasDerivAt_piStorageMulti {F : E → L → E} {q : E → L} {α : ℝ}
    {x : ℝ → E} {lam : ℝ → L} {t : ℝ}
    (hx : HasDerivAt x (F (x t) (lam t)) t)
    (hlam : HasDerivAt lam (piControlLawMulti F q α (x t) (lam t)) t)
    (hq : DifferentiableAt ℝ q (x t)) :
    HasDerivAt (fun s ↦ piStorageMulti q (x s) (lam s))
      (-α * piStorageMulti q (x t) (lam t)) t := by
  have hqx : HasDerivAt (fun s ↦ q (x s)) (fderiv ℝ q (x t) (F (x t) (lam t))) t := by
    convert hq.hasFDerivAt.comp_hasDerivAt t hx; rfl
  have hy : HasDerivAt (fun s ↦ lam s + q (x s)) (-(α / 2) • (lam t + q (x t))) t := by
    refine (hlam.add hqx).congr_deriv ?_
    rw [piControlLawMulti_def, sub_add_cancel]
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖lam s + q (x s)‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪lam t + q (x t), -(α / 2) • (lam t + q (x t))⟫_ℝ)) t := by
    convert (hy.norm_sq).const_mul (1 / 2 : ℝ)
  refine hsq.congr_deriv ?_
  rw [piStorageMulti_def, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Multi-input exponential manifold attractivity
`S(x(t), \lambda(t)) \le S(x(t_0), \lambda(t_0)) \exp(-\alpha (t - t_0))`. -/
theorem piStorageMulti_le_mul_exp {F : E → L → E} {q : E → L} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → L} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (piControlLawMulti F q α (x s) (lam s)) s)
    (hq : ∀ s ∈ Ici t₀, DifferentiableAt ℝ q (x s)) :
    piStorageMulti q (x t) (lam t) ≤
      piStorageMulti q (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) := by
  let V : ℝ → ℝ := fun s ↦ piStorageMulti q (x s) (lam s)
  let V' : ℝ → ℝ := fun s ↦ -α * piStorageMulti q (x s) (lam s)
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_piStorageMulti (hx s hs) (hlam s hs) (hq s hs)
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) ht

/-- Multi-input forward invariance of `piManifoldMulti φ` when `q = -φ`. -/
theorem piManifoldMulti_invariant {F : E → L → E} {φ : E → L} {α t₀ t : ℝ}
    {x : ℝ → E} {lam : ℝ → L} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (F (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam (piControlLawMulti F (fun y ↦ -φ y) α (x s) (lam s)) s)
    (hφ : ∀ s ∈ Ici t₀, DifferentiableAt ℝ φ (x s))
    (h₀ : (x t₀, lam t₀) ∈ piManifoldMulti φ) :
    (x t, lam t) ∈ piManifoldMulti φ := by
  have hbd := piStorageMulti_le_mul_exp ht hx hlam (fun s hs ↦ (hφ s hs).neg)
  rw [mem_piManifoldMulti_iff] at h₀ ⊢
  dsimp only at h₀ ⊢
  have hS0 : piStorageMulti (fun y ↦ -φ y) (x t₀) (lam t₀) = 0 := by
    rw [piStorageMulti_eq_zero_iff, h₀, add_neg_cancel]
  rw [hS0, zero_mul] at hbd
  have hSt : piStorageMulti (fun y ↦ -φ y) (x t) (lam t) = 0 :=
    le_antisymm hbd (piStorageMulti_nonneg _ _ _)
  rw [piStorageMulti_eq_zero_iff] at hSt
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hSt)

end MultiInput

/-! ### Concrete Non-Vacuity Witness on a 2D Nonlinear System -/

section Witness2D

/-- Vector field `F(x, \lambda) = `
`(-x_0 + \frac{1}{2}\sin(x_1) + \lambda, -x_1 + \frac{1}{2}\sin(x_0))`
on `EuclideanSpace \mathbb{R} (\mathrm{Fin}\,2)`. -/
noncomputable def piWitnessF (x : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 0 + Real.sin (x 1) / 2 + lam, -x 1 + Real.sin (x 0) / 2]

/-- Target manifold map `\varphi(x) = -x_0` on `EuclideanSpace \mathbb{R} (\mathrm{Fin}\,2)`. -/
def piWitnessPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0)

/-- Connection potential `q(x) = x_0 = -\varphi(x)` on
`EuclideanSpace \mathbb{R} (\mathrm{Fin}\,2)`. -/
def piWitnessQ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0

/-- Relation `piWitnessQ = -piWitnessPhi`. -/
theorem piWitnessQ_eq_neg_phi (x : EuclideanSpace ℝ (Fin 2)) :
    piWitnessQ x = -piWitnessPhi x := by
  simp [piWitnessQ, piWitnessPhi]

/-- Global differentiability of `piWitnessQ`. -/
theorem differentiable_piWitnessQ : Differentiable ℝ piWitnessQ := by
  have heq : piWitnessQ =
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl
  rw [heq]
  exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiable

/-- Global differentiability of `piWitnessPhi`. -/
theorem differentiable_piWitnessPhi : Differentiable ℝ piWitnessPhi :=
  fun x ↦ (differentiable_piWitnessQ x).neg

/-- Exact gradient `\nabla q(x) = (1, 0)` of `piWitnessQ`. -/
theorem gradient_piWitnessQ (x : EuclideanSpace ℝ (Fin 2)) :
    gradient piWitnessQ x = !₂[1, 0] := by
  have hf : HasFDerivAt piWitnessQ (toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 0]) x := by
    refine (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simpa using hf.hasGradientAt.gradient

/-- Quadratic dissipativity of the 2D nonlinear target dynamics `F(x, \varphi(x))`. -/
theorem piWitness_dissipative (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, piWitnessF x (piWitnessPhi x)⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [piWitnessF, piWitnessPhi, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have hs0 : |Real.sin (x 0)| ≤ |x 0| := Real.abs_sin_le_abs
  have hs1 : |Real.sin (x 1)| ≤ |x 1| := Real.abs_sin_le_abs
  have h1 : x 0 * Real.sin (x 1) ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
    calc x 0 * Real.sin (x 1) ≤ |x 0| * |Real.sin (x 1)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |x 0| * |x 1| := mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      _ ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  have h2 : x 1 * Real.sin (x 0) ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
    calc x 1 * Real.sin (x 0) ≤ |x 1| * |Real.sin (x 0)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |x 1| * |x 0| := mul_le_mul_of_nonneg_left hs0 (abs_nonneg _)
      _ ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x 1| - |x 0|), sq_abs (x 0), sq_abs (x 1)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Lipschitz dependence of `piWitnessF x` in `\lambda`. -/
theorem piWitness_lip (x : EuclideanSpace ℝ (Fin 2)) (l : ℝ) :
    ‖piWitnessF x l - piWitnessF x (piWitnessPhi x)‖ ≤ 1 * |l - piWitnessPhi x| := by
  have hsq : ‖piWitnessF x l - piWitnessF x (piWitnessPhi x)‖ ^ 2 = (l - piWitnessPhi x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [piWitnessF, piWitnessPhi]
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma lipschitzWith_piWitnessClosedLoop :
    LipschitzWith 5 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (piWitnessF p.1 p.2, piControlLaw piWitnessF piWitnessQ 2 p.1 p.2)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p₁ p₂
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  have hdx0 : |p₁.1 0 - p₂.1 0| ≤ dist p₁ p₂ :=
    (PiLp.norm_apply_le (p₁.1 - p₂.1) 0).trans (by rw [← dist_eq_norm]; exact le_max_left _ _)
  have hdx1 : |p₁.1 1 - p₂.1 1| ≤ dist p₁ p₂ :=
    (PiLp.norm_apply_le (p₁.1 - p₂.1) 1).trans (by rw [← dist_eq_norm]; exact le_max_left _ _)
  have hdl : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [← Real.norm_eq_abs, ← dist_eq_norm]; exact le_max_right _ _
  have hsin0 : |Real.sin (p₁.1 0) - Real.sin (p₂.1 0)| ≤ dist p₁ p₂ :=
    (Real.abs_sin_sub_sin_le _ _).trans hdx0
  have hsin1 : |Real.sin (p₁.1 1) - Real.sin (p₂.1 1)| ≤ dist p₁ p₂ :=
    (Real.abs_sin_sub_sin_le _ _).trans hdx1
  have hF_bd : ‖piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2‖ ≤ 5 * dist p₁ p₂ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc0 : |(piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 0| ≤ (5 / 2 : ℝ) * dist p₁ p₂ := by
      simp only [PiLp.sub_apply, piWitnessF, Matrix.cons_val_zero]
      have htri : |(-p₁.1 0 + Real.sin (p₁.1 1) / 2 + p₁.2) -
          (-p₂.1 0 + Real.sin (p₂.1 1) / 2 + p₂.2)| ≤
          |p₁.1 0 - p₂.1 0| + |Real.sin (p₁.1 1) - Real.sin (p₂.1 1)| / 2 + |p₁.2 - p₂.2| := by
        calc |(-p₁.1 0 + Real.sin (p₁.1 1) / 2 + p₁.2) -
              (-p₂.1 0 + Real.sin (p₂.1 1) / 2 + p₂.2)|
            = |(-(p₁.1 0 - p₂.1 0) + (Real.sin (p₁.1 1) - Real.sin (p₂.1 1)) / 2) +
                (p₁.2 - p₂.2)| := by ring_nf
          _ ≤ |-(p₁.1 0 - p₂.1 0) + (Real.sin (p₁.1 1) - Real.sin (p₂.1 1)) / 2| +
                |p₁.2 - p₂.2| := abs_add_le _ _
          _ ≤ |-(p₁.1 0 - p₂.1 0)| + |(Real.sin (p₁.1 1) - Real.sin (p₂.1 1)) / 2| +
                |p₁.2 - p₂.2| := by gcongr; exact abs_add_le _ _
          _ = |p₁.1 0 - p₂.1 0| + |Real.sin (p₁.1 1) - Real.sin (p₂.1 1)| / 2 +
                |p₁.2 - p₂.2| := by
              rw [abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith
    have hc1 : |(piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 1| ≤ (3 / 2 : ℝ) * dist p₁ p₂ := by
      simp only [PiLp.sub_apply, piWitnessF, Matrix.cons_val_one, Matrix.cons_val_zero]
      have htri : |(-p₁.1 1 + Real.sin (p₁.1 0) / 2) -
          (-p₂.1 1 + Real.sin (p₂.1 0) / 2)| ≤
          |p₁.1 1 - p₂.1 1| + |Real.sin (p₁.1 0) - Real.sin (p₂.1 0)| / 2 := by
        calc |(-p₁.1 1 + Real.sin (p₁.1 0) / 2) - (-p₂.1 1 + Real.sin (p₂.1 0) / 2)|
            = |-(p₁.1 1 - p₂.1 1) + (Real.sin (p₁.1 0) - Real.sin (p₂.1 0)) / 2| := by ring_nf
          _ ≤ |-(p₁.1 1 - p₂.1 1)| + |(Real.sin (p₁.1 0) - Real.sin (p₂.1 0)) / 2| :=
              abs_add_le _ _
          _ = |p₁.1 1 - p₂.1 1| + |Real.sin (p₁.1 0) - Real.sin (p₂.1 0)| / 2 := by
              rw [abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      linarith
    have hsq0 : ((piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 0) ^ 2 ≤
        ((5 / 2 : ℝ) * dist p₁ p₂) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg ((piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 0)]) hc0
    have hsq1 : ((piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 1) ^ 2 ≤
        ((3 / 2 : ℝ) * dist p₁ p₂) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg ((piWitnessF p₁.1 p₁.2 - piWitnessF p₂.1 p₂.2) 1)]) hc1
    nlinarith [sq_nonneg (dist p₁ p₂)]
  have hu_bd : |piControlLaw piWitnessF piWitnessQ 2 p₁.1 p₁.2 -
      piControlLaw piWitnessF piWitnessQ 2 p₂.1 p₂.2| ≤ 5 * dist p₁ p₂ := by
    have hform (x : EuclideanSpace ℝ (Fin 2)) (l : ℝ) :
        piControlLaw piWitnessF piWitnessQ 2 x l = -2 * l - Real.sin (x 1) / 2 := by
      rw [piControlLaw_def, gradient_piWitnessQ, piWitnessQ, PiLp.inner_apply, Fin.sum_univ_two]
      simp [piWitnessF]
      ring
    rw [hform p₁.1 p₁.2, hform p₂.1 p₂.2]
    have hdiff : (-2 * p₁.2 - Real.sin (p₁.1 1) / 2) - (-2 * p₂.2 - Real.sin (p₂.1 1) / 2) =
        (-2) * (p₁.2 - p₂.2) + (Real.sin (p₂.1 1) - Real.sin (p₁.1 1)) / 2 := by ring
    rw [hdiff]
    calc |(-2) * (p₁.2 - p₂.2) + (Real.sin (p₂.1 1) - Real.sin (p₁.1 1)) / 2|
        ≤ |(-2) * (p₁.2 - p₂.2)| + |(Real.sin (p₂.1 1) - Real.sin (p₁.1 1)) / 2| :=
          abs_add_le _ _
      _ = 2 * |p₁.2 - p₂.2| + |Real.sin (p₁.1 1) - Real.sin (p₂.1 1)| / 2 := by
          rw [abs_mul, abs_div, abs_sub_comm (Real.sin (p₂.1 1))]
          norm_num
      _ ≤ 5 * dist p₁ p₂ := by linarith [dist_nonneg (x := p₁) (y := p₂)]
  exact max_le hF_bd hu_bd

/-- Non-vacuity witness on a genuine 2D nonlinear system in
`EuclideanSpace \mathbb{R} (\mathrm{Fin}\,2)`: the closed-loop trajectory initialized off the
manifold at `(!₂[1, 1], 1)` solves the P&I closed-loop ODE globally, exhibits exponential decay of
the storage function, and converges to the equilibrium `(0, 0)`. -/
theorem piNonlinear2D_witness :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ),
      x 0 ≠ 0 ∧ (x 0, lam 0) ∉ piManifold piWitnessPhi ∧
      (∀ t, HasDerivAt x (piWitnessF (x t) (lam t)) t) ∧
      (∀ t, HasDerivAt lam (piControlLaw piWitnessF piWitnessQ 2 (x t) (lam t)) t) ∧
      (∀ t ≥ 0, piStorage piWitnessQ (x t) (lam t) ≤
        piStorage piWitnessQ (x 0) (lam 0) * Real.exp (-2 * t)) ∧
      Tendsto (fun t ↦ (x t, lam t)) atTop (𝓝 (0, 0)) := by
  let Vcl := fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
    (piWitnessF p.1 p.2, piControlLaw piWitnessF piWitnessQ 2 p.1 p.2)
  let p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[1, 1], 1)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz Vcl lipschitzWith_piWitnessClosedLoop t p₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (γ t).1
  let lam : ℝ → ℝ := fun t ↦ (γ t).2
  have hγ0 : γ 0 = p₀ := by simp [γ]
  have hx0 : x 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x, hγ0, p₀] at h0
  have hnotmem : (x 0, lam 0) ∉ piManifold piWitnessPhi := by
    simp [x, lam, hγ0, p₀, piWitnessPhi]
    norm_num
  have hderiv : ∀ t, HasDerivAt γ (Vcl (γ t)) t :=
    TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_piWitnessClosedLoop p₀
  have hx_deriv : ∀ t, HasDerivAt x (piWitnessF (x t) (lam t)) t := fun t ↦ by
    have h := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivAt
      t (hderiv t)
    simp only [ContinuousLinearMap.coe_fst', Function.comp_def] at h
    convert h
  have hlam_deriv : ∀ t, HasDerivAt lam (piControlLaw piWitnessF piWitnessQ 2 (x t) (lam t)) t :=
    fun t ↦ by
      have h := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t)
      simp only [ContinuousLinearMap.coe_snd', Function.comp_def] at h
      convert h
  have hS : ∀ t ≥ 0, piStorage piWitnessQ (x t) (lam t) ≤
      piStorage piWitnessQ (x 0) (lam 0) * Real.exp (-2 * t) := fun t ht ↦ by
    simpa using piStorage_le_mul_exp (t₀ := 0) (α := 2) ht (fun s _ ↦ hx_deriv s)
      (fun s _ ↦ hlam_deriv s) (fun s _ ↦ differentiable_piWitnessQ (x s))
  have hlim : Tendsto (fun t ↦ (x t, lam t)) atTop (𝓝 (0, 0)) := by
    have h0 : piWitnessPhi 0 = 0 := by simp [piWitnessPhi]
    simpa [h0] using tendsto_pi_closedLoop (t₀ := 0) (α := 2) (c := 1 / 2) (L := 1)
      zero_lt_two (by norm_num) differentiable_piWitnessPhi piWitnessQ_eq_neg_phi
      piWitness_dissipative piWitness_lip (fun s _ ↦ hx_deriv s) (fun s _ ↦ hlam_deriv s)
  exact ⟨x, lam, hx0, hnotmem, hx_deriv, hlam_deriv, hS, hlim⟩

end Witness2D

end Papers.arxiv_2407_00780
