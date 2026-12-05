module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Fiaschi, Marco Cococcioni,
   "Informed deep hierarchical classification: a non-standard analysis inspired approach",
   arXiv:2409.16956 (v1), https://arxiv.org/abs/2409.16956v1. Original paper copyright (c) 2024
   Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present
   version of the manuscript"), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2409_16956.DeepNetworks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Detached Forward-Projection Topologies, Advantage Skip Connections, and Deep ReLU Descent

This module formalizes the computational-graph topologies of Section 4.3 (`Fig. 4–6`), the
advantage skip-connection architecture of Section 5.1 (`Fig. 11`), coordinatewise ReLU
differentiability, and callback-free finite-step hierarchical descent for arbitrarily deep
scaled-orthogonal active-ReLU LH-DNNs in Fiaschi and
Cococcioni, *"Informed deep hierarchical classification: a non-standard analysis inspired
approach"* (`arXiv:2409.16956v1`), under standard Lean axioms:

1. **Detached forward-projection blocks (`Fig. 4-6`, `main.tex:709-720, 762-771, 797-802`) and
   advantage skip-connection logits (`Fig. 11`, `main.tex:882-891`)**: `detachedForwardProj`,
   `detachedForwardProj_self`, `hasGradientAt_dotProduct_detachedForwardProj`,
   `hasGradientAt_shallowObjective_detached`, `advantageLogits`, `advantageLogits_self`,
   `hasGradientAt_advantageLogits_zero`, and `hasGradientAt_advantageLogits_succ`.
2. **Coordinatewise ReLU differentiability and 3-level shallow advantage witness**:
   `reluVec`, `reluGrad`, `diagonal_reluGrad_mul_self`, `reluVec_eventually_affine`,
   `hasFDerivAt_reluVec`, and `three_level_projected_relu_witness`.
3. **Callback-free scaled-orthogonal active-ReLU Theorem 6 and 3-layer deep witness**:
   `thm6_repaired_deepObjective_scaledOrthogonal_relu` proving exact finite-step primary
   invariance (to all orders in step size `t` on the open active-ReLU neighborhood) together with
   strict secondary and hyperreal `Multiobjective.epsilonWeightedObj` descent across `(L + 1)`
   shared ReLU layers, instantiated on a non-diagonal 3-layer ReLU network at a primary global
   minimum in `three_layer_deep_hdnn_witness`.

## Source correspondence

Anchored to `{main,supplementary}.tex` (`arXiv:2409.16956v1`):
`\label{fig:2obj_1layer}`, `\label{fig:hdnn_advantage}` (`main.tex:882-891`), and
`supplementary.tex:45-153`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16956

open Filter PaperLib.Optimization
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Detached forward projection, advantage skip topology, and 3-level ReLU witness -/

section ForwardProjectionAndRelu

/-- Detached forward projection block `A.kernelProj *ᵥ z + (A.pinv * A) *ᵥ z_sg` (`Fig. 4–6`). -/
noncomputable def detachedForwardProj {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (z z_sg : Fin m → ℝ) : Fin m → ℝ :=
  A.kernelProj *ᵥ z + (A.pinv * A) *ᵥ z_sg

/-- Definitional expansion of `detachedForwardProj`. -/
theorem detachedForwardProj_def {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (z z_sg : Fin m → ℝ) :
    detachedForwardProj A z z_sg = A.kernelProj *ᵥ z + (A.pinv * A) *ᵥ z_sg := rfl

/-- Evaluation lemma for `detachedForwardProj`. -/
@[simp, grind =]
theorem detachedForwardProj_apply {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (z z_sg : Fin m → ℝ) :
    detachedForwardProj A z z_sg = A.kernelProj *ᵥ z + (A.pinv * A) *ᵥ z_sg := rfl

/-- Forward-pass identity: setting `z_sg = z` recovers `z` identically. -/
theorem detachedForwardProj_self {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (z : Fin m → ℝ) :
    detachedForwardProj A z z = z := by
  rw [detachedForwardProj_def, add_comm, Matrix.pinv_mul_mulVec_add_kernelProj_mulVec]

/-- Exact gradient of `z ↦ θ_i ⬝ᵥ detachedForwardProj A z z_sg` on `EuclideanSpace ℝ (Fin m)`. -/
theorem hasGradientAt_dotProduct_detachedForwardProj {p m : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) (θ_i : Fin m → ℝ) (z_sg : Fin m → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦
        θ_i ⬝ᵥ detachedForwardProj A (WithLp.ofLp z) z_sg)
      (WithLp.toLp 2 (A.kernelProj *ᵥ θ_i)) z₀ := by
  have hlin : ∀ z : EuclideanSpace ℝ (Fin m),
      θ_i ⬝ᵥ detachedForwardProj A (WithLp.ofLp z) z_sg =
        ⟪WithLp.toLp 2 (A.kernelProj *ᵥ θ_i), z⟫_ℝ + θ_i ⬝ᵥ ((A.pinv * A) *ᵥ z_sg) := fun z ↦ by
    rw [detachedForwardProj_def, dotProduct_add, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_kernelProj, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simp_rw [hlin]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
    (WithLp.toLp 2 (A.kernelProj *ᵥ θ_i))).hasFDerivAt).add_const _

/-- Backpropagating through `detachedForwardProj` with fixed `z_sg` reproduces `projectedUpdate`. -/
theorem hasGradientAt_shallowObjective_detached {p m d : ℕ}
    (A : Matrix (Fin p) (Fin m) ℝ) {L : ℝ → ℝ} {ρ : (Fin m → ℝ) → Fin m → ℝ}
    {θ_i : Fin m → ℝ} {θs : Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    {z_sg : Fin m → ℝ} {ℓ' : ℝ} {dρ : Fin m → ℝ}
    (hL : HasDerivAt L ℓ' (θ_i ⬝ᵥ detachedForwardProj A (ρ (θs *ᵥ x)) z_sg))
    (hρ : HasFDerivAt ρ (Matrix.diagonal dρ).mulVecLin.toContinuousLinearMap (θs *ᵥ x)) :
    HasGradientAt (fun θ ↦ L (θ_i ⬝ᵥ detachedForwardProj A (ρ (θ *ᵥ x)) z_sg))
      (projectedUpdate ℓ' (Matrix.diagonal dρ) A.kernelProj θ_i x) θs := by
  let c : ℝ := θ_i ⬝ᵥ ((A.pinv * A) *ᵥ z_sg)
  let L_shift : ℝ → ℝ := fun s ↦ L (s + c)
  have hfun : (fun θ ↦ L (θ_i ⬝ᵥ detachedForwardProj A (ρ (θ *ᵥ x)) z_sg)) =
      (fun θ ↦ shallowObjective L_shift ρ (A.kernelProj *ᵥ θ_i) θ x) := by
    ext θ; simp only [shallowObjective_apply, L_shift, c, detachedForwardProj_def, dotProduct_add,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_kernelProj]
  have heval : (A.kernelProj *ᵥ θ_i) ⬝ᵥ ρ (θs *ᵥ x) + c =
      θ_i ⬝ᵥ detachedForwardProj A (ρ (θs *ᵥ x)) z_sg := by
    simp only [c, detachedForwardProj_def, dotProduct_add, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_kernelProj]
  rw [← heval] at hL
  have hL' : HasDerivAt L_shift ℓ' ((A.kernelProj *ᵥ θ_i) ⬝ᵥ ρ (θs *ᵥ x)) := by
    simpa [L_shift, Function.comp_def] using hL.comp ((A.kernelProj *ᵥ θ_i) ⬝ᵥ ρ (θs *ᵥ x))
      ((hasDerivAt_id ((A.kernelProj *ᵥ θ_i) ⬝ᵥ ρ (θs *ᵥ x))).add_const c)
  rw [hfun]; exact hasGradientAt_shallowObjective hL' hρ

/-- Advantage skip-connection logits (`Fig. 11`). -/
noncomputable def advantageLogits {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ)
    (z z_sg : Fin m → ℝ) (y_sg : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (θ_heads 0 ⬝ᵥ z) fun i ↦
    θ_heads i.succ ⬝ᵥ
        detachedForwardProj
          (multiRowProjMatrix D (fun j : Fin (i.1 + 1) ↦ θ_heads ⟨j.1, by omega⟩)) z z_sg +
      B i (y_sg i)

/-- Level-0 formula for `advantageLogits`. -/
@[simp, grind =]
theorem advantageLogits_zero {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ)
    (z z_sg : Fin m → ℝ) (y_sg : Fin n → ℝ) :
    advantageLogits θ_heads D B z z_sg y_sg 0 = θ_heads 0 ⬝ᵥ z := rfl

/-- Successor-level formula for `advantageLogits`. -/
@[simp, grind =]
theorem advantageLogits_succ {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ)
    (z z_sg : Fin m → ℝ) (y_sg : Fin n → ℝ) (i : Fin n) :
    advantageLogits θ_heads D B z z_sg y_sg i.succ =
      θ_heads i.succ ⬝ᵥ
          detachedForwardProj
            (multiRowProjMatrix D (fun j : Fin (i.1 + 1) ↦ θ_heads ⟨j.1, by omega⟩)) z z_sg +
        B i (y_sg i) := rfl

/-- Forward-pass identity for `advantageLogits`. -/
theorem advantageLogits_self {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ) (z : Fin m → ℝ)
    (y_fwd : Fin (n + 1) → ℝ)
    (h0 : y_fwd 0 = θ_heads 0 ⬝ᵥ z)
    (hsucc : ∀ i : Fin n, y_fwd i.succ = θ_heads i.succ ⬝ᵥ z + B i (y_fwd i.castSucc)) :
    advantageLogits θ_heads D B z z (fun i ↦ y_fwd i.castSucc) = y_fwd := by
  ext k; refine Fin.cases (by simp [h0]) (fun i ↦ ?_) k
  rw [advantageLogits_succ, detachedForwardProj_self, hsucc i]

/-- Exact gradient wrt `z` of `advantageLogits` at level `0`. -/
theorem hasGradientAt_advantageLogits_zero {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ)
    (z_sg : Fin m → ℝ) (y_sg : Fin n → ℝ) (z₀ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦
        advantageLogits θ_heads D B (WithLp.ofLp z) z_sg y_sg 0)
      (WithLp.toLp 2 (θ_heads 0)) z₀ := by
  have hlin : ∀ z : EuclideanSpace ℝ (Fin m),
      advantageLogits θ_heads D B (WithLp.ofLp z) z_sg y_sg 0 =
        ⟪WithLp.toLp 2 (θ_heads 0), z⟫_ℝ := fun z ↦ by
    rw [advantageLogits_zero, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simp_rw [hlin]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
    (WithLp.toLp 2 (θ_heads 0))).hasFDerivAt

/-- Exact gradient wrt `z` of `advantageLogits` at level `i + 1`. -/
theorem hasGradientAt_advantageLogits_succ {n m : ℕ} (θ_heads : Fin (n + 1) → Fin m → ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (B : Fin n → ℝ → ℝ)
    (z_sg : Fin m → ℝ) (y_sg : Fin n → ℝ) (i : Fin n) (z₀ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin m) ↦
        advantageLogits θ_heads D B (WithLp.ofLp z) z_sg y_sg i.succ)
      (WithLp.toLp 2
        ((multiRowProjMatrix D (fun j : Fin (i.1 + 1) ↦ θ_heads ⟨j.1, by omega⟩)).kernelProj *ᵥ
          θ_heads i.succ))
      z₀ := by
  simp_rw [advantageLogits_succ]
  exact (hasGradientAt_dotProduct_detachedForwardProj
    (multiRowProjMatrix D (fun j : Fin (i.1 + 1) ↦ θ_heads ⟨j.1, by omega⟩))
    (θ_heads i.succ) z_sg z₀).add_const (B i (y_sg i))

/-- Coordinatewise ReLU activation `max (k i) 0`. -/
def reluVec {m : ℕ} (k : Fin m → ℝ) : Fin m → ℝ := fun i ↦ max (k i) 0

/-- Coordinatewise ReLU subgradient indicator `1` on `k i > 0` and `0` otherwise. -/
noncomputable def reluGrad {m : ℕ} (k : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if 0 < k i then 1 else 0

/-- Diagonal Jacobian of coordinatewise ReLU is unconditionally idempotent. -/
theorem diagonal_reluGrad_mul_self {m : ℕ} (k : Fin m → ℝ) :
    Matrix.diagonal (reluGrad k) * Matrix.diagonal (reluGrad k) = Matrix.diagonal (reluGrad k) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp only [reluGrad]
  split_ifs <;> norm_num

/-- Away from coordinate hyperplanes (`∀ i, k₀ i ≠ 0`), `reluVec` is locally affine near `k₀`. -/
theorem reluVec_eventually_affine {m : ℕ} {k₀ : Fin m → ℝ} (hk₀ : ∀ i : Fin m, k₀ i ≠ 0) :
    ∀ᶠ k in 𝓝 k₀, reluVec k = reluVec k₀ + Matrix.diagonal (reluGrad k₀) *ᵥ (k - k₀) := by
  have hcoord : ∀ i : Fin m, ∀ᶠ k in 𝓝 k₀,
      reluVec k i = reluVec k₀ i + (Matrix.diagonal (reluGrad k₀) *ᵥ (k - k₀)) i := fun i ↦ by
    have hcont : Continuous fun k : Fin m → ℝ ↦ k i := continuous_apply i
    rcases lt_or_gt_of_ne (hk₀ i) with hneg | hpos
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)] with k hk
      simp [reluVec, reluGrad, Matrix.mulVec_diagonal, hk.le, hneg.le, not_lt_of_gt hneg]
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with k hk
      simp [reluVec, reluGrad, Matrix.mulVec_diagonal, hk.le, hpos.le, hpos]
  filter_upwards [eventually_all.mpr hcoord] with k hk; ext i; exact hk i

/-- Coordinatewise ReLU is Fréchet differentiable away from `{k | ∃ i, k i = 0}`. -/
theorem hasFDerivAt_reluVec {m : ℕ} {k₀ : Fin m → ℝ} (hk₀ : ∀ i : Fin m, k₀ i ≠ 0) :
    HasFDerivAt reluVec (Matrix.diagonal (reluGrad k₀)).mulVecLin.toContinuousLinearMap k₀ := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Matrix.diagonal (reluGrad k₀)).mulVecLin.toContinuousLinearMap
  have hlin : HasFDerivAt (fun k : Fin m → ℝ ↦ reluVec k₀ + L (k - k₀)) L k₀ := by
    have heq : (fun k : Fin m → ℝ ↦ reluVec k₀ + L (k - k₀)) =
        (fun k : Fin m → ℝ ↦ L k + (reluVec k₀ - L k₀)) := by
      ext k i
      simp only [Pi.add_apply, Pi.sub_apply, map_sub]
      ring
    rw [heq]
    exact L.hasFDerivAt.add_const (reluVec k₀ - L k₀)
  exact hlin.congr_of_eventuallyEq (reluVec_eventually_affine hk₀)

/-- **Concrete 3-level hierarchical ReLU witness (`m = 3`, `n = 3`, `d = 2`)**: instantiates
`detachedForwardProj`, `advantageLogits`, `hasFDerivAt_reluVec`, `prop2_repaired_multiobjective`,
and `prop2_hidden_dim_remark` on `Fin 3 → ℝ` with strict hierarchical descent at levels 1, 2. -/
theorem three_level_projected_relu_witness :
    let x : Fin 2 → ℝ := ![1, 1]
    let θs : Matrix (Fin 3) (Fin 2) ℝ := ![ ![1, 0], ![1, 1], ![1, 2] ]
    let θ_heads : Fin 3 → Fin 3 → ℝ := ![ ![1, 1, 0], ![0, 1, 1], ![1, 0, 1] ]
    let L : Fin 3 → ℝ → ℝ := fun _ u ↦ u ^ 2 / 2
    let B : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then 2 * t else -t
    let k₀ : Fin 3 → ℝ := θs *ᵥ x
    let z₀ : Fin 3 → ℝ := reluVec k₀
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (reluGrad k₀)
    let A₁ := multiRowProjMatrix D (fun j : Fin 1 ↦ θ_heads ⟨j.1, by omega⟩)
    let A₂ := multiRowProjMatrix D (fun j : Fin 2 ↦ θ_heads ⟨j.1, by omega⟩)
    let y_fwd : Fin 3 → ℝ := ![3, 11, -7]
    let f : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ → ℝ :=
      fun j θ ↦ shallowObjective (L j) reluVec (θ_heads j) θ x
    let δbar₁ := projectedUpdate (θ_heads 1 ⬝ᵥ z₀) D A₁.kernelProj (θ_heads 1) x
    let δbar₂ := projectedUpdate (θ_heads 2 ⬝ᵥ z₀) D A₂.kernelProj (θ_heads 2) x
    k₀ = ![1, 2, 3] ∧
      z₀ = ![1, 2, 3] ∧
      D = 1 ∧
      HasFDerivAt reluVec D.mulVecLin.toContinuousLinearMap k₀ ∧
      A₁.kernelProj ≠ 0 ∧
      A₂.kernelProj ≠ 0 ∧
      A₁.kernelProj *ᵥ θ_heads 1 = ![-(1 / 2 : ℝ), 1 / 2, 1] ∧
      A₂.kernelProj *ᵥ θ_heads 2 = ![2 / 3, -(2 / 3), 2 / 3] ∧
      detachedForwardProj A₁ z₀ z₀ = z₀ ∧
      detachedForwardProj A₂ z₀ z₀ = z₀ ∧
      advantageLogits θ_heads D B z₀ z₀ (fun i ↦ y_fwd i.castSucc) = y_fwd ∧
      (∀ z : EuclideanSpace ℝ (Fin 3),
        HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
            (fun i ↦ y_fwd i.castSucc) 0) (WithLp.toLp 2 ![1, 1, 0]) z ∧
          HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
              (fun i ↦ y_fwd i.castSucc) 1)
            (WithLp.toLp 2 ![-(1 / 2 : ℝ), 1 / 2, 1]) z ∧
          HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
              (fun i ↦ y_fwd i.castSucc) 2)
            (WithLp.toLp 2 ![2 / 3, -(2 / 3), 2 / 3]) z) ∧
      ((∀ j : Fin 3, j < 1 → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • δbar₁) = f j θs) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) (θs - t • δbar₁) <
            Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) θs) ∧
      ((∀ j : Fin 3, j < 2 → ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (θs - t • δbar₂) = f j θs) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ),
          Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) (θs - t • δbar₂) <
            Multiobjective.epsilonWeightedObj (fun θ j ↦ f j θ) θs) := by
  intro x θs θ_heads L B k₀ z₀ D A₁ A₂ y_fwd f δbar₁ δbar₂
  have hk₀ : k₀ = ![1, 2, 3] := by
    ext i; fin_cases i <;> norm_num [k₀, θs, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz₀ : z₀ = ![1, 2, 3] := by ext i; fin_cases i <;> simp [z₀, hk₀, reluVec]
  have hD : D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, hk₀, reluGrad]
  have hk₀_ne : ∀ i : Fin 3, k₀ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [hk₀]
  have hrelu := hasFDerivAt_reluVec hk₀_ne
  have hA₁ne : A₁.kernelProj ≠ 0 := (prop2_hidden_dim_remark A₁).1 (by norm_num)
  have hA₂ne : A₂.kernelProj ≠ 0 := (prop2_hidden_dim_remark A₂).1 (by norm_num)
  have hP₁θ : A₁.kernelProj *ᵥ θ_heads 1 = ![-(1 / 2 : ℝ), 1 / 2, 1] := by
    have hA₁eq : A₁ = rowProjMatrix 1 ![1, 1, 0] := by
      ext r c; fin_cases r; fin_cases c <;>
        simp [A₁, hD, θ_heads, rowProjMatrix_apply, multiRowProjMatrix_apply]
    have hv_ne : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0] ≠ 0 := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hvv : ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0]) ⬝ᵥ
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 0]) = 2 := by
      norm_num [dotProduct, Fin.sum_univ_three]
    rw [hA₁eq, rowProjMatrix_def, Matrix.kernelProj_rowVec_eq_one_sub hv_ne, hvv]
    ext i; (fin_cases i <;>
      simp [θ_heads, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]); norm_num
  have hP₂θ : A₂.kernelProj *ᵥ θ_heads 2 = ![2 / 3, -(2 / 3), 2 / 3] := by
    let v₂ : Fin 3 → ℝ := ![2 / 3, -(2 / 3), 2 / 3]
    have hv₂_ker : A₂ *ᵥ v₂ = 0 := by
      ext r; fin_cases r <;>
        simp [A₂, hD, θ_heads, v₂, multiRowProjMatrix_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    have hfix := (Matrix.kernelProj_mulVec_eq_self_iff_mulVec_eq_zero A₂ v₂).mpr hv₂_ker
    have hdecomp : θ_heads 2 = v₂ + A₂ᵀ *ᵥ ![1 / 3, 1 / 3] := by
      ext i; fin_cases i <;>
        (simp [A₂, hD, θ_heads, v₂, multiRowProjMatrix_apply, Matrix.mulVec, dotProduct,
          Matrix.one_apply, Fin.sum_univ_two]; norm_num)
    calc A₂.kernelProj *ᵥ θ_heads 2
          = A₂.kernelProj *ᵥ v₂ + (A₂.kernelProj * A₂ᵀ) *ᵥ ![1 / 3, 1 / 3] := by
            rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      _ = v₂ := by rw [hfix, Matrix.kernelProj_mul_transpose, Matrix.zero_mulVec, add_zero]
  have hadv : advantageLogits θ_heads D B z₀ z₀ (fun i ↦ y_fwd i.castSucc) = y_fwd := by
    refine advantageLogits_self θ_heads D B z₀ y_fwd
      (by norm_num [hz₀, y_fwd, θ_heads, dotProduct, Fin.sum_univ_three]) (fun i ↦ ?_)
    fin_cases i <;> norm_num [hz₀, y_fwd, θ_heads, B, dotProduct, Fin.sum_univ_three]
  have hgrads : ∀ z : EuclideanSpace ℝ (Fin 3),
      HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
          (fun i ↦ y_fwd i.castSucc) 0) (WithLp.toLp 2 ![1, 1, 0]) z ∧
        HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
            (fun i ↦ y_fwd i.castSucc) 1) (WithLp.toLp 2 ![-(1 / 2 : ℝ), 1 / 2, 1]) z ∧
        HasGradientAt (fun w ↦ advantageLogits θ_heads D B (WithLp.ofLp w) z₀
            (fun i ↦ y_fwd i.castSucc) 2) (WithLp.toLp 2 ![2 / 3, -(2 / 3), 2 / 3]) z := by
    intro z
    have h0 := hasGradientAt_advantageLogits_zero θ_heads D B z₀ (fun i ↦ y_fwd i.castSucc) z
    have h1 := hasGradientAt_advantageLogits_succ θ_heads D B z₀ (fun i ↦ y_fwd i.castSucc) 0 z
    have h2 := hasGradientAt_advantageLogits_succ θ_heads D B z₀ (fun i ↦ y_fwd i.castSucc) 1 z
    have hg1 : WithLp.toLp 2
        ((multiRowProjMatrix D (fun j : Fin ((0 : Fin 2).1 + 1) ↦
          θ_heads ⟨j.1, by omega⟩)).kernelProj *ᵥ θ_heads (0 : Fin 2).succ) =
        WithLp.toLp 2 ![-(1 / 2 : ℝ), 1 / 2, 1] := congrArg (WithLp.toLp 2) hP₁θ
    have hg2 : WithLp.toLp 2
        ((multiRowProjMatrix D (fun j : Fin ((1 : Fin 2).1 + 1) ↦
          θ_heads ⟨j.1, by omega⟩)).kernelProj *ᵥ θ_heads (1 : Fin 2).succ) =
        WithLp.toLp 2 ![2 / 3, -(2 / 3), 2 / 3] := congrArg (WithLp.toLp 2) hP₂θ
    exact ⟨h0, hg1 ▸ h1, hg2 ▸ h2⟩
  have hL_deriv : ∀ j : Fin 3,
      HasDerivAt (L j) (θ_heads j ⬝ᵥ z₀) (θ_heads j ⬝ᵥ reluVec (θs *ᵥ x)) := fun j ↦ by
    let u₀ : ℝ := θ_heads j ⬝ᵥ reluVec (θs *ᵥ x)
    exact ((hasDerivAt_pow 2 u₀).div_const 2).congr_deriv (by change 2 * u₀ ^ 1 / 2 = u₀; ring)
  have haff_dir : ∀ v : Fin 3 → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      reluVec (θs *ᵥ x - t • v) = reluVec (θs *ᵥ x) - t • (D *ᵥ v) := fun v ↦ by
    have htend : Tendsto (fun t : ℝ ↦ k₀ - t • v) (𝓝[>] (0 : ℝ)) (𝓝 k₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.mpr fun r ↦ ?_)
      have hsub : Tendsto (fun t : ℝ ↦ k₀ r - t * v r) (𝓝 (0 : ℝ)) (𝓝 (k₀ r - (0 : ℝ) * v r)) :=
        tendsto_const_nhds.sub (tendsto_id.mul_const (v r))
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, sub_zero] using hsub
    filter_upwards [htend.eventually (reluVec_eventually_affine hk₀_ne)] with t ht
    simpa [k₀, D, sub_eq_add_neg, Matrix.mulVec_neg, Matrix.mulVec_smul] using ht
  have hx_ne : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have h₁ := prop2_repaired_multiobjective (L := L) (ρ := reluVec) (θ_heads := θ_heads)
    (θs := θs) (x := x) (ℓ' := fun j ↦ θ_heads j ⬝ᵥ z₀) (dρ := reluGrad k₀) (1 : Fin 3)
    (diagonal_reluGrad_mul_self k₀) hL_deriv hrelu
  have hp₁ : A₁.kernelProj *ᵥ (D *ᵥ θ_heads 1) ≠ 0 := fun h ↦ by
    have h' := congrFun h 2
    rw [show A₁.kernelProj *ᵥ (D *ᵥ θ_heads 1) = A₁.kernelProj *ᵥ θ_heads 1 by
      rw [hD, Matrix.one_mulVec], hP₁θ] at h'; norm_num at h'
  have hdesc₁ := h₁.2.2.2.2.2.2.2 (haff_dir (δbar₁ *ᵥ x))
  have h₂ := prop2_repaired_multiobjective (L := L) (ρ := reluVec) (θ_heads := θ_heads)
    (θs := θs) (x := x) (ℓ' := fun j ↦ θ_heads j ⬝ᵥ z₀) (dρ := reluGrad k₀) (2 : Fin 3)
    (diagonal_reluGrad_mul_self k₀) hL_deriv hrelu
  have hp₂ : A₂.kernelProj *ᵥ (D *ᵥ θ_heads 2) ≠ 0 := fun h ↦ by
    have h' := congrFun h 0
    rw [show A₂.kernelProj *ᵥ (D *ᵥ θ_heads 2) = A₂.kernelProj *ᵥ θ_heads 2 by
      rw [hD, Matrix.one_mulVec], hP₂θ] at h'; norm_num at h'
  have hdesc₂ := h₂.2.2.2.2.2.2.2 (haff_dir (δbar₂ *ᵥ x))
  have hℓ₁ : θ_heads 1 ⬝ᵥ z₀ ≠ 0 := by norm_num [hz₀, θ_heads, dotProduct, Fin.sum_univ_three]
  have hℓ₂ : θ_heads 2 ⬝ᵥ z₀ ≠ 0 := by norm_num [hz₀, θ_heads, dotProduct, Fin.sum_univ_three]
  refine ⟨hk₀, hz₀, hD, hrelu, hA₁ne, hA₂ne, hP₁θ, hP₂θ,
    detachedForwardProj_self A₁ z₀, detachedForwardProj_self A₂ z₀, hadv, hgrads,
    ⟨hdesc₁.1, hdesc₁.2 (h₁.2.2.2.2.2.2.1 hℓ₁ hx_ne hp₁)⟩,
    ⟨hdesc₂.1, hdesc₂.2 (h₂.2.2.2.2.2.2.1 hℓ₂ hx_ne hp₂)⟩⟩

end ForwardProjectionAndRelu

/-! ### 2. Callback-free deep scaled-orthogonal ReLU Theorem 6 and 3-layer ReLU witness -/

section DeepScaledOrthogonalRelu

private lemma continuous_reluVec {m : ℕ} : Continuous (reluVec (m := m)) :=
  continuous_pi fun r ↦ (continuous_apply r).max continuous_const

private lemma continuous_sub_smul_mulVec {m : ℕ} (W₀ Δ : Matrix (Fin m) (Fin m) ℝ)
    {g : ℝ → Fin m → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ ↦ (W₀ - t • Δ) *ᵥ g t) := by
  have h : (fun t : ℝ ↦ (W₀ - t • Δ) *ᵥ g t) =
      (fun t : ℝ ↦ W₀ *ᵥ g t - t • (Δ *ᵥ g t)) := by
    ext t r; simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [h]
  exact (W₀.mulVecLin.toContinuousLinearMap.continuous.comp hg).sub
    (continuous_id.smul (Δ.mulVecLin.toContinuousLinearMap.continuous.comp hg))

private lemma continuous_deepForward_relu : ∀ {L m : ℕ}
    (W δ : Fin L → Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ),
    Continuous (fun t : ℝ ↦
      deepForward (L := L) (d := fun _ ↦ m) (fun ℓ ↦ W ℓ - t • δ ℓ) (fun _ ↦ reluVec) x)
  | 0, _, _, _, _ => continuous_const
  | L + 1, _, W, δ, x =>
    continuous_reluVec.comp (continuous_sub_smul_mulVec
      (W ⟨0, Nat.zero_lt_succ L⟩) (δ ⟨0, Nat.zero_lt_succ L⟩)
      (continuous_deepForward_relu (fun r ↦ W r.succ) (fun r ↦ δ r.succ) x))

private lemma continuous_deepLayerInput_relu : ∀ {L m : ℕ}
    (W δ : Fin L → Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) (ℓ : Fin L),
    Continuous (fun t : ℝ ↦
      deepLayerInput (L := L) (d := fun _ ↦ m) (fun r ↦ W r - t • δ r) (fun _ ↦ reluVec) x ℓ)
  | 0, _, _, _, _, ℓ => Fin.elim0 ℓ
  | L + 1, _, W, δ, x, ⟨0, _⟩ =>
    continuous_deepForward_relu (L := L) (fun r ↦ W r.succ) (fun r ↦ δ r.succ) x
  | L + 1, _, W, δ, x, ⟨j + 1, hj⟩ =>
    continuous_deepLayerInput_relu (L := L) (fun r ↦ W r.succ) (fun r ↦ δ r.succ) x
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private lemma deepForward_reluVec_eq_id_of_pos : ∀ {L m : ℕ}
    (W' : Fin L → Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ),
    (∀ (ℓ : Fin L) (r : Fin m),
      0 < deepPreAct (L := L) (d := fun _ ↦ m) W' (fun _ ↦ reluVec) x ℓ r) →
    deepForward (L := L) (d := fun _ ↦ m) W' (fun _ ↦ reluVec) x =
      deepForward (L := L) (d := fun _ ↦ m) W' (fun _ ↦ id) x
  | 0, _, _, _, _ => rfl
  | L + 1, m, W', x, hpos => by
    have htail : deepForward (L := L) (d := fun _ ↦ m) (fun q ↦ W' q.succ) (fun _ ↦ reluVec) x =
        deepForward (L := L) (d := fun _ ↦ m) (fun q ↦ W' q.succ) (fun _ ↦ id) x :=
      deepForward_reluVec_eq_id_of_pos (fun q ↦ W' q.succ) x (fun q r ↦ hpos q.succ r)
    have htop := hpos ⟨0, Nat.zero_lt_succ L⟩
    change reluVec (W' ⟨0, Nat.zero_lt_succ L⟩ *ᵥ
        deepForward (L := L) (d := fun _ ↦ m) (fun q ↦ W' q.succ) (fun _ ↦ reluVec) x) =
      W' ⟨0, Nat.zero_lt_succ L⟩ *ᵥ
        deepForward (L := L) (d := fun _ ↦ m) (fun q ↦ W' q.succ) (fun _ ↦ id) x
    ext r
    have hr : 0 ≤ (W' ⟨0, Nat.zero_lt_succ L⟩ *ᵥ
        deepForward (L := L) (d := fun _ ↦ m) (fun q ↦ W' q.succ) (fun _ ↦ reluVec) x) r :=
      (htop r).le
    rw [reluVec, max_eq_left hr, htail]

private lemma vecMulVec_mulVec {m k : ℕ} (u : Fin m → ℝ) (z x : Fin k → ℝ) :
    Matrix.vecMulVec u z *ᵥ x = (z ⬝ᵥ x) • u := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma exists_deepForward_id_update_eq_add_smul : ∀ {L m : ℕ}
    (W : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ)
    (c : Fin (L + 1) → ℝ)
    (_horth : ∀ ℓ : Fin (L + 1), W ℓ * (W ℓ)ᵀ = c ℓ • (1 : Matrix (Fin m) (Fin m) ℝ))
    (a t : ℝ) (u : Fin m → ℝ)
    (z_in : Fin (L + 1) → Fin m → ℝ) (x : Fin m → ℝ),
    ∃ α : ℝ,
      deepForward (L := L + 1) (d := fun _ ↦ m)
        (fun ℓ ↦ W ℓ - t • (a • Matrix.vecMulVec
          (deepBackpropVec (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ 1) u ℓ) (z_in ℓ)))
        (fun _ ↦ id) x =
      deepForward (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ id) x + α • u
  | 0, _, W, _, _, a, t, u, z_in, x => by
    refine ⟨-(t * (a * (z_in 0 ⬝ᵥ x))), ?_⟩
    change (W 0 - t • (a • Matrix.vecMulVec u (z_in 0))) *ᵥ x =
      W 0 *ᵥ x + (-(t * (a * (z_in 0 ⬝ᵥ x)))) • u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  | L + 1, m, W, c, horth, a, t, u, z_in, x => by
    let z0 : Fin (L + 2) := ⟨0, Nat.zero_lt_succ (L + 1)⟩
    obtain ⟨α', hα'⟩ := exists_deepForward_id_update_eq_add_smul (L := L)
      (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ c r.succ)
      (fun r : Fin (L + 1) ↦ horth r.succ) a t ((W z0)ᵀ *ᵥ u)
      (fun r : Fin (L + 1) ↦ z_in r.succ) x
    have htail_eq : (fun r : Fin (L + 1) ↦ W r.succ - t • (a • Matrix.vecMulVec
        (deepBackpropVec (L := L + 2) (d := fun _ ↦ m) W (fun _ ↦ 1) u r.succ) (z_in r.succ))) =
      (fun r : Fin (L + 1) ↦ W r.succ - t • (a • Matrix.vecMulVec
        (deepBackpropVec (L := L + 1) (d := fun _ ↦ m) (fun q : Fin (L + 1) ↦ W q.succ)
          (fun _ ↦ 1) ((W z0)ᵀ *ᵥ u) r) (z_in r.succ))) := by
      funext r
      have hbp : deepBackpropVec (L := L + 2) (d := fun _ ↦ m) W (fun _ ↦ 1) u r.succ =
          deepBackpropVec (L := L + 1) (d := fun _ ↦ m) (fun q : Fin (L + 1) ↦ W q.succ)
            (fun _ ↦ 1) ((W z0)ᵀ *ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ u)) r := rfl
      rw [hbp, Matrix.one_mulVec]
    let y_t := deepForward (L := L + 1) (d := fun _ ↦ m)
      (fun r : Fin (L + 1) ↦ W r.succ - t • (a • Matrix.vecMulVec
        (deepBackpropVec (L := L + 2) (d := fun _ ↦ m) W (fun _ ↦ 1) u r.succ) (z_in r.succ)))
      (fun _ ↦ id) x
    let y_0 := deepForward (L := L + 1) (d := fun _ ↦ m)
      (fun r : Fin (L + 1) ↦ W r.succ) (fun _ ↦ id) x
    have hy : y_t = y_0 + α' • ((W z0)ᵀ *ᵥ u) := by
      dsimp only [y_t, y_0]; rwa [htail_eq]
    refine ⟨α' * c z0 - t * (a * (z_in z0 ⬝ᵥ y_t)), ?_⟩
    change (W z0 - t • (a • Matrix.vecMulVec u (z_in z0))) *ᵥ y_t =
      W z0 *ᵥ y_0 + (α' * c z0 - t * (a * (z_in z0 ⬝ᵥ y_t))) • u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, hy,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, horth z0,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma deepTailSens_mul_transpose_of_scaledOrthogonal : ∀ {L m : ℕ}
    (W : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ)
    (c : Fin (L + 1) → ℝ)
    (_horth : ∀ ℓ : Fin (L + 1), W ℓ * (W ℓ)ᵀ = c ℓ • (1 : Matrix (Fin m) (Fin m) ℝ))
    (D : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ)
    (_hD : ∀ ℓ : Fin (L + 1), D ℓ = 1)
    (ℓ : Fin (L + 1)),
    ∃ s : ℝ,
      deepTailSens (L := L) (d := fun _ ↦ m) W D ℓ *
        (deepTailSens (L := L) (d := fun _ ↦ m) W D ℓ)ᵀ =
        s • (1 : Matrix (Fin m) (Fin m) ℝ)
  | 0, m, _, _, _, _, _, ⟨0, _⟩ =>
    ⟨1, by
      change (1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ =
        (1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
      simp⟩
  | _ + 1, m, _, _, _, _, _, ⟨0, _⟩ =>
    ⟨1, by
      change (1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ =
        (1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
      simp⟩
  | 0, _, _, _, _, _, _, ⟨_ + 1, hj⟩ => absurd hj (by omega)
  | L + 1, m, W, c, horth, D, hD, ⟨j + 1, hj⟩ => by
    have hj' : j < L + 1 := by omega
    obtain ⟨s', hs'⟩ := deepTailSens_mul_transpose_of_scaledOrthogonal (L := L)
      (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ c r.succ)
      (fun r : Fin (L + 1) ↦ horth r.succ) (fun r : Fin (L + 1) ↦ D r.succ)
      (fun r : Fin (L + 1) ↦ hD r.succ) ⟨j, hj'⟩
    let z0 : Fin (L + 2) := ⟨0, Nat.zero_lt_succ (L + 1)⟩
    let z1 : Fin (L + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ L)⟩
    let S' := deepTailSens (L := L) (d := fun _ ↦ m)
      (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ D r.succ) ⟨j, hj'⟩
    refine ⟨s' * c z0, ?_⟩
    change (W z0 * (D z1)ᵀ * S') * (W z0 * (D z1)ᵀ * S')ᵀ =
      (s' * c z0) • (1 : Matrix (Fin m) (Fin m) ℝ)
    rw [hD z1, Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_mul]
    calc (W z0 * S') * (S'ᵀ * (W z0)ᵀ)
          = W z0 * (S' * S'ᵀ) * (W z0)ᵀ := by simp only [Matrix.mul_assoc]
      _ = W z0 * (s' • (1 : Matrix (Fin m) (Fin m) ℝ)) * (W z0)ᵀ := by rw [hs']
      _ = (s' * c z0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, horth z0, smul_smul]

private lemma epsilonWeightedObj_lt_of_toLex_lt {U : Type*} {n : ℕ} (J : U → Fin n → ℝ)
    {u₁ u₂ : U} (h : toLex (J u₁) < toLex (J u₂)) :
    Multiobjective.epsilonWeightedObj J u₁ < Multiobjective.epsilonWeightedObj J u₂ := by
  refine (Multiobjective.nonArchWeightedObj_lt_iff_toLex_lt Hyperreal.coeRingHom
    (fun i ↦ pow_pos Hyperreal.epsilon_pos _) (fun i _ ↦ ?_) J u₁ u₂).mpr h
  have hdiv : Hyperreal.epsilon ^ (i.1 + 1) / Hyperreal.epsilon ^ i.1 = Hyperreal.epsilon := by
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ Hyperreal.epsilon_ne_zero)]
  simpa only [Fin.val_mk, hdiv] using Hyperreal.archimedeanClassMk_epsilon_pos

/-- **Repaired Theorem 6 for deep scaled-orthogonal active-ReLU LH-DNNs**: for any
`(L + 1)`-layer, `n`-objective ReLU LH-DNN (`ρ = fun _ ↦ reluVec`)
with scaled row-orthogonal hidden weights (`W ℓ * (W ℓ)ᵀ = c ℓ • 1`) and strictly positive
pre-activations across all layers (`0 < deepPreAct W (fun _ ↦ reluVec) x ℓ r`), simultaneous
`(L + 1)`-layer updates `fun ℓ ↦ W ℓ - t • δ ℓ` along the top-projected head `P *ᵥ θ_heads i`
require **zero** local-constancy callbacks and guarantee on `𝓝[>] (0 : ℝ)`:
1. exact finite-step invariance `f j (fun ℓ ↦ W ℓ - t • δ ℓ) = f j W` (to all polynomial orders
   in `t`) for every higher-priority objective `j < i`;
2. exact layerwise self-alignment `⟪δ ℓ, G i ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2` and joint directional derivative
   `- ∑ ℓ, ‖δ ℓ‖ ^ 2`; and
3. whenever `∃ ℓ, δ ℓ ≠ 0`, strict decrease of `f i` and strict hyperreal decrease of
   `Multiobjective.epsilonWeightedObj` across all `n` objectives simultaneously. -/
theorem thm6_repaired_deepObjective_scaledOrthogonal_relu {n L m : ℕ}
    {L_loss : Fin n → ℝ → ℝ} {θ_heads : Fin n → Fin m → ℝ}
    {W : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ} {c : Fin (L + 1) → ℝ}
    (horth_W : ∀ ℓ : Fin (L + 1), W ℓ * (W ℓ)ᵀ = c ℓ • (1 : Matrix (Fin m) (Fin m) ℝ))
    {x : Fin m → ℝ} {ℓ' : Fin n → ℝ}
    (hL : ∀ j : Fin n, HasDerivAt (L_loss j) (ℓ' j)
      (θ_heads j ⬝ᵥ deepForward (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x))
    (hpos : ∀ (ℓ : Fin (L + 1)) (r : Fin m),
      0 < deepPreAct (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ r)
    (i : Fin n) :
    let D : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ :=
      fun r ↦ Matrix.diagonal (reluGrad
        (deepPreAct (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x r))
    let A := multiRowProjMatrix (D ⟨0, Nat.zero_lt_succ L⟩)
      (fun j : Fin i.1 ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩)
    let P := A.kernelProj
    let G : Fin n → Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ :=
      fun j ℓ ↦ ℓ' j • Matrix.vecMulVec
        (D ℓ *ᵥ deepBackpropVec (L := L + 1) (d := fun _ ↦ m) W D (θ_heads j) ℓ)
        (deepLayerInput (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ)
    let δ : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ :=
      fun ℓ ↦ ℓ' i • Matrix.vecMulVec
        (D ℓ *ᵥ deepBackpropVec (L := L + 1) (d := fun _ ↦ m) W D (P *ᵥ θ_heads i) ℓ)
        (deepLayerInput (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ)
    let f : Fin n → (Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ) → ℝ :=
      fun j W' ↦ deepObjective (L := L + 1) (d := fun _ ↦ m) (L_loss j) (θ_heads j) W'
        (fun _ ↦ reluVec) x
    (∀ (j : Fin n) (ℓ : Fin (L + 1)),
      HasGradientAt (fun W_ℓ ↦ f j (Function.update W ℓ W_ℓ)) (G j ℓ) (W ℓ)) ∧
      (∀ j : Fin n, j < i →
        (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G j ℓ⟫_ℝ = 0) ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (fun ℓ ↦ W ℓ - t • δ ℓ) = f j W) ∧
      (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G i ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ f i (fun ℓ ↦ W ℓ - t • δ ℓ))
        (- ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2) 0 ∧
      ((∃ ℓ : Fin (L + 1), δ ℓ ≠ 0) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), f i (fun ℓ ↦ W ℓ - t • δ ℓ) < f i W) ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') (fun ℓ ↦ W ℓ - t • δ ℓ) <
              Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') W) := by
  intro D A P G δ f
  have hD_one : ∀ ℓ : Fin (L + 1), D ℓ = 1 := fun ℓ ↦ by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [D, reluGrad, hpos ℓ r]
    · simp [D, Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]
  have hD_fun : D = fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) := funext hD_one
  have hρ_diff : ∀ r : Fin (L + 1), HasFDerivAt reluVec
      (D r).mulVecLin.toContinuousLinearMap
      (deepPreAct (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x r) :=
    fun r ↦ hasFDerivAt_reluVec (fun c ↦ (hpos r c).ne')
  have hcomm0 : Commute (D ⟨0, Nat.zero_lt_succ L⟩) P :=
    commute_top_diag_multiRowProjMatrix_of_idempotent _ _ (diagonal_reluGrad_mul_self _)
  have hgram : ∀ ℓ : Fin (L + 1), ∃ C : Matrix (Fin i.1) (Fin i.1) ℝ,
      A * (deepTailSens (L := L) (d := fun _ ↦ m) W D ℓ *
        (deepTailSens (L := L) (d := fun _ ↦ m) W D ℓ)ᵀ) = C * A := fun ℓ ↦ by
    obtain ⟨s, hs⟩ := deepTailSens_mul_transpose_of_scaledOrthogonal W c horth_W D hD_one ℓ
    exact ⟨s • (1 : Matrix (Fin i.1) (Fin i.1) ℝ),
      by rw [hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]⟩
  obtain ⟨hgrads, horth, hself, hderiv_i, hdesc_i⟩ :=
    thm6_repaired_deepObjective_gram_invariant (d := fun _ ↦ m) (ρ := fun _ ↦ reluVec)
      hL hρ_diff i hcomm0 hgram
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ℓ : Fin (L + 1)) (r : Fin m),
      0 < deepPreAct (L := L + 1) (d := fun _ ↦ m) (fun q ↦ W q - t • δ q)
        (fun _ ↦ reluVec) x ℓ r := by
    refine eventually_all.mpr fun ℓ ↦ eventually_all.mpr fun r ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦
        deepPreAct (L := L + 1) (d := fun _ ↦ m) (fun q ↦ W q - t • δ q)
          (fun _ ↦ reluVec) x ℓ r) :=
      (continuous_apply r).comp (continuous_sub_smul_mulVec (W ℓ) (δ ℓ)
        (continuous_deepLayerInput_relu W δ x ℓ))
    have h0 : deepPreAct (L := L + 1) (d := fun _ ↦ m)
        (fun q ↦ W q - (0 : ℝ) • δ q) (fun _ ↦ reluVec) x ℓ r =
        deepPreAct (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ r := by simp
    exact hcont.continuousAt.preimage_mem_nhds (h0 ▸ Ioi_mem_nhds (hpos ℓ r))
  have hev_pos_right : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (ℓ : Fin (L + 1)) (r : Fin m),
      0 < deepPreAct (L := L + 1) (d := fun _ ↦ m) (fun q ↦ W q - t • δ q)
        (fun _ ↦ reluVec) x ℓ r :=
    hev_pos.filter_mono nhdsWithin_le_nhds
  have hfeq : ∀ j : Fin n, j < i →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (fun ℓ ↦ W ℓ - t • δ ℓ) = f j W := fun j hj ↦ by
    filter_upwards [hev_pos_right] with t ht_pos
    have hrelu_t := deepForward_reluVec_eq_id_of_pos (fun q ↦ W q - t • δ q) x ht_pos
    have hrelu_0 := deepForward_reluVec_eq_id_of_pos W x hpos
    have hδ_simp : δ = fun ℓ ↦ ℓ' i • Matrix.vecMulVec
        (deepBackpropVec (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ 1) (P *ᵥ θ_heads i) ℓ)
        (deepLayerInput (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ) := by
      funext ℓ; simp only [δ, Matrix.one_mulVec, hD_fun]
    obtain ⟨α, hα⟩ := exists_deepForward_id_update_eq_add_smul W c horth_W (ℓ' i) t
      (P *ᵥ θ_heads i)
      (fun ℓ ↦ deepLayerInput (L := L + 1) (d := fun _ ↦ m) W (fun _ ↦ reluVec) x ℓ) x
    have hperp : θ_heads j ⬝ᵥ (P *ᵥ θ_heads i) = 0 := by
      have hrow := congrFun (Matrix.mulVec_kernelProj A (θ_heads i)) ⟨j.1, hj⟩
      have hA_row : A ⟨j.1, hj⟩ = θ_heads j := by
        ext c_idx
        simp [A, multiRowProjMatrix_apply, hD_fun]
      change (A *ᵥ (P *ᵥ θ_heads i)) ⟨j.1, hj⟩ = 0 at hrow
      rwa [Matrix.mulVec, hA_row] at hrow
    simp only [f, deepObjective_apply, hrelu_t, hrelu_0]
    rw [hδ_simp, hα, dotProduct_add, dotProduct_smul, smul_eq_mul, hperp, mul_zero, add_zero]
  refine ⟨hgrads, fun j hj ↦ ⟨(horth j hj).1, hfeq j hj⟩, hself, hderiv_i, fun hex ↦ ?_⟩
  have hfi_lt := (hdesc_i hex).2
  refine ⟨hfi_lt, ?_⟩
  have hfeq_all := eventually_all.mpr fun j ↦ eventually_imp_distrib_left.mpr fun hj ↦ hfeq j hj
  filter_upwards [hfeq_all, hfi_lt] with t ht_eq ht_lt
  exact epsilonWeightedObj_lt_of_toLex_lt (fun W' j ↦ f j W') ⟨i, ht_eq, ht_lt⟩

/-- **Concrete 3-layer (`L = 3`, `m = 2`) non-diagonal ReLU LH-DNN witness for Proposition 3 and
Theorem 6**: for `W ℓ = ![ ![2, -1], ![1, 2] ]` (`W ℓ * (W ℓ)ᵀ = 5 • 1`), `ρ = fun _ ↦ reluVec`,
`x = ![10, 1]`, `θ₀ = ![1, 0]`, `θ₁ = ![1, 1]`, `L₀(u) = (u - 9) ^ 2`, and `L₁(u) = u`, `W` is a
global minimum of `f₀`, all 3 layers are strictly active (`![19, 12]`, `![26, 43]`, `![9, 112]`),
`δ 0 = ![ ![0, 0], ![26, 43] ] ≠ 0`, and simultaneous 3-layer updates `fun ℓ ↦ W ℓ - t • δ ℓ`
preserve `f₀ = 0` identically while strictly decreasing `f₁`, `nsCombine f₀ f₁`, and
`Multiobjective.epsilonWeightedObj` on `𝓝[>] (0 : ℝ)`. -/
theorem three_layer_deep_hdnn_witness :
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![ ![2, -1], ![1, 2] ]
    let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ W₀
    let x : Fin 2 → ℝ := ![10, 1]
    let θ_heads : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1, 1] ]
    let L_loss : Fin 2 → ℝ → ℝ := ![fun u ↦ (u - 9) ^ 2, fun u ↦ u]
    let D : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun r ↦ Matrix.diagonal (reluGrad
        (deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x r))
    let P := (multiRowProjMatrix (D 0) (fun j : Fin 1 ↦ θ_heads ⟨j.1, by omega⟩)).kernelProj
    let δ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ℓ ↦ Matrix.vecMulVec
        (D ℓ *ᵥ deepBackpropVec (L := 3) (d := fun _ ↦ 2) W D (P *ᵥ θ_heads 1) ℓ)
        (deepLayerInput (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x ℓ)
    let f : Fin 2 → (Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) → ℝ :=
      fun j W' ↦ deepObjective (L := 3) (d := fun _ ↦ 2) (L_loss j) (θ_heads j) W'
        (fun _ ↦ reluVec) x
    W₀ * W₀ᵀ = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 2 = ![19, 12] ∧
      deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 1 = ![26, 43] ∧
      deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 0 = ![9, 112] ∧
      deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x = ![9, 112] ∧
      IsMinOn (f 0) Set.univ W ∧
      δ 0 = ![ ![0, 0], ![26, 43] ] ∧
      δ 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        f 0 (fun ℓ ↦ W ℓ - t • δ ℓ) = f 0 W ∧
          f 1 (fun ℓ ↦ W ℓ - t • δ ℓ) < f 1 W ∧
          nsCombine (f 0) (f 1) (fun ℓ ↦ W ℓ - t • δ ℓ) < nsCombine (f 0) (f 1) W ∧
          Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') (fun ℓ ↦ W ℓ - t • δ ℓ) <
            Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') W) := by
  intro W₀ W x θ_heads L_loss D P δ f
  have horth0 : W₀ * W₀ᵀ = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c; rw [Matrix.mul_apply]
    fin_cases r <;> fin_cases c <;>
      (dsimp [W₀, Matrix.transpose]; norm_num [Fin.sum_univ_two, Matrix.one_apply])
  have hk2 : deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 2 = ![19, 12] := by
    change W₀ *ᵥ x = ![19, 12]
    ext r; fin_cases r <;> norm_num [W₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz2 :
      deepForward (L := 1) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x = ![19, 12] := by
    change reluVec (W₀ *ᵥ x) = ![19, 12]
    ext r; fin_cases r <;>
      norm_num [reluVec, W₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hk1 : deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 1 = ![26, 43] := by
    change W₀ *ᵥ deepForward (L := 1) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x = ![26, 43]
    rw [hz2]
    ext r; fin_cases r <;> norm_num [W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 :
      deepForward (L := 2) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x = ![26, 43] := by
    change reluVec (W₀ *ᵥ deepForward (L := 1) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x) =
      ![26, 43]
    rw [hz2]
    ext r; fin_cases r <;> norm_num [reluVec, W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hk0 : deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 0 = ![9, 112] := by
    change W₀ *ᵥ deepForward (L := 2) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x = ![9, 112]
    rw [hz1]
    ext r; fin_cases r <;> norm_num [W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfwd : deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x = ![9, 112] := by
    change reluVec (W₀ *ᵥ deepForward (L := 2) (d := fun _ ↦ 2) (fun _ ↦ W₀) (fun _ ↦ reluVec) x) =
      ![9, 112]
    rw [hz1]
    ext r; fin_cases r <;> norm_num [reluVec, W₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ (ℓ : Fin 3) (r : Fin 2),
      0 < deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x ℓ r := by
    intro ℓ r
    fin_cases ℓ
    · change 0 < deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 0 r
      rw [hk0]; fin_cases r <;> norm_num
    · change 0 < deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 1 r
      rw [hk1]; fin_cases r <;> norm_num
    · change 0 < deepPreAct (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 2 r
      rw [hk2]; fin_cases r <;> norm_num
  have hf0_W : f 0 W = 0 := by
    simp [f, deepObjective_apply, hfwd, θ_heads, L_loss, dotProduct, Fin.sum_univ_two]
  have hmin0 : IsMinOn (f 0) Set.univ W := fun W' _ ↦ by
    rw [hf0_W]; exact sq_nonneg _
  have hD0 : D 0 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [D, hk0, reluGrad]
  have hPθ : P *ᵥ θ_heads 1 = ![0, 1] := by
    have hA : multiRowProjMatrix (D 0) (fun j : Fin 1 ↦ θ_heads ⟨j.1, by omega⟩) =
        rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] := by
      ext r c; fin_cases r; fin_cases c <;>
        simp [hD0, θ_heads, rowProjMatrix_apply, multiRowProjMatrix_apply]
    have hv_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] ≠ 0 := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hvv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) = 1 := by
      norm_num [dotProduct, Fin.sum_univ_two]
    have hproj : P = 1 - Matrix.vecMulVec ![1, 0] ![1, 0] := by
      dsimp only [P]
      rw [hA, rowProjMatrix_def, Matrix.kernelProj_rowVec_eq_one_sub hv_ne, hvv]; simp
    rw [hproj]
    ext r; fin_cases r <;> simp [θ_heads, Matrix.mulVec, dotProduct]
  have hδ0 : δ 0 = ![ ![0, 0], ![26, 43] ] := by
    have hin0 : deepLayerInput (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x 0 = ![26, 43] := hz1
    have hbp0 : deepBackpropVec (L := 3) (d := fun _ ↦ 2) W D (P *ᵥ θ_heads 1) 0 = ![0, 1] := hPθ
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [δ, hD0, hin0, hbp0, Matrix.vecMulVec_apply]
  have hδ0_ne : δ 0 ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 0
    rw [hδ0] at this; norm_num at this
  have hL_deriv : ∀ j : Fin 2, HasDerivAt (L_loss j) (![(0 : ℝ), 1] j)
      (θ_heads j ⬝ᵥ deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x) := by
    intro j; fin_cases j
    · change HasDerivAt (L_loss 0) (![(0 : ℝ), 1] 0)
        (θ_heads 0 ⬝ᵥ deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x)
      have hu0 : θ_heads 0 ⬝ᵥ deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x = 9 := by
        simp [hfwd, θ_heads, dotProduct]
      rw [hu0]
      simpa [L_loss] using ((hasDerivAt_id (9 : ℝ)).sub_const 9).fun_pow 2
    · change HasDerivAt (L_loss 1) (![(0 : ℝ), 1] 1)
        (θ_heads 1 ⬝ᵥ deepForward (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x)
      exact hasDerivAt_id _
  have hmain := thm6_repaired_deepObjective_scaledOrthogonal_relu (L := 2) (m := 2)
    (L_loss := L_loss) (θ_heads := θ_heads) (W := W) (c := fun _ ↦ 5)
    (fun _ ↦ horth0) (ℓ' := ![(0 : ℝ), 1]) hL_deriv hpos (1 : Fin 2)
  let δ_main : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ℓ ↦ (![(0 : ℝ), 1] (1 : Fin 2)) • Matrix.vecMulVec
      (D ℓ *ᵥ deepBackpropVec (L := 3) (d := fun _ ↦ 2) W D (P *ᵥ θ_heads 1) ℓ)
      (deepLayerInput (L := 3) (d := fun _ ↦ 2) W (fun _ ↦ reluVec) x ℓ)
  have hδ_eq : δ_main = δ := by
    funext ℓ; dsimp only [δ_main, δ]; simp
  obtain ⟨_, horth_j, _, _, hdesc⟩ := hmain
  have heq0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 (fun ℓ ↦ W ℓ - t • δ_main ℓ) = f 0 W :=
    (horth_j 0 (by decide)).2
  have hex_main : ∃ ℓ : Fin 3, δ_main ℓ ≠ 0 := ⟨0, by rw [hδ_eq]; exact hδ0_ne⟩
  have hlt : (∀ᶠ t in 𝓝[>] (0 : ℝ), f 1 (fun ℓ ↦ W ℓ - t • δ_main ℓ) < f 1 W) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') (fun ℓ ↦ W ℓ - t • δ_main ℓ) <
          Multiobjective.epsilonWeightedObj (fun W' j ↦ f j W') W :=
    hdesc hex_main
  rw [hδ_eq] at heq0 hlt
  refine ⟨horth0, hk2, hk1, hk0, hfwd, hmin0, hδ0, hδ0_ne, ?_⟩
  filter_upwards [heq0, hlt.1, hlt.2] with t ht0 ht1 hteps
  refine ⟨ht0, ht1, ?_, hteps⟩
  rw [nsCombine_apply, nsCombine_apply, ht0]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (Hyperreal.coe_lt_coe.mpr ht1) Hyperreal.epsilon_pos) _

end DeepScaledOrthogonalRelu

end Papers.arxiv_2409_16956
