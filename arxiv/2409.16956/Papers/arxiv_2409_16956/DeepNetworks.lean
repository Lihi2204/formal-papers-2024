module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Fiaschi, Marco Cococcioni,
   "Informed deep hierarchical classification: a non-standard analysis inspired approach",
   arXiv:2409.16956 (v2), https://arxiv.org/abs/2409.16956v2. Original paper copyright (c) 2024
   Lorenzo Fiaschi, Marco Cococcioni ("IEEE is credited as copyright holder of the present
   version of the manuscript"), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2409_16956.ProjectedGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Deep Network Propagation, Gram-Invariant Projection, and Layerwise Jacobian Repairs

This module formalizes the arbitrary-depth `L`-layer shared-network propagation theory of
Section 4.3 and Supplementary Section 1
(`supplementary.tex:45–153`) of Fiaschi and Cococcioni, *"Informed deep hierarchical
classification: a non-standard analysis inspired approach"* (`arXiv:2409.16956v2`), under standard
Lean axioms:

1. **Arbitrary-depth `L`-layer LH-DNN forward pass, backpropagation, and joint multi-layer
   directional derivatives (`main.tex:775–786`, `supplementary.tex:48–153`)**:
   `deepForward`, `deepObjective`, `deepLayerInput`, `deepPreAct`, `deepBackpropVec`, reductions at
   `L = 1` (`deepObjective_one_eq_shallowObjective`) and `L = 2`
   (`deepObjective_two_eq_twoLayerObjective`), the inductive layerwise Frobenius gradient formula
   `hasGradientAt_deepObjective_layer`, and the joint `L`-layer directional derivative formula
   `hasDerivAt_deepObjective_update` along simultaneous updates `fun ℓ ↦ W ℓ - t • δ ℓ`.
2. **Two-layer output-projection counterexample and Gram-invariant `deepObjective` repairs**:
   `twoLayerObjective`, `prop3_thm6_two_layer_counterexample`, `deepTailSens`,
   `prop3_repaired_gram_invariant`, `thm6_repaired_deepObjective_gram_invariant` (general `n`
   objectives and depth `L + 1` wired directly to `deepObjective` and
   `hasGradientAt_deepObjective_layer`), and `prop3_repaired_deepObjective_gram_invariant` (`n = 2`
   Proposition 3 specialization).
3. **Unconditional layerwise-Jacobian Theorem 6 repair for arbitrary non-Gram-invariant weights**:
   `flattenMatrix`, `unflattenMatrix`, `thm6_repaired_deepObjective_layerwise_jacobian`, and the
   2-layer non-Gram-invariant witness `two_layer_non_gram_layerwise_jacobian_witness` achieving
   exact finite-step primary invariance and strict hyperreal descent on the exact network where
   output-space projection fails in `prop3_thm6_two_layer_counterexample`.

Detached forward-projection blocks (`Fig. 4–6`), the advantage skip-connection topology (`Fig. 11`),
coordinatewise ReLU differentiability, callback-free scaled-orthogonal active-ReLU deep descent
(`thm6_repaired_deepObjective_scaledOrthogonal_relu`), and the 3-layer non-diagonal ReLU witness
(`three_layer_deep_hdnn_witness`) are formalized in
`Papers.arxiv_2409_16956.DeepTopologies`.

## Source correspondence

Anchored to `{main,supplementary}.tex` (`arXiv:2409.16956v2`):
`\label{prop:deep}`, and `supplementary.tex`
lines 45–153.

## Formalization notes

In `\label{prop:deep}` (`supplementary.tex:80, 141`) and `\label{theo:HDNN}`, projecting only at the
top feature space `z = z₁` via `P_{θ₁ᵀ ρ'_{k₁}}` need not annihilate deeper-layer sensitivities
because `s₁ * s₁ᵀ` need not preserve `ker(θ₁ᵀ ρ'_{k₁})` (`prop3_thm6_two_layer_counterexample`).
`mul_gram_mul_kernelProj_eq_zero_iff` proves that `A * (S * Sᵀ * A.kernelProj) = 0` holds if and
only if `∃ C, A * (S * Sᵀ) = C * A`, which powers the Gram-invariant repairs
(`thm6_repaired_deepObjective_gram_invariant`, `prop3_repaired_deepObjective_gram_invariant`)
alongside unconditional layerwise Jacobian projection
(`thm6_repaired_deepObjective_layerwise_jacobian`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16956

open Filter
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Arbitrary-depth `L`-layer forward pass, backpropagation, and multi-layer derivatives -/

section DeepForwardAndBackprop

/-- Recursive `L`-layer shared-network forward pass (`supplementary.tex:95`):
`z = ρ₀ (W₀ *ᵥ ρ₁ (W₁ *ᵥ ... ρ_{L-1} (W_{L-1} *ᵥ x)))`, mapping an input vector in
`Fin (d L) → ℝ` to the top hidden feature representation in `Fin (d 0) → ℝ`. -/
def deepForward : ∀ {L : ℕ} {d : ℕ → ℕ},
    (∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ) →
    (∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ) →
    (Fin (d L) → ℝ) → Fin (d 0) → ℝ
  | 0, _, _, _, x => x
  | L + 1, d, W, ρ, x =>
    let z0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
    ρ z0 (W z0 *ᵥ deepForward (L := L) (d := fun i ↦ d (i + 1))
      (fun ℓ ↦ W ℓ.succ) (fun ℓ ↦ ρ ℓ.succ) x)

/-- Single-sample scalar loss `L_loss (θ_head ⬝ᵥ deepForward W ρ x)` of an `L`-layer LH-DNN head. -/
def deepObjective {L : ℕ} {d : ℕ → ℕ} (L_loss : ℝ → ℝ)
    (θ_head : Fin (d 0) → ℝ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ)
    (ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ)
    (x : Fin (d L) → ℝ) : ℝ :=
  L_loss (θ_head ⬝ᵥ deepForward W ρ x)

/-- Evaluation lemma for `deepObjective`. -/
@[simp, grind =]
theorem deepObjective_apply {L : ℕ} {d : ℕ → ℕ} (L_loss : ℝ → ℝ)
    (θ_head : Fin (d 0) → ℝ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ)
    (ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ)
    (x : Fin (d L) → ℝ) :
    deepObjective L_loss θ_head W ρ x = L_loss (θ_head ⬝ᵥ deepForward W ρ x) :=
  rfl

/-- Single-sample scalar objective `L (θ_head ⬝ᵥ ρ₁ (s₁ *ᵥ ρ₂ (s₂ *ᵥ x)))` of a two-layer
LH-DNN head. -/
def twoLayerObjective {m₁ m₂ d : ℕ} (L : ℝ → ℝ)
    (ρ₁ : (Fin m₁ → ℝ) → Fin m₁ → ℝ) (ρ₂ : (Fin m₂ → ℝ) → Fin m₂ → ℝ)
    (θ_head : Fin m₁ → ℝ) (s₁ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (s₂ : Matrix (Fin m₂) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  L (θ_head ⬝ᵥ ρ₁ (s₁ *ᵥ ρ₂ (s₂ *ᵥ x)))

/-- Definitional expansion of `twoLayerObjective`. -/
theorem twoLayerObjective_def {m₁ m₂ d : ℕ} (L : ℝ → ℝ)
    (ρ₁ : (Fin m₁ → ℝ) → Fin m₁ → ℝ) (ρ₂ : (Fin m₂ → ℝ) → Fin m₂ → ℝ)
    (θ_head : Fin m₁ → ℝ) (s₁ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (s₂ : Matrix (Fin m₂) (Fin d) ℝ) (x : Fin d → ℝ) :
    twoLayerObjective L ρ₁ ρ₂ θ_head s₁ s₂ x = L (θ_head ⬝ᵥ ρ₁ (s₁ *ᵥ ρ₂ (s₂ *ᵥ x))) :=
  rfl

/-- Evaluation lemma for `twoLayerObjective`. -/
@[simp, grind =]
theorem twoLayerObjective_apply {m₁ m₂ d : ℕ} (L : ℝ → ℝ)
    (ρ₁ : (Fin m₁ → ℝ) → Fin m₁ → ℝ) (ρ₂ : (Fin m₂ → ℝ) → Fin m₂ → ℝ)
    (θ_head : Fin m₁ → ℝ) (s₁ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (s₂ : Matrix (Fin m₂) (Fin d) ℝ) (x : Fin d → ℝ) :
    twoLayerObjective L ρ₁ ρ₂ θ_head s₁ s₂ x = L (θ_head ⬝ᵥ ρ₁ (s₁ *ᵥ ρ₂ (s₂ *ᵥ x))) :=
  rfl

/-- At depth `L = 1`, `deepObjective` coincides definitionally with `shallowObjective`. -/
theorem deepObjective_one_eq_shallowObjective {m d₀ : ℕ} (L_loss : ℝ → ℝ)
    (ρ : (Fin m → ℝ) → Fin m → ℝ) (θ_head : Fin m → ℝ)
    (θ_s : Matrix (Fin m) (Fin d₀) ℝ) (x : Fin d₀ → ℝ) :
    deepObjective (L := 1) (d := fun i ↦ match i with | 0 => m | _ => d₀) L_loss θ_head
      (Fin.cases θ_s fun i ↦ i.elim0) (Fin.cases ρ fun i ↦ i.elim0) x =
      shallowObjective L_loss ρ θ_head θ_s x :=
  rfl

/-- At depth `L = 2`, `deepObjective` coincides definitionally with `twoLayerObjective`. -/
theorem deepObjective_two_eq_twoLayerObjective {m₁ m₂ d₀ : ℕ} (L_loss : ℝ → ℝ)
    (ρ₁ : (Fin m₁ → ℝ) → Fin m₁ → ℝ) (ρ₂ : (Fin m₂ → ℝ) → Fin m₂ → ℝ)
    (θ_head : Fin m₁ → ℝ) (s₁ : Matrix (Fin m₁) (Fin m₂) ℝ)
    (s₂ : Matrix (Fin m₂) (Fin d₀) ℝ) (x : Fin d₀ → ℝ) :
    deepObjective (L := 2)
      (d := fun i ↦ match i with | 0 => m₁ | 1 => m₂ | _ => d₀) L_loss θ_head
      (Fin.cases s₁ (Fin.cases s₂ fun i ↦ i.elim0))
      (Fin.cases ρ₁ (Fin.cases ρ₂ fun i ↦ i.elim0)) x =
      twoLayerObjective L_loss ρ₁ ρ₂ θ_head s₁ s₂ x :=
  rfl

/-- Input activation vector `z_{ℓ+1}` entering weight matrix `W ℓ` (`supplementary.tex:95`). -/
def deepLayerInput : ∀ {L : ℕ} {d : ℕ → ℕ},
    (∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ) →
    (∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ) →
    (Fin (d L) → ℝ) → ∀ (ℓ : Fin L), Fin (d (ℓ.1 + 1)) → ℝ
  | 0, _, _, _, _, ℓ => Fin.elim0 ℓ
  | L + 1, d, W, ρ, x, ⟨0, _⟩ =>
    deepForward (L := L) (d := fun i ↦ d (i + 1))
      (fun j ↦ W j.succ) (fun j ↦ ρ j.succ) x
  | L + 1, d, W, ρ, x, ⟨j + 1, hj⟩ =>
    deepLayerInput (L := L) (d := fun i ↦ d (i + 1))
      (fun r ↦ W r.succ) (fun r ↦ ρ r.succ) x ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Pre-activation vector `k_ℓ := W ℓ *ᵥ z_{ℓ+1}` at layer `ℓ` (`supplementary.tex:95`). -/
def deepPreAct {L : ℕ} {d : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ)
    (ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ)
    (x : Fin (d L) → ℝ) (ℓ : Fin L) : Fin (d ℓ.1) → ℝ :=
  W ℓ *ᵥ deepLayerInput W ρ x ℓ

/-- Backpropagated upstream sensitivity vector `(∏_{j < ℓ} W_jᵀ D_j) θ_head` at layer `ℓ`
(`supplementary.tex:134`). -/
def deepBackpropVec : ∀ {L : ℕ} {d : ℕ → ℕ},
    (∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ) →
    (∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d ℓ.1)) ℝ) →
    (Fin (d 0) → ℝ) → ∀ (ℓ : Fin L), Fin (d ℓ.1) → ℝ
  | 0, _, _, _, _, ℓ => Fin.elim0 ℓ
  | _ + 1, _, _, _, θ_head, ⟨0, _⟩ => θ_head
  | L + 1, d, W, D, θ_head, ⟨j + 1, hj⟩ =>
    let z0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
    deepBackpropVec (L := L) (d := fun i ↦ d (i + 1))
      (fun r ↦ W r.succ) (fun r ↦ D r.succ) ((W z0)ᵀ *ᵥ (D z0 *ᵥ θ_head))
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Linearity of `deepBackpropVec` with respect to scalar multiples of `θ_head`. -/
theorem deepBackpropVec_smul : ∀ {L : ℕ} {d : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ)
    (D : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d ℓ.1)) ℝ)
    (c : ℝ) (θ_head : Fin (d 0) → ℝ) (ℓ : Fin L),
    deepBackpropVec W D (c • θ_head) ℓ = c • deepBackpropVec W D θ_head ℓ
  | 0, _, _, _, _, _, ℓ => Fin.elim0 ℓ
  | _ + 1, _, _, _, _, _, ⟨0, _⟩ => rfl
  | L + 1, d, W, D, c, θ_head, ⟨j + 1, hj⟩ => by
    change deepBackpropVec (L := L) (d := fun i ↦ d (i + 1))
      (fun r ↦ W r.succ) (fun r ↦ D r.succ)
      ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ (c • θ_head)))
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ =
      c • deepBackpropVec (L := L) (d := fun i ↦ d (i + 1))
        (fun r ↦ W r.succ) (fun r ↦ D r.succ)
        ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_head))
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact deepBackpropVec_smul (d := fun i ↦ d (i + 1)) (fun r ↦ W r.succ) (fun r ↦ D r.succ) c
      ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_head))
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private noncomputable def dotProductCLM {m : ℕ} (g : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ g ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }

private lemma frobenius_entry_abs_le_norm {m k : ℕ} (Δ : Matrix (Fin m) (Fin k) ℝ)
    (r : Fin m) (c : Fin k) : |Δ r c| ≤ ‖Δ‖ := by
  have hsq : |Δ r c| ^ 2 ≤ ‖Δ‖ ^ 2 := by
    rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    calc (Δ r c) ^ 2 = Δ r c * Δ r c := sq (Δ r c)
      _ ≤ ∑ j : Fin k, Δ r j * Δ r j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (Δ r j)) (Finset.mem_univ c)
      _ ≤ ∑ i : Fin m, ∑ j : Fin k, Δ i j * Δ i j :=
          Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
            (Finset.mem_univ r)
  exact le_of_sq_le_sq hsq (norm_nonneg Δ)

private lemma norm_mulVec_le_sum_abs_mul_frobenius {m k : ℕ} (Δ : Matrix (Fin m) (Fin k) ℝ)
    (z : Fin k → ℝ) : ‖Δ *ᵥ z‖ ≤ (∑ c : Fin k, |z c|) * ‖Δ‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (norm_nonneg Δ))]
  intro r
  rw [Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ c : Fin k, Δ r c * z c‖ ≤ ∑ c : Fin k, ‖Δ r c * z c‖ :=
        norm_sum_le Finset.univ (fun c ↦ Δ r c * z c)
    _ = ∑ c : Fin k, |z c| * |Δ r c| :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    _ ≤ ∑ c : Fin k, |z c| * ‖Δ‖ :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (frobenius_entry_abs_le_norm Δ r c) (abs_nonneg _)

private lemma hasGradientAt_comp_mulVec {m k : ℕ} {φ : (Fin m → ℝ) → ℝ}
    {ρ₀ : (Fin m → ℝ) → Fin m → ℝ} {g₀ dρ₀ : Fin m → ℝ} {z₁ : Fin k → ℝ}
    {W₀ : Matrix (Fin m) (Fin k) ℝ}
    (hφ : HasFDerivAt φ (dotProductCLM g₀) (ρ₀ (W₀ *ᵥ z₁)))
    (hρ0 : HasFDerivAt ρ₀ (Matrix.diagonal dρ₀).mulVecLin.toContinuousLinearMap (W₀ *ᵥ z₁)) :
    HasGradientAt (fun W_0 ↦ φ (ρ₀ (W_0 *ᵥ z₁)))
      (Matrix.vecMulVec (Matrix.diagonal dρ₀ *ᵥ g₀) z₁) W₀ := by
  let D₀ := Matrix.diagonal dρ₀
  let k₀ := W₀ *ᵥ z₁
  have hψ : HasFDerivAt (fun k ↦ φ (ρ₀ k))
      ((dotProductCLM g₀).comp D₀.mulVecLin.toContinuousLinearMap) k₀ := hφ.comp k₀ hρ0
  have hmul_bigO : (fun W_0 : Matrix (Fin m) (Fin k) ℝ ↦ W_0 *ᵥ z₁ - k₀) =O[𝓝 W₀] (· - W₀) :=
    Asymptotics.isBigO_iff.mpr ⟨∑ c : Fin k, |z₁ c|, Eventually.of_forall fun W_0 ↦ by
      rw [show W_0 *ᵥ z₁ - k₀ = (W_0 - W₀) *ᵥ z₁ from (Matrix.sub_mulVec W_0 W₀ z₁).symm]
      exact norm_mulVec_le_sum_abs_mul_frobenius (W_0 - W₀) z₁⟩
  have hmul_tend : Tendsto (fun W_0 : Matrix (Fin m) (Fin k) ℝ ↦ W_0 *ᵥ z₁) (𝓝 W₀) (𝓝 k₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hmul_bigO.norm_norm.trans_tendsto (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)
  have ho := ((hasFDerivAt_iff_isLittleO.mp hψ).comp_tendsto hmul_tend).trans_isBigO hmul_bigO
  rw [hasGradientAt_iff_isLittleO]
  refine ho.congr' (Eventually.of_forall fun W_0 ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hinner : ⟪Matrix.vecMulVec (Matrix.diagonal dρ₀ *ᵥ g₀) z₁, W_0 - W₀⟫_ℝ =
      g₀ ⬝ᵥ (Matrix.diagonal dρ₀ *ᵥ ((W_0 - W₀) *ᵥ z₁)) := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  dsimp only [Function.comp_apply, D₀, k₀]
  rw [hinner]
  simp only [ContinuousLinearMap.comp_apply, dotProductCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.sub_mulVec]

private lemma hasGradientAt_deepForward_aux : ∀ {L : ℕ} {d : ℕ → ℕ}
    {W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ}
    {φ : (Fin (d 0) → ℝ) → ℝ} {g₀ : Fin (d 0) → ℝ},
    HasFDerivAt φ (dotProductCLM g₀) (deepForward W ρ x) →
    (∀ j : Fin L, HasFDerivAt (ρ j)
      (Matrix.diagonal (dρ j)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x j)) →
    ∀ ℓ : Fin L,
      HasGradientAt (fun W_ℓ ↦ φ (deepForward (Function.update W ℓ W_ℓ) ρ x))
        (Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
          deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) g₀ ℓ)
          (deepLayerInput W ρ x ℓ))
        (W ℓ)
  | 0, _, _, _, _, _, _, _, _, _, ℓ => Fin.elim0 ℓ
  | L + 1, d, W, ρ, dρ, x, φ, g₀, hφ, hρ, ⟨0, hℓ⟩ => by
    cases Subsingleton.elim hℓ (Nat.zero_lt_succ L)
    have hfun : (fun W_0 ↦ φ (deepForward (Function.update W ⟨0, Nat.zero_lt_succ L⟩ W_0) ρ x)) =
        (fun W_0 ↦ φ (ρ ⟨0, Nat.zero_lt_succ L⟩
          (W_0 *ᵥ deepForward (L := L) (d := fun i ↦ d (i + 1))
            (fun r ↦ W r.succ) (fun r ↦ ρ r.succ) x))) := by
      funext W_0; simp only [deepForward, Function.update_self]
      have hne : ∀ r : Fin L, r.succ ≠ (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) :=
        fun r h ↦ Nat.succ_ne_zero r.1 (congrArg Fin.val h)
      have htail : (fun r : Fin L ↦ Function.update W ⟨0, Nat.zero_lt_succ L⟩ W_0 r.succ) =
          fun r : Fin L ↦ W r.succ :=
        funext fun r ↦ Function.update_of_ne (hne r) W_0 W
      rw [htail]
    change HasGradientAt
      (fun W_0 ↦ φ (deepForward (Function.update W ⟨0, Nat.zero_lt_succ L⟩ W_0) ρ x))
      (Matrix.vecMulVec (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩) *ᵥ g₀)
        (deepForward (L := L) (d := fun i ↦ d (i + 1))
          (fun r ↦ W r.succ) (fun r ↦ ρ r.succ) x))
      (W ⟨0, Nat.zero_lt_succ L⟩)
    rw [hfun]
    exact hasGradientAt_comp_mulVec hφ (hρ ⟨0, Nat.zero_lt_succ L⟩)
  | L + 1, d, W, ρ, dρ, x, φ, g₀, hφ, hρ, ⟨j + 1, hℓ⟩ => by
    let j' : Fin L := ⟨j, Nat.lt_of_succ_lt_succ hℓ⟩
    let d_t : ℕ → ℕ := fun i ↦ d (i + 1)
    let W_t : ∀ r : Fin L, Matrix (Fin (d_t r.1)) (Fin (d_t (r.1 + 1))) ℝ := fun r ↦ W r.succ
    let ρ_t : ∀ r : Fin L, (Fin (d_t r.1) → ℝ) → Fin (d_t r.1) → ℝ := fun r ↦ ρ r.succ
    let dρ_t : ∀ r : Fin L, Fin (d_t r.1) → ℝ := fun r ↦ dρ r.succ
    let z₁ := deepForward (L := L) (d := d_t) W_t ρ_t x
    let D₀ : Matrix (Fin (d 0)) (Fin (d 0)) ℝ := Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)
    let g₁ : Fin (d 1) → ℝ := (W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D₀ *ᵥ g₀)
    let φ₁ : (Fin (d_t 0) → ℝ) → ℝ := fun z ↦ φ (ρ ⟨0, Nat.zero_lt_succ L⟩
      (W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ z))
    have hfun : (fun W_j ↦ φ (deepForward (Function.update W j'.succ W_j) ρ x)) =
        (fun W_j ↦ φ₁ (deepForward (L := L) (d := d_t)
          (Function.update W_t j' W_j) ρ_t x)) := by
      funext W_j; simp only [deepForward, φ₁]
      have hz_ne : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) ≠ j'.succ :=
        fun h ↦ Nat.zero_ne_add_one j (congrArg Fin.val h)
      have h0 : Function.update W j'.succ W_j ⟨0, Nat.zero_lt_succ L⟩ =
          W ⟨0, Nat.zero_lt_succ L⟩ :=
        Function.update_of_ne hz_ne W_j W
      have htail : (fun r : Fin L ↦ Function.update W j'.succ W_j r.succ) =
          Function.update W_t j' W_j := by
        funext r
        by_cases hr : r = j'
        · subst hr; simp [W_t]
        · have hrs : r.succ ≠ j'.succ := fun h ↦ hr (Fin.succ_injective _ h)
          simp [W_t, Function.update_of_ne hr, Function.update_of_ne hrs]
      rw [h0, htail]
    have hφ₁ : HasFDerivAt φ₁ (dotProductCLM g₁) z₁ := by
      have hcomp : HasFDerivAt φ₁
          ((dotProductCLM g₀).comp (D₀.mulVecLin.toContinuousLinearMap.comp
            (W ⟨0, Nat.zero_lt_succ L⟩).mulVecLin.toContinuousLinearMap)) z₁ :=
        hφ.comp z₁ ((hρ ⟨0, Nat.zero_lt_succ L⟩).comp z₁
          (W ⟨0, Nat.zero_lt_succ L⟩).mulVecLin.toContinuousLinearMap.hasFDerivAt)
      refine hcomp.congr_fderiv ?_
      ext v
      change g₀ ⬝ᵥ (D₀ *ᵥ (W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ v)) = g₁ ⬝ᵥ v
      have hsym : g₀ ⬝ᵥ (D₀ *ᵥ (W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ v)) =
          (D₀ *ᵥ g₀) ⬝ᵥ (W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (Matrix.isSymm_diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)).eq]
      rw [hsym, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hρ_t : ∀ r : Fin L, HasFDerivAt (ρ_t r)
        (Matrix.diagonal (dρ_t r)).mulVecLin.toContinuousLinearMap
        (deepPreAct (L := L) (d := d_t) W_t ρ_t x r) := fun r ↦ hρ r.succ
    change HasGradientAt (fun W_j ↦ φ (deepForward (Function.update W j'.succ W_j) ρ x))
      (Matrix.vecMulVec (Matrix.diagonal (dρ_t j') *ᵥ
        deepBackpropVec W_t (fun r ↦ Matrix.diagonal (dρ_t r)) g₁ j')
        (deepLayerInput W_t ρ_t x j'))
      (W_t j')
    rw [hfun]
    exact hasGradientAt_deepForward_aux (L := L) (d := d_t) hφ₁ hρ_t j'

/-- **Inductive layerwise Frobenius gradient of an `L`-layer LH-DNN (`supplementary.tex:134`)**:
at every layer `ℓ : Fin L`, the partial Frobenius gradient of `deepObjective` with respect to
`W ℓ` equals `ℓ' • vecMulVec (D ℓ *ᵥ deepBackpropVec W D θ_head ℓ) (deepLayerInput W ρ x ℓ)`. -/
theorem hasGradientAt_deepObjective_layer {L : ℕ} {d : ℕ → ℕ}
    {L_loss : ℝ → ℝ} {θ_head : Fin (d 0) → ℝ}
    {W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ} {ℓ' : ℝ}
    (hL : HasDerivAt L_loss ℓ' (θ_head ⬝ᵥ deepForward W ρ x))
    (hρ : ∀ j : Fin L, HasFDerivAt (ρ j)
      (Matrix.diagonal (dρ j)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x j))
    (ℓ : Fin L) :
    HasGradientAt (fun W_ℓ ↦ deepObjective L_loss θ_head (Function.update W ℓ W_ℓ) ρ x)
      (ℓ' • Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
        deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) θ_head ℓ)
        (deepLayerInput W ρ x ℓ))
      (W ℓ) := by
  let φ : (Fin (d 0) → ℝ) → ℝ := fun z ↦ L_loss (θ_head ⬝ᵥ z)
  have hφ : HasFDerivAt φ (dotProductCLM (ℓ' • θ_head)) (deepForward W ρ x) := by
    have hc := hL.comp_hasFDerivAt (deepForward W ρ x) (dotProductCLM θ_head).hasFDerivAt
    refine hc.congr_fderiv ?_
    ext v; simp [dotProductCLM, LinearMap.coe_toContinuousLinearMap', smul_dotProduct]
  have hg := hasGradientAt_deepForward_aux hφ hρ ℓ
  have hvec : Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
      deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) (ℓ' • θ_head) ℓ)
      (deepLayerInput W ρ x ℓ) =
      ℓ' • Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
        deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) θ_head ℓ)
        (deepLayerInput W ρ x ℓ) := by
    rw [deepBackpropVec_smul, Matrix.mulVec_smul, Matrix.smul_vecMulVec]
  rwa [hvec] at hg

private noncomputable def lineCLM {m : ℕ} (v : Fin m → ℝ) : ℝ →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v

private lemma hasFDerivAt_zero_smul {m : ℕ} {g : ℝ → Fin m → ℝ}
    (hg : ContinuousAt g 0) :
    HasFDerivAt (fun t : ℝ ↦ t • g t) (lineCLM (g 0)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : Tendsto (fun t : ℝ ↦ g t - g 0) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self] using hg.tendsto.sub (tendsto_const_nhds (x := g 0))
  have ho : (fun t : ℝ ↦ t • (g t - g 0)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hsub.eventually (Metric.ball_mem_nhds 0 hc)] with t ht
    rw [dist_zero_right] at ht
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
  refine ho.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ext r
  simp only [lineCLM, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    zero_add, zero_smul, sub_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_sub_smul_mulVec {m k : ℕ}
    (W₀ Δ : Matrix (Fin m) (Fin k) ℝ) {z : ℝ → Fin k → ℝ} {dz : Fin k → ℝ}
    (hz : HasFDerivAt z (lineCLM dz) 0) :
    HasFDerivAt (fun t : ℝ ↦ (W₀ - t • Δ) *ᵥ z t)
      (lineCLM (-(Δ *ᵥ z 0) + W₀ *ᵥ dz)) 0 := by
  have hW := W₀.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp (0 : ℝ) hz
  have hΔ : ContinuousAt (fun t : ℝ ↦ Δ *ᵥ z t) 0 :=
    (Δ.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp (0 : ℝ) hz).continuousAt
  have hsmul := hasFDerivAt_zero_smul hΔ
  have hsub := hW.sub hsmul
  have heq_clm : W₀.mulVecLin.toContinuousLinearMap.comp (lineCLM dz) - lineCLM (Δ *ᵥ z 0) =
      lineCLM (-(Δ *ᵥ z 0) + W₀ *ᵥ dz) := by
    ext r
    simp only [sub_apply, ContinuousLinearMap.comp_apply, lineCLM,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply]
    ring
  rw [heq_clm] at hsub
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  ext r
  simp only [Function.comp_def, Pi.sub_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

private lemma exists_hasFDerivAt_deepForward_update : ∀ {L : ℕ} {d : ℕ → ℕ}
    {W δ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ},
    (∀ j : Fin L, HasFDerivAt (ρ j)
      (Matrix.diagonal (dρ j)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x j)) →
    ∃ dz : Fin (d 0) → ℝ,
      HasFDerivAt (fun t : ℝ ↦ deepForward (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x) (lineCLM dz) 0 ∧
      ∀ θ : Fin (d 0) → ℝ,
        θ ⬝ᵥ dz = - ∑ ℓ : Fin L,
          ⟪δ ℓ, Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
            deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) θ ℓ)
            (deepLayerInput W ρ x ℓ)⟫_ℝ
  | 0, d, _, _, _, _, x, _ => by
    refine ⟨0, ?_, fun θ ↦ by simp⟩
    have hc := hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)
    have h0 : (0 : ℝ →L[ℝ] (Fin (d 0) → ℝ)) = lineCLM 0 := by ext; simp [lineCLM]
    rwa [h0] at hc
  | L + 1, d, W, δ, ρ, dρ, x, hρ => by
    let d_t : ℕ → ℕ := fun i ↦ d (i + 1)
    let W_t : ∀ r : Fin L, Matrix (Fin (d_t r.1)) (Fin (d_t (r.1 + 1))) ℝ := fun r ↦ W r.succ
    let δ_t : ∀ r : Fin L, Matrix (Fin (d_t r.1)) (Fin (d_t (r.1 + 1))) ℝ := fun r ↦ δ r.succ
    let ρ_t : ∀ r : Fin L, (Fin (d_t r.1) → ℝ) → Fin (d_t r.1) → ℝ := fun r ↦ ρ r.succ
    let dρ_t : ∀ r : Fin L, Fin (d_t r.1) → ℝ := fun r ↦ dρ r.succ
    obtain ⟨dz₁, hdz₁, hdot₁⟩ :=
      exists_hasFDerivAt_deepForward_update (L := L) (d := d_t) (W := W_t) (δ := δ_t)
        (ρ := ρ_t) (dρ := dρ_t) (x := x) (fun r ↦ hρ r.succ)
    let z₁_fn : ℝ → Fin (d 1) → ℝ :=
      fun t ↦ deepForward (L := L) (d := d_t) (fun r ↦ W_t r - t • δ_t r) ρ_t x
    have hz₁_0 : z₁_fn 0 = deepForward (L := L) (d := d_t) W_t ρ_t x := by
      simp [z₁_fn]
    have hk₀ : HasFDerivAt (fun t : ℝ ↦ (W ⟨0, Nat.zero_lt_succ L⟩ -
        t • δ ⟨0, Nat.zero_lt_succ L⟩) *ᵥ z₁_fn t)
        (lineCLM (-(δ ⟨0, Nat.zero_lt_succ L⟩ *ᵥ z₁_fn 0) +
          W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ dz₁)) 0 :=
      hasFDerivAt_sub_smul_mulVec (W ⟨0, Nat.zero_lt_succ L⟩) (δ ⟨0, Nat.zero_lt_succ L⟩) hdz₁
    let D₀ : Matrix (Fin (d 0)) (Fin (d 0)) ℝ := Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)
    have hρ0 : HasFDerivAt (ρ ⟨0, Nat.zero_lt_succ L⟩) D₀.mulVecLin.toContinuousLinearMap
        (W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ deepForward (L := L) (d := d_t) W_t ρ_t x) :=
      hρ ⟨0, Nat.zero_lt_succ L⟩
    have heq0 : (W ⟨0, Nat.zero_lt_succ L⟩ - (0 : ℝ) • δ ⟨0, Nat.zero_lt_succ L⟩) *ᵥ z₁_fn 0 =
        W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ deepForward (L := L) (d := d_t) W_t ρ_t x := by
      rw [zero_smul, sub_zero, hz₁_0]
    have hcomp := (heq0 ▸ hρ0).comp (0 : ℝ) hk₀
    have hclm : D₀.mulVecLin.toContinuousLinearMap.comp
        (lineCLM (-(δ ⟨0, Nat.zero_lt_succ L⟩ *ᵥ z₁_fn 0) +
          W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ dz₁)) =
        lineCLM (D₀ *ᵥ (-(δ ⟨0, Nat.zero_lt_succ L⟩ *ᵥ z₁_fn 0) +
          W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ dz₁)) := by
      ext r; simp [lineCLM]
    rw [hclm] at hcomp
    refine ⟨D₀ *ᵥ (-(δ ⟨0, Nat.zero_lt_succ L⟩ *ᵥ z₁_fn 0) +
        W ⟨0, Nat.zero_lt_succ L⟩ *ᵥ dz₁), hcomp, fun θ ↦ ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg]
    have hsym : ∀ v : Fin (d 0) → ℝ, θ ⬝ᵥ (D₀ *ᵥ v) = (D₀ *ᵥ θ) ⬝ᵥ v := fun v ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (Matrix.isSymm_diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)).eq]
    rw [hsym, hsym, hz₁_0, Matrix.dotProduct_mulVec (D₀ *ᵥ θ) (W ⟨0, Nat.zero_lt_succ L⟩) dz₁,
      ← Matrix.mulVec_transpose]
    have hfrob0 : (D₀ *ᵥ θ) ⬝ᵥ (δ ⟨0, Nat.zero_lt_succ L⟩ *ᵥ
        deepForward (L := L) (d := d_t) W_t ρ_t x) =
        ⟪δ ⟨0, Nat.zero_lt_succ L⟩, Matrix.vecMulVec (D₀ *ᵥ θ)
          (deepForward (L := L) (d := d_t) W_t ρ_t x)⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hfrob0, hdot₁ ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D₀ *ᵥ θ)), Fin.sum_univ_succ]
    have hz0_eq : (0 : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ := rfl
    rw [hz0_eq]
    change -⟪δ ⟨0, Nat.zero_lt_succ L⟩, Matrix.vecMulVec (D₀ *ᵥ θ)
        (deepForward (L := L) (d := d_t) W_t ρ_t x)⟫_ℝ +
      -∑ r : Fin L, ⟪δ_t r, Matrix.vecMulVec (Matrix.diagonal (dρ_t r) *ᵥ
        deepBackpropVec W_t (fun j ↦ Matrix.diagonal (dρ_t j))
          ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D₀ *ᵥ θ)) r)
        (deepLayerInput W_t ρ_t x r)⟫_ℝ =
      -(⟪δ ⟨0, Nat.zero_lt_succ L⟩, Matrix.vecMulVec (D₀ *ᵥ θ)
          (deepForward (L := L) (d := d_t) W_t ρ_t x)⟫_ℝ +
        ∑ r : Fin L, ⟪δ_t r, Matrix.vecMulVec (Matrix.diagonal (dρ_t r) *ᵥ
          deepBackpropVec W_t (fun j ↦ Matrix.diagonal (dρ_t j))
            ((W ⟨0, Nat.zero_lt_succ L⟩)ᵀ *ᵥ (D₀ *ᵥ θ)) r)
          (deepLayerInput W_t ρ_t x r)⟫_ℝ)
    ring

private lemma frobenius_inner_smul_right {m k : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin k) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Joint multi-layer directional derivative of `deepObjective` (`supplementary.tex:123`)**:
under simultaneous layerwise updates `t ↦ fun ℓ ↦ W ℓ - t • δ ℓ`, `deepObjective` has exact
directional derivative `- ∑ ℓ, ⟪δ ℓ, G ℓ⟫_ℝ` at `t = 0`, where `G ℓ` is the partial Frobenius
gradient at layer `ℓ` from `hasGradientAt_deepObjective_layer`. -/
theorem hasDerivAt_deepObjective_update {L : ℕ} {d : ℕ → ℕ}
    {L_loss : ℝ → ℝ} {θ_head : Fin (d 0) → ℝ}
    {W δ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ} {ℓ' : ℝ}
    (hL : HasDerivAt L_loss ℓ' (θ_head ⬝ᵥ deepForward W ρ x))
    (hρ : ∀ j : Fin L, HasFDerivAt (ρ j)
      (Matrix.diagonal (dρ j)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x j)) :
    HasDerivAt (fun t : ℝ ↦ deepObjective L_loss θ_head (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x)
      (- ∑ ℓ : Fin L, ⟪δ ℓ, ℓ' • Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
        deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) θ_head ℓ)
        (deepLayerInput W ρ x ℓ)⟫_ℝ) 0 := by
  obtain ⟨dz, hdz, hdot⟩ := exists_hasFDerivAt_deepForward_update (δ := δ) hρ
  have hlin : HasDerivAt (fun t : ℝ ↦ θ_head ⬝ᵥ deepForward (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x)
      (θ_head ⬝ᵥ dz) 0 := by
    have hc := ((dotProductCLM θ_head).hasFDerivAt.comp (0 : ℝ) hdz).hasDerivAt
    simpa only [Function.comp_def, dotProductCLM, lineCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] using hc
  have h0 : θ_head ⬝ᵥ deepForward (fun ℓ ↦ W ℓ - (0 : ℝ) • δ ℓ) ρ x =
      θ_head ⬝ᵥ deepForward W ρ x := by simp
  have hcomp := (h0 ▸ hL).comp (0 : ℝ) hlin
  refine hcomp.congr_deriv ?_
  rw [hdot θ_head, mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ (frobenius_inner_smul_right _ _ _).symm

/-- Exact directional derivative of the top logit `θ_head ⬝ᵥ deepForward (W - t • δ) ρ x`. -/
theorem hasDerivAt_deepForward_logit_update {L : ℕ} {d : ℕ → ℕ}
    (θ_head : Fin (d 0) → ℝ)
    {W δ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ}
    (hρ : ∀ j : Fin L, HasFDerivAt (ρ j)
      (Matrix.diagonal (dρ j)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x j)) :
    HasDerivAt (fun t : ℝ ↦ θ_head ⬝ᵥ deepForward (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x)
      (- ∑ ℓ : Fin L, ⟪δ ℓ, Matrix.vecMulVec (Matrix.diagonal (dρ ℓ) *ᵥ
        deepBackpropVec W (fun j ↦ Matrix.diagonal (dρ j)) θ_head ℓ)
        (deepLayerInput W ρ x ℓ)⟫_ℝ) 0 := by
  simpa only [deepObjective_apply, id_eq, one_smul] using
    hasDerivAt_deepObjective_update (L_loss := id) (θ_head := θ_head) (δ := δ)
      (hasDerivAt_id (θ_head ⬝ᵥ deepForward W ρ x)) hρ

end DeepForwardAndBackprop

/-! ### 2. Deep network counterexample, Gram-invariant repairs, and layerwise Jacobian repair -/

section DeepProjectedGradient

private lemma eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {r : ℝ}
    (hg : HasDerivAt g (-r) 0) (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  have hslope : (fun t : ℝ ↦ slope g 0 t) = fun t : ℝ ↦ t⁻¹ * (g t - g 0) := by
    ext t; rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ)) (𝓝 (-r)) := by
    simpa only [hslope] using (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  filter_upwards [htend.eventually (gt_mem_nhds (neg_lt_zero.mpr hr)), self_mem_nhdsWithin]
    with t hmul ht
  by_contra hge; push Not at hge
  exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr hge)) hmul

/-- **Two-layer linear counterexample to output-space projection**: with `ρ = id`,
`m₁ = m₂ = 2`, `d = 1`, `x = ![1]`, `s₁ = ![ ![1, 0], ![1, 1] ]`, `s₂ = 0`,
`θ₁ = ![1, 0]`, `θ₂ = ![0, 1]`, `L₁(u) = u ^ 2`, and `L₂(u) = u`: `(s₁, s₂)` is a global
minimum of `f₁`, `δ₂ = Matrix.of fun _ _ ↦ 1`, yet `θ₁ ⬝ᵥ (s₁ *ᵥ (δ₂ *ᵥ x)) = 1 ≠ 0`, `f₁`
strictly increases as `t ^ 2`, and `nsCombine f₁ f₂` strictly increases for every `t > 0`. -/
theorem prop3_thm6_two_layer_counterexample :
    let x : Fin 1 → ℝ := ![1]
    let s₁ : Matrix (Fin 2) (Fin 2) ℝ := ![ ![1, 0], ![1, 1] ]
    let s₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
    let θ₁ : Fin 2 → ℝ := ![1, 0]
    let θ₂ : Fin 2 → ℝ := ![0, 1]
    let L₁ : ℝ → ℝ := fun u ↦ u ^ 2
    let L₂ : ℝ → ℝ := fun u ↦ u
    let f₁ : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ → ℝ :=
      fun p ↦ twoLayerObjective L₁ id id θ₁ p.1 p.2 x
    let f₂ : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ → ℝ :=
      fun p ↦ twoLayerObjective L₂ id id θ₂ p.1 p.2 x
    let P := (rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) θ₁).kernelProj
    let δ₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • Matrix.vecMulVec (P *ᵥ θ₂) (s₂ *ᵥ x)
    let δ₂ : Matrix (Fin 2) (Fin 1) ℝ := (1 : ℝ) • Matrix.vecMulVec (s₁ᵀ *ᵥ (P *ᵥ θ₂)) x
    IsMinOn f₁ Set.univ (s₁, s₂) ∧
      δ₁ = 0 ∧
      δ₂ = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧
      θ₁ ⬝ᵥ (s₁ *ᵥ (δ₂ *ᵥ x)) = 1 ∧
      θ₁ ⬝ᵥ (s₁ *ᵥ (δ₂ *ᵥ x)) ≠ 0 ∧
      ∀ t : ℝ, 0 < t →
        f₁ (s₁ - t • δ₁, s₂ - t • δ₂) = t ^ 2 ∧
        f₁ (s₁, s₂) < f₁ (s₁ - t • δ₁, s₂ - t • δ₂) ∧
        nsCombine f₁ f₂ (s₁ - t • δ₁, s₂ - t • δ₂) =
          ((t ^ 2 : ℝ) : ℝ*) + Hyperreal.epsilon * ((-2 * t : ℝ) : ℝ*) ∧
        nsCombine f₁ f₂ (s₁, s₂) < nsCombine f₁ f₂ (s₁ - t • δ₁, s₂ - t • δ₂) := by
  intro x s₁ s₂ θ₁ θ₂ L₁ L₂ f₁ f₂ P δ₁ δ₂
  have hmin : IsMinOn f₁ Set.univ (s₁, s₂) := fun p _ ↦ by
    simp only [f₁, twoLayerObjective_apply, L₁, id_eq, s₂, Matrix.zero_mulVec, Matrix.mulVec_zero,
      dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _
  have hδ₁ : δ₁ = 0 := by simp [δ₁, s₂]
  have hv_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ θ₁ ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0; norm_num [θ₁] at h00
  have hvv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ θ₁) ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ θ₁) = 1 := by
    norm_num [θ₁, dotProduct, Fin.sum_univ_two]
  have hproj : P = 1 - Matrix.vecMulVec θ₁ θ₁ := by
    change (rowProjMatrix 1 θ₁).kernelProj = 1 - Matrix.vecMulVec θ₁ θ₁
    rw [rowProjMatrix_def, Matrix.kernelProj_rowVec_eq_one_sub hv_ne, hvv]; simp
  have hPθ₂ : P *ᵥ θ₂ = ![0, 1] := by
    ext i; fin_cases i <;> simp [hproj, θ₁, θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hδ₂ : δ₂ = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have hsP : s₁ᵀ *ᵥ (P *ᵥ θ₂) = ![1, 1] := by
      rw [hPθ₂]
      ext i
      fin_cases i
      all_goals
        simp [s₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rfl
    ext i j
    fin_cases j
    fin_cases i <;> simp [δ₂, hsP, x]
  have hsens : θ₁ ⬝ᵥ (s₁ *ᵥ (δ₂ *ᵥ x)) = 1 := by
    rw [hδ₂]; norm_num [θ₁, s₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
  refine ⟨hmin, hδ₁, hδ₂, hsens, by rw [hsens]; exact one_ne_zero, fun t ht ↦ ?_⟩
  have hf1_0 : f₁ (s₁, s₂) = 0 := by simp [f₁, twoLayerObjective_apply, L₁, s₂]
  have hf2_0 : f₂ (s₁, s₂) = 0 := by simp [f₂, twoLayerObjective_apply, L₂, s₂]
  have hf1_t : f₁ (s₁ - t • δ₁, s₂ - t • δ₂) = t ^ 2 := by
    simp only [f₁, twoLayerObjective_apply, L₁, id_eq, hδ₁, smul_zero, sub_zero, s₂, zero_sub,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg,
      dotProduct_smul, smul_eq_mul, neg_sq]; rw [hsens, mul_one]
  have hf2_t : f₂ (s₁ - t • δ₁, s₂ - t • δ₂) = -2 * t := by
    simp only [f₂, twoLayerObjective_apply, L₂, id_eq, hδ₁, smul_zero, sub_zero, s₂, zero_sub,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg,
      dotProduct_smul, smul_eq_mul]
    rw [hδ₂]
    norm_num [θ₂, s₁, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  have hns_eq : nsCombine f₁ f₂ (s₁ - t • δ₁, s₂ - t • δ₂) =
      ((t ^ 2 : ℝ) : ℝ*) + Hyperreal.epsilon * ((-2 * t : ℝ) : ℝ*) := by
    rw [nsCombine_apply, hf1_t, hf2_t]
  refine ⟨hf1_t, by rw [hf1_0, hf1_t]; positivity, hns_eq, ?_⟩
  rw [show nsCombine f₁ f₂ (s₁, s₂) = 0 by simp [nsCombine_apply, hf1_0, hf2_0], hns_eq]
  have htwo : 2 * Hyperreal.epsilon < (t : ℝ*) := by
    have hmul := mul_lt_mul_of_pos_left (Hyperreal.epsilon_lt_of_pos (half_pos ht))
      (by norm_num : (0 : ℝ*) < 2)
    have hhalf : (2 : ℝ*) * ((t / 2 : ℝ) : ℝ*) = (t : ℝ*) := by
      exact_mod_cast (by ring : (2 : ℝ) * (t / 2) = t)
    rwa [hhalf] at hmul
  have hprod := mul_pos (Hyperreal.coe_pos.mpr ht) (sub_pos.mpr htwo)
  have halg : (t : ℝ*) * ((t : ℝ*) - 2 * Hyperreal.epsilon) =
      ((t ^ 2 : ℝ) : ℝ*) + Hyperreal.epsilon * ((-2 * t : ℝ) : ℝ*) := by
    have hc1 : ((t ^ 2 : ℝ) : ℝ*) = (t : ℝ*) * (t : ℝ*) := by exact_mod_cast (sq t)
    have hc2 : ((-2 * t : ℝ) : ℝ*) = -(2 : ℝ*) * (t : ℝ*) := by
      exact_mod_cast (by ring : -2 * t = (-2) * t)
    rw [hc1, hc2]; ring
  rwa [halg] at hprod

/-- **Necessary and sufficient Gram-invariance characterization (`supplementary.tex:80, 141`)**:
for any row-constraint matrix `A : Matrix (Fin i) (Fin m) ℝ` and upstream sensitivity matrix
`S : Matrix (Fin m) (Fin k) ℝ`, `A * (S * Sᵀ * A.kernelProj) = 0` holds if and only if
`Commute (S * Sᵀ) A.kernelProj`, and if and only if `∃ C, A * (S * Sᵀ) = C * A`. -/
theorem mul_gram_mul_kernelProj_eq_zero_iff {i m k : ℕ}
    (A : Matrix (Fin i) (Fin m) ℝ) (S : Matrix (Fin m) (Fin k) ℝ) :
    (A * (S * Sᵀ * A.kernelProj) = 0 ↔ Commute (S * Sᵀ) A.kernelProj) ∧
      (A * (S * Sᵀ * A.kernelProj) = 0 ↔
        ∃ C : Matrix (Fin i) (Fin i) ℝ, A * (S * Sᵀ) = C * A) := by
  have hH : (S * Sᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomm_iff : A * (S * Sᵀ * A.kernelProj) = 0 ↔ Commute (S * Sᵀ) A.kernelProj := by
    constructor
    · intro hzero
      have hfix : A.kernelProj * (S * Sᵀ * A.kernelProj) = S * Sᵀ * A.kernelProj :=
        (Matrix.kernelProj_mul_eq_self_iff_mul_eq_zero A (S * Sᵀ * A.kernelProj)).mpr hzero
      have hPT : A.kernelProjᵀ = A.kernelProj := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kernelProj]
      have hSST : (S * Sᵀ)ᵀ = S * Sᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      have hRHS_tr : (S * Sᵀ * A.kernelProj)ᵀ = A.kernelProj * (S * Sᵀ) := by
        rw [Matrix.transpose_mul, hPT, hSST]
      have hadj : A.kernelProj * (S * Sᵀ) = A.kernelProj * (S * Sᵀ * A.kernelProj) := by
        calc A.kernelProj * (S * Sᵀ)
            = (S * Sᵀ * A.kernelProj)ᵀ := hRHS_tr.symm
          _ = (A.kernelProj * (S * Sᵀ * A.kernelProj))ᵀ := congrArg Matrix.transpose hfix.symm
          _ = (S * Sᵀ * A.kernelProj)ᵀ * A.kernelProjᵀ := Matrix.transpose_mul _ _
          _ = A.kernelProj * (S * Sᵀ * A.kernelProj) := by
              rw [hRHS_tr, hPT, Matrix.mul_assoc A.kernelProj (S * Sᵀ) A.kernelProj]
      exact (hadj.trans hfix).symm
    · intro hcomm
      rw [hcomm.eq, ← Matrix.mul_assoc, Matrix.mul_kernelProj, Matrix.zero_mul]
  exact ⟨hcomm_iff, hcomm_iff.trans (Matrix.commute_kernelProj_iff_exists_mul_eq A hH)⟩

/-- **Gram-invariant matrix intertwining lemma**: under rowspan Gram invariance
`∀ ℓ, ∃ C_ℓ, A * (M ℓ * (M ℓ)ᵀ) = C_ℓ * A`, `P := A.kernelProj` preserves `ker(A)` at every
layer (`A * (M ℓ * (M ℓ)ᵀ * P) = 0`) and yields nonnegative layerwise inner products. -/
theorem prop3_repaired_gram_invariant {L i m : ℕ} {k : Fin L → ℕ}
    (A : Matrix (Fin i) (Fin m) ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin m) (Fin (k ℓ)) ℝ)
    (hgram : ∀ ℓ : Fin L, ∃ C : Matrix (Fin i) (Fin i) ℝ, A * (M ℓ * (M ℓ)ᵀ) = C * A) :
    let P := A.kernelProj
    (∀ ℓ : Fin L, A * (M ℓ * (M ℓ)ᵀ * P) = 0) ∧
      (∀ (ℓ : Fin L) (θ : Fin m → ℝ),
        ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ) =
            ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ∧
          0 ≤ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ)) ∧
      (∀ θ : Fin m → ℝ,
        A *ᵥ (∑ ℓ : Fin L, (M ℓ * (M ℓ)ᵀ) *ᵥ (P *ᵥ θ)) = 0 ∧
          0 ≤ ∑ ℓ : Fin L, ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ)) := by
  intro P
  have hker_ℓ : ∀ ℓ : Fin L, A * (M ℓ * (M ℓ)ᵀ * P) = 0 := fun ℓ ↦ by
    obtain ⟨C, hC⟩ := hgram ℓ
    rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc, Matrix.mul_kernelProj, Matrix.mul_zero]
  have hcomm_ℓ : ∀ ℓ : Fin L, Commute (M ℓ * (M ℓ)ᵀ) P := fun ℓ ↦ by
    have hH : (M ℓ * (M ℓ)ᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (Matrix.commute_kernelProj_iff_exists_mul_eq A hH).mpr (hgram ℓ)
  have hinner_ℓ : ∀ (ℓ : Fin L) (θ : Fin m → ℝ),
      ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ) =
          ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ∧
        0 ≤ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ) := fun ℓ θ ↦ by
    have hP2 : P * (M ℓ * (M ℓ)ᵀ) = P * (M ℓ * (M ℓ)ᵀ) * P := by
      calc P * (M ℓ * (M ℓ)ᵀ) = (P * P) * (M ℓ * (M ℓ)ᵀ) := by rw [Matrix.kernelProj_mul_self A]
        _ = P * (P * (M ℓ * (M ℓ)ᵀ)) := Matrix.mul_assoc _ _ _
        _ = P * ((M ℓ * (M ℓ)ᵀ) * P) := by rw [(hcomm_ℓ ℓ).eq]
        _ = P * (M ℓ * (M ℓ)ᵀ) * P := (Matrix.mul_assoc _ _ _).symm
    have hPsym : ∀ u v : Fin m → ℝ, (P *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (P *ᵥ v) := fun u v ↦ by
      calc (P *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _
        _ = (Pᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (P *ᵥ v) := by
          rw [show P = A.kernelProj from rfl, Matrix.transpose_kernelProj, dotProduct_comm]
    have hMsym : ∀ u v : Fin m → ℝ,
        ((M ℓ)ᵀ *ᵥ u) ⬝ᵥ ((M ℓ)ᵀ *ᵥ v) = u ⬝ᵥ ((M ℓ * (M ℓ)ᵀ) *ᵥ v) := fun u v ↦ by
      symm
      calc u ⬝ᵥ ((M ℓ * (M ℓ)ᵀ) *ᵥ v) = u ⬝ᵥ (M ℓ *ᵥ ((M ℓ)ᵀ *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
        _ = (u ᵥ* M ℓ) ⬝ᵥ ((M ℓ)ᵀ *ᵥ v) := Matrix.dotProduct_mulVec u (M ℓ) _
        _ = ((M ℓ)ᵀ *ᵥ u) ⬝ᵥ ((M ℓ)ᵀ *ᵥ v) :=
          congrArg (· ⬝ᵥ _) (Matrix.mulVec_transpose (M ℓ) u).symm
    have heq : ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ) =
        ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) := by
      calc ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ θ)
            = (P *ᵥ θ) ⬝ᵥ ((M ℓ * (M ℓ)ᵀ) *ᵥ θ) := hMsym (P *ᵥ θ) θ
        _ = θ ⬝ᵥ ((P * (M ℓ * (M ℓ)ᵀ)) *ᵥ θ) := by rw [hPsym, Matrix.mulVec_mulVec]
        _ = θ ⬝ᵥ ((P * (M ℓ * (M ℓ)ᵀ) * P) *ᵥ θ) := by rw [← hP2]
        _ = (P *ᵥ θ) ⬝ᵥ ((M ℓ * (M ℓ)ᵀ) *ᵥ (P *ᵥ θ)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hPsym]
        _ = ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) ⬝ᵥ ((M ℓ)ᵀ *ᵥ (P *ᵥ θ)) := (hMsym (P *ᵥ θ) (P *ᵥ θ)).symm
    exact ⟨heq, by rw [heq]; simpa only [star_trivial] using
      dotProduct_star_self_nonneg ((M ℓ)ᵀ *ᵥ (P *ᵥ θ))⟩
  refine ⟨hker_ℓ, hinner_ℓ, fun θ ↦ ⟨?_, Finset.sum_nonneg fun ℓ _ ↦ (hinner_ℓ ℓ θ).2⟩⟩
  rw [Matrix.mulVec_sum]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hk := hker_ℓ ℓ; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hk ⊢
  rw [hk, Matrix.zero_mulVec]

/-- Layerwise upstream sensitivity matrix `deepTailSens W D ℓ : Matrix (Fin (d 0)) (Fin (d ℓ.1)) ℝ`
(`1` at `ℓ = 0`, and `W₀ * D₁ᵀ * W₁ * ... * D_ℓᵀ` for `ℓ ≥ 1`), matching the factor
`(∏_{j < ℓ} θ_{s_j} ρ'_{k_{j+1}})` in `supplementary.tex:123, 141`. -/
def deepTailSens : ∀ {L : ℕ} {d : ℕ → ℕ},
    (∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ) →
    (∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d ℓ.1)) ℝ) →
    ∀ (ℓ : Fin (L + 1)), Matrix (Fin (d 0)) (Fin (d ℓ.1)) ℝ
  | _, _, _, _, ⟨0, _⟩ => 1
  | 0, _, _, _, ⟨_ + 1, hj⟩ => absurd hj (by omega)
  | L + 1, d, W, D, ⟨j + 1, hj⟩ =>
    W ⟨0, Nat.zero_lt_succ (L + 1)⟩ *
      (D ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ L)⟩)ᵀ *
      deepTailSens (L := L) (d := fun i ↦ d (i + 1))
        (fun r ↦ W r.succ) (fun r ↦ D r.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Exact relation between `deepTailSens` and `deepBackpropVec`: at every layer `ℓ : Fin (L + 1)`,
`(deepTailSens W D ℓ)ᵀ *ᵥ (D 0 *ᵥ θ) = D ℓ *ᵥ deepBackpropVec W D θ ℓ`. -/
theorem deepTailSens_transpose_mulVec : ∀ {L : ℕ} {d : ℕ → ℕ}
    (W : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ)
    (D : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d ℓ.1)) ℝ)
    (θ : Fin (d 0) → ℝ) (ℓ : Fin (L + 1)),
    (deepTailSens W D ℓ)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ) =
      D ℓ *ᵥ deepBackpropVec W D θ ℓ
  | 0, _, _, D, θ, ⟨0, hℓ⟩ => by
    have hh : hℓ = Nat.zero_lt_succ 0 := Subsingleton.elim _ _
    subst hh
    change (1 : Matrix _ _ ℝ)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ 0⟩ *ᵥ θ) =
      D ⟨0, Nat.zero_lt_succ 0⟩ *ᵥ θ
    simp
  | L + 1, _, _, D, θ, ⟨0, hℓ⟩ => by
    have hh : hℓ = Nat.zero_lt_succ (L + 1) := Subsingleton.elim _ _
    subst hh
    change (1 : Matrix _ _ ℝ)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ (L + 1)⟩ *ᵥ θ) =
      D ⟨0, Nat.zero_lt_succ (L + 1)⟩ *ᵥ θ
    simp
  | 0, _, _, _, _, ⟨_ + 1, hj⟩ => absurd hj (by omega)
  | L + 1, d, W, D, θ, ⟨j + 1, hj⟩ => by
    have hj' : j < L + 1 := by omega
    have hhh : hj = Nat.succ_lt_succ hj' := Subsingleton.elim _ _
    subst hhh
    let j_fin : Fin (L + 1) := ⟨j, hj'⟩
    change (W ⟨0, Nat.zero_lt_succ (L + 1)⟩ *
        (D ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ L)⟩)ᵀ *
        deepTailSens (L := L) (d := fun i ↦ d (i + 1))
          (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ D r.succ) j_fin)ᵀ *ᵥ
        (D ⟨0, Nat.zero_lt_succ (L + 1)⟩ *ᵥ θ) =
      D j_fin.succ *ᵥ deepBackpropVec (L := L + 1) (d := fun i ↦ d (i + 1))
        (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ D r.succ)
        ((W ⟨0, Nat.zero_lt_succ (L + 1)⟩)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ (L + 1)⟩ *ᵥ θ))
        j_fin
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    exact deepTailSens_transpose_mulVec (L := L) (d := fun i ↦ d (i + 1))
      (fun r : Fin (L + 1) ↦ W r.succ) (fun r : Fin (L + 1) ↦ D r.succ)
      ((W ⟨0, Nat.zero_lt_succ (L + 1)⟩)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ (L + 1)⟩ *ᵥ θ))
      j_fin

private lemma frobenius_inner_smul_vecMulVec {m k : ℕ} (a b : ℝ) (u v : Fin m → ℝ)
    (z : Fin k → ℝ) :
    ⟪a • Matrix.vecMulVec u z, b • Matrix.vecMulVec v z⟫_ℝ =
      a * b * (u ⬝ᵥ v) * (z ⬝ᵥ z) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ r : Fin m, ∑ c : Fin k, (a • Matrix.vecMulVec u z) r c * (b • Matrix.vecMulVec v z) r c
        = ∑ r : Fin m, (a * b * (u r * v r)) * ∑ c : Fin k, z c * z c := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
          ring
    _ = (∑ r : Fin m, a * b * (u r * v r)) * ∑ c : Fin k, z c * z c :=
          (Finset.sum_mul Finset.univ _ _).symm
    _ = a * b * (u ⬝ᵥ v) * (z ⬝ᵥ z) := by
          simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- Idempotent diagonal top-layer Jacobians (`D₀ * D₀ = D₀`, e.g. ReLU or linear activations)
automatically commute with `(multiRowProjMatrix D₀ θPrev).kernelProj`. -/
theorem commute_top_diag_multiRowProjMatrix_of_idempotent {p m : ℕ} (dρ₀ : Fin m → ℝ)
    (θPrev : Fin p → Fin m → ℝ)
    (hidem : Matrix.diagonal dρ₀ * Matrix.diagonal dρ₀ = Matrix.diagonal dρ₀) :
    Commute (Matrix.diagonal dρ₀) (multiRowProjMatrix (Matrix.diagonal dρ₀) θPrev).kernelProj := by
  have hsymm : (Matrix.diagonal dρ₀).IsSymm := Matrix.isSymm_diagonal dρ₀
  have hH : (Matrix.diagonal dρ₀).IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [multiRowProjMatrix_eq_mul_of_isSymm hsymm θPrev]
  exact Matrix.commute_kernelProj_mul_right (Matrix.of θPrev) hH hidem

/-- **Repaired Theorem 6 on `deepObjective` (Gram-invariant multi-head deep LH-DNN)**: for an
`(L + 1)`-layer, `n`-objective LH-DNN where `D₀` commutes with
`P := (multiRowProjMatrix D₀ θ_{<i}).kernelProj` (automatic when `D₀ ^ 2 = D₀`) and the layerwise
propagation matrices `S ℓ := deepTailSens W D ℓ` satisfy `∃ C_ℓ, A * (S ℓ * (S ℓ)ᵀ) = C_ℓ * A`,
simultaneous `(L + 1)`-layer updates `fun ℓ ↦ W ℓ - t • δ ℓ` along the output-projected head
`P *ᵥ θ_heads i`:
1. coincide at every layer with the partial Frobenius gradients from
   `hasGradientAt_deepObjective_layer`;
2. satisfy `⟪δ ℓ, G j ℓ⟫_ℝ = 0` at every layer and have zero joint directional derivative on
   `deepObjective (L_loss j)` for every higher-priority objective `j < i`;
3. satisfy `⟪δ ℓ, G i ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2` at every layer, have joint directional derivative
   `- ∑ ℓ, ‖δ ℓ‖ ^ 2 ≤ 0` on `deepObjective (L_loss i)`, and strictly decrease
   `deepObjective (L_loss i)` on `𝓝[>] 0` whenever `∃ ℓ, δ ℓ ≠ 0`. -/
theorem thm6_repaired_deepObjective_gram_invariant {n L : ℕ} {d : ℕ → ℕ}
    {L_loss : Fin n → ℝ → ℝ} {θ_heads : Fin n → Fin (d 0) → ℝ}
    {W : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin (L + 1), (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin (L + 1), Fin (d ℓ.1) → ℝ}
    {x : Fin (d (L + 1)) → ℝ} {ℓ' : Fin n → ℝ}
    (hL : ∀ j : Fin n, HasDerivAt (L_loss j) (ℓ' j) (θ_heads j ⬝ᵥ deepForward W ρ x))
    (hρ : ∀ r : Fin (L + 1), HasFDerivAt (ρ r)
      (Matrix.diagonal (dρ r)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x r))
    (i : Fin n)
    (hcomm0 : Commute (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
      (multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
        (fun j : Fin i.1 ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩)).kernelProj)
    (hgram : ∀ ℓ : Fin (L + 1), ∃ C : Matrix (Fin i.1) (Fin i.1) ℝ,
      multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
          (fun j : Fin i.1 ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩) *
        (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ *
          (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ)ᵀ) =
        C * multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
          (fun j : Fin i.1 ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩)) :
    let D : ∀ r : Fin (L + 1), Matrix (Fin (d r.1)) (Fin (d r.1)) ℝ :=
      fun r ↦ Matrix.diagonal (dρ r)
    let A := multiRowProjMatrix (D ⟨0, Nat.zero_lt_succ L⟩)
      (fun j : Fin i.1 ↦ θ_heads ⟨j.1, j.isLt.trans i.isLt⟩)
    let P := A.kernelProj
    let G : Fin n → ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun j ℓ ↦ ℓ' j • Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D (θ_heads j) ℓ)
        (deepLayerInput W ρ x ℓ)
    let δ : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ ℓ' i • Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D (P *ᵥ θ_heads i) ℓ)
        (deepLayerInput W ρ x ℓ)
    (∀ (j : Fin n) (ℓ : Fin (L + 1)),
      HasGradientAt (fun W_ℓ ↦ deepObjective (L_loss j) (θ_heads j)
          (Function.update W ℓ W_ℓ) ρ x) (G j ℓ) (W ℓ)) ∧
      (∀ (j : Fin n), j < i →
        (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G j ℓ⟫_ℝ = 0) ∧
          HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss j) (θ_heads j)
            (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x) 0 0) ∧
      (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G i ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss i) (θ_heads i)
          (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x) (- ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2) 0 ∧
      ((∃ ℓ : Fin (L + 1), δ ℓ ≠ 0) →
        0 < ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2 ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            deepObjective (L_loss i) (θ_heads i) (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x <
              deepObjective (L_loss i) (θ_heads i) W ρ x) := by
  intro D A P G δ
  let S := deepTailSens W D
  obtain ⟨hker_S, hinner_S, _⟩ := prop3_repaired_gram_invariant A S hgram
  have hD0P : D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ (P *ᵥ θ_heads i) =
      P *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads i) := by
    rw [Matrix.mulVec_mulVec, hcomm0.eq, ← Matrix.mulVec_mulVec]
  have hgrads : ∀ (j : Fin n) (ℓ : Fin (L + 1)),
      HasGradientAt (fun W_ℓ ↦ deepObjective (L_loss j) (θ_heads j)
          (Function.update W ℓ W_ℓ) ρ x) (G j ℓ) (W ℓ) :=
    fun j ℓ ↦ hasGradientAt_deepObjective_layer (hL j) hρ ℓ
  have horth : ∀ (j : Fin n), j < i →
      (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G j ℓ⟫_ℝ = 0) ∧
        HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss j) (θ_heads j)
          (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x) 0 0 := fun j hj ↦ by
    have hlayer0 : ∀ ℓ : Fin (L + 1), ⟪δ ℓ, G j ℓ⟫_ℝ = 0 := fun ℓ ↦ by
      dsimp only [δ, G]
      rw [frobenius_inner_smul_vecMulVec,
        ← deepTailSens_transpose_mulVec W D (P *ᵥ θ_heads i) ℓ,
        ← deepTailSens_transpose_mulVec W D (θ_heads j) ℓ, hD0P]
      have hrowA : D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads j = A ⟨j.1, hj⟩ := by
        ext c
        simp only [A, multiRowProjMatrix_apply]
      have hdot0 : ((S ℓ)ᵀ *ᵥ (P *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads i))) ⬝ᵥ
          ((S ℓ)ᵀ *ᵥ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads j)) = 0 := by
        rw [hrowA]
        let v := D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads i
        have hzero : (A *ᵥ ((S ℓ * (S ℓ)ᵀ * P) *ᵥ v)) ⟨j.1, hj⟩ = 0 := by
          dsimp only [P]
          rw [Matrix.mulVec_mulVec, hker_S ℓ, Matrix.zero_mulVec]
          rfl
        calc ((S ℓ)ᵀ *ᵥ (P *ᵥ v)) ⬝ᵥ ((S ℓ)ᵀ *ᵥ A ⟨j.1, hj⟩)
              = (A ⟨j.1, hj⟩ ᵥ* S ℓ) ⬝ᵥ ((S ℓ)ᵀ *ᵥ (P *ᵥ v)) := by
                rw [dotProduct_comm, Matrix.mulVec_transpose]
          _ = A ⟨j.1, hj⟩ ⬝ᵥ (S ℓ *ᵥ ((S ℓ)ᵀ *ᵥ (P *ᵥ v))) :=
                (Matrix.dotProduct_mulVec (A ⟨j.1, hj⟩) (S ℓ) _).symm
          _ = A ⟨j.1, hj⟩ ⬝ᵥ ((S ℓ * (S ℓ)ᵀ * P) *ᵥ v) := by
                simp only [← Matrix.mulVec_mulVec]
          _ = (A *ᵥ ((S ℓ * (S ℓ)ᵀ * P) *ᵥ v)) ⟨j.1, hj⟩ := rfl
          _ = 0 := hzero
      rw [hdot0, mul_zero, zero_mul]
    have hderiv := hasDerivAt_deepObjective_update (δ := δ) (hL j) hρ
    have hsum0 : - ∑ ℓ : Fin (L + 1), ⟪δ ℓ, G j ℓ⟫_ℝ = 0 := by
      simp [hlayer0]
    exact ⟨hlayer0, hsum0 ▸ hderiv⟩
  have hself : ∀ ℓ : Fin (L + 1), ⟪δ ℓ, G i ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2 := fun ℓ ↦ by
    rw [← real_inner_self_eq_norm_sq (δ ℓ)]
    dsimp only [δ, G]
    rw [frobenius_inner_smul_vecMulVec, frobenius_inner_smul_vecMulVec,
      ← deepTailSens_transpose_mulVec W D (P *ᵥ θ_heads i) ℓ,
      ← deepTailSens_transpose_mulVec W D (θ_heads i) ℓ, hD0P,
      (hinner_S ℓ (D ⟨0, Nat.zero_lt_succ L⟩ *ᵥ θ_heads i)).1]
  have hderiv_i : HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss i) (θ_heads i)
      (fun ℓ ↦ W ℓ - t • δ ℓ) ρ x) (- ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2) 0 := by
    have hd := hasDerivAt_deepObjective_update (δ := δ) (hL i) hρ
    have hsum_eq : ∑ ℓ : Fin (L + 1), ⟪δ ℓ, G i ℓ⟫_ℝ = ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ hself ℓ
    exact hsum_eq ▸ hd
  refine ⟨hgrads, horth, hself, hderiv_i, fun ⟨ℓ₀, hℓ₀⟩ ↦ ?_⟩
  have hpos : 0 < ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hℓ₀))
      (Finset.single_le_sum (fun ℓ _ ↦ sq_nonneg ‖δ ℓ‖) (Finset.mem_univ ℓ₀))
  refine ⟨hpos, ?_⟩
  simpa only [zero_smul, sub_zero] using eventually_lt_of_hasDerivAt_neg hderiv_i hpos

/-- **Repaired Proposition 3 on `deepObjective` (`\label{prop:deep}`, `n = 2` specialization)**:
bi-objective deep LH-DNN specialization of `thm6_repaired_deepObjective_gram_invariant` proving
first-order primary preservation (`HasDerivAt ... 0 0`), exact secondary self-alignment and strict
descent, and strict `nsCombine` improvement whenever `f₁` is locally preserved along the update. -/
theorem prop3_repaired_deepObjective_gram_invariant {L : ℕ} {d : ℕ → ℕ}
    {L₁ L₂ : ℝ → ℝ} {θ₁ θ₂ : Fin (d 0) → ℝ}
    {W : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin (L + 1), (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin (L + 1), Fin (d ℓ.1) → ℝ}
    {x : Fin (d (L + 1)) → ℝ} {ℓ₁' ℓ₂' : ℝ}
    (hL₁ : HasDerivAt L₁ ℓ₁' (θ₁ ⬝ᵥ deepForward W ρ x))
    (hL₂ : HasDerivAt L₂ ℓ₂' (θ₂ ⬝ᵥ deepForward W ρ x))
    (hρ : ∀ r : Fin (L + 1), HasFDerivAt (ρ r)
      (Matrix.diagonal (dρ r)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x r))
    (hcomm0 : Commute (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
      (rowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)) θ₁).kernelProj)
    (hgram : ∀ ℓ : Fin (L + 1), ∃ C : Matrix (Fin 1) (Fin 1) ℝ,
      rowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)) θ₁ *
        (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ *
          (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ)ᵀ) =
        C * rowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)) θ₁) :
    let D : ∀ r : Fin (L + 1), Matrix (Fin (d r.1)) (Fin (d r.1)) ℝ :=
      fun r ↦ Matrix.diagonal (dρ r)
    let P := (rowProjMatrix (D ⟨0, Nat.zero_lt_succ L⟩) θ₁).kernelProj
    let G₁ : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ ℓ₁' • Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D θ₁ ℓ) (deepLayerInput W ρ x ℓ)
    let G₂ : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ ℓ₂' • Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D θ₂ ℓ) (deepLayerInput W ρ x ℓ)
    let δ : ∀ ℓ : Fin (L + 1), Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ ℓ₂' • Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D (P *ᵥ θ₂) ℓ)
        (deepLayerInput W ρ x ℓ)
    let f₁ := fun W' ↦ deepObjective L₁ θ₁ W' ρ x
    let f₂ := fun W' ↦ deepObjective L₂ θ₂ W' ρ x
    (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G₁ ℓ⟫_ℝ = 0) ∧
      HasDerivAt (fun t : ℝ ↦ f₁ (fun ℓ ↦ W ℓ - t • δ ℓ)) 0 0 ∧
      (∀ ℓ : Fin (L + 1), ⟪δ ℓ, G₂ ℓ⟫_ℝ = ‖δ ℓ‖ ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ f₂ (fun ℓ ↦ W ℓ - t • δ ℓ)) (- ∑ ℓ : Fin (L + 1), ‖δ ℓ‖ ^ 2) 0 ∧
      ((∃ ℓ : Fin (L + 1), δ ℓ ≠ 0) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), f₂ (fun ℓ ↦ W ℓ - t • δ ℓ) < f₂ W) := by
  intro D P G₁ G₂ δ f₁ f₂
  let L_loss : Fin 2 → ℝ → ℝ := ![L₁, L₂]
  let θ_heads : Fin 2 → Fin (d 0) → ℝ := ![θ₁, θ₂]
  let ℓ' : Fin 2 → ℝ := ![ℓ₁', ℓ₂']
  have hL_pair : ∀ j : Fin 2, HasDerivAt (L_loss j) (ℓ' j) (θ_heads j ⬝ᵥ deepForward W ρ x) := by
    intro j; fin_cases j
    · exact hL₁
    · exact hL₂
  have hA_eq : multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
      (fun j : Fin ((1 : Fin 2).1) ↦ θ_heads ⟨j.1, j.isLt.trans (1 : Fin 2).isLt⟩) =
      rowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩)) θ₁ := by
    ext r c; fin_cases r
    simp [θ_heads]
  have hcomm0' : Commute (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
      (multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
        (fun j : Fin ((1 : Fin 2).1) ↦ θ_heads ⟨j.1, j.isLt.trans (1 : Fin 2).isLt⟩)).kernelProj :=
    hA_eq.symm ▸ hcomm0
  have hgram' : ∀ ℓ : Fin (L + 1), ∃ C : Matrix (Fin ((1 : Fin 2).1)) (Fin ((1 : Fin 2).1)) ℝ,
      multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
          (fun j : Fin ((1 : Fin 2).1) ↦ θ_heads ⟨j.1, j.isLt.trans (1 : Fin 2).isLt⟩) *
        (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ *
          (deepTailSens W (fun r ↦ Matrix.diagonal (dρ r)) ℓ)ᵀ) =
        C * multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
          (fun j : Fin ((1 : Fin 2).1) ↦ θ_heads ⟨j.1, j.isLt.trans (1 : Fin 2).isLt⟩) :=
    fun ℓ ↦ hA_eq.symm ▸ hgram ℓ
  rcases thm6_repaired_deepObjective_gram_invariant (L_loss := L_loss) (θ_heads := θ_heads)
    (ℓ' := ℓ') hL_pair hρ (1 : Fin 2) hcomm0' hgram' with ⟨_, horth, hself, hderiv2, hdesc2⟩
  have h0 := horth 0 (by decide)
  have hP_eq : (multiRowProjMatrix (Matrix.diagonal (dρ ⟨0, Nat.zero_lt_succ L⟩))
      (fun j : Fin ((1 : Fin 2).1) ↦ θ_heads ⟨j.1, j.isLt.trans (1 : Fin 2).isLt⟩)).kernelProj =
      P := congrArg Matrix.kernelProj hA_eq
  dsimp only at h0 hself hderiv2 hdesc2
  rw [hP_eq] at h0 hself hderiv2 hdesc2
  exact ⟨h0.1, h0.2, hself, hderiv2, fun hex ↦ (hdesc2 hex).2⟩

/-- Isometric flattening of an `m × k` matrix to `Fin (m * k) → ℝ` via `finProdFinEquiv`. -/
def flattenMatrix {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : Fin (m * k) → ℝ :=
  fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Inverse unflattening from `Fin (m * k) → ℝ` to an `m × k` matrix via `finProdFinEquiv`. -/
def unflattenMatrix {m k : ℕ} (v : Fin (m * k) → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r c ↦ v (finProdFinEquiv (r, c))

@[simp]
private lemma flattenMatrix_unflattenMatrix {m k : ℕ} (v : Fin (m * k) → ℝ) :
    flattenMatrix (unflattenMatrix v) = v := by
  ext idx
  simp only [flattenMatrix, unflattenMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private lemma frobenius_inner_eq_dotProduct_flatten {m k : ℕ}
    (A B : Matrix (Fin m) (Fin k) ℝ) :
    ⟪A, B⟫_ℝ = flattenMatrix A ⬝ᵥ flattenMatrix B := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct]
  rw [← Fintype.sum_prod_type (fun p : Fin m × Fin k ↦ A p.1 p.2 * B p.1 p.2)]
  exact (Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin m × Fin k ↦ A p.1 p.2 * B p.1 p.2)).symm

/-- **Repaired Theorem 6 on `deepObjective` (Unconditional layerwise Jacobian projection for
arbitrary weights)**: for any `L`-layer, `n`-objective LH-DNN with arbitrary layer dimensions `d`
and arbitrary weight matrices `W` (requiring zero Gram-invariance hypotheses), projecting each
layer's flattened gradient `G_f i ℓ` onto the kernel of the stacked higher-priority logit layer
Jacobians `J ℓ` unconditionally annihilates first-order logit and loss drift at all higher-priority
levels `j < i`, achieves exact self-alignment `⟪δ_jac ℓ, G_f i ℓ⟫_ℝ = ‖δ_jac ℓ‖ ^ 2` at every layer,
and yields strict secondary descent on `deepObjective (L_loss i)` whenever `∃ ℓ, δ_jac ℓ ≠ 0`. -/
theorem thm6_repaired_deepObjective_layerwise_jacobian {n L : ℕ} {d : ℕ → ℕ}
    {L_loss : Fin n → ℝ → ℝ} {θ_heads : Fin n → Fin (d 0) → ℝ}
    {W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ}
    {ρ : ∀ ℓ : Fin L, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ}
    {dρ : ∀ ℓ : Fin L, Fin (d ℓ.1) → ℝ}
    {x : Fin (d L) → ℝ} {ℓ' : Fin n → ℝ}
    (hL : ∀ j : Fin n, HasDerivAt (L_loss j) (ℓ' j) (θ_heads j ⬝ᵥ deepForward W ρ x))
    (hρ : ∀ r : Fin L, HasFDerivAt (ρ r)
      (Matrix.diagonal (dρ r)).mulVecLin.toContinuousLinearMap (deepPreAct W ρ x r))
    (i : Fin n) :
    let D : ∀ r : Fin L, Matrix (Fin (d r.1)) (Fin (d r.1)) ℝ := fun r ↦ Matrix.diagonal (dρ r)
    let G_y : Fin n → ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun j ℓ ↦ Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec W D (θ_heads j) ℓ) (deepLayerInput W ρ x ℓ)
    let G_f : Fin n → ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun j ℓ ↦ ℓ' j • G_y j ℓ
    let J : ∀ ℓ : Fin L, Matrix (Fin i.1) (Fin (d ℓ.1 * d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ Matrix.of fun j : Fin i.1 ↦ flattenMatrix (G_y ⟨j.1, j.isLt.trans i.isLt⟩ ℓ)
    let δ_jac : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ unflattenMatrix ((J ℓ).kernelProj *ᵥ flattenMatrix (G_f i ℓ))
    (∀ (j : Fin n) (ℓ : Fin L),
      HasGradientAt (fun W_ℓ ↦ deepObjective (L_loss j) (θ_heads j)
          (Function.update W ℓ W_ℓ) ρ x) (G_f j ℓ) (W ℓ)) ∧
      (∀ j : Fin n, j < i →
        (∀ ℓ : Fin L, ⟪δ_jac ℓ, G_y j ℓ⟫_ℝ = 0 ∧ ⟪δ_jac ℓ, G_f j ℓ⟫_ℝ = 0) ∧
          HasDerivAt (fun t : ℝ ↦ θ_heads j ⬝ᵥ deepForward (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) 0 0 ∧
          HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss j) (θ_heads j)
            (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) 0 0) ∧
      (∀ ℓ : Fin L, ⟪δ_jac ℓ, G_f i ℓ⟫_ℝ = ‖δ_jac ℓ‖ ^ 2) ∧
      HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss i) (θ_heads i)
          (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) (- ∑ ℓ : Fin L, ‖δ_jac ℓ‖ ^ 2) 0 ∧
      ((∃ ℓ : Fin L, δ_jac ℓ ≠ 0) →
        0 < ∑ ℓ : Fin L, ‖δ_jac ℓ‖ ^ 2 ∧
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
            deepObjective (L_loss i) (θ_heads i) (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x <
              deepObjective (L_loss i) (θ_heads i) W ρ x) := by
  intro D G_y G_f J δ_jac
  have hgrads : ∀ (j : Fin n) (ℓ : Fin L),
      HasGradientAt (fun W_ℓ ↦ deepObjective (L_loss j) (θ_heads j)
          (Function.update W ℓ W_ℓ) ρ x) (G_f j ℓ) (W ℓ) :=
    fun j ℓ ↦ hasGradientAt_deepObjective_layer (hL j) hρ ℓ
  have horth : ∀ j : Fin n, j < i →
      (∀ ℓ : Fin L, ⟪δ_jac ℓ, G_y j ℓ⟫_ℝ = 0 ∧ ⟪δ_jac ℓ, G_f j ℓ⟫_ℝ = 0) ∧
        HasDerivAt (fun t : ℝ ↦ θ_heads j ⬝ᵥ deepForward (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) 0 0 ∧
        HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss j) (θ_heads j)
          (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) 0 0 := fun j hj ↦ by
    have hlayer : ∀ ℓ : Fin L, ⟪δ_jac ℓ, G_y j ℓ⟫_ℝ = 0 ∧ ⟪δ_jac ℓ, G_f j ℓ⟫_ℝ = 0 := fun ℓ ↦ by
      have hy0 : ⟪δ_jac ℓ, G_y j ℓ⟫_ℝ = 0 := by
        rw [frobenius_inner_eq_dotProduct_flatten]
        simp only [δ_jac, flattenMatrix_unflattenMatrix]
        rw [dotProduct_comm]
        have hrow := congrFun (Matrix.mulVec_kernelProj (J ℓ) (flattenMatrix (G_f i ℓ))) ⟨j.1, hj⟩
        simpa [J, Matrix.mulVec] using hrow
      refine ⟨hy0, ?_⟩
      dsimp only [G_f]
      rw [frobenius_inner_smul_right, hy0, mul_zero]
    have hd_logit := hasDerivAt_deepForward_logit_update (θ_heads j) (δ := δ_jac) hρ
    have hsum_y : - ∑ ℓ : Fin L, ⟪δ_jac ℓ, G_y j ℓ⟫_ℝ = 0 := by
      simp [fun ℓ ↦ (hlayer ℓ).1]
    have hd_obj := hasDerivAt_deepObjective_update (δ := δ_jac) (hL j) hρ
    have hsum_f : - ∑ ℓ : Fin L, ⟪δ_jac ℓ, G_f j ℓ⟫_ℝ = 0 := by
      simp [fun ℓ ↦ (hlayer ℓ).2]
    exact ⟨hlayer, hsum_y ▸ hd_logit, hsum_f ▸ hd_obj⟩
  have hself : ∀ ℓ : Fin L, ⟪δ_jac ℓ, G_f i ℓ⟫_ℝ = ‖δ_jac ℓ‖ ^ 2 := fun ℓ ↦ by
    rw [← real_inner_self_eq_norm_sq (δ_jac ℓ), frobenius_inner_eq_dotProduct_flatten,
      frobenius_inner_eq_dotProduct_flatten]
    simp only [δ_jac, flattenMatrix_unflattenMatrix]
    rw [dotProduct_comm]
    exact Matrix.dotProduct_kernelProj_mulVec_eq_self (J ℓ) (flattenMatrix (G_f i ℓ))
  have hderiv_i : HasDerivAt (fun t : ℝ ↦ deepObjective (L_loss i) (θ_heads i)
      (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x) (- ∑ ℓ : Fin L, ‖δ_jac ℓ‖ ^ 2) 0 := by
    have hd := hasDerivAt_deepObjective_update (δ := δ_jac) (hL i) hρ
    have hsum_eq : ∑ ℓ : Fin L, ⟪δ_jac ℓ, G_f i ℓ⟫_ℝ = ∑ ℓ : Fin L, ‖δ_jac ℓ‖ ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ hself ℓ
    exact hsum_eq ▸ hd
  refine ⟨hgrads, horth, hself, hderiv_i, fun ⟨ℓ₀, hℓ₀⟩ ↦ ?_⟩
  have hpos : 0 < ∑ ℓ : Fin L, ‖δ_jac ℓ‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hℓ₀))
      (Finset.single_le_sum (fun ℓ _ ↦ sq_nonneg ‖δ_jac ℓ‖) (Finset.mem_univ ℓ₀))
  refine ⟨hpos, ?_⟩
  simpa only [zero_smul, sub_zero] using eventually_lt_of_hasDerivAt_neg hderiv_i hpos

/-- **Concrete 2-layer non-Gram-invariant witness for
`thm6_repaired_deepObjective_layerwise_jacobian`**: on the exact non-Gram-invariant 2-layer network
(`s₁ = ![ ![1, 0], ![1, 1] ]`, `s₂ = 0`, `x = ![1]`, `θ₁ = ![1, 0]`, `θ₂ = ![0, 1]`,
`L₁(u) = u ^ 2`, `L₂(u) = u`) where output-space projection fails in
`prop3_thm6_two_layer_counterexample`, layerwise Jacobian projection yields `δ_jac 0 = 0` and
`δ_jac 1 = ![ ![0], ![1] ] ≠ 0`, preserving `f₁ = 0` identically while strictly decreasing `f₂`
(`-t < 0`) and `nsCombine f₁ f₂` (`-t * ε < 0`) for every `t > 0`. -/
theorem two_layer_non_gram_layerwise_jacobian_witness :
    let d : ℕ → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 2 | _ => 1
    let s₁ : Matrix (Fin 2) (Fin 2) ℝ := ![ ![1, 0], ![1, 1] ]
    let s₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
    let W : ∀ ℓ : Fin 2, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      Fin.cases s₁ (Fin.cases s₂ fun r ↦ r.elim0)
    let ρ : ∀ ℓ : Fin 2, (Fin (d ℓ.1) → ℝ) → Fin (d ℓ.1) → ℝ := fun _ ↦ id
    let x : Fin 1 → ℝ := ![1]
    let θ_heads : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let L_loss : Fin 2 → ℝ → ℝ := ![fun u ↦ u ^ 2, fun u ↦ u]
    let D : ∀ r : Fin 2, Matrix (Fin (d r.1)) (Fin (d r.1)) ℝ :=
      fun r ↦ Matrix.diagonal (fun _ ↦ (1 : ℝ))
    let G_y : Fin 2 → ∀ ℓ : Fin 2, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun j ℓ ↦ Matrix.vecMulVec (D ℓ *ᵥ deepBackpropVec (L := 2) (d := d) W D (θ_heads j) ℓ)
        (deepLayerInput (L := 2) (d := d) W ρ x ℓ)
    let G_f : Fin 2 → ∀ ℓ : Fin 2, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun j ℓ ↦ (![(0 : ℝ), 1] j) • G_y j ℓ
    let J : ∀ ℓ : Fin 2, Matrix (Fin 1) (Fin (d ℓ.1 * d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ Matrix.of fun j : Fin 1 ↦ flattenMatrix (G_y ⟨j.1, by omega⟩ ℓ)
    let δ_jac : ∀ ℓ : Fin 2, Matrix (Fin (d ℓ.1)) (Fin (d (ℓ.1 + 1))) ℝ :=
      fun ℓ ↦ unflattenMatrix ((J ℓ).kernelProj *ᵥ flattenMatrix (G_f 1 ℓ))
    let f₀ := fun W' ↦ deepObjective (L := 2) (d := d) (L_loss 0) (θ_heads 0) W' ρ x
    let f₁ := fun W' ↦ deepObjective (L := 2) (d := d) (L_loss 1) (θ_heads 1) W' ρ x
    (¬ ∃ C : Matrix (Fin 1) (Fin 1) ℝ,
      rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ_heads 0) * (s₁ * s₁ᵀ) =
        C * rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ_heads 0)) ∧
      δ_jac 0 = 0 ∧
      δ_jac 1 = Matrix.of ![ ![0], ![1] ] ∧
      (∀ t : ℝ, 0 < t →
        f₀ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) = f₀ W ∧
          f₁ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) = -t ∧
          f₁ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) < f₁ W ∧
          nsCombine f₀ f₁ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) < nsCombine f₀ f₁ W) := by
  intro d s₁ s₂ W ρ x θ_heads L_loss D G_y G_f J δ_jac f₀ f₁
  have hnot_gram : ¬ ∃ C : Matrix (Fin 1) (Fin 1) ℝ,
      rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ_heads 0) * (s₁ * s₁ᵀ) =
        C * rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ_heads 0) := by
    rintro ⟨C, hC⟩
    have hs1 : (s₁ * s₁ᵀ) 0 1 = 1 := by
      rw [Matrix.mul_apply]
      dsimp [s₁, Matrix.transpose]
      norm_num [Fin.sum_univ_two]
    have h01 := congrFun (congrFun hC 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01
    simp [Fin.sum_univ_two, rowProjMatrix_apply, θ_heads, hs1] at h01
  have hδ0 : δ_jac 0 = 0 := by
    have hin0 : deepLayerInput (L := 2) (d := d) W ρ x 0 = 0 := by
      change (id : (Fin 2 → ℝ) → Fin 2 → ℝ) (s₂ *ᵥ x) = 0
      simp [s₂]
    have hGf0 : G_f 1 0 = 0 := by simp [G_f, G_y, hin0]
    have hflat0 : flattenMatrix (0 : Matrix (Fin (d 0)) (Fin (d 1)) ℝ) = 0 := rfl
    ext r c
    simp only [δ_jac, hGf0, hflat0, Matrix.mulVec_zero, unflattenMatrix, Matrix.of_apply,
      Pi.zero_apply, Matrix.zero_apply]
  have hin1 : deepLayerInput (L := 2) (d := d) W ρ x 1 = x := rfl
  have hbp01 : D 1 *ᵥ deepBackpropVec (L := 2) (d := d) W D (θ_heads 0) 1 = ![1, 0] := by
    change Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *ᵥ
      (s₁ᵀ *ᵥ (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *ᵥ ![1, 0])) = ![1, 0]
    ext r; fin_cases r <;>
      (dsimp [s₁, Matrix.transpose, Matrix.mulVec, dotProduct, Matrix.diagonal]
       norm_num [Fin.sum_univ_two])
  have hbp11 : D 1 *ᵥ deepBackpropVec (L := 2) (d := d) W D (θ_heads 1) 1 = ![1, 1] := by
    change Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *ᵥ
      (s₁ᵀ *ᵥ (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *ᵥ ![0, 1])) = ![1, 1]
    ext r; fin_cases r <;>
      (dsimp [s₁, Matrix.transpose, Matrix.mulVec, dotProduct, Matrix.diagonal]
       norm_num [Fin.sum_univ_two])
  have hGy01 : flattenMatrix (G_y 0 1) = ![1, 0] := by
    have hGy_mat : G_y 0 1 = Matrix.vecMulVec ![1, 0] x := by
      dsimp only [G_y]; rw [hin1, hbp01]
    rw [hGy_mat]
    change flattenMatrix (m := 2) (k := 1) (Matrix.vecMulVec ![1, 0] x) = ![1, 0]
    ext idx; fin_cases idx <;> (simp [flattenMatrix, x]; rfl)
  have hGf11 : flattenMatrix (G_f 1 1) = ![1, 1] := by
    have hGf_mat : G_f 1 1 = Matrix.vecMulVec ![1, 1] x := by
      dsimp only [G_f, G_y]; rw [hin1, hbp11]; exact one_smul ℝ _
    rw [hGf_mat]
    change flattenMatrix (m := 2) (k := 1) (Matrix.vecMulVec ![1, 1] x) = ![1, 1]
    ext idx; fin_cases idx <;> (simp [flattenMatrix, x]; rfl)
  have hJ1 : J 1 = rowProjMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] := by
    ext r c; fin_cases r; fin_cases c <;>
      simp [J, hGy01, rowProjMatrix_apply]
  let M₁₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![ ![0], ![1] ]
  have hδ1 : δ_jac 1 = M₁₀ := by
    have hv_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] ≠ 0 := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hvv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) = 1 := by
      norm_num [dotProduct, Fin.sum_univ_two]
    have hproj : (J 1).kernelProj = 1 - Matrix.vecMulVec ![1, 0] ![1, 0] := by
      rw [hJ1, rowProjMatrix_def, Matrix.kernelProj_rowVec_eq_one_sub hv_ne, hvv]; simp
    have hmul : (J 1).kernelProj *ᵥ flattenMatrix (G_f 1 1) = ![0, 1] := by
      rw [hproj, hGf11]
      ext k; fin_cases k <;>
        (change (∑ i : Fin 2,
          ((1 - Matrix.vecMulVec ![1, 0] ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) _ i) *
            (![(1 : ℝ), 1] i)) = _
         simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
         norm_num)
    ext r c; fin_cases c; fin_cases r
    · change ((J 1).kernelProj *ᵥ flattenMatrix (G_f 1 1)) 0 = 0; rw [hmul]; rfl
    · change ((J 1).kernelProj *ᵥ flattenMatrix (G_f 1 1)) 1 = 1; rw [hmul]; rfl
  refine ⟨hnot_gram, hδ0, hδ1, fun t ht ↦ ?_⟩
  have hW_eq : W = Fin.cases s₁ (Fin.cases s₂ fun r ↦ r.elim0) := rfl
  have hρ_eq : ρ = Fin.cases (id : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (Fin.cases (id : (Fin 2 → ℝ) → Fin 2 → ℝ) fun r ↦ r.elim0) := by
    funext ℓ; fin_cases ℓ <;> rfl
  let s₂_t : Matrix (Fin 2) (Fin 1) ℝ := -t • M₁₀
  have hWt_eq : (fun ℓ ↦ W ℓ - t • δ_jac ℓ) =
      Fin.cases s₁ (Fin.cases s₂_t fun r ↦ r.elim0) := by
    funext ℓ; fin_cases ℓ
    · change s₁ - t • δ_jac 0 = s₁; simp [hδ0]
    · change (0 : Matrix (Fin 2) (Fin 1) ℝ) - t • δ_jac 1 = s₂_t
      rw [zero_sub, hδ1, ← neg_smul]
  have hz1_t : s₂_t *ᵥ x = ![0, -t] := by
    ext r; fin_cases r <;>
      simp [s₂_t, M₁₀, x, Matrix.mulVec, dotProduct]
  have hf0_W : f₀ W = 0 := by
    change deepObjective (L := 2) (d := d) (L_loss 0) (θ_heads 0) W ρ x = 0
    rw [hW_eq, hρ_eq, deepObjective_two_eq_twoLayerObjective]
    simp [twoLayerObjective_apply, s₂, L_loss]
  have hf0_t : f₀ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) = 0 := by
    change deepObjective (L := 2) (d := d) (L_loss 0) (θ_heads 0)
      (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x = 0
    rw [hWt_eq, hρ_eq, deepObjective_two_eq_twoLayerObjective, twoLayerObjective_apply, hz1_t]
    simp only [id_eq, θ_heads, L_loss, s₁, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hf1_W : f₁ W = 0 := by
    change deepObjective (L := 2) (d := d) (L_loss 1) (θ_heads 1) W ρ x = 0
    rw [hW_eq, hρ_eq, deepObjective_two_eq_twoLayerObjective]
    simp [twoLayerObjective_apply, s₂, L_loss]
  have hf1_t : f₁ (fun ℓ ↦ W ℓ - t • δ_jac ℓ) = -t := by
    change deepObjective (L := 2) (d := d) (L_loss 1) (θ_heads 1)
      (fun ℓ ↦ W ℓ - t • δ_jac ℓ) ρ x = -t
    rw [hWt_eq, hρ_eq, deepObjective_two_eq_twoLayerObjective, twoLayerObjective_apply, hz1_t]
    simp only [id_eq, θ_heads, L_loss, s₁, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨by rw [hf0_t, hf0_W], hf1_t, by linarith, ?_⟩
  rw [nsCombine_apply, nsCombine_apply, hf0_t, hf0_W, hf1_t, hf1_W]
  simp only [Hyperreal.coe_zero, zero_add, mul_zero]
  have hneg : ((-t : ℝ) : ℝ*) < 0 := by exact_mod_cast (neg_lt_zero.mpr ht)
  exact mul_neg_of_pos_of_neg Hyperreal.epsilon_pos hneg

end DeepProjectedGradient

end Papers.arxiv_2409_16956
