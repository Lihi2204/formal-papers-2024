module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Guo, Xiushan Jiang, Weihai Zhang,
   "Model-free stochastic linear quadratic design by semidefinite programming",
   arXiv:2412.17230, https://arxiv.org/abs/2412.17230. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17230.DualSDP
public import Papers.arxiv_2412_17230.StochasticSystem

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.PosDef

/-!
# Data-Driven Model-Free SDP Formulation for Discounted SLQ Control

Data-driven model-free SDP theory for discrete-time discounted SLQ control on canonical real
`Matrix` carriers, under standard Lean axioms:

1. **Trajectory data matrices**: `dataStateInputMat`, `dataNextStateMat`, `dataNoiseMat`, and
   `dataNextStateMat_eq_fromCols_mul_add`.
2. **Stochastic expectation identities**: full $N \times N$ entrywise decomposition
   `expected_dataNextState_quad_apply_eq`, independence vanishing
   `expected_data_noise_cross_eq_zero_of_indep`, and diagonal identity
   `expected_dataNextState_quad_diag_eq`.
3. **Stacked block-diagonal matrices & Problem 5**: `stackedDataY`, `stackedBlockDiag`,
   `stackedIdentity`, `dataOffsetMat`, `problem5Constraint1`, `problem5SchurSum`,
   `Problem5Feasible`, `Problem5StrictFeasible`, `problem5Constraint1_posSemidef_iff`, and
   `expected_problem5SchurSum_diag_eq`.
4. **Full row rank, Theorem 3, and Algorithm 2**: `HasFullRowRank`, congruence equivalence,
   `Problem5TrajectoryFeasible`, forward soundness, single- and multi-trajectory equivalences,
   and optimal gain recovery (`theorem3_algorithm2_recovery`, `theorem3_trajectory_recovery`).
5. **Non-vacuity and discrepancy witnesses**: `witness_theorem3_recovery_fin_two`,
   `witness_offDiag_crossTerm_ne_zero`, and `witness_problem5_multi_traj_gap`.

## Source correspondence

Formalizes Section 4 of Guo–Jiang–Zhang (`arXiv:2412.17230v1`): trajectory data matrices,
stochastic quadratic expectations, stacked LMI, Schur-eliminated average, Problem 5, Theorem 3,
and Algorithm 2.

## Formalization notes

1. **Off-diagonal stochastic expectation identity**: `arXiv:2412.17230v1` (Section 4) writes
   `E[Yᵀ S Y] = E[Zᵀ [A B]ᵀ S [A B] Z] + E[Wᵀ S W]` entrywise; under adaptedness, this holds on
   the diagonal (`expected_dataNextState_quad_diag_eq`) while off-diagonal cross-terms need not
   vanish (`witness_offDiag_crossTerm_ne_zero`).
2. **Summed vs per-trajectory congruence for $l \ge 2$ and $F_{22} \succ 0$**: Theorem 3's
   equivalences hold for $l = 1$ (`problem5StrictFeasible_iff_problem3Feasible_of_one`) and for
   per-trajectory `Problem5TrajectoryFeasible` (`problem5TrajectoryFeasible_iff_problem3Feasible`),
   but fail for summed `Problem5StrictFeasible` at $l = 2$ (`witness_problem5_multi_traj_gap`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2412_17230

/-! ### Private matrix, block-diagonal, and integration helpers -/

section PrivateHelpers

private lemma posSemidef_iff_neg_le_zero {ι : Type*} (Z : Matrix ι ι ℝ) :
    Z.PosSemidef ↔ -Z ≤ 0 := by rw [Matrix.le_iff, zero_sub, neg_neg]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma transpose_mul_mul_apply {α β γ : Type*} [Fintype α] [Fintype β]
    (M₁ : Matrix α γ ℝ) (S : Matrix α β ℝ) (M₂ : Matrix β γ ℝ) (k j : γ) :
    (M₁ᵀ * S * M₂) k j = ∑ a : α, ∑ b : β, S a b * (M₁ a k * M₂ b j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma integrable_transpose_mul_mul_apply {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} {M₁ : Ω → Matrix α γ ℝ} (S : Matrix α β ℝ)
    {M₂ : Ω → Matrix β γ ℝ} (k j : γ)
    (h₁ : ∀ a, MemLp (fun ω ↦ M₁ ω a k) 2 P) (h₂ : ∀ b, MemLp (fun ω ↦ M₂ ω b j) 2 P) :
    Integrable (fun ω ↦ ((M₁ ω)ᵀ * S * M₂ ω) k j) P := by
  simp_rw [transpose_mul_mul_apply]
  exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    ((h₁ a).integrable_mul (h₂ b)).const_mul (S a b)

private lemma integral_mul_eq_zero_of_indepFun {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hXY : IndepFun X Y P) (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hmeanY : vecMean P Y = 0) (i : ι) (j : κ) :
    ∫ ω, X ω i * Y ω j ∂P = 0 := by
  have hunc := hXY.isVecUncorrelated hX hY i j; rw [covariance_eq_sub (hX i) (hY j)] at hunc
  have hmy : ∫ ω, Y ω j ∂P = 0 := by simpa [vecMean_apply] using congrFun hmeanY j
  simpa [Pi.mul_apply, hmy] using hunc

private lemma integral_transpose_mul_mul_zero_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ : Ω → Matrix α γ ℝ} (S : Matrix α β ℝ) {M₂ : Ω → Matrix β γ ℝ} (k j : γ)
    {X : Ω → α → ℝ} {Y : Ω → β → ℝ} (h1 : ∀ ω a, M₁ ω a k = X ω a)
    (h2 : ∀ ω b, M₂ ω b j = Y ω b) (hXY : IndepFun X Y P)
    (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P) (hY : ∀ b, MemLp (fun ω ↦ Y ω b) 2 P)
    (hmeanY : vecMean P Y = 0) : ∫ ω, ((M₁ ω)ᵀ * S * M₂ ω) k j ∂P = 0 := by
  have heq : (fun ω ↦ ((M₁ ω)ᵀ * S * M₂ ω) k j) =
      fun ω ↦ ∑ a : α, ∑ b : β, S a b * (X ω a * Y ω b) := by
    ext ω; rw [transpose_mul_mul_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [h1 ω a, h2 ω b]
  have hint : ∀ a b, Integrable (fun ω ↦ S a b * (X ω a * Y ω b)) P := fun a b ↦
    ((hX a).integrable_mul (hY b)).const_mul (S a b)
  rw [heq, integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
    hint a b]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
  exact Finset.sum_eq_zero fun b _ ↦ by
    rw [integral_const_mul, integral_mul_eq_zero_of_indepFun hXY hX hY hmeanY a b, mul_zero]

private lemma continuous_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ A *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma fromBlocks_posSemidef_iff_of_posDef₂₂ {α β : Type*} [Finite α] [Fintype β]
    [DecidableEq β] {X : Matrix α α ℝ} {V : Matrix α β ℝ} {C : Matrix β β ℝ} (hC : C.PosDef) :
    (Matrix.fromBlocks X V Vᵀ C).PosSemidef ↔ (X - V * C⁻¹ * Vᵀ).PosSemidef := by
  rw [posSemidef_iff_neg_le_zero, Matrix.fromBlocks_neg, ← Matrix.transpose_neg,
    Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-X) (-V) hC]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [show -X + V * C⁻¹ * Vᵀ = -(X - V * C⁻¹ * Vᵀ) from by abel, ← posSemidef_iff_neg_le_zero]

private lemma problem4Constraint2_posSemidef_iff {n m : Type*} [Finite n] [Fintype m]
    [DecidableEq m] {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (problem4Constraint2 F M).PosSemidef ↔ (schurElim F - M).PosSemidef := by
  rw [problem4Constraint2_def, fromBlocks_posSemidef_iff_of_posDef₂₂ hF22, schurElim_def]
  rw [show F.toBlocks₁₁ - M - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ =
    F.toBlocks₁₁ - F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ - M from by abel]

private def blockDiagFam {l : ℕ} {α β : Type*} (M : Fin l → Matrix α β ℝ) :
    Matrix (Fin l × α) (Fin l × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

private lemma blockDiagFam_transpose {l : ℕ} {α β : Type*} (M : Fin l → Matrix α β ℝ) :
    (blockDiagFam M)ᵀ = blockDiagFam (fun i ↦ (M i)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.transpose_apply, blockDiagFam, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma blockDiagFam_mul {l : ℕ} {α β γ : Type*} [Fintype β]
    (M : Fin l → Matrix α β ℝ) (N : Fin l → Matrix β γ ℝ) :
    blockDiagFam M * blockDiagFam N = blockDiagFam (fun i ↦ M i * N i) := by
  ext ⟨i, a⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, blockDiagFam, Matrix.of_apply, Fintype.sum_prod_type]
  split_ifs with hij
  · subst hij; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro k _ hk; simp [hk, Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

private lemma blockDiagFam_sub {l : ℕ} {α β : Type*} (M N : Fin l → Matrix α β ℝ) :
    blockDiagFam M - blockDiagFam N = blockDiagFam (fun i ↦ M i - N i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.sub_apply, blockDiagFam, Matrix.of_apply]; split_ifs <;> simp

end PrivateHelpers

/-! ### 1. Trajectory Data Matrices -/

section TrajectoryDataMatrices

variable {n m : Type*}

/-- State-input data matrix $Z \in \mathbb{R}^{(n+m) \times N}$ with column $k$ equal to
$\mathrm{col}(x_k, u_k)$. -/
@[expose] def dataStateInputMat (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (N : ℕ) :
    Matrix (n ⊕ m) (Fin N) ℝ :=
  Matrix.of fun s k ↦ Sum.elim (x (k : ℕ)) (u (k : ℕ)) s

/-- Definitional formula for `dataStateInputMat`. -/
theorem dataStateInputMat_def (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (N : ℕ) :
    dataStateInputMat x u N =
      Matrix.of fun s (k : Fin N) ↦ Sum.elim (x (k : ℕ)) (u (k : ℕ)) s := rfl

/-- Entrywise evaluation of `dataStateInputMat`. -/
@[simp, grind =] lemma dataStateInputMat_apply (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (N : ℕ)
    (s : n ⊕ m) (k : Fin N) :
    dataStateInputMat x u N s k = Sum.elim (x (k : ℕ)) (u (k : ℕ)) s := rfl

/-- Next-state matrix $Y \in \mathbb{R}^{n \times N}$ with column $k$ equal to $x_{k+1}$. -/
@[expose] def dataNextStateMat (x : ℕ → n → ℝ) (N : ℕ) : Matrix n (Fin N) ℝ :=
  Matrix.of fun r k ↦ x ((k : ℕ) + 1) r

/-- Definitional formula for `dataNextStateMat`. -/
theorem dataNextStateMat_def (x : ℕ → n → ℝ) (N : ℕ) :
    dataNextStateMat x N = Matrix.of fun r (k : Fin N) ↦ x ((k : ℕ) + 1) r := rfl

/-- Entrywise evaluation of `dataNextStateMat`. -/
@[simp, grind =] lemma dataNextStateMat_apply (x : ℕ → n → ℝ) (N : ℕ) (r : n) (k : Fin N) :
    dataNextStateMat x N r k = x ((k : ℕ) + 1) r := rfl

/-- Process-noise matrix $\mathcal{W} \in \mathbb{R}^{n \times N}$ with column $k$ equal to $w_k$.
-/
@[expose] def dataNoiseMat (w : ℕ → n → ℝ) (N : ℕ) : Matrix n (Fin N) ℝ :=
  Matrix.of fun r k ↦ w (k : ℕ) r

/-- Definitional formula for `dataNoiseMat`. -/
theorem dataNoiseMat_def (w : ℕ → n → ℝ) (N : ℕ) :
    dataNoiseMat w N = Matrix.of fun r (k : Fin N) ↦ w (k : ℕ) r := rfl

/-- Entrywise evaluation of `dataNoiseMat`. -/
@[simp, grind =] lemma dataNoiseMat_apply (w : ℕ → n → ℝ) (N : ℕ) (r : n) (k : Fin N) :
    dataNoiseMat w N r k = w (k : ℕ) r := rfl

/-- Zero noise sequence yields zero `dataNoiseMat`. -/
@[simp] lemma dataNoiseMat_zero (N : ℕ) : dataNoiseMat (0 : ℕ → n → ℝ) N = 0 := rfl

/-- Equivalence characterizing vanishing of `dataNoiseMat w N`. -/
theorem dataNoiseMat_eq_zero_iff (w : ℕ → n → ℝ) (N : ℕ) :
    dataNoiseMat w N = 0 ↔ ∀ k < N, w k = 0 := by
  refine ⟨fun h k hk ↦ funext fun r ↦ ?_, fun h ↦ ?_⟩
  · simpa [dataNoiseMat_apply] using congrArg (fun M : Matrix n (Fin N) ℝ ↦ M r ⟨k, hk⟩) h
  · ext r k; simp [dataNoiseMat_apply, h (k : ℕ) k.isLt]

/-- Along any trajectory obeying $x_{k+1} = A x_k + B u_k + w_k$ for $k < N$, the next-state
matrix decomposes as $Y = [A \ B] Z + \mathcal{W}$. -/
theorem dataNextStateMat_eq_fromCols_mul_add [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {w : ℕ → n → ℝ}
    {N : ℕ} (hdyn : ∀ k < N, x (k + 1) = A *ᵥ x k + B *ᵥ u k + w k) :
    dataNextStateMat x N = Matrix.fromCols A B * dataStateInputMat x u N + dataNoiseMat w N := by
  ext r k
  have hcol : (Matrix.fromCols A B * dataStateInputMat x u N) r k =
      (Matrix.fromCols A B *ᵥ Sum.elim (x (k : ℕ)) (u (k : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, dataStateInputMat_apply]
  rw [Matrix.add_apply, hcol, Matrix.fromCols_mulVec_sumElim, dataNextStateMat_apply,
    dataNoiseMat_apply, hdyn (k : ℕ) k.isLt]; rfl

end TrajectoryDataMatrices

/-! ### 2. Stochastic Expectation Identities -/

section StochasticExpectationIdentities

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]

private lemma expected_dataNextState_quad_apply_expand_at {P : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → m → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ} {k j : Fin N}
    (hdyn_k : ∀ ω, x ((k : ℕ) + 1) ω = A *ᵥ x (k : ℕ) ω + B *ᵥ u (k : ℕ) ω + w (k : ℕ) ω)
    (hdyn_j : ∀ ω, x ((j : ℕ) + 1) ω = A *ᵥ x (j : ℕ) ω + B *ᵥ u (j : ℕ) ω + w (j : ℕ) ω)
    (hxk : ∀ i, MemLp (fun ω ↦ x (k : ℕ) ω i) 2 P)
    (hxj : ∀ i, MemLp (fun ω ↦ x (j : ℕ) ω i) 2 P)
    (huk : ∀ a, MemLp (fun ω ↦ u (k : ℕ) ω a) 2 P)
    (huj : ∀ a, MemLp (fun ω ↦ u (j : ℕ) ω a) 2 P)
    (hwk : ∀ i, MemLp (fun ω ↦ w (k : ℕ) ω i) 2 P)
    (hwj : ∀ i, MemLp (fun ω ↦ w (j : ℕ) ω i) 2 P) :
    let Y : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNextStateMat (fun t ↦ x t ω) N
    let Z : Ω → Matrix (n ⊕ m) (Fin N) ℝ :=
      fun ω ↦ dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) N
    let W : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) N
    let AB := Matrix.fromCols A B
    ∫ ω, ((Y ω)ᵀ * S * Y ω) k j ∂P = ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j ∂P +
      ∫ ω, ((Z ω)ᵀ * ABᵀ * S * W ω) k j ∂P + ∫ ω, ((W ω)ᵀ * S * AB * Z ω) k j ∂P +
      ∫ ω, ((W ω)ᵀ * S * W ω) k j ∂P := by
  intro Y Z W AB
  have mk_mem : ∀ (t : Fin N), (∀ i, MemLp (fun ω ↦ x (t : ℕ) ω i) 2 P) →
      (∀ a, MemLp (fun ω ↦ u (t : ℕ) ω a) 2 P) →
      ∀ a : n, MemLp (fun ω ↦ (AB * Z ω) a t) 2 P := fun t hxt hut a ↦ by
    rw [show (fun ω ↦ (AB * Z ω) a t) = fun ω ↦ (A *ᵥ x (t : ℕ) ω + B *ᵥ u (t : ℕ) ω) a from
      funext fun ω ↦ by
        simp only [Matrix.mul_apply, Z, dataStateInputMat_apply, AB,
          ← Matrix.fromCols_mulVec_sumElim A B (x (t : ℕ) ω) (u (t : ℕ) ω),
          Matrix.mulVec, dotProduct]]
    exact (memLp_mulVec A hxt a).add (memLp_mulVec B hut a)
  have hABZ_k := mk_mem k hxk huk; have hABZ_j := mk_mem j hxj huj
  have h1 : Integrable (fun ω ↦ ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j) P := by
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      integrable_transpose_mul_mul_apply S k j hABZ_k hABZ_j
  have h2 : Integrable (fun ω ↦ ((Z ω)ᵀ * ABᵀ * S * W ω) k j) P := by
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      integrable_transpose_mul_mul_apply S k j hABZ_k hwj
  have h3 : Integrable (fun ω ↦ ((W ω)ᵀ * S * AB * Z ω) k j) P := by
    simpa only [Matrix.mul_assoc] using integrable_transpose_mul_mul_apply S k j hwk hABZ_j
  have h4 : Integrable (fun ω ↦ ((W ω)ᵀ * S * W ω) k j) P :=
    integrable_transpose_mul_mul_apply S k j hwk hwj
  have h12 : Integrable (fun ω ↦ ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j +
      ((Z ω)ᵀ * ABᵀ * S * W ω) k j) P := h1.add h2
  have h123 : Integrable (fun ω ↦ ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j +
      ((Z ω)ᵀ * ABᵀ * S * W ω) k j + ((W ω)ᵀ * S * AB * Z ω) k j) P := h12.add h3
  have mk_Y : ∀ (t : Fin N), (∀ ω, x ((t : ℕ) + 1) ω = A *ᵥ x (t : ℕ) ω + B *ᵥ u (t : ℕ) ω +
      w (t : ℕ) ω) → ∀ ω (r : n), Y ω r t = (AB * Z ω) r t + W ω r t := fun t ht ω r ↦ by
    simp only [Y, dataNextStateMat_apply, Matrix.mul_apply, Z, dataStateInputMat_apply, AB,
      ← Matrix.fromCols_mulVec_sumElim A B (x (t : ℕ) ω) (u (t : ℕ) ω), W, dataNoiseMat_apply,
      ht ω]; rfl
  have hexpand : ∀ ω, ((Y ω)ᵀ * S * Y ω) k j = (((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j +
      ((Z ω)ᵀ * ABᵀ * S * W ω) k j + ((W ω)ᵀ * S * AB * Z ω) k j) + ((W ω)ᵀ * S * W ω) k j :=
    fun ω ↦ by
      rw [show (Z ω)ᵀ * ABᵀ * S * AB * Z ω = (AB * Z ω)ᵀ * S * (AB * Z ω) by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc],
          show (Z ω)ᵀ * ABᵀ * S * W ω = (AB * Z ω)ᵀ * S * W ω by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc],
          show (W ω)ᵀ * S * AB * Z ω = (W ω)ᵀ * S * (AB * Z ω) by simp only [Matrix.mul_assoc],
          transpose_mul_mul_apply, transpose_mul_mul_apply, transpose_mul_mul_apply,
          transpose_mul_mul_apply, transpose_mul_mul_apply]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [mk_Y k hdyn_k ω a, mk_Y j hdyn_j ω b]; ring
  rw [integral_congr_ae (ae_of_all _ hexpand), integral_add h123 h4, integral_add h12 h3,
    integral_add h1 h2]

/-- Entrywise expansion of the expectation $\mathbb{E}[(Y^\top S Y)_{k,j}]$ into the deterministic
propagation term, the two state-noise cross-terms, and the noise term. -/
theorem expected_dataNextState_quad_apply_expand {P : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → m → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ}
    (hdyn : ∀ ω, ∀ t < N, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω + w t ω)
    (hx : ∀ t < N, ∀ i, MemLp (fun ω ↦ x t ω i) 2 P)
    (hu : ∀ t < N, ∀ a, MemLp (fun ω ↦ u t ω a) 2 P)
    (hw : ∀ t < N, ∀ i, MemLp (fun ω ↦ w t ω i) 2 P) (k j : Fin N) :
    let Y : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNextStateMat (fun t ↦ x t ω) N
    let Z : Ω → Matrix (n ⊕ m) (Fin N) ℝ := fun ω ↦
      dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) N
    let W : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) N
    let AB := Matrix.fromCols A B
    ∫ ω, ((Y ω)ᵀ * S * Y ω) k j ∂P = ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j ∂P +
      ∫ ω, ((Z ω)ᵀ * ABᵀ * S * W ω) k j ∂P + ∫ ω, ((W ω)ᵀ * S * AB * Z ω) k j ∂P +
      ∫ ω, ((W ω)ᵀ * S * W ω) k j ∂P :=
  expected_dataNextState_quad_apply_expand_at A B S (fun ω ↦ hdyn ω k k.isLt)
    (fun ω ↦ hdyn ω j j.isLt) (hx k k.isLt) (hx j j.isLt) (hu k k.isLt) (hu j j.isLt)
    (hw k k.isLt) (hw j j.isLt)

/-- **Full $N \times N$ entrywise expectation identity**: for zero-mean, uncorrelated-in-time
$L^2(P)$ process noise with common second moment `Sw`, `∫ ω, (Yᵀ S Y) k j ∂P` equals
`∫ ω, (Zᵀ [A B]ᵀ S [A B] Z) k j ∂P`, plus the two cross-terms, plus `(S * Sw).trace` on `k = j`.
-/
theorem expected_dataNextState_quad_apply_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S Sw : Matrix n n ℝ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → m → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ}
    (hdyn : ∀ ω, ∀ t < N, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω + w t ω)
    (hx : ∀ t < N, ∀ i, MemLp (fun ω ↦ x t ω i) 2 P)
    (hu : ∀ t < N, ∀ a, MemLp (fun ω ↦ u t ω a) 2 P)
    (hw : ∀ t < N, ∀ i, MemLp (fun ω ↦ w t ω i) 2 P)
    (hw_mean : ∀ t < N, vecMean P (w t) = 0) (hw_sec : ∀ t < N, vecSecondMoment P (w t) = Sw)
    (hw_indep : ∀ t₁ < N, ∀ t₂ < N, t₁ ≠ t₂ → IndepFun (w t₁) (w t₂) P) (k j : Fin N) :
    let Y : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNextStateMat (fun t ↦ x t ω) N
    let Z : Ω → Matrix (n ⊕ m) (Fin N) ℝ := fun ω ↦
      dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) N
    let W : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) N
    let AB := Matrix.fromCols A B
    ∫ ω, ((Y ω)ᵀ * S * Y ω) k j ∂P = ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k j ∂P +
      ∫ ω, ((Z ω)ᵀ * ABᵀ * S * W ω) k j ∂P + ∫ ω, ((W ω)ᵀ * S * AB * Z ω) k j ∂P +
      (if k = j then (S * Sw).trace else 0) := by
  intro Y Z W AB
  rw [expected_dataNextState_quad_apply_expand A B S hdyn hx hu hw k j]; congr 1
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]
    have hpt : (fun ω ↦ ((W ω)ᵀ * S * W ω) k k) =
        fun ω ↦ w (k : ℕ) ω ⬝ᵥ (S *ᵥ w (k : ℕ) ω) := by
      ext ω; simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, W,
        dataNoiseMat_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpt, integral_dotProduct_mulVec_eq_trace_vecSecondMoment S (hw (k : ℕ) k.isLt),
      hw_sec (k : ℕ) k.isLt]
  · simp only [hkj, ↓reduceIte]
    exact integral_transpose_mul_mul_zero_of_indepFun S k j (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (hw_indep (k : ℕ) k.isLt (j : ℕ) j.isLt fun h ↦ hkj (Fin.ext h))
      (hw (k : ℕ) k.isLt) (hw (j : ℕ) j.isLt) (hw_mean (j : ℕ) j.isLt)

/-- Vanishing of the state-noise cross-terms whenever `(x k, u k)` is independent of `w j`
and `w j` has zero mean. -/
theorem expected_data_noise_cross_eq_zero_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → m → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ} {k j : Fin N}
    (hxk : ∀ i, MemLp (fun ω ↦ x (k : ℕ) ω i) 2 P)
    (huk : ∀ a, MemLp (fun ω ↦ u (k : ℕ) ω a) 2 P)
    (hwj : ∀ i, MemLp (fun ω ↦ w (j : ℕ) ω i) 2 P)
    (hwj_mean : vecMean P (w (j : ℕ)) = 0)
    (hind : IndepFun (fun ω ↦ (x (k : ℕ) ω, u (k : ℕ) ω)) (w (j : ℕ)) P) :
    let Z : Ω → Matrix (n ⊕ m) (Fin N) ℝ := fun ω ↦
      dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) N
    let W : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) N
    let AB := Matrix.fromCols A B
    ∫ ω, ((Z ω)ᵀ * ABᵀ * S * W ω) k j ∂P = 0 ∧
      ∫ ω, ((W ω)ᵀ * S * AB * Z ω) j k ∂P = 0 := by
  intro Z W AB; let xz : Ω → n → ℝ := fun ω ↦ A *ᵥ x (k : ℕ) ω + B *ᵥ u (k : ℕ) ω
  have hxz_mem : ∀ a, MemLp (fun ω ↦ xz ω a) 2 P := fun a ↦
    (memLp_mulVec A hxk a).add (memLp_mulVec B huk a)
  have hxz_ind : IndepFun xz (w (j : ℕ)) P := hind.comp (((continuous_mulVec A).comp
    continuous_fst).add ((continuous_mulVec B).comp continuous_snd)).measurable measurable_id
  have hZ_col : ∀ ω (a : n), (AB * Z ω) a k = xz ω a := fun ω a ↦ by
    simp only [Matrix.mul_apply, Z, dataStateInputMat_apply, AB,
      ← Matrix.fromCols_mulVec_sumElim A B (x (k : ℕ) ω) (u (k : ℕ) ω), Matrix.mulVec, dotProduct,
      xz]
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ ((Z ω)ᵀ * ABᵀ * S * W ω) k j) = fun ω ↦ ((AB * Z ω)ᵀ * S * W ω) k j by
      ext ω; simp only [Matrix.transpose_mul, Matrix.mul_assoc]]
    exact integral_transpose_mul_mul_zero_of_indepFun S k j hZ_col (fun _ _ ↦ rfl)
      hxz_ind hxz_mem hwj hwj_mean
  · have hpt : (fun ω ↦ ((W ω)ᵀ * S * AB * Z ω) j k) =
        fun ω ↦ ((AB * Z ω)ᵀ * Sᵀ * W ω) k j := by
      ext ω; calc ((W ω)ᵀ * S * AB * Z ω) j k = (((W ω)ᵀ * S * AB * Z ω)ᵀ) k j := rfl
        _ = ((AB * Z ω)ᵀ * Sᵀ * W ω) k j := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hpt]
    exact integral_transpose_mul_mul_zero_of_indepFun Sᵀ k j hZ_col (fun _ _ ↦ rfl)
      hxz_ind hxz_mem hwj hwj_mean

/-- **Exact diagonal stochastic expectation identity**: at any step $k < N$ where `(x k, u k)` is
independent of `w k` and `w k` has mean `0` and second moment `Sw`,
`∫ ω, (Yᵀ S Y) k k ∂P = ∫ ω, (Zᵀ [A B]ᵀ S [A B] Z) k k ∂P + (S * Sw).trace`. -/
theorem expected_dataNextState_quad_diag_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S Sw : Matrix n n ℝ)
    {x : ℕ → Ω → n → ℝ} {u : ℕ → Ω → m → ℝ} {w : ℕ → Ω → n → ℝ} {N : ℕ} (k : Fin N)
    (hdyn : ∀ ω, x ((k : ℕ) + 1) ω = A *ᵥ x (k : ℕ) ω + B *ᵥ u (k : ℕ) ω + w (k : ℕ) ω)
    (hxk : ∀ i, MemLp (fun ω ↦ x (k : ℕ) ω i) 2 P)
    (huk : ∀ a, MemLp (fun ω ↦ u (k : ℕ) ω a) 2 P)
    (hwk : ∀ i, MemLp (fun ω ↦ w (k : ℕ) ω i) 2 P)
    (hwk_mean : vecMean P (w (k : ℕ)) = 0) (hwk_sec : vecSecondMoment P (w (k : ℕ)) = Sw)
    (hind : IndepFun (fun ω ↦ (x (k : ℕ) ω, u (k : ℕ) ω)) (w (k : ℕ)) P) :
    let Y : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNextStateMat (fun t ↦ x t ω) N
    let Z : Ω → Matrix (n ⊕ m) (Fin N) ℝ := fun ω ↦
      dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) N
    let AB := Matrix.fromCols A B
    ∫ ω, ((Y ω)ᵀ * S * Y ω) k k ∂P =
      ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) k k ∂P + (S * Sw).trace := by
  intro Y Z AB; let W : Ω → Matrix n (Fin N) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) N
  obtain ⟨hc1, hc2⟩ := expected_data_noise_cross_eq_zero_of_indep A B S hxk huk hwk hwk_mean hind
  have hexp := expected_dataNextState_quad_apply_expand_at A B S hdyn hdyn hxk hxk huk huk hwk hwk
  have hw_diag : (fun ω ↦ ((W ω)ᵀ * S * W ω) k k) =
      fun ω ↦ w (k : ℕ) ω ⬝ᵥ (S *ᵥ w (k : ℕ) ω) := by
    ext ω; simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, W,
      dataNoiseMat_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  dsimp only at hexp; rw [hexp, hc1, hc2, add_zero, add_zero, hw_diag,
    integral_dotProduct_mulVec_eq_trace_vecSecondMoment S hwk, hwk_sec]

end StochasticExpectationIdentities

/-! ### 3. Stacked Block-Diagonal Data Matrices, Problem 5, and Schur Complement -/

section Problem5AndSchur

variable {n m : Type*}

/-- Block-diagonal stacked next-state data matrix $\tilde{D} = Y^{(0)} \oplus \cdots \oplus
Y^{(l-1)}$. -/
@[expose] def stackedDataY {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) :
    Matrix (Fin l × n) (Fin l × Fin N) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Y p.1 p.2 q.2 else 0

/-- Definitional formula for `stackedDataY`. -/
theorem stackedDataY_def {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) :
    stackedDataY Y = Matrix.of fun p q ↦ if p.1 = q.1 then Y p.1 p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `stackedDataY`. -/
@[simp, grind =] lemma stackedDataY_apply {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ)
    (p : Fin l × n) (q : Fin l × Fin N) :
    stackedDataY Y p q = if p.1 = q.1 then Y p.1 p.2 q.2 else 0 := rfl

/-- Block-diagonal $l$-fold replication $\tilde{M} = M \oplus \cdots \oplus M$. -/
@[expose] def stackedBlockDiag {α β : Type*} (l : ℕ) (M : Matrix α β ℝ) :
    Matrix (Fin l × α) (Fin l × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0

/-- Definitional formula for `stackedBlockDiag`. -/
theorem stackedBlockDiag_def {α β : Type*} (l : ℕ) (M : Matrix α β ℝ) :
    stackedBlockDiag l M = Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `stackedBlockDiag`. -/
@[simp, grind =] lemma stackedBlockDiag_apply {α β : Type*} (l : ℕ) (M : Matrix α β ℝ)
    (p : Fin l × α) (q : Fin l × β) :
    stackedBlockDiag l M p q = if p.1 = q.1 then M p.2 q.2 else 0 := rfl

/-- Horizontally concatenated $l$-fold identity $\tilde{I} = [I_N\ \cdots\ I_N]$. -/
@[expose] def stackedIdentity (l N : ℕ) : Matrix (Fin N) (Fin l × Fin N) ℝ :=
  Matrix.of fun k q ↦ if k = q.2 then 1 else 0

/-- Definitional formula for `stackedIdentity`. -/
theorem stackedIdentity_def (l N : ℕ) :
    stackedIdentity l N = Matrix.of fun k q ↦ if k = q.2 then 1 else 0 := rfl

/-- Entrywise evaluation of `stackedIdentity`. -/
@[simp, grind =] lemma stackedIdentity_apply (l N : ℕ) (k : Fin N) (q : Fin l × Fin N) :
    stackedIdentity l N k q = if k = q.2 then 1 else 0 := rfl

/-- Transposition commutes with `stackedBlockDiag`. -/
theorem stackedBlockDiag_transpose {α β : Type*} (l : ℕ) (M : Matrix α β ℝ) :
    (stackedBlockDiag l M)ᵀ = stackedBlockDiag l Mᵀ := blockDiagFam_transpose (fun _ ↦ M)

/-- Matrix multiplication commutes with `stackedBlockDiag`. -/
theorem stackedBlockDiag_mul {α β γ : Type*} [Fintype β] (l : ℕ)
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    stackedBlockDiag l M * stackedBlockDiag l N = stackedBlockDiag l (M * N) :=
  blockDiagFam_mul (fun _ ↦ M) (fun _ ↦ N)

/-- Subtraction commutes with `stackedBlockDiag`. -/
theorem stackedBlockDiag_sub {α β : Type*} (l : ℕ) (M N : Matrix α β ℝ) :
    stackedBlockDiag l M - stackedBlockDiag l N = stackedBlockDiag l (M - N) :=
  blockDiagFam_sub (fun _ ↦ M) (fun _ ↦ N)

/-- `stackedBlockDiag l 1 = 1`. -/
@[simp] theorem stackedBlockDiag_one {α : Type*} [DecidableEq α] (l : ℕ) :
    stackedBlockDiag l (1 : Matrix α α ℝ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [stackedBlockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

/-- Block-diagonal positive definiteness: if `C` is positive definite, then so is
`stackedBlockDiag l C`. -/
theorem stackedBlockDiag_posDef {α : Type*} [Finite α] (l : ℕ) {C : Matrix α α ℝ}
    (hC : C.PosDef) : (stackedBlockDiag l C).PosDef := by
  cases nonempty_fintype α
  have hsymm : (stackedBlockDiag l C).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, stackedBlockDiag_transpose,
      hC.isHermitian.isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (stackedBlockDiag l C *ᵥ x) =
      ∑ i : Fin l, (fun a ↦ x (i, a)) ⬝ᵥ (C *ᵥ fun a ↦ x (i, a)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, stackedBlockDiag_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, Finset.mul_sum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin l, (fun a ↦ x (i, a)) ≠ 0 := by
    by_contra! hall; exact hx (funext fun ⟨i, a⟩ ↦ congrFun (hall i) a)
  rw [hquad]
  exact Finset.sum_pos' (fun i _ ↦ by simpa only [star_trivial] using
      hC.posSemidef.dotProduct_mulVec_nonneg (fun a ↦ x (i, a)))
    ⟨i₀, Finset.mem_univ i₀, by simpa only [star_trivial] using hC.dotProduct_mulVec_pos hi₀⟩

/-- Inverse of `stackedBlockDiag l C` when `C` is positive definite:
`(stackedBlockDiag l C)⁻¹ = stackedBlockDiag l C⁻¹`. -/
theorem stackedBlockDiag_inv_of_posDef {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    {C : Matrix α α ℝ} (hC : C.PosDef) : (stackedBlockDiag l C)⁻¹ = stackedBlockDiag l C⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [stackedBlockDiag_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), stackedBlockDiag_one]

private lemma stackedDataY_transpose_mul_stackedBlockDiag_mul [Fintype n] {l N : ℕ}
    (Y : Fin l → Matrix n (Fin N) ℝ) (S : Matrix n n ℝ) :
    (stackedDataY Y)ᵀ * stackedBlockDiag l S * stackedDataY Y =
      blockDiagFam (fun i ↦ (Y i)ᵀ * S * Y i) := by
  change (blockDiagFam Y)ᵀ * blockDiagFam (fun _ ↦ S) * blockDiagFam Y = _
  rw [blockDiagFam_transpose, blockDiagFam_mul, blockDiagFam_mul]

private lemma stackedIdentity_mul_blockDiagFam_mul_transpose {l N : ℕ}
    (B : Fin l → Matrix (Fin N) (Fin N) ℝ) :
    stackedIdentity l N * blockDiagFam B * (stackedIdentity l N)ᵀ = ∑ i : Fin l, B i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stackedIdentity_apply, blockDiagFam,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single a (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

/-- Offset matrix $-r l \mathrm{tr}(\mathrm{schurElim}(F) \Sigma) I_N - \sum_{i=1}^l
(Z^{(i)})^\top (F - W) Z^{(i)}$ in the top-left block of the data-driven LMI constraint. -/
@[expose] noncomputable def dataOffsetMat [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  -(r * (l : ℝ) * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
    ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i

/-- Definitional formula for `dataOffsetMat`. -/
theorem dataOffsetMat_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    dataOffsetMat Q R r Sigma Z F =
      -(r * (l : ℝ) * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i := rfl

/-- Stacked data-driven LMI block matrix constraint. -/
@[expose] noncomputable def problem5Constraint1 [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix (Fin N ⊕ (Fin l × m)) (Fin N ⊕ (Fin l × m)) ℝ :=
  let Dtilde := stackedDataY Y; let Itilde := stackedIdentity l N
  Matrix.fromBlocks
    (r • (Itilde * Dtildeᵀ * stackedBlockDiag l F.toBlocks₁₁ * Dtilde * Itildeᵀ) +
      dataOffsetMat Q R r Sigma Z F)
    (√r • (Itilde * Dtildeᵀ * stackedBlockDiag l F.toBlocks₁₂))
    (√r • ((stackedBlockDiag l F.toBlocks₁₂)ᵀ * Dtilde * Itildeᵀ))
    (stackedBlockDiag l F.toBlocks₂₂)

/-- Definitional formula for `problem5Constraint1`. -/
theorem problem5Constraint1_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    problem5Constraint1 Q R r Sigma Y Z F = Matrix.fromBlocks
      (r • (stackedIdentity l N * (stackedDataY Y)ᵀ * stackedBlockDiag l F.toBlocks₁₁ *
        stackedDataY Y * (stackedIdentity l N)ᵀ) + dataOffsetMat Q R r Sigma Z F)
      (√r • (stackedIdentity l N * (stackedDataY Y)ᵀ * stackedBlockDiag l F.toBlocks₁₂))
      (√r • ((stackedBlockDiag l F.toBlocks₁₂)ᵀ * stackedDataY Y * (stackedIdentity l N)ᵀ))
      (stackedBlockDiag l F.toBlocks₂₂) := rfl

/-- Schur-eliminated empirical average matrix constraint of the data-driven SDP. -/
@[expose] noncomputable def problem5SchurSum [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((l : ℝ)⁻¹ • ∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i)) -
    (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
    ((l : ℝ)⁻¹ • ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i)

/-- Definitional formula for `problem5SchurSum`. -/
theorem problem5SchurSum_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    problem5SchurSum Q R r Sigma Y Z F =
      ((l : ℝ)⁻¹ • ∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i)) -
        (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ((l : ℝ)⁻¹ • ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i) := rfl

/-- Literal feasibility predicate for the stacked data-driven LMI SDP (without
`F.toBlocks₂₂.PosDef`). -/
@[expose] def Problem5Feasible [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  F.IsSymm ∧ M.IsSymm ∧ (problem5Constraint1 Q R r Sigma Y Z F).PosSemidef ∧
    (problem4Constraint2 F M).PosSemidef

/-- Definitional unfolding of `Problem5Feasible`. -/
theorem problem5Feasible_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem5Feasible Q R r Sigma Y Z F M = (F.IsSymm ∧ M.IsSymm ∧
      (problem5Constraint1 Q R r Sigma Y Z F).PosSemidef ∧
      (problem4Constraint2 F M).PosSemidef) := rfl

/-- Characterization of `Problem5Feasible`. -/
@[simp, grind =] lemma problem5Feasible_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {Sigma : Matrix n n ℝ}
    {l N : ℕ} {Y : Fin l → Matrix n (Fin N) ℝ} {Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem5Feasible Q R r Sigma Y Z F M ↔ F.IsSymm ∧ M.IsSymm ∧
      (problem5Constraint1 Q R r Sigma Y Z F).PosSemidef ∧
      (problem4Constraint2 F M).PosSemidef := Iff.rfl

/-- Strict feasibility predicate for the stacked data-driven LMI SDP (`F.toBlocks₂₂.PosDef`). -/
@[expose] def Problem5StrictFeasible [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  Problem5Feasible Q R r Sigma Y Z F M ∧ F.toBlocks₂₂.PosDef

/-- Definitional unfolding of `Problem5StrictFeasible`. -/
theorem problem5StrictFeasible_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem5StrictFeasible Q R r Sigma Y Z F M =
      (Problem5Feasible Q R r Sigma Y Z F M ∧ F.toBlocks₂₂.PosDef) := rfl

/-- Characterization of `Problem5StrictFeasible`. -/
@[simp, grind =] lemma problem5StrictFeasible_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {Sigma : Matrix n n ℝ}
    {l N : ℕ} {Y : Fin l → Matrix n (Fin N) ℝ} {Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem5StrictFeasible Q R r Sigma Y Z F M ↔
      Problem5Feasible Q R r Sigma Y Z F M ∧ F.toBlocks₂₂.PosDef := Iff.rfl

/-- Every strictly feasible data-driven LMI point is feasible in the literal LMI formulation. -/
theorem Problem5StrictFeasible.problem5Feasible [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {Sigma : Matrix n n ℝ}
    {l N : ℕ} {Y : Fin l → Matrix n (Fin N) ℝ} {Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (h : Problem5StrictFeasible Q R r Sigma Y Z F M) :
    Problem5Feasible Q R r Sigma Y Z F M := h.1

private lemma problem5Constraint1_schur_posSemidef_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (problem5Constraint1 Q R r Sigma Y Z F).PosSemidef ↔
      ((∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i)) - (r * (l : ℝ) *
        (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i).PosSemidef := by
  let Dtilde := stackedDataY Y; let Itilde := stackedIdentity l N
  let F12tilde := stackedBlockDiag l F.toBlocks₁₂; let F22tilde := stackedBlockDiag l F.toBlocks₂₂
  let X := r • (Itilde * Dtildeᵀ * stackedBlockDiag l F.toBlocks₁₁ * Dtilde * Itildeᵀ) +
    dataOffsetMat Q R r Sigma Z F
  let V := √r • (Itilde * Dtildeᵀ * F12tilde)
  have hVt : Vᵀ = √r • (F12tildeᵀ * Dtilde * Itildeᵀ) := by
    dsimp only [V]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [show problem5Constraint1 Q R r Sigma Y Z F = Matrix.fromBlocks X V Vᵀ F22tilde from by
      rw [problem5Constraint1_def, hVt],
    fromBlocks_posSemidef_iff_of_posDef₂₂ (stackedBlockDiag_posDef l hF22)]
  have hVprod : V * F22tilde⁻¹ * Vᵀ = r • (Itilde * Dtildeᵀ *
      stackedBlockDiag l (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) * Dtilde * Itildeᵀ) := by
    dsimp only [V, F12tilde, F22tilde]
    rw [hVt, stackedBlockDiag_inv_of_posDef l hF22, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hr]
    congr 1; calc Itilde * Dtildeᵀ * F12tilde * stackedBlockDiag l F.toBlocks₂₂⁻¹ *
        (F12tildeᵀ * Dtilde * Itildeᵀ)
      _ = Itilde * Dtildeᵀ * (F12tilde * stackedBlockDiag l F.toBlocks₂₂⁻¹ * F12tildeᵀ) *
            Dtilde * Itildeᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          dsimp only [F12tilde]
          rw [stackedBlockDiag_transpose, stackedBlockDiag_mul, stackedBlockDiag_mul]
  have hcomb : r • (Itilde * Dtildeᵀ * stackedBlockDiag l F.toBlocks₁₁ * Dtilde * Itildeᵀ) -
      V * F22tilde⁻¹ * Vᵀ = ∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i) := by
    rw [hVprod, ← smul_sub]
    have hsub : Itilde * Dtildeᵀ * stackedBlockDiag l F.toBlocks₁₁ * Dtilde * Itildeᵀ -
        Itilde * Dtildeᵀ * stackedBlockDiag l (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) *
          Dtilde * Itildeᵀ = Itilde * Dtildeᵀ * stackedBlockDiag l (schurElim F) * Dtilde *
        Itildeᵀ := by
      simp only [← Matrix.sub_mul, ← Matrix.mul_sub, stackedBlockDiag_sub, ← schurElim_def]
    rw [hsub]
    calc r • (Itilde * Dtildeᵀ * stackedBlockDiag l (schurElim F) * Dtilde * Itildeᵀ)
      _ = r • (Itilde * (Dtildeᵀ * stackedBlockDiag l (schurElim F) * Dtilde) * Itildeᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i) := by
            rw [stackedDataY_transpose_mul_stackedBlockDiag_mul,
              stackedIdentity_mul_blockDiagFam_mul_transpose, Finset.smul_sum]
  have heq : X - V * F22tilde⁻¹ * Vᵀ = (∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i)) -
      (r * (l : ℝ) * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
      ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i := by
    dsimp only [X]; rw [add_sub_right_comm, hcomb, dataOffsetMat_def]; ext a b; simp; ring
  rw [heq]

/-- **Exact Schur-complement equivalence** between the stacked data-driven LMI and its
Schur-eliminated empirical sum whenever `0 ≤ r`, `0 < l`, and `F.toBlocks₂₂.PosDef`. -/
theorem problem5Constraint1_posSemidef_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (hl : 0 < l) (Y : Fin l → Matrix n (Fin N) ℝ)
    (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ) {F : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hF22 : F.toBlocks₂₂.PosDef) :
    (problem5Constraint1 Q R r Sigma Y Z F).PosSemidef ↔
      (problem5SchurSum Q R r Sigma Y Z F).PosSemidef := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hscale : (∑ i : Fin l, r • ((Y i)ᵀ * schurElim F * Y i)) -
      (r * (l : ℝ) * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
      ∑ i : Fin l, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i =
      (l : ℝ) • problem5SchurSum Q R r Sigma Y Z F := by
    ext a b; simp [problem5SchurSum_def]; field_simp
  rw [problem5Constraint1_schur_posSemidef_iff hr Sigma Y Z hF22, hscale]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hl_pos.le⟩
  have hinv := h.smul (inv_nonneg.mpr hl_pos.le)
  rwa [smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul] at hinv

/-- **Exact diagonal expectation identity for `problem5SchurSum`**: for any noise covariance
`Sigma`, `l ≥ 1`, and step `k : Fin N`, the expected diagonal entry of `problem5SchurSum` equals
the expected diagonal entry of the Problem 3 congruence. -/
theorem expected_problem5SchurSum_diag_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (Sigma : Matrix n n ℝ) {l N : ℕ} (hl : 0 < l)
    {x : Fin l → ℕ → Ω → n → ℝ} {u : Fin l → ℕ → Ω → m → ℝ} {w : Fin l → ℕ → Ω → n → ℝ}
    (k : Fin N) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (hdyn : ∀ i ω, x i ((k : ℕ) + 1) ω = A *ᵥ x i (k : ℕ) ω + B *ᵥ u i (k : ℕ) ω + w i (k : ℕ) ω)
    (hxk : ∀ i j, MemLp (fun ω ↦ x i (k : ℕ) ω j) 2 P)
    (huk : ∀ i a, MemLp (fun ω ↦ u i (k : ℕ) ω a) 2 P)
    (hwk : ∀ i j, MemLp (fun ω ↦ w i (k : ℕ) ω j) 2 P)
    (hwk_mean : ∀ i, vecMean P (w i (k : ℕ)) = 0)
    (hwk_sec : ∀ i, vecSecondMoment P (w i (k : ℕ)) = Sigma)
    (hind : ∀ i, IndepFun (fun ω ↦ (x i (k : ℕ) ω, u i (k : ℕ) ω)) (w i (k : ℕ)) P) :
    let Y : Ω → Fin l → Matrix n (Fin N) ℝ := fun ω i ↦ dataNextStateMat (fun t ↦ x i t ω) N
    let Z : Ω → Fin l → Matrix (n ⊕ m) (Fin N) ℝ :=
      fun ω i ↦ dataStateInputMat (fun t ↦ x i t ω) (fun t ↦ u i t ω) N
    ∫ ω, problem5SchurSum Q R r Sigma (Y ω) (Z ω) F k k ∂P =
      ∫ ω, ((l : ℝ)⁻¹ • ∑ i : Fin l, (Z ω i)ᵀ *
        (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R) * Z ω i) k k ∂P := by
  intro Y Z; let S := schurElim F; let AB := Matrix.fromCols A B
  let M : Matrix (n ⊕ m) (n ⊕ m) ℝ := r • (ABᵀ * S * AB) - F + augmentedWeightMatrix Q R
  have hZm : ∀ i s, MemLp (fun ω ↦ Z ω i s k) 2 P := fun i s ↦ Sum.casesOn s (hxk i) (huk i)
  have hYm : ∀ i j, MemLp (fun ω ↦ Y ω i j k) 2 P := fun i j ↦ by
    rw [show (fun ω ↦ Y ω i j k) = fun ω ↦ (A *ᵥ x i k ω + B *ᵥ u i k ω + w i k ω) j from
      funext fun ω ↦ congrFun (hdyn i ω) j]
    exact ((memLp_mulVec A (hxk i) j).add (memLp_mulVec B (huk i) j)).add (hwk i j)
  have hYi : ∀ i, Integrable (fun ω ↦ ((Y ω i)ᵀ * S * Y ω i) k k) P :=
    fun i ↦ integrable_transpose_mul_mul_apply S k k (hYm i) (hYm i)
  have hZi : ∀ i, Integrable (fun ω ↦ ((Z ω i)ᵀ * (F - augmentedWeightMatrix Q R) * Z ω i) k k) P :=
    fun i ↦ integrable_transpose_mul_mul_apply (F - augmentedWeightMatrix Q R) k k (hZm i) (hZm i)
  have hABi : ∀ i, Integrable (fun ω ↦ ((Z ω i)ᵀ * ABᵀ * S * AB * Z ω i) k k) P := fun i ↦ by
    simpa only [Matrix.mul_assoc] using
      integrable_transpose_mul_mul_apply (ABᵀ * S * AB) k k (hZm i) (hZm i)
  have hdiag : ∀ i, ∫ ω, ((Y ω i)ᵀ * S * Y ω i) k k ∂P =
      ∫ ω, ((Z ω i)ᵀ * ABᵀ * S * AB * Z ω i) k k ∂P + (S * Sigma).trace := fun i ↦
    expected_dataNextState_quad_diag_eq A B S Sigma k (hdyn i) (hxk i) (huk i) (hwk i)
      (hwk_mean i) (hwk_sec i) (hind i)
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [show (fun ω ↦ problem5SchurSum Q R r Sigma (Y ω) (Z ω) F k k) = fun ω ↦
      (l : ℝ)⁻¹ * (∑ i : Fin l, r * ((Y ω i)ᵀ * S * Y ω i) k k) - r * (S * Sigma).trace -
        (l : ℝ)⁻¹ * (∑ i : Fin l, ((Z ω i)ᵀ * (F - augmentedWeightMatrix Q R) * Z ω i) k k) by
      ext ω; simp [problem5SchurSum_def, S, smul_eq_mul],
    show (fun ω ↦ ((l : ℝ)⁻¹ • ∑ i : Fin l, (Z ω i)ᵀ * M * Z ω i) k k) = fun ω ↦
      (l : ℝ)⁻¹ * (∑ i : Fin l, (r * ((Z ω i)ᵀ * ABᵀ * S * AB * Z ω i) k k -
        ((Z ω i)ᵀ * (F - augmentedWeightMatrix Q R) * Z ω i) k k)) by
      ext ω; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, smul_eq_mul]; ring]
  have hsumY : Integrable (fun ω ↦ (l : ℝ)⁻¹ * ∑ i : Fin l, r * ((Y ω i)ᵀ * S * Y ω i) k k) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hYi i).const_mul r).const_mul _
  have hsumZ : Integrable (fun ω ↦ (l : ℝ)⁻¹ *
      ∑ i : Fin l, ((Z ω i)ᵀ * (F - augmentedWeightMatrix Q R) * Z ω i) k k) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hZi i).const_mul _
  have hYc : Integrable (fun ω ↦ (l : ℝ)⁻¹ * ∑ i : Fin l, r * ((Y ω i)ᵀ * S * Y ω i) k k -
      r * (S * Sigma).trace) P := hsumY.sub (integrable_const _)
  have hABsub : ∀ i, Integrable (fun ω ↦ r * ((Z ω i)ᵀ * ABᵀ * S * AB * Z ω i) k k -
      ((Z ω i)ᵀ * (F - augmentedWeightMatrix Q R) * Z ω i) k k) P := fun i ↦
    ((hABi i).const_mul r).sub (hZi i)
  rw [integral_sub hYc hsumZ, integral_sub hsumY (integrable_const _), integral_const]
  simp_rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hYi i).const_mul r,
    integral_finsetSum Finset.univ fun i _ ↦ hZi i,
    integral_finsetSum Finset.univ fun i _ ↦ hABsub i]
  simp only [MeasureTheory.integral_const_mul, smul_eq_mul, MeasureTheory.Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_mul]
  simp_rw [fun i ↦ integral_sub ((hABi i).const_mul r) (hZi i), integral_const_mul, hdiag]
  simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

end Problem5AndSchur

/-! ### 4. Full Row Rank and Model-Free Optimal Gain Recovery -/

section FullRowRankAndTheorem3

variable {n m : Type*}

/-- A matrix `Z : Matrix α β ℝ` has **full row rank** if `Zᵀ.mulVec` is injective (equivalently,
its rows are linearly independent or `Z * Zᵀ` is positive definite). -/
@[expose] def HasFullRowRank {α β : Type*} [Fintype α] (Z : Matrix α β ℝ) : Prop :=
  Function.Injective Zᵀ.mulVec

/-- Definitional unfolding of `HasFullRowRank`. -/
theorem hasFullRowRank_def {α β : Type*} [Fintype α] (Z : Matrix α β ℝ) :
    HasFullRowRank Z = Function.Injective Zᵀ.mulVec := rfl

/-- Characterization of `HasFullRowRank`. -/
@[simp, grind =] lemma hasFullRowRank_iff {α β : Type*} [Fintype α]
    {Z : Matrix α β ℝ} : HasFullRowRank Z ↔ Function.Injective Zᵀ.mulVec := Iff.rfl

/-- `Z` has full row rank if and only if its Gram matrix `Z * Zᵀ` is positive definite. -/
theorem hasFullRowRank_iff_posDef_mul_transpose {α β : Type*} [Fintype α] [Fintype β]
    {Z : Matrix α β ℝ} : HasFullRowRank Z ↔ (Z * Zᵀ).PosDef := by
  refine ⟨fun h ↦ ?_, fun h v₁ v₂ hv ↦ ?_⟩
  · have hvec : Function.Injective Z.vecMul := fun v₁ v₂ hv ↦ by
      apply h; change v₁ ᵥ* Z = v₂ ᵥ* Z at hv
      rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.mul_conjTranspose_self Z hvec
  · apply h.mulVec_injective; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]

/-- `Z` has full row rank if and only if `Z.mulVec` is surjective. -/
theorem hasFullRowRank_iff_surjective_mulVec {α β : Type*} [Fintype α] [Fintype β]
    {Z : Matrix α β ℝ} : HasFullRowRank Z ↔ Function.Surjective Z.mulVec := by
  classical
  refine ⟨fun h y ↦ ?_, fun h v₁ v₂ hv ↦ ?_⟩
  · have hP : (Z * Zᵀ).PosDef := hasFullRowRank_iff_posDef_mul_transpose.mp h
    refine ⟨Zᵀ *ᵥ ((Z * Zᵀ)⁻¹ *ᵥ y), ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit), Matrix.one_mulVec]
  · have hzero : Zᵀ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    obtain ⟨w, hw⟩ := h (v₁ - v₂)
    have hdot : (v₁ - v₂) ⬝ᵥ (v₁ - v₂) = 0 := calc (v₁ - v₂) ⬝ᵥ (v₁ - v₂)
      _ = (v₁ - v₂) ⬝ᵥ (Z *ᵥ w) := by rw [hw]
      _ = ((v₁ - v₂) ᵥ* Z) ⬝ᵥ w := Matrix.dotProduct_mulVec (v₁ - v₂) Z w
      _ = (Zᵀ *ᵥ (v₁ - v₂)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = 0 := by rw [hzero, zero_dotProduct]
    have hcomp : ∀ i ∈ (Finset.univ : Finset α), (v₁ i - v₂ i) * (v₁ i - v₂ i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)).mp hdot
    exact sub_eq_zero.mp (funext fun i ↦ mul_self_eq_zero.mp (hcomp i (Finset.mem_univ i)))

/-- **Full-row-rank congruence equivalence**: if `HasFullRowRank Z`, then
`(Zᵀ * M * Z).PosSemidef ↔ M.PosSemidef`. -/
theorem posSemidef_transpose_mul_mul_iff_of_hasFullRowRank {α β : Type*}
    [Fintype α] [Finite β] {Z : Matrix α β ℝ} (hZ : HasFullRowRank Z) (M : Matrix α α ℝ) :
    (Zᵀ * M * Z).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun hZMZ ↦ ?_, fun hM ↦ posSemidef_transpose_mul_mul Z hM⟩
  classical
  have := Fintype.ofFinite β
  have hP : (Z * Zᵀ).PosDef := hasFullRowRank_iff_posDef_mul_transpose.mp hZ
  let K : Matrix β α ℝ := Zᵀ * (Z * Zᵀ)⁻¹
  have hZK : Z * K = 1 := by
    dsimp only [K]; rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
  have hKTZT : Kᵀ * Zᵀ = 1 := by rw [← Matrix.transpose_mul, hZK, Matrix.transpose_one]
  have hM_eq : M = Kᵀ * (Zᵀ * M * Z) * K := by
    calc M = (1 : Matrix α α ℝ) * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Kᵀ * Zᵀ) * M * (Z * K) := by rw [hKTZT, hZK]
      _ = Kᵀ * (Zᵀ * M * Z) * K := by simp only [Matrix.mul_assoc]
  rw [hM_eq]; exact posSemidef_transpose_mul_mul K hZMZ

/-- Per-trajectory data-driven LMI block matrix constraint for a single trajectory `(Yi, Zi)`. -/
@[expose] noncomputable def problem5TrajectoryConstraint1 [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {N : ℕ} (Yi : Matrix n (Fin N) ℝ) (Zi : Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Matrix (Fin N ⊕ m) (Fin N ⊕ m) ℝ :=
  Matrix.fromBlocks (r • (Yiᵀ * F.toBlocks₁₁ * Yi) -
      (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
      Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi)
    (√r • (Yiᵀ * F.toBlocks₁₂)) (√r • (F.toBlocks₁₂ᵀ * Yi)) F.toBlocks₂₂

/-- Definitional formula for `problem5TrajectoryConstraint1`. -/
theorem problem5TrajectoryConstraint1_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {N : ℕ} (Yi : Matrix n (Fin N) ℝ) (Zi : Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    problem5TrajectoryConstraint1 Q R r Sigma Yi Zi F = Matrix.fromBlocks
      (r • (Yiᵀ * F.toBlocks₁₁ * Yi) -
        (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi)
      (√r • (Yiᵀ * F.toBlocks₁₂)) (√r • (F.toBlocks₁₂ᵀ * Yi)) F.toBlocks₂₂ := rfl

/-- Per-trajectory Schur-complement equivalence: for `0 ≤ r` and `F.toBlocks₂₂.PosDef`,
`(problem5TrajectoryConstraint1 Q R r Sigma Yi Zi F).PosSemidef` iff the Schur-eliminated
per-trajectory quadratic matrix is positive semidefinite. -/
theorem problem5TrajectoryConstraint1_posSemidef_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r) (Sigma : Matrix n n ℝ)
    {N : ℕ} (Yi : Matrix n (Fin N) ℝ) (Zi : Matrix (n ⊕ m) (Fin N) ℝ)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hF22 : F.toBlocks₂₂.PosDef) :
    (problem5TrajectoryConstraint1 Q R r Sigma Yi Zi F).PosSemidef ↔
      (r • (Yiᵀ * schurElim F * Yi) -
        (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi).PosSemidef := by
  let X := r • (Yiᵀ * F.toBlocks₁₁ * Yi) - (r * (schurElim F * Sigma).trace) •
    (1 : Matrix (Fin N) (Fin N) ℝ) - Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi
  let V := √r • (Yiᵀ * F.toBlocks₁₂)
  have hVt : Vᵀ = √r • (F.toBlocks₁₂ᵀ * Yi) := by
    dsimp only [V]; rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [show problem5TrajectoryConstraint1 Q R r Sigma Yi Zi F =
      Matrix.fromBlocks X V Vᵀ F.toBlocks₂₂ from by rw [problem5TrajectoryConstraint1_def, hVt],
    fromBlocks_posSemidef_iff_of_posDef₂₂ hF22]
  have hVprod : V * F.toBlocks₂₂⁻¹ * Vᵀ =
      r • (Yiᵀ * (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) * Yi) := by
    dsimp only [V]; rw [hVt, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt hr]; simp only [Matrix.mul_assoc]
  have hdiff : r • (Yiᵀ * F.toBlocks₁₁ * Yi) -
      r • (Yiᵀ * (F.toBlocks₁₂ * F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ) * Yi) =
      r • (Yiᵀ * schurElim F * Yi) := by
    rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ← schurElim_def]
  rw [show X - V * F.toBlocks₂₂⁻¹ * Vᵀ = r • (Yiᵀ * schurElim F * Yi) -
      (r * (schurElim F * Sigma).trace) • (1 : Matrix (Fin N) (Fin N) ℝ) -
      Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi from by dsimp only [X]; rw [hVprod, ← hdiff]; abel]

/-- Per-trajectory strict feasibility predicate for the multi-trajectory data-driven SDP. -/
@[expose] def Problem5TrajectoryFeasible [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) : Prop :=
  F.IsSymm ∧ M.IsSymm ∧ F.toBlocks₂₂.PosDef ∧
    (∀ i : Fin l, (problem5TrajectoryConstraint1 Q R r Sigma (Y i) (Z i) F).PosSemidef) ∧
    (problem4Constraint2 F M).PosSemidef

/-- Definitional unfolding of `Problem5TrajectoryFeasible`. -/
theorem problem5TrajectoryFeasible_def [Fintype n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (Sigma : Matrix n n ℝ)
    {l N : ℕ} (Y : Fin l → Matrix n (Fin N) ℝ) (Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ)
    (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) (M : Matrix n n ℝ) :
    Problem5TrajectoryFeasible Q R r Sigma Y Z F M = (F.IsSymm ∧ M.IsSymm ∧
      F.toBlocks₂₂.PosDef ∧ (∀ i : Fin l, (problem5TrajectoryConstraint1 Q R r Sigma
        (Y i) (Z i) F).PosSemidef) ∧ (problem4Constraint2 F M).PosSemidef) := rfl

/-- Characterization of `Problem5TrajectoryFeasible`. -/
@[simp, grind =] lemma problem5TrajectoryFeasible_iff [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {Sigma : Matrix n n ℝ}
    {l N : ℕ} {Y : Fin l → Matrix n (Fin N) ℝ} {Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ}
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem5TrajectoryFeasible Q R r Sigma Y Z F M ↔ F.IsSymm ∧ M.IsSymm ∧
      F.toBlocks₂₂.PosDef ∧ (∀ i : Fin l, (problem5TrajectoryConstraint1 Q R r Sigma
        (Y i) (Z i) F).PosSemidef) ∧ (problem4Constraint2 F M).PosSemidef := Iff.rfl

/-- Every per-trajectory feasible point is strictly feasible in the stacked data-driven LMI
whenever `0 ≤ r` and `0 < l`. -/
theorem Problem5TrajectoryFeasible.problem5StrictFeasible [Fintype n] [Fintype m] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r) {Sigma : Matrix n n ℝ}
    {l N : ℕ} (hl : 0 < l) {Y : Fin l → Matrix n (Fin N) ℝ}
    {Z : Fin l → Matrix (n ⊕ m) (Fin N) ℝ} {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (h : Problem5TrajectoryFeasible Q R r Sigma Y Z F M) :
    Problem5StrictFeasible Q R r Sigma Y Z F M := by
  obtain ⟨hFs, hMs, hF22, htraj, hC2⟩ := problem5TrajectoryFeasible_iff.mp h
  refine problem5StrictFeasible_iff.mpr ⟨problem5Feasible_iff.mpr ⟨hFs, hMs, ?_, hC2⟩, hF22⟩
  rw [problem5Constraint1_posSemidef_iff hr Sigma hl Y Z hF22]
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hsum_eq : problem5SchurSum Q R r Sigma Y Z F = (l : ℝ)⁻¹ • ∑ i : Fin l,
      (r • ((Y i)ᵀ * schurElim F * Y i) - (r * (schurElim F * Sigma).trace) •
        (1 : Matrix (Fin N) (Fin N) ℝ) - (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i) := by
    rw [problem5SchurSum_def, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub,
      smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul]
  rw [hsum_eq]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (inv_nonneg.mpr hl_pos.le)
  exact (problem5TrajectoryConstraint1_posSemidef_iff hr Sigma (Y i) (Z i) hF22).mp (htraj i)

private lemma trajectory_quad_eq_congruence [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (r : ℝ) (F : Matrix (n ⊕ m) (n ⊕ m) ℝ) {N : ℕ}
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {w : ℕ → n → ℝ}
    (hdyn : ∀ k < N, x (k + 1) = A *ᵥ x k + B *ᵥ u k + w k) (hw : dataNoiseMat w N = 0) :
    let Yi := dataNextStateMat x N; let Zi := dataStateInputMat x u N
    let AB := Matrix.fromCols A B
    r • (Yiᵀ * schurElim F * Yi) - (r * (schurElim F * (0 : Matrix n n ℝ)).trace) •
        (1 : Matrix (Fin N) (Fin N) ℝ) - Ziᵀ * (F - augmentedWeightMatrix Q R) * Zi =
      Ziᵀ * (r • (ABᵀ * schurElim F * AB) - F + augmentedWeightMatrix Q R) * Zi := by
  intro Yi Zi AB; have hY : Yi = AB * Zi := by
    dsimp only [Yi, Zi, AB]; rw [dataNextStateMat_eq_fromCols_mul_add A B hdyn, hw, add_zero]
  rw [hY, Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_smul, sub_zero, Matrix.transpose_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]; abel

/-- **Forward soundness (per-trajectory)**: under exact noise-free dynamics ($\Sigma = 0$,
$\mathcal{W}^{(i)} = 0$) and `0 ≤ r`, every `Problem3Feasible A B Q R r F M` is
`Problem5TrajectoryFeasible`. -/
theorem problem3Feasible_implies_problem5TrajectoryFeasible [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {l N : ℕ}
    {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (hfeas : Problem3Feasible A B Q R r F M) : Problem5TrajectoryFeasible Q R r 0
      (fun i ↦ dataNextStateMat (x i) N) (fun i ↦ dataStateInputMat (x i) (u i) N) F M := by
  obtain ⟨hFs, hMs, hF22, h1, h2⟩ := problem3Feasible_iff.mp hfeas
  refine problem5TrajectoryFeasible_iff.mpr ⟨hFs, hMs, hF22, fun i ↦ ?_,
    (problem4Constraint2_posSemidef_iff hF22).mpr h2⟩
  rw [problem5TrajectoryConstraint1_posSemidef_iff hr 0 _ _ hF22,
    trajectory_quad_eq_congruence r F (hdyn i) (hw i)]
  exact posSemidef_transpose_mul_mul (dataStateInputMat (x i) (u i) N) h1

/-- **Forward soundness (stacked data-driven LMI)**: under exact noise-free dynamics ($\Sigma = 0$,
$\mathcal{W}^{(i)} = 0$) and `0 ≤ r`, every `Problem3Feasible A B Q R r F M` is
`Problem5StrictFeasible`. -/
theorem problem3Feasible_implies_problem5StrictFeasible [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {l N : ℕ}
    {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0)
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ}
    (hfeas : Problem3Feasible A B Q R r F M) : Problem5StrictFeasible Q R r 0
      (fun i ↦ dataNextStateMat (x i) N) (fun i ↦ dataStateInputMat (x i) (u i) N) F M := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨hFs, hMs, hF22, _, h2⟩ := problem3Feasible_iff.mp hfeas
    refine problem5StrictFeasible_iff.mpr ⟨problem5Feasible_iff.mpr ⟨hFs, hMs, ?_,
      (problem4Constraint2_posSemidef_iff hF22).mpr h2⟩, hF22⟩
    rw [problem5Constraint1_schur_posSemidef_iff hr 0 _ _ hF22]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.trace_zero, mul_zero, zero_smul,
      sub_self, Matrix.PosSemidef.zero]
  · exact (problem3Feasible_implies_problem5TrajectoryFeasible
      hr hdyn hw hfeas).problem5StrictFeasible hr hl

/-- `(discountedHStar A B Q R r, discountedPStar A B Q R r)` is `Problem5StrictFeasible` under
exact noise-free dynamics and `r ∈ (0, 1]`. -/
theorem problem5StrictFeasible_discountedHStar_discountedPStar [DecidableEq n] [Fintype n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {l N : ℕ} {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0) :
    Problem5StrictFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) N)
      (fun i ↦ dataStateInputMat (x i) (u i) N)
      (discountedHStar A B Q R r) (discountedPStar A B Q R r) :=
  problem3Feasible_implies_problem5StrictFeasible hr.1.le hdyn hw
    (problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet)

/-- `(discountedHStar A B Q R r, discountedPStar A B Q R r)` is `Problem5TrajectoryFeasible` under
exact noise-free dynamics and `r ∈ (0, 1]`. -/
theorem problem5TrajectoryFeasible_discountedHStar_discountedPStar [DecidableEq n] [Fintype n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {l N : ℕ} {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0) :
    Problem5TrajectoryFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) N)
      (fun i ↦ dataStateInputMat (x i) (u i) N)
      (discountedHStar A B Q R r) (discountedPStar A B Q R r) :=
  problem3Feasible_implies_problem5TrajectoryFeasible hr.1.le hdyn hw
    (problem3Feasible_discountedHStar_discountedPStar hr hQ hR hstab hdet)

/-- **Single-trajectory equivalence ($l = 1$)**: under exact noise-free dynamics ($\Sigma = 0$,
$\mathcal{W}^{(0)} = 0$), `0 ≤ r`, and `HasFullRowRank (Z 0)`, `Problem5StrictFeasible` is
equivalent to `Problem3Feasible`. -/
theorem problem5StrictFeasible_iff_problem3Feasible_of_one [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {N : ℕ}
    {x : Fin 1 → ℕ → n → ℝ} {u : Fin 1 → ℕ → m → ℝ} {w : Fin 1 → ℕ → n → ℝ}
    (hdyn : ∀ k < N, x 0 (k + 1) = A *ᵥ x 0 k + B *ᵥ u 0 k + w 0 k)
    (hw : dataNoiseMat (w 0) N = 0)
    (hrank : HasFullRowRank (dataStateInputMat (x 0) (u 0) N))
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem5StrictFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) N)
      (fun i ↦ dataStateInputMat (x i) (u i) N) F M ↔ Problem3Feasible A B Q R r F M := by
  have hdyn_all : ∀ i : Fin 1, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k :=
    fun i ↦ by fin_cases i; exact hdyn
  have hw_all : ∀ i : Fin 1, dataNoiseMat (w i) N = 0 := fun i ↦ by fin_cases i; exact hw
  refine ⟨fun h5 ↦ ?_,
    fun h3 ↦ problem3Feasible_implies_problem5StrictFeasible hr hdyn_all hw_all h3⟩
  obtain ⟨h5p, hF22⟩ := problem5StrictFeasible_iff.mp h5
  obtain ⟨hFs, hMs, hC1, hC2⟩ := problem5Feasible_iff.mp h5p
  rw [problem5Constraint1_posSemidef_iff hr 0 Nat.one_pos _ _ hF22] at hC1
  have hschur_eq : problem5SchurSum Q R r 0 (fun i ↦ dataNextStateMat (x i) N)
      (fun i ↦ dataStateInputMat (x i) (u i) N) F = (dataStateInputMat (x 0) (u 0) N)ᵀ *
        (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
          augmentedWeightMatrix Q R) * dataStateInputMat (x 0) (u 0) N := by
    rw [problem5SchurSum_def]; simp only [Nat.cast_one, inv_one, one_smul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; exact trajectory_quad_eq_congruence r F hdyn hw
  rw [hschur_eq, posSemidef_transpose_mul_mul_iff_of_hasFullRowRank hrank] at hC1
  exact problem3Feasible_iff.mpr
    ⟨hFs, hMs, hF22, hC1, (problem4Constraint2_posSemidef_iff hF22).mp hC2⟩

/-- **Multi-trajectory per-trajectory equivalence**: under exact noise-free dynamics ($\Sigma = 0$,
$\mathcal{W}^{(i)} = 0$), `0 ≤ r`, and at least one trajectory `Z i` having full row rank,
`Problem5TrajectoryFeasible` is equivalent to `Problem3Feasible`. -/
theorem problem5TrajectoryFeasible_iff_problem3Feasible [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {r : ℝ} (hr : 0 ≤ r) {l N : ℕ}
    {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0)
    (hrank : ∃ i : Fin l, HasFullRowRank (dataStateInputMat (x i) (u i) N))
    {F : Matrix (n ⊕ m) (n ⊕ m) ℝ} {M : Matrix n n ℝ} :
    Problem5TrajectoryFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) N)
      (fun i ↦ dataStateInputMat (x i) (u i) N) F M ↔ Problem3Feasible A B Q R r F M := by
  refine ⟨fun h5 ↦ ?_, fun h3 ↦ problem3Feasible_implies_problem5TrajectoryFeasible hr hdyn hw h3⟩
  obtain ⟨hFs, hMs, hF22, htraj, hC2⟩ := problem5TrajectoryFeasible_iff.mp h5
  obtain ⟨i, hi⟩ := hrank
  have hi_psd := (problem5TrajectoryConstraint1_posSemidef_iff hr 0 _ _ hF22).mp (htraj i)
  rw [trajectory_quad_eq_congruence r F (hdyn i) (hw i),
    posSemidef_transpose_mul_mul_iff_of_hasFullRowRank hi] at hi_psd
  exact problem3Feasible_iff.mpr
    ⟨hFs, hMs, hF22, hi_psd, (problem4Constraint2_posSemidef_iff hF22).mp hC2⟩

private lemma recovery_transfer [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {P : Matrix (n ⊕ m) (n ⊕ m) ℝ → Matrix n n ℝ → Prop}
    (hequiv : ∀ F M, P F M ↔ Problem4StrictFeasible A B Q R r F M) :
    (P (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', P F' M' → M'.trace ≤ (discountedPStar A B Q R r).trace) ∧
      (∀ F M, P F M → (∀ F' M', P F' M' → M'.trace ≤ M.trace) →
        M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) := by
  have halg := algorithm1_gain_eq_discountedLStar hr hQ hR hstab hdet
  refine ⟨⟨(hequiv _ _).mpr halg.1.1, fun F' M' h' ↦ halg.1.2 F' M' ((hequiv F' M').mp h')⟩,
    fun F M hfeas hmax ↦ halg.2 F M ((hequiv F M).mp hfeas) fun F' M' h' ↦
      hmax F' M' ((hequiv F' M').mpr h')⟩

/-- **Model-free optimal gain recovery ($l = 1$)** for the stacked data-driven SDP: under
`r ∈ (0, 1]`, `Q.PosSemidef`, `R.PosDef`, `IsStabilizable A B`, `IsDetectable A (CFC.sqrt Q)`,
exact noise-free single-trajectory dynamics ($\Sigma = 0$, $\mathcal{W}^{(0)} = 0$), and
`HasFullRowRank (Z 0)`, `(H*, P*)` maximizes `M.trace`, and every maximizer `(F^d, M^d)`
recovers `M^d = P*`, `schurElim F^d = P*`, and `-(F^d₂₂)⁻¹ * (F^d₁₂)ᵀ = L*`. -/
theorem theorem3_algorithm2_recovery [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {N : ℕ} {x : Fin 1 → ℕ → n → ℝ} {u : Fin 1 → ℕ → m → ℝ} {w : Fin 1 → ℕ → n → ℝ}
    (hdyn : ∀ k < N, x 0 (k + 1) = A *ᵥ x 0 k + B *ᵥ u 0 k + w 0 k)
    (hw : dataNoiseMat (w 0) N = 0)
    (hrank : HasFullRowRank (dataStateInputMat (x 0) (u 0) N)) :
    let Y := fun i ↦ dataNextStateMat (x i) N
    let Z := fun i ↦ dataStateInputMat (x i) (u i) N
    (Problem5StrictFeasible Q R r 0 Y Z (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', Problem5StrictFeasible Q R r 0 Y Z F' M' →
          M'.trace ≤ (discountedPStar A B Q R r).trace) ∧
      (∀ F M, Problem5StrictFeasible Q R r 0 Y Z F M →
        (∀ F' M', Problem5StrictFeasible Q R r 0 Y Z F' M' → M'.trace ≤ M.trace) →
        M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) :=
  recovery_transfer hr hQ hR hstab hdet fun _ _ ↦
    (problem5StrictFeasible_iff_problem3Feasible_of_one hr.1.le hdyn hw hrank).trans
      (problem3Feasible_iff_problem4StrictFeasible hr.1.le)

/-- **Model-free optimal gain recovery (multi-trajectory)** under per-trajectory LMI feasibility
`Problem5TrajectoryFeasible` and `∃ i : Fin l, HasFullRowRank (Z i)`: `(H*, P*)` maximizes
`M.trace`, and every maximizer `(F^d, M^d)` recovers `M^d = P*`, `schurElim F^d = P*`, and
`-(F^d₂₂)⁻¹ * (F^d₁₂)ᵀ = L*`. -/
theorem theorem3_trajectory_recovery [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    {l N : ℕ} {x : Fin l → ℕ → n → ℝ} {u : Fin l → ℕ → m → ℝ} {w : Fin l → ℕ → n → ℝ}
    (hdyn : ∀ i : Fin l, ∀ k < N, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k)
    (hw : ∀ i : Fin l, dataNoiseMat (w i) N = 0)
    (hrank : ∃ i : Fin l, HasFullRowRank (dataStateInputMat (x i) (u i) N)) :
    let Y := fun i ↦ dataNextStateMat (x i) N
    let Z := fun i ↦ dataStateInputMat (x i) (u i) N
    (Problem5TrajectoryFeasible Q R r 0 Y Z
          (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
        ∀ F' M', Problem5TrajectoryFeasible Q R r 0 Y Z F' M' →
          M'.trace ≤ (discountedPStar A B Q R r).trace) ∧
      (∀ F M, Problem5TrajectoryFeasible Q R r 0 Y Z F M →
        (∀ F' M', Problem5TrajectoryFeasible Q R r 0 Y Z F' M' → M'.trace ≤ M.trace) →
        M = discountedPStar A B Q R r ∧ schurElim F = discountedPStar A B Q R r ∧
          -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) :=
  recovery_transfer hr hQ hR hstab hdet fun _ _ ↦
    (problem5TrajectoryFeasible_iff_problem3Feasible hr.1.le hdyn hw hrank).trans
      (problem3Feasible_iff_problem4StrictFeasible hr.1.le)

end FullRowRankAndTheorem3

/-! ### 5. Non-Vacuity and Source-Discrepancy Witnesses -/

section Witnesses

private def witnessState2 : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0] | 1 => ![1, 0] | 2 => ![1, 1] | _ => ![2, 2]

private def witnessInput2 : ℕ → Fin 1 → ℝ
  | 0 => ![0] | 1 => ![1] | _ => ![0]

/-- Joint non-vacuity witness on a coupled open-loop unstable `Fin 2 × Fin 1` system with
coupled positive-definite state cost `!![2, 1; 1, 2]` and horizon `N = 3`: a noise-free
trajectory satisfies `HasFullRowRank (dataStateInputMat x u 3)`, `IsStabilizable A B`,
`IsDetectable A (CFC.sqrt Q)`, and both single- and multi-trajectory optimal gain recovery. -/
theorem witness_theorem3_recovery_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ) (r : ℝ)
      (x : Fin 1 → ℕ → Fin 2 → ℝ) (u : Fin 1 → ℕ → Fin 1 → ℝ) (w : Fin 1 → ℕ → Fin 2 → ℝ),
      ¬ A.IsSchurStable ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.PosDef ∧ R.PosDef ∧
      Matrix.IsStabilizable A B ∧ Matrix.IsDetectable A (CFC.sqrt Q) ∧
      (∀ k < 3, x 0 (k + 1) = A *ᵥ x 0 k + B *ᵥ u 0 k + w 0 k) ∧
      dataNoiseMat (w 0) 3 = 0 ∧ HasFullRowRank (dataStateInputMat (x 0) (u 0) 3) ∧
      Problem5StrictFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) 3)
        (fun i ↦ dataStateInputMat (x i) (u i) 3)
        (discountedHStar A B Q R r) (discountedPStar A B Q R r) ∧
      (∀ F M, Problem5StrictFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) 3)
          (fun i ↦ dataStateInputMat (x i) (u i) 3) F M →
        (∀ F' M', Problem5StrictFeasible Q R r 0 (fun i ↦ dataNextStateMat (x i) 3)
            (fun i ↦ dataStateInputMat (x i) (u i) 3) F' M' → M'.trace ≤ M.trace) →
        -F.toBlocks₂₂⁻¹ * F.toBlocks₁₂ᵀ = discountedLStar A B Q R r) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]; let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]; let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let r : ℝ := 1 / 2; let x : Fin 1 → ℕ → Fin 2 → ℝ := fun _ ↦ witnessState2
  let u : Fin 1 → ℕ → Fin 1 → ℝ := fun _ ↦ witnessInput2; let w : Fin 1 → ℕ → Fin 2 → ℝ := 0
  have hnot_stab : ¬ A.IsSchurStable := fun hm ↦ by
    have h11 : Tendsto (fun k : ℕ ↦ (A ^ k) 1 1) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hm) 1) 1
    have hpow : ∀ k : ℕ, (A ^ k) 1 0 = 0 ∧ (A ^ k) 1 1 = 2 ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => simp [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    exact absurd ((tendsto_pow_atTop_nhds_zero_iff_norm_lt_one (x := (2 : ℝ))).mp
      (h11.congr fun k ↦ (hpow k).2)) (by norm_num)
  have hQ_pos : Q.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q], fun v hv ↦ ?_⟩
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rw [show star v ⬝ᵥ Q *ᵥ v = v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 from by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q]; ring]
    rcases hne with h0 | h1 <;>
      nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
  have hstab : Matrix.IsStabilizable A B := by
    refine Matrix.isStabilizable_iff.mpr ⟨!![(1 : ℝ), 3], ?_⟩
    have hsq : (A - B * !![(1 : ℝ), 3]) ^ 2 = 0 := by
      rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine Matrix.isSchurStable_iff.mpr (tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_add, hsq, mul_zero]
  have hdet := isDetectable_cfc_sqrt_of_posDef A hQ_pos
  have hdyn : ∀ k < 3, x 0 (k + 1) = A *ᵥ x 0 k + B *ᵥ u 0 k + w 0 k := fun k hk ↦ by
    interval_cases k <;> ext i <;> fin_cases i <;>
      simp [x, u, w, witnessState2, witnessInput2, A, B]; norm_num
  have hrank : HasFullRowRank (dataStateInputMat (x 0) (u 0) 3) := by
    intro v₁ v₂ hv
    have hdiff : (dataStateInputMat (x 0) (u 0) 3)ᵀ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1; have h2 := congrFun hdiff 2
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, dataStateInputMat_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, x, u, witnessState2,
      witnessInput2, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.zero_apply, Pi.sub_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h0 h1 h2
    ext (i | j) <;> [fin_cases i; fin_cases j] <;>
      simp only [Fin.zero_eta, Fin.mk_one] at * <;> exact sub_eq_zero.mp (by linarith)
  have hrec := theorem3_algorithm2_recovery (A := A) (B := B) (Q := Q) (R := R) (r := r)
    ⟨by norm_num, by norm_num⟩ hQ_pos.posSemidef Matrix.PosDef.one hstab hdet hdyn rfl hrank
  exact ⟨A, B, Q, R, r, x, u, w, hnot_stab, ⟨by norm_num, by norm_num⟩, hQ_pos, Matrix.PosDef.one,
    hstab, hdet, hdyn, rfl, hrank, hrec.1.1, fun F M hfeas hmax ↦ (hrec.2 F M hfeas hmax).2.2⟩

/-- Off-diagonal cross-term counterexample on the canonical `Assumption1` Gaussian product space
(`n = Fin 1`, `m = Fin 1`, `N = 2`, `A = 1`, `B = 1`, `Sw = 1`, `S = 1`): `(A, B)` is
stabilizable, `S.PosDef`, `Z(ω)` has full row rank almost surely, and both `(0, 1)` and `(1, 0)`
off-diagonal expectations of `Yᵀ S Y` exceed the decoupled sum by `1 ≠ 0`. -/
theorem witness_offDiag_crossTerm_ne_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B S Sw : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
      (u : ℕ → Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ),
      Assumption1 P 0 1 Sw x₀ w ∧ S.PosDef ∧ Matrix.IsStabilizable A B ∧
      let x : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ slqState A B x₀ u w k ω
      let Y : Ω → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ dataNextStateMat (fun t ↦ x t ω) 2
      let Z : Ω → Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ := fun ω ↦
        dataStateInputMat (fun t ↦ x t ω) (fun t ↦ u t ω) 2
      let W : Ω → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ dataNoiseMat (fun t ↦ w t ω) 2
      let AB := Matrix.fromCols A B
      (∀ᵐ ω ∂P, HasFullRowRank (Z ω)) ∧
      ∫ ω, ((Y ω)ᵀ * S * Y ω) 0 1 ∂P =
        ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) 0 1 ∂P + ∫ ω, ((W ω)ᵀ * S * W ω) 0 1 ∂P + 1 ∧
      ∫ ω, ((Y ω)ᵀ * S * Y ω) 1 0 ∂P =
        ∫ ω, ((Z ω)ᵀ * ABᵀ * S * AB * Z ω) 1 0 ∂P + ∫ ω, ((W ω)ᵀ * S * W ω) 1 0 ∂P + 1 := by
  obtain ⟨hProb, hA1⟩ :=
    canonicalAssumption1 (0 : Fin 1 → ℝ) Matrix.PosDef.one Matrix.PosDef.one.posSemidef
  let Ω := Option ℕ → EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := Measure.infinitePi fun i ↦
    Option.elim i (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1)
      fun _ ↦ multivariateGaussian 0 1
  let x₀ : Ω → Fin 1 → ℝ := fun ω ↦ (ω none).ofLp
  let w : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (ω (some k)).ofLp
  let u : ℕ → Ω → Fin 1 → ℝ := fun k _ _ ↦ if k = 1 then 1 else 0
  change IsProbabilityMeasure P at hProb; change Assumption1 P 0 1 1 x₀ w at hA1
  refine ⟨Ω, inferInstance, P, hProb, 1, 1, 1, 1, x₀, u, w, hA1, Matrix.PosDef.one,
    ⟨1, by simpa using Matrix.isSchurStable_zero⟩, ?_⟩
  intro x Y Z W AB
  have hdyn : ∀ ω, ∀ t < 2, x (t + 1) ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x t ω +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u t ω + w t ω := fun _ _ _ ↦ rfl
  have hx0_mem := memLp_two_x₀ hA1 0; have hw0_mem := memLp_two_w hA1 0 0
  have hx_mem : ∀ t < 2, ∀ i : Fin 1, MemLp (fun ω ↦ x t ω i) 2 P := fun t ht i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    interval_cases t
    · exact hx0_mem
    · rw [show (fun ω ↦ x 1 ω 0) = fun ω ↦ x₀ ω 0 + w 0 ω 0 from funext fun ω ↦ by
        simp [x, u, slqState_succ, slqState_zero]]
      exact hx0_mem.add hw0_mem
  have hu_mem : ∀ t < 2, ∀ a : Fin 1, MemLp (fun ω ↦ u t ω a) 2 P := fun _ _ _ ↦ memLp_const _
  have hw_mem : ∀ t < 2, ∀ i : Fin 1, MemLp (fun ω ↦ w t ω i) 2 P := fun t _ _ ↦ memLp_two_w hA1 t _
  obtain ⟨hc_01, hc_10⟩ := expected_data_noise_cross_eq_zero_of_indep
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (k := (0 : Fin 2)) (j := (1 : Fin 2))
    (hx_mem 0 (by norm_num)) (hu_mem 0 (by norm_num)) (hw_mem 1 (by norm_num)) (vecMean_w_eq hA1 1)
    ((hA1.indep.indepFun (i := none) (j := some 1) (by simp)).comp
      (measurable_id.prodMk measurable_const) measurable_id)
  have hw0_sec : ∫ ω, w 0 ω 0 * w 0 ω 0 ∂P = 1 := by
    simpa [vecSecondMoment_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (vecSecondMoment_w_eq hA1 0)
  have hw0_mean : ∫ ω, w 0 ω 0 ∂P = 0 := by
    simpa [vecMean_apply] using congrFun (vecMean_w_eq hA1 0) 0
  have hx0_w0 : ∫ ω, w 0 ω 0 * x 0 ω 0 ∂P = 0 := by
    simpa only [x, slqState_zero, mul_comm (w 0 _ 0), Option.elim_none, Option.elim_some] using
      integral_mul_eq_zero_of_indepFun (hA1.indep.indepFun (i := none) (j := some 0) (by simp))
        (memLp_two_x₀ hA1) (memLp_two_w hA1 0) (vecMean_w_eq hA1 0) 0 0
  have hcross_10_eval : ∫ ω, ((W ω)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * AB * Z ω) 0 1 ∂P = 1 := by
    have hi1 : Integrable (fun ω ↦ w 0 ω 0 * x 0 ω 0) P :=
      (hw_mem 0 (by norm_num) 0).integrable_mul (hx_mem 0 (by norm_num) 0)
    have hi2 : Integrable (fun ω ↦ w 0 ω 0 * w 0 ω 0) P :=
      (hw_mem 0 (by norm_num) 0).integrable_mul (hw_mem 0 (by norm_num) 0)
    have hi12 : Integrable (fun ω ↦ w 0 ω 0 * x 0 ω 0 + w 0 ω 0 * w 0 ω 0) P := hi1.add hi2
    rw [show (fun ω ↦ ((W ω)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * AB * Z ω) 0 1) =
        fun ω ↦ w 0 ω 0 * x 0 ω 0 + w 0 ω 0 * w 0 ω 0 + w 0 ω 0 from funext fun ω ↦ by
      simp [Matrix.mul_apply, Matrix.transpose_apply, W, Z, AB, dataNoiseMat_apply,
        dataStateInputMat_apply, Fintype.sum_sum_type, x, u, slqState_succ, slqState_zero]; ring,
      integral_add hi12 ((hw_mem 0 (by norm_num) 0).integrable one_le_two),
      integral_add hi1 hi2, hx0_w0, hw0_sec, hw0_mean, zero_add, add_zero]
  have hcross_10_symm : ∫ ω, ((Z ω)ᵀ * ABᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * W ω) 1 0 ∂P = 1 := by
    rw [show (fun ω ↦ ((Z ω)ᵀ * ABᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * W ω) 1 0) =
        fun ω ↦ ((W ω)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * AB * Z ω) 0 1 from funext fun ω ↦ by
      change (((Z ω)ᵀ * ABᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * W ω)ᵀ) 0 1 = _
      simp only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_transpose,
        Matrix.mul_assoc], hcross_10_eval]
  have hrank_ae : ∀ᵐ ω ∂P, HasFullRowRank (Z ω) := by
    have h0_law : HasLaw (fun ω ↦ x₀ ω 0) (gaussianReal 0 1) P := by
      have hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (x₀ ω))
          (multivariateGaussian (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1) P :=
        ⟨((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
          hA1.measurable_x₀).aemeasurable, hA1.law_x₀⟩
      simpa [Function.comp_def] using (measurePreserving_eval_multivariateGaussian
        (μ := WithLp.toLp 2 (0 : Fin 1 → ℝ)) Matrix.PosDef.one.posSemidef
        (i := (0 : Fin 1))).hasLaw.comp hLaw
    have hnull : P {ω | x₀ ω 0 = 0} = 0 := by
      rw [show {ω | x₀ ω 0 = 0} = ((fun f : Fin 1 → ℝ ↦ f 0) ∘ x₀) ⁻¹' {(0 : ℝ)} from rfl,
        ← Measure.map_apply ((measurable_pi_apply 0).comp hA1.measurable_x₀)
          (MeasurableSet.singleton (0 : ℝ)),
        show Measure.map ((fun f : Fin 1 → ℝ ↦ f 0) ∘ x₀) P = gaussianReal 0 1 from h0_law.map_eq]
      have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero; exact measure_singleton 0
    have hae : ∀ᵐ ω ∂P, x₀ ω 0 ≠ 0 :=
      ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hae] with ω hne v₁ v₂ hv
    have hdiff : (Z ω)ᵀ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Z, dataStateInputMat_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      Pi.sub_apply, Fin.val_zero, Fin.val_one, x, u, slqState_zero, Fin.isValue, zero_ne_one,
      ↓reduceIte] at h0 h1
    simp only [zero_mul, add_zero, mul_eq_zero, eq_false hne, false_or] at h0
    simp only [h0, mul_zero, one_mul, zero_add] at h1
    ext (a | b) <;> [fin_cases a; fin_cases b] <;> exact sub_eq_zero.mp (by assumption)
  exact ⟨hrank_ae,
    by rw [expected_dataNextState_quad_apply_expand 1 1 1 hdyn hx_mem hu_mem hw_mem 0 1, hc_01,
         add_zero, hcross_10_eval]; ring,
    by rw [expected_dataNextState_quad_apply_expand 1 1 1 hdyn hx_mem hu_mem hw_mem 1 0, hc_10,
         hcross_10_symm]; ring⟩

private def witnessMultiX (i : Fin 2) (k : ℕ) : Fin 1 → ℝ :=
  if i = 0 then (if k ≤ 1 then ![1] else ![2]) else (if k = 1 then ![2] else ![1])

private def witnessMultiU (i : Fin 2) (k : ℕ) : Fin 1 → ℝ :=
  if i = 0 then (if k = 0 then ![1] else ![2]) else (if k = 0 then ![2] else ![1])

/-- Multi-trajectory ($l = 2$) summed-congruence gap witness: on genuine noise-free trajectories
of `x (k + 1) = u k` (`A = 0, B = 1, Q = 1, R = 100, r = 1/2`), both `Z 0` and `Z 1` have full
row rank, yet `(F, M) = (fromBlocks (2 • 1) 0 0 1, 2 • 1)` is `Problem5StrictFeasible` with
strictly larger objective `M.trace = 2 > 1 = P*.trace` and fails `Problem3Feasible`. -/
theorem witness_problem5_multi_traj_gap :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let R : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
    let r : ℝ := 1 / 2
    let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    ∃ (x : Fin 2 → ℕ → Fin 1 → ℝ) (u : Fin 2 → ℕ → Fin 1 → ℝ) (w : Fin 2 → ℕ → Fin 1 → ℝ),
      let Y := fun i ↦ dataNextStateMat (x i) 2; let Z := fun i ↦ dataStateInputMat (x i) (u i) 2
      (∀ i : Fin 2, ∀ k < 2, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k) ∧
      (∀ i : Fin 2, dataNoiseMat (w i) 2 = 0) ∧
      (∀ i : Fin 2, HasFullRowRank (Z i)) ∧ Problem5StrictFeasible Q R r 0 Y Z F M ∧
      (discountedPStar A B Q R r).trace < M.trace ∧ ¬ Problem3Feasible A B Q R r F M := by
  intro A B Q R r F M
  let x := witnessMultiX; let u := witnessMultiU; let w : Fin 2 → ℕ → Fin 1 → ℝ := 0
  let Y := fun i ↦ dataNextStateMat (x i) 2; let Z := fun i ↦ dataStateInputMat (x i) (u i) 2
  have hdyn : ∀ i : Fin 2, ∀ k < 2, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k + w i k := fun i k hk ↦ by
    fin_cases i <;> interval_cases k <;> ext j <;>
      simp [x, u, w, witnessMultiX, witnessMultiU, A, B]
  have hrank : ∀ i : Fin 2, HasFullRowRank (Z i) := fun i v₁ v₂ hv ↦ by
    have hdiff : (Z i)ᵀ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    have h0 := congrFun hdiff 0; have h1 := congrFun hdiff 1
    fin_cases i <;>
      · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Z, dataStateInputMat_apply,
          Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
          Pi.sub_apply, Fin.val_zero, Fin.val_one, x, u, witnessMultiX, witnessMultiU,
          Fin.ext_iff] at h0 h1
        norm_num at h0 h1; ext (a | b) <;> [fin_cases a; fin_cases b] <;>
          simp only [Fin.zero_eta] <;> exact sub_eq_zero.mp (by linarith)
  have hF22 : F.toBlocks₂₂.PosDef := Matrix.PosDef.one
  have hschurF : schurElim F = (2 : ℝ) • 1 := by rw [schurElim_def]; simp [F]
  have hC1 : (problem5Constraint1 Q R r 0 Y Z F).PosSemidef := by
    let AB := Matrix.fromCols A B; let Ssum : Matrix (Fin 2) (Fin 2) ℝ := !![498, 397; 397, 495]
    rw [problem5Constraint1_schur_posSemidef_iff (by norm_num) 0 Y Z hF22,
      Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_smul, sub_zero,
      show (∑ i : Fin 2, r • ((Y i)ᵀ * schurElim F * Y i)) -
          ∑ i : Fin 2, (Z i)ᵀ * (F - augmentedWeightMatrix Q R) * Z i = Ssum by
        rw [Fin.sum_univ_two, Fin.sum_univ_two,
          show (r • ((Y 0)ᵀ * schurElim F * Y 0) + r • ((Y 1)ᵀ * schurElim F * Y 1)) -
            ((Z 0)ᵀ * (F - augmentedWeightMatrix Q R) * Z 0 +
              (Z 1)ᵀ * (F - augmentedWeightMatrix Q R) * Z 1) =
            (Z 0)ᵀ * (r • (ABᵀ * schurElim F * AB) - F + augmentedWeightMatrix Q R) * Z 0 +
              (Z 1)ᵀ * (r • (ABᵀ * schurElim F * AB) - F + augmentedWeightMatrix Q R) * Z 1 by
            dsimp only [Y, Z]
            rw [← trajectory_quad_eq_congruence r F (hdyn 0) rfl,
              ← trajectory_quad_eq_congruence r F (hdyn 1) rfl]
            simp only [Matrix.trace_zero, mul_zero, zero_smul, sub_zero]; abel]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [AB, Z, dataStateInputMat_apply, hschurF, A, B, Q, R, F, r,
            augmentedWeightMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, x, u, witnessMultiX,
            witnessMultiU, Ssum]; all_goals norm_num]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Ssum])) fun v ↦ ?_
    rw [show star v ⬝ᵥ Ssum *ᵥ v = 498 * (v 0 + (397 / 498 : ℝ) * v 1) ^ 2 +
        (88901 / 498 : ℝ) * v 1 ^ 2 from by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Ssum, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring]
    positivity
  have hPstar_eq : discountedPStar A B Q R r = 1 :=
    (existsUnique_isStabilizingDiscountedDARE (Matrix.PosDef.one (n := Fin 1)).posSemidef
      ((Matrix.PosDef.one (n := Fin 1)).smul (by norm_num : (0 : ℝ) < 100))
      ⟨0, by simpa [A, B] using Matrix.isSchurStable_zero (n := Fin 1)⟩
      (isDetectable_cfc_sqrt_of_posDef A Matrix.PosDef.one) ⟨by norm_num, by norm_num⟩).unique
      (isStabilizingDiscountedDARE_discountedPStar (Matrix.PosDef.one (n := Fin 1)).posSemidef
        ((Matrix.PosDef.one (n := Fin 1)).smul (by norm_num : (0 : ℝ) < 100))
        ⟨0, by simpa [A, B] using Matrix.isSchurStable_zero (n := Fin 1)⟩
        (isDetectable_cfc_sqrt_of_posDef A Matrix.PosDef.one) ⟨by norm_num, by norm_num⟩)
      ((isStabilizingDiscountedDARE_iff (P := (1 : Matrix (Fin 1) (Fin 1) ℝ))).mpr
        ⟨Matrix.PosDef.one.posSemidef, by rw [discountedRiccatiStep_def]; simp [A, B],
         by rw [isDiscountAdmissibleGain_iff, discountedGain_def]
            simpa [A, B] using Matrix.isSchurStable_zero (n := Fin 1)⟩)
  have hnot_P3 : ¬ Problem3Feasible A B Q R r F M := fun h3 ↦ by
    have h00 : 0 ≤ (r • ((Matrix.fromCols A B)ᵀ * schurElim F * Matrix.fromCols A B) - F +
        augmentedWeightMatrix Q R) (Sum.inl 0) (Sum.inl 0) :=
      (problem3Feasible_iff.mp h3).2.2.2.1.diag_nonneg
    simp [A, B, Q, R, F, hschurF, augmentedWeightMatrix_def] at h00
  exact ⟨x, u, w, hdyn, fun _ ↦ rfl, hrank, ⟨⟨by ext (i | i) (j | j) <;> fin_cases i <;>
      fin_cases j <;> simp [F], by ext i j; fin_cases i; fin_cases j; simp [M], hC1,
      by rw [problem4Constraint2_posSemidef_iff hF22, hschurF]; simp [M, Matrix.PosSemidef.zero]⟩,
    hF22⟩, by rw [hPstar_eq]; simp [M, Matrix.trace], hnot_P3⟩

end Witnesses

end Papers.arxiv_2412_17230
