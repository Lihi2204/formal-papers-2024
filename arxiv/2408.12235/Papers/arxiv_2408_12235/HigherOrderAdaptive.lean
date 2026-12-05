module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, S. Nirmala Jenifer,
   Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti, "Synchronization in adaptive
   higher-order networks", arXiv:2408.12235 (v1), https://arxiv.org/abs/2408.12235v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12235.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Adaptive Pairwise and Higher-Order Interactions

Formalization of Section 3 and Appendix B.2 of `arXiv:2408.12235v1`: adaptive networks with both
pairwise and three-body (triadic) plasticity, synchronous manifold, variational linearization,
`Q⁽²⁾` master/slave invariant reduction, and Master Stability Equation (MSE) decoupling.

## Formalization Notes

- In `S₂` (`CarlettiEtAl.tex`, lines 397, 1040), `2 σ₂ h^{(1)}(0)` is a typo for `2 σ₂ h^{(2)}(0)`.
- In `Q⁽²⁾` and `Q⁽²⁾⁻¹` (`CarlettiEtAl.tex`, lines 1050–1064, 1102–1112, 1134–1152), `R₁`/`R₁ᵀ`
  was omitted, `(1/r^{(2)}) B^{(2)ᵀ}` omits `1/2`, `R^{(2)}` in `Q⁽²⁾⁻¹` lacks `ᵀ`, and
  `B^{(2)} C^{(2)} = 2 L^{(2)}` yields `-2 ε L^{(2)} ⊗ Dh^{(2)}(0)` in the `(3,1)` master block.
- In the MSE (`CarlettiEtAl.tex`, lines 406, 410, 429, 437, 1194, 1197),
  `+ σ₁ h^{(1)}(0) μ_i^{(1)} D_s g^{(1)}` should be `- σ₁ h^{(1)}(0) μ_i^{(1)} D₂ g^{(1)}`,
  `∑_j \tilde{L}^2_{ij} Dh^{(2)}(0) \hat{ξ}_i` omits factor `2` and uses `\hat{ξ}_i` for
  `\hat{ξ}_j`, and line 429 writes `Uᵀ L^{(1)} U` instead of `Uᵀ L^{(2)} U`.
-/

public section

namespace Papers.arxiv_2408_12235

open scoped Matrix BigOperators Kronecker
open Polynomial

section DynamicalSystemAndSync

section WeightRHS

variable {V : Type*} {d : ℕ}

/-- Pairwise weight adaptation right-hand side (Eq. (19)). -/
def fullAdaptivePairWeightRHS (ε₁ : ℝ) (a₁ : Matrix V V ℝ) (h₁ : (Fin d → ℝ) → ℝ)
    (x : V → (Fin d → ℝ)) (k₁ : V × V → ℝ) : V × V → ℝ :=
  fun (i, j) ↦ -ε₁ * (k₁ (i, j) + a₁ i j * h₁ (x i - x j))

theorem fullAdaptivePairWeightRHS_def (ε₁ : ℝ) (a₁ : Matrix V V ℝ) (h₁ : (Fin d → ℝ) → ℝ)
    (x : V → (Fin d → ℝ)) (k₁ : V × V → ℝ) :
    fullAdaptivePairWeightRHS ε₁ a₁ h₁ x k₁ =
      fun (i, j) ↦ -ε₁ * (k₁ (i, j) + a₁ i j * h₁ (x i - x j)) := by rfl

/-- Triadic weight adaptation right-hand side (Eq. (20)). -/
def fullAdaptiveTriadWeightRHS (ε₂ : ℝ) (a₂ : V → V → V → ℝ) (h₂ : (Fin d → ℝ) → ℝ)
    (x : V → (Fin d → ℝ)) (k₂ : V × V × V → ℝ) : V × V × V → ℝ :=
  fun (i, j, p) ↦ -ε₂ * (k₂ (i, j, p) + a₂ i j p * h₂ ((2 : ℝ) • x i - x j - x p))

theorem fullAdaptiveTriadWeightRHS_def (ε₂ : ℝ) (a₂ : V → V → V → ℝ) (h₂ : (Fin d → ℝ) → ℝ)
    (x : V → (Fin d → ℝ)) (k₂ : V × V × V → ℝ) :
    fullAdaptiveTriadWeightRHS ε₂ a₂ h₂ x k₂ =
      fun (i, j, p) ↦ -ε₂ * (k₂ (i, j, p) + a₂ i j p * h₂ ((2 : ℝ) • x i - x j - x p)) := by rfl

/-- Synchronous pairwise coupling weight `k^{(s)}_{1,ij} = -a₁ i j * h₁₀` (Eq. (22)). -/
def fullSyncWeight1 (a₁ : Matrix V V ℝ) (h₁₀ : ℝ) : V × V → ℝ := fun (i, j) ↦ -a₁ i j * h₁₀

@[simp]
theorem fullSyncWeight1_apply (a₁ : Matrix V V ℝ) (h₁₀ : ℝ) (i j : V) :
    fullSyncWeight1 a₁ h₁₀ (i, j) = -a₁ i j * h₁₀ := by rfl

/-- Synchronous triadic coupling weight `k^{(s)}_{2,ijp} = -a₂ i j p * h₂₀` (Eq. (23)). -/
def fullSyncWeight2 (a₂ : V → V → V → ℝ) (h₂₀ : ℝ) : V × V × V → ℝ :=
  fun (i, j, p) ↦ -a₂ i j p * h₂₀

@[simp]
theorem fullSyncWeight2_apply (a₂ : V → V → V → ℝ) (h₂₀ : ℝ) (i j p : V) :
    fullSyncWeight2 a₂ h₂₀ (i, j, p) = -a₂ i j p * h₂₀ := by rfl

end WeightRHS

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Node-state right-hand side of the full adaptive higher-order dynamical system (Eq. (18)). -/
def fullAdaptiveNodeRHS (σ₁ σ₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (x : V → (Fin d → ℝ)) (k₁ : V × V → ℝ) (k₂ : V × V × V → ℝ) : V → (Fin d → ℝ) :=
  fun i ↦ f (x i) - σ₁ • ∑ j, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j) -
    σ₂ • ∑ j, ∑ p, (a₂ i j p * k₂ (i, j, p)) • g₂ (x i) (x j) (x p)

theorem fullAdaptiveNodeRHS_def (σ₁ σ₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (x : V → (Fin d → ℝ)) (k₁ : V × V → ℝ) (k₂ : V × V × V → ℝ) :
    fullAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ x k₁ k₂ =
      fun i ↦ f (x i) - σ₁ • ∑ j, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j) -
        σ₂ • ∑ j, ∑ p, (a₂ i j p * k₂ (i, j, p)) • g₂ (x i) (x j) (x p) := by rfl

/-- Combined right-hand side of the full adaptive pairwise and triadic system (Eqs. (18)–(20)). -/
def fullAdaptiveRHS (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h₁ h₂ : (Fin d → ℝ) → ℝ)
    (z : (V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) :
    (V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ) :=
  (fullAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2.1 z.2.2,
   fullAdaptivePairWeightRHS ε₁ a₁ h₁ z.1 z.2.1, fullAdaptiveTriadWeightRHS ε₂ a₂ h₂ z.1 z.2.2)

theorem fullAdaptiveRHS_def (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h₁ h₂ : (Fin d → ℝ) → ℝ)
    (z : (V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) :
    fullAdaptiveRHS σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂ z =
      (fullAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2.1 z.2.2,
       fullAdaptivePairWeightRHS ε₁ a₁ h₁ z.1 z.2.1,
       fullAdaptiveTriadWeightRHS ε₂ a₂ h₂ z.1 z.2.2) := by rfl

/-- Solution predicate for the full adaptive dynamical system (Eqs. (18)–(20)). -/
def IsFullAdaptiveSol (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h₁ h₂ : (Fin d → ℝ) → ℝ)
    (x : ℝ → V → (Fin d → ℝ)) (k₁ : ℝ → V × V → ℝ) (k₂ : ℝ → V × V × V → ℝ) : Prop :=
  (∀ t i, HasDerivAt (fun τ ↦ x τ i)
    (fullAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t) (k₂ t) i) t) ∧
  (∀ t ij, HasDerivAt (fun τ ↦ k₁ τ ij) (fullAdaptivePairWeightRHS ε₁ a₁ h₁ (x t) (k₁ t) ij) t) ∧
  (∀ t ijp, HasDerivAt (fun τ ↦ k₂ τ ijp) (fullAdaptiveTriadWeightRHS ε₂ a₂ h₂ (x t) (k₂ t) ijp) t)

theorem isFullAdaptiveSol_iff (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h₁ h₂ : (Fin d → ℝ) → ℝ)
    (x : ℝ → V → (Fin d → ℝ)) (k₁ : ℝ → V × V → ℝ) (k₂ : ℝ → V × V × V → ℝ) :
    IsFullAdaptiveSol σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂ x k₁ k₂ ↔
      ∀ t, HasDerivAt (fun τ ↦ (x τ, k₁ τ, k₂ τ))
        (fullAdaptiveRHS σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂ (x t, k₁ t, k₂ t)) t := by
  refine ⟨fun ⟨hx, hk₁, hk₂⟩ t ↦ (hasDerivAt_pi.mpr (hx t)).prodMk
      ((hasDerivAt_pi.mpr (hk₁ t)).prodMk (hasDerivAt_pi.mpr (hk₂ t))),
    fun h ↦ ⟨fun t ↦ hasDerivAt_pi.mp (h t).fst,
      fun t ↦ hasDerivAt_pi.mp (h t).snd.fst, fun t ↦ hasDerivAt_pi.mp (h t).snd.snd⟩⟩

/-- Synchronous manifold theorem for the full adaptive system (Eqs. (21)–(23)). -/
theorem fullAdaptive_sync_sol {σ₁ σ₂ ε₁ ε₂ r₁ r₂ : ℝ}
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {h₁ h₂ : (Fin d → ℝ) → ℝ} {s : ℝ → (Fin d → ℝ)}
    (hs : ∀ t, HasDerivAt s (f (s t) + (σ₁ * r₁ * h₁ 0) • g₁ (s t) (s t) +
      (2 * σ₂ * r₂ * h₂ 0) • g₂ (s t) (s t) (s t)) t) :
    IsFullAdaptiveSol σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂
      (fun t _ ↦ s t) (fun _ ↦ fullSyncWeight1 a₁ (h₁ 0))
      (fun _ ↦ fullSyncWeight2 a₂ (h₂ 0)) := by
  refine ⟨fun t i ↦ ?_, fun t ⟨i, j⟩ ↦ ?_, fun t ⟨i, j, p⟩ ↦ ?_⟩
  · have hpair : ∑ j, (a₁ i j * (-a₁ i j * h₁ 0)) • g₁ (s t) (s t) =
        -(r₁ * h₁ 0) • g₁ (s t) (s t) := by
      rw [← Finset.sum_smul]
      have hs1 : ∑ j, a₁ i j * (-a₁ i j * h₁ 0) = -h₁ 0 * ∑ j, a₁ i j * a₁ i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hs1, ha₁.sq_eq, hreg₁ i]; ring_nf
    have htri : ∑ j, ∑ p, (a₂ i j p * (-a₂ i j p * h₂ 0)) • g₂ (s t) (s t) (s t) =
        -(2 * r₂ * h₂ 0) • g₂ (s t) (s t) (s t) := by
      simp_rw [← Finset.sum_smul]
      have hs2 : ∑ j, ∑ p, a₂ i j p * (-a₂ i j p * h₂ 0) =
          -h₂ 0 * ∑ j, ∑ p, a₂ i j p * a₂ i j p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [hs2, ha₂.sq_eq, hreg₂ i]; ring_nf
    convert hs t using 2
    simp only [fullAdaptiveNodeRHS, fullSyncWeight1_apply, fullSyncWeight2_apply, hpair, htri,
      smul_neg, neg_smul, sub_neg_eq_add, smul_smul]
    abel_nf; simp only [mul_assoc, mul_left_comm]
  · simp only [fullAdaptivePairWeightRHS, fullSyncWeight1_apply, sub_self, neg_mul, neg_add_cancel,
      mul_zero]
    exact hasDerivAt_const t (-(a₁ i j * h₁ 0))
  · have h2s : (2 : ℝ) • s t - s t - s t = 0 := by rw [two_smul]; abel
    simp only [fullAdaptiveTriadWeightRHS, fullSyncWeight2_apply, h2s, neg_mul, neg_add_cancel,
      mul_zero]
    exact hasDerivAt_const t (-(a₂ i j p * h₂ 0))

end DynamicalSystemAndSync

section VariationalLinearization

variable {V : Type*} {d : ℕ}

/-- Column-vector Kronecker product `(B ⊗ v)` indexed by `(l × n) × m`. -/
def fullColKron {l m n : Type*} (B : Matrix l m ℝ) (v : n → ℝ) : Matrix (l × n) m ℝ :=
  (B ⊗ₖ Matrix.replicateCol PUnit.{1} v).submatrix id (Equiv.prodPUnit m).symm

@[simp]
theorem fullColKron_apply {l m n : Type*} (B : Matrix l m ℝ) (v : n → ℝ)
    (i : l) (α : n) (j : m) : fullColKron B v (i, α) j = B i j * v α := by rfl

/-- Row-vector Kronecker product `(C ⊗ w)` indexed by `l × (m × n)`. -/
def fullRowKron {l m n : Type*} (C : Matrix l m ℝ) (w : n → ℝ) : Matrix l (m × n) ℝ :=
  (C ⊗ₖ Matrix.replicateRow PUnit.{1} w).submatrix (Equiv.prodPUnit l).symm id

@[simp]
theorem fullRowKron_apply {l m n : Type*} (C : Matrix l m ℝ) (w : n → ℝ)
    (i : l) (j : m) (β : n) : fullRowKron C w i (j, β) = C i j * w β := by rfl

private lemma kronecker_mul_fullColKron {l₁ l₂ m n₁ n₂ : Type*}
    [Fintype l₂] [Fintype n₂] (P : Matrix l₁ l₂ ℝ) (D : Matrix n₁ n₂ ℝ)
    (B : Matrix l₂ m ℝ) (v : n₂ → ℝ) :
    (P ⊗ₖ D) * fullColKron B v = fullColKron (P * B) (D *ᵥ v) := by
  ext ⟨i, α⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    fullColKron_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma fullColKron_mul {l m k n : Type*} [Fintype m]
    (B : Matrix l m ℝ) (v : n → ℝ) (Q : Matrix m k ℝ) :
    fullColKron B v * Q = fullColKron (B * Q) v := by
  ext ⟨i, α⟩ j; simp only [Matrix.mul_apply, fullColKron_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma mul_fullRowKron {l k m n : Type*} [Fintype k]
    (P : Matrix l k ℝ) (C : Matrix k m ℝ) (w : n → ℝ) :
    P * fullRowKron C w = fullRowKron (P * C) w := by
  ext i ⟨j, β⟩; simp only [Matrix.mul_apply, fullRowKron_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma fullRowKron_mul_kronecker {l m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] (C : Matrix l m₁ ℝ) (w : n₁ → ℝ)
    (Q : Matrix m₁ m₂ ℝ) (D : Matrix n₁ n₂ ℝ) :
    fullRowKron C w * (Q ⊗ₖ D) = fullRowKron (C * Q) (w ᵥ* D) := by
  ext i ⟨j, β⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, fullRowKron_apply,
    Matrix.kronecker_apply, Matrix.vecMul, dotProduct]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma fullColKron_zero {l m n : Type*} (v : n → ℝ) :
    fullColKron (0 : Matrix l m ℝ) v = 0 := by ext ⟨i, α⟩ j; simp

private lemma kronecker_mulVec {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : Matrix m₁ n₁ ℝ) (Q : Matrix m₂ n₂ ℝ) (ξ : n₁ → n₂ → ℝ) (i : m₁) (α : m₂) :
    ((P ⊗ₖ Q) *ᵥ fun p ↦ ξ p.1 p.2) (i, α) = ∑ j, P i j * (Q *ᵥ ξ j) α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma fullColKron_mulVec {l m n : Type*} [Fintype m]
    (B : Matrix l m ℝ) (v : n → ℝ) (χ : m → ℝ) (i : l) (α : n) :
    (fullColKron B v *ᵥ χ) (i, α) = (B *ᵥ χ) i * v α := by
  simp only [Matrix.mulVec, dotProduct, fullColKron_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma fullRowKron_mulVec {l m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix l m ℝ) (w : n → ℝ) (ξ : m → n → ℝ) (r : l) :
    (fullRowKron C w *ᵥ fun p ↦ ξ p.1 p.2) r = ∑ k, C r k * (w ⬝ᵥ ξ k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, fullRowKron_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma elimRow_mulVec {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) (x : n₁ ⊕ n₂ → ℝ) :
    Matrix.of (fun i ↦ Sum.elim (A i) (B i)) *ᵥ x = A *ᵥ (x ∘ Sum.inl) + B *ᵥ (x ∘ Sum.inr) := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]

private lemma elimCol_mulVec {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (x : n → ℝ) :
    Matrix.of (Sum.elim A C) *ᵥ x = Sum.elim (A *ᵥ x) (C *ᵥ x) := by
  ext (i | i) <;> rfl

private lemma elimRow_mul_elimCol {m n₁ n₂ p : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) (C : Matrix n₁ p ℝ) (D : Matrix n₂ p ℝ) :
    Matrix.of (fun i ↦ Sum.elim (A i) (B i)) * Matrix.of (Sum.elim C D) = A * C + B * D := by
  ext i j; simp only [Matrix.mul_apply, Fintype.sum_sum_type]; rfl

private lemma elimCol_mul_elimRow {m₁ m₂ n p₁ p₂ : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (B : Matrix n p₁ ℝ) (D : Matrix n p₂ ℝ) :
    Matrix.of (Sum.elim A C) * Matrix.of (fun i ↦ Sum.elim (B i) (D i)) =
      Matrix.fromBlocks (A * B) (A * D) (C * B) (C * D) := by
  ext (i | i) (j | j) <;> rfl

private lemma mul_elimRow {l m n₁ n₂ : Type*} [Fintype m]
    (M : Matrix l m ℝ) (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    M * Matrix.of (fun i ↦ Sum.elim (A i) (B i)) =
      Matrix.of (fun i ↦ Sum.elim ((M * A) i) ((M * B) i)) := by
  ext i (j | j) <;> rfl

private lemma elimCol_mul {m₁ m₂ n p : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (M : Matrix n p ℝ) :
    Matrix.of (Sum.elim A C) * M = Matrix.of (Sum.elim (A * M) (C * M)) := by
  ext (i | i) j <;> rfl

private lemma elimCol_apply_inl {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₁) (j : n) : Sum.elim A B (.inl i) j = A i j := rfl

private lemma elimCol_apply_inr {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₂) (j : n) : Sum.elim A B (.inr i) j = B i j := rfl

private lemma elimRow_mul_fromBlocks {m n₁ n₂ p q : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ)
    (P : Matrix n₁ p ℝ) (Q : Matrix n₁ q ℝ) (R : Matrix n₂ p ℝ) (S : Matrix n₂ q ℝ) :
    Matrix.of (fun i ↦ Sum.elim (A i) (B i)) * Matrix.fromBlocks P Q R S =
      Matrix.of (fun i ↦ Sum.elim ((A * P + B * R) i) ((A * Q + B * S) i)) := by
  ext i (j | j) <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type] <;> rfl

private lemma fromBlocks_mul_elimCol {m₁ m₂ n₁ n₂ p : Type*} [Fintype n₁] [Fintype n₂]
    (P : Matrix m₁ n₁ ℝ) (Q : Matrix m₁ n₂ ℝ) (R : Matrix m₂ n₁ ℝ) (S : Matrix m₂ n₂ ℝ)
    (A : Matrix n₁ p ℝ) (B : Matrix n₂ p ℝ) :
    Matrix.fromBlocks P Q R S * Matrix.of (Sum.elim A B) =
      Matrix.of (Sum.elim (P * A + Q * B) (R * A + S * B)) := by
  ext (i | i) j <;> simp only [Matrix.mul_apply, Fintype.sum_sum_type] <;> rfl

/-- Standard matrix of a continuous linear endomorphism on `Fin d → ℝ`. -/
def fullClmToMatrix (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦ T (Pi.single β 1) α

@[simp]
theorem fullClmToMatrix_apply (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (α β : Fin d) :
    fullClmToMatrix T α β = T (Pi.single β 1) α := by rfl

/-- Row vector representing a continuous linear functional on `Fin d → ℝ`. -/
def fullClmToRow (L : (Fin d → ℝ) →L[ℝ] ℝ) : Fin d → ℝ := fun β ↦ L (Pi.single β 1)

@[simp]
theorem fullClmToRow_apply (L : (Fin d → ℝ) →L[ℝ] ℝ) (β : Fin d) :
    fullClmToRow L β = L (Pi.single β 1) := by rfl

private lemma pi_fin_eq_sum_single (v : Fin d → ℝ) :
    v = ∑ β : Fin d, v β • Pi.single β (1 : ℝ) := by ext α; simp [Pi.single_apply]

theorem fullClmToMatrix_mulVec (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) :
    fullClmToMatrix T *ᵥ v = T v := by
  ext α; conv_rhs => rw [pi_fin_eq_sum_single v]
  simp [Matrix.mulVec, dotProduct, fullClmToMatrix_apply, mul_comm]

theorem fullClmToRow_dotProduct (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    fullClmToRow L ⬝ᵥ v = L v := by
  conv_rhs => rw [pi_fin_eq_sum_single v]
  simp [dotProduct, fullClmToRow_apply, mul_comm]

section VariationalCLM

variable [Fintype V] [DecidableEq V]

/-- Exact linearized variational operator (Eqs. (24)–(26)) around the synchronous state. -/
def fullAdaptiveVariationalCLM (σ₁ σ₂ ε₁ ε₂ r₁ r₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (Dh₁ Dh₂ : (Fin d → ℝ) →L[ℝ] ℝ) :
    ((V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) →L[ℝ]
      ((V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) :=
  let projX := ContinuousLinearMap.fst ℝ (V → (Fin d → ℝ)) ((V × V → ℝ) × (V × V × V → ℝ))
  let projK₁ := (ContinuousLinearMap.fst ℝ (V × V → ℝ) (V × V × V → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (V → (Fin d → ℝ)) _)
  let projK₂ := (ContinuousLinearMap.snd ℝ (V × V → ℝ) (V × V × V → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (V → (Fin d → ℝ)) _)
  let nodeX : V → _ →L[ℝ] (Fin d → ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp projX
  let edgeK₁ : V × V → _ →L[ℝ] ℝ := fun ij ↦ (ContinuousLinearMap.proj ij).comp projK₁
  let triadK₂ : V × V × V → _ →L[ℝ] ℝ := fun ijp ↦ (ContinuousLinearMap.proj ijp).comp projK₂
  let dX := ContinuousLinearMap.pi fun i ↦
    (Df + (σ₁ * r₁ * h₁₀) • (D₁g₁ + D₂g₁) + (2 * σ₂ * r₂ * h₂₀) • (D₁g₂ + D₂g₂ + D₃g₂)).comp
        (nodeX i) -
      (σ₁ * h₁₀) • ∑ j, (pairwiseLaplacian a₁ i j • D₂g₁).comp (nodeX j) -
      (σ₂ * h₂₀) • ∑ j, (triadicLaplacian a₂ i j • (D₂g₂ + D₃g₂)).comp (nodeX j) -
      σ₁ • ∑ j, (edgeK₁ (i, j)).smulRight (a₁ i j • g₁₀) -
      σ₂ • ∑ j, ∑ p, (triadK₂ (i, j, p)).smulRight (a₂ i j p • g₂₀)
  let dK₁ := ContinuousLinearMap.pi fun ij ↦
    (-ε₁) • (edgeK₁ ij + a₁ ij.1 ij.2 • Dh₁.comp (nodeX ij.1 - nodeX ij.2))
  let dK₂ := ContinuousLinearMap.pi fun ijp ↦
    (-ε₂) • (triadK₂ ijp + a₂ ijp.1 ijp.2.1 ijp.2.2 •
      Dh₂.comp ((2 : ℝ) • nodeX ijp.1 - nodeX ijp.2.1 - nodeX ijp.2.2))
  dX.prod (dK₁.prod dK₂)

private lemma pair_deriv_sum {a₁ : Matrix V V ℝ} {r₁ h₁₀ : ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁)
    (D₁g₁ D₂g₁ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (ξ : V → Fin d → ℝ) (i : V) :
    ∑ j : V, (a₁ i j * (-a₁ i j * h₁₀)) • (D₁g₁ (ξ i) + D₂g₁ (ξ j)) =
      -(r₁ * h₁₀) • (D₁g₁ (ξ i) + D₂g₁ (ξ i)) +
        h₁₀ • ∑ j : V, pairwiseLaplacian a₁ i j • D₂g₁ (ξ j) := by
  have hc : ∀ j : V, a₁ i j * (-a₁ i j * h₁₀) = -(h₁₀ * a₁ i j) := fun j ↦ by
    calc a₁ i j * (-a₁ i j * h₁₀) = -(h₁₀ * (a₁ i j * a₁ i j)) := by ring
      _ = -(h₁₀ * a₁ i j) := by rw [ha₁.sq_eq i j]
  simp_rw [hc, neg_smul, Finset.sum_neg_distrib, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : V, (h₁₀ * a₁ i j) • D₁g₁ (ξ i) = (r₁ * h₁₀) • D₁g₁ (ξ i) := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, hreg₁ i, mul_comm]
  have hL : ∑ j : V, a₁ i j • D₂g₁ (ξ j) =
      r₁ • D₂g₁ (ξ i) - ∑ j : V, pairwiseLaplacian a₁ i j • D₂g₁ (ξ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha₁.diag_zero i, zero_smul, zero_add,
      pairwiseLaplacian_apply_diag, hreg₁ i]
    have hrest : ∑ j ∈ Finset.univ.erase i, pairwiseLaplacian a₁ i j • D₂g₁ (ξ j) =
        -∑ j ∈ Finset.univ.erase i, a₁ i j • D₂g₁ (ξ j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pairwiseLaplacian_apply_ne _ (Finset.ne_of_mem_erase hj).symm, neg_smul]
    rw [hrest]; abel
  have h2 : ∑ j : V, (h₁₀ * a₁ i j) • D₂g₁ (ξ j) = h₁₀ • ∑ j : V, a₁ i j • D₂g₁ (ξ j) := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_smul _ _ _
  rw [h1, h2, hL]; simp only [smul_sub, smul_smul, neg_add_rev, mul_comm h₁₀]; abel

private lemma triad_deriv_sum {a₂ : V → V → V → ℝ} {r₂ h₂₀ : ℝ}
    (ha₂ : IsSymmetricBinaryTriad a₂) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (D₁g₂ D₂g₂ D₃g₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (ξ : V → Fin d → ℝ) (i : V) :
    ∑ j : V, ∑ p : V, (a₂ i j p * (-a₂ i j p * h₂₀)) •
        (D₁g₂ (ξ i) + D₂g₂ (ξ j) + D₃g₂ (ξ p)) =
      -(2 * r₂ * h₂₀) • (D₁g₂ (ξ i) + D₂g₂ (ξ i) + D₃g₂ (ξ i)) +
        h₂₀ • ∑ j : V, triadicLaplacian a₂ i j • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) := by
  have hc : ∀ j p : V, a₂ i j p * (-a₂ i j p * h₂₀) = -(h₂₀ * a₂ i j p) := fun j p ↦ by
    calc a₂ i j p * (-a₂ i j p * h₂₀) = -(h₂₀ * (a₂ i j p * a₂ i j p)) := by ring
      _ = -(h₂₀ * a₂ i j p) := by rw [ha₂.sq_eq i j p]
  simp_rw [hc, neg_smul, Finset.sum_neg_distrib, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : V, ∑ p : V, (h₂₀ * a₂ i j p) • D₁g₂ (ξ i) = (2 * r₂ * h₂₀) • D₁g₂ (ξ i) := by
    simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hreg₂ i]; rw [mul_comm]
  have hd23 : ∑ j : V, ∑ p : V, (h₂₀ * a₂ i j p) • D₂g₂ (ξ j) +
      ∑ j : V, ∑ p : V, (h₂₀ * a₂ i j p) • D₃g₂ (ξ p) =
      h₂₀ • ∑ j : V, (∑ p : V, a₂ i j p) • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) := by
    have ha : ∑ j : V, ∑ p : V, (h₂₀ * a₂ i j p) • D₂g₂ (ξ j) =
        h₂₀ • ∑ j : V, (∑ p : V, a₂ i j p) • D₂g₂ (ξ j) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, mul_smul]
    have hb : ∑ j : V, ∑ p : V, (h₂₀ * a₂ i j p) • D₃g₂ (ξ p) =
        h₂₀ • ∑ j : V, (∑ p : V, a₂ i j p) • D₃g₂ (ξ j) := by
      rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, mul_smul]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ ha₂.swap_right i j p
    rw [ha, hb, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm
  have hL : ∑ j : V, (∑ p : V, a₂ i j p) • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) =
      (2 * r₂) • (D₂g₂ (ξ i) + D₃g₂ (ξ i)) -
        ∑ j : V, triadicLaplacian a₂ i j • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) := by
    conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hd0 : ∑ p : V, a₂ i i p = 0 := Finset.sum_eq_zero fun p _ ↦ ha₂.zero_of_eq_left i p
    rw [hd0, zero_smul, zero_add, triadicLaplacian_apply_diag, hreg₂ i]
    have hrest : ∑ j ∈ Finset.univ.erase i,
          triadicLaplacian a₂ i j • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) =
        -∑ j ∈ Finset.univ.erase i, (∑ p : V, a₂ i j p) • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [triadicLaplacian_apply_ne _ (Finset.ne_of_mem_erase hj).symm, neg_smul]
    rw [hrest]; abel
  rw [add_assoc, h1, hd23, hL]
  simp only [smul_sub, smul_add, smul_smul, neg_add_rev, mul_assoc, mul_left_comm, mul_comm h₂₀,
    Finset.sum_add_distrib]
  abel

/-- Exact Fréchet derivative of `fullAdaptiveRHS` at the synchronous point (Eqs. (24)–(26)). -/
theorem fullAdaptiveRHS_hasFDerivAt (σ₁ σ₂ ε₁ ε₂ r₁ r₂ : ℝ)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {h₁ h₂ : (Fin d → ℝ) → ℝ} {s : Fin d → ℝ}
    {Df : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₁p : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ)}
    {Dg₂p : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ)}
    {Dh₁ Dh₂ : (Fin d → ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f Df s)
    (hg₁ : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ g₁ p.1 p.2) Dg₁p (s, s))
    (hg₂ : HasFDerivAt
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ p.1 p.2.1 p.2.2) Dg₂p (s, s, s))
    (hh₁ : HasFDerivAt h₁ Dh₁ 0) (hh₂ : HasFDerivAt h₂ Dh₂ 0) :
    HasFDerivAt (fullAdaptiveRHS σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂)
      (fullAdaptiveVariationalCLM σ₁ σ₂ ε₁ ε₂ r₁ r₂ a₁ a₂ (g₁ s s) (g₂ s s s) (h₁ 0) (h₂ 0)
        Df (Dg₁p.comp (ContinuousLinearMap.inl ℝ _ _)) (Dg₁p.comp (ContinuousLinearMap.inr ℝ _ _))
        (Dg₂p.comp (ContinuousLinearMap.inl ℝ _ _))
        (Dg₂p.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)))
        (Dg₂p.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)))
        Dh₁ Dh₂)
      (fun _ ↦ s, fullSyncWeight1 a₁ (h₁ 0), fullSyncWeight2 a₂ (h₂ 0)) := by
  let z₀ := (fun _ : V ↦ s, fullSyncWeight1 a₁ (h₁ 0), fullSyncWeight2 a₂ (h₂ 0))
  let D₁g₁ := Dg₁p.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ))
  let D₂g₁ := Dg₁p.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
  let D₁g₂ := Dg₂p.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin d → ℝ)))
  let D₂g₂ := Dg₂p.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
  let D₃g₂ := Dg₂p.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  let projX := ContinuousLinearMap.fst ℝ (V → (Fin d → ℝ)) ((V × V → ℝ) × (V × V × V → ℝ))
  let projK₁ := (ContinuousLinearMap.fst ℝ (V × V → ℝ) (V × V × V → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (V → (Fin d → ℝ)) _)
  let projK₂ := (ContinuousLinearMap.snd ℝ (V × V → ℝ) (V × V × V → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (V → (Fin d → ℝ)) _)
  let nodeX : V → _ →L[ℝ] (Fin d → ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp projX
  let edgeK₁ : V × V → _ →L[ℝ] ℝ := fun ij ↦ (ContinuousLinearMap.proj ij).comp projK₁
  let triadK₂ : V × V × V → _ →L[ℝ] ℝ := fun ijp ↦ (ContinuousLinearMap.proj ijp).comp projK₂
  have hX : ∀ i : V, HasFDerivAt (fun z ↦ z.1 i) (nodeX i) z₀ := fun i ↦ (nodeX i).hasFDerivAt
  have hK₁ : ∀ ij : V × V, HasFDerivAt (fun z ↦ z.2.1 ij) (edgeK₁ ij) z₀ :=
    fun ij ↦ (edgeK₁ ij).hasFDerivAt
  have hK₂ : ∀ ijp : V × V × V, HasFDerivAt (fun z ↦ z.2.2 ijp) (triadK₂ ijp) z₀ :=
    fun ijp ↦ (triadK₂ ijp).hasFDerivAt
  dsimp only [fullAdaptiveRHS, fullAdaptiveVariationalCLM]
  refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ ?_)
  · rw [hasFDerivAt_pi]; intro i
    have hpair_sum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hK₁ (i, j)).const_mul (a₁ i j)).smul (hg₁.comp z₀ ((hX i).prodMk (hX j)))).const_smul σ₁
    have htri_sum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
        ((hK₂ (i, j, p)).const_mul (a₂ i j p)).smul
          (hg₂.comp z₀ ((hX i).prodMk ((hX j).prodMk (hX p))))).const_smul σ₂
    refine (((hf.comp z₀ (hX i)).sub hpair_sum).sub htri_sum).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ξ, χ, η⟩ ↦ ?_
    have hDg₁ : ∀ u v : Fin d → ℝ, Dg₁p (u, v) = D₁g₁ u + D₂g₁ v := fun u v ↦ by
      rw [show (u, v) = (u, 0) + (0, v) by ext <;> simp, map_add]; rfl
    have hDg₂ : ∀ u v w : Fin d → ℝ, Dg₂p (u, v, w) = D₁g₂ u + D₂g₂ v + D₃g₂ w := fun u v w ↦ by
      rw [show (u, v, w) = (u, 0, 0) + (0, v, 0) + (0, 0, w) by ext <;> simp, map_add, map_add]; rfl
    simp only [nodeX, edgeK₁, triadK₂, projX, projK₁, projK₂, z₀, fullSyncWeight1, fullSyncWeight2,
      FunLike.coe_sub, ContinuousLinearMap.coe_comp, FunLike.coe_smul, FunLike.coe_sum, add_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_add_distrib, smul_eq_mul]
    simp_rw [hDg₁, hDg₂]
    simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_zero,
      Prod.snd_zero, map_zero, add_zero, zero_add]
    have hk₁ : ∑ j : V, (a₁ i j * χ (i, j)) • g₁ s s = ∑ j : V, χ (i, j) • (a₁ i j • g₁ s s) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    have hk₂ : ∑ j : V, ∑ p : V, (a₂ i j p * η (i, j, p)) • g₂ s s s =
        ∑ j : V, ∑ p : V, η (i, j, p) • (a₂ i j p • g₂ s s s) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, mul_comm]
    rw [pair_deriv_sum ha₁ hreg₁ D₁g₁ D₂g₁ ξ i, triad_deriv_sum ha₂ hreg₂ D₁g₂ D₂g₂ D₃g₂ ξ i,
      hk₁, hk₂]
    ext α; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [hasFDerivAt_pi]; intro ⟨i, j⟩
    have hh₁' : HasFDerivAt h₁ Dh₁ (s - s) := by simpa using hh₁
    convert ((hK₁ (i, j)).add ((hh₁'.comp z₀ ((hX i).sub (hX j))).const_mul (a₁ i j))).const_mul
      (-ε₁) using 1
    ext ⟨ξ, χ, η⟩; simp [fullAdaptivePairWeightRHS]
  · rw [hasFDerivAt_pi]; intro ⟨i, j, p⟩
    have h2s : (2 : ℝ) • s - s - s = 0 := by rw [two_smul]; abel
    have hh₂' : HasFDerivAt h₂ Dh₂ ((2 : ℝ) • s - s - s) := by rwa [h2s]
    convert ((hK₂ (i, j, p)).add ((hh₂'.comp z₀
      ((((hX i).const_smul (2 : ℝ)).sub (hX j)).sub (hX p))).const_mul (a₂ i j p))).const_mul
      (-ε₂) using 1
    ext ⟨ξ, χ, η⟩; simp [fullAdaptiveTriadWeightRHS]

/-- Local linearized block `S₂` (Eq. (27)) on `V × Fin d`, using `2 * σ₂ * r₂ * h₂₀`. -/
def fullAdaptiveS2 (σ₁ σ₂ r₁ r₂ h₁₀ h₂₀ : ℝ) (L₁ L₂ : Matrix V V ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ (Df + (σ₁ * r₁ * h₁₀) • Dg₁ + (2 * σ₂ * r₂ * h₂₀) • Dg₂) -
    (σ₁ * h₁₀) • (L₁ ⊗ₖ D₂g₁) - (σ₂ * h₂₀) • (L₂ ⊗ₖ Dsg₂)

/-- Full `(N³ + N² + Nd) × (N³ + N² + Nd)` variational matrix (Eq. (27)). -/
def fullAdaptiveVariationalMatrix (σ₁ σ₂ ε₁ ε₂ r₁ r₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V)))
      ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) ℝ :=
  let S₂ := fullAdaptiveS2 σ₁ σ₂ r₁ r₂ h₁₀ h₂₀ (pairwiseLaplacian a₁) (triadicLaplacian a₂)
    Df Dg₁ D₂g₁ Dg₂ Dsg₂
  let G := Matrix.of (fun i ↦ Sum.elim (((-σ₁) • fullColKron (pairwiseIncidenceB a₁) g₁₀) i)
    (((-σ₂) • fullColKron (triadicIncidenceB a₂) g₂₀) i))
  let H := Matrix.of (Sum.elim ((-ε₁) • fullRowKron (pairwiseDiffC a₁) Dh₁₀)
    ((-ε₂) • fullRowKron (triadicDiffC a₂) Dh₂₀))
  let D := Matrix.fromBlocks ((-ε₁) • (1 : Matrix (V × V) (V × V) ℝ)) 0 0
    ((-ε₂) • (1 : Matrix (V × V × V) (V × V × V) ℝ))
  Matrix.fromBlocks S₂ G H D

/-- Linear equivalence flattening the adaptive state space into `((V × Fin d) ⊕ ...) → ℝ`. -/
def fullStateEquiv :
    ((V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) ≃ₗ[ℝ]
      (((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) → ℝ) where
  toFun z := Sum.elim (fun p ↦ z.1 p.1 p.2) (Sum.elim z.2.1 z.2.2)
  invFun w := (fun i α ↦ w (.inl (i, α)), fun ij ↦ w (.inr (.inl ij)),
    fun ijp ↦ w (.inr (.inr ijp)))
  left_inv z := by ext <;> rfl
  right_inv w := by ext x; rcases x with ⟨i, α⟩ | (ij | ijp) <;> rfl
  map_add' z₁ z₂ := by ext x; rcases x with ⟨i, α⟩ | (ij | ijp) <;> rfl
  map_smul' c z := by ext x; rcases x with ⟨i, α⟩ | (ij | ijp) <;> rfl

/-- Exact matrix-vector action of `fullAdaptiveVariationalMatrix` matching Eqs. (24)–(26). -/
theorem fullStateEquiv_variationalCLM (σ₁ σ₂ ε₁ ε₂ r₁ r₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (Dh₁ Dh₂ : (Fin d → ℝ) →L[ℝ] ℝ)
    (δz : (V → (Fin d → ℝ)) × (V × V → ℝ) × (V × V × V → ℝ)) :
    fullAdaptiveVariationalMatrix σ₁ σ₂ ε₁ ε₂ r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
        (fullClmToMatrix Df) (fullClmToMatrix (D₁g₁ + D₂g₁)) (fullClmToMatrix D₂g₁)
        (fullClmToMatrix (D₁g₂ + D₂g₂ + D₃g₂)) (fullClmToMatrix (D₂g₂ + D₃g₂))
        (fullClmToRow Dh₁) (fullClmToRow Dh₂) *ᵥ fullStateEquiv δz =
      fullStateEquiv (fullAdaptiveVariationalCLM σ₁ σ₂ ε₁ ε₂ r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ Dh₁ Dh₂ δz) := by
  rcases δz with ⟨ξ, χ, η⟩
  dsimp only [fullAdaptiveVariationalMatrix, fullAdaptiveVariationalCLM]
  change Matrix.fromBlocks _ _ _ _ *ᵥ
    Sum.elim (fun p : V × Fin d ↦ ξ p.1 p.2) (Sum.elim χ η) = _
  rw [Matrix.fromBlocks_mulVec]
  ext x; rcases x with ⟨i, α⟩ | (⟨i, j⟩ | ⟨i, j, p⟩)
  · simp only [Sum.elim_inl, Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, fullAdaptiveS2,
      elimRow_mulVec, Function.comp_def, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr]
    rw [kronecker_mulVec, kronecker_mulVec, kronecker_mulVec, fullColKron_mulVec,
      fullColKron_mulVec, pairwiseIncidenceB_mulVec, triadicIncidenceB_mulVec]
    have hloc : ∑ k : V, (1 : Matrix V V ℝ) i k *
        (Df (ξ k) + (σ₁ * r₁ * h₁₀) • (D₁g₁ + D₂g₁) (ξ k) +
          (2 * σ₂ * r₂ * h₂₀) • (D₁g₂ + D₂g₂ + D₃g₂) (ξ k)) α =
        (Df (ξ i) + (σ₁ * r₁ * h₁₀) • (D₁g₁ + D₂g₁) (ξ i) +
          (2 * σ₂ * r₂ * h₂₀) • (D₁g₂ + D₂g₂ + D₃g₂) (ξ i)) α := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    simp_rw [Matrix.add_mulVec, Matrix.smul_mulVec, fullClmToMatrix_mulVec]
    rw [hloc]
    simp [fullStateEquiv, Finset.mul_sum, Finset.sum_mul, mul_add, mul_assoc, mul_left_comm,
      sub_eq_add_neg]; abel
  · simp only [Sum.elim_inr, Pi.add_apply, elimCol_mulVec, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Function.comp_def, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
    rw [fullRowKron_mulVec]
    have hc₁ : ∑ k, pairwiseDiffC a₁ (i, j) k * (fullClmToRow Dh₁ ⬝ᵥ ξ k) =
        a₁ i j * Dh₁ (ξ i - ξ j) := by
      simp_rw [fullClmToRow_dotProduct]
      simpa [Matrix.mulVec, dotProduct, map_sub] using
        pairwiseDiffC_mulVec a₁ (fun k ↦ Dh₁ (ξ k)) i j
    rw [hc₁]; simp [fullStateEquiv, map_sub]; ring
  · simp only [Sum.elim_inr, Pi.add_apply, elimCol_mulVec, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      Function.comp_def, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    rw [fullRowKron_mulVec]
    have hc₂ : ∑ k, triadicDiffC a₂ (i, j, p) k * (fullClmToRow Dh₂ ⬝ᵥ ξ k) =
        a₂ i j p * Dh₂ ((2 : ℝ) • ξ i - ξ j - ξ p) := by
      simp_rw [fullClmToRow_dotProduct]
      have hcv := triadicDiffC_mulVec a₂ (fun k ↦ Dh₂ (ξ k)) i j p
      simp only [Matrix.mulVec, dotProduct] at hcv
      rw [hcv, ← smul_eq_mul (2 : ℝ), ← map_smul, ← map_sub, ← map_sub]
    rw [hc₂]; simp [fullStateEquiv, map_sub, map_smul]; ring

end VariationalCLM

end VariationalLinearization

section KernelBasisAndQ2Reduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `B : Matrix V E ℝ` with `B * Bᵀ = c • 1` (`c ≠ 0`), constructs an orthonormal kernel basis
`R : Matrix E (Fin (card E - card V)) ℝ` with `B * R = 0` and `Rᵀ * R = 1`. -/
theorem exists_orthonormal_ker_basis {E : Type*} [Fintype E]
    (B : Matrix V E ℝ) {c : ℝ} (hc : c ≠ 0) (hBBt : B * Bᵀ = c • (1 : Matrix V V ℝ)) :
    Fintype.card V ≤ Fintype.card E ∧
      ∃ R : Matrix E (Fin (Fintype.card E - Fintype.card V)) ℝ,
        B * R = 0 ∧ Rᵀ * R = 1 := by
  classical
  let eE := (WithLp.linearEquiv 2 ℝ (E → ℝ)).toLinearMap
  let T : EuclideanSpace ℝ E →ₗ[ℝ] (V → ℝ) := B.mulVecLin.comp eE
  have hT_surj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y
    refine ⟨(WithLp.linearEquiv 2 ℝ (E → ℝ)).symm (c⁻¹ • (Bᵀ *ᵥ y)), ?_⟩
    simp only [T, LinearMap.comp_apply, eE, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hBBt, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hdim := LinearMap.finrank_range_add_finrank_ker T
  rw [hT_surj, finrank_top, Module.finrank_pi, finrank_euclideanSpace] at hdim
  have hcard : Fintype.card V ≤ Fintype.card E := by omega
  have hker : Module.finrank ℝ (LinearMap.ker T) = Fintype.card E - Fintype.card V := by omega
  let b := (stdOrthonormalBasis ℝ (LinearMap.ker T)).reindex (finCongr hker)
  let R : Matrix E (Fin (Fintype.card E - Fintype.card V)) ℝ :=
    Matrix.of fun e j ↦ (b j : EuclideanSpace ℝ E) e
  refine ⟨hcard, R, ?_, ?_⟩
  · ext i j; have hj : (b j : EuclideanSpace ℝ E) ∈ LinearMap.ker T := (b j).2
    rw [LinearMap.mem_ker] at hj
    have hji := congr_fun hj i
    simp only [T, eE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      WithLp.linearEquiv_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.zero_apply] at hji
    simpa [R, Matrix.mul_apply] using hji
  · ext j₁ j₂
    have hinner := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    rw [Submodule.coe_inner, PiLp.inner_apply] at hinner
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply]
    convert hinner using 2 with e; exact mul_comm _ _

/-- Existence of an orthonormal kernel basis for `B⁽¹⁾` when `r₁ ≠ 0`. -/
theorem exists_pairwise_ker_basis {a₁ : Matrix V V ℝ} {r₁ : ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hr₁ : r₁ ≠ 0) :
    Fintype.card V ≤ Fintype.card (V × V) ∧
      ∃ R₁ : Matrix (V × V) (Fin (Fintype.card (V × V) - Fintype.card V)) ℝ,
        pairwiseIncidenceB a₁ * R₁ = 0 ∧ R₁ᵀ * R₁ = 1 :=
  exists_orthonormal_ker_basis (pairwiseIncidenceB a₁) hr₁
    (pairwiseIncidenceB_mul_transpose ha₁ hreg₁)

/-- Existence of an orthonormal kernel basis for `B⁽²⁾` when `r₂ ≠ 0`. -/
theorem exists_triadic_ker_basis {a₂ : V → V → V → ℝ} {r₂ : ℝ}
    (ha₂ : IsSymmetricBinaryTriad a₂) (hreg₂ : HasRegularTriadicDegree a₂ r₂) (hr₂ : r₂ ≠ 0) :
    Fintype.card V ≤ Fintype.card (V × V × V) ∧
      ∃ R₂ : Matrix (V × V × V) (Fin (Fintype.card (V × V × V) - Fintype.card V)) ℝ,
        triadicIncidenceB a₂ * R₂ = 0 ∧ R₂ᵀ * R₂ = 1 :=
  exists_orthonormal_ker_basis (triadicIncidenceB a₂) (mul_ne_zero two_ne_zero hr₂)
    (triadicIncidenceB_mul_transpose ha₂ hreg₂)

section Reduction

variable {d : ℕ} {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]

/-- Coordinate transformation `Q⁽²⁾` (Eq. (B37), corrected with `R₁` and factor `1/(2 r₂)`). -/
noncomputable def fullAdaptiveQ2 (r₁ r₂ : ℝ) (B₁ : Matrix V (V × V) ℝ)
    (B₂ : Matrix V (V × V × V) ℝ) (R₁ : Matrix (V × V) K₁ ℝ) (R₂ : Matrix (V × V × V) K₂ ℝ) :
    Matrix ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V)))
      (((V × Fin d) ⊕ (V ⊕ V)) ⊕ (K₁ ⊕ K₂)) ℝ :=
  let Q₁₁ := Matrix.of (fun i ↦
    Sum.elim ((1 : Matrix (V × Fin d) (V × Fin d) ℝ) i) ((0 : Matrix (V × Fin d) (V ⊕ V) ℝ) i))
  let Q₂₁ := Matrix.fromBlocks (0 : Matrix (V × V) (V × Fin d) ℝ)
    (Matrix.of (fun i ↦ Sum.elim ((r₁⁻¹ • B₁ᵀ) i) ((0 : Matrix (V × V) V ℝ) i)))
    (0 : Matrix (V × V × V) (V × Fin d) ℝ)
    (Matrix.of (fun i ↦ Sum.elim ((0 : Matrix (V × V × V) V ℝ) i) (((2 * r₂)⁻¹ • B₂ᵀ) i)))
  Matrix.fromBlocks Q₁₁ 0 Q₂₁ (Matrix.fromBlocks R₁ 0 0 R₂)

/-- Left-inverse transformation `Q⁽²⁾⁻¹` (Eq. (B38), corrected to include `R₁ᵀ` and `R₂ᵀ`). -/
def fullAdaptiveQ2Inv (B₁ : Matrix V (V × V) ℝ) (B₂ : Matrix V (V × V × V) ℝ)
    (R₁ : Matrix (V × V) K₁ ℝ) (R₂ : Matrix (V × V × V) K₂ ℝ) :
    Matrix (((V × Fin d) ⊕ (V ⊕ V)) ⊕ (K₁ ⊕ K₂))
      ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) ℝ :=
  let P₁₁ := Matrix.of (Sum.elim (1 : Matrix (V × Fin d) (V × Fin d) ℝ)
    (0 : Matrix (V ⊕ V) (V × Fin d) ℝ))
  let P₁₂ := Matrix.fromBlocks (0 : Matrix (V × Fin d) (V × V) ℝ)
    (0 : Matrix (V × Fin d) (V × V × V) ℝ)
    (Matrix.of (Sum.elim B₁ (0 : Matrix V (V × V) ℝ)))
    (Matrix.of (Sum.elim (0 : Matrix V (V × V × V) ℝ) B₂))
  Matrix.fromBlocks P₁₁ P₁₂ 0 (Matrix.fromBlocks R₁ᵀ 0 0 R₂ᵀ)

/-- Reduced `(N d + 2 N) × (N d + 2 N)` master variational block (Eq. (B41), with exact factor
`-2 ε L⁽²⁾ ⊗ Dh⁽²⁾(0)` in the `(3,1)` block from `B⁽²⁾ C⁽²⁾ = 2 L⁽²⁾`). -/
def fullAdaptiveMasterBlock (σ₁ σ₂ ε r₁ r₂ : ℝ)
    (L₁ L₂ : Matrix V V ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ (V ⊕ V)) ((V × Fin d) ⊕ (V ⊕ V)) ℝ :=
  let S₂ := fullAdaptiveS2 σ₁ σ₂ r₁ r₂ h₁₀ h₂₀ L₁ L₂ Df Dg₁ D₂g₁ Dg₂ Dsg₂
  let G := Matrix.of (fun i ↦ Sum.elim (((-σ₁) • fullColKron (1 : Matrix V V ℝ) g₁₀) i)
    (((-σ₂) • fullColKron (1 : Matrix V V ℝ) g₂₀) i))
  let H := Matrix.of (Sum.elim ((-ε) • fullRowKron L₁ Dh₁₀) ((-2 * ε) • fullRowKron L₂ Dh₂₀))
  Matrix.fromBlocks S₂ G H ((-ε) • (1 : Matrix (V ⊕ V) (V ⊕ V) ℝ))

/-- Slave coupling block `-ε [R₁ᵀ C₁ ⊗ Dh₁(0); R₂ᵀ C₂ ⊗ Dh₂(0)]` on `(K₁ ⊕ K₂) × master`. -/
def fullAdaptiveSlaveCoupling (ε : ℝ) (C₁ : Matrix (V × V) V ℝ) (C₂ : Matrix (V × V × V) V ℝ)
    (R₁ : Matrix (V × V) K₁ ℝ) (R₂ : Matrix (V × V × V) K₂ ℝ)
    (Dh₁₀ Dh₂₀ : Fin d → ℝ) : Matrix (K₁ ⊕ K₂) ((V × Fin d) ⊕ (V ⊕ V)) ℝ :=
  Matrix.of (fun i ↦ Sum.elim (Matrix.of (Sum.elim ((-ε) • fullRowKron (R₁ᵀ * C₁) Dh₁₀)
    ((-ε) • fullRowKron (R₂ᵀ * C₂) Dh₂₀)) i) ((0 : Matrix (K₁ ⊕ K₂) (V ⊕ V) ℝ) i))

/-- Left-inverse identity `Q⁽²⁾⁻¹ * Q⁽²⁾ = I` (Eq. (B39)). -/
theorem fullAdaptiveQ2Inv_mul_Q2 {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    {R₁ : Matrix (V × V) K₁ ℝ} {R₂ : Matrix (V × V × V) K₂ ℝ}
    (hBR₁ : pairwiseIncidenceB a₁ * R₁ = 0) (hRR₁ : R₁ᵀ * R₁ = 1)
    (hBR₂ : triadicIncidenceB a₂ * R₂ = 0) (hRR₂ : R₂ᵀ * R₂ = 1) :
    fullAdaptiveQ2Inv (d := d) (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂ *
      fullAdaptiveQ2 (d := d) r₁ r₂ (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂ = 1 := by
  have hBB₁ := pairwiseIncidenceB_mul_transpose ha₁ hreg₁
  have hBB₂ := triadicIncidenceB_mul_transpose ha₂ hreg₂
  have hRB₁ : R₁ᵀ * (pairwiseIncidenceB a₁)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hBR₁, Matrix.transpose_zero]
  have hRB₂ : R₂ᵀ * (triadicIncidenceB a₂)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hBR₂, Matrix.transpose_zero]
  have h2r₂ : 2 * r₂ ≠ 0 := mul_ne_zero two_ne_zero hr₂
  have hBB₁' : pairwiseIncidenceB a₁ * (r₁⁻¹ • (pairwiseIncidenceB a₁)ᵀ) = 1 := by
    rw [Matrix.mul_smul, hBB₁, smul_smul, inv_mul_cancel₀ hr₁, one_smul]
  have hBB₂' : triadicIncidenceB a₂ * ((2 * r₂)⁻¹ • (triadicIncidenceB a₂)ᵀ) = 1 := by
    rw [Matrix.mul_smul, hBB₂, smul_smul, inv_mul_cancel₀ h2r₂, one_smul]
  have hRB₁' : R₁ᵀ * (r₁⁻¹ • (pairwiseIncidenceB a₁)ᵀ) = 0 := by
    rw [Matrix.mul_smul, hRB₁, smul_zero]
  have hRB₂' : R₂ᵀ * ((2 * r₂)⁻¹ • (triadicIncidenceB a₂)ᵀ) = 0 := by
    rw [Matrix.mul_smul, hRB₂, smul_zero]
  dsimp only [fullAdaptiveQ2Inv, fullAdaptiveQ2]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [elimCol_mul_elimRow, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, elimCol_mul_elimRow,
      hBB₁', hBB₂', Matrix.mul_one]
    ext (⟨i, α⟩ | (i | i)) (⟨j, β⟩ | (j | j)) <;> simp [Matrix.add_apply, Matrix.one_apply]
  · rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, elimCol_mul, hBR₁, hBR₂]
    ext (⟨i, α⟩ | (i | i)) (j | j) <;> rfl
  · rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, mul_elimRow, hRB₁', hRB₂']
    ext (i | i) (⟨j, α⟩ | (j | j)) <;> rfl
  · simp [Matrix.fromBlocks_multiply, hRR₁, hRR₂, Matrix.fromBlocks_one]

/-- Block-triangular similarity reduction `Q⁽²⁾⁻¹ * J * Q⁽²⁾` for equal timescales
`ε₁ = ε₂ = ε` (Eqs. (B40)–(B43)). -/
theorem fullAdaptiveQ2_conj (σ₁ σ₂ ε r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ)
    {R₁ : Matrix (V × V) K₁ ℝ} {R₂ : Matrix (V × V × V) K₂ ℝ}
    (hBR₁ : pairwiseIncidenceB a₁ * R₁ = 0) (hRR₁ : R₁ᵀ * R₁ = 1)
    (hBR₂ : triadicIncidenceB a₂ * R₂ = 0) (hRR₂ : R₂ᵀ * R₂ = 1) :
    fullAdaptiveQ2Inv (d := d) (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂ *
      fullAdaptiveVariationalMatrix σ₁ σ₂ ε ε r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ *
      fullAdaptiveQ2 (d := d) r₁ r₂ (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂ =
    Matrix.fromBlocks
      (fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ (pairwiseLaplacian a₁) (triadicLaplacian a₂)
        g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀)
      0
      (fullAdaptiveSlaveCoupling ε (pairwiseDiffC a₁) (triadicDiffC a₂) R₁ R₂ Dh₁₀ Dh₂₀)
      ((-ε) • (1 : Matrix (K₁ ⊕ K₂) (K₁ ⊕ K₂) ℝ)) := by
  have hBB₁ := pairwiseIncidenceB_mul_transpose ha₁ hreg₁
  have hBB₂ := triadicIncidenceB_mul_transpose ha₂ hreg₂
  have hBC₁ := pairwiseIncidenceB_mul_diffC ha₁
  have hBC₂ := triadicIncidenceB_mul_diffC ha₂
  have hRB₁ : R₁ᵀ * (pairwiseIncidenceB a₁)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hBR₁, Matrix.transpose_zero]
  have hRB₂ : R₂ᵀ * (triadicIncidenceB a₂)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hBR₂, Matrix.transpose_zero]
  have h2r₂ : 2 * r₂ ≠ 0 := mul_ne_zero two_ne_zero hr₂
  have hGB₁ : ((-σ₁) • fullColKron (pairwiseIncidenceB a₁) g₁₀) *
      (r₁⁻¹ • (pairwiseIncidenceB a₁)ᵀ) = (-σ₁) • fullColKron (1 : Matrix V V ℝ) g₁₀ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, fullColKron_mul, hBB₁]
    ext ⟨i, α⟩ j; simp only [Matrix.smul_apply, fullColKron_apply, smul_eq_mul]
    calc -σ₁ * (r₁⁻¹ * (r₁ * (1 : Matrix V V ℝ) i j * g₁₀ α))
        = -σ₁ * ((r₁⁻¹ * r₁) * ((1 : Matrix V V ℝ) i j * g₁₀ α)) := by ring
      _ = -σ₁ * ((1 : Matrix V V ℝ) i j * g₁₀ α) := by rw [inv_mul_cancel₀ hr₁, one_mul]
  have hGB₂ : ((-σ₂) • fullColKron (triadicIncidenceB a₂) g₂₀) *
      ((2 * r₂)⁻¹ • (triadicIncidenceB a₂)ᵀ) = (-σ₂) • fullColKron (1 : Matrix V V ℝ) g₂₀ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, fullColKron_mul, hBB₂]
    ext ⟨i, α⟩ j; simp only [Matrix.smul_apply, fullColKron_apply, smul_eq_mul]
    calc -σ₂ * ((2 * r₂)⁻¹ * (2 * r₂ * (1 : Matrix V V ℝ) i j * g₂₀ α))
        = -σ₂ * (((2 * r₂)⁻¹ * (2 * r₂)) * ((1 : Matrix V V ℝ) i j * g₂₀ α)) := by ring
      _ = -σ₂ * ((1 : Matrix V V ℝ) i j * g₂₀ α) := by rw [inv_mul_cancel₀ h2r₂, one_mul]
  have hGR₁ : ((-σ₁) • fullColKron (pairwiseIncidenceB a₁) g₁₀) * R₁ = 0 := by
    rw [Matrix.smul_mul, fullColKron_mul, hBR₁, fullColKron_zero, smul_zero]
  have hGR₂ : ((-σ₂) • fullColKron (triadicIncidenceB a₂) g₂₀) * R₂ = 0 := by
    rw [Matrix.smul_mul, fullColKron_mul, hBR₂, fullColKron_zero, smul_zero]
  have hBH₁ : pairwiseIncidenceB a₁ * ((-ε) • fullRowKron (pairwiseDiffC a₁) Dh₁₀) =
      (-ε) • fullRowKron (pairwiseLaplacian a₁) Dh₁₀ := by
    rw [Matrix.mul_smul, mul_fullRowKron, hBC₁]
  have hBH₂ : triadicIncidenceB a₂ * ((-ε) • fullRowKron (triadicDiffC a₂) Dh₂₀) =
      (-2 * ε) • fullRowKron (triadicLaplacian a₂) Dh₂₀ := by
    rw [Matrix.mul_smul, mul_fullRowKron, hBC₂]
    ext i ⟨j, β⟩; simp [fullRowKron_apply]; ring
  have hBD₁ : pairwiseIncidenceB a₁ * ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) *
      (r₁⁻¹ • (pairwiseIncidenceB a₁)ᵀ) = (-ε) • (1 : Matrix V V ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB₁, smul_smul]
    congr 1; field_simp [hr₁]
  have hBD₂ : triadicIncidenceB a₂ * ((-ε) • (1 : Matrix (V × V × V) (V × V × V) ℝ)) *
      ((2 * r₂)⁻¹ • (triadicIncidenceB a₂)ᵀ) = (-ε) • (1 : Matrix V V ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB₂, smul_smul]
    congr 1; field_simp [h2r₂]
  have hRH₁ : R₁ᵀ * ((-ε) • fullRowKron (pairwiseDiffC a₁) Dh₁₀) =
      (-ε) • fullRowKron (R₁ᵀ * pairwiseDiffC a₁) Dh₁₀ := by
    rw [Matrix.mul_smul, mul_fullRowKron]
  have hRH₂ : R₂ᵀ * ((-ε) • fullRowKron (triadicDiffC a₂) Dh₂₀) =
      (-ε) • fullRowKron (R₂ᵀ * triadicDiffC a₂) Dh₂₀ := by
    rw [Matrix.mul_smul, mul_fullRowKron]
  have hRD₁ : R₁ᵀ * ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) *
      (r₁⁻¹ • (pairwiseIncidenceB a₁)ᵀ) = 0 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRB₁, smul_zero]
  have hRD₂ : R₂ᵀ * ((-ε) • (1 : Matrix (V × V × V) (V × V × V) ℝ)) *
      ((2 * r₂)⁻¹ • (triadicIncidenceB a₂)ᵀ) = 0 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRB₂, smul_zero]
  have hBR₁' : pairwiseIncidenceB a₁ * ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) * R₁ = 0 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBR₁, smul_zero]
  have hBR₂' : triadicIncidenceB a₂ * ((-ε) • (1 : Matrix (V × V × V) (V × V × V) ℝ)) * R₂ = 0 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBR₂, smul_zero]
  have hRR₁' : R₁ᵀ * ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) * R₁ =
      (-ε) • (1 : Matrix K₁ K₁ ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR₁]
  have hRR₂' : R₂ᵀ * ((-ε) • (1 : Matrix (V × V × V) (V × V × V) ℝ)) * R₂ =
      (-ε) • (1 : Matrix K₂ K₂ ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR₂]
  rw [Matrix.mul_assoc]
  dsimp only [fullAdaptiveQ2Inv, fullAdaptiveVariationalMatrix, fullAdaptiveQ2,
    fullAdaptiveMasterBlock, fullAdaptiveSlaveCoupling]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_add, Matrix.fromBlocks_multiply, elimCol_mul, mul_elimRow,
      elimRow_mul_fromBlocks, fromBlocks_mul_elimCol, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hGB₁, hGB₂, hBH₁, hBH₂,
      ← Matrix.mul_assoc, hBD₁, hBD₂]
    ext (⟨i, α⟩ | (i | i)) (⟨j, β⟩ | (j | j)) <;>
      simp [Matrix.add_apply, Matrix.one_apply, elimCol_apply_inl, elimCol_apply_inr]
  · simp only [Matrix.fromBlocks_multiply, elimCol_mul, mul_elimRow, elimRow_mul_fromBlocks,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hGR₁, hGR₂, ← Matrix.mul_assoc,
      hBR₁', hBR₂']
    ext (⟨i, α⟩ | (i | i)) (j | j) <;>
      simp [Matrix.add_apply, elimCol_apply_inl, elimCol_apply_inr]
  · simp only [Matrix.mul_add, Matrix.fromBlocks_multiply, mul_elimRow, elimRow_mul_fromBlocks,
      fromBlocks_mul_elimCol, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero,
      zero_add, hRH₁, hRH₂, ← Matrix.mul_assoc, hRD₁, hRD₂]
    ext (i | i) (⟨j, α⟩ | (j | j)) <;>
      simp [Matrix.add_apply, elimCol_apply_inl, elimCol_apply_inr]
  · simp only [Matrix.fromBlocks_multiply, elimRow_mul_fromBlocks, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_assoc, hRR₁', hRR₂',
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma charpoly_neg_smul_one {m : Type*} [Fintype m] [DecidableEq m] (ε : ℝ) :
    ((-ε) • (1 : Matrix m m ℝ)).charpoly = (X + C ε) ^ Fintype.card m := by
  have h : (-ε) • (1 : Matrix m m ℝ) = Matrix.diagonal (fun _ ↦ -ε) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.charpoly_diagonal]; simp [sub_neg_eq_add]

/-- Characteristic polynomial factorization of `fullAdaptiveVariationalMatrix` into the
`(N d + 2 N)`-dimensional master block and `(N³ + N² - 2 N)` slave eigenvalues `-ε` (Eq. (B43)). -/
theorem fullAdaptiveVariationalMatrix_charpoly [Fintype K₁] [Fintype K₂]
    (σ₁ σ₂ ε r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ)
    {R₁ : Matrix (V × V) K₁ ℝ} {R₂ : Matrix (V × V × V) K₂ ℝ}
    (hBR₁ : pairwiseIncidenceB a₁ * R₁ = 0) (hRR₁ : R₁ᵀ * R₁ = 1)
    (hBR₂ : triadicIncidenceB a₂ * R₂ = 0) (hRR₂ : R₂ᵀ * R₂ = 1)
    (hdim₁ : Fintype.card K₁ + Fintype.card V = Fintype.card (V × V))
    (hdim₂ : Fintype.card K₂ + Fintype.card V = Fintype.card (V × V × V)) :
    (fullAdaptiveVariationalMatrix σ₁ σ₂ ε ε r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
      (fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ (pairwiseLaplacian a₁) (triadicLaplacian a₂)
        g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly *
        (X + C ε) ^ (Fintype.card K₁ + Fintype.card K₂) := by
  have hcard : Fintype.card ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) =
      Fintype.card (((V × Fin d) ⊕ (V ⊕ V)) ⊕ (K₁ ⊕ K₂)) := by
    simp only [Fintype.card_sum]; omega
  let e := Fintype.equivOfCardEq hcard
  let Q := fullAdaptiveQ2 (d := d) r₁ r₂ (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂
  let Qinv := fullAdaptiveQ2Inv (d := d) (pairwiseIncidenceB a₁) (triadicIncidenceB a₂) R₁ R₂
  let J := fullAdaptiveVariationalMatrix σ₁ σ₂ ε ε r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
    Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
  let P : Matrix ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V)))
      ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) ℝ := Q.submatrix id e
  let Pinv : Matrix ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V)))
      ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) ℝ := Qinv.submatrix e id
  have hQ := fullAdaptiveQ2Inv_mul_Q2 (d := d) hr₁ hr₂ ha₁ ha₂ hreg₁ hreg₂ hBR₁ hRR₁ hBR₂ hRR₂
  have hPinvP : Pinv * P = 1 := by
    ext i j
    have hij := Matrix.ext_iff.mpr hQ (e i) (e j)
    simpa [Pinv, P, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using hij
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hconj_eq : Pinv * J * P = Matrix.reindex e.symm e.symm (Qinv * J * Q) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.mul_apply, Pinv, P, id_eq]
  have hJ_eq : J.charpoly = (Qinv * J * Q).charpoly := by
    calc J.charpoly = ((P * Pinv) * J).charpoly := by rw [hPPinv, Matrix.one_mul]
      _ = ((Pinv * J) * P).charpoly := by rw [Matrix.mul_assoc]; exact Matrix.charpoly_mul_comm _ _
      _ = (Matrix.reindex e.symm e.symm (Qinv * J * Q)).charpoly := by rw [hconj_eq]
      _ = (Qinv * J * Q).charpoly := Matrix.charpoly_reindex e.symm _
  rw [hJ_eq, fullAdaptiveQ2_conj σ₁ σ₂ ε r₁ r₂ hr₁ hr₂ ha₁ ha₂ hreg₁ hreg₂
    g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ hBR₁ hRR₁ hBR₂ hRR₂,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_neg_smul_one]
  simp only [Fintype.card_sum]

end Reduction

end KernelBasisAndQ2Reduction

section OrthogonalProjectionAndMSE

private lemma basis_toMatrix_orth {V : Type*} [Fintype V] [DecidableEq V]
    (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) :
    let U := (EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U
  exact ⟨by simpa [U] using
      (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    by simpa [U] using
      (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b⟩

private lemma basis_toMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (L : Matrix V V ℝ) (μ : V → ℝ)
    (hEig : ∀ j, L.toEuclideanLin (b j) = μ j • b j) :
    let U := (EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis
    Uᵀ * L * U = Matrix.diagonal μ := by
  intro U; ext i j
  have hLb : L *ᵥ ⇑(b j) = μ j • ⇑(b j) := by
    simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp (hEig j)
  have hUij : ∀ k m, U k m = b m k := fun k m ↦ by
    simp [U, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  calc (Uᵀ * L * U) i j = ∑ m, ∑ k, U k i * (L k m * U m j) := by
        simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    _ = ∑ k, b i k * (L *ᵥ ⇑(b j)) k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [hUij, Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = μ j * ∑ k, b i k * b j k := by simp [hLb, Finset.mul_sum, mul_left_comm]
    _ = if i = j then μ i else 0 := by
        have hinner : ∑ k, b i k * b j k = inner ℝ (b i) (b j) := by
          simp [PiLp.inner_apply, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp b.orthonormal i j]
        by_cases hij : i = j <;> simp [hij]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Master Stability Equation (MSE) block matrix (Eqs. (28)–(30), (B46)). -/
def fullAdaptiveMSEBlock (σ₁ σ₂ ε r₁ r₂ : ℝ)
    (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ (V ⊕ V)) ((V × Fin d) ⊕ (V ⊕ V)) ℝ :=
  fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ (Matrix.diagonal μ₁) L₂tilde g₁₀ g₂₀ h₁₀ h₂₀
    Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀

/-- Single `(d + 2) × (d + 2)` decoupled mode block (Eq. (31)) on `Fin d ⊕ Fin 2`. -/
def fullAdaptiveModeBlock (σ₁ σ₂ ε r₁ r₂ μ₁ μ₂ : ℝ)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin 2) (Fin d ⊕ Fin 2) ℝ :=
  let M₁₁ := Df + (σ₁ * r₁ * h₁₀) • Dg₁ + (2 * σ₂ * r₂ * h₂₀) • Dg₂ -
    (σ₁ * h₁₀ * μ₁) • D₂g₁ - (σ₂ * h₂₀ * μ₂) • Dsg₂
  let M₁₂ : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun α j ↦
    if j = 0 then -σ₁ * g₁₀ α else -σ₂ * g₂₀ α
  let M₂₁ : Matrix (Fin 2) (Fin d) ℝ := Matrix.of fun i β ↦
    if i = 0 then -ε * μ₁ * Dh₁₀ β else -2 * ε * μ₂ * Dh₂₀ β
  Matrix.fromBlocks M₁₁ M₁₂ M₂₁ ((-ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Orthogonal conjugation of `fullAdaptiveMasterBlock` by `diag(U ⊗ I_d, U, U)` yields
`fullAdaptiveMSEBlock` whenever `Uᵀ * U = 1` and `Uᵀ * L₁ * U = diagonal μ₁`. -/
theorem fullAdaptiveMSEBlock_of_conj (σ₁ σ₂ ε r₁ r₂ : ℝ)
    {L₁ L₂ U : Matrix V V ℝ} {μ₁ : V → ℝ}
    (hUU : Uᵀ * U = 1) (hUL₁ : Uᵀ * L₁ * U = Matrix.diagonal μ₁)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    let Ublk : Matrix ((V × Fin d) ⊕ (V ⊕ V)) ((V × Fin d) ⊕ (V ⊕ V)) ℝ :=
      Matrix.fromBlocks (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
        (Matrix.fromBlocks U 0 0 U)
    Ublkᵀ * fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ L₁ L₂ g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ * Ublk =
      fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Uᵀ * L₂ * U) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ := by
  dsimp only
  have hUtk : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = Uᵀ ⊗ₖ 1 := by
    ext ⟨i, α⟩ ⟨j, β⟩; by_cases h : α = β <;> simp [h, eq_comm]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, hUtk]
  dsimp only [fullAdaptiveMSEBlock, fullAdaptiveMasterBlock]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fullAdaptiveS2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hUU, hUL₁]
  · simp only [mul_elimRow, elimRow_mul_fromBlocks, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_smul, Matrix.smul_mul, kronecker_mul_fullColKron, fullColKron_mul,
      Matrix.one_mulVec, Matrix.mul_one, hUU]
  · have hv1 : ∀ w : Fin d → ℝ, w ᵥ* (1 : Matrix (Fin d) (Fin d) ℝ) = w := fun w ↦ by
      ext β; simp [Matrix.vecMul, dotProduct, Matrix.one_apply, eq_comm]
    rw [fromBlocks_mul_elimCol, elimCol_mul]
    simp only [Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, mul_fullRowKron, fullRowKron_mul_kronecker, hv1, hUL₁]
  · simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_zero, hUU, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul]

/-- Explicit componentwise MSE equations (Eqs. (28)–(30), (B46)) via `fullAdaptiveMSEBlock *ᵥ`. -/
theorem fullAdaptiveMSEBlock_mulVec (σ₁ σ₂ ε r₁ r₂ : ℝ)
    (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ)
    (ξhat : V → Fin d → ℝ) (χhat ηhat : V → ℝ) :
    let v : (V × Fin d) ⊕ (V ⊕ V) → ℝ :=
      Sum.elim (fun p ↦ ξhat p.1 p.2) (Sum.elim χhat ηhat)
    let w := fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ L₂tilde g₁₀ g₂₀ h₁₀ h₂₀
      Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ *ᵥ v
    (∀ i, (fun α ↦ w (.inl (i, α))) =
      (Df + (σ₁ * r₁ * h₁₀) • Dg₁ + (2 * σ₂ * r₂ * h₂₀) • Dg₂ -
          (σ₁ * h₁₀ * μ₁ i) • D₂g₁) *ᵥ ξhat i -
        (σ₂ * h₂₀) • ∑ j, L₂tilde i j • (Dsg₂ *ᵥ ξhat j) -
        σ₁ • (χhat i • g₁₀) - σ₂ • (ηhat i • g₂₀)) ∧
    (∀ i, w (.inr (.inl i)) = -ε * (μ₁ i * (Dh₁₀ ⬝ᵥ ξhat i) + χhat i)) ∧
    (∀ i, w (.inr (.inr i)) = -ε * (2 * ∑ j, L₂tilde i j * (Dh₂₀ ⬝ᵥ ξhat j) + ηhat i)) := by
  dsimp only [fullAdaptiveMSEBlock, fullAdaptiveMasterBlock]
  rw [Matrix.fromBlocks_mulVec]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext α
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, fullAdaptiveS2,
      elimRow_mulVec, Function.comp_def, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr]
    rw [kronecker_mulVec, kronecker_mulVec, kronecker_mulVec, fullColKron_mulVec,
      fullColKron_mulVec]
    have hsum1 : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        ∑ j : V, (1 : Matrix V V ℝ) i j * (M *ᵥ ξhat j) α = (M *ᵥ ξhat i) α := fun M ↦ by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    have hdiag : ∑ j : V, Matrix.diagonal μ₁ i j * (D₂g₁ *ᵥ ξhat j) α =
        μ₁ i * (D₂g₁ *ᵥ ξhat i) α := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    rw [hsum1, hdiag]
    simp only [Matrix.one_mulVec, Pi.smul_apply, Finset.sum_apply,
      Matrix.add_mulVec, Matrix.smul_mulVec, smul_eq_mul]; ring
  · simp only [Sum.elim_inr, elimCol_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Function.comp_def, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
    rw [fullRowKron_mulVec]
    have hdiag : ∑ k : V, Matrix.diagonal μ₁ i k * (Dh₁₀ ⬝ᵥ ξhat k) = μ₁ i * (Dh₁₀ ⬝ᵥ ξhat i) := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
    rw [hdiag]; ring
  · simp only [Sum.elim_inr, elimCol_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Function.comp_def, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    rw [fullRowKron_mulVec]; ring

private lemma charpoly_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (M : o → Matrix m m ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  rw [Matrix.charpoly]
  have h : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun k ↦ (M k).charmatrix) := by
    ext ⟨i, k⟩ ⟨j, k'⟩; by_cases hk : k = k'
    · subst hk; by_cases hij : i = j <;> simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hij]
    · simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hk]
  rw [h, Matrix.det_blockDiagonal]; rfl

private def masterBlockEquiv (V : Type*) (d : ℕ) :
    ((Fin d ⊕ Fin 2) × V) ≃ ((V × Fin d) ⊕ (V ⊕ V)) where
  toFun p := match p.1 with
    | .inl α => .inl (p.2, α)
    | .inr ⟨0, _⟩ => .inr (.inl p.2)
    | .inr ⟨1, _⟩ => .inr (.inr p.2)
  invFun q := match q with
    | .inl (i, α) => (.inl α, i)
    | .inr (.inl i) => (.inr 0, i)
    | .inr (.inr i) => (.inr 1, i)
  left_inv p := by
    rcases p with ⟨α | u, i⟩
    · exact rfl
    · fin_cases u <;> rfl
  right_inv q := by rcases q with ⟨i, α⟩ | (i | i) <;> rfl

/-- When `L̃₂ = Uᵀ L₂ U` is diagonal (`diagonal μ₂`), the MSE decouples into `N` blocks of
dimension `(d + 2)`. -/
theorem fullAdaptiveMSEBlock_diag_charpoly (σ₁ σ₂ ε r₁ r₂ : ℝ) (μ₁ μ₂ : V → ℝ)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    (fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Matrix.diagonal μ₂) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
      ∏ i : V, (fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ (μ₁ i) (μ₂ i) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly := by
  let φ := masterBlockEquiv V d
  have hre : Matrix.reindex φ.symm φ.symm (fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁
      (Matrix.diagonal μ₂) g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀) =
      Matrix.blockDiagonal (fun i : V ↦ fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ (μ₁ i) (μ₂ i)
        g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀) := by
    ext ⟨u | u, i⟩ ⟨v | v, j⟩
    · by_cases hij : i = j <;> simp [φ, masterBlockEquiv, fullAdaptiveMSEBlock,
        fullAdaptiveMasterBlock, fullAdaptiveS2, fullAdaptiveModeBlock, Matrix.blockDiagonal_apply,
        hij]; ring
    · fin_cases v <;> (by_cases hij : i = j <;> simp [φ, masterBlockEquiv, fullAdaptiveMSEBlock,
        fullAdaptiveMasterBlock, fullAdaptiveModeBlock, Matrix.blockDiagonal_apply,
        fullColKron_apply, hij])
    · fin_cases u <;> (by_cases hij : i = j <;> simp [φ, masterBlockEquiv, fullAdaptiveMSEBlock,
        fullAdaptiveMasterBlock, fullAdaptiveModeBlock, Matrix.blockDiagonal_apply,
        elimCol_apply_inl, elimCol_apply_inr, hij, mul_assoc])
    · fin_cases u <;> fin_cases v <;> (by_cases hij : i = j <;> simp [φ, masterBlockEquiv,
        fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullAdaptiveModeBlock,
        Matrix.blockDiagonal_apply, hij])
  rw [← Matrix.charpoly_reindex φ.symm, hre, charpoly_blockDiagonal]

/-- Scalar-multiple decoupling (`L₂ = ν • L₁`) into `N` `(d + 2) × (d + 2)` blocks (Eq. (31)). -/
theorem fullAdaptiveMSEBlock_proportional_charpoly (σ₁ σ₂ ε r₁ r₂ ν : ℝ)
    {L₁ L₂ U : Matrix V V ℝ} {μ₁ : V → ℝ}
    (hL₂ : L₂ = ν • L₁) (hUL₁ : Uᵀ * L₁ * U = Matrix.diagonal μ₁)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    (fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Uᵀ * L₂ * U) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
      ∏ i : V, (fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ (μ₁ i) (ν * μ₁ i) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly := by
  have hdiag : Uᵀ * L₂ * U = Matrix.diagonal (fun i ↦ ν * μ₁ i) := by
    rw [hL₂, Matrix.mul_smul, Matrix.smul_mul, hUL₁]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact fullAdaptiveMSEBlock_diag_charpoly σ₁ σ₂ ε r₁ r₂ μ₁ (fun i ↦ ν * μ₁ i)
    g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀

/-- Parallel/transverse mode separation: when `L₁, L₂` are symmetric with zero row sums and `U`
has constant column `i₀`, `μ₁ i₀ = 0`, the `i₀`-th row/col of `Uᵀ L₂ U` vanish, and `charpoly`
splits into the `(d + 2)`-dim parallel mode `(0, 0)` and the transverse modes `{j // j ≠ i₀}`. -/
theorem fullAdaptiveMSEBlock_parallel_transverse_split (σ₁ σ₂ ε r₁ r₂ : ℝ)
    {L₁ L₂ U : Matrix V V ℝ} {μ₁ : V → ℝ} {i₀ : V} {c : ℝ}
    (hUL₁ : Uᵀ * L₁ * U = Matrix.diagonal μ₁)
    (hL₂sym : L₂.IsSymm) (hL₁row : ∀ i, ∑ j, L₁ i j = 0) (hL₂row : ∀ i, ∑ j, L₂ i j = 0)
    (hUcol : ∀ k, U k i₀ = c) (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    μ₁ i₀ = 0 ∧ (∀ j, (Uᵀ * L₂ * U) j i₀ = 0 ∧ (Uᵀ * L₂ * U) i₀ j = 0) ∧
      ∃ T : Matrix (({j : V // j ≠ i₀} × Fin d) ⊕ ({j : V // j ≠ i₀} ⊕ {j : V // j ≠ i₀}))
          (({j : V // j ≠ i₀} × Fin d) ⊕ ({j : V // j ≠ i₀} ⊕ {j : V // j ≠ i₀})) ℝ,
        (fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Uᵀ * L₂ * U) g₁₀ g₂₀ h₁₀ h₂₀
          Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
          (fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ 0 0 g₁₀ g₂₀ h₁₀ h₂₀
            Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly * T.charpoly := by
  have hL₁_col : ∀ i, (L₁ * U) i i₀ = 0 := fun i ↦ by
    simp only [Matrix.mul_apply, hUcol, ← Finset.sum_mul, hL₁row i, zero_mul]
  have hμ₀ : μ₁ i₀ = 0 := by
    have h : (Uᵀ * (L₁ * U)) i₀ i₀ = μ₁ i₀ := by
      simpa [Matrix.mul_assoc] using Matrix.ext_iff.mpr hUL₁ i₀ i₀
    rw [← h, Matrix.mul_apply]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hL₁_col i, mul_zero]
  have hL₂_col : ∀ i, (L₂ * U) i i₀ = 0 := fun i ↦ by
    simp only [Matrix.mul_apply, hUcol, ← Finset.sum_mul, hL₂row i, zero_mul]
  have hL₂_tilde : ∀ j, (Uᵀ * L₂ * U) j i₀ = 0 ∧ (Uᵀ * L₂ * U) i₀ j = 0 := fun j ↦ by
    have hc : (Uᵀ * L₂ * U) j i₀ = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hL₂_col i, mul_zero]
    have hsym : (Uᵀ * L₂ * U).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hL₂sym.eq, Matrix.mul_assoc]
    exact ⟨hc, by rw [← hsym.apply i₀ j, hc]⟩
  refine ⟨hμ₀, hL₂_tilde, ?_⟩
  let V' := {j : V // j ≠ i₀}
  let ψ : (Fin d ⊕ Fin 2) ⊕ ((V' × Fin d) ⊕ (V' ⊕ V')) ≃ ((V × Fin d) ⊕ (V ⊕ V)) :=
    { toFun := fun x ↦ match x with
        | .inl (.inl α) => .inl (i₀, α)
        | .inl (.inr ⟨0, _⟩) => .inr (.inl i₀)
        | .inl (.inr ⟨1, _⟩) => .inr (.inr i₀)
        | .inr (.inl (j, α)) => .inl (j.1, α)
        | .inr (.inr (.inl j)) => .inr (.inl j.1)
        | .inr (.inr (.inr j)) => .inr (.inr j.1)
      invFun := fun y ↦ match y with
        | .inl (j, α) => if hj : j = i₀ then .inl (.inl α) else .inr (.inl (⟨j, hj⟩, α))
        | .inr (.inl j) => if hj : j = i₀ then .inl (.inr 0) else .inr (.inr (.inl ⟨j, hj⟩))
        | .inr (.inr j) => if hj : j = i₀ then .inl (.inr 1) else .inr (.inr (.inr ⟨j, hj⟩))
      left_inv := fun x ↦ by
        rcases x with (α | u) | (⟨⟨j, hj⟩, α⟩ | (⟨j, hj⟩ | ⟨j, hj⟩))
        · simp
        · fin_cases u <;> simp
        · simp [hj]
        · simp [hj]
        · simp [hj]
      right_inv := fun y ↦ by
        rcases y with ⟨j, α⟩ | (j | j) <;> by_cases hj : j = i₀ <;> simp [hj] }
  let M := fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Uᵀ * L₂ * U) g₁₀ g₂₀ h₁₀ h₂₀
    Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
  let P₀ := fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ 0 0 g₁₀ g₂₀ h₁₀ h₂₀
    Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
  let M' : Matrix ((Fin d ⊕ Fin 2) ⊕ ((V' × Fin d) ⊕ (V' ⊕ V')))
      ((Fin d ⊕ Fin 2) ⊕ ((V' × Fin d) ⊕ (V' ⊕ V'))) ℝ := Matrix.reindex ψ.symm ψ.symm M
  refine ⟨M'.toBlocks₂₂, ?_⟩
  have hM' : M' = Matrix.fromBlocks P₀ 0 0 M'.toBlocks₂₂ := by
    rw [← Matrix.fromBlocks_toBlocks M', Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, rfl⟩
    · ext (α | u) (β | v)
      · dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply]
        simp [M', M, P₀, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullAdaptiveS2,
          fullAdaptiveModeBlock, hμ₀, (hL₂_tilde i₀).1]
      · dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply]
        fin_cases v <;> simp [M', M, P₀, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock,
          fullAdaptiveModeBlock, fullColKron_apply]
      · dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply]
        fin_cases u <;> simp [M', M, P₀, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock,
          fullAdaptiveModeBlock, elimCol_apply_inl, elimCol_apply_inr, hμ₀, (hL₂_tilde i₀).1]
      · dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply]
        fin_cases u <;> fin_cases v <;> simp [M', M, P₀, ψ, fullAdaptiveMSEBlock,
          fullAdaptiveMasterBlock, fullAdaptiveModeBlock]
    · ext (α | u) (⟨⟨j, hj⟩, β⟩ | (⟨j, hj⟩ | ⟨j, hj⟩))
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullAdaptiveS2,
          hj.symm, (hL₂_tilde j).2]
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullColKron_apply, hj.symm]
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullColKron_apply, hj.symm]
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        fin_cases u <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock,
          elimCol_apply_inl, elimCol_apply_inr, hj.symm, (hL₂_tilde j).2]
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        fin_cases u <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, hj.symm]
      · dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply]
        fin_cases u <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, hj.symm]
    · ext (⟨⟨j, hj⟩, α⟩ | (⟨j, hj⟩ | ⟨j, hj⟩)) (β | v)
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, fullAdaptiveS2,
          hj, (hL₂_tilde j).1]
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        fin_cases v <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock,
          Matrix.one_apply_ne hj]
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, elimCol_apply_inl, hj]
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        fin_cases v <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, hj]
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, elimCol_apply_inr,
          (hL₂_tilde j).1]
      · dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply]
        fin_cases v <;> simp [M', M, ψ, fullAdaptiveMSEBlock, fullAdaptiveMasterBlock, hj]
  have hchar : M'.charpoly = P₀.charpoly * M'.toBlocks₂₂.charpoly := by
    conv_lhs => rw [hM']
    rw [Matrix.charpoly_fromBlocks_zero₁₂]
  rw [← Matrix.charpoly_reindex ψ.symm M, hchar]

/-- Orthogonal eigenbasis matrix `U` of symmetric zero-row-sum `L₁` with constant column `i₀`. -/
theorem exists_sync_eigenbasis_U [Nonempty V] {L₁ : Matrix V V ℝ}
    (hL₁sym : L₁.IsSymm) (hL₁row : ∀ i, ∑ j, L₁ i j = 0) (i₀ : V) :
    ∃ (U : Matrix V V ℝ) (μ₁ : V → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧
      μ₁ i₀ = 0 ∧ ∀ k, U k i₀ = (√(Fintype.card V : ℝ))⁻¹ := by
  classical
  let N := Fintype.card V
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (√(N : ℝ))⁻¹
  let u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ c)
  have hu₀_sq : ‖u₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u₀, c, N, hN_pos.ne', Finset.sum_const, nsmul_eq_mul]
  have hu₀_norm : ‖u₀‖ = 1 := by nlinarith [norm_nonneg u₀]
  have hu₀_ne : u₀ ≠ 0 := by intro h; simp [h] at hu₀_norm
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := L₁.toEuclideanLin
  have hT_sym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL₁sym
  have hT_u₀ : T u₀ = 0 := by
    ext i
    simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, u₀, ← Finset.sum_mul, hL₁row i]
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (Submodule.span ℝ {u₀})ᗮ
  have hW_inv : ∀ v ∈ W, T v ∈ W := fun v _ w hw ↦ by
    rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨t, rfl⟩
    have h1 : inner ℝ (t • u₀) (T v) = t * inner ℝ (T u₀) v := by
      rw [inner_smul_left, conj_trivial, hT_sym u₀ v]
    rw [h1, hT_u₀, inner_zero_left, mul_zero]
  let TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW_sym : TW.IsSymmetric := hT_sym.restrict_invariant hW_inv
  have hW_dim : Module.finrank ℝ W = Fintype.card {j : V // j ≠ i₀} := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u₀})
    rw [finrank_span_singleton hu₀_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = Fintype.card V at hadd
    have hc := Fintype.card_subtype_compl (fun j : V ↦ j = i₀)
    rw [Fintype.card_unique (α := {x : V // x = i₀})] at hc
    change Fintype.card {j : V // j ≠ i₀} = Fintype.card V - 1 at hc; omega
  let eW : Fin (Module.finrank ℝ W) ≃ {j : V // j ≠ i₀} := Fintype.equivOfCardEq (by simp [hW_dim])
  let bW := (hTW_sym.eigenvectorBasis rfl).reindex eW
  let v : V → EuclideanSpace ℝ V := fun j ↦
    if hj : j = i₀ then u₀ else (bW ⟨j, hj⟩ : EuclideanSpace ℝ V)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
    · simp [v, h1, h2, hu₀_norm]
    · by_cases h12 : j₁ = j₂
      · exact absurd (h12.symm.trans h1) h2
      · simp [v, h1, h2, Ne.symm h2, Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton u₀)) (bW ⟨j₂, h2⟩).2]
    · by_cases h12 : j₁ = j₂
      · exact absurd (h12.trans h2) h1
      · simp [v, h1, h2, Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_singleton u₀)) (bW ⟨j₁, h1⟩).2]
    · simp only [v, h1, ↓reduceDIte, h2]
      change inner ℝ (bW ⟨j₁, h1⟩) (bW ⟨j₂, h2⟩) = _
      rw [orthonormal_iff_ite.mp bW.orthonormal]
      by_cases h12 : j₁ = j₂ <;> simp [h12, Subtype.ext_iff]
  let b0 : Module.Basis V ℝ (EuclideanSpace ℝ V) :=
    basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent (by simp)
  let b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) :=
    b0.toOrthonormalBasis (by simpa [b0] using hv_orth)
  let U : Matrix V V ℝ := (EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis
  have hU_orth := basis_toMatrix_orth b
  let μ₁ : V → ℝ := fun j ↦ if hj : j = i₀ then 0 else hTW_sym.eigenvalues rfl (eW.symm ⟨j, hj⟩)
  refine ⟨U, μ₁, hU_orth.1, hU_orth.2, basis_toMatrix_diag b L₁ μ₁ fun j ↦ ?_, by simp [μ₁], ?_⟩
  · have hbj : b j = v j := by simp [b, b0]
    rw [hbj]; by_cases hj : j = i₀
    · simp only [v, hj, μ₁, ↓reduceDIte, zero_smul]; exact hT_u₀
    · simp only [v, hj, μ₁, ↓reduceDIte, bW, OrthonormalBasis.reindex_apply]
      exact congr_arg Subtype.val (hTW_sym.apply_eigenvectorBasis rfl (eW.symm ⟨j, hj⟩))
  · intro k
    have hk : U k i₀ = b i₀ k := by
      simp [U, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    have hbi₀ : b i₀ = v i₀ := by simp [b, b0]
    simp [hk, hbi₀, v, u₀, c, N]

/-- Simultaneous orthogonal diagonalization of commuting symmetric matrices `L₁, L₂`. -/
theorem exists_commuting_eigenbasis_U {L₁ L₂ : Matrix V V ℝ}
    (hL₁ : L₁.IsSymm) (hL₂ : L₂.IsSymm) (hcomm : L₁ * L₂ = L₂ * L₁) :
    ∃ (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧ Uᵀ * L₂ * U = Matrix.diagonal μ₂ := by
  classical
  let T₁ : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := L₁.toEuclideanLin
  let T₂ : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := L₂.toEuclideanLin
  have hT₁ : T₁.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL₁
  have hT₂ : T₂.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL₂
  have hTcomm : T₁.comp T₂ = T₂.comp T₁ := by
    ext x i; simp [T₁, T₂, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm]
  have hWinv : ∀ (μ : Module.End.Eigenvalues T₁), ∀ w ∈ Module.End.eigenspace T₁ μ,
      T₂ w ∈ Module.End.eigenspace T₁ μ := fun μ w hw ↦ by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have hc := congr_arg (fun L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V ↦ L w) hTcomm
    dsimp at hc; rw [hc, hw, map_smul]
  let T₂W := fun μ : Module.End.Eigenvalues T₁ ↦ T₂.restrict (hWinv μ)
  have hT₂W : ∀ μ, (T₂W μ).IsSymmetric := fun μ ↦ hT₂.restrict_invariant (hWinv μ)
  let bSigma := hT₁.direct_sum_isInternal.collectedOrthonormalBasis
    hT₁.orthogonalFamily_eigenspaces' (fun μ ↦ (hT₂W μ).eigenvectorBasis rfl)
  have hcard : Fintype.card (Sigma fun μ : Module.End.Eigenvalues T₁ ↦
      Fin (Module.finrank ℝ (Module.End.eigenspace T₁ μ))) = Fintype.card V := by
    rw [← Module.finrank_eq_card_basis bSigma.toBasis, finrank_euclideanSpace]
  let e := Fintype.equivOfCardEq hcard; let b := bSigma.reindex e
  let U : Matrix V V ℝ := (EuclideanSpace.basisFun V ℝ).toBasis.toMatrix b.toBasis
  have hU_orth := basis_toMatrix_orth b
  let μ₁ : V → ℝ := fun j ↦ ((e.symm j).1 : ℝ)
  let μ₂ : V → ℝ := fun j ↦ (hT₂W (e.symm j).1).eigenvalues rfl (e.symm j).2
  refine ⟨U, μ₁, μ₂, hU_orth.1, hU_orth.2,
    basis_toMatrix_diag b L₁ μ₁ fun j ↦ ?_, basis_toMatrix_diag b L₂ μ₂ fun j ↦ ?_⟩
  · simpa [b, μ₁, Module.End.mem_eigenspace_iff] using
      hT₁.direct_sum_isInternal.collectedOrthonormalBasis_mem
        hT₁.orthogonalFamily_eigenspaces' (fun μ ↦ (hT₂W μ).eigenvectorBasis rfl) (e.symm j)
  · simp only [b, bSigma, OrthonormalBasis.reindex_apply,
      DirectSum.IsInternal.collectedOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
      DirectSum.IsInternal.collectedBasis_coe, OrthonormalBasis.coe_toBasis, μ₂]
    exact congr_arg Subtype.val ((hT₂W (e.symm j).1).apply_eigenvectorBasis rfl (e.symm j).2)

/-- Full decoupling when `L₁, L₂` are commuting symmetric Laplacians and `ε₁ = ε₂ = ε`:
`charpoly` factors into `N` blocks of dimension `d + 2` times `(X + C ε) ^ (card K₁ + card K₂)`. -/
theorem fullAdaptiveVariationalMatrix_commuting_charpoly (σ₁ σ₂ ε r₁ r₂ : ℝ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₁sym : a₁.IsSymm)
    (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (hcomm : pairwiseLaplacian a₁ * triadicLaplacian a₂ =
      triadicLaplacian a₂ * pairwiseLaplacian a₁)
    (g₁₀ g₂₀ : Fin d → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (Dh₁₀ Dh₂₀ : Fin d → ℝ) :
    ∃ (μ₁ μ₂ : V → ℝ) (U : Matrix V V ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁ ∧
      Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal μ₂ ∧
      (fullAdaptiveVariationalMatrix σ₁ σ₂ ε ε r₁ r₂ a₁ a₂ g₁₀ g₂₀ h₁₀ h₂₀
          Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
        (∏ i : V, (fullAdaptiveModeBlock σ₁ σ₂ ε r₁ r₂ (μ₁ i) (μ₂ i) g₁₀ g₂₀ h₁₀ h₂₀
          Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly) *
        (X + C ε) ^ ((Fintype.card (V × V) - Fintype.card V) +
          (Fintype.card (V × V × V) - Fintype.card V)) := by
  obtain ⟨hcard₁, R₁, hBR₁, hRR₁⟩ := exists_pairwise_ker_basis ha₁ hreg₁ hr₁
  obtain ⟨hcard₂, R₂, hBR₂, hRR₂⟩ := exists_triadic_ker_basis ha₂ hreg₂ hr₂
  obtain ⟨U, μ₁, μ₂, hUU, hUUt, hUL₁, hUL₂⟩ := exists_commuting_eigenbasis_U
    (pairwiseLaplacian_isSymm ha₁sym) (triadicLaplacian_isSymm ha₂) hcomm
  refine ⟨μ₁, μ₂, U, hUU, hUUt, hUL₁, hUL₂, ?_⟩
  have hvar := fullAdaptiveVariationalMatrix_charpoly σ₁ σ₂ ε r₁ r₂ hr₁ hr₂ ha₁ ha₂ hreg₁ hreg₂
    g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀ hBR₁ hRR₁ hBR₂ hRR₂
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  let Ublk : Matrix ((V × Fin d) ⊕ (V ⊕ V)) ((V × Fin d) ⊕ (V ⊕ V)) ℝ :=
    Matrix.fromBlocks (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (Matrix.fromBlocks U 0 0 U)
  have hUblk_mul : Ublk * Ublkᵀ = 1 := by
    have hUt : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = Uᵀ ⊗ₖ 1 := by
      ext ⟨i, α⟩ ⟨j, β⟩; by_cases h : α = β <;> simp [h, eq_comm]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, hUt, Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul, hUUt, Matrix.fromBlocks_multiply]
  have hUblk_conj := fullAdaptiveMSEBlock_of_conj (d := d) σ₁ σ₂ ε r₁ r₂
    (L₂ := triadicLaplacian a₂) hUU hUL₁ g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
  have hmaster : (fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ (pairwiseLaplacian a₁)
      (triadicLaplacian a₂) g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
      (fullAdaptiveMSEBlock σ₁ σ₂ ε r₁ r₂ μ₁ (Uᵀ * triadicLaplacian a₂ * U) g₁₀ g₂₀ h₁₀ h₂₀
        Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly := by
    let M := fullAdaptiveMasterBlock σ₁ σ₂ ε r₁ r₂ (pairwiseLaplacian a₁) (triadicLaplacian a₂)
      g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
    calc M.charpoly = ((Ublk * Ublkᵀ) * M).charpoly := by rw [hUblk_mul, Matrix.one_mul]
      _ = ((Ublkᵀ * M) * Ublk).charpoly := by rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm]
      _ = (Ublkᵀ * M * Ublk).charpoly := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hUblk_conj]
  rw [hvar, hmaster, hUL₂, fullAdaptiveMSEBlock_diag_charpoly]; simp

end OrthogonalProjectionAndMSE

section NonVacuityWitness

/-- Intended-domain non-vacuity sanity check: `Fin 3` complete pairwise and triadic network
satisfies all hypotheses simultaneously (`r₁ = 2 > 0`, `r₂ = 1 > 0`). -/
theorem higherOrderAdaptive_allToAll_fin3_nonvacuous (σ₁ σ₂ ε : ℝ)
    (g₁₀ g₂₀ : Fin 1 → ℝ) (h₁₀ h₂₀ : ℝ)
    (Df Dg₁ D₂g₁ Dg₂ Dsg₂ : Matrix (Fin 1) (Fin 1) ℝ) (Dh₁₀ Dh₂₀ : Fin 1 → ℝ) :
    ∃ (μ₁ μ₂ : Fin 3 → ℝ),
      (fullAdaptiveVariationalMatrix σ₁ σ₂ ε ε 2 1 (allToAllAdj (Fin 3))
          (allToAllTriad (Fin 3)) g₁₀ g₂₀ h₁₀ h₂₀
          Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
        (∏ i : Fin 3, (fullAdaptiveModeBlock σ₁ σ₂ ε 2 1 (μ₁ i) (μ₂ i) g₁₀ g₂₀ h₁₀ h₂₀
          Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀).charpoly) * (X + C ε) ^ 30 := by
  have hreg₁ : HasRegularPairwiseDegree (allToAllAdj (Fin 3)) 2 := by
    have h := allToAllAdj_regular (V := Fin 3); norm_num at h; exact h
  have hreg₂ : HasRegularTriadicDegree (allToAllTriad (Fin 3)) 1 := fun i ↦ by
    simp only [Fin.sum_univ_three, allToAllTriad_apply]; fin_cases i <;> simp <;> norm_num
  have hL₂ : triadicLaplacian (allToAllTriad (Fin 3)) =
      pairwiseLaplacian (allToAllAdj (Fin 3)) := by
    have h := triadicLaplacian_allToAllTriad_eq (V := Fin 3); norm_num at h; exact h
  have hcomm : pairwiseLaplacian (allToAllAdj (Fin 3)) * triadicLaplacian (allToAllTriad (Fin 3)) =
      triadicLaplacian (allToAllTriad (Fin 3)) * pairwiseLaplacian (allToAllAdj (Fin 3)) := by
    rw [hL₂]
  obtain ⟨μ₁, μ₂, _, _, _, _, _, hchar⟩ := fullAdaptiveVariationalMatrix_commuting_charpoly
    σ₁ σ₂ ε 2 1 (by norm_num) (by norm_num)
    (allToAllAdj_isBinary (V := Fin 3)) (allToAllAdj_isSymm (V := Fin 3))
    (allToAllTriad_isSymmetricBinary (V := Fin 3)) hreg₁ hreg₂ hcomm
    g₁₀ g₂₀ h₁₀ h₂₀ Df Dg₁ D₂g₁ Dg₂ Dsg₂ Dh₁₀ Dh₂₀
  exact ⟨μ₁, μ₂, by simpa using hchar⟩

end NonVacuityWitness

end Papers.arxiv_2408_12235
