module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.NoncanonicalPoisson
public import Papers.arxiv_2401_04673.IntegrableCurves

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stäckel Transform and Multi-Time Reciprocal Link

Under standard Lean axioms, formalization of Section 4 of Błaszak and Marciniak,
*Algebraic curves as a source of separable multi-Hamiltonian systems* (`arXiv:2401.04673v1`):

- **Canonical phase space and Poisson operator**: reuses `lamCoord`, `muCoord`, and
  `canonicalPoissonMatrix` from `IntegrableCurves`, with `canonicalHamiltonianVec`.
- **Stäckel conjugate Hamiltonians and invariant leaves**:
  `Papers.arxiv_2401_04673.AreStackelConjugate` (Definition 1, `\label{6.1}`–`\label{6.5b}`) and
  `Papers.arxiv_2401_04673.invariantLeaf`.
- **Stäckel transform**: `Papers.arxiv_2401_04673.stackelMatrix`,
  `Papers.arxiv_2401_04673.stackelTransform_grad`,
  `Papers.arxiv_2401_04673.stackelTransform_hamiltonianVec`, and
  `Papers.arxiv_2401_04673.stackelTransform_hamiltonianVec_inv` (Theorem 5).
- **Multi-time reciprocal transformation**:
  `Papers.arxiv_2401_04673.IsReciprocalTimeChange` (Definition 2) and
  `Papers.arxiv_2401_04673.reciprocal_transform_solutions`.
- **Affine and hyperelliptic Benenti Stäckel specialization**:
  `Papers.arxiv_2401_04673.affineHamiltonian`,
  `Papers.arxiv_2401_04673.affineHamiltonian_zero`,
  `Papers.arxiv_2401_04673.affineHamiltonian_eq_mulVec`,
  `Papers.arxiv_2401_04673.affineHamiltonian_dual_eq_mulVec`,
  `Papers.arxiv_2401_04673.hyperellipticBiparamCurve`,
  `Papers.arxiv_2401_04673.benentiBiparamHamiltonian`,
  `Papers.arxiv_2401_04673.stackelMatrix_benenti`, and
  `Papers.arxiv_2401_04673.remark1_dual_to_benenti` (`\label{6.8a}`–`\label{6.8d}`,
  `\label{6.9}`–`\label{5a}`, Remark 1).
- **Non-degenerate 2-DOF joint-hypothesis witnesses**:
  `Papers.arxiv_2401_04673.witness_benenti_stackelConjugate` and
  `Papers.arxiv_2401_04673.witness_reciprocal_transform_solutions`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

private lemma mulVec_eq_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) {u v : Fin n → ℝ} (h : M.mulVec u = M.mulVec v) : u = v := by
  calc u = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec u := (Matrix.one_mulVec u).symm
    _ = (M⁻¹ * M).mulVec u := by rw [Matrix.nonsing_inv_mul M hM]
    _ = M⁻¹.mulVec (M.mulVec u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
    _ = M⁻¹.mulVec (M.mulVec v) := by rw [h]
    _ = (M⁻¹ * M).mulVec v := Matrix.mulVec_mulVec v M⁻¹ M
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec v := by rw [Matrix.nonsing_inv_mul M hM]
    _ = v := Matrix.one_mulVec v

private lemma partialDeriv_coord {m : ℕ} (q r : Fin m) (x : Fin m → ℝ) :
    partialDeriv q (fun y : Fin m → ℝ ↦ y r) x = if q = r then 1 else 0 := by
  by_cases hqr : q = r
  · subst hqr; simp only [↓reduceIte, partialDeriv_coord_self]
  · simp only [hqr, ↓reduceIte, partialDeriv_coord_of_ne hqr]

/-! ### Canonical Hamiltonian vector fields -/

section CanonicalPhaseSpace

variable {n : ℕ}

/-- Canonical Hamiltonian vector field $X_H(\xi) = \pi \, dH(\xi)$ on $\mathbb{R}^{2n}$
using `canonicalPoissonMatrix` from `IntegrableCurves`. -/
noncomputable def canonicalHamiltonianVec (n : ℕ) (H : (Fin (n + n) → ℝ) → ℝ)
    (ξ : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  noncanonicalHamiltonianVec canonicalPoissonMatrix H ξ
theorem canonicalHamiltonianVec_def (n : ℕ) (H : (Fin (n + n) → ℝ) → ℝ) (ξ : Fin (n + n) → ℝ) :
    canonicalHamiltonianVec n H ξ =
      noncanonicalHamiltonianVec canonicalPoissonMatrix H ξ := by
  unfold canonicalHamiltonianVec; rfl
@[simp, grind =] theorem canonicalHamiltonianVec_apply (n : ℕ) (H : (Fin (n + n) → ℝ) → ℝ)
    (ξ : Fin (n + n) → ℝ) (i : Fin (n + n)) :
    canonicalHamiltonianVec n H ξ i =
      noncanonicalHamiltonianVec canonicalPoissonMatrix H ξ i := by
  unfold canonicalHamiltonianVec; rfl

private lemma sum_fin_add_eq {α : Type*} [AddCommMonoid α] (f : Fin (n + n) → α) :
    ∑ j : Fin (n + n), f j =
      (∑ l : Fin n, f (finSumFinEquiv (Sum.inl l))) +
        (∑ l : Fin n, f (finSumFinEquiv (Sum.inr l))) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]

/-- The $\lambda_k$-component of `canonicalHamiltonianVec n H ξ` is
$\partial H / \partial \mu_k$. -/
theorem canonicalHamiltonianVec_inl (H : (Fin (n + n) → ℝ) → ℝ) (ξ : Fin (n + n) → ℝ)
    (k : Fin n) :
    canonicalHamiltonianVec n H ξ (finSumFinEquiv (Sum.inl k)) =
      partialDeriv (finSumFinEquiv (Sum.inr k)) H ξ := by
  rw [canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
    sum_fin_add_eq]
  simp only [canonicalPoissonMatrix_apply, productPoissonMatrix_apply, Equiv.symm_apply_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, grad_apply]

/-- The $\mu_k$-component of `canonicalHamiltonianVec n H ξ` is
$-\partial H / \partial \lambda_k$. -/
theorem canonicalHamiltonianVec_inr (H : (Fin (n + n) → ℝ) → ℝ) (ξ : Fin (n + n) → ℝ)
    (k : Fin n) :
    canonicalHamiltonianVec n H ξ (finSumFinEquiv (Sum.inr k)) =
      -partialDeriv (finSumFinEquiv (Sum.inl k)) H ξ := by
  rw [canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
    sum_fin_add_eq]
  simp only [canonicalPoissonMatrix_apply, productPoissonMatrix_apply, Equiv.symm_apply_apply,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, grad_apply]

end CanonicalPhaseSpace

/-! ### Stäckel conjugate Hamiltonians (Definition 1) and invariant leaves -/

section StackelConjugateDefs

variable {n : ℕ}

/-- Definition 1: two families of $n$ Hamiltonians $h(\xi, b)$ and
$\bar{h}(\xi, a)$ are *Stäckel conjugate* with respect to a $2n$-parameter separation curve
$\varphi(\lambda, \mu, a, b) = 0$ on $\Omega \times U \times V$ if inserting $a = h(\xi, b)$ or
$b = \bar{h}(\xi, a)$ identically solves the $n$ separation relations
$\varphi(\lambda_k, \mu_k, a, b) = 0$. -/
def AreStackelConjugate
    (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (Ω : Set (Fin (n + n) → ℝ)) (U V : Set (Fin n → ℝ)) : Prop :=
  (∀ ξ ∈ Ω, ∀ b ∈ V, ∀ k : Fin n,
    φ (lamCoord k ξ) (muCoord k ξ) (h ξ b) b = 0) ∧
  (∀ ξ ∈ Ω, ∀ a ∈ U, ∀ k : Fin n,
    φ (lamCoord k ξ) (muCoord k ξ) a (hBar ξ a) = 0)
theorem areStackelConjugate_def
    (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (Ω : Set (Fin (n + n) → ℝ)) (U V : Set (Fin n → ℝ)) :
    AreStackelConjugate φ h hBar Ω U V =
      ((∀ ξ ∈ Ω, ∀ b ∈ V, ∀ k : Fin n,
        φ (lamCoord k ξ) (muCoord k ξ) (h ξ b) b = 0) ∧
      (∀ ξ ∈ Ω, ∀ a ∈ U, ∀ k : Fin n,
        φ (lamCoord k ξ) (muCoord k ξ) a (hBar ξ a) = 0)) := by
  unfold AreStackelConjugate; rfl
@[simp, grind =] theorem areStackelConjugate_iff
    (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (Ω : Set (Fin (n + n) → ℝ)) (U V : Set (Fin n → ℝ)) :
    AreStackelConjugate φ h hBar Ω U V ↔
      (∀ ξ ∈ Ω, ∀ b ∈ V, ∀ k : Fin n,
        φ (lamCoord k ξ) (muCoord k ξ) (h ξ b) b = 0) ∧
      (∀ ξ ∈ Ω, ∀ a ∈ U, ∀ k : Fin n,
        φ (lamCoord k ξ) (muCoord k ξ) a (hBar ξ a) = 0) := by
  unfold AreStackelConjugate; exact Iff.rfl

/-- The invariant level submanifold $M_{a,b} = \{\xi : \varphi(\lambda_k, \mu_k, a, b) = 0,\;
k = 1, \dots, n\}$. -/
def invariantLeaf (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) : Set (Fin (n + n) → ℝ) :=
  {ξ | ∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a b = 0}
theorem invariantLeaf_def (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) :
    invariantLeaf φ a b =
      {ξ | ∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a b = 0} := by
  unfold invariantLeaf; rfl
@[simp, grind =] theorem mem_invariantLeaf_iff
    (φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) (ξ : Fin (n + n) → ℝ) :
    ξ ∈ invariantLeaf φ a b ↔ ∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a b = 0 := by
  unfold invariantLeaf; exact Iff.rfl

/-- Equivalence $M_{a,b} \cap \Omega = \{\xi \in \Omega : h(\xi, b) = a\}$ when the separation
relations uniquely determine $a$ at $\xi \in \Omega$. -/
theorem mem_invariantLeaf_iff_ham_eq
    {φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin (n + n) → ℝ)} {U V : Set (Fin n → ℝ)}
    (hconj : AreStackelConjugate φ h hBar Ω U V)
    {ξ : Fin (n + n) → ℝ} (hξ : ξ ∈ Ω) {a b : Fin n → ℝ} (hb : b ∈ V)
    (huniq : ∀ a₁ a₂ : Fin n → ℝ,
      (∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a₁ b = 0) →
      (∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a₂ b = 0) → a₁ = a₂) :
    ξ ∈ invariantLeaf φ a b ↔ h ξ b = a := by
  constructor
  · intro hmem
    exact huniq (h ξ b) a (hconj.1 ξ hξ b hb) ((mem_invariantLeaf_iff φ a b ξ).mp hmem)
  · intro heq
    rw [mem_invariantLeaf_iff, ← heq]
    exact hconj.1 ξ hξ b hb

/-- Equivalence $M_{a,b} \cap \Omega = \{\xi \in \Omega : \bar{h}(\xi, a) = b\}$ when the
separation relations uniquely determine $b$ at $\xi \in \Omega$. -/
theorem mem_invariantLeaf_iff_hamBar_eq
    {φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin (n + n) → ℝ)} {U V : Set (Fin n → ℝ)}
    (hconj : AreStackelConjugate φ h hBar Ω U V)
    {ξ : Fin (n + n) → ℝ} (hξ : ξ ∈ Ω) {a b : Fin n → ℝ} (ha : a ∈ U)
    (huniq : ∀ b₁ b₂ : Fin n → ℝ,
      (∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a b₁ = 0) →
      (∀ k : Fin n, φ (lamCoord k ξ) (muCoord k ξ) a b₂ = 0) → b₁ = b₂) :
    ξ ∈ invariantLeaf φ a b ↔ hBar ξ a = b := by
  constructor
  · intro hmem
    exact huniq (hBar ξ a) b (hconj.2 ξ hξ a ha) ((mem_invariantLeaf_iff φ a b ξ).mp hmem)
  · intro heq
    rw [mem_invariantLeaf_iff, ← heq]
    exact hconj.2 ξ hξ a ha

end StackelConjugateDefs

/-! ### Stäckel matrix and Theorem 5 -/

section StackelTheorem5

variable {n : ℕ}

/-- The $n \times n$ Stäckel transform matrix
$A_{ij}(\xi, b) = -\partial h_i(\xi, b) / \partial b_j$. -/
noncomputable def stackelMatrix
    (h : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -partialDeriv j (fun b' ↦ h ξ b' i) b
theorem stackelMatrix_def
    (h : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) :
    stackelMatrix h ξ b = Matrix.of fun i j ↦ -partialDeriv j (fun b' ↦ h ξ b' i) b := by
  unfold stackelMatrix; rfl
@[simp, grind =] theorem stackelMatrix_apply
    (h : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (i j : Fin n) :
    stackelMatrix h ξ b i j = -partialDeriv j (fun b' ↦ h ξ b' i) b := by
  unfold stackelMatrix; rfl

private lemma partialDeriv_comp_four {d : ℕ}
    {φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {u v : (Fin d → ℝ) → ℝ} {α β : (Fin d → ℝ) → Fin n → ℝ} {x : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (u x, v x, α x, β x))
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (p : Fin d) :
    partialDeriv p (fun y ↦ φ (u y) (v y) (α y) (β y)) x =
      deriv (fun lam' ↦ φ lam' (v x) (α x) (β x)) (u x) * partialDeriv p u x +
      deriv (fun mu' ↦ φ (u x) mu' (α x) (β x)) (v x) * partialDeriv p v x +
      (∑ l : Fin n,
        partialDeriv l (fun a' ↦ φ (u x) (v x) a' (β x)) (α x) *
          partialDeriv p (fun y ↦ α y l) x) +
      (∑ j : Fin n,
        partialDeriv j (fun b' ↦ φ (u x) (v x) (α x) b') (β x) *
          partialDeriv p (fun y ↦ β y j) x) := by
  let g : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun q ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2
  let ψ : (Fin d → ℝ) → ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
    fun y ↦ (u y, v y, α y, β y)
  have hψ : DifferentiableAt ℝ ψ x := hu.prodMk (hv.prodMk (hα.prodMk hβ))
  let L : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := fderiv ℝ g (ψ x)
  let ep : Fin d → ℝ := Pi.single p 1
  have hcomp : partialDeriv p (g ∘ ψ) x =
      L (fderiv ℝ u x ep, fderiv ℝ v x ep, fderiv ℝ α x ep, fderiv ℝ β x ep) := by
    rw [partialDeriv_apply, fderiv_comp x hφ hψ, ContinuousLinearMap.comp_apply]
    have hψ' := congrArg (fun M ↦ M ep)
      (hu.hasFDerivAt.prodMk (hv.hasFDerivAt.prodMk (hα.hasFDerivAt.prodMk hβ.hasFDerivAt))).fderiv
    simp only [ContinuousLinearMap.prod_apply] at hψ'
    rw [hψ']
  have hsplit : (fderiv ℝ u x ep, fderiv ℝ v x ep, fderiv ℝ α x ep, fderiv ℝ β x ep) =
      (fderiv ℝ u x ep, 0, 0, 0) + (0, fderiv ℝ v x ep, 0, 0) +
      (0, 0, fderiv ℝ α x ep, 0) + (0, 0, 0, fderiv ℝ β x ep) := by
    ext <;> simp
  have hL1 : L (fderiv ℝ u x ep, 0, 0, 0) =
      deriv (fun lam' ↦ φ lam' (v x) (α x) (β x)) (u x) * partialDeriv p u x := by
    have hinj : HasFDerivAt (fun lam' : ℝ ↦ (lam', v x, α x, β x))
        ((ContinuousLinearMap.id ℝ ℝ).prod
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] (Fin n → ℝ)).prod (0 : ℝ →L[ℝ] (Fin n → ℝ)))))
        (u x) :=
      (hasFDerivAt_id (u x)).prodMk ((hasFDerivAt_const (v x) (u x)).prodMk
        ((hasFDerivAt_const (α x) (u x)).prodMk (hasFDerivAt_const (β x) (u x))))
    have hd := (hφ.hasFDerivAt.comp (u x) hinj).hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] at hd
    have hscale : (fderiv ℝ u x ep, (0 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) =
        fderiv ℝ u x ep • ((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) := by
      ext <;> simp
    change L (fderiv ℝ u x ep, 0, 0, 0) = _
    rw [hscale, map_smul, smul_eq_mul, ← hd, mul_comm, partialDeriv_apply]
  have hL2 : L (0, fderiv ℝ v x ep, 0, 0) =
      deriv (fun mu' ↦ φ (u x) mu' (α x) (β x)) (v x) * partialDeriv p v x := by
    have hinj : HasFDerivAt (fun mu' : ℝ ↦ (u x, mu', α x, β x))
        ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod
          ((0 : ℝ →L[ℝ] (Fin n → ℝ)).prod (0 : ℝ →L[ℝ] (Fin n → ℝ)))))
        (v x) :=
      (hasFDerivAt_const (u x) (v x)).prodMk ((hasFDerivAt_id (v x)).prodMk
        ((hasFDerivAt_const (α x) (v x)).prodMk (hasFDerivAt_const (β x) (v x))))
    have hd := (hφ.hasFDerivAt.comp (v x) hinj).hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] at hd
    have hscale : ((0 : ℝ), fderiv ℝ v x ep, (0 : Fin n → ℝ), (0 : Fin n → ℝ)) =
        fderiv ℝ v x ep • ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) := by
      ext <;> simp
    change L (0, fderiv ℝ v x ep, 0, 0) = _
    rw [hscale, map_smul, smul_eq_mul, ← hd, mul_comm, partialDeriv_apply]
  have hvec_pi : ∀ (γ : (Fin d → ℝ) → Fin n → ℝ) (hγ : DifferentiableAt ℝ γ x),
      fderiv ℝ γ x ep = ∑ l : Fin n, partialDeriv p (fun y ↦ γ y l) x • Pi.single l (1 : ℝ) := by
    intro γ hγ
    ext l
    have hcoord := congrArg (fun M ↦ M ep)
      ((hasFDerivAt_apply (𝕜 := ℝ) l (γ x)).comp x hγ.hasFDerivAt).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] at hcoord
    rw [Finset.sum_apply, ← hcoord, ← partialDeriv_apply]
    simp [Pi.single_apply]
  have hL3 : L (0, 0, fderiv ℝ α x ep, 0) =
      ∑ l : Fin n, partialDeriv l (fun a' ↦ φ (u x) (v x) a' (β x)) (α x) *
        partialDeriv p (fun y ↦ α y l) x := by
    let emb : (Fin n → ℝ) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
      (0 : (Fin n → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))))
    have hinj : HasFDerivAt (fun a' : Fin n → ℝ ↦ (u x, v x, a', β x)) emb (α x) :=
      (hasFDerivAt_const (u x) (α x)).prodMk ((hasFDerivAt_const (v x) (α x)).prodMk
        ((hasFDerivAt_id (α x)).prodMk (hasFDerivAt_const (β x) (α x))))
    have hf' := (hφ.hasFDerivAt.comp (α x) hinj).fderiv
    have harg : (0, 0, fderiv ℝ α x ep, 0) =
        ∑ l : Fin n, partialDeriv p (fun y ↦ α y l) x • emb (Pi.single l (1 : ℝ)) := by
      rw [hvec_pi α hα]
      ext <;> simp [emb, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    rw [harg, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, emb,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, partialDeriv_apply] using
      (congrArg (fun M ↦ M (Pi.single l (1 : ℝ))) hf').symm
  have hL4 : L (0, 0, 0, fderiv ℝ β x ep) =
      ∑ j : Fin n, partialDeriv j (fun b' ↦ φ (u x) (v x) (α x) b') (β x) *
        partialDeriv p (fun y ↦ β y j) x := by
    let emb : (Fin n → ℝ) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
      (0 : (Fin n → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))))
    have hinj : HasFDerivAt (fun b' : Fin n → ℝ ↦ (u x, v x, α x, b')) emb (β x) :=
      (hasFDerivAt_const (u x) (β x)).prodMk ((hasFDerivAt_const (v x) (β x)).prodMk
        ((hasFDerivAt_const (α x) (β x)).prodMk (hasFDerivAt_id (β x))))
    have hf' := (hφ.hasFDerivAt.comp (β x) hinj).fderiv
    have harg : (0, 0, 0, fderiv ℝ β x ep) =
        ∑ j : Fin n, partialDeriv p (fun y ↦ β y j) x • emb (Pi.single j (1 : ℝ)) := by
      rw [hvec_pi β hβ]
      ext <;> simp [emb, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    rw [harg, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, emb,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, partialDeriv_apply] using
      (congrArg (fun M ↦ M (Pi.single j (1 : ℝ))) hf').symm
  change partialDeriv p (g ∘ ψ) x = _
  rw [hcomp, hsplit, map_add, map_add, map_add, hL1, hL2, hL3, hL4]

/-- Theorem 5 (`\label{6.7}`, differential part $dh = A \, d\bar{h}$): for Stäckel conjugate
Hamiltonians $h, \bar{h}$ on an invariant leaf $M_{a,b} \cap \Omega$ where $h(\xi, b) = a$,
$\bar{h}(\xi, a) = b$, and $(\partial \varphi_k / \partial a_l)$ is nonsingular, the exterior
derivatives satisfy $\partial_{\xi_p} h_i(\xi, b) = \sum_j A_{ij}(\xi, b)\,
\partial_{\xi_p} \bar{h}_j(\xi, a)$. -/
theorem stackelTransform_grad
    {φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin (n + n) → ℝ)} {U V : Set (Fin n → ℝ)}
    (hconj : AreStackelConjugate φ h hBar Ω U V)
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hΩ : Ω ∈ 𝓝 ξ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hha : h ξ b = a) (hhBarb : hBar ξ a = b)
    (hφ : ∀ k : Fin n, DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (lamCoord k ξ, muCoord k ξ, a, b))
    (hh_ξ : DifferentiableAt ℝ (fun ξ' ↦ h ξ' b) ξ)
    (hh_b : DifferentiableAt ℝ (fun b' ↦ h ξ b') b)
    (hhBar_ξ : DifferentiableAt ℝ (fun ξ' ↦ hBar ξ' a) ξ)
    (hJa : IsUnit (Matrix.of fun k l : Fin n ↦
      partialDeriv l (fun a' ↦ φ (lamCoord k ξ) (muCoord k ξ) a' b) a).det)
    (i : Fin n) (p : Fin (n + n)) :
    partialDeriv p (fun ξ' ↦ h ξ' b i) ξ =
      ∑ j : Fin n, stackelMatrix h ξ b i j * partialDeriv p (fun ξ' ↦ hBar ξ' a j) ξ := by
  let Ja : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦
    partialDeriv l (fun a' ↦ φ (lamCoord k ξ) (muCoord k ξ) a' b) a
  let Jb : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦
    partialDeriv j (fun b' ↦ φ (lamCoord k ξ) (muCoord k ξ) a b') b
  let A : Matrix (Fin n) (Fin n) ℝ := stackelMatrix h ξ b
  have hJb_eq : Ja * A = Jb := by
    ext k j
    rw [Matrix.mul_apply]
    have hev : (fun b' ↦ φ (lamCoord k ξ) (muCoord k ξ) (h ξ b') b') =ᶠ[𝓝 b]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hV fun b' hb' ↦ hconj.1 ξ (mem_of_mem_nhds hΩ) b' hb' k
    have hpd0 : partialDeriv j (fun b' ↦ φ (lamCoord k ξ) (muCoord k ξ) (h ξ b') b') b = 0 := by
      rw [partialDeriv_congr_eventuallyEq j hev, partialDeriv_const]
    have hφb : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (lamCoord k ξ, muCoord k ξ, h ξ b, b) := by
      simpa only [hha] using hφ k
    have hchain := partialDeriv_comp_four
      (φ := φ) (u := fun _ ↦ lamCoord k ξ) (v := fun _ ↦ muCoord k ξ)
      (α := fun b' ↦ h ξ b') (β := fun b' ↦ b')
      hφb (differentiableAt_const _) (differentiableAt_const _) hh_b
      (differentiableAt_id (𝕜 := ℝ)) j
    rw [hpd0] at hchain
    simp only [hha, partialDeriv_const, mul_zero, zero_add, partialDeriv_coord, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hchain
    change ∑ l : Fin n, partialDeriv l (fun a' ↦ φ (lamCoord k ξ) (muCoord k ξ) a' b) a *
      (-partialDeriv j (fun b' ↦ h ξ b' l) b) =
      partialDeriv j (fun b' ↦ φ (lamCoord k ξ) (muCoord k ξ) a b') b
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  let dhVec : Fin n → ℝ := fun l ↦ partialDeriv p (fun ξ' ↦ h ξ' b l) ξ
  let dhBarVec : Fin n → ℝ := fun j ↦ partialDeriv p (fun ξ' ↦ hBar ξ' a j) ξ
  have hdiff_eq : Ja.mulVec dhVec = Ja.mulVec (A.mulVec dhBarVec) := by
    ext k
    have hlam : DifferentiableAt ℝ (fun ξ' ↦ lamCoord k ξ') ξ := by
      rw [lamCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inl k)) ξ
    have hmu : DifferentiableAt ℝ (fun ξ' ↦ muCoord k ξ') ξ := by
      rw [muCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inr k)) ξ
    have hev1 : (fun ξ' ↦ φ (lamCoord k ξ') (muCoord k ξ') (h ξ' b) b) =ᶠ[𝓝 ξ]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hΩ fun ξ' hξ' ↦ hconj.1 ξ' hξ' b (mem_of_mem_nhds hV) k
    have hpd1 : partialDeriv p (fun ξ' ↦ φ (lamCoord k ξ') (muCoord k ξ') (h ξ' b) b) ξ = 0 := by
      rw [partialDeriv_congr_eventuallyEq p hev1, partialDeriv_const]
    have hφ1 : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (lamCoord k ξ, muCoord k ξ, h ξ b, b) := by
      simpa only [hha] using hφ k
    have hc1 := partialDeriv_comp_four hφ1 hlam hmu hh_ξ (differentiableAt_const b) p
    rw [hpd1] at hc1
    simp only [hha, partialDeriv_const, mul_zero, Finset.sum_const_zero, add_zero] at hc1
    have hev2 : (fun ξ' ↦ φ (lamCoord k ξ') (muCoord k ξ') a (hBar ξ' a)) =ᶠ[𝓝 ξ]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hΩ fun ξ' hξ' ↦ hconj.2 ξ' hξ' a (mem_of_mem_nhds hU) k
    have hpd2 :
        partialDeriv p (fun ξ' ↦ φ (lamCoord k ξ') (muCoord k ξ') a (hBar ξ' a)) ξ = 0 := by
      rw [partialDeriv_congr_eventuallyEq p hev2, partialDeriv_const]
    have hφ2 : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (lamCoord k ξ, muCoord k ξ, a, hBar ξ a) := by
      simpa only [hhBarb] using hφ k
    have hc2 := partialDeriv_comp_four hφ2 hlam hmu (differentiableAt_const a) hhBar_ξ p
    rw [hpd2] at hc2
    simp only [hhBarb, partialDeriv_const, mul_zero, Finset.sum_const_zero, add_zero] at hc2
    rw [Matrix.mulVec_mulVec dhBarVec Ja A, hJb_eq]
    simp only [Matrix.mulVec, dotProduct, Ja, Jb, Matrix.of_apply, dhVec, dhBarVec]
    linarith
  exact congrFun (mulVec_eq_of_isUnit_det hJa hdiff_eq) i

/-- Theorem 5 (`\label{6.7}`, vector-field part $X = A \, \bar{X}$): on $M_{a,b} \cap \Omega$,
$X_i(\xi) = \sum_{j=1}^n A_{ij}(\xi, b)\, \bar{X}_j(\xi)$. -/
theorem stackelTransform_hamiltonianVec
    {φ : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin (n + n) → ℝ)} {U V : Set (Fin n → ℝ)}
    (hconj : AreStackelConjugate φ h hBar Ω U V)
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hΩ : Ω ∈ 𝓝 ξ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hha : h ξ b = a) (hhBarb : hBar ξ a = b)
    (hφ : ∀ k : Fin n, DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (lamCoord k ξ, muCoord k ξ, a, b))
    (hh_ξ : DifferentiableAt ℝ (fun ξ' ↦ h ξ' b) ξ)
    (hh_b : DifferentiableAt ℝ (fun b' ↦ h ξ b') b)
    (hhBar_ξ : DifferentiableAt ℝ (fun ξ' ↦ hBar ξ' a) ξ)
    (hJa : IsUnit (Matrix.of fun k l : Fin n ↦
      partialDeriv l (fun a' ↦ φ (lamCoord k ξ) (muCoord k ξ) a' b) a).det)
    (i : Fin n) :
    canonicalHamiltonianVec n (fun ξ' ↦ h ξ' b i) ξ =
      ∑ j : Fin n, stackelMatrix h ξ b i j •
        canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) ξ := by
  ext q
  rw [Finset.sum_apply, canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    Matrix.mulVec, dotProduct]
  have hgrad : ∀ p : Fin (n + n),
      grad (fun ξ' ↦ h ξ' b i) ξ p =
        ∑ j : Fin n, stackelMatrix h ξ b i j * grad (fun ξ' ↦ hBar ξ' a j) ξ p := fun p ↦
    stackelTransform_grad hconj hΩ hU hV hha hhBarb hφ hh_ξ hh_b hhBar_ξ hJa i p
  simp_rw [hgrad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, canonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_smul_inv_eq {m d : ℕ} {AInv A : Matrix (Fin m) (Fin m) ℝ}
    (hmul : AInv * A = 1) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    (∑ j : Fin m, AInv i j • ∑ k : Fin m, A j k • v k) = v i := by
  ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hentry : ∀ k : Fin m,
      (∑ j : Fin m, AInv i j * (A j k * v k q)) = (if i = k then 1 else 0) * v k q := by
    intro k
    have hik := congrFun (congrFun hmul i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at hik
    calc ∑ j : Fin m, AInv i j * (A j k * v k q)
        = (∑ j : Fin m, AInv i j * A j k) * v k q := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (if i = k then 1 else 0) * v k q := by rw [hik]
  simp_rw [hentry, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Inverse Stäckel matrix identity: when $\bar{h}(\xi, h(\xi, b')) = b'$ near
$b$ with $h(\xi, b) = a$, the matrix $(A^{-1})_{ij} = -\partial \bar{h}_i(\xi, a) / \partial a_j$
satisfies `stackelMatrix hBar ξ a * stackelMatrix h ξ b = 1`. -/
theorem stackelMatrix_mul_inv
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hha : h ξ b = a)
    (hinv : (fun b' ↦ hBar ξ (h ξ b')) =ᶠ[𝓝 b] id)
    (hh_b : DifferentiableAt ℝ (fun b' ↦ h ξ b') b)
    (hhBar_a : DifferentiableAt ℝ (fun a' ↦ hBar ξ a') a) :
    stackelMatrix hBar ξ a * stackelMatrix h ξ b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hev : (fun b' ↦ hBar ξ (h ξ b') i) =ᶠ[𝓝 b] fun b' ↦ b' i :=
    hinv.mono fun b' hb' ↦ congrFun hb' i
  have hcomp : partialDeriv j (fun b' ↦ hBar ξ (h ξ b') i) b =
      ∑ k : Fin n, partialDeriv k (fun a' ↦ hBar ξ a' i) a *
        partialDeriv j (fun b' ↦ h ξ b' k) b := by
    have hhBar_ai : DifferentiableAt ℝ (fun a' ↦ hBar ξ a' i) (h ξ b) := by
      rw [hha]; exact differentiableAt_pi.mp hhBar_a i
    simpa only [Function.comp_def, hha] using partialDeriv_comp_vec hhBar_ai hh_b j
  rw [partialDeriv_congr_eventuallyEq j hev, partialDeriv_coord j i b, eq_comm] at hcomp
  calc ∑ k : Fin n, stackelMatrix hBar ξ a i k * stackelMatrix h ξ b k j
      = ∑ k : Fin n, partialDeriv k (fun a' ↦ hBar ξ a' i) a *
          partialDeriv j (fun b' ↦ h ξ b' k) b :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [stackelMatrix_apply, neg_mul_neg]
    _ = if i = j then 1 else 0 := by simpa only [eq_comm] using hcomp.symm

/-- Inverse gradient relation $d\bar{h} = A^{-1} dh$. -/
theorem stackelTransform_grad_inv
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hha : h ξ b = a)
    (hinv : (fun b' ↦ hBar ξ (h ξ b')) =ᶠ[𝓝 b] id)
    (hh_b : DifferentiableAt ℝ (fun b' ↦ h ξ b') b)
    (hhBar_a : DifferentiableAt ℝ (fun a' ↦ hBar ξ a') a)
    (p : Fin (n + n))
    (hgrad : ∀ l : Fin n, partialDeriv p (fun ξ' ↦ h ξ' b l) ξ =
      ∑ j : Fin n, stackelMatrix h ξ b l j * partialDeriv p (fun ξ' ↦ hBar ξ' a j) ξ)
    (i : Fin n) :
    partialDeriv p (fun ξ' ↦ hBar ξ' a i) ξ =
      ∑ j : Fin n, stackelMatrix hBar ξ a i j * partialDeriv p (fun ξ' ↦ h ξ' b j) ξ := by
  have hmul := stackelMatrix_mul_inv hha hinv hh_b hhBar_a
  let v : Fin n → ℝ := fun j ↦ partialDeriv p (fun ξ' ↦ hBar ξ' a j) ξ
  let w : Fin n → ℝ := fun l ↦ partialDeriv p (fun ξ' ↦ h ξ' b l) ξ
  have hw : w = (stackelMatrix h ξ b).mulVec v := funext fun l ↦ hgrad l
  have hv : v = (stackelMatrix hBar ξ a).mulVec w := by
    rw [hw, Matrix.mulVec_mulVec v, hmul, Matrix.one_mulVec]
  exact congrFun hv i

/-- Inverse Hamiltonian vector-field relation $\bar{X} = A^{-1} X$. -/
theorem stackelTransform_hamiltonianVec_inv
    {h hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hha : h ξ b = a)
    (hinv : (fun b' ↦ hBar ξ (h ξ b')) =ᶠ[𝓝 b] id)
    (hh_b : DifferentiableAt ℝ (fun b' ↦ h ξ b') b)
    (hhBar_a : DifferentiableAt ℝ (fun a' ↦ hBar ξ a') a)
    (hX : ∀ l : Fin n, canonicalHamiltonianVec n (fun ξ' ↦ h ξ' b l) ξ =
      ∑ j : Fin n, stackelMatrix h ξ b l j •
        canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) ξ)
    (i : Fin n) :
    canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a i) ξ =
      ∑ j : Fin n, stackelMatrix hBar ξ a i j •
        canonicalHamiltonianVec n (fun ξ' ↦ h ξ' b j) ξ := by
  simp_rw [hX]
  exact (sum_smul_inv_eq (stackelMatrix_mul_inv hha hinv hh_b hhBar_a)
    (fun k ↦ canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a k) ξ) i).symm

end StackelTheorem5

/-! ### Definition 2 and multi-time reciprocal transformation -/

section ReciprocalTransform

variable {n : ℕ}

/-- Definition 2: a multi-time change $t \mapsto \bar{t}(t)$ satisfies the
reciprocal transformation relation $d\bar{t} = A^T dt$ along $\xi(t)$ if
$\partial \bar{t}_j / \partial t_i (t) = A(\xi(t))_{ij}$ for all $i, j \in \text{Fin } n$. -/
def IsReciprocalTimeChange
    (A : (Fin (n + n) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin (n + n) → ℝ)
    (tBar : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, partialDeriv i (fun s ↦ tBar s j) t = A (ξ t) i j
theorem isReciprocalTimeChange_def
    (A : (Fin (n + n) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin (n + n) → ℝ)
    (tBar : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ) :
    IsReciprocalTimeChange A ξ tBar t =
      (∀ i j : Fin n, partialDeriv i (fun s ↦ tBar s j) t = A (ξ t) i j) := by
  unfold IsReciprocalTimeChange; rfl
@[simp, grind =] theorem isReciprocalTimeChange_iff
    (A : (Fin (n + n) → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → Fin (n + n) → ℝ)
    (tBar : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ) :
    IsReciprocalTimeChange A ξ tBar t ↔
      ∀ i j : Fin n, partialDeriv i (fun s ↦ tBar s j) t = A (ξ t) i j := by
  unfold IsReciprocalTimeChange; exact Iff.rfl

/-- Multi-time reciprocal transformation theorem: if $\xi(t)$ solves the multi-time
evolution $\partial_{t_i} \xi = X_i(\xi)$ where $X_i = \sum_j A_{ij} \bar{X}_j$ with $\det A$
invertible, and $\bar{\xi}(\bar{t}(t)) = \xi(t)$ near $t$ under a reciprocal time change
$d\bar{t} = A^T dt$, then $\bar{\xi}$ solves $\partial_{\bar{t}_j} \bar{\xi} = \bar{X}_j(\bar{\xi})$
at $\bar{t}(t)$. -/
theorem reciprocal_transform_solutions
    {A : (Fin (n + n) → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {X XBar : Fin n → (Fin (n + n) → ℝ) → Fin (n + n) → ℝ}
    {ξ ξBar : (Fin n → ℝ) → Fin (n + n) → ℝ}
    {tBar : (Fin n → ℝ) → Fin n → ℝ} {t : Fin n → ℝ}
    (hsol : ∀ i : Fin n, ∀ p : Fin (n + n), partialDeriv i (fun s ↦ ξ s p) t = X i (ξ t) p)
    (hrec : IsReciprocalTimeChange A ξ tBar t)
    (hlink : ∀ i : Fin n, X i (ξ t) = ∑ j : Fin n, A (ξ t) i j • XBar j (ξ t))
    (hconj : (fun s ↦ ξBar (tBar s)) =ᶠ[𝓝 t] ξ)
    (htBar : DifferentiableAt ℝ tBar t)
    (hξBar : DifferentiableAt ℝ ξBar (tBar t))
    (hdet : IsUnit (A (ξ t)).det)
    (j : Fin n) (p : Fin (n + n)) :
    partialDeriv j (fun sBar ↦ ξBar sBar p) (tBar t) = XBar j (ξBar (tBar t)) p := by
  have hξ_eq : ξBar (tBar t) = ξ t := hconj.eq_of_nhds
  let lhs : Fin n → ℝ := fun k ↦ partialDeriv k (fun sBar ↦ ξBar sBar p) (tBar t)
  let rhs : Fin n → ℝ := fun k ↦ XBar k (ξBar (tBar t)) p
  have hmul_eq : (A (ξ t)).mulVec lhs = (A (ξ t)).mulVec rhs := by
    ext i
    have hev : (fun s ↦ ξBar (tBar s) p) =ᶠ[𝓝 t] fun s ↦ ξ s p :=
      hconj.mono fun s hs ↦ congrFun hs p
    have hcomp : partialDeriv i (fun s ↦ ξBar (tBar s) p) t =
        ∑ k : Fin n, partialDeriv k (fun sBar ↦ ξBar sBar p) (tBar t) *
          partialDeriv i (fun s ↦ tBar s k) t :=
      partialDeriv_comp_vec (differentiableAt_pi.mp hξBar p) htBar i
    rw [partialDeriv_congr_eventuallyEq i hev, hsol i p] at hcomp
    have hXi : X i (ξ t) p = ∑ k : Fin n, A (ξ t) i k * XBar k (ξ t) p := by
      rw [hlink i, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul]
    rw [hXi] at hcomp
    simp only [Matrix.mulVec, dotProduct, lhs, rhs, hξ_eq]
    calc ∑ k : Fin n, A (ξ t) i k * partialDeriv k (fun sBar ↦ ξBar sBar p) (tBar t)
        = ∑ k : Fin n, partialDeriv k (fun sBar ↦ ξBar sBar p) (tBar t) *
            partialDeriv i (fun s ↦ tBar s k) t :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hrec i k]; ring
      _ = ∑ k : Fin n, A (ξ t) i k * XBar k (ξ t) p := hcomp.symm
  exact congrFun (mulVec_eq_of_isUnit_det hdet hmul_eq) j

end ReciprocalTransform

/-! ### Affine and hyperelliptic Stäckel specialization (`\label{6.8a}`–`\label{5a}`, Remark 1) -/

section AffineAndHyperelliptic

variable {n : ℕ}

/-- Affine parameter-dependent Hamiltonians
$h_k(\xi, b) = H_k(\xi) + \sum_{j=1}^n H_k^{(j)}(\xi) b_j$. -/
def affineHamiltonian
    (H : (Fin (n + n) → ℝ) → Fin n → ℝ)
    (H1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) : ℝ :=
  H ξ k + ∑ j : Fin n, H1 ξ k j * b j
theorem affineHamiltonian_def
    (H : (Fin (n + n) → ℝ) → Fin n → ℝ)
    (H1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    affineHamiltonian H H1 ξ b k = H ξ k + ∑ j : Fin n, H1 ξ k j * b j := by
  unfold affineHamiltonian; rfl
@[simp, grind =] theorem affineHamiltonian_apply
    (H : (Fin (n + n) → ℝ) → Fin n → ℝ)
    (H1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    affineHamiltonian H H1 ξ b k = H ξ k + ∑ j : Fin n, H1 ξ k j * b j := by
  unfold affineHamiltonian; rfl

private lemma differentiableAt_affineHamiltonian
    (H : (Fin (n + n) → ℝ) → Fin n → ℝ)
    (H1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) :
    DifferentiableAt ℝ (fun b' ↦ affineHamiltonian H H1 ξ b') b := by
  rw [differentiableAt_pi]
  intro k
  simp only [affineHamiltonian_apply]
  fun_prop

/-- For affine Hamiltonians, the Stäckel matrix is $A_{ij}(\xi) = -H_i^{(j)}(\xi)$,
independent of $b$. -/
theorem stackelMatrix_affineHamiltonian
    (H : (Fin (n + n) → ℝ) → Fin n → ℝ)
    (H1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (i j : Fin n) :
    stackelMatrix (affineHamiltonian H H1) ξ b i j = -H1 ξ i j := by
  rw [stackelMatrix_apply]
  have hsum : partialDeriv j (fun b' ↦ H ξ i + ∑ l : Fin n, H1 ξ i l * b' l) b = H1 ξ i j := by
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun b' : Fin n → ℝ ↦ H1 ξ i l * b' l) b := fun l _ ↦ by fun_prop
    rw [partialDeriv_add j (by fun_prop) (by fun_prop),
      partialDeriv_const, zero_add, partialDeriv_finset_sum Finset.univ j hterm]
    simp only [partialDeriv_const_mul, partialDeriv_coord, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [affineHamiltonian_apply, hsum]

private lemma stackelMatrix_affineHamiltonian_mul_inv
    {H HBar : (Fin (n + n) → ℝ) → Fin n → ℝ}
    {H1 HBar1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ}
    {ξ : Fin (n + n) → ℝ}
    (hinv : ∀ b : Fin n → ℝ,
      affineHamiltonian HBar HBar1 ξ (affineHamiltonian H H1 ξ b) = b) :
    stackelMatrix (affineHamiltonian HBar HBar1) ξ 0 *
      stackelMatrix (affineHamiltonian H H1) ξ 0 = 1 := by
  have hmul :
      stackelMatrix (affineHamiltonian HBar HBar1) ξ (H ξ) *
        stackelMatrix (affineHamiltonian H H1) ξ 0 = 1 :=
    stackelMatrix_mul_inv (b := 0) (a := H ξ)
      (by ext k; simp [affineHamiltonian_apply])
      (Filter.Eventually.of_forall hinv)
      (differentiableAt_affineHamiltonian H H1 ξ 0)
      (differentiableAt_affineHamiltonian HBar HBar1 ξ (H ξ))
  have hbar_eq :
      stackelMatrix (affineHamiltonian HBar HBar1) ξ (H ξ) =
        stackelMatrix (affineHamiltonian HBar HBar1) ξ 0 := by
    ext i j; simp only [stackelMatrix_affineHamiltonian]
  rwa [hbar_eq] at hmul

/-- Parameter-independent Stäckel relation $H(\xi) = A(\xi) \bar{H}(\xi)$ at $\xi$:
if $\bar{h}(\xi, h(\xi, b)) = b$ identically in $b$, then $H(\xi) = A(\xi) \bar{H}(\xi)$. -/
theorem affineHamiltonian_zero
    {H HBar : (Fin (n + n) → ℝ) → Fin n → ℝ}
    {H1 HBar1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ}
    (ξ : Fin (n + n) → ℝ)
    (hinv : ∀ b : Fin n → ℝ,
      affineHamiltonian HBar HBar1 ξ (affineHamiltonian H H1 ξ b) = b) :
    H ξ = (stackelMatrix (affineHamiltonian H H1) ξ 0).mulVec (HBar ξ) := by
  have hmul := stackelMatrix_affineHamiltonian_mul_inv hinv
  have hcomm :
      stackelMatrix (affineHamiltonian H H1) ξ 0 *
        stackelMatrix (affineHamiltonian HBar HBar1) ξ 0 = 1 :=
    mul_eq_one_comm.mp hmul
  have h0 := hinv 0
  have hbarH :
      HBar ξ = (stackelMatrix (affineHamiltonian HBar HBar1) ξ 0).mulVec (H ξ) := by
    ext k
    have hk := congrFun h0 k
    simp only [affineHamiltonian_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      at hk
    simp only [Matrix.mulVec, dotProduct, stackelMatrix_affineHamiltonian, neg_mul,
      Finset.sum_neg_distrib]
    linarith
  rw [hbarH, Matrix.mulVec_mulVec (H ξ), hcomm, Matrix.one_mulVec]

/-- Explicit matrix relation $h(\xi, b) = A(\xi)(\bar{H}(\xi) - b)$ for affine Stäckel
conjugate Hamiltonians. -/
theorem affineHamiltonian_eq_mulVec
    {H HBar : (Fin (n + n) → ℝ) → Fin n → ℝ}
    {H1 HBar1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ}
    (ξ : Fin (n + n) → ℝ)
    (hinv : ∀ b : Fin n → ℝ,
      affineHamiltonian HBar HBar1 ξ (affineHamiltonian H H1 ξ b) = b)
    (b : Fin n → ℝ) :
    affineHamiltonian H H1 ξ b =
      (stackelMatrix (affineHamiltonian H H1) ξ b).mulVec (HBar ξ - b) := by
  have h0 := affineHamiltonian_zero ξ hinv
  ext k
  have hk0 := congrFun h0 k
  simp only [affineHamiltonian_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
    stackelMatrix_affineHamiltonian, neg_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at hk0 ⊢
  linarith

/-- Dual explicit matrix relation $\bar{h}(\xi, a) = A(\xi)^{-1}(H(\xi) - a)$ for arbitrary
$a \in \mathbb{R}^n$. -/
theorem affineHamiltonian_dual_eq_mulVec
    {H HBar : (Fin (n + n) → ℝ) → Fin n → ℝ}
    {H1 HBar1 : (Fin (n + n) → ℝ) → Fin n → Fin n → ℝ}
    (ξ : Fin (n + n) → ℝ)
    (hinv : ∀ b : Fin n → ℝ,
      affineHamiltonian HBar HBar1 ξ (affineHamiltonian H H1 ξ b) = b)
    (a : Fin n → ℝ) :
    affineHamiltonian HBar HBar1 ξ a =
      (stackelMatrix (affineHamiltonian HBar HBar1) ξ a).mulVec (H ξ - a) := by
  let A : Matrix (Fin n) (Fin n) ℝ := stackelMatrix (affineHamiltonian H H1) ξ 0
  let AInv : Matrix (Fin n) (Fin n) ℝ := stackelMatrix (affineHamiltonian HBar HBar1) ξ 0
  have hmul : AInv * A = 1 := stackelMatrix_affineHamiltonian_mul_inv hinv
  have hcomm : A * AInv = 1 := mul_eq_one_comm.mp hmul
  let b : Fin n → ℝ := AInv.mulVec (H ξ - a)
  have hba : affineHamiltonian H H1 ξ b = a := by
    have hmulVec : A.mulVec b = H ξ - a := by
      rw [Matrix.mulVec_mulVec (H ξ - a) A AInv, hcomm, Matrix.one_mulVec]
    ext k
    have hk := congrFun hmulVec k
    simp only [affineHamiltonian_apply, Matrix.mulVec, dotProduct,
      stackelMatrix_affineHamiltonian, neg_mul, Finset.sum_neg_distrib, Pi.sub_apply, A] at hk ⊢
    linarith
  have hAInv_eq : stackelMatrix (affineHamiltonian HBar HBar1) ξ a = AInv := by
    ext i j; simp only [stackelMatrix_affineHamiltonian, AInv]
  conv_lhs => rw [← hba]
  rw [hinv b, hAInv_eq]

/-- Hyperelliptic $2n$-parameter separation curve:
$\sigma(\lambda) + \sum_{j=1}^n b_j \lambda^{\gamma_j} + \sum_{k=1}^n a_k \lambda^{n-k}
- \frac{1}{2} f(\lambda)\mu^2 = 0$. -/
noncomputable def hyperellipticBiparamCurve (σ f : ℝ → ℝ) (γ : Fin n → ℕ)
    (lam mu : ℝ) (a b : Fin n → ℝ) : ℝ :=
  σ lam + (∑ j : Fin n, b j * lam ^ γ j) + (∑ k : Fin n, a k * lam ^ (n - (k.1 + 1))) -
    (1 / 2 : ℝ) * f lam * mu ^ 2
theorem hyperellipticBiparamCurve_def (σ f : ℝ → ℝ) (γ : Fin n → ℕ)
    (lam mu : ℝ) (a b : Fin n → ℝ) :
    hyperellipticBiparamCurve σ f γ lam mu a b =
      σ lam + (∑ j : Fin n, b j * lam ^ γ j) + (∑ k : Fin n, a k * lam ^ (n - (k.1 + 1))) -
        (1 / 2 : ℝ) * f lam * mu ^ 2 := by
  unfold hyperellipticBiparamCurve; rfl
@[simp, grind =] theorem hyperellipticBiparamCurve_apply (σ f : ℝ → ℝ) (γ : Fin n → ℕ)
    (lam mu : ℝ) (a b : Fin n → ℝ) :
    hyperellipticBiparamCurve σ f γ lam mu a b =
      σ lam + (∑ j : Fin n, b j * lam ^ γ j) + (∑ k : Fin n, a k * lam ^ (n - (k.1 + 1))) -
        (1 / 2 : ℝ) * f lam * mu ^ 2 := by
  unfold hyperellipticBiparamCurve; rfl

/-- Equivalence between the Benenti-class separation curve with
$b = \bar{h}(\xi, a)$ and the dual separation curve. -/
theorem hyperellipticBiparamCurve_eq_dual (σ f : ℝ → ℝ) (γ : Fin n → ℕ)
    (hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (ξ : Fin (n + n) → ℝ) (lam mu : ℝ) (a : Fin n → ℝ) :
    hyperellipticBiparamCurve σ f γ lam mu a (hBar ξ a) = 0 ↔
      σ lam + (∑ j : Fin n, a j * lam ^ (n - (j.1 + 1))) +
        (∑ k : Fin n, hBar ξ a k * lam ^ γ k) = (1 / 2 : ℝ) * f lam * mu ^ 2 := by
  rw [hyperellipticBiparamCurve_apply, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- The $2n$-parameter Benenti-class Stäckel Hamiltonians solving `\label{6.9}`:
$h_k(\xi, b) = H_k(\xi) - \sum_{j=1}^n b_j \mathcal{V}_k^{(\gamma_j)}(\bm{\lambda})$,
built from `benentiHamiltonian` and `benentiElementaryPotential` in `IntegrableCurves`. -/
noncomputable def benentiBiparamHamiltonian (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) : ℝ :=
  benentiHamiltonian f σ k ξ -
    ∑ j : Fin n, b j * benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) k
theorem benentiBiparamHamiltonian_def (f σ : ℝ → ℝ) (γ : Fin n → ℕ) :
    benentiBiparamHamiltonian f σ γ = fun ξ b k ↦
      benentiHamiltonian f σ k ξ -
        ∑ j : Fin n, b j * benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) k := by
  unfold benentiBiparamHamiltonian; rfl
@[simp, grind =] theorem benentiBiparamHamiltonian_apply (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    benentiBiparamHamiltonian f σ γ ξ b k =
      benentiHamiltonian f σ k ξ -
        ∑ j : Fin n, b j * benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) k := by
  unfold benentiBiparamHamiltonian; rfl

/-- Identification of `benentiBiparamHamiltonian f σ γ ξ b k` with `benentiHamiltonian` for the
parameter-shifted potential $\sigma(\lambda) + \sum_{j=1}^n b_j \lambda^{\gamma_j}$. -/
theorem benentiBiparamHamiltonian_eq_benentiHamiltonian (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k : Fin n) :
    benentiBiparamHamiltonian f σ γ ξ b k =
      benentiHamiltonian f (fun t ↦ σ t + ∑ j : Fin n, b j * t ^ γ j) k ξ := by
  let lam := fun r ↦ lamCoord r ξ
  have hsign : (-1 : ℝ) ^ (k.1 + 2) = (-1 : ℝ) ^ k.1 := by
    rw [pow_add, neg_one_sq, mul_one]
  have hpot :
      benentiPotentialSigned (fun t ↦ σ t + ∑ j : Fin n, b j * t ^ γ j) lam k =
        benentiPotentialSigned σ lam k +
          ∑ j : Fin n, b j * benentiElementaryPotential lam (γ j) k := by
    simp only [benentiPotentialSigned_apply, benentiElementaryPotential_apply, hsign,
      div_eq_mul_inv, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [benentiBiparamHamiltonian_apply, benentiHamiltonian_apply, benentiHamiltonian_apply]
  dsimp only [lam] at hpot ⊢
  linarith

/-- Affine decomposition of `benentiBiparamHamiltonian`. -/
theorem benentiBiparamHamiltonian_eq_affineHamiltonian (f σ : ℝ → ℝ) (γ : Fin n → ℕ) :
    benentiBiparamHamiltonian f σ γ =
      affineHamiltonian (fun ξ k ↦ benentiHamiltonian f σ k ξ)
        (fun ξ k j ↦ -benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) k) := by
  ext ξ b k
  simp only [benentiBiparamHamiltonian_apply, affineHamiltonian_apply, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]

/-- The Benenti-class Hamiltonians `benentiBiparamHamiltonian f σ γ` identically
solve the $2n$-parameter hyperelliptic curve `\label{6.9}` whenever $\lambda_1, \dots, \lambda_n$
are distinct. -/
theorem benentiBiparamHamiltonian_solves_curve (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    {ξ : Fin (n + n) → ℝ} (hinj : Function.Injective (fun i ↦ lamCoord i ξ))
    (b : Fin n → ℝ) (s : Fin n) :
    hyperellipticBiparamCurve σ f γ (lamCoord s ξ) (muCoord s ξ)
      (benentiBiparamHamiltonian f σ γ ξ b) b = 0 := by
  have hsol := benentiHamiltonian_solves_curve f (fun t ↦ σ t + ∑ j : Fin n, b j * t ^ γ j) hinj s
  have hconv : (∑ k : Fin n,
      benentiHamiltonian f (fun t ↦ σ t + ∑ j : Fin n, b j * t ^ γ j) k ξ *
        lamCoord s ξ ^ (n - 1 - k.1)) =
      ∑ k : Fin n, benentiBiparamHamiltonian f σ γ ξ b k * lamCoord s ξ ^ (n - (k.1 + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← benentiBiparamHamiltonian_eq_benentiHamiltonian]
    congr 2; omega
  rw [hyperellipticBiparamCurve_apply, ← hconv]
  linarith

/-- Stäckel matrix entries for the Benenti-class Hamiltonians
`benentiBiparamHamiltonian f σ γ`:
$A_{kj}(\xi, b) = \mathcal{V}_k^{(\gamma_j)}(\bm{\lambda})$. -/
theorem stackelMatrix_benenti (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (ξ : Fin (n + n) → ℝ) (b : Fin n → ℝ) (k j : Fin n) :
    stackelMatrix (benentiBiparamHamiltonian f σ γ) ξ b k j =
      benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) k := by
  rw [benentiBiparamHamiltonian_eq_affineHamiltonian, stackelMatrix_affineHamiltonian, neg_neg]

private lemma differentiableAt_finset_prod_st {ξ : Fin (n + n) → ℝ}
    (S : Finset (Fin n)) (g : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (hg : ∀ j ∈ S, DifferentiableAt ℝ (g j) ξ) :
    DifferentiableAt ℝ (fun y ↦ ∏ j ∈ S, g j y) ξ := by
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact DifferentiableAt.mul (hg a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_benentiBiparamHamiltonian {f σ : ℝ → ℝ} (γ : Fin n → ℕ)
    {ξ : Fin (n + n) → ℝ} (hinj : Function.Injective (fun i ↦ lamCoord i ξ))
    (hf : ∀ i : Fin n, DifferentiableAt ℝ f (lamCoord i ξ))
    (hσ : ∀ i : Fin n, DifferentiableAt ℝ σ (lamCoord i ξ))
    (b : Fin n → ℝ) :
    DifferentiableAt ℝ (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b) ξ := by
  rw [differentiableAt_pi]
  intro k
  let σb : ℝ → ℝ := fun t ↦ σ t + ∑ j : Fin n, b j * t ^ γ j
  have hσb : ∀ i : Fin n, DifferentiableAt ℝ σb (lamCoord i ξ) := fun i ↦
    (hσ i).add (DifferentiableAt.fun_sum fun j _ ↦ by fun_prop)
  have hlam : ∀ i : Fin n, DifferentiableAt ℝ (lamCoord i) ξ := fun i ↦ by
    rw [lamCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inl i)) ξ
  have hmu : ∀ i : Fin n, DifferentiableAt ℝ (muCoord i) ξ := fun i ↦ by
    rw [muCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inr i)) ξ
  have hpes : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y ↦ partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i) ξ := fun i ↦ by
    simp_rw [partialElemSymm_def]
    exact DifferentiableAt.fun_sum fun _ _ ↦
      differentiableAt_finset_prod_st _ _ fun j _ ↦ hlam j
  have hv : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y ↦ (vandermondeProd (fun j ↦ lamCoord j y) i)⁻¹) ξ := fun i ↦ by
    have hv0 : DifferentiableAt ℝ (fun y ↦ vandermondeProd (fun j ↦ lamCoord j y) i) ξ := by
      simp_rw [vandermondeProd_def]
      exact differentiableAt_finset_prod_st _ _ fun j _ ↦ (hlam i).sub (hlam j)
    exact DifferentiableAt.fun_inv hv0 (vandermondeProd_ne_zero hinj i)
  have hfn : (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b k) = fun y ↦ (1 / 2) * ∑ i : Fin n,
      (-1 : ℝ) ^ k.1 * partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i *
        (f (lamCoord i y) / vandermondeProd (fun j ↦ lamCoord j y) i) * (muCoord i y) ^ 2 -
      (-1 : ℝ) ^ (k.1 + 2) * ∑ i : Fin n,
        partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i *
          (σb (lamCoord i y) / vandermondeProd (fun j ↦ lamCoord j y) i) := funext fun y ↦ by
    rw [benentiBiparamHamiltonian_eq_benentiHamiltonian, benentiHamiltonian_apply]
    dsimp only
    simp only [benentiKillingTensor_def, benentiMetric_def, benentiPotentialSigned_apply,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum, σb]
    congr 1; congr 1; funext i; ring
  rw [hfn]; simp_rw [div_eq_mul_inv]
  refine DifferentiableAt.sub
    (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _)
    (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _)
  · exact (DifferentiableAt.mul (DifferentiableAt.const_mul (hpes i) _)
      (DifferentiableAt.mul ((hf i).comp ξ (hlam i)) (hv i))).mul
      (by have := hmu i; fun_prop)
  · exact DifferentiableAt.mul (hpes i) (DifferentiableAt.mul ((hσb i).comp ξ (hlam i)) (hv i))

private lemma isUnit_hyperelliptic_paramJacobian_det (σ f : ℝ → ℝ) (γ : Fin n → ℕ)
    {ξ : Fin (n + n) → ℝ} (hinj : Function.Injective (fun i ↦ lamCoord i ξ))
    (a b : Fin n → ℝ) :
    IsUnit (Matrix.of fun k l : Fin n ↦
      partialDeriv l (fun a' ↦
        hyperellipticBiparamCurve σ f γ (lamCoord k ξ) (muCoord k ξ) a' b) a).det := by
  let Ja : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l : Fin n ↦
    partialDeriv l (fun a' ↦
      hyperellipticBiparamCurve σ f γ (lamCoord k ξ) (muCoord k ξ) a' b) a
  have hJa_entry : ∀ k l : Fin n, Ja k l = lamCoord k ξ ^ (n - 1 - l.1) := by
    intro k l
    simp only [Ja, Matrix.of_apply, hyperellipticBiparamCurve_def]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun a' : Fin n → ℝ ↦ a' j * lamCoord k ξ ^ (n - (j.1 + 1))) a :=
      fun j _ ↦ (differentiableAt_apply j a).mul (differentiableAt_const _)
    have hsub := partialDeriv_sub
      (f := fun a' : Fin n → ℝ ↦
        σ (lamCoord k ξ) + (∑ j : Fin n, b j * lamCoord k ξ ^ γ j) +
          ∑ j : Fin n, a' j * lamCoord k ξ ^ (n - (j.1 + 1)))
      (g := fun _ : Fin n → ℝ ↦ (1 / 2 : ℝ) * f (lamCoord k ξ) * muCoord k ξ ^ 2) l
      ((differentiableAt_const _).add (DifferentiableAt.fun_sum hterm))
      (differentiableAt_const _)
    rw [hsub, partialDeriv_const, sub_zero,
      partialDeriv_add l (differentiableAt_const _) (DifferentiableAt.fun_sum hterm),
      partialDeriv_const, zero_add, partialDeriv_finset_sum Finset.univ l hterm,
      Finset.sum_eq_single l (fun j _ hj ↦ by
        rw [partialDeriv_mul l (f := fun a' : Fin n → ℝ ↦ a' j)
          (g := fun _ ↦ lamCoord k ξ ^ (n - (j.1 + 1)))
          (differentiableAt_apply j _) (differentiableAt_const _),
          partialDeriv_coord_of_ne hj.symm, partialDeriv_const]; ring)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      partialDeriv_mul l (f := fun a' : Fin n → ℝ ↦ a' l)
        (g := fun _ ↦ lamCoord k ξ ^ (n - (l.1 + 1)))
        (differentiableAt_apply l _) (differentiableAt_const _),
      partialDeriv_coord_self, partialDeriv_const]
    have hexp : n - (l.1 + 1) = n - 1 - l.1 := by omega
    rw [hexp]; ring
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j ↦
    (-1 : ℝ) ^ r.1 * partialElemSymm (fun i ↦ lamCoord i ξ) (r.1 + 1) j /
      vandermondeProd (fun i ↦ lamCoord i ξ) j
  have hMN : Ja * N = 1 := by
    ext k j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hJa_entry]
    have hrow := benenti_orthogonality_row hinj j k
    rw [Finset.sum_congr rfl fun r _ ↦ show lamCoord k ξ ^ (n - 1 - r.1) * N r j =
        (-1 : ℝ) ^ r.1 * partialElemSymm (fun q ↦ lamCoord q ξ) (r.1 + 1) j *
          (lamCoord k ξ ^ (n - 1 - r.1) / vandermondeProd (fun q ↦ lamCoord q ξ) j) by
        dsimp only [N]; simp only [Matrix.of_apply]; ring, hrow]
    simp [@eq_comm _ k j]
  exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩

/-- Remark 1 (`\label{6.9}`–`\label{4}`): any system generated by
the dual hyperelliptic separation curve `\label{4}` is Stäckel conjugate on the distinct-$\lambda$
locus to the Benenti-class system `benentiBiparamHamiltonian f σ γ`, with
Stäckel matrix $A_{ij} = \mathcal{V}_i^{(\gamma_j)}$, vector-field relations
$X = A \bar{X}$ and $\bar{X} = A^{-1} X$ on $M_{a,b}$, and reciprocal multi-time transformation
mapping solutions of the dual curve `\label{4}` to solutions of the Benenti class `\label{6.9}`
(and conversely). -/
theorem remark1_dual_to_benenti
    {σ f : ℝ → ℝ} {γ : Fin n → ℕ}
    {hBar : (Fin (n + n) → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Ω : Set (Fin (n + n) → ℝ)} {U Vset : Set (Fin n → ℝ)}
    (hlam : ∀ ξ' ∈ Ω, Function.Injective (fun i ↦ lamCoord i ξ'))
    (hdual : ∀ ξ' ∈ Ω, ∀ a' ∈ U, ∀ k : Fin n,
      hyperellipticBiparamCurve σ f γ (lamCoord k ξ') (muCoord k ξ') a' (hBar ξ' a') = 0)
    {ξ : Fin (n + n) → ℝ} {a b : Fin n → ℝ}
    (hinv : ∀ b' : Fin n → ℝ, hBar ξ (benentiBiparamHamiltonian f σ γ ξ b') = b')
    (hΩ : Ω ∈ 𝓝 ξ) (hU : U ∈ 𝓝 a) (hV : Vset ∈ 𝓝 b)
    (hha : benentiBiparamHamiltonian f σ γ ξ b = a)
    (hσ : ∀ k : Fin n, DifferentiableAt ℝ σ (lamCoord k ξ))
    (hf : ∀ k : Fin n, DifferentiableAt ℝ f (lamCoord k ξ))
    (hhBar_ξ : DifferentiableAt ℝ (fun ξ' ↦ hBar ξ' a) ξ)
    (hhBar_a : DifferentiableAt ℝ (fun a' ↦ hBar ξ a') a) :
    AreStackelConjugate (hyperellipticBiparamCurve σ f γ)
      (benentiBiparamHamiltonian f σ γ) hBar Ω U Vset ∧
    (∀ i : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b i) ξ =
        ∑ j : Fin n, benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) i •
          canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) ξ) ∧
    (∀ i : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a i) ξ =
        ∑ j : Fin n, stackelMatrix hBar ξ a i j •
          canonicalHamiltonianVec n (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b j) ξ) ∧
    (∀ {ξBarTraj ξTraj : (Fin n → ℝ) → Fin (n + n) → ℝ}
      {t : (Fin n → ℝ) → Fin n → ℝ} {tBar : Fin n → ℝ},
      ξBarTraj tBar = ξ →
      (∀ j : Fin n, ∀ p : Fin (n + n),
        partialDeriv j (fun sBar ↦ ξBarTraj sBar p) tBar =
          canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) (ξBarTraj tBar) p) →
      IsReciprocalTimeChange (fun ξ' ↦ stackelMatrix hBar ξ' a) ξBarTraj t tBar →
      (fun sBar ↦ ξTraj (t sBar)) =ᶠ[𝓝 tBar] ξBarTraj →
      DifferentiableAt ℝ t tBar →
      DifferentiableAt ℝ ξTraj (t tBar) →
      ∀ i : Fin n, ∀ p : Fin (n + n),
        partialDeriv i (fun s ↦ ξTraj s p) (t tBar) =
          canonicalHamiltonianVec n
            (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b i) (ξTraj (t tBar)) p) := by
  have hconj : AreStackelConjugate (hyperellipticBiparamCurve σ f γ)
      (benentiBiparamHamiltonian f σ γ) hBar Ω U Vset :=
    ⟨fun ξ' hξ' b' _ k ↦ benentiBiparamHamiltonian_solves_curve f σ γ (hlam ξ' hξ') b' k,
      hdual⟩
  have hhBarb : hBar ξ a = b := by rw [← hha]; exact hinv b
  have hφ : ∀ k : Fin n, DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦
        hyperellipticBiparamCurve σ f γ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (lamCoord k ξ, muCoord k ξ, a, b) := by
    intro k
    let pt : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) := (lamCoord k ξ, muCoord k ξ, a, b)
    have hσ' : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ σ q.1) pt :=
      (hσ k).comp pt differentiableAt_fst
    have hf' : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f q.1) pt :=
      (hf k).comp pt differentiableAt_fst
    simp only [hyperellipticBiparamCurve_def]
    fun_prop
  have hinj_ξ : Function.Injective (fun i ↦ lamCoord i ξ) := hlam ξ (mem_of_mem_nhds hΩ)
  have hh_ξ : DifferentiableAt ℝ (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b) ξ :=
    differentiableAt_benentiBiparamHamiltonian γ hinj_ξ hf hσ b
  have hh_b : DifferentiableAt ℝ (fun b' ↦ benentiBiparamHamiltonian f σ γ ξ b') b := by
    rw [differentiableAt_pi]; intro k
    simp only [benentiBiparamHamiltonian_apply]; fun_prop
  have hJa : IsUnit (Matrix.of fun k l : Fin n ↦
      partialDeriv l (fun a' ↦
        hyperellipticBiparamCurve σ f γ (lamCoord k ξ) (muCoord k ξ) a' b) a).det :=
    isUnit_hyperelliptic_paramJacobian_det σ f γ hinj_ξ a b
  have hX : ∀ i : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b i) ξ =
        ∑ j : Fin n, stackelMatrix (benentiBiparamHamiltonian f σ γ) ξ b i j •
          canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) ξ :=
    fun i ↦ stackelTransform_hamiltonianVec hconj hΩ hU hV hha hhBarb hφ hh_ξ hh_b hhBar_ξ hJa i
  have hX_ben : ∀ i : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b i) ξ =
        ∑ j : Fin n, benentiElementaryPotential (fun r ↦ lamCoord r ξ) (γ j) i •
          canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) ξ := fun i ↦ by
    simpa only [stackelMatrix_benenti] using hX i
  have hXinv : ∀ i : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a i) ξ =
        ∑ j : Fin n, stackelMatrix hBar ξ a i j •
          canonicalHamiltonianVec n (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b j) ξ :=
    fun i ↦ stackelTransform_hamiltonianVec_inv hha (Filter.Eventually.of_forall hinv)
      hh_b hhBar_a hX i
  refine ⟨hconj, hX_ben, hXinv, ?_⟩
  intro ξBarTraj ξTraj t tBar hξBar_eq hsolBar hrecInv hconjTraj ht hξTraj i p
  have hmul : stackelMatrix hBar ξ a * stackelMatrix (benentiBiparamHamiltonian f σ γ) ξ b = 1 :=
    stackelMatrix_mul_inv hha (Filter.Eventually.of_forall hinv) hh_b hhBar_a
  have hdetAInv : IsUnit (stackelMatrix hBar (ξBarTraj tBar) a).det := by
    rw [hξBar_eq]
    exact isUnit_iff_exists_inv.mpr
      ⟨(stackelMatrix (benentiBiparamHamiltonian f σ γ) ξ b).det,
        by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hlinkBar : ∀ j : Fin n,
      canonicalHamiltonianVec n (fun ξ' ↦ hBar ξ' a j) (ξBarTraj tBar) =
        ∑ k : Fin n, stackelMatrix hBar (ξBarTraj tBar) a j k •
          canonicalHamiltonianVec n
            (fun ξ' ↦ benentiBiparamHamiltonian f σ γ ξ' b k) (ξBarTraj tBar) := fun j ↦ by
    rw [hξBar_eq]; exact hXinv j
  exact reciprocal_transform_solutions hsolBar hrecInv hlinkBar hconjTraj ht hξTraj hdetAInv i p

end AffineAndHyperelliptic

/-! ### Unconditional non-degenerate 2-DOF joint-hypothesis witnesses -/

section NonDegenerateWitnesses

private noncomputable def benentiEx2DualHam0 (ζ : Fin (2 + 2) → ℝ) (a : Fin 2 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (muCoord 0 ζ ^ 2 - muCoord 1 ζ ^ 2) - a 0 * (lamCoord 0 ζ - lamCoord 1 ζ)) /
    (lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2)

private noncomputable def benentiEx2DualHam (ζ : Fin (2 + 2) → ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![benentiEx2DualHam0 ζ a, (1 / 2 : ℝ) * muCoord 0 ζ ^ 2 - a 0 * lamCoord 0 ζ - a 1 -
    benentiEx2DualHam0 ζ a * lamCoord 0 ζ ^ 2]

private lemma benentiEx2_lam_sq_sub_ne_zero {ζ : Fin (2 + 2) → ℝ}
    (hne : lamCoord 0 ζ ≠ lamCoord 1 ζ) (hsum : lamCoord 0 ζ + lamCoord 1 ζ ≠ 0) :
    lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2 ≠ 0 := by
  rw [show lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2 =
    (lamCoord 0 ζ - lamCoord 1 ζ) * (lamCoord 0 ζ + lamCoord 1 ζ) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hne) hsum

private lemma benentiEx2_dual_solves {ζ : Fin (2 + 2) → ℝ}
    (hne : lamCoord 0 ζ ≠ lamCoord 1 ζ) (hsum : lamCoord 0 ζ + lamCoord 1 ζ ≠ 0)
    (a : Fin 2 → ℝ) (k : Fin 2) :
    hyperellipticBiparamCurve (fun _ ↦ 0) (fun _ ↦ 1) ![2, 0]
      (lamCoord k ζ) (muCoord k ζ) a (benentiEx2DualHam ζ a) = 0 := by
  have hden := benentiEx2_lam_sq_sub_ne_zero hne hsum
  simp only [hyperellipticBiparamCurve_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    benentiEx2DualHam, benentiEx2DualHam0]
  fin_cases k
  · norm_num
  · norm_num; field_simp [hden]; ring
private lemma benentiEx2_lam_inj {ζ : Fin (2 + 2) → ℝ} (hne : lamCoord 0 ζ ≠ lamCoord 1 ζ) :
    Function.Injective (fun i : Fin 2 ↦ lamCoord i ζ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma benentiEx2_inv {ζ : Fin (2 + 2) → ℝ}
    (hne : lamCoord 0 ζ ≠ lamCoord 1 ζ) (hsum : lamCoord 0 ζ + lamCoord 1 ζ ≠ 0)
    (b : Fin 2 → ℝ) :
    benentiEx2DualHam ζ
      (benentiBiparamHamiltonian (fun _ ↦ 1) (fun _ ↦ 0) ![2, 0] ζ b) = b := by
  have hinj := benentiEx2_lam_inj hne
  have hden := benentiEx2_lam_sq_sub_ne_zero hne hsum
  let a := benentiBiparamHamiltonian (fun _ ↦ 1) (fun _ ↦ 0) ![2, 0] ζ b
  have hc0 := benentiBiparamHamiltonian_solves_curve (fun _ ↦ 1) (fun _ ↦ 0) ![2, 0] hinj b 0
  have hc1 := benentiBiparamHamiltonian_solves_curve (fun _ ↦ 1) (fun _ ↦ 0) ![2, 0] hinj b 1
  simp only [hyperellipticBiparamCurve_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_add] at hc0 hc1
  rw [show (2 : ℕ) - (0 + 1) = 1 from rfl, show (2 : ℕ) - (1 + 1) = 0 from rfl,
    pow_one, pow_zero, mul_one] at hc0 hc1
  have h0 : benentiEx2DualHam0 ζ a = b 0 := by
    simp only [benentiEx2DualHam0]; field_simp [hden]; linarith
  ext i; fin_cases i
  · exact h0
  · change (1 / 2 : ℝ) * muCoord 0 ζ ^ 2 - a 0 * lamCoord 0 ζ - a 1 -
      benentiEx2DualHam0 ζ a * lamCoord 0 ζ ^ 2 = b 1
    rw [h0]; linarith

private lemma differentiableAt_benentiEx2DualHam_ξ {ζ : Fin (2 + 2) → ℝ}
    (hne : lamCoord 0 ζ ≠ lamCoord 1 ζ) (hsum : lamCoord 0 ζ + lamCoord 1 ζ ≠ 0)
    (a : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun ζ' ↦ benentiEx2DualHam ζ' a) ζ := by
  have hden := benentiEx2_lam_sq_sub_ne_zero hne hsum
  have hl0 : DifferentiableAt ℝ (lamCoord 0) ζ := by
    rw [lamCoord_def]; exact differentiableAt_apply _ ζ
  have hl1 : DifferentiableAt ℝ (lamCoord 1) ζ := by
    rw [lamCoord_def]; exact differentiableAt_apply _ ζ
  have hm0 : DifferentiableAt ℝ (muCoord 0) ζ := by
    rw [muCoord_def]; exact differentiableAt_apply _ ζ
  have hm1 : DifferentiableAt ℝ (muCoord 1) ζ := by
    rw [muCoord_def]; exact differentiableAt_apply _ ζ
  have hd0 : DifferentiableAt ℝ (fun ζ' ↦ benentiEx2DualHam0 ζ' a) ζ := by
    simp only [benentiEx2DualHam0]; fun_prop (disch := exact hden)
  rw [differentiableAt_pi]; intro i; fin_cases i
  · exact hd0
  · change DifferentiableAt ℝ (fun ζ' ↦ (1 / 2 : ℝ) * muCoord 0 ζ' ^ 2 -
      a 0 * lamCoord 0 ζ' - a 1 - benentiEx2DualHam0 ζ' a * lamCoord 0 ζ' ^ 2) ζ
    fun_prop

private lemma differentiableAt_benentiEx2DualHam_a (ζ : Fin (2 + 2) → ℝ) (a : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun a' ↦ benentiEx2DualHam ζ a') a := by
  have ha0 : DifferentiableAt ℝ (fun a' : Fin 2 → ℝ ↦ a' 0) a := differentiableAt_apply 0 a
  have ha1 : DifferentiableAt ℝ (fun a' : Fin 2 → ℝ ↦ a' 1) a := differentiableAt_apply 1 a
  rw [differentiableAt_pi]; intro i; fin_cases i
  · simp only [benentiEx2DualHam, benentiEx2DualHam0, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [benentiEx2DualHam, benentiEx2DualHam0, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
private lemma benentiEx2_stackelMatrix_val :
    let ζ₀ : Fin (2 + 2) → ℝ := pairCoord ![5 / 2, 1 / 2] ![1, -1]
    stackelMatrix (benentiBiparamHamiltonian (fun _ ↦ 1) (fun _ ↦ 0) ![2, 0]) ζ₀ ![0, 0] =
      ![![3, 0], ![-(5 / 4 : ℝ), 1]] := by
  intro ζ₀
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hps0 : (({0} : Finset (Fin 2)).powersetCard 1) = {{0}} := by decide
  have hps1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  ext i j; rw [stackelMatrix_benenti]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      benentiElementaryPotential_apply, Fin.sum_univ_two, partialElemSymm_apply,
      vandermondeProd_apply, he0, he1, hps0, hps1, Finset.sum_singleton, Finset.prod_singleton,
      lamCoord_pairCoord, Fin.val_zero, Fin.val_one, ζ₀] <;> norm_num
private lemma mat2_ne_zero_and_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M = ![![3, 0], ![-(5 / 4 : ℝ), 1]]) :
    M ≠ 0 ∧ M ≠ 1 ∧ IsUnit M.det := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, ?_⟩
  · have := congrFun (congrFun h0 0) 0; rw [hM] at this; norm_num at this
  · have := congrFun (congrFun h1 0) 0; rw [hM] at this; norm_num at this
  · rw [Matrix.det_fin_two, hM]; norm_num
private lemma partialDeriv_affine2 (c a0 a1 : ℝ) (i : Fin 2) (t : Fin 2 → ℝ) :
    partialDeriv i (fun s : Fin 2 → ℝ ↦ c + s 0 * a0 + s 1 * a1) t =
      if i = 0 then a0 else a1 := by
  have h0 : DifferentiableAt ℝ (fun s : Fin 2 → ℝ ↦ s 0) t := differentiableAt_apply 0 t
  have h1 : DifferentiableAt ℝ (fun s : Fin 2 → ℝ ↦ s 1) t := differentiableAt_apply 1 t
  rw [show (fun s : Fin 2 → ℝ ↦ c + s 0 * a0 + s 1 * a1) =
    fun s ↦ (c + a0 * s 0) + a1 * s 1 from funext fun s ↦ by ring]
  rw [partialDeriv_add (f := fun s : Fin 2 → ℝ ↦ c + a0 * s 0)
    (g := fun s : Fin 2 → ℝ ↦ a1 * s 1) i
    ((differentiableAt_const c).add (h0.const_mul a0)) (h1.const_mul a1),
    partialDeriv_add (f := fun _ : Fin 2 → ℝ ↦ c) (g := fun s : Fin 2 → ℝ ↦ a0 * s 0) i
    (differentiableAt_const c) (h0.const_mul a0),
    partialDeriv_const, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_coord i 0 t, partialDeriv_coord i 1 t]
  fin_cases i <;> simp

/-- Unconditional non-degenerate 2-DOF (`n = 2`) joint-hypothesis witness inhabiting
`AreStackelConjugate` together with all hypotheses and conclusions of `stackelTransform_grad`,
`stackelTransform_hamiltonianVec`, and `remark1_dual_to_benenti` on an open neighborhood
$\Omega \times U \times V$ with non-trivial Stäckel matrix
$A = \begin{pmatrix} 3 & 0 \\ -5/4 & 1 \end{pmatrix}$. -/
theorem witness_benenti_stackelConjugate :
    let σ : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let γ : Fin 2 → ℕ := ![2, 0]
    let φ := hyperellipticBiparamCurve σ f γ
    let h := benentiBiparamHamiltonian f σ γ
    let hBar : (Fin (2 + 2) → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun ζ a ↦
      ![((1 / 2 : ℝ) * (muCoord 0 ζ ^ 2 - muCoord 1 ζ ^ 2) -
          a 0 * (lamCoord 0 ζ - lamCoord 1 ζ)) / (lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2),
        (1 / 2 : ℝ) * muCoord 0 ζ ^ 2 - a 0 * lamCoord 0 ζ - a 1 -
          (((1 / 2 : ℝ) * (muCoord 0 ζ ^ 2 - muCoord 1 ζ ^ 2) -
            a 0 * (lamCoord 0 ζ - lamCoord 1 ζ)) /
            (lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2)) * lamCoord 0 ζ ^ 2]
    let Ω : Set (Fin (2 + 2) → ℝ) :=
      {ζ | lamCoord 0 ζ ≠ lamCoord 1 ζ ∧ lamCoord 0 ζ + lamCoord 1 ζ ≠ 0}
    let U : Set (Fin 2 → ℝ) := Set.univ
    let V : Set (Fin 2 → ℝ) := Set.univ
    let ζ₀ : Fin (2 + 2) → ℝ := pairCoord ![5 / 2, 1 / 2] ![1, -1]
    let b₀ : Fin 2 → ℝ := ![0, 0]
    let a₀ : Fin 2 → ℝ := ![0, 1 / 2]
    let A := stackelMatrix h ζ₀ b₀
    (Ω ∈ 𝓝 ζ₀ ∧ U ∈ 𝓝 a₀ ∧ V ∈ 𝓝 b₀) ∧
    AreStackelConjugate φ h hBar Ω U V ∧
    (A = ![![3, 0], ![-(5 / 4 : ℝ), 1]] ∧ A ≠ 0 ∧ A ≠ 1 ∧ IsUnit A.det) ∧
    (∀ i : Fin 2, ∀ p : Fin (2 + 2),
      partialDeriv p (fun ξ' ↦ h ξ' b₀ i) ζ₀ =
        ∑ j : Fin 2, A i j * partialDeriv p (fun ξ' ↦ hBar ξ' a₀ j) ζ₀) ∧
    (∀ i : Fin 2,
      canonicalHamiltonianVec 2 (fun ξ' ↦ h ξ' b₀ i) ζ₀ =
        ∑ j : Fin 2, A i j • canonicalHamiltonianVec 2 (fun ξ' ↦ hBar ξ' a₀ j) ζ₀) ∧
    (∀ i : Fin 2,
      canonicalHamiltonianVec 2 (fun ξ' ↦ hBar ξ' a₀ i) ζ₀ =
        ∑ j : Fin 2, stackelMatrix hBar ζ₀ a₀ i j •
          canonicalHamiltonianVec 2 (fun ξ' ↦ h ξ' b₀ j) ζ₀) := by
  intro σ f γ φ h hBar Ω U V ζ₀ b₀ a₀ A
  change _ ∧ AreStackelConjugate φ h benentiEx2DualHam Ω U V ∧ _ ∧ _ ∧ _ ∧ _
  have hcl0 : Continuous (lamCoord (n := 2) 0) := by
    rw [lamCoord_def]; exact continuous_apply _
  have hcl1 : Continuous (lamCoord (n := 2) 1) := by
    rw [lamCoord_def]; exact continuous_apply _
  have hne₀ : lamCoord 0 ζ₀ ≠ lamCoord 1 ζ₀ := by simp [ζ₀]; norm_num
  have hsum₀ : lamCoord 0 ζ₀ + lamCoord 1 ζ₀ ≠ 0 := by simp [ζ₀]; norm_num
  have hΩ : Ω ∈ 𝓝 ζ₀ :=
    ((isOpen_ne_fun hcl0 hcl1).inter
      (isOpen_ne_fun (hcl0.add hcl1) continuous_const)).mem_nhds ⟨hne₀, hsum₀⟩
  have hinv := benentiEx2_inv hne₀ hsum₀
  have hha : h ζ₀ b₀ = a₀ := by
    have hinj₀ := benentiEx2_lam_inj hne₀
    have hc0 := benentiBiparamHamiltonian_solves_curve f σ γ hinj₀ b₀ 0
    have hc1 := benentiBiparamHamiltonian_solves_curve f σ γ hinj₀ b₀ 1
    simp only [hyperellipticBiparamCurve_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.reduceAdd, pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      lamCoord_pairCoord, muCoord_pairCoord, b₀, ζ₀, σ, f, γ] at hc0 hc1
    rw [show (2 : ℕ) - (0 + 1) = 1 from rfl, show (2 : ℕ) - (1 + 1) = 0 from rfl,
      pow_one, pow_zero, mul_one] at hc0 hc1
    ext i; fin_cases i
    · change h ζ₀ b₀ 0 = 0; linarith
    · change h ζ₀ b₀ 1 = 1 / 2; linarith
  have hhBarb : benentiEx2DualHam ζ₀ a₀ = b₀ := by rw [← hha]; exact hinv b₀
  have hσ_diff : ∀ k : Fin 2, DifferentiableAt ℝ σ (lamCoord k ζ₀) :=
    fun _ ↦ differentiableAt_const 0
  have hf_diff : ∀ k : Fin 2, DifferentiableAt ℝ f (lamCoord k ζ₀) :=
    fun _ ↦ differentiableAt_const 1
  have hhBar_ξ := differentiableAt_benentiEx2DualHam_ξ hne₀ hsum₀ a₀
  have hhBar_a := differentiableAt_benentiEx2DualHam_a ζ₀ a₀
  have hrem := remark1_dual_to_benenti (Ω := Ω) (U := U) (Vset := V)
    (fun _ hξ' ↦ benentiEx2_lam_inj hξ'.1)
    (fun _ hξ' a' _ k ↦ benentiEx2_dual_solves hξ'.1 hξ'.2 a' k)
    hinv hΩ Filter.univ_mem Filter.univ_mem hha hσ_diff hf_diff hhBar_ξ hhBar_a
  have hφ : ∀ k : Fin 2, DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (lamCoord k ζ₀, muCoord k ζ₀, a₀, b₀) := fun _ ↦ by
    simp only [φ, hyperellipticBiparamCurve_def, σ, f]; fun_prop
  have hh_ξ := differentiableAt_benentiBiparamHamiltonian
    γ (benentiEx2_lam_inj hne₀) hf_diff hσ_diff b₀
  have hh_b : DifferentiableAt ℝ (fun b' ↦ h ζ₀ b') b₀ := by
    rw [differentiableAt_pi]; intro k; simp only [h, benentiBiparamHamiltonian_apply]; fun_prop
  have hJa := isUnit_hyperelliptic_paramJacobian_det
    σ f γ (benentiEx2_lam_inj hne₀) a₀ b₀
  have hA_val : A = ![![3, 0], ![-(5 / 4 : ℝ), 1]] := benentiEx2_stackelMatrix_val
  refine ⟨⟨hΩ, Filter.univ_mem, Filter.univ_mem⟩, hrem.1,
    ⟨hA_val, mat2_ne_zero_and_one A hA_val⟩, ?_, ?_, hrem.2.2.1⟩
  · exact stackelTransform_grad hrem.1 hΩ
      Filter.univ_mem Filter.univ_mem hha hhBarb hφ hh_ξ hh_b hhBar_ξ hJa
  · exact stackelTransform_hamiltonianVec hrem.1 hΩ
      Filter.univ_mem Filter.univ_mem hha hhBarb hφ hh_ξ hh_b hhBar_ξ hJa

/-- Unconditional non-degenerate 2-DOF (`n = 2`) joint-hypothesis witness inhabiting
`IsReciprocalTimeChange` together with all hypotheses and conclusions of
`reciprocal_transform_solutions` on a concrete multi-time trajectory $\xi(t_1, t_2)$ and
reciprocal time reparametrization $\bar{t}(t_1, t_2)$ with non-trivial Stäckel matrix
$A = \begin{pmatrix} 3 & 0 \\ -5/4 & 1 \end{pmatrix}$. -/
theorem witness_reciprocal_transform_solutions :
    let σ : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let γ : Fin 2 → ℕ := ![2, 0]
    let h := benentiBiparamHamiltonian f σ γ
    let hBar : (Fin (2 + 2) → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun ζ a ↦
      ![((1 / 2 : ℝ) * (muCoord 0 ζ ^ 2 - muCoord 1 ζ ^ 2) -
          a 0 * (lamCoord 0 ζ - lamCoord 1 ζ)) / (lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2),
        (1 / 2 : ℝ) * muCoord 0 ζ ^ 2 - a 0 * lamCoord 0 ζ - a 1 -
          (((1 / 2 : ℝ) * (muCoord 0 ζ ^ 2 - muCoord 1 ζ ^ 2) -
            a 0 * (lamCoord 0 ζ - lamCoord 1 ζ)) /
            (lamCoord 0 ζ ^ 2 - lamCoord 1 ζ ^ 2)) * lamCoord 0 ζ ^ 2]
    let b₀ : Fin 2 → ℝ := ![0, 0]
    let a₀ : Fin 2 → ℝ := ![0, 1 / 2]
    let ξ₀ : Fin (2 + 2) → ℝ := pairCoord ![5 / 2, 1 / 2] ![1, -1]
    let A : (Fin (2 + 2) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ξ' ↦ stackelMatrix h ξ' b₀
    let X : Fin 2 → (Fin (2 + 2) → ℝ) → Fin (2 + 2) → ℝ :=
      fun i ξ' ↦ canonicalHamiltonianVec 2 (fun y ↦ h y b₀ i) ξ'
    let XBar : Fin 2 → (Fin (2 + 2) → ℝ) → Fin (2 + 2) → ℝ :=
      fun j ξ' ↦ canonicalHamiltonianVec 2 (fun y ↦ hBar y a₀ j) ξ'
    let ξ : (Fin 2 → ℝ) → Fin (2 + 2) → ℝ :=
      fun s p ↦ ξ₀ p + s 0 * X 0 ξ₀ p + s 1 * X 1 ξ₀ p
    let tBar : (Fin 2 → ℝ) → Fin 2 → ℝ := fun s j ↦ ∑ i : Fin 2, A ξ₀ i j * s i
    let ξBar : (Fin 2 → ℝ) → Fin (2 + 2) → ℝ :=
      fun sBar p ↦ ξ₀ p + sBar 0 * XBar 0 ξ₀ p + sBar 1 * XBar 1 ξ₀ p
    let t₀ : Fin 2 → ℝ := ![0, 0]
    (A (ξ t₀) = ![![3, 0], ![-(5 / 4 : ℝ), 1]] ∧
      A (ξ t₀) ≠ 0 ∧ A (ξ t₀) ≠ 1 ∧ IsUnit (A (ξ t₀)).det) ∧
    (∀ i : Fin 2, ∀ p : Fin (2 + 2), partialDeriv i (fun s ↦ ξ s p) t₀ = X i (ξ t₀) p) ∧
    IsReciprocalTimeChange A ξ tBar t₀ ∧
    (∀ i : Fin 2, X i (ξ t₀) = ∑ j : Fin 2, A (ξ t₀) i j • XBar j (ξ t₀)) ∧
    (fun s ↦ ξBar (tBar s)) =ᶠ[𝓝 t₀] ξ ∧
    DifferentiableAt ℝ tBar t₀ ∧
    DifferentiableAt ℝ ξBar (tBar t₀) ∧
    (∀ j : Fin 2, ∀ p : Fin (2 + 2),
      partialDeriv j (fun sBar ↦ ξBar sBar p) (tBar t₀) = XBar j (ξBar (tBar t₀)) p) := by
  intro σ f γ h hBar b₀ a₀ ξ₀ A X XBar ξ tBar ξBar t₀
  have hξ₀ : ξ t₀ = ξ₀ := by
    ext p; simp only [ξ, t₀, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have hA_val : A (ξ t₀) = ![![3, 0], ![-(5 / 4 : ℝ), 1]] := by
    rw [hξ₀]; exact benentiEx2_stackelMatrix_val
  have hA_props := mat2_ne_zero_and_one (A (ξ t₀)) hA_val
  have hsol : ∀ i : Fin 2, ∀ p : Fin (2 + 2),
      partialDeriv i (fun s ↦ ξ s p) t₀ = X i (ξ t₀) p := by
    intro i p; rw [hξ₀, partialDeriv_affine2]; fin_cases i <;> rfl
  have hrec : IsReciprocalTimeChange A ξ tBar t₀ := by
    rw [isReciprocalTimeChange_iff]; intro i j; rw [hξ₀]
    simp only [tBar, Fin.sum_univ_two]
    rw [show (fun s : Fin 2 → ℝ ↦ A ξ₀ 0 j * s 0 + A ξ₀ 1 j * s 1) =
      fun s ↦ 0 + s 0 * A ξ₀ 0 j + s 1 * A ξ₀ 1 j from funext fun s ↦ by ring,
      partialDeriv_affine2]
    fin_cases i <;> rfl
  have hlink0 : ∀ i : Fin 2, X i ξ₀ = ∑ j : Fin 2, A ξ₀ i j • XBar j ξ₀ :=
    witness_benenti_stackelConjugate.2.2.2.2.1
  have hlink : ∀ i : Fin 2, X i (ξ t₀) = ∑ j : Fin 2, A (ξ t₀) i j • XBar j (ξ t₀) := by
    rw [hξ₀]; exact hlink0
  have hconj : (fun s ↦ ξBar (tBar s)) =ᶠ[𝓝 t₀] ξ := by
    refine Filter.Eventually.of_forall fun s ↦ ?_; ext p
    have hX0 := congrFun (hlink0 0) p
    have hX1 := congrFun (hlink0 1) p
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hX0 hX1
    simp only [ξBar, tBar, ξ, Fin.sum_univ_two, hX0, hX1]; ring
  have htBar : DifferentiableAt ℝ tBar t₀ := by
    rw [differentiableAt_pi]; intro j
    exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i t₀).const_mul _
  have hξBar : DifferentiableAt ℝ ξBar (tBar t₀) := by
    rw [differentiableAt_pi]; intro p
    exact ((differentiableAt_const _).add
      ((differentiableAt_apply 0 _).mul_const _)).add ((differentiableAt_apply 1 _).mul_const _)
  refine ⟨⟨hA_val, hA_props⟩, hsol, hrec, hlink, hconj, htBar, hξBar, ?_⟩
  exact fun j p ↦ reciprocal_transform_solutions hsol hrec hlink hconj htBar hξBar hA_props.2.2 j p

end NonDegenerateWitnesses

end Papers.arxiv_2401_04673

end


