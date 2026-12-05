/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyu Zou, Ting Li, Jiandong Zhu,
   "Synchronization of High-Dimensional Linear Networks over Finite Fields", arXiv:2405.07558,
   https://arxiv.org/abs/2405.07558. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07558.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# General Synchronization and Consensus Criteria for High-Dimensional Linear Networks

This module establishes the spectral synchronization and consensus criteria for general
$m$-dimensional linear networks with $n \ge 1$ agents over a prime finite field
$\mathbb{F}_p = \mathrm{ZMod}\ p$,
$$x(t+1) = A x(t), \qquad A = (A_{ij}) \in M_{n \times m}(\mathbb{F}_p),$$
via the invariant subspaces $\mathbb{W}_1 \le \mathbb{F}_p^m$ and
$\mathbb{W} = \mathbf{1}_n \otimes \mathbb{W}_1 \le \mathbb{S} \le \mathbb{F}_p^{n \times m}$.

## Main declarations

- `Papers.arxiv_2405_07558.w1Submodule`, `Papers.arxiv_2405_07558.wSubmodule`,
  `Papers.arxiv_2405_07558.wSubmodule_le_syncSubmodule`,
  `Papers.arxiv_2405_07558.finrank_wSubmodule_eq`: the subspaces $\mathbb{W}_1$ and
  $\mathbb{W} = \mathbf{1}_n \otimes \mathbb{W}_1$, inclusion $\mathbb{W} \le \mathbb{S}$, and
  equality of dimensions $\dim(\mathbb{W}) = \dim(\mathbb{W}_1)$.
- `Papers.arxiv_2405_07558.mem_w1Submodule_iff_rowBlockSum_pow_eq`: equivalent
  power-agreement description $\alpha \in \mathbb{W}_1 \iff \forall i,\, 1 \le t \le m,\,
  A_i^t \alpha = A_0^t \alpha$.
- `Papers.arxiv_2405_07558.w1Submodule_invariant`,
  `Papers.arxiv_2405_07558.wSubmodule_invariant`: $A_0$-invariance of $\mathbb{W}_1$ and
  $A$-invariance of $\mathbb{W}$.
- `Papers.arxiv_2405_07558.achievesSynchronization_iff_exists_pow_mem_wSubmodule`:
  characterization of network synchronization by finite-time trajectory entry into $\mathbb{W}$.
- `Papers.arxiv_2405_07558.restrictedBlockMap`, `Papers.arxiv_2405_07558.qMatrix`,
  `Papers.arxiv_2405_07558.rowBlockSum_mulVec_basis`,
  `Papers.arxiv_2405_07558.mulVec_onesKron_basis`,
  `Papers.arxiv_2405_07558.qMatrix_eq_of_rowBlockSum_mulVec`: the restricted endomorphism
  $A_0|_{\mathbb{W}_1}$, its matrix $Q \in M_d(\mathbb{F}_p)$ in a basis of $\mathbb{W}_1$, the
  basis action equations, and uniqueness of $Q$.
- `Papers.arxiv_2405_07558.synchronization_iff_charpoly`: synchronization holds if and only if
  $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$.
- `Papers.arxiv_2405_07558.consensus_iff`,
  `Papers.arxiv_2405_07558.consensus_iff_of_not_isNilpotent`: unconditional and non-nilpotent
  minimal-polynomial criteria for consensus.

## Source correspondence

Corresponds to `ArXiv2024.tex` (`arXiv:2405.07558`), Section 3.2:
- Equations `\eqref{eqq9}` & `\eqref{eq9}`: `w1Submodule`, `wSubmodule`,
  `wSubmodule_le_syncSubmodule`, `finrank_wSubmodule_eq`.
- Lemma `\label{lem3.2}`: `mem_w1Submodule_iff_rowBlockSum_pow_eq`.
- Lemma `\label{lem3.3}`: `w1Submodule_invariant`, `wSubmodule_invariant`.
- Lemma `\label{lem3.4}`: `achievesSynchronization_iff_exists_pow_mem_wSubmodule`.
- Equations `\eqref{eqq13}` & `\eqref{eqq14}`: `restrictedBlockMap`, `qMatrix`,
  `rowBlockSum_mulVec_basis`, `mulVec_onesKron_basis`, `qMatrix_eq_of_rowBlockSum_mulVec`.
- Theorem `\label{th2}`: `synchronization_iff_charpoly`.
- Corollary `\label{coro3.1}`: `consensus_iff` (unconditional repaired statement) and
  `consensus_iff_of_not_isNilpotent` (conditional statement for non-nilpotent $A$).

## Formalization Notes

In `ArXiv2024.tex` (`arXiv:2405.07558`), Corollary `\label{coro3.1}`
states that consensus holds if and only if $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$ and $Q$
has minimal polynomial $\lambda^s(\lambda - 1)$ for some $0 \le s \le d - 1$. That characterization
omits two cases where consensus holds:
1. $d = 0$ (i.e. $\mathbb{W}_1 = \{0\}$ and $A$ is nilpotent): $P_A(\lambda) = \lambda^{nm} =
   \lambda^{nm - 0} P_Q(\lambda)$ with $Q$ the empty $0 \times 0$ matrix whose minimal polynomial is
   $1$, whereas $\lambda^s(\lambda - 1)$ has degree at least $1$ and $0 \le s \le d - 1$ is empty;
2. $d > 0$ with $A$ (and hence $Q$) nilpotent, such as $A = 0$ for $n = 2, m = 1$: every trajectory
   reaches $0$, $d = 1$, $Q = [0]$, and $P_A(\lambda) = \lambda^2 = \lambda^{2 - 1} P_Q(\lambda)$,
   yet $\mu_{\mathbb{F}_p, Q}(\lambda) = \lambda$ rather than $\lambda^s(\lambda - 1)$.

Both cases are covered by the nilpotent disjunct `IsNilpotent (qMatrix b)` in `consensus_iff`.
When `¬ IsNilpotent A`, the characteristic polynomial identity forces `¬ IsNilpotent (qMatrix b)`
and $d \ge 1$, recovering the source statement in `consensus_iff_of_not_isNilpotent`.
-/

@[expose] public section

open Module Polynomial Matrix

namespace Papers.arxiv_2405_07558

private lemma matrix_pow_succ_mulVec {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod p)) (t : ℕ) (v : ι → ZMod p) :
    (M ^ (t + 1)) *ᵥ v = M *ᵥ ((M ^ t) *ᵥ v) := by
  simp [pow_succ', Matrix.mulVec_mulVec]

private lemma matrix_pow_succ_right {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod p)) (t : ℕ) :
    M ^ (t + 1) = M ^ t * M :=
  pow_succ M t

private lemma end_pow_succ_apply {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (t : ℕ) (v : V) :
    (f ^ (t + 1)) v = f ((f ^ t) v) := by
  simp [pow_succ', mul_apply_eq_comp]

/-! ### 1. The subspaces $\mathbb{W}_1$ and $\mathbb{W}$ and their invariance properties -/

/-- The subspace $\mathbb{W}_1 = \{\alpha \in \mathbb{F}_p^m \mid (A_i - A_0) A_0^t \alpha = 0
\text{ for all } i \text{ and } 0 \le t < m\} \le \mathbb{F}_p^m$ (using $0$-based agent index $0$
for the first agent). -/
def w1Submodule {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := {α | ∀ (i : Fin n) (t : Fin m),
    ((rowBlockSum A i - rowBlockSum A 0) * (rowBlockSum A 0) ^ t.val) *ᵥ α = 0}
  zero_mem' i t := by simp
  add_mem' {α β} hα hβ i t := by rw [Matrix.mulVec_add, hα i t, hβ i t, add_zero]
  smul_mem' c {α} hα i t := by rw [Matrix.mulVec_smul, hα i t, smul_zero]

/-- Definitional expansion of `w1Submodule`. -/
theorem w1Submodule_def {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    (w1Submodule A : Set (Fin m → ZMod p)) =
      {α | ∀ (i : Fin n) (t : Fin m),
        ((rowBlockSum A i - rowBlockSum A 0) * (rowBlockSum A 0) ^ t.val) *ᵥ α = 0} := rfl

/-- Characterization of membership in `w1Submodule A`. -/
@[simp, grind =]
theorem mem_w1Submodule_iff {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) (α : Fin m → ZMod p) :
    α ∈ w1Submodule A ↔
      ∀ (i : Fin n) (t : Fin m),
        ((rowBlockSum A i - rowBlockSum A 0) * (rowBlockSum A 0) ^ t.val) *ᵥ α = 0 :=
  Iff.rfl

/-- The Kronecker diagonal subspace $\mathbb{W} = \{\mathbf{1}_n \otimes \alpha \mid
\alpha \in \mathbb{W}_1\} \le \mathbb{F}_p^{n \times m}$. -/
def wSubmodule {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    Submodule (ZMod p) (Fin n × Fin m → ZMod p) :=
  Submodule.map (onesKronLinearMap (ZMod p) n m) (w1Submodule A)

/-- Definitional expansion of `wSubmodule`. -/
theorem wSubmodule_def {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    wSubmodule A = Submodule.map (onesKronLinearMap (ZMod p) n m) (w1Submodule A) := rfl

/-- Characterization of membership in `wSubmodule A`. -/
@[simp, grind =]
theorem mem_wSubmodule_iff {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (v : Fin n × Fin m → ZMod p) :
    v ∈ wSubmodule A ↔ ∃ α ∈ w1Submodule A, onesKronVec n α = v :=
  Submodule.mem_map

/-- The subspace $\mathbb{W}$ is contained in the synchronization subspace $\mathbb{S}$. -/
theorem wSubmodule_le_syncSubmodule {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    wSubmodule A ≤ syncSubmodule p n m := by
  intro v hv
  obtain ⟨α, _, hα⟩ := (mem_wSubmodule_iff A v).mp hv
  rw [← hα]
  exact onesKronVec_mem_syncSubmodule p α

/-- The dimensions of $\mathbb{W}$ and $\mathbb{W}_1$ coincide when $n \ge 1$. -/
theorem finrank_wSubmodule_eq {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    Module.finrank (ZMod p) (wSubmodule A) = Module.finrank (ZMod p) (w1Submodule A) :=
  (Submodule.equivMapOfInjective (onesKronLinearMap (ZMod p) n m)
    (onesKronLinearMap_injective (ZMod p) n m) (w1Submodule A)).finrank_eq.symm

private lemma sub_mul_pow_mulVec_eq_zero_iff {p : ℕ} {m : ℕ}
    (B C : Matrix (Fin m) (Fin m) (ZMod p)) (s : ℕ) (α : Fin m → ZMod p) :
    ((B - C) * C ^ s) *ᵥ α = 0 ↔ B *ᵥ ((C ^ s) *ᵥ α) = (C ^ (s + 1)) *ᵥ α := by
  simp only [sub_mul, Matrix.sub_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, pow_succ']

/-- Power-agreement characterization of $\mathbb{W}_1$: $\alpha \in \mathbb{W}_1$ if and only if
$A_i^t \alpha = A_0^t \alpha$ for all agents $i$ and all $1 \le t \le m$. -/
theorem mem_w1Submodule_iff_rowBlockSum_pow_eq {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) (α : Fin m → ZMod p) :
    α ∈ w1Submodule A ↔
      ∀ (i : Fin n) (t : ℕ), 1 ≤ t → t ≤ m →
        (rowBlockSum A i ^ t) *ᵥ α = (rowBlockSum A 0 ^ t) *ᵥ α := by
  rw [mem_w1Submodule_iff]
  simp_rw [sub_mul_pow_mulVec_eq_zero_iff]
  refine ⟨fun h i t _ htm ↦ ?_, fun h i t ↦ ?_⟩
  · have hpow : ∀ s ≤ m, (rowBlockSum A i ^ s) *ᵥ α = (rowBlockSum A 0 ^ s) *ᵥ α := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have ihs : (rowBlockSum A i ^ s) *ᵥ α = (rowBlockSum A 0 ^ s) *ᵥ α := ih (by omega)
        rw [matrix_pow_succ_mulVec, ihs]
        exact h i ⟨s, by omega⟩
    exact hpow t htm
  · have hs : (rowBlockSum A i ^ t.val) *ᵥ α = (rowBlockSum A 0 ^ t.val) *ᵥ α := by
      cases ht0 : t.val with
      | zero => simp
      | succ s => exact h i (s + 1) (by omega) (ht0 ▸ t.isLt.le)
    rw [← hs, ← matrix_pow_succ_mulVec]
    exact h i (t.val + 1) (by omega) t.isLt

/-- The subspace $\mathbb{W}_1$ is $A_0$-invariant: $\alpha \in \mathbb{W}_1 \implies
A_0 \alpha \in \mathbb{W}_1$. -/
theorem w1Submodule_invariant {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    ∀ α ∈ w1Submodule A, rowBlockSum A 0 *ᵥ α ∈ w1Submodule A := by
  intro α hα
  rw [mem_w1Submodule_iff] at hα ⊢
  intro i t
  rw [Matrix.mulVec_mulVec, mul_assoc, ← matrix_pow_succ_right]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt t.isLt) with hlt | heq
  · exact hα i ⟨t.val + 1, hlt⟩
  · set A₀ := rowBlockSum A 0
    have hdeg : A₀.charpoly.natDegree = m := by simp
    have hlead : A₀.charpoly.coeff m = 1 :=
      (congrArg A₀.charpoly.coeff hdeg.symm).trans (Matrix.charpoly_monic A₀).leadingCoeff
    have haev := congrArg (Polynomial.aeval A₀) (Polynomial.as_sum_range_C_mul_X_pow A₀.charpoly)
    rw [Matrix.aeval_self_charpoly A₀, hdeg, Finset.sum_range_succ, hlead, map_one, one_mul,
      map_add, map_sum, map_pow, Polynomial.aeval_X] at haev
    have hpowm : A₀ ^ m = - ∑ k ∈ Finset.range m, (A₀.charpoly.coeff k) • A₀ ^ k := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [Algebra.algebraMap_eq_smul_one] using haev.symm
    have heq' : t.val + 1 = m := heq
    rw [heq', hpowm, mul_neg, Finset.mul_sum, Matrix.neg_mulVec, Matrix.sum_mulVec]
    have hzero : ∀ k ∈ Finset.range m,
        ((rowBlockSum A i - A₀) * ((A₀.charpoly.coeff k) • A₀ ^ k)) *ᵥ α = 0 := by
      intro k hk
      rw [mul_smul_comm, Matrix.smul_mulVec, hα i ⟨k, Finset.mem_range.mp hk⟩, smul_zero]
    rw [Finset.sum_eq_zero hzero, neg_zero]

/-- Action of $A$ on $\mathbf{1}_n \otimes \alpha$ for $\alpha \in \mathbb{W}_1$:
$A(\mathbf{1}_n \otimes \alpha) = \mathbf{1}_n \otimes (A_0 \alpha)$. -/
theorem mulVec_onesKronVec_eq_of_mem_w1Submodule {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    {α : Fin m → ZMod p} (hα : α ∈ w1Submodule A) :
    A *ᵥ onesKronVec n α = onesKronVec n (rowBlockSum A 0 *ᵥ α) := by
  refine agentState_ext fun i ↦ ?_
  rw [mulVec_onesKronVec, agentState_onesKronVec]
  cases m with
  | zero =>
    ext r
    exact Fin.elim0 r
  | succ m' =>
    have h0 := (mem_w1Submodule_iff A α).mp hα i ⟨0, Nat.succ_pos m'⟩
    simpa [Matrix.sub_mulVec, sub_eq_zero] using h0

/-- The subspace $\mathbb{W}$ is $A$-invariant: $v \in \mathbb{W} \implies A v \in \mathbb{W}$. -/
theorem wSubmodule_invariant {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    ∀ v ∈ wSubmodule A, A *ᵥ v ∈ wSubmodule A := by
  intro v hv
  obtain ⟨α, hα, hαv⟩ := (mem_wSubmodule_iff A v).mp hv
  rw [← hαv, mulVec_onesKronVec_eq_of_mem_w1Submodule A hα]
  exact (mem_wSubmodule_iff A _).mpr ⟨rowBlockSum A 0 *ᵥ α, w1Submodule_invariant A α hα, rfl⟩

private lemma pow_mulVec_onesKronVec_eq_of_mem_w1Submodule {p : ℕ} [Fact (Nat.Prime p)]
    {n m : ℕ} [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    {α : Fin m → ZMod p} (hα : α ∈ w1Submodule A) (t : ℕ) :
    (A ^ t) *ᵥ onesKronVec n α = onesKronVec n ((rowBlockSum A 0 ^ t) *ᵥ α) ∧
      (rowBlockSum A 0 ^ t) *ᵥ α ∈ w1Submodule A := by
  induction t with
  | zero => simp [hα]
  | succ t ih =>
    refine ⟨?_, ?_⟩
    · rw [matrix_pow_succ_mulVec, ih.1,
        mulVec_onesKronVec_eq_of_mem_w1Submodule A ih.2, ← matrix_pow_succ_mulVec]
    · rw [matrix_pow_succ_mulVec]
      exact w1Submodule_invariant A _ ih.2

private lemma pow_mulVec_mem_wSubmodule_of_le {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) {x₀ : Fin n × Fin m → ZMod p}
    {T t : ℕ} (hT : (A ^ T) *ᵥ x₀ ∈ wSubmodule A) (ht : T ≤ t) :
    (A ^ t) *ᵥ x₀ ∈ wSubmodule A := by
  have hadd : ∀ k : ℕ, (A ^ (T + k)) *ᵥ x₀ ∈ wSubmodule A := by
    intro k
    induction k with
    | zero => simpa using hT
    | succ k ih =>
      rw [← add_assoc, matrix_pow_succ_mulVec]
      exact wSubmodule_invariant A _ ih
  simpa [Nat.add_sub_cancel' ht] using hadd (t - T)

private lemma cycleSubmodule_le_wSubmodule_of_sync {p : ℕ} [Fact (Nat.Prime p)]
    {n m : ℕ} [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hsync : AchievesSynchronization n m A) :
    Matrix.cycleSubmodule A ≤ wSubmodule A := by
  have hsync_le : Matrix.cycleSubmodule A ≤ syncSubmodule p n m :=
    (achievesSynchronization_iff_cycleSubmodule_le n m A).mp hsync
  intro v hv
  obtain ⟨α, hαv⟩ := (mem_syncSubmodule_iff p v).mp (hsync_le hv)
  obtain ⟨k, hk_pos, hk_pow⟩ := (Matrix.inTransitionCycle_iff_exists_pow_eq A v).mp
    ((Matrix.mem_cycleSubmodule_iff_inTransitionCycle A v).mp hv)
  have hpow_sync : ∀ s : ℕ, (A ^ s) *ᵥ onesKronVec n α ∈ syncSubmodule p n m := by
    intro s
    refine hsync_le ((Matrix.mem_cycleSubmodule_iff_inTransitionCycle A _).mpr ?_)
    refine (Matrix.inTransitionCycle_iff_exists_pow_eq A _).mpr ⟨k, hk_pos, ?_⟩
    rw [hαv, Matrix.mulVec_mulVec, ← pow_add, add_comm k s, pow_add, ← Matrix.mulVec_mulVec,
      hk_pow]
  have hclaim : ∀ t : ℕ,
      (A ^ t) *ᵥ onesKronVec n α = onesKronVec n ((rowBlockSum A 0 ^ t) *ᵥ α) ∧
        ∀ i : Fin n, (rowBlockSum A i ^ t) *ᵥ α = (rowBlockSum A 0 ^ t) *ᵥ α := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨β, hβ⟩ := (mem_syncSubmodule_iff p _).mp (hpow_sync (t + 1))
      have hstep : ∀ i : Fin n,
          rowBlockSum A i *ᵥ ((rowBlockSum A 0 ^ t) *ᵥ α) = β := by
        intro i
        have h1 := congrArg (fun u ↦ agentState u i) hβ
        rw [agentState_onesKronVec, matrix_pow_succ_mulVec, ih.1, mulVec_onesKronVec] at h1
        exact h1.symm
      have hβ0 : β = (rowBlockSum A 0 ^ (t + 1)) *ᵥ α := by
        rw [matrix_pow_succ_mulVec]
        exact (hstep 0).symm
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [← hβ, hβ0]
      · rw [matrix_pow_succ_mulVec, ih.2 i, hstep i, hβ0]
  refine (mem_wSubmodule_iff A v).mpr ⟨α, ?_, hαv⟩
  exact (mem_w1Submodule_iff_rowBlockSum_pow_eq A α).mpr fun i t _ _ ↦ (hclaim t).2 i

/-- **Subspace-Entry Characterization of Synchronization**: the network $x(t+1) = A x(t)$ over
$\mathbb{F}_p$ achieves synchronization if and only if every trajectory enters $\mathbb{W}$ in
finitely many steps. -/
theorem achievesSynchronization_iff_exists_pow_mem_wSubmodule {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesSynchronization n m A ↔
      ∀ x₀ : Fin n × Fin m → ZMod p, ∃ T : ℕ, (A ^ T) *ᵥ x₀ ∈ wSubmodule A := by
  refine ⟨fun hsync x₀ ↦ ⟨n * m, ?_⟩, fun hex ↦ ?_⟩
  · have hmem : (A ^ (n * m)) *ᵥ x₀ ∈ Matrix.cycleSubmodule A :=
      Matrix.pow_mem_cycleSubmodule_of_le A x₀ (by simp)
    exact cycleSubmodule_le_wSubmodule_of_sync A hsync hmem
  · rw [achievesSynchronization_iff_mem_syncSubmodule]
    intro x₀
    obtain ⟨T, hT⟩ := hex x₀
    exact ⟨T, fun t ht ↦ wSubmodule_le_syncSubmodule A (pow_mulVec_mem_wSubmodule_of_le A hT ht)⟩

/-! ### 2. Restricted block endomorphism and characteristic-polynomial criteria -/

/-- The restricted linear endomorphism $A_0|_{\mathbb{W}_1} \in \mathrm{End}_{\mathbb{F}_p}
(\mathbb{W}_1)$. -/
def restrictedBlockMap {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    Module.End (ZMod p) (w1Submodule A) :=
  (Matrix.toLin' (rowBlockSum A 0)).restrict (w1Submodule_invariant A)

/-- Definitional expansion of `restrictedBlockMap`. -/
theorem restrictedBlockMap_def {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    restrictedBlockMap A =
      (Matrix.toLin' (rowBlockSum A 0)).restrict (w1Submodule_invariant A) := rfl

/-- Evaluation of `restrictedBlockMap`. -/
@[simp, grind =]
theorem restrictedBlockMap_apply {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) (α : w1Submodule A) :
    ((restrictedBlockMap A α : w1Submodule A) : Fin m → ZMod p) =
      rowBlockSum A 0 *ᵥ (α : Fin m → ZMod p) := rfl

/-- The matrix $Q \in M_d(\mathbb{F}_p)$ representing $A_0|_{\mathbb{W}_1}$ with respect to a
basis `b : Basis (Fin d) (ZMod p) (w1Submodule A)`. -/
noncomputable def qMatrix {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    Matrix (Fin d) (Fin d) (ZMod p) :=
  LinearMap.toMatrix b b (restrictedBlockMap A)

/-- Definitional expansion of `qMatrix`. -/
theorem qMatrix_def {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    qMatrix b = LinearMap.toMatrix b b (restrictedBlockMap A) := rfl

/-- Entry evaluation of `qMatrix`. -/
@[simp, grind =]
theorem qMatrix_apply {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) (i j : Fin d) :
    qMatrix b i j = b.repr (restrictedBlockMap A (b j)) i :=
  LinearMap.toMatrix_apply b b (restrictedBlockMap A) i j

/-- Action of $A_0$ on the basis vectors of $\mathbb{W}_1$ in terms of $Q$:
$A_0 \alpha_j = \sum_{k=1}^d Q_{kj} \alpha_k$. -/
theorem rowBlockSum_mulVec_basis {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) (j : Fin d) :
    rowBlockSum A 0 *ᵥ (b j : Fin m → ZMod p) =
      ∑ k : Fin d, qMatrix b k j • (b k : Fin m → ZMod p) := by
  have hsum := (b.sum_repr (restrictedBlockMap A (b j))).symm
  have hval := congrArg Subtype.val hsum
  rw [restrictedBlockMap_apply, Submodule.coe_sum] at hval
  simp only [Submodule.coe_smul, ← qMatrix_apply b] at hval
  exact hval

/-- Action of $A$ on the induced basis vectors $\mathbf{1}_n \otimes \alpha_j$ of $\mathbb{W}$
in terms of $Q$: $A(\mathbf{1}_n \otimes \alpha_j) = \sum_{k=1}^d Q_{kj}
(\mathbf{1}_n \otimes \alpha_k)$. -/
theorem mulVec_onesKron_basis {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) (j : Fin d) :
    A *ᵥ onesKronVec n (b j : Fin m → ZMod p) =
      ∑ k : Fin d, qMatrix b k j • onesKronVec n (b k : Fin m → ZMod p) := by
  rw [mulVec_onesKronVec_eq_of_mem_w1Submodule A (b j).2, rowBlockSum_mulVec_basis b j]
  change onesKronLinearMap (ZMod p) n m (∑ k : Fin d, qMatrix b k j • (b k : Fin m → ZMod p)) = _
  simp only [map_sum, map_smul, onesKronLinearMap_apply]

/-- Uniqueness of the matrix $Q \in M_d(\mathbb{F}_p)$ representing $A_0$ on a basis `b` of
$\mathbb{W}_1$. -/
theorem qMatrix_eq_of_rowBlockSum_mulVec {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) (Q : Matrix (Fin d) (Fin d) (ZMod p))
    (hQ : ∀ j : Fin d, rowBlockSum A 0 *ᵥ (b j : Fin m → ZMod p) =
      ∑ k : Fin d, Q k j • (b k : Fin m → ZMod p)) :
    qMatrix b = Q := by
  ext i j
  have hvec : (∑ k : Fin d, qMatrix b k j • (b k : Fin m → ZMod p)) =
      ∑ k : Fin d, Q k j • (b k : Fin m → ZMod p) :=
    (rowBlockSum_mulVec_basis b j).symm.trans (hQ j)
  have hsub : b.equivFun.symm (fun k ↦ qMatrix b k j) = b.equivFun.symm (fun k ↦ Q k j) := by
    apply Subtype.ext
    simpa only [Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul] using hvec
  exact congrArg (fun f : Fin d → ZMod p ↦ f i) (b.equivFun.symm.injective hsub)

private lemma charpoly_restrict_wSubmodule {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hfW : ∀ v ∈ wSubmodule A, Matrix.toLin' A v ∈ wSubmodule A) {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    ((Matrix.toLin' A).restrict hfW).charpoly = (qMatrix b).charpoly := by
  let e : w1Submodule A ≃ₗ[ZMod p] wSubmodule A :=
    Submodule.equivMapOfInjective (onesKronLinearMap (ZMod p) n m)
      (onesKronLinearMap_injective (ZMod p) n m) (w1Submodule A)
  have hconj : e.conj (restrictedBlockMap A) = (Matrix.toLin' A).restrict hfW := by
    refine LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
    obtain ⟨α, hα, hαv⟩ := (mem_wSubmodule_iff A v).mp hv
    have hes : e.symm ⟨v, hv⟩ = ⟨α, hα⟩ :=
      e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hαv.symm)
    change ((e (restrictedBlockMap A (e.symm ⟨v, hv⟩)) : wSubmodule A) :
      Fin n × Fin m → ZMod p) = (Matrix.toLin' A) v
    rw [hes, Matrix.toLin'_apply]
    change onesKronVec n (rowBlockSum A 0 *ᵥ α) = A *ᵥ v
    rw [← hαv, mulVec_onesKronVec_eq_of_mem_w1Submodule A hα]
  rw [← hconj, LinearEquiv.charpoly_conj, qMatrix_def,
    LinearMap.charpoly_toMatrix (restrictedBlockMap A) b]

private lemma toLin'_pow_mulVec {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (t : ℕ) (x : ι → ZMod p) :
    ((Matrix.toLin' A) ^ t) x = (A ^ t) *ᵥ x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [end_pow_succ_apply, ih, Matrix.toLin'_apply, ← matrix_pow_succ_mulVec]

private lemma mapQ_pow_mkQ {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (f : Module.End K V) (hf : ∀ v ∈ W, f v ∈ W)
    (t : ℕ) (x : V) :
    ((W.mapQ W f hf) ^ t) (W.mkQ x) = W.mkQ ((f ^ t) x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [end_pow_succ_apply, ih, end_pow_succ_apply]
    exact Submodule.mapQ_apply W W f ((f ^ t) x)

/-- **Characteristic-Polynomial Criterion for Synchronization**: the network $x(t+1) = A x(t)$
over $\mathbb{F}_p$ achieves synchronization if and only if
$P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$, where $d = \dim(\mathbb{W}_1)$ and
$Q \in M_d(\mathbb{F}_p)$ is the matrix of $A_0|_{\mathbb{W}_1}$ in a basis `b`. -/
theorem synchronization_iff_charpoly {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ) [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    AchievesSynchronization n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - d) * (qMatrix b).charpoly := by
  set W := wSubmodule A
  set f : Module.End (ZMod p) (Fin n × Fin m → ZMod p) := Matrix.toLin' A
  have hfW : ∀ v ∈ W, f v ∈ W := fun v hv ↦ by
    rw [Matrix.toLin'_apply]
    exact wSubmodule_invariant A v hv
  set h : Module.End (ZMod p) ((Fin n × Fin m → ZMod p) ⧸ W) := W.mapQ W f hfW
  have hchar_split : A.charpoly =
      h.charpoly * (qMatrix b).charpoly := by
    have hmul := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hfW
    rw [Matrix.charpoly_toLin' A, charpoly_restrict_wSubmodule A hfW b, mul_comm] at hmul
    exact hmul
  have hdim_quot : Module.finrank (ZMod p) ((Fin n × Fin m → ZMod p) ⧸ W) = n * m - d := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    have hV : Module.finrank (ZMod p) (Fin n × Fin m → ZMod p) = n * m := by
      simp
    have hW : Module.finrank (ZMod p) W = d := by
      rw [finrank_wSubmodule_eq A, Module.finrank_eq_card_basis b, Fintype.card_fin]
    omega
  have hnil_iff :
      (∀ x₀ : Fin n × Fin m → ZMod p, ∃ T : ℕ, (A ^ T) *ᵥ x₀ ∈ W) ↔
        h.charpoly = Polynomial.X ^ (n * m - d) := by
    have htfae := Module.End.nilpotent_tfae h
    have h01 : (∀ q : (Fin n × Fin m → ZMod p) ⧸ W, ∃ T : ℕ, ∀ t ≥ T, (h ^ t) q = 0) ↔
        h.charpoly = Polynomial.X ^ (n * m - d) := by
      have hraw := htfae.out 1 2
      rwa [hdim_quot] at hraw
    rw [← h01]
    refine ⟨fun hex q ↦ ?_, fun hzero x₀ ↦ ?_⟩
    · obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective W q
      obtain ⟨T, hT⟩ := hex x₀
      refine ⟨T, fun t ht ↦ ?_⟩
      rw [mapQ_pow_mkQ W f hfW t x₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        toLin'_pow_mulVec]
      exact pow_mulVec_mem_wSubmodule_of_le A hT ht
    · obtain ⟨T, hT⟩ := hzero (W.mkQ x₀)
      have hT0 := hT T le_rfl
      rw [mapQ_pow_mkQ W f hfW T x₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        toLin'_pow_mulVec] at hT0
      exact ⟨T, hT0⟩
  rw [achievesSynchronization_iff_exists_pow_mem_wSubmodule, hnil_iff, hchar_split]
  refine ⟨fun hq ↦ by rw [hq], fun hmul ↦ ?_⟩
  exact mul_right_cancel₀ (Matrix.charpoly_monic (qMatrix b)).ne_zero hmul

private lemma restrictedBlockMap_pow_apply {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) (t : ℕ) (α : w1Submodule A) :
    (((restrictedBlockMap A ^ t) α : w1Submodule A) : Fin m → ZMod p) =
      (rowBlockSum A 0 ^ t) *ᵥ (α : Fin m → ZMod p) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [end_pow_succ_apply, restrictedBlockMap_apply, ih, ← matrix_pow_succ_mulVec]

private lemma equivFun_restrictedBlockMap_pow {p : ℕ} [Fact (Nat.Prime p)] {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)} {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) (t : ℕ) (w : w1Submodule A) :
    b.equivFun ((restrictedBlockMap A ^ t) w) = (qMatrix b ^ t) *ᵥ b.equivFun w := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [end_pow_succ_apply]
    ext i
    have hmul := congrArg (fun f : Fin d → ZMod p ↦ f i)
      (LinearMap.toMatrix_mulVec_repr b b (restrictedBlockMap A) ((restrictedBlockMap A ^ t) w))
    rw [← qMatrix_def] at hmul
    change (qMatrix b *ᵥ b.equivFun ((restrictedBlockMap A ^ t) w)) i =
      b.equivFun ((restrictedBlockMap A) ((restrictedBlockMap A ^ t) w)) i at hmul
    rw [← hmul, ih, ← matrix_pow_succ_mulVec]

private lemma achievesConsensus_iff_sync_and_eventually_const_qMatrix {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    AchievesConsensus n m A ↔
      AchievesSynchronization n m A ∧
        ∀ u₀ : Fin d → ZMod p, ∃ δ : Fin d → ZMod p, ∃ T : ℕ,
          ∀ t ≥ T, (qMatrix b ^ t) *ᵥ u₀ = δ := by
  have hsplit : AchievesConsensus n m A ↔
      AchievesSynchronization n m A ∧
        ∀ α ∈ w1Submodule A, ∃ β : Fin m → ZMod p, ∃ T : ℕ,
          ∀ t ≥ T, (rowBlockSum A 0 ^ t) *ᵥ α = β := by
    refine ⟨fun hcons ↦ ⟨?_, fun α hα ↦ ?_⟩, fun ⟨hsync, hconst⟩ x₀ ↦ ?_⟩
    · rw [achievesSynchronization_iff_mem_syncSubmodule]
      intro x₀
      obtain ⟨α, T, hT⟩ := hcons x₀
      exact ⟨T, fun t ht ↦ by rw [hT t ht]; exact onesKronVec_mem_syncSubmodule p α⟩
    · obtain ⟨β, T, hT⟩ := hcons (onesKronVec n α)
      refine ⟨β, T, fun t ht ↦ onesKronVec_injective n ?_⟩
      rw [← (pow_mulVec_onesKronVec_eq_of_mem_w1Submodule A hα t).1, hT t ht]
    · obtain ⟨T₁, hT₁⟩ := (achievesSynchronization_iff_exists_pow_mem_wSubmodule n m A).mp hsync x₀
      obtain ⟨α, hα, hαeq⟩ := (mem_wSubmodule_iff A _).mp hT₁
      obtain ⟨β, T₂, hT₂⟩ := hconst α hα
      refine ⟨β, T₁ + T₂, fun t ht ↦ ?_⟩
      have ht1 : T₁ ≤ t := by omega
      rw [← Nat.add_sub_cancel' ht1, add_comm T₁ (t - T₁), pow_add, ← Matrix.mulVec_mulVec,
        ← hαeq, (pow_mulVec_onesKronVec_eq_of_mem_w1Submodule A hα (t - T₁)).1,
        hT₂ (t - T₁) (by omega)]
  rw [hsplit]
  refine and_congr_right fun _ ↦ ⟨fun h u₀ ↦ ?_, fun h α hα ↦ ?_⟩
  · obtain ⟨β, T, hT⟩ := h (b.equivFun.symm u₀ : Fin m → ZMod p) (b.equivFun.symm u₀).2
    have hβ : β ∈ w1Submodule A := by
      rw [← hT T le_rfl]
      exact (pow_mulVec_onesKronVec_eq_of_mem_w1Submodule A (b.equivFun.symm u₀).2 T).2
    refine ⟨b.equivFun ⟨β, hβ⟩, T, fun t ht ↦ ?_⟩
    conv_lhs => rw [← b.equivFun.apply_symm_apply u₀]
    rw [← equivFun_restrictedBlockMap_pow b t (b.equivFun.symm u₀)]
    congr 1
    apply Subtype.ext
    rw [restrictedBlockMap_pow_apply]
    exact hT t ht
  · obtain ⟨δ, T, hT⟩ := h (b.equivFun ⟨α, hα⟩)
    refine ⟨(b.equivFun.symm δ : Fin m → ZMod p), T, fun t ht ↦ ?_⟩
    rw [← restrictedBlockMap_pow_apply A t ⟨α, hα⟩]
    congr 1
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply, equivFun_restrictedBlockMap_pow b t ⟨α, hα⟩]
    exact hT t ht

/-- **Unconditional Minimal-Polynomial Criterion for Consensus**: the network $x(t+1) = A x(t)$
over $\mathbb{F}_p$ achieves consensus if and only if $P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$
and either $Q$ is nilpotent or $\mu_{\mathbb{F}_p, Q}(\lambda) = \lambda^s(\lambda - 1)$ for some
$s < d$. -/
theorem consensus_iff {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ) [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    AchievesConsensus n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - d) * (qMatrix b).charpoly ∧
        (IsNilpotent (qMatrix b) ∨
          ∃ s < d, minpoly (ZMod p) (qMatrix b) = Polynomial.X ^ s * (Polynomial.X - 1)) := by
  rw [achievesConsensus_iff_sync_and_eventually_const_qMatrix n m A b,
    synchronization_iff_charpoly n m A b, eventually_const_trajectory_iff_zmod (qMatrix b)]

/-- **Minimal-Polynomial Criterion for Consensus (Non-Nilpotent Case)**: when $A$ is not
nilpotent, the network $x(t+1) = A x(t)$ over $\mathbb{F}_p$ achieves consensus if and only if
$P_A(\lambda) = \lambda^{nm - d} P_Q(\lambda)$ and $\mu_{\mathbb{F}_p, Q}(\lambda) =
\lambda^s(\lambda - 1)$ for some $0 \le s \le d - 1$. -/
theorem consensus_iff_of_not_isNilpotent {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ) [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) (hA : ¬ IsNilpotent A) {d : ℕ}
    (b : Basis (Fin d) (ZMod p) (w1Submodule A)) :
    AchievesConsensus n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - d) * (qMatrix b).charpoly ∧
        ∃ s ≤ d - 1, minpoly (ZMod p) (qMatrix b) = Polynomial.X ^ s * (Polynomial.X - 1) := by
  rw [consensus_iff n m A b]
  refine and_congr_right fun hchar ↦ ?_
  have hq_not_nil : ¬ IsNilpotent (qMatrix b) := by
    intro hq_nil
    have hq_char : (qMatrix b).charpoly = Polynomial.X ^ d :=
      ((nilpotent_tfae_zmod (qMatrix b)).out 3 2).mp hq_nil
    have hd_le : d ≤ n * m := by
      have hd_m : d ≤ m := by
        have h1 := Submodule.finrank_le (w1Submodule A)
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_pi,
          Fintype.card_fin] at h1
        exact h1
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      calc d ≤ m := hd_m
        _ = 1 * m := (one_mul m).symm
        _ ≤ n * m := Nat.mul_le_mul_right m hn_pos
    have hA_char : A.charpoly = Polynomial.X ^ Fintype.card (Fin n × Fin m) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hchar, hq_char, ← pow_add,
        Nat.sub_add_cancel hd_le]
    have hA_nil : IsNilpotent A := ((Matrix.nilpotent_tfae A).out 2 3).mp hA_char
    exact hA hA_nil
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    exact hq_not_nil ⟨1, by ext i; exact Fin.elim0 i⟩
  rw [or_iff_right hq_not_nil]
  refine ⟨fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩,
    fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩⟩

end Papers.arxiv_2405_07558
