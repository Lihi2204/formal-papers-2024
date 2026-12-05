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

public import PaperLib.Dynamics.LinearFiniteSystem
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# High-Dimensional Linear Networks over Finite Fields: Model, Synchronization, and Consensus

This module sets up the state space, coupling blocks, Kronecker diagonal subspace, and
trajectory-termination preliminaries for discrete-time $m$-dimensional linear networks with $n$
agents over a prime finite field $\mathbb{F}_p = \mathrm{ZMod}\ p$:
$$x_i(t+1) = \sum_{j=1}^n A_{ij} x_j(t), \qquad x(t+1) = A x(t),$$
where $x(t) \in \mathbb{F}_p^{n \times m}$ has agent blocks $x_i(t) \in \mathbb{F}_p^m$ and
$A = (A_{ij}) \in M_{n \times m}(\mathbb{F}_p)$ has $m \times m$ coupling blocks $A_{ij}$.

## Main declarations

- `Papers.arxiv_2405_07558.agentState`, `Papers.arxiv_2405_07558.onesKronVec`,
  `Papers.arxiv_2405_07558.onesKronLinearMap`: agent-wise state extraction and the Kronecker
  diagonal embedding $\alpha \mapsto \mathbf{1}_n \otimes \alpha$.
- `Papers.arxiv_2405_07558.couplingBlock`, `Papers.arxiv_2405_07558.rowBlockSum`,
  `Papers.arxiv_2405_07558.agentState_mulVec`, `Papers.arxiv_2405_07558.mulVec_onesKronVec`,
  `Papers.arxiv_2405_07558.flatMatrixEquiv`: $m \times m$ coupling blocks $A_{ij}$, agent
  block row sums $A_i = \sum_{j=1}^n A_{ij}$, block action identities, and coordinate
  equivalence to flat indices `Fin (n * m)`.
- `Papers.arxiv_2405_07558.syncSubmodule`,
  `Papers.arxiv_2405_07558.AchievesSynchronization`,
  `Papers.arxiv_2405_07558.AchievesConsensus`: the synchronization subspace $\mathbb{S}$ and the
  definitions of network synchronization and consensus.
- `Papers.arxiv_2405_07558.finrank_cycleSubmodule_eq_natDegree_zmod`,
  `Papers.arxiv_2405_07558.nilpotent_tfae_zmod`,
  `Papers.arxiv_2405_07558.eventually_const_trajectory_iff_zmod`,
  `Papers.arxiv_2405_07558.eventually_const_trajectory_iff_of_not_isNilpotent_zmod`,
  `Papers.arxiv_2405_07558.achievesSynchronization_iff_cycleSubmodule_le`,
  `Papers.arxiv_2405_07558.achievesConsensus_iff_cycleSubmodule_le_and_eq_fixed`: cycle-subspace
  dimension formula, nilpotent and eventually-constant termination criteria, and cycle-subspace
  characterizations of synchronization and consensus.

## Source correspondence

Corresponds to `ArXiv2024.tex` (`arXiv:2405.07558`), Section 2 and the opening of Section 3:
- System equations (1), (2), and (4): `agentState`, `onesKronVec`, `couplingBlock`,
  `rowBlockSum`, `syncSubmodule`.
- Definitions 2.1 and 2.2: `AchievesSynchronization`, `AchievesConsensus`.
- Lemmas 2.1, 2.2, and 2.3: `finrank_cycleSubmodule_eq_natDegree_zmod`, `nilpotent_tfae_zmod`,
  `eventually_const_trajectory_iff_zmod`,
  `eventually_const_trajectory_iff_of_not_isNilpotent_zmod`. For the eventually-constant
  trajectory criterion (Lemma 2.3), both the unconditional equivalence covering nilpotent
  matrices (`IsNilpotent M`) and the conditional equivalence under `¬ IsNilpotent M` are
  formalized; see `README.md#formalization-notes`.
- Lemma 3.1: `achievesSynchronization_iff_cycleSubmodule_le`,
  `achievesConsensus_iff_cycleSubmodule_le_and_eq_fixed`.
-/

@[expose] public section

open Module Polynomial Matrix

namespace Papers.arxiv_2405_07558

/-! ### 1. Agent state blocks, Kronecker diagonal embedding, and coupling block sums -/

section BlockPrimitives

variable {K : Type*}

/-- Extracts the `m`-dimensional state vector $x_i \in K^m$ of agent `i : Fin n` from a stacked
network state vector `x : Fin n × Fin m → K`. -/
def agentState {n m : ℕ} (x : Fin n × Fin m → K) (i : Fin n) : Fin m → K :=
  fun r ↦ x (i, r)

/-- Definitional expansion of `agentState`. -/
theorem agentState_def {n m : ℕ} (x : Fin n × Fin m → K) (i : Fin n) :
    agentState x i = fun r ↦ x (i, r) := rfl

/-- Evaluation of `agentState`. -/
@[simp, grind =]
theorem agentState_apply {n m : ℕ} (x : Fin n × Fin m → K) (i : Fin n) (r : Fin m) :
    agentState x i r = x (i, r) := rfl

/-- Two stacked state vectors agree if and only if all their agent state blocks agree. -/
theorem agentState_ext {n m : ℕ} {x y : Fin n × Fin m → K}
    (h : ∀ i : Fin n, agentState x i = agentState y i) : x = y := by
  ext ⟨i, r⟩
  exact congrFun (h i) r

/-- The Kronecker product vector $\mathbf{1}_n \otimes \alpha \in K^{n \times m}$ repeating
`α : Fin m → K` across all `n` agents. -/
def onesKronVec (n : ℕ) {m : ℕ} (α : Fin m → K) : Fin n × Fin m → K :=
  fun ij ↦ α ij.2

/-- Definitional expansion of `onesKronVec`. -/
theorem onesKronVec_def (n : ℕ) {m : ℕ} (α : Fin m → K) :
    onesKronVec n α = fun ij ↦ α ij.2 := rfl

/-- Evaluation of `onesKronVec`. -/
@[simp, grind =]
theorem onesKronVec_apply (n : ℕ) {m : ℕ} (α : Fin m → K) (ij : Fin n × Fin m) :
    onesKronVec n α ij = α ij.2 := rfl

/-- Each agent block of $\mathbf{1}_n \otimes \alpha$ equals `α`. -/
@[simp]
theorem agentState_onesKronVec (n : ℕ) {m : ℕ} (α : Fin m → K) (i : Fin n) :
    agentState (onesKronVec n α) i = α := rfl

/-- When `n ≠ 0`, the map $\alpha \mapsto \mathbf{1}_n \otimes \alpha$ is injective. -/
theorem onesKronVec_injective (n : ℕ) [NeZero n] {m : ℕ} :
    Function.Injective (onesKronVec n : (Fin m → K) → Fin n × Fin m → K) := by
  intro α β h
  ext r
  exact congrFun h (0, r)

/-- The $(i, j)$-th $m \times m$ coupling block $A_{ij} \in M_m(K)$ of a network coupling matrix
$A \in M_{n \times m}(K)$. -/
def couplingBlock {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (i j : Fin n) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun r c ↦ A (i, r) (j, c)

/-- Definitional expansion of `couplingBlock`. -/
theorem couplingBlock_def {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (i j : Fin n) :
    couplingBlock A i j = Matrix.of fun r c ↦ A (i, r) (j, c) := rfl

/-- Entry evaluation of `couplingBlock`. -/
@[simp, grind =]
theorem couplingBlock_apply {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (i j : Fin n) (r c : Fin m) :
    couplingBlock A i j r c = A (i, r) (j, c) := rfl

end BlockPrimitives

section BlockAlgebra

/-- The $K$-linear embedding $\alpha \mapsto \mathbf{1}_n \otimes \alpha$ from $K^m$ into
$K^{n \times m}$. -/
def onesKronLinearMap (K : Type*) [Semiring K] (n m : ℕ) :
    (Fin m → K) →ₗ[K] (Fin n × Fin m → K) where
  toFun := onesKronVec n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `onesKronLinearMap`. -/
theorem onesKronLinearMap_def (K : Type*) [Semiring K] (n m : ℕ) :
    (onesKronLinearMap K n m : (Fin m → K) → Fin n × Fin m → K) = onesKronVec n := rfl

/-- Evaluation of `onesKronLinearMap`. -/
@[simp, grind =]
theorem onesKronLinearMap_apply (K : Type*) [Semiring K] (n m : ℕ) (α : Fin m → K) :
    onesKronLinearMap K n m α = onesKronVec n α := rfl

/-- When `n ≠ 0`, `onesKronLinearMap K n m` is injective. -/
theorem onesKronLinearMap_injective (K : Type*) [Semiring K] (n m : ℕ) [NeZero n] :
    Function.Injective (onesKronLinearMap K n m) :=
  onesKronVec_injective n

variable {K : Type*} [Semiring K]

/-- The $i$-th block row sum $A_i = \sum_{j=1}^n A_{ij} \in M_m(K)$. -/
def rowBlockSum {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (i : Fin n) :
    Matrix (Fin m) (Fin m) K :=
  ∑ j : Fin n, couplingBlock A i j

/-- Definitional expansion of `rowBlockSum`. -/
theorem rowBlockSum_def {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (i : Fin n) :
    rowBlockSum A i = ∑ j : Fin n, couplingBlock A i j := rfl

/-- Entry evaluation of `rowBlockSum`. -/
@[simp, grind =]
theorem rowBlockSum_apply {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (i : Fin n) (r c : Fin m) :
    rowBlockSum A i r c = ∑ j : Fin n, A (i, r) (j, c) := by
  simp [rowBlockSum_def, Matrix.sum_apply]

/-- Agent-by-agent action of $A \in M_{n \times m}(K)$ on a stacked state vector `x`:
$(A x)_i = \sum_{j=1}^n A_{ij} x_j$. -/
theorem agentState_mulVec {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (x : Fin n × Fin m → K) (i : Fin n) :
    agentState (A *ᵥ x) i = ∑ j : Fin n, couplingBlock A i j *ᵥ agentState x j := by
  ext r
  simp only [agentState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
    couplingBlock_apply]

/-- Action of $A \in M_{n \times m}(K)$ on a Kronecker vector $\mathbf{1}_n \otimes \alpha$:
$(A(\mathbf{1}_n \otimes \alpha))_i = A_i \alpha$. -/
theorem mulVec_onesKronVec {n m : ℕ} (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (α : Fin m → K) (i : Fin n) :
    agentState (A *ᵥ onesKronVec n α) i = rowBlockSum A i *ᵥ α := by
  rw [agentState_mulVec]
  simp only [agentState_onesKronVec, rowBlockSum_def, Matrix.sum_mulVec]

end BlockAlgebra

section FlatEquiv

/-- Algebra isomorphism identifying `Matrix (Fin n × Fin m) (Fin n × Fin m) K` with
`Matrix (Fin (n * m)) (Fin (n * m)) K` via `finProdFinEquiv`. -/
def flatMatrixEquiv (K : Type*) [CommRing K] (n m : ℕ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) K ≃ₐ[K]
      Matrix (Fin (n * m)) (Fin (n * m)) K :=
  Matrix.reindexAlgEquiv K K finProdFinEquiv

/-- Definitional expansion of `flatMatrixEquiv`. -/
theorem flatMatrixEquiv_def (K : Type*) [CommRing K] (n m : ℕ) :
    flatMatrixEquiv K n m = Matrix.reindexAlgEquiv K K finProdFinEquiv := rfl

/-- `flatMatrixEquiv K n m` preserves characteristic polynomials. -/
@[simp]
theorem charpoly_flatMatrixEquiv (K : Type*) [CommRing K] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    (flatMatrixEquiv K n m A).charpoly = A.charpoly :=
  Matrix.charpoly_reindex finProdFinEquiv A

/-- `flatMatrixEquiv K n m` preserves minimal polynomials. -/
theorem minpoly_flatMatrixEquiv (K : Type*) [Field K] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    minpoly K (flatMatrixEquiv K n m A) = minpoly K A :=
  minpoly.algEquiv_eq (flatMatrixEquiv K n m) A

end FlatEquiv

/-! ### 2. Synchronization subspace, synchronization, and consensus definitions -/

section SyncDefs

/-- The synchronization subspace
$\mathbb{S} = \{\mathbf{1}_n \otimes \alpha \mid \alpha \in \mathbb{F}_p^m\} \subseteq
\mathbb{F}_p^{n \times m}$. -/
def syncSubmodule (p n m : ℕ) [Fact (Nat.Prime p)] :
    Submodule (ZMod p) (Fin n × Fin m → ZMod p) :=
  LinearMap.range (onesKronLinearMap (ZMod p) n m)

/-- Definitional expansion of `syncSubmodule`. -/
theorem syncSubmodule_def (p n m : ℕ) [Fact (Nat.Prime p)] :
    syncSubmodule p n m = LinearMap.range (onesKronLinearMap (ZMod p) n m) := rfl

/-- Characterization of membership in `syncSubmodule p n m`. -/
@[simp, grind =]
theorem mem_syncSubmodule_iff (p : ℕ) [Fact (Nat.Prime p)] {n m : ℕ}
    (v : Fin n × Fin m → ZMod p) :
    v ∈ syncSubmodule p n m ↔ ∃ α : Fin m → ZMod p, onesKronVec n α = v := Iff.rfl

/-- Every Kronecker diagonal vector $\mathbf{1}_n \otimes \alpha$ belongs to `syncSubmodule`. -/
theorem onesKronVec_mem_syncSubmodule (p : ℕ) [Fact (Nat.Prime p)] {n m : ℕ}
    (α : Fin m → ZMod p) :
    onesKronVec n α ∈ syncSubmodule p n m :=
  ⟨α, rfl⟩

/-- A state vector `v : Fin n × Fin m → ZMod p` lies in `syncSubmodule p n m` if and only if all
agent blocks `agentState v i` coincide. -/
theorem mem_syncSubmodule_iff_agentState_eq (p : ℕ) [Fact (Nat.Prime p)] {n m : ℕ}
    (v : Fin n × Fin m → ZMod p) :
    v ∈ syncSubmodule p n m ↔ ∀ i j : Fin n, agentState v i = agentState v j := by
  refine ⟨fun ⟨α, hα⟩ i j ↦ ?_, fun h ↦ ?_⟩
  · subst hα
    simp
  · by_cases hn : n = 0
    · subst hn
      refine ⟨0, agentState_ext fun i ↦ Fin.elim0 i⟩
    · have : NeZero n := ⟨hn⟩
      refine ⟨agentState v 0, agentState_ext fun i ↦ ?_⟩
      simpa using (h i 0).symm

/-- Predicate stating that the $m$-dimensional linear network $x(t+1) = A x(t)$ over
$\mathbb{F}_p = \mathrm{ZMod}\ p$ achieves synchronization: for every initial state $x_0$, there
exists $T \in \mathbb{N}$ such that $x_i(t) = x_j(t)$ for all $t \ge T$ and all agents $i, j$. -/
def AchievesSynchronization {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) : Prop :=
  ∀ x₀ : Fin n × Fin m → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
    ∀ i j : Fin n, agentState ((A ^ t) *ᵥ x₀) i = agentState ((A ^ t) *ᵥ x₀) j

/-- Definitional expansion of `AchievesSynchronization`. -/
theorem achievesSynchronization_def {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesSynchronization n m A =
      (∀ x₀ : Fin n × Fin m → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
        ∀ i j : Fin n, agentState ((A ^ t) *ᵥ x₀) i = agentState ((A ^ t) *ᵥ x₀) j) := rfl

/-- `AchievesSynchronization n m A` holds if and only if every trajectory enters and remains in
`syncSubmodule p n m`. -/
theorem achievesSynchronization_iff_mem_syncSubmodule {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesSynchronization n m A ↔
      ∀ x₀ : Fin n × Fin m → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
        (A ^ t) *ᵥ x₀ ∈ syncSubmodule p n m := by
  simp only [achievesSynchronization_def, mem_syncSubmodule_iff_agentState_eq]

/-- Predicate stating that the $m$-dimensional linear network $x(t+1) = A x(t)$ over
$\mathbb{F}_p = \mathrm{ZMod}\ p$ achieves consensus: for every initial state $x_0$, there exist a
constant agent state $\alpha \in \mathbb{F}_p^m$ and $T \in \mathbb{N}$ such that
$x(t) = \mathbf{1}_n \otimes \alpha$ for all $t \ge T$. -/
def AchievesConsensus {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) : Prop :=
  ∀ x₀ : Fin n × Fin m → ZMod p, ∃ α : Fin m → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
    (A ^ t) *ᵥ x₀ = onesKronVec n α

/-- Definitional expansion of `AchievesConsensus`. -/
theorem achievesConsensus_def {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesConsensus n m A =
      (∀ x₀ : Fin n × Fin m → ZMod p, ∃ α : Fin m → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
        (A ^ t) *ᵥ x₀ = onesKronVec n α) := rfl

end SyncDefs

/-! ### 3. Preliminaries and cycle-subspace characterizations -/

section CycleCriteria

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **Toledo's Cycle-Subspace Dimension Formula over $\mathbb{F}_p$**: if $A \in M_r(\mathbb{F}_p)$
has characteristic polynomial $P_A(\lambda) = \lambda^k f_A(\lambda)$ with $f_A(0) \ne 0$, then
$\dim_{\mathbb{F}_p}(\mathbb{C}_A) = \deg(f_A)$ and
$k = r - \dim_{\mathbb{F}_p}(\mathbb{C}_A)$. -/
theorem finrank_cycleSubmodule_eq_natDegree_zmod {r : ℕ} (A : Matrix (Fin r) (Fin r) (ZMod p))
    {k : ℕ} {fA : (ZMod p)[X]} (hchar : A.charpoly = Polynomial.X ^ k * fA)
    (hfA0 : fA.eval 0 ≠ 0) :
    Module.finrank (ZMod p) (Matrix.cycleSubmodule A) = fA.natDegree ∧
      k = r - Module.finrank (ZMod p) (Matrix.cycleSubmodule A) := by
  simpa using Matrix.finrank_cycleSubmodule_eq_natDegree A hchar hfA0

/-- Three-way nilpotent termination equivalence for $M \in M_r(\mathbb{F}_p)$:
every trajectory terminates at $0$, iff $P_M(\lambda) = \lambda^r$, iff $M$ is nilpotent. -/
theorem nilpotent_tfae_zmod {r : ℕ} (M : Matrix (Fin r) (Fin r) (ZMod p)) : List.TFAE
    [∀ w₀ : Fin r → ZMod p, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = 0,
     M.charpoly = Polynomial.X ^ r,
     IsNilpotent M] := by
  simpa using Matrix.nilpotent_tfae M

/-- Unconditional minimal-polynomial criterion for eventually constant trajectories of
$M \in M_r(\mathbb{F}_p)$: every trajectory terminates at a constant vector if and only if
$M$ is nilpotent or $\mu_{\mathbb{F}_p, M}(\lambda) = \lambda^s(\lambda - 1)$ for some
$s < r$. -/
theorem eventually_const_trajectory_iff_zmod {r : ℕ} (M : Matrix (Fin r) (Fin r) (ZMod p)) :
    (∀ w₀ : Fin r → ZMod p, ∃ α : Fin r → ZMod p, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = α) ↔
      IsNilpotent M ∨
        ∃ s < r, minpoly (ZMod p) M = Polynomial.X ^ s * (Polynomial.X - 1) := by
  simpa using Matrix.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq M

/-- Conditional minimal-polynomial criterion for eventually constant trajectories of a
non-nilpotent matrix $M \in M_r(\mathbb{F}_p)$: every trajectory terminates at a constant vector if
and only if $\mu_{\mathbb{F}_p, M}(\lambda) = \lambda^s(\lambda - 1)$ for some
$0 \le s \le r - 1$. -/
theorem eventually_const_trajectory_iff_of_not_isNilpotent_zmod {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (ZMod p)) (hM : ¬ IsNilpotent M) :
    (∀ w₀ : Fin r → ZMod p, ∃ α : Fin r → ZMod p, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = α) ↔
      ∃ s ≤ r - 1, minpoly (ZMod p) M = Polynomial.X ^ s * (Polynomial.X - 1) := by
  simpa using Matrix.eventually_const_trajectory_iff_of_not_isNilpotent M hM

private lemma pow_mul_mulVec_eq_self_of_pow_mulVec_eq_self {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι (ZMod p)} {v : ι → ZMod p} {k : ℕ}
    (hk : (A ^ k) *ᵥ v = v) (q : ℕ) :
    (A ^ (q * k)) *ᵥ v = v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm, pow_add, ← Matrix.mulVec_mulVec, ih, hk]

/-- **Cycle-Subspace Characterization of Synchronization**: network $x(t+1) = A x(t)$ over
$\mathbb{F}_p$ achieves synchronization if and only if $\mathbb{C}_A \subseteq \mathbb{S}$. -/
theorem achievesSynchronization_iff_cycleSubmodule_le (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesSynchronization n m A ↔ Matrix.cycleSubmodule A ≤ syncSubmodule p n m := by
  rw [achievesSynchronization_iff_mem_syncSubmodule]
  refine ⟨fun hsync v hv ↦ ?_, fun hle x₀ ↦ ⟨n * m, fun t ht ↦ hle ?_⟩⟩
  · obtain ⟨k, hk, hpow⟩ := (Matrix.inTransitionCycle_iff_exists_pow_eq A v).mp
      ((Matrix.mem_cycleSubmodule_iff_inTransitionCycle A v).mp hv)
    obtain ⟨T, hT⟩ := hsync v
    have hge : T ≤ (T + 1) * k := by
      calc T ≤ T + 1 := Nat.le_succ T
        _ = (T + 1) * 1 := (mul_one (T + 1)).symm
        _ ≤ (T + 1) * k := Nat.mul_le_mul_left (T + 1) hk
    have hv_eq : v = (A ^ ((T + 1) * k)) *ᵥ v :=
      (pow_mul_mulVec_eq_self_of_pow_mulVec_eq_self hpow (T + 1)).symm
    rw [hv_eq]
    exact hT ((T + 1) * k) hge
  · refine Matrix.pow_mem_cycleSubmodule_of_le A x₀ ?_
    simpa using ht

/-- **Cycle-Subspace Characterization of Consensus**: network $x(t+1) = A x(t)$ over $\mathbb{F}_p$
achieves consensus if and only if $\mathbb{C}_A \subseteq \mathbb{S}$ and
$\mathbb{C}_A = \{\beta \in \mathbb{F}_p^{n \times m} \mid A \beta = \beta\}$. -/
theorem achievesConsensus_iff_cycleSubmodule_le_and_eq_fixed (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    AchievesConsensus n m A ↔
      Matrix.cycleSubmodule A ≤ syncSubmodule p n m ∧
        ∀ β : Fin n × Fin m → ZMod p, β ∈ Matrix.cycleSubmodule A ↔ A *ᵥ β = β := by
  refine ⟨fun hcons ↦ ⟨?_, fun β ↦ ⟨fun hβ ↦ ?_, fun hfix ↦ ?_⟩⟩, fun ⟨hle, hfix⟩ x₀ ↦ ?_⟩
  · rw [← achievesSynchronization_iff_cycleSubmodule_le,
      achievesSynchronization_iff_mem_syncSubmodule]
    intro x₀
    obtain ⟨α, T, hT⟩ := hcons x₀
    exact ⟨T, fun t ht ↦ by rw [hT t ht]; exact onesKronVec_mem_syncSubmodule p α⟩
  · obtain ⟨k, hk, hpow⟩ := (Matrix.inTransitionCycle_iff_exists_pow_eq A β).mp
      ((Matrix.mem_cycleSubmodule_iff_inTransitionCycle A β).mp hβ)
    obtain ⟨α, T, hT⟩ := hcons β
    have hge : T ≤ (T + 1) * k := by
      calc T ≤ T + 1 := Nat.le_succ T
        _ = (T + 1) * 1 := (mul_one (T + 1)).symm
        _ ≤ (T + 1) * k := Nat.mul_le_mul_left (T + 1) hk
    have hge1 : T ≤ (T + 1) * k + 1 := Nat.le_succ_of_le hge
    have hβ1 : (A ^ ((T + 1) * k)) *ᵥ β = β :=
      pow_mul_mulVec_eq_self_of_pow_mulVec_eq_self hpow (T + 1)
    have hβ2 : (A ^ ((T + 1) * k + 1)) *ᵥ β = A *ᵥ β := by
      rw [add_comm ((T + 1) * k) 1, pow_add, pow_one, ← Matrix.mulVec_mulVec, hβ1]
    rw [← hβ2, hT _ hge1, ← hT _ hge, hβ1]
  · refine (Matrix.mem_cycleSubmodule_iff_inTransitionCycle A β).mpr ?_
    exact (Matrix.inTransitionCycle_iff_exists_pow_eq A β).mpr ⟨1, Nat.one_pos, by simpa using hfix⟩
  · have hmem : (A ^ (n * m)) *ᵥ x₀ ∈ Matrix.cycleSubmodule A :=
      Matrix.pow_mem_cycleSubmodule_of_le A x₀ (by simp)
    obtain ⟨α, hα⟩ := (mem_syncSubmodule_iff p _).mp (hle hmem)
    have hstep : A *ᵥ ((A ^ (n * m)) *ᵥ x₀) = (A ^ (n * m)) *ᵥ x₀ := (hfix _).mp hmem
    have hconst : ∀ q : ℕ, (A ^ (n * m + q)) *ᵥ x₀ = (A ^ (n * m)) *ᵥ x₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [← add_assoc, add_comm (n * m + q) 1, pow_add, pow_one, ← Matrix.mulVec_mulVec, ih,
          hstep]
    refine ⟨α, n * m, fun t ht ↦ ?_⟩
    rw [← Nat.add_sub_cancel' ht, hconst (t - n * m), hα]

end CycleCriteria

end Papers.arxiv_2405_07558
