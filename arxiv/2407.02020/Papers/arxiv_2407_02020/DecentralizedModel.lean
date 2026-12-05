module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Synchronized Decentralized Memory Model and Support Propagation Bounds

Formalizes Section 5.2 and Appendix C.4 (Lemma 7) of Yarmoshik, Rogozin, Kiselev, Dorin,
Gasnikov, and Kovalev, *Decentralized Optimization with Coupled Constraints* (`arXiv:2407.02020`):
the sequence Hilbert space $\ell_2(\mathbb{N})$, finite-prefix coordinate subspaces, the
synchronized three-round first-order decentralized computation and communication model with local
and shared memories $(\mathcal{M}_i(k), \mathcal{H}_i(k))$, the node support index $s_i(k)$, and
the wave-propagation support bounds along a $3m$-vertex path graph.

## Main declarations

* `SeqHilbert`, `seqBasisVec`, `seqPrefixSubspace`, `ProdSeqHilbert`, `prodPrefixSubspace`:
  sequence Hilbert space $\ell_2(\mathbb{N})$, standard basis vectors $e_k$, and finite-prefix
  subspaces $\mathrm{span}\{e_0, \dots, e_{s-1}\}$.
* `DecentralizedRound`, `FirstOrderOracleSpec`, `localMem`, `sharedMem`,
  `gradRoundCount`, `matMulRoundCount`, `commRoundCount`, `FirstOrderDecentralizedAlg`:
  synchronized discrete-time decentralized computation/communication model.
* `nodeSupportIndex`, `IsThreeGroupStructuredOracle`, `supportIndex_zero`,
  `supportIndex_grad_step`, `supportIndex_matMul_step_groupOne`,
  `supportIndex_matMul_step_groupTwo`, `supportIndex_matMul_step_groupThree`,
  `supportIndex_comm_step`: node support index $s_i(k)$ and single-step transition inequalities.
* `waveFrontBound`, `waveFrontBound_two_mul_mul`, `waveFrontBound_two_mul_add_one_mul`,
  `supportIndex_le_waveFrontBound`, `supportIndex_le_two_add_comm_div`,
  `supportIndex_le_two_add_matMul`, `iterate_coord_eq_zero_of_two_add_comm_div_le`,
  `iterate_coord_eq_zero_of_two_add_matMul_le`: information-flow wave invariants and Lemma 7
  support bounds on `SimpleGraph.pathGraph (3 * m)`.

## Source correspondence

* Section 5.2 (`\label{subsec:lower_bounds}`, lines 601–620): `DecentralizedRound`,
  `FirstOrderOracleSpec`, `localMem`, `sharedMem`, `gradRoundCount`, `matMulRoundCount`,
  `commRoundCount`, `FirstOrderDecentralizedAlg`.
* Appendix C.4 (`\label{eq:nonzero_components_bound}`, lines 1104–1184): `nodeSupportIndex`,
  `IsThreeGroupStructuredOracle`, `supportIndex_grad_step`, `supportIndex_matMul_step_groupOne`,
  `supportIndex_matMul_step_groupTwo`, `supportIndex_matMul_step_groupThree`,
  `supportIndex_comm_step`, `waveFrontBound`, `waveFrontBound_two_mul_mul`,
  `waveFrontBound_two_mul_add_one_mul`, `supportIndex_le_two_add_comm_div`,
  `supportIndex_le_two_add_matMul`, `iterate_coord_eq_zero_of_two_add_comm_div_le`,
  `iterate_coord_eq_zero_of_two_add_matMul_le`.

## Formalization Notes

* In Section 5.2 (`main.tex:614`), the displayed `.matMul` memory update writes
  $\mathcal{M}_i(k+1) = \mathrm{Span}\{\mathbf{A}_i^\top b_i,
  \mathbf{A}_i^\top y : y \in \mathcal{H}_i(k)\}$
  and $\mathcal{H}_i(k+1) = \mathrm{Span}\{b_i, \mathbf{A}_i x : x \in \mathcal{M}_i(k)\}$,
  omitting $\mathcal{M}_i(k)$ and $\mathcal{H}_i(k)$ from the spans (which would clear prior memory
  on nodes with $\mathbf{A}_i = 0$). `localMem` and `sharedMem` retain `localMem G spec sched k i`
  and `sharedMem G spec sched k i` in `.matMul` rounds (`localMem_le_succ`, `sharedMem_le_succ`),
  yielding monotone memories and a strictly larger algorithm class while preserving Lemma 7's
  exact prefix support bounds.
-/

public section

open Set SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

/-! ### 1. Sequence Hilbert Carrier and Finite-Prefix Subspaces -/

/-- The real sequence Hilbert space $\ell_2(\mathbb{N})$. -/
abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The $k$-th standard unit basis vector $e_k \in \ell_2(\mathbb{N})$ (0-indexed). -/
noncomputable def seqBasisVec (k : ℕ) : SeqHilbert :=
  lp.single 2 k (1 : ℝ)

/-- Definitional unfolding of `seqBasisVec`. -/
theorem seqBasisVec_def (k : ℕ) :
    seqBasisVec k = lp.single 2 k (1 : ℝ) := by
  unfold seqBasisVec; rfl

/-- Coordinate evaluation of `seqBasisVec`. -/
@[simp, grind =]
theorem seqBasisVec_apply (k j : ℕ) :
    seqBasisVec k j = if j = k then 1 else 0 := by
  simp [seqBasisVec, lp.single_apply, Pi.single_apply]

/-- Self-coordinate evaluation of `seqBasisVec`. -/
theorem seqBasisVec_apply_self (k : ℕ) :
    seqBasisVec k k = 1 := by
  simp

/-- Off-diagonal coordinate evaluation of `seqBasisVec`. -/
theorem seqBasisVec_apply_ne {k j : ℕ} (h : j ≠ k) :
    seqBasisVec k j = 0 := by
  simp [h]

/-- Finite-prefix subspace $\mathrm{span}\{e_0, \dots, e_{s-1}\} \subseteq \ell_2(\mathbb{N})$. -/
noncomputable def seqPrefixSubspace (s : ℕ) : Submodule ℝ SeqHilbert :=
  Submodule.span ℝ (seqBasisVec '' Set.Iio s)

/-- Definitional unfolding of `seqPrefixSubspace`. -/
theorem seqPrefixSubspace_def (s : ℕ) :
    seqPrefixSubspace s = Submodule.span ℝ (seqBasisVec '' Set.Iio s) := by
  unfold seqPrefixSubspace; rfl

/-- Any basis vector $e_j$ with $j < s$ lies in `seqPrefixSubspace s`. -/
theorem seqBasisVec_mem_seqPrefixSubspace {j s : ℕ} (hj : j < s) :
    seqBasisVec j ∈ seqPrefixSubspace s :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- The $0$-th prefix subspace is trivial. -/
@[simp, grind =]
theorem seqPrefixSubspace_zero :
    seqPrefixSubspace 0 = ⊥ := by
  simp [seqPrefixSubspace]

/-- Monotonicity of `seqPrefixSubspace` in the prefix length $s$. -/
theorem seqPrefixSubspace_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    seqPrefixSubspace s₁ ≤ seqPrefixSubspace s₂ :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

private noncomputable def coordZeroFromSubmodule (s : ℕ) : Submodule ℝ SeqHilbert where
  carrier := {z : SeqHilbert | ∀ k : ℕ, s ≤ k → z k = 0}
  add_mem' ha hb k hk := by
    simp [ha k hk, hb k hk]
  zero_mem' _ _ := by simp
  smul_mem' c _ hz k hk := by
    simp [hz k hk]

/-- Membership in `seqPrefixSubspace s` is equivalent to vanishing on all coordinates $k \ge s$. -/
@[simp, grind =]
theorem mem_seqPrefixSubspace_iff_eq_zero_of_le {s : ℕ} {z : SeqHilbert} :
    z ∈ seqPrefixSubspace s ↔ ∀ k : ℕ, s ≤ k → z k = 0 := by
  constructor
  · intro hz
    have hle : seqPrefixSubspace s ≤ coordZeroFromSubmodule s := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩ k hk
      have hjlt : j < s := Set.mem_Iio.mp hj
      exact seqBasisVec_apply_ne (by omega)
    exact hle hz
  · intro hz
    have hsum : (∑ j ∈ Finset.range s, z j • seqBasisVec j) ∈ seqPrefixSubspace s :=
      Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (seqBasisVec_mem_seqPrefixSubspace (Finset.mem_range.mp hj))
    have heq : z = ∑ j ∈ Finset.range s, z j • seqBasisVec j := by
      ext k
      rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqBasisVec_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hk : k < s
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [Ne.symm hjk]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hk))
      · have hzero : ∀ j ∈ Finset.range s, (if k = j then z j else 0) = 0 := by
          intro j hj
          have hjlt : j < s := Finset.mem_range.mp hj
          simp [show k ≠ j by omega]
        rw [Finset.sum_eq_zero hzero]
        exact hz k (by omega)
    rwa [heq]

/-- Order-embedding characterization of `seqPrefixSubspace`. -/
theorem seqPrefixSubspace_le_iff {s₁ s₂ : ℕ} :
    seqPrefixSubspace s₁ ≤ seqPrefixSubspace s₂ ↔ s₁ ≤ s₂ := by
  refine ⟨fun hle ↦ ?_, seqPrefixSubspace_mono⟩
  by_contra hlt
  have hs₂ : s₂ < s₁ := by omega
  have hmem : seqBasisVec s₂ ∈ seqPrefixSubspace s₂ :=
    hle (seqBasisVec_mem_seqPrefixSubspace hs₂)
  have hzero := (mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem) s₂ le_rfl
  simp at hzero

/-- Product sequence Hilbert space $\ell_2(\mathbb{N}) \times_2 \ell_2(\mathbb{N})$ for local
primal pairs $(p_i, t_i)$. -/
abbrev ProdSeqHilbert : Type := WithLp 2 (SeqHilbert × SeqHilbert)

/-- Product prefix subspace $\mathrm{span}\{e_0, \dots, e_{s-1}\}^2$. -/
noncomputable def prodPrefixSubspace (s : ℕ) : Submodule ℝ ProdSeqHilbert where
  carrier := {x : ProdSeqHilbert | x.ofLp.1 ∈ seqPrefixSubspace s ∧ x.ofLp.2 ∈ seqPrefixSubspace s}
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  zero_mem' := by simp
  smul_mem' c _ hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2⟩

/-- Membership characterization for `prodPrefixSubspace`. -/
@[simp, grind =]
theorem mem_prodPrefixSubspace_iff {s : ℕ} {x : ProdSeqHilbert} :
    x ∈ prodPrefixSubspace s ↔ x.ofLp.1 ∈ seqPrefixSubspace s ∧ x.ofLp.2 ∈ seqPrefixSubspace s :=
  Iff.rfl

/-- The $0$-th product prefix subspace is trivial. -/
@[simp, grind =]
theorem prodPrefixSubspace_zero :
    prodPrefixSubspace 0 = ⊥ := by
  ext x
  simp only [mem_prodPrefixSubspace_iff, seqPrefixSubspace_zero, Submodule.mem_bot,
    WithLp.ext_iff, Prod.ext_iff, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]

/-- Monotonicity of `prodPrefixSubspace` in the prefix length $s$. -/
theorem prodPrefixSubspace_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    prodPrefixSubspace s₁ ≤ prodPrefixSubspace s₂ := fun _ hx ↦
  ⟨seqPrefixSubspace_mono h hx.1, seqPrefixSubspace_mono h hx.2⟩

/-- Order-embedding characterization of `prodPrefixSubspace`. -/
theorem prodPrefixSubspace_le_iff {s₁ s₂ : ℕ} :
    prodPrefixSubspace s₁ ≤ prodPrefixSubspace s₂ ↔ s₁ ≤ s₂ := by
  refine ⟨fun hle ↦ ?_, prodPrefixSubspace_mono⟩
  rw [← seqPrefixSubspace_le_iff]
  intro z hz
  have hmem : WithLp.toLp 2 (z, (0 : SeqHilbert)) ∈ prodPrefixSubspace s₁ :=
    ⟨hz, Submodule.zero_mem _⟩
  exact (hle hmem).1

/-! ### 2. Synchronized First-Order Decentralized Computation and Communication Model -/

/-- Round types in the synchronized decentralized oracle model: local gradient computation, local
matrix multiplication by $A_i$ and $A_i^\top$, or neighbor communication. -/
inductive DecentralizedRound : Type
  | grad
  | matMul
  | comm
  deriving DecidableEq, Repr

/-- First-order oracle and linear constraint specification for an $n$-node decentralized problem
with local primal space `E` and shared constraint space `H`: local objective and conjugate
gradients `gradSet`, local transpose/primal operators `matMulPrimal` and `matMulDual`, and local
right-hand side vectors `b`. -/
structure FirstOrderOracleSpec (n : ℕ) (E H : Type*) : Type _ where
  /-- Set of local gradient and conjugate-gradient vectors $\{\nabla f_i(x), \nabla f_i^*(x)\}$. -/
  gradSet : Fin n → E → Set E
  /-- Local adjoint matrix action $y \mapsto A_i^\top y$ from shared to local memory. -/
  matMulPrimal : Fin n → H → E
  /-- Local matrix action $x \mapsto A_i x$ from local to shared memory. -/
  matMulDual : Fin n → E → H
  /-- Local affine constraint right-hand side $b_i \in H$. -/
  b : Fin n → H

private noncomputable def memPair {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n))
    (spec : FirstOrderOracleSpec n E H) (sched : ℕ → DecentralizedRound) :
    ℕ → (Fin n → Submodule ℝ E) × (Fin n → Submodule ℝ H)
  | 0 => (fun _ ↦ ⊥, fun _ ↦ ⊥)
  | k + 1 =>
    let prev := memPair G spec sched k
    match sched k with
    | .grad =>
      (fun i ↦ Submodule.span ℝ ((prev.1 i : Set E) ∪
        ⋃ x ∈ prev.1 i, spec.gradSet i x), prev.2)
    | .matMul =>
      (fun i ↦ Submodule.span ℝ ((prev.1 i : Set E) ∪
        ({spec.matMulPrimal i (spec.b i)} ∪
          (spec.matMulPrimal i '' (prev.2 i : Set H)))),
       fun i ↦ Submodule.span ℝ ((prev.2 i : Set H) ∪
        ({spec.b i} ∪
          (spec.matMulDual i '' (prev.1 i : Set E)))))
    | .comm =>
      (prev.1, fun i ↦ ⨆ j ∈ insert i (G.neighborSet i), prev.2 j)

/-- Non-shared local memory $\mathcal{M}_i(k) \subseteq E$ of node $i$ at step $k$. -/
noncomputable def localMem {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin n) : Submodule ℝ E :=
  (memPair G spec sched k).1 i

/-- Shared communication memory $\mathcal{H}_i(k) \subseteq H$ of node $i$ at step $k$. -/
noncomputable def sharedMem {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin n) : Submodule ℝ H :=
  (memPair G spec sched k).2 i

/-- Initial local memory $\mathcal{M}_i(0) = \{0\}$. -/
@[simp, grind =]
theorem localMem_zero {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (i : Fin n) :
    localMem G spec sched 0 i = ⊥ := by
  simp [localMem, memPair]

/-- Initial shared memory $\mathcal{H}_i(0) = \{0\}$. -/
@[simp, grind =]
theorem sharedMem_zero {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (i : Fin n) :
    sharedMem G spec sched 0 i = ⊥ := by
  simp [sharedMem, memPair]

/-- Local memory update at a gradient computation round. -/
@[simp, grind =]
theorem localMem_succ_grad {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .grad) (i : Fin n) :
    localMem G spec sched (k + 1) i =
      Submodule.span ℝ ((localMem G spec sched k i : Set E) ∪
        ⋃ x ∈ localMem G spec sched k i, spec.gradSet i x) := by
  simp [localMem, memPair, hk]

/-- Shared memory invariance at a gradient computation round. -/
@[simp, grind =]
theorem sharedMem_succ_grad {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .grad) (i : Fin n) :
    sharedMem G spec sched (k + 1) i = sharedMem G spec sched k i := by
  simp [sharedMem, memPair, hk]

/-- Local memory update at a matrix multiplication round. -/
@[simp, grind =]
theorem localMem_succ_matMul {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .matMul) (i : Fin n) :
    localMem G spec sched (k + 1) i =
      Submodule.span ℝ ((localMem G spec sched k i : Set E) ∪
        ({spec.matMulPrimal i (spec.b i)} ∪
          (spec.matMulPrimal i '' (sharedMem G spec sched k i : Set H)))) := by
  simp [localMem, sharedMem, memPair, hk]

/-- Shared memory update at a matrix multiplication round. -/
@[simp, grind =]
theorem sharedMem_succ_matMul {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .matMul) (i : Fin n) :
    sharedMem G spec sched (k + 1) i =
      Submodule.span ℝ ((sharedMem G spec sched k i : Set H) ∪
        ({spec.b i} ∪
          (spec.matMulDual i '' (localMem G spec sched k i : Set E)))) := by
  simp [localMem, sharedMem, memPair, hk]

/-- Local memory invariance at a communication round. -/
@[simp, grind =]
theorem localMem_succ_comm {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .comm) (i : Fin n) :
    localMem G spec sched (k + 1) i = localMem G spec sched k i := by
  simp [localMem, memPair, hk]

/-- Shared memory update at a communication round. -/
@[simp, grind =]
theorem sharedMem_succ_comm {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .comm) (i : Fin n) :
    sharedMem G spec sched (k + 1) i =
      ⨆ j ∈ insert i (G.neighborSet i), sharedMem G spec sched k j := by
  simp [sharedMem, memPair, hk]

/-- Single-step monotonicity of non-shared local memory $\mathcal{M}_i(k) \le \mathcal{M}_i(k+1)$.
-/
theorem localMem_le_succ {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin n) :
    localMem G spec sched k i ≤ localMem G spec sched (k + 1) i := by
  cases h : sched k with
  | grad =>
    rw [localMem_succ_grad G spec h i]
    exact fun x hx ↦ Submodule.subset_span (Or.inl hx)
  | matMul =>
    rw [localMem_succ_matMul G spec h i]
    exact fun x hx ↦ Submodule.subset_span (Or.inl hx)
  | comm =>
    rw [localMem_succ_comm G spec h i]

/-- Single-step monotonicity of shared memory $\mathcal{H}_i(k) \le \mathcal{H}_i(k+1)$. -/
theorem sharedMem_le_succ {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin n) :
    sharedMem G spec sched k i ≤ sharedMem G spec sched (k + 1) i := by
  cases h : sched k with
  | grad =>
    rw [sharedMem_succ_grad G spec h i]
  | matMul =>
    rw [sharedMem_succ_matMul G spec h i]
    exact fun y hy ↦ Submodule.subset_span (Or.inl hy)
  | comm =>
    rw [sharedMem_succ_comm G spec h i]
    exact le_iSup₂_of_le i (Set.mem_insert i _) le_rfl

/-- Multi-step monotonicity of non-shared local memory $\mathcal{M}_i(k)$ in $k$. -/
theorem localMem_mono {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin n) :
    localMem G spec sched k₁ i ≤ localMem G spec sched k₂ i :=
  Nat.rel_of_forall_rel_succ_of_le_of_le (· ≤ ·)
    (fun m _ ↦ localMem_le_succ G spec sched m i) zero_le hk

/-- Multi-step monotonicity of shared memory $\mathcal{H}_i(k)$ in $k$. -/
theorem sharedMem_mono {n : ℕ} {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n)) (spec : FirstOrderOracleSpec n E H)
    (sched : ℕ → DecentralizedRound) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin n) :
    sharedMem G spec sched k₁ i ≤ sharedMem G spec sched k₂ i :=
  Nat.rel_of_forall_rel_succ_of_le_of_le (· ≤ ·)
    (fun m _ ↦ sharedMem_le_succ G spec sched m i) zero_le hk

/-- Number of gradient computation rounds performed during steps `0, ..., k - 1`. -/
def gradRoundCount (sched : ℕ → DecentralizedRound) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gradRoundCount sched k + if sched k = .grad then 1 else 0

/-- Initial gradient round count is zero. -/
@[simp, grind =]
theorem gradRoundCount_zero (sched : ℕ → DecentralizedRound) :
    gradRoundCount sched 0 = 0 := by
  simp [gradRoundCount]

/-- Step recurrence for `gradRoundCount`. -/
@[simp, grind =]
theorem gradRoundCount_succ (sched : ℕ → DecentralizedRound) (k : ℕ) :
    gradRoundCount sched (k + 1) =
      gradRoundCount sched k + if sched k = .grad then 1 else 0 := by
  simp [gradRoundCount]

/-- Number of matrix multiplication rounds performed during steps `0, ..., k - 1`. -/
def matMulRoundCount (sched : ℕ → DecentralizedRound) : ℕ → ℕ
  | 0 => 0
  | k + 1 => matMulRoundCount sched k + if sched k = .matMul then 1 else 0

/-- Initial matrix multiplication round count is zero. -/
@[simp, grind =]
theorem matMulRoundCount_zero (sched : ℕ → DecentralizedRound) :
    matMulRoundCount sched 0 = 0 := by
  simp [matMulRoundCount]

/-- Step recurrence for `matMulRoundCount`. -/
@[simp, grind =]
theorem matMulRoundCount_succ (sched : ℕ → DecentralizedRound) (k : ℕ) :
    matMulRoundCount sched (k + 1) =
      matMulRoundCount sched k + if sched k = .matMul then 1 else 0 := by
  simp [matMulRoundCount]

/-- Number of communication rounds performed during steps `0, ..., k - 1`. -/
def commRoundCount (sched : ℕ → DecentralizedRound) : ℕ → ℕ
  | 0 => 0
  | k + 1 => commRoundCount sched k + if sched k = .comm then 1 else 0

/-- Initial communication round count is zero. -/
@[simp, grind =]
theorem commRoundCount_zero (sched : ℕ → DecentralizedRound) :
    commRoundCount sched 0 = 0 := by
  simp [commRoundCount]

/-- Step recurrence for `commRoundCount`. -/
@[simp, grind =]
theorem commRoundCount_succ (sched : ℕ → DecentralizedRound) (k : ℕ) :
    commRoundCount sched (k + 1) =
      commRoundCount sched k + if sched k = .comm then 1 else 0 := by
  simp [commRoundCount]

/-- Partition identity: every step is one of gradient, matrix multiplication, or communication. -/
theorem roundCount_sum_eq (sched : ℕ → DecentralizedRound) (k : ℕ) :
    gradRoundCount sched k + matMulRoundCount sched k + commRoundCount sched k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases h : sched k <;> simp [h] <;> omega

/-- A synchronized first-order decentralized algorithm operating over communication graph `G`
and oracle specification `spec`. -/
structure FirstOrderDecentralizedAlg (n : ℕ) {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (G : SimpleGraph (Fin n))
    (spec : FirstOrderOracleSpec n E H) : Type _ where
  /-- Round schedule selecting gradient, matrix multiplication, or communication at each step. -/
  sched : ℕ → DecentralizedRound
  /-- Node local iterates $x_i^k \in E$ at step $k$. -/
  iterate : ℕ → Fin n → E
  /-- Adaptivity condition: each iterate belongs to the node's current local memory. -/
  adapted : ∀ k : ℕ, ∀ i : Fin n, iterate k i ∈ localMem G spec sched k i

/-! ### 3. Support Index and Single-Step Propagation Bounds -/

/-- Maximum nonzero coordinate index $s_i(k)$ of local memory `M` and shared memory `H`, equal to
`0` when both memories are trivial and otherwise the least `s ≥ 1` whose prefix subspaces contain
both `H` and `M` (defaulting to `0` if unbounded). -/
noncomputable def nodeSupportIndex (M : Submodule ℝ ProdSeqHilbert)
    (H : Submodule ℝ SeqHilbert) : ℕ := by
  classical
  exact if M ≤ ⊥ ∧ H ≤ ⊥ then 0
  else if h : ∃ s : ℕ, 1 ≤ s ∧ H ≤ seqPrefixSubspace s ∧ M ≤ prodPrefixSubspace s
  then Nat.find h else 0

/-- The support index of trivial memories `(⊥, ⊥)` is `0`. -/
@[simp]
theorem nodeSupportIndex_bot :
    nodeSupportIndex ⊥ ⊥ = 0 := by
  classical
  simp [nodeSupportIndex]

/-- If `H ≤ seqPrefixSubspace s` and `M ≤ prodPrefixSubspace s`, then `nodeSupportIndex M H ≤ s`. -/
theorem nodeSupportIndex_le_of_le {M : Submodule ℝ ProdSeqHilbert} {H : Submodule ℝ SeqHilbert}
    {s : ℕ} (hH : H ≤ seqPrefixSubspace s) (hM : M ≤ prodPrefixSubspace s) :
    nodeSupportIndex M H ≤ s := by
  classical
  unfold nodeSupportIndex
  split_ifs with hbot hex
  · exact Nat.zero_le s
  · exact Nat.find_min' hex ⟨by
      by_contra hs
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [seqPrefixSubspace_zero, prodPrefixSubspace_zero] at hH hM
      exact hbot ⟨hM, hH⟩, hH, hM⟩
  · exact Nat.zero_le s

/-- If `M` and `H` have finite prefix support and `nodeSupportIndex M H ≤ s`, then `H` is
contained in `seqPrefixSubspace s`. -/
theorem le_seqPrefixSubspace_of_nodeSupportIndex_le {M : Submodule ℝ ProdSeqHilbert}
    {H : Submodule ℝ SeqHilbert} {s₀ s : ℕ}
    (hH₀ : H ≤ seqPrefixSubspace s₀) (hM₀ : M ≤ prodPrefixSubspace s₀)
    (hs : nodeSupportIndex M H ≤ s) :
    H ≤ seqPrefixSubspace s := by
  classical
  unfold nodeSupportIndex at hs
  split_ifs at hs with hbot hex
  · exact le_trans hbot.2 bot_le
  · exact le_trans (Nat.find_spec hex).2.1 (seqPrefixSubspace_mono hs)
  · exfalso
    refine hex ⟨max s₀ 1, le_max_right _ _, ?_, ?_⟩
    · exact le_trans hH₀ (seqPrefixSubspace_mono (le_max_left _ _))
    · exact le_trans hM₀ (prodPrefixSubspace_mono (le_max_left _ _))

/-- If `M` and `H` have finite prefix support and `nodeSupportIndex M H ≤ s`, then `M` is
contained in `prodPrefixSubspace s`. -/
theorem le_prodPrefixSubspace_of_nodeSupportIndex_le {M : Submodule ℝ ProdSeqHilbert}
    {H : Submodule ℝ SeqHilbert} {s₀ s : ℕ}
    (hH₀ : H ≤ seqPrefixSubspace s₀) (hM₀ : M ≤ prodPrefixSubspace s₀)
    (hs : nodeSupportIndex M H ≤ s) :
    M ≤ prodPrefixSubspace s := by
  classical
  unfold nodeSupportIndex at hs
  split_ifs at hs with hbot hex
  · exact le_trans hbot.1 bot_le
  · exact le_trans (Nat.find_spec hex).2.2 (prodPrefixSubspace_mono hs)
  · exfalso
    refine hex ⟨max s₀ 1, le_max_right _ _, ?_, ?_⟩
    · exact le_trans hH₀ (seqPrefixSubspace_mono (le_max_left _ _))
    · exact le_trans hM₀ (prodPrefixSubspace_mono (le_max_left _ _))

/-- Support-propagation structure of the three-group adversarial instance on `3 * m` nodes,
partitioned into $V_1 = \{i < m\}$, $V_2 = \{m \le i < 2m\}$, and $V_3 = \{2m \le i < 3m\}$. -/
structure IsThreeGroupStructuredOracle (m : ℕ)
    (spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert) : Prop where
  /-- Zero constraint right-hand side $b_i = 0$. -/
  b_eq_zero : ∀ i : Fin (3 * m), spec.b i = 0
  /-- Local gradient and conjugate gradient calls expand support by at most 1 coordinate. -/
  gradSet_maps_prefix : ∀ (i : Fin (3 * m)) (s : ℕ) {x : ProdSeqHilbert},
    x ∈ prodPrefixSubspace s →
      spec.gradSet i x ⊆ (prodPrefixSubspace (max s 1) : Set ProdSeqHilbert)
  /-- Group $V_1$ ($i < m$) primal matrix multiplication maps prefix $s$ to
  $\max(s, 1) + (1 - \max(s, 1) \bmod 2)$. -/
  matMulPrimal_maps_groupOne : ∀ (i : Fin (3 * m)), i.val < m → ∀ (s : ℕ) {y : SeqHilbert},
    y ∈ seqPrefixSubspace s →
      spec.matMulPrimal i y ∈ prodPrefixSubspace (max s 1 + (1 - (max s 1) % 2))
  /-- Group $V_1$ ($i < m$) dual matrix multiplication maps prefix $s$ to
  $\max(s, 1) + (1 - \max(s, 1) \bmod 2)$. -/
  matMulDual_maps_groupOne : ∀ (i : Fin (3 * m)), i.val < m → ∀ (s : ℕ) {x : ProdSeqHilbert},
    x ∈ prodPrefixSubspace s →
      spec.matMulDual i x ∈ seqPrefixSubspace (max s 1 + (1 - (max s 1) % 2))
  /-- Group $V_2$ ($m \le i < 2m$) has zero primal operator $A_i^\top = 0$. -/
  matMulPrimal_eq_zero_groupTwo : ∀ (i : Fin (3 * m)), m ≤ i.val → i.val < 2 * m →
    ∀ y : SeqHilbert, spec.matMulPrimal i y = 0
  /-- Group $V_2$ ($m \le i < 2m$) has zero dual operator $A_i = 0$. -/
  matMulDual_eq_zero_groupTwo : ∀ (i : Fin (3 * m)), m ≤ i.val → i.val < 2 * m →
    ∀ x : ProdSeqHilbert, spec.matMulDual i x = 0
  /-- Group $V_3$ ($2m \le i$) primal matrix multiplication maps prefix $s$ to $s + s \bmod 2$. -/
  matMulPrimal_maps_groupThree : ∀ (i : Fin (3 * m)), 2 * m ≤ i.val → ∀ (s : ℕ) {y : SeqHilbert},
    y ∈ seqPrefixSubspace s → spec.matMulPrimal i y ∈ prodPrefixSubspace (s + s % 2)
  /-- Group $V_3$ ($2m \le i$) dual matrix multiplication maps prefix $s$ to $s + s \bmod 2$. -/
  matMulDual_maps_groupThree : ∀ (i : Fin (3 * m)), 2 * m ≤ i.val → ∀ (s : ℕ) {x : ProdSeqHilbert},
    x ∈ prodPrefixSubspace s → spec.matMulDual i x ∈ seqPrefixSubspace (s + s % 2)

private def HasBoundedPrefixSupport {n : ℕ} (G : SimpleGraph (Fin n))
    (spec : FirstOrderOracleSpec n ProdSeqHilbert SeqHilbert)
    (sched : ℕ → DecentralizedRound) (k : ℕ) : Prop :=
  ∀ i : Fin n, ∃ s : ℕ,
    sharedMem G spec sched k i ≤ seqPrefixSubspace s ∧
    localMem G spec sched k i ≤ prodPrefixSubspace s

private theorem hasBoundedPrefixSupport_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (spec : FirstOrderOracleSpec n ProdSeqHilbert SeqHilbert) (sched : ℕ → DecentralizedRound) :
    HasBoundedPrefixSupport G spec sched 0 :=
  fun _ ↦ ⟨0, by simp⟩

private theorem step_prefix_inclusions {m : ℕ} (G : SimpleGraph (Fin (3 * m))) [DecidableRel G.Adj]
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (sched : ℕ → DecentralizedRound) (k : ℕ)
    (hb : HasBoundedPrefixSupport G spec sched k) :
    ∀ i : Fin (3 * m),
      let s := nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i)
      match sched k with
      | .grad =>
        sharedMem G spec sched (k + 1) i ≤ seqPrefixSubspace (max s 1) ∧
        localMem G spec sched (k + 1) i ≤ prodPrefixSubspace (max s 1)
      | .matMul =>
        if i.val < m then
          let s' := max s 1 + (1 - (max s 1) % 2)
          sharedMem G spec sched (k + 1) i ≤ seqPrefixSubspace s' ∧
          localMem G spec sched (k + 1) i ≤ prodPrefixSubspace s'
        else if i.val < 2 * m then
          sharedMem G spec sched (k + 1) i ≤ seqPrefixSubspace s ∧
          localMem G spec sched (k + 1) i ≤ prodPrefixSubspace s
        else
          let s' := s + s % 2
          sharedMem G spec sched (k + 1) i ≤ seqPrefixSubspace s' ∧
          localMem G spec sched (k + 1) i ≤ prodPrefixSubspace s'
      | .comm =>
        let S := Finset.univ.sup (fun j : Fin (3 * m) ↦
          if j ∈ insert i (G.neighborSet i) then
            nodeSupportIndex (localMem G spec sched k j) (sharedMem G spec sched k j)
          else 0)
        sharedMem G spec sched (k + 1) i ≤ seqPrefixSubspace S ∧
        localMem G spec sched (k + 1) i ≤ prodPrefixSubspace S := by
  intro i
  obtain ⟨s₀, hH₀, hM₀⟩ := hb i
  set s := nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i)
  have hHs : sharedMem G spec sched k i ≤ seqPrefixSubspace s :=
    le_seqPrefixSubspace_of_nodeSupportIndex_le hH₀ hM₀ le_rfl
  have hMs : localMem G spec sched k i ≤ prodPrefixSubspace s :=
    le_prodPrefixSubspace_of_nodeSupportIndex_le hH₀ hM₀ le_rfl
  cases hsched : sched k
  · dsimp only
    rw [sharedMem_succ_grad G spec hsched i, localMem_succ_grad G spec hsched i]
    refine ⟨le_trans hHs (seqPrefixSubspace_mono (le_max_left _ _)), Submodule.span_le.mpr ?_⟩
    rintro x (hx | hx)
    · exact prodPrefixSubspace_mono (le_max_left _ _) (hMs hx)
    · rw [Set.mem_iUnion₂] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact hspec.gradSet_maps_prefix i s (hMs hy) hxy
  · dsimp only
    rw [sharedMem_succ_matMul G spec hsched i, localMem_succ_matMul G spec hsched i]
    split_ifs with h1 h2
    · have hmax1 : max (max s 1) 1 = max s 1 := max_eq_left (le_max_right _ _)
      have hH1 : sharedMem G spec sched k i ≤ seqPrefixSubspace (max s 1) :=
        le_trans hHs (seqPrefixSubspace_mono (le_max_left _ _))
      have hM1 : localMem G spec sched k i ≤ prodPrefixSubspace (max s 1) :=
        le_trans hMs (prodPrefixSubspace_mono (le_max_left _ _))
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro z (hz | rfl | ⟨x, hx, rfl⟩)
        · exact seqPrefixSubspace_mono (by omega) (hHs hz)
        · rw [hspec.b_eq_zero i]
          exact Submodule.zero_mem _
        · rw [← hmax1]
          exact hspec.matMulDual_maps_groupOne i h1 (max s 1) (hM1 hx)
      · rintro x (hx | rfl | ⟨y, hy, rfl⟩)
        · exact prodPrefixSubspace_mono (by omega) (hMs hx)
        · rw [hspec.b_eq_zero i]
          have h0 : (0 : SeqHilbert) ∈ seqPrefixSubspace (max s 1) := Submodule.zero_mem _
          rw [← hmax1]
          exact hspec.matMulPrimal_maps_groupOne i h1 (max s 1) h0
        · rw [← hmax1]
          exact hspec.matMulPrimal_maps_groupOne i h1 (max s 1) (hH1 hy)
    · have hm : m ≤ i.val := by omega
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro z (hz | rfl | ⟨x, _, rfl⟩)
        · exact hHs hz
        · rw [hspec.b_eq_zero i]
          exact Submodule.zero_mem _
        · rw [hspec.matMulDual_eq_zero_groupTwo i hm h2 x]
          exact Submodule.zero_mem _
      · rintro x (hx | rfl | ⟨y, _, rfl⟩)
        · exact hMs hx
        · rw [hspec.matMulPrimal_eq_zero_groupTwo i hm h2 (spec.b i)]
          exact Submodule.zero_mem _
        · rw [hspec.matMulPrimal_eq_zero_groupTwo i hm h2 y]
          exact Submodule.zero_mem _
    · have hm : 2 * m ≤ i.val := by omega
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro z (hz | rfl | ⟨x, hx, rfl⟩)
        · exact seqPrefixSubspace_mono (by omega) (hHs hz)
        · rw [hspec.b_eq_zero i]
          exact Submodule.zero_mem _
        · exact hspec.matMulDual_maps_groupThree i hm s (hMs hx)
      · rintro x (hx | rfl | ⟨y, hy, rfl⟩)
        · exact prodPrefixSubspace_mono (by omega) (hMs hx)
        · rw [hspec.b_eq_zero i]
          have h0 : (0 : SeqHilbert) ∈ seqPrefixSubspace s := Submodule.zero_mem _
          exact hspec.matMulPrimal_maps_groupThree i hm s h0
        · exact hspec.matMulPrimal_maps_groupThree i hm s (hHs hy)
  · dsimp only
    rw [sharedMem_succ_comm G spec hsched i, localMem_succ_comm G spec hsched i]
    set S := Finset.univ.sup (fun j : Fin (3 * m) ↦
      if j ∈ insert i (G.neighborSet i) then
        nodeSupportIndex (localMem G spec sched k j) (sharedMem G spec sched k j)
      else 0)
    refine ⟨?_, ?_⟩
    · refine iSup₂_le fun j hj ↦ ?_
      obtain ⟨sⱼ₀, hHj₀, hMj₀⟩ := hb j
      set sⱼ := nodeSupportIndex (localMem G spec sched k j) (sharedMem G spec sched k j)
      have hHj : sharedMem G spec sched k j ≤ seqPrefixSubspace sⱼ :=
        le_seqPrefixSubspace_of_nodeSupportIndex_le hHj₀ hMj₀ le_rfl
      have hsⱼ_le : sⱼ ≤ S := by
        have hle := Finset.le_sup (f := fun u : Fin (3 * m) ↦
          if u ∈ insert i (G.neighborSet i) then
            nodeSupportIndex (localMem G spec sched k u) (sharedMem G spec sched k u)
          else 0) (Finset.mem_univ j)
        simp only [hj, ↓reduceIte] at hle
        exact hle
      exact le_trans hHj (seqPrefixSubspace_mono hsⱼ_le)
    · have hsi_le : s ≤ S := by
        have hle := Finset.le_sup (f := fun u : Fin (3 * m) ↦
          if u ∈ insert i (G.neighborSet i) then
            nodeSupportIndex (localMem G spec sched k u) (sharedMem G spec sched k u)
          else 0) (Finset.mem_univ i)
        simp only [Set.mem_insert, ↓reduceIte] at hle
        exact hle
      exact le_trans hMs (prodPrefixSubspace_mono hsi_le)

private theorem hasBoundedPrefixSupport_of_structured {m : ℕ}
    (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec) (sched : ℕ → DecentralizedRound) (k : ℕ) :
    HasBoundedPrefixSupport G spec sched k := by
  classical
  induction k with
  | zero => exact hasBoundedPrefixSupport_zero G spec sched
  | succ k ih =>
    intro i
    have hstep := step_prefix_inclusions G hspec sched k ih i
    cases hsched : sched k <;> simp only [hsched] at hstep
    · exact ⟨_, hstep⟩
    · split_ifs at hstep <;> exact ⟨_, hstep⟩
    · exact ⟨_, hstep⟩

/-- At step `0`, the support index of every node is `0`. -/
theorem supportIndex_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (spec : FirstOrderOracleSpec n ProdSeqHilbert SeqHilbert)
    (sched : ℕ → DecentralizedRound) (i : Fin n) :
    nodeSupportIndex (localMem G spec sched 0 i) (sharedMem G spec sched 0 i) = 0 := by
  simp

/-- Single-step support bound for a gradient round: $s_i(k + 1) \le \max(s_i(k), 1)$. -/
theorem supportIndex_grad_step {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .grad) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem G spec sched (k + 1) i) (sharedMem G spec sched (k + 1) i) ≤
      max (nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i)) 1 := by
  classical
  have hb := hasBoundedPrefixSupport_of_structured G hspec sched k
  have hstep := step_prefix_inclusions G hspec sched k hb i
  simp only [hk] at hstep
  exact nodeSupportIndex_le_of_le hstep.1 hstep.2

/-- Single-step support bound for a matrix multiplication round on group $V_1$ ($i < m$). -/
theorem supportIndex_matMul_step_groupOne {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .matMul)
    (i : Fin (3 * m)) (hi : i.val < m) :
    let s := nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i)
    nodeSupportIndex (localMem G spec sched (k + 1) i) (sharedMem G spec sched (k + 1) i) ≤
      max s 1 + (1 - (max s 1) % 2) := by
  classical
  have hb := hasBoundedPrefixSupport_of_structured G hspec sched k
  have hstep := step_prefix_inclusions G hspec sched k hb i
  simp only [hk, hi, ↓reduceIte] at hstep
  exact nodeSupportIndex_le_of_le hstep.1 hstep.2

/-- Single-step support bound for a matrix multiplication round on group $V_2$ ($m \le i < 2m$). -/
theorem supportIndex_matMul_step_groupTwo {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .matMul)
    (i : Fin (3 * m)) (hi₁ : m ≤ i.val) (hi₂ : i.val < 2 * m) :
    nodeSupportIndex (localMem G spec sched (k + 1) i) (sharedMem G spec sched (k + 1) i) ≤
      nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i) := by
  classical
  have hb := hasBoundedPrefixSupport_of_structured G hspec sched k
  have hstep := step_prefix_inclusions G hspec sched k hb i
  have hnot1 : ¬ i.val < m := by omega
  simp only [hk, hnot1, hi₂, ↓reduceIte] at hstep
  exact nodeSupportIndex_le_of_le hstep.1 hstep.2

/-- Single-step support bound for a matrix multiplication round on group $V_3$ ($2m \le i$). -/
theorem supportIndex_matMul_step_groupThree {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .matMul)
    (i : Fin (3 * m)) (hi : 2 * m ≤ i.val) :
    let s := nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i)
    nodeSupportIndex (localMem G spec sched (k + 1) i) (sharedMem G spec sched (k + 1) i) ≤
      s + s % 2 := by
  classical
  have hb := hasBoundedPrefixSupport_of_structured G hspec sched k
  have hstep := step_prefix_inclusions G hspec sched k hb i
  have hnot1 : ¬ i.val < m := by omega
  have hnot2 : ¬ i.val < 2 * m := by omega
  simp only [hk, hnot1, hnot2, ↓reduceIte] at hstep
  exact nodeSupportIndex_le_of_le hstep.1 hstep.2

/-- Single-step support bound for a communication round on graph `G`. -/
theorem supportIndex_comm_step {m : ℕ} (G : SimpleGraph (Fin (3 * m))) [DecidableRel G.Adj]
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    {sched : ℕ → DecentralizedRound} {k : ℕ} (hk : sched k = .comm) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem G spec sched (k + 1) i) (sharedMem G spec sched (k + 1) i) ≤
      Finset.univ.sup (fun j : Fin (3 * m) ↦
        if j ∈ insert i (G.neighborSet i) then
          nodeSupportIndex (localMem G spec sched k j) (sharedMem G spec sched k j)
        else 0) := by
  have hb := hasBoundedPrefixSupport_of_structured G hspec sched k
  have hstep := step_prefix_inclusions G hspec sched k hb i
  simp only [hk] at hstep
  exact nodeSupportIndex_le_of_le hstep.1 hstep.2

/-! ### 4. Wave-Propagation Induction and Lemma 7 Support Bounds -/

/-- Exact wave-front support bound $B(m, q, i)$ after $q$ communication rounds on a $3m$-vertex
path graph. -/
def waveFrontBound (m q i : ℕ) : ℕ :=
  let c := q / (m + 1)
  let r := q % (m + 1)
  if c % 2 = 0 then
    if 2 * m - r ≤ i then c + 2 else c + 1
  else
    if i < m + r then c + 2 else c + 1

/-- Definitional unfolding of `waveFrontBound`. -/
theorem waveFrontBound_def (m q i : ℕ) :
    waveFrontBound m q i =
      let c := q / (m + 1)
      let r := q % (m + 1)
      if c % 2 = 0 then
        if 2 * m - r ≤ i then c + 2 else c + 1
      else
        if i < m + r then c + 2 else c + 1 := by
  unfold waveFrontBound; rfl

/-- The wave-front bound is everywhere bounded above by $2 + \lfloor q / (m + 1) \rfloor$. -/
theorem waveFrontBound_le_two_add_div (m q i : ℕ) :
    waveFrontBound m q i ≤ 2 + q / (m + 1) := by
  unfold waveFrontBound
  dsimp only
  split_ifs <;> omega

/-- Even-epoch checkpoint formula: at $q = 2\ell(m + 1)$, the wave-front bound is
$1 + 2\ell$ on $V_1 \cup V_2$ and $2 + 2\ell$ on $V_3$. -/
theorem waveFrontBound_two_mul_mul (m l i : ℕ) :
    waveFrontBound m (2 * l * (m + 1)) i = if i < 2 * m then 1 + 2 * l else 2 + 2 * l := by
  unfold waveFrontBound
  have hdiv : 2 * l * (m + 1) / (m + 1) = 2 * l := Nat.mul_div_cancel _ (Nat.succ_pos m)
  have hmod : 2 * l * (m + 1) % (m + 1) = 0 := Nat.mul_mod_left _ _
  simp only [hdiv, hmod, Nat.mul_mod_right, ↓reduceIte, Nat.sub_zero]
  split_ifs <;> omega

/-- Odd-epoch checkpoint formula: at $q = (2\ell + 1)(m + 1)$, the wave-front bound is
$2 + (2\ell + 1)$ on $V_1$ and $1 + (2\ell + 1)$ on $V_2 \cup V_3$. -/
theorem waveFrontBound_two_mul_add_one_mul (m l i : ℕ) :
    waveFrontBound m ((2 * l + 1) * (m + 1)) i =
      if i < m then 2 + (2 * l + 1) else 1 + (2 * l + 1) := by
  unfold waveFrontBound
  have hdiv : (2 * l + 1) * (m + 1) / (m + 1) = 2 * l + 1 :=
    Nat.mul_div_cancel _ (Nat.succ_pos m)
  have hmod : (2 * l + 1) * (m + 1) % (m + 1) = 0 := Nat.mul_mod_left _ _
  have hpar : (2 * l + 1) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, hpar, ↓reduceIte, Nat.add_zero]
  split_ifs <;> omega

/-- Positivity lower bound `1 ≤ waveFrontBound m q i`. -/
theorem waveFrontBound_ge_one (m q i : ℕ) :
    1 ≤ waveFrontBound m q i := by
  unfold waveFrontBound
  dsimp only
  generalize q / (m + 1) = c
  split_ifs <;> omega

/-- Parity invariant on group $V_1$ ($i < m$): `waveFrontBound m q i` is odd. -/
theorem waveFrontBound_odd_groupOne (m q i : ℕ) (hi : i < m) :
    waveFrontBound m q i % 2 = 1 := by
  unfold waveFrontBound
  have hr : q % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt q (Nat.succ_pos m))
  dsimp only
  generalize q / (m + 1) = c
  generalize q % (m + 1) = r at hr ⊢
  split_ifs <;> omega

/-- Parity invariant on group $V_3$ ($2m \le i$): `waveFrontBound m q i` is even. -/
theorem waveFrontBound_even_groupThree (m q i : ℕ) (hi : 2 * m ≤ i) :
    waveFrontBound m q i % 2 = 0 := by
  unfold waveFrontBound
  have hr : q % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt q (Nat.succ_pos m))
  dsimp only
  set c := q / (m + 1)
  set r := q % (m + 1)
  split_ifs <;> omega

private theorem div_mod_succ_of_mod_lt {q m : ℕ} (h : q % (m + 1) < m) :
    (q + 1) / (m + 1) = q / (m + 1) ∧ (q + 1) % (m + 1) = q % (m + 1) + 1 := by
  have hmpos : 0 < m + 1 := Nat.succ_pos m
  have hdm := Nat.div_add_mod q (m + 1)
  have hq : q + 1 = (m + 1) * (q / (m + 1)) + (q % (m + 1) + 1) := by omega
  have hlt : q % (m + 1) + 1 < m + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hq, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem div_mod_succ_of_mod_eq {q m : ℕ} (h : q % (m + 1) = m) :
    (q + 1) / (m + 1) = q / (m + 1) + 1 ∧ (q + 1) % (m + 1) = 0 := by
  have hmpos : 0 < m + 1 := Nat.succ_pos m
  have hdm := Nat.div_add_mod q (m + 1)
  have hq : q + 1 = (m + 1) * (q / (m + 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨?_, ?_⟩
  · rw [hq, Nat.mul_div_right _ hmpos]
  · rw [hq, Nat.mul_mod_right]

/-- Neighbor monotonicity of `waveFrontBound` across a path-graph communication round. -/
theorem waveFrontBound_comm_step (m q i j : ℕ) (hij : i ≤ j + 1 ∧ j ≤ i + 1) :
    waveFrontBound m q j ≤ waveFrontBound m (q + 1) i := by
  have hr : q % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt q (Nat.succ_pos m))
  by_cases hrm : q % (m + 1) < m
  · obtain ⟨hdiv, hmod⟩ := div_mod_succ_of_mod_lt hrm
    unfold waveFrontBound
    dsimp only
    rw [hdiv, hmod]
    set c := q / (m + 1)
    set r := q % (m + 1)
    split_ifs <;> omega
  · have hreq : q % (m + 1) = m := by omega
    obtain ⟨hdiv, hmod⟩ := div_mod_succ_of_mod_eq hreq
    unfold waveFrontBound
    dsimp only
    rw [hdiv, hmod]
    set c := q / (m + 1)
    set r := q % (m + 1)
    split_ifs <;> omega

/-- Wave-front induction invariant: at every step $k$ and node $i \in \mathrm{Fin}(3m)$, the
support index $s_i(k)$ is bounded by `waveFrontBound m (commRoundCount sched k) i.val`. -/
theorem supportIndex_le_waveFrontBound {m : ℕ}
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec) (sched : ℕ → DecentralizedRound)
    (k : ℕ) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem (SimpleGraph.pathGraph (3 * m)) spec sched k i)
      (sharedMem (SimpleGraph.pathGraph (3 * m)) spec sched k i) ≤
      waveFrontBound m (commRoundCount sched k) i.val := by
  classical
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    cases hsched : sched k
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k := by simp [hsched]
      rw [hcomm]
      have hstep := supportIndex_grad_step (SimpleGraph.pathGraph (3 * m)) hspec hsched i
      have h1 := waveFrontBound_ge_one m (commRoundCount sched k) i.val
      have hprev := ih i
      omega
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k := by simp [hsched]
      rw [hcomm]
      have hprev := ih i
      by_cases hi1 : i.val < m
      · have hstep := supportIndex_matMul_step_groupOne (SimpleGraph.pathGraph (3 * m))
          hspec hsched i hi1
        dsimp only at hstep
        have hodd := waveFrontBound_odd_groupOne m (commRoundCount sched k) i.val hi1
        have h1 := waveFrontBound_ge_one m (commRoundCount sched k) i.val
        omega
      · by_cases hi2 : i.val < 2 * m
        · have hstep := supportIndex_matMul_step_groupTwo (SimpleGraph.pathGraph (3 * m))
            hspec hsched i (by omega) hi2
          omega
        · have hstep := supportIndex_matMul_step_groupThree (SimpleGraph.pathGraph (3 * m))
            hspec hsched i (by omega)
          dsimp only at hstep
          have heven := waveFrontBound_even_groupThree m (commRoundCount sched k) i.val (by omega)
          omega
    · have hcomm : commRoundCount sched (k + 1) = commRoundCount sched k + 1 := by simp [hsched]
      rw [hcomm]
      refine le_trans (supportIndex_comm_step (SimpleGraph.pathGraph (3 * m)) hspec hsched i) ?_
      refine Finset.sup_le fun j _ ↦ ?_
      split_ifs with hj
      · have hij : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
          rcases Set.mem_insert_iff.mp hj with rfl | hadj
          · omega
          · rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hadj
            omega
        exact le_trans (ih j) (waveFrontBound_comm_step m (commRoundCount sched k) i.val j.val hij)
      · exact Nat.zero_le _

/-- Communication support bound on the $3m$-vertex path graph ($m \ge 1$): every node's support
index at step $k$ satisfies $s_i(k) \le 2 + \lfloor q / (m + 1) \rfloor$, where $q$ is the number
of communication rounds. -/
theorem supportIndex_le_two_add_comm_div {m : ℕ} (hm : 1 ≤ m)
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem (SimpleGraph.pathGraph (3 * m)) spec sched k i)
      (sharedMem (SimpleGraph.pathGraph (3 * m)) spec sched k i) ≤
      2 + commRoundCount sched k / (m + 1) := by
  have _ := hm
  exact le_trans (supportIndex_le_waveFrontBound hspec sched k i)
    (waveFrontBound_le_two_add_div m (commRoundCount sched k) i.val)

/-- Matrix-multiplication support bound: for any communication graph `G` on $3m$ nodes, every
node's support index at step $k$ satisfies $s_i(k) \le 2 + r_{\mathrm{mm}}$, where
$r_{\mathrm{mm}}$ is the number of matrix multiplication rounds performed by step $k$. -/
theorem supportIndex_le_two_add_matMul {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    nodeSupportIndex (localMem G spec sched k i) (sharedMem G spec sched k i) ≤
      2 + matMulRoundCount sched k := by
  classical
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    cases hsched : sched k
    · have hmm : matMulRoundCount sched (k + 1) = matMulRoundCount sched k := by simp [hsched]
      rw [hmm]
      have hstep := supportIndex_grad_step G hspec hsched i
      have hprev := ih i
      omega
    · have hmm : matMulRoundCount sched (k + 1) = matMulRoundCount sched k + 1 := by simp [hsched]
      rw [hmm]
      have hprev := ih i
      by_cases hi1 : i.val < m
      · have hstep := supportIndex_matMul_step_groupOne G hspec hsched i hi1
        dsimp only at hstep
        omega
      · by_cases hi2 : i.val < 2 * m
        · have hstep := supportIndex_matMul_step_groupTwo G hspec hsched i (by omega) hi2
          omega
        · have hstep := supportIndex_matMul_step_groupThree G hspec hsched i (by omega)
          dsimp only at hstep
          omega
    · have hmm : matMulRoundCount sched (k + 1) = matMulRoundCount sched k := by simp [hsched]
      rw [hmm]
      refine le_trans (supportIndex_comm_step G hspec hsched i) ?_
      refine Finset.sup_le fun j _ ↦ ?_
      split_ifs
      · exact ih j
      · exact Nat.zero_le _

/-- Coordinate vanishing consequence of the communication support bound: for any first-order
decentralized algorithm on `SimpleGraph.pathGraph (3 * m)` ($m \ge 1$), both components of every
node iterate $x_i^k = (p_i^k, t_i^k)$ vanish at all indices $l \ge 2 + \lfloor q / (m + 1) \rfloor$.
-/
theorem iterate_coord_eq_zero_of_two_add_comm_div_le {m : ℕ} (hm : 1 ≤ m)
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (alg : FirstOrderDecentralizedAlg (3 * m) (SimpleGraph.pathGraph (3 * m)) spec)
    (k : ℕ) (i : Fin (3 * m)) {l : ℕ}
    (hl : 2 + commRoundCount alg.sched k / (m + 1) ≤ l) :
    (alg.iterate k i).ofLp.1 l = 0 ∧ (alg.iterate k i).ofLp.2 l = 0 := by
  obtain ⟨s₀, hH₀, hM₀⟩ :=
    hasBoundedPrefixSupport_of_structured (SimpleGraph.pathGraph (3 * m)) hspec alg.sched k i
  have hs := le_trans (supportIndex_le_two_add_comm_div hm hspec alg.sched k i) hl
  have hmem := le_prodPrefixSubspace_of_nodeSupportIndex_le hH₀ hM₀ hs (alg.adapted k i)
  exact ⟨mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.1 l le_rfl,
    mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.2 l le_rfl⟩

/-- Coordinate vanishing consequence of the matrix-multiplication support bound: for any
first-order decentralized algorithm on a $3m$-node graph, both components of every node iterate
$x_i^k = (p_i^k, t_i^k)$ vanish at all indices $l \ge 2 + r_{\mathrm{mm}}$. -/
theorem iterate_coord_eq_zero_of_two_add_matMul_le {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {spec : FirstOrderOracleSpec (3 * m) ProdSeqHilbert SeqHilbert}
    (hspec : IsThreeGroupStructuredOracle m spec)
    (alg : FirstOrderDecentralizedAlg (3 * m) G spec)
    (k : ℕ) (i : Fin (3 * m)) {l : ℕ}
    (hl : 2 + matMulRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.1 l = 0 ∧ (alg.iterate k i).ofLp.2 l = 0 := by
  obtain ⟨s₀, hH₀, hM₀⟩ := hasBoundedPrefixSupport_of_structured G hspec alg.sched k i
  have hs := le_trans (supportIndex_le_two_add_matMul G hspec alg.sched k i) hl
  have hmem := le_prodPrefixSubspace_of_nodeSupportIndex_le hH₀ hM₀ hs (alg.adapted k i)
  exact ⟨mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.1 l le_rfl,
    mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem.2 l le_rfl⟩

end Papers.arxiv_2407_02020
