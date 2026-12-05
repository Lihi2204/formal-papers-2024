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

/-!
# Synchronization and Consensus for $A$-Invariant Synchronization Subspaces

This module formalizes Section 3.1 of Zou, Li, and Zhu (`arXiv:2405.07558`), analyzing
discrete-time $m$-dimensional linear networks $x(t+1) = A x(t)$ over $\mathbb{F}_p =
\mathrm{ZMod}\ p$ in the case where the synchronization subspace
$\mathbb{S} = \{\mathbf{1}_n \otimes \alpha \mid \alpha \in \mathbb{F}_p^m\}$ is $A$-invariant
($A \mathbb{S} \subseteq \mathbb{S}$).

## Main declarations

- `Papers.arxiv_2405_07558.IsSyncInvariant`,
  `Papers.arxiv_2405_07558.isSyncInvariant_def`,
  `Papers.arxiv_2405_07558.isSyncInvariant_iff_forall_onesKronVec`: $A$-invariance predicate
  $A \mathbb{S} \subseteq \mathbb{S}$ and its Kronecker-generator characterization.
- `Papers.arxiv_2405_07558.isSyncInvariant_iff_rowBlockSum_eq`,
  `Papers.arxiv_2405_07558.isSyncInvariant_iff_rowBlockSum_eq_zero`: equality of all agent block
  row sums $A_1 = A_2 = \cdots = A_n$.
- `Papers.arxiv_2405_07558.synchronization_iff_charpoly_of_isSyncInvariant`: characteristic
  polynomial criterion $P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$ for synchronization when
  $\mathbb{S}$ is $A$-invariant, proved via explicit block-triangular similarity.
- `Papers.arxiv_2405_07558.synchronization_iff_charpoly_oneDim_of_mulVec_ones`,
  `Papers.arxiv_2405_07558.synchronization_iff_charpoly_reindex_oneDim_of_mulVec_ones`,
  `Papers.arxiv_2405_07558.synchronization_iff_charpoly_of_mulVec_ones`: one-dimensional ($m = 1$)
  specialization when $A \mathbf{1}_n = \alpha \mathbf{1}_n$, both on `Fin n × Fin 1` and on
  `Fin n`.
- `Papers.arxiv_2405_07558.asymptotic_agentState_eq_of_isSyncInvariant`,
  `Papers.arxiv_2405_07558.consensus_iff_of_isSyncInvariant`,
  `Papers.arxiv_2405_07558.consensus_iff_of_isSyncInvariant_of_not_isNilpotent`: asymptotic
  reduction of synchronized trajectories to $x_1(t+1) = A_1 x_1(t)$ for $t \ge (n - 1) m$,
  together with both the unconditional repaired consensus criterion and the conditional consensus
  criterion under `¬ IsNilpotent A`.

## Source correspondence

Corresponds to `ArXiv2024.tex` (`arXiv:2405.07558`), Section 3.1:
- Opening invariance definition: `IsSyncInvariant`, `isSyncInvariant_def`,
  `isSyncInvariant_iff_forall_onesKronVec`.
- Lemma `\label{lem3.1}`: `isSyncInvariant_iff_rowBlockSum_eq`,
  `isSyncInvariant_iff_rowBlockSum_eq_zero`.
- Theorem `\label{th1}`: `synchronization_iff_charpoly_of_isSyncInvariant`.
- Corollary `\label{cor1}`: `synchronization_iff_charpoly_oneDim_of_mulVec_ones`,
  `synchronization_iff_charpoly_reindex_oneDim_of_mulVec_ones`,
  `synchronization_iff_charpoly_of_mulVec_ones`.
- Corollary `\label{cor2}`: `asymptotic_agentState_eq_of_isSyncInvariant`,
  `consensus_iff_of_isSyncInvariant`, `consensus_iff_of_isSyncInvariant_of_not_isNilpotent`.

## Formalization Notes

In `ArXiv2024.tex` (`arXiv:2405.07558`), Corollary `\label{cor2}`
states that when $\mathbb{S}$ is $A$-invariant, the network achieves consensus if and only if
$P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$ and $A_1$ has minimal polynomial
$\lambda^s (\lambda - 1)$ for some $0 \le s \le m - 1$. Because the draft remark assuming
non-nilpotence of $A$ is commented out in Section 2, this omits the nilpotent case where $A_1$
(and hence $A$) is nilpotent: for example, for $n = m = p = 2$ and $A = 0$, $\mathbb{S}$ is
$A$-invariant and every trajectory terminates at $0 \in \mathbb{S}$ (achieving consensus), while
$A_1 = 0$ has minimal polynomial $\lambda$ rather than $\lambda^s (\lambda - 1)$. We formalize
both the unconditional repaired equivalence `consensus_iff_of_isSyncInvariant` (including
`IsNilpotent (rowBlockSum A 0)`) and the conditional equivalence
`consensus_iff_of_isSyncInvariant_of_not_isNilpotent` under `¬ IsNilpotent A`.
-/

@[expose] public section

open Module Polynomial Matrix

namespace Papers.arxiv_2405_07558

/-! ### 1. $A$-invariance of the synchronization subspace -/

section SyncInvariant

/-- Predicate stating that the synchronization subspace `syncSubmodule p n m` is `A`-invariant:
$A \mathbb{S} \subseteq \mathbb{S}$. -/
def IsSyncInvariant {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) : Prop :=
  ∀ v ∈ syncSubmodule p n m, A *ᵥ v ∈ syncSubmodule p n m

/-- Definitional expansion of `IsSyncInvariant`. -/
theorem isSyncInvariant_def {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    IsSyncInvariant n m A =
      (∀ v ∈ syncSubmodule p n m, A *ᵥ v ∈ syncSubmodule p n m) := rfl

/-- Characterization of `IsSyncInvariant n m A` on Kronecker diagonal vectors
$\mathbf{1}_n \otimes \alpha$. -/
@[simp, grind =]
theorem isSyncInvariant_iff_forall_onesKronVec {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    IsSyncInvariant n m A ↔
      ∀ α : Fin m → ZMod p, A *ᵥ onesKronVec n α ∈ syncSubmodule p n m := by
  rw [isSyncInvariant_def]
  refine ⟨fun h α ↦ h _ (onesKronVec_mem_syncSubmodule p α), fun h v hv ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (mem_syncSubmodule_iff p v).mp hv
  exact h α

/-- **Block-Row-Sum Characterization of `A`-Invariance**: `syncSubmodule p n m` is `A`-invariant
if and only if all agent block row sums `rowBlockSum A i` coincide. -/
theorem isSyncInvariant_iff_rowBlockSum_eq {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    IsSyncInvariant n m A ↔ ∀ i j : Fin n, rowBlockSum A i = rowBlockSum A j := by
  simp only [isSyncInvariant_iff_forall_onesKronVec, mem_syncSubmodule_iff_agentState_eq,
    mulVec_onesKronVec]
  refine ⟨fun h i j ↦ Matrix.toLin'.injective (LinearMap.ext fun α ↦ h α i j),
    fun h α i j ↦ by rw [h i j]⟩

/-- When `n ≠ 0`, `syncSubmodule p n m` is `A`-invariant if and only if every agent block row sum
`rowBlockSum A i` equals `rowBlockSum A 0`. -/
theorem isSyncInvariant_iff_rowBlockSum_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    IsSyncInvariant n m A ↔ ∀ i : Fin n, rowBlockSum A i = rowBlockSum A 0 := by
  rw [isSyncInvariant_iff_rowBlockSum_eq]
  exact ⟨fun h i ↦ h i 0, fun h i j ↦ (h i).trans (h j).symm⟩

private lemma mulVec_onesKronVec_of_isSyncInvariant {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    [NeZero n] {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)}
    (hinv : IsSyncInvariant n m A) (α : Fin m → ZMod p) :
    A *ᵥ onesKronVec n α = onesKronVec n (rowBlockSum A 0 *ᵥ α) := by
  refine agentState_ext fun i ↦ ?_
  rw [mulVec_onesKronVec, (isSyncInvariant_iff_rowBlockSum_eq_zero n m A).mp hinv i,
    agentState_onesKronVec]

private lemma pow_mulVec_onesKronVec_of_isSyncInvariant {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ)
    [NeZero n] {A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)}
    (hinv : IsSyncInvariant n m A) (t : ℕ) (α : Fin m → ZMod p) :
    (A ^ t) *ᵥ onesKronVec n α = onesKronVec n ((rowBlockSum A 0 ^ t) *ᵥ α) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_onesKronVec_of_isSyncInvariant n m hinv,
      Matrix.mulVec_mulVec, ← pow_succ']

end SyncInvariant

/-! ### 2. Block-triangular similarity and characteristic polynomial synchronization criterion -/

section BlockSimilarity

private def headTailEquiv (n m : ℕ) [NeZero n] :
    Fin n × Fin m ≃ Fin m ⊕ ({i : Fin n // i ≠ 0} × Fin m) where
  toFun p := if hi : p.1 = 0 then Sum.inl p.2 else Sum.inr (⟨p.1, hi⟩, p.2)
  invFun
    | Sum.inl r => (0, r)
    | Sum.inr (i, r) => (i.1, r)
  left_inv := by
    rintro ⟨i, r⟩
    dsimp
    split_ifs with hi
    · subst hi
      rfl
    · rfl
  right_inv := by
    rintro (r | ⟨⟨i, hi⟩, r⟩)
    · simp
    · dsimp
      split_ifs with h0
      · exact absurd h0 hi
      · rfl

private lemma card_tail_prod (n m : ℕ) [NeZero n] :
    Fintype.card ({i : Fin n // i ≠ 0} × Fin m) = n * m - m := by
  have : Unique {i : Fin n // i = 0} := ⟨⟨0, rfl⟩, fun ⟨i, hi⟩ ↦ Subtype.ext hi⟩
  have hsub : Fintype.card {i : Fin n // i ≠ 0} = n - 1 := by
    simp [Fintype.card_unique]
  rw [Fintype.card_prod, hsub, Fintype.card_fin, Nat.sub_mul, one_mul]

private def tailOnesKronId (K : Type*) [Zero K] [One K] (n m : ℕ) [NeZero n] :
    Matrix ({i : Fin n // i ≠ 0} × Fin m) (Fin m) K :=
  Matrix.of fun ir c ↦ if ir.2 = c then 1 else 0

private lemma tailOnesKronId_mul {K : Type*} [Semiring K] {α : Type*} (n m : ℕ) [NeZero n]
    (M : Matrix (Fin m) α K) :
    tailOnesKronId K n m * M = Matrix.of fun ir c ↦ M ir.2 c := by
  ext ⟨i, r⟩ c
  simp [tailOnesKronId, Matrix.mul_apply]

private lemma add_sum_ne_zero {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : Fin n → M) :
    f 0 + ∑ j : {j : Fin n // j ≠ 0}, f j.1 = ∑ j : Fin n, f j := by
  have hsub : ∑ j : {j : Fin n // j ≠ 0}, f j.1 =
      ∑ j ∈ Finset.univ.erase (0 : Fin n), f j := by
    refine (Finset.sum_subtype (Finset.univ.erase (0 : Fin n)) ?_ f).symm
    intro j
    simp
  rw [hsub, Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin n))]

private lemma toBlocks₁₁_add_toBlocks₁₂_mul_tailOnesKronId {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p)) :
    Matrix.toBlocks₁₁ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A) +
      Matrix.toBlocks₁₂ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A) *
        tailOnesKronId (ZMod p) n m = rowBlockSum A 0 := by
  set B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
  ext r c
  have h12 : ∀ (j : {j : Fin n // j ≠ 0}) (k : Fin m),
      Matrix.toBlocks₁₂ B r (j, k) = A (0, r) (j.1, k) := fun _ _ ↦ rfl
  have hmul : (Matrix.toBlocks₁₂ B * tailOnesKronId (ZMod p) n m) r c =
      ∑ j : {j : Fin n // j ≠ 0}, A (0, r) (j.1, c) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [h12 j]
    simp [tailOnesKronId]
  have h11 : Matrix.toBlocks₁₁ B r c = A (0, r) (0, c) := rfl
  rw [Matrix.add_apply, hmul, h11, rowBlockSum_apply]
  exact add_sum_ne_zero n fun j ↦ A (0, r) (j, c)

private lemma toBlocks₂₁_add_toBlocks₂₂_mul_tailOnesKronId {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) :
    Matrix.toBlocks₂₁ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A) +
      Matrix.toBlocks₂₂ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A) *
        tailOnesKronId (ZMod p) n m =
      tailOnesKronId (ZMod p) n m * rowBlockSum A 0 := by
  set B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
  rw [tailOnesKronId_mul]
  ext ⟨i, r⟩ c
  have h22 : ∀ (j : {j : Fin n // j ≠ 0}) (k : Fin m),
      Matrix.toBlocks₂₂ B (i, r) (j, k) = A (i.1, r) (j.1, k) := fun _ _ ↦ rfl
  have hmul : (Matrix.toBlocks₂₂ B * tailOnesKronId (ZMod p) n m) (i, r) c =
      ∑ j : {j : Fin n // j ≠ 0}, A (i.1, r) (j.1, c) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [h22 j]
    simp [tailOnesKronId]
  have h21 : Matrix.toBlocks₂₁ B (i, r) c = A (i.1, r) (0, c) := rfl
  rw [Matrix.add_apply, hmul, h21, Matrix.of_apply,
    add_sum_ne_zero n (fun j ↦ A (i.1, r) (j, c)), ← rowBlockSum_apply,
    (isSyncInvariant_iff_rowBlockSum_eq_zero n m A).mp hinv i.1]

private noncomputable def shearBlockUnit (p n m : ℕ) [Fact (Nat.Prime p)] [NeZero n] :
    (Matrix (Fin m ⊕ ({i : Fin n // i ≠ 0} × Fin m))
      (Fin m ⊕ ({i : Fin n // i ≠ 0} × Fin m)) (ZMod p))ˣ where
  val := Matrix.fromBlocks 1 0 (-tailOnesKronId (ZMod p) n m) 1
  inv := Matrix.fromBlocks 1 0 (tailOnesKronId (ZMod p) n m) 1
  val_inv := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  inv_val := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp

private lemma shearBlockUnit_conj {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ) [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) :
    (shearBlockUnit p n m).val *
      Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A *
      (shearBlockUnit p n m).inv =
      Matrix.fromBlocks (rowBlockSum A 0)
        (Matrix.toBlocks₁₂ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A)) 0
        (Matrix.toBlocks₂₂ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A) -
          tailOnesKronId (ZMod p) n m *
            Matrix.toBlocks₁₂ (Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A)) := by
  set B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
  have hB : B = Matrix.fromBlocks (Matrix.toBlocks₁₁ B) (Matrix.toBlocks₁₂ B)
      (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) := (Matrix.fromBlocks_toBlocks B).symm
  have h1 := toBlocks₁₁_add_toBlocks₁₂_mul_tailOnesKronId n m A
  have h2 := toBlocks₂₁_add_toBlocks₂₂_mul_tailOnesKronId n m A hinv
  change (Matrix.fromBlocks 1 0 (-tailOnesKronId (ZMod p) n m) 1) * B *
      (Matrix.fromBlocks 1 0 (tailOnesKronId (ZMod p) n m) 1) = _
  rw [mul_assoc]
  nth_rw 1 [hB]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
  rw [h1, h2, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [sub_eq_neg_add]

private lemma pow_fromBlocks_zero₂₁_mulVec_inr {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    (A₁₁ : Matrix α α R) (A₁₂ : Matrix α β R) (A₂₂ : Matrix β β R)
    (z : α ⊕ β → R) (t : ℕ) :
    (fun b ↦ ((Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ ^ t) *ᵥ z) (Sum.inr b)) =
      (A₂₂ ^ t) *ᵥ (fun b ↦ z (Sum.inr b)) := by
  induction t with
  | zero =>
    ext b
    simp
  | succ t ih =>
    ext b
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    simp [Matrix.mulVec, dotProduct]

private lemma reindex_pow_mulVec {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (A : Matrix α α R) (t : ℕ) (v : α → R) :
    ((Matrix.reindex e e A ^ t) *ᵥ (v ∘ e.symm)) = ((A ^ t) *ᵥ v) ∘ e.symm := by
  have hpow : Matrix.reindex e e A ^ t = Matrix.reindex e e (A ^ t) :=
    (map_pow (Matrix.reindexAlgEquiv R R e) A t).symm
  rw [hpow]
  ext y
  change ∑ z : β, (A ^ t) (e.symm y) (e.symm z) * v (e.symm z) =
    ∑ w : α, (A ^ t) (e.symm y) w * v w
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma mem_syncSubmodule_iff_shear_inr_eq_zero {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (v : Fin n × Fin m → ZMod p) :
    v ∈ syncSubmodule p n m ↔
      (fun ir : {i : Fin n // i ≠ 0} × Fin m ↦
        ((shearBlockUnit p n m).val *ᵥ (v ∘ (headTailEquiv n m).symm)) (Sum.inr ir)) = 0 := by
  rw [mem_syncSubmodule_iff_agentState_eq]
  have hinr : ∀ (i : {i : Fin n // i ≠ 0}) (r : Fin m),
      ((shearBlockUnit p n m).val *ᵥ (v ∘ (headTailEquiv n m).symm)) (Sum.inr (i, r)) =
      agentState v i.1 r - agentState v 0 r := by
    intro i r
    change (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (ZMod p)) 0
        (-tailOnesKronId (ZMod p) n m)
        (1 : Matrix ({i : Fin n // i ≠ 0} × Fin m) ({i : Fin n // i ≠ 0} × Fin m) (ZMod p)) *ᵥ
      (v ∘ (headTailEquiv n m).symm)) (Sum.inr (i, r)) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hL : ∑ c : Fin m,
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (ZMod p)) 0
          (-tailOnesKronId (ZMod p) n m)
          (1 : Matrix ({i : Fin n // i ≠ 0} × Fin m) ({i : Fin n // i ≠ 0} × Fin m) (ZMod p))
          (Sum.inr (i, r)) (Sum.inl c) *
          (v ∘ (headTailEquiv n m).symm) (Sum.inl c) =
        -v (0, r) := by
      simp [tailOnesKronId, headTailEquiv]
    have hR : ∑ jr : {j : Fin n // j ≠ 0} × Fin m,
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) (ZMod p)) 0
          (-tailOnesKronId (ZMod p) n m)
          (1 : Matrix ({i : Fin n // i ≠ 0} × Fin m) ({i : Fin n // i ≠ 0} × Fin m) (ZMod p))
          (Sum.inr (i, r)) (Sum.inr jr) *
          (v ∘ (headTailEquiv n m).symm) (Sum.inr jr) =
        v (i.1, r) := by
      simp [headTailEquiv, Matrix.one_apply]
    rw [hL, hR, agentState_apply, agentState_apply, neg_add_eq_sub]
  refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · ext ⟨i, r⟩
    rw [hinr i r, Pi.zero_apply, sub_eq_zero]
    exact congrFun (h i.1 0) r
  · have hi0 : ∀ k : Fin n, agentState v k = agentState v 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk
        rfl
      · ext r
        have hr0 := congrFun h (⟨k, hk⟩, r)
        rw [hinr ⟨k, hk⟩ r, Pi.zero_apply, sub_eq_zero] at hr0
        exact hr0
    exact (hi0 i).trans (hi0 j).symm

private lemma shear_pow_mulVec_inr {p : ℕ} [Fact (Nat.Prime p)] (n m : ℕ) [NeZero n]
    (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) (x₀ : Fin n × Fin m → ZMod p) (t : ℕ) :
    let B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
    let barA22 := Matrix.toBlocks₂₂ B - tailOnesKronId (ZMod p) n m * Matrix.toBlocks₁₂ B
    (fun ir : {i : Fin n // i ≠ 0} × Fin m ↦
      ((shearBlockUnit p n m).val *ᵥ
        (((A ^ t) *ᵥ x₀) ∘ (headTailEquiv n m).symm)) (Sum.inr ir)) =
      (barA22 ^ t) *ᵥ (fun ir : {i : Fin n // i ≠ 0} × Fin m ↦
        ((shearBlockUnit p n m).val *ᵥ
          (x₀ ∘ (headTailEquiv n m).symm)) (Sum.inr ir)) := by
  intro B barA22
  set u := shearBlockUnit p n m
  set T : Matrix _ _ (ZMod p) := u.val
  set Tinv : Matrix _ _ (ZMod p) := u.inv
  have hTTinv : T * Tinv = 1 := u.val_inv
  have hTinvT : Tinv * T = 1 := u.inv_val
  have hconj : T * B * Tinv =
      Matrix.fromBlocks (rowBlockSum A 0) (Matrix.toBlocks₁₂ B) 0 barA22 :=
    shearBlockUnit_conj n m A hinv
  have hpow : (T * B * Tinv) ^ t = T * (B ^ t) * Tinv := by
    induction t with
    | zero => simp [hTTinv]
    | succ t ih =>
      rw [pow_succ, pow_succ, ih]
      calc (T * (B ^ t) * Tinv) * (T * B * Tinv)
          = T * (B ^ t) * (Tinv * T) * B * Tinv := by simp only [mul_assoc]
        _ = T * (B ^ t * B) * Tinv := by rw [hTinvT, mul_one]; simp only [mul_assoc]
  have hmul : T *ᵥ (((A ^ t) *ᵥ x₀) ∘ (headTailEquiv n m).symm) =
      ((Matrix.fromBlocks (rowBlockSum A 0) (Matrix.toBlocks₁₂ B) 0 barA22) ^ t) *ᵥ
        (T *ᵥ (x₀ ∘ (headTailEquiv n m).symm)) := by
    rw [← hconj, hpow, ← reindex_pow_mulVec (headTailEquiv n m) A t x₀]
    calc T *ᵥ ((B ^ t) *ᵥ (x₀ ∘ (headTailEquiv n m).symm))
        = T *ᵥ ((B ^ t) *ᵥ ((Tinv * T) *ᵥ (x₀ ∘ (headTailEquiv n m).symm))) := by
          rw [hTinvT, Matrix.one_mulVec]
      _ = (T * (B ^ t) * Tinv) *ᵥ (T *ᵥ (x₀ ∘ (headTailEquiv n m).symm)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext ir
  rw [congrFun hmul (Sum.inr ir)]
  exact congrFun (pow_fromBlocks_zero₂₁_mulVec_inr (rowBlockSum A 0) (Matrix.toBlocks₁₂ B) barA22
    (T *ᵥ (x₀ ∘ (headTailEquiv n m).symm)) t) ir

private lemma barA22_charpoly_eq_X_pow_of_achievesSynchronization {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) (hsync : AchievesSynchronization n m A) :
    let B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
    let barA22 := Matrix.toBlocks₂₂ B - tailOnesKronId (ZMod p) n m * Matrix.toBlocks₁₂ B
    barA22.charpoly = Polynomial.X ^ (n * m - m) := by
  intro B barA22
  let eFin := Fintype.equivFin ({i : Fin n // i ≠ 0} × Fin m)
  let M := Matrix.reindex eFin eFin barA22
  have hzero : ∀ w₀ : Fin (Fintype.card ({i : Fin n // i ≠ 0} × Fin m)) → ZMod p,
      ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = 0 := by
    intro w₀
    let u := shearBlockUnit p n m
    let z : Fin m ⊕ ({i : Fin n // i ≠ 0} × Fin m) → ZMod p :=
      Sum.elim (0 : Fin m → ZMod p) (fun ir ↦ w₀ (eFin ir))
    let x₀ : Fin n × Fin m → ZMod p := (u.inv *ᵥ z) ∘ headTailEquiv n m
    have hx₀ : u.val *ᵥ (x₀ ∘ (headTailEquiv n m).symm) = z := by
      have hcomp : x₀ ∘ (headTailEquiv n m).symm = u.inv *ᵥ z := by
        ext y
        simp [x₀]
      rw [hcomp, Matrix.mulVec_mulVec, u.val_inv, Matrix.one_mulVec]
    obtain ⟨T, hT⟩ := (achievesSynchronization_iff_mem_syncSubmodule n m A).mp hsync x₀
    refine ⟨T, fun t ht ↦ ?_⟩
    have hmem := (mem_syncSubmodule_iff_shear_inr_eq_zero n m ((A ^ t) *ᵥ x₀)).mp (hT t ht)
    rw [shear_pow_mulVec_inr n m A hinv x₀ t, hx₀] at hmem
    have hinr : (fun ir ↦ z (Sum.inr ir)) = fun ir ↦ w₀ (eFin ir) := rfl
    rw [hinr] at hmem
    have hcomp_w : (fun ir ↦ w₀ (eFin ir)) ∘ eFin.symm = w₀ := by
      ext k
      simp
    have hMpow : (M ^ t) *ᵥ w₀ = ((barA22 ^ t) *ᵥ (fun ir ↦ w₀ (eFin ir))) ∘ eFin.symm := by
      have h := reindex_pow_mulVec eFin barA22 t (fun ir ↦ w₀ (eFin ir))
      rw [hcomp_w] at h
      exact h
    rw [hMpow, hmem]
    rfl
  have hcharM : M.charpoly = Polynomial.X ^ Fintype.card ({i : Fin n // i ≠ 0} × Fin m) :=
    ((nilpotent_tfae_zmod M).out 1 2).mp hzero
  have hcharBar : barA22.charpoly = M.charpoly := (Matrix.charpoly_reindex eFin barA22).symm
  rw [hcharBar, hcharM, card_tail_prod]

/-- **Characteristic Polynomial Criterion for Synchronization ($A$-Invariant Subspace)**:
when `n ≠ 0` and `syncSubmodule p n m` is `A`-invariant, `AchievesSynchronization n m A` holds if
and only if $P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$, where
$A_1 = \mathrm{rowBlockSum}\ A\ 0$. -/
theorem synchronization_iff_charpoly_of_isSyncInvariant {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) :
    AchievesSynchronization n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - m) * (rowBlockSum A 0).charpoly := by
  let B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
  let barA22 := Matrix.toBlocks₂₂ B - tailOnesKronId (ZMod p) n m * Matrix.toBlocks₁₂ B
  have hchar_factor : A.charpoly = barA22.charpoly * (rowBlockSum A 0).charpoly := by
    have hconj : (shearBlockUnit p n m).val * B * (shearBlockUnit p n m).inv =
        Matrix.fromBlocks (rowBlockSum A 0) (Matrix.toBlocks₁₂ B) 0 barA22 :=
      shearBlockUnit_conj n m A hinv
    have hinv_mat : ((shearBlockUnit p n m : Units _) : Matrix _ _ (ZMod p))⁻¹ =
        (shearBlockUnit p n m).inv :=
      Matrix.inv_eq_right_inv (shearBlockUnit p n m).val_inv
    have huc := Matrix.charpoly_units_conj (shearBlockUnit p n m) B
    have hfb := Matrix.charpoly_fromBlocks_zero₂₁ (rowBlockSum A 0) (Matrix.toBlocks₁₂ B) barA22
    rw [← Matrix.charpoly_reindex (headTailEquiv n m) A]
    change B.charpoly = _
    rw [← huc, hinv_mat]
    change ((shearBlockUnit p n m).val * B * (shearBlockUnit p n m).inv).charpoly = _
    rw [hconj, hfb, mul_comm]
  refine ⟨fun hsync ↦ ?_, fun hchar ↦ ?_⟩
  · rw [hchar_factor, barA22_charpoly_eq_X_pow_of_achievesSynchronization n m A hinv hsync]
  · have hbar_char : barA22.charpoly = Polynomial.X ^ (n * m - m) := by
      have hmon : ((rowBlockSum A 0).charpoly).Monic := Matrix.charpoly_monic _
      exact mul_right_cancel₀ hmon.ne_zero (hchar_factor.symm.trans hchar)
    have hbar_pow : barA22 ^ (n * m - m) = 0 := by
      have haev := Matrix.aeval_self_charpoly barA22
      rw [hbar_char, map_pow, Polynomial.aeval_X] at haev
      exact haev
    rw [achievesSynchronization_iff_mem_syncSubmodule]
    intro x₀
    refine ⟨n * m - m, fun t ht ↦ ?_⟩
    rw [mem_syncSubmodule_iff_shear_inr_eq_zero, shear_pow_mulVec_inr n m A hinv x₀ t]
    have hpow_t : barA22 ^ t = 0 := by
      rw [← Nat.add_sub_cancel' ht, pow_add, hbar_pow, zero_mul]
    rw [hpow_t, Matrix.zero_mulVec]

end BlockSimilarity

/-! ### 3. One-dimensional specialization ($m = 1$) -/

section OneDim

private lemma isSyncInvariant_oneDim_of_mulVec_ones {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) (A : Matrix (Fin n × Fin 1) (Fin n × Fin 1) (ZMod p)) (α : ZMod p)
    (hα : A *ᵥ onesKronVec n (fun _ ↦ 1) = α • onesKronVec n (fun _ ↦ 1)) :
    IsSyncInvariant n 1 A := by
  rw [isSyncInvariant_iff_forall_onesKronVec]
  intro β
  have hβ : onesKronVec n β = β 0 • onesKronVec n (fun _ ↦ 1) := by
    ext ⟨i, r⟩
    fin_cases r
    simp
  rw [hβ, Matrix.mulVec_smul, hα, smul_smul]
  refine ⟨fun _ ↦ β 0 * α, ?_⟩
  ext ⟨i, r⟩
  fin_cases r
  simp

private lemma charpoly_rowBlockSum_oneDim {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) [NeZero n] (A : Matrix (Fin n × Fin 1) (Fin n × Fin 1) (ZMod p)) (α : ZMod p)
    (hα : A *ᵥ onesKronVec n (fun _ ↦ 1) = α • onesKronVec n (fun _ ↦ 1)) :
    (rowBlockSum A 0).charpoly = Polynomial.X - Polynomial.C α := by
  have h00 : rowBlockSum A 0 0 0 = α := by
    rw [rowBlockSum_apply]
    have hpt := congrFun hα (0, 0)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hpt
    simpa using hpt
  change (Matrix.charmatrix (rowBlockSum A 0)).det = Polynomial.X - Polynomial.C α
  rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq, h00]

/-- **One-Dimensional Synchronization Criterion (Block Form)**: when $m = 1$ and $n \ne 0$, if
$A (\mathbf{1}_n \otimes 1) = \alpha (\mathbf{1}_n \otimes 1)$ for some scalar
$\alpha \in \mathbb{F}_p$, then the network achieves synchronization if and only if
$P_A(\lambda) = \lambda^{n - 1} (\lambda - \alpha)$. -/
theorem synchronization_iff_charpoly_oneDim_of_mulVec_ones {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) [NeZero n] (A : Matrix (Fin n × Fin 1) (Fin n × Fin 1) (ZMod p))
    (α : ZMod p)
    (hα : A *ᵥ onesKronVec n (fun _ ↦ 1) = α • onesKronVec n (fun _ ↦ 1)) :
    AchievesSynchronization n 1 A ↔
      A.charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C α) := by
  have hinv := isSyncInvariant_oneDim_of_mulVec_ones n A α hα
  rw [synchronization_iff_charpoly_of_isSyncInvariant n 1 A hinv,
    charpoly_rowBlockSum_oneDim n A α hα, mul_one]

/-- Identification of `AchievesSynchronization n 1` on `Matrix.reindex` along
`Equiv.prodUnique (Fin n) (Fin 1)` with componentwise synchronization of
`A : Matrix (Fin n) (Fin n) (ZMod p)`. -/
theorem achievesSynchronization_reindex_oneDim_iff {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    AchievesSynchronization n 1
        (Matrix.reindex (Equiv.prodUnique (Fin n) (Fin 1)).symm
          (Equiv.prodUnique (Fin n) (Fin 1)).symm A) ↔
      ∀ x₀ : Fin n → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
        ∀ i j : Fin n, ((A ^ t) *ᵥ x₀) i = ((A ^ t) *ᵥ x₀) j := by
  let e := Equiv.prodUnique (Fin n) (Fin 1)
  let A' := Matrix.reindex e.symm e.symm A
  have hpow : ∀ (t : ℕ) (x₀ : Fin n → ZMod p) (i : Fin n),
      agentState ((A' ^ t) *ᵥ (x₀ ∘ e)) i 0 = ((A ^ t) *ᵥ x₀) i := by
    intro t x₀ i
    have hreindex : A' ^ t = Matrix.reindex e.symm e.symm (A ^ t) :=
      (map_pow (Matrix.reindexAlgEquiv (ZMod p) (ZMod p) e.symm) A t).symm
    rw [agentState_apply, hreindex]
    change ∑ q : Fin n × Fin 1, (A ^ t) (e (i, 0)) (e q) * x₀ (e q) =
      ∑ j : Fin n, (A ^ t) i j * x₀ j
    have he : e (i, 0) = i := rfl
    rw [he]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [achievesSynchronization_def]
  refine ⟨fun h x₀ ↦ ?_, fun h y₀ ↦ ?_⟩
  · obtain ⟨T, hT⟩ := h (x₀ ∘ e)
    refine ⟨T, fun t ht i j ↦ ?_⟩
    rw [← hpow t x₀ i, ← hpow t x₀ j]
    exact congrFun (hT t ht i j) 0
  · let x₀ : Fin n → ZMod p := fun i ↦ y₀ (i, 0)
    have hy₀ : y₀ = x₀ ∘ e := by
      ext ⟨i, r⟩
      fin_cases r
      rfl
    obtain ⟨T, hT⟩ := h x₀
    refine ⟨T, fun t ht i j ↦ ?_⟩
    ext r
    fin_cases r
    change agentState (A' ^ t *ᵥ y₀) i 0 = agentState (A' ^ t *ᵥ y₀) j 0
    rw [hy₀, hpow t x₀ i, hpow t x₀ j]
    exact hT t ht i j

/-- **One-Dimensional Synchronization Criterion (Reindexed `Fin n` Form)**: for
`A : Matrix (Fin n) (Fin n) (ZMod p)` with `n ≠ 0`, if $A \mathbf{1}_n = \alpha \mathbf{1}_n$,
then the reindexed one-dimensional network achieves synchronization if and only if
$P_A(\lambda) = \lambda^{n - 1} (\lambda - \alpha)$. -/
theorem synchronization_iff_charpoly_reindex_oneDim_of_mulVec_ones {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) (ZMod p)) (α : ZMod p)
    (hα : A *ᵥ (fun _ ↦ 1) = α • (fun _ ↦ 1)) :
    AchievesSynchronization n 1
        (Matrix.reindex (Equiv.prodUnique (Fin n) (Fin 1)).symm
          (Equiv.prodUnique (Fin n) (Fin 1)).symm A) ↔
      A.charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C α) := by
  let e := Equiv.prodUnique (Fin n) (Fin 1)
  let A' := Matrix.reindex e.symm e.symm A
  have hα' : A' *ᵥ onesKronVec n (fun _ ↦ 1) = α • onesKronVec n (fun _ ↦ 1) := by
    ext ⟨i, r⟩
    fin_cases r
    have hpt := congrFun hα i
    have hsum : (A' *ᵥ onesKronVec n (fun _ ↦ 1)) (i, 0) = (A *ᵥ (fun _ ↦ 1)) i := by
      change ∑ q : Fin n × Fin 1, A (e (i, 0)) (e q) * 1 = ∑ j : Fin n, A i j * 1
      have he : e (i, 0) = i := rfl
      rw [he]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    simpa [hsum] using hpt
  rw [synchronization_iff_charpoly_oneDim_of_mulVec_ones n A' α hα',
    Matrix.charpoly_reindex e.symm A]

/-- **One-Dimensional Synchronization Criterion (`Fin n` Form)**: for
`A : Matrix (Fin n) (Fin n) (ZMod p)` with `n ≠ 0`, if $A \mathbf{1}_n = \alpha \mathbf{1}_n$,
then the network $x(t+1) = A x(t)$ achieves synchronization if and only if
$P_A(\lambda) = \lambda^{n - 1} (\lambda - \alpha)$. -/
theorem synchronization_iff_charpoly_of_mulVec_ones {p : ℕ} [Fact (Nat.Prime p)]
    (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) (ZMod p)) (α : ZMod p)
    (hα : A *ᵥ (fun _ ↦ 1) = α • (fun _ ↦ 1)) :
    (∀ x₀ : Fin n → ZMod p, ∃ T : ℕ, ∀ t ≥ T,
        ∀ i j : Fin n, ((A ^ t) *ᵥ x₀) i = ((A ^ t) *ᵥ x₀) j) ↔
      A.charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C α) := by
  rw [← achievesSynchronization_reindex_oneDim_iff]
  exact synchronization_iff_charpoly_reindex_oneDim_of_mulVec_ones n A α hα

end OneDim

/-! ### 4. Asymptotic dynamics and consensus criteria -/

section Consensus

/-- **Asymptotic Agent-State Reduction**: when `n ≠ 0`, `syncSubmodule p n m` is `A`-invariant,
and `AchievesSynchronization n m A` holds, all agent states agree for every $t \ge (n - 1) m$ and
evolve according to $x_i(t + 1) = A_1 x_0(t)$, where $A_1 = \mathrm{rowBlockSum}\ A\ 0$. -/
theorem asymptotic_agentState_eq_of_isSyncInvariant {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) (hsync : AchievesSynchronization n m A)
    (x₀ : Fin n × Fin m → ZMod p) {t : ℕ} (ht : (n - 1) * m ≤ t) (i : Fin n) :
    agentState ((A ^ (t + 1)) *ᵥ x₀) i =
        rowBlockSum A 0 *ᵥ agentState ((A ^ t) *ᵥ x₀) 0 ∧
      agentState ((A ^ t) *ᵥ x₀) i = agentState ((A ^ t) *ᵥ x₀) 0 := by
  let B := Matrix.reindex (headTailEquiv n m) (headTailEquiv n m) A
  let barA22 := Matrix.toBlocks₂₂ B - tailOnesKronId (ZMod p) n m * Matrix.toBlocks₁₂ B
  have hchar : barA22.charpoly = Polynomial.X ^ (n * m - m) :=
    barA22_charpoly_eq_X_pow_of_achievesSynchronization n m A hinv hsync
  have hdim : (n - 1) * m = n * m - m := by
    rw [Nat.sub_mul, one_mul]
  have hpow0 : barA22 ^ ((n - 1) * m) = 0 := by
    have haev := Matrix.aeval_self_charpoly barA22
    rw [hchar, ← hdim, map_pow, Polynomial.aeval_X] at haev
    exact haev
  have hpowt : barA22 ^ t = 0 := by
    rw [← Nat.add_sub_cancel' ht, pow_add, hpow0, zero_mul]
  have hmem : (A ^ t) *ᵥ x₀ ∈ syncSubmodule p n m := by
    rw [mem_syncSubmodule_iff_shear_inr_eq_zero, shear_pow_mulVec_inr n m A hinv x₀ t,
      hpowt, Matrix.zero_mulVec]
  have hsync_t : ∀ j : Fin n,
      agentState ((A ^ t) *ᵥ x₀) j = agentState ((A ^ t) *ᵥ x₀) 0 :=
    fun j ↦ (mem_syncSubmodule_iff_agentState_eq p _).mp hmem j 0
  have hstate : (A ^ t) *ᵥ x₀ = onesKronVec n (agentState ((A ^ t) *ᵥ x₀) 0) :=
    agentState_ext fun j ↦ (hsync_t j).trans (agentState_onesKronVec n _ j).symm
  refine ⟨?_, hsync_t i⟩
  rw [add_comm t 1, pow_add, pow_one, ← Matrix.mulVec_mulVec]
  nth_rw 1 [hstate]
  rw [mulVec_onesKronVec, (isSyncInvariant_iff_rowBlockSum_eq_zero n m A).mp hinv i]

/-- **Unconditional Repaired Consensus Criterion ($A$-Invariant Subspace)**: when `n ≠ 0` and
`syncSubmodule p n m` is `A`-invariant, `AchievesConsensus n m A` holds if and only if
$P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$ and either $A_1 = \mathrm{rowBlockSum}\ A\ 0$
is nilpotent or $\mu_{\mathbb{F}_p, A_1}(\lambda) = \lambda^s (\lambda - 1)$ for some
$s < m$. -/
theorem consensus_iff_of_isSyncInvariant {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) :
    AchievesConsensus n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - m) * (rowBlockSum A 0).charpoly ∧
        (IsNilpotent (rowBlockSum A 0) ∨
          ∃ s < m, minpoly (ZMod p) (rowBlockSum A 0) = Polynomial.X ^ s * (Polynomial.X - 1)) := by
  have hev := eventually_const_trajectory_iff_zmod (rowBlockSum A 0)
  rw [← synchronization_iff_charpoly_of_isSyncInvariant n m A hinv, ← hev]
  refine ⟨fun hcons ↦ ⟨?_, fun w₀ ↦ ?_⟩, fun ⟨hsync, htraj⟩ x₀ ↦ ?_⟩
  · rw [achievesSynchronization_iff_mem_syncSubmodule]
    intro x₀
    obtain ⟨α, T, hT⟩ := hcons x₀
    exact ⟨T, fun t ht ↦ by rw [hT t ht]; exact onesKronVec_mem_syncSubmodule p α⟩
  · obtain ⟨α, T, hT⟩ := hcons (onesKronVec n w₀)
    refine ⟨α, T, fun t ht ↦ onesKronVec_injective n ?_⟩
    rw [← pow_mulVec_onesKronVec_of_isSyncInvariant n m hinv t w₀]
    exact hT t ht
  · set t₀ := (n - 1) * m
    let w₀ := agentState ((A ^ t₀) *ᵥ x₀) 0
    have hw₀ : (A ^ t₀) *ᵥ x₀ = onesKronVec n w₀ := by
      refine agentState_ext fun i ↦ ?_
      rw [agentState_onesKronVec]
      exact (asymptotic_agentState_eq_of_isSyncInvariant n m A hinv hsync x₀ le_rfl i).2
    obtain ⟨α, T₁, hT₁⟩ := htraj w₀
    refine ⟨α, t₀ + T₁, fun t ht ↦ ?_⟩
    have hsub : T₁ ≤ t - t₀ := Nat.le_sub_of_add_le' ht
    have ht_eq : t = (t - t₀) + t₀ := by omega
    nth_rw 1 [ht_eq]
    rw [pow_add, ← Matrix.mulVec_mulVec, hw₀,
      pow_mulVec_onesKronVec_of_isSyncInvariant n m hinv (t - t₀) w₀, hT₁ (t - t₀) hsub]

/-- **Conditional Consensus Criterion for Non-Nilpotent Matrices**: when `n ≠ 0`,
`syncSubmodule p n m` is `A`-invariant, and `¬ IsNilpotent A`, `AchievesConsensus n m A` holds if
and only if $P_A(\lambda) = \lambda^{nm - m} P_{A_1}(\lambda)$ and
$\mu_{\mathbb{F}_p, A_1}(\lambda) = \lambda^s (\lambda - 1)$ for some $s \le m - 1$. -/
theorem consensus_iff_of_isSyncInvariant_of_not_isNilpotent {p : ℕ} [Fact (Nat.Prime p)]
    (n m : ℕ) [NeZero n] (A : Matrix (Fin n × Fin m) (Fin n × Fin m) (ZMod p))
    (hinv : IsSyncInvariant n m A) (hA : ¬ IsNilpotent A) :
    AchievesConsensus n m A ↔
      A.charpoly = Polynomial.X ^ (n * m - m) * (rowBlockSum A 0).charpoly ∧
        ∃ s ≤ m - 1,
          minpoly (ZMod p) (rowBlockSum A 0) = Polynomial.X ^ s * (Polynomial.X - 1) := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    exact hA ⟨1, Subsingleton.elim _ _⟩
  rw [consensus_iff_of_isSyncInvariant n m A hinv]
  refine and_congr_right fun hchar ↦ ?_
  have hnot_nil : ¬ IsNilpotent (rowBlockSum A 0) := by
    intro hnil
    have hchar_row : (rowBlockSum A 0).charpoly = Polynomial.X ^ m :=
      ((nilpotent_tfae_zmod (rowBlockSum A 0)).out 3 2).mp hnil
    have hm_le : m ≤ n * m := Nat.le_mul_of_pos_left m (NeZero.pos n)
    have hcharA : (flatMatrixEquiv (ZMod p) n m A).charpoly = Polynomial.X ^ (n * m) := by
      rw [charpoly_flatMatrixEquiv, hchar, hchar_row, ← pow_add, Nat.sub_add_cancel hm_le]
    have hnil_flat : IsNilpotent (flatMatrixEquiv (ZMod p) n m A) :=
      ((nilpotent_tfae_zmod (flatMatrixEquiv (ZMod p) n m A)).out 2 3).mp hcharA
    obtain ⟨k, hk⟩ := hnil_flat
    exact hA ⟨k, (flatMatrixEquiv (ZMod p) n m).injective (by rw [map_pow, hk, map_zero])⟩
  rw [or_iff_right hnot_nil]
  exact ⟨fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩, fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩⟩

/-- Concrete witness over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ with $n = m = 2$ showing why the
nilpotent case cannot be omitted from the unconditional consensus criterion: the zero matrix has
$A$-invariant synchronization subspace and achieves consensus, yet $\mathrm{rowBlockSum}\ A\ 0 = 0$
does not have minimal polynomial $\lambda^s (\lambda - 1)$. -/
theorem consensus_nilpotent_counterexample :
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2) := 0
    IsSyncInvariant 2 2 A ∧ AchievesConsensus 2 2 A ∧
      ¬ ∃ s ≤ 1, minpoly (ZMod 2) (rowBlockSum A 0) = Polynomial.X ^ s * (Polynomial.X - 1) := by
  intro A
  have hinv : IsSyncInvariant 2 2 A := by
    rw [isSyncInvariant_iff_rowBlockSum_eq]
    intro i j
    ext r c
    simp [A]
  have hcons : AchievesConsensus 2 2 A := by
    intro x₀
    refine ⟨0, 1, fun t ht ↦ ?_⟩
    have ht0 : t ≠ 0 := by omega
    simp only [A, zero_pow ht0, Matrix.zero_mulVec]
    rfl
  have hrow0 : rowBlockSum A 0 = 0 := by
    ext r c
    simp [A]
  refine ⟨hinv, hcons, fun ⟨s, _, hs⟩ ↦ ?_⟩
  rw [hrow0] at hs
  exact Matrix.zero_fin_two_zmod_witness.2 ⟨s, hs⟩

end Consensus

end Papers.arxiv_2405_07558
